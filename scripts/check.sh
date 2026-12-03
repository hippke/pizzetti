#!/bin/bash
# Local replacement for the former GitHub Actions (python.yml, examples.yml, julia.yml). Run before a release:
#
#   scripts/check.sh                 # everything
#   scripts/check.sh python julia    # some parts: python, examples, julia
#
# python    the wheel built from this checkout, installed into fresh venvs (Python 3.10 and 3.13, uv): import without
#           the optional extras, then pytest on tests/ against the installed wheel (not src/)
# examples  every examples/*.ipynb executed in smoke mode (PIZZETTI_SMOKE=1) in a cached venv (Python 3.13, the
#           tutorials' dependencies), with the fresh wheel
# julia     Pkg.test of julia/ on Julia 1.10 (LTS) and the release channel (juliaup), and the tutorial scripts
#           julia/examples/J*.jl on the last of them, in copies of julia/ so that the checkout stays clean
#
# Needs uv and juliaup. Environment: CHECK_DIR (default ~/.cache/pizzetti-check: venvs, logs), PYTHONS ("3.10 3.13"),
# JULIAS ("1.10 release"), NB_JOBS (4 notebooks at a time), PYTEST_JOBS (auto). Logs and executed notebooks go to
# $CHECK_DIR/run-<time>/; the exit code is the number of failed parts.
set -u
REPO=$(cd "$(dirname "$0")/.." && pwd)
CHECK_DIR=${CHECK_DIR:-$HOME/.cache/pizzetti-check}
PYTHONS=${PYTHONS:-"3.10 3.13"}
JULIAS=${JULIAS:-"1.10 release"}
NB_JOBS=${NB_JOBS:-4}
PYTEST_JOBS=${PYTEST_JOBS:-auto}
PARTS=${*:-python examples julia}
RUN=$CHECK_DIR/run-$(date +%Y%m%d-%H%M%S)
mkdir -p "$RUN"
declare -A RESULT
FAILED=0

note() { echo "[$(date +%H:%M:%S)] $*"; }
record() {                                  # record NAME STATUS
    RESULT[$1]=$2
    [ "$2" = PASS ] || FAILED=$((FAILED + 1))
    note "$1: $2"
}

note "pizzetti $(sed -n 's/^version = "\(.*\)"/\1/p' "$REPO/pyproject.toml") at $(git -C "$REPO" rev-parse --short HEAD)$(git -C "$REPO" diff --quiet HEAD || echo ' (uncommitted changes)'), logs in $RUN"

WHEEL=
if [[ " $PARTS " == *" python "* || " $PARTS " == *" examples "* ]]; then
    note "building the wheel"
    if uv build --wheel --out-dir "$RUN/dist" "$REPO" > "$RUN/build.log" 2>&1; then
        WHEEL=$(ls "$RUN"/dist/pizzetti-*.whl)
    else
        record build FAIL
    fi
fi

if [[ " $PARTS " == *" python "* && -n "$WHEEL" ]]; then
    for PY in $PYTHONS; do
        V=$RUN/venv-py$PY
        LOG=$RUN/python-$PY.log
        note "python $PY: fresh venv, tests"
        (
            set -e
            uv venv -q --python "$PY" "$V"
            uv pip install -q -p "$V" "$WHEEL"
            "$V/bin/python" -I -c "import pizzetti; print('import without extras:', pizzetti.__version__, pizzetti.__file__)"
            # setuptools provides distutils, which batman imports, on Python >= 3.12
            uv pip install -q -p "$V" "$WHEEL[fit,test]" setuptools
            cd "$REPO"
            "$V/bin/pytest" -q -p no:cacheprovider -n "$PYTEST_JOBS" tests
        ) > "$LOG" 2>&1
        if [ $? -eq 0 ]; then record "python $PY" PASS; else record "python $PY" "FAIL ($(grep -E '^[0-9]+ (failed|passed)|^FAILED|Error' "$LOG" | tail -1))"; fi
        rm -rf "$V"
    done
fi

if [[ " $PARTS " == *" examples "* && -n "$WHEEL" ]]; then
    V=$CHECK_DIR/venv-examples
    LOG=$RUN/examples.log
    note "examples: venv, notebooks in smoke mode"
    (
        set -e
        [ -x "$V/bin/python" ] || uv venv -q --python 3.13 "$V"
        uv pip install -q -p "$V" "$WHEEL[fit]" batman-package setuptools corner matplotlib mpmath jupyter nbconvert \
            ipykernel lightkurve wotan "transitleastsquares @ git+https://github.com/hippke/tls" dynesty
        uv pip install -q -p "$V" --reinstall --no-deps "$WHEEL"
    ) > "$LOG" 2>&1
    if [ $? -ne 0 ]; then
        record examples "FAIL (environment, see $LOG)"
    else
        mkdir -p "$RUN/notebooks"
        ls "$REPO"/examples/*.ipynb | PATH="$V/bin:$PATH" PIZZETTI_SMOKE=1 MPLBACKEND=Agg xargs -P "$NB_JOBS" -I{} sh -c \
            'nb={}; b=$(basename "$nb" .ipynb)
             if jupyter nbconvert --to notebook --execute --ExecutePreprocessor.timeout=900 \
                    --output-dir "'"$RUN"'/notebooks" "$nb" > "'"$RUN"'/notebooks/$b.log" 2>&1
             then echo "PASS $b"; else echo "FAIL $b"; fi' | sort -k2 > "$RUN/examples-summary.txt"
        cat "$RUN/examples-summary.txt" >> "$LOG"
        nf=$(grep -c '^FAIL' "$RUN/examples-summary.txt")
        np=$(grep -c '^PASS' "$RUN/examples-summary.txt")
        if [ "$nf" -eq 0 ]; then record examples PASS; else record examples "FAIL ($nf of $((nf + np)): $(grep '^FAIL' "$RUN/examples-summary.txt" | cut -d' ' -f2 | tr '\n' ' '))"; fi
    fi
fi

if [[ " $PARTS " == *" julia "* ]]; then
    for JV in $JULIAS; do
        juliaup status 2>/dev/null | grep -qE "^\s*\*?\s*$JV\b" || juliaup add "$JV" > /dev/null 2>&1
        J=$RUN/julia-$JV
        LOG=$RUN/julia-$JV.log
        note "julia $JV: Pkg.test and tutorial scripts"
        rsync -a --exclude 'Manifest*.toml' --exclude 'benchmark' "$REPO/julia/" "$J/"
        [ -d "$RUN/testdata" ] || cp -r "$REPO/testdata" "$RUN/testdata"      # julia/test reads ../../testdata
        (
            set -e
            julia "+$JV" --version
            julia "+$JV" --project="$J" -e 'using Pkg; Pkg.instantiate(); Pkg.test()'
            # the tutorial scripts on the last version only (their environment's [sources] needs Julia >= 1.11)
            [ "$JV" = "${JULIAS##* }" ] || exit 0
            cd "$J/examples"
            julia "+$JV" --project=. -e 'using Pkg; Pkg.instantiate()'
            for s in J*.jl; do
                echo "== $s"
                GKSwstype=100 julia "+$JV" --project=. "$s"
            done
        ) > "$LOG" 2>&1
        if [ $? -eq 0 ]; then record "julia $JV" PASS; else record "julia $JV" "FAIL (see $LOG)"; fi
    done
fi

echo
echo "Summary ($RUN)"
for k in "${!RESULT[@]}"; do printf '  %-14s %s\n' "$k" "${RESULT[$k]}"; done | sort
exit $FAILED

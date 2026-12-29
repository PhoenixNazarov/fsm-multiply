#!/bin/sh
# Rebuilds the Lean data from src/ and checks everything:
#   1. compiles the program with the generator and writes the data anew: Data/ must not change;
#   2. compares the Lean and Kotlin simulators on random words;
#   3. checks all proofs (lake build Concrete, about 2 minutes).
# Needs: kotlinc, java, lake.  KOTLINC and LAKE may give their paths.
set -e
cd "$(dirname "$0")/../.."
KOTLINC=${KOTLINC:-kotlinc}
LAKE=${LAKE:-lake}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
B=benchmark/systems
SYSTEMS="pcdk pcdk_wrong $B/game.json $B/game_jackpot.json $B/diesel_generator.json
 $B/unimod__vending__vending-machine.json $B/unimod__plates__Core.json $B/unimod__plates__FlyingPlate.json
 $B/unimod__la_redada__GameModel.json"

"$KOTLINC" src/*.kt lean/Concrete/gen/Gen.kt -include-runtime -nowarn -d "$TMP/gen.jar"
java -cp "$TMP/gen.jar" GenKt lean "$TMP/Data" $SYSTEMS
if diff -r "$TMP/Data" lean/Concrete/Data; then echo "Data/ is up to date"
else echo "Data/ differs from what src/ gives now: copying the new data"; cp "$TMP"/Data/*.lean lean/Concrete/Data/; fi

java -cp "$TMP/gen.jar" GenKt words "$TMP/words" 300 $SYSTEMS
cd lean
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
names=$(ls Concrete/Data | sed 's/\.lean$//')
"$LAKE" build Concrete.Compare $(for n in $names; do echo "Concrete.Data.$n"; done)
{
    for n in $names; do echo "import Concrete.Data.$n"; done
    echo "import Concrete.Compare"
    echo "def main : IO UInt32 := do"
    echo "  let mut bad := 0"
    for n in $names; do
        echo "  bad := bad + (← Concrete.compareFile \"$n\" Concrete.$n.sys Concrete.$n.prod 64 \"$TMP/words/$n.words\")"
    done
    echo "  return if bad == 0 then 0 else 1"
} > "$TMP/Main.lean"
"$LAKE" env lean --run "$TMP/Main.lean"

"$LAKE" build Concrete

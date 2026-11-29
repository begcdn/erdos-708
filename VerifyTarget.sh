#!/bin/sh
set -eu
lake build
obj=$(mktemp -d)
trap 'rm -rf "$obj"' EXIT
mkdir "$obj/OMAStatements"
curl --fail --silent --show-error --location https://raw.githubusercontent.com/schulzee/open-math-agents/b4cfe9f0cb7714d3d8c80371dfb555e31e755bf9/statements/erdos-708.lean -o "$obj/OMAStatements/S_erdos_708.lean"
lake env lean -DautoImplicit=false -R "$obj" -o "$obj/OMAStatements/S_erdos_708.olean" "$obj/OMAStatements/S_erdos_708.lean"
cat > "$obj/Verify.lean" <<'LEAN'
import OMAStatements.S_erdos_708
import PrizeStatement
theorem OMA.solution : type_of% @OMA.S_erdos_708.main := Erdos708.PrizeStatement.main
#print axioms OMA.solution
LEAN
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DautoImplicit=false "$1/Verify.lean"' sh "$obj" > "$obj/result"
cat "$obj/result"
grep -Fqx "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$obj/result"

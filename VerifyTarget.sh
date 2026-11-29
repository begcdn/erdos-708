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

# Replay the signed, one-file submission with the catalogue's fully qualified guard.
curl --fail --silent --show-error --location https://raw.githubusercontent.com/begcdn/open-math-agents/4eb66c5235fdfad66c5090cadf2cc18e5d42365f/proofs/erdos-708.lean -o "$obj/Submission.lean"
cat >> "$obj/Submission.lean" <<'LEAN'
example : type_of% @_root_.OMA.S_erdos_708.main := _root_.OMA.solution
#print axioms OMA.solution
LEAN
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DautoImplicit=false "$1/Submission.lean"' sh "$obj" > "$obj/submission-result"
tail -n 1 "$obj/submission-result"
grep -Fqx "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$obj/submission-result"

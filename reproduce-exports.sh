#!/usr/bin/env bash
# Run from a complete packet directory after obtaining the pinned dependencies.
set -euo pipefail
D=$(pwd)
E="$D/local-export-audit"
mkdir -p "$E/challenge"
P=$(lake env lean --print-prefix)/bin
export PATH="$P:$PATH"
mapfile -t fields < <(python -c 'import json; x=json.load(open("comparator.json")); print(x["challenge_module"]); print(x["solution_module"]); print("\n".join(x["theorem_names"]))')
CH=${fields[0]}; SO=${fields[1]}; ns=("${fields[@]:2}")
roots=(Quot Quot.mk Quot.lift Quot.ind "${ns[@]}" propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
lake build "$CH" "$SO"
base=$(lake env printenv LEAN_PATH | tr ':' '\n' | grep -v "$D/.lake/build" | paste -sd:)
cp "$CH.lean" "$E/challenge/"
(cd "$E/challenge"; LEAN_PATH="$base" lean "$CH.lean" -o "$CH.olean" > "$E/challenge-isolated.log" 2>&1; LEAN_PATH="$base:$E/challenge" leanexport "$CH" -- "${roots[@]}" > "$E/challenge.ndjson" 2> "$E/challenge-export.log")
lake env leanexport "$SO" -- "${roots[@]}" > "$E/solution.ndjson" 2> "$E/solution-export.log"
sha256sum "$CH.lean" "$E/challenge/$CH.lean" "$E/challenge.ndjson" "$E/solution.ndjson" > "$E/export-sha256.txt"
python - "$D" "$E" "$P" <<'PYTHON'
import json,sys,pathlib
D,E,P=map(pathlib.Path,sys.argv[1:]); c=json.loads((D/'comparator.json').read_text()); c['external_kernels']={'nanoda':[str(P/'nanoda_bin')],'con-ron':[str(P/'con-ron')]}; (E/'comparator-preflight.json').write_text(json.dumps(c,indent=2)); n={'use_stdin':False,'export_file_path':str(E/'solution.ndjson'),'permitted_axioms':c['permitted_axioms'],'unpermitted_axiom_hard_error':False,'num_threads':2,'nat_extension':True,'string_extension':True}; (E/'nanoda-config.json').write_text(json.dumps(n,indent=2))
PYTHON
set +e
lake comparator --config "$E/comparator-preflight.json" --challenge-from-export "$E/challenge.ndjson" --solution-from-export "$E/solution.ndjson" > "$E/comparator-export.log" 2>&1
printf 'comparator:%s\n' "$?" > "$E/direct-kernel-status.txt"
LEAN_ABORT_ON_PANIC=1 leanchecker --silent --from-export "$E/solution.ndjson" > "$E/leanchecker-direct.log" 2>&1
printf 'leanchecker:%s\n' "$?" >> "$E/direct-kernel-status.txt"
nanoda_bin "$E/nanoda-config.json" > "$E/nanoda-direct.log" 2>&1
printf 'nanoda:%s\n' "$?" >> "$E/direct-kernel-status.txt"
con-ron --verified --jobs=2 "$E/solution.ndjson" > "$E/con-ron-direct.log" 2>&1
printf 'con-ron:%s\n' "$?" >> "$E/direct-kernel-status.txt"
cat "$E/direct-kernel-status.txt"

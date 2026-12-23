#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"
order="${1:-order.txt}"
export RR1296_ORDER="$order"
mkdir -p oleans logs
export LEAN_PATH="$root/oleans:${LEAN_PATH:-}"
lean --version | tee logs/version.log
grep -F 'version 4.30.0' logs/version.log
if grep -qx D3IsolatedLabels "$order"; then
  mkdir -p oleans/Multicubes
  (cd "$root/../.." && lean -o "$root/oleans/Multicubes/RR1296Labels.olean" Multicubes/RR1296Labels.lean) 2>&1 | tee logs/main-labels.log
fi
while IFS= read -r module; do
  [[ -n "$module" ]] || continue
  lean -o "oleans/$module.olean" "$module.lean" 2>&1 | tee "logs/$module.log"
done < "$order"
python3 - <<'PY'
import pathlib,re,os
allowed={'propext','Classical.choice','Quot.sound'}
total=0
for mod in pathlib.Path(os.environ['RR1296_ORDER']).read_text().splitlines():
 s=pathlib.Path(mod+'.lean').read_text(encoding='utf-8-sig')
 log=pathlib.Path('logs',mod+'.log').read_text()
 expected=len(re.findall(r'^\s*#print axioms\s+',s,re.M))
 matches=re.findall(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms",log)
 assert 'sorryAx' not in log and 'declaration uses `sorry`' not in log,mod
 assert len(matches)>=expected,(mod,len(matches),expected)
 for a in matches:
  assert {x.strip() for x in a.split(',') if x.strip()}<=allowed,(mod,a)
 total+=len(matches)
print('D3/D6 dependency-closed prefix axiom audit passed:',total)
PY

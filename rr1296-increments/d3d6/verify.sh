#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"
order="${1:-order.txt}"
export RR1296_ORDER="$order"
mkdir -p oleans logs
export LEAN_PATH="$root/oleans:${LEAN_PATH:-}"
lean --version | tee logs/version.log
expected="$(sed -n 's|^leanprover/lean4:v||p' "$root/../../lean-toolchain")"
test -n "$expected"
grep -F "version $expected," logs/version.log || { echo "Expected Lean $expected" >&2; exit 1; }
if grep -qx D3IsolatedLabels "$order"; then
  mkdir -p oleans/Multicubes
  (cd "$root/../.." && lean -o "$root/oleans/Multicubes/RR1296Labels.olean" Multicubes/RR1296Labels.lean) 2>&1 | tee logs/main-labels.log
fi
# Continue independent branches after a failure; never import a failed olean.
python3 - <<'PYBUILD'
import pathlib, re, os, subprocess, concurrent.futures
mods=[m.strip() for m in pathlib.Path(os.environ['RR1296_ORDER']).read_text().splitlines() if m.strip()]
known=set(mods)
deps={}
for m in mods:
 s=pathlib.Path(m+'.lean').read_text(encoding='utf-8-sig')
 deps[m]={x for line in re.findall(r'^\s*import\s+([^\n]+)',s,re.M) for x in line.split() if x in known}
for m in mods:
 pathlib.Path('oleans',m+'.olean').unlink(missing_ok=True)
status={}
pending=set(mods)
def build(m):
 with open('logs/'+m+'.log','w') as log:
  rc=subprocess.call(['lean','-o','oleans/'+m+'.olean',m+'.lean'],stdout=log,stderr=subprocess.STDOUT)
 if rc:
  pathlib.Path('oleans',m+'.olean').unlink(missing_ok=True)
 return m, 'failed' if rc else 'passed'
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
 while pending:
  blocked=[m for m in mods if m in pending and any(status.get(d) in ('failed','blocked') for d in deps[m])]
  for m in blocked:
   status[m]='blocked'; pending.remove(m)
  ready=[m for m in mods if m in pending and all(status.get(d)=='passed' for d in deps[m])]
  if not ready:
   if pending:
    for m in pending: status[m]='blocked'
    pending.clear()
   break
  for m,result in pool.map(build,ready):
   status[m]=result;pending.remove(m)
   print(m,result,flush=True)
   if result=='failed': print(pathlib.Path('logs',m+'.log').read_text(),flush=True)
pathlib.Path('logs/build-summary.tsv').write_text(''.join(m+'\t'+status[m]+'\n' for m in mods))
for k in ('passed','failed','blocked'): print(k,sum(v==k for v in status.values()))
if any(v!='passed' for v in status.values()): raise SystemExit(1)
PYBUILD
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

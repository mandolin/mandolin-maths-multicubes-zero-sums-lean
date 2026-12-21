#!/usr/bin/env python3
"""Recreate uniquely named linkage modules and the universal theorem.
Run from repository root. Optional --group N generates only that group.
Group 0 is already proved in RR1296CertificateShape.
"""
import argparse
from pathlib import Path
import zipfile

p = argparse.ArgumentParser()
p.add_argument("--group", type=int, choices=range(1,54))
args = p.parse_args()
root = Path("Multicubes")
groups = [args.group] if args.group is not None else list(range(1,54))
wanted = {f"RR1296InverseCase{k:04d}.lean" for g in groups for k in range(g*24,(g+1)*24)}
with zipfile.ZipFile("certificates/rr-inverse/RR1296_inverse_remaining.zip") as z:
    for member in z.namelist():
        name = Path(member).name
        if name in wanted and not (root/name).exists():
            (root/name).write_bytes(z.read(member))
assert all((root/name).is_file() for name in wanted)
for g in groups:
    ids = range(g*24,(g+1)*24)
    lines = ["import Multicubes.RR1296CertificateShape"]
    lines += [f"import Multicubes.RR1296InverseCase{k:04d}" for k in ids]
    lines += ["namespace Multicubes", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
    for k in ids:
        s = f"{k:04d}"
        lines += [
            f"def rrAggLabel{s} : RRLabel := rrIndexedLabel ⟨{k}, by decide⟩",
            f"def rrAggCols{s} : Fin (rrRowCount (rrN rrAggLabel{s})) → Fin (rrColumnCount (rrN rrAggLabel{s})) :=",
            "  fun j => ⟨j.val, by have hj := j.isLt; unfold rrRowCount at hj; unfold rrColumnCount; omega⟩",
            f"theorem rrAggMatch{s} : rrPivotMatches rrAggLabel{s} rrAggCols{s} rrA{s} = true := by decide",
            f"theorem rrAggDet{s} : (rrSamplePivot rrAggLabel{s} rrAggCols{s}).det ≠ 0 :=",
            f"  rrPivotMatches_det _ _ _ rrAggMatch{s} rrDet{s}"]
    lines += [f"theorem rrAggGroup{g:02d} (k : Fin 24) :",
              f"    rrHasSamplePivot (rrIndexedLabel ⟨{g*24}+k.val, by have h := k.isLt; omega⟩) := by",
              "  fin_cases k"]
    lines += [f"  · exact ⟨rrAggCols{k:04d}, rrAggDet{k:04d}⟩" for k in ids]
    lines += ["end Multicubes"]
    (root/f"RR1296AggregateGroup{g:02d}.lean").write_text("\n".join(lines)+"\n")
if args.group is None:
    lines = [f"import Multicubes.RR1296AggregateGroup{g:02d}" for g in groups]
    lines += ["namespace Multicubes", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
              "theorem rrAllIndexedPivots (k : Fin 1296) : rrHasSamplePivot (rrIndexedLabel k) := by",
              "  let q : Fin 54 := ⟨k.val / 24, by have h := k.isLt; omega⟩",
              "  let r : Fin 24 := ⟨k.val % 24, Nat.mod_lt _ (by decide)⟩",
              "  have hk : k = ⟨q.val * 24 + r.val, by have hq := q.isLt; have hr := r.isLt; omega⟩ := by",
              "    apply Fin.ext; dsimp [q, r]; omega",
              "  rw [hk]",
              "  clear hk",
              "  fin_cases q",
              "  · exact rrFirst24Indexed r"]
    lines += [f"  · exact rrAggGroup{g:02d} r" for g in groups]
    lines += ["theorem rrAllSamplePivots : ∀ b : RRLabel, rrHasSamplePivot b :=",
              "  rrAllLabels_of_indexed _ rrAllIndexedPivots",
              "#print axioms rrAllSamplePivots", "end Multicubes"]
    (root/"RR1296AggregateAll.lean").write_text("\n".join(lines)+"\n")

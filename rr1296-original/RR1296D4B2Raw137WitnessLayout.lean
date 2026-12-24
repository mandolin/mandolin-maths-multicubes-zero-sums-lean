import RR1296D4B2ActualPiBasis
namespace RR1296D4B2Raw137WitnessLayout
/-- Exact original IntegralTower.embed(raw, same=False) input order, zero-based. -/
def raw137 (x row : Fin 6→ℤ) (blocks : Fin 4→Fin 7→ℤ) (beta : Fin 16→Fin 6→ℤ) (l : ℤ) (k : Fin 137) : ℤ :=
  if h : k.val<6 then x ⟨k.val,h⟩
  else if h1 : k.val<12 then row ⟨k.val-6,by omega⟩
  else if h2 : k.val<40 then blocks ⟨(k.val-12)/7,by omega⟩ ⟨(k.val-12)%7,by omega⟩
  else if h3 : k.val<136 then beta ⟨(k.val-40)/6,by omega⟩ ⟨(k.val-40)%6,by omega⟩
  else l
theorem raw137_x (x row : Fin 6→ℤ) (blocks : Fin 4→Fin 7→ℤ) (beta : Fin 16→Fin 6→ℤ) (l : ℤ) (i : Fin 6) :
    raw137 x row blocks beta l ⟨i.val,by omega⟩=x i := by simp [raw137,i.isLt]
theorem raw137_phi (x row : Fin 6→ℤ) (blocks : Fin 4→Fin 7→ℤ) (beta : Fin 16→Fin 6→ℤ) (l : ℤ) (i : Fin 6) :
    raw137 x row blocks beta l ⟨6+i.val,by omega⟩=row i := by
  unfold raw137
  simp only [Fin.val_mk,dif_neg (by omega : ¬6+i.val<6),dif_pos (by omega : 6+i.val<12)]
  congr 1
  apply Fin.ext; simp only [Fin.val_mk]; omega
theorem raw137_block (x row : Fin 6→ℤ) (blocks : Fin 4→Fin 7→ℤ) (beta : Fin 16→Fin 6→ℤ) (l : ℤ) (j : Fin 4) (i : Fin 7) :
    raw137 x row blocks beta l ⟨12+7*j.val+i.val,by omega⟩=blocks j i := by
  unfold raw137
  simp only [Fin.val_mk,dif_neg (by omega : ¬12+7*j.val+i.val<6),dif_neg (by omega : ¬12+7*j.val+i.val<12),dif_pos (by omega : 12+7*j.val+i.val<40)]
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_mk] <;> omega
theorem raw137_beta (x row : Fin 6→ℤ) (blocks : Fin 4→Fin 7→ℤ) (beta : Fin 16→Fin 6→ℤ) (l : ℤ) (j : Fin 16) (i : Fin 6) :
    raw137 x row blocks beta l ⟨40+6*j.val+i.val,by omega⟩=beta j i := by
  unfold raw137
  simp only [Fin.val_mk,dif_neg (by omega : ¬40+6*j.val+i.val<6),dif_neg (by omega : ¬40+6*j.val+i.val<12),dif_neg (by omega : ¬40+6*j.val+i.val<40),dif_pos (by omega : 40+6*j.val+i.val<136)]
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_mk] <;> omega
theorem raw137_last (x row : Fin 6→ℤ) (blocks : Fin 4→Fin 7→ℤ) (beta : Fin 16→Fin 6→ℤ) (l : ℤ) : raw137 x row blocks beta l 136=l := rfl
#print axioms raw137_x
#print axioms raw137_phi
#print axioms raw137_block
#print axioms raw137_beta
#print axioms raw137_last
end RR1296D4B2Raw137WitnessLayout


import RR1296D4B2Raw137WitnessLayout
import RR1296D4B2ActualEllipticBlock
namespace RR1296D4B2ActualRaw137FourBlocks
open RR1296D4B2Raw137WitnessLayout RR1296D4B2ActualEllipticBlock
def blockKappa (j : Fin 4) : ℤ := if j=3 then 4 else 16
def rawBlock (raw : Fin 137→ℤ) (j : Fin 4) (i : Fin 7) : ℤ := raw ⟨12+7*j.val+i.val,by omega⟩
def actualRawDelta (r : ℤ) (raw : Fin 137→ℤ) (j : Fin 4) : ℤ := (2*rawBlock raw j 0-1)^2+4*r*rawBlock raw j 1
def actualRawC (r : ℤ) (raw : Fin 137→ℤ) (j : Fin 4) : ℤ :=
  3*r^2*actualRawDelta r raw j*(rawBlock raw j 5*(rawBlock raw j 2)^2+blockKappa j*rawBlock raw j 6*(rawBlock raw j 4)^2)-(rawBlock raw j 3)^2*rawBlock raw j 6
def actualRawD1 (r : ℤ) (raw : Fin 137→ℤ) (j : Fin 4) : ℤ :=
  r^2*actualRawDelta r raw j*((rawBlock raw j 2)^3+blockKappa j*(rawBlock raw j 4)^3)-(rawBlock raw j 3)^2*rawBlock raw j 4
theorem actual_raw137_four_blocks (r : ℤ) (hr : r≠0) (hr4 : IsCoprime 4 r)
    (d t0 A B b C : Fin 4→ℤ)
    (hB : ∀ j,B j=d j*(b j)^2) (hcurve : ∀ j,(C j)^2=(A j)^3+blockKappa j*(B j)^3)
    (hc : ∀ j,IsCoprime (A j) (B j)) (h6 : ∀ j,(6:ℤ)∣B j) (hodd : ∀ j,Odd (t0 j))
    (hd8 : ∀ j,(8:ℤ)∣d j-1) (hrt : ∀ j,r∣d j-(t0 j)^2) (hrb : ∀ j,r∣b j)
    (x phi : Fin 6→ℤ) (z : Fin 16→Fin 6→ℤ) (l : ℤ) : ∃ raw : Fin 137→ℤ,
      (∀ i : Fin 6,raw ⟨i.val,by omega⟩=x i) ∧
      (∀ i : Fin 6,raw ⟨6+i.val,by omega⟩=phi i) ∧
      (∀ j : Fin 16,∀ i : Fin 6,raw ⟨40+6*j.val+i.val,by omega⟩=z j i) ∧ raw 136=l ∧
      ∀ j : Fin 4, 2*rawBlock raw j 0-1=t0 j ∧ actualRawDelta r raw j=d j ∧
        r*rawBlock raw j 2=A j*b j ∧ rawBlock raw j 3=C j ∧ r*rawBlock raw j 4=d j*(b j)^3 ∧
        actualRawC r raw j=1 ∧ actualRawD1 r raw j=0 := by
  classical
  have H (j : Fin 4) := actual_block_integer_witness r (d j) (t0 j) (A j) (B j) (b j) (C j) (blockKappa j) hr (hB j) (hcurve j) (hc j) (h6 j) (by unfold blockKappa; split <;> simp) (hodd j) (hd8 j) (hrt j) hr4 (hrb j)
  choose m N P Y Z L Q h using H
  let blocks : Fin 4→Fin 7→ℤ := fun j=>![m j,N j,P j,Y j,Z j,L j,Q j]
  let raw := raw137 x phi blocks z l
  have Hblock (j : Fin 4) (i : Fin 7) : rawBlock raw j i=blocks j i := raw137_block x phi blocks z l j i
  refine ⟨raw,raw137_x x phi blocks z l,raw137_phi x phi blocks z l,raw137_beta x phi blocks z l,raw137_last x phi blocks z l,?_⟩
  intro j
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h j
  simp only [Hblock,actualRawDelta,actualRawC,actualRawD1,blocks,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one]
  rw [h0]
  have hdelta : (t0 j)^2+4*r*N j=d j := by linear_combination h1
  rw [hdelta]
  exact ⟨rfl,rfl,h2,h3,h4,h5,h6⟩
#print axioms actual_raw137_four_blocks
end RR1296D4B2ActualRaw137FourBlocks

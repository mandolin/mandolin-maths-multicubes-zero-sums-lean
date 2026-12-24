import RR1296D3KummerPolynomialBridge2
namespace RR1296D3KummerBezout
open Polynomial
def dd (i:Nat) := if i<4 then 3 else 6

theorem actual_lengths (i:Nat)(hi:i<8) :
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 c.d.length=dd i+1 ∧ c.q.length=5 := by
 have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
 rcases h with h|h|h|h|h|h|h|h <;> subst i <;> decide

theorem actual_tops (i:Nat)(hi:i<8) :
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 (coef c.d (dd i):F)≠0 ∧ (coef c.q 4:F)≠0 := by
 have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
 rcases h with h|h|h|h|h|h|h|h <;> subst i <;> decide

theorem list_degree {R : Type*}[Semiring R] (l : List Nat)(m:Nat)
 (hl:l.length=m+1)(ht:(coef l m:R)≠0) :
 (listPoly (R:=R) l).natDegree=m := by
 apply natDegree_eq_of_le_of_coeff_ne_zero
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro n hn
   rw [coeff_listPoly]
   have h : l.length≤n := by omega
   simp [coef,List.getElem?_eq_none h]
 · rw [coeff_listPoly]
   exact ht

theorem actual_degrees_exact (i:Nat)(hi:i<8) :
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 (listPoly (R:=F) c.d).natDegree=dd i ∧ (listPoly (R:=F) c.q).natDegree=4 := by
 dsimp only
 have hl := actual_lengths i hi
 have ht := actual_tops i hi
 exact ⟨list_degree _ _ hl.1 ht.1,list_degree _ _ hl.2 ht.2⟩

theorem actual_fixed_resultant [Fact (Nat.Prime 100049)] (i:Nat)(hi:i<8) :
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 (listPoly (R:=F) c.d).resultant (listPoly c.q) (dd i) 4 ≠ 0 := by
 dsimp only
 have h := actual_resultant_nonzero i hi
 have hd := actual_degrees_exact i hi
 dsimp only at h hd
 simpa only [hd.1,hd.2] using h

-- Exact residue transport to the SAME integral model as the C chart, with
-- fixed degree arguments.  No assumed coprimeness in the target field.
theorem resultant_ne_of_residue {R K S:Type*}[CommRing R][Field K][Field S]
 (f:R→+*K)(g:R→+*S)(hf:Function.Injective f)
 (D Q:R[X])(m n:Nat)
 (h:(D.map g).resultant (Q.map g) m n≠0):
 (D.map f).resultant (Q.map f) m n≠0:=by
 rw [Polynomial.resultant_map_map] at h ⊢
 intro hz
 apply h
 have H:D.resultant Q m n=0:=hf (by simpa using hz)
 rw [H,map_zero]

theorem resultant_unscale_right {K:Type*}[Field K] (D Q:K[X])(m n:Nat)
 (h:D.resultant (C (2:K)*Q) m n≠0):
 D.resultant Q m n≠0:=by
 intro hz
 rw [Polynomial.resultant_C_mul_right,hz,mul_zero] at h
 exact h rfl

theorem actual_same_model_guard [Fact (Nat.Prime 100049)]
 {R K:Type*}[CommRing R][Field K]
 (f:R→+*K)(g:R→+*F)(hf:Function.Injective f)
 (D Q2:R[X])(Q:K[X])(i:Nat)(hi:i<8)
 (hD:D.map g=listPoly (entries[i]?.getD ⟨0,0,[],[],[],[]⟩).d)
 (hQ:Q2.map g=listPoly (entries[i]?.getD ⟨0,0,[],[],[],[]⟩).q)
 (hQf:Q2.map f=C (2:K)*Q) :
 (D.map f).resultant Q (dd i) 4≠0:=by
 have H := actual_fixed_resultant i hi
 dsimp only at H
 have Hmod : (D.map g).resultant (Q2.map g) (dd i) 4≠0 := by
  rw [hD,hQ]
  exact H
 have Hp := resultant_ne_of_residue f g hf D Q2 (dd i) 4 Hmod
 rw [hQf] at Hp
 exact resultant_unscale_right _ _ _ _ Hp

#print axioms actual_lengths
#print axioms actual_tops
#print axioms list_degree
#print axioms actual_degrees_exact
#print axioms actual_fixed_resultant
#print axioms resultant_ne_of_residue
#print axioms resultant_unscale_right
#print axioms actual_same_model_guard
end RR1296D3KummerBezout


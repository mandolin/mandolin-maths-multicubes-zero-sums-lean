import RR1296D4B2ActualPiOrderMul
import D6AtlasMaskInt
namespace RR1296D4B2ActualCenteredOrderMul
open AtlasMaskTensor RR1296D4B2ActualPiOrderMul AtlasIntegralBasis
open scoped BigOperators
variable {O:Type*} [CommRing O]
lemma center_cell_eval (s:ℤ) (z:O) (hz:z^2=z+s) (a b:Fin 2) :
    z^a.val*z^b.val=∑ q:Fin 2,((C (R:=ℤ) s a b q:ℤ):O)*z^q.val := by
  fin_cases a <;> fin_cases b <;> simp [C,Fin.sum_univ_succ,←pow_two,hz,add_comm]
noncomputable def centerBits (z:Fin 4→O) (a:Bits (Fin 4)) : O := ∏ j,z j^(a j).val
noncomputable def centerMon (z:Fin 4→O) (a:Fin 16) : O := centerBits z (bit a)
lemma actual_center_bits_product (s:Fin 4→ℤ) (z:Fin 4→O) (hz:∀j,z j^2=z j+s j) (a b:Bits (Fin 4)) :
    centerBits z a*centerBits z b=∑ q:Bits (Fin 4),((multiC (R:=ℤ) s a b q:ℤ):O)*centerBits z q := by
  unfold centerBits multiC
  rw [←Finset.prod_mul_distrib]
  simp_rw [center_cell_eval _ _ (hz _),Fintype.prod_sum,Int.cast_prod,←Finset.prod_mul_distrib]
lemma actual_center_mon_product (s:Fin 4→ℤ) (z:Fin 4→O) (hz:∀j,z j^2=z j+s j) (a b:Fin 16) :
    centerMon z a*centerMon z b=∑ q:Fin 16,((multiC (R:=ℤ) s (bit a) (bit b) (bit q):ℤ):O)*centerMon z q := by
  unfold centerMon
  rw [actual_center_bits_product s z hz]
  exact (Equiv.sum_comp bitEquiv (fun q=>((multiC (R:=ℤ) s (bit a) (bit b) q:ℤ):O)*centerBits z q)).symm
noncomputable def centerEval (p:O) (z:Fin 4→O) (a:TapeInt) : O := ∑ j:Fin 16,piEval p (a j)*centerMon z j
lemma centerEval_mul (p:O) (hp:p^6+2*p^3+2=0) (s:Fin 4→ℤ) (z:Fin 4→O) (hz:∀j,z j^2=z j+s j) (a b:TapeInt) :
    centerEval p z (centerConvInt s a b)=centerEval p z a*centerEval p z b := by
  unfold centerEval centerConvInt
  have piEval_sum (f:Fin 16→Fin 6→ℤ) : piEval p (∑ i,f i)=∑ i,piEval p (f i) := by
    let L : (Fin 6→ℤ)→+O := {toFun:=piEval p,map_zero':=by simp [piEval],map_add':=piEval_add p}
    exact map_sum L f Finset.univ
  simp_rw [piEval_sum,piEval_smul,piEval_newMul p hp,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  calc
    _ = (piEval p (a i)*piEval p (b j)) * (∑ k:Fin 16,((multiC (R:=ℤ) s (bit i) (bit j) (bit k):ℤ):O)*centerMon z k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by rw [←actual_center_mon_product s z hz i j]; ring
#print axioms actual_center_mon_product
#print axioms centerEval_mul
end RR1296D4B2ActualCenteredOrderMul





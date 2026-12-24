import D5AtlasRawSplitDim
import D5AtlasRawDeltaDet
namespace D5AtlasRawBoundaryDim
open D5AtlasRawDeltaTorus D5AtlasRawDeltaDet D5AtlasRawGeneratorDim D5AtlasRawSplitDim
variable {K:Type}[Field K][CharZero K]
def tuple (u v:Fin 3→K):Fin 6→K:=![u 0,u 1,u 2,v 0,v 1,v 2]
theorem tuple_fields (u v:Fin 3→K)(i j:Fin 6)(hij:i≠j)(hi:tuple u v i=0)(hj:tuple u v j=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧
      (∀ z:K,IsAlgebraic ℚ z→z∈L)∧(∀ i,u i∈L)∧∀ i,v i∈L:=by
  obtain ⟨L,hL,hc,h⟩:=two_zero_tuple (tuple u v) i j hij hi hj
  refine ⟨L,hL,hc,?_,?_⟩ <;> intro i <;> fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
def P (k u v:Fin 3→K):Fin 3→K:=fun i=>k i*Wp u v i
def Q (l u v:Fin 3→K):Fin 3→K:=fun i=>l i*Wm u v i
theorem zero0 (k l u v:Fin 3→K)
    (hk:∀ i,k i≠0)(hl:∀ i,l i≠0)
    (hkC:∀ i,IsAlgebraic ℚ (k i))
    (hu0:u 0=0)(hu1:u 1≠0)(hu2:u 2≠0)(hv:∀ i,v i≠0)
    (hdet:detConst (P k u v) (Q l u v)=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧
      (∀ z:K,IsAlgebraic ℚ z→z∈L)∧(∀ i,u i∈L)∧∀ i,v i∈L:=by
  have H:(l 0*v 0*u 1*u 2*v 0)*(k 2*u 2*v 1-k 1*u 1*v 2)=0:=by
    simp [P,Q,Wp,Wm,detConst,hu0] at hdet
    linear_combination hdet
  have Hn:l 0*v 0*u 1*u 2*v 0≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hl 0) (hv 0)) hu1) hu2) (hv 0)
  have E:(k 2*u 2*v 1-k 1*u 1*v 2)=0:=(mul_eq_zero.mp H).resolve_left Hn
  have Eq:u 1=k 2*u 2*v 1/(k 1*v 2):=by
    apply (eq_div_iff (mul_ne_zero (hk 1) (hv 2))).2
    linear_combination -E
  obtain ⟨L,hL,hC,hV⟩:=constants_plus ![u 2,v 0,v 1,v 2]
  have hU2:u 2∈L:=hV 0
  have hV0:v 0∈L:=hV 1
  have hV1:v 1∈L:=hV 2
  have hV2:v 2∈L:=hV 3
  refine ⟨L,hL,hC,?_,?_⟩
  · intro i
    fin_cases i
    · change u 0∈L;rw [hu0];exact L.zero_mem
    · change u 1∈L;rw [Eq];exact L.div_mem (L.mul_mem (L.mul_mem (hC _ (hkC 2)) hU2) hV1) (L.mul_mem (hC _ (hkC 1)) hV2)
    · exact hU2
  · intro i
    fin_cases i <;> assumption

def rot (v:Fin 3→K):Fin 3→K:=![v 1,v 2,v 0]
theorem rot_P (k u v:Fin 3→K):P (rot k) (rot u) (rot v)=rot (P k u v):=by
  funext i
  fin_cases i
  · change k 1*(u 1*v 2*v 0)=k 1*(u 1*v 0*v 2);ring
  · change k 2*(u 2*v 1*v 0)=k 2*(u 2*v 0*v 1);ring
  · rfl
theorem rot_Q (k u v:Fin 3→K):Q (rot k) (rot u) (rot v)=rot (Q k u v):=by
  funext i
  fin_cases i
  · change k 1*(v 1*u 2*u 0)=k 1*(v 1*u 0*u 2);ring
  · change k 2*(v 2*u 1*u 0)=k 2*(v 2*u 0*u 1);ring
  · rfl
theorem rot_det (p q:Fin 3→K):detConst (rot p) (rot q)=detConst p q:=by
  simp [detConst,rot];ring
theorem rot_swap (p q:Fin 3→K):detConst q p= -detConst p q:=by
  simp [detConst];ring
theorem boundary_left (k l u v:Fin 3→K)
    (hk:∀ i,k i≠0)(hl:∀ i,l i≠0)(hkC:∀ i,IsAlgebraic ℚ (k i))
    (i:Fin 3)(hu0:u i=0)(hu:∀ j,j≠i→u j≠0)(hv:∀ j,v j≠0)
    (hdet:detConst (P k u v) (Q l u v)=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧
      (∀ z:K,IsAlgebraic ℚ z→z∈L)∧(∀ i,u i∈L)∧∀ i,v i∈L:=by
  fin_cases i
  · exact zero0 k l u v hk hl hkC hu0 (hu 1 (by decide)) (hu 2 (by decide)) hv hdet
  · have H:detConst (P (rot k) (rot u) (rot v)) (Q (rot l) (rot u) (rot v))=0:=by rw [rot_P,rot_Q,rot_det,hdet]
    have Hk:∀ i,rot k i≠0:=by intro i;fin_cases i <;> apply hk
    have Hl:∀ i,rot l i≠0:=by intro i;fin_cases i <;> apply hl
    have HkC:∀ i,IsAlgebraic ℚ (rot k i):=by intro i;fin_cases i <;> apply hkC
    have Hv:∀ i,rot v i≠0:=by intro i;fin_cases i <;> apply hv
    obtain ⟨L,hL,hC,hU,hV⟩:=zero0 (rot k) (rot l) (rot u) (rot v) Hk Hl HkC hu0 (hu 2 (by decide)) (hu 0 (by decide)) Hv H
    refine ⟨L,hL,hC,?_,?_⟩ <;> intro i <;> fin_cases i
    · exact hU 2
    · exact hU 0
    · exact hU 1
    · exact hV 2
    · exact hV 0
    · exact hV 1
  · have H:detConst (P (rot (rot k)) (rot (rot u)) (rot (rot v))) (Q (rot (rot l)) (rot (rot u)) (rot (rot v)))=0:=by rw [rot_P,rot_Q,rot_det,rot_P,rot_Q,rot_det,hdet]
    have Hk:∀ i,rot (rot k) i≠0:=by intro i;fin_cases i <;> apply hk
    have Hl:∀ i,rot (rot l) i≠0:=by intro i;fin_cases i <;> apply hl
    have HkC:∀ i,IsAlgebraic ℚ (rot (rot k) i):=by intro i;fin_cases i <;> apply hkC
    have Hv:∀ i,rot (rot v) i≠0:=by intro i;fin_cases i <;> apply hv
    obtain ⟨L,hL,hC,hU,hV⟩:=zero0 (rot (rot k)) (rot (rot l)) (rot (rot u)) (rot (rot v)) Hk Hl HkC hu0 (hu 0 (by decide)) (hu 1 (by decide)) Hv H
    refine ⟨L,hL,hC,?_,?_⟩ <;> intro i <;> fin_cases i
    · exact hU 1
    · exact hU 2
    · exact hU 0
    · exact hV 1
    · exact hV 2
    · exact hV 0
#print axioms tuple_fields
#print axioms zero0
#print axioms boundary_left
end D5AtlasRawBoundaryDim



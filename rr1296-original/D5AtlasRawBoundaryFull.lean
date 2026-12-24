import D5AtlasRawBoundaryDim
namespace D5AtlasRawBoundaryFull
open D5AtlasRawDeltaTorus D5AtlasRawDeltaDet D5AtlasRawBoundaryDim D5AtlasRawSplitDim
open D5AtlasRawPhysicalTorus D5PhasePolynomial D5AtlasRawDeltaSplit D5SixNormBridge QuadraticAlgebra
variable {K:Type}[Field K][CharZero K]
def iu (i:Fin 3):Fin 6:=Fin.castLE (by decide:3≤6) i
def iv (i:Fin 3):Fin 6:=Fin.natAdd 3 i
theorem tuple_u (u v:Fin 3→K)(i:Fin 3):tuple u v (iu i)=u i:=by fin_cases i <;> rfl
theorem tuple_v (u v:Fin 3→K)(i:Fin 3):tuple u v (iv i)=v i:=by fin_cases i <;> rfl
theorem iu_inj:Function.Injective iu:=by
  intro i j E
  apply Fin.ext
  exact congrArg (fun x:Fin 6=>x.val) E
theorem iv_inj:Function.Injective iv:=by
  intro i j E
  apply Fin.ext
  have H:=congrArg Fin.val E
  change 3+i.val=3+j.val at H
  omega
theorem distinct (i j:Fin 3):iu i≠iv j:=by
  intro E
  have H:=congrArg Fin.val E
  change i.val=3+j.val at H
  omega
/-- All actual split boundary zero patterns, not just the tested
    one-zero head. Constants nonzero and algebraic are the exact
    physical norm-derived conditions. -/
theorem boundary_complete (k l u v:Fin 3→K)
    (hk:∀ i,k i≠0)(hl:∀ i,l i≠0)
    (hkC:∀ i,IsAlgebraic ℚ (k i))(hlC:∀ i,IsAlgebraic ℚ (l i))
    (hm:M u v=0)(hdet:detConst (P k u v) (Q l u v)=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧
      (∀ z:K,IsAlgebraic ℚ z→z∈L)∧(∀ i,u i∈L)∧∀ i,v i∈L:=by
  classical
  by_cases Htwo:∃ i j:Fin 6,i≠j∧tuple u v i=0∧tuple u v j=0
  · obtain ⟨i,j,hij,hi,hj⟩:=Htwo
    exact tuple_fields u v i j hij hi hj
  have Hzero:(∃ i,u i=0)∨(∃ i,v i=0):=by
    simp [M] at hm
    rcases hm with (((((H|H)|H)|H)|H)|H)
    · exact Or.inl ⟨0,H⟩
    · exact Or.inl ⟨1,H⟩
    · exact Or.inl ⟨2,H⟩
    · exact Or.inr ⟨0,H⟩
    · exact Or.inr ⟨1,H⟩
    · exact Or.inr ⟨2,H⟩
  rcases Hzero with ⟨i,hi⟩|⟨i,hi⟩
  · have hu:∀ j,j≠i→u j≠0:=by
      intro j hj E
      exact Htwo ⟨iu j,iu i,fun H=>hj (iu_inj H),(tuple_u u v j).trans E,(tuple_u u v i).trans hi⟩
    have hv:∀ j,v j≠0:=by
      intro j E
      exact Htwo ⟨iu i,iv j,distinct i j,(tuple_u u v i).trans hi,(tuple_v u v j).trans E⟩
    exact boundary_left k l u v hk hl hkC i hi hu hv hdet
  · have hv:∀ j,j≠i→v j≠0:=by
      intro j hj E
      exact Htwo ⟨iv j,iv i,fun H=>hj (iv_inj H),(tuple_v u v j).trans E,(tuple_v u v i).trans hi⟩
    have hu:∀ j,u j≠0:=by
      intro j E
      exact Htwo ⟨iu j,iv i,distinct j i,(tuple_u u v j).trans E,(tuple_v u v i).trans hi⟩
    have H:detConst (P l v u) (Q k v u)=0:=by
      change detConst (Q l u v) (P k u v)=0
      rw [rot_swap,hdet,neg_zero]
    obtain ⟨L,hL,hC,hV,hU⟩:=boundary_left l k v u hl hk hlC i hi hv hu H
    exact ⟨L,hL,hC,hU,hV⟩
/-- Bind the boundary theorem to the actual original six-coordinate
    pair (m,Delta) using real split-root norm and determinant. -/
theorem physical_boundary (d A j r s t:K)(hsum:r+s+t=0)(hpair:r*s+r*t+s*t=0)
    (hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)
    (hj0:j≠0)(h1:s-r≠0)(h2:t-r≠0)(h3:t-s≠0)
    (hAC:IsAlgebraic ℚ A)(hjC:IsAlgebraic ℚ j)(hrC:IsAlgebraic ℚ r)(hsC:IsAlgebraic ℚ s)(htC:IsAlgebraic ℚ t)
    (w:Tri A)(eta:Q A)(x:Fin 6→K)
    (he:QuadraticAlgebra.norm eta≠0)
    (hk:∀ i,qEval A (-j) eta*evalThree A j r s t w i≠0)
    (hl:∀ i,qEval A j eta*evalThree A (-j) r s t w i≠0)
    (hkC:∀ i,IsAlgebraic ℚ (qEval A (-j) eta*evalThree A j r s t w i))
    (hlC:∀ i,IsAlgebraic ℚ (qEval A j eta*evalThree A (-j) r s t w i))
    (hm:QuadraticAlgebra.norm (lambdaPoly d A eta x)=0)
    (hD:cross A (wPoly d A w eta x)=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧∀ i,x i∈L:=by
  let u:=evalThree A j r s t (inputTri A x)
  let v:=evalThree A (-j) r s t (inputTri A x)
  let k:Fin 3→K:=fun i=>qEval A (-j) eta*evalThree A j r s t w i
  let l:Fin 3→K:=fun i=>qEval A j eta*evalThree A (-j) r s t w i
  have Hp:=physical_monomials d A j r s t hsum hpair hr hs ht hj w eta x
  have Em:QuadraticAlgebra.norm (lambdaPoly d A eta x)=QuadraticAlgebra.norm eta*M u v:=Hp.1
  rw [hm] at Em
  have HM:M u v=0:=(mul_eq_zero.mp Em.symm).resolve_left he
  have HP:evalThree A j r s t (wPoly d A w eta x)=P k u v:=funext Hp.2.1
  have HQ:evalThree A (-j) r s t (wPoly d A w eta x)=Q l u v:=funext Hp.2.2
  have HD:detConst (P k u v) (Q l u v)=0:=by
    rw [←HP,←HQ]
    unfold evalThree
    rw [actual_det,hD,mul_zero]
  obtain ⟨L,hL,hC,hU,hV⟩:=boundary_complete k l u v hk hl hkC hlC HM HD
  exact ⟨L,hL,original_in_field L A j r s t (hC _ hAC) (hC _ hjC) (hC _ hrC) (hC _ hsC) (hC _ htC) hj0 h1 h2 h3 x hU hV⟩
#print axioms boundary_complete
#print axioms physical_boundary
end D5AtlasRawBoundaryFull



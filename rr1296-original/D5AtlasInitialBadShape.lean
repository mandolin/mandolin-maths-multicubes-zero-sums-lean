import D5AtlasRawSeedGuardComplete
import D5AtlasRawGeneratorDim
namespace D5AtlasInitialBadShape
open D5AtlasRawAxes D5AtlasRawInitialActual
variable {K:Type*}[Field K][CharZero K]
def E1 (Q:Fin 5→K):Prop:=Q 0+Q 1=0∧Q 2+Q 3=0
def E2 (Q:Fin 5→K):Prop:=
  (Q 0+Q 1)*(Q 1+Q 2)=0∧
  (Q 0+Q 1)*(Q 0-Q 1)+(Q 2+Q 3)*(Q 2-Q 3)=0∧
  (Q 2+Q 3)*(Q 0+Q 3)=0
def E3 (Q:Fin 5→K):Prop:=
  (Q 0+Q 1)*(Q 0-Q 1)=0∧(Q 2+Q 3)*(Q 2-Q 3)=0
def pairShape (Q:Fin 5→K):Prop:=
  (Q 1=Q 0∨Q 1= -Q 0)∧(Q 3=Q 2∨Q 3= -Q 2)
def crossShape (Q:Fin 5→K):Prop:=Q 2= -Q 1∧Q 3= -Q 0
theorem E1_pair (Q:Fin 5→K)(H:E1 Q):pairShape Q:=by
  obtain ⟨h1,h2⟩:=H
  exact ⟨Or.inr (by linear_combination h1),Or.inr (by linear_combination h2)⟩
theorem E3_pair (Q:Fin 5→K)(H:E3 Q):pairShape Q:=by
  obtain ⟨h1,h2⟩:=H
  refine ⟨?_,?_⟩
  · rcases mul_eq_zero.mp h1 with h|h
    · exact Or.inr (by linear_combination h)
    · exact Or.inl (by linear_combination -h)
  · rcases mul_eq_zero.mp h2 with h|h
    · exact Or.inr (by linear_combination h)
    · exact Or.inl (by linear_combination -h)
theorem E2_pair_or_cross (Q:Fin 5→K)(H:E2 Q):pairShape Q∨crossShape Q:=by
  obtain ⟨h1,h2,h3⟩:=H
  by_cases hU:Q 0+Q 1=0
  · apply Or.inl
    apply E3_pair
    rw [hU,zero_mul,zero_add] at h2
    exact ⟨by rw [hU,zero_mul],h2⟩
  by_cases hV:Q 2+Q 3=0
  · apply Or.inl
    apply E3_pair
    rw [hV,zero_mul,add_zero] at h2
    exact ⟨h2,by rw [hV,zero_mul]⟩
  right
  have E:Q 1+Q 2=0:=(mul_eq_zero.mp h1).resolve_left hU
  have F:Q 0+Q 3=0:=(mul_eq_zero.mp h3).resolve_left hV
  exact ⟨by linear_combination E,by linear_combination F⟩
theorem classify (Q:Fin 5→K)(h:E1 Q∨E2 Q∨E3 Q):pairShape Q∨crossShape Q:=by
  rcases h with h|h|h
  · exact Or.inl (E1_pair Q h)
  · exact E2_pair_or_cross Q h
  · exact Or.inl (E3_pair Q h)
theorem cubic_scale (Q:Fin 5→K)(s:K):cube (fun i=>s*Q i)=s^3*cube Q:=by unfold cube;ring
/-- In the nondegenerate original target order, no bad-list condition
holds at P itself. The inequalities are exactly original preprocessing:
no opposite pair and P0≠P1,P0≠P2. -/
theorem target_not_bad (P:Fin 5→K)(h01:P 0≠P 1)(h02:P 0≠P 2)
    (hOpp:∀ i j:Fin 5,i≠j→P i+P j≠0):¬(E1 P∨E2 P∨E3 P):=by
  intro H
  rcases classify P H with ⟨h,_⟩|⟨h,_⟩
  · rcases h with H|H
    · exact h01 H.symm
    · exact hOpp 0 1 (by decide) (by rw [H,add_neg_cancel])
  · exact hOpp 1 2 (by decide) (by rw [h,add_neg_cancel])
/-- Since E2/E3 use homogeneous polys, exact nonzero common scale does
not change the three forbidden locus tests. -/
theorem bad_scale (Q:Fin 5→K)(s:K)(hs:s≠0):
    (E1 (fun i=>s*Q i)∨E2 (fun i=>s*Q i)∨E3 (fun i=>s*Q i))↔(E1 Q∨E2 Q∨E3 Q):=by
  have A (x y:K):s*x+s*y=s*(x+y):=by ring
  have B (x y:K):s*x-s*y=s*(x-y):=by ring
  have C (x y:K):s*x*(s*y)=s^2*(x*y):=by ring
  simp only [E1,E2,E3,A,B,C,←mul_add,mul_eq_zero,hs,pow_ne_zero _ hs,false_or]
#print axioms E1_pair
#print axioms E2_pair_or_cross
#print axioms E3_pair
#print axioms classify
#print axioms target_not_bad
#print axioms bad_scale
end D5AtlasInitialBadShape

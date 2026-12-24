import D5RayBoxPrecision
namespace D5RayPrimitiveScale
open D5PadicSplitUnits D5RayFirstAxisRoute
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
local notation "bar" => PadicInt.toZMod (p:=p)

/-- Two integral primitive local representations of the same vector
    differ by a single unit, preserving all original coordinates.
    No independent coordinate or per-pair renormalization. -/
theorem local_primitive_scale (P Q:Fin 5→ZP)(s:KP)
    (hPQ:∀ i,(P i:KP)=s*(Q i:KP))
    (hP:∃ i,IsUnit (P i))(hQ:∃ i,IsUnit (Q i)):
    ∃ u:ZPˣ,∀ i,P i=(u:ZP)*Q i:=by
  obtain ⟨i,hi⟩:=hP
  obtain ⟨j,hj⟩:=hQ
  have Hq:‖s‖≤1:=by
    have E:=congrArg norm (hPQ j)
    rw [norm_mul,show ‖(Q j:KP)‖=1 from (PadicInt.isUnit_iff.mp hj),mul_one] at E
    exact E ▸ PadicInt.norm_le_one (P j)
  have Hp:1≤‖s‖:=by
    have E:=congrArg norm (hPQ i)
    rw [norm_mul,show ‖(P i:KP)‖=1 from (PadicInt.isUnit_iff.mp hi)] at E
    calc
      1=‖s‖*‖(Q i:KP)‖:=E
      _≤‖s‖*1:=mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _=‖s‖:=mul_one _
  let u:=PadicInt.mkUnits (le_antisymm Hq Hp)
  refine ⟨u,?_⟩
  intro k
  apply Subtype.coe_injective
  change (P k:KP)=((u:ZP):KP)*(Q k:KP)
  rw [PadicInt.mkUnits_eq]
  exact hPQ k

theorem good_primitive (P:Fin 5→ZP)(H:Good (fun i=>bar (P i))):
    ∃ i,IsUnit (P i):=by
  by_cases H0:bar (P 0)=0
  · refine ⟨2,unit_of_residue_ne_zero _ ?_⟩
    intro H2
    apply H.1
    dsimp
    rw [H0,H2,zero_add]
  · exact ⟨0,unit_of_residue_ne_zero _ H0⟩

theorem good_scale_invariant (P Q:Fin 5→ZP)(u:ZPˣ)(h:∀ i,P i=(u:ZP)*Q i)
    (H:Good (fun i=>bar (P i))):Good (fun i=>bar (Q i)):=by
  have hU:bar (u:ZP)≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit _).map bar)
  have h' (i:Fin 5):bar (P i)=bar (u:ZP)*bar (Q i):=by rw [h i,map_mul]
  have HB:bar (Q 0)+bar (Q 2)≠0:=by
    intro E
    apply H.1
    dsimp
    rw [h',h',←mul_add,E,mul_zero]
  refine ⟨HB,?_⟩
  rcases H.2 with H|H|H
  · left
    intro E
    apply H
    dsimp at E ⊢
    rw [h',h',←mul_add,E,mul_zero]
  · right;left
    intro E
    apply H
    dsimp at E ⊢
    rw [h',h',←mul_sub,E,mul_zero]
  · right;right
    intro E
    apply H
    dsimp at E ⊢
    rw [h',h',h',←mul_add,←mul_add]
    calc
      _=(bar (u:ZP))^2*((bar (Q 1)+bar (Q 4))*(bar (Q 4)+bar (Q 3))):=by ring
      _=0:=by rw [E,mul_zero]
#print axioms local_primitive_scale
#print axioms good_primitive
#print axioms good_scale_invariant
end D5RayPrimitiveScale

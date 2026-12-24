import D5RaySecondResidue
namespace D5RaySecondReady
open D5RaySecondResidue D5RayToOrdered D5ActualLocalFivePlus D5PadicSplitUnits
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
local notation "bar" => PadicInt.toZMod (p:=p)

/-- A scalar unit times all five coordinates cannot change any
    actual pair sum zero/unit or its normalized singleton ratio. -/
theorem second_scale (P Q:Fin 5→ZMod p)(u:ZMod p)(hu:u≠0)
    (h:∀ i,P i=u*Q i)(H:SecondAt P):SecondAt Q:=by
  have HU:P 0+P 2=u*(Q 0+Q 2):=by rw [h,h,←mul_add]
  have HV:P 1+P 3=u*(Q 1+Q 3):=by rw [h,h,←mul_add]
  rcases H with H|H|H
  · exact Or.inl ⟨fun E=>H.1 (by rw [HU,E,mul_zero]),fun E=>H.2 (by rw [HV,E,mul_zero])⟩
  · obtain ⟨hU,hV,hSq⟩:=H
    change P 0+P 2=0 at hU
    rw [HU] at hU
    have hU':Q 0+Q 2=0:=(mul_eq_zero.mp hU).resolve_left hu
    have hV':Q 1+Q 3≠0:=by intro E;exact hV (by rw [HV,E,mul_zero])
    have E:P 4/(P 1+P 3)=Q 4/(Q 1+Q 3):=by rw [HV,h 4,mul_div_mul_left _ _ hu]
    change RaySquare _ (P 4/(P 1+P 3)) at hSq
    rw [E] at hSq
    exact Or.inr (Or.inl ⟨hU',hV',hSq⟩)
  · obtain ⟨hU,hV,hSq⟩:=H
    change P 1+P 3=0 at hV
    rw [HV] at hV
    have hV':Q 1+Q 3=0:=(mul_eq_zero.mp hV).resolve_left hu
    have hU':Q 0+Q 2≠0:=by intro E;exact hU (by rw [HU,E,mul_zero])
    have E:P 4/(P 0+P 2)=Q 4/(Q 0+Q 2):=by rw [HU,h 4,mul_div_mul_left _ _ hu]
    change RaySquare _ (P 4/(P 0+P 2)) at hSq
    rw [E] at hSq
    exact Or.inr (Or.inr ⟨hU',hV',hSq⟩)

theorem impossible_order (d U V c Z:ZP)(hV:(V:KP)≠0)(hU0:bar U≠0)(hV0:bar V=0):
    OrderedTest (d:KP) (U:KP) (V:KP) (c:KP) (Z:KP):=by
  intro r d0 c0 z hr _ _ _ _ _ _ _ _ _
  have hR:r*V=U:=by
    apply Subtype.coe_injective
    change (r:KP)*(V:KP)=(U:KP)
    rw [hr,div_mul_cancel₀ _ hV]
  exfalso
  exact hU0 (by rw [←hR,map_mul,hV0,mul_zero])

/-- The exact final residual readiness feeds BOTH OrderedTest
    implications in the proved all-prime local seed. Even the
    impossible local reciprocal order is ruled out intrinsically. -/
theorem second_to_ordered (W:Fin 5→ZP)(d c:ZP)
    (U V Z:ZP)(hU:U=W 0+W 2)(hV:V=W 1+W 3)(hZ:Z=W 4)
    (hUn:(U:KP)≠0)(hVn:(V:KP)≠0)
    (hD:4*d= -(U^3+V^3))(hc:bar c= -4/3)(h2:(2:ZMod p)≠0)
    (H:SecondAt (fun i=>bar (W i))):
    OrderedTest (d:KP) (U:KP) (V:KP) (c:KP) (Z:KP) ∧
      OrderedTest (d:KP) (V:KP) (U:KP) (c:KP) (Z:KP):=by
  have HD:4*d= -(V^3+U^3):=by simpa [add_comm] using hD
  have HU:bar U=bar (W 0)+bar (W 2):=by rw [hU,map_add]
  have HV:bar V=bar (W 1)+bar (W 3):=by rw [hV,map_add]
  have HZ:bar Z=bar (W 4):=by rw [hZ]
  rcases H with H|H|H
  · have hU0:bar U≠0:=HU ▸ H.1
    have hV0:bar V≠0:=HV ▸ H.2
    exact ⟨ordered_of_residue d U V c Z hUn (unit_of_residue_ne_zero _ hV0) hD h2 (fun E=>(hU0 E).elim),
      ordered_of_residue d V U c Z hVn (unit_of_residue_ne_zero _ hU0) HD h2 (fun E=>(hV0 E).elim)⟩
  · obtain ⟨hU0,hV0,hSq⟩:=H
    have hU':bar U=0:=HU ▸ hU0
    have hV':bar V≠0:=HV ▸ hV0
    have hSq':RaySquare (bar c) (bar Z/bar V):=by rw [hc,HZ,HV];exact hSq
    exact ⟨ordered_of_residue d U V c Z hUn (unit_of_residue_ne_zero _ hV') hD h2 (fun _=>hSq'),
      impossible_order d V U c Z hUn hV' hU'⟩
  · obtain ⟨hU0,hV0,hSq⟩:=H
    have hU':bar U≠0:=HU ▸ hU0
    have hV':bar V=0:=HV ▸ hV0
    have hSq':RaySquare (bar c) (bar Z/bar U):=by rw [hc,HZ,HU];exact hSq
    exact ⟨impossible_order d U V c Z hVn hU' hV',
      ordered_of_residue d V U c Z hVn (unit_of_residue_ne_zero _ hU') HD h2 (fun _=>hSq')⟩

#print axioms second_scale
#print axioms impossible_order
#print axioms second_to_ordered
end D5RaySecondReady

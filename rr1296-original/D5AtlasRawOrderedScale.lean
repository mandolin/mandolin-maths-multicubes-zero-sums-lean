import D5RaySecondReady
namespace D5AtlasRawOrderedScale
open D5ActualLocalFivePlus D5RaySecondReady
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
/-- Exact invariance of the original OrderedTest under common actual
    local scale: d scales cubically; all three normalized ratios,
    the valuation parity and tested residues are literally unchanged. -/
theorem ordered_scale (d U V c Z s:KP)(hs:s≠0):
    OrderedTest (s^3*d) (s*U) (s*V) c (s*Z)↔OrderedTest d U V c Z:=by
  have h1:s*U/(s*V)=U/V:=mul_div_mul_left _ _ hs
  have h2:s^3*d/(s*V)^3=d/V^3:=by rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ hs)]
  have h3:s*Z/(s*V)=Z/V:=mul_div_mul_left _ _ hs
  unfold OrderedTest
  rw [h1,h2,h3]
/-- Apply the proved local readiness of the exact normalized witness
    to the same unnormalized target, with no replacement in the
    integer proof. This supplies both order tests simultaneously. -/
theorem raw_ordered (W:Fin 5→ZP)(d c U V Z:ZP)
    (hU:U=W 0+W 2)(hV:V=W 1+W 3)(hZ:Z=W 4)
    (hUn:(U:KP)≠0)(hVn:(V:KP)≠0)
    (hD:4*d= -(U^3+V^3))(hc:PadicInt.toZMod c= -4/3)(h2:(2:ZMod p)≠0)
    (H:D5RaySecondResidue.SecondAt (fun i=>PadicInt.toZMod (W i)))
    (s:KP)(hs:s≠0):
    OrderedTest (s^3*(d:KP)) (s*(U:KP)) (s*(V:KP)) (c:KP) (s*(Z:KP))∧
      OrderedTest (s^3*(d:KP)) (s*(V:KP)) (s*(U:KP)) (c:KP) (s*(Z:KP)):=by
  obtain ⟨H1,H2⟩:=second_to_ordered W d c U V Z hU hV hZ hUn hVn hD hc h2 H
  exact ⟨(ordered_scale _ _ _ _ _ _ hs).mpr H1,(ordered_scale _ _ _ _ _ _ hs).mpr H2⟩
#print axioms ordered_scale
#print axioms raw_ordered
end D5AtlasRawOrderedScale


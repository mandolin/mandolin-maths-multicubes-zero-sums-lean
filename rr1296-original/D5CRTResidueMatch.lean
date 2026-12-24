import D5GeneralCubicRepr
import D5CRTNormPhase
namespace D5CRTResidueMatch
open D5CubicCRTNorm
variable {R K:Type*}[CommRing R][Field K]

/-- The selected residue triple is recovered uniquely from the actual
    lifted bad-root and two complement coordinates. -/
theorem match_three (bar:R→+*K)(α r a e:R)(r₀ a₀ e₀:K)
    (hα:bar α≠0)(h3:(3:K)≠0)
    (h0:bar (r+α*a+α^2*e)=0)
    (h1:bar (r-α^2*e)=r₀-(bar α)^2*e₀)
    (h2:bar (a-α*e)=a₀-bar α*e₀)
    (hR:r₀+bar α*a₀+(bar α)^2*e₀=0):
    bar r=r₀ ∧ bar a=a₀ ∧ bar e=e₀:=by
  have hu:IsUnit (3*(bar α)^2):=isUnit_iff_ne_zero.mpr (mul_ne_zero h3 (pow_ne_zero _ hα))
  apply coords_injective (bar α) _ _ _ _ _ _ hu
  · simp only [map_add,map_mul,map_pow] at h0
    rw [h0,hR]
  · simpa only [map_sub,map_mul,map_pow] using h1
  · simpa only [map_sub,map_mul] using h2

/-- Nonzero determinant of selected real/imag residue triples survives
    actual original V inverse. -/
theorem delta_transfer (bar:R→+*K)(V r a e g b s:R)
    (a₀ e₀ b₀ s₀:K)
    (hA:bar (V*a)=a₀)(hE:bar (V*e)=e₀)
    (hB:bar b=b₀)(hS:bar s=s₀)
    (hD:e₀*b₀-s₀*a₀≠0):
    bar (e*b-s*a)≠0:=by
  intro H
  apply hD
  rw [←hA,←hE,←hB,←hS,←map_mul,←map_mul,←map_sub]
  have J:(V*e)*b-s*(V*a)=V*(e*b-s*a):=by ring
  rw [J,map_mul,H,mul_zero]

#print axioms match_three
#print axioms delta_transfer
end D5CRTResidueMatch

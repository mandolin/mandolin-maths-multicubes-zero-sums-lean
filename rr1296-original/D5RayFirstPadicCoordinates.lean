import D5RayFirstPadicActual
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace D5RayFirstPadicCoordinates
open D5RayMove D5IntegralTransfer D5PadicSplitUnits
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- All five coordinates of normalized first move are integral
    when the actual D=2J, not just the crossed sums. -/
theorem normalized_all_coordinates (x y w l z a b:ZP)
    (h2:(2:ZMod p)≠0)
    (hDn:firstD (x:KP) (y:KP) (w:KP) (l:KP) (a:KP) (b:KP)≠0)
    (hD:firstD (x:KP) (y:KP) (w:KP) (l:KP) (a:KP) (b:KP)=
      2*firstJ (x:KP) (y:KP) (w:KP) (l:KP) (a:KP) (b:KP)):
    ∃ P:Fin 5→ZP,∀ i,
      firstQ (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) (a:KP) (b:KP) i/
        firstD (x:KP) (y:KP) (w:KP) (l:KP) (a:KP) (b:KP)=(P i:KP):=by
  have h2U:IsUnit (2:ZP):=unit_of_residue_ne_zero _ (by simpa only [map_ofNat] using h2)
  let h:=divUnit a 2 h2U
  let k:=divUnit b 2 h2U
  have hh:(h:KP)=(a:KP)/2:=by
    change PadicInt.Coe.ringHom h=_
    unfold h
    rw [map_divUnit,map_ofNat]
    rfl
  have hk:(k:KP)=(b:KP)/2:=by
    change PadicInt.Coe.ringHom k=_
    unfold k
    rw [map_divUnit,map_ofNat]
    rfl
  let P:Fin 5→ZP:=![x-h,y+h,w-k,l+k,z]
  refine ⟨P,?_⟩
  intro i
  fin_cases i <;> simp [P,firstQ,hh,hk] <;> field_simp <;> ring_nf <;> first | linear_combination - (a:KP)*hD | linear_combination (a:KP)*hD | linear_combination - (b:KP)*hD | linear_combination (b:KP)*hD
#print axioms normalized_all_coordinates
end D5RayFirstPadicCoordinates

import D5SameTargetLocal
namespace D5RationalCommonLift
open D5SameTargetLocal D5ActualCommonScale D5IntegralTransfer

theorem small_residue_nonzero (p:PrimePlace)(hp:3<p.val):
    (2:ZMod p.val)≠0 ∧ (3:ZMod p.val)≠0 ∧ (4:ZMod p.val)≠0:=by
  have h2:(2:ZMod p.val)≠0:=by
    intro h
    have H:p.val∣2:=(ZMod.natCast_eq_zero_iff 2 p.val).mp h
    have :=Nat.le_of_dvd (by decide:0<2) H
    omega
  have h3:(3:ZMod p.val)≠0:=by
    intro h
    have H:p.val∣3:=(ZMod.natCast_eq_zero_iff 3 p.val).mp h
    have :=Nat.le_of_dvd (by decide:0<3) H
    omega
  refine ⟨h2,h3,?_⟩
  rw [show (4:ZMod p.val)=(2:ZMod p.val)^2 by ring]
  exact pow_ne_zero _ h2

/-- The actual integral center sums and differences provide canonical
    same-global rational d,c,U,V,Z,X,Y lift at every p>3. No extra
    local center choice and no integrality premise. -/
noncomputable def canonical (p:PrimePlace)(hp:3<p.val)(U V Z X Y:ℤ):
    CommonUV p (-((U:ℚ)^3+(V:ℚ)^3)/4) (U:ℚ) (V:ℚ) (-4/3:ℚ) (Z:ℚ) (X:ℚ) (Y:ℚ):=by
  obtain ⟨h2,h3,h4⟩:=small_residue_nonzero p hp
  let U0:ℤ_[p.val]:=U
  let V0:ℤ_[p.val]:=V
  let hu3:IsUnit (3:ℤ_[p.val]):=D5PadicSplitUnits.unit_of_residue_ne_zero _ (by rw [map_ofNat]; exact h3)
  let hu4:IsUnit (4:ℤ_[p.val]):=D5PadicSplitUnits.unit_of_residue_ne_zero _ (by rw [map_ofNat]; exact h4)
  let d0:=divUnit (-(U0^3+V0^3)) 4 hu4
  let c0:=divUnit (-4:ℤ_[p.val]) 3 hu3
  let f:ℤ_[p.val]→+*LF p:=PadicInt.Coe.ringHom
  refine ⟨d0,U0,V0,c0,Z,X,Y,?_,?_,?_,?_,?_,?_,?_⟩
  · change f d0=_
    unfold d0
    rw [map_divUnit]
    simp only [map_neg,map_add,map_pow,map_ofNat,U0,V0,map_intCast,Rat.cast_div,Rat.cast_neg,Rat.cast_add,Rat.cast_pow,Rat.cast_intCast,Rat.cast_ofNat]
  · change f (U:ℤ_[p.val])=_
    simp only [map_intCast,Rat.cast_intCast]
  · change f (V:ℤ_[p.val])=_
    simp only [map_intCast,Rat.cast_intCast]
  · change f c0=_
    unfold c0
    rw [map_divUnit]
    simp only [map_neg,map_ofNat,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat]
  · change f (Z:ℤ_[p.val])=_
    simp only [map_intCast,Rat.cast_intCast]
  · change f (X:ℤ_[p.val])=_
    simp only [map_intCast,Rat.cast_intCast]
  · change f (Y:ℤ_[p.val])=_
    simp only [map_intCast,Rat.cast_intCast]

/-- Original integer ordered five-cube zero-sum produces the precise
    rational conic with d=-(U^3+V^3)/4,c=-4/3. -/
theorem conic_from_original (a b c e z:ℤ)(h:a^3+b^3+c^3+e^3+z^3=0):
    let U:ℚ:=(a:ℚ)+(b:ℚ)
    let V:ℚ:=(c:ℚ)+(e:ℚ)
    let X:ℚ:=(a:ℚ)-(b:ℚ)
    let Y:ℚ:=(c:ℚ)-(e:ℚ)
    let Z:ℚ:=z
    let d:= -(U^3+V^3)/4
    V*Y^2+U*X^2=(-4/3:ℚ)*(Z^3-d):=by
  have H:(a:ℚ)^3+(b:ℚ)^3+(c:ℚ)^3+(e:ℚ)^3+(z:ℚ)^3=0:=by exact_mod_cast h
  dsimp only
  linear_combination (4/3:ℚ)*H

#print axioms canonical
#print axioms conic_from_original
end D5RationalCommonLift

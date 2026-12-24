import RR1296D4B2Actual137StartResidues
namespace RR1296D4B2Actual137GeometryInput
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualProjective AtlasD6UniversalStart AtlasD6ActualIntegerAllInputs RR1296D4B2Actual137StartResidues RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualFourPointRecovery
set_option maxHeartbeats 900000
lemma actual_start_geometry_input (p:ℕ)[Fact p.Prime](s:Start ℤ)(lam:ZMod p)(hlam:lam≠0)
 (resU resI:ZMod p)(resX resY resZ:Fin 4→ZMod p)
 (Hb:(s.b:ZMod p)=lam)(Hbu:(s.bU:ZMod p)=lam*resU)(Hbi:(s.bI:ZMod p)=lam*resI)
 (HP:∀j,((s.pts.x j).num:ZMod p)=lam*resX j ∧ ((s.pts.y j).num:ZMod p)=lam*resY j ∧ ((s.pts.z j).num:ZMod p)=lam*resZ j)
 (u0 i0:ℤ)(hu:(u0:ZMod p)=resU)(hi:(i0:ZMod p)=resI)
 (x4 y4:Fin 4→ℤ)
 (hz:∀j,((band j:ℤ):ZMod p)*resZ j≠0)
 (hX:∀j,(x4 j:ZMod p)*(((band j:ℤ):ZMod p)*resZ j)=resX j)
 (hY:∀j,(y4 j:ZMod p)*(((band j:ℤ):ZMod p)*resZ j)=resY j):
 (s.b:ZMod p)≠0 ∧ (u0:ZMod p)*(s.b:ZMod p)=(s.bU:ZMod p) ∧ (i0:ZMod p)*(s.b:ZMod p)=(s.bI:ZMod p)∧
 (∀j,(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod p)≠0) ∧
 (∀j,(x4 j:ZMod p)*(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod p)=((s.pts.x j).num:ZMod p))∧
 (∀j,(y4 j:ZMod p)*(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod p)=((s.pts.y j).num:ZMod p)):=by
 refine ⟨Hb.symm ▸ hlam,?_,?_,?_,?_,?_⟩
 · rw [hu,Hb,Hbu,mul_comm]
 · rw [hi,Hb,Hbi,mul_comm]
 · intro j
   rw [Int.cast_mul,(HP j).2.2]
   rw [show ((band j:ℤ):ZMod p)*(lam*resZ j)=lam*(((band j:ℤ):ZMod p)*resZ j) by ring]
   exact mul_ne_zero hlam (hz j)
 · intro j
   rw [Int.cast_mul,(HP j).1,(HP j).2.2]
   calc
    _=lam*((x4 j:ZMod p)*(((band j:ℤ):ZMod p)*resZ j)):=by ring
    _=lam*resX j:=by rw [hX]
 · intro j
   rw [Int.cast_mul,(HP j).2.1,(HP j).2.2]
   calc
    _=lam*((y4 j:ZMod p)*(((band j:ℤ):ZMod p)*resZ j)):=by ring
    _=lam*resY j:=by rw [hY]
#print axioms actual_start_geometry_input
end RR1296D4B2Actual137GeometryInput

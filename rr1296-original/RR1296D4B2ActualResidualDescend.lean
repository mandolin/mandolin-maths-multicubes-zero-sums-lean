import RR1296D4B2ActualStartInitialNorm
namespace RR1296D4B2ActualResidualDescend
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
set_option maxHeartbeats 800000
lemma pol_cast {K:Type*}[Field K][CharZero K](d:Fin 364→ℤ){n:Nat}(a:Fin n→Port (Fin 364) ℤ):
 (pol (Int.castRingHom ℚ) d a).map (Rat.castHom K)=pol (Int.castRingHom K) d a:=by
 ext k
 rw [pol,Polynomial.coeff_map,polyOf_coeff,pol,polyOf_coeff]
 split_ifs with h
 · simp [Function.comp_apply,value,map_div₀]
 · simp
lemma norm3_cast {K:Type*}[Field K][CharZero K](A B C0:ℚ[X]):
 (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P A B C0).map (Rat.castHom K)=
 GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (A.map (Rat.castHom K)) (B.map (Rat.castHom K)) (C0.map (Rat.castHom K)):=by
 simp [GammaActualActiveFloor.norm3,GammaActualLowerTerminal.P]
lemma residual_descend {K:Type*}[Field K][CharZero K](d:Fin 364→ℤ)(q:ℤ)(A:Fin 12→Port (Fin 364) ℤ)(B:Fin 10→Port (Fin 364) ℤ)(C0:Fin 8→Port (Fin 364) ℤ){h l m:Nat}(st:Stage ℤ h l m)
 (hr:residual (Int.castRingHom K) d q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol (Int.castRingHom K) d A) (pol (Int.castRingHom K) d B) (pol (Int.castRingHom K) d C0)) st):
 residual (Int.castRingHom ℚ) d q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol (Int.castRingHom ℚ) d A) (pol (Int.castRingHom ℚ) d B) (pol (Int.castRingHom ℚ) d C0)) st := by
 unfold D6Tag1PhysicalOrchestration.residual at *
 apply Polynomial.map_injective (Rat.castHom K) (Rat.castHom K).injective
 simp only [norm3_cast,pol_cast,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
 simpa using hr
#print axioms residual_descend
end RR1296D4B2ActualResidualDescend

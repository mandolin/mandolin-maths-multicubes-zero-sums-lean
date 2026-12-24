import RR1296D4B2ActualGeometrySectionRoots
import RR1296D4B2ActualStartNormQ
namespace RR1296D4B2ActualNeutralNormModq
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6Tag1PhysicalOrchestration
set_option maxHeartbeats 1000000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
abbrev PT:=Port (Fin 364) ℤ
noncomputable def numPoly {n:Nat}(A:Fin n→PT):ℤ[X]:=∑ i,C (A i).num*X^i.val
lemma numPoly_map {K:Type*}[Field K](φ:ℤ→+*K){n:Nat}(A:Fin n→PT):
 (numPoly A).map φ=pol φ one A:=by
 unfold numPoly
 change (Polynomial.mapRingHom φ) (∑ i,C (A i).num*X^i.val)=pol φ one A
 rw [map_sum]
 simp [pol,polyOf,value,m,Polynomial.map_mul,Polynomial.map_pow]
lemma norm3_map {K:Type*}[Field K](φ:ℤ→+*K)(A B C0:ℤ[X]):
 (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P A B C0).map φ=GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (A.map φ) (B.map φ) (C0.map φ):=by
 simp [GammaActualActiveFloor.norm3,GammaActualLowerTerminal.P]
lemma neutral_residual_modq (p:ℕ)[Fact p.Prime](q:ℤ){h l m:Nat}(st:Stage ℤ h l m)(A:Fin 12→PT)(B:Fin 10→PT)(C0:Fin 8→PT)
 (hR:let φ:=Int.castRingHom ℚ;residual φ one q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one A) (pol φ one B) (pol φ one C0)) st):
 let φ:=Int.castRingHom (ZMod p)
 residual φ one q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one A) (pol φ one B) (pol φ one C0)) st:=by
 dsimp only at hR ⊢
 unfold D6Tag1PhysicalOrchestration.residual at hR ⊢
 have H:GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (numPoly A) (numPoly B) (numPoly C0)=numPoly st.H*numPoly st.G+C q*numPoly st.err:=by
  apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective)
  simp only [norm3_map,numPoly_map,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  exact hR
 have Hq:=congrArg (Polynomial.map (Int.castRingHom (ZMod p))) H
 simp only [norm3_map,numPoly_map,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at Hq
 exact Hq
#print axioms neutral_residual_modq
end RR1296D4B2ActualNeutralNormModq

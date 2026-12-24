import RR1296D4B2ActualStartProjectionGeometry
import RR1296D4B2ActualNeutralNormModq
import RR1296D4B2ActualStageRawLocality
namespace RR1296D4B2ActualStartNineGRoots
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualNeutralNormModq RR1296D4B2ActualGeometrySectionRoots RR1296D4B2ActualStageRawLocality
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_nine_G_roots (p:ℕ)[Fact p.Prime](s:Start ℤ)(hqs:s.q=p)
 (hN:residual φ one s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one (aPack s one)) (pol φ one (bPack s one)) (pol φ one (cPack s one))) (S4 s one))
 (x z:Fin 9→ZMod p)
 (hP:∀j,(z j)^3=GammaActualLowerTerminal.P.eval (x j))
 (hSec:let ψ:=Int.castRingHom (ZMod p);∀j,(pol ψ one (aPack s one)).eval (x j)+(pol ψ one (bPack s one)).eval (x j)*z j+(pol ψ one (cPack s one)).eval (x j)*(z j)^2=0)
 (hH:∀j,(pol (Int.castRingHom (ZMod p)) one (S4 s one).H).eval (x j)≠0):
 ∀j,(pol (Int.castRingHom (ZMod p)) one (g4 s one)).eval (x j)=0:=by
 have hN0:=hN
 rw [hqs] at hN0
 have H:=neutral_residual_modq p (p:ℤ) (S4 s one) (aPack s one) (bPack s one) (cPack s one) hN0
 intro j
 rw [←stageG_eq_g4 s one]
 exact (actual_modq_stage_geometry_roots p (S4 s one) (aPack s one) (bPack s one) (cPack s one) (x j) (z j) H (hP j) (hSec j) (hH j)).1
#print axioms actual_start_nine_G_roots
end RR1296D4B2ActualStartNineGRoots

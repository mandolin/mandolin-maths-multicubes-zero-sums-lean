import RR1296D4B2ActualStageRawLocality
import D6CleanActualInitialResidual
namespace RR1296D4B2ActualStartInitialNorm
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6StartupErrorPorts AtlasD6ActualStartupLift
set_option maxHeartbeats 2500000
lemma actual_start_initial_norm {K:Type*}[Field K][CharZero K](φ:ℤ→+*K)(s:Start ℤ)(d:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)
 (h137:d 137=s.raw 137*s.b+s.raw 138*s.q)(h139:d 139=s.raw 139+s.raw 140*s.q)
 (hU:s.bU^3-2*s.b^3=s.q*s.eU)(hI:s.bI^2+s.b^2=s.q*s.eI)
 (u0 i0 w:K)(hu:u0^3=2)(hi:i0^2= -1)(hw:w^3=1)(hw':w≠1):
 residual φ d s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d (aPack s d)) (pol φ d (bPack s d)) (pol φ d (cPack s d))) (S0 s d):=by
 have he:=error_ports φ d s.raw hd s.q s.b s.bU s.bI s.eU s.eI h137 h139 hU hI
 have hl:=lift_read φ d hd (u s d) (ii s d) (pConst s.q) (eu s d) (ei s d) (aa s d) he.1 he.2
 exact initialStage_same_raw_residual φ d s.raw hd s.q s.b s.bU s.bI s.pts (g0 s d) (E0 s d)
  (value φ d (eu s d)) (value φ d (ei s d)) u0 i0 w
  (by simpa only [value_const,eu] using he.1) (by simpa only [value_const,ei] using he.2) hu hi hw hw' hl.1 (by simpa only [value_const,g0,E0,aa,u,ii,Function.comp_def] using hl.2)
#print axioms actual_start_initial_norm
end RR1296D4B2ActualStartInitialNorm

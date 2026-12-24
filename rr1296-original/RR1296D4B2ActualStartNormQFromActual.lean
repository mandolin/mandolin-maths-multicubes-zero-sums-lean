import RR1296D4B2ActualStartFourSession
import RR1296D4B2ActualStartSupportRootRecovery
import RR1296D4B2ActualStartNormQ
namespace RR1296D4B2ActualStartNormQFromActual
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualIntegerAllInputs RR1296D4B2ActualStartFourSession RR1296D4B2ActualStartSupportRootRecovery RR1296D4B2ActualStartNormQ RR1296D4B2ActualStartSourceLaws RR1296D4B2ActualStartDbankNeutral
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_normQ_from_actual (s:Start ℤ)(hs:mapStart φ s=Qstart s.raw)(hB:dbank s one=one)(hDp:dpFull s one=one):
 residual φ one s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one (aPack s one)) (pol φ one (bPack s one)) (pol φ one (cPack s one))) (S4 s one):=by
 let K:=AlgebraicClosure ℚ
 obtain ⟨u0,hu⟩:=IsAlgClosed.exists_pow_nat_eq (2:K) (n:=3) (by decide)
 obtain ⟨i0,hi⟩:=IsAlgClosed.exists_pow_nat_eq (-1:K) (n:=2) (by decide)
 obtain ⟨w,hw⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K 3
 have Hsession:=actual_start_four_session (Int.castRingHom K) s hs hB
 obtain ⟨h137,h139,h181⟩:=actual_start_dbank_early_roots s hB
 obtain ⟨hU,hI⟩:=actual_start_scalar_laws s hs
 have Hsupport:=actual_support_root_recovery s hB hDp
 exact actual_start_normQ s one (fun _=>by simp) Hsession h137.symm h139.symm h181.symm hU hI (fun j=>(Hsupport j).symm) u0 i0 w hu hi hw.pow_eq_one (hw.ne_one (by decide))
#print axioms actual_start_normQ_from_actual
end RR1296D4B2ActualStartNormQFromActual

import RR1296D4B2ActualStartKernelGeometry
import RR1296D4B2ActualStartH4RawLocality
import RR1296D4B2ActualDpFullNeutral
import RR1296D4B2ActualStartNormQFromActual
namespace RR1296D4B2ActualStartSupportGeometry
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualIntegerAllInputs RR1296D4B2ActualDpFullNeutral RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualStartPreservation RR1296D4B2ActualG4RawLocality RR1296D4B2ActualStartH4RawLocality RR1296D4B2ActualStartNormQFromActual
set_option maxHeartbeats 1300000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_support_geometry (p:ℕ)[Fact p.Prime](s:Start ℤ)(hqs:s.q=p)(hs:mapStart φ s=Qstart s.raw)(hB:dbank s one=one)
 (hSup:∀j:Fin 4,((sup s j one).num:ZMod p)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<207→w k=s.raw k)∧
 (let t:Start ℤ:={s with raw:=w}
 mapStart φ t=Qstart w ∧ dbank t one=one ∧ dpFull t one=one ∧
 aa t one=aa s one ∧ aPack t one=aPack s one ∧ bPack t one=bPack s one ∧ cPack t one=cPack s one ∧ g4 t one=g4 s one ∧
 (S4 t one).H=(S4 s one).H ∧ residual φ one t.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one (aPack t one)) (pol φ one (bPack t one)) (pol φ one (cPack t one))) (S4 t one)):=by
 obtain ⟨w,hp,hDp⟩:=same_raw_dpFull s p hqs hB hSup
 have HB:dbank {s with raw:=w} one=one:=(dbank_agree207 s w one hp).trans hB
 have Hs:=Start_update_prefix137 s w hs (fun k hk=>hp k (by omega))
 have HA:= (all_early_inputs_agree207 s w one hp).2.2
 obtain ⟨H1,H2,H3⟩:=packs_agree207 s w one hp
 have HG:=g4_agree207 s w one hp
 have HH:=H4_agree175 s w one (fun k hk=>hp k (by omega))
 exact ⟨w,hp,Hs,HB,hDp,HA,H1,H2,H3,HG,HH,actual_start_normQ_from_actual _ Hs HB hDp⟩
#print axioms actual_start_support_geometry
end RR1296D4B2ActualStartSupportGeometry

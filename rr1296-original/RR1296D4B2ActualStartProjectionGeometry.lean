import RR1296D4B2ActualD0GeometryGuard
import RR1296D4B2ActualStartSupportGeometry
namespace RR1296D4B2ActualStartProjectionGeometry
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualIntegerAllInputs RR1296D4B2ActualStartD0Reverse RR1296D4B2ActualStartProjNeutral RR1296D4B2ActualD0GeometryGuard RR1296D4B2ActualG4RawLocality RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualStartPreservation RR1296D4B2ActualStartH4RawLocality
set_option maxHeartbeats 1300000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_projection_geometry (q:ℕ)[Fact q.Prime](s:Start ℤ)(hq:s.q=q)(hs:mapStart φ s=Qstart s.raw)(hB:dbank s one=one)(hDp:dpFull s one=one)
 (hl:((lead215 (g4 s one)).num:ZMod q)≠0)
 (x:Fin 9→ZMod q)(hx:Function.Injective x)
 (hG:∀j,(pol (Int.castRingHom (ZMod q)) one (g4 s one)).eval (x j)=0)
 (hR:∀j,((pol (Int.castRingHom (ZMod q)) one (bPack s one))^2-
 pol (Int.castRingHom (ZMod q)) one (aPack s one)*pol (Int.castRingHom (ZMod q)) one (cPack s one)).eval (x j)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<215→w k=s.raw k)∧
 (let t:Start ℤ:={s with raw:=w}
 mapStart φ t=Qstart w ∧ dbank t one=one ∧ dpFull t one=one ∧
 w 215*(lead215 (g4 t one)).num+w 216*s.q=1∧w 217+w 218*s.q=1∧
 w 228*(proj t one).num+w 229*s.q=1∧w 230+w 231*s.q=1∧
 aPack t one=aPack s one∧bPack t one=bPack s one∧cPack t one=cPack s one∧g4 t one=g4 s one ∧ (S4 t one).H=(S4 s one).H):=by
 obtain ⟨D,hD⟩:=actual_D0_residue_supply s q hl
 obtain ⟨v,hv,hDv,h215,h217,_,_⟩:=actual_start_D0_reverse s q hq hDp D hl hD
 let t:Start ℤ:={s with raw:=v}
 have HG:g4 t one=g4 s one:=g4_agree207 s v one (fun k hk=>hv k (by omega))
 obtain ⟨HA,HB,HC⟩:=packs_agree207 s v one (fun k hk=>hv k (by omega))
 have hGv:∀j,(pol (Int.castRingHom (ZMod q)) one (g4 t one)).eval (x j)=0:=by rw [HG];exact hG
 have hRv:∀j,((pol (Int.castRingHom (ZMod q)) one (bPack t one))^2-pol (Int.castRingHom (ZMod q)) one (aPack t one)*pol (Int.castRingHom (ZMod q)) one (cPack t one)).eval (x j)≠0:=by
  change ∀j,((pol (Int.castRingHom (ZMod q)) one (bPack {s with raw:=v} one))^2-pol (Int.castRingHom (ZMod q)) one (aPack {s with raw:=v} one)*pol (Int.castRingHom (ZMod q)) one (cPack {s with raw:=v} one)).eval (x j)≠0
  rw [HA,HB,HC];exact hR
 have Hproj:=D0_geometry_guard t q hq h215 h217 x hx hGv hRv
 obtain ⟨w,hw,hDw,H215,H217,H228,H230⟩:=actual_start_proj_neutral t q hq hDv h215 h217 Hproj
 have HP(k:Fin 364)(hk:k.val<215):w k=s.raw k:=(hw k (by omega)).trans (hv k hk)
 have Hstart:=Start_update_prefix137 s w hs (fun k hk=>HP k (by omega))
 have Hbank:dbank {s with raw:=w} one=one:=(dbank_agree207 s w one (fun k hk=>HP k (by omega))).trans hB
 obtain ⟨H1,H2,H3⟩:=packs_agree207 s w one (fun k hk=>HP k (by omega))
 exact ⟨w,HP,Hstart,Hbank,hDw,H215,H217,H228,H230,H1,H2,H3,g4_agree207 s w one (fun k hk=>HP k (by omega)),H4_agree175 s w one (fun k hk=>HP k (by omega))⟩
#print axioms actual_start_projection_geometry
end RR1296D4B2ActualStartProjectionGeometry

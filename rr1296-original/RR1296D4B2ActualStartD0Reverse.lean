import RR1296D4B2ActualG4RawLocality
import RR1296D4B2ActualDpFullRawLocality
import RR1296D4B2ActualD0Reverse
namespace RR1296D4B2ActualStartD0Reverse
open D6FormalActualPorts D6PhysicalActualELiteral AtlasD6UniversalStart AtlasD6UniversalBank RR1296D4B2ActualG4RawLocality RR1296D4B2ActualDpFullRawLocality RR1296D4B2ActualD0Reverse
set_option maxHeartbeats 1500000
lemma actual_start_D0_reverse (s:Start ℤ)(q:ℕ)[Fact q.Prime](hq:s.q=q)(hDp:dpFull s (fun _=>1)=fun _=>1)(D:Fin 9→ℤ)
 (hl:((lead215 (g4 s (fun _=>1))).num:ZMod q)≠0)
 (hc:∀k:Fin 9,(D k:ZMod q)*((g4 s (fun _=>1) 9).num:ZMod q)=((g4 s (fun _=>1) ⟨k.val,by omega⟩).num:ZMod q)):
 ∃w:Fin 364→ℤ,(∀k,k.val<215→w k=s.raw k) ∧ dpFull {s with raw:=w} (fun _=>1)=(fun _=>1)∧
 w 215*(lead215 (g4 {s with raw:=w} (fun _=>1))).num+w 216*s.q=1 ∧ w 217+w 218*s.q=1 ∧
 (∀k:Fin 9,(D0Tape (fun _=>1) w s.q (g4 {s with raw:=w} (fun _=>1)) ⟨k.val,by omega⟩).num=D k)∧
 (D0Tape (fun _=>1) w s.q (g4 {s with raw:=w} (fun _=>1)) 9).num=1:=by
 obtain ⟨w,hp,h215,h217,HD,ht⟩:=actual215_217_D0_reverse s.raw q (g4 s (fun _=>1)) D hl hc
 have HG:=g4_agree207 s w (fun _=>1) (fun k hk=>hp k (by omega))
 have HB:=dpFull_agree215 s w (fun _=>1) hp
 refine ⟨w,hp,HB.trans hDp,?_,?_,?_,?_⟩
 · rw [HG]
   exact (congrArg (fun Q:ℤ=>w 215*(lead215 (g4 s (fun _=>1))).num+w 216*Q=1) hq).mpr h215
 · exact (congrArg (fun Q:ℤ=>w 217+w 218*Q=1) hq).mpr h217
 · intro k;rw [HG]
   exact (congrArg (fun Q:ℤ=>(D0Tape (fun _=>1) w Q (g4 s (fun _=>1)) ⟨k.val,by omega⟩).num=D k) hq).mpr (HD k)
 · rw [HG]
   exact (congrArg (fun Q:ℤ=>(D0Tape (fun _=>1) w Q (g4 s (fun _=>1)) 9).num=1) hq).mpr ht
lemma actual_D0_residue_supply (s:Start ℤ)(q:ℕ)[Fact q.Prime](hl:((lead215 (g4 s (fun _=>1))).num:ZMod q)≠0):
 ∃D:Fin 9→ℤ,∀k:Fin 9,(D k:ZMod q)*((g4 s (fun _=>1) 9).num:ZMod q)=((g4 s (fun _=>1) ⟨k.val,by omega⟩).num:ZMod q):=by
 have hG:((g4 s (fun _=>1) 9).num:ZMod q)≠0:=by
  intro H;apply hl;simpa [lead215,pMul,pConst,Int.cast_mul,H]
 have H (k:Fin 9):∃z:ℤ,(z:ZMod q)=((g4 s (fun _=>1) ⟨k.val,by omega⟩).num:ZMod q)/((g4 s (fun _=>1) 9).num:ZMod q):=
  ZMod.intCast_surjective _
 choose D hD using H
 refine ⟨D,?_⟩
 intro k;rw [hD,div_mul_cancel₀ _ hG]
#print axioms actual_D0_residue_supply
#print axioms actual_start_D0_reverse
end RR1296D4B2ActualStartD0Reverse


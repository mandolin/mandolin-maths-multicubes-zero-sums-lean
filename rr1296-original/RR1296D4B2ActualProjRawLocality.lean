import RR1296D4B2ActualG4RawLocality
import RR1296D4B2ActualLateRawLocality
namespace RR1296D4B2ActualProjRawLocality
open D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6LiteralTapes D6LiteralAdjMV AtlasD6UniversalStart AtlasD6UniversalBank RR1296D4B2ActualLateCenterPatch RR1296D4B2ActualG4RawLocality
set_option maxHeartbeats 1000000
lemma lowerLead_agree228 (d raw w:Fin 364→ℤ)(G:Fin 10→PT)(h:∀k,k.val<228→w k=raw k):
 lowerLeadInv d w (lead215 G)=lowerLeadInv d raw (lead215 G):=by simp only [lowerLeadInv,h 215 (by decide),h 216 (by decide)]
lemma D0_agree228 (d raw w:Fin 364→ℤ)(q:ℤ)(G:Fin 10→PT)(h:∀k,k.val<228→w k=raw k):
 D0Tape d w q G=D0Tape d raw q G:=by
 unfold D0Tape;congr 1;funext k
 unfold pair217 lowerD0Center
 rw [lowerLead_agree228 d raw w G h,h 217 (by decide),h 218 (by decide),h ⟨219+k.val,by omega⟩ (by simp;omega)]
lemma proj_agree228 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<228→w k=s.raw k):proj {s with raw:=w} d=proj s d:=by
 have H0:=g4_agree207 s w d (fun k hk=>h k (by omega))
 obtain ⟨HA,HB,HC⟩:=packs_agree207 s w d (fun k hk=>h k (by omega))
 unfold proj
 rw [H0,HA,HB,HC]
 change (actualSupportD d 8 (padded (List.ofFn (D0Tape d w s.q (g4 s d)))) (List.ofFn (projectionR d (aPack s d) (bPack s d) (cPack s d)))).1=_
 rw [D0_agree228 d s.raw w s.q (g4 s d) h]
#print axioms proj_agree228
end RR1296D4B2ActualProjRawLocality

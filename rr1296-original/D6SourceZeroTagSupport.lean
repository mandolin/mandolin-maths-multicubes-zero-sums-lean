import D6SourceZeroTagVFold
import D6SourceGeneralLabelBank
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6StageMap AtlasD6UniversalStage AtlasD6SupportBankMap AtlasD6LateDMap D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6Tag1PhysicalOrchestration GammaActualAllFixedNat D6LiteralTapes D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)
local notation "PA" => Port (Fin 364) A
noncomputable section
def zeroH0 (d:Fin 364→A):=(zeroStage0 s d).H
def zeroH1 (d:Fin 364→A):=removeH d (zeroH0 s d) (dX s d 0)
def zeroH2 (d:Fin 364→A):=removeH d (zeroH1 s d) (dX s d 1)
def zeroH3 (d:Fin 364→A):=removeH d (zeroH2 s d) (dX s d 2)
lemma zeroH0_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroH0 s d=zeroH0 (mapStart f s) (f∘d):=by funext k; change portMap f (pConst (1:A))=pConst (1:B); rw [const_map,map_one]
lemma zeroH1_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroH1 s d=zeroH1 (mapStart f s) (f∘d):=by
 funext k
 unfold zeroH1
 change portMap f (removeH d (zeroH0 s d) (dX s d 0) k)=_
 have H:=removeH_map (n:=3) f d (zeroH0 s d) (dX s d 0) k
 have HD:(portMap f∘dX s d 0:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 0:=map_dX s f d 0
 rw [zeroH0_map s f,HD] at H
 exact H
lemma zeroH2_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroH2 s d=zeroH2 (mapStart f s) (f∘d):=by
 funext k
 unfold zeroH2
 change portMap f (removeH d (zeroH1 s d) (dX s d 1) k)=_
 have H:=removeH_map (n:=3) f d (zeroH1 s d) (dX s d 1) k
 have HD:(portMap f∘dX s d 1:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 1:=map_dX s f d 1
 rw [zeroH1_map s f,HD] at H
 exact H
lemma zeroH3_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroH3 s d=zeroH3 (mapStart f s) (f∘d):=by
 funext k
 unfold zeroH3
 change portMap f (removeH d (zeroH2 s d) (dX s d 2) k)=_
 have H:=removeH_map (n:=6) f d (zeroH2 s d) (dX s d 2) k
 have HD:(portMap f∘dX s d 2:Fin 7→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 2:=map_dX s f d 2
 rw [zeroH2_map s f,HD] at H
 exact H
def zeroSup (j:Fin 4)(d:Fin 364→A):PA:=
 ![(actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (zeroH0 s d))).1,
   (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (zeroH1 s d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (zeroH2 s d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (zeroH3 s d))).1] j
lemma zeroSup_map (f:A→+*B)(d:Fin 364→A)(j:Fin 4):
 portMap f (zeroSup s j d)=zeroSup (mapStart f s) j (f∘d):=by
 fin_cases j
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (zeroH0 s d))).1=_
   rw [support_map,List.map_ofFn,AtlasD6UniversalStart.map_pad,zeroH0_map s f];rfl
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (zeroH1 s d))).1=_
   rw [support_map,List.map_ofFn,AtlasD6UniversalStart.map_pad,zeroH1_map s f];rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (zeroH2 s d))).1=_
   rw [support_map,List.map_ofFn,AtlasD6UniversalStart.map_pad,zeroH2_map s f];rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (zeroH3 s d))).1=_
   rw [support_map,List.map_ofFn,AtlasD6UniversalStart.map_pad,zeroH3_map s f];rfl
def zeroAllSupport (base:Fin 364→A)(i:Fin 364):A:=
 if i=207 then s.raw 207*(zeroSup s 0 (dbank s base)).num+s.raw 208*s.q else
 if i=209 then s.raw 209*(zeroSup s 1 (dbank s base)).num+s.raw 210*s.q else
 if i=211 then s.raw 211*(zeroSup s 2 (dbank s base)).num+s.raw 212*s.q else
 if i=213 then s.raw 213*(zeroSup s 3 (dbank s base)).num+s.raw 214*s.q else base i
lemma zeroAllSupport_map (f:A→+*B)(base:Fin 364→A):f∘zeroAllSupport s base=zeroAllSupport (mapStart f s) (f∘base):=by
 have hs (j:Fin 4):f (zeroSup s j (dbank s base)).num=(zeroSup (mapStart f s) j (dbank (mapStart f s) (f∘base))).num:=by
   have h:=congrArg Port.num (zeroSup_map s f (dbank s base) j)
   rw [map_dbank] at h
   exact h
 funext i
 unfold zeroAllSupport Function.comp
 split_ifs <;> simp [*,hs,mapStart] <;> rfl
def zeroDpFull (base:Fin 364→A):Fin 364→A:=dbank s (zeroAllSupport s base)
lemma zeroDpFull_map (f:A→+*B)(base:Fin 364→A):f∘zeroDpFull s base=zeroDpFull (mapStart f s) (f∘base):=by
 unfold zeroDpFull;rw [map_dbank,zeroAllSupport_map s f]
#print axioms zeroDpFull_map
end
end AtlasD6SourceLabel


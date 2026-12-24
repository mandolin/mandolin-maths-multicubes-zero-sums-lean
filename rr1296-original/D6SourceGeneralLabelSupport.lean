import D6SourceGeneralLabelStart
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6StageMap AtlasD6UniversalStage AtlasD6SupportBankMap AtlasD6LateDMap D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6Tag1PhysicalOrchestration GammaActualAllFixedNat D6LiteralTapes D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
local notation "PA" => Port (Fin 364) A
noncomputable section
def labelH0 (d:Fin 364→A):=(labelStage0 s x T L d).H
def labelH1 (d:Fin 364→A):=removeH d (labelH0 s x T L d) (dX s d 0)
def labelH2 (d:Fin 364→A):=removeH d (labelH1 s x T L d) (dX s d 1)
def labelH3 (d:Fin 364→A):=removeH d (labelH2 s x T L d) (dX s d 2)
lemma labelH0_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelH0 s x T L d=labelH0 (mapStart f s) x T L (f∘d):=congrArg Stage.H (labelStage0_map s x T L f hf d)
lemma labelH1_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelH1 s x T L d=labelH1 (mapStart f s) x T L (f∘d):=by
 funext k
 unfold labelH1
 change portMap f (removeH d (labelH0 s x T L d) (dX s d 0) k)=_
 have H:=removeH_map (n:=3) f d (labelH0 s x T L d) (dX s d 0) k
 have HD:(portMap f∘dX s d 0:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 0:=map_dX s f d 0
 rw [labelH0_map s x T L f hf,HD] at H
 exact H
lemma labelH2_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelH2 s x T L d=labelH2 (mapStart f s) x T L (f∘d):=by
 funext k
 unfold labelH2
 change portMap f (removeH d (labelH1 s x T L d) (dX s d 1) k)=_
 have H:=removeH_map (n:=3) f d (labelH1 s x T L d) (dX s d 1) k
 have HD:(portMap f∘dX s d 1:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 1:=map_dX s f d 1
 rw [labelH1_map s x T L f hf,HD] at H
 exact H
lemma labelH3_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelH3 s x T L d=labelH3 (mapStart f s) x T L (f∘d):=by
 funext k
 unfold labelH3
 change portMap f (removeH d (labelH2 s x T L d) (dX s d 2) k)=_
 have H:=removeH_map (n:=6) f d (labelH2 s x T L d) (dX s d 2) k
 have HD:(portMap f∘dX s d 2:Fin 7→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 2:=map_dX s f d 2
 rw [labelH2_map s x T L f hf,HD] at H
 exact H
def labelSup (j:Fin 4)(d:Fin 364→A):PA:=
 ![(actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (labelH0 s x T L d))).1,
   (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (labelH1 s x T L d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (labelH2 s x T L d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (labelH3 s x T L d))).1] j
lemma labelSup_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A)(j:Fin 4):
 portMap f (labelSup s x T L j d)=labelSup (mapStart f s) x T L j (f∘d):=by
 fin_cases j
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (labelH0 s x T L d))).1=_
   rw [support_map,List.map_ofFn,AtlasD6UniversalStart.map_pad,labelH0_map s x T L f hf];rfl
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (labelH1 s x T L d))).1=_
   rw [support_map,List.map_ofFn,AtlasD6UniversalStart.map_pad,labelH1_map s x T L f hf];rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (labelH2 s x T L d))).1=_
   rw [support_map,List.map_ofFn,AtlasD6UniversalStart.map_pad,labelH2_map s x T L f hf];rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (labelH3 s x T L d))).1=_
   rw [support_map,List.map_ofFn,AtlasD6UniversalStart.map_pad,labelH3_map s x T L f hf];rfl
def labelAllSupport (base:Fin 364→A)(i:Fin 364):A:=
 if i=207 then s.raw 207*(labelSup s x T L 0 (dbank s base)).num+s.raw 208*s.q else
 if i=209 then s.raw 209*(labelSup s x T L 1 (dbank s base)).num+s.raw 210*s.q else
 if i=211 then s.raw 211*(labelSup s x T L 2 (dbank s base)).num+s.raw 212*s.q else
 if i=213 then s.raw 213*(labelSup s x T L 3 (dbank s base)).num+s.raw 214*s.q else base i
lemma labelAllSupport_map (f:A→+*B)(hf:ScalarReflect f)(base:Fin 364→A):f∘labelAllSupport s x T L base=labelAllSupport (mapStart f s) x T L (f∘base):=by
 have hs (j:Fin 4):f (labelSup s x T L j (dbank s base)).num=(labelSup (mapStart f s) x T L j (dbank (mapStart f s) (f∘base))).num:=by
   have h:=congrArg Port.num (labelSup_map s x T L f hf (dbank s base) j)
   rw [map_dbank] at h
   exact h
 funext i
 unfold labelAllSupport Function.comp
 split_ifs <;> simp [*,hs,mapStart] <;> rfl
def labelDpFull (base:Fin 364→A):Fin 364→A:=dbank s (labelAllSupport s x T L base)
lemma labelDpFull_map (f:A→+*B)(hf:ScalarReflect f)(base:Fin 364→A):f∘labelDpFull s x T L base=labelDpFull (mapStart f s) x T L (f∘base):=by
 unfold labelDpFull;rw [map_dbank,labelAllSupport_map s x T L f hf]
#print axioms labelDpFull_map
end
end AtlasD6SourceLabel

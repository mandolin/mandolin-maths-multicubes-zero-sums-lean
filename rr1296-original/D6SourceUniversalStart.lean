import D6SourceStageMap
import D6CleanUniversalBank
set_option linter.all false
namespace AtlasD6SourceUniversal
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6H0Map AtlasD6PolyBankLow AtlasD6SupportBankMap AtlasD6G4Map AtlasD6FourCoeffMap AtlasD6LiftMap AtlasD6StartupErrorPorts AtlasD6ActualStartupLift AtlasD6ActualLowerBank AtlasD6StageMap
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "PA" => Port (Fin 364) A
def ScalarReflect (f:A→+*B):Prop:=∃ S:Subring A,∀a∈S,f a=0→a=0
lemma reflect_injective (f:A→+*B)(hf:Function.Injective f):ScalarReflect f:=⟨⊤,fun a _ h=>hf (h.trans (map_zero f).symm)⟩
variable (s:Start A)
noncomputable section
def sourceS0 (d:Fin 364→A):Stage A 7 28 34:=
 sourceStartupStage d (.localized (u s d)) (.localized (ii s d)) (.plain s.q) (.localized (eu s d)) (.localized (ei s d)) (aa s d)
lemma map_sourceS0 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):stageMap f (sourceS0 s d)=sourceS0 (mapStart f s) (f∘d):=by
 obtain ⟨S,hS⟩:=hf
 unfold sourceS0
 rw [sourceStartupStage_map f S hS d (.localized (u s d)) (.localized (ii s d)) (.plain s.q) (.localized (eu s d)) (.localized (ei s d)) (by trivial) (by trivial) (by trivial) (by trivial)]
 simp only [cellMap,map_u,map_ii,map_eu,map_ei,map_aa,mapStart]
def h0 (d:Fin 364→A):Fin 7→PA:=(sourceS0 s d).H
lemma map_h0 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘h0 s d=h0 (mapStart f s) (f∘d):=
 congrArg Stage.H (map_sourceS0 s f hf d)
def h1 (d:Fin 364→A):Fin 10→PA:=removeH d (h0 s d) (dX s d 0)
def h2 (d:Fin 364→A):Fin 13→PA:=removeH d (h1 s d) (dX s d 1)
def h3 (d:Fin 364→A):Fin 19→PA:=removeH d (h2 s d) (dX s d 2)
lemma map_h1 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘h1 s d=h1 (mapStart f s) (f∘d):=by
 funext k
 unfold h1
 change portMap f (removeH d (h0 s d) (dX s d 0) k)=_
 have H:=removeH_map (n:=3) f d (h0 s d) (dX s d 0) k
 have HD:(portMap f∘dX s d 0:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 0:=map_dX s f d 0
 rw [map_h0 s f hf,HD] at H
 exact H
lemma map_h2 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘h2 s d=h2 (mapStart f s) (f∘d):=by
 funext k
 unfold h2
 change portMap f (removeH d (h1 s d) (dX s d 1) k)=_
 have H:=removeH_map (n:=3) f d (h1 s d) (dX s d 1) k
 have HD:(portMap f∘dX s d 1:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 1:=map_dX s f d 1
 rw [map_h1 s f hf,HD] at H
 exact H
lemma map_h3 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘h3 s d=h3 (mapStart f s) (f∘d):=by
 funext k
 unfold h3
 change portMap f (removeH d (h2 s d) (dX s d 2) k)=_
 have H:=removeH_map (n:=6) f d (h2 s d) (dX s d 2) k
 have HD:(portMap f∘dX s d 2:Fin 7→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 2:=map_dX s f d 2
 rw [map_h2 s f hf,HD] at H
 exact H
def sup (j:Fin 4)(d:Fin 364→A):PA:=
 ![(actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (h0 s d))).1,
   (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (h1 s d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (h2 s d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (h3 s d))).1] j
lemma map_sup (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A)(j:Fin 4):
 portMap f (sup s j d)=sup (mapStart f s) j (f∘d):=by
 fin_cases j
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (h0 s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,map_h0 s f hf]
   rfl
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (h1 s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,map_h1 s f hf]
   rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (h2 s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,map_h2 s f hf]
   rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (h3 s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,map_h3 s f hf]
   rfl
def allSupport (base:Fin 364→A)(i:Fin 364):A:=
 if i=207 then s.raw 207*(sup s 0 (dbank s base)).num+s.raw 208*s.q else
 if i=209 then s.raw 209*(sup s 1 (dbank s base)).num+s.raw 210*s.q else
 if i=211 then s.raw 211*(sup s 2 (dbank s base)).num+s.raw 212*s.q else
 if i=213 then s.raw 213*(sup s 3 (dbank s base)).num+s.raw 214*s.q else base i
lemma map_allSupport (f:A→+*B)(hf:ScalarReflect f)(base:Fin 364→A):f∘allSupport s base=allSupport (mapStart f s) (f∘base):=by
 have hs (j:Fin 4):f (sup s j (dbank s base)).num=(sup (mapStart f s) j (dbank (mapStart f s) (f∘base))).num:=by
  have h:=congrArg Port.num (map_sup s f hf (dbank s base) j)
  rw [map_dbank] at h
  exact h
 funext i
 unfold allSupport Function.comp
 split_ifs <;> simp [*,hs,mapStart] <;> rfl
def dpFull (base:Fin 364→A):Fin 364→A:=dbank s (allSupport s base)
lemma map_dpFull (f:A→+*B)(hf:ScalarReflect f)(base:Fin 364→A):f∘dpFull s base=dpFull (mapStart f s) (f∘base):=by
 unfold dpFull; rw [map_dbank,map_allSupport s f hf]

#print axioms map_dpFull
end
end AtlasD6SourceUniversal

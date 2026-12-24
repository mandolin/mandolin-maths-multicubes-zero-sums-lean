import D6SourceUniversalStart
set_option linter.all false
namespace AtlasD6SourceUniversal
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6H0Map AtlasD6SupportBankMap AtlasD6G4Map AtlasD6FourCoeffMap AtlasD6LiftMap AtlasD6FullBankMap AtlasD6BasisMap AtlasD6StartupErrorPorts AtlasD6ActualStartupLift AtlasD6StageMap
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient D6Tag1ActualBasisPort D6Tag1ActualCRT
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)
local notation "PA" => Port (Fin 364) A
noncomputable section
def g0 (d:Fin 364→A):Fin 28→PA:=(sourceS0 s d).G
lemma map_g0 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘g0 s d=g0 (mapStart f s) (f∘d):=
 congrArg Stage.G (map_sourceS0 s f hf d)
def g1 (d:Fin 364→A):Fin 25→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 0))) (g0 s d)
def g2 (d:Fin 364→A):Fin 22→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 1))) (g1 s d)
def g3 (d:Fin 364→A):Fin 16→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 2))) (g2 s d)
def g4 (d:Fin 364→A):Fin 10→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 3))) (g3 s d)
lemma map_g1 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘g1 s d=g1 (mapStart f s) (f∘d):=by
 funext k;change portMap f (g1 s d k)=_
 unfold g1
 rw [quot_map,map_pad,map_g0 s f hf]
lemma map_g2 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘g2 s d=g2 (mapStart f s) (f∘d):=by
 funext k;change portMap f (g2 s d k)=_
 unfold g2
 rw [quot_map,map_pad,map_g1 s f hf]
lemma map_g3 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘g3 s d=g3 (mapStart f s) (f∘d):=by
 funext k;change portMap f (g3 s d k)=_
 unfold g3
 rw [quot_map,map_pad,map_g2 s f hf]
lemma map_g4 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘g4 s d=g4 (mapStart f s) (f∘d):=by
 funext k;change portMap f (g4 s d k)=_
 unfold g4
 rw [quot_map,map_pad,map_g3 s f hf]
def root215 (base:Fin 364→A)(i:Fin 364):A:=
 if i=215 then s.raw 215*(lead215 (g4 s (dpFull s base))).num+s.raw 216*s.q else base i
lemma map_root215 (f:A→+*B)(hf:ScalarReflect f)(base:Fin 364→A):f∘root215 s base=root215 (mapStart f s) (f∘base):=by
 have h:=congrArg Port.num (lead215_map f (g4 s (dpFull s base)))
 rw [map_g4 s f hf,map_dpFull s f hf] at h
 change f (lead215 (g4 s (dpFull s base))).num=_ at h
 funext i
 unfold root215 Function.comp
 split_ifs <;> simp [*,h,mapStart] <;> rfl
def proj (d:Fin 364→A):PA:=(actualSupportD d 8 (padded (List.ofFn (D0Tape d s.raw s.q (g4 s d)))) (List.ofFn (projectionR d (aPack s d) (bPack s d) (cPack s d)))).1
lemma map_proj (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):
 portMap f (proj s d)=proj (mapStart f s) (f∘d):=by
 unfold proj
 rw [support_map,List.map_ofFn,projection_map,map_aPack,map_bPack,map_cPack]
 have hd:portMap f∘D0Tape d s.raw s.q (g4 s d)=D0Tape (f∘d) (mapStart f s).raw (mapStart f s).q (g4 (mapStart f s) (f∘d)):=by
   rw [D0Tape_map,map_g4 s f hf];rfl
 have hp:portMap f∘padded (List.ofFn (D0Tape d s.raw s.q (g4 s d)))=padded (List.ofFn (D0Tape (f∘d) (mapStart f s).raw (mapStart f s).q (g4 (mapStart f s) (f∘d)))):=by
   funext j;rw [Function.comp_apply,padded_map,List.map_ofFn,hd]
 rw [hp]
def root228 (base:Fin 364→A)(i:Fin 364):A:=
 if i=228 then s.raw 228*(proj s (dpFull s base)).num+s.raw 229*s.q else base i
lemma map_root228 (f:A→+*B)(hf:ScalarReflect f)(base:Fin 364→A):f∘root228 s base=root228 (mapStart f s) (f∘base):=by
 have h:=congrArg Port.num (map_proj s f hf (dpFull s base))
 rw [map_dpFull s f hf] at h
 change f (proj s (dpFull s base)).num=_ at h
 funext i
 unfold root228 Function.comp
 split_ifs <;> simp [*,h,mapStart] <;> rfl
def bank:Fin 364→A:=dpFull s (root228 s (root215 s (late s (fun _=>1))))
theorem map_bank (f:A→+*B)(hf:ScalarReflect f):f∘bank s=bank (mapStart f s):=by
 unfold bank
 rw [map_dpFull s f hf,map_root228 s f hf,map_root215 s f hf,map_late]
 have h:f∘(fun _:Fin 364=>(1:A))=(fun _:Fin 364=>(1:B)):=funext (fun _=>map_one f)
 rw [h]

#print axioms map_bank
end
end AtlasD6SourceUniversal

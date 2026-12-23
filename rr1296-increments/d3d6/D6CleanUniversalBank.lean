import D6CleanUniversalStart
namespace AtlasD6UniversalBank
open AtlasD6UniversalStart AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6H0Map AtlasD6SupportBankMap AtlasD6G4Map AtlasD6FourCoeffMap AtlasD6LiftMap AtlasD6FullBankMap AtlasD6BasisMap AtlasD6StartupErrorPorts AtlasD6ActualStartupLift
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient D6Tag1ActualBasisPort D6Tag1ActualCRT
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
variable (s:Start A)
local notation "PA" => Port (Fin 364) A
noncomputable section
def u (d:Fin 364→A):PA:=actual_u_from_lower d s.raw s.q s.b s.bU
def ii (d:Fin 364→A):PA:=actual_i_from_lower d s.raw s.q s.b s.bI
def aa (d:Fin 364→A):Fin 24→PA:=(realFourCoeffs d s.raw s.q s.pts (u s d) (ii s d)).aa
def eu (d:Fin 364→A):PA:=euPort d s.raw s.q s.b s.bU s.eU
def ei (d:Fin 364→A):PA:=eiPort d s.raw s.q s.b s.bI s.eI
def g0 (d:Fin 364→A):Fin 28→PA:=(lift d (u s d) (ii s d) (pConst s.q) (eu s d) (ei s d) (aa s d)).1
lemma map_u (f:A→+*B)(d:Fin 364→A):portMap f (u s d)=u (mapStart f s) (f∘d):=by simp only [u,startup_u_map,mapStart]
lemma map_ii (f:A→+*B)(d:Fin 364→A):portMap f (ii s d)=ii (mapStart f s) (f∘d):=by simp only [ii,startup_i_map,mapStart]
lemma map_aa (f:A→+*B)(d:Fin 364→A):portMap f∘aa s d=aa (mapStart f s) (f∘d):=by simp only [aa,actual_aa_map,map_u,map_ii,mapStart]
lemma map_eu (f:A→+*B)(d:Fin 364→A):portMap f (eu s d)=eu (mapStart f s) (f∘d):=by simp only [eu,eu_map,mapStart]
lemma map_ei (f:A→+*B)(d:Fin 364→A):portMap f (ei s d)=ei (mapStart f s) (f∘d):=by simp only [ei,ei_map,mapStart]
lemma map_g0 (f:A→+*B)(d:Fin 364→A):portMap f∘g0 s d=g0 (mapStart f s) (f∘d):=by
 unfold g0
 rw [lift_Gmap,const_map,map_aa,map_u,map_ii,map_eu,map_ei]
 rfl
def g1 (d:Fin 364→A):Fin 25→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 0))) (g0 s d)
def g2 (d:Fin 364→A):Fin 22→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 1))) (g1 s d)
def g3 (d:Fin 364→A):Fin 16→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 2))) (g2 s d)
def g4 (d:Fin 364→A):Fin 10→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 3))) (g3 s d)
lemma map_g1 (f:A→+*B)(d:Fin 364→A):portMap f∘g1 s d=g1 (mapStart f s) (f∘d):=by
 funext k;change portMap f (g1 s d k)=_
 unfold g1
 rw [quot_map,map_pad,map_g0]
lemma map_g2 (f:A→+*B)(d:Fin 364→A):portMap f∘g2 s d=g2 (mapStart f s) (f∘d):=by
 funext k;change portMap f (g2 s d k)=_
 unfold g2
 rw [quot_map,map_pad,map_g1]
lemma map_g3 (f:A→+*B)(d:Fin 364→A):portMap f∘g3 s d=g3 (mapStart f s) (f∘d):=by
 funext k;change portMap f (g3 s d k)=_
 unfold g3
 rw [quot_map,map_pad,map_g2]
lemma map_g4 (f:A→+*B)(d:Fin 364→A):portMap f∘g4 s d=g4 (mapStart f s) (f∘d):=by
 funext k;change portMap f (g4 s d k)=_
 unfold g4
 rw [quot_map,map_pad,map_g3]
def late (base:Fin 364→A)(i:Fin 364):A:=
 if i=217 then s.raw 217+s.raw 218*s.q else
 if i=230 then s.raw 230+s.raw 231*s.q else
 if i=241 then s.raw 241+s.raw 242*s.q else
 if i=252 then s.raw 252+s.raw 253*s.q else
 if i=274 then ctrEta s.raw+ctrXi s.raw*s.q else base i
lemma map_late (f:A→+*B)(base:Fin 364→A):f∘late s base=late (mapStart f s) (f∘base):=by
 funext i
 unfold late Function.comp
 split_ifs <;> simp [*,mapStart,ctrEta,ctrXi]
def root215 (base:Fin 364→A)(i:Fin 364):A:=
 if i=215 then s.raw 215*(lead215 (g4 s (dpFull s base))).num+s.raw 216*s.q else base i
lemma map_root215 (f:A→+*B)(base:Fin 364→A):f∘root215 s base=root215 (mapStart f s) (f∘base):=by
 have h:=congrArg Port.num (lead215_map f (g4 s (dpFull s base)))
 rw [map_g4,map_dpFull] at h
 change f (lead215 (g4 s (dpFull s base))).num=_ at h
 funext i
 unfold root215 Function.comp
 split_ifs <;> simp [*,h,mapStart] <;> rfl
def aPack (d:Fin 364→A):Fin 12→PA:=A_pack d (u s d) (ii s d) (aa s d)
def bPack (d:Fin 364→A):Fin 10→PA:=B_pack d (u s d) (ii s d) (aa s d)
def cPack (d:Fin 364→A):Fin 8→PA:=C_pack d (u s d) (ii s d) (aa s d)
lemma map_aPack (f:A→+*B)(d:Fin 364→A):portMap f∘aPack s d=aPack (mapStart f s) (f∘d):=by
 funext j;change portMap f (A_pack d (u s d) (ii s d) (aa s d) j)=_
 unfold A_pack
 rw [startRead_map,map_aa,map_u,map_ii];rfl
lemma map_bPack (f:A→+*B)(d:Fin 364→A):portMap f∘bPack s d=bPack (mapStart f s) (f∘d):=by
 funext j;change portMap f (B_pack d (u s d) (ii s d) (aa s d) j)=_
 unfold B_pack
 rw [startRead_map,map_aa,map_u,map_ii];rfl
lemma map_cPack (f:A→+*B)(d:Fin 364→A):portMap f∘cPack s d=cPack (mapStart f s) (f∘d):=by
 funext j;change portMap f (C_pack d (u s d) (ii s d) (aa s d) j)=_
 unfold C_pack
 rw [startRead_map,map_aa,map_u,map_ii];rfl
def proj (d:Fin 364→A):PA:=(actualSupportD d 8 (padded (List.ofFn (D0Tape d s.raw s.q (g4 s d)))) (List.ofFn (projectionR d (aPack s d) (bPack s d) (cPack s d)))).1
lemma map_proj (f:A→+*B)(d:Fin 364→A):
 portMap f (proj s d)=proj (mapStart f s) (f∘d):=by
 unfold proj
 rw [support_map,List.map_ofFn,projection_map,map_aPack,map_bPack,map_cPack]
 have hd:portMap f∘D0Tape d s.raw s.q (g4 s d)=D0Tape (f∘d) (mapStart f s).raw (mapStart f s).q (g4 (mapStart f s) (f∘d)):=by
   rw [D0Tape_map,map_g4];rfl
 have hp:portMap f∘padded (List.ofFn (D0Tape d s.raw s.q (g4 s d)))=padded (List.ofFn (D0Tape (f∘d) (mapStart f s).raw (mapStart f s).q (g4 (mapStart f s) (f∘d)))):=by
   funext j;rw [Function.comp_apply,padded_map,List.map_ofFn,hd]
 rw [hp]
def root228 (base:Fin 364→A)(i:Fin 364):A:=
 if i=228 then s.raw 228*(proj s (dpFull s base)).num+s.raw 229*s.q else base i
lemma map_root228 (f:A→+*B)(base:Fin 364→A):f∘root228 s base=root228 (mapStart f s) (f∘base):=by
 have h:=congrArg Port.num (map_proj s f (dpFull s base))
 rw [map_dpFull] at h
 change f (proj s (dpFull s base)).num=_ at h
 funext i
 unfold root228 Function.comp
 split_ifs <;> simp [*,h,mapStart] <;> rfl
def bank:Fin 364→A:=dpFull s (root228 s (root215 s (late s (fun _=>1))))
theorem map_bank (f:A→+*B):f∘bank s=bank (mapStart f s):=by
 unfold bank
 rw [map_dpFull,map_root228,map_root215,map_late]
 have h:f∘(fun _:Fin 364=>(1:A))=(fun _:Fin 364=>(1:B)):=funext (fun _=>map_one f)
 rw [h]
#print axioms map_bank
end
end AtlasD6UniversalBank

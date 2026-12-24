import D6CleanUniversalBank
import D6CleanActualIntOutput
namespace AtlasD6UniversalStage
open AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6FourVMap AtlasD6H0Map AtlasD6SupportBankMap AtlasD6G4Map AtlasD6FourCoeffMap AtlasD6LiftMap AtlasD6FullBankMap AtlasD6BasisMap AtlasD6StartupErrorPorts AtlasD6ActualStartupLift AtlasD6StageMap AtlasD6LiftErrorMap AtlasD6UpperLaneMap AtlasD6LateDMap AtlasD6LateYMap AtlasD6LateEMap AtlasD6ActualFinalPoly AtlasD6FinalNormalMap AtlasD6ActualIntOutput
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient D6Tag1ActualBasisPort D6Tag1ActualCRT D6ActualProjectedTagOne
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
variable (s:Start A)
local notation "PA" => Port (Fin 364) A
noncomputable section
def E0 (d:Fin 364→A):Fin 34→PA:=(lift d (u s d) (ii s d) (pConst s.q) (eu s d) (ei s d) (aa s d)).2
lemma map_E0 (f:A→+*B)(d:Fin 364→A):portMap f∘E0 s d=E0 (mapStart f s) (f∘d):=by
 unfold E0
 rw [lift_Emap,const_map,map_aa,map_u,map_ii,map_eu,map_ei]
 rfl
def S0 (d:Fin 364→A):Stage A 7 28 34:=⟨h0 s d,g0 s d,E0 s d⟩
lemma map_S0 (f:A→+*B)(d:Fin 364→A):stageMap f (S0 s d)=S0 (mapStart f s) (f∘d):=by
 unfold stageMap S0
 rw [map_h0,map_g0,map_E0]
def packed (d:Fin 364→A)(j:Fin 4):RawFibre A (width j-1):=realPackedFibre d s.raw s.q s.pts (u s d) (ii s d) j
lemma fibre_ext {R:Type*}{n:Nat}(x y:RawFibre R n)(hd:x.D=y.D)(hu:x.u=y.u)(hz:x.z=y.z)(hv:x.v=y.v):x=y:=by cases x;cases y;simp_all
lemma map_packed (f:A→+*B)(d:Fin 364→A)(j:Fin 4):
 rawFibreMap f (packed s d j)=packed (mapStart f s) (f∘d) j:=by
 apply fibre_ext
 · funext k
   exact fourD_map f d s.raw s.q s.pts j (Fin.cast (by have := width_pos_tag1 j; omega) k)
 · have hu:=actual_uLane_map f d s.raw s.q s.pts (u s d) (ii s d)
   rw [map_u,map_ii] at hu
   funext k
   simp only [rawFibreMap,packed,realPackedFibre,mapStart,Function.comp_apply]
   exact congrFun (congrFun hu j) (Fin.cast (by have := width_pos_tag1 j; omega) k)
 · funext k
   exact fourZ_map f d s.raw s.q s.pts j (Fin.cast (by have := width_pos_tag1 j; omega) k)
 · funext k
   exact fourV_map f d s.raw s.q s.pts j (Fin.cast (by have := width_pos_tag1 j; omega) k)
def S1 (d:Fin 364→A):=physicalFibreStep d s.raw 0 (S0 s d) (aPack s d) (bPack s d) (cPack s d) (packed s d 0)
def S2 (d:Fin 364→A):=physicalFibreStep d s.raw 1 (S1 s d) (aPack s d) (bPack s d) (cPack s d) (packed s d 1)
def S3 (d:Fin 364→A):=physicalFibreStep d s.raw 2 (S2 s d) (aPack s d) (bPack s d) (cPack s d) (packed s d 2)
def S4 (d:Fin 364→A):=physicalFibreStep d s.raw 3 (S3 s d) (aPack s d) (bPack s d) (cPack s d) (packed s d 3)
lemma map_S1 (f:A→+*B)(d:Fin 364→A):stageMap f (S1 s d)=S1 (mapStart f s) (f∘d):=by
 unfold S1
 rw [physicalFibreStep_map,map_S0,map_aPack,map_bPack,map_cPack,map_packed]
 rfl
lemma map_S2 (f:A→+*B)(d:Fin 364→A):stageMap f (S2 s d)=S2 (mapStart f s) (f∘d):=by
 unfold S2
 rw [physicalFibreStep_map,map_S1,map_aPack,map_bPack,map_cPack,map_packed]
 rfl
lemma map_S3 (f:A→+*B)(d:Fin 364→A):stageMap f (S3 s d)=S3 (mapStart f s) (f∘d):=by
 unfold S3
 rw [physicalFibreStep_map,map_S2,map_aPack,map_bPack,map_cPack,map_packed]
 rfl
lemma map_S4 (f:A→+*B)(d:Fin 364→A):stageMap f (S4 s d)=S4 (mapStart f s) (f∘d):=by
 unfold S4
 rw [physicalFibreStep_map,map_S3,map_aPack,map_bPack,map_cPack,map_packed]
 rfl
def stage:Stage A 25 10 34:=S4 s (bank s)
lemma map_stage (f:A→+*B):stageMap f (stage s)=stage (mapStart f s):=by
 unfold stage
 have H:stageMap f (S4 s (bank s):Stage A 25 10 34)=(S4 (mapStart f s) (f∘bank s):Stage B 25 10 34):=map_S4 s f (bank s)
 rw [map_bank] at H
 exact H
attribute [local irreducible] stage AtlasD6UniversalBank.bank
def lateD:=lateDD (bank s) s.raw s.q (stage s).G false
def lateYY:=lateY (bank s) s.raw s.q (stage s).G false (aPack s (bank s)) (bPack s (bank s)) (cPack s (bank s))
def lateEE:=lateE (bank s) s.raw s.q (stage s).G false (aPack s (bank s)) (bPack s (bank s)) (cPack s (bank s)) (stage s).H (stage s).err
lemma map_lateD (f:A→+*B):portMap f∘lateD s=lateD (mapStart f s):=by
 unfold lateD
 rw [lateDD_map,map_bank]
 rw [show portMap f∘(stage s).G=(stage (mapStart f s)).G from congrArg (fun x:Stage B 25 10 34=>x.G) (map_stage s f)]
 rfl
lemma map_lateYY (f:A→+*B):portMap f∘lateYY s=lateYY (mapStart f s):=by
 unfold lateYY
 rw [lateY_map,map_aPack,map_bPack,map_cPack,map_bank]
 rw [show portMap f∘(stage s).G=(stage (mapStart f s)).G from congrArg (fun x:Stage B 25 10 34=>x.G) (map_stage s f)]
 rfl
lemma map_lateEE (f:A→+*B):portMap f∘lateEE s=lateEE (mapStart f s):=by
 unfold lateEE
 rw [lateE_map,map_aPack,map_bPack,map_cPack,map_bank]
 rw [show portMap f∘(stage s).G=(stage (mapStart f s)).G from congrArg (fun x:Stage B 25 10 34=>x.G) (map_stage s f)]
 have hh:portMap f∘(stage s).H=(stage (mapStart f s)).H:=congrArg (fun x:Stage B 25 10 34=>x.H) (map_stage s f)
 have he:portMap f∘(stage s).err=(stage (mapStart f s)).err:=congrArg (fun x:Stage B 25 10 34=>x.err) (map_stage s f)
 rw [hh,he]
 rfl
def out:=outDirect (bank s) s.raw (upperDirect (bank s) s.raw s.q (lateD s) (lateYY s) (lateEE s))
theorem map_out (f:A→+*B):tupleMap f (out s)=out (mapStart f s):=by
 unfold out
 rw [outDirect_map,upperDirect_map,map_lateD,map_lateYY,map_lateEE,map_bank]
 rfl
#print axioms map_out
end
end AtlasD6UniversalStage

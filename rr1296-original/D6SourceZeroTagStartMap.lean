import D6SourceZeroTagVFold
import D6SourceGeneralLateMap
import D6SourceGeneralStageMap
import D6SourceUniversalStart
import D6CleanUniversalStage
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6LateYMap AtlasD6ErrorTapeMap AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6FourVMap AtlasD6StageMap AtlasD6UniversalStage D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6Tag1PhysicalOrchestration GammaActualAllFixedNat Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)
local notation "PA" => Port (Fin 364) A
noncomputable section
lemma zeroV_map (f:A→+*B)(d:Fin 364→A):
 (zeroV s d).map (portMap f)=zeroV (mapStart f s) (f∘d):=by
 unfold zeroV
 rw [physicalVmatGeneral_map]
 congr 1
 · funext j k
   exact fourD_map f d s.raw s.q s.pts j k
 · funext j k
   exact fourZ_map f d s.raw s.q s.pts j k
lemma zeroAA_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroAA s d=zeroAA (mapStart f s) (f∘d):=by
 unfold zeroAA
 rw [aaGeneral_map,zeroV_map]
 rfl
lemma zeroU_map (f:A→+*B)(d:Fin 364→A)(j:Fin 4)(k:Fin (width j)):
 portMap f (zeroU s d j k)=zeroU (mapStart f s) (f∘d) j k:=by
 unfold zeroU
 rw [uLaneGeneral_map,zeroV_map]
 rfl
lemma zeroA_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroA (zeroAA s d)=zeroA (zeroAA (mapStart f s) (f∘d)):=by
 funext j
 unfold zeroA
 exact congrFun (zeroAA_map s f d) _
lemma zeroB_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroB (zeroAA s d)=zeroB (zeroAA (mapStart f s) (f∘d)):=by
 funext j
 unfold zeroB
 exact congrFun (zeroAA_map s f d) _
lemma zeroC_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroC (zeroAA s d)=zeroC (zeroAA (mapStart f s) (f∘d)):=by
 funext j
 unfold zeroC
 exact congrFun (zeroAA_map s f d) _
lemma zeroG0_map (f:A→+*B)(d:Fin 364→A):
 portMap f∘zeroNorm d (zeroAA s d)=zeroNorm (f∘d) (zeroAA (mapStart f s) (f∘d)):=by
 unfold zeroNorm
 dsimp only
 rw [AtlasD6ErrorTapeMap.addT_map,AtlasD6ErrorTapeMap.addT_map,AtlasD6ErrorTapeMap.cubeT_map,AtlasD6ErrorTapeMap.mt_map,AtlasD6ErrorTapeMap.addT_map,AtlasD6ErrorTapeMap.cubeT_map,AtlasD6ErrorTapeMap.mt_map,AtlasD6ErrorTapeMap.cubeT_map,AtlasD6ErrorTapeMap.negT_map,AtlasD6ErrorTapeMap.sc_map,AtlasD6ErrorTapeMap.mt_map,AtlasD6ErrorTapeMap.mt_map,AtlasD6ErrorTapeMap.mt_map]
 simp only [pole_map,const_map,map_ofNat,zeroA_map,zeroB_map,zeroC_map]
lemma zeroFibre_map (f:A→+*B)(d:Fin 364→A)(j:Fin 4):
 rawFibreMap f (zeroFibre s d j)=zeroFibre (mapStart f s) (f∘d) j:=by
 apply fibre_ext
 · funext k
   exact fourD_map f d s.raw s.q s.pts j (Fin.cast (by have := width_pos_tag1 j; omega) k)
 · funext k
   exact zeroU_map s f d j _
 · funext k
   exact fourZ_map f d s.raw s.q s.pts j (Fin.cast (by have := width_pos_tag1 j; omega) k)
 · funext k
   exact fourV_map f d s.raw s.q s.pts j (Fin.cast (by have := width_pos_tag1 j; omega) k)
#print axioms zeroG0_map
#print axioms zeroFibre_map
end
end AtlasD6SourceLabel


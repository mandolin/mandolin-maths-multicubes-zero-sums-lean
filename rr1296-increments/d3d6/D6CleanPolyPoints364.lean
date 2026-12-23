import D6CleanPolyEmbed364
namespace AtlasD6PolyPoints364
open AtlasD6PolyEmbed364 AtlasD6PolyCof AtlasD6PolyQ AtlasD6ActualCofWitness AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6GenericStart AtlasEmbed D6Tag1ActualUpperPorts D6FormalActualPorts D6Tag1CofactorPoint MvPolynomial AtlasD6PortMap
open GammaActualRawAST.Cof137 GammaActualRawAST.IntegralTower137
noncomputable section
def rawP (i:Fin 364):PP:=X i
def cofP : CofInputScalars PP := mapCofs liftP pCofs
def pointsP : FourLowerPorts PP:=raw364CofactorPoints rawP cofP
def pQ364 :PP:=liftP pQ
def pB364 :PP:=liftP pB
def pBU364 :PP:=liftP pBU
def pBI364 :PP:=liftP pBI
def peU364 :PP:=liftP peU
def peI364 :PP:=liftP peI
lemma evalRaw (v:Fin 364→ℤ):ev v∘rawP=rawQ v := by funext i;simp [ev,rawP,rawQ]
lemma evalCofP (v:Fin 364→ℤ):mapCofs (ev v) cofP=cofs (v137 v) := by
 unfold cofP
 have h:(ev v).comp liftP=readEval (embed (v137 v)):=RingHom.ext (fun a=>liftP_eval v a)
 rw [←evalCofs (v137 v),←h]
 rfl
lemma evalq (v:Fin 364→ℤ):ev v pQ364=q v := by rw [pQ364,liftP_eval,pQ_eval];rfl
lemma evalb (v:Fin 364→ℤ):ev v pB364=b (v137 v) := by rw [pB364,liftP_eval,evalB]
lemma evalbu (v:Fin 364→ℤ):ev v pBU364=bU (v137 v) := by rw [pBU364,liftP_eval,evalBU]
lemma evalbi (v:Fin 364→ℤ):ev v pBI364=bI (v137 v) := by rw [pBI364,liftP_eval,evalBI]
lemma evaleu (v:Fin 364→ℤ):ev v peU364=eU (v137 v) := by rw [peU364,liftP_eval,evaleU]
lemma evalei (v:Fin 364→ℤ):ev v peI364=eI (v137 v) := by rw [peI364,liftP_eval,evaleI]
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
def mapBlock (f:A→+*B)(b:Block A):Block B:=⟨f b.t,f b.n,f b.P,f b.Y,f b.Z,f b.L,f b.N⟩
lemma input_phase_map (f:A→+*B)(raw:Fin 137→A)(j:Fin 4)(i:Fin 7):
 f (inputEmbed raw (phaseIndex j i))=inputEmbed (f∘raw) (phaseIndex j i) := by
 unfold inputEmbed
 rw [phase_row]
 split_ifs <;> simp [rowValue,Function.comp_def,map_ofNat]
lemma block_map (f:A→+*B)(raw:Fin 137→A)(j:Fin 4):
 mapBlock f (readBlock raw j)=readBlock (f∘raw) j := by
 unfold readBlock mapBlock
 simp only [input_phase_map]
lemma point_map (f:A→+*B)(raw:Fin 137→A)(c:CofInputScalars A):
 let p:=cofactorFourPorts raw c
 let p':=cofactorFourPorts (f∘raw) (mapCofs f c)
 (∀j,portMap f (p.x j)=p'.x j) ∧ (∀j,portMap f (p.y j)=p'.y j) ∧
 (∀j,portMap f (p.z j)=p'.z j) ∧ (∀j,portMap f (p.E j)=p'.E j) := by
 dsimp only
 have hb (j:Fin 4):mapBlock f (readBlock raw j)=readBlock (f∘raw) j:=block_map f raw j
 simp only [cofactorFourPorts,cofactorErrAt,const_map,mapCofs]
 refine ⟨fun j=>?_,fun j=>?_,fun j=>?_,fun j=>?_⟩ <;>
   rw [←hb] <;>
   simp [pointCoors,valFactor,mapBlock,actualErr,Function.comp_def,map_ofNat]
theorem evalPoints (v:Fin 364→ℤ):
 (∀j,portMap (ev v) (pointsP.x j)=(P v).x j) ∧
 (∀j,portMap (ev v) (pointsP.y j)=(P v).y j) ∧
 (∀j,portMap (ev v) (pointsP.z j)=(P v).z j) ∧
 (∀j,portMap (ev v) (pointsP.E j)=(P v).E j) := by
 have h:=point_map (ev v) (raw137Of364 rawP) cofP
 dsimp only at h
 have hr:ev v∘raw137Of364 rawP=raw137Of364 (rawQ v):=by funext j;exact congrFun (evalRaw v) _
 rw [hr,evalCofP] at h
 exact h
#print axioms evalPoints
end
end AtlasD6PolyPoints364
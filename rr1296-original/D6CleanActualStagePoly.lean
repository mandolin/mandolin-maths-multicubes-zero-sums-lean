import D6CleanUpperLaneMap
import D6CleanFourVMap
import D6CleanLiftErrorMap
namespace AtlasD6ActualStagePoly
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6G4Map AtlasD6LateYMap AtlasD6StageMap AtlasD6LiftErrorMap AtlasD6UpperLaneMap AtlasD6FourVMap AtlasD6LiftMap AtlasD6PolyPoints364 AtlasD6PolyEmbed364 AtlasD6ActualFourFold AtlasD6ActualFibreInputs AtlasD6ActualInitialResidual AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualLowerProduct AtlasD6AllActualRoots AtlasD6ActualRoot228 AtlasD6StartupErrorPorts
open D6PhysicalH0Exact D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6ActualVmat D6ActualProjectedTagOne
noncomputable section
local notation "PT" => Port (Fin 364) PP
def E0P (d:Fin 364→PP):Fin 34→PT:=(AtlasD6ActualStartupLift.lift d (uP d) (iP d) (pConst pQ364) (euP d) (eiP d) (aaP d)).2
lemma evalE0P (v:Fin 364→ℤ)(d:Fin 364→PP):
 portMap (ev v)∘E0P d=(AtlasD6ActualStartupLift.lift (ev v∘d)
  (actual_u_from_lower (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bU (v137 v)))
  (actual_i_from_lower (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bI (v137 v)))
  (pConst (q v)) (euPort (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bU (v137 v)) (eU (v137 v)))
  (eiPort (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bI (v137 v)) (eI (v137 v)))
  (AA v (ev v∘d)).aa).2 := by
 unfold E0P AA
 rw [lift_Emap,const_map,evalq,evalAaP,evalUP,evalIP]
 simp only [euP,eiP,eu_map,ei_map,evalRaw,evalq,evalb,evalbu,evalbi,evaleu,evalei]
def S0P (d:Fin 364→PP):Stage PP 7 28 34 :=
 ⟨h0P d,G0P d,E0P d⟩
lemma evS0P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=d (ev v∘base) v):
 stageMap (ev v) (S0P dp)=S0 (ev v∘base) v:=by
 unfold S0P stageMap
 rw [evalH0P,evalG0P,evalE0P,h]
 rfl
def packedP (d:Fin 364→PP)(j:Fin 4):RawFibre PP (width j-1):=realPackedFibre d rawP pQ364 pointsP (uP d) (iP d) j
lemma rawFibre_ext {n:Nat}(x y:RawFibre ℚ n)(hd:x.D=y.D)(hu:x.u=y.u)(hz:x.z=y.z)(hv:x.v=y.v):x=y:=by
 cases x;cases y;simp_all
lemma evalPacked (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(j:Fin 4)(h:ev v∘dp=d (ev v∘base) v):
 rawFibreMap (ev v) (packedP dp j)=fibre (B (ev v∘base) v) v j:=by
 apply rawFibre_ext
 · funext k
   have hh:=fourD_map (ev v) dp rawP pQ364 pointsP j (Fin.cast (by have := width_pos_tag1 j; omega) k)
   rw [evalRaw,evalq,points_map,h] at hh
   exact hh
 · have hu:=actual_uLane_map (ev v) dp rawP pQ364 pointsP (uP dp) (iP dp)
   rw [evalRaw,evalq,points_map,evalUP,evalIP,h] at hu
   funext k
   simp only [rawFibreMap,packedP,fibre,realPackedFibre,actual_u,actual_i,Function.comp_apply]
   exact congrFun (congrFun hu j) (Fin.cast (by have := width_pos_tag1 j; omega) k)
 · funext k
   have hh:=fourZ_map (ev v) dp rawP pQ364 pointsP j (Fin.cast (by have := width_pos_tag1 j; omega) k)
   rw [evalRaw,evalq,points_map,h] at hh
   exact hh
 · funext k
   have hh:=fourV_map (ev v) dp rawP pQ364 pointsP j (Fin.cast (by have := width_pos_tag1 j; omega) k)
   rw [evalRaw,evalq,points_map,h] at hh
   exact hh
def S1P (d:Fin 364→PP):=physicalFibreStep d rawP 0 (S0P d) (Ap d) (Bp d) (Cp d) (packedP d 0)
def S2P (d:Fin 364→PP):=physicalFibreStep d rawP 1 (S1P d) (Ap d) (Bp d) (Cp d) (packedP d 1)
def S3P (d:Fin 364→PP):=physicalFibreStep d rawP 2 (S2P d) (Ap d) (Bp d) (Cp d) (packedP d 2)
def S4P (d:Fin 364→PP):=physicalFibreStep d rawP 3 (S3P d) (Ap d) (Bp d) (Cp d) (packedP d 3)
lemma evS1P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=d (ev v∘base) v):
 stageMap (ev v) (S1P dp)=S1 (ev v∘base) v:=by
 unfold S1P
 rw [physicalFibreStep_map,evS0P v base dp h,evalAp,evalBp,evalCp,evalPacked v base dp 0 h,evalRaw,h]
 rfl
lemma evS2P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=d (ev v∘base) v):
 stageMap (ev v) (S2P dp)=S2 (ev v∘base) v:=by
 unfold S2P
 rw [physicalFibreStep_map,evS1P v base dp h,evalAp,evalBp,evalCp,evalPacked v base dp 1 h,evalRaw,h]
 rfl
lemma evS3P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=d (ev v∘base) v):
 stageMap (ev v) (S3P dp)=S3 (ev v∘base) v:=by
 unfold S3P
 rw [physicalFibreStep_map,evS2P v base dp h,evalAp,evalBp,evalCp,evalPacked v base dp 2 h,evalRaw,h]
 rfl
theorem evS4P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=d (ev v∘base) v):
 stageMap (ev v) (S4P dp)=S4 (ev v∘base) v:=by
 unfold S4P
 rw [physicalFibreStep_map,evS3P v base dp h,evalAp,evalBp,evalCp,evalPacked v base dp 3 h,evalRaw,h]
 rfl
#print axioms evS4P
end
end AtlasD6ActualStagePoly

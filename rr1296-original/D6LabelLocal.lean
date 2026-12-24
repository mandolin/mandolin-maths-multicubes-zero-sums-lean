import D6LabelRealGuard
import D6CleanActualLiftLocality
set_option linter.all false
namespace AtlasD6LabelLocal
open AtlasD6PortLocality AtlasD6BasisLocality AtlasD6ProjectedLocality AtlasD6SupportLocality AtlasD6PrimitiveLocality AtlasD6AdjLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6FourCoeffLocality
open D6FormalActualPorts D6LiteralAdjMV D6Tag1CenteredPhysical D6Tag1ActualUpperPorts D6Tag1ActualProjective D6Tag1PhysicalVmat D6ActualProjectedTagOne D6ActualVmat Matrix
open AtlasD6GenericLabelRows AtlasD6GenericLabelBasis AtlasD6GenericLabelPacks AtlasD6GenericLabelABC AtlasD6LabelMaps
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma basis_local {S:Fin 364→Prop}{w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(u i:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(r:Fin w)(c:Fin 24):
 Local S (fun d=>basisEval B d (u d) (i d) r c):=by
 unfold basisEval
 apply ofFn_fold_local
 intro k
 split
 · exact const_local S 0
 · exact mul_local (const_local S _) (sourceUS_local u i hu hi k)
lemma coeff_local {S:Fin 364→Prop}{w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(a:(Fin 364→A)→Fin 24→PT)(ha:∀k,Local S (fun d=>a d k))(r:Fin w)(k:Fin 6):
 Local S (fun d=>startCoeff B d (a d) r k):=by
 unfold startCoeff
 apply ofFn_fold_local
 intro c
 split
 · exact const_local S 0
 · exact mul_local (const_local S _) (ha c)
lemma read_local {S:Fin 364→Prop}{w:Nat}(B:Fin w→Fin 24→Fin 6→ℤ)(u i:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)
 (a:(Fin 364→A)→Fin 24→PT)(ha:∀k,Local S (fun d=>a d k))(r:Fin w):
 Local S (fun d=>startRead B d (u d) (i d) (a d) r):=by
 unfold startRead
 apply ofFn_fold_local
 intro k
 split
 · exact mul_local (coeff_local B a ha r k) (sourceUS_local u i hu hi k)
 · exact const_local S 0
lemma vmat_local {S:Fin 364→Prop}{w:Nat}(mon:Fin w→Nat×Fin 3)
 (D:(Fin 364→A)→(j:Fin 4)→Fin (width j+1)→PT)
 (z:(Fin 364→A)→(j:Fin 4)→Fin (width j)→PT)
 (hD:∀j k,Local S (fun d=>D d j k))(hz:∀j k,Local S (fun d=>z d j k))(i:Fin 18)(k:Fin w):
 Local S (fun d=>labelVmat mon d (D d) (z d) i k):=by
 unfold labelVmat
 exact mono_local _ _ (hD _) (hz _) _ _ _
theorem aa_local (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(u i:(Fin 364→A)→PT)
 (hX:∀j,DenSupport Early (P.x j))(hY:∀j,DenSupport Early (P.y j))(hZ:∀j,DenSupport Early (P.z j))
 (hu:Local Early u)(hi:Local Early i)(k:Fin 24):
 Local Early (fun d=>label_aa n B d raw q (fourStageD d raw q P) (fourStageZ d raw q P) (u d) (i d) k):=by
 let V:=fun d=>sparseProject d (labelVmat (mono n) d (fourStageD d raw q P) (fourStageZ d raw q P)) (basisEval B d (u d) (i d)) (basisKeep B)
 have hV:∀r c,Local Early (fun d=>V d r c):=fun r c=>sparseProject_local _ _ _
    (vmat_local (mono n) _ _ (fourD_local raw q P hY hZ) (fourZ_local raw q P hX hY hZ))
    (basis_local B u i hu hi) r c
 let M:=fun d=>projectedLeft (V d)
 let F:=fun d=>projectedRight (V d)
 have hM:∀r c,Local Early (fun d=>M d r c):=fun r c=>hV r _
 have hF:∀r c,Local Early (fun d=>F d r c):=fun r c=>hV r _
 let aa:=fun d=>viaCol (fun k=>(kCenter d raw q (M d) (F d) k).1)
 have ha:∀k,Local Early (fun d=>aa d k):=fun k=>centerK_local raw q M F (by change 181<207; decide) hM hF _
 exact ha k
#print axioms aa_local
#print axioms read_local
end AtlasD6LabelLocal
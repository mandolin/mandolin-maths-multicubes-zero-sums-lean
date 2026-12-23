import D6GammaActualJMap
namespace AtlasD6GammaLinkActual
open AtlasD6GammaLanes AtlasD6GammaExpression AtlasD6GammaJoint AtlasD6GammaActualFrontLane AtlasD6GammaActualSplitLane AtlasD6GammaSplitJSource AtlasD6GammaSourceMap AtlasD6GammaActualJMap AtlasD6GammaRawFirst
variable {K A:Type*}[CommRing K][CommRing A]
def ca (s H x a b q:K):Ctx K:=⟨x,1,2*(s^6-H^6),a,b*(2*q)⟩
def cb (s H x a b q:K):Ctx K:=⟨x,1,2*(s^6-H^6),b,a*(2*q)⟩
def mid (s H x a b q C L v0 v1 v2 j b0 c0 lam mu:K)(shifts:Fin 7→K):Fin 5→Pair K:=
 let A:=ca s H x a b q
 let B:=cb s H x a b q
 middle A B (frontJ A s H C L v0 v1 v2) (splitJ B s H j b0 c0) lam mu shifts
def quotOut (s H x a b q C L v0 v1 v2 j b0 c0 lam mu:K)(shifts:Fin 7→K):Fin 5→K:=
 fun i=>quotient (mid s H x a b q C L v0 v1 v2 j b0 c0 lam mu shifts i)
def cube (s H x a b q C L v0 v1 v2 j b0 c0 lam mu:K)(shifts:Fin 7→K):K:=
 sumCube (quotOut s H x a b q C L v0 v1 v2 j b0 c0 lam mu shifts)
lemma ca_map (φ:K→+*A)(s H x a b q:K):cm φ (ca s H x a b q)=ca (φ s) (φ H) (φ x) (φ a) (φ b) (φ q):=by simp [ca,cm,map_ofNat]
lemma cb_map (φ:K→+*A)(s H x a b q:K):cm φ (cb s H x a b q)=cb (φ s) (φ H) (φ x) (φ a) (φ b) (φ q):=by simp [cb,cm,map_ofNat]
lemma mid_map (φ:K→+*A)(s H x a b q C L v0 v1 v2 j b0 c0 lam mu:K)(shifts:Fin 7→K):
 (fun i=>pm φ (mid s H x a b q C L v0 v1 v2 j b0 c0 lam mu shifts i))=
 mid (φ s) (φ H) (φ x) (φ a) (φ b) (φ q) (φ C) (φ L) (φ v0) (φ v1) (φ v2) (φ j) (φ b0) (φ c0) (φ lam) (φ mu) (fun i=>φ (shifts i)):=by
 unfold mid
 rw [middle_map,frontJ_map,splitJ_map,ca_map,cb_map]
lemma quotOut_map (φ:K→+*A)(s H x a b q C L v0 v1 v2 j b0 c0 lam mu:K)(shifts:Fin 7→K):
 (fun i=>φ (quotOut s H x a b q C L v0 v1 v2 j b0 c0 lam mu shifts i))=
 quotOut (φ s) (φ H) (φ x) (φ a) (φ b) (φ q) (φ C) (φ L) (φ v0) (φ v1) (φ v2) (φ j) (φ b0) (φ c0) (φ lam) (φ mu) (fun i=>φ (shifts i)):=by
 unfold quotOut
 funext i
 rw [quotient_map,←congrFun (mid_map φ s H x a b q C L v0 v1 v2 j b0 c0 lam mu shifts) i]
lemma cube_map (φ:K→+*A)(s H x a b q C L v0 v1 v2 j b0 c0 lam mu:K)(shifts:Fin 7→K):
 φ (cube s H x a b q C L v0 v1 v2 j b0 c0 lam mu shifts)=
 cube (φ s) (φ H) (φ x) (φ a) (φ b) (φ q) (φ C) (φ L) (φ v0) (φ v1) (φ v2) (φ j) (φ b0) (φ c0) (φ lam) (φ mu) (fun i=>φ (shifts i)):=by
 unfold cube sumCube
 simp only [map_sum,map_pow]
 apply Finset.sum_congr rfl
 intro i _
 rw [congrFun (quotOut_map φ s H x a b q C L v0 v1 v2 j b0 c0 lam mu shifts) i]
variable {F:Type*}[Field F][CharZero F]
theorem cube_nonzero (s H x a b q C L v0 v1 v2 j b0 c0 lam mu:F)(shifts:Fin 7→F)
 (hx:x^3=2*(s^6-H^6)+a*b*(2*q))(hab:a*b≠0):
 cube s H x a b q C L v0 v1 v2 j b0 c0 lam mu shifts=0:=by
 let A:=ca s H x a b q
 let B:=cb s H x a b q
 let VA:=frontJ A s H C L v0 v1 v2
 let VB:=splitJ B s H j b0 c0
 have ha:A.x^3=A.V+A.n*A.w:=by unfold A ca;dsimp only;linear_combination hx
 have hb:B.x^3=B.V+B.n*B.w:=by unfold B cb;dsimp only;linear_combination hx
 have hna:a≠0:=fun h=>hab (by rw [h,zero_mul])
 have hnb:b≠0:=fun h=>hab (by rw [h,mul_zero])
 have hval:sumCube (fun i=>pval A B (middle A B VA VB lam mu shifts i))=0:=rawExpr_pair_cube A B _ ha hb
 have ha0:∀i,PureZero (middle A B VA VB lam mu shifts i).a:=front_middle_A A B VB s H C L v0 v1 v2 lam mu shifts rfl hnb
 have hb0:∀i,PureZero (middle A B VA VB lam mu shifts i).b:=split_middle_B A B VA s H j b0 c0 lam mu shifts rfl hna
 exact quotient_cube A B _ ha0 hb0 hval hab
#print axioms cube_map
#print axioms cube_nonzero
end AtlasD6GammaLinkActual
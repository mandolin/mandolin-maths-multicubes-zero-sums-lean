import D6Short549Reusable
namespace D6Short549ReusableCoeff
open D6Short549Reusable D6Short549Anchor D6Short549Coeff D6Short549Small D6RankListInverseCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I dotI ev_dot ev_sub ev_mul ev_zero)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def vcI (p c:Nat):Six Int:=dotI (List.range 21) (dirI (p-17)) (fun j=>oldCI j c)
def corrI (p c:Nat):Six Int:=dotI S (CI (p-17) ∘ fun q=>q-17) (fun q=>vcI q c)
def reusableCI (r c:Nat):Six Int:=sub6I (scale6 DB (oldCI r c)) (dotI S (fun p=>corrI p c) (fun p=>oldCI r p))
def reusableDI :Int:=D6Direct531IntegralPivotData.D*DB
variable {K:Type}[Lean.Grind.CommRing K]
theorem ev_vcI (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat):
 D6Short549Anchor.ev e u i (vcI p c)=VC (List.range 21) (VS e u i p) (oldC e u i) c:=by
 unfold vcI VC VS
 change D6RankTwo538.ev e u i (dotI (List.range 21) (dirI (p-17)) (fun j=>oldCI j c))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact eval_dir e u i (p-17) j
 · intro j hj;rfl
theorem ev_corrI (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat):
 D6Short549Anchor.ev e u i (corrI p c)=corr (List.range 21) S (oldC e u i) (VS e u i) (CS e u i) p c:=by
 unfold corrI corr
 change D6RankTwo538.ev e u i (dotI S (CI (p-17) ∘ fun q=>q-17) (fun q=>vcI q c))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;rfl
 · intro j hj;exact ev_vcI e u i hu hi j c
theorem reusableCI_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat):
 D6Short549Anchor.ev e u i (reusableCI r c)=reusableC e u i r c:=by
 unfold reusableCI reusableC newInv
 change D6RankTwo538.ev e u i (sub6I (scale6 DB (oldCI r c)) (dotI S (fun p=>corrI p c) (fun p=>oldCI r p)))=_
 rw [ev_sub,ev_dot e u i hu hi]
 have E:D6RankTwo538.ev e u i (scale6 DB (oldCI r c))=e.f DB*oldC e u i r c:=D6Short549Coeff.ev_scale e u i DB (oldCI r c)
 rw [E]
 congr 1
 unfold dot
 apply RR1296D3DenseCancellation.sumR_congr
 intro p hp
 change D6RankTwo538.ev e u i (corrI p c)*D6RankTwo538.ev e u i (oldCI r p)=_
 rw [show D6RankTwo538.ev e u i (corrI p c)=_ from ev_corrI e u i hu hi p c]
 rfl
theorem reusableDI_eval (e:Emb Int K):e.f reusableDI=reusableD e:=by unfold reusableDI reusableD d0;rw [e.mul]
#print axioms ev_vcI
#print axioms ev_corrI
#print axioms reusableCI_eval
#print axioms reusableDI_eval
end D6Short549ReusableCoeff

import D6RankTwo539Transport
namespace D6RankTwo539Coeff
open D6RankTwo539Det D6RankTwo539Kernel D6RankTwo539 D6RankTwoCore D6RankTwoKernelCore D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def t0I (k j:Nat):Six Int:=scale6 (D6Direct536Data.weightAt j) (D6Direct536Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct539Data.weightAt j) (D6Direct539Data.colAt j k)
def padCI (c j:Nat):Six Int:=if j<27 then oldCI j c else zero6
def vxI (k:Nat):Six Int:=dotI (List.range 51) vI (t0I k)
def wxI (k:Nat):Six Int:=dotI (List.range 51) wI (t0I k)
def updatedI (k j:Nat):Six Int:=
 sub6I (sub6I (mul6 detInt (t0I k j))
   (mul6 (sub6I (mul6 (padCI 13 j) B22) (mul6 (padCI 14 j) B21)) (vxI k)))
   (mul6 (sub6I (mul6 (padCI 14 j) B11) (mul6 (padCI 13 j) B12)) (wxI k))
def crossI (k j:Nat):Prop:=
 scale6 (D6Direct539Data.lc[k]?.getD 0) (updatedI k j)=
 mul6 detInt (scale6 (D6Direct536Data.lc[k]?.getD 0) (t1I k j))
theorem vx_sparse (k:Nat):vxI k=D6RankTwoSparseCore.sparseDot Vfull (t0I k):=by unfold vxI;rw [dot_vfull]
theorem wx_sparse (k:Nat):wxI k=D6RankTwoSparseCore.sparseDot Wfull (t0I k):=by unfold wxI;rw [dot_wfull]
#print axioms vx_sparse
#print axioms wx_sparse
variable {K:Type}[Lean.Grind.CommRing K]
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):
 D6RankTwo539.ev e u i (scale6 a x)=e.f a*D6RankTwo539.ev e u i x:=by
 unfold D6RankTwo539.ev
 rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):
 D6RankTwo539.ev e u i (t0I k j)=x0 e u i k j:=by
 unfold t0I x0 D6Direct536NormalizedReference.physical
 rw [ev_scale];rfl
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):
 D6RankTwo539.ev e u i (t1I k j)=D6RankTwo539Base.physical e u i k j:=by
 unfold t1I D6RankTwo539Base.physical
 rw [ev_scale];rfl
theorem ev_pad (e:Emb Int K)(u i:K)(c j:Nat):
 D6RankTwo539.ev e u i (padCI c j)=pad e u i c j:=by
 unfold padCI pad
 by_cases h:j<27
 · rw [if_pos h,if_pos h];rfl
 · rw [if_neg h,if_neg h,ev_zero]
theorem ev_vx (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):
 D6RankTwo539.ev e u i (vxI k)=dot (List.range 51) (v e u i) (x0 e u i k):=by
 unfold vxI
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i j
 · intro j hj;exact ev_t0 e u i k j
theorem ev_wx (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):
 D6RankTwo539.ev e u i (wxI k)=dot (List.range 51) (w e u i) (x0 e u i k):=by
 unfold wxI
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_w e u i j
 · intro j hj;exact ev_t0 e u i k j
theorem ev_updated (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k j:Nat):
 D6RankTwo539.ev e u i (updatedI k j)=newX e u i k j:=by
 unfold updatedI newX kernelUpdate
 dsimp only
 simp only [ev_sub,ev_mul e u i hu hi,ev_t0,ev_pad,ev_vx e u i hu hi,ev_wx e u i hu hi]
 rw [←det_eval e u i hu hi,←b22_eval e u i hu hi,←b21_eval e u i hu hi,←b11_eval e u i hu hi,←b12_eval e u i hu hi]
 rw [dot_pad,dot_pad,dot_pad,dot_pad]
 rfl
theorem eval_cross (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k j:Nat)(h:crossI k j):
 e.f (D6Direct539Data.lc[k]?.getD 0)*newX e u i k j=
 det e u i*e.f (D6Direct536Data.lc[k]?.getD 0)*D6RankTwo539Base.physical e u i k j:=by
 unfold crossI at h
 have H:=congrArg (D6RankTwo539.ev e u i) h
 rw [ev_scale,ev_updated e u i hu hi,ev_mul e u i hu hi,ev_scale,ev_t1,←det_eval e u i hu hi] at H
 grind
#print axioms ev_scale
#print axioms ev_pad
#print axioms ev_vx
#print axioms ev_wx
#print axioms ev_updated
#print axioms eval_cross
end D6RankTwo539Coeff

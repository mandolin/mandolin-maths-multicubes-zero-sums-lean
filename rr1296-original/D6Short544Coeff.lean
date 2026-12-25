import D6Short544Anchor
import D6RankTwo538Sparse
namespace D6Short544Coeff
open D6Short544Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (j:Nat):Six Int:=D6Short543Cache20.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct544Data.rowAt 9 j) (D6Direct543Data.rowAt 20 j)
def Vfull : List (Nat×Six Int):=[(0,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(18,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(20,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 45) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 45) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct543Data.weightAt j) (D6Direct543Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct544Data.weightAt j) (D6Direct544Data.colAt j k)
def padCI (j:Nat):Six Int:=if j<21 then oldColI j else zero6
def J (k:Nat):Six Int:=(#[⟨⟨24323894845440,(-23491023429632),3453933404160⟩,⟨0,0,0⟩⟩,⟨⟨(-11625875931136),116231520256000,(-85565242277888)⟩,⟨0,0,0⟩⟩,⟨⟨(-2890722492416),(-23542173417472),19835963596800⟩,⟨0,0,0⟩⟩,⟨⟨12778664378368,41219332767744,(-43139962683392)⟩,⟨0,0,0⟩⟩,⟨⟨(-67510730113024),30176112476160,15421408526336⟩,⟨0,0,0⟩⟩,⟨⟨62001070800896,(-30593890222080),(-23871505481728)⟩,⟨0,0,0⟩⟩,⟨⟨(-575365450006528),(-10152775024640),343527888125952⟩,⟨0,0,0⟩⟩,⟨⟨1347349986017280,793018072825856,(-1539759275769856)⟩,⟨0,0,0⟩⟩,⟨⟨(-3455444628537344),(-121256307326976),2211572299857920⟩,⟨0,0,0⟩⟩,⟨⟨3850862121189376,(-10351542112092160),5987646314643456⟩,⟨0,0,0⟩⟩,⟨⟨(-13253640782348288),50198734851538944,(-30569324292866048)⟩,⟨0,0,0⟩⟩,⟨⟨50727426293760,(-134128128458752),96778812407808⟩,⟨0,0,0⟩⟩,⟨⟨(-23748059774976),68594781151232,(-27875090358272)⟩,⟨0,0,0⟩⟩,⟨⟨188091155382272,(-21834016669696),(-77855129927680)⟩,⟨0,0,0⟩⟩,⟨⟨(-94805627404288),129554516213760,(-20621545373696)⟩,⟨0,0,0⟩⟩,⟨⟨(-12266570039296),(-17787482529792),31555603521536⟩,⟨0,0,0⟩⟩,⟨⟨53347214557184,115485091905536,(-109452574064640)⟩,⟨0,0,0⟩⟩,⟨⟨(-65086110892032),(-219841973846016),242915968581632⟩,⟨0,0,0⟩⟩,⟨⟨(-775259174731776),854577868898304,(-145931445665792)⟩,⟨0,0,0⟩⟩,⟨⟨2014785685422080,(-2240571704737792),547041094664192⟩,⟨0,0,0⟩⟩,⟨⟨(-1523950861942784),2234909088284672,(-916915122864128)⟩,⟨0,0,0⟩⟩,⟨⟨(-26297810484723712),2936496366026752,13792972509806592⟩,⟨0,0,0⟩⟩,⟨⟨105566941220962304,(-11662129156325376),(-57324345283837952)⟩,⟨0,0,0⟩⟩,⟨⟨(-162601944827822080),34133191975501824,79712176987701248⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def jI (k:Nat):Six Int:=dotI (List.range 45) vI (t1I k)
theorem j_sparse (k:Nat):jI k=sparseDot Vfull (t1I k):=by unfold jI;rw [dot_vfull]
def aI (k:Nat):Int:=D6Direct544Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct543Data.lc[k]?.getD 0
def dI:Int:=D6Short543ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI j) (J k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct543Data.weightAt j)*D6Short544Anchor.ev e u i (D6Direct543Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct544Data.weightAt j)*D6Short544Anchor.ev e u i (D6Direct544Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(_ j:Nat):K:=if j<21 then oldC e u i j 9 else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short544Anchor.ev e u i (scale6 a x)=e.f a*D6Short544Anchor.ev e u i x:=by
 unfold D6Short544Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short544Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short544Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Nat)(hj:j<21):
 D6Short544Anchor.ev e u i (oldColI j)=oldC e u i j 9:=by
 change D6Short543Anchor.ev e u i (D6Short543Cache20.col j)=D6Short543Reusable.reusableC e u i j 20
 exact D6Short543Cache20.actual_column20 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat):
 D6Short544Anchor.ev e u i (padCI j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<21
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi j h
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem ev_v (e:Emb Int K)(u i:K)(p j:Nat):D6Short544Anchor.ev e u i (vI j)=V e u i p j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short543Anchor.newA
 exact ev_sub e u i _ _
theorem ev_j (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k p:Nat):D6Short544Anchor.ev e u i (jI k)=dot (List.range 45) (V e u i p) (physical1 e u i k):=by
 unfold jI
 change D6RankTwo538.ev e u i (dotI (List.range 45) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i p j
 · intro j hj;exact ev_t1 e u i k j
#print axioms vfull_exact
#print axioms dot_vfull
#print axioms ev_scale
#print axioms ev_oldCol
#print axioms ev_pad
#print axioms ev_j
end D6Short544Coeff

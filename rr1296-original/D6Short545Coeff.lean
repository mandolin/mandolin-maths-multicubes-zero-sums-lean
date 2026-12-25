import D6Short545Anchor
import D6RankTwo538Sparse
namespace D6Short545Coeff
open D6Short545Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (j:Nat):Six Int:=D6Short544Cache20.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct524Data.r10) (D6Direct522Data.lookup j D6Direct524Data.r19)
def Vfull : List (Nat×Six Int):=[(0,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(18,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(20,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 45) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 45) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct544Data.weightAt j) (D6Direct544Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct545Data.weightAt j) (D6Direct545Data.colAt j k)
def padCI (j:Nat):Six Int:=if j<21 then oldColI j else zero6
def J (k:Nat):Six Int:=(#[⟨⟨21816514117632,(-4330167533568),(-10109118922752)⟩,⟨0,0,0⟩⟩,⟨⟨(-29445925699584),15578196934656,7825630298112⟩,⟨0,0,0⟩⟩,⟨⟨9166160363520,(-5746422792192),(-829252681728)⟩,⟨0,0,0⟩⟩,⟨⟨(-11502653571072),16927504859136,(-5356866158592)⟩,⟨0,0,0⟩⟩,⟨⟨4360070922240,(-14812770631680),9611920982016⟩,⟨0,0,0⟩⟩,⟨⟨(-1155648061440),27293306486784,(-17559011819520)⟩,⟨0,0,0⟩⟩,⟨⟨(-14525027057664),(-43939057238016),49219376480256⟩,⟨0,0,0⟩⟩,⟨⟨127899395162112,132548474437632,(-185088749862912)⟩,⟨0,0,0⟩⟩,⟨⟨(-889582503591936),(-66032195076096),546512589815808⟩,⟨0,0,0⟩⟩,⟨⟨3433391283240960,(-1583222212263936),(-1092454962954240)⟩,⟨0,0,0⟩⟩,⟨⟨(-9624256600080384),7729393296211968,(-120937415442432)⟩,⟨0,0,0⟩⟩,⟨⟨180443332214784,(-37007867019264),(-84006817431552)⟩,⟨0,0,0⟩⟩,⟨⟨(-160678951550976),65798424625152,50019541155840⟩,⟨0,0,0⟩⟩,⟨⟨82724392943616,(-38235380367360),(-21326275706880)⟩,⟨0,0,0⟩⟩,⟨⟨(-182223368749056),103541611364352,34350272839680⟩,⟨0,0,0⟩⟩,⟨⟨188932798709760,(-111608244731904),(-27572220887040)⟩,⟨0,0,0⟩⟩,⟨⟨(-176744903245824),123671300308992,14667831017472⟩,⟨0,0,0⟩⟩,⟨⟨299852696518656,(-249504328777728),11645632512000⟩,⟨0,0,0⟩⟩,⟨⟨(-555247676030976),545801141747712,(-73314464169984)⟩,⟨0,0,0⟩⟩,⟨⟨1172947598573568,(-1309568923336704),343364174610432⟩,⟨0,0,0⟩⟩,⟨⟨(-2240908873433088),3218006728507392,(-1021967942025216)⟩,⟨0,0,0⟩⟩,⟨⟨2427175635517440,(-7422913019904000),4343945493479424⟩,⟨0,0,0⟩⟩,⟨⟨3647921989877760,13984295980892160,(-14314330008846336)⟩,⟨0,0,0⟩⟩,⟨⟨(-36885277100212224),(-12522877655973888),30330003212206080⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def jI (k:Nat):Six Int:=dotI (List.range 45) vI (t1I k)
theorem j_sparse (k:Nat):jI k=sparseDot Vfull (t1I k):=by unfold jI;rw [dot_vfull]
def aI (k:Nat):Int:=D6Direct545Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct544Data.lc[k]?.getD 0
def dI:Six Int:=D6Short544ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (bI k) (mul6 dI (t1I k j))
def shortR (k j:Nat):Six Int:=sub6I (scale6 (aI k) (mul6 dI (t0I k j))) (scale6 (bI k) (mul6 (padCI j) (J k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct544Data.weightAt j)*D6Short545Anchor.ev e u i (D6Direct544Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct545Data.weightAt j)*D6Short545Anchor.ev e u i (D6Direct545Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(_ j:Nat):K:=if j<21 then oldC e u i j 10 else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short545Anchor.ev e u i (scale6 a x)=e.f a*D6Short545Anchor.ev e u i x:=by
 unfold D6Short545Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short545Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short545Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Nat)(hj:j<21):
 D6Short545Anchor.ev e u i (oldColI j)=oldC e u i j 10:=by
 change D6Short544Anchor.ev e u i (D6Short544Cache20.col j)=D6Short544Reusable.reusableC e u i j 20
 exact D6Short544Cache20.actual_column20 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat):
 D6Short545Anchor.ev e u i (padCI j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<21
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi j h
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem old20_base (j:Nat)(hj:j<45):D6Direct544Data.rowAt 20 j=D6Direct522Data.lookup j D6Direct524Data.r19:=by
 rw [D6Direct544Source.rowAt_source 20 j (by decide) hj]
 have H:=D6Direct524OriginalDense.rowAt_source 19 j (by decide) hj
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r19_exact] at H
 exact H.symm
theorem ev_v (e:Emb Int K)(u i:K)(p j:Nat)(hj:j<45):D6Short545Anchor.ev e u i (vI j)=V e u i p j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short544Anchor.newA
 change D6Short545Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct524Data.r10) (D6Direct522Data.lookup j D6Direct524Data.r19))=
   D6Short545Anchor.ev e u i (D6Direct545Data.rowAt 10 j)-D6Short545Anchor.ev e u i (D6Direct544Data.rowAt 20 j)
 unfold D6Direct545Data.rowAt
 rw [D6Direct545Data.r10_exact,old20_base j hj]
 exact ev_sub e u i _ _
theorem ev_j (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k p:Nat):D6Short545Anchor.ev e u i (jI k)=dot (List.range 45) (V e u i p) (physical1 e u i k):=by
 unfold jI
 change D6RankTwo538.ev e u i (dotI (List.range 45) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i p j (List.mem_range.mp hj)
 · intro j hj;exact ev_t1 e u i k j
theorem ev_dI (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):D6Short545Anchor.ev e u i dI=d0 e u i:=D6Short544ReusableCoeff.reusableDI_eval e u i hu hi
#print axioms ev_dI
#print axioms vfull_exact
#print axioms dot_vfull
#print axioms ev_scale
#print axioms ev_oldCol
#print axioms ev_pad
#print axioms ev_j
end D6Short545Coeff

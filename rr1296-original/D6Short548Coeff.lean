import D6Short548Anchor
import D6RankTwo538Sparse
namespace D6Short548Coeff
open D6Short548Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (j:Nat):Six Int:=D6Short547Cache23.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct530Data.r10) (D6Direct522Data.lookup j D6Direct529Data.r23)
def Vfull : List (Nat×Six Int):=[(19,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 48) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 48) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct547Data.weightAt j) (D6Direct547Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct548Data.weightAt j) (D6Direct548Data.colAt j k)
def padCI (j:Nat):Six Int:=if j<24 then oldColI j else zero6
def J (k:Nat):Six Int:=(#[⟨⟨-14403332603904,26223155675136,-11944089255936⟩,⟨0,0,0⟩⟩,⟨⟨22695213072384,-49611653971968,24636754526208⟩,⟨0,0,0⟩⟩,⟨⟨-38139031977984,73885378609152,-35269457018880⟩,⟨0,0,0⟩⟩,⟨⟨9848979456000,-51337866706944,33785082150912⟩,⟨0,0,0⟩⟩,⟨⟨40957752115200,22914933719040,-46549305458688⟩,⟨0,0,0⟩⟩,⟨⟨-480060252880896,139265880096768,185156252467200⟩,⟨0,0,0⟩⟩,⟨⟨2235835094138880,-486388535918592,-1035091054166016⟩,⟨0,0,0⟩⟩,⟨⟨-7224567351214080,1415189917335552,3429877498773504⟩,⟨0,0,0⟩⟩,⟨⟨12363984204201984,-6174487508680704,-2803262143070208⟩,⟨0,0,0⟩⟩,⟨⟨-4933016447090688,33632402345558016,-23373367883071488⟩,⟨0,0,0⟩⟩,⟨⟨-681248590331904,147163841298432,316742631555072⟩,⟨0,0,0⟩⟩,⟨⟨596734494769152,-286174502584320,-144079347056640⟩,⟨0,0,0⟩⟩,⟨⟨-311232427819008,197962231971840,41318881001472⟩,⟨0,0,0⟩⟩,⟨⟨742338334359552,-435523735781376,-117183102517248⟩,⟨0,0,0⟩⟩,⟨⟨-820786955943936,490090677927936,132481340473344⟩,⟨0,0,0⟩⟩,⟨⟨362385433460736,-239058684346368,-36805613813760⟩,⟨0,0,0⟩⟩,⟨⟨-555381482520576,476381077438464,-25244382265344⟩,⟨0,0,0⟩⟩,⟨⟨818234331758592,-1024738151104512,303090245959680⟩,⟨0,0,0⟩⟩,⟨⟨-1683179447255040,2579929741393920,-980258565390336⟩,⟨0,0,0⟩⟩,⟨⟨4346849838759936,-6884978366349312,2725070800158720⟩,⟨0,0,0⟩⟩,⟨⟨-9538175124897792,15540801798930432,-6373935493939200⟩,⟨0,0,0⟩⟩,⟨⟨4713620057358336,-23246176341983232,15390890061201408⟩,⟨0,0,0⟩⟩,⟨⟨72739295059771392,1619945028845568,-46923048170815488⟩,⟨0,0,0⟩⟩,⟨⟨-322456258256830464,85395813433344000,136922142716461056⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def jI (k:Nat):Six Int:=dotI (List.range 48) vI (t1I k)
theorem j_sparse (k:Nat):jI k=sparseDot Vfull (t1I k):=by unfold jI;rw [dot_vfull]
def aI (k:Nat):Int:=D6Direct548Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct547Data.lc[k]?.getD 0
def dI:Six Int:=scalarI D6Short547ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (bI k) (mul6 dI (t1I k j))
def shortR (k j:Nat):Six Int:=sub6I (scale6 (aI k) (mul6 dI (t0I k j))) (scale6 (bI k) (mul6 (padCI j) (J k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct547Data.weightAt j)*D6Short548Anchor.ev e u i (D6Direct547Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct548Data.weightAt j)*D6Short548Anchor.ev e u i (D6Direct548Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(_ j:Nat):K:=if j<24 then oldC e u i j 10 else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short548Anchor.ev e u i (scale6 a x)=e.f a*D6Short548Anchor.ev e u i x:=by
 unfold D6Short548Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short548Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short548Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Nat)(hj:j<24):
 D6Short548Anchor.ev e u i (oldColI j)=oldC e u i j 10:=by
 change D6Short547Anchor.ev e u i (D6Short547Cache23.col j)=D6Short547Reusable.reusableC e u i j 23
 exact D6Short547Cache23.actual_column23 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat):
 D6Short548Anchor.ev e u i (padCI j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<24
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi j h
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem old23_base (j:Nat)(hj:j<48):D6Direct547Data.rowAt 23 j=D6Direct522Data.lookup j D6Direct529Data.r23:=by
 rw [D6Direct547SourceAll.rowAt_source 23 j (by decide) hj]
 have H:=D6Direct529OriginalDense.rowAt_source 23 j (by decide) hj
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r23_exact] at H
 exact H.symm
theorem ev_v (e:Emb Int K)(u i:K)(p j:Nat)(hj:j<48):D6Short548Anchor.ev e u i (vI j)=V e u i p j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short547Anchor.newA
 change D6Short548Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct530Data.r10) (D6Direct522Data.lookup j D6Direct529Data.r23))=
   D6Short548Anchor.ev e u i (D6Direct548Data.rowAt 10 j)-D6Short548Anchor.ev e u i (D6Direct547Data.rowAt 23 j)
 unfold D6Direct548Data.rowAt
 rw [D6Direct548Data.r10_exact,old23_base j hj]
 exact ev_sub e u i _ _
theorem ev_j (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k p:Nat):D6Short548Anchor.ev e u i (jI k)=dot (List.range 48) (V e u i p) (physical1 e u i k):=by
 unfold jI
 change D6RankTwo538.ev e u i (dotI (List.range 48) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i p j (List.mem_range.mp hj)
 · intro j hj;exact ev_t1 e u i k j
theorem ev_dI (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):D6Short548Anchor.ev e u i dI=d0 e u i:=by
 change D6RankTwo538.ev e u i (scalarI D6Short547ReusableCoeff.reusableDI)=_
 rw [ev_scalar];exact D6Short547ReusableCoeff.reusableDI_eval e
#print axioms ev_dI
#print axioms vfull_exact
#print axioms dot_vfull
#print axioms ev_scale
#print axioms ev_oldCol
#print axioms ev_pad
#print axioms ev_j
end D6Short548Coeff

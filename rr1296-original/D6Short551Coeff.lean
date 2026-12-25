import D6Short551Anchor
import D6RankTwo538Sparse
namespace D6Short551Coeff
open D6Short551Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (j:Nat):Six Int:=D6Short550Cache23.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct530Data.r10) (D6Direct522Data.lookup j D6Direct529Data.r23)
def Vfull : List (Nat×Six Int):=[(19,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 48) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 48) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct550Data.weightAt j) (D6Direct550Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct551Data.weightAt j) (D6Direct551Data.colAt j k)
def padCI (j:Nat):Six Int:=if j<24 then oldColI j else zero6
def J (k:Nat):Six Int:=(#[⟨⟨377011495610941440,26327877425865687040,-22842924390048071680⟩,⟨0,0,0⟩⟩,⟨⟨-14900227601667686400,1763424329165045760,6604918033776721920⟩,⟨0,0,0⟩⟩,⟨⟨7201277259579064320,16933778584381030400,-21775952275872317440⟩,⟨0,0,0⟩⟩,⟨⟨-67258739785800744960,25981310606743306240,17035641463789486080⟩,⟨0,0,0⟩⟩,⟨⟨6309385417006514176,1655660031504285696,-8648973400235442176⟩,⟨0,0,0⟩⟩,⟨⟨-191454321609080045568,63090240621993525248,62788346408989884416⟩,⟨0,0,0⟩⟩,⟨⟨2271947515128331632640,-859355202012926443520,-817271149647733719040⟩,⟨0,0,0⟩⟩,⟨⟨-2352080790931971768320,4236462017354158571520,-1830774415483619246080⟩,⟨0,0,0⟩⟩,⟨⟨-3803184833061044879360,-10252997821087864586240,11134143032183787356160⟩,⟨0,0,0⟩⟩,⟨⟨9875882041074243338240,27893618082406402621440,-27286292463433809920000⟩,⟨0,0,0⟩⟩,⟨⟨-270845467557606850560,170714909588841758720,47658813781043118080⟩,⟨0,0,0⟩⟩,⟨⟨285455590309566873600,-194661653704375009280,-11871306549211136000⟩,⟨0,0,0⟩⟩,⟨⟨-168251779198357012480,205158340318969856000,-43049600681844572160⟩,⟨0,0,0⟩⟩,⟨⟨170590357631201443840,-179826850760925511680,48887659307861442560⟩,⟨0,0,0⟩⟩,⟨⟨-12848065478212059136,20114366286709194752,-6668974420126760960⟩,⟨0,0,0⟩⟩,⟨⟨18884101289478979584,-33952302743631298560,16993992096274120704⟩,⟨0,0,0⟩⟩,⟨⟨-44796405953817870336,80028894490758742016,-31888150091502583808⟩,⟨0,0,0⟩⟩,⟨⟨35798068086865395712,-181129193358959837184,126912858191126200320⟩,⟨0,0,0⟩⟩,⟨⟨-277501676630072360960,1916493281700279746560,-1310872217673928540160⟩,⟨0,0,0⟩⟩,⟨⟨-618280469014448701440,-3783010554678256599040,3365475569579010293760⟩,⟨0,0,0⟩⟩,⟨⟨2283384590807618027520,5218324783771984855040,-5922264568833685585920⟩,⟨0,0,0⟩⟩,⟨⟨-36674745172043057070080,5020931773887183585280,18723905524767129600000⟩,⟨0,0,0⟩⟩,⟨⟨104001251511776743260160,-31070446779756026265600,-39042583828405703147520⟩,⟨0,0,0⟩⟩,⟨⟨-61906836181964438896640,91307039506323828899840,-23586410638078902272000⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def jI (k:Nat):Six Int:=dotI (List.range 48) vI (t1I k)
theorem j_sparse (k:Nat):jI k=sparseDot Vfull (t1I k):=by unfold jI;rw [dot_vfull]
def aI (k:Nat):Int:=D6Direct551Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct550Data.lc[k]?.getD 0
def dI:Six Int:=scalarI D6Short550ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (bI k) (mul6 dI (t1I k j))
def shortR (k j:Nat):Six Int:=sub6I (scale6 (aI k) (mul6 dI (t0I k j))) (scale6 (bI k) (mul6 (padCI j) (J k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct550Data.weightAt j)*D6Short551Anchor.ev e u i (D6Direct550Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct551Data.weightAt j)*D6Short551Anchor.ev e u i (D6Direct551Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(_ j:Nat):K:=if j<24 then oldC e u i j 10 else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short551Anchor.ev e u i (scale6 a x)=e.f a*D6Short551Anchor.ev e u i x:=by
 unfold D6Short551Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short551Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short551Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Nat)(hj:j<24):
 D6Short551Anchor.ev e u i (oldColI j)=oldC e u i j 10:=by
 change D6Short550Anchor.ev e u i (D6Short550Cache23.col j)=D6Short550Reusable.reusableC e u i j 23
 exact D6Short550Cache23.actual_column23 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat):
 D6Short551Anchor.ev e u i (padCI j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<24
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi j h
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem old23_base (j:Nat)(hj:j<48):D6Direct550Data.rowAt 23 j=D6Direct522Data.lookup j D6Direct529Data.r23:=by
 rw [D6Direct550SourceAll.rowAt_source 23 j (by decide) hj]
 have H:=D6Direct529OriginalDense.rowAt_source 23 j (by decide) hj
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r23_exact] at H
 exact H.symm
theorem ev_v (e:Emb Int K)(u i:K)(p j:Nat)(hj:j<48):D6Short551Anchor.ev e u i (vI j)=V e u i p j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short550Anchor.newA
 change D6Short551Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct530Data.r10) (D6Direct522Data.lookup j D6Direct529Data.r23))=
   D6Short551Anchor.ev e u i (D6Direct551Data.rowAt 10 j)-D6Short551Anchor.ev e u i (D6Direct550Data.rowAt 23 j)
 unfold D6Direct551Data.rowAt
 rw [D6Direct551Data.r10_exact,old23_base j hj]
 exact ev_sub e u i _ _
theorem ev_j (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k p:Nat):D6Short551Anchor.ev e u i (jI k)=dot (List.range 48) (V e u i p) (physical1 e u i k):=by
 unfold jI
 change D6RankTwo538.ev e u i (dotI (List.range 48) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i p j (List.mem_range.mp hj)
 · intro j hj;exact ev_t1 e u i k j
theorem ev_dI (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):D6Short551Anchor.ev e u i dI=d0 e u i:=by
 change D6RankTwo538.ev e u i (scalarI D6Short550ReusableCoeff.reusableDI)=_
 rw [ev_scalar];exact D6Short550ReusableCoeff.reusableDI_eval e
#print axioms ev_dI
#print axioms vfull_exact
#print axioms dot_vfull
#print axioms ev_scale
#print axioms ev_oldCol
#print axioms ev_pad
#print axioms ev_j
end D6Short551Coeff

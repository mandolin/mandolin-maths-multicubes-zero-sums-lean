import D6Short546Anchor
import D6RankTwo538Sparse
namespace D6Short546Coeff
open D6Short546Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (p j:Nat):Six Int:=if p=11 then D6Short543Cache19.col j else D6Short543Cache20.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct528Data.r11) (D6Direct522Data.lookup j D6Direct525Data.r19)
def wI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct528Data.r12) (D6Direct522Data.lookup j D6Direct525Data.r20)
def Vfull:List (Nat×Six Int):=[(0,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(20,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 45) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 45) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def Wfull:List (Nat×Six Int):=[(17,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(20,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩)]
theorem wfull_exact:sparseRows (List.range 45) wI=Wfull:=by decide +kernel
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 45) wI g=sparseDot Wfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,wfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct543Data.weightAt j) (D6Direct543Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct546Data.weightAt j) (D6Direct546Data.colAt j k)
def padCI (p j:Nat):Six Int:=if j<21 then oldColI p j else zero6
def J0 (k:Nat):Six Int:=(#[⟨⟨9306489470976,5116002484224,-9469423792128⟩,⟨0,0,0⟩⟩,⟨⟨4943044165632,-12559594315776,7405091745792⟩,⟨0,0,0⟩⟩,⟨⟨-7697531092992,16304287703040,-7673006555136⟩,⟨0,0,0⟩⟩,⟨⟨14709600731136,-6587312627712,-3302381961216⟩,⟨0,0,0⟩⟩,⟨⟨58212433920,-347038457856,266036920320⟩,⟨0,0,0⟩⟩,⟨⟨-53487035547648,57858795700224,-11001226346496⟩,⟨0,0,0⟩⟩,⟨⟨239631569190912,-139070291214336,-37780558528512⟩,⟨0,0,0⟩⟩,⟨⟨-927601051041792,284167742226432,365778913689600⟩,⟨0,0,0⟩⟩,⟨⟨1359184494329856,178508700057600,-972581794480128⟩,⟨0,0,0⟩⟩,⟨⟨3712580502159360,-725710960852992,-1669691208105984⟩,⟨0,0,0⟩⟩,⟨⟨-19250050548891648,-7864112270278656,18521595700051968⟩,⟨0,0,0⟩⟩,⟨⟨13102802092032,62368040239104,-56219546800128⟩,⟨0,0,0⟩⟩,⟨⟨50363475443712,-71441064886272,27926974562304⟩,⟨0,0,0⟩⟩,⟨⟨-76834885386240,40214621896704,18882445811712⟩,⟨0,0,0⟩⟩,⟨⟨18554371473408,7191713439744,-16562346577920⟩,⟨0,0,0⟩⟩,⟨⟨60834879356928,-20235995086848,-21458112577536⟩,⟨0,0,0⟩⟩,⟨⟨-3859937181696,519826440192,2032489390080⟩,⟨0,0,0⟩⟩,⟨⟨182832069476352,66891775475712,-167035275362304⟩,⟨0,0,0⟩⟩,⟨⟨-39258508689408,-375032434655232,325206174400512⟩,⟨0,0,0⟩⟩,⟨⟨-642621969137664,1003907835887616,-390144127598592⟩,⟨0,0,0⟩⟩,⟨⟨1269789221191680,-1098344112586752,62282331979776⟩,⟨0,0,0⟩⟩,⟨⟨5061212219375616,-7046832473505792,2412017674616832⟩,⟨0,0,0⟩⟩,⟨⟨-48350969516261376,34831517356130304,3080360066285568⟩,⟨0,0,0⟩⟩,⟨⟨120221897198665728,-43695122876989440,-39931389781475328⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j0I (k:Nat):Six Int:=dotI (List.range 45) vI (t1I k)
theorem j0_sparse (k:Nat):j0I k=sparseDot Vfull (t1I k):=by unfold j0I;rw [dot_vfull]
def J1 (k:Nat):Six Int:=(#[⟨⟨-2286869864448,-3575911514112,3000801976320⟩,⟨0,0,0⟩⟩,⟨⟨-9642206994432,13764090396672,-6475537440768⟩,⟨0,0,0⟩⟩,⟨⟨7429921062912,-14883120611328,5715383083008⟩,⟨0,0,0⟩⟩,⟨⟨-11905721155584,9321571418112,-2373260722176⟩,⟨0,0,0⟩⟩,⟨⟨-451466330112,378567131136,-109570252800⟩,⟨0,0,0⟩⟩,⟨⟨45376508166144,-48476612689920,4937280897024⟩,⟨0,0,0⟩⟩,⟨⟨-240426866343936,96307709411328,62782799708160⟩,⟨0,0,0⟩⟩,⟨⟨762997577023488,-97608864497664,-432420650090496⟩,⟨0,0,0⟩⟩,⟨⟨-1388880721870848,-85705901998080,863028059308032⟩,⟨0,0,0⟩⟩,⟨⟨-2041587686178816,-1430887856603136,2192326221889536⟩,⟨0,0,0⟩⟩,⟨⟨10942528641564672,13067573907161088,-17555279528853504⟩,⟨0,0,0⟩⟩,⟨⟨-10332595519488,-54242549219328,46907921399808⟩,⟨0,0,0⟩⟩,⟨⟨-39992122687488,61495357587456,-28445476159488⟩,⟨0,0,0⟩⟩,⟨⟨68778054991872,-24937565700096,-26776226660352⟩,⟨0,0,0⟩⟩,⟨⟨-19421094346752,4218996817920,8227250700288⟩,⟨0,0,0⟩⟩,⟨⟨-56655865528320,5252827889664,32159458492416⟩,⟨0,0,0⟩⟩,⟨⟨3137693859840,179889291264,-2080471941120⟩,⟨0,0,0⟩⟩,⟨⟨-147575176691712,-75550611800064,153575351648256⟩,⟨0,0,0⟩⟩,⟨⟨-76455348338688,351731948519424,-232477121839104⟩,⟨0,0,0⟩⟩,⟨⟨710464535396352,-979816701100032,329741014401024⟩,⟨0,0,0⟩⟩,⟨⟨-837455019245568,973446319177728,-236643351527424⟩,⟨0,0,0⟩⟩,⟨⟨-7918422468329472,5224964679008256,752240204709888⟩,⟨0,0,0⟩⟩,⟨⟨49197160181268480,-25787527181893632,-11274498267414528⟩,⟨0,0,0⟩⟩,⟨⟨-107255033204047872,36260984616124416,36337206360539136⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j1I (k:Nat):Six Int:=dotI (List.range 45) wI (t1I k)
theorem j1_sparse (k:Nat):j1I k=sparseDot Wfull (t1I k):=by unfold j1I;rw [dot_wfull]
def aI (k:Nat):Int:=D6Direct546Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct543Data.lc[k]?.getD 0
def dI:Int:=D6Short543ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI 11 j) (J0 k)))) (scale6 (bI k) (mul6 (padCI 12 j) (J1 k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct543Data.weightAt j)*D6Short546Anchor.ev e u i (D6Direct543Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct546Data.weightAt j)*D6Short546Anchor.ev e u i (D6Direct546Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(p j:Nat):K:=if j<21 then oldC e u i j p else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short546Anchor.ev e u i (scale6 a x)=e.f a*D6Short546Anchor.ev e u i x:=by
 unfold D6Short546Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short546Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short546Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hj:j<21)(hp:p=11∨p=12):
 D6Short546Anchor.ev e u i (oldColI p j)=oldC e u i j p:=by
 rcases hp with h|h
 · subst p;change D6Short543Anchor.ev e u i (D6Short543Cache19.col j)=D6Short543Reusable.reusableC e u i j 19
   exact D6Short543Cache19.actual_column19 e u i hu hi ⟨j,hj⟩
 · subst p;change D6Short543Anchor.ev e u i (D6Short543Cache20.col j)=D6Short543Reusable.reusableC e u i j 20
   exact D6Short543Cache20.actual_column20 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hp:p=11∨p=12):
 D6Short546Anchor.ev e u i (padCI p j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<21
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi p j h hp
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem old19_base (j:Nat):D6Direct543Data.rowAt 19 j=D6Direct522Data.lookup j D6Direct525Data.r19:=by
 unfold D6Direct543Data.rowAt
 rw [D6Direct543Data.r19_exact];unfold D6Direct543Data.r19;rw [D6Direct525Data.r19_exact]
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6Short546Anchor.ev e u i (vI j)=V e u i 11 j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short543Anchor.newA
 change D6Short546Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct528Data.r11) (D6Direct522Data.lookup j D6Direct525Data.r19))=
   D6Short546Anchor.ev e u i (D6Direct546Data.rowAt 11 j)-D6Short546Anchor.ev e u i (D6Direct543Data.rowAt 19 j)
 unfold D6Direct546Data.rowAt
 rw [D6Direct546Data.r11_exact,old19_base j]
 exact ev_sub e u i _ _
theorem ev_j0 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short546Anchor.ev e u i (j0I k)=dot (List.range 45) (V e u i 11) (physical1 e u i k):=by
 unfold j0I
 change D6RankTwo538.ev e u i (dotI (List.range 45) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem old20_base (j:Nat):D6Direct543Data.rowAt 20 j=D6Direct522Data.lookup j D6Direct525Data.r20:=by
 unfold D6Direct543Data.rowAt
 rw [D6Direct543Data.r20_exact];unfold D6Direct543Data.r20;rw [D6Direct525Data.r20_exact]
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6Short546Anchor.ev e u i (wI j)=V e u i 12 j:=by
 unfold wI V newA oldA D6RankListPermutationCore.rowPerm D6Short543Anchor.newA
 change D6Short546Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct528Data.r12) (D6Direct522Data.lookup j D6Direct525Data.r20))=
   D6Short546Anchor.ev e u i (D6Direct546Data.rowAt 12 j)-D6Short546Anchor.ev e u i (D6Direct543Data.rowAt 20 j)
 unfold D6Direct546Data.rowAt
 rw [D6Direct546Data.r12_exact,old20_base j]
 exact ev_sub e u i _ _
theorem ev_j1 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short546Anchor.ev e u i (j1I k)=dot (List.range 45) (V e u i 12) (physical1 e u i k):=by
 unfold j1I
 change D6RankTwo538.ev e u i (dotI (List.range 45) wI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_w e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem ev_dI (e:Emb Int K)(u i:K):e.f dI=d0 e u i:=D6Short543ReusableCoeff.reusableDI_eval e
#print axioms ev_dI
#print axioms vfull_exact
#print axioms wfull_exact
#print axioms ev_oldCol
#print axioms ev_pad
#print axioms ev_j0
#print axioms ev_j1
end D6Short546Coeff


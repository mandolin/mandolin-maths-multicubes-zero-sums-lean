import D6Short563Anchor
import D6RankTwo538Sparse
namespace D6Short563Coeff
open D6Short563Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (j:Nat):Six Int:=D6Direct562IntegralPivotData.C j 29
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct563Data.r10) (D6Direct522Data.lookup j D6Direct562Data.r29)
def Vfull:List (Nat×Six Int):=[(21,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(35,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(37,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 54) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 54) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct562Data.weightAt j) (D6Direct562Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct563Data.weightAt j) (D6Direct563Data.colAt j k)
def padCI (j:Nat):Six Int:=if j<30 then oldColI j else zero6
def J (k:Nat):Six Int:=(#[⟨⟨88439760802850275328,-211376157419342004224,35355836032591462400⟩,⟨0,0,0⟩⟩,⟨⟨-74247022764701253632,-445705868810771628032,-255185642383381495808⟩,⟨0,0,0⟩⟩,⟨⟨403963805775542878208,283243829724487614464,120571341175649730560⟩,⟨0,0,0⟩⟩,⟨⟨3250985663190163521536,-3438976204347945517056,-970021136742985498624⟩,⟨0,0,0⟩⟩,⟨⟨1579332108044092833792,2470400539933575479296,-3058876707480633606144⟩,⟨0,0,0⟩⟩,⟨⟨-26996441964706004992,5347447429499191296,62464338034351407104⟩,⟨0,0,0⟩⟩,⟨⟨4284428047940042358784,-47727377613664366362624,12081540146423960436736⟩,⟨0,0,0⟩⟩,⟨⟨7209221626454830219264,-95550262413636088627200,63026225959631161655296⟩,⟨0,0,0⟩⟩,⟨⟨-195696486315880873984,-1378094774841402327040,-93272097017957974016⟩,⟨0,0,0⟩⟩,⟨⟨-1802080203392380305408,3179405748918706241536,2665841752399949987840⟩,⟨0,0,0⟩⟩,⟨⟨-1497532369513102180352,-1383145217806741143552,24009623808900464640⟩,⟨0,0,0⟩⟩,⟨⟨-133188333748697694208,4363387837803208507392,1499835707774041063424⟩,⟨0,0,0⟩⟩,⟨⟨-1769890749430594535424,-1197633448209803378688,-34393592188255993856⟩,⟨0,0,0⟩⟩,⟨⟨-524632028073368223744,3692611231118592704512,1052656254695700561920⟩,⟨0,0,0⟩⟩,⟨⟨-422819886873720913920,-779277065964215468032,61429832522238001152⟩,⟨0,0,0⟩⟩,⟨⟨-374273765799403192320,3249482303439940616192,225689035285145714688⟩,⟨0,0,0⟩⟩,⟨⟨-1171836387890248024064,-734699763851260461056,49788187155964493824⟩,⟨0,0,0⟩⟩,⟨⟨1160506088519309197312,3494384138478542782464,-1478576336277755133952⟩,⟨0,0,0⟩⟩,⟨⟨-3131908863655547502592,929680419671066017792,413805815764682539008⟩,⟨0,0,0⟩⟩,⟨⟨-3575805840296496857088,8086504447614013407232,-9557295685692530622464⟩,⟨0,0,0⟩⟩,⟨⟨7342130649700103094272,2505893310870720610304,5523332415953441914880⟩,⟨0,0,0⟩⟩,⟨⟨167872797593128184840192,-63197191632334329217024,-19013618774269038166016⟩,⟨0,0,0⟩⟩,⟨⟨-1207043447389281058816,51405846930683739504640,-164946837282951677345792⟩,⟨0,0,0⟩⟩,⟨⟨-218261695605355220828160,419691323163580930457600,354100770650162848595968⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def jI (k:Nat):Six Int:=dotI (List.range 54) vI (t1I k)
theorem j_sparse (k:Nat):jI k=sparseDot Vfull (t1I k):=by unfold jI;rw [dot_vfull]
def aI (k:Nat):Int:=D6Direct563Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct562Data.lc[k]?.getD 0
def dI:Int:=D6Direct562IntegralPivotData.D
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI j) (J k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct562Data.weightAt j)*D6Short563Anchor.ev e u i (D6Direct562Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct563Data.weightAt j)*D6Short563Anchor.ev e u i (D6Direct563Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(_ j:Nat):K:=if j<30 then oldC e u i j 10 else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short563Anchor.ev e u i (scale6 a x)=e.f a*D6Short563Anchor.ev e u i x:=by
 unfold D6Short563Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short563Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short563Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Nat)(hj:j<30):
 D6Short563Anchor.ev e u i (oldColI j)=oldC e u i j 10:=by rfl
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat):
 D6Short563Anchor.ev e u i (padCI j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<30
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi j h
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem ev_v (e:Emb Int K)(u i:K)(p j:Nat):D6Short563Anchor.ev e u i (vI j)=V e u i p j:=by
 unfold vI V newA oldA
 change D6Short563Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct563Data.r10) (D6Direct522Data.lookup j D6Direct562Data.r29))=D6Short563Anchor.ev e u i (D6Direct563Data.rowAt 10 j)-D6Short563Anchor.ev e u i (D6Direct562IntegralPivotData.A 29 j)
 rw [D6Direct562IntegralPivotData.A_eq 29 j (by decide)]
 unfold D6Direct563Data.rowAt D6Direct562Data.rowAt
 rw [D6Direct563Data.r10_exact,D6Direct562Data.r29_exact]
 exact ev_sub e u i _ _
theorem ev_j (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k p:Nat):D6Short563Anchor.ev e u i (jI k)=dot (List.range 54) (V e u i p) (physical1 e u i k):=by
 unfold jI
 change D6RankTwo538.ev e u i (dotI (List.range 54) vI (t1I k))=_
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
end D6Short563Coeff

import D6Short564Anchor
import D6RankTwo538Sparse
namespace D6Short564Coeff
open D6Short564Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (p j:Nat):Six Int:=if p=11 then D6Direct562IntegralPivotData.C j 9 else D6Direct562IntegralPivotData.C j 29
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct564Data.r11) (D6Direct522Data.lookup j D6Direct562Data.r9)
def wI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct564Data.r12) (D6Direct522Data.lookup j D6Direct562Data.r29)
def Vfull:List (Nat×Six Int):=[(0,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(18,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(20,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(35,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(37,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 54) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 54) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def Wfull:List (Nat×Six Int):=[(20,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(35,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(37,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩)]
theorem wfull_exact:sparseRows (List.range 54) wI=Wfull:=by decide +kernel
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 54) wI g=sparseDot Wfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,wfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct562Data.weightAt j) (D6Direct562Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct564Data.weightAt j) (D6Direct564Data.colAt j k)
def padCI (p j:Nat):Six Int:=if j<30 then oldColI p j else zero6
def J0 (k:Nat):Six Int:=(#[⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨48443293696,-152368316416,294901317632⟩,⟨0,0,0⟩⟩,⟨⟨-1147709887754550378496,3609883019692294537216,-6986749503080107999232⟩,⟨0,0,0⟩⟩,⟨⟨-56499871625044591378432,-28697644306344214790144,44507709548730385956864⟩,⟨0,0,0⟩⟩,⟨⟨117590582801107384270848,42955756533919251431424,-61068421085140339916800⟩,⟨0,0,0⟩⟩,⟨⟨56926793009834064084992,-125449501205220722475008,-891012343948449741275136⟩,⟨0,0,0⟩⟩,⟨⟨-584215917224097665253376,79075976274764439224320,2026298372237460842217472⟩,⟨0,0,0⟩⟩,⟨⟨-880849838739135737626624,1954926010378621705781248,1908016281132233157246976⟩,⟨0,0,0⟩⟩,⟨⟨18741678775194881032192,22407503619273531064320,-7802712626295886512128⟩,⟨0,0,0⟩⟩,⟨⟨-19660894269986524889088,-31298050626480658251776,8104678456804419502080⟩,⟨0,0,0⟩⟩,⟨⟨919215494791643856896,8890547007207127187456,-301965830508532989952⟩,⟨0,0,0⟩⟩,⟨⟨-1304699296233497100288,-1182349893917821894656,1041460092068501454848⟩,⟨0,0,0⟩⟩,⟨⟨385483801441853243392,-7708197113289305292800,-739494261559968464896⟩,⟨0,0,0⟩⟩,⟨⟨-20109019654962851807232,8494834233976675434496,6019400547460830855168⟩,⟨0,0,0⟩⟩,⟨⟨19723535853520998563840,-786637120687370141696,-5279906285900862390272⟩,⟨0,0,0⟩⟩,⟨⟨-6938015936363541299200,-7218408231881685401600,11691015277775691513856⟩,⟨0,0,0⟩⟩,⟨⟨-12785519917157457264640,8005045352569055543296,-6411108991874829123584⟩,⟨0,0,0⟩⟩,⟨⟨61980782330393312231424,-28634873075095055630336,14713716034321215520768⟩,⟨0,0,0⟩⟩,⟨⟨-72819484992156795404288,25249564739913889087488,-3782996101143114547200⟩,⟨0,0,0⟩⟩,⟨⟨160423212822756468457472,299100345849883707047936,-9664906411680419807232⟩,⟨0,0,0⟩⟩,⟨⟨-29568485676885755297792,-699198950659422970445824,34461797227933297803264⟩,⟨0,0,0⟩⟩,⟨⟨-5891907823114842756087808,-178253229829290782097408,825722077787625749479424⟩,⟨0,0,0⟩⟩,⟨⟨11902089588937228533366784,3153302262296273445978112,-1789291344486984690171904⟩,⟨0,0,0⟩⟩,⟨⟨18518152818034846514282496,-13265506766793275019886592,-25255440007913966219034624⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j0I (k:Nat):Six Int:=dotI (List.range 54) vI (t1I k)
theorem j0_sparse (k:Nat):j0I k=sparseDot Vfull (t1I k):=by unfold j0I;rw [dot_vfull]
def J1 (k:Nat):Six Int:=(#[⟨⟨-63377452695552,-300606585962496,25227809193984⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨7623665864517716017152,-8388712735241074114560,-3108335084738088665088⟩,⟨0,0,0⟩⟩,⟨⟨-3411332206417622335488,-16180343080072707047424,1357903076575309725696⟩,⟨0,0,0⟩⟩,⟨⟨236081425579012323803136,-125799993880762789134336,-91235204815535509340160⟩,⟨0,0,0⟩⟩,⟨⟨60989326916141728137216,-67109701881928592916480,-24866680677904709320704⟩,⟨0,0,0⟩⟩,⟨⟨-1600318331727628946374656,5204090947074206466048,1610271649960106781573120⟩,⟨0,0,0⟩⟩,⟨⟨1888651404632098590425088,-1006399951046102313074688,-729881638524284074721280⟩,⟨0,0,0⟩⟩,⟨⟨-8037068808918134095872,11802050541663311757312,8546439696871874887680⟩,⟨0,0,0⟩⟩,⟨⟨-32073628272253176643584,573272968097838071808,22977293084206922661888⟩,⟨0,0,0⟩⟩,⟨⟨-7709231495239183958016,19309429547008670760960,5739791701155090333696⟩,⟨0,0,0⟩⟩,⟨⟨-8037068808918134095872,11802050541663311757312,8546439696871874887680⟩,⟨0,0,0⟩⟩,⟨⟨-20661403391544080203776,16377784283342602174464,4820979584796002156544⟩,⟨0,0,0⟩⟩,⟨⟨-7709231495239183958016,19309429547008670760960,5739791701155090333696⟩,⟨0,0,0⟩⟩,⟨⟨2691328088151105011712,7547612940249930792960,3723515628955940290560⟩,⟨0,0,0⟩⟩,⟨⟨-20661403391544080203776,16377784283342602174464,4820979584796002156544⟩,⟨0,0,0⟩⟩,⟨⟨2116188995441214554112,12163958993342622007296,-6136541631849463480320⟩,⟨0,0,0⟩⟩,⟨⟨5382656176302210023424,15095225880499861585920,7447031257911880581120⟩,⟨0,0,0⟩⟩,⟨⟨-21188655308436786905088,118588388365474094383104,-84708471242080183910400⟩,⟨0,0,0⟩⟩,⟨⟨16929511963529716432896,97311671946740976058368,-49092333054795707842560⟩,⟨0,0,0⟩⟩,⟨⟨-103423710464689830887424,-110743141974892112510976,-80448223300955406336000⟩,⟨0,0,0⟩⟩,⟨⟨-169509242467494295240704,948707106923792755064832,-677667769936641471283200⟩,⟨0,0,0⟩⟩,⟨⟨12105008743086288323739648,-6204244014669014230892544,-1988527674823592657289216⟩,⟨0,0,0⟩⟩,⟨⟨-827389683717518647099392,-885945135799136900087808,-643585786407643250688000⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j1I (k:Nat):Six Int:=dotI (List.range 54) wI (t1I k)
theorem j1_sparse (k:Nat):j1I k=sparseDot Wfull (t1I k):=by unfold j1I;rw [dot_wfull]
def aI (k:Nat):Int:=D6Direct564Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct562Data.lc[k]?.getD 0
def dI:Int:=D6Direct562IntegralPivotData.D
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI 11 j) (J0 k)))) (scale6 (bI k) (mul6 (padCI 12 j) (J1 k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct562Data.weightAt j)*D6Short564Anchor.ev e u i (D6Direct562Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct564Data.weightAt j)*D6Short564Anchor.ev e u i (D6Direct564Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(p j:Nat):K:=if j<30 then oldC e u i j p else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short564Anchor.ev e u i (scale6 a x)=e.f a*D6Short564Anchor.ev e u i x:=by
 unfold D6Short564Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short564Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short564Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hj:j<30)(hp:p=11∨p=12):
 D6Short564Anchor.ev e u i (oldColI p j)=oldC e u i j p:=by
 rcases hp with h|h <;> subst p <;> rfl
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hp:p=11∨p=12):
 D6Short564Anchor.ev e u i (padCI p j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<30
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi p j h hp
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6Short564Anchor.ev e u i (vI j)=V e u i 11 j:=by
 unfold vI V newA oldA
 change D6Short564Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct564Data.r11) (D6Direct522Data.lookup j D6Direct562Data.r9))=D6Short564Anchor.ev e u i (D6Direct564Data.rowAt 11 j)-D6Short564Anchor.ev e u i (D6Direct562IntegralPivotData.A 9 j)
 rw [D6Direct562IntegralPivotData.A_eq 9 j (by decide)]
 unfold D6Direct564Data.rowAt D6Direct562Data.rowAt
 rw [D6Direct564Data.r11_exact,D6Direct562Data.r9_exact]
 exact ev_sub e u i _ _
theorem ev_j0 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short564Anchor.ev e u i (j0I k)=dot (List.range 54) (V e u i 11) (physical1 e u i k):=by
 unfold j0I
 change D6RankTwo538.ev e u i (dotI (List.range 54) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6Short564Anchor.ev e u i (wI j)=V e u i 12 j:=by
 unfold wI V newA oldA
 change D6Short564Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct564Data.r12) (D6Direct522Data.lookup j D6Direct562Data.r29))=D6Short564Anchor.ev e u i (D6Direct564Data.rowAt 12 j)-D6Short564Anchor.ev e u i (D6Direct562IntegralPivotData.A 29 j)
 rw [D6Direct562IntegralPivotData.A_eq 29 j (by decide)]
 unfold D6Direct564Data.rowAt D6Direct562Data.rowAt
 rw [D6Direct564Data.r12_exact,D6Direct562Data.r29_exact]
 exact ev_sub e u i _ _
theorem ev_j1 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short564Anchor.ev e u i (j1I k)=dot (List.range 54) (V e u i 12) (physical1 e u i k):=by
 unfold j1I
 change D6RankTwo538.ev e u i (dotI (List.range 54) wI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_w e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem ev_dI (e:Emb Int K)(u i:K):e.f dI=d0 e u i:=rfl
#print axioms ev_dI
#print axioms vfull_exact
#print axioms wfull_exact
#print axioms ev_oldCol
#print axioms ev_pad
#print axioms ev_j0
#print axioms ev_j1
end D6Short564Coeff


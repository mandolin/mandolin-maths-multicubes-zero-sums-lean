import D6Short556Anchor
import D6RankTwo538Sparse
namespace D6Short556Coeff
open D6Short556Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (p j:Nat):Six Int:=if p=12 then D6Short554Cache10.col j else D6Short554Cache26.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct537Data.r11) (D6Direct522Data.lookup j D6Direct536Data.r10)
def wI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct537Data.r12) (D6Direct522Data.lookup j D6Direct536Data.r26)
def Vfull:List (Nat×Six Int):=[(20,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(35,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 51) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 51) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def Wfull:List (Nat×Six Int):=[(19,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩)]
theorem wfull_exact:sparseRows (List.range 51) wI=Wfull:=by decide +kernel
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 51) wI g=sparseDot Wfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,wfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct554Data.weightAt j) (D6Direct554Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct556Data.weightAt j) (D6Direct556Data.colAt j k)
def padCI (p j:Nat):Six Int:=if j<27 then oldColI p j else zero6
def J0 (k:Nat):Six Int:=(#[⟨⟨-61798526556169961472,-42965100162218983424,-39052056949892349952⟩,⟨0,0,0⟩⟩,⟨⟨36311352050654248960,22327847415167188992,25790376147832307712⟩,⟨0,0,0⟩⟩,⟨⟨-1663816564688748544,-289618979908747264,-6439103394452013056⟩,⟨0,0,0⟩⟩,⟨⟨-121942717628568698880,-72809225797728993280,-52393860914252873728⟩,⟨0,0,0⟩⟩,⟨⟨-208119545755580760064,-272861667014489407488,-197118698383344402432⟩,⟨0,0,0⟩⟩,⟨⟨411563426267409678336,705063458830379646976,652062941689430933504⟩,⟨0,0,0⟩⟩,⟨⟨-563993971587189571584,-1093371472484472193024,-1569550489381555929088⟩,⟨0,0,0⟩⟩,⟨⟨7712225970940482158592,7629911872839866122240,5807874267583020531712⟩,⟨0,0,0⟩⟩,⟨⟨13407387107510326394880,3654092730252432244736,13915108682334210097152⟩,⟨0,0,0⟩⟩,⟨⟨-208549488282634616832,-55580074288405086208,8829274454435692544⟩,⟨0,0,0⟩⟩,⟨⟨108293662478587985920,23846067332993679360,20524471003132559360⟩,⟨0,0,0⟩⟩,⟨⟨-213483508168341127168,-58558761079090577408,-76606346575044935680⟩,⟨0,0,0⟩⟩,⟨⟨122967474304829423616,-13954993304478613504,10115385833533276160⟩,⟨0,0,0⟩⟩,⟨⟨-19702157871012315136,44054198756086284288,27355297504931381248⟩,⟨0,0,0⟩⟩,⟨⟨-33591272193344077824,-152588848565889662976,-99168250735271018496⟩,⟨0,0,0⟩⟩,⟨⟨-97907511837074587648,40202790456659607552,-12909912337790926848⟩,⟨0,0,0⟩⟩,⟨⟨66074462628569939968,-51253241963928289280,31954257566088101888⟩,⟨0,0,0⟩⟩,⟨⟨-73198341390564720640,128599086059363237888,-63891048222926045184⟩,⟨0,0,0⟩⟩,⟨⟨-174428268307647561728,-660763722487211753472,-102222056924160196608⟩,⟨0,0,0⟩⟩,⟨⟨-285649750873963757568,1193294748135661764608,-78925697082818297856⟩,⟨0,0,0⟩⟩,⟨⟨-2537319412524337070080,-5074464367459077980160,-1768804734278912966656⟩,⟨0,0,0⟩⟩,⟨⟨-12150296547615150440448,-7995295474875983986688,-8934066732071970144256⟩,⟨0,0,0⟩⟩,⟨⟨38453036245844530036736,45860789836958471815168,41993087012597923840000⟩,⟨0,0,0⟩⟩,⟨⟨102940244958941263429632,34438180400050854690816,-559190826328644386816⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j0I (k:Nat):Six Int:=dotI (List.range 51) vI (t1I k)
theorem j0_sparse (k:Nat):j0I k=sparseDot Vfull (t1I k):=by unfold j0I;rw [dot_vfull]
def J1 (k:Nat):Six Int:=(#[⟨⟨-9968795942516293632,55418448888110383104,-47632542047450333184⟩,⟨0,0,0⟩⟩,⟨⟨-101028633671033683968,-23896386298567458816,73237517443682893824⟩,⟨0,0,0⟩⟩,⟨⟨63782288232952430592,83659354718658232320,-114033116597662187520⟩,⟨0,0,0⟩⟩,⟨⟨-187129406284176162816,-66495990080292519936,136427824855409491968⟩,⟨0,0,0⟩⟩,⟨⟨-808673429798850920448,1271173018771420348416,-626418044444055699456⟩,⟨0,0,0⟩⟩,⟨⟨1652587009158612516864,-4141866448549106417664,2074401397618097258496⟩,⟨0,0,0⟩⟩,⟨⟨7289348961777906352128,-1018625141475184214016,-3888373001131267719168⟩,⟨0,0,0⟩⟩,⟨⟨-55262917049459190792192,40935510614460988391424,3550708917160375222272⟩,⟨0,0,0⟩⟩,⟨⟨131612798084010001563648,-82548511932501605744640,-11704899925455201632256⟩,⟨0,0,0⟩⟩,⟨⟨-569136036085610643456,322651010008118525952,157768553254488637440⟩,⟨0,0,0⟩⟩,⟨⟨154509085364101447680,-9095665231240003584,-55905947680384253952⟩,⟨0,0,0⟩⟩,⟨⟨72164165924473602048,-168887231418939604992,154790606253145325568⟩,⟨0,0,0⟩⟩,⟨⟨-14837110737910038528,354427973312429359104,-208912011286845259776⟩,⟨0,0,0⟩⟩,⟨⟨-12346573346773401600,-536979209098002432,46314144447928762368⟩,⟨0,0,0⟩⟩,⟨⟨205735922431950520320,-183313457732132929536,79222983490425520128⟩,⟨0,0,0⟩⟩,⟨⟨-310495700118638100480,510657759724282773504,-167473204771793928192⟩,⟨0,0,0⟩⟩,⟨⟨176340550492997419008,-195989085729961869312,88218066181005312000⟩,⟨0,0,0⟩⟩,⟨⟨-1044240709410119614464,226086320055561486336,558734904155723268096⟩,⟨0,0,0⟩⟩,⟨⟨2346366927451688534016,62513728437052243968,-1427873206532688838656⟩,⟨0,0,0⟩⟩,⟨⟨-4608227661917479501824,1340669364777106538496,1860219562577273290752⟩,⟨0,0,0⟩⟩,⟨⟨-3175722313720525750272,-5556597476515588866048,5790889006411929354240⟩,⟨0,0,0⟩⟩,⟨⟨10164432594450184667136,57195028448759123017728,-54854543564397468450816⟩,⟨0,0,0⟩⟩,⟨⟨626854664076389253120,-188313595783881361981440,151187407364196982063104⟩,⟨0,0,0⟩⟩,⟨⟨157653330633564289499136,-27994563657319399292928,-47257404651173396348928⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j1I (k:Nat):Six Int:=dotI (List.range 51) wI (t1I k)
theorem j1_sparse (k:Nat):j1I k=sparseDot Wfull (t1I k):=by unfold j1I;rw [dot_wfull]
def aI (k:Nat):Int:=D6Direct556Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct554Data.lc[k]?.getD 0
def dI:Int:=D6Short554ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI 12 j) (J0 k)))) (scale6 (bI k) (mul6 (padCI 13 j) (J1 k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct554Data.weightAt j)*D6Short556Anchor.ev e u i (D6Direct554Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct556Data.weightAt j)*D6Short556Anchor.ev e u i (D6Direct556Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(p j:Nat):K:=if j<27 then oldC e u i j p else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short556Anchor.ev e u i (scale6 a x)=e.f a*D6Short556Anchor.ev e u i x:=by
 unfold D6Short556Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short556Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short556Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hj:j<27)(hp:p=12∨p=13):
 D6Short556Anchor.ev e u i (oldColI p j)=oldC e u i j p:=by
 rcases hp with h|h
 · subst p;change D6Short554Anchor.ev e u i (D6Short554Cache10.col j)=D6Short554Reusable.reusableC e u i j 10
   exact D6Short554Cache10.actual_column10 e u i hu hi ⟨j,hj⟩
 · subst p;change D6Short554Anchor.ev e u i (D6Short554Cache26.col j)=D6Short554Reusable.reusableC e u i j 26
   exact D6Short554Cache26.actual_column26 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hp:p=12∨p=13):
 D6Short556Anchor.ev e u i (padCI p j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<27
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi p j h hp
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem old10_base (j:Nat):D6Direct554Data.rowAt 10 j=D6Direct522Data.lookup j D6Direct536Data.r10:=by
 unfold D6Direct554Data.rowAt
 rw [D6Direct554Data.r10_exact]
 rfl
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6Short556Anchor.ev e u i (vI j)=V e u i 12 j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short554Anchor.newA
 change D6Short556Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct537Data.r11) (D6Direct522Data.lookup j D6Direct536Data.r10))=
   D6Short556Anchor.ev e u i (D6Direct556Data.rowAt 12 j)-D6Short556Anchor.ev e u i (D6Direct554Data.rowAt 10 j)
 unfold D6Direct556Data.rowAt
 rw [D6Direct556Data.r12_exact,old10_base j]
 exact ev_sub e u i _ _
theorem ev_j0 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short556Anchor.ev e u i (j0I k)=dot (List.range 51) (V e u i 12) (physical1 e u i k):=by
 unfold j0I
 change D6RankTwo538.ev e u i (dotI (List.range 51) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem old26_base (j:Nat):D6Direct554Data.rowAt 26 j=D6Direct522Data.lookup j D6Direct536Data.r26:=by
 unfold D6Direct554Data.rowAt
 rw [D6Direct554Data.r26_exact]
 rfl
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6Short556Anchor.ev e u i (wI j)=V e u i 13 j:=by
 unfold wI V newA oldA D6RankListPermutationCore.rowPerm D6Short554Anchor.newA
 change D6Short556Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct537Data.r12) (D6Direct522Data.lookup j D6Direct536Data.r26))=
   D6Short556Anchor.ev e u i (D6Direct556Data.rowAt 13 j)-D6Short556Anchor.ev e u i (D6Direct554Data.rowAt 26 j)
 unfold D6Direct556Data.rowAt
 rw [D6Direct556Data.r13_exact,old26_base j]
 exact ev_sub e u i _ _
theorem ev_j1 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short556Anchor.ev e u i (j1I k)=dot (List.range 51) (V e u i 13) (physical1 e u i k):=by
 unfold j1I
 change D6RankTwo538.ev e u i (dotI (List.range 51) wI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_w e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem ev_dI (e:Emb Int K)(u i:K):e.f dI=d0 e u i:=D6Short554ReusableCoeff.reusableDI_eval e
#print axioms ev_dI
#print axioms vfull_exact
#print axioms wfull_exact
#print axioms ev_oldCol
#print axioms ev_pad
#print axioms ev_j0
#print axioms ev_j1
end D6Short556Coeff


import D6Short565Anchor
import D6RankTwo538Sparse
namespace D6Short565Coeff
open D6Short565Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (p j:Nat):Six Int:=if p=12 then D6Direct562IntegralPivotData.C j 28 else D6Direct562IntegralPivotData.C j 29
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct565Data.r12) (D6Direct522Data.lookup j D6Direct562Data.r28)
def wI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct565Data.r13) (D6Direct522Data.lookup j D6Direct562Data.r29)
def Vfull:List (Nat×Six Int):=[(0,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(18,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(20,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(35,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(37,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 54) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 54) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def Wfull:List (Nat×Six Int):=[(20,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(35,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(37,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩)]
theorem wfull_exact:sparseRows (List.range 54) wI=Wfull:=by decide +kernel
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 54) wI g=sparseDot Wfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,wfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct562Data.weightAt j) (D6Direct562Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct565Data.weightAt j) (D6Direct565Data.colAt j k)
def padCI (p j:Nat):Six Int:=if j<30 then oldColI p j else zero6
def J0 (k:Nat):Six Int:=(#[⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-1721564831631825567744,5414824529538441805824,-10480124254620161998848⟩,⟨0,0,0⟩⟩,⟨⟨3443129663263651135488,-10829649059076883611648,20960248509240323997696⟩,⟨0,0,0⟩⟩,⟨⟨169499614875133774135296,86092932919032644370432,-133523128646191157870592⟩,⟨0,0,0⟩⟩,⟨⟨-352771748403322152812544,-128867269601757754294272,183205263255421019750400⟩,⟨0,0,0⟩⟩,⟨⟨-170780379029502192254976,376348503615662167425024,2673037031845349223825408⟩,⟨0,0,0⟩⟩,⟨⟨1752647751672292995760128,-237227928824293317672960,-6078895116712382526652416⟩,⟨0,0,0⟩⟩,⟨⟨2642549516217407212879872,-5864778031135865117343744,-5724048843396699471740928⟩,⟨0,0,0⟩⟩,⟨⟨-56225036325584643096576,-67222510857820593192960,23408137878887659536384⟩,⟨0,0,0⟩⟩,⟨⟨58982682809959574667264,93894151879441974755328,-24314035370413258506240⟩,⟨0,0,0⟩⟩,⟨⟨-2757646484374931570688,-26671641021621381562368,905897491525598969856⟩,⟨0,0,0⟩⟩,⟨⟨3914097888700491300864,3547049681753465683968,-3124380276205504364544⟩,⟨0,0,0⟩⟩,⟨⟨-1156451404325559730176,23124591339867915878400,2218482784679905394688⟩,⟨0,0,0⟩⟩,⟨⟨60327058964888555421696,-25484502701930026303488,-18058201642382492565504⟩,⟨0,0,0⟩⟩,⟨⟨-59170607560562995691520,2359911362062110425088,15839718857702587170816⟩,⟨0,0,0⟩⟩,⟨⟨20814047809090623897600,21655224695645056204800,-35073045833327074541568⟩,⟨0,0,0⟩⟩,⟨⟨38356559751472371793920,-24015136057707166629888,19233326975624487370752⟩,⟨0,0,0⟩⟩,⟨⟨-185942346991179936694272,85904619225285166891008,-44141148102963646562304⟩,⟨0,0,0⟩⟩,⟨⟨218458454976470386212864,-75748694219741667262464,11348988303429343641600⟩,⟨0,0,0⟩⟩,⟨⟨-481269638468269405372416,-897301037549651121143808,28994719235041259421696⟩,⟨0,0,0⟩⟩,⟨⟨88705457030657265893376,2097596851978268911337472,-103385391683799893409792⟩,⟨0,0,0⟩⟩,⟨⟨17675723469344528268263424,534759689487872346292224,-2477166233362877248438272⟩,⟨0,0,0⟩⟩,⟨⟨-35706268766811685600100352,-9459906786888820337934336,5367874033460954070515712⟩,⟨0,0,0⟩⟩,⟨⟨-55554458454104539542847488,39796520300379825059659776,75766320023741898657103872⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j0I (k:Nat):Six Int:=dotI (List.range 54) vI (t1I k)
theorem j0_sparse (k:Nat):j0I k=sparseDot Vfull (t1I k):=by unfold j0I;rw [dot_vfull]
def J1 (k:Nat):Six Int:=(#[⟨⟨-63377452695552,-300606585962496,25227809193984⟩,⟨0,0,0⟩⟩,⟨⟨4765698414581167030272,43693435380745155772416,-16534039472682628546560⟩,⟨0,0,0⟩⟩,⟨⟨-1907730964644618043392,-95775583496731385659392,29959743860627168428032⟩,⟨0,0,0⟩⟩,⟨⟨236972637989188542136320,333764152963458972254208,-548849404658144626606080⟩,⟨0,0,0⟩⟩,⟨⟨-206560927495550668898304,-476141502921864901558272,876907094872443334950912⟩,⟨0,0,0⟩⟩,⟨⟨-7769287948259150058749952,-8312379920590593073348608,3117071609101978130448384⟩,⟨0,0,0⟩⟩,⟨⟨15830805630921206598205440,17897110564528811617026048,-8546174128351574275129344⟩,⟨0,0,0⟩⟩,⟨⟨38341802297279583577178112,7684387782915624120877056,-5232210943010716048687104⟩,⟨0,0,0⟩⟩,⟨⟨90880507012399612231680,-82447174049751318331392,211261918990261771960320⟩,⟨0,0,0⟩⟩,⟨⟨-214367979184285326114816,127540025783546520207360,-217206839700689876287488⟩,⟨0,0,0⟩⟩,⟨⟨75667543595475219185664,-13408098677025381285888,43208445192661992210432⟩,⟨0,0,0⟩⟩,⟨⟨-7587194344183942152192,21947577537102591885312,-6065600656531793510400⟩,⟨0,0,0⟩⟩,⟨⟨-104488052946992675291136,38949785511937374093312,-18035633553307231322112⟩,⟨0,0,0⟩⟩,⟨⟨194863149281139307511808,-23796934134790616776704,-86839775710314018373632⟩,⟨0,0,0⟩⟩,⟨⟨-116054403132778791370752,28081975393454446411776,119159696178528282476544⟩,⟨0,0,0⟩⟩,⟨⟨16363558553033438527488,135336892853077952102400,-99030361492678938722304⟩,⟨0,0,0⟩⟩,⟨⟨83836958271793592205312,-127329512029597243539456,-17721381103946864787456⟩,⟨0,0,0⟩⟩,⟨⟨-405911836590579602030592,489865397092157407494144,160640172330102154592256⟩,⟨0,0,0⟩⟩,⟨⟨474517253119917326598144,-272978069966081535246336,-344755395498071126704128⟩,⟨0,0,0⟩⟩,⟨⟨2345089472193597449699328,-535973138133030197526528,1857383544223562836475904⟩,⟨0,0,0⟩⟩,⟨⟨-6742567264638241751433216,2722092311510872753176576,-2853212280833708723798016⟩,⟨0,0,0⟩⟩,⟨⟨25800876865196024049696768,-11170873112977844088078336,-33849363518731572888993792⟩,⟨0,0,0⟩⟩,⟨⟨-13279189255546540683952128,6703574611191199992643584,75445920052897283447980032⟩,⟨0,0,0⟩⟩,⟨⟨-382619445907558011940896768,-138206688860925000683618304,138296711098112829718265856⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j1I (k:Nat):Six Int:=dotI (List.range 54) wI (t1I k)
theorem j1_sparse (k:Nat):j1I k=sparseDot Wfull (t1I k):=by unfold j1I;rw [dot_wfull]
def aI (k:Nat):Int:=D6Direct565Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct562Data.lc[k]?.getD 0
def dI:Int:=D6Direct562IntegralPivotData.D
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI 12 j) (J0 k)))) (scale6 (bI k) (mul6 (padCI 13 j) (J1 k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct562Data.weightAt j)*D6Short565Anchor.ev e u i (D6Direct562Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct565Data.weightAt j)*D6Short565Anchor.ev e u i (D6Direct565Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(p j:Nat):K:=if j<30 then oldC e u i j p else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short565Anchor.ev e u i (scale6 a x)=e.f a*D6Short565Anchor.ev e u i x:=by
 unfold D6Short565Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short565Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short565Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hj:j<30)(hp:p=12∨p=13):
 D6Short565Anchor.ev e u i (oldColI p j)=oldC e u i j p:=by
 rcases hp with h|h <;> subst p <;> rfl
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hp:p=12∨p=13):
 D6Short565Anchor.ev e u i (padCI p j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<30
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi p j h hp
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6Short565Anchor.ev e u i (vI j)=V e u i 12 j:=by
 unfold vI V newA oldA
 change D6Short565Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct565Data.r12) (D6Direct522Data.lookup j D6Direct562Data.r28))=D6Short565Anchor.ev e u i (D6Direct565Data.rowAt 12 j)-D6Short565Anchor.ev e u i (D6Direct562IntegralPivotData.A 28 j)
 rw [D6Direct562IntegralPivotData.A_eq 28 j (by decide)]
 unfold D6Direct565Data.rowAt D6Direct562Data.rowAt
 rw [D6Direct565Data.r12_exact,D6Direct562Data.r28_exact]
 exact ev_sub e u i _ _
theorem ev_j0 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short565Anchor.ev e u i (j0I k)=dot (List.range 54) (V e u i 12) (physical1 e u i k):=by
 unfold j0I
 change D6RankTwo538.ev e u i (dotI (List.range 54) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6Short565Anchor.ev e u i (wI j)=V e u i 13 j:=by
 unfold wI V newA oldA
 change D6Short565Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct565Data.r13) (D6Direct522Data.lookup j D6Direct562Data.r29))=D6Short565Anchor.ev e u i (D6Direct565Data.rowAt 13 j)-D6Short565Anchor.ev e u i (D6Direct562IntegralPivotData.A 29 j)
 rw [D6Direct562IntegralPivotData.A_eq 29 j (by decide)]
 unfold D6Direct565Data.rowAt D6Direct562Data.rowAt
 rw [D6Direct565Data.r13_exact,D6Direct562Data.r29_exact]
 exact ev_sub e u i _ _
theorem ev_j1 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short565Anchor.ev e u i (j1I k)=dot (List.range 54) (V e u i 13) (physical1 e u i k):=by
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
end D6Short565Coeff


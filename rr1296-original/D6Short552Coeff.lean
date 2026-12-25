import D6Short552Anchor
import D6RankTwo538Sparse
namespace D6Short552Coeff
open D6Short552Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (p j:Nat):Six Int:=if p=9 then D6Short550Cache9.col j else D6Short550Cache23.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct529Data.r10) (D6Direct522Data.lookup j D6Direct529Data.r9)
def wI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct529Data.r11) (D6Direct522Data.lookup j D6Direct529Data.r23)
def Vfull:List (Nat×Six Int):=[(1,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 48) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 48) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def Wfull:List (Nat×Six Int):=[(1,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(18,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(20,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩)]
theorem wfull_exact:sparseRows (List.range 48) wI=Wfull:=by decide +kernel
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 48) wI g=sparseDot Wfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,wfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct550Data.weightAt j) (D6Direct550Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct552Data.weightAt j) (D6Direct552Data.colAt j k)
def padCI (p j:Nat):Six Int:=if j<24 then oldColI p j else zero6
def J0 (k:Nat):Six Int:=(#[⟨⟨992843854368800768,391324799089000448,523723666242584576⟩,⟨0,0,0⟩⟩,⟨⟨1560907700045135872,448020778440622080,773636752256524288⟩,⟨0,0,0⟩⟩,⟨⟨1039732782462173184,1885842707513688064,945224567679483904⟩,⟨0,0,0⟩⟩,⟨⟨351594369676312576,-1245138415190179840,-790694305822351360⟩,⟨0,0,0⟩⟩,⟨⟨3433295253751070720,3196946311679901696,2853051370446454784⟩,⟨0,0,0⟩⟩,⟨⟨18788953947513815040,16397060847198470144,-131344305984700416⟩,⟨0,0,0⟩⟩,⟨⟨-1250679965953949696,-13878155236825628672,18466024644048191488⟩,⟨0,0,0⟩⟩,⟨⟨57183318252375244800,-62630323697689296896,42182479907461398528⟩,⟨0,0,0⟩⟩,⟨⟨-299281855949758267392,219401743576975015936,-198215629216944226304⟩,⟨0,0,0⟩⟩,⟨⟨-261043436515195092992,-1001380067573861711872,-470083361119916261376⟩,⟨0,0,0⟩⟩,⟨⟨6449497691126808576,496573795873931264,77576114884739072⟩,⟨0,0,0⟩⟩,⟨⟨-4440258947122544640,2439925451833344000,3377607825645797376⟩,⟨0,0,0⟩⟩,⟨⟨3513799507125682176,1448993743997427712,990018347051720704⟩,⟨0,0,0⟩⟩,⟨⟨-3028109279615401984,-237772876914081792,-651560332490522624⟩,⟨0,0,0⟩⟩,⟨⟨2833246500097212416,1432170168535515136,2699832623766159360⟩,⟨0,0,0⟩⟩,⟨⟨2000859175782383616,2306043206681829376,602935068556124160⟩,⟨0,0,0⟩⟩,⟨⟨1926455975805173760,554121822846976,666759090395971584⟩,⟨0,0,0⟩⟩,⟨⟨-8466228626044452864,4477587108050042880,-1773725484315246592⟩,⟨0,0,0⟩⟩,⟨⟨26502299546322075648,3685662651199979520,8893482636217483264⟩,⟨0,0,0⟩⟩,⟨⟨-6108815526709035008,13445280701952688128,-8410856985404243968⟩,⟨0,0,0⟩⟩,⟨⟨34715337703151108096,88509753456795320320,100803382788334813184⟩,⟨0,0,0⟩⟩,⟨⟨977698456830422810624,613486699407997403136,-90548783273065578496⟩,⟨0,0,0⟩⟩,⟨⟨-1041331423818263035904,-1165152841419744870400,491664179721677045760⟩,⟨0,0,0⟩⟩,⟨⟨-3857734069240650006528,-4113440149456224780288,-606139326984370520064⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j0I (k:Nat):Six Int:=dotI (List.range 48) vI (t1I k)
theorem j0_sparse (k:Nat):j0I k=sparseDot Vfull (t1I k):=by unfold j0I;rw [dot_vfull]
def J1 (k:Nat):Six Int:=(#[⟨⟨-1618933853427204096,1415229791013109760,-205356618047373312⟩,⟨0,0,0⟩⟩,⟨⟨-149551102349361152,421997571172401152,-445298206912643072⟩,⟨0,0,0⟩⟩,⟨⟨-1364372102977454080,543096847849717760,162520906109157376⟩,⟨0,0,0⟩⟩,⟨⟨-2772149681931403264,1288599407243935744,345553551407611904⟩,⟨0,0,0⟩⟩,⟨⟨-2309859777195343872,1944328841429057536,-1294449259161780224⟩,⟨0,0,0⟩⟩,⟨⟨-19963041515131764736,-5707888029536747520,14161822059521572864⟩,⟨0,0,0⟩⟩,⟨⟨-19445088622560411648,44896959914619830272,-28817609543948042240⟩,⟨0,0,0⟩⟩,⟨⟨20469795676401434624,62930850340050042880,-61384678012643704832⟩,⟨0,0,0⟩⟩,⟨⟨183098536669038510080,-368311323958683631616,219785700075905220608⟩,⟨0,0,0⟩⟩,⟨⟨-1276146902703627304960,1000920810224101621760,92168722850504507392⟩,⟨0,0,0⟩⟩,⟨⟨-4048116998857326592,7281989818098204672,-1152779519673106432⟩,⟨0,0,0⟩⟩,⟨⟨10527253460132593664,-1912332184130306048,-2984366952338866176⟩,⟨0,0,0⟩⟩,⟨⟨-259507217086300160,1417002401714126848,182482750784724992⟩,⟨0,0,0⟩⟩,⟨⟨2545188181767487488,2517991663256911872,-1424681685560852480⟩,⟨0,0,0⟩⟩,⟨⟨895247121242456064,2386040542960107520,-462272296011677696⟩,⟨0,0,0⟩⟩,⟨⟨-255923703179722752,-158486574912045056,1119331890808135680⟩,⟨0,0,0⟩⟩,⟨⟨-3888823516911796224,4440781665524793344,317952751304736768⟩,⟨0,0,0⟩⟩,⟨⟨6768946542126759936,-8155631099074674688,4544196282320453632⟩,⟨0,0,0⟩⟩,⟨⟨-29411213369332596736,13053046188495994880,11401705881780027392⟩,⟨0,0,0⟩⟩,⟨⟨11746943259749384192,-3893373428191854592,-5121964092124561408⟩,⟨0,0,0⟩⟩,⟨⟨26950891998648729600,-51731443536243720192,571606683918008320⟩,⟨0,0,0⟩⟩,⟨⟨-948631660402058461184,-112426065173098266624,654998652068826710016⟩,⟨0,0,0⟩⟩,⟨⟨813500145757686071296,1601442302680038899712,-1670926436793675939840⟩,⟨0,0,0⟩⟩,⟨⟨3489190289558726508544,-232284137081997885440,-1329030862153522872320⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j1I (k:Nat):Six Int:=dotI (List.range 48) wI (t1I k)
theorem j1_sparse (k:Nat):j1I k=sparseDot Wfull (t1I k):=by unfold j1I;rw [dot_wfull]
def aI (k:Nat):Int:=D6Direct552Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct550Data.lc[k]?.getD 0
def dI:Int:=D6Short550ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI 9 j) (J0 k)))) (scale6 (bI k) (mul6 (padCI 10 j) (J1 k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct550Data.weightAt j)*D6Short552Anchor.ev e u i (D6Direct550Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct552Data.weightAt j)*D6Short552Anchor.ev e u i (D6Direct552Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(p j:Nat):K:=if j<24 then oldC e u i j p else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short552Anchor.ev e u i (scale6 a x)=e.f a*D6Short552Anchor.ev e u i x:=by
 unfold D6Short552Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short552Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short552Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hj:j<24)(hp:p=9∨p=10):
 D6Short552Anchor.ev e u i (oldColI p j)=oldC e u i j p:=by
 rcases hp with h|h
 · subst p;change D6Short550Anchor.ev e u i (D6Short550Cache9.col j)=D6Short550Reusable.reusableC e u i j 9
   exact D6Short550Cache9.actual_column9 e u i hu hi ⟨j,hj⟩
 · subst p;change D6Short550Anchor.ev e u i (D6Short550Cache23.col j)=D6Short550Reusable.reusableC e u i j 23
   exact D6Short550Cache23.actual_column23 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hp:p=9∨p=10):
 D6Short552Anchor.ev e u i (padCI p j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<24
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi p j h hp
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem old9_base (j:Nat):D6Direct550Data.rowAt 9 j=D6Direct522Data.lookup j D6Direct529Data.r9:=by
 unfold D6Direct550Data.rowAt
 rw [D6Direct550Data.r9_exact]
 rfl
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6Short552Anchor.ev e u i (vI j)=V e u i 9 j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short550Anchor.newA
 change D6Short552Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct529Data.r10) (D6Direct522Data.lookup j D6Direct529Data.r9))=
   D6Short552Anchor.ev e u i (D6Direct552Data.rowAt 9 j)-D6Short552Anchor.ev e u i (D6Direct550Data.rowAt 9 j)
 unfold D6Direct552Data.rowAt
 rw [D6Direct552Data.r9_exact,old9_base j]
 exact ev_sub e u i _ _
theorem ev_j0 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short552Anchor.ev e u i (j0I k)=dot (List.range 48) (V e u i 9) (physical1 e u i k):=by
 unfold j0I
 change D6RankTwo538.ev e u i (dotI (List.range 48) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem old23_base (j:Nat):D6Direct550Data.rowAt 23 j=D6Direct522Data.lookup j D6Direct529Data.r23:=by
 unfold D6Direct550Data.rowAt
 rw [D6Direct550Data.r23_exact]
 rfl
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6Short552Anchor.ev e u i (wI j)=V e u i 10 j:=by
 unfold wI V newA oldA D6RankListPermutationCore.rowPerm D6Short550Anchor.newA
 change D6Short552Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct529Data.r11) (D6Direct522Data.lookup j D6Direct529Data.r23))=
   D6Short552Anchor.ev e u i (D6Direct552Data.rowAt 10 j)-D6Short552Anchor.ev e u i (D6Direct550Data.rowAt 23 j)
 unfold D6Direct552Data.rowAt
 rw [D6Direct552Data.r10_exact,old23_base j]
 exact ev_sub e u i _ _
theorem ev_j1 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short552Anchor.ev e u i (j1I k)=dot (List.range 48) (V e u i 10) (physical1 e u i k):=by
 unfold j1I
 change D6RankTwo538.ev e u i (dotI (List.range 48) wI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_w e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem ev_dI (e:Emb Int K)(u i:K):e.f dI=d0 e u i:=D6Short550ReusableCoeff.reusableDI_eval e
#print axioms ev_dI
#print axioms vfull_exact
#print axioms wfull_exact
#print axioms ev_oldCol
#print axioms ev_pad
#print axioms ev_j0
#print axioms ev_j1
end D6Short552Coeff



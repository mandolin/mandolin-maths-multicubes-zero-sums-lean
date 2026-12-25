import D6Short555Anchor
import D6RankTwo538Sparse
namespace D6Short555Coeff
open D6Short555Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (p j:Nat):Six Int:=if p=11 then D6Short554Cache9.col j else D6Short554Cache10.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct537Data.r11) (D6Direct522Data.lookup j D6Direct536Data.r9)
def wI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct537Data.r12) (D6Direct522Data.lookup j D6Direct536Data.r10)
def Vfull:List (Nat×Six Int):=[(0,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(18,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 51) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 51) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def Wfull:List (Nat×Six Int):=[(19,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(20,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
theorem wfull_exact:sparseRows (List.range 51) wI=Wfull:=by decide +kernel
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 51) wI g=sparseDot Wfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,wfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct554Data.weightAt j) (D6Direct554Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct555Data.weightAt j) (D6Direct555Data.colAt j k)
def padCI (p j:Nat):Six Int:=if j<27 then oldColI p j else zero6
def J0 (k:Nat):Six Int:=(#[⟨⟨1253231425649639424,1139971739413086208,932098529142767616⟩,⟨0,0,0⟩⟩,⟨⟨294061871714664448,176521761258045440,170622936354193408⟩,⟨0,0,0⟩⟩,⟨⟨758641762523676672,993798686411259904,704995288997593088⟩,⟨0,0,0⟩⟩,⟨⟨5111292354217115648,3511826269020880896,3050225240919703552⟩,⟨0,0,0⟩⟩,⟨⟨15467530135793565696,13968932791334469632,12748539055995224064⟩,⟨0,0,0⟩⟩,⟨⟨31754688752840605696,18712635220677885952,10633222936085397504⟩,⟨0,0,0⟩⟩,⟨⟨8545076763110146048,21949367353630785536,4937389951700959232⟩,⟨0,0,0⟩⟩,⟨⟨-203778808105865838592,-190434569037879967744,-45320149714000150528⟩,⟨0,0,0⟩⟩,⟨⟨-741942442941749395456,-501761128306942410752,-639033562908845932544⟩,⟨0,0,0⟩⟩,⟨⟨-1553842619179401216,-1364739389358342144,-865380556671975424⟩,⟨0,0,0⟩⟩,⟨⟨-1956118496093995008,-1445538867408470016,-1240766201554403328⟩,⟨0,0,0⟩⟩,⟨⟨-8842738443011751936,-7445988355197632512,-6035724758645571584⟩,⟨0,0,0⟩⟩,⟨⟨-1910461101193756672,-1367157129366405120,-1047692630379036672⟩,⟨0,0,0⟩⟩,⟨⟨-10516796286622302208,-8591130601065086976,-6721909622288678912⟩,⟨0,0,0⟩⟩,⟨⟨-8564589372231909376,-6933883515058716672,-5857340052495826944⟩,⟨0,0,0⟩⟩,⟨⟨-6703548962868494336,-4828084810499489792,-3119538174334173184⟩,⟨0,0,0⟩⟩,⟨⟨-5790490462233100288,-4789725854002118656,-4125452950667722752⟩,⟨0,0,0⟩⟩,⟨⟨-10455539037537042432,-10416160334663122944,-6404431725271646208⟩,⟨0,0,0⟩⟩,⟨⟨-16669401881554714624,-7640136913622663168,-9855956824070946816⟩,⟨0,0,0⟩⟩,⟨⟨-836752003370057728,-8313707693257261056,1488170051361046528⟩,⟨0,0,0⟩⟩,⟨⟨102682680923630075904,60700679102994055168,51162293968729276416⟩,⟨0,0,0⟩⟩,⟨⟨274947661619932430336,400414003730057265152,317424096378774093824⟩,⟨0,0,0⟩⟩,⟨⟨154677267775887507456,-375871003763060768768,-359399724213281488896⟩,⟨0,0,0⟩⟩,⟨⟨-848811376407778164736,-626523299874246492160,-546916421925544656896⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j0I (k:Nat):Six Int:=dotI (List.range 51) vI (t1I k)
theorem j0_sparse (k:Nat):j0I k=sparseDot Vfull (t1I k):=by unfold j0I;rw [dot_vfull]
def J1 (k:Nat):Six Int:=(#[⟨⟨-785501331694551040,-373030331739013120,-38884867666247680⟩,⟨0,0,0⟩⟩,⟨⟨157565129239822336,-52632573216423936,607269570772992⟩,⟨0,0,0⟩⟩,⟨⟨-938400865248542720,164498942655856640,314252237626736640⟩,⟨0,0,0⟩⟩,⟨⟨204992859646853120,-1250955615643893760,-753592095477596160⟩,⟨0,0,0⟩⟩,⟨⟨-6174055037926113280,-5913829055641681920,3513121316647731200⟩,⟨0,0,0⟩⟩,⟨⟨16456706186616504320,12217478474013081600,-13157160336933519360⟩,⟨0,0,0⟩⟩,⟨⟨-37233883502278082560,20760115139932323840,-11818561743599697920⟩,⟨0,0,0⟩⟩,⟨⟨110702746933038940160,-177932940840093614080,191949083125434286080⟩,⟨0,0,0⟩⟩,⟨⟨-49003474694155796480,584227219372758794240,-200345910565561958400⟩,⟨0,0,0⟩⟩,⟨⟨91793298932039680,-490852477499277312,269723715339812864⟩,⟨0,0,0⟩⟩,⟨⟨133322810416037888,345573538360786944,90651873581793280⟩,⟨0,0,0⟩⟩,⟨⟨108698849987461120,247931060318371840,-998956830401495040⟩,⟨0,0,0⟩⟩,⟨⟨-99416953612861440,-19546594840739840,339752245569716224⟩,⟨0,0,0⟩⟩,⟨⟨826895406438154240,744723057500815360,515004887284776960⟩,⟨0,0,0⟩⟩,⟨⟨575693571885957120,161010384593223680,-1161420651358781440⟩,⟨0,0,0⟩⟩,⟨⟨-1500850820876533760,-1035677244718120960,2057984725412741120⟩,⟨0,0,0⟩⟩,⟨⟨1187787008696647680,615379747965829120,-454948116676280320⟩,⟨0,0,0⟩⟩,⟨⟨4697008485532303360,-2945940703926026240,388729675142922240⟩,⟨0,0,0⟩⟩,⟨⟨-12631634680756305920,5048418760569651200,673399161803243520⟩,⟨0,0,0⟩⟩,⟨⟨14821515999885393920,-10541914321943265280,3602929836378030080⟩,⟨0,0,0⟩⟩,⟨⟨26524017587162972160,-42907461481880616960,-36938798568083292160⟩,⟨0,0,0⟩⟩,⟨⟨-508512106392919736320,-54263023131500216320,180121061731503964160⟩,⟨0,0,0⟩⟩,⟨⟨1386952121490446745600,398769068757116518400,-522392106874102087680⟩,⟨0,0,0⟩⟩,⟨⟨68500226979278094336,187120742490808778752,1253233614921924608⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j1I (k:Nat):Six Int:=dotI (List.range 51) wI (t1I k)
theorem j1_sparse (k:Nat):j1I k=sparseDot Wfull (t1I k):=by unfold j1I;rw [dot_wfull]
def aI (k:Nat):Int:=D6Direct555Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct554Data.lc[k]?.getD 0
def dI:Int:=D6Short554ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI 11 j) (J0 k)))) (scale6 (bI k) (mul6 (padCI 12 j) (J1 k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct554Data.weightAt j)*D6Short555Anchor.ev e u i (D6Direct554Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct555Data.weightAt j)*D6Short555Anchor.ev e u i (D6Direct555Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(p j:Nat):K:=if j<27 then oldC e u i j p else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short555Anchor.ev e u i (scale6 a x)=e.f a*D6Short555Anchor.ev e u i x:=by
 unfold D6Short555Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short555Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short555Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hj:j<27)(hp:p=11∨p=12):
 D6Short555Anchor.ev e u i (oldColI p j)=oldC e u i j p:=by
 rcases hp with h|h
 · subst p;change D6Short554Anchor.ev e u i (D6Short554Cache9.col j)=D6Short554Reusable.reusableC e u i j 9
   exact D6Short554Cache9.actual_column9 e u i hu hi ⟨j,hj⟩
 · subst p;change D6Short554Anchor.ev e u i (D6Short554Cache10.col j)=D6Short554Reusable.reusableC e u i j 10
   exact D6Short554Cache10.actual_column10 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hp:p=11∨p=12):
 D6Short555Anchor.ev e u i (padCI p j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<27
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi p j h hp
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem old9_base (j:Nat):D6Direct554Data.rowAt 9 j=D6Direct522Data.lookup j D6Direct536Data.r9:=by
 unfold D6Direct554Data.rowAt
 rw [D6Direct554Data.r9_exact]
 rfl
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6Short555Anchor.ev e u i (vI j)=V e u i 11 j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short554Anchor.newA
 change D6Short555Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct537Data.r11) (D6Direct522Data.lookup j D6Direct536Data.r9))=
   D6Short555Anchor.ev e u i (D6Direct555Data.rowAt 11 j)-D6Short555Anchor.ev e u i (D6Direct554Data.rowAt 9 j)
 unfold D6Direct555Data.rowAt
 rw [D6Direct555Data.r11_exact,old9_base j]
 exact ev_sub e u i _ _
theorem ev_j0 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short555Anchor.ev e u i (j0I k)=dot (List.range 51) (V e u i 11) (physical1 e u i k):=by
 unfold j0I
 change D6RankTwo538.ev e u i (dotI (List.range 51) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem old10_base (j:Nat):D6Direct554Data.rowAt 10 j=D6Direct522Data.lookup j D6Direct536Data.r10:=by
 unfold D6Direct554Data.rowAt
 rw [D6Direct554Data.r10_exact]
 rfl
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6Short555Anchor.ev e u i (wI j)=V e u i 12 j:=by
 unfold wI V newA oldA D6RankListPermutationCore.rowPerm D6Short554Anchor.newA
 change D6Short555Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct537Data.r12) (D6Direct522Data.lookup j D6Direct536Data.r10))=
   D6Short555Anchor.ev e u i (D6Direct555Data.rowAt 12 j)-D6Short555Anchor.ev e u i (D6Direct554Data.rowAt 10 j)
 unfold D6Direct555Data.rowAt
 rw [D6Direct555Data.r12_exact,old10_base j]
 exact ev_sub e u i _ _
theorem ev_j1 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short555Anchor.ev e u i (j1I k)=dot (List.range 51) (V e u i 12) (physical1 e u i k):=by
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
end D6Short555Coeff


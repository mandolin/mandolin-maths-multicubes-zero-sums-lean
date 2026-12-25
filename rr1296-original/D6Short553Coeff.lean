import D6Short553Anchor
import D6RankTwo538Sparse
namespace D6Short553Coeff
open D6Short553Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (p j:Nat):Six Int:=if p=10 then D6Short550Cache22.col j else D6Short550Cache23.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct529Data.r10) (D6Direct522Data.lookup j D6Direct529Data.r22)
def wI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct529Data.r11) (D6Direct522Data.lookup j D6Direct529Data.r23)
def Vfull:List (Nat×Six Int):=[(1,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 48) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 48) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def Wfull:List (Nat×Six Int):=[(1,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(18,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(20,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(23,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(26,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(29,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩)]
theorem wfull_exact:sparseRows (List.range 48) wI=Wfull:=by decide +kernel
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 48) wI g=sparseDot Wfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,wfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct550Data.weightAt j) (D6Direct550Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct553Data.weightAt j) (D6Direct553Data.colAt j k)
def padCI (p j:Nat):Six Int:=if j<24 then oldColI p j else zero6
def J0 (k:Nat):Six Int:=(#[⟨⟨-22867968515899392,228152139613519872,-38947079456784384⟩,⟨0,0,0⟩⟩,⟨⟨-86950521428705280,425110372911906816,-97785349527035904⟩,⟨0,0,0⟩⟩,⟨⟨397001454215036928,-351612591955722240,299971436833554432⟩,⟨0,0,0⟩⟩,⟨⟨-820332665471778816,574342590352637952,-75359143586439168⟩,⟨0,0,0⟩⟩,⟨⟨824382338383872000,105621574003261440,57762302860197888⟩,⟨0,0,0⟩⟩,⟨⟨-6480142282873110528,-518153042649612288,6656457801700737024⟩,⟨0,0,0⟩⟩,⟨⟨11917581984586137600,7326497270840819712,-12739627380408582144⟩,⟨0,0,0⟩⟩,⟨⟨-1475872302619164672,50685470280126824448,-36805913919303843840⟩,⟨0,0,0⟩⟩,⟨⟨12540885324280627200,-216771441259093426176,145547562033127882752⟩,⟨0,0,0⟩⟩,⟨⟨-313029912887316971520,290453909501471883264,-158404483731291635712⟩,⟨0,0,0⟩⟩,⟨⟨-2649689545568796672,2024634884493705216,459031446506569728⟩,⟨0,0,0⟩⟩,⟨⟨1490718174992744448,-746712944776200192,-273014056215724032⟩,⟨0,0,0⟩⟩,⟨⟨-671399509266481152,694293917680459776,252841843706560512⟩,⟨0,0,0⟩⟩,⟨⟨818431034615316480,-1009756735114248192,45423691308613632⟩,⟨0,0,0⟩⟩,⟨⟨799170048365641728,636235028831748096,-516548988052832256⟩,⟨0,0,0⟩⟩,⟨⟨-208025215510413312,-232825303160070144,639044307831373824⟩,⟨0,0,0⟩⟩,⟨⟨-361315809769144320,731795989468938240,-188641056629686272⟩,⟨0,0,0⟩⟩,⟨⟨2832520737798782976,-5013171794143051776,1883667555518152704⟩,⟨0,0,0⟩⟩,⟨⟨-4797975118942175232,8469789750702047232,-1204919459185164288⟩,⟨0,0,0⟩⟩,⟨⟨-1869679513918636032,-8685634258578702336,7932696317316169728⟩,⟨0,0,0⟩⟩,⟨⟨21217907759858319360,-5253159452837412864,-3570023137323515904⟩,⟨0,0,0⟩⟩,⟨⟨-418890836276778369024,67041584607134220288,299249956508670099456⟩,⟨0,0,0⟩⟩,⟨⟨668456032771431727104,186290391546102546432,-664258481705522823168⟩,⟨0,0,0⟩⟩,⟨⟨272893368600342036480,120732527274158456832,-451524697603530817536⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j0I (k:Nat):Six Int:=dotI (List.range 48) vI (t1I k)
theorem j0_sparse (k:Nat):j0I k=sparseDot Vfull (t1I k):=by unfold j0I;rw [dot_vfull]
def J1 (k:Nat):Six Int:=(#[⟨⟨-631425153482653696,109175708644442112,-72607551144820736⟩,⟨0,0,0⟩⟩,⟨⟨-467767996457549824,-234371444274905088,-87283017208315904⟩,⟨0,0,0⟩⟩,⟨⟨-500743096209342464,-52572511372804096,-467946221870759936⟩,⟨0,0,0⟩⟩,⟨⟨-414531480409145344,37092231017480192,533048395976982528⟩,⟨0,0,0⟩⟩,⟨⟨-1687326860466913280,-101058741044969472,-993050093476642816⟩,⟨0,0,0⟩⟩,⟨⟨-1239565984763740160,-7727063309910540288,145550375827275776⟩,⟨0,0,0⟩⟩,⟨⟨-19007203797093318656,15016458843971125248,-2798883818491740160⟩,⟨0,0,0⟩⟩,⟨⟨-38031540646671548416,7708666909043195904,11114885587704217600⟩,⟨0,0,0⟩⟩,⟨⟨224678681945234735104,-40282461540192354304,-47472643771231895552⟩,⟨0,0,0⟩⟩,⟨⟨-207759996323020931072,230129264947637518336,320145120912105013248⟩,⟨0,0,0⟩⟩,⟨⟨-1047158850779742208,-403738837127757824,319405156979523584⟩,⟨0,0,0⟩⟩,⟨⟨307036997728665600,551639202360033280,-681223985467768832⟩,⟨0,0,0⟩⟩,⟨⟨-464597172373913600,-609410019240067072,-46701147458306048⟩,⟨0,0,0⟩⟩,⟨⟨1019275066254491648,1367667506332499968,-564600517487706112⟩,⟨0,0,0⟩⟩,⟨⟨-1261425948152823808,208463341834600448,-318386637834338304⟩,⟨0,0,0⟩⟩,⟨⟨23724101125308416,-601275748492689408,-266650298704560128⟩,⟨0,0,0⟩⟩,⟨⟨-1344652614427082752,533596713236791296,267489999076212736⟩,⟨0,0,0⟩⟩,⟨⟨3912334969458786304,291910052959289344,-1298984644088070144⟩,⟨0,0,0⟩⟩,⟨⟨-12139972372506345472,-3507752937748824064,4096266483512377344⟩,⟨0,0,0⟩⟩,⟨⟨11139779760643637248,-1306516504741150720,-5768162544980197376⟩,⟨0,0,0⟩⟩,⟨⟨-12739889447060897792,-785630527025577984,-8997829081608486912⟩,⟨0,0,0⟩⟩,⟨⟨-46544411383071506432,-372237233502148362240,67294816544714915840⟩,⟨0,0,0⟩⟩,⟨⟨-358271175474538348544,832156286257274552320,-140379426147806478336⟩,⟨0,0,0⟩⟩,⟨⟨115394262563398090752,385151512722295226368,191836537622791979008⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j1I (k:Nat):Six Int:=dotI (List.range 48) wI (t1I k)
theorem j1_sparse (k:Nat):j1I k=sparseDot Wfull (t1I k):=by unfold j1I;rw [dot_wfull]
def aI (k:Nat):Int:=D6Direct553Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct550Data.lc[k]?.getD 0
def dI:Int:=D6Short550ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI 10 j) (J0 k)))) (scale6 (bI k) (mul6 (padCI 11 j) (J1 k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct550Data.weightAt j)*D6Short553Anchor.ev e u i (D6Direct550Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct553Data.weightAt j)*D6Short553Anchor.ev e u i (D6Direct553Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(p j:Nat):K:=if j<24 then oldC e u i j p else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short553Anchor.ev e u i (scale6 a x)=e.f a*D6Short553Anchor.ev e u i x:=by
 unfold D6Short553Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short553Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short553Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hj:j<24)(hp:p=10∨p=11):
 D6Short553Anchor.ev e u i (oldColI p j)=oldC e u i j p:=by
 rcases hp with h|h
 · subst p;change D6Short550Anchor.ev e u i (D6Short550Cache22.col j)=D6Short550Reusable.reusableC e u i j 22
   exact D6Short550Cache22.actual_column22 e u i hu hi ⟨j,hj⟩
 · subst p;change D6Short550Anchor.ev e u i (D6Short550Cache23.col j)=D6Short550Reusable.reusableC e u i j 23
   exact D6Short550Cache23.actual_column23 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hp:p=10∨p=11):
 D6Short553Anchor.ev e u i (padCI p j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<24
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi p j h hp
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem old22_base (j:Nat):D6Direct550Data.rowAt 22 j=D6Direct522Data.lookup j D6Direct529Data.r22:=by
 unfold D6Direct550Data.rowAt
 rw [D6Direct550Data.r22_exact]
 rfl
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6Short553Anchor.ev e u i (vI j)=V e u i 10 j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short550Anchor.newA
 change D6Short553Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct529Data.r10) (D6Direct522Data.lookup j D6Direct529Data.r22))=
   D6Short553Anchor.ev e u i (D6Direct553Data.rowAt 10 j)-D6Short553Anchor.ev e u i (D6Direct550Data.rowAt 22 j)
 unfold D6Direct553Data.rowAt
 rw [D6Direct553Data.r10_exact,old22_base j]
 exact ev_sub e u i _ _
theorem ev_j0 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short553Anchor.ev e u i (j0I k)=dot (List.range 48) (V e u i 10) (physical1 e u i k):=by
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
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6Short553Anchor.ev e u i (wI j)=V e u i 11 j:=by
 unfold wI V newA oldA D6RankListPermutationCore.rowPerm D6Short550Anchor.newA
 change D6Short553Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct529Data.r11) (D6Direct522Data.lookup j D6Direct529Data.r23))=
   D6Short553Anchor.ev e u i (D6Direct553Data.rowAt 11 j)-D6Short553Anchor.ev e u i (D6Direct550Data.rowAt 23 j)
 unfold D6Direct553Data.rowAt
 rw [D6Direct553Data.r11_exact,old23_base j]
 exact ev_sub e u i _ _
theorem ev_j1 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short553Anchor.ev e u i (j1I k)=dot (List.range 48) (V e u i 11) (physical1 e u i k):=by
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
end D6Short553Coeff


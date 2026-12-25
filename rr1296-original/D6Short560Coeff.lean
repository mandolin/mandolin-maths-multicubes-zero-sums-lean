import D6Short560Anchor
import D6RankTwo538Sparse
namespace D6Short560Coeff
open D6Short560Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (p j:Nat):Six Int:=if p=9 then D6Direct558IntegralPivotData.C j 25 else D6Direct558IntegralPivotData.C j 26
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup (D6Direct558IntegralPivotData.swapC j) D6Direct560Data.r9) (D6Direct522Data.lookup (D6Direct558IntegralPivotData.swapC j) D6Direct558Data.r25)
def wI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup (D6Direct558IntegralPivotData.swapC j) D6Direct560Data.r10) (D6Direct522Data.lookup (D6Direct558IntegralPivotData.swapC j) D6Direct558Data.r26)
def Vfull:List (Nat×Six Int):=[(1,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 51) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 51) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def Wfull:List (Nat×Six Int):=[(20,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(32,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩)]
theorem wfull_exact:sparseRows (List.range 51) wI=Wfull:=by decide +kernel
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 51) wI g=sparseDot Wfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,wfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct558Data.weightAt (D6Direct558IntegralPivotData.swapC j)) (D6Direct558Data.colAt (D6Direct558IntegralPivotData.swapC j) k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct560Data.weightAt (D6Direct558IntegralPivotData.swapC j)) (D6Direct560Data.colAt (D6Direct558IntegralPivotData.swapC j) k)
def padCI (p j:Nat):Six Int:=if j<27 then oldColI p j else zero6
def J0 (k:Nat):Six Int:=(#[⟨⟨142153103245312,243425070055424,129040888987648⟩,⟨0,0,0⟩⟩,⟨⟨-654618329088,15073306050560,1672866168832⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨4668258615712229883904,13912334128153421938688,7142833916954699431936⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-98321254892331466227712,39304843927025596235776,-1760319380176980410368⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-32036245582927609462784,-125735870344839753105408,-191763029666906574422016⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨432109577323635736576,114689931318865461248,-25655056456928133120⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨1641477797656819204096,75456022024162148352,-23056282353647353856⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨2571399621078128132096,1319788448112331620352,792345747865933758464⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨413346921250868297728,947979666524571631616,3324240808010337943552⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨7496314545748894547968,7186907729166925561856,47681984249864532262912⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨302104182869779007143936,219204916250648816648192,258909221853862605881344⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-1243053151596789310160896,-196567780330249052487680,-397789839932857117573120⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j0I (k:Nat):Six Int:=dotI (List.range 51) vI (t1I k)
theorem j0_sparse (k:Nat):j0I k=sparseDot Vfull (t1I k):=by unfold j0I;rw [dot_vfull]
def J1 (k:Nat):Six Int:=(#[⟨⟨-943217357291520,-298547972997120,-367242801807360⟩,⟨0,0,0⟩⟩,⟨⟨-56646357483520,6305184153600,-14151353991168⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-55403227036229458329600,-18368967087097376931840,-16426454067998144593920⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-150808844374850021621760,99444923521824081838080,77022819887576300912640⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨769328048007288203509760,442927353677136181329920,115796477001428951367680⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-386292538323874480128,110002948485555748864,-421807774486146547712⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-448104010585167626240,1191479169819638169600,-1658174195858490818560⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-5521424004872990392320,-8233834120451850240,-3536438124107684413440⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-16524422653630369628160,3161205314538494361600,3197897681936057303040⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-128956949871993374638080,-84825791162062908948480,2432100510906254622720⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-1031877692036180166574080,-742134429876391583416320,-639052751012715728732160⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨919056664325216482099200,2206126352391471699591168,1539175417860691215777792⟩,⟨0,0,0⟩⟩,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j1I (k:Nat):Six Int:=dotI (List.range 51) wI (t1I k)
theorem j1_sparse (k:Nat):j1I k=sparseDot Wfull (t1I k):=by unfold j1I;rw [dot_wfull]
def aI (k:Nat):Int:=D6Direct560Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct558Data.lc[k]?.getD 0
def dI:Int:=D6Direct558IntegralPivotData.D
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI 9 j) (J0 k)))) (scale6 (bI k) (mul6 (padCI 10 j) (J1 k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct558Data.weightAt (D6Direct558IntegralPivotData.swapC j))*D6Short560Anchor.ev e u i (D6Direct558Data.colAt (D6Direct558IntegralPivotData.swapC j) k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct560Data.weightAt (D6Direct558IntegralPivotData.swapC j))*D6Short560Anchor.ev e u i (D6Direct560Data.colAt (D6Direct558IntegralPivotData.swapC j) k)
def pad (e:Emb Int K)(u i:K)(p j:Nat):K:=if j<27 then oldC e u i j p else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short560Anchor.ev e u i (scale6 a x)=e.f a*D6Short560Anchor.ev e u i x:=by
 unfold D6Short560Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short560Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short560Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hj:j<27)(hp:p=9∨p=10):
 D6Short560Anchor.ev e u i (oldColI p j)=oldC e u i j p:=by
 rcases hp with h|h <;> subst p <;> rfl
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hp:p=9∨p=10):
 D6Short560Anchor.ev e u i (padCI p j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<27
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi p j h hp
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6Short560Anchor.ev e u i (vI j)=V e u i 9 j:=by
 unfold vI V newA oldA
 change D6Short560Anchor.ev e u i (sub6I (D6Direct522Data.lookup (D6Direct558IntegralPivotData.swapC j) D6Direct560Data.r9) (D6Direct522Data.lookup (D6Direct558IntegralPivotData.swapC j) D6Direct558Data.r25))=D6Short560Anchor.ev e u i (D6Direct560Data.rowAt 9 (D6Direct558IntegralPivotData.swapC j))-D6Short560Anchor.ev e u i (D6Direct558IntegralPivotData.A 25 j)
 rw [D6Direct558IntegralPivotData.A_eq 25 j (by decide)]
 unfold D6Direct560Data.rowAt D6Direct558Data.rowAt
 rw [D6Direct560Data.r9_exact,D6Direct558Data.r25_exact]
 exact ev_sub e u i _ _
theorem ev_j0 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short560Anchor.ev e u i (j0I k)=dot (List.range 51) (V e u i 9) (physical1 e u i k):=by
 unfold j0I
 change D6RankTwo538.ev e u i (dotI (List.range 51) vI (t1I k))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i j
 · intro j hj;exact ev_t1 e u i k j
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6Short560Anchor.ev e u i (wI j)=V e u i 10 j:=by
 unfold wI V newA oldA
 change D6Short560Anchor.ev e u i (sub6I (D6Direct522Data.lookup (D6Direct558IntegralPivotData.swapC j) D6Direct560Data.r10) (D6Direct522Data.lookup (D6Direct558IntegralPivotData.swapC j) D6Direct558Data.r26))=D6Short560Anchor.ev e u i (D6Direct560Data.rowAt 10 (D6Direct558IntegralPivotData.swapC j))-D6Short560Anchor.ev e u i (D6Direct558IntegralPivotData.A 26 j)
 rw [D6Direct558IntegralPivotData.A_eq 26 j (by decide)]
 unfold D6Direct560Data.rowAt D6Direct558Data.rowAt
 rw [D6Direct560Data.r10_exact,D6Direct558Data.r26_exact]
 exact ev_sub e u i _ _
theorem ev_j1 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short560Anchor.ev e u i (j1I k)=dot (List.range 51) (V e u i 10) (physical1 e u i k):=by
 unfold j1I
 change D6RankTwo538.ev e u i (dotI (List.range 51) wI (t1I k))=_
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
end D6Short560Coeff


import D6Short557Anchor
import D6RankTwo538Sparse
namespace D6Short557Coeff
open D6Short557Anchor D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def oldColI (p j:Nat):Six Int:=if p=13 then D6Short554Cache25.col j else D6Short554Cache26.col j
def vI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct537Data.r11) (D6Direct522Data.lookup j D6Direct536Data.r25)
def wI (j:Nat):Six Int:=sub6I (D6Direct522Data.lookup j D6Direct537Data.r12) (D6Direct522Data.lookup j D6Direct536Data.r26)
def Vfull:List (Nat×Six Int):=[(0,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(18,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
theorem vfull_exact:sparseRows (List.range 51) vI=Vfull:=by decide +kernel
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 51) vI g=sparseDot Vfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,vfull_exact]
def Wfull:List (Nat×Six Int):=[(19,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨-1,0,0⟩,⟨0,0,0⟩⟩)]
theorem wfull_exact:sparseRows (List.range 51) wI=Wfull:=by decide +kernel
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 51) wI g=sparseDot Wfull g:=by rw [D6RankTwo538Sparse.dotI_dense,dense_sparse,wfull_exact]
def t0I (k j:Nat):Six Int:=scale6 (D6Direct554Data.weightAt j) (D6Direct554Data.colAt j k)
def t1I (k j:Nat):Six Int:=scale6 (D6Direct557Data.weightAt j) (D6Direct557Data.colAt j k)
def padCI (p j:Nat):Six Int:=if j<27 then oldColI p j else zero6
def J0 (k:Nat):Six Int:=(#[⟨⟨827490370978578432,1210781617819582464,-264138749442588672⟩,⟨0,0,0⟩⟩,⟨⟨-1177895693918797824,-977325453911359488,796231535922315264⟩,⟨0,0,0⟩⟩,⟨⟨246741622192078848,3070196206338048,-141100169563963392⟩,⟨0,0,0⟩⟩,⟨⟨-3575206100906016768,4250368840698691584,911078679399825408⟩,⟨0,0,0⟩⟩,⟨⟨14597099579366178816,-11642956524936757248,5966344647341113344⟩,⟨0,0,0⟩⟩,⟨⟨-16686467508881326080,9416764250374275072,-159552448075137024⟩,⟨0,0,0⟩⟩,⟨⟨261326998097664933888,-93069466605187497984,-60405461599687016448⟩,⟨0,0,0⟩⟩,⟨⟨-52418010479635464192,24456700493168640000,-22737715673872465920⟩,⟨0,0,0⟩⟩,⟨⟨-1504869172444466774016,-780962950156168200192,1293313549130589536256⟩,⟨0,0,0⟩⟩,⟨⟨-5290088967009533952,3412697994534715392,986149446842155008⟩,⟨0,0,0⟩⟩,⟨⟨3227383912964358144,-3555625501006036992,320900427815387136⟩,⟨0,0,0⟩⟩,⟨⟨-8146406771523452928,15465827937867792384,-4344007882943004672⟩,⟨0,0,0⟩⟩,⟨⟨11212829468799860736,-14960786180722065408,3979288428998590464⟩,⟨0,0,0⟩⟩,⟨⟨-2930636449911078912,3074719527704788992,-811190796872515584⟩,⟨0,0,0⟩⟩,⟨⟨14969735541341945856,-15443215697553850368,5450941180116762624⟩,⟨0,0,0⟩⟩,⟨⟨-7235786113736441856,15061594363194114048,-6932296644565499904⟩,⟨0,0,0⟩⟩,⟨⟨-154951781228937216,-2473777730774040576,1989542378425417728⟩,⟨0,0,0⟩⟩,⟨⟨8689778812028977152,21128474448893313024,-22157671630008287232⟩,⟨0,0,0⟩⟩,⟨⟨-10871958401924726784,-56731786758554124288,59881918184989261824⟩,⟨0,0,0⟩⟩,⟨⟨10833191834532446208,163372338753493794816,-143973134601568124928⟩,⟨0,0,0⟩⟩,⟨⟨434605184079888384,-323919025569757396992,337188845729358544896⟩,⟨0,0,0⟩⟩,⟨⟨450402703631865348096,261982819400728707072,-242420395675474722816⟩,⟨0,0,0⟩⟩,⟨⟨-805510418870021652480,352024528413914038272,4987201705822126080⟩,⟨0,0,0⟩⟩,⟨⟨12363184119784893579264,-7558962239480593907712,-2784533764153156829184⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j0I (k:Nat):Six Int:=dotI (List.range 51) vI (t1I k)
theorem j0_sparse (k:Nat):j0I k=sparseDot Vfull (t1I k):=by unfold j0I;rw [dot_vfull]
def J1 (k:Nat):Six Int:=(#[⟨⟨-2996661167241953280,-343774824860221440,-1337297461275033600⟩,⟨0,0,0⟩⟩,⟨⟨1747694154114662400,-607542582613770240,1357913385979576320⟩,⟨0,0,0⟩⟩,⟨⟨-25572702409654272,306241037878296576,-283563354382467072⟩,⟨0,0,0⟩⟩,⟨⟨-7619868555142103040,-4402090181980323840,2347988700113141760⟩,⟨0,0,0⟩⟩,⟨⟨3195152129847459840,27912110156021760,-19527606864645980160⟩,⟨0,0,0⟩⟩,⟨⟨-3902919908124524544,-6632048244637040640,16526671383787732992⟩,⟨0,0,0⟩⟩,⟨⟨70359855367669678080,101902044238215905280,-211468489338370129920⟩,⟨0,0,0⟩⟩,⟨⟨-62331531501546504192,95696957915843788800,67369014587777089536⟩,⟨0,0,0⟩⟩,⟨⟨2722233278707877806080,-2028751230977200619520,705197611153568563200⟩,⟨0,0,0⟩⟩,⟨⟨-4164686733053853696,-2506192848362078208,3659921069799505920⟩,⟨0,0,0⟩⟩,⟨⟨4872129891831644160,1030716766747557888,-2481691255624237056⟩,⟨0,0,0⟩⟩,⟨⟨-21708941618841845760,-1613038332867379200,7472879514939555840⟩,⟨0,0,0⟩⟩,⟨⟨18879432838493306880,2088265892447846400,-10812276563319521280⟩,⟨0,0,0⟩⟩,⟨⟨-3443368578646278144,220114201618612224,2701551083593728000⟩,⟨0,0,0⟩⟩,⟨⟨17304211094365470720,-5139368324477091840,-13828411896890327040⟩,⟨0,0,0⟩⟩,⟨⟨-22252087540561674240,7901044885295923200,6701909299028951040⟩,⟨0,0,0⟩⟩,⟨⟨4039575018264723456,-2299734907917238272,-463199620367843328⟩,⟨0,0,0⟩⟩,⟨⟨-41448885727177605120,27001126515891240960,4938197168290529280⟩,⟨0,0,0⟩⟩,⟨⟨98411777878315499520,-73287469667321118720,-25784099436378193920⟩,⟨0,0,0⟩⟩,⟨⟨-273030405596695756800,169483450263726981120,58710833919901040640⟩,⟨0,0,0⟩⟩,⟨⟨412699872874982277120,-466680177150079795200,-120140447994111590400⟩,⟨0,0,0⟩⟩,⟨⟨-660135950333289431040,493405920049716264960,-697876077030502563840⟩,⟨0,0,0⟩⟩,⟨⟨-87032033452580929536,-251052242160756719616,885887268282855063552⟩,⟨0,0,0⟩⟩,⟨⟨8531408852147628933120,7272327649606804439040,-8151659629393634918400⟩,⟨0,0,0⟩⟩]:Array (Six Int))[k]?.getD zero6
def j1I (k:Nat):Six Int:=dotI (List.range 51) wI (t1I k)
theorem j1_sparse (k:Nat):j1I k=sparseDot Wfull (t1I k):=by unfold j1I;rw [dot_wfull]
def aI (k:Nat):Int:=D6Direct557Data.lc[k]?.getD 0
def bI (k:Nat):Int:=D6Direct554Data.lc[k]?.getD 0
def dI:Int:=D6Short554ReusableCoeff.reusableDI
def shortL (k j:Nat):Six Int:=scale6 (dI*bI k) (t1I k j)
def shortR (k j:Nat):Six Int:=sub6I (sub6I (scale6 (dI*aI k) (t0I k j)) (scale6 (bI k) (mul6 (padCI 13 j) (J0 k)))) (scale6 (bI k) (mul6 (padCI 14 j) (J1 k)))
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct554Data.weightAt j)*D6Short557Anchor.ev e u i (D6Direct554Data.colAt j k)
def physical1 (e:Emb Int K)(u i:K)(k j:Nat):K:=e.f (D6Direct557Data.weightAt j)*D6Short557Anchor.ev e u i (D6Direct557Data.colAt j k)
def pad (e:Emb Int K)(u i:K)(p j:Nat):K:=if j<27 then oldC e u i j p else 0
theorem ev_scale (e:Emb Int K)(u i:K)(a:Int)(x:Six Int):D6Short557Anchor.ev e u i (scale6 a x)=e.f a*D6Short557Anchor.ev e u i x:=by
 unfold D6Short557Anchor.ev;rw [map6_scale,eval6_scale]
theorem ev_t0 (e:Emb Int K)(u i:K)(k j:Nat):D6Short557Anchor.ev e u i (t0I k j)=physical0 e u i k j:=by unfold t0I physical0;rw [ev_scale]
theorem ev_t1 (e:Emb Int K)(u i:K)(k j:Nat):D6Short557Anchor.ev e u i (t1I k j)=physical1 e u i k j:=by unfold t1I physical1;rw [ev_scale]
theorem ev_oldCol (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hj:j<27)(hp:p=13∨p=14):
 D6Short557Anchor.ev e u i (oldColI p j)=oldC e u i j p:=by
 rcases hp with h|h
 · subst p;change D6Short554Anchor.ev e u i (D6Short554Cache25.col j)=D6Short554Reusable.reusableC e u i j 25
   exact D6Short554Cache25.actual_column25 e u i hu hi ⟨j,hj⟩
 · subst p;change D6Short554Anchor.ev e u i (D6Short554Cache26.col j)=D6Short554Reusable.reusableC e u i j 26
   exact D6Short554Cache26.actual_column26 e u i hu hi ⟨j,hj⟩
theorem ev_pad (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p j:Nat)(hp:p=13∨p=14):
 D6Short557Anchor.ev e u i (padCI p j)=pad e u i p j:=by
 unfold padCI pad
 by_cases h:j<27
 · rw [if_pos h,if_pos h];exact ev_oldCol e u i hu hi p j h hp
 · rw [if_neg h,if_neg h];exact ev_zero e u i
theorem old25_base (j:Nat):D6Direct554Data.rowAt 25 j=D6Direct522Data.lookup j D6Direct536Data.r25:=by
 unfold D6Direct554Data.rowAt
 rw [D6Direct554Data.r25_exact]
 rfl
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6Short557Anchor.ev e u i (vI j)=V e u i 13 j:=by
 unfold vI V newA oldA D6RankListPermutationCore.rowPerm D6Short554Anchor.newA
 change D6Short557Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct537Data.r11) (D6Direct522Data.lookup j D6Direct536Data.r25))=
   D6Short557Anchor.ev e u i (D6Direct557Data.rowAt 13 j)-D6Short557Anchor.ev e u i (D6Direct554Data.rowAt 25 j)
 unfold D6Direct557Data.rowAt
 rw [D6Direct557Data.r13_exact,old25_base j]
 exact ev_sub e u i _ _
theorem ev_j0 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short557Anchor.ev e u i (j0I k)=dot (List.range 51) (V e u i 13) (physical1 e u i k):=by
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
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6Short557Anchor.ev e u i (wI j)=V e u i 14 j:=by
 unfold wI V newA oldA D6RankListPermutationCore.rowPerm D6Short554Anchor.newA
 change D6Short557Anchor.ev e u i (sub6I (D6Direct522Data.lookup j D6Direct537Data.r12) (D6Direct522Data.lookup j D6Direct536Data.r26))=
   D6Short557Anchor.ev e u i (D6Direct557Data.rowAt 14 j)-D6Short557Anchor.ev e u i (D6Direct554Data.rowAt 26 j)
 unfold D6Direct557Data.rowAt
 rw [D6Direct557Data.r14_exact,old26_base j]
 exact ev_sub e u i _ _
theorem ev_j1 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat):D6Short557Anchor.ev e u i (j1I k)=dot (List.range 51) (V e u i 14) (physical1 e u i k):=by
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
end D6Short557Coeff


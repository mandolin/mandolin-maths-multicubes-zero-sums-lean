import D6Short552Coeff
namespace D6Short552Small
open D6Short552Anchor D6Short552Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def B (p c:Nat):Six Int:=if p=9 then (if c=9 then ⟨⟨-2817277519904834598799453664522503874150400,2570848192473604579376906134872869830656000,3610537321564566063749784740864360605286400⟩,⟨0,0,0⟩⟩ else ⟨⟨-138707418196199683606184540494372620541624320,-107329290915459234732514287924704708489379840,-85209723327736884315143041482067514417479680⟩,⟨0,0,0⟩⟩) else (if c=9 then ⟨⟨-2897020059270219831015329776316388370022400,2027411425982919539515411837489371099955200,-1854750571389182752485472000781368845926400⟩,⟨0,0,0⟩⟩ else ⟨⟨287028504138604913364631892537687978645913600,231683201898502933626621758512288131081830400,183338000718071442861088319117687462559744000⟩,⟨0,0,0⟩⟩)
def CI (p c:Nat):Six Int:=if p=9 then (if c=9 then ⟨⟨49516321003687531591058023363890963935622129965210953119709407836450282688969814664175220079461393148374368963420890019519903113104157289694965995646999430101186994924612138151311443127064763443603130286080000000000,542965175098398368972859887547236524276272670794668650872841135191988133198800510158704010156883527255663049111143893435481173026272397112020535695021423987017692421104609479570283186562785128509153975730176000000000,109208704874202384155417158017955272289691685173583975602783650749037391527397177524795165650208710127472103835811631151001086309196674725657200174963744297655500033785465551273727212096300830388152086560768000000000⟩,⟨0,0,0⟩⟩ else ⟨⟨370255982670050106785290296599851122068630707236651170232626447378275564911343369825848766780604329308345301192916813499710686506778485375053175324754705268548378419550567281719985341408860727951374185136128000000000,-110342203374773911352228862698951965589093613443188844047146136742939263451310942423981502765810178134965552229162992636043615720701734579436158349857169220109753514933895662596388423686803606357168065871872000000000,123074327469563922210309607365826921672240794125103874873684711310041793895510932961299707734609290588245628960260705487467052139750148499263437631383446602472058855671941541151471445301266623416426538467328000000000⟩,⟨0,0,0⟩⟩) else (if c=9 then ⟨⟨-82246688247149489238464327134505037135986232106735952509074931674334891590925471879181176260264027902968865561753010407027203762489805420600717332579172936209961172514451770237852725282018810304441469632512000000000,-285592208357399112622064923157166077794339753996485301297678875850777679959118312433903045778008130751000698085951893371510234273147607721771689358374075964840420450097068847938710527464076694122551442407424000000000,280645531472928253158641403947170939689064956462227964147227540130620300725868526220829722675880676454112663262080305850221261782388093149943922880426660518337359086249309875087077853163114325519547305558016000000000⟩,⟨0,0,0⟩⟩ else ⟨⟨-601370695118585397996233038103171739702681360240071130953470690305325878952288351608553771039065839225088730400089924233189011680172120739489302627947048918006544777106196419321397144233824372021060607934464000000000,419630146880673115674950944630183595029651171201914876058257750473589469768813258025594125021008646795098623454830421261356387734611249861524448694988385846470984018453282766155809123482724493040629764325376000000000,49820261819320125333906909519386414882539431308375427468844949164971054592877123143489794285295458646615162080939317724169856172932100179842923178613064107833334015200614261313199736434891526010500991156224000000000⟩,⟨0,0,0⟩⟩)
def normInt:Int:=4178528959198965709908006058042183712347057497217263927509253782085514606589167090047154571738199740793642559292271890774111182099048157505729405801063109312587084668667966300659037633027301075454570107635204519673233129556966061862086628608468582400000000000
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_exact11_11:add6 (scalarI (if 9=9 then dI else 0)) (dotI (List.range 24) vI (oldColI 9))=B 9 9:=by decide +kernel
theorem B_eval11_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) 9 9=D6Short552Anchor.ev e u i (B 9 9):=by
 rw [←B_exact11_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 9=9 then dI else 0)) (dotI (List.range 24) vI (oldColI 9)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 9 j))=
   VC (List.range 24) (V e u i 9) (oldC e u i) 9:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 9 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_exact11_12:add6 (scalarI (if 9=10 then dI else 0)) (dotI (List.range 24) vI (oldColI 10))=B 9 10:=by decide +kernel
theorem B_eval11_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) 9 10=D6Short552Anchor.ev e u i (B 9 10):=by
 rw [←B_exact11_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 9=10 then dI else 0)) (dotI (List.range 24) vI (oldColI 10)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 10 j))=
   VC (List.range 24) (V e u i 9) (oldC e u i) 10:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 10 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_11:add6 (scalarI (if 10=9 then dI else 0)) (dotI (List.range 24) wI (oldColI 9))=B 10 9:=by decide +kernel
theorem B_eval12_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) 10 9=D6Short552Anchor.ev e u i (B 10 9):=by
 rw [←B_exact12_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 10=9 then dI else 0)) (dotI (List.range 24) wI (oldColI 9)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 9 j))=
   VC (List.range 24) (V e u i 10) (oldC e u i) 9:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 9 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_12:add6 (scalarI (if 10=10 then dI else 0)) (dotI (List.range 24) wI (oldColI 10))=B 10 10:=by decide +kernel
theorem B_eval12_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) 10 10=D6Short552Anchor.ev e u i (B 10 10):=by
 rw [←B_exact12_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 10=10 then dI else 0)) (dotI (List.range 24) wI (oldColI 10)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 10 j))=
   VC (List.range 24) (V e u i 10) (oldC e u i) 10:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 10 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat)(hp:p∈S)(hc:c∈S):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) p c=D6Short552Anchor.ev e u i (B p c):=by
 have P:p=9∨p=10:=by simpa [S] using hp
 have C:c=9∨c=10:=by simpa [S] using hc
 rcases P with P|P <;> rcases C with C|C <;> subst p <;> subst c
 · exact B_eval11_11 e u i hu hi
 · exact B_eval11_12 e u i hu hi
 · exact B_eval12_11 e u i hu hi
 · exact B_eval12_12 e u i hu hi
def CB (e:Emb Int K)(u i:K)(p c:Nat):K:=D6Short552Anchor.ev e u i (CI p c)
theorem left_exact11_11:add6 (mul6 (CI 9 9) (B 9 9)) (mul6 (CI 9 10) (B 10 9))=scalarI (if 9=9 then normInt else 0):=by decide +kernel
theorem right_exact11_11:add6 (mul6 (B 9 9) (CI 9 9)) (mul6 (B 9 10) (CI 10 9))=scalarI (if 9=9 then normInt else 0):=by decide +kernel
theorem left_exact11_12:add6 (mul6 (CI 9 9) (B 9 10)) (mul6 (CI 9 10) (B 10 10))=scalarI (if 9=10 then normInt else 0):=by decide +kernel
theorem right_exact11_12:add6 (mul6 (B 9 9) (CI 9 10)) (mul6 (B 9 10) (CI 10 10))=scalarI (if 9=10 then normInt else 0):=by decide +kernel
theorem left_exact12_11:add6 (mul6 (CI 10 9) (B 9 9)) (mul6 (CI 10 10) (B 10 9))=scalarI (if 10=9 then normInt else 0):=by decide +kernel
theorem right_exact12_11:add6 (mul6 (B 10 9) (CI 9 9)) (mul6 (B 10 10) (CI 10 9))=scalarI (if 10=9 then normInt else 0):=by decide +kernel
theorem left_exact12_12:add6 (mul6 (CI 10 9) (B 9 10)) (mul6 (CI 10 10) (B 10 10))=scalarI (if 10=10 then normInt else 0):=by decide +kernel
theorem right_exact12_12:add6 (mul6 (B 10 9) (CI 9 10)) (mul6 (B 10 10) (CI 10 10))=scalarI (if 10=10 then normInt else 0):=by decide +kernel
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
 have R:r=9∨r=10:=by simpa [S] using hr
 have C:c=9∨c=10:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short552Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short552Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short552Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short552Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
 have R:r=9∨r=10:=by simpa [S] using hr
 have C:c=9∨c=10:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short552Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short552Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short552Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short552Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind

#print axioms B_eval
#print axioms norm_nonzero
#print axioms small_left
#print axioms small_right
end D6Short552Small





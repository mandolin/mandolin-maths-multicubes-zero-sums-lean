import D6Short553Coeff
namespace D6Short553Small
open D6Short553Anchor D6Short553Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def B (p c:Nat):Six Int:=if p=10 then (if c=10 then ⟨⟨-380085083267467230947712500811853092775526400,-300467952941274845043277364432162652369715200,-240981833248968067965636638215011844069785600⟩,⟨0,0,0⟩⟩ else ⟨⟨-138707418196199683606184540494372620541624320,-107329290915459234732514287924704708489379840,-85209723327736884315143041482067514417479680⟩,⟨0,0,0⟩⟩) else (if c=10 then ⟨⟨817095055592115653187840618339184737779712000,649268444502269124716384317718720102478643200,513997135645847131681900271533150775436902400⟩,⟨0,0,0⟩⟩ else ⟨⟨287028504138604913364631892537687978645913600,231683201898502933626621758512288131081830400,183338000718071442861088319117687462559744000⟩,⟨0,0,0⟩⟩)
def CI (p c:Nat):Six Int:=if p=10 then (if c=10 then ⟨⟨108317848896459452818586864676972470171202169296786407827220782517191357834726880499461608851768386045034707563911071489115832270530274484852560772430933707702509362614243530374877700482699635641279626346496000000000,-203772013889757310350374648930653053814979014940749115670976371544334621236776317995453074992754062605744284999867315261352679256856215133197070853671958795421825503159990436015222394593920725314118336118784000000000,143492040511691231796655778713089081239080321493017794534565214059954193047393044040652411717262158902089115400381868803272093451767757831706715176494734883191093074051864390588757526957705752867965316890624000000000⟩,⟨0,0,0⟩⟩ else ⟨⟨-83928366320610308355717932777766212325586369768765662260593698788301230979073916442053618782693879240022039927466129331303565726080213175800300999442836613716735411344120737841152402211919114296247109812224000000000,187283372826515557393909705544082006727107664552296576368889853656642895696182538535630327128773296610909626323019328570081130339202379317201699181564718428111417860734764370494833828868565695391186676613120000000000,-72260119281486546456739073084677149502142858590530626306048090844931345851523339382575827313158532977271236499175629776604495291280752718602680271676253412800900770646561450451653666047476297757358802599936000000000⟩,⟨0,0,0⟩⟩) else (if c=10 then ⟨⟨35153089430458155595029947087794657060843304293088474942262839014341466722535490489703382966807542689363590844468745376398104404270410775586142891173012078402415700489803031516200468182044755954257639768064000000000,-71996808299151289117727895335817096238838545016023360932117845421885674303338441367560965876022103583833963345254405270881178827565991363319993775964283876593040142893151443914467086738242484012964978360320000000000,-105855021447906283883234086339114360678428982959503926575629509985358341581041857335930073713773252658384572337102912655529981736812644784808399404194413581852236410223377191050102963166533261577349094178816000000000⟩,⟨0,0,0⟩⟩ else ⟨⟨-247959724803080510270899664905371129304291983403020261766217145824459494743153837922872779828671439152178643598226165691368692414895824663175835832143430749561048208422856539588558507129787914385784183980032000000000,8737644002061030992007873177455330076749192675362268080960684125183329662090498792519317777499956054711307851972677665133138250603842310407557353188729031443570105451689558034936282891275231098004972765184000000000,83689307617934079982077862190985771274119473497346305011746358251399839587577503011442417736213371103388687754751141886521204922647178028357856737888180050591093117883002317826349778173878930847748325376000000000000⟩,⟨0,0,0⟩⟩)
def normInt:Int:=927539713455026982162898202630098307123602736184745234965373713205440621118029624783692138551540943602337531731579440003433238424066597470357848874178101107953824388848436280005364395182003464686550454060949414306712147536683543207431755209795174400000000000
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_exact11_11:add6 (scalarI (if 10=10 then dI else 0)) (dotI (List.range 24) vI (oldColI 10))=B 10 10:=by decide +kernel
theorem B_eval11_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) 10 10=D6Short553Anchor.ev e u i (B 10 10):=by
 rw [←B_exact11_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 10=10 then dI else 0)) (dotI (List.range 24) vI (oldColI 10)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 10 j))=
   VC (List.range 24) (V e u i 10) (oldC e u i) 10:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 10 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_exact11_12:add6 (scalarI (if 10=11 then dI else 0)) (dotI (List.range 24) vI (oldColI 11))=B 10 11:=by decide +kernel
theorem B_eval11_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) 10 11=D6Short553Anchor.ev e u i (B 10 11):=by
 rw [←B_exact11_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 10=11 then dI else 0)) (dotI (List.range 24) vI (oldColI 11)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 11 j))=
   VC (List.range 24) (V e u i 10) (oldC e u i) 11:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 11 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_11:add6 (scalarI (if 11=10 then dI else 0)) (dotI (List.range 24) wI (oldColI 10))=B 11 10:=by decide +kernel
theorem B_eval12_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) 11 10=D6Short553Anchor.ev e u i (B 11 10):=by
 rw [←B_exact12_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 11=10 then dI else 0)) (dotI (List.range 24) wI (oldColI 10)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 10 j))=
   VC (List.range 24) (V e u i 11) (oldC e u i) 10:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 10 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_12:add6 (scalarI (if 11=11 then dI else 0)) (dotI (List.range 24) wI (oldColI 11))=B 11 11:=by decide +kernel
theorem B_eval12_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) 11 11=D6Short553Anchor.ev e u i (B 11 11):=by
 rw [←B_exact12_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 11=11 then dI else 0)) (dotI (List.range 24) wI (oldColI 11)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 11 j))=
   VC (List.range 24) (V e u i 11) (oldC e u i) 11:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 11 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat)(hp:p∈S)(hc:c∈S):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) p c=D6Short553Anchor.ev e u i (B p c):=by
 have P:p=10∨p=11:=by simpa [S] using hp
 have C:c=10∨c=11:=by simpa [S] using hc
 rcases P with P|P <;> rcases C with C|C <;> subst p <;> subst c
 · exact B_eval11_11 e u i hu hi
 · exact B_eval11_12 e u i hu hi
 · exact B_eval12_11 e u i hu hi
 · exact B_eval12_12 e u i hu hi
def CB (e:Emb Int K)(u i:K)(p c:Nat):K:=D6Short553Anchor.ev e u i (CI p c)
theorem left_exact11_11:add6 (mul6 (CI 10 10) (B 10 10)) (mul6 (CI 10 11) (B 11 10))=scalarI (if 10=10 then normInt else 0):=by decide +kernel
theorem right_exact11_11:add6 (mul6 (B 10 10) (CI 10 10)) (mul6 (B 10 11) (CI 11 10))=scalarI (if 10=10 then normInt else 0):=by decide +kernel
theorem left_exact11_12:add6 (mul6 (CI 10 10) (B 10 11)) (mul6 (CI 10 11) (B 11 11))=scalarI (if 10=11 then normInt else 0):=by decide +kernel
theorem right_exact11_12:add6 (mul6 (B 10 10) (CI 10 11)) (mul6 (B 10 11) (CI 11 11))=scalarI (if 10=11 then normInt else 0):=by decide +kernel
theorem left_exact12_11:add6 (mul6 (CI 11 10) (B 10 10)) (mul6 (CI 11 11) (B 11 10))=scalarI (if 11=10 then normInt else 0):=by decide +kernel
theorem right_exact12_11:add6 (mul6 (B 11 10) (CI 10 10)) (mul6 (B 11 11) (CI 11 10))=scalarI (if 11=10 then normInt else 0):=by decide +kernel
theorem left_exact12_12:add6 (mul6 (CI 11 10) (B 10 11)) (mul6 (CI 11 11) (B 11 11))=scalarI (if 11=11 then normInt else 0):=by decide +kernel
theorem right_exact12_12:add6 (mul6 (B 11 10) (CI 10 11)) (mul6 (B 11 11) (CI 11 11))=scalarI (if 11=11 then normInt else 0):=by decide +kernel
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
 have R:r=10∨r=11:=by simpa [S] using hr
 have C:c=10∨c=11:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short553Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short553Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short553Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short553Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
 have R:r=10∨r=11:=by simpa [S] using hr
 have C:c=10∨c=11:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short553Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short553Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short553Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short553Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind

#print axioms B_eval
#print axioms norm_nonzero
#print axioms small_left
#print axioms small_right
end D6Short553Small





import D6Short564Coeff
namespace D6Short564Small
open D6Short564Anchor D6Short564Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def B (p c:Nat):Six Int:=if p=11 then (if c=11 then ⟨⟨-17850305371173065668952064,3841073104299388898138112,-14367711158142139645449216⟩,⟨0,0,0⟩⟩ else ⟨⟨72555289155179663167819776,-3531795092334162622384128,12049611629057867236789248⟩,⟨0,0,0⟩⟩) else (if c=11 then ⟨⟨12480757966767214166906880,-15472428194914566152816640,-3781893852668781682443264⟩,⟨0,0,0⟩⟩ else ⟨⟨40477235061476799906883584,14863153084430155326167040,36815476135471051733160960⟩,⟨0,0,0⟩⟩)
def CI (p c:Nat):Six Int:=if p=11 then (if c=11 then ⟨⟨-281882098879587990,-26800485110465275,-68398870349999187⟩,⟨0,0,0⟩⟩ else ⟨⟨282860855426994902,171306691759594713,-115996036747107262⟩,⟨0,0,0⟩⟩) else (if c=11 then ⟨⟨68365432398943430,11806609407623121,-82007488785202035⟩,⟨0,0,0⟩⟩ else ⟨⟨151984859853896738,-8956224094174809,-7270224191038668⟩,⟨0,0,0⟩⟩)
def normInt:Int:=11100425803879028129398202993810210992508928
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_exact11_11:add6 (scalarI (if 11=11 then dI else 0)) (dotI (List.range 30) vI (oldColI 11))=B 11 11:=by decide +kernel
theorem B_eval11_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) 11 11=D6Short564Anchor.ev e u i (B 11 11):=by
 rw [←B_exact11_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 11=11 then dI else 0)) (dotI (List.range 30) vI (oldColI 11)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 30) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 11 j))=
   VC (List.range 30) (V e u i 11) (oldC e u i) 11:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 11 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_exact11_12:add6 (scalarI (if 11=12 then dI else 0)) (dotI (List.range 30) vI (oldColI 12))=B 11 12:=by decide +kernel
theorem B_eval11_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) 11 12=D6Short564Anchor.ev e u i (B 11 12):=by
 rw [←B_exact11_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 11=12 then dI else 0)) (dotI (List.range 30) vI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 30) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 30) (V e u i 11) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_11:add6 (scalarI (if 12=11 then dI else 0)) (dotI (List.range 30) wI (oldColI 11))=B 12 11:=by decide +kernel
theorem B_eval12_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) 12 11=D6Short564Anchor.ev e u i (B 12 11):=by
 rw [←B_exact12_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=11 then dI else 0)) (dotI (List.range 30) wI (oldColI 11)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 30) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 11 j))=
   VC (List.range 30) (V e u i 12) (oldC e u i) 11:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 11 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_12:add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 30) wI (oldColI 12))=B 12 12:=by decide +kernel
theorem B_eval12_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) 12 12=D6Short564Anchor.ev e u i (B 12 12):=by
 rw [←B_exact12_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 30) wI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 30) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 30) (V e u i 12) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat)(hp:p∈S)(hc:c∈S):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) p c=D6Short564Anchor.ev e u i (B p c):=by
 have P:p=11∨p=12:=by simpa [S] using hp
 have C:c=11∨c=12:=by simpa [S] using hc
 rcases P with P|P <;> rcases C with C|C <;> subst p <;> subst c
 · exact B_eval11_11 e u i hu hi
 · exact B_eval11_12 e u i hu hi
 · exact B_eval12_11 e u i hu hi
 · exact B_eval12_12 e u i hu hi
def CB (e:Emb Int K)(u i:K)(p c:Nat):K:=D6Short564Anchor.ev e u i (CI p c)
theorem left_exact11_11:add6 (mul6 (CI 11 11) (B 11 11)) (mul6 (CI 11 12) (B 12 11))=scalarI (if 11=11 then normInt else 0):=by decide +kernel
theorem right_exact11_11:add6 (mul6 (B 11 11) (CI 11 11)) (mul6 (B 11 12) (CI 12 11))=scalarI (if 11=11 then normInt else 0):=by decide +kernel
theorem left_exact11_12:add6 (mul6 (CI 11 11) (B 11 12)) (mul6 (CI 11 12) (B 12 12))=scalarI (if 11=12 then normInt else 0):=by decide +kernel
theorem right_exact11_12:add6 (mul6 (B 11 11) (CI 11 12)) (mul6 (B 11 12) (CI 12 12))=scalarI (if 11=12 then normInt else 0):=by decide +kernel
theorem left_exact12_11:add6 (mul6 (CI 12 11) (B 11 11)) (mul6 (CI 12 12) (B 12 11))=scalarI (if 12=11 then normInt else 0):=by decide +kernel
theorem right_exact12_11:add6 (mul6 (B 12 11) (CI 11 11)) (mul6 (B 12 12) (CI 12 11))=scalarI (if 12=11 then normInt else 0):=by decide +kernel
theorem left_exact12_12:add6 (mul6 (CI 12 11) (B 11 12)) (mul6 (CI 12 12) (B 12 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem right_exact12_12:add6 (mul6 (B 12 11) (CI 11 12)) (mul6 (B 12 12) (CI 12 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
 have R:r=11∨r=12:=by simpa [S] using hr
 have C:c=11∨c=12:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short564Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short564Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short564Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short564Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
 have R:r=11∨r=12:=by simpa [S] using hr
 have C:c=11∨c=12:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short564Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short564Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short564Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short564Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind

#print axioms B_eval
#print axioms norm_nonzero
#print axioms small_left
#print axioms small_right
end D6Short564Small





import D6Short560Coeff
namespace D6Short560Small
open D6Short560Anchor D6Short560Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def B (p c:Nat):Six Int:=if p=9 then (if c=9 then ⟨⟨25511101277473682174261760,0,0⟩,⟨0,0,0⟩⟩ else ⟨⟨0,0,0⟩,⟨0,0,0⟩⟩) else (if c=9 then ⟨⟨0,0,0⟩,⟨0,0,0⟩⟩ else ⟨⟨25511101277473682174261760,0,0⟩,⟨0,0,0⟩⟩)
def CI (p c:Nat):Six Int:=if p=9 then (if c=9 then ⟨⟨1,0,0⟩,⟨0,0,0⟩⟩ else ⟨⟨0,0,0⟩,⟨0,0,0⟩⟩) else (if c=9 then ⟨⟨0,0,0⟩,⟨0,0,0⟩⟩ else ⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)
def normInt:Int:=25511101277473682174261760
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_exact11_11:add6 (scalarI (if 9=9 then dI else 0)) (dotI (List.range 27) vI (oldColI 9))=B 9 9:=by decide +kernel
theorem B_eval11_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 9 9=D6Short560Anchor.ev e u i (B 9 9):=by
 rw [←B_exact11_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 9=9 then dI else 0)) (dotI (List.range 27) vI (oldColI 9)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 9 j))=
   VC (List.range 27) (V e u i 9) (oldC e u i) 9:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 9 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_exact11_12:add6 (scalarI (if 9=10 then dI else 0)) (dotI (List.range 27) vI (oldColI 10))=B 9 10:=by decide +kernel
theorem B_eval11_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 9 10=D6Short560Anchor.ev e u i (B 9 10):=by
 rw [←B_exact11_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 9=10 then dI else 0)) (dotI (List.range 27) vI (oldColI 10)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 10 j))=
   VC (List.range 27) (V e u i 9) (oldC e u i) 10:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 10 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_11:add6 (scalarI (if 10=9 then dI else 0)) (dotI (List.range 27) wI (oldColI 9))=B 10 9:=by decide +kernel
theorem B_eval12_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 10 9=D6Short560Anchor.ev e u i (B 10 9):=by
 rw [←B_exact12_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 10=9 then dI else 0)) (dotI (List.range 27) wI (oldColI 9)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 9 j))=
   VC (List.range 27) (V e u i 10) (oldC e u i) 9:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 9 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_12:add6 (scalarI (if 10=10 then dI else 0)) (dotI (List.range 27) wI (oldColI 10))=B 10 10:=by decide +kernel
theorem B_eval12_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) 10 10=D6Short560Anchor.ev e u i (B 10 10):=by
 rw [←B_exact12_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 10=10 then dI else 0)) (dotI (List.range 27) wI (oldColI 10)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 27) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 10 j))=
   VC (List.range 27) (V e u i 10) (oldC e u i) 10:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 10 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat)(hp:p∈S)(hc:c∈S):
 smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) p c=D6Short560Anchor.ev e u i (B p c):=by
 have P:p=9∨p=10:=by simpa [S] using hp
 have C:c=9∨c=10:=by simpa [S] using hc
 rcases P with P|P <;> rcases C with C|C <;> subst p <;> subst c
 · exact B_eval11_11 e u i hu hi
 · exact B_eval11_12 e u i hu hi
 · exact B_eval12_11 e u i hu hi
 · exact B_eval12_12 e u i hu hi
def CB (e:Emb Int K)(u i:K)(p c:Nat):K:=D6Short560Anchor.ev e u i (CI p c)
theorem left_exact11_11:add6 (mul6 (CI 9 9) (B 9 9)) (mul6 (CI 9 10) (B 10 9))=scalarI (if 9=9 then normInt else 0):=by decide +kernel
theorem right_exact11_11:add6 (mul6 (B 9 9) (CI 9 9)) (mul6 (B 9 10) (CI 10 9))=scalarI (if 9=9 then normInt else 0):=by decide +kernel
theorem left_exact11_12:add6 (mul6 (CI 9 9) (B 9 10)) (mul6 (CI 9 10) (B 10 10))=scalarI (if 9=10 then normInt else 0):=by decide +kernel
theorem right_exact11_12:add6 (mul6 (B 9 9) (CI 9 10)) (mul6 (B 9 10) (CI 10 10))=scalarI (if 9=10 then normInt else 0):=by decide +kernel
theorem left_exact12_11:add6 (mul6 (CI 10 9) (B 9 9)) (mul6 (CI 10 10) (B 10 9))=scalarI (if 10=9 then normInt else 0):=by decide +kernel
theorem right_exact12_11:add6 (mul6 (B 10 9) (CI 9 9)) (mul6 (B 10 10) (CI 10 9))=scalarI (if 10=9 then normInt else 0):=by decide +kernel
theorem left_exact12_12:add6 (mul6 (CI 10 9) (B 9 10)) (mul6 (CI 10 10) (B 10 10))=scalarI (if 10=10 then normInt else 0):=by decide +kernel
theorem right_exact12_12:add6 (mul6 (B 10 9) (CI 9 10)) (mul6 (B 10 10) (CI 10 10))=scalarI (if 10=10 then normInt else 0):=by decide +kernel
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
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
   simp only [D6Short560Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short560Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short560Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short560Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 27) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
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
   simp only [D6Short560Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short560Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short560Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short560Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind

#print axioms B_eval
#print axioms norm_nonzero
#print axioms small_left
#print axioms small_right
end D6Short560Small





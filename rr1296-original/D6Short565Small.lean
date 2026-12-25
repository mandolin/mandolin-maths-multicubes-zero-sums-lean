import D6Short565Coeff
namespace D6Short565Small
open D6Short565Anchor D6Short565Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def B (p c:Nat):Six Int:=if p=12 then (if c=12 then ⟨⟨-66853579431835423969843200,129640522068121343301761024,106662691327293227378459648⟩,⟨0,0,0⟩⟩ else ⟨⟨72555289155179663167819776,-3531795092334162622384128,12049611629057867236789248⟩,⟨0,0,0⟩⟩) else (if c=12 then ⟨⟨83006659223132256064229376,157734806158948704776421376,40922730472860953857180672⟩,⟨0,0,0⟩⟩ else ⟨⟨40477235061476799906883584,14863153084430155326167040,36815476135471051733160960⟩,⟨0,0,0⟩⟩)
def CI (p c:Nat):Six Int:=if p=12 then (if c=12 then ⟨⟨845646296638763970,80401455331395825,205196611049997561⟩,⟨0,0,0⟩⟩ else ⟨⟨-848582566280984706,-513920075278784139,347988110241321786⟩,⟨0,0,0⟩⟩) else (if c=12 then ⟨⟨357342753965566772,-1579732856311843881,-1334006161349963034⟩,⟨0,0,0⟩⟩ else ⟨⟨-11990032355279878,-794700352144878291,2449703894257916145⟩,⟨0,0,0⟩⟩)
def normInt:Int:=11100425803879028129398202993810210992508928
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_exact11_11:add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 30) vI (oldColI 12))=B 12 12:=by decide +kernel
theorem B_eval11_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) 12 12=D6Short565Anchor.ev e u i (B 12 12):=by
 rw [←B_exact11_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=12 then dI else 0)) (dotI (List.range 30) vI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 30) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 30) (V e u i 12) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_exact11_12:add6 (scalarI (if 12=13 then dI else 0)) (dotI (List.range 30) vI (oldColI 13))=B 12 13:=by decide +kernel
theorem B_eval11_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) 12 13=D6Short565Anchor.ev e u i (B 12 13):=by
 rw [←B_exact11_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 12=13 then dI else 0)) (dotI (List.range 30) vI (oldColI 13)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 30) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 13 j))=
   VC (List.range 30) (V e u i 12) (oldC e u i) 13:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 13 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_11:add6 (scalarI (if 13=12 then dI else 0)) (dotI (List.range 30) wI (oldColI 12))=B 13 12:=by decide +kernel
theorem B_eval12_11 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) 13 12=D6Short565Anchor.ev e u i (B 13 12):=by
 rw [←B_exact12_11]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 13=12 then dI else 0)) (dotI (List.range 30) wI (oldColI 12)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 30) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 12 j))=
   VC (List.range 30) (V e u i 13) (oldC e u i) 12:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 12 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [e.zero]) <;> grind
theorem B_exact12_12:add6 (scalarI (if 13=13 then dI else 0)) (dotI (List.range 30) wI (oldColI 13))=B 13 13:=by decide +kernel
theorem B_eval12_12 (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) 13 13=D6Short565Anchor.ev e u i (B 13 13):=by
 rw [←B_exact12_12]
 change _=D6RankTwo538.ev e u i (add6 (scalarI (if 13=13 then dI else 0)) (dotI (List.range 30) wI (oldColI 13)))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 30) (fun j=>D6RankTwo538.ev e u i (wI j)) (fun j=>D6RankTwo538.ev e u i (oldColI 13 j))=
   VC (List.range 30) (V e u i 13) (oldC e u i) 13:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_w e u i j
   · intro j hj;exact ev_oldCol e u i hu hi 13 j (List.mem_range.mp hj) (by decide)
 rw [E]
 unfold smallB δ
 simp <;> (try rw [ev_dI e u i]) <;> grind
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(p c:Nat)(hp:p∈S)(hc:c∈S):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) p c=D6Short565Anchor.ev e u i (B p c):=by
 have P:p=12∨p=13:=by simpa [S] using hp
 have C:c=12∨c=13:=by simpa [S] using hc
 rcases P with P|P <;> rcases C with C|C <;> subst p <;> subst c
 · exact B_eval11_11 e u i hu hi
 · exact B_eval11_12 e u i hu hi
 · exact B_eval12_11 e u i hu hi
 · exact B_eval12_12 e u i hu hi
def CB (e:Emb Int K)(u i:K)(p c:Nat):K:=D6Short565Anchor.ev e u i (CI p c)
theorem left_exact11_11:add6 (mul6 (CI 12 12) (B 12 12)) (mul6 (CI 12 13) (B 13 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem right_exact11_11:add6 (mul6 (B 12 12) (CI 12 12)) (mul6 (B 12 13) (CI 13 12))=scalarI (if 12=12 then normInt else 0):=by decide +kernel
theorem left_exact11_12:add6 (mul6 (CI 12 12) (B 12 13)) (mul6 (CI 12 13) (B 13 13))=scalarI (if 12=13 then normInt else 0):=by decide +kernel
theorem right_exact11_12:add6 (mul6 (B 12 12) (CI 12 13)) (mul6 (B 12 13) (CI 13 13))=scalarI (if 12=13 then normInt else 0):=by decide +kernel
theorem left_exact12_11:add6 (mul6 (CI 13 12) (B 12 12)) (mul6 (CI 13 13) (B 13 12))=scalarI (if 13=12 then normInt else 0):=by decide +kernel
theorem right_exact12_11:add6 (mul6 (B 13 12) (CI 12 12)) (mul6 (B 13 13) (CI 13 12))=scalarI (if 13=12 then normInt else 0):=by decide +kernel
theorem left_exact12_12:add6 (mul6 (CI 13 12) (B 12 13)) (mul6 (CI 13 13) (B 13 13))=scalarI (if 13=13 then normInt else 0):=by decide +kernel
theorem right_exact12_12:add6 (mul6 (B 13 12) (CI 12 13)) (mul6 (B 13 13) (CI 13 13))=scalarI (if 13=13 then normInt else 0):=by decide +kernel
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
 have R:r=12∨r=13:=by simpa [S] using hr
 have C:c=12∨c=13:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short565Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short565Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short565Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) left_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short565Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 30) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
 have R:r=12∨r=13:=by simpa [S] using hr
 have C:c=12∨c=13:=by simpa [S] using hc
 rcases R with R|R <;> rcases C with C|C <;> subst r <;> subst c
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short565Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact11_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short565Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_11
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short565Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind
 · unfold dot S CB
   simp only [List.map_cons,List.map_nil,sumR]
   rw [B_eval e u i hu hi _ _ (by decide) (by decide),B_eval e u i hu hi _ _ (by decide) (by decide)]
   have H:=congrArg (D6RankTwo538.ev e u i) right_exact12_12
   rw [ev_add,ev_mul e u i hu hi,ev_mul e u i hu hi,ev_scalar] at H
   unfold δ
   simp at H ⊢
   simp only [D6Short565Anchor.ev,D6RankTwo538.ev] at H ⊢
   try rw [e.zero] at H
   grind

#print axioms B_eval
#print axioms norm_nonzero
#print axioms small_left
#print axioms small_right
end D6Short565Small





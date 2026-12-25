import D6Short563Coeff
namespace D6Short563Small
open D6Short563Anchor D6Short563Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Braw:Six Int:=add6 (scalarI dI) (dotI (List.range 30) vI oldColI)
def B:Six Int:=⟨⟨10390703461847548843573248,1904308065219343453996032,-3351511389537013570944000⟩,⟨0,0,0⟩⟩
def normAdj:Six Int:=⟨⟨24433761564973474,542008768624334,7781752101926719⟩,⟨0,0,0⟩⟩
def normInt:Int:=279888580335053943197540023644414954989568
theorem B_exact:Braw=B:=by decide +kernel
theorem norm_exact:mul6 B normAdj=scalarI normInt:=by decide +kernel
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 30) (oldC e u i) (V e u i) (d0 e) 10 10=D6Short563Anchor.ev e u i B:=by
 rw [←B_exact]
 unfold Braw
 change _=D6RankTwo538.ev e u i (add6 (scalarI dI) (dotI (List.range 30) vI oldColI))
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 have E:dot (List.range 30) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI j))=
   VC (List.range 30) (V e u i 10) (oldC e u i) 10:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i 10 j
   · intro j hj;exact ev_oldCol e u i hu hi j (List.mem_range.mp hj)
 rw [E]
 unfold smallB δ dI d0
 simp;grind
theorem norm_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 D6Short563Anchor.ev e u i B*D6Short563Anchor.ev e u i normAdj=e.f normInt:=by
 change D6RankTwo538.ev e u i B*D6RankTwo538.ev e u i normAdj=e.f normInt
 rw [←ev_mul e u i hu hi,norm_exact,ev_scalar]
def CB (e:Emb Int K)(u i:K)(_ _:Nat):K:=D6Short563Anchor.ev e u i normAdj
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 30) (oldC e u i) (V e u i) (d0 e) j c)=e.f normInt*δ r c:=by
 have R:r=10:=by simpa [S] using hr
 have C:c=10:=by simpa [S] using hc
 subst r;subst c
 unfold dot S CB
 simp only [List.map_cons,List.map_nil,sumR]
 rw [B_eval e u i hu hi]
 have H:=norm_eval e u i hu hi
 unfold δ;simp;grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 30) (oldC e u i) (V e u i) (d0 e) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
 have R:r=10:=by simpa [S] using hr
 have C:c=10:=by simpa [S] using hc
 subst r;subst c
 unfold dot S CB
 simp only [List.map_cons,List.map_nil,sumR]
 rw [B_eval e u i hu hi]
 have H:=norm_eval e u i hu hi
 unfold δ;simp;grind
#print axioms B_exact
#print axioms norm_exact
#print axioms B_eval
#print axioms norm_eval
#print axioms small_left
#print axioms small_right
end D6Short563Small

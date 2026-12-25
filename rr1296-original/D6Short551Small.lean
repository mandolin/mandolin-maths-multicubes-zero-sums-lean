import D6Short551Coeff
namespace D6Short551Small
open D6Short551Anchor D6Short551Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Braw:Six Int:=add6 dI (dotI (List.range 24) vI oldColI)
def B:Six Int:=⟨⟨-176391886083005069190879353363293482988339200,-139872200237706575168970747066610342900531200,-110895751377917290451748413980471867106918400⟩,⟨0,0,0⟩⟩
def normAdj:Six Int:=⟨⟨91631991433893222450383361077343627919339303990074297694971572181319222750064148480000,-76585863163123519496849191961351550153701751257382277841590742827461230200797265920000,3121655194244172310762310744177820189320788739758653742808208101914653470396252160000⟩,⟨0,0,0⟩⟩
def normInt:Int:=-50311674569104798679782599377616748181185444365292940707048938297823663851492890321820887440658170593997180078698050617344000000
theorem B_exact:Braw=B:=by decide +kernel
theorem norm_exact:mul6 B normAdj=scalarI normInt:=by decide +kernel
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) 10 10=D6Short551Anchor.ev e u i B:=by
 rw [←B_exact]
 unfold Braw
 change _=D6RankTwo538.ev e u i (add6 dI (dotI (List.range 24) vI oldColI))
 rw [ev_add,ev_dot e u i hu hi]
 have E:dot (List.range 24) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI j))=
   VC (List.range 24) (V e u i 10) (oldC e u i) 10:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i 10 j (by have H:=List.mem_range.mp hj;omega)
   · intro j hj;exact ev_oldCol e u i hu hi j (List.mem_range.mp hj)
 rw [E]
 unfold smallB δ
 rw [show D6RankTwo538.ev e u i dI=d0 e u i from ev_dI e u i hu hi]
 simp;grind
theorem norm_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 D6Short551Anchor.ev e u i B*D6Short551Anchor.ev e u i normAdj=e.f normInt:=by
 change D6RankTwo538.ev e u i B*D6RankTwo538.ev e u i normAdj=e.f normInt
 rw [←ev_mul e u i hu hi,norm_exact,ev_scalar]
def CB (e:Emb Int K)(u i:K)(_ _:Nat):K:=D6Short551Anchor.ev e u i normAdj
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
 have R:r=10:=by simpa [S] using hr
 have C:c=10:=by simpa [S] using hc
 subst r;subst c
 unfold dot S CB
 simp only [List.map_cons,List.map_nil,sumR]
 rw [B_eval e u i hu hi]
 have H:=norm_eval e u i hu hi
 unfold δ;simp;grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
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
end D6Short551Small

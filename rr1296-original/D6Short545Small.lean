import D6Short545Coeff
namespace D6Short545Small
open D6Short545Anchor D6Short545Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add ev_mul)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Braw:Six Int:=add6 dI (dotI (List.range 21) vI oldColI)
def B:Six Int:=⟨⟨(-617704211924101589310741466912475015950294021963330339273490270573106214490603520000),(-490272076209992511983402076731981295079603404720598419397120582231013619400704000000),(-389129332928875946519109679799871768063181285006585202167163422747135219177881600000)⟩,⟨0,0,0⟩⟩
def normAdj:Six Int:=⟨⟨1490276574562940700807314046086544702473172483206902651421930354227436510319768146441525096955087047131666942689773249671779464318850640015309836543590400000000,149027657456294070080731404608654470247317248320690265142193035422743651031976814644152509695508704713166694268977324967177946431885064001530983654359040000000000,(-119222125965035256064585123686923576197853798656552212113754428338194920825581451715322007756406963770533355415181859973742357145508051201224786923487232000000000)⟩,⟨0,0,0⟩⟩
def normInt:Int:=(-57530786640794382007258933621705260280771011372849334918213679276872063454632874799743331787689624791625340049921434621168708315185540313751785268303151951732725696066561376037790258493955151401052973458012253585888370080350208000000000000)
theorem B_exact:Braw=B:=by decide +kernel
theorem norm_exact:mul6 B normAdj=scalarI normInt:=by decide +kernel
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem B_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) 10 10=D6Short545Anchor.ev e u i B:=by
 rw [←B_exact]
 unfold Braw
 change _=D6RankTwo538.ev e u i (add6 dI (dotI (List.range 21) vI oldColI))
 rw [ev_add,ev_dot e u i hu hi]
 have E:dot (List.range 21) (fun j=>D6RankTwo538.ev e u i (vI j)) (fun j=>D6RankTwo538.ev e u i (oldColI j))=
   VC (List.range 21) (V e u i 10) (oldC e u i) 10:=by
   unfold VC
   apply dot_congr _ _ _ _ _
   · intro j hj;exact ev_v e u i 10 j (by have H:=List.mem_range.mp hj;omega)
   · intro j hj;exact ev_oldCol e u i hu hi j (List.mem_range.mp hj)
 rw [E]
 unfold smallB δ
 rw [show D6RankTwo538.ev e u i dI=d0 e u i from ev_dI e u i hu hi]
 simp;grind
theorem norm_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 D6Short545Anchor.ev e u i B*D6Short545Anchor.ev e u i normAdj=e.f normInt:=by
 change D6RankTwo538.ev e u i B*D6RankTwo538.ev e u i normAdj=e.f normInt
 rw [←ev_mul e u i hu hi,norm_exact,ev_scalar]
def CB (e:Emb Int K)(u i:K)(_ _:Nat):K:=D6Short545Anchor.ev e u i normAdj
theorem small_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (CB e u i r) (fun j=>smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) j c)=e.f normInt*δ r c:=by
 have R:r=10:=by simpa [S] using hr
 have C:c=10:=by simpa [S] using hc
 subst r;subst c
 unfold dot S CB
 simp only [List.map_cons,List.map_nil,sumR]
 rw [B_eval e u i hu hi]
 have H:=norm_eval e u i hu hi
 unfold δ;simp;grind
theorem small_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 21) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CB e u i j c)=e.f normInt*δ r c:=by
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
end D6Short545Small

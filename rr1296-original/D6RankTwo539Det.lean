import D6RankTwo539
import D6RankTwoSparseCore
namespace D6RankTwo539Det
open D6RankTwoSparseCore D6RankTwoCore D6RankTwo539 D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def sub6I (x y:Six Int):Six Int:=⟨sub3 x.lo y.lo,sub3 x.hi y.hi⟩
def scalarI (x:Int):Six Int:=⟨⟨x,0,0⟩,zero3⟩
def dotI (js:List Nat)(f g:Nat→Six Int):Six Int:=
 match js with
 | []=>zero6
 | j::ks=>add6 (mul6 (f j) (g j)) (dotI ks f g)
def oldCI (r c:Nat):Six Int:=D6Direct536IntegralPivotData.C r (perm c)
def oldAI (r c:Nat):Six Int:=D6Direct536IntegralPivotData.A (perm r) c
def newAI (r c:Nat):Six Int:=D6Direct539Data.rowAt r c
def vI (c:Nat):Six Int:=sub6I (newAI 13 c) (oldAI 13 c)
def wI (c:Nat):Six Int:=sub6I (newAI 14 c) (oldAI 14 c)
def Vfull : List (Nat×Six Int):=[(0,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(18,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(19,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def Wfull : List (Nat×Six Int):=[(19,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(21,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(22,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(24,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(25,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(27,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(30,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(31,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(33,⟨⟨(-2),0,0⟩,⟨0,0,0⟩⟩),(34,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩)]
def Vlead : List (Nat×Six Int):=Vfull.filter (fun z=>decide (z.1<27))
def Wlead : List (Nat×Six Int):=Wfull.filter (fun z=>decide (z.1<27))
theorem vfull_exact:sparseRows (List.range 51) vI=Vfull:=by decide +kernel
theorem wfull_exact:sparseRows (List.range 51) wI=Wfull:=by decide +kernel
theorem range_exact:List.range 27=(List.range 51).filter (fun j=>decide (j<27)):=by decide +kernel
theorem vlead_exact:sparseRows (List.range 27) vI=Vlead:=by rw [sparse_range_prefix 27 51 range_exact,vfull_exact];rfl
theorem wlead_exact:sparseRows (List.range 27) wI=Wlead:=by rw [sparse_range_prefix 27 51 range_exact,wfull_exact];rfl
theorem exact_lengths:Vfull.length=30 ∧ Wfull.length=11 ∧ Vlead.length=24 ∧ Wlead.length=5:=by decide +kernel
theorem dotI_dense (js:List Nat)(f g:Nat→Six Int):dotI js f g=denseDot js f g:=by
 induction js with
 | nil=>rfl
 | cons j ks ih=>simp only [dotI,denseDot,ih]
theorem dot_vfull (g:Nat→Six Int):dotI (List.range 51) vI g=sparseDot Vfull g:=by rw [dotI_dense,dense_sparse,vfull_exact]
theorem dot_wfull (g:Nat→Six Int):dotI (List.range 51) wI g=sparseDot Wfull g:=by rw [dotI_dense,dense_sparse,wfull_exact]
theorem dot_vlead (g:Nat→Six Int):dotI (List.range 27) vI g=sparseDot Vlead g:=by rw [dotI_dense,dense_sparse,vlead_exact]
theorem dot_wlead (g:Nat→Six Int):dotI (List.range 27) wI g=sparseDot Wlead g:=by rw [dotI_dense,dense_sparse,wlead_exact]
def b11I : Six Int:=add6 (scalarI D6Direct536IntegralPivotData.D) (dotI (List.range 27) vI (fun j=>oldCI j 13))
def b12I : Six Int:=dotI (List.range 27) vI (fun j=>oldCI j 14)
def b21I : Six Int:=dotI (List.range 27) wI (fun j=>oldCI j 13)
def b22I : Six Int:=add6 (scalarI D6Direct536IntegralPivotData.D) (dotI (List.range 27) wI (fun j=>oldCI j 14))
def B11 : Six Int:=⟨⟨1309572431464731719680,(-27079324527012448026112),20635980323122071458304⟩,⟨0,0,0⟩⟩
def B12 : Six Int:=⟨⟨5083537177929740892672,5625962087189287174656,(-7807958111411777567232)⟩,⟨0,0,0⟩⟩
def B21 : Six Int:=⟨⟨(-20691384949750853753344),(-10344225139244995934720),21225145012038685725696⟩,⟨0,0,0⟩⟩
def B22 : Six Int:=⟨⟨9713278692698456428032,(-384790587039671958528),(-5758832442538929155328)⟩,⟨0,0,0⟩⟩
theorem b11_exact:b11I=B11:=by unfold b11I;rw [dot_vlead];decide +kernel
theorem b12_exact:b12I=B12:=by unfold b12I;rw [dot_vlead];decide +kernel
theorem b21_exact:b21I=B21:=by unfold b21I;rw [dot_wlead];decide +kernel
theorem b22_exact:b22I=B22:=by unfold b22I;rw [dot_wlead];decide +kernel
def detInt : Six Int:=⟨⟨13556914470934306364778000228680049656070144,(-766956366109641736067511540885562038681600),(-7938773322917292367730688088597848543461376)⟩,⟨0,0,0⟩⟩
theorem det_exact:sub6I (mul6 B11 B22) (mul6 B12 B21)=detInt:=by decide +kernel
def normAdj : Six Int:=⟨⟨171612544494002379928446140573977680060356648023757163166261401278646142598010724417536,136445805603613527951914064219161311557323850958289574945519130235694887213097289777152,108213493010440776768364708051266156231301388534787657508548937142483256900985389318144⟩,⟨0,0,0⟩⟩
def normInt : Int:=(-5878109981890918817302742696132422048038386999267142034949748263750488143846954281189120305934111897492080984932509447796817920)
theorem norm_exact:mul6 detInt normAdj=scalarI normInt:=by decide +kernel
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem ev_zero (e:Emb Int K)(u i:K):D6RankTwo539.ev e u i zero6=0:=by unfold D6RankTwo539.ev;rw [map6_zero,eval6_zero]
theorem ev_add (e:Emb Int K)(u i:K)(x y:Six Int):D6RankTwo539.ev e u i (add6 x y)=D6RankTwo539.ev e u i x+D6RankTwo539.ev e u i y:=by unfold D6RankTwo539.ev;rw [map6_add,eval6_add]
theorem ev_sub (e:Emb Int K)(u i:K)(x y:Six Int):D6RankTwo539.ev e u i (sub6I x y)=D6RankTwo539.ev e u i x-D6RankTwo539.ev e u i y:=by
 unfold D6RankTwo539.ev sub6I map6 eval6
 dsimp only
 rw [map3_sub,map3_sub,eval3_sub,eval3_sub]
 grind
theorem ev_mul (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Six Int):D6RankTwo539.ev e u i (mul6 x y)=D6RankTwo539.ev e u i x*D6RankTwo539.ev e u i y:=by unfold D6RankTwo539.ev;rw [map6_mul,eval6_mul u i hu hi]
theorem ev_scalar (e:Emb Int K)(u i:K)(n:Int):D6RankTwo539.ev e u i (scalarI n)=e.f n:=by
 simp [D6RankTwo539.ev,scalarI,map6,map3,eval6,eval3,zero3,e.zero];grind
theorem ev_dot (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(js:List Nat)(f g:Nat→Six Int):
 D6RankTwo539.ev e u i (dotI js f g)=dot js (fun j=>D6RankTwo539.ev e u i (f j)) (fun j=>D6RankTwo539.ev e u i (g j)):=by
 induction js with
 | nil=>exact ev_zero e u i
 | cons j ks ih=>
   simp only [dotI,dot,List.map_cons,sumR,ev_add,ev_mul e u i hu hi]
   rw [ih]
   rfl
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6RankTwo539.ev e u i (vI j)=v e u i j:=by unfold vI v newAI oldAI newA oldA;rw [ev_sub]
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6RankTwo539.ev e u i (wI j)=w e u i j:=by unfold wI w newAI oldAI newA oldA;rw [ev_sub]
theorem b11_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b11 (List.range 27) (e.f D6Direct536IntegralPivotData.D) (oldC e u i) 13 (v e u i)=D6RankTwo539.ev e u i B11:=by
 rw [←b11_exact]
 unfold b11I b11 VC
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 congr 1
 apply dot_congr _ _ _ _ _
 · intro j hj;exact (ev_v e u i j).symm
 · intro j hj;rfl
theorem b12_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b12 (List.range 27) (oldC e u i) 14 (v e u i)=D6RankTwo539.ev e u i B12:=by
 rw [←b12_exact]
 unfold b12I b12 VC
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact (ev_v e u i j).symm
 · intro j hj;rfl
theorem b21_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b21 (List.range 27) (oldC e u i) 13 (w e u i)=D6RankTwo539.ev e u i B21:=by
 rw [←b21_exact]
 unfold b21I b21 VC
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact (ev_w e u i j).symm
 · intro j hj;rfl
theorem b22_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b22 (List.range 27) (e.f D6Direct536IntegralPivotData.D) (oldC e u i) 14 (w e u i)=D6RankTwo539.ev e u i B22:=by
 rw [←b22_exact]
 unfold b22I b22 VC
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 congr 1
 apply dot_congr _ _ _ _ _
 · intro j hj;exact (ev_w e u i j).symm
 · intro j hj;rfl
theorem det_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):det e u i=D6RankTwo539.ev e u i detInt:=by
 unfold det det2
 rw [b11_eval e u i hu hi,b12_eval e u i hu hi,b21_eval e u i hu hi,b22_eval e u i hu hi,←ev_mul e u i hu hi,←ev_mul e u i hu hi,←ev_sub,det_exact]
theorem norm_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):det e u i*D6RankTwo539.ev e u i normAdj=e.f normInt:=by
 rw [det_eval e u i hu hi,←ev_mul e u i hu hi,norm_exact,ev_scalar]
theorem det_nonzero (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):det e u i≠0:=by
 intro H
 have hN:=norm_eval e u i hu hi
 rw [H] at hN
 have E:e.f normInt=0:=by grind
 apply norm_nonzero
 apply e.inject normInt 0
 rw [E,e.zero]
#print axioms vfull_exact
#print axioms wfull_exact
#print axioms vlead_exact
#print axioms wlead_exact
#print axioms exact_lengths
#print axioms dot_vfull
#print axioms dot_wfull
#print axioms b11_exact
#print axioms b12_exact
#print axioms b21_exact
#print axioms b22_exact
#print axioms det_exact
#print axioms norm_exact
#print axioms ev_dot
#print axioms b11_eval
#print axioms b12_eval
#print axioms b21_eval
#print axioms b22_eval
#print axioms det_eval
#print axioms norm_eval
#print axioms det_nonzero
end D6RankTwo539Det

import D6RankTwo538
namespace D6RankTwo538Det
open D6RankTwoCore D6RankTwo538 D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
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
def newAI (r c:Nat):Six Int:=D6Direct538Data.rowAt r c
def vI (c:Nat):Six Int:=sub6I (newAI 12 c) (oldAI 12 c)
def wI (c:Nat):Six Int:=sub6I (newAI 13 c) (oldAI 13 c)
def b11I : Six Int:=add6 (scalarI D6Direct536IntegralPivotData.D) (dotI (List.range 27) vI (fun j=>oldCI j 12))
def b12I : Six Int:=dotI (List.range 27) vI (fun j=>oldCI j 13)
def b21I : Six Int:=dotI (List.range 27) wI (fun j=>oldCI j 12)
def b22I : Six Int:=add6 (scalarI D6Direct536IntegralPivotData.D) (dotI (List.range 27) wI (fun j=>oldCI j 13))
def B11 : Six Int:=⟨⟨7538925382890708263424,1540524774474653471232,3547624654498163865600⟩,⟨0,0,0⟩⟩
def B12 : Six Int:=⟨⟨5083537177929740892672,5625962087189287174656,(-7807958111411777567232)⟩,⟨0,0,0⟩⟩
def B21 : Six Int:=⟨⟨4110368073093750461952,711180565536352585728,5458284209636565022464⟩,⟨0,0,0⟩⟩
def B22 : Six Int:=⟨⟨9713278692698456428032,(-384790587039671958528),(-5758832442538929155328)⟩,⟨0,0,0⟩⟩
theorem b11_exact:b11I=B11:=by decide +kernel
theorem b12_exact:b12I=B12:=by decide +kernel
theorem b21_exact:b21I=B21:=by decide +kernel
theorem b22_exact:b22I=B22:=by decide +kernel
def detInt : Six Int:=⟨⟨(-18451422791754926599774595240442294980050944),29698308184499386470123205455980253598187520,(-9204004412009089727105708436762937365626880)⟩,⟨0,0,0⟩⟩
theorem det_exact:sub6I (mul6 B11 B22) (mul6 B12 B21)=detInt:=by decide +kernel
def normAdj : Six Int:=⟨⟨887141722158769194617206950311227441119311205270587122159330945973984538271558020366336,717403434944599434298669939258512510808693438768386979456172736768937622386226422087680,712162532238345824396576481018235229487372657475634962077634449549077935255212187975680⟩,⟨0,0,0⟩⟩
def normInt : Int:=12725048967137579074347012206406100596515013366638813881442672146867851896836946212082952405734784156690155120893205671105806729216
theorem norm_exact:mul6 detInt normAdj=scalarI normInt:=by decide +kernel
theorem norm_nonzero:normInt≠0:=by decide
variable {K:Type}[Lean.Grind.CommRing K]
theorem ev_zero (e:Emb Int K)(u i:K):D6RankTwo538.ev e u i zero6=0:=by unfold D6RankTwo538.ev;rw [map6_zero,eval6_zero]
theorem ev_add (e:Emb Int K)(u i:K)(x y:Six Int):D6RankTwo538.ev e u i (add6 x y)=D6RankTwo538.ev e u i x+D6RankTwo538.ev e u i y:=by unfold D6RankTwo538.ev;rw [map6_add,eval6_add]
theorem ev_sub (e:Emb Int K)(u i:K)(x y:Six Int):D6RankTwo538.ev e u i (sub6I x y)=D6RankTwo538.ev e u i x-D6RankTwo538.ev e u i y:=by
 unfold D6RankTwo538.ev sub6I map6 eval6
 dsimp only
 rw [map3_sub,map3_sub,eval3_sub,eval3_sub]
 grind
theorem ev_mul (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Six Int):D6RankTwo538.ev e u i (mul6 x y)=D6RankTwo538.ev e u i x*D6RankTwo538.ev e u i y:=by unfold D6RankTwo538.ev;rw [map6_mul,eval6_mul u i hu hi]
theorem ev_scalar (e:Emb Int K)(u i:K)(n:Int):D6RankTwo538.ev e u i (scalarI n)=e.f n:=by
 simp [D6RankTwo538.ev,scalarI,map6,map3,eval6,eval3,zero3,e.zero];grind
theorem ev_dot (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(js:List Nat)(f g:Nat→Six Int):
 D6RankTwo538.ev e u i (dotI js f g)=dot js (fun j=>D6RankTwo538.ev e u i (f j)) (fun j=>D6RankTwo538.ev e u i (g j)):=by
 induction js with
 | nil=>exact ev_zero e u i
 | cons j ks ih=>
   simp only [dotI,dot,List.map_cons,sumR,ev_add,ev_mul e u i hu hi]
   rw [ih]
   rfl
theorem ev_v (e:Emb Int K)(u i:K)(j:Nat):D6RankTwo538.ev e u i (vI j)=v e u i j:=by unfold vI v newAI oldAI newA oldA;rw [ev_sub]
theorem ev_w (e:Emb Int K)(u i:K)(j:Nat):D6RankTwo538.ev e u i (wI j)=w e u i j:=by unfold wI w newAI oldAI newA oldA;rw [ev_sub]
theorem b11_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b11 (List.range 27) (e.f D6Direct536IntegralPivotData.D) (oldC e u i) 12 (v e u i)=D6RankTwo538.ev e u i B11:=by
 rw [←b11_exact]
 unfold b11I b11 VC
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 congr 1
 apply dot_congr _ _ _ _ _
 · intro j hj;exact (ev_v e u i j).symm
 · intro j hj;rfl
theorem b12_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b12 (List.range 27) (oldC e u i) 13 (v e u i)=D6RankTwo538.ev e u i B12:=by
 rw [←b12_exact]
 unfold b12I b12 VC
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact (ev_v e u i j).symm
 · intro j hj;rfl
theorem b21_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b21 (List.range 27) (oldC e u i) 12 (w e u i)=D6RankTwo538.ev e u i B21:=by
 rw [←b21_exact]
 unfold b21I b21 VC
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact (ev_w e u i j).symm
 · intro j hj;rfl
theorem b22_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b22 (List.range 27) (e.f D6Direct536IntegralPivotData.D) (oldC e u i) 13 (w e u i)=D6RankTwo538.ev e u i B22:=by
 rw [←b22_exact]
 unfold b22I b22 VC
 rw [ev_add,ev_scalar,ev_dot e u i hu hi]
 congr 1
 apply dot_congr _ _ _ _ _
 · intro j hj;exact (ev_w e u i j).symm
 · intro j hj;rfl
theorem det_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):det e u i=D6RankTwo538.ev e u i detInt:=by
 unfold det det2
 rw [b11_eval e u i hu hi,b12_eval e u i hu hi,b21_eval e u i hu hi,b22_eval e u i hu hi,←ev_mul e u i hu hi,←ev_mul e u i hu hi,←ev_sub,det_exact]
theorem norm_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):det e u i*D6RankTwo538.ev e u i normAdj=e.f normInt:=by
 rw [det_eval e u i hu hi,←ev_mul e u i hu hi,norm_exact,ev_scalar]
theorem det_nonzero (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):det e u i≠0:=by
 intro H
 have hN:=norm_eval e u i hu hi
 rw [H] at hN
 have E:e.f normInt=0:=by grind
 apply norm_nonzero
 apply e.inject normInt 0
 rw [E,e.zero]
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
end D6RankTwo538Det

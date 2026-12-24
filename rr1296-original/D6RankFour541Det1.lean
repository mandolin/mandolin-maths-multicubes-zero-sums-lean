import D6RankFour541
import D6RankTwo538Det
namespace D6RankFour541Det1
open D6RankTwoCore D6RankFourCore D6RankFour541 D6Direct541Source D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
open D6RankTwo538Det (sub6I scalarI dotI ev_zero ev_add ev_sub ev_mul ev_scalar ev_dot)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def oldCI (r c:Nat):Six Int:=RR1296D3Pivot523IntegralData.C r (perm c)
def oldAI (r c:Nat):Six Int:=RR1296D3Pivot523IntegralData.A (perm r) c
def newAI (r c:Nat):Six Int:=D6Direct541Data.rowAt r c
def vI (c:Nat):Six Int:=sub6I (newAI 15 c) (oldAI 15 c)
def wI (c:Nat):Six Int:=sub6I (newAI 17 c) (oldAI 17 c)
def xI (c:Nat):Six Int:=sub6I (newAI 14 c) (oldAI 14 c)
def yI (c:Nat):Six Int:=sub6I (newAI 16 c) (oldAI 16 c)
def d0I : Six Int:=scalarI RR1296D3Pivot523IntegralData.D
def vcI (f:Nat→Six Int)(c:Nat):Six Int:=dotI (List.range 18) f (fun j=>oldCI j c)
def b11I : Six Int:=add6 d0I (vcI vI 15)
def b12I : Six Int:=vcI vI 17
def b21I : Six Int:=vcI wI 15
def b22I : Six Int:=add6 d0I (vcI wI 17)
def B11 : Six Int:=⟨⟨(-33031944860544),(-25458867184448),(-22104188083616)⟩,⟨0,0,0⟩⟩
def B12 : Six Int:=⟨⟨(-29506278978304),(-22632031355968),(-18376055883456)⟩,⟨0,0,0⟩⟩
def B21 : Six Int:=⟨⟨(-28850748894336),(-20471519875712),(-15829206002304)⟩,⟨0,0,0⟩⟩
def B22 : Six Int:=⟨⟨(-24462239762816),(-19623805409472),(-14811529753824)⟩,⟨0,0,0⟩⟩
theorem b11_exact:b11I=B11:=by decide +kernel
theorem b12_exact:b12I=B12:=by decide +kernel
theorem b21_exact:b21I=B21:=by decide +kernel
theorem b22_exact:b22I=B22:=by decide +kernel
def det1Int : Six Int:=⟨⟨109597458699011837357383680,87040872004004182073538560,69035416363279104882667520⟩,⟨0,0,0⟩⟩
theorem det1_exact:sub6I (mul6 B11 B22) (mul6 B12 B21)=det1Int:=by decide +kernel
def normAdj1 : Six Int:=⟨⟨(-6202725557019428840976292845128824494542028800000),(-7680949682215258663067234829550500553739468800000),10007205573871324187696200972531576415833292800000⟩,⟨0,0,0⟩⟩
def normInt1 : Int:=1753722135186829582281213432347876194962874530651315977588834304000000000
theorem norm1_exact:mul6 det1Int normAdj1=scalarI normInt1:=by decide +kernel
theorem norm1_nonzero:normInt1≠0:=by decide
def d1I : Six Int:=mul6 d0I det1Int
def C1I (r c:Nat):Six Int:=
 sub6I (sub6I (mul6 det1Int (oldCI r c))
   (mul6 (sub6I (mul6 (oldCI r 15) B22) (mul6 (oldCI r 17) B21)) (vcI vI c)))
   (mul6 (sub6I (mul6 (oldCI r 17) B11) (mul6 (oldCI r 15) B12)) (vcI wI c))
variable {K:Type}[Lean.Grind.CommRing K]

theorem E_v (e:Emb Int K)(u i:K)(j:Nat):D6RankTwo538.ev e u i (vI j)=v e u i j:=by unfold vI v newAI oldAI newA oldA;rw [ev_sub] <;> rfl
theorem E_w (e:Emb Int K)(u i:K)(j:Nat):D6RankTwo538.ev e u i (wI j)=w e u i j:=by unfold wI w newAI oldAI newA oldA;rw [ev_sub] <;> rfl
theorem E_x (e:Emb Int K)(u i:K)(j:Nat):D6RankTwo538.ev e u i (xI j)=x e u i j:=by unfold xI x newAI oldAI newA oldA;rw [ev_sub] <;> rfl
theorem E_y (e:Emb Int K)(u i:K)(j:Nat):D6RankTwo538.ev e u i (yI j)=y e u i j:=by unfold yI y newAI oldAI newA oldA;rw [ev_sub] <;> rfl
theorem vc_v_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(c:Nat):
 D6RankTwo538.ev e u i (vcI vI c)=VC (List.range 18) (v e u i) (oldC e u i) c:=by
 unfold vcI VC
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact E_v e u i j
 · intro j hj;rfl
theorem vc_w_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(c:Nat):
 D6RankTwo538.ev e u i (vcI wI c)=VC (List.range 18) (w e u i) (oldC e u i) c:=by
 unfold vcI VC
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact E_w e u i j
 · intro j hj;rfl
theorem b11_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b11 (List.range 18) (d0 e) (oldC e u i) 15 (v e u i)=D6RankTwo538.ev e u i B11:=by
 rw [←b11_exact];unfold b11I
 rw [ev_add,vc_v_eval e u i hu hi]
 unfold d0I b11 d0
 rw [ev_scalar]
theorem b12_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b12 (List.range 18) (oldC e u i) 17 (v e u i)=D6RankTwo538.ev e u i B12:=by
 rw [←b12_exact];exact (vc_v_eval e u i hu hi 17).symm
theorem b21_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b21 (List.range 18) (oldC e u i) 15 (w e u i)=D6RankTwo538.ev e u i B21:=by
 rw [←b21_exact];exact (vc_w_eval e u i hu hi 15).symm
theorem b22_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 b22 (List.range 18) (d0 e) (oldC e u i) 17 (w e u i)=D6RankTwo538.ev e u i B22:=by
 rw [←b22_exact];unfold b22I
 rw [ev_add,vc_w_eval e u i hu hi]
 unfold d0I b22 d0
 rw [ev_scalar]
theorem det1_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):det1 e u i=D6RankTwo538.ev e u i det1Int:=by
 unfold det1 detUpd det2
 rw [b11_eval e u i hu hi,b12_eval e u i hu hi,b21_eval e u i hu hi,b22_eval e u i hu hi,←ev_mul e u i hu hi,←ev_mul e u i hu hi,←ev_sub,det1_exact]
theorem norm1_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):det1 e u i*D6RankTwo538.ev e u i normAdj1=e.f normInt1:=by
 rw [det1_eval e u i hu hi,←ev_mul e u i hu hi,norm1_exact,ev_scalar]
theorem det1_nonzero (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):det1 e u i≠0:=by
 intro H
 have hN:=norm1_eval e u i hu hi
 rw [H] at hN
 have Q:e.f normInt1=0:=by grind
 apply norm1_nonzero
 apply e.inject normInt1 0
 rw [Q,e.zero]
theorem d1_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):D6RankTwo538.ev e u i d1I=d1 e u i:=by
 unfold d1I d0I
 rw [ev_mul e u i hu hi,ev_scalar,←det1_eval e u i hu hi]
 rfl
theorem C1_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat):D6RankTwo538.ev e u i (C1I r c)=C1 e u i r c:=by
 unfold C1I
 simp only [ev_sub,ev_mul e u i hu hi,vc_v_eval e u i hu hi,vc_w_eval e u i hu hi]
 rw [←det1_eval e u i hu hi,←b11_eval e u i hu hi,←b12_eval e u i hu hi,←b21_eval e u i hu hi,←b22_eval e u i hu hi]
 rfl
#print axioms b11_exact
#print axioms b12_exact
#print axioms b21_exact
#print axioms b22_exact
#print axioms det1_exact
#print axioms norm1_exact
#print axioms det1_eval
#print axioms det1_nonzero
#print axioms d1_eval
#print axioms C1_eval
end D6RankFour541Det1

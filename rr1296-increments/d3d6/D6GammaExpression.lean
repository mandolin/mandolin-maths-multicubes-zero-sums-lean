import D6GammaLanes
namespace AtlasD6GammaExpression
open AtlasD6GammaLanes AtlasD6GammaRawFirst
inductive Expr where
 | var (i:Fin 7)
 | zero
 | plus (a b:Expr)
 | neg (a:Expr)
 | times (a b:Expr)
 | scale (k:ℤ)(a:Expr)
 | power (n:Nat)(a:Expr)
instance : Add Expr := ⟨Expr.plus⟩
instance : Mul Expr := ⟨Expr.times⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun a b=>Expr.plus a (Expr.neg b)⟩
instance : OfNat Expr 0 := ⟨Expr.zero⟩
local notation "s[" k "]" => Expr.scale k
def sq (a:Expr):Expr:=.power 1 a
def cb (a:Expr):Expr:=.power 2 a
def p6 (a:Expr):Expr:=.power 5 a
variable {K:Type*}[CommRing K]
def eval (x:Fin 7→K):Expr→K
 | .var i=>x i
 | .zero=>0
 | .plus a b=>eval x a+eval x b
 | .neg a=> -eval x a
 | .times a b=>eval x a*eval x b
 | .scale k a=>(k:K)*eval x a
 | .power n a=>eval x a^(n+1)
def ppow (ca cb:Ctx K)(p:Pair K):Nat→Pair K
 | 0=>p
 | n+1=>pmul ca cb (ppow ca cb p n) p
lemma ppow_val (ca cb:Ctx K)(p:Pair K)(ha:ca.x^3=ca.V+ca.n*ca.w)(hb:cb.x^3=cb.V+cb.n*cb.w)(n:Nat):
 pval ca cb (ppow ca cb p n)=pval ca cb p^(n+1):=by
 induction n with
 | zero=>simp [ppow]
 | succ n ih=>
   rw [ppow,pmul_val _ _ _ _ ha hb,ih]
   exact (pow_succ _ (n+1)).symm
def evalP (ca cb:Ctx K)(x:Fin 7→Pair K):Expr→Pair K
 | .var i=>x i
 | .zero=>pzero
 | .plus a b=>padd (evalP ca cb x a) (evalP ca cb x b)
 | .neg a=>pneg (evalP ca cb x a)
 | .times a b=>pmul ca cb (evalP ca cb x a) (evalP ca cb x b)
 | .scale k a=>pscale (k:K) (evalP ca cb x a)
 | .power n a=>ppow ca cb (evalP ca cb x a) n
lemma eval_map (ca cb:Ctx K)(x:Fin 7→Pair K)(ha:ca.x^3=ca.V+ca.n*ca.w)(hb:cb.x^3=cb.V+cb.n*cb.w)(e:Expr):
 pval ca cb (evalP ca cb x e)=eval (fun i=>pval ca cb (x i)) e:=by
 induction e with
 | var i=>rfl
 | zero=>exact pzero_val ca cb
 | plus a b ia ib=>simp only [evalP,eval,padd_val,ia,ib]
 | neg a ia=>simp only [evalP,eval,pneg_val,ia]
 | times a b ia ib=>simp only [evalP,eval,pmul_val _ _ _ _ ha hb,ia,ib]
 | scale k a ia=>simp only [evalP,eval,pscale_val,ia]
 | power n a ia=>simp only [evalP,eval,ppow_val _ _ _ ha hb,ia]
@[simp] lemma ev_add (x:Fin 7→K)(a b:Expr):eval x (a+b)=eval x a+eval x b:=rfl
@[simp] lemma ev_sub (x:Fin 7→K)(a b:Expr):eval x (a-b)=eval x a-eval x b:=by change eval x a+ -eval x b=_;ring
@[simp] lemma ev_mul (x:Fin 7→K)(a b:Expr):eval x (a*b)=eval x a*eval x b:=rfl
@[simp] lemma ev_neg (x:Fin 7→K)(a:Expr):eval x (-a)= -eval x a:=rfl
@[simp] lemma ev_zero (x:Fin 7→K):eval x (0:Expr)=0:=rfl
@[simp] lemma ev_scale (x:Fin 7→K)(k:ℤ)(a:Expr):eval x (.scale k a)=(k:K)*eval x a:=rfl
@[simp] lemma ev_sq (x:Fin 7→K)(a:Expr):eval x (sq a)=eval x a^2:=rfl
@[simp] lemma ev_cb (x:Fin 7→K)(a:Expr):eval x (cb a)=eval x a^3:=rfl
@[simp] lemma ev_p6 (x:Fin 7→K)(a:Expr):eval x (p6 a)=eval x a^6:=rfl
def sum5 (x:Fin 5→Expr):Expr:=0+x 0+x 1+x 2+x 3+x 4
lemma eval_sum5 (x:Fin 7→K)(a:Fin 5→Expr):
 eval x (sum5 a)=∑i,eval x (a i):=by simp [sum5,Fin.sum_univ_succ];abel
def polarE (x y:Fin 5→Expr):Expr:=sum5 (fun i=>sq (x i)*y i)
def crossE (x y z:Fin 5→Expr):Expr:=sum5 (fun i=>x i*y i*z i)
lemma ev_polar (x:Fin 7→K)(a b:Fin 5→Expr):eval x (polarE a b)=polar (fun i=>eval x (a i)) (fun i=>eval x (b i)):=by simp only [polarE,eval_sum5,ev_sq,ev_mul,polar]
lemma ev_cross (x:Fin 7→K)(a b c:Fin 5→Expr):eval x (crossE a b c)=cross (fun i=>eval x (a i)) (fun i=>eval x (b i)) (fun i=>eval x (c i)):=by simp only [crossE,eval_sum5,ev_mul,cross]
def D:= -(cb (.var 1)+p6 (.var 0))
def M:=Expr.var 4*Expr.var 4+Expr.var 1*Expr.var 5*Expr.var 5
def A:=s[-12] (Expr.var 3)*(Expr.var 2*Expr.var 2+Expr.var 1*Expr.var 3*Expr.var 3)
def F:=s[16] M-s[3] D+s[12] (Expr.var 2)*(Expr.var 2*Expr.var 2+Expr.var 1*Expr.var 3*Expr.var 3)
def U0:Expr:=
 let R:=Expr.var 1
 let B:=Expr.var 2
 let G:=Expr.var 3
 R*cb A-s[3] A*F*F+s[3456] D*R*cb G*(cb B-s[3] R*B*G*G)+s[864] D*D*R*cb G-s[432] D*R*G*G*(A*B-F*G)
def U1:Expr:=
 let R:=Expr.var 1
 let B:=Expr.var 2
 let G:=Expr.var 3
 s[3] R*A*A*F-cb F+s[3456] D*R*R*cb G*(s[3] B*B*G-R*cb G)-s[432] D*R*G*G*(R*A*G+F*B)
def E:=s[18432] M*M*Expr.var 1*cb (.var 3)
def P:=Expr.var 0*(Expr.var 1*(Expr.var 1*E)+Expr.var 1*Expr.var 5*U0-Expr.var 4*U1)
def Q:=Expr.var 4*U0+Expr.var 5*U1
def K0:=Expr.var 1*A*A+F*F+s[288] (Expr.var 2)*D*Expr.var 1*Expr.var 3*Expr.var 3
def V : Fin 5→Expr:=![P,0,-P,0,0]
def W : Fin 5→Expr:=![0,cb (.var 0)*E-Q,s[2] (Expr.var 0)*(Expr.var 1*E),cb (.var 0)*E+Q,s[-2] (Expr.var 0)*M*(s[24] (Expr.var 3))*K0]
def A0 : Fin 5→Expr:=![Expr.var 0,Expr.var 6,-Expr.var 0,0,-Expr.var 6]
def rawExpr:Fin 5→Expr:=
 let d1:=polarE A0 W
 let h1:=s[2] (crossE V W A0)
 let h2:=polarE W A0
 fun i=>d1*(V i+Expr.var 1*W i)-(h1+Expr.var 1*h2)*A0 i
lemma eval_vec5 (x:Fin 7→K)(a b c d e:Expr):
 (fun i=>eval x (![a,b,c,d,e] i))=![eval x a,eval x b,eval x c,eval x d,eval x e]:=by
 funext i;fin_cases i <;> rfl
def dR (x:Fin 7→K):K:= -(x 1^3+x 0^6)
def mR (x:Fin 7→K):K:=x 4*x 4+x 1*x 5*x 5
def aR (x:Fin 7→K):K:=nA (x 2) (x 3) (x 1)
def fR (x:Fin 7→K):K:=nF (x 2) (x 3) (x 1) (mR x) (dR x)
def u0R (x:Fin 7→K):K:=nU0 (x 1) (x 2) (x 3) (dR x) (aR x) (fR x)
def u1R (x:Fin 7→K):K:=nU1 (x 1) (x 2) (x 3) (dR x) (aR x) (fR x)
def eR (x:Fin 7→K):K:=18432*mR x*mR x*x 1*x 3^3
def pR (x:Fin 7→K):K:=x 0*(x 1*(x 1*eR x)+x 1*x 5*u0R x-x 4*u1R x)
def qR (x:Fin 7→K):K:=x 4*u0R x+x 5*u1R x
def kR (x:Fin 7→K):K:=nK (x 1) (x 2) (x 3) (dR x) (aR x) (fR x)
lemma evD (x:Fin 7→K):eval x D=dR x:=rfl
lemma evM (x:Fin 7→K):eval x M=mR x:=rfl
lemma evA (x:Fin 7→K):eval x A=aR x:=by simp [A,aR,nA,eval,pow_two,mul_assoc]
lemma evF (x:Fin 7→K):eval x F=fR x:=by simp only [F,ev_add,ev_sub,ev_mul,ev_sq,ev_scale,evM,evD,eval,fR,nF,Int.cast_ofNat,pow_two,mul_assoc] <;> ring
lemma evU0 (x:Fin 7→K):eval x U0=u0R x:=by
 simp only [U0,ev_add,ev_sub,ev_mul,ev_cb,ev_scale,evA,evF,evD,eval,u0R,nU0,Int.cast_ofNat] <;> ring
lemma evU1 (x:Fin 7→K):eval x U1=u1R x:=by
 simp only [U1,ev_add,ev_sub,ev_mul,ev_cb,ev_scale,evA,evF,evD,eval,u1R,nU1,Int.cast_ofNat] <;> ring
lemma evE (x:Fin 7→K):eval x E=eR x:=by simp only [E,ev_mul,ev_cb,ev_scale,evM,eR,eval,Int.cast_ofNat]
lemma evP (x:Fin 7→K):eval x P=pR x:=by simp only [P,ev_mul,ev_add,ev_sub,evE,evU0,evU1,eval,pR] <;> ring
lemma evQ (x:Fin 7→K):eval x Q=qR x:=by simp only [Q,ev_mul,ev_add,evU0,evU1,eval,qR]
lemma evK (x:Fin 7→K):eval x K0=kR x:=by simp only [K0,ev_mul,ev_add,ev_scale,evA,evF,evD,kR,nK,Int.cast_ofNat,eval]
lemma evV (x:Fin 7→K):(fun i=>eval x (V i))=![pR x,0,-pR x,0,0]:=by unfold V;rw [eval_vec5];simp [evP]
lemma evW (x:Fin 7→K):(fun i=>eval x (W i))=![0,x 0^3*eR x-qR x,2*x 0*(x 1*eR x),x 0^3*eR x+qR x,-2*x 0*mR x*(24*x 3)*kR x]:=by
 unfold W
 rw [eval_vec5]
 simp only [ev_zero,ev_add,ev_sub,ev_mul,ev_cb,ev_scale,evE,evQ,evM,evK,eval,Int.cast_ofNat,Int.cast_neg,sub_eq_add_neg]
lemma evA0 (x:Fin 7→K):(fun i=>eval x (A0 i))=![x 0,x 6,-x 0,0,-x 6]:=by unfold A0;rw [eval_vec5];rfl
theorem rawExpr_eval (x:Fin 7→K):
 (fun i=>eval x (rawExpr i))=rawFirst (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6):=by
 let v:Fin 5→K:=![pR x,0,-pR x,0,0]
 let w:Fin 5→K:=![0,x 0^3*eR x-qR x,2*x 0*(x 1*eR x),x 0^3*eR x+qR x,-2*x 0*mR x*(24*x 3)*kR x]
 let a:Fin 5→K:=![x 0,x 6,-x 0,0,-x 6]
 have hv:(fun i=>eval x (V i))=v:=evV x
 have hw:(fun i=>eval x (W i))=w:=evW x
 have ha:(fun i=>eval x (A0 i))=a:=evA0 x
 have hv' (i:Fin 5):eval x (V i)=v i:=congrFun hv i
 have hw' (i:Fin 5):eval x (W i)=w i:=congrFun hw i
 have ha' (i:Fin 5):eval x (A0 i)=a i:=congrFun ha i
 unfold rawExpr
 simp only [ev_mul,ev_add,ev_sub,ev_scale,ev_polar,ev_cross,hv,hw,ha,hv',hw',ha',eval,Int.cast_ofNat]
 simp only [rawFirst, sub_eq_add_neg, v, w, a, pR, qR, eR, mR, dR, aR, fR, u0R, u1R, kR]
 <;> rfl
theorem rawExpr_pair_cube (ca cb:Ctx K)(x:Fin 7→Pair K)(ha:ca.x^3=ca.V+ca.n*ca.w)(hb:cb.x^3=cb.V+cb.n*cb.w):
 sumCube (fun i=>pval ca cb (evalP ca cb x (rawExpr i)))=0:=by
 simp_rw [eval_map ca cb x ha hb]
 rw [rawExpr_eval]
 exact rawFirst_cube _ _ _ _ _ _ _
#print axioms rawExpr_eval
#print axioms rawExpr_pair_cube
end AtlasD6GammaExpression

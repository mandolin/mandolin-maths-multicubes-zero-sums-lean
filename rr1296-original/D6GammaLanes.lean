import D6GammaFinal
namespace AtlasD6GammaLanes
variable {K:Type*}[CommRing K]
structure Ctx (K:Type*) where
 x:K
 w0:K
 V:K
 n:K
 w:K
structure J (K:Type*) where
 a0:K
 a1:K
 a2:K
 e:K
def jrem (c:Ctx K)(j:J K):K:=j.a0+c.x*(j.a1+c.x*j.a2)
def jval (c:Ctx K)(j:J K):K:=jrem c j+c.n*j.e
def jadd (a b:J K):J K:=⟨a.a0+b.a0,a.a1+b.a1,a.a2+b.a2,a.e+b.e⟩
def jneg (a:J K):J K:=⟨-a.a0,-a.a1,-a.a2,-a.e⟩
def jscale (s:K)(a:J K):J K:=⟨s*a.a0,s*a.a1,s*a.a2,s*a.e⟩
def jzero:J K:=⟨0,0,0,0⟩
def jmul (c:Ctx K)(a b:J K):J K:=
 let m0:=a.a0*b.a0
 let m1:=a.a0*b.a1+a.a1*b.a0
 let m2:=a.a0*b.a2+a.a1*b.a1+a.a2*b.a0
 let m3:=a.a1*b.a2+a.a2*b.a1
 let m4:=a.a2*b.a2
 let q:=c.w*(m3+c.x*m4)+b.e*jval c a+a.e*jrem c b
 ⟨m0+c.V*m3,m1+c.V*m4,m2,q⟩
lemma jadd_val (c:Ctx K)(a b:J K):jval c (jadd a b)=jval c a+jval c b:=by unfold jval jrem jadd;ring
lemma jneg_val (c:Ctx K)(a:J K):jval c (jneg a)= -jval c a:=by unfold jval jrem jneg;ring
lemma jscale_val (c:Ctx K)(s:K)(a:J K):jval c (jscale s a)=s*jval c a:=by unfold jval jrem jscale;ring
lemma jzero_val (c:Ctx K):jval c (jzero:J K)=0:=by simp [jval,jrem,jzero]
lemma jmul_val (c:Ctx K)(a b:J K)(h:c.x^3=c.V+c.n*c.w):
 jval c (jmul c a b)=jval c a*jval c b:=by
 unfold jval jrem jmul
 dsimp only
 unfold jval jrem
 linear_combination -(a.a1*b.a2+a.a2*b.a1+c.x*a.a2*b.a2)*h
structure Pair (K:Type*) where
 a:J K
 b:J K
 e:K
def pval (ca cb:Ctx K)(p:Pair K):K:=cb.n*jval ca p.a+ca.n*jval cb p.b+ca.n*cb.n*p.e
def padd (p q:Pair K):Pair K:=⟨jadd p.a q.a,jadd p.b q.b,p.e+q.e⟩
def pneg (p:Pair K):Pair K:=⟨jneg p.a,jneg p.b,-p.e⟩
def pscale (s:K)(p:Pair K):Pair K:=⟨jscale s p.a,jscale s p.b,s*p.e⟩
def pzero:Pair K:=⟨jzero,jzero,0⟩
def pmul (ca cb:Ctx K)(p q:Pair K):Pair K:=
 let a:=jval ca p.a
 let b:=jval cb p.b
 let e:=a*jval cb q.b+b*jval ca q.a+p.e*pval ca cb q+(cb.n*a+ca.n*b)*q.e
 ⟨jscale cb.n (jmul ca p.a q.a),jscale ca.n (jmul cb p.b q.b),e⟩
lemma padd_val (ca cb:Ctx K)(a b:Pair K):pval ca cb (padd a b)=pval ca cb a+pval ca cb b:=by
 unfold pval padd; rw [jadd_val,jadd_val];ring
lemma pneg_val (ca cb:Ctx K)(a:Pair K):pval ca cb (pneg a)= -pval ca cb a:=by
 unfold pval pneg; rw [jneg_val,jneg_val];ring
lemma pscale_val (ca cb:Ctx K)(s:K)(a:Pair K):pval ca cb (pscale s a)=s*pval ca cb a:=by
 unfold pval pscale; rw [jscale_val,jscale_val];ring
lemma pzero_val (ca cb:Ctx K):pval ca cb (pzero:Pair K)=0:=by simp [pval,pzero,jzero_val]
lemma pmul_val (ca cb:Ctx K)(p q:Pair K)(ha:ca.x^3=ca.V+ca.n*ca.w)(hb:cb.x^3=cb.V+cb.n*cb.w):
 pval ca cb (pmul ca cb p q)=pval ca cb p*pval ca cb q:=by
 unfold pmul
 change cb.n*jval ca (jscale cb.n (jmul ca p.a q.a))+ca.n*jval cb (jscale ca.n (jmul cb p.b q.b))+ca.n*cb.n*(jval ca p.a*jval cb q.b+jval cb p.b*jval ca q.a+p.e*pval ca cb q+(cb.n*jval ca p.a+ca.n*jval cb p.b)*q.e)=_
 rw [jscale_val,jscale_val,jmul_val ca _ _ ha,jmul_val cb _ _ hb]
 unfold pval
 ring
def quotient (p:Pair K):K:=p.e+p.a.e+p.b.e
def PureZero (j:J K):Prop:=j.a0=0 ∧ j.a1=0 ∧ j.a2=0
theorem quotient_exact (ca cb:Ctx K)(p:Pair K)(ha:PureZero p.a)(hb:PureZero p.b):
 pval ca cb p=ca.n*cb.n*quotient p:=by
 obtain ⟨ha0,ha1,ha2⟩:=ha
 obtain ⟨hb0,hb1,hb2⟩:=hb
 simp only [pval,jval,jrem,ha0,ha1,ha2,hb0,hb1,hb2,quotient]
 ring
theorem quotient_cube {K:Type*}[CommRing K][NoZeroDivisors K](ca cb:Ctx K)(p:Fin 5→Pair K)
 (ha:∀i,PureZero (p i).a)(hb:∀i,PureZero (p i).b)
 (h:AtlasD6GammaRawFirst.sumCube (fun i=>pval ca cb (p i))=0)(hn:ca.n*cb.n≠0):
 AtlasD6GammaRawFirst.sumCube (fun i=>quotient (p i))=0:=by
 simp only [AtlasD6GammaRawFirst.sumCube,quotient_exact ca cb _ (ha _) (hb _),mul_pow,←Finset.mul_sum] at h
 exact (mul_eq_zero.mp h).resolve_left (by simpa only [mul_pow] using pow_ne_zero 3 hn)
#print axioms jmul_val
#print axioms pmul_val
#print axioms quotient_exact
#print axioms quotient_cube
end AtlasD6GammaLanes

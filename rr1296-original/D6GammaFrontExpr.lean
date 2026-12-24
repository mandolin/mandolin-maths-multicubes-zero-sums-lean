import D6GammaFrontSpecialize
namespace AtlasD6GammaFrontExpr
open AtlasD6GammaLanes AtlasD6GammaPure AtlasD6GammaFrontCubic
inductive E where
 | var (i:Fin 8)
 | lit (n:Nat)
 | add (a b:E)
 | mul (a b:E)
 | neg (a:E)
 | sub (a b:E)
 | pow (a:E)(n:Nat)
instance:Add E:=⟨E.add⟩
instance:Mul E:=⟨E.mul⟩
instance:Neg E:=⟨E.neg⟩
instance:Sub E:=⟨E.sub⟩
instance {n:Nat}:OfNat E n:=⟨E.lit n⟩
instance:Pow E Nat:=⟨E.pow⟩
variable {K A:Type*}[CommRing K][CommRing A]
def ev (u:Fin 8→K):E→K
 | .var i=>u i
 | .lit n=>(n:K)
 | .add a b=>ev u a+ev u b
 | .mul a b=>ev u a*ev u b
 | .neg a=> -ev u a
 | .sub a b=>ev u a-ev u b
 | .pow a n=>ev u a^n
@[simp] lemma ev_add (u:Fin 8→K)(a b:E):ev u (a+b)=ev u a+ev u b:=rfl
@[simp] lemma ev_mul (u:Fin 8→K)(a b:E):ev u (a*b)=ev u a*ev u b:=rfl
@[simp] lemma ev_neg (u:Fin 8→K)(a:E):ev u (-a)= -ev u a:=rfl
@[simp] lemma ev_sub (u:Fin 8→K)(a b:E):ev u (a-b)=ev u a-ev u b:=rfl
@[simp] lemma ev_pow (u:Fin 8→K)(a:E)(n:Nat):ev u (a^n)=ev u a^n:=rfl
@[simp] lemma ev_lit (u:Fin 8→K)(n:Nat):ev u (E.lit n)=(n:K):=rfl
lemma ev_num (u:Fin 8→K)(n:Nat):ev u (OfNat.ofNat n:E)=(n:K):=rfl
attribute [simp] ev_num
def jc (s:K):J K:=⟨s,0,0,0⟩
def jx:J K:=⟨0,1,0,0⟩
def jp (ctx:Ctx K)(a:J K):Nat→J K
 | 0=>jc 1
 | n+1=>jmul ctx (jp ctx a n) a
def je (ctx:Ctx K)(u:Fin 8→J K):E→J K
 | .var i=>u i
 | .lit n=>jc (n:K)
 | .add a b=>jadd (je ctx u a) (je ctx u b)
 | .mul a b=>jmul ctx (je ctx u a) (je ctx u b)
 | .neg a=>jneg (je ctx u a)
 | .sub a b=>jadd (je ctx u a) (jneg (je ctx u b))
 | .pow a n=>jp ctx (je ctx u a) n
lemma pure_jc (φ:K→+*A)(y:A)(s:K):pureRead φ y (jc s)=φ s:=by simp [jc,pureRead]
lemma pure_jp (φ:K→+*A)(y:A)(ctx:Ctx K)(a:J K)(hy:y^3=φ ctx.V)(n:Nat):
 pureRead φ y (jp ctx a n)=pureRead φ y a^n:=by
 induction n with
 | zero=>simp [jp,pure_jc]
 | succ n ih=>rw [jp,pureMul _ _ _ _ _ hy,ih,pow_succ]
lemma pure_je (φ:K→+*A)(y:A)(ctx:Ctx K)(u:Fin 8→J K)(hy:y^3=φ ctx.V)(e:E):
 pureRead φ y (je ctx u e)=ev (fun i=>pureRead φ y (u i)) e:=by
 induction e with
 | var i=>rfl
 | lit n=>simp [je,ev,pure_jc]
 | add a b ia ib=>simp only [je,ev,pureAdd,ia,ib]
 | mul a b ia ib=>simp only [je,ev,pureMul _ _ _ _ _ hy,ia,ib]
 | neg a ia=>simp only [je,ev,pureNeg,ia]
 | sub a b ia ib=>simp only [je,ev,pureAdd,pureNeg,ia,ib,sub_eq_add_neg]
 | pow a n ia=>simp only [je,ev,pure_jp _ _ _ _ hy,ia]
#print axioms pure_je
end AtlasD6GammaFrontExpr
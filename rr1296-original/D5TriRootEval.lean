import D5CayleyFiniteGrid
namespace D5TriRootEval
open D5CayleyDegree
variable {K:Type*}[Field K]
def atRoot (v:Tri K)(x:K):K:=v.r+v.a*x+v.e*x^2

theorem eval_add (v w:Tri K)(x:K):atRoot (add v w) x=atRoot v x+atRoot w x:=by unfold atRoot add;ring
theorem eval_sub (v w:Tri K)(x:K):atRoot (sub v w) x=atRoot v x-atRoot w x:=by unfold atRoot sub;ring
theorem eval_scale (k:K)(v:Tri K)(x:K):atRoot (scale k v) x=k*atRoot v x:=by unfold atRoot scale;ring
theorem eval_one (x:K):atRoot (one:Tri K) x=1:=by simp [atRoot,one]
theorem eval_mul (d x:K)(v w:Tri K)(hx:x^3=d):atRoot (mul d v w) x=atRoot v x*atRoot w x:=by
  unfold atRoot mul
  linear_combination -(v.a*w.e+v.e*w.a+x*v.e*w.e)*hx

/-- The actual degree-two adjugate triple, checked before evaluation. -/
theorem adj_identity (d:K)(v:Tri K):mul d v (adj d v)=scale (D5CayleyDegree.norm d v) one:=by
  cases v
  simp [mul,adj,scale,one,D5CayleyDegree.norm,D5NormDivisibility.N]
  constructor
  · ring
  constructor <;> ring

theorem eval_adj (d x:K)(v:Tri K)(hx:x^3=d):
    atRoot v x*atRoot (adj d v) x=D5CayleyDegree.norm d v:=by
  rw [←eval_mul d x v (adj d v) hx,adj_identity,eval_scale,eval_one,mul_one]

/-- Three distinct evaluations fully identify the actual ordered triple. -/
theorem three_eval_inj (x y z:K)(hxy:x≠y)(hxz:x≠z)(hyz:y≠z)(v w:Tri K)
    (Hx:atRoot v x=atRoot w x)(Hy:atRoot v y=atRoot w y)(Hz:atRoot v z=atRoot w z):v=w:=by
  unfold atRoot at Hx Hy Hz
  have Hxy:(x-y)*((v.a-w.a)+(v.e-w.e)*(x+y))=0:=by linear_combination Hx-Hy
  have Hxz:(x-z)*((v.a-w.a)+(v.e-w.e)*(x+z))=0:=by linear_combination Hx-Hz
  have A:= (mul_eq_zero.mp Hxy).resolve_left (sub_ne_zero.mpr hxy)
  have B:= (mul_eq_zero.mp Hxz).resolve_left (sub_ne_zero.mpr hxz)
  have H:(v.e-w.e)*(y-z)=0:=by linear_combination A-B
  have he:v.e=w.e:=sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hyz))
  have ha:v.a=w.a:=by rw [he,sub_self,zero_mul,add_zero] at A;exact sub_eq_zero.mp A
  have hr:v.r=w.r:=by rw [ha,he] at Hx;linear_combination Hx
  cases v
  cases w
  simp only [Tri.mk.injEq] at *
  exact ⟨hr,ha,he⟩

/-- The ordinary Lagrange basis, actual three coefficients. -/
def lag (x y z:K):Tri K:=
  let D:=(x-y)*(x-z)
  ⟨y*z/D,-(y+z)/D,1/D⟩

theorem lag_evals (x y z:K)(hxy:x≠y)(hxz:x≠z):
    atRoot (lag x y z) x=1 ∧ atRoot (lag x y z) y=0 ∧ atRoot (lag x y z) z=0:=by
  have hD:(x-y)*(x-z)≠0:=mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)
  constructor
  · simp only [atRoot,lag]
    field_simp
    ring
  · constructor <;> simp only [atRoot,lag] <;> field_simp <;> ring

theorem interpolate (x y z u v w:K)(hxy:x≠y)(hxz:x≠z)(hyz:y≠z):
    ∃ L:Tri K,atRoot L x=u ∧ atRoot L y=v ∧ atRoot L z=w:=by
  obtain ⟨AX,AY,AZ⟩:=lag_evals x y z hxy hxz
  obtain ⟨BY,BX,BZ⟩:=lag_evals y x z hxy.symm hyz
  obtain ⟨CZ,CX,CY⟩:=lag_evals z x y hxz.symm hyz.symm
  refine ⟨add (add (scale u (lag x y z)) (scale v (lag y x z))) (scale w (lag z x y)),?_,?_,?_⟩
  · simp only [eval_add,eval_scale,AX,BX,CX,mul_one,mul_zero,add_zero]
  · simp only [eval_add,eval_scale,AY,BY,CY,mul_one,mul_zero,zero_add,add_zero]
  · simp only [eval_add,eval_scale,AZ,BZ,CZ,mul_one,mul_zero,zero_add]

#print axioms eval_mul
#print axioms adj_identity
#print axioms eval_adj
#print axioms three_eval_inj
#print axioms lag_evals
#print axioms interpolate
end D5TriRootEval

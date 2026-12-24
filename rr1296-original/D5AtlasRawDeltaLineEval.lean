import D5AtlasRawDegreeEval
import D5AtlasRawDeltaDet
import Mathlib.Algebra.Polynomial.Eval.Defs
namespace D5AtlasRawDeltaLineEval
open D5AtlasRawDegree D5AtlasRawDegreeEval D5AtlasRawDeltaDet
open D5PhasePolynomial D5SixNormBridge QuadraticAlgebra
variable {K:Type*}[Field K]
noncomputable def deltaP (d A:K)(w:Tri A)(eta:Q A):P K:=
    (wP d A w eta 2).re*(wP d A w eta 1).im-
      (wP d A w eta 1).re*(wP d A w eta 2).im
theorem delta_degree (d A:K)(w:Tri A)(eta:Q A):(deltaP d A w eta).totalDegree≤6:=by
  have H:=w_bound d A w eta
  exact ds (dm (H 2).1 (H 1).2) (dm (H 1).1 (H 2).2)
theorem actual_delta (d A:K)(w:Tri A)(eta:Q A)(x:Fin 6→K):
    MvPolynomial.eval x (deltaP d A w eta)=cross A (wPoly d A w eta x):=by
  have h1:=congrFun (ev_wp d A w eta x) 1
  have h2:=congrFun (ev_wp d A w eta x) 2
  unfold deltaP cross
  simp only [map_sub,map_mul]
  change (ev A x (wP d A w eta 2)).re*(ev A x (wP d A w eta 1)).im-
    (ev A x (wP d A w eta 1)).re*(ev A x (wP d A w eta 2)).im=_
  rw [h1,h2]
noncomputable def line (F:P K)(x y:Fin 6→K):Polynomial K:=
    MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (x i)+Polynomial.X*Polynomial.C (y i)) F
theorem eval_line (F:P K)(x y:Fin 6→K)(t:K):
    (line F x y).eval t=MvPolynomial.eval (fun i=>x i+t*y i) F:=by
  let h1: P K→+*K := (Polynomial.evalRingHom t).comp
    (MvPolynomial.eval₂Hom Polynomial.C (fun i=>Polynomial.C (x i)+Polynomial.X*Polynomial.C (y i)))
  let h2:P K→+*K:=MvPolynomial.eval (fun i=>x i+t*y i)
  have H:h1=h2:=by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [h1,h2]
    · intro i;simp [h1,h2] <;> ring
  exact congrFun (congrArg DFunLike.coe H) F
theorem physical_line (d A:K)(w:Tri A)(eta:Q A)(x y:Fin 6→K)(t:K):
    (line (mP d A eta) x y).eval t=QuadraticAlgebra.norm (lambdaPoly d A eta (fun i=>x i+t*y i))∧
    (line (deltaP d A w eta) x y).eval t=cross A (wPoly d A w eta (fun i=>x i+t*y i)):=by
  rw [eval_line,eval_line,actual_m,actual_delta]
  exact ⟨rfl,rfl⟩
#print axioms delta_degree
#print axioms actual_delta
#print axioms eval_line
#print axioms physical_line
end D5AtlasRawDeltaLineEval




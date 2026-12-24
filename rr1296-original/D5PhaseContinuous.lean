import D5PhasePolynomial
import D5ActualAdicPrecision
namespace D5PhaseContinuous
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5NormDivisibility
variable {p:ℕ}[Fact p.Prime]

local notation "Dom" => (Fin 6→ℤ_[p])
local notation "K" => ℚ_[p]

def QC (A:K)(f:Dom→Q A):Prop:=
  Continuous (fun x=>(f x).re) ∧ Continuous (fun x=>(f x).im)

theorem qc_const (A:K)(a:Q A):QC A (fun _=>a):=⟨continuous_const,continuous_const⟩
theorem qc_add (A:K)(f g:Dom→Q A)(hf:QC A f)(hg:QC A g):QC A (fun x=>f x+g x):=by
  exact ⟨hf.1.add hg.1,hf.2.add hg.2⟩
theorem qc_sub (A:K)(f g:Dom→Q A)(hf:QC A f)(hg:QC A g):QC A (fun x=>f x-g x):=by
  exact ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩
theorem qc_mul (A:K)(f g:Dom→Q A)(hf:QC A f)(hg:QC A g):QC A (fun x=>f x*g x):=by
  refine ⟨?_,?_⟩
  · change Continuous (fun x=>(f x).re*(g x).re+(-A)*(f x).im*(g x).im)
    exact (hf.1.mul hg.1).add ((continuous_const.mul hf.2).mul hg.2)
  · simp only [im_mul,zero_mul,add_zero]
    exact (hf.1.mul hg.2).add (hf.2.mul hg.1)
theorem qc_star (A:K)(f:Dom→Q A)(hf:QC A f):QC A (fun x=>star (f x)):=by
  constructor
  · simpa only [re_star,zero_mul,add_zero] using hf.1
  · change Continuous ((fun a:K=>-a) ∘ fun x=>(f x).im)
    exact continuous_neg.comp hf.2
theorem qc_pow (A:K)(f:Dom→Q A)(hf:QC A f)(n:ℕ):QC A (fun x=>(f x)^n):=by
  induction n with
  | zero=>simp only [pow_zero];exact qc_const A 1
  | succ n ih=>simpa only [pow_succ] using qc_mul A _ _ ih hf

def TC (A:K)(f:Dom→Tri A):Prop:=∀ i:Fin 3,QC A (fun x=>f x i)

theorem tc_const (A:K)(w:Tri A):TC A (fun _=>w):=fun i=>qc_const A (w i)

theorem tc_input (A:K):TC A (fun x:Dom=>inputTri A (fun i=>(x i:K))) := by
  intro i
  fin_cases i <;> constructor <;>
    exact continuous_subtype_val.comp (continuous_apply _)

theorem tc_mul (d A:K)(f g:Dom→Tri A)(hf:TC A f)(hg:TC A g):
    TC A (fun x=>triMul d A (f x) (g x)):=by
  intro i
  fin_cases i
  · exact qc_add A _ _ (qc_mul A _ _ (hf 0) (hg 0))
      (qc_mul A _ _ (qc_const A (QuadraticAlgebra.C d))
        (qc_add A _ _ (qc_mul A _ _ (hf 1) (hg 2)) (qc_mul A _ _ (hf 2) (hg 1))))
  · exact qc_add A _ _ (qc_add A _ _ (qc_mul A _ _ (hf 0) (hg 1)) (qc_mul A _ _ (hf 1) (hg 0)))
      (qc_mul A _ _ (qc_mul A _ _ (qc_const A (QuadraticAlgebra.C d)) (hf 2)) (hg 2))
  · exact qc_add A _ _ (qc_add A _ _ (qc_mul A _ _ (hf 0) (hg 2)) (qc_mul A _ _ (hf 1) (hg 1)))
      (qc_mul A _ _ (hf 2) (hg 0))

theorem tc_adj (d A:K)(f:Dom→Tri A)(hf:TC A f):TC A (fun x=>triAdj d A (f x)):=by
  intro i
  fin_cases i
  · exact qc_sub A _ _ (qc_pow A _ (hf 0) 2)
      (qc_mul A _ _ (qc_mul A _ _ (qc_const A (QuadraticAlgebra.C d)) (hf 1)) (hf 2))
  · exact qc_sub A _ _ (qc_mul A _ _ (qc_const A (QuadraticAlgebra.C d)) (qc_pow A _ (hf 2) 2))
      (qc_mul A _ _ (hf 0) (hf 1))
  · exact qc_sub A _ _ (qc_pow A _ (hf 1) 2) (qc_mul A _ _ (hf 0) (hf 2))

theorem tc_star (A:K)(f:Dom→Tri A)(hf:TC A f):
    TC A (fun x=>triStar A (f x)):=fun i=>qc_star A _ (hf i)
theorem tc_scale (A:K)(q:Q A)(f:Dom→Tri A)(hf:TC A f):
    TC A (fun x=>triScale A q (f x)):=fun i=>qc_mul A _ _ (qc_const A q) (hf i)

theorem tc_norm (d A:K)(f:Dom→Tri A)(hf:TC A f):
    QC A (fun x=>triNorm d A (f x)):=by
  let D:Q A:=QuadraticAlgebra.C d
  exact qc_sub A _ _
    (qc_add A _ _
      (qc_add A _ _ (qc_pow A _ (hf 0) 3) (qc_mul A _ _ (qc_const A D) (qc_pow A _ (hf 1) 3)))
      (qc_mul A _ _ (qc_const A (D^2)) (qc_pow A _ (hf 2) 3)))
    (qc_mul A _ _ (qc_mul A _ _ (qc_mul A _ _ (qc_const A (3*D)) (hf 0)) (hf 1)) (hf 2))

/-- Actual polynomial w0 and lambda0 in original six-coordinate input
    are continuous coordinate by coordinate, including split quadratic
    cases. No inversion or denominator issue in parameter dependence. -/
theorem phase_continuous (d A:K)(w:Tri A)(eta:Q A):
    TC A (fun x:Dom=>wPoly d A w eta (fun i=>(x i:K))) ∧
    QC A (fun x:Dom=>lambdaPoly d A eta (fun i=>(x i:K))) := by
  exact ⟨tc_scale A _ _ (tc_mul d A _ _
      (tc_mul d A _ _ (tc_const A w) (tc_input A))
      (tc_adj d A _ (tc_star A _ (tc_input A)))),
    qc_star A _ (qc_mul A _ _ (qc_const A eta) (tc_norm d A _ (tc_input A)))⟩

#print axioms phase_continuous
end D5PhaseContinuous

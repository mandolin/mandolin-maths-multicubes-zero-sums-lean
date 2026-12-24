import D5ActualCompletionEmbedding
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace D5HasseThin
open Polynomial QuadraticAlgebra
open scoped NumberField
open NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section

/-- Literal same cubic quotient definition as D5NormCoeffExact.cubicP
and D5ResidueCubic.cub. This module is independent of their long
historical import chain; the production rfl bridge is separate. -/
def cubicP {R:Type*}[CommRing R](d:R):Polynomial R:=X^3-C d
abbrev B {K:Type*}[Field K](d:K):=AdjoinRoot (cubicP d)
abbrev Six {K:Type*}[Field K](d A:K):=QuadraticAlgebra (B d) (-(AdjoinRoot.of (cubicP d) A)) 0
def beta {K:Type*}[Field K](d A C0 Z:K):Six d A:=
  ⟨AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)),0⟩

/-- Exact actual six-dimensional norm equation, projected into a
field containing the selected root and honest base homomorphism. -/
theorem eval_local_norm {K L:Type*}[Field K][Field L](i:K→+*L)(d A C0 Z:K)(θ:L)(hθ:θ^3=i d)
    (w:Six d A)(hw:w*star w=beta d A C0 Z):
    ∃ a b:L,a^2+i A*b^2=i C0*(i Z-θ):=by
  let f:AdjoinRoot (cubicP d)→+*L:=AdjoinRoot.lift i θ (by
    change ((X:Polynomial K)^3-C d).eval₂ i θ=0
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,hθ,sub_self])
  have H:=congrArg QuadraticAlgebra.re hw
  simp only [beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg] at H
  rw [←pow_two,mul_assoc,←pow_two] at H
  have E:=congrArg f H
  change f (w.re^2+AdjoinRoot.of (cubicP d) A*w.im^2)=f (AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))) at E
  simp only [map_add,map_mul,map_pow,map_sub] at E
  have hof (x:K):f (AdjoinRoot.of (cubicP d) x)=i x:=AdjoinRoot.lift_of _
  have hroot:f (AdjoinRoot.root (cubicP d))=θ:=AdjoinRoot.lift_root _
  rw [hof,hof,hof,hroot] at E
  exact ⟨f w.re,f w.im,E⟩

section Factor
variable (f:Polynomial ℚ)[Fact (Irreducible f)]
local notation "F" => AdjoinRoot f
local instance : NumberField F where
  to_charZero:=inferInstance
  to_finiteDimensional:=inferInstance

theorem actual_root_cube (d:ℚ)(hf:f∣cubicP d):
    (AdjoinRoot.root f)^3=AdjoinRoot.of f d:=by
  have H:AdjoinRoot.mk f (cubicP d)=0:=AdjoinRoot.mk_eq_zero.mpr hf
  change AdjoinRoot.mk f ((Polynomial.X:Polynomial ℚ)^3-C d)=0 at H
  rw [map_sub,map_pow,AdjoinRoot.mk_C] at H
  exact sub_eq_zero.mp H

def FiniteNorms (A B:F):Prop:=∀ v:HeightOneSpectrum (𝓞 F),
    ∃ x y:v.adicCompletion F,x^2+FinitePlace.embedding v A*y^2=FinitePlace.embedding v B

def RealNorms (A B:F):Prop:=∀ j:F→+*ℝ,∃ x y:ℝ,x^2+j A*y^2=j B

def ScalarA (A:ℚ):F:=AdjoinRoot.of f A
def ScalarBeta (C0 Z:ℚ):F:=AdjoinRoot.of f C0*(AdjoinRoot.of f Z-AdjoinRoot.root f)

/-- The original true Hasse/real compatibility for the SAME beta. -/
def SpecificHasse (A C0 Z:ℚ):Prop:=
  ScalarA f A≠0→ScalarBeta f C0 Z≠0→(¬∃ j:F,j^2= -ScalarA f A)→
    FiniteNorms f (ScalarA f A) (ScalarBeta f C0 Z)→
    RealNorms f (ScalarA f A) (ScalarBeta f C0 Z)→
    ∃ x y:F,x^2+ScalarA f A*y^2=ScalarBeta f C0 Z

theorem actual_finite_norms (d A C0 Z:ℚ)(hf:f∣cubicP d)
    (hFin:∀(p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      ∃ w:Six (d:ℚ_[p]) (A:ℚ_[p]),w*star w=beta (d:ℚ_[p]) (A:ℚ_[p]) (C0:ℚ_[p]) (Z:ℚ_[p])):
    FiniteNorms f (ScalarA f A) (ScalarBeta f C0 Z):=by
  intro v
  obtain ⟨p,hp,⟨i⟩⟩:=D5ActualCompletionEmbedding.every_actual_finite_completion (K:=F) v
  letI:Fact p.Prime:=⟨hp⟩
  let j: F→+*v.adicCompletion F:=FinitePlace.embedding v
  have hcast (x:ℚ):i (x:ℚ_[p])=j (AdjoinRoot.of f x):=by
    rw [show AdjoinRoot.of f x=(x:F) by exact map_ratCast _ _,map_ratCast,map_ratCast]
  have H:(j (AdjoinRoot.root f))^3=i (d:ℚ_[p]):=by rw [←map_pow,actual_root_cube f d hf,hcast]
  obtain ⟨w,hw⟩:=hFin p hp
  obtain ⟨a,b,hab⟩:=eval_local_norm i (d:ℚ_[p]) (A:ℚ_[p]) (C0:ℚ_[p]) (Z:ℚ_[p]) (j (AdjoinRoot.root f)) H w hw
  rw [hcast,hcast,hcast] at hab
  exact ⟨a,b,by simpa only [ScalarA,ScalarBeta,map_mul,map_sub] using hab⟩

theorem actual_real_norms (d A C0 Z:ℚ)(hf:f∣cubicP d)
    (hReal:∃ w:Six (d:ℝ) (A:ℝ),w*star w=beta (d:ℝ) (A:ℝ) (C0:ℝ) (Z:ℝ)):
    RealNorms f (ScalarA f A) (ScalarBeta f C0 Z):=by
  intro j
  have hcast (x:ℚ): (x:ℝ)=j (AdjoinRoot.of f x):=by
    rw [show AdjoinRoot.of f x=(x:F) by exact map_ratCast _ _,map_ratCast]
  have H:(j (AdjoinRoot.root f))^3=(d:ℝ):=by rw [←map_pow,actual_root_cube f d hf,←hcast]
  obtain ⟨w,hw⟩:=hReal
  obtain ⟨a,b,hab⟩:=eval_local_norm (RingHom.id ℝ) (d:ℝ) (A:ℝ) (C0:ℝ) (Z:ℝ) (j (AdjoinRoot.root f)) H w hw
  simp only [RingHom.id_apply] at hab
  rw [hcast,hcast,hcast] at hab
  exact ⟨a,b,by simpa only [ScalarA,ScalarBeta,map_mul,map_sub] using hab⟩

theorem beta_nonzero (d C0 Z:ℚ)(hf:f∣cubicP d)(hc:C0≠0)(hz:Z^3-d≠0):
    ScalarBeta f C0 Z≠0:=by
  let e:=AdjoinRoot.of f
  have hC:e C0≠0:=by simpa only [map_zero] using e.injective.ne hc
  have hZ:e Z-AdjoinRoot.root f≠0:=by
    intro E
    have H:=sub_eq_zero.mp E
    have HH:=congrArg (fun z:F=>z^3) H
    rw [←map_pow,actual_root_cube f d hf] at HH
    exact hz (sub_eq_zero.mpr (e.injective HH))
  exact mul_ne_zero hC hZ

/-- Finite completions are now constructed unconditionally. The only
global norm law input is the specific scalar pair (not a separate
local embedding axiom and not an assertion of the Hasse theorem). -/
theorem one_pair_hasse (d A C0 Z:ℚ)(hf:f∣cubicP d)(hA:A≠0)(hc:C0≠0)(hz:Z^3-d≠0)
    (hNS:¬∃ j:F,j^2= -ScalarA f A)
    (law:SpecificHasse f A C0 Z)
    (hFin:∀(p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      ∃ w:Six (d:ℚ_[p]) (A:ℚ_[p]),w*star w=beta (d:ℚ_[p]) (A:ℚ_[p]) (C0:ℚ_[p]) (Z:ℚ_[p]))
    (hReal:∃ w:Six (d:ℝ) (A:ℝ),w*star w=beta (d:ℝ) (A:ℝ) (C0:ℝ) (Z:ℝ)):
    ∃ x y:F,x^2+ScalarA f A*y^2=ScalarBeta f C0 Z:=by
  have hA':ScalarA f A≠0:=by simpa only [ScalarA,map_zero] using (AdjoinRoot.of f).injective.ne hA
  exact law hA' (beta_nonzero f d C0 Z hf hc hz) hNS
    (actual_finite_norms f d A C0 Z hf hFin)
    (actual_real_norms f d A C0 Z hf hReal)
end Factor

/-- The selected irreducible cubic and genuine nonsplit quadratic use
the SAME actual Six object as the phase norm. -/
def actual_six_field (d A:ℚ)[Fact (Irreducible (cubicP d))]
    (hNS:¬∃ j:B d,j^2= -ScalarA (cubicP d) A):Field (Six d A):=by
  letI : Fact (∀ r:B d,r^2≠ -(AdjoinRoot.of (cubicP d) A)+0*r):=⟨by
    intro r hr
    apply hNS
    exact ⟨r,by simpa [ScalarA] using hr⟩⟩
  infer_instance

theorem actual_six_finrank (d A:ℚ)[Fact (Irreducible (cubicP d))]:
    Module.finrank (B d) (Six d A)=2:=
  QuadraticAlgebra.finrank_eq_two (-(AdjoinRoot.of (cubicP d) A)) (0:B d)

theorem actual_six_norm (d A:ℚ)(z:Six d A):
    Algebra.norm (B d) z=z.norm:=by
  rw [Algebra.norm_apply]
  exact QuadraticAlgebra.det_toLinearMap_eq_norm z

/-- The equation in the production Six algebra is literally the
ordinary algebraic relative norm equation, even before selecting
its field instance. -/
theorem actual_norm_equivalence (d A C0 Z:ℚ)(w:Six d A):
    w*star w=beta d A C0 Z ↔
    Algebra.norm (B d) w=
      AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
  rw [actual_six_norm]
  constructor
  · intro h
    have E:=congrArg QuadraticAlgebra.re ((algebraMap_norm_eq_mul_star w).trans h)
    exact E
  · intro h
    rw [←algebraMap_norm_eq_mul_star,h]
    rfl

theorem single_actual_six (d A C0 Z:ℚ)[Fact (Irreducible (cubicP d))]
    (hA:A≠0)(hc:C0≠0)(hz:Z^3-d≠0)
    (hNS:¬∃ j:B d,j^2= -ScalarA (cubicP d) A)
    (law:SpecificHasse (cubicP d) A C0 Z)
    (hFin:∀(p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      ∃ w:Six (d:ℚ_[p]) (A:ℚ_[p]),w*star w=beta (d:ℚ_[p]) (A:ℚ_[p]) (C0:ℚ_[p]) (Z:ℚ_[p]))
    (hReal:∃ w:Six (d:ℝ) (A:ℝ),w*star w=beta (d:ℝ) (A:ℝ) (C0:ℝ) (Z:ℝ)):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  obtain ⟨x,y,hxy⟩:=one_pair_hasse (cubicP d) d A C0 Z (dvd_refl _) hA hc hz hNS law hFin hReal
  let w:Six d A:=⟨x,y⟩
  refine ⟨w,?_⟩
  ext
  · simp only [w,beta,re_mul,re_star,im_star,zero_mul,add_zero]
    dsimp [ScalarA,ScalarBeta] at hxy
    linear_combination hxy
  · simp only [w,beta,im_mul,re_star,im_star,zero_mul,add_zero]
    ring
#print axioms eval_local_norm
#print axioms actual_root_cube
#print axioms actual_finite_norms
#print axioms actual_real_norms
#print axioms beta_nonzero
#print axioms one_pair_hasse
#print axioms actual_six_field
#print axioms actual_six_finrank
#print axioms actual_six_norm
#print axioms actual_norm_equivalence
#print axioms single_actual_six
end
end D5HasseThin


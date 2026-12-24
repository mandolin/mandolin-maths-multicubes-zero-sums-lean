import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.NumberTheory.Padics.PadicNumbers
namespace D5AtlasRawCubicIFT
open Filter
open scoped Topology
variable {K:Type*}[NontriviallyNormedField K][CompleteSpace K]
abbrev Vec (K:Type*):=Fin 3→K
abbrev Param (K:Type*):=K×Vec K
abbrev Dom (K:Type*):=Param K×Vec K
noncomputable def dmap : Dom K→L[K] K:=ContinuousLinearMap.fst K K (Vec K) ∘L ContinuousLinearMap.fst K (Param K) (Vec K)
noncomputable def bmap (i:Fin 3):Dom K→L[K] K:=ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd K K (Vec K) ∘L ContinuousLinearMap.fst K (Param K) (Vec K)
noncomputable def hmap (i:Fin 3):Dom K→L[K] K:=ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd K (Param K) (Vec K)
/-- Coordinates of (1+h)^2 - (1+b) in the actual varying cubic
algebra K[theta]/(theta^3-d), not a fixed field extension. -/
def correction (x:Dom K):Vec K:=
  ![2*x.2 0+x.2 0*x.2 0+2*x.1.1*(x.2 1*x.2 2)-x.1.2 0,
    2*x.2 1+2*x.2 0*x.2 1+x.1.1*(x.2 2*x.2 2)-x.1.2 1,
    2*x.2 2+2*x.2 0*x.2 2+x.2 1*x.2 1-x.1.2 2]
noncomputable def deriv :Dom K→L[K] Vec K:=ContinuousLinearMap.pi (fun i=> (2:K) • hmap i-bmap i)
theorem deriv_correction (d:K):
    HasStrictFDerivAt (correction (K:=K)) deriv ((d,0),0):=by
  let u:Dom K:=((d,0),0)
  have HP(i j:Fin 3):HasStrictFDerivAt (fun x:Dom K=>hmap i x*hmap j x) (0:Dom K→L[K] K) u:=by
    have E:=(hmap (K:=K) i).hasStrictFDerivAt (x:=u) |>.mul (hmap j).hasStrictFDerivAt
    have E1:(hmap i u • hmap j+hmap j u • hmap i:Dom K→L[K] K)=0:=by
      have hi:hmap i u=0:=by simp [hmap,u]
      have hj:hmap j u=0:=by simp [hmap,u]
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,smul_eq_mul,hi,hj,zero_mul,zero_add]
    rw [E1] at E
    exact E
  have HD(i j:Fin 3):HasStrictFDerivAt (fun x:Dom K=>dmap x*(hmap i x*hmap j x)) (0:Dom K→L[K] K) u:=by
    have E:=(dmap (K:=K)).hasStrictFDerivAt (x:=u) |>.mul (HP i j)
    have E1:(dmap u • (0:Dom K→L[K] K)+(hmap i u*hmap j u) • dmap)=0:=by
      have hi:hmap i u=0:=by simp [hmap,u]
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,smul_eq_mul,hi,zero_mul,mul_zero,zero_add]
    rw [E1] at E
    exact E
  have HB(i:Fin 3):HasStrictFDerivAt (fun x:Dom K=>2*hmap i x) ((2:K)•hmap i) u:=(hmap i).hasStrictFDerivAt.const_mul (2:K)
  have Hzero:(2:K) • (0:Dom K→L[K] K)=0:=by
    apply ContinuousLinearMap.ext;intro v;simp [ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply hasStrictFDerivAt_pi.mpr
  intro i
  fin_cases i
  · have H:=(((HB 0).add (HP 0 0)).add ((HD 1 2).const_mul (2:K))).sub (bmap 0).hasStrictFDerivAt
    rw [Hzero] at H
    convert H using 1
    all_goals first | (funext x; simp [correction,hmap,bmap,dmap,deriv,Pi.add_apply,Pi.sub_apply,Pi.mul_apply] <;> ring) | (simp [deriv]) | rfl
  · have H:=(((HB 1).add ((HP 0 1).const_mul (2:K))).add (HD 2 2)).sub (bmap 1).hasStrictFDerivAt
    rw [Hzero] at H
    convert H using 1
    all_goals first | (funext x; simp [correction,hmap,bmap,dmap,deriv,Pi.add_apply,Pi.sub_apply,Pi.mul_apply] <;> ring) | (simp [deriv]) | rfl
  · have H:=(((HB 2).add ((HP 0 2).const_mul (2:K))).add (HP 1 1)).sub (bmap 2).hasStrictFDerivAt
    rw [Hzero] at H
    convert H using 1
    all_goals first | (funext x; simp [correction,hmap,bmap,dmap,deriv,Pi.add_apply,Pi.sub_apply,Pi.mul_apply] <;> ring) | (simp [deriv]) | rfl
theorem partial_invertible (h2:(2:K)≠0):
    ((deriv (K:=K)) ∘L ContinuousLinearMap.inr K (Param K) (Vec K)).IsInvertible:=by
  let f:Vec K→L[K] Vec K:=deriv ∘L ContinuousLinearMap.inr K (Param K) (Vec K)
  let g:Vec K→L[K] Vec K:=(2:K)⁻¹ • ContinuousLinearMap.id K (Vec K)
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=g)
  · ext x i
    simp [f,g,deriv,hmap,bmap,smul_eq_mul,←mul_assoc,h2]
  · ext x i
    simp [f,g,deriv,hmap,bmap,smul_eq_mul,←mul_assoc,h2]
/-- Parametric ordinary implicit function theorem over ANY complete
nonarchimedean field of characteristic not two. In particular for
EVERY p, including p=2, there exists a continuous feasible correction
of the varying cubic square near its identity; no uniform Hensel
precision is claimed. -/
theorem square_near_one (d:K)(h2:(2:K)≠0):
    ∃ h:Param K→Vec K,Tendsto h (𝓝 (d,0)) (𝓝 0)∧
      ∀ᶠ x in 𝓝 (d,0),correction (x,h x)=0:=by
  let H:=deriv_correction d
  let HI:=partial_invertible h2
  refine ⟨H.implicitFunctionOfProdDomain HI,H.tendsto_implicitFunctionOfProdDomain HI,?_⟩
  have E:correction (((d,0),0):Dom K)=0:=by funext i;fin_cases i <;> simp [correction]
  simpa only [E] using H.eventually_apply_implicitFunctionOfProdDomain HI
#print axioms deriv_correction
#print axioms partial_invertible
#print axioms square_near_one
end D5AtlasRawCubicIFT







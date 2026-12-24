import D5RealNormPairs
namespace D5RealCubicNorm
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact
open D5ActualHasseCRT D5ResidueCubic D5RealNormPairs D5OuterLocalBridge
noncomputable def qcomp (α:ℝ):Polynomial ℝ:=X^2+C α*X+C (α^2)

theorem real_cube_root (d:ℝ):∃ α:ℝ,α^3=d:=by
  by_cases hd:0≤d
  · refine ⟨d^((1/3:ℝ)),?_⟩
    rw [←Real.rpow_natCast,←Real.rpow_mul hd]
    norm_num
  · have hd':0≤ -d:=by linarith
    refine ⟨-((-d)^(1/3:ℝ)),?_⟩
    have H:((-d)^(1/3:ℝ))^3= -d:=by
      rw [←Real.rpow_natCast,←Real.rpow_mul hd']
      norm_num
    rw [show (-((-d)^(1/3:ℝ)))^3= -(((-d)^(1/3:ℝ))^3) by ring,H]
    ring

theorem companion_imaginary (α:ℝ)(hα:α≠0):
    ∃ j:AdjoinRoot (qcomp α),j^2= -1 ∧
      AdjoinRoot.root (qcomp α)=AdjoinRoot.of _ (-α/2)+AdjoinRoot.of _ (Real.sqrt 3*α/2)*j:=by
  let k:=AdjoinRoot.of (qcomp α)
  let t:=AdjoinRoot.root (qcomp α)
  have hsq:(Real.sqrt (3:ℝ))^2=3:=Real.sq_sqrt (by norm_num)
  have hs:Real.sqrt (3:ℝ)≠0:=by positivity
  let j:=k (1/(Real.sqrt 3*α))*(2*t+k α)
  have hpoly:t^2+k α*t+k (α^2)=0:=by
    have H:=AdjoinRoot.eval₂_root (qcomp α)
    change ((X:Polynomial ℝ)^2+C α*X+C (α^2)).eval₂ k t=0 at H
    rw [eval₂_add,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C,eval₂_C] at H
    exact H
  have hki:k (1/(Real.sqrt 3*α))*k (Real.sqrt 3*α)=1:=by
    rw [←map_mul]
    have E:(1/(Real.sqrt 3*α))*(Real.sqrt 3*α)=1:=by field_simp
    rw [E,map_one]
  have hK:k (Real.sqrt 3*α)^2=3*(k α)^2:=by
    rw [←map_pow]
    have H:(Real.sqrt 3*α)^2=3*α^2:=by rw [mul_pow,hsq]
    rw [H,map_mul,map_pow,map_ofNat]
  refine ⟨j,?_,?_⟩
  · have HT:(2*t+k α)^2= -(3*(k α)^2):=by
      rw [map_pow] at hpoly
      linear_combination 4*hpoly
    have HT2:j^2= -(k (1/(Real.sqrt 3*α))*k (Real.sqrt 3*α))^2:=by
      dsimp [j]
      rw [mul_pow,HT,←hK,mul_pow]
      ring
    rw [HT2,hki]
    norm_num
  · dsimp [j]
    rw [show -α/2=(-α)*(1/2) by ring,show Real.sqrt 3*α/2=(Real.sqrt 3*α)*(1/2) by ring]
    rw [map_mul,map_mul,map_neg]
    have HE:k (Real.sqrt 3*α)*k (1/(Real.sqrt 3*α))=1:=by rw [mul_comm,hki]
    have H2:k (1/2)*2=1:=by
      rw [←map_ofNat k 2,←map_mul]
      norm_num
    symm
    calc
      _ = k (1/2)*(2*t):=by
        linear_combination (k (1/2)*(2*t+k α))*HE
      _ = t:=by linear_combination t*H2

#print axioms real_cube_root
#print axioms companion_imaginary
end D5RealCubicNorm


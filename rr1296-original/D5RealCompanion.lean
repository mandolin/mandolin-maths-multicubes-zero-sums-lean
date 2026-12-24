import D5RealCubicNorm
namespace D5RealCompanion
open Polynomial D5RealCubicNorm D5RealNormPairs

theorem companion_beta_square (α C0 Z:ℝ)(hα:α≠0):
    ∃ a:AdjoinRoot (qcomp α),a^2=AdjoinRoot.mk (qcomp α) (C C0*(C Z-X)):=by
  obtain ⟨j,hj,ht⟩:=companion_imaginary α hα
  let k:=AdjoinRoot.of (qcomp α)
  let x:=C0*(Z+α/2)
  let y:= -(C0*(Real.sqrt 3*α/2))
  obtain ⟨a,b,h1,h2⟩:=complex_pair_square x y
  refine ⟨k a+k b*j,?_⟩
  have H1:(k a)^2-(k b)^2=k x:=by rw [←map_pow,←map_pow,←map_sub,h1]
  have H2:2*k a*k b=k y:=by rw [←map_ofNat k 2,←map_mul,←map_mul,h2]
  calc
    _ = k x+k y*j:=by linear_combination (k b)^2*hj+H1+j*H2
    _ = _:=by
      rw [map_mul (AdjoinRoot.mk (qcomp α)),map_sub (AdjoinRoot.mk (qcomp α)),AdjoinRoot.mk_C,AdjoinRoot.mk_C]
      rw [show AdjoinRoot.mk (qcomp α) X=AdjoinRoot.root (qcomp α) from rfl,ht]
      dsimp [x,y]
      rw [map_mul,map_add,map_neg,map_mul]
      rw [show α/2= -(-α/2) by ring,map_neg]
      ring

#print axioms companion_beta_square
end D5RealCompanion


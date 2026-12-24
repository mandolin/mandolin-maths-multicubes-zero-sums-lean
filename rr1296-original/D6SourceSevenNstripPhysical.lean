import D6SourceSevenNslotActual
import D6SourceSevenLocalCompiler
import D6SourceSevenUnit2Perturbed
import D6SourceSevenSecContactEval
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R T:Type*}[CommRing R][CommRing T]
theorem map_seedFace (f:R→+*T)(U V t h d m D a b e x y z:R)(j:Fin 5):
 f (seedFace U V t h d m D a b e x y z j)=seedFace (f U) (f V) (f t) (f h) (f d) (f m) (f D) (f a) (f b) (f e) (f x) (f y) (f z) j:=by
 fin_cases j <;> simp [seedFace,coreSeed,seedR,seedI,seedJ,N,psi,map_ofNat]
def rowSeedWithFaces (row:Fin 8→R)(fs:Fin 7→R):Fin 5→R:=
 seedFace (row 0) (row 1) (row 6) (row 7) (rowD4 row) (rowM row) (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6)
theorem rowSeedWithFaces_actual (row:Fin 8→R):rowSeedWithFaces row (rowFaces row)=faceSeedRow row:=rfl
theorem rowSeedWithFaces_scale (row:Fin 8→R)(fs:Fin 7→R)(s:R):
 rowSeedWithFaces row (fun j=>s*fs j)=fun j=>s^3*rowSeedWithFaces row fs j:=by
 exact seedFace_scale _ _ _ _ _ _ _ _ _ _ _ _ _ _
theorem map_rowSeedWithFaces (f:R→+*T)(row:Fin 8→R)(fs:Fin 7→R)(j:Fin 5):
 f (rowSeedWithFaces row fs j)=rowSeedWithFaces (fun i=>f (row i)) (fun i=>f (fs i)) j:=by
 unfold rowSeedWithFaces
 rw [map_seedFace,map_rowD4,map_rowM]
noncomputable def NstripFaces (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X]):Fin 7→R[X]:=
 fun j=>(NrowFaces lam u ρ da b de s dh z g k l sh j).divX
noncomputable def NstripW (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X]):Fin 5→R[X]:=
 rowSeedWithFaces (NrowWeighted lam u ρ da b de s dh z g k l sh)
   (NstripFaces lam u ρ da b de s dh z g k l sh)
theorem NstripFaces_factor (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X]):
 NrowFaces lam u ρ da b de s dh z g k l sh=fun j=>X*NstripFaces lam u ρ da b de s dh z g k l sh j:=by
 funext j
 have h:=X_mul_divX_add (NrowFaces lam u ρ da b de s dh z g k l sh j)
 rw [NrowFaces_coeff0,map_zero,add_zero] at h
 exact h.symm
theorem Nraw_factor (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X]):
 faceSeedRow (NrowWeighted lam u ρ da b de s dh z g k l sh)=fun j=>X^3*NstripW lam u ρ da b de s dh z g k l sh j:=by
 rw [←rowSeedWithFaces_actual]
 change rowSeedWithFaces _ (NrowFaces lam u ρ da b de s dh z g k l sh)=_
 rw [NstripFaces_factor,rowSeedWithFaces_scale]
 rfl
theorem NstripFaces_eval (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X])(j:Fin 7):
 let V:=ρ*l
 let D:=lam^5*NstripD0 u V z b s
 (NstripFaces lam u ρ da b de s dh z g k l sh j).eval 0 =
 D*(![1,lam^3*(2*V^2*z),lam^2*(4*V*z),lam*(-4*z),lam^3*g,lam^2*(2*b),lam*(4*s)]:Fin 7→R) j:=by
 dsimp only
 unfold NstripFaces
 rw [←coeff_zero_eq_eval_zero,coeff_divX]
 exact NrowFaces_coeff1 lam u ρ da b de s dh z g k l sh j
theorem Nstrip_valid [IsDomain R](lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X]):
 cube (NstripW lam u ρ da b de s dh z g k l sh)=0:=by
 have h: cube (faceSeedRow (NrowWeighted lam u ρ da b de s dh z g k l sh))=0:=faceSeed_valid _ _ _ _ _ _ _ _
 rw [Nraw_factor,cube_smul] at h
 exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))
#print axioms map_rowSeedWithFaces
#print axioms Nraw_factor
#print axioms NstripFaces_eval
#print axioms Nstrip_valid
end AtlasD6SevenActual

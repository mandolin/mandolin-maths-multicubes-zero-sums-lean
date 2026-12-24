import D6SourceSevenNstripConst
import D6SourceSevenSlotsBVD
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R]
noncomputable def NrowWeighted (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X]):Fin 8→R[X]:=
 let V:=ρ*l
 let h0:=N_h0 ρ b s z k l
 let t1:=N_t1 u V da b de s z g h0
 ![C lam*C (96*V*V*z*u)*X+X^2*sh 0,C (lam*V)+X^2*sh 1,
 C (lam^2)*(C (4*V*z)+X*C (2*da))+X^2*sh 2,C (lam^2*(2*b))+X^2*sh 3,
 C lam*(C (-4*z)+X*C (4*de))+X^2*sh 4,C (lam*(4*s))+X^2*sh 5,
 C (lam^3)*(C (3*V*V*z)+X*C t1)+X^2*sh 6,C (lam^2)*(C h0+X*C dh)+X^2*sh 7]
def faceArray (U V a b e s t h:R):Fin 7→R:=
 let D:=faceD U V a b e s
 let L:=faceL U V (-U^3-V^3) (t*t+U*V*h*h) e s
 ![D,faceF0 U V a b e s L,D*a,D*e,faceG0 U V a b e s L,D*b,D*s]
noncomputable def NrowFaces (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X]):Fin 7→R[X]:=
 let q:=NrowWeighted lam u ρ da b de s dh z g k l sh
 faceArray (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7)
theorem NrowFaces_coeff0 (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X])(j:Fin 7):
 (NrowFaces lam u ρ da b de s dh z g k l sh j).coeff 0=0:=by
 rw [Polynomial.coeff_zero_eq_eval_zero]
 fin_cases j <;> simp [NrowFaces,NrowWeighted,faceArray,N_h0,N_t1,faceD,faceL,faceP,faceF0,faceG0] <;> ring
theorem NrowFaces_coeff1 (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X])(j:Fin 7):
 let V:=ρ*l
 let D:=lam^5*NstripD0 u V z b s
 (NrowFaces lam u ρ da b de s dh z g k l sh j).coeff 1=
 D*(![1,lam^3*(2*V^2*z),lam^2*(4*V*z),lam*(-4*z),lam^3*g,lam^2*(2*b),lam*(4*s)]:Fin 7→R) j:=by
 dsimp only
 rw [coeff_one_deriv]
 fin_cases j <;> simp [NrowFaces,NrowWeighted,faceArray,N_h0,N_t1,NstripD0,faceD,faceL,faceP,faceF0,faceG0,derivative_mul,derivative_pow] <;> ring
#print axioms NrowFaces_coeff0
#print axioms NrowFaces_coeff1
end AtlasD6SevenActual


import D6SourceSevenGammaActualLocal
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
noncomputable def gammaWeightedRow (lam S H Z v0 A B E h:R)(sh:Fin 8→R[X]):Fin 8→R[X]:=
 let j:=S*H*v0
 let V:=H^2*v0
 let al:=Z*v0
 ![C (-lam*S^2*v0)+X*sh 0,C (lam*V)+X*sh 1,
 C (lam^2*j*(A+al*(E-B)))+X*sh 2,C (lam^2*V*(A-al*(E+B)))+X*sh 3,
 C (lam*j*(B+E))+X*sh 4,C (lam*V*(B-E))+X*sh 5,
 C (lam^3*j*h)+X*sh 6,C (lam^2*h)+X*sh 7]
noncomputable def gammaWeightedD4 (lam Q n v0:R)(U V:R[X]):R[X]:=
 -U^3-V^3+C (lam^3*v0^3*Q)*(C n-X)
theorem gammaWeighted_seed_order2 (lam S H Z n Q v0 A B E h:R)
 (sh:Fin 8→R[X])(hg:4*Z^3-S^6+H^6=n*Q)
 (hv:lam*H^2*v0≠0)(hj:lam*S*H*v0≠0)(k:Fin 5):
 let row:=gammaWeightedRow lam S H Z v0 A B E h sh
 let U:=row 0
 let V:=row 1
 let a:=row 2
 let b:=row 3
 let e:=row 4
 let s:=row 5
 let t:=row 6
 let h:=row 7
 let d:=gammaWeightedD4 lam Q n v0 U V
 let D:=faceD U V a b e s
 let m:=t*t+U*V*h*h
 let L:=faceL U V d m e s
 let f0:=faceF0 U V a b e s L
 let g0:=faceG0 U V a b e s L
 X^2∣coreSeed U V t h D m
  (seedR U V d f0 (D*a) (D*e) g0 (D*b) (D*s))
  (seedI U V d f0 (D*a) (D*e) g0 (D*b) (D*s))
  (seedJ U V d f0 (D*a) (D*e) g0 (D*b) (D*s)) k:=by
 dsimp only
 apply gamma_actual_seed_order2
   (u0:= -lam*S^2*v0) (v0:=lam*H^2*v0) (j0:=lam*S*H*v0)
   (α:=lam*v0*Z) (A:=lam*A) (B:=B) (E:=E) (h0:=lam^2*h)
 · ring
 · exact hv
 · exact hj
 · simp [gammaWeightedRow]
 · simp [gammaWeightedRow] <;> ring_nf <;> simp
 · simp [gammaWeightedRow,gammaAB];ring
 · simp [gammaWeightedRow,gammaBA];ring
 · simp [gammaWeightedRow] <;> ring_nf <;> simp
 · simp [gammaWeightedRow] <;> ring_nf <;> simp
 · simp [gammaWeightedRow] <;> ring_nf <;> simp
 · simp [gammaWeightedRow]
 · simp [gammaWeightedD4,gammaWeightedRow]
   linear_combination gamma_d0 S H Z n Q v0 lam hg
#print axioms gammaWeighted_seed_order2
end AtlasD6SevenActual


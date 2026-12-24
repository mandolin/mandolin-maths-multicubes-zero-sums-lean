import D6SourceSevenNstripPhysical
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R]
theorem NrowWeighted_eval (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X])(j:Fin 8):
 (NrowWeighted lam u ρ da b de s dh z g k l sh j).eval 0=
 (![0,lam*(ρ*l),lam^2*(4*(ρ*l)*z),lam^2*(2*b),lam*(-4*z),lam*(4*s),lam^3*(3*(ρ*l)^2*z),lam^2*N_h0 ρ b s z k l]:Fin 8→R) j:=by
 fin_cases j <;> simp [NrowWeighted] <;> ring
theorem NstripW_eval (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X])(j:Fin 5):
 let V:=ρ*l
 let DD:=lam^5*NstripD0 u V z b s
 (NstripW lam u ρ da b de s dh z g k l sh j).eval 0=
 (10368*DD^3*(lam*V)^8*(lam*z)^4*ρ)*(![lam*k,lam*l,-lam*k,0,-lam*l]:Fin 5→R) j:=by
 dsimp only
 unfold NstripW
 change evalRingHom 0 (rowSeedWithFaces _ _ j)=_
 rw [map_rowSeedWithFaces]
 unfold rowSeedWithFaces rowD4 rowM
 simp only [coe_evalRingHom,NrowWeighted_eval,NstripFaces_eval]
 let DD:=lam^5*NstripD0 u (ρ*l) z b s
 have h:=congrFun (Nstrip_seed_const DD ρ (lam^2*b) (lam*s) (lam*z) (lam^3*g) (lam*k) (lam*l)) j
 -- Compare exact weighted coordinates, then use the proven unweighted identity.
 simp only [Matrix.cons_val_zero,Matrix.cons_val_succ] at *
 -- use explicit vector index simplification
 simp at *
 -- keep the 13 seed arguments factored, do not expand giant seed expression.
 have hV:ρ*(lam*l)=lam*(ρ*l):=by ring
 have ht:3*(ρ*(lam*l))*(ρ*(lam*l))*(lam*z)=lam^3*(3*(ρ*l)^2*z):=by ring
 have hh:N_h0 ρ (lam^2*b) (lam*s) (lam*z) (lam*k) (lam*l)=lam^2*N_h0 ρ b s z k l:=by unfold N_h0;ring
 rw [ht,hh,hV] at h
 have h1:DD*(2*(lam*(ρ*l))^2*(lam*z))=DD*(lam^3*(2*(ρ*l)^2*z)):=by ring
 have h2:DD*(4*(lam*(ρ*l))*(lam*z))=DD*(lam^2*(4*(ρ*l)*z)):=by ring
 have h3:-(DD*(4*(lam*z)))=DD*(lam*(-4*z)):=by ring
 have h4:DD*(2*(lam^2*b))=DD*(lam^2*(2*b)):=by ring
 have h5:DD*(4*(lam*s))=DD*(lam*(4*s)):=by ring
 rw [h1,h2,h3,h4,h5] at h
 -- final definition expansion only for seedFace, not its components
 unfold seedFace
 -- re-associate minus sign in third and fifth base coordinate.
 convert h using 2 <;> simp [DD] <;> ring
#print axioms NrowWeighted_eval
#print axioms NstripW_eval
end AtlasD6SevenActual




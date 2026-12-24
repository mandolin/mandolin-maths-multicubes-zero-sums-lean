import D6SourceSevenNstripEvalActual
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
noncomputable def NlocalL2 (lam k l:R)(sk sl:R[X]):Fin 5→R[X]:=
 let a:=C (lam*k)+X^2*sk
 let b:=C (lam*l)+X^2*sl
 ![a,b,-a,0,-b]
theorem NlocalL2_valid (lam k l:R)(sk sl:R[X]):cube (NlocalL2 lam k l sk sl)=0:=by
 unfold NlocalL2 cube
 simp [Fin.sum_univ_succ]
 ring
theorem NlocalL2_eval (lam k l:R)(sk sl:R[X])(j:Fin 5):
 (NlocalL2 lam k l sk sl j).eval 0=(![lam*k,lam*l,-lam*k,0,-lam*l]:Fin 5→R) j:=by
 fin_cases j <;> simp [NlocalL2]
def NlocalScalar (lam u ρ b s z l:R):R:=
 10368*(lam^5*NstripD0 u (ρ*l) z b s)^3*(lam*(ρ*l))^8*(lam*z)^4*ρ
theorem Nlocal_first_sec_order3 (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X])(sk sl:R[X])
 (hc:NlocalScalar lam u ρ b s z l≠0)(j:Fin 5):
 X^3∣sec (NlocalL2 lam k l sk sl) (NstripW lam u ρ da b de s dh z g k l sh) j:=by
 apply sec_contact_from_eval _ _ (NlocalScalar lam u ρ b s z l) hc
   (NlocalL2_valid lam k l sk sl) (Nstrip_valid lam u ρ da b de s dh z g k l sh) _ j
 intro i
 rw [NstripW_eval,NlocalL2_eval]
 rfl
theorem Nlocal_full_order36 (lam u ρ da b de s dh z g k l:R)(sh:Fin 8→R[X])(sk sl:R[X])
 (A L1:Fin 5→R[X])(hc:NlocalScalar lam u ρ b s z l≠0)(j:Fin 5):
 X^36∣secTriple A L1 (NlocalL2 lam k l sk sl) (faceSeedRow (NrowWeighted lam u ρ da b de s dh z g k l sh)) j:=by
 classical
 let W:=NstripW lam u ρ da b de s dh z g k l sh
 let L2:=NlocalL2 lam k l sk sl
 have hd:∀j,X^3∣sec L2 W j:=Nlocal_first_sec_order3 lam u ρ da b de s dh z g k l sh sk sl hc
 choose q hq using hd
 have he:sec L2 W=fun j=>X^3*q j:=funext hq
 rw [Nraw_factor]
 change X^36∣secTriple A L1 L2 (fun j=>X^3*W j) j
 rw [local_first_cut A L1 L2 W q X 3 he]
 exact ⟨sec A (sec L1 q) j,rfl⟩
#print axioms Nlocal_first_sec_order3
#print axioms Nlocal_full_order36
end AtlasD6SevenActual

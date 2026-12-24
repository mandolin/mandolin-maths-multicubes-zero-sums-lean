import RR1296D4B2ActualLateDYExact
import RR1296D4B2ActualResidueUnique
namespace RR1296D4B2ActualLateDYPolynomial
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 D6LiteralTapes D6Tag1ActualCRT RR1296D4B2ActualLateCenterPatch RR1296D4B2ActualLateDYExact
set_option maxHeartbeats 2500000
lemma bankPoly_eq_of_num {n:ℕ}(t:Fin n→PT)(P:ℤ[X])(hP:P.natDegree<n)(h:∀k:Fin n,(t k).num=P.coeff k.val):
 bankPoly (Int.castRingHom ℚ) (fun _=>1) t=P.map (Int.castRingHom ℚ):=by
 ext k
 rw [bankPoly,polyOf_coeff,Polynomial.coeff_map]
 by_cases hk:k<n
 · rw [dif_pos hk]
   change value (Int.castRingHom ℚ) (fun _=>1) (t ⟨k,hk⟩)=_
   rw [RR1296D4B2ActualPhysicalKernelCenterReverse.neutral_value,h ⟨k,hk⟩];rfl
 · rw [dif_neg hk,coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
lemma actual_late_DY_polynomial (raw:Fin 364→ℤ)(q:ℕ)(G:Fin 10→PT)(phase:Bool)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)(D Y:ℤ[X])(hDm:D.Monic)(hD9:D.natDegree=9)(hY9:Y.natDegree<9)
 (hD:∀k:Fin 9,((rescaleD (fun _=>1) (phasePort phase) (h215Tape (fun _=>1) raw G) (D0Tape (fun _=>1) raw (q:ℤ) G) k).num:ZMod q)=(D.coeff k.val:ZMod q))
 (hY:∀k:Fin 9,((rescaleZ (fun _=>1) (phasePort phase) (h215Tape (fun _=>1) raw G) (lateZ (fun _=>1) raw (q:ℤ) G a b c) k).num:ZMod q)=(Y.coeff k.val:ZMod q)):
 ∃w:Fin 364→ℤ,(∀k,k.val<241→w k=raw k)∧w 241+w 242*(q:ℤ)=1∧w 252+w 253*(q:ℤ)=1∧
 bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateDD (fun _=>1) w (q:ℤ) G phase)=D.map (Int.castRingHom ℚ)∧
 bankPoly (Int.castRingHom ℚ) (fun _=>1) (lateY (fun _=>1) w (q:ℤ) G phase a b c)=Y.map (Int.castRingHom ℚ):=by
 obtain ⟨w,hp,h241,h252,hx,ht,hy⟩:=actual_late_DY_exact raw q G phase a b c (fun k=>D.coeff k.val) (fun k=>Y.coeff k.val) hD hY
 refine ⟨w,hp,h241,h252,?_,?_⟩
 · apply bankPoly_eq_of_num _ D (by omega)
   intro k;by_cases hk:k.val<9
   · exact hx ⟨k.val,hk⟩
   · have H:k=9:=by apply Fin.ext;omega
     subst k;rw [ht];change 1=D.coeff 9;rw [←hD9];exact hDm.symm
 · exact bankPoly_eq_of_num _ Y hY9 hy
#print axioms actual_late_DY_polynomial
end RR1296D4B2ActualLateDYPolynomial


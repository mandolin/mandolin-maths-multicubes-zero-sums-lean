import RR1296D4B2ActualTargetResidueFromGeometry
import RR1296D4B2ActualNineRootRemainder
namespace RR1296D4B2ActualNineGeometryProjection
open Polynomial RR1296D4B2ActualNineRootRemainder
set_option maxHeartbeats 900000
lemma monic_nine_match {K:Type*}[Field K](D P:K[X])(hD:D.Monic)(hP:P.Monic)(hD9:D.natDegree=9)(hP9:P.natDegree≤9)
 (x:Fin 9→K)(hx:Function.Injective x)(hd:∀i,D.eval (x i)=0)(hp:∀i,P.eval (x i)=0):P=D:=by
 have H:=nine_root_rem_zero D P hD hD9 x hx hd hp
 apply eq_of_monic_of_dvd_of_natDegree_le hD hP
 · exact (modByMonic_eq_zero_iff_dvd hD).mp H
 · omega
lemma nine_projection_eq {K:Type*}[Field K](D Z R N:K[X])(hD:D.Monic)(hD9:D.natDegree=9)
 (x:Fin 9→K)(hx:Function.Injective x)(hd:∀i,D.eval (x i)=0)
 (hproj:∀i,Z.eval (x i)*R.eval (x i)=N.eval (x i)):
 AdjoinRoot.mk D (Z*R)=AdjoinRoot.mk D N:=by
 have H:=nine_root_rem_zero D (Z*R-N) hD hD9 x hx hd (by intro i; simp only [eval_sub,eval_mul,hproj,sub_self])
 have Hm:=congrArg (AdjoinRoot.mk D) H
 rw [GammaActualActiveFloor.remMk D _ hD,map_sub,map_zero] at Hm
 exact sub_eq_zero.mp Hm
lemma normalized_g_monic {K:Type*}[Field K](G:K[X])(hnd:G.natDegree≤9)(h9:G.coeff 9≠0):
 (C (G.coeff 9)⁻¹*G).Monic ∧ (C (G.coeff 9)⁻¹*G).natDegree=9:=by
 have Hn:G.natDegree=9:=le_antisymm hnd (le_natDegree_of_ne_zero h9)
 have HL:G.leadingCoeff=G.coeff 9:=by rw [leadingCoeff,Hn]
 have hnz:G≠0:=by intro e;rw [e,coeff_zero] at h9;exact h9 rfl
 have hc:(G.coeff 9)⁻¹≠0:=inv_ne_zero h9
 constructor
 · unfold Monic
   rw [leadingCoeff_mul,leadingCoeff_C,HL,inv_mul_cancel₀ h9]
 · rw [natDegree_C_mul hc,Hn]
#print axioms monic_nine_match
#print axioms nine_projection_eq
#print axioms normalized_g_monic
end RR1296D4B2ActualNineGeometryProjection

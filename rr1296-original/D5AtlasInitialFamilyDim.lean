import D5AtlasInitialBoundaryDim
import D5AtlasInitialPairHyperplane
import D5AtlasInitialFamily
namespace D5AtlasInitialFamilyDim
open D5AtlasInitialBoundaryDim D5AtlasInitialPairHyperplane D5AtlasInitialFamily
open D5AtlasInitialPullback D5AtlasInitialBadShape D5AtlasInitialBoundary D5AtlasRawAxes D5AtlasRawInitialActual
open scoped Cardinal
set_option maxHeartbeats 1000000
variable {K:Type}[Field K][CharZero K]
/-- The one remaining projective tangent-hyperplane assertion, kept
explicit and not a hidden new axiom. The ordinary proof uses the
irreducible cubic hyperplane section, rank>=3 quadratic, and dimension
to transcendence degree transfer. -/
def DQGate (P:Fin 5→K):Prop:= ∀ (c r w:K), c ≠ 0 → r ≠ 0 → polar (Araw c r w) P = 0 → polar P (Araw c r w) = 0 → ParamLow c r w

theorem E_dim (P:Fin 5→ℚ)(c r w:K)
    (hC:cube (fun i=>algebraMap ℚ K (P i))=0)
    (h01:algebraMap ℚ K (P 0)≠algebraMap ℚ K (P 1))
    (h02:algebraMap ℚ K (P 0)≠algebraMap ℚ K (P 2))
    (hOpp:∀ i j:Fin 5,i≠j→algebraMap ℚ K (P i)+algebraMap ℚ K (P j)≠0)
    (hDQ:DQGate (fun i=>algebraMap ℚ K (P i)))
    (H:let Q:=secant (Araw c r w) (fun i=>algebraMap ℚ K (P i));E1 Q∨E2 Q∨E3 Q):ParamLow c r w:=by
  let T:Fin 5→K:=fun i=>algebraMap ℚ K (P i)
  let A:=Araw c r w
  let Q:=secant A T
  by_cases hc:c=0
  · subst c
    exact czero_dim r w (czero_bad T r w h01 h02 hOpp (Or.inr H))
  by_cases hr:r=0
  · subst r
    exact rzero_E_dim P c w h01 h02 hOpp H
  by_cases hq:polar T A=0
  · by_cases hd:polar A T=0
    · exact hDQ c r w hc hr hd hq
    · have E:Q=fun i=>polar A T*T i:=by funext i;simp [Q,secant,hq]
      have Hbad:E1 Q∨E2 Q∨E3 Q:=H
      rw [E,bad_scale _ _ hd] at Hbad
      exact False.elim (target_not_bad T h01 h02 hOpp Hbad)
  · exact E_pullback_low P c r w hc hr hC hq H

theorem D_dim (P:Fin 5→ℚ)(c r w:K)
    (h01:algebraMap ℚ K (P 0)≠algebraMap ℚ K (P 1))
    (h02:algebraMap ℚ K (P 0)≠algebraMap ℚ K (P 2))
    (hOpp:∀ i j:Fin 5,i≠j→algebraMap ℚ K (P i)+algebraMap ℚ K (P j)≠0)
    (hd:polar (Araw c r w) (fun i=>algebraMap ℚ K (P i))=0)
    (H:polar (fun i=>algebraMap ℚ K (P i)) (Araw c r w)=0∨c=0∨r=0∨Araw c r w 0+Araw c r w 1=0)
    (hDQ:DQGate (fun i=>algebraMap ℚ K (P i))):ParamLow c r w:=by
  by_cases hc:c=0
  · subst c
    exact czero_dim r w (czero_bad _ r w h01 h02 hOpp (Or.inl hd))
  by_cases hr:r=0
  · subst r
    exact rzero_d_dim P c w (hOpp 0 3 (by decide)) hd
  rcases H with H|H|H|H
  · exact hDQ c r w hc hr hd H
  · exact False.elim (hc H)
  · exact False.elim (hr H)
  · exact actual_seed_pair P c r w hc hr H (hOpp 0 1 (by decide)) hd
theorem family_low (P:Fin 5→ℚ)(c r w:K)
    (hC:cube (fun i=>algebraMap ℚ K (P i))=0)
    (h01:algebraMap ℚ K (P 0)≠algebraMap ℚ K (P 1))
    (h02:algebraMap ℚ K (P 0)≠algebraMap ℚ K (P 2))
    (hOpp:∀ i j:Fin 5,i≠j→algebraMap ℚ K (P i)+algebraMap ℚ K (P j)≠0)
    (hDQ:DQGate (fun i=>algebraMap ℚ K (P i)))(l:Fin 7)
    (H:∀ i:Fin 3,family (fun i=>algebraMap ℚ K (P i)) c r w l i=0):ParamLow c r w:=by
  fin_cases l
  · exact D_dim P c r w h01 h02 hOpp (H 0) (Or.inl (H 1)) hDQ
  · exact D_dim P c r w h01 h02 hOpp (H 0) (Or.inr (Or.inl (H 1))) hDQ
  · exact D_dim P c r w h01 h02 hOpp (H 0) (Or.inr (Or.inr (Or.inl (H 1)))) hDQ
  · exact D_dim P c r w h01 h02 hOpp (H 0) (Or.inr (Or.inr (Or.inr (H 1)))) hDQ
  · exact E_dim P c r w hC h01 h02 hOpp hDQ (Or.inl ⟨H 0,H 1⟩)
  · exact E_dim P c r w hC h01 h02 hOpp hDQ (Or.inr (Or.inl ⟨H 0,H 1,H 2⟩))
  · exact E_dim P c r w hC h01 h02 hOpp hDQ (Or.inr (Or.inr ⟨H 0,H 1⟩))
#print axioms E_dim
#print axioms D_dim
#print axioms family_low
end D5AtlasInitialFamilyDim


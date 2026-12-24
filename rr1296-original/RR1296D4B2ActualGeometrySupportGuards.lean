import RR1296D4B2ActualGeometrySupportH
import RR1296D4B2ActualSupportFromTapes
import RR1296D4B2ActualGeometryPhysicalMatrix
namespace RR1296D4B2ActualGeometrySupportGuards
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualSupportProductEval RR1296D4B2ActualSupportFromTapes RR1296D4B2ActualEarlyGeometryDZ RR1296D4B2ActualGeometrySupportH RR1296D4B2ActualGeometryPhysicalMatrix
set_option maxHeartbeats 1300000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_geometry_support_guards (p:ℕ)[Fact p.Prime](s:Start ℤ)(u0:ZMod p)(y:Fin 4→ZMod p)
 (hu:((u s one).num:ZMod p)=u0)
 (HD:∀j,pol (Int.castRingHom (ZMod p)) one (dX s one j)=geometryD y j)
 (h0c:∀j,IsCoprime (geometryH0 u0) (geometryD y j))
 (hpair:∀i j:Fin 4,i<j→IsCoprime (geometryD y i) (geometryD y j)):
 (∀j:Fin 4,((sup s j one).num:ZMod p)≠0)∧
 pol (Int.castRingHom (ZMod p)) one (S4 s one).H=geometryH0 u0*geometryD y 0*geometryD y 1*geometryD y 2*geometryD y 3:=by
 let φ:=Int.castRingHom (ZMod p)
 have hd:∀i:Fin 364,φ (one i)≠0:=by simp [φ]
 have H0:=neutral_H0_geometry p s u0 hu
 have P1:pol φ one (h1 s one)=geometryH0 u0*geometryD y 0:=by
  rw [show pol φ one (h1 s one)=pol φ one (h0 s one)*pol φ one (dX s one 0) from pol_mul φ one hd (h0 s one) (dX s one 0),H0,HD]
 have P2:pol φ one (h2 s one)=geometryH0 u0*geometryD y 0*geometryD y 1:=by
  rw [show pol φ one (h2 s one)=pol φ one (h1 s one)*pol φ one (dX s one 1) from pol_mul φ one hd (h1 s one) (dX s one 1),P1,HD]
 have P3:pol φ one (h3 s one)=geometryH0 u0*geometryD y 0*geometryD y 1*geometryD y 2:=by
  rw [show pol φ one (h3 s one)=pol φ one (h2 s one)*pol φ one (dX s one 2) from pol_mul φ one hd (h2 s one) (dX s one 2),P2,HD]
 have hm(j:Fin 4):(pol φ one (dX s one j)).Monic:=by rw [HD];exact (geometryD_monic_degree y j).1
 have hn(j:Fin 4):(pol φ one (dX s one j)).natDegree=D6ActualVmat.width j:=by rw [HD];exact (geometryD_monic_degree y j).2
 refine ⟨four_support_coprime_units s p hm hn ?_ ?_ ?_ ?_,?_⟩
 · rw [H0,HD];exact h0c 0
 · rw [P1,HD]
   exact (h0c 1).mul_left (hpair 0 1 (by decide))
 · rw [P2,HD]
   exact ((h0c 2).mul_left (hpair 0 2 (by decide))).mul_left (hpair 1 2 (by decide))
 · rw [P3,HD]
   exact (((h0c 3).mul_left (hpair 0 3 (by decide))).mul_left (hpair 1 3 (by decide))).mul_left (hpair 2 3 (by decide))
 · rw [H0H4_product,H0, HD,HD,HD,HD]
#print axioms actual_geometry_support_guards
end RR1296D4B2ActualGeometrySupportGuards


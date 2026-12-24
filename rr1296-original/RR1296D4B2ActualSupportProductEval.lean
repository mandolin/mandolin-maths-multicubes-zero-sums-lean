import RR1296D4B2ActualStartSupportAlign
import RR1296D4B2ActualGeometryNineToLate
namespace RR1296D4B2ActualSupportProductEval
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualStartSupportAlign
set_option maxHeartbeats 1100000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma H0H4_product (p:ℕ)[Fact p.Prime](s:Start ℤ):
 let φ:=Int.castRingHom (ZMod p)
 pol φ one (S4 s one).H=
 pol φ one (h0 s one)*pol φ one (dX s one 0)*pol φ one (dX s one 1)*pol φ one (dX s one 2)*pol φ one (dX s one 3):=by
 dsimp only
 let φ:=Int.castRingHom (ZMod p)
 have hd:∀i:Fin 364,φ (one i)≠0:=by intro;simp [φ]
 have h4:(S4 s one).H=removeH one (h3 s one) (dX s one 3):=by
  unfold S4
  rw [AtlasD6ActualFourFold.step_H,S3H]
  rfl
 have P1:pol φ one (h1 s one)=pol φ one (h0 s one)*pol φ one (dX s one 0):=pol_mul φ one hd (h0 s one) (dX s one 0)
 have P2:pol φ one (h2 s one)=pol φ one (h1 s one)*pol φ one (dX s one 1):=pol_mul φ one hd (h1 s one) (dX s one 1)
 have P3:pol φ one (h3 s one)=pol φ one (h2 s one)*pol φ one (dX s one 2):=pol_mul φ one hd (h2 s one) (dX s one 2)
 have P4:pol φ one (S4 s one).H=pol φ one (h3 s one)*pol φ one (dX s one 3):=by
  rw [h4];exact pol_mul φ one hd (h3 s one) (dX s one 3)
 rw [P4,P3,P2,P1]
lemma H4_eval_nonzero (p:ℕ)[Fact p.Prime](s:Start ℤ)(x:ZMod p)
 (h0:(pol (Int.castRingHom (ZMod p)) one (h0 s one)).eval x≠0)
 (hD:∀j:Fin 4,(pol (Int.castRingHom (ZMod p)) one (dX s one j)).eval x≠0):
 (pol (Int.castRingHom (ZMod p)) one (S4 s one).H).eval x≠0:=by
 rw [H0H4_product]
 simp only [eval_mul]
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (hD 0)) (hD 1)) (hD 2)) (hD 3)
#print axioms H0H4_product
#print axioms H4_eval_nonzero
end RR1296D4B2ActualSupportProductEval

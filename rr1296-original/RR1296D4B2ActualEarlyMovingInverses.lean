import RR1296D4B2ActualFourStageZField
import RR1296D4B2ActualStartFourSessionEarly
namespace RR1296D4B2ActualEarlyMovingInverses
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualProjective D6PhysicalMovingInputs AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerBank RR1296D4B2ActualStartFourSessionEarly
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_early_moving_inverses (p:ℕ)[Fact p.Prime](s:Start ℤ)(hqs:s.q=p)
 (hs:mapStart (Int.castRingHom ℚ) s=Qstart s.raw)
 (hLower:lower one s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one):
 let ψ:=Int.castRingHom (ZMod p)
 let U:=fun j=>projective one s.raw s.q j (s.pts.x j) (s.pts.y j) (s.pts.z j) (s.pts.E j)
 let x:=fun j=>value ψ one (U j).1
 let y:=fun j=>value ψ one (U j).2.1
 value ψ one (y1Inv one s.raw s.q (U 1).2.1).1=(y 1)⁻¹ ∧
 value ψ one (x2Inv one s.raw s.q (U 2).1).1=(x 2)⁻¹ ∧
 value ψ one (y3Inv one s.raw s.q (U 3).2.1).1=(y 3+2)⁻¹ ∧
 value ψ one (f3Value one s.raw s.q (U 3).2.1)=1-4*(y 3+2)⁻¹∧
 value ψ one (f3Inv one s.raw s.q (U 3).2.1).1=(1-4*(y 3+2)⁻¹)⁻¹:=by
 dsimp only
 let ψ:=Int.castRingHom (ZMod p)
 let U:=fun j=>projective one s.raw s.q j (s.pts.x j) (s.pts.y j) (s.pts.z j) (s.pts.E j)
 have Hs:=actual_start_four_session_early ψ s hs hLower
 have h1:∀k:Fin 364,ψ (one k)≠0:=by simp [ψ]
 have H:=physical_moving_167_174 ψ one s.raw h1 s.q (U 1).2.1 (U 2).1 (U 3).2.1 Hs.inv167 Hs.inv169 Hs.inv171 Hs.inv173
 dsimp only at H
 have hq:ψ s.q=0:=by rw [hqs];simp [ψ]
 simp only [hq,zero_mul,add_zero] at H
 obtain ⟨H1,H2,H3,H4,H5⟩:=H
 have invOfMul (a b:ZMod p)(h:a*b=1):a=b⁻¹:=by
  have hB:b≠0:=by intro e;rw [e,mul_zero] at h;exact zero_ne_one h
  apply (mul_right_cancel₀ hB);rw [h,inv_mul_cancel₀ hB]
 have Q1:=invOfMul _ _ H1
 have Q2:=invOfMul _ _ H2
 have Q3:=invOfMul _ _ H3
 have Q4:=H4.trans (by rw [Q3])
 have Q5:=invOfMul _ _ H5
 rw [Q4] at Q5
 exact ⟨Q1,Q2,Q3,Q4,Q5⟩
#print axioms actual_early_moving_inverses
end RR1296D4B2ActualEarlyMovingInverses


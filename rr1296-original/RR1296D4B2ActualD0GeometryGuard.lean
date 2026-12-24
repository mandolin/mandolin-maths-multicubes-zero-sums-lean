import RR1296D4B2ActualProjectionCoprimeNine
import RR1296D4B2ActualProjectionResidue
import RR1296D4B2ActualStartD0Reverse
import RR1296D4B2ActualStartProjNeutral
namespace RR1296D4B2ActualD0GeometryGuard
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6Tag1ProjectionClosure AtlasD6UniversalStart AtlasD6UniversalBank RR1296D4B2ActualProjectionCoprimeNine RR1296D4B2ActualProjectionResidue RR1296D4B2ActualProjGuardUnit
set_option maxHeartbeats 1300000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma D0_geometry_guard (s:Start ℤ)(q:ℕ)[Fact q.Prime](hq:s.q=q)
 (h215:s.raw 215*(lead215 (g4 s one)).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)
 (x:Fin 9→ZMod q)(hx:Function.Injective x)
 (hG:∀j,(pol (Int.castRingHom (ZMod q)) one (g4 s one)).eval (x j)=0)
 (hR:∀j,((pol (Int.castRingHom (ZMod q)) one (bPack s one))^2-
 pol (Int.castRingHom (ZMod q)) one (aPack s one)*pol (Int.castRingHom (ZMod q)) one (cPack s one)).eval (x j)≠0):
 ((proj s one).num:ZMod q)≠0:=by
 let φ:=Int.castRingHom (ZMod q)
 let D:=pol φ one (D0Tape one s.raw s.q (g4 s one))
 let R:=(pol φ one (bPack s one))^2-pol φ one (aPack s one)*pol φ one (cPack s one)
 obtain ⟨hm,hn,_⟩:=D0Tape_spec φ one s.raw s.q (g4 s one)
 have H:D=C (value φ one (g4 s one 9))⁻¹*pol φ one (g4 s one):=by
  unfold D
  rw [hq]
  apply actual_D0_modq q s.raw (g4 s one)
  · simpa only [←hq] using h215
  · simpa only [←hq] using h217
 have hDr:∀j,D.eval (x j)=0:=by
  intro j
  rw [H,eval_mul,hG j,mul_zero]
 exact actual_proj_guard_unit s q (coprime_nine_of_eval R D hm hn x hx hDr hR)
#print axioms D0_geometry_guard
end RR1296D4B2ActualD0GeometryGuard

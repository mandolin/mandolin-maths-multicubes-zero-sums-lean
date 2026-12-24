import RR1296D4B2ActualSupportFromTapes
import RR1296D4B2ActualProjRawLocality
import D6Tag1ProjectionClosure
namespace RR1296D4B2ActualProjGuardUnit
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6LiteralAdjMV D6Tag1ProjectionClosure AtlasD6UniversalStart AtlasD6UniversalBank RR1296D4B2ActualSupportFromTapes
set_option maxHeartbeats 1000000
lemma actual_proj_guard_unit (s:Start ℤ)(q:ℕ)[Fact q.Prime]
 (hc:IsCoprime ((pol (Int.castRingHom (ZMod q)) (fun _=>1) (bPack s (fun _=>1)))^2-
 pol (Int.castRingHom (ZMod q)) (fun _=>1) (aPack s (fun _=>1))*pol (Int.castRingHom (ZMod q)) (fun _=>1) (cPack s (fun _=>1)))
 (pol (Int.castRingHom (ZMod q)) (fun _=>1) (D0Tape (fun _=>1) s.raw s.q (g4 s (fun _=>1))))):
 ((proj s (fun _=>1)).num:ZMod q)≠0:=by
 let φ:=Int.castRingHom (ZMod q)
 let d:Fin 364→ℤ:=fun _=>1
 let D:=D0Tape d s.raw s.q (g4 s d)
 let H:=projectionR d (aPack s d) (bPack s d) (cPack s d)
 obtain ⟨hm,hn,_⟩:=D0Tape_spec φ d s.raw s.q (g4 s d)
 have HH:pol φ d H=(pol φ d (bPack s d))^2-pol φ d (aPack s d)*pol φ d (cPack s d):=
   tag1_projectionR_tape φ d (fun _=>by simp [φ,d]) _ _ _
 have Hc:IsCoprime (pol φ d H) (pol φ d D):=by rw [HH];exact hc
 exact support_from_tapes q 8 _ _ D H hm hn (by decide) Hc
#print axioms actual_proj_guard_unit
end RR1296D4B2ActualProjGuardUnit

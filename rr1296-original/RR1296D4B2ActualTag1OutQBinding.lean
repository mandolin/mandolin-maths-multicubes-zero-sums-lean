import RR1296D4B2ActualStartTerminal
namespace RR1296D4B2ActualTag1OutQBinding
open AtlasD6UniversalStart AtlasD6UniversalStage AtlasD6ActualFinalPoly AtlasD6ActualIntegerAllInputs AtlasD6FinalNormalMap
set_option maxHeartbeats 1000000
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_outQ_binding (s:Start ℤ)(raw:Fin 364→ℤ)(hs:mapStart φ s=Qstart raw):
 tupleMap φ (out s)=outQ raw:=by rw [map_out,hs,actualOut_same]
lemma actual_outQ_original (s:Start ℤ)(raw:Fin 364→ℤ)(hs:mapStart φ s=Qstart raw)
 (n H S Z:ℤ)(hN:(out s).1=n)(hH:(out s).2.1=H)(hS:(out s).2.2.1=S)(hZ:(out s).2.2.2.1=Z):
 (outQ raw).1=(n:ℚ) ∧ (outQ raw).2.1=(H:ℚ) ∧ (outQ raw).2.2.1=(S:ℚ) ∧ (outQ raw).2.2.2.1=(Z:ℚ):=by
 rw [←actual_outQ_binding s raw hs]
 exact ⟨congrArg φ hN,congrArg φ hH,congrArg φ hS,congrArg φ hZ⟩
#print axioms actual_outQ_original
end RR1296D4B2ActualTag1OutQBinding

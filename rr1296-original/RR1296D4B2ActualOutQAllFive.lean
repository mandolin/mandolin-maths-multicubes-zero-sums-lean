import RR1296D4B2ActualTag1OutQBinding
import D6CleanTag1AllInputs
namespace RR1296D4B2ActualOutQAllFive
open AtlasD6ActualFinalPoly AtlasD6ActualTag1Unguarded
lemma actual_outQ_E_exact (v:Fin 364→ℤ)(n H S Z E:ℤ)(hn:n≠0)
 (hN:(outQ v).1=(n:ℚ))(hH:(outQ v).2.1=(H:ℚ))(hS:(outQ v).2.2.1=(S:ℚ))(hZ:(outQ v).2.2.2.1=(Z:ℚ))
 (hE:4*Z^3-S^6+H^6=n*E):
 (outQ v).2.2.2.2=(E:ℚ):=by
 have T:=tag1_all_inputs v
 rw [hN,hH,hS,hZ] at T
 have HH:(4:ℚ)*(Z:ℚ)^3-(S:ℚ)^6+(H:ℚ)^6=(n:ℚ)*(E:ℚ):=by exact_mod_cast hE
 apply mul_left_cancel₀ (by exact_mod_cast hn : (n:ℚ)≠0)
 exact T.symm.trans HH
#print axioms actual_outQ_E_exact
end RR1296D4B2ActualOutQAllFive

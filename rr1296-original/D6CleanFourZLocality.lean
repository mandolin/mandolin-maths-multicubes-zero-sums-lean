import D6CleanAdjLocality
namespace AtlasD6FourZLocality
open AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6FourDLocality D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6Tag1ActualUpperPorts D6ActualMovingRest D6ActualMovingTwo D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma projectX_local (raw:Fin 364→A)(q:A)(j:Fin 4)(X Z:PT)(hX:DenSupport Early X)(hZ:DenSupport Early Z):
 Local Early (fun d=>(projectXY d raw q j Z X false).1) := by
 have hx:Local Early (fun _=>X):=⟨fun _=>hX,fun _ _ _=>rfl⟩
 have h:Early (cRead j):=by change 145+6*j.val<207;have :=j.isLt;omega
 exact (center_local (cRead j) h q (raw (cRead j)) (raw (cNext j)) (raw (rxRead j))
 (fun d=>xyStart d raw j Z X) (mul_local (projInv_local raw j Z hZ) hx)).1
lemma y3_local (raw:Fin 364→A)(q:A)(Y:(Fin 364→A)→PT)(hY:Local Early Y):Local Early (fun d=>(y3Inv d raw q (Y d)).1) :=
 (inverse_local 171 (by change 171<207;decide) (raw 171) (raw 172) (fun d=>pAdd d (Y d) (pConst 2)) (add_local hY (const_local Early 2))).1
lemma f3_local (raw:Fin 364→A)(q:A)(Y:(Fin 364→A)→PT)(hY:Local Early Y):Local Early (fun d=>(f3Inv d raw q (Y d)).1) :=
 (inverse_local 173 (by change 173<207;decide) (raw 173) (raw 174) _ (add_local (const_local Early 1) (neg_local (mul_local (const_local Early 4) (y3_local raw q Y hY))))).1
theorem fourZ_local (raw:Fin 364→A)(q:A)(P:FourLowerPorts A)
 (hX:∀j,DenSupport Early (P.x j))(hY:∀j,DenSupport Early (P.y j))(hZ:∀j,DenSupport Early (P.z j))(j:Fin 4)(k:Fin (width j)):
 Local Early (fun d=>fourStageZ d raw q P j k) := by
 let X:=fun (j:Fin 4) d=>(projectXY d raw q j (P.z j) (P.x j) false).1
 let Y:=fun (j:Fin 4) d=>(projectXY d raw q j (P.z j) (P.y j) true).1
 have hx:∀j,Local Early (X j):=fun j=>projectX_local raw q j _ _ (hX j) (hZ j)
 have hy:∀j,Local Early (Y j):=fun j=>projectY_local raw q j _ _ (hY j) (hZ j)
 have hb:Local Early (fun d=>(x2Inv d raw q (X 2 d)).1):=(inverse_local 169 (by change 169<207;decide) (raw 169) (raw 170) (X 2) (hx 2)).1
 fin_cases j
 · fin_cases k
   · exact mul_local (const_local Early 32) (hx 0)
   · exact const_local Early 0
   · exact const_local Early 0
 · fin_cases k
   · exact const_local Early 0
   · exact const_local Early 0
   · exact mul_local (const_local Early (-8)) (hx 1)
 · fin_cases k
   · exact const_local Early 0
   · exact mul_local (mul_local (const_local Early 8) hb) (hy 2)
   · exact const_local Early 0
   · exact const_local Early 0
   · exact hb
   · exact const_local Early 0
 · fin_cases k
   · exact const_local Early 0
   · exact const_local Early 0
   · exact const_local Early 0
   · exact const_local Early 0
   · exact mul_local (mul_local (mul_local (const_local Early (-2)) (hx 3)) (y3_local raw q (Y 3) (hy 3))) (f3_local raw q (Y 3) (hy 3))
   · exact const_local Early 0
#print axioms fourZ_local
end AtlasD6FourZLocality
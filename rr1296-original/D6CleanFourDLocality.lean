import D6CleanPrimitiveLocality
namespace AtlasD6FourDLocality
open AtlasD6PortLocality AtlasD6PrimitiveLocality D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6Tag1ActualUpperPorts D6ActualVmat D6ActualProjectedTagOne
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
def Early (i:Fin 364):Prop:=i.val<207
lemma projInv_local (raw:Fin 364→A)(j:Fin 4)(Z:PT)(hZ:DenSupport Early Z):
 Local Early (fun d=>(projInv d raw j Z).1) := by
 have hz:Local Early (fun _=>Z):=⟨fun _=>hZ,fun _ _ _=>rfl⟩
 have h:Early (iRead j):=by change 143+6*j.val<207;have :=j.isLt;omega
 exact (inverse_local (iRead j) h (raw (iRead j)) (raw (iNext j)) (fun d=>zInput j Z) (mul_local (const_local _ (band j:A)) hz)).1
lemma projectY_local (raw:Fin 364→A)(q:A)(j:Fin 4)(Y Z:PT)(hY:DenSupport Early Y)(hZ:DenSupport Early Z):
 Local Early (fun d=>(projectXY d raw q j Z Y true).1) := by
 have hy:Local Early (fun _=>Y):=⟨fun _=>hY,fun _ _ _=>rfl⟩
 have h:Early (cRead j):=by change 145+6*j.val<207;have :=j.isLt;omega
 exact (center_local (cRead j) h q (raw (cRead j)) (raw (cNext j)) (raw (ryRead j))
 (fun d=>xyStart d raw j Z Y) (mul_local (projInv_local raw j Z hZ) hy)).1
lemma dt0_local (Y:(Fin 364→A)→PT)(h:Local Early Y)(k:Fin 4):Local Early (fun d=>dt0 (Y d) k) := by
 fin_cases k
 · exact mul_local (const_local Early 8) h
 · exact const_local Early 0
 · exact const_local Early 0
 · exact const_local Early 1
lemma dt1_local (raw:Fin 364→A)(q:A)(Y:(Fin 364→A)→PT)(h:Local Early Y)(k:Fin 4):Local Early (fun d=>dt1 d raw q (Y d) k) := by
 fin_cases k
 · exact mul_local (const_local Early 8) (inverse_local 167 (by change 167<207;decide) (raw 167) (raw 168) Y h).1
 · exact const_local Early 0
 · exact const_local Early 0
 · exact const_local Early 1
lemma dt2_local (Y:(Fin 364→A)→PT)(h:Local Early Y)(k:Fin 7):Local Early (fun d=>dt2 (Y d) k) := by
 fin_cases k
 · exact const_local Early 64
 · exact const_local Early 0
 · exact const_local Early 0
 · exact mul_local (const_local Early 16) h
 · exact const_local Early 0
 · exact const_local Early 0
 · exact const_local Early 1
lemma dt3_local (raw:Fin 364→A)(q:A)(Y:(Fin 364→A)→PT)(h:Local Early Y)(k:Fin 7):Local Early (fun d=>dt3 d raw q (Y d) k) := by
 fin_cases k
 · exact mul_local (const_local Early (-64)) (add_local (const_local Early 1)
    (neg_local (mul_local (const_local Early 4) (inverse_local 171 (by change 171<207;decide) (raw 171) (raw 172)
       (fun d=>pAdd d (Y d) (pConst 2)) (add_local h (const_local Early 2))).1)))
 · exact const_local Early 0
 · exact const_local Early 0
 · exact const_local Early 0
 · exact const_local Early 0
 · exact const_local Early 0
 · exact const_local Early 1
theorem fourD_local (raw:Fin 364→A)(q:A)(P:FourLowerPorts A)
 (hY:∀j,DenSupport Early (P.y j))(hZ:∀j,DenSupport Early (P.z j))(j:Fin 4)(k:Fin (width j+1)):
 Local Early (fun d=>fourStageD d raw q P j k) := by
 fin_cases j
 · exact dt0_local _ (projectY_local raw q 0 _ _ (hY 0) (hZ 0)) k
 · exact dt1_local raw q _ (projectY_local raw q 1 _ _ (hY 1) (hZ 1)) k
 · exact dt2_local _ (projectY_local raw q 2 _ _ (hY 2) (hZ 2)) k
 · exact dt3_local raw q _ (projectY_local raw q 3 _ _ (hY 3) (hZ 3)) k
#print axioms fourD_local
end AtlasD6FourDLocality
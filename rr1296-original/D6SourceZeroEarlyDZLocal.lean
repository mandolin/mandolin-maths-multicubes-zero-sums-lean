import D6CleanFourZLocality
namespace AtlasD6ZeroEarly
open D6ActualMovingRest D6ActualMovingTwo D6PhysicalActualELiteral AtlasD6PortLocality AtlasD6PrimitiveLocality D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6Tag1ActualUpperPorts D6ActualVmat D6ActualProjectedTagOne
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
abbrev ZeroEarly (i : Fin 364) : Prop := 143 ≤ i.val ∧ i.val < 207
lemma projInv_local (raw:Fin 364→A)(j:Fin 4)(Z:PT)(hZ:DenSupport ZeroEarly Z):
 Local ZeroEarly (fun d=>(projInv d raw j Z).1) := by
 have hz:Local ZeroEarly (fun _=>Z):=⟨fun _=>hZ,fun _ _ _=>rfl⟩
 have h:ZeroEarly (iRead j):=by change 143≤143+6*j.val ∧ 143+6*j.val<207;have :=j.isLt;omega
 exact (inverse_local (iRead j) h (raw (iRead j)) (raw (iNext j)) (fun d=>zInput j Z) (mul_local (const_local _ (band j:A)) hz)).1
lemma projectY_local (raw:Fin 364→A)(q:A)(j:Fin 4)(Y Z:PT)(hY:DenSupport ZeroEarly Y)(hZ:DenSupport ZeroEarly Z):
 Local ZeroEarly (fun d=>(projectXY d raw q j Z Y true).1) := by
 have hy:Local ZeroEarly (fun _=>Y):=⟨fun _=>hY,fun _ _ _=>rfl⟩
 have h:ZeroEarly (cRead j):=by change 143≤145+6*j.val ∧ 145+6*j.val<207;have :=j.isLt;omega
 exact (center_local (cRead j) h q (raw (cRead j)) (raw (cNext j)) (raw (ryRead j))
 (fun d=>xyStart d raw j Z Y) (mul_local (projInv_local raw j Z hZ) hy)).1
lemma dt0_local (Y:(Fin 364→A)→PT)(h:Local ZeroEarly Y)(k:Fin 4):Local ZeroEarly (fun d=>dt0 (Y d) k) := by
 fin_cases k
 · exact mul_local (const_local ZeroEarly 8) h
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 1
lemma dt1_local (raw:Fin 364→A)(q:A)(Y:(Fin 364→A)→PT)(h:Local ZeroEarly Y)(k:Fin 4):Local ZeroEarly (fun d=>dt1 d raw q (Y d) k) := by
 fin_cases k
 · exact mul_local (const_local ZeroEarly 8) (inverse_local 167 (by decide) (raw 167) (raw 168) Y h).1
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 1
lemma dt2_local (Y:(Fin 364→A)→PT)(h:Local ZeroEarly Y)(k:Fin 7):Local ZeroEarly (fun d=>dt2 (Y d) k) := by
 fin_cases k
 · exact const_local ZeroEarly 64
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 0
 · exact mul_local (const_local ZeroEarly 16) h
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 1
lemma dt3_local (raw:Fin 364→A)(q:A)(Y:(Fin 364→A)→PT)(h:Local ZeroEarly Y)(k:Fin 7):Local ZeroEarly (fun d=>dt3 d raw q (Y d) k) := by
 fin_cases k
 · exact mul_local (const_local ZeroEarly (-64)) (add_local (const_local ZeroEarly 1)
    (neg_local (mul_local (const_local ZeroEarly 4) (inverse_local 171 (by decide) (raw 171) (raw 172)
       (fun d=>pAdd d (Y d) (pConst 2)) (add_local h (const_local ZeroEarly 2))).1)))
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 0
 · exact const_local ZeroEarly 1
theorem fourD_local (raw:Fin 364→A)(q:A)(P:FourLowerPorts A)
 (hY:∀j,DenSupport ZeroEarly (P.y j))(hZ:∀j,DenSupport ZeroEarly (P.z j))(j:Fin 4)(k:Fin (width j+1)):
 Local ZeroEarly (fun d=>fourStageD d raw q P j k) := by
 fin_cases j
 · exact dt0_local _ (projectY_local raw q 0 _ _ (hY 0) (hZ 0)) k
 · exact dt1_local raw q _ (projectY_local raw q 1 _ _ (hY 1) (hZ 1)) k
 · exact dt2_local _ (projectY_local raw q 2 _ _ (hY 2) (hZ 2)) k
 · exact dt3_local raw q _ (projectY_local raw q 3 _ _ (hY 3) (hZ 3)) k
#print axioms fourD_local

lemma projectX_local (raw:Fin 364→A)(q:A)(j:Fin 4)(X Z:PT)(hX:DenSupport ZeroEarly X)(hZ:DenSupport ZeroEarly Z):
 Local ZeroEarly (fun d=>(projectXY d raw q j Z X false).1) := by
 have hx:Local ZeroEarly (fun _=>X):=⟨fun _=>hX,fun _ _ _=>rfl⟩
 have h:ZeroEarly (cRead j):=by change 143≤145+6*j.val ∧ 145+6*j.val<207;have :=j.isLt;omega
 exact (center_local (cRead j) h q (raw (cRead j)) (raw (cNext j)) (raw (rxRead j))
 (fun d=>xyStart d raw j Z X) (mul_local (projInv_local raw j Z hZ) hx)).1
lemma y3_local (raw:Fin 364→A)(q:A)(Y:(Fin 364→A)→PT)(hY:Local ZeroEarly Y):Local ZeroEarly (fun d=>(y3Inv d raw q (Y d)).1) :=
 (inverse_local 171 (by decide) (raw 171) (raw 172) (fun d=>pAdd d (Y d) (pConst 2)) (add_local hY (const_local ZeroEarly 2))).1
lemma f3_local (raw:Fin 364→A)(q:A)(Y:(Fin 364→A)→PT)(hY:Local ZeroEarly Y):Local ZeroEarly (fun d=>(f3Inv d raw q (Y d)).1) :=
 (inverse_local 173 (by decide) (raw 173) (raw 174) _ (add_local (const_local ZeroEarly 1) (neg_local (mul_local (const_local ZeroEarly 4) (y3_local raw q Y hY))))).1
theorem fourZ_local (raw:Fin 364→A)(q:A)(P:FourLowerPorts A)
 (hX:∀j,DenSupport ZeroEarly (P.x j))(hY:∀j,DenSupport ZeroEarly (P.y j))(hZ:∀j,DenSupport ZeroEarly (P.z j))(j:Fin 4)(k:Fin (width j)):
 Local ZeroEarly (fun d=>fourStageZ d raw q P j k) := by
 let X:=fun (j:Fin 4) d=>(projectXY d raw q j (P.z j) (P.x j) false).1
 let Y:=fun (j:Fin 4) d=>(projectXY d raw q j (P.z j) (P.y j) true).1
 have hx:∀j,Local ZeroEarly (X j):=fun j=>projectX_local raw q j _ _ (hX j) (hZ j)
 have hy:∀j,Local ZeroEarly (Y j):=fun j=>projectY_local raw q j _ _ (hY j) (hZ j)
 have hb:Local ZeroEarly (fun d=>(x2Inv d raw q (X 2 d)).1):=(inverse_local 169 (by decide) (raw 169) (raw 170) (X 2) (hx 2)).1
 fin_cases j
 · fin_cases k
   · exact mul_local (const_local ZeroEarly 32) (hx 0)
   · exact const_local ZeroEarly 0
   · exact const_local ZeroEarly 0
 · fin_cases k
   · exact const_local ZeroEarly 0
   · exact const_local ZeroEarly 0
   · exact mul_local (const_local ZeroEarly (-8)) (hx 1)
 · fin_cases k
   · exact const_local ZeroEarly 0
   · exact mul_local (mul_local (const_local ZeroEarly 8) hb) (hy 2)
   · exact const_local ZeroEarly 0
   · exact const_local ZeroEarly 0
   · exact hb
   · exact const_local ZeroEarly 0
 · fin_cases k
   · exact const_local ZeroEarly 0
   · exact const_local ZeroEarly 0
   · exact const_local ZeroEarly 0
   · exact const_local ZeroEarly 0
   · exact mul_local (mul_local (mul_local (const_local ZeroEarly (-2)) (hx 3)) (y3_local raw q (Y 3) (hy 3))) (f3_local raw q (Y 3) (hy 3))
   · exact const_local ZeroEarly 0
#print axioms fourZ_local
end AtlasD6ZeroEarly

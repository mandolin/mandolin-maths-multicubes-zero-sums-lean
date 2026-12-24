import RR1296D4B2ActualEarlyMovingInverses
namespace RR1296D4B2ActualEarlyGeometryDZ
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6PhysicalMovingInputs D6Tag1ActualUpperPorts D6Tag1ActualProjective D6ActualVmat AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerBank RR1296D4B2ActualFourStageDField RR1296D4B2ActualFourStageZField RR1296D4B2ActualEarlyMovingInverses
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
noncomputable def geometryD {K:Type*}[Field K](y:Fin 4→K)(j:Fin 4):K[X]:=
 if j.val=0 then X^3+C (8*y 0)
 else if j.val=1 then X^3+C (8*(y 1)⁻¹)
 else if j.val=2 then X^6+C (16*y 2)*X^3+64
 else X^6-C (64*(1-4*(y 3+2)⁻¹))
noncomputable def geometryZ {K:Type*}[Field K](x y:Fin 4→K)(j:Fin 4):K[X]:=
 if j.val=0 then C (32*x 0)
 else if j.val=1 then C (-8*x 1)*X^2
 else if j.val=2 then C (x 2)⁻¹*X*(C (8*y 2)+X^3)
 else C (-2*x 3*(y 3+2)⁻¹*(1-4*(y 3+2)⁻¹)⁻¹)*X^4
lemma actual_early_DZ_geometry (p:ℕ)[Fact p.Prime](s:Start ℤ)(hqs:s.q=p)(hs:mapStart (Int.castRingHom ℚ) s=Qstart s.raw)
 (hLower:lower one s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one)
 (x y:Fin 4→ZMod p)
 (hx:∀j,((projective one s.raw s.q j (s.pts.x j) (s.pts.y j) (s.pts.z j) (s.pts.E j)).1.num:ZMod p)=x j)
 (hy:∀j,((projective one s.raw s.q j (s.pts.x j) (s.pts.y j) (s.pts.z j) (s.pts.E j)).2.1.num:ZMod p)=y j):
 let φ:=Int.castRingHom (ZMod p)
 (∀j,pol φ one (fourStageD one s.raw s.q s.pts j)=geometryD y j)∧
 (∀j,pol φ one (fourStageZ one s.raw s.q s.pts j)=geometryZ x y j):=by
 dsimp only
 let φ:=Int.castRingHom (ZMod p)
 let U:=fun j=>projective one s.raw s.q j (s.pts.x j) (s.pts.y j) (s.pts.z j) (s.pts.E j)
 have h1:∀i:Fin 364,φ (one i)≠0:=by simp [φ]
 have E (a:Port (Fin 364) ℤ):value φ one a=(a.num:ZMod p):=by simp [value,m,φ]
 have HX(j:Fin 4):value φ one (U j).1=x j:=(E _).trans (hx j)
 have HY(j:Fin 4):value φ one (U j).2.1=y j:=(E _).trans (hy j)
 obtain ⟨H1,H2,H3,H4,H5⟩:=actual_early_moving_inverses p s hqs hs hLower
 change value φ one (y1Inv one s.raw s.q (U 1).2.1).1=(value φ one (U 1).2.1)⁻¹ at H1
 change value φ one (x2Inv one s.raw s.q (U 2).1).1=(value φ one (U 2).1)⁻¹ at H2
 change value φ one (y3Inv one s.raw s.q (U 3).2.1).1=(value φ one (U 3).2.1+2)⁻¹ at H3
 change value φ one (f3Value one s.raw s.q (U 3).2.1)=1-4*(value φ one (U 3).2.1+2)⁻¹ at H4
 change value φ one (f3Inv one s.raw s.q (U 3).2.1).1=(1-4*(value φ one (U 3).2.1+2)⁻¹)⁻¹ at H5
 rw [HY] at H1 H3 H4 H5
 rw [HX] at H2
 refine ⟨?_,?_⟩
 · intro j
   have HD:=actual_fourStageD_field φ one s.raw s.q s.pts j
   change pol φ one (fourStageD one s.raw s.q s.pts j)=movingDmath φ one s.raw s.q (U 0).2.1 (U 1).2.1 (U 2).2.1 (U 3).2.1 j at HD
   rw [HD]
   fin_cases j <;> simp [geometryD,movingDmath,HY,H1,H4]
 · obtain ⟨Z0,Z1,Z2,Z3⟩:=actual_fourStageZ_field φ one s.raw h1 s.q s.pts
   intro j
   fin_cases j
   · change pol φ one (fourStageZ one s.raw s.q s.pts 0)=C (32*x 0)
     change pol φ one (fourStageZ one s.raw s.q s.pts 0)=C (32*value φ one (U 0).1) at Z0
     rwa [HX] at Z0
   · change pol φ one (fourStageZ one s.raw s.q s.pts 1)=C (-8*x 1)*X^2
     change pol φ one (fourStageZ one s.raw s.q s.pts 1)=C (-8*value φ one (U 1).1)*X^2 at Z1
     rwa [HX] at Z1
   · change pol φ one (fourStageZ one s.raw s.q s.pts 2)=C (x 2)⁻¹*X*(C (8*y 2)+X^3)
     change pol φ one (fourStageZ one s.raw s.q s.pts 2)=C (value φ one (x2Inv one s.raw s.q (U 2).1).1)*X*(C (8*value φ one (U 2).2.1)+X^3) at Z2
     rwa [H2,HY] at Z2
   · change pol φ one (fourStageZ one s.raw s.q s.pts 3)=C (-2*x 3*(y 3+2)⁻¹*(1-4*(y 3+2)⁻¹)⁻¹)*X^4
     change pol φ one (fourStageZ one s.raw s.q s.pts 3)=C (-2*value φ one (U 3).1*value φ one (y3Inv one s.raw s.q (U 3).2.1).1*value φ one (f3Inv one s.raw s.q (U 3).2.1).1)*X^4 at Z3
     rwa [HX,H3,H5] at Z3
#print axioms actual_early_DZ_geometry
end RR1296D4B2ActualEarlyGeometryDZ

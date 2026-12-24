import RR1296D4B2ActualEarlyGeometryDZ
namespace RR1296D4B2ActualGeometryPhysicalMatrix
open Matrix Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualProjective D6Tag1ActualBasisPort D6Tag1ActualBasis D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral D6PhysicalMovingInputs GammaActualFixedBasis AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerBank RR1296D4B2ActualProjectedKernelRawReverse RR1296D4B2ActualProjectedFieldFull RR1296D4B2ActualEarlyGeometryDZ
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma geometryD_monic_degree {K:Type*}[Field K](y:Fin 4→K)(j:Fin 4):
 (geometryD y j).Monic ∧ (geometryD y j).natDegree=width j:=by
 fin_cases j
 · change (X^3+C (8*y 0)).Monic ∧ (X^3+C (8*y 0)).natDegree=3
   exact monic_lead_shape _ 3 (degree_C_le.trans_lt (by decide))
 · change (X^3+C (8*(y 1)⁻¹)).Monic ∧ (X^3+C (8*(y 1)⁻¹)).natDegree=3
   exact monic_lead_shape _ 3 (degree_C_le.trans_lt (by decide))
 · let r:K[X]:=C (16*y 2)*X^3+64
   have hr:r.degree < ↑(6:ℕ):=by
    rw [degree_lt_iff_coeff_zero]
    intro n hn
    have h0:n≠0:=by omega
    have h3:3≠n:=by omega
    change ((C (16*y 2)*X^3+C 64):K[X]).coeff n=0
    rw [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    simp [h0,h3,Ne.symm h3]
   change (X^6+C (16*y 2)*X^3+64).Monic ∧ (X^6+C (16*y 2)*X^3+64).natDegree=6
   simpa only [r,add_assoc] using monic_lead_shape r 6 hr
 · change (X^6-C (64*(1-4*(y 3+2)⁻¹))).Monic ∧ (X^6-C (64*(1-4*(y 3+2)⁻¹))).natDegree=6
   rw [sub_eq_add_neg,←map_neg]
   exact monic_lead_shape _ 6 (degree_C_le.trans_lt (by decide))
noncomputable def geometryV {K:Type*}[Field K](u0 i0:K)(x y:Fin 4→K):Matrix (Fin 18) (Fin 24) K:=
 physical (geometryD y) (geometryZ x y) (fun j=>(geometryD_monic_degree y j).2)
 (fun j=>((tag1m j).1,(tag1m j).2.val)) (fixedEval u0 i0 sourceBasis)
lemma physical_congr_D {K:Type*}[Field K](D E Z:Fin 4→K[X])(h:D=E)
 (hn:∀j,(D j).natDegree=width j)(hn':∀j,(E j).natDegree=width j)
 (m:Fin 30→Nat×Nat)(B:Matrix (Fin 30) (Fin 24) K):
 physical D Z hn m B=physical E Z hn' m B:=by subst E;rfl
lemma actual_early_geometryV (p:ℕ)[Fact p.Prime](s:Start ℤ)(hqs:s.q=p)(hs:mapStart (Int.castRingHom ℚ) s=Qstart s.raw)
 (hLower:lower one s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one)
 (u0 i0:ZMod p)(hu:((u s one).num:ZMod p)=u0)(hi:((ii s one).num:ZMod p)=i0)
 (x y:Fin 4→ZMod p)
 (hx:∀j,((projective one s.raw s.q j (s.pts.x j) (s.pts.y j) (s.pts.z j) (s.pts.E j)).1.num:ZMod p)=x j)
 (hy:∀j,((projective one s.raw s.q j (s.pts.x j) (s.pts.y j) (s.pts.z j) (s.pts.E j)).2.1.num:ZMod p)=y j):
 (actualV one s.raw s.q s.pts (u s one) (ii s one)).map (fun a=>(a.num:ZMod p))=geometryV u0 i0 x y:=by
 obtain ⟨HD,HZ⟩:=actual_early_DZ_geometry p s hqs hs hLower x y hx hy
 have HV:=actual_projected_field_full p s.raw s.q s.pts (u s one) (ii s one)
 dsimp only at HV
 rw [HV,hu,hi]
 unfold geometryV
 have ED:(fun j=>pol (Int.castRingHom (ZMod p)) one (fourStageD one s.raw s.q s.pts j))=geometryD y:=funext HD
 have EZ:(fun j=>pol (Int.castRingHom (ZMod p)) one (fourStageZ one s.raw s.q s.pts j))=geometryZ x y:=funext HZ
 rw [EZ]
 exact physical_congr_D _ _ _ ED _ _ _ _
#print axioms actual_early_geometryV
end RR1296D4B2ActualGeometryPhysicalMatrix


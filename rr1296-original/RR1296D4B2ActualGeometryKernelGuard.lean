import RR1296D4B2ActualGeometryPhysicalMatrix
namespace RR1296D4B2ActualGeometryKernelGuard
open Matrix D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne AtlasD6UniversalStart AtlasD6UniversalBank RR1296D4B2ActualProjectedKernelRawReverse RR1296D4B2ActualGeometryPhysicalMatrix
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_geometry_kernel_guard (p:ℕ)[Fact p.Prime](s:Start ℤ)(u0 i0:ZMod p)(x y:Fin 4→ZMod p)
 (HV:(actualV one s.raw s.q s.pts (u s one) (ii s one)).map (fun a=>(a.num:ZMod p))=geometryV u0 i0 x y)
 (cL:Fin 18→ℤ)(cR:Fin 6→ℤ)
 (hdet:(left18 (geometryV u0 i0 x y)).det≠0)
 (hker:left18 (geometryV u0 i0 x y)*ᵥ(fun j=>(cL j:ZMod p))+
 right6 (geometryV u0 i0 x y)*ᵥ(fun j=>(cR j:ZMod p))=0):
 (((projectedLeft (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun p=>p.num)).det:ZMod p)≠0 ∧
 (Int.castRingHom (ZMod p)).mapMatrix ((projectedLeft (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun p=>p.num))*ᵥ(fun j=>(cL j:ZMod p))+
 ((projectedRight (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun r=>(r.num:ZMod p)))*ᵥ(fun j=>(cR j:ZMod p))=0:=by
 let V:=actualV one s.raw s.q s.pts (u s one) (ii s one)
 have HL:(Int.castRingHom (ZMod p)).mapMatrix ((projectedLeft V).map (fun a=>a.num))=left18 (geometryV u0 i0 x y):=by
  rw [←HV];ext a b;rfl
 have HR:(projectedRight V).map (fun a=>(a.num:ZMod p))=right6 (geometryV u0 i0 x y):=by
  rw [←HV];ext a b;rfl
 change (((projectedLeft V).map (fun a=>a.num)).det:ZMod p)≠0 ∧ _
 constructor
 · have HH:=congrArg Matrix.det HL
   rw [←RingHom.map_det] at HH
   change (Int.castRingHom (ZMod p)) ((projectedLeft V).map (fun a=>a.num)).det≠0
   rw [HH]
   exact hdet
 · rwa [HL,HR]
#print axioms actual_geometry_kernel_guard
end RR1296D4B2ActualGeometryKernelGuard




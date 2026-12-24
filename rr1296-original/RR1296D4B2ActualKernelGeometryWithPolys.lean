import RR1296D4B2ActualKernelPhysicalPolys
namespace RR1296D4B2ActualKernelGeometryWithPolys
open Matrix Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6Tag1ActualBasis D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral D6LiteralTapes GammaActualFixedBasis AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerBank RR1296D4B2ActualStartKernelGeometry RR1296D4B2ActualProjectedKernelRawReverse RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualKernelPhysicalPolys
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_kernel_geometry_polys (p:ℕ)[Fact p.Prime](s:Start ℤ)(hqs:s.q=p)(hs:mapStart φ s=Qstart s.raw)
 (h137:s.raw 137*s.b+s.raw 138*s.q=1)(h139:s.raw 139+s.raw 140*s.q=1)
 (hLower:lower one s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one)
 (x:Fin 18→ℤ)(y:Fin 6→ℤ)
 (hdet:(((projectedLeft (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun p=>p.num)).det:ZMod p)≠0)
 (hker:(Int.castRingHom (ZMod p)).mapMatrix ((projectedLeft (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun p=>p.num))*ᵥ(fun j=>(x j:ZMod p))+
 ((projectedRight (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun r=>(r.num:ZMod p)))*ᵥ(fun j=>(y j:ZMod p))=0):
 ∃w:Fin 364→ℤ,(∀k,k.val<175→w k=s.raw k)∧
 let t:Start ℤ:={s with raw:=w}
 let ψ:=Int.castRingHom (ZMod p)
 let c:=fixedStart ((u s one).num:ZMod p) ((ii s one).num:ZMod p) sourceBasis (fun j=>((Sum.elim x y (col.symm j):ℤ):ZMod p))
 mapStart φ t=Qstart w ∧ dbank t one=one ∧
 pol ψ one (aPack t one)=polyOf (fun j:Fin 12=>c ⟨j.val,by omega⟩) ∧
 pol ψ one (bPack t one)=polyOf (fun j:Fin 10=>c ⟨12+j.val,by omega⟩) ∧
 pol ψ one (cPack t one)=polyOf (fun j:Fin 8=>c ⟨22+j.val,by omega⟩):=by
 obtain ⟨w,hp,Hs,HB,Ha⟩:=actual_start_kernel_geometry p s hqs hs h137 h139 hLower x y hdet hker
 obtain ⟨Hu,Hi⟩:=startup_ui_agree175 one s.raw w s.q s.b s.bU s.bI hp
 have Hu':((u {s with raw:=w} one).num:ZMod p)=((u s one).num:ZMod p):=congrArg (fun t=>((t.num:ℤ):ZMod p)) Hu
 have Hi':((ii {s with raw:=w} one).num:ZMod p)=((ii s one).num:ZMod p):=congrArg (fun t=>((t.num:ℤ):ZMod p)) Hi
 obtain ⟨H1,H2,H3⟩:=actual_start_pack_polys p {s with raw:=w} _ _ (fun j=>Sum.elim x y (col.symm j)) Hu' Hi' Ha
 exact ⟨w,hp,Hs,HB,H1,H2,H3⟩
#print axioms actual_start_kernel_geometry_polys
end RR1296D4B2ActualKernelGeometryWithPolys


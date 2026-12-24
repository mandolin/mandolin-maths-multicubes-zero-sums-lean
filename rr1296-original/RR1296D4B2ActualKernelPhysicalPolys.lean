import RR1296D4B2ActualKernelPhysicalSection
namespace RR1296D4B2ActualKernelPhysicalPolys
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualBasisPort D6Tag1ActualBasis AtlasD6UniversalStart AtlasD6UniversalBank GammaActualFixedBasis RR1296D4B2ActualKernelPhysicalSection
set_option maxHeartbeats 800000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_start_pack_polys (p:ℕ)[Fact p.Prime](s:Start ℤ)(u0 i0:ZMod p)(a:Fin 24→ℤ)
 (hu:((u s one).num:ZMod p)=u0)(hi:((ii s one).num:ZMod p)=i0)(ha:∀j,(aa s one j).num=a j):
 let ψ:=Int.castRingHom (ZMod p)
 let c:=fixedStart u0 i0 sourceBasis (fun j=>(a j:ZMod p))
 pol ψ one (aPack s one)=polyOf (fun j:Fin 12=>c ⟨j.val,by omega⟩) ∧
 pol ψ one (bPack s one)=polyOf (fun j:Fin 10=>c ⟨12+j.val,by omega⟩) ∧
 pol ψ one (cPack s one)=polyOf (fun j:Fin 8=>c ⟨22+j.val,by omega⟩):=by
 dsimp only
 obtain ⟨HA,HB,HC⟩:=actual_start_pack_values p s u0 i0 a hu hi ha
 unfold pol
 refine ⟨congrArg polyOf (funext HA),congrArg polyOf (funext HB),congrArg polyOf (funext HC)⟩
#print axioms actual_start_pack_polys
end RR1296D4B2ActualKernelPhysicalPolys

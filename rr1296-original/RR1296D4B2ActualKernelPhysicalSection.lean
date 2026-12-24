import RR1296D4B2ActualFieldBasisRead
import RR1296D4B2ActualStartKernelGeometry
import RR1296D4B2ActualNeutralNormModq
namespace RR1296D4B2ActualKernelPhysicalSection
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualBasisPort AtlasD6UniversalStart AtlasD6UniversalBank GammaActualFixedBasis D6Tag1ActualBasis
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
open D6Tag1CenteredPhysical RR1296D4B2ActualFieldBasisRead
lemma actual_start_pack_values (p:ℕ)[Fact p.Prime](s:Start ℤ)(u0 i0:ZMod p)(a:Fin 24→ℤ)
 (hu:((u s one).num:ZMod p)=u0)(hi:((ii s one).num:ZMod p)=i0)(ha:∀j,(aa s one j).num=a j):
 let ψ:=Int.castRingHom (ZMod p)
 let c:=fixedStart u0 i0 sourceBasis (fun j=>(a j:ZMod p))
 (∀j:Fin 12,value ψ one (aPack s one j)=c ⟨j.val,by omega⟩)∧
 (∀j:Fin 10,value ψ one (bPack s one j)=c ⟨12+j.val,by omega⟩)∧
 (∀j:Fin 8,value ψ one (cPack s one j)=c ⟨22+j.val,by omega⟩):=by
 dsimp only
 let ψ:=Int.castRingHom (ZMod p)
 have h1:∀j:Fin 364,ψ (one j)≠0:=by simp [ψ]
 have H (r:Fin 30):value ψ one (startRead one (u s one) (ii s one) (aa s one) r)=fixedStart u0 i0 sourceBasis (fun j=>(a j:ZMod p)) r:=by
  rw [actual_startRead_value_field ψ one h1]
  have Hu:value ψ one (u s one)=u0:=by simpa [value,m,ψ] using hu
  have Hi:value ψ one (ii s one)=i0:=by simpa [value,m,ψ] using hi
  have Ha:(fun j=>value ψ one (aa s one j))=(fun j=>(a j:ZMod p)):=by
   funext j;simpa [value,m,ψ] using congrArg (fun n:ℤ=>(n:ZMod p)) (ha j)
  rw [Hu,Hi,Ha]
 refine ⟨?_,?_,?_⟩
 · intro j;simpa only [aPack,A_pack] using H ⟨j.val,by omega⟩
 · intro j;simpa only [bPack,B_pack] using H ⟨12+j.val,by omega⟩
 · intro j;simpa only [cPack,C_pack] using H ⟨22+j.val,by omega⟩
#print axioms actual_start_pack_values
end RR1296D4B2ActualKernelPhysicalSection





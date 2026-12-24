import RR1296D4B2ActualStartEarlyGeometry
import RR1296D4B2ActualProjectedKernelRawReverse
import RR1296D4B2ActualStartDbankNeutral
namespace RR1296D4B2ActualStartKernelGeometry
open Matrix D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerBank RR1296D4B2ActualProjectedKernelRawReverse RR1296D4B2ActualStartDbankNeutral RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualStartPreservation
set_option maxHeartbeats 1500000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_kernel_geometry (p:ℕ)[Fact p.Prime](s:Start ℤ)(hqs:s.q=p)(hs:mapStart φ s=Qstart s.raw)
 (h137:s.raw 137*s.b+s.raw 138*s.q=1)(h139:s.raw 139+s.raw 140*s.q=1)
 (hLower:lower one s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one)
 (x:Fin 18→ℤ)(y:Fin 6→ℤ)
 (hdet:(((projectedLeft (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun p=>p.num)).det:ZMod p)≠0)
 (hker:(Int.castRingHom (ZMod p)).mapMatrix ((projectedLeft (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun p=>p.num))*ᵥ(fun j=>(x j:ZMod p))+
 ((projectedRight (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun r=>(r.num:ZMod p)))*ᵥ(fun j=>(y j:ZMod p))=0):
 ∃w:Fin 364→ℤ,(∀k,k.val<175→w k=s.raw k) ∧
 (let t:Start ℤ:={s with raw:=w}
 mapStart φ t=Qstart w ∧ dbank t one=one ∧
 ∀j:Fin 24,(aa t one j).num=Sum.elim x y (col.symm j)):=by
 rw [hqs] at hdet hker
 obtain ⟨w,hp,h181,HA⟩:=actual_projected_kernel_reverse s.raw p s.pts (u s one) (ii s one) x y hdet hker
 have H181:w 181+w 182*s.q=1:=by rwa [hqs]
 have HD:=actual_start_dbank_neutral s w hp h137 h139 H181 hLower
 have Hs:=Start_update_prefix137 s w hs (fun k hk=>hp k (by omega))
 refine ⟨w,hp,Hs,HD,?_⟩
 intro j
 obtain ⟨HU,HI⟩:=startup_ui_agree175 one s.raw w s.q s.b s.bU s.bI hp
 change ((realFourCoeffs one w s.q s.pts (u {s with raw:=w} one) (ii {s with raw:=w} one)).aa j).num=_
 change u {s with raw:=w} one=u s one at HU
 change ii {s with raw:=w} one=ii s one at HI
 rw [HU,HI,hqs]
 exact HA j
#print axioms actual_start_kernel_geometry
end RR1296D4B2ActualStartKernelGeometry

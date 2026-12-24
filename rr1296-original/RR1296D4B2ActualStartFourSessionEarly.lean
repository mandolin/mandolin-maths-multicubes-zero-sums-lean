import RR1296D4B2ActualStartPointLaws
import RR1296D4B2ActualStartDbankNeutral
namespace RR1296D4B2ActualStartFourSessionEarly
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualProjective AtlasD6UniversalStart AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerBank RR1296D4B2ActualStartSourceLaws RR1296D4B2ActualStartPointLaws
set_option maxHeartbeats 1600000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_start_four_session_early {K:Type*}[Field K](ψ:ℤ→+*K)(s:Start ℤ)(hs:mapStart (Int.castRingHom ℚ) s=Qstart s.raw)(hB:lower one s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one):
 FourLowerSession ψ one s.raw s.q s.pts:=by
 obtain ⟨hx,hy,hz,he⟩:=actual_start_points_const s hs
 let base:=one
 have Hi:=lower_i base s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)
 have Hc:=lower_c base s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)
 have Hl:=lower_late base s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num) (fun j=>(s.pts.E j).num)
 have HB:lower base s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one:=hB
 rw [HB] at Hi Hc
 dsimp only at Hl
 rw [HB] at Hl
 refine ⟨?_,Hc,?_,?_,?_,?_,?_⟩
 · intro j
   rw [hz j]
   exact Hi j
 · intro j
   have H:=actual_start_point_num_norm s hs j
   rw [hx j,hy j,hz j,he j]
   simp only [value_const]
   have Hψ:=congrArg ψ H
   split_ifs at Hψ ⊢ <;> simpa only [map_mul,map_pow,map_add,map_sub,map_ofNat] using Hψ
 · rw [hx 1,hy 1,hz 1,he 1];exact Hl.1
 · rw [hx 2,hy 2,hz 2,he 2];exact Hl.2.1
 · rw [hx 3,hy 3,hz 3,he 3];exact Hl.2.2.1
 · rw [hx 3,hy 3,hz 3,he 3];exact Hl.2.2.2
#print axioms actual_start_four_session_early
end RR1296D4B2ActualStartFourSessionEarly


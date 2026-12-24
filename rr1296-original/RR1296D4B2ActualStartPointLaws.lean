import RR1296D4B2ActualStartSourceLaws
namespace RR1296D4B2ActualStartPointLaws
open D6FormalActualPorts D6Tag1ActualUpperPorts AtlasD6UniversalStart AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerSession AtlasD6ActualCofWitness AtlasD6PortMap AtlasD6FourMap AtlasD6ActualPointNorm
set_option maxHeartbeats 1000000
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_point_num_norm (s:Start ℤ)(hs:mapStart φ s=Qstart s.raw)(j:Fin 4):
 (s.pts.x j).num^3+(if j=3 then (4:ℤ) else 16)*(s.pts.z j).num^3-
 (s.pts.y j).num^2*(s.pts.z j).num=s.q*(s.pts.E j).num:=by
 have Hp:=congrArg (fun x:Start ℚ=>x.pts) hs
 change portFourMap φ s.pts=P s.raw at Hp
 have hx:=congrArg (fun x:FourLowerPorts ℚ=>(x.x j).num) Hp
 have hy:=congrArg (fun x:FourLowerPorts ℚ=>(x.y j).num) Hp
 have hz:=congrArg (fun x:FourLowerPorts ℚ=>(x.z j).num) Hp
 have he:=congrArg (fun x:FourLowerPorts ℚ=>(x.E j).num) Hp
 have hq:=congrArg (fun x:Start ℚ=>x.q) hs
 change ((s.pts.x j).num:ℚ)=((P s.raw).x j).num at hx
 change ((s.pts.y j).num:ℚ)=((P s.raw).y j).num at hy
 change ((s.pts.z j).num:ℚ)=((P s.raw).z j).num at hz
 change ((s.pts.E j).num:ℚ)=((P s.raw).E j).num at he
 change (s.q:ℚ)=q s.raw at hq
 have H:=actual_raw364_point_norm s.raw (RingHom.id ℚ) (fun _=>1) j
 change value (RingHom.id ℚ) (fun _=>1) ((P s.raw).x j)^3+(if j=3 then (4:ℚ) else 16)*value (RingHom.id ℚ) (fun _=>1) ((P s.raw).z j)^3-
 value (RingHom.id ℚ) (fun _=>1) ((P s.raw).y j)^2*value (RingHom.id ℚ) (fun _=>1) ((P s.raw).z j)=q s.raw*value (RingHom.id ℚ) (fun _=>1) ((P s.raw).E j) at H
 rw [px s.raw j,py s.raw j,pz s.raw j,pe s.raw j] at H
 simp only [value_const,RingHom.id_apply] at H
 rw [←hx,←hy,←hz,←he,←hq] at H
 split_ifs at H ⊢ <;> exact_mod_cast H
#print axioms actual_start_point_num_norm
end RR1296D4B2ActualStartPointLaws

import RR1296D4B2ActualStartPreservation
namespace RR1296D4B2ActualStartSourceLaws
open D6FormalActualPorts D6Tag1ActualUpperPorts AtlasD6UniversalStart AtlasD6ActualIntegerAllInputs AtlasD6ActualStartupValues AtlasD6ActualLowerSession AtlasD6ActualCofWitness AtlasD6PhysicalPairLaw AtlasD6PortMap AtlasD6FourMap AtlasD6ActualPointNorm
set_option maxHeartbeats 1200000
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_scalar_laws (s:Start ℤ)(hs:mapStart φ s=Qstart s.raw):
 s.bU^3-2*s.b^3=s.q*s.eU ∧ s.bI^2+s.b^2=s.q*s.eI:=by
 have hb:=congrArg (fun x:Start ℚ=>x.b) hs
 have hbu:=congrArg (fun x:Start ℚ=>x.bU) hs
 have hbi:=congrArg (fun x:Start ℚ=>x.bI) hs
 have he:=congrArg (fun x:Start ℚ=>x.eU) hs
 have hei:=congrArg (fun x:Start ℚ=>x.eI) hs
 have hq:=congrArg (fun x:Start ℚ=>x.q) hs
 change (s.b:ℚ)=b (v137 s.raw) at hb
 change (s.bU:ℚ)=bU (v137 s.raw) at hbu
 change (s.bI:ℚ)=bI (v137 s.raw) at hbi
 change (s.eU:ℚ)=eU (v137 s.raw) at he
 change (s.eI:ℚ)=eI (v137 s.raw) at hei
 change (s.q:ℚ)=qphys (v137 s.raw) at hq
 constructor
 · have h:=bUlaw (v137 s.raw);rw [←hb,←hbu,←he,←hq] at h;exact_mod_cast h
 · have h:=bIlaw (v137 s.raw);rw [←hb,←hbi,←hei,←hq] at h;exact_mod_cast h
lemma map_const_den (P:Port (Fin 364) ℤ)(x:ℚ)(h:portMap φ P=pConst x):P=pConst P.num:=by
 have Hd:=congrArg Port.den h
 cases P
 simp only [portMap,pConst] at Hd ⊢
 rw [Hd]
lemma actual_start_points_const (s:Start ℤ)(hs:mapStart φ s=Qstart s.raw):
 (∀j,s.pts.x j=pConst (s.pts.x j).num)∧(∀j,s.pts.y j=pConst (s.pts.y j).num)∧(∀j,s.pts.z j=pConst (s.pts.z j).num)∧(∀j,s.pts.E j=pConst (s.pts.E j).num):=by
 have Hp:=congrArg (fun x:Start ℚ=>x.pts) hs
 change portFourMap φ s.pts=P s.raw at Hp
 refine ⟨?_,?_,?_,?_⟩
 · intro j;have H:=congrArg (fun x:FourLowerPorts ℚ=>x.x j) Hp
   change portMap φ (s.pts.x j)=(P s.raw).x j at H
   rw [px] at H
   exact map_const_den _ _ H
 · intro j;have H:=congrArg (fun x:FourLowerPorts ℚ=>x.y j) Hp
   change portMap φ (s.pts.y j)=(P s.raw).y j at H
   rw [py] at H
   exact map_const_den _ _ H
 · intro j;have H:=congrArg (fun x:FourLowerPorts ℚ=>x.z j) Hp
   change portMap φ (s.pts.z j)=(P s.raw).z j at H
   rw [pz] at H
   exact map_const_den _ _ H
 · intro j;have H:=congrArg (fun x:FourLowerPorts ℚ=>x.E j) Hp
   change portMap φ (s.pts.E j)=(P s.raw).E j at H
   rw [pe] at H
   exact map_const_den _ _ H
#print axioms actual_start_scalar_laws
#print axioms actual_start_points_const
end RR1296D4B2ActualStartSourceLaws

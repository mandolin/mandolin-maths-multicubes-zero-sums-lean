import RR1296D4B2ActualStartGeometryPre137
import RR1296D4B2Actual137BaseFourCompletion
namespace RR1296D4B2Actual137StartResidues
open D6FormalActualPorts D6Tag1ActualUpperPorts AtlasD6UniversalStart AtlasD6ActualIntegerAllInputs AtlasD6ActualStartupValues AtlasD6ActualLowerSession AtlasD6ActualCofWitness RR1296D4B2ActualCofPointIntegers AtlasD6PortMap AtlasD6FourMap AtlasD6PhysicalPairLaw
set_option maxHeartbeats 1200000
def pad137 (v:Fin 137→ℤ)(j:Fin 364):ℤ:=if h:j.val<137 then v ⟨j.val,h⟩ else 0
lemma pad137_restrict (v:Fin 137→ℤ):v137 (pad137 v)=v:=by funext j;simp [v137,pad137,j.isLt]
lemma actual_point_readback (v:Fin 364→ℤ)(j:Fin 4):
 ((P v).x j).num=(actualPoint (v137 v) j).1 ∧
 ((P v).y j).num=(actualPoint (v137 v) j).2.1 ∧
 ((P v).z j).num=(actualPoint (v137 v) j).2.2:=by
 exact ⟨rfl,rfl,rfl⟩
lemma actual_137_start_residues (p:ℕ)[Fact p.Prime](v:Fin 137→ℤ)
 (hq:qphys v=(p:ℚ))(n nu ni:ℤ)
 (hb:b v=(n:ℚ))(hbu:bU v=(nu:ℚ))(hbi:bI v=(ni:ℚ))
 (m:Fin 4→ℤ)
 (hp:∀j,let Q:=integerPoint v j (m j) n;actualPoint v j=(((Q.1:ℤ):ℚ),((Q.2.1:ℤ):ℚ),((Q.2.2:ℤ):ℚ))):
 ∃s:Start ℤ,mapStart (Int.castRingHom ℚ) s=Qstart (pad137 v) ∧
 s.raw=pad137 v ∧ s.q=(p:ℤ) ∧ s.b=n ∧ s.bU=nu ∧ s.bI=ni ∧
 ∀j,let Q:=integerPoint v j (m j) n
 (s.pts.x j).num=Q.1 ∧ (s.pts.y j).num=Q.2.1 ∧ (s.pts.z j).num=Q.2.2:=by
 obtain ⟨s,hs⟩:=realStartInt (pad137 v)
 have Hraw:=congrArg (fun s:Start ℚ=>s.raw) hs
 have Eraw:s.raw=pad137 v:=by
  funext j
  have H:=congrFun Hraw j
  change (s.raw j:ℚ)=(pad137 v j:ℚ) at H
  exact_mod_cast H
 have Hq:=congrArg (fun s:Start ℚ=>s.q) hs
 change (s.q:ℚ)=qphys (v137 (pad137 v)) at Hq
 rw [pad137_restrict,hq] at Hq
 have Hb:=congrArg (fun s:Start ℚ=>s.b) hs
 have Hbu:=congrArg (fun s:Start ℚ=>s.bU) hs
 have Hbi:=congrArg (fun s:Start ℚ=>s.bI) hs
 change (s.b:ℚ)=b (v137 (pad137 v)) at Hb
 change (s.bU:ℚ)=bU (v137 (pad137 v)) at Hbu
 change (s.bI:ℚ)=bI (v137 (pad137 v)) at Hbi
 rw [pad137_restrict,hb] at Hb
 rw [pad137_restrict,hbu] at Hbu
 rw [pad137_restrict,hbi] at Hbi
 refine ⟨s,hs,Eraw,by exact_mod_cast Hq,by exact_mod_cast Hb,by exact_mod_cast Hbu,by exact_mod_cast Hbi,?_⟩
 intro j
 have HX:=congrArg (fun s:Start ℚ=>(s.pts.x j).num) hs
 have HY:=congrArg (fun s:Start ℚ=>(s.pts.y j).num) hs
 have HZ:=congrArg (fun s:Start ℚ=>(s.pts.z j).num) hs
 change (((s.pts.x j).num:ℤ):ℚ)=((P (pad137 v)).x j).num at HX
 change (((s.pts.y j).num:ℤ):ℚ)=((P (pad137 v)).y j).num at HY
 change (((s.pts.z j).num:ℤ):ℚ)=((P (pad137 v)).z j).num at HZ
 obtain ⟨EX,EY,EZ⟩:=actual_point_readback (pad137 v) j
 rw [pad137_restrict,hp j] at EX EY EZ
 rw [EX] at HX;rw [EY] at HY;rw [EZ] at HZ
 change ((s.pts.x j).num:ℚ)=((integerPoint v j (m j) n).1:ℚ) at HX
 change ((s.pts.y j).num:ℚ)=((integerPoint v j (m j) n).2.1:ℚ) at HY
 change ((s.pts.z j).num:ℚ)=((integerPoint v j (m j) n).2.2:ℚ) at HZ
 exact ⟨by exact_mod_cast HX,by exact_mod_cast HY,by exact_mod_cast HZ⟩
#print axioms actual_137_start_residues
end RR1296D4B2Actual137StartResidues


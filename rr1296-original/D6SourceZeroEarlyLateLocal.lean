import D6SourceZeroEarlyFoldLocal
import D6SourceGenericLateFullLocal
set_option linter.all false
namespace AtlasD6ZeroEarly
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6PortLocality AtlasD6UniversalStart AtlasD6UniversalBank
open D6FormalActualPorts D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts GammaActualAllFixedNat
noncomputable section
abbrev ZeroLowerActive (i:Fin 364) : Prop := 143 ≤ i.val ∧ i.val < 263
lemma zeroMidLower {f:(Fin 364→ℚ)→Port (Fin 364) ℚ}(h:Local ZeroMid f):Local ZeroLowerActive f:=local_widen h (fun i hi=>by exact ⟨hi.1,by have :=hi.2;omega⟩)
theorem zeroLate_local_bank (s:Start ℚ)(hX:∀j,DenSupport ZeroEarly (s.pts.x j))(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(hE:∀j,DenSupport ZeroEarly (s.pts.E j))(p:Bool):
 TapeLocal ZeroLowerActive (fun d=>zeroLateD s d p) ∧ TapeLocal ZeroLowerActive (fun d=>zeroLateY s d p) ∧ TapeLocal ZeroLowerActive (fun d=>zeroLateE s d p):=by
 obtain ⟨hH,hG,herr⟩:=zeroFold_local s hX hY hZ hE
 have hg:TapeLocal ZeroLowerActive (zeroFoldG s):=fun k=>zeroMidLower (hG _)
 have ha:TapeLocal ZeroLowerActive ((fun d=>zeroA (zeroAA s d))):=fun k=>zeroMidLower (earlyZeroMid (zeroAA_local s hX hY hZ _))
 have hb:TapeLocal ZeroLowerActive ((fun d=>zeroB (zeroAA s d))):=fun k=>zeroMidLower (earlyZeroMid (zeroAA_local s hX hY hZ _))
 have hc:TapeLocal ZeroLowerActive ((fun d=>zeroC (zeroAA s d))):=fun k=>zeroMidLower (earlyZeroMid (zeroAA_local s hX hY hZ _))
 have hh:TapeLocal ZeroLowerActive (fun d=>(zeroFold s d).H):=fun k=>zeroMidLower (hH k)
 have he:TapeLocal ZeroLowerActive (fun d=>(zeroFold s d).err):=fun k=>zeroMidLower (herr k)
 have h215:ZeroLowerActive 215:=by decide
 have h217:ZeroLowerActive 217:=by decide
 have h228:ZeroLowerActive 228:=by decide
 have h230:ZeroLowerActive 230:=by decide
 have h241:ZeroLowerActive 241:=by decide
 have h252:ZeroLowerActive 252:=by decide
 exact ⟨lateDD_local s.raw s.q h215 h217 h241 hg p,lateYGeneral_local s.raw s.q h215 h217 h228 h230 h252 hg ha hb hc p,lateEGeneral_local s.raw s.q h215 h217 h228 h230 h241 h252 hg ha hb hc hh he p⟩
#print axioms zeroLate_local_bank
end
end AtlasD6ZeroEarly

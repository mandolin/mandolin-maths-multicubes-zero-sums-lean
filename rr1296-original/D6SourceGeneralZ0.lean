import D6SourceGeneralProjection
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6PhysicalProjectionCenters D6ActualMovingTwo D6PhysicalProjectionZ D6PhysicalActualELiteral
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def Z0General (d raw:Fin 364→A)(D:Nat→PT)(R:List PT)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT):Fin 9→PT:=
 let s:=projectInvTape d raw D R
 let t:=List.ofFn fun k:Fin ((2*r+5)+9-1)=>mulTape d (projectionBGeneral d r a b c) s k.val
 initialRemainder d 9 D t
lemma Z0General_tag1 (d raw:Fin 364→A)(D:Nat→PT)(R:List PT)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT):
 Z0General d raw D R 8 a b c=Z0Tape d raw D R a b c:=rfl
theorem projection_Z0General_remainder (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(bD:Nat→PT)(D:K[X])(hm:D.Monic)(hn:D.natDegree=9)(hD:∀k,value φ d (bD k)=D.coeff k)
 (r:Nat)(hr:0<r)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT):
 let R:=List.ofFn (projectionRGeneral d r a b c)
 let s:=pol φ d (projectInvTape d raw bD R)
 pol φ d (Z0General d raw bD R r a b c)=
 ((GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b)*s)%ₘD:=by
 dsimp only [pol,Z0General]
 rw [dv_tape φ d hd _ bD D hm hn hD]
 have H:=full_mul_tape φ d hd (projectionBGeneral d r a b c) (projectInvTape d raw bD (List.ofFn (projectionRGeneral d r a b c)))
 change (polyOf (fun k:Fin ((2*r+5)+9-1)=>value φ d (mulTape d (projectionBGeneral d r a b c) (projectInvTape d raw bD (List.ofFn (projectionRGeneral d r a b c))) k.val)))%ₘD=_
 rw [H]
 change ((pol φ d (projectionBGeneral d r a b c))*_)%ₘD=_
 rw [projectionBGeneral_value φ d hd r hr]
 rfl
theorem actual_228_inverse_general (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)
 (bD:Nat→PT)(D R:K[X])(hm:D.Monic)(hn:D.natDegree=9)(hD:∀k,value φ d (bD k)=D.coeff k)
 {n:Nat}(rt:Fin n→PT)(hlen:9≤n)(hR:polyOf (value φ d∘rt)=R)
 (h228:d 228=raw 228*(actualSupportD d 8 bD (List.ofFn rt)).1.num+raw 229*q):
 let S:Matrix (Fin 9) (Fin 9) K:=fun k j=>((R*X^j.val)%ₘD).coeff k.val
 let out:=actualSupportD d 8 bD (List.ofFn rt)
 let u:=physInv d 228 out.1 (raw 228) (raw 229)
 value φ d u.1*S.det=1+φ q*value φ d u.2 ∧
 ∀k,value φ d (projectInvTape d raw bD (List.ofFn rt) k)=
 value φ d u.1*(S.adjugate *ᵥ (fun i=>if i.val=0 then 1 else 0)) k:=by
 have hdeg':D.degree=9:=by rw [degree_eq_natDegree hm.ne_zero,hn];norm_num
 have hre:=D6PhysicalMovingInputs.monic_rejoin D 9 hm hn
 have ht:pref (value φ d∘padded (List.ofFn rt)) (8+1+((List.ofFn rt).length-(8+1)))=R:=
   (D6ActualMovingTwo.pref_tape φ d rt _ (by simp;omega)).trans hR
 obtain ⟨hdet,hadj⟩:=actual_support_ports φ d hd 8 R D hm hdeg' hre _ _ hD ht
 constructor
 · rw [←hdet];exact physical_session_inverse φ d hd 228 _ q _ _ h228
 · intro k;simp only [projectInvTape,value_mul];rw [hadj k]
#print axioms projection_Z0General_remainder
#print axioms actual_228_inverse_general
end AtlasD6SourceCell

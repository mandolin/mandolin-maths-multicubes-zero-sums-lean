import RR1296D4B2AuditPLUTrace
import RR1296D4B2AuditActualCompactStep
namespace RR1296D4B2AuditPLUProbeStep
open RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditFourAdd RR1296D4B2AuditFourUnits RR1296D4B2AuditPLUTail RR1296D4B2AuditActualCompactStep RR1296D4B2AuditSourceLift RR1296D4B2AuditSourceInverse RR1296D4B2ActualRawPivotGood RR1296D4B2ActualPivotFourTrace RR1296D4B2PivotAuditTailScale
open RR1296D4B2AuditPLUActualStep
variable {f n:Nat} (C:Fin n→Prop)
def TailEqProbe (L U:Nat→Nat→Four)(R:RawM (f:=f) (n:=n))(ord:Fin f→Fin f)(t:Nat):Prop:=
 ∀r:Fin f,t≤r.val→∀c:Fin n,C c→liftRaw (R r c)=tailExp L U (ord r).val c.val t (f-t)
lemma selected_read (L U:Nat→Nat→Four)(R:RawM (f:=f) (n:=n))(ord:Fin f→Fin f)(t k:Fin f)
 (hk:t≤k)(ho:ord k=t)(hL:LowerUnit L f)(hT:TailEqProbe C L U R ord t.val)(c:Fin n)(hc:C c):
 liftRaw (R k c)=U t.val c.val:=by
 have H:=hT k hk c hc
 rw [ho,show f-t.val=(f-(t.val+1))+1 by omega] at H
 exact H.trans (tailExp_selected_row L U t.val c.val (f-(t.val+1)) (hL.1 _ t.isLt)
   (by intro a ha hb;apply hL.2 <;> omega))
lemma actual_selected_fourGood (L U:Nat→Nat→Four)(R:RawM (f:=f) (n:=n))(ord:Fin f→Fin f)
 (t k:Fin f)(j:Fin n)(hj:C j)(hk:t≤k)(ho:ord k=t)(hL:LowerUnit L f)
 (hT:TailEqProbe C L U R ord t.val)(hp:allUnits (U t.val j.val)=true):
 fourGood (R k j):=by
 apply (liftFour_units (R k j)).mp
 change allUnits (liftRaw (R k j))=true
 rw [selected_read C L U R ord t k hk ho hL hT j hj]
 exact hp
lemma actual_first_predecessor_zero (L U:Nat→Nat→Four)(R:RawM (f:=f) (n:=n))(ord:Fin f→Fin f)
 (t r:Fin f)(j:Fin n)(hj:C j)(hr:t≤r)(hT:TailEqProbe C L U R ord t.val)
 (hE:∀a,t.val<a→a<f→U a j.val=zeroF)
 (h0:(L (ord r).val t.val).plus=0):RR1296D4B2MasterModSample.modRaw (R r j)=0:=by
 have H:=hT r hr j hj
 rw [show f-t.val=(f-(t.val+1))+1 by omega] at H
 rw [tailExp_pivot_col L U (ord r).val t.val j.val (f-(t.val+1)) (by intro a ha hb;apply hE a <;> omega)] at H
 have Hp:=congrArg Four.plus H
 change (liftRaw (R r j)).plus=(L (ord r).val t.val).plus*(U t.val j.val).plus at Hp
 rw [h0,zero_mul] at Hp
 exact (liftFour_plus (R r j)).symm.trans Hp
lemma actual_skip_from_U (L U:Nat→Nat→Four)(R:RawM (f:=f) (n:=n))(ord:Fin f→Fin f)
 (t:Nat)(j:Fin n)(hj:C j)(hT:TailEqProbe C L U R ord t)(h0:∀a,t≤a→a<f→(U a j.val).plus=0):
 ∀r:Fin f,t≤r.val→RR1296D4B2MasterModSample.modRaw (R r j)=0:=by
 intro r hr
 have H:=hT r hr j hj
 have Hp:=congrArg Four.plus H
 rw [tailExp_canonical_zero L U (ord r).val j.val t (f-t) (by intro a ha hb;apply h0 a <;> omega)] at Hp
 exact (liftFour_plus (R r j)).symm.trans Hp
theorem actual_PLU_tail_step (L U:Nat→Nat→Four)(R:RawM (f:=f) (n:=n))(ord:Fin f→Fin f)
 (t k:Fin f)(j:Fin n)(hj:C j)(hk:t≤k)(ho:ord k=t)(hL:LowerUnit L f)
 (hR:∀r c,goodRaw (R r c))(hT:TailEqProbe C L U R ord t.val)
 (hp:allUnits (U t.val j.val)=true)(hE:∀a,t.val<a→a<f→U a j.val=zeroF):
 TailEqProbe C L U (rawPivot R t k j) (fun r=>ord ((Equiv.swap t k) r)) (t.val+1):=by
 have hP:=actual_selected_fourGood C L U R ord t k j hj hk ho hL hT hp
 have hInv:=liftRaw_inverse _ (hR k j) hP
 have hU:=selected_read C L U R ord t k hk ho hL hT j hj
 rw [hU] at hInv
 intro r hr c hc
 let a:=Equiv.swap t k r
 have ha:t≤a:=swap_tail t k r hk (by omega)
 have hr':t<r:=by omega
 rw [liftRaw_pivot_tail R t k r j c hR hP hr']
 change fourSub (liftRaw (R a c)) (fourMul (liftRaw (R a j)) (fourMul (liftRaw (R ((Equiv.swap t k) t) c)) (liftRaw (sourceInv (R ((Equiv.swap t k) t) j)))))=_
 simp only [Equiv.swap_apply_left]
 rw [selected_read C L U R ord t k hk ho hL hT c hc]
 rw [hT a ha c hc,hT a ha j hj]
 rw [show f-t.val=(f-(t.val+1))+1 by omega]
 rw [tailExp_pivot_col L U (ord a).val t.val j.val (f-(t.val+1)) (by intro b hb hb';apply hE b <;> omega)]
 rw [tailExp]
 exact lower_tail_cancel _ _ _ _ _ hInv
#print axioms actual_selected_fourGood
#print axioms actual_first_predecessor_zero
#print axioms actual_skip_from_U
#print axioms actual_PLU_tail_step
end RR1296D4B2AuditPLUProbeStep



import RR1296D4B2OldRowsPhysicalMatrix
import PinnedD3ShapeExtract
namespace RR1296D4B2OldRowsCNonQuartic
open Matrix Polynomial GammaActualAllFixedNat GammaActualSmallMasterFibres RR1296D4B2OldRowsPhysicalMatrix Multicubes
variable {K ι:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1800000
lemma old_simple_entry_C (u i:K)(x:Tag)(ab:ι→Nat×Nat)(j:ι)(hs:x.n≤23) :
 (∀ h:x.b0=true,∀k:Fin 3,oldEntry u i x ab (.g1 h k) j=rrChartFixedEntry u i x.n 0 k.val (ab j).1 (ab j).2) ∧
 (∀ h:x.b1=true,∀k:Fin 3,oldEntry u i x ab (.g2 h k) j=rrChartFixedEntry u i x.n 1 k.val (ab j).1 (ab j).2) ∧
 (∀k:Fin x.b4,oldEntry u i x ab (.g5 k) j=rrChartFixedEntry u i x.n 4 k.val (ab j).1 (ab j).2) ∧
 (∀k:Fin x.b5,oldEntry u i x ab (.g6a k) j=rrChartFixedEntry u i x.n 5 (2*k.val) (ab j).1 (ab j).2) ∧
 (∀k:Fin x.b5,oldEntry u i x ab (.g6b k) j=rrChartFixedEntry u i x.n 5 (2*k.val+1) (ab j).1 (ab j).2) ∧
 (∀k:Fin x.l,oldEntry u i x ab (.g9 k) j=rrChartFixedEntry u i x.n 8 k.val (ab j).1 (ab j).2):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · intro h k;simp [oldEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet]
 · intro h k
   have H:(ab j).1+23-x.n=(ab j).1+(23-x.n):=by omega
   simp [oldEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet,H]
 · intro k;simp [oldEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet]
 · intro k
   have hdiv:2*k.val/2=k.val:=by omega
   have hmod:2*k.val%2=0:=by omega
   simp [oldEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet,ramA,hdiv,hmod]
   have H:(ab j).1%3=0∨(ab j).1%3=1∨(ab j).1%3=2:=by omega
   rcases H with H|H|H <;> simp [H]
 · intro k
   have hdiv:(2*k.val+1)/2=k.val:=by omega
   have hmod:(2*k.val+1)%2=1:=by omega
   simp [oldEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet,ramB,hdiv,hmod]
   have H:(ab j).1%3=0∨(ab j).1%3=1∨(ab j).1%3=2:=by omega
   rcases H with H|H|H <;> simp [H]
 · intro k;simp [oldEntry,rrChartFixedEntry,rrFixedJet,rrSimpleJet]
lemma old_weier_entry_C (u i:K)(x:Tag)(ab:ι→Nat×Nat)(j:ι):
 (∀ h:x.b2=true,∀t:Fin 3,∀b:Fin 2,oldEntry u i x ab (.g3 h t b) j=rrChartFixedEntry u i x.n 2 (2*t.val+b.val) (ab j).1 (ab j).2) ∧
 (∀ h:x.b3=true,∀t:Fin 3,∀b:Fin 2,oldEntry u i x ab (.g4 h t b) j=rrChartFixedEntry u i x.n 3 (2*t.val+b.val) (ab j).1 (ab j).2):=by
 constructor <;> intro h t b
 all_goals
  have hd:(2*t.val+b.val)/2=t.val:=by omega
  have hm:(2*t.val+b.val)%2=b.val:=by omega
  simp [oldEntry,rrChartFixedEntry,rrFixedJet,rrWeierstrassJet,hd,hm,
    GammaActualTwoPulledBack.Source.masterEntry,GammaActualTwoPulledBack.Source.oldPair,GammaActualTwoPulledBack.Source.a0,
    GammaActualTwoPulledBack.pairPoly,eq_comm]
#print axioms old_simple_entry_C
#print axioms old_weier_entry_C
end RR1296D4B2OldRowsCNonQuartic



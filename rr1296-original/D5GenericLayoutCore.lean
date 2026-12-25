import D5GenericFixedCore
namespace D5GenericLayoutCore
open D5GenericFixedCore
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def pivList (T:Table):List Nat := (List.range T.M).map T.piv
def keptList (T:Table):List Nat := (List.range 24).map T.kept
def checkPartition (T:Table):Bool :=
 (List.range T.N).all fun j=>((pivList T).filter (·==j)).length+((keptList T).filter (·==j)).length==1
def checkKeptBound (T:Table):Bool :=
 (List.range 24).all fun c=>T.kept c<T.N
def checkKeptSorted (T:Table):Bool :=
 (List.range 24).all fun p=>(List.range 24).all fun q=>if p<q then decide (T.kept p<T.kept q) else true
def checkKeptUnit (T:Table):Bool :=
 (List.range 24).all fun r=>(List.range 24).all fun c=>(List.range 6).all fun h=>
 (T.w (T.kept r):Int)*T.t (T.kept r) c h==(if r=c ∧ h=0 then (T.L c:Int) else 0)
def checkTail (T:Table):Bool :=
 (List.range 6).all fun i=>T.kept (18+i)==T.N-6+i
structure Layout (T:Table):Prop where
 size:T.N=T.M+24
 partition:checkPartition T=true
 keptBound:checkKeptBound T=true
 keptSorted:checkKeptSorted T=true
 keptUnit:checkKeptUnit T=true
 tail:checkTail T=true
theorem partition_count (T:Table)(H:Layout T)(j:Nat)(hj:j<T.N):
 ((pivList T).filter (·==j)).length+((keptList T).filter (·==j)).length=1 := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp H.partition) j (List.mem_range.mpr hj)
theorem kept_bound (T:Table)(H:Layout T)(j:Nat)(hj:j<24):T.kept j<T.N := by
 simpa using (List.all_eq_true.mp H.keptBound) j (List.mem_range.mpr hj)
def keptFin (T:Table)(H:Layout T)(j:Fin 24):Fin T.N :=
 ⟨T.kept j.val,kept_bound T H j.val j.isLt⟩
def pivFin (T:Table)(H:Checked T)(j:Fin T.M):Fin T.N :=
 ⟨T.piv j.val,pbound T H j.val j.isLt⟩
theorem kept_sorted (T:Table)(H:Layout T)(j k:Nat)(hj:j<24)(hk:k<24)(h:j<k):T.kept j<T.kept k := by
 have A:=(List.all_eq_true.mp H.keptSorted) j (List.mem_range.mpr hj)
 have B:=(List.all_eq_true.mp A) k (List.mem_range.mpr hk)
 simpa [h] using B
theorem piv_inj (T:Table)(H:Checked T)(j k:Fin T.M)(E:pivFin T H j=pivFin T H k):j=k := by
 have P:T.piv j.val=T.piv k.val:=congrArg Fin.val E
 apply Fin.ext
 rcases Nat.lt_trichotomy j.val k.val with A|A|A
 · have B:=sorted T H j.val k.val j.isLt k.isLt A
   omega
 · exact A
 · have B:=sorted T H k.val j.val k.isLt j.isLt A
   omega
theorem kept_inj (T:Table)(H:Layout T)(j k:Fin 24)(E:keptFin T H j=keptFin T H k):j=k := by
 have P:T.kept j.val=T.kept k.val:=congrArg Fin.val E
 apply Fin.ext
 rcases Nat.lt_trichotomy j.val k.val with A|A|A
 · have B:=kept_sorted T H j.val k.val j.isLt k.isLt A
   omega
 · exact A
 · have B:=kept_sorted T H k.val j.val k.isLt j.isLt A
   omega
theorem filt_pos (xs:List Nat)(j:Nat)(H:j∈xs):0<(xs.filter (·==j)).length := by
 have HM:j∈xs.filter (·==j):=by simp [H]
 cases E:xs.filter (·==j) with
 | nil => simp [E] at HM
 | cons a as => simp [E]
theorem filter_nonempty_mem (xs:List Nat)(j:Nat)(H:0<(xs.filter (·==j)).length):j∈xs:=by
 cases E:xs.filter (·==j) with
 | nil => simp [E] at H
 | cons a as =>
   have M:a∈xs.filter (·==j):=by rw [E];simp
   have J:=List.mem_filter.mp M
   have Eq:a=j:=by simpa using J.2
   simpa [Eq] using J.1
theorem piv_kept_disjoint (T:Table)(H:Checked T)(J:Layout T)(p:Fin T.M)(c:Fin 24):
 pivFin T H p≠keptFin T J c := by
 intro E
 have EQ:T.piv p.val=T.kept c.val:=congrArg Fin.val E
 let j:=T.piv p.val
 have PP:j∈pivList T:=by
   unfold pivList
   exact List.mem_map.mpr ⟨p.val,List.mem_range.mpr p.isLt,rfl⟩
 have KK:j∈keptList T:=by
   unfold keptList
   exact List.mem_map.mpr ⟨c.val,List.mem_range.mpr c.isLt,EQ.symm⟩
 have A:=filt_pos (pivList T) j PP
 have B:=filt_pos (keptList T) j KK
 have C:=partition_count T J j (pbound T H p.val p.isLt)
 omega
theorem covers (T:Table)(H:Checked T)(J:Layout T)(j:Fin T.N):
 (∃p:Fin T.M,pivFin T H p=j) ∨ (∃c:Fin 24,keptFin T J c=j) := by
 have S:=partition_count T J j.val j.isLt
 by_cases Hpos:0<((pivList T).filter (·==j.val)).length
 · left
   have HM:=filter_nonempty_mem (pivList T) j.val Hpos
   obtain ⟨p,hp,eq⟩ := List.mem_map.mp HM
   exact ⟨⟨p,List.mem_range.mp hp⟩,Fin.ext eq⟩
 · right
   have Kpos:0<((keptList T).filter (·==j.val)).length:=by omega
   have HM:=filter_nonempty_mem (keptList T) j.val Kpos
   obtain ⟨c,hc,eq⟩ := List.mem_map.mp HM
   exact ⟨⟨c,List.mem_range.mp hc⟩,Fin.ext eq⟩
theorem tail_exact (T:Table)(J:Layout T)(i:Fin 6):
 T.kept (18+i.val)=T.N-6+i.val := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp J.tail) i.val (List.mem_range.mpr i.isLt)
theorem kept_int (T:Table)(J:Layout T)(r c h:Nat)(hr:r<24)(hc:c<24)(hh:h<6):
 (T.w (T.kept r):Int)*T.t (T.kept r) c h=(if r=c ∧ h=0 then (T.L c:Int) else 0) := by
 have A:=(List.all_eq_true.mp J.keptUnit) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) c (List.mem_range.mpr hc)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq] using C
theorem kept_basis (T:Table)(H:Checked T)(J:Layout T)(r c:Fin 24)(h:Fin 6):
 basis T (T.kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) := by
 have I:=kept_int T J r.val c.val h.val r.isLt c.isLt h.isLt
 have E:r.val=c.val ↔ r=c:=Fin.val_inj
 have F:(T.t (T.kept r.val) c.val h.val*(T.w (T.kept r.val):Int))=(if r=c ∧ h.val=0 then (T.L c.val:Int) else 0):=by
   rw [Int.mul_comm]
   simpa only [E] using I
 unfold basis
 rw [←Rat.intCast_natCast,←Rat.intCast_mul,F]
 by_cases K:r=c ∧ h.val=0
 · have Pos:T.L c.val>0:=lpos T H c.val c.isLt
   have Nz:(T.L c.val:Rat)≠0:=by
     intro hz; exact Nat.ne_of_gt Pos (Rat.natCast_eq_zero_iff.mp hz)
   have Self:(T.L c.val:Rat)/(T.L c.val:Rat)=1 := by
     rw [Rat.div_def,Rat.mul_comm,Rat.inv_mul_cancel _ Nz]
   simpa [K,Rat.intCast_natCast] using Self
 · simp only [if_neg K,Rat.intCast_zero,Rat.div_def,Rat.zero_mul]
#print axioms partition_count
#print axioms kept_bound
#print axioms kept_sorted
#print axioms piv_inj
#print axioms kept_inj
#print axioms filt_pos
#print axioms filter_nonempty_mem
#print axioms piv_kept_disjoint
#print axioms covers
#print axioms tail_exact
#print axioms kept_int
#print axioms kept_basis
end D5GenericLayoutCore

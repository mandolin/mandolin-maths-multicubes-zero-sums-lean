import D5GenericLayoutCore
namespace D5GenericLexLinearCore
open D5GenericFixedCore D5GenericLayoutCore D5FixedCoreBridge D5PinnedFinKernelCore
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
theorem range_count (n j:Nat):(List.range n).count j=(if j<n then 1 else 0) := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [List.range_succ,List.count_append,ih]
   by_cases H:j<n
   · have J:j≠n:=by omega
     have K:j<n+1:=by omega
     have C:List.count j [n]=0:=List.count_eq_zero.mpr (by simpa using J)
     simp [H,K,C]
   · by_cases E:j=n
     · subst j; simp
     · have K:¬j<n+1:=by omega
       have C:List.count j [n]=0:=List.count_eq_zero.mpr (by simpa using E)
       simp [H,K,C]
theorem column_perm (T:Table)(H:Checked T)(J:Layout T):
 List.Perm (pivList T++keptList T) (List.range T.N) := by
 apply List.perm_iff_count.mpr
 intro j
 rw [List.count_append,range_count]
 by_cases B:j<T.N
 · rw [if_pos B,List.count_eq_length_filter,List.count_eq_length_filter]
   exact partition_count T J j B
 · have P0:List.count j (pivList T)=0:=List.count_eq_zero.mpr (by
     intro E
     unfold pivList at E
     obtain ⟨p,hp,he⟩ := List.mem_map.mp E
     have V:=pbound T H p (List.mem_range.mp hp)
     omega)
   have K0:List.count j (keptList T)=0:=List.count_eq_zero.mpr (by
     intro E
     unfold keptList at E
     obtain ⟨k,hk,he⟩ := List.mem_map.mp E
     have V:=kept_bound T J k (List.mem_range.mp hk)
     omega)
   rw [if_neg B,P0,K0]
theorem sum_partition (T:Table)(H:Checked T)(J:Layout T)(f:Nat→Rat):
 (List.range T.N).foldl (fun a j=>a+f j) 0 =
 (List.range T.M).foldl (fun a p=>a+f (T.piv p)) 0+
 (List.range 24).foldl (fun a c=>a+f (T.kept c)) 0 := by
 have P:= (column_perm T H J).foldl_eq' (f:=fun a j=>a+f j)
   (by intro x hx y hy z; rw [Rat.add_assoc,Rat.add_assoc,Rat.add_comm (f x) (f y)]) (0:Rat)
 rw [List.foldl_append] at P
 unfold pivList keptList at P
 rw [List.foldl_map,List.foldl_map] at P
 rw [foldl_rat_sum (List.range 24) (fun c=>f (T.kept c)) 0,Rat.zero_add]
 rw [foldl_rat_sum] at P
 exact P.symm
theorem range_filter_singleton (n h:Nat)(hh:h<n):
 (List.range n).filter (·==h)=[h] := by
 have L:((List.range n).filter (·==h)).length=1:=by
   rw [←List.count_eq_length_filter,range_count,if_pos hh]
 cases E:(List.range n).filter (·==h) with
 | nil => simp [E] at L
 | cons a as =>
   have HM:a∈(List.range n).filter (·==h):=by rw [E];simp
   have A:a=h:=by simpa using (List.mem_filter.mp HM).2
   have LL:as.length+1=1:=by simpa only [E,List.length_cons] using L
   have N:as.length=0:=by omega
   have Z:as=[]:=List.length_eq_zero_iff.mp N
   simp [A,Z]
theorem sum_single (n h:Nat)(hh:h<n)(v:Rat):
 (List.range n).foldl (fun a i=>a+(if i=h then v else 0)) 0=v := by
 have E:=foldl_rat_filter_zero (List.range n) (fun i=>i==h) (fun i=>if i=h then v else 0) 0 (by
   intro i hi
   have X:i≠h:=by simpa using hi
   simp [X])
 rw [range_filter_singleton n h hh] at E
 rw [←E]
 simp [Rat.zero_add]
theorem sum_zero (xs:List Nat):
 xs.foldl (fun a _=>a+(0:Rat)) 0=0 := by
 induction xs with
 | nil => rfl
 | cons x xs ih => simpa [List.foldl_cons,Rat.add_zero] using ih
theorem other_bound (i h:Nat)(hi:i<6)(hh:h<6):other i h<6 := by
 unfold other D5FullFixedLabel1.other
 omega
theorem other_zero (i h:Nat)(hi:i<6)(hh:h<6):other i h=0 ↔ i=h := by
 have X:(List.range 6).all (fun i=>(List.range 6).all fun h=>decide (other i h=0 ↔ i=h))=true:=by decide
 exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp X) i (List.mem_range.mpr hi))) h (List.mem_range.mpr hh))
theorem factor_unit (i:Nat)(hi:i<6):fac i 0=1 := by
 have X:(List.range 6).all (fun i=>fac i 0==1)=true:=by decide
 simpa only [beq_iff_eq] using (List.all_eq_true.mp X) i (List.mem_range.mpr hi)
def colTerm (T:Table)(r c h j:Nat):Rat :=
 (List.range 6).foldl (fun a i=>a+raw T r j i*basis T j c (other i h)*(fac i (other i h):Rat)) 0
theorem kernel_columns (T:Table)(H:Checked T)(r c h:Nat)(hr:r<T.M)(hc:c<24)(hh:h<6):
 (List.range T.N).foldl (fun a j=>a+colTerm T r c h j) 0=0 := by
 have X:=kernel_rat T H r c h hr hc hh
 unfold pairs at X
 rw [split_dense T.N 6 (fun j i=>kernelRat T r c h (j,i)) 0] at X
 exact X
theorem col_kept (T:Table)(H:Checked T)(J:Layout T)(r c h s:Nat)(hc:c<24)(hh:h<6)(hs:s<24):
 colTerm T r c h (T.kept s)=(if s=c then raw T r (T.kept s) h else 0) := by
 unfold colTerm
 rw [step_congr (List.range 6)
  (fun a i=>a+raw T r (T.kept s) i*basis T (T.kept s) c (other i h)*(fac i (other i h):Rat))
  (fun a i=>a+(if s=c ∧ i=h then raw T r (T.kept s) h else 0)) 0]
 · by_cases E:s=c
   · simp only [E,true_and,if_true]
     exact sum_single 6 h hh _
   · simp only [E,false_and,if_false]
     exact sum_zero _
 · intro i hi a
   have hi':i<6:=List.mem_range.mp hi
   have U:=kept_basis T H J ⟨s,hs⟩ ⟨c,hc⟩ ⟨other i h,other_bound i h hi' hh⟩
   have E:((⟨s,hs⟩:Fin 24)=⟨c,hc⟩) ↔ s=c:=Fin.val_inj.symm
   have U':basis T (T.kept s) c (other i h)=(if s=c ∧ other i h=0 then 1 else 0):=by
     simpa only [E] using U
   rw [U']
   by_cases C:s=c
   · by_cases I:i=h
     · subst i
       have Z:other h h=0:=(other_zero h h hh hh).mpr rfl
       have F:fac h 0=1:=factor_unit h hh
       simp [C,Z,F,Rat.mul_one]
     · have Z:other i h≠0:=fun z=>I ((other_zero i h hi' hh).mp z)
       simp [C,I,Z,Rat.mul_zero,Rat.zero_mul]
   · simp [C,Rat.mul_zero,Rat.zero_mul]
theorem sum_kept (T:Table)(H:Checked T)(J:Layout T)(r c h:Nat)(hc:c<24)(hh:h<6):
 (List.range 24).foldl (fun a s=>a+colTerm T r c h (T.kept s)) 0=raw T r (T.kept c) h := by
 rw [step_congr (List.range 24) (fun a s=>a+colTerm T r c h (T.kept s))
   (fun a s=>a+(if s=c then raw T r (T.kept c) h else 0)) 0]
 · exact sum_single 24 c hc _
 · intro s hs a
   rw [col_kept T H J r c h s hc hh (List.mem_range.mp hs)]
   by_cases E:s=c <;> simp [E]
theorem col_no_later (T:Table)(H:Checked T)(r c h p:Nat)(hc:c<24)(hh:h<6)(hp:p<T.M)(E:T.kept c<T.piv p):
 colTerm T r c h (T.piv p)=0 := by
 unfold colTerm
 rw [step_congr (List.range 6)
   (fun a i=>a+raw T r (T.piv p) i*basis T (T.piv p) c (other i h)*(fac i (other i h):Rat))
   (fun a _=>a+0) 0]
 · exact sum_zero _
 · intro i hi a
   rw [no_later_basis T H c p (other i h) hc hp (other_bound i h (List.mem_range.mp hi) hh) E]
   simp [Rat.mul_zero,Rat.zero_mul]
theorem fold_filter_mem {α:Type}(xs:List α)(p:α→Bool)(f:α→Rat)(a:Rat)
 (E:∀x∈xs,p x=false→f x=0):
 (xs.filter p).foldl (fun a x=>a+f x) a=xs.foldl (fun a x=>a+f x) a := by
 induction xs generalizing a with
 | nil => rfl
 | cons x xs ih =>
   have T:∀y∈xs,p y=false→f y=0:=fun y hy=>E y (by simp [hy])
   cases G:p x
   · simp only [List.filter_cons,G,Bool.false_eq_true,if_false,List.foldl_cons]
     rw [E x (by simp) G,Rat.add_zero]
     exact ih a T
   · simp only [List.filter_cons,G,if_true,List.foldl_cons]
     exact ih (a+f x) T
theorem kept_column_from_earlier (T:Table)(H:Checked T)(J:Layout T)(r c h:Nat)
 (hr:r<T.M)(hc:c<24)(hh:h<6):
 ((List.range T.M).filter (fun p=>decide (T.piv p<T.kept c))).foldl
   (fun a p=>a+colTerm T r c h (T.piv p)) 0+raw T r (T.kept c) h=0 := by
 have X:=kernel_columns T H r c h hr hc hh
 rw [sum_partition T H J (colTerm T r c h),sum_kept T H J r c h hc hh] at X
 rw [fold_filter_mem (List.range T.M) (fun p=>decide (T.piv p<T.kept c)) (fun p=>colTerm T r c h (T.piv p)) 0]
 · exact X
 · intro p hp G
   have hp':p<T.M:=List.mem_range.mp hp
   have N:¬T.piv p<T.kept c:=by simpa using G
   have NE:T.piv p≠T.kept c:=by
     intro E
     have D:=piv_kept_disjoint T H J ⟨p,hp'⟩ ⟨c,hc⟩
     exact D (Fin.ext E)
   exact col_no_later T H r c h p hc hh hp' (by omega)
#print axioms range_count
#print axioms column_perm
#print axioms sum_partition
#print axioms range_filter_singleton
#print axioms sum_single
#print axioms sum_zero
#print axioms other_bound
#print axioms other_zero
#print axioms factor_unit
#print axioms kernel_columns
#print axioms col_kept
#print axioms sum_kept
#print axioms col_no_later
#print axioms fold_filter_mem
#print axioms kept_column_from_earlier
end D5GenericLexLinearCore

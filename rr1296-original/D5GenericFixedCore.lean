import D5PinnedSelectedPivotCore
import D5PinnedFinKernelCore
namespace D5GenericFixedCore
open D5FixedCoreBridge D5PinnedFinKernelCore
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
structure Table where
  N : Nat
  M : Nat
  f : Nat→Nat→Nat→Int
  den : Nat→Nat
  w : Nat→Nat
  L : Nat→Nat
  t : Nat→Nat→Nat→Int
  piv : Nat→Nat
  kept : Nat→Nat
  adj : Nat→Nat→Nat→Int
  D : Nat
  sparse : Nat→List (Nat×Nat)
  support : Nat→List (Nat×Nat)

def lane := D5FullFixedLabel1.lane
def fac := D5FullFixedLabel1.fac
def other := D5FullFixedLabel1.other
def pairs (n:Nat):List (Nat×Nat) :=
 (List.range n).flatMap fun j=>(List.range 6).map fun i=>(j,i)
theorem pair_bounds {n:Nat}{p:Nat×Nat}(hp:p∈pairs n):p.1<n ∧ p.2<6 := by
 rcases p with ⟨j,i⟩
 unfold pairs at hp
 obtain ⟨j0,hj0,hm⟩ := List.mem_flatMap.mp hp
 obtain ⟨i0,hi0,he⟩ := List.mem_map.mp hm
 have HJ:j0=j:=congrArg Prod.fst he
 have HI:i0=i:=congrArg Prod.snd he
 exact ⟨HJ ▸ List.mem_range.mp hj0,HI ▸ List.mem_range.mp hi0⟩

def raw (T:Table)(r j i:Nat):Rat := (T.f r j i:Rat)/(T.den r:Rat)
def basis (T:Table)(j c h:Nat):Rat := (T.t j c h:Rat)*(T.w j:Rat)/(T.L c:Rat)
def ratio (T:Table)(j c h:Nat):Rat := basis T j c h/(T.w j:Rat)
def ratioDen (T:Table)(j c h:Nat):Nat := T.L c/Nat.gcd (T.L c) (T.t j c h).natAbs
def checkSparse (T:Table)(c:Nat):Bool :=
 (T.L c>0) && ((T.sparse c).all (fun p=>decide (p.1<T.N ∧ p.2<6)) &&
 ((T.sparse c).foldl (fun a p=>Nat.lcm a (ratioDen T p.1 c p.2)) 1==T.L c))
def sourceLCM (T:Table)(c:Nat):Nat :=
 (List.range T.N).foldl (fun a j=>(List.range 6).foldl
     (fun b h=>Nat.lcm b (ratio T j c h).den) a) 1
def checkSupport (T:Table)(r:Nat):Bool :=
 T.support r == ((pairs T.N).filter fun p=>T.f r p.1 p.2 != 0)
def kNum (T:Table)(r c h:Nat)(p:Nat×Nat):Int :=
 T.f r p.1 p.2*(T.w p.1:Int)*T.t p.1 c (other p.2 h)*fac p.2 (other p.2 h)
def kernelInt (T:Table)(r c h:Nat):Int :=
 (T.support r).foldl (fun a p=>a+kNum T r c h p) 0
def checkKernelRow (T:Table)(r:Nat):Bool :=
 (List.range 24).all fun c=>(List.range 6).all fun h=>kernelInt T r c h==0
def invNum (T:Table)(r c h:Nat)(p:Nat×Nat):Int :=
 T.f r (T.piv p.1) p.2*(T.den c:Int)*T.adj p.1 c (other p.2 h)*fac p.2 (other p.2 h)
def invInt (T:Table)(r c h:Nat):Int :=
 (pairs T.M).foldl (fun a p=>a+invNum T r c h p) 0
def checkInvRow (T:Table)(r:Nat):Bool :=
 (List.range T.M).all fun c=>(List.range 6).all fun h=>
 invInt T r c h==(if r=c ∧ h=0 then ((T.den r*T.D:Nat):Int) else 0)
def checkSorted (T:Table):Bool :=
 (List.range T.M).all fun p=>(List.range T.M).all fun q=>if p<q then decide (T.piv p<T.piv q) else true
def checkLex (T:Table):Bool :=
 (List.range 24).all fun c=>(List.range T.M).all fun p=>(List.range 6).all fun h=>
 if T.kept c<T.piv p then T.t (T.piv p) c h==0 else true
def checkBounds (T:Table):Bool :=
 (List.range T.M).all fun p=>T.piv p<T.N
def checkWeight (T:Table):Bool :=
 (List.range T.N).all fun j=>T.w j>0
def checkPositive (T:Table):Bool :=
 (T.D>0) && ((List.range T.M).all fun r=>T.den r>0)
structure Checked (T:Table):Prop where
 weights:checkWeight T=true
 positive:checkPositive T=true
 bounds:checkBounds T=true
 sparse:∀c<24,checkSparse T c=true
 support:∀r<T.M,checkSupport T r=true
 kernel:∀r<T.M,checkKernelRow T r=true
 inverse:∀r<T.M,checkInvRow T r=true
 sorted:checkSorted T=true
 lex:checkLex T=true

theorem wpos (T:Table)(H:Checked T)(j:Nat)(hj:j<T.N):T.w j>0 := by
 simpa using (List.all_eq_true.mp H.weights) j (List.mem_range.mpr hj)
theorem dpos (T:Table)(H:Checked T)(r:Nat)(hr:r<T.M):T.den r>0 := by
 have A:=H.positive
 simp only [checkPositive,Bool.and_eq_true,decide_eq_true_eq] at A
 simpa using (List.all_eq_true.mp A.2) r (List.mem_range.mpr hr)
theorem Dpos (T:Table)(H:Checked T):T.D>0 := by
 have A:=H.positive
 simp only [checkPositive,Bool.and_eq_true,decide_eq_true_eq] at A
 exact A.1
theorem pbound (T:Table)(H:Checked T)(j:Nat)(hj:j<T.M):T.piv j<T.N := by
 simpa using (List.all_eq_true.mp H.bounds) j (List.mem_range.mpr hj)
theorem lpos (T:Table)(H:Checked T)(c:Nat)(hc:c<24):T.L c>0 := by
 have A:=H.sparse c hc
 simp only [checkSparse,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at A
 exact A.1
theorem full_lcm (T:Table)(H:Checked T)(c:Nat)(hc:c<24):sourceLCM T c=T.L c := by
 have A:=H.sparse c hc
 simp only [checkSparse,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at A
 have hs : ∀p∈T.sparse c,p.1<T.N ∧ p.2<6 := by
   intro p hp
   exact of_decide_eq_true ((List.all_eq_true.mp A.2.1) p hp)
 have B:=D5LcmFinsetBridge.sparse_lcm_sufficient T.N
    (fun j h=>ratioDen T j c h) (T.L c) (T.sparse c) hs
    (fun j _ h _=>D5LcmFinsetBridge.ratioDen_dvd (T.t j c h) (T.L c)) A.2.2
 unfold sourceLCM
 rw [foldl_lcm_two_congr (List.range T.N) (List.range 6)
   (fun j h=>(ratio T j c h).den) (fun j h=>ratioDen T j c h) 1]
 · exact B
 · intro j hj h hh
   exact ratio_den (T.t j c h) (T.w j) (T.L c) (Nat.ne_of_gt (wpos T H j (List.mem_range.mp hj))) (Nat.ne_of_gt (lpos T H c hc))
theorem minimal_lcm (T:Table)(H:Checked T)(c:Nat)(hc:c<24)(m:Nat):
 T.L c∣m ↔ ∀j<T.N,∀h<6,(ratio T j c h).den∣m :=
 D5LcmFinsetBridge.source_lcm_equiv T.N (fun j h=>(ratio T j c h).den)
 (T.L c) (full_lcm T H c hc) m
theorem sourceT (T:Table)(H:Checked T)(j c h:Nat)(hj:j<T.N)(hc:c<24):
 (ratio T j c h*(sourceLCM T c:Rat)).num=T.t j c h := by
 rw [full_lcm T H c hc]
 exact raw_scale_recovers (T.t j c h) (T.w j) (T.L c) (Nat.ne_of_gt (wpos T H j hj)) (Nat.ne_of_gt (lpos T H c hc))

theorem lane_singleton (i h:Nat)(hi:i<6)(hh:h<6):
 ((List.range 6).filter (fun v=>lane i v==h))=[other i h] := by
 have A:=(List.all_eq_true.mp D5FullFixedLabel1.lane_unique) i (List.mem_range.mpr hi)
 have B:=(List.all_eq_true.mp A) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq,lane,other] using B
theorem lane_reduce (i h:Nat)(hi:i<6)(hh:h<6)(f:Nat→Rat):
 (List.range 6).foldl (fun a v=>a+(if lane i v=h then f v else 0)) 0=f (other i h) := by
 have E:=lane_singleton i h hi hh
 have Z:=foldl_rat_filter_zero (List.range 6) (fun v=>lane i v==h)
       (fun v=>if lane i v=h then f v else 0) 0 (by
        intro v hv
        have G : lane i v≠h := by simpa using hv
        simp [G])
 have HM : other i h∈(List.range 6).filter (fun v=>lane i v==h) := by rw [E];simp
 have EL:lane i (other i h)=h := by
   simp only [List.mem_filter,List.mem_range,beq_iff_eq] at HM
   exact HM.2
 rw [E] at Z
 rw [←Z]
 simp [EL,Rat.zero_add]
theorem dense_to_fin (n h:Nat)(hh:h<6)(f:Nat→Nat→Nat→Rat):
 (List.finRange n).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl
     (fun c v=>c+(if lane i.val v.val=h then f j.val i.val v.val else 0)) 0) 0) 0 =
 (pairs n).foldl (fun a p=>a+f p.1 p.2 (other p.2 h)) 0 := by
 rw [triple_fin_dense n 6 6 (fun j i v=>if lane i v=h then f j i v else 0)]
 apply step_congr
 intro p hp a
 have HP: p∈pairs n := hp
 rw [lane_reduce p.2 h (pair_bounds HP).2 hh]
def kernelRat (T:Table)(r c h:Nat)(p:Nat×Nat):Rat :=
 raw T r p.1 p.2*basis T p.1 c (other p.2 h)*(fac p.2 (other p.2 h):Rat)
theorem kernel_rat (T:Table)(H:Checked T)(r c h:Nat)(hr:r<T.M)(hc:c<24)(hh:h<6):
 (pairs T.N).foldl (fun a p=>a+kernelRat T r c h p) 0=0 := by
 have J:=(List.all_eq_true.mp (H.kernel r hr)) c (List.mem_range.mpr hc)
 have K:=(List.all_eq_true.mp J) h (List.mem_range.mpr hh)
 have KI:kernelInt T r c h=0:=by simpa only [beq_iff_eq] using K
 have R:=foldl_rat_from_int (T.support r) (kNum T r c h) (kernelRat T r c h)
   ((T.den r*T.L c:Nat):Rat) (fun p=>term_eq (T.f r p.1 p.2) (T.t p.1 c (other p.2 h)) (fac p.2 (other p.2 h)) (T.w p.1) (T.den r) (T.L c)) KI
 have HS:T.support r=((pairs T.N).filter fun p=>T.f r p.1 p.2!=0) := by
   simpa only [checkSupport,beq_iff_eq] using H.support r hr
 rw [HS,foldl_rat_filter_zero] at R
 · exact R
 · intro p hp
   have E:T.f r p.1 p.2=0:=by simpa [bne_iff_ne] using hp
   simp [kernelRat,raw,E,Rat.div_def]
theorem kernel_fin (T:Table)(H:Checked T)(r:Fin T.M)(c:Fin 24)(h:Fin 6):
 (List.finRange T.N).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
     z+(if lane i.val v.val=h.val then raw T r.val j.val i.val*basis T j.val c.val v.val*(fac i.val v.val:Rat) else 0)) 0) 0) 0=0 := by
 rw [dense_to_fin T.N h.val h.isLt (fun j i v=>raw T r.val j i*basis T j c.val v*(fac i v:Rat))]
 exact kernel_rat T H r.val c.val h.val r.isLt c.isLt h.isLt
def sourceInv (T:Table)(j c v:Nat):Rat :=
 (T.adj j c v:Rat)*(T.den c:Rat)/(T.D:Rat)
def inverseRat (T:Table)(r c h:Nat)(p:Nat×Nat):Rat :=
 raw T r (T.piv p.1) p.2*sourceInv T p.1 c (other p.2 h)*(fac p.2 (other p.2 h):Rat)
theorem inverse_rat (T:Table)(H:Checked T)(r c h:Nat)(hr:r<T.M)(hc:c<T.M)(hh:h<6):
 (pairs T.M).foldl (fun a p=>a+inverseRat T r c h p) 0=(if r=c ∧ h=0 then 1 else 0) := by
 have J:=(List.all_eq_true.mp (H.inverse r hr)) c (List.mem_range.mpr hc)
 have K:=(List.all_eq_true.mp J) h (List.mem_range.mpr hh)
 have KI:invInt T r c h=(if r=c ∧ h=0 then ((T.den r*T.D:Nat):Int) else 0) := by
   simpa only [beq_iff_eq] using K
 rw [D5PinnedSelectedPivotCore.foldl_rat_num (pairs T.M) (invNum T r c h)
   (inverseRat T r c h) ((T.den r*T.D:Nat):Rat)]
 · change (invInt T r c h:Rat)/((T.den r*T.D:Nat):Rat)=_
   rw [KI]
   by_cases E:r=c ∧ h=0
   · have Pos: (T.den r*T.D:Nat)>0:=Nat.mul_pos (dpos T H r hr) (Dpos T H)
     have Nz:((T.den r*T.D:Nat):Rat)≠0:=by
       intro hz
       exact (Nat.ne_of_gt Pos) (Rat.natCast_eq_zero_iff.mp hz)
     have Self:((T.den r*T.D:Nat):Rat)/((T.den r*T.D:Nat):Rat)=1 := by
       rw [Rat.div_def,Rat.mul_comm,Rat.inv_mul_cancel _ Nz]
     simpa [E,Rat.intCast_natCast] using Self
   · simp [E,Rat.div_def]
 · intro p hp
   exact term_eq _ _ _ _ _ _
theorem inverse_fin (T:Table)(H:Checked T)(r c:Fin T.M)(h:Fin 6):
 (List.finRange T.M).foldl (fun a j=>a+(List.finRange 6).foldl
 (fun b i=>b+(List.finRange 6).foldl (fun z v=>
 z+(if lane i.val v.val=h.val then raw T r.val (T.piv j.val) i.val*sourceInv T j.val c.val v.val*(fac i.val v.val:Rat) else 0)) 0) 0) 0
 =(if r=c ∧ h.val=0 then 1 else 0) := by
 rw [dense_to_fin T.M h.val h.isLt (fun j i v=>raw T r.val (T.piv j) i*sourceInv T j c.val v*(fac i v:Rat))]
 have E : r.val=c.val ↔ r=c := Fin.val_inj
 simpa only [E,inverseRat] using inverse_rat T H r.val c.val h.val r.isLt c.isLt h.isLt
theorem sorted (T:Table)(H:Checked T)(p q:Nat)(hp:p<T.M)(hq:q<T.M)(h:p<q):
 T.piv p<T.piv q := by
 have A:=(List.all_eq_true.mp H.sorted) p (List.mem_range.mpr hp)
 have B:=(List.all_eq_true.mp A) q (List.mem_range.mpr hq)
 simpa [h] using B
theorem no_later (T:Table)(H:Checked T)(c p h:Nat)(hc:c<24)(hp:p<T.M)(hh:h<6)(E:T.kept c<T.piv p):
 T.t (T.piv p) c h=0 := by
 have A:=(List.all_eq_true.mp H.lex) c (List.mem_range.mpr hc)
 have B:=(List.all_eq_true.mp A) p (List.mem_range.mpr hp)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa [E] using C
theorem no_later_basis (T:Table)(H:Checked T)(c p h:Nat)(hc:c<24)(hp:p<T.M)(hh:h<6)(E:T.kept c<T.piv p):
 basis T (T.piv p) c h=0 := by
 simp [basis,no_later T H c p h hc hp hh E,Rat.div_def]
#print axioms pair_bounds
#print axioms wpos
#print axioms dpos
#print axioms Dpos
#print axioms pbound
#print axioms lpos
#print axioms full_lcm
#print axioms minimal_lcm
#print axioms sourceT
#print axioms lane_singleton
#print axioms lane_reduce
#print axioms dense_to_fin
#print axioms kernel_rat
#print axioms kernel_fin
#print axioms inverse_rat
#print axioms inverse_fin
#print axioms sorted
#print axioms no_later
#print axioms no_later_basis
end D5GenericFixedCore

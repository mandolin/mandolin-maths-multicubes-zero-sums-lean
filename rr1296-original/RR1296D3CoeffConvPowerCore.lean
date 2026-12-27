import Lean
namespace RR1296D3CoeffConvPowerCore
open Lean.Grind
variable {R:Type}[CommRing R]

/-- Total coefficient sequences in increasing order. -/
def sh (a:Nat→R)(i:Nat):R := if i=0 then 0 else a (i-1)
def delta (c:R)(k:Nat)(i:Nat):R := if i=k then c else 0
def sumN (v:Nat→R):Nat→R
 | 0=>0
 | n+1=>sumN v n+v n
def conv (a b:Nat→R)(i:Nat):R := sumN (fun j=>a j*b (i-j)) (i+1)

def step (m:Nat)(a d:Nat→R)(i:Nat):R :=
 if i<m then sh a i-a (m-1)*d i else 0

theorem step_low (m:Nat)(a d:Nat→R)(i:Nat)(hi:m≤i):step m a d i=0:=by
  unfold step
  rw [if_neg (by omega)]

/-- The actual subtract-top-coefficient operation is a coefficientwise
    polynomial identity, not only an equality at roots. -/
theorem step_exact (m:Nat)(a d:Nat→R)(hm:0<m)
    (ha:∀i,m≤i→a i=0)(hd:∀i,m<i→d i=0)(hmonic:d m=1)(i:Nat):
    sh a i=step m a d i+a (m-1)*d i := by
  by_cases hi:i<m
  · rw [step,if_pos hi]
    grind
  · rw [step_low m a d i (by omega)]
    by_cases hi':i=m
    · subst i
      rw [sh,if_neg (by omega),hmonic]
      grind
    · rw [sh,if_neg (by omega),ha (i-1) (by omega),hd i (by omega)]
      grind

theorem sum_zero (v:Nat→R)(n:Nat)(h:∀i,i<n→v i=0):sumN v n=0 := by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [sumN,ih (fun i hi=>h i (by omega)),h n (by omega)];grind

theorem sum_add (u v:Nat→R)(n:Nat):
    sumN (fun i=>u i+v i) n=sumN u n+sumN v n := by
 induction n with
 | zero=>simp [sumN];grind
 | succ n ih=>rw [sumN,ih,sumN,sumN];grind

theorem conv_add (a b d:Nat→R)(i:Nat):
    conv (fun j=>a j+b j) d i=conv a d i+conv b d i := by
  unfold conv
  have H:(fun j=>(a j+b j)*d (i-j))=(fun j=>a j*d (i-j)+b j*d (i-j)):=by
    funext j;grind
  rw [H,sum_add]

theorem conv_zero (d:Nat→R)(i:Nat):conv (fun _=>0) d i=0 := by
  unfold conv
  apply sum_zero
  intro j hj;grind

theorem sum_shift (v:Nat→R)(n:Nat)(h:v 0=0):
    sumN v (n+1)=sumN (fun i=>v (i+1)) n := by
  induction n with
  | zero=>simp [sumN,h];grind
  | succ n ih=>rw [sumN,ih,sumN]

theorem sum_congr (a b:Nat→R)(n:Nat)(h:∀i,i<n→a i=b i):sumN a n=sumN b n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sumN,sumN,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem conv_shift (a d:Nat→R)(i:Nat):conv (sh a) d i=sh (conv a d) i := by
 cases i with
 | zero=>simp [conv,sumN,sh];grind
 | succ i=>
   unfold conv sh
   rw [if_neg (by omega : i+1≠0)]
   simp only [Nat.add_sub_cancel]
   rw [sum_shift _ _ (by simp;grind)]
   apply sum_congr
   intro j hj
   have H:j+1≠0:=by omega
   have E:i+1-(j+1)=i-j:=by omega
   rw [if_neg H,Nat.add_sub_cancel,E]

theorem delta_zero_conv (c:R)(d:Nat→R)(i:Nat):conv (delta c 0) d i=c*d i := by
  unfold conv
  induction i with
  | zero=>simp [sumN,delta];grind
  | succ i ih=>
    -- All positive-index summands are zero; term 0 supplies the full result.
    have H:sumN (fun j=>delta c 0 j*d (i+1-j)) (i+2)=
        sumN (fun j=>if j=0 then c*d (i+1) else 0) (i+2):=by
      apply sum_congr
      intro j hj
      by_cases e:j=0
      · subst j;simp [delta]
      · simp [delta,e];grind
    rw [H]
    have H2:∀n:Nat,sumN (fun j=>if j=0 then c*d (i+1) else 0) (n+1)=c*d (i+1):=by
      intro n
      induction n with
      | zero=>simp [sumN];grind
      | succ n ih=>rw [sumN,ih,if_neg (by omega)];grind
    exact H2 (i+1)

/-- Shift a residue representation p = q*d+a. The new exact quotient is
    Xq + a_top; the new remainder is step. -/
theorem shift_witness (m:Nat)(p q a d:Nat→R)(hm:0<m)
    (ha:∀i,m≤i→a i=0)(hd:∀i,m<i→d i=0)(hm1:d m=1)
    (hp:∀i,p i=conv q d i+a i):
    ∀i,sh p i=conv (fun j=>sh q j+delta (a (m-1)) 0 j) d i+step m a d i := by
  intro i
  rw [conv_add,conv_shift,delta_zero_conv]
  have H:=step_exact m a d hm ha hd hm1 i
  cases i with
  | zero=>simp [sh] at H ⊢;grind
  | succ i=>
    simp [sh] at H ⊢
    rw [hp i]
    grind


def tail (a:Nat→R)(i:Nat):R:=a (i+1)

theorem sum_scale (x:R)(a:Nat→R)(n:Nat):
    sumN (fun i=>x*a i) n=x*sumN a n := by
  induction n with
  | zero=>simp [sumN];grind
  | succ n ih=>rw [sumN,ih,sumN];grind

theorem conv_scale (x:R)(a b:Nat→R)(n:Nat):
    conv (fun i=>x*a i) b n=x*conv a b n := by
  unfold conv
  have H:(fun i=>x*a i*b (n-i))=(fun i=>x*(a i*b (n-i))):=by
    funext i;grind
  rw [H,sum_scale]

theorem conv_add_right (a b c:Nat→R)(n:Nat):
    conv a (fun i=>b i+c i) n=conv a b n+conv a c n := by
  unfold conv
  have H:(fun i=>a i*(b (n-i)+c (n-i)))=(fun i=>a i*b (n-i)+a i*c (n-i)):=by
    funext i;grind
  rw [H,sum_add]

theorem conv_head (a b:Nat→R):
    conv a b=fun i=>a 0*b i+sh (conv (tail a) b) i := by
  funext i
  have H:a=(fun j=>delta (a 0) 0 j+sh (tail a) j):=by
    funext j
    cases j with
    | zero=>simp [delta,sh];grind
    | succ j=>simp [delta,sh,tail];grind
  calc
   conv a b i=conv (fun j=>delta (a 0) 0 j+sh (tail a) j) b i:=congrArg (fun x=>conv x b i) H
   _=a 0*b i+sh (conv (tail a) b) i:=by rw [conv_add,delta_zero_conv,conv_shift]

/-- Finite convolution is associative in every coefficient, without finite
    support assumptions on the operands (each output sum is finite). -/
theorem conv_assoc (a b c:Nat→R)(n:Nat):
    conv (conv a b) c n=conv a (conv b c) n := by
  induction n generalizing a with
  | zero=>simp [conv,sumN];grind
  | succ n ih=>
    calc
      conv (conv a b) c (n+1)=
        conv (fun i=>a 0*b i+sh (conv (tail a) b) i) c (n+1):=
          congrArg (fun x=>conv x c (n+1)) (conv_head a b)
      _=a 0*conv b c (n+1)+sh (conv (conv (tail a) b) c) (n+1):=by
          rw [conv_add,conv_scale,conv_shift]
      _=conv a (conv b c) (n+1):=by
          rw [show sh (conv (conv (tail a) b) c) (n+1)=conv (conv (tail a) b) c n by simp [sh]]
          rw [ih]
          have H:=congrFun (conv_head a (conv b c)) (n+1)
          simpa [sh] using H.symm

def low (a:Nat→R)(m:Nat):Prop := ∀ i,m≤i→a i=0

theorem conv_support (a b:Nat→R)(A B:Nat)(ha:low a A)(hb:low b B):
    low (conv a b) (A+B) := by
  intro n hn
  unfold conv
  apply sum_zero
  intro i hi
  by_cases h:A≤i
  · rw [ha i h];grind
  · rw [hb (n-i) (by omega)];grind

theorem low_one (m:Nat)(hm:0<m):low (delta (1:R) 0) m := by
  intro i hi
  unfold delta
  rw [if_neg (by omega)]

def powCoeff (a:Nat→R):Nat→Nat→R
 | 0=>delta 1 0
 | n+1=>conv a (powCoeff a n)

def powResidue (reduce:(Nat→R)→Nat→R):Nat→Nat→R
 | 0=>delta 1 0
 | n+1=>reduce (powResidue reduce n)

/-- Repeated low-degree remaindering of powers, if one multiplication has
    a finite quotient witness, preserves an exact coefficient quotient
    with bound n*m. The reduction operation is arbitrary and explicit. -/
theorem pow_witness (a d:Nat→R)(m:Nat)(hm:0<m)(ha:low a m)
    (reduce:(Nat→R)→Nat→R)
    (hstep:∀r:Nat→R,low r m→∃q:Nat→R,low q m∧low (reduce r) m∧
      ∀i,conv a r i=conv q d i+reduce r i)
    (n:Nat):
    ∃q:Nat→R,low q (n*m)∧low (powResidue reduce n) m∧
      ∀i,powCoeff a n i=conv q d i+powResidue reduce n i := by
  induction n with
  | zero=>
    refine ⟨fun _=>0,fun _ _=>rfl,low_one m hm,?_⟩
    intro i
    change delta 1 0 i=conv (fun _=>0) d i+delta 1 0 i
    rw [conv_zero]
    grind
  | succ n ih=>
    obtain ⟨q,hq,hr,he⟩:=ih
    obtain ⟨q',hq',hr',he'⟩:=hstep (powResidue reduce n) hr
    let Q := fun i=>conv a q i+q' i
    refine ⟨Q,?_,hr',?_⟩
    · intro i hi
      have hB:=conv_support a q m (n*m) ha hq
      change conv a q i+q' i=0
      rw [hB i (by rw [Nat.succ_mul] at hi;omega),hq' i (by rw [Nat.succ_mul] at hi;omega)]
      grind
    · intro i
      have hp:powCoeff a n=fun i=>conv q d i+powResidue reduce n i:=funext he
      change conv a (powCoeff a n) i=conv Q d i+reduce (powResidue reduce n) i
      rw [hp,conv_add_right,←conv_assoc,he',show Q=(fun i=>conv a q i+q' i) by rfl,conv_add]
      grind

def shifts (a:Nat→R):Nat→Nat→R
 | 0=>a
 | n+1=>sh (shifts a n)

def remShifts (m:Nat)(r d:Nat→R):Nat→Nat→R
 | 0=>r
 | n+1=>step m (remShifts m r d n) d

theorem shifted_witness (p q r d:Nat→R)(N m:Nat)(hm:0<m)(hq:low q N)(hr:low r m)
    (hd:∀i,m<i→d i=0)(hm1:d m=1)(he:∀i,p i=conv q d i+r i)(n:Nat):
    ∃Q:Nat→R,low Q (N+n)∧low (remShifts m r d n) m∧
      ∀i,shifts p n i=conv Q d i+remShifts m r d n i := by
  induction n with
  | zero=>exact ⟨q,hq,hr,he⟩
  | succ n ih=>
    obtain ⟨Q,hQ,hR,H⟩:=ih
    let Q' := fun j=>sh Q j+delta ((remShifts m r d n) (m-1)) 0 j
    refine ⟨Q',?_,?_,?_⟩
    · intro i hi
      change sh Q i+delta ((remShifts m r d n) (m-1)) 0 i=0
      rw [sh,if_neg (by omega:i≠0),hQ (i-1) (by omega),delta,if_neg (by omega:i≠0)]
      grind
    · intro i hi
      exact step_low m _ d i hi
    · exact shift_witness m (shifts p n) Q _ d hm hR hd hm1 H

/-- Coefficient witness for X^a Z^b, the actual chart's monomial pattern.
    The division-free multiplication operation is supplied independently. -/
theorem mono_witness (z d:Nat→R)(m:Nat)(hm:0<m)(hz:low z m)
    (hd:∀i,m<i→d i=0)(hm1:d m=1)
    (reduce:(Nat→R)→Nat→R)
    (hstep:∀r:Nat→R,low r m→∃q:Nat→R,low q m∧low (reduce r) m∧
      ∀i,conv z r i=conv q d i+reduce r i)
    (a b:Nat):
    ∃Q:Nat→R,low Q (b*m+a)∧low (remShifts m (powResidue reduce b) d a) m∧
      ∀i,shifts (powCoeff z b) a i=
       conv Q d i+remShifts m (powResidue reduce b) d a i := by
  obtain ⟨q,hq,hr,he⟩:=pow_witness z d m hm hz reduce hstep b
  exact shifted_witness (powCoeff z b) q (powResidue reduce b) d (b*m) m hm hq hr hd hm1 he a

def listCoeff (a:List R)(i:Nat):R := a.getD i 0
def toList (a:Nat→R)(m:Nat):List R:=(List.range m).map a

theorem toList_len (a:Nat→R)(m:Nat):(toList a m).length=m:=by simp [toList]

theorem fromList_low (a:List R):low (listCoeff a) a.length := by
  intro i hi
  change a[i]?.getD 0=0
  rw [List.getElem?_eq_none hi]
  rfl

theorem toList_exact (a:Nat→R)(m:Nat)(h:low a m):listCoeff (toList a m)=a:=by
  funext i
  by_cases hi:i<m
  · change ((List.range m).map a)[i]?.getD 0=a i
    rw [List.getElem?_map,List.getElem?_range hi]
    rfl
  · rw [h i (by omega)]
    exact fromList_low (toList a m) i (by rw [toList_len];omega)
theorem fromList_exact (a:List R):toList (listCoeff a) a.length=a := by
  apply List.ext_getElem
  · simp [toList]
  · intro i h1 h2
    simp [toList,listCoeff,List.getElem?_eq_getElem h2]

def unitList (m:Nat):List R:=1::List.replicate (m-1) 0

theorem unitList_len (m:Nat)(hm:0<m):(unitList (R:=R) m).length=m:=by
  simp [unitList]
  omega

theorem unitList_coeff (m:Nat)(hm:0<m):listCoeff (unitList (R:=R) m)=delta 1 0:=by
  funext i
  cases i with
  | zero=>rfl
  | succ i=>
    change (List.replicate (m-1) (0:R))[i]?.getD 0=delta 1 0 (i+1)
    rw [delta,if_neg (by omega:i+1≠0)]
    by_cases h:i<m-1
    · rw [List.getElem?_eq_getElem (by simp;omega)]
      simp
    · rw [List.getElem?_eq_none (by simp;omega)]
      rfl

def listPower (m:Nat)(mul:List R→List R):Nat→List R
 | 0=>unitList m
 | n+1=>mul (listPower m mul n)

def listShift (next:List R→List R)(r:List R):Nat→List R
 | 0=>r
 | n+1=>next (listShift next r n)

theorem listPower_len (m:Nat)(hm:0<m)(mul:List R→List R)
 (hlen:∀r:List R,r.length=m→(mul r).length=m)(n:Nat):
    (listPower m mul n).length=m := by
  induction n with
  | zero=>exact unitList_len m hm
  | succ n ih=>exact hlen _ ih

theorem listPower_coeff (m:Nat)(hm:0<m)(mul:List R→List R)
 (hlen:∀r:List R,r.length=m→(mul r).length=m)(n:Nat):
    listCoeff (listPower m mul n)=powResidue (fun r=>listCoeff (mul (toList r m))) n := by
  induction n with
  | zero=>exact unitList_coeff m hm
  | succ n ih=>
    simp only [listPower,powResidue,←ih]
    have E:toList (listCoeff (listPower m mul n)) m=listPower m mul n:=by
      calc
        _ = toList (listCoeff (listPower m mul n)) (listPower m mul n).length :=
              congrArg (toList (listCoeff (listPower m mul n))) (listPower_len m hm mul hlen n).symm
        _ = _ := fromList_exact _
    rw [E]

theorem listShift_len (m:Nat)(r:List R)(hr:r.length=m)(next:List R→List R)
 (hlen:∀r:List R,r.length=m→(next r).length=m)(n:Nat):
    (listShift next r n).length=m := by
  induction n with
  | zero=>exact hr
  | succ n ih=>exact hlen _ ih

theorem listShift_coeff (m:Nat)(r:List R)(hr:r.length=m)(d:Nat→R)(next:List R→List R)
 (hlen:∀r:List R,r.length=m→(next r).length=m)
 (hcoeff:∀r:List R,r.length=m→listCoeff (next r)=step m (listCoeff r) d)(n:Nat):
    listCoeff (listShift next r n)=remShifts m (listCoeff r) d n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [listShift,hcoeff _ (listShift_len m r hr next hlen n),ih,remShifts]

/-- Exact finite quotient for list-based X^a Z^b, parameterized by the
    independently verified original multiply and shift routines. -/
theorem listMono_witness (m:Nat)(z:List R)(hz:z.length=m)(hm:0<m)(d:Nat→R)
    (hd:∀i,m<i→d i=0)(hm1:d m=1)
    (mul next:List R→List R)
    (hmulLen:∀r:List R,r.length=m→(mul r).length=m)
    (hnextLen:∀r:List R,r.length=m→(next r).length=m)
    (hnext:∀r:List R,r.length=m→listCoeff (next r)=step m (listCoeff r) d)
    (hmul:∀r:List R,r.length=m→∃q:Nat→R,low q m∧
       ∀i,conv (listCoeff z) (listCoeff r) i=conv q d i+listCoeff (mul r) i)
    (a b:Nat):
    ∃Q:Nat→R,low Q (b*m+a)∧low (listCoeff (listShift next (listPower m mul b) a)) m∧
      ∀i,shifts (powCoeff (listCoeff z) b) a i=
       conv Q d i+listCoeff (listShift next (listPower m mul b) a) i := by
  let reduce := fun r=>listCoeff (mul (toList r m))
  have Hstep:∀r:Nat→R,low r m→∃q:Nat→R,low q m∧low (reduce r) m∧
      ∀i,conv (listCoeff z) r i=conv q d i+reduce r i := by
    intro r hr
    obtain ⟨q,hq,hrep⟩:=hmul (toList r m) (toList_len r m)
    refine ⟨q,hq,?_,?_⟩
    · intro i hi
      exact fromList_low (mul (toList r m)) i (by rw [hmulLen _ (toList_len r m)];exact hi)
    · rw [toList_exact r m hr] at hrep
      exact hrep
  have hzLow:low (listCoeff z) m:=by rw [←hz];exact fromList_low z
  have H:=mono_witness (listCoeff z) d m hm hzLow hd hm1 reduce Hstep a b
  rw [listShift_coeff m (listPower m mul b) (listPower_len m hm mul hmulLen b) d next hnextLen hnext a,
       listPower_coeff m hm mul hmulLen b]
  exact H

#print axioms toList_len
#print axioms fromList_low
#print axioms toList_exact
#print axioms fromList_exact
#print axioms unitList_len
#print axioms unitList_coeff
#print axioms listPower_len
#print axioms listPower_coeff
#print axioms listShift_len
#print axioms listShift_coeff
#print axioms listMono_witness

#print axioms shifted_witness
#print axioms mono_witness
#print axioms conv_support
#print axioms low_one
#print axioms pow_witness

#print axioms sum_scale
#print axioms conv_scale
#print axioms conv_add_right
#print axioms conv_head
#print axioms conv_assoc
end RR1296D3CoeffConvPowerCore

import Lean
namespace RR1296D3MonicShiftWitnessCore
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

def shiftIter (a:Nat→R):Nat→Nat→R
 | 0=>a
 | n+1=>sh (shiftIter a n)

def remIter (m:Nat)(a d:Nat→R):Nat→Nat→R
 | 0=>a
 | n+1=>step m (remIter m a d n) d

def quoIter (m:Nat)(a d:Nat→R):Nat→Nat→R
 | 0=>fun _=>0
 | n+1=>fun j=>sh (quoIter m a d n) j+delta ((remIter m a d n) (m-1)) 0 j

theorem remIter_low (m:Nat)(a d:Nat→R)(ha:∀i,m≤i→a i=0)(n i:Nat)(hi:m≤i):
    remIter m a d n i=0 := by
  cases n with
  | zero=>exact ha i hi
  | succ n=>exact step_low m (remIter m a d n) d i hi

theorem quoIter_bound (m:Nat)(a d:Nat→R)(n i:Nat)(hi:n≤i):
    quoIter m a d n i=0 := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    unfold quoIter sh delta
    rw [if_neg (by omega : i≠0),if_neg (by omega : i≠0),ih (i-1) (by omega)]
    grind

theorem iter_exact (m:Nat)(a d:Nat→R)(hm:0<m)(ha:∀i,m≤i→a i=0)
    (hd:∀i,m<i→d i=0)(hm1:d m=1)(n:Nat):
    ∀i,shiftIter a n i=conv (quoIter m a d n) d i+remIter m a d n i := by
  induction n with
  | zero=>
    intro i
    change a i=conv (fun _=>0) d i+a i
    rw [conv_zero]
    grind
  | succ n ih=>
    exact shift_witness m (shiftIter a n) (quoIter m a d n) (remIter m a d n) d
       hm (fun i hi=>remIter_low m a d ha n i hi) hd hm1 ih

/-- Literal list routines from RR1296D3MonicStepCore, reproduced under
    separate names so the coefficient proof is standalone. -/
def listInit : List R→List R
 | []=>[]
 | [_]=>[]
 | a::b::t=>a::listInit (b::t)
def listTop : List R→R
 | []=>0
 | [a]=>a
 | _::b::t=>listTop (b::t)
def listSubScale (k:R):List R→List R→List R
 | a::as,b::bs=>(a-k*b)::listSubScale k as bs
 | _,_=>[]
def listShift (a d:List R):List R := listSubScale (listTop a) (0::listInit a) d
def listCoeff (a:List R)(i:Nat):R:=a.getD i 0
def monicCoeff (d:List R)(i:Nat):R :=
 if i=d.length then 1 else listCoeff d i

theorem listCoeff_out (a:List R)(i:Nat)(h:a.length≤i):listCoeff a i=0:=by
  change a[i]?.getD 0=0
  rw [List.getElem?_eq_none h]
  rfl

theorem listInit_len (a:List R):(listInit a).length=a.length-1:=by
  induction a with
  | nil=>rfl
  | cons x xs ih=>
    cases xs with
    | nil=>rfl
    | cons y ys=>simp only [listInit,List.length_cons] at ih ⊢;omega

theorem listInit_get (a:List R)(i:Nat)(hi:i<a.length-1):
    listCoeff (listInit a) i=listCoeff a i := by
  induction a generalizing i with
  | nil=>simp at hi
  | cons x xs ih=>
    cases xs with
    | nil=>simp at hi
    | cons y ys=>
      cases i with
      | zero=>rfl
      | succ i=>
        have h:i<(y::ys).length-1:=by simp at hi ⊢;omega
        exact ih i h

theorem listTop_get (a:List R)(ha:0<a.length):
    listTop a=listCoeff a (a.length-1) := by
  induction a with
  | nil=>simp at ha
  | cons x xs ih=>
    cases xs with
    | nil=>rfl
    | cons y ys=>
      have H:(x::y::ys).length-1=(y::ys).length:=by simp
      rw [H]
      change listTop (y::ys)=listCoeff (x::y::ys) (ys.length+1)
      exact ih (by simp)

theorem listSubScale_len (k:R)(a b:List R)(h:a.length=b.length):
    (listSubScale k a b).length=a.length := by
  induction a generalizing b with
  | nil=>rfl
  | cons x xs ih=>
    cases b with
    | nil=>simp at h
    | cons y ys=>
      simp only [List.length_cons] at h
      simp [listSubScale,ih ys (by omega)]

theorem listSubScale_get (k:R)(a b:List R)(h:a.length=b.length)(i:Nat)(hi:i<a.length):
    listCoeff (listSubScale k a b) i=listCoeff a i-k*listCoeff b i := by
  induction a generalizing b i with
  | nil=>simp at hi
  | cons x xs ih=>
    cases b with
    | nil=>simp at h
    | cons y ys=>
      cases i with
      | zero=>rfl
      | succ i=>
        simp only [List.length_cons] at h hi
        exact ih ys (by omega) i (by omega)

theorem listShift_len (a d:List R)(ha:0<a.length)(hh:a.length=d.length):
    (listShift a d).length=a.length := by
  have E:(0::listInit a).length=d.length:=by
    simp only [List.length_cons,listInit_len]
    omega
  rw [listShift,listSubScale_len _ _ _ E]
  omega

theorem monicCoeff_top (d:List R):monicCoeff d d.length=1:=by simp [monicCoeff]
theorem monicCoeff_high (d:List R)(i:Nat)(hi:d.length<i):monicCoeff d i=0:=by
  simp [monicCoeff,show i≠d.length by omega,listCoeff_out d i (by omega)]

theorem listShift_coeff (a d:List R)(ha:0<a.length)(hh:a.length=d.length)(i:Nat):
    listCoeff (listShift a d) i=step a.length (listCoeff a) (monicCoeff d) i := by
  by_cases hi:i<a.length
  · have E:(0::listInit a).length=d.length:=by
      simp only [List.length_cons,listInit_len];omega
    have L:=listSubScale_get (listTop a) (0::listInit a) d E i (by omega)
    unfold listShift
    rw [L,step,if_pos hi,listTop_get a ha,monicCoeff,if_neg (by omega:i≠d.length)]
    have H:listCoeff (0::listInit a) i=sh (listCoeff a) i:=by
      cases i with
      | zero=>rfl
      | succ i=>
        change listCoeff (listInit a) i=sh (listCoeff a) (i+1)
        rw [sh,if_neg (by omega:i+1≠0),Nat.add_sub_cancel,listInit_get a i (by omega)]
    rw [H]
  · rw [listCoeff_out _ i (by rw [listShift_len a d ha hh];omega),step_low _ _ _ _ (by omega)]

def listIter (a d:List R):Nat→List R
 | 0=>a
 | n+1=>listShift (listIter a d n) d

theorem listIter_len (a d:List R)(ha:0<a.length)(hh:a.length=d.length)(n:Nat):
    (listIter a d n).length=a.length := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [listIter,listShift_len _ _ (by omega) (by omega),ih]

theorem listIter_coeff (a d:List R)(ha:0<a.length)(hh:a.length=d.length)(n:Nat):
    listCoeff (listIter a d n)=remIter a.length (listCoeff a) (monicCoeff d) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    funext i
    have hlen:=listIter_len a d ha hh n
    rw [listIter,listShift_coeff _ _ (by omega) (by omega),hlen,ih,remIter]

/-- Every *actual list* shift iteration has a finite coefficient quotient
    witness, with monic divisor extension and exact original order. -/
theorem listIter_quotient (a d:List R)(ha:0<a.length)(hh:a.length=d.length)(n:Nat):
    ∃q:Nat→R,(∀i,n≤i→q i=0) ∧
      (∀i,a.length≤i→listCoeff (listIter a d n) i=0) ∧
      ∀i,shiftIter (listCoeff a) n i=conv q (monicCoeff d) i+listCoeff (listIter a d n) i := by
  let q:=quoIter a.length (listCoeff a) (monicCoeff d) n
  refine ⟨q,fun i hi=>quoIter_bound _ _ _ n i hi,?_,?_⟩
  · intro i hi
    rw [listIter_coeff a d ha hh n]
    exact remIter_low _ _ _ (fun j hj=>listCoeff_out a j hj) n i hi
  · intro i
    rw [listIter_coeff a d ha hh n]
    exact iter_exact a.length (listCoeff a) (monicCoeff d) ha
      (fun j hj=>listCoeff_out a j hj) (fun j hj=>monicCoeff_high d j (by omega))
      (by rw [hh];exact monicCoeff_top d) n i

#print axioms listIter_len
#print axioms listIter_coeff
#print axioms listIter_quotient
#print axioms listCoeff_out
#print axioms listInit_len
#print axioms listInit_get
#print axioms listTop_get
#print axioms listSubScale_len
#print axioms listSubScale_get
#print axioms listShift_len
#print axioms monicCoeff_top
#print axioms monicCoeff_high
#print axioms listShift_coeff

#print axioms step_low
#print axioms step_exact
#print axioms sum_zero
#print axioms sum_add
#print axioms conv_add
#print axioms conv_zero
#print axioms sum_shift
#print axioms sum_congr
#print axioms conv_shift
#print axioms delta_zero_conv
#print axioms shift_witness
#print axioms remIter_low
#print axioms quoIter_bound
#print axioms iter_exact
end RR1296D3MonicShiftWitnessCore

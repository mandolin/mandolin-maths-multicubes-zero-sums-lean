import Lean
namespace RR1296D3MonicHornerWitnessCore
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


def listCoeff (b:List R)(i:Nat):R:=b.getD i 0
theorem cons_coeff (b:R)(bs:List R)(i:Nat):
    listCoeff (b::bs) i=delta b 0 i+sh (listCoeff bs) i := by
  cases i with
  | zero=>simp [delta,sh,listCoeff];grind
  | succ i=>
    have H:i+1≠0:=by omega
    simp [delta,sh,listCoeff,H]
    grind

theorem conv_cons (a:Nat→R)(b:R)(bs:List R)(i:Nat):
    conv (listCoeff (b::bs)) a i=b*a i+sh (conv (listCoeff bs) a) i := by
  have H:listCoeff (b::bs)=(fun i=>delta b 0 i+sh (listCoeff bs) i):=funext (cons_coeff b bs)
  rw [H,conv_add,delta_zero_conv,conv_shift]

theorem conv_nil (a:Nat→R)(i:Nat):conv (listCoeff []) a i=0 := by
  exact conv_zero a i

def hornerRem (m:Nat)(a d:Nat→R):List R→Nat→R
 | []=>fun _=>0
 | b::bs=>fun i=>b*a i+step m (hornerRem m a d bs) d i

def hornerQuo (m:Nat)(a d:Nat→R):List R→Nat→R
 | []=>fun _=>0
 | _::bs=>fun j=>sh (hornerQuo m a d bs) j+delta ((hornerRem m a d bs) (m-1)) 0 j

theorem hornerRem_low (m:Nat)(a d:Nat→R)(ha:∀i,m≤i→a i=0)(b:List R)(i:Nat)(hi:m≤i):
    hornerRem m a d b i=0 := by
  cases b with
  | nil=>rfl
  | cons x xs=>
    change x*a i+step m (hornerRem m a d xs) d i=0
    rw [ha i hi,step_low _ _ _ _ hi]
    grind

theorem hornerQuo_bound (m:Nat)(a d:Nat→R)(b:List R)(i:Nat)(hi:b.length≤i):
    hornerQuo m a d b i=0 := by
  induction b generalizing i with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.length_cons] at hi
    unfold hornerQuo sh delta
    rw [if_neg (by omega:i≠0),if_neg (by omega:i≠0),ih (i-1) (by omega)]
    grind

/-- Horner multiplication yields an explicit coefficient quotient of
    degree < b.length, and a low-degree remainder, over any commutative
    ring. The old list routine has precisely this Horner shape. -/
theorem horner_exact (m:Nat)(a d:Nat→R)(hm:0<m)(ha:∀i,m≤i→a i=0)
    (hd:∀i,m<i→d i=0)(hm1:d m=1)(b:List R):
    ∀i,conv (listCoeff b) a i=conv (hornerQuo m a d b) d i+hornerRem m a d b i := by
  induction b with
  | nil=>
    intro i
    rw [conv_nil]
    change 0=conv (fun _=>0) d i+0
    rw [conv_zero]
    grind
  | cons x xs ih=>
    intro i
    rw [conv_cons]
    have H:=shift_witness m (conv (listCoeff xs) a) (hornerQuo m a d xs)
       (hornerRem m a d xs) d hm (fun i hi=>hornerRem_low m a d ha xs i hi) hd hm1 ih i
    rw [H]
    simp only [hornerQuo,hornerRem]
    grind

/-- Exact list Horner engine, parametrized by the independently verified
    monic shift routine. No assumptions about evaluation on field points. -/
def listScale (k:R):List R→List R
 | []=>[]
 | a::as=>(k*a)::listScale k as
def listMerge : List R→List R→List R
 | a::as,b::bs=>(a-(-1:R)*b)::listMerge as bs
 | _,_=>[]

theorem coeff_out (a:List R)(i:Nat)(h:a.length≤i):listCoeff a i=0:=by
  change a[i]?.getD 0=0
  rw [List.getElem?_eq_none h]
  rfl

theorem scale_len (k:R)(a:List R):(listScale k a).length=a.length:=by
  induction a with
  | nil=>rfl
  | cons x xs ih=>simp [listScale,ih]

theorem scale_coeff (k:R)(a:List R)(i:Nat):
    listCoeff (listScale k a) i=k*listCoeff a i := by
  induction a generalizing i with
  | nil=>simp [listScale,listCoeff];grind
  | cons x xs ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i

theorem merge_len (a b:List R)(h:a.length=b.length):(listMerge a b).length=a.length:=by
  induction a generalizing b with
  | nil=>rfl
  | cons x xs ih=>
    cases b with
    | nil=>simp at h
    | cons y ys=>
      simp only [List.length_cons] at h
      simp [listMerge,ih ys (by omega)]

theorem merge_coeff (a b:List R)(h:a.length=b.length)(i:Nat):
    listCoeff (listMerge a b) i=listCoeff a i+listCoeff b i := by
  induction a generalizing b i with
  | nil=>
    cases b with
    | nil=>simp [listCoeff,listMerge];grind
    | cons y ys=>simp at h
  | cons x xs ih=>
    cases b with
    | nil=>simp at h
    | cons y ys=>
      cases i with
      | zero=>change x-(-1:R)*y=x+y;grind
      | succ i=>exact ih ys (by simp at h;omega) i

theorem zeros_coeff (m i:Nat):listCoeff (List.replicate m (0:R)) i=0 := by
  by_cases hi:i<m
  · change (List.replicate m (0:R))[i]?.getD 0=0
    rw [List.getElem?_eq_getElem (by simp;omega)]
    simp
  · exact coeff_out _ _ (by simp;omega)

def hornerList (m:Nat)(a:List R)(next:List R→List R):List R→List R
 | []=>List.replicate m 0
 | b::bs=>listMerge (listScale b a) (next (hornerList m a next bs))

theorem hornerList_len (m:Nat)(a:List R)(ha:a.length=m)(next:List R→List R)
    (hlen:∀r:List R,r.length=m→(next r).length=m)(b:List R):
    (hornerList m a next b).length=m := by
  induction b with
  | nil=>simp [hornerList]
  | cons x xs ih=>
    rw [hornerList,merge_len _ _ (by rw [scale_len,ha,hlen _ ih]),scale_len,ha]

theorem hornerList_coeff (m:Nat)(a:List R)(ha:a.length=m)(d:Nat→R)(next:List R→List R)
    (hlen:∀r:List R,r.length=m→(next r).length=m)
    (hcoeff:∀r:List R,r.length=m→listCoeff (next r)=step m (listCoeff r) d)(b:List R):
    listCoeff (hornerList m a next b)=hornerRem m (listCoeff a) d b := by
  induction b with
  | nil=>funext i; exact zeros_coeff m i
  | cons x xs ih=>
    funext i
    rw [hornerList,merge_coeff _ _ (by rw [scale_len,ha,hlen _ (hornerList_len m a ha next hlen xs)]),
      scale_coeff,hcoeff _ (hornerList_len m a ha next hlen xs),ih,hornerRem]

theorem hornerList_exact (m:Nat)(a:List R)(ha:a.length=m)(d:Nat→R)(next:List R→List R)
    (hlen:∀r:List R,r.length=m→(next r).length=m)
    (hcoeff:∀r:List R,r.length=m→listCoeff (next r)=step m (listCoeff r) d)
    (hm:0<m)(hd:∀i,m<i→d i=0)(hm1:d m=1)(b:List R):
    ∃q:Nat→R,(∀i,b.length≤i→q i=0)∧
      (∀i,m≤i→listCoeff (hornerList m a next b) i=0)∧
      ∀i,conv (listCoeff b) (listCoeff a) i=conv q d i+listCoeff (hornerList m a next b) i := by
  refine ⟨hornerQuo m (listCoeff a) d b,fun i hi=>hornerQuo_bound _ _ _ _ i hi,?_,?_⟩
  · intro i hi
    exact coeff_out _ _ (by rw [hornerList_len m a ha next hlen b];exact hi)
  · intro i
    rw [hornerList_coeff m a ha d next hlen hcoeff b]
    exact horner_exact m (listCoeff a) d hm (fun i hi=>coeff_out a i (by omega)) hd hm1 b i

#print axioms coeff_out
#print axioms scale_len
#print axioms scale_coeff
#print axioms merge_len
#print axioms merge_coeff
#print axioms zeros_coeff
#print axioms hornerList_len
#print axioms hornerList_coeff
#print axioms hornerList_exact

#print axioms cons_coeff
#print axioms conv_cons
#print axioms conv_nil
#print axioms hornerRem_low
#print axioms hornerQuo_bound
#print axioms horner_exact
end RR1296D3MonicHornerWitnessCore

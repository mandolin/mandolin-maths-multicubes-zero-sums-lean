import Lean
namespace RR1296D3MonicCoeffUniquenessCore
open Lean.Grind
variable {R:Type}[CommRing R]

def sumN (v:Nat→R):Nat→R
 | 0=>0
 | n+1=>sumN v n+v n

theorem sumN_zero (v:Nat→R)(n:Nat)(h:∀i,i<n→v i=0):sumN v n=0 := by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [sumN,ih (fun i hi=>h i (by omega)),h n (by omega)]
   grind

theorem sumN_single (v:Nat→R)(n k:Nat)(hk:k<n)
    (h:∀i,i<n→i≠k→v i=0):sumN v n=v k := by
 induction n with
 | zero=>omega
 | succ n ih=>
   by_cases H:k=n
   · subst k
     rw [sumN,sumN_zero v n (fun i hi=>h i (by omega) (by omega))]
     grind
   · rw [sumN,ih (by omega) (fun i hi hn=>h i (by omega) hn),h n (by omega) (by omega)]
     grind

/-- Coefficient of product q*d in the standard low-to-high convention. -/
def conv (q d:Nat→R)(n:Nat):R :=
 sumN (fun i=>q i*d (n-i)) (n+1)

theorem monic_top_coeff (q d:Nat→R)(k m:Nat)
    (hq:∀i,k<i→q i=0)(hd:∀i,m<i→d i=0)(hm:d m=1):
    conv q d (k+m)=q k := by
  unfold conv
  rw [sumN_single _ _ k (by omega)]
  · have h:k+m-k=m:=by omega
    rw [h,hm]
    grind
  · intro i hi hne
    by_cases hk:i<k
    · rw [hd (k+m-i) (by omega)]
      grind
    · rw [hq i (by omega)]
      grind

/-- A nonzero finite coefficient sequence has a highest nonzero term below
    the supplied support bound, without a domain or characteristic assumption. -/
theorem finite_nonzero_top (q:Nat→R)(N:Nat)
    (hbound:∀i,N≤i→q i=0)(hne:∃i,q i≠0):
    ∃k,k<N∧q k≠0∧∀i,k<i→q i=0 := by
  induction N with
  | zero =>
    obtain ⟨i,hi⟩:=hne
    exact False.elim (hi (hbound i (by omega)))
  | succ N ih =>
    by_cases h:q N=0
    · obtain ⟨k,hk,hq,ht⟩:=ih (fun i hi=>by
        by_cases H:i=N
        · simpa [H] using h
        · exact hbound i (by omega))
      exact ⟨k,by omega,hq,ht⟩
    · exact ⟨N,by omega,h,fun i hi=>hbound i (by omega)⟩

theorem monic_multiple_low_zero (q d:Nat→R)(N m:Nat)
    (hbound:∀i,N≤i→q i=0)(hd:∀i,m<i→d i=0)(hm:d m=1)
    (hlow:∀i,m≤i→conv q d i=0):∀i,q i=0 := by
  intro i
  by_cases h:q i=0
  · exact h
  exfalso
  obtain ⟨k,hk,hq,ht⟩:=finite_nonzero_top q N hbound ⟨i,h⟩
  apply hq
  rw [←monic_top_coeff q d k m ht hd hm]
  exact hlow (k+m) (by omega)

theorem conv_zero_left (q d:Nat→R)(hq:∀i,q i=0)(n:Nat):
    conv q d n=0 := by
  unfold conv
  apply sumN_zero
  intro i hi
  rw [hq]
  grind

/-- Any two low-degree remainders with the same residue class modulo a monic
    polynomial are coefficientwise equal. The finite quotient witness is
    explicit; no field assumption, interpolation or point counting. -/
theorem monic_remainder_unique (r s q d:Nat→R)(N m:Nat)
    (hbound:∀i,N≤i→q i=0)(hd:∀i,m<i→d i=0)(hm:d m=1)
    (hr:∀i,m≤i→r i=0)(hs:∀i,m≤i→s i=0)
    (hrel:∀i,r i-s i=conv q d i):∀i,r i=s i := by
  have hlow:∀i,m≤i→conv q d i=0:=by
    intro i hi
    rw [←hrel,hr i hi,hs i hi]
    grind
  have hq:=monic_multiple_low_zero q d N m hbound hd hm hlow
  intro i
  have H:=hrel i
  rw [conv_zero_left q d hq] at H
  grind

theorem sumN_add (a b:Nat→R)(n:Nat):
    sumN (fun i=>a i+b i) n=sumN a n+sumN b n := by
  induction n with
  | zero=>simp [sumN];grind
  | succ n ih=>rw [sumN,ih,sumN,sumN];grind

theorem conv_add_left (a b d:Nat→R)(n:Nat):
    conv (fun i=>a i+b i) d n=conv a d n+conv b d n := by
  unfold conv
  have H:(fun i=>(a i+b i)*d (n-i))=(fun i=>a i*d (n-i)+b i*d (n-i)):=by
    funext i;grind
  rw [H,sumN_add]

def delta (c:R)(k:Nat):Nat→R := fun i=>if i=k then c else 0

theorem delta_conv (c:R)(k:Nat)(d:Nat→R)(n:Nat):
    conv (delta c k) d n=if k≤n then c*d (n-k) else 0 := by
  unfold conv
  by_cases h:k≤n
  · rw [if_pos h,sumN_single _ _ k (by omega)]
    · simp [delta]
    · intro i hi hne
      simp [delta,hne];grind
  · rw [if_neg h]
    apply sumN_zero
    intro i hi
    have hne:i≠k:=by omega
    simp [delta,hne];grind

/-- Coefficientwise monic division exists over any commutative ring;
    no coefficient inverse is used. Finite quotient bound N is explicit. -/
theorem monic_division_exists (p d:Nat→R)(N m:Nat)
    (hp:∀i,N≤i→p i=0)(hd:∀i,m<i→d i=0)(hm:d m=1):
    ∃q r:Nat→R,(∀i,N≤i→q i=0)∧(∀i,m≤i→r i=0)∧
       ∀i,p i=conv q d i+r i := by
  induction N generalizing p with
  | zero =>
    refine ⟨fun _=>0,fun _=>0,fun _ _=>rfl,fun _ _=>rfl,?_⟩
    intro i
    rw [hp i (by omega),conv_zero_left _ _ (fun _=>rfl)]
    grind
  | succ N ih =>
    by_cases hn:N<m
    · refine ⟨fun _=>0,p,fun _ _=>rfl,fun i hi=>hp i (by omega),?_⟩
      intro i
      rw [conv_zero_left _ _ (fun _=>rfl)]
      grind
    · let k:=N-m
      let c:=p N
      let e:=delta c k
      let p' := fun i=>p i-conv e d i
      have Hk:k+m=N:=by dsimp [k];omega
      have Hsup:∀i,N≤i→p' i=0:=by
        intro i hi
        have hk:k≤i:=by omega
        dsimp [p',e]
        rw [delta_conv,if_pos hk]
        by_cases hi':i=N
        · subst i
          have Hm:N-k=m:=by omega
          rw [Hm,hm]
          dsimp [c]
          grind
        · rw [hp i (by omega),hd (i-k) (by omega)]
          grind
      obtain ⟨q,r,hq,hr,Heq⟩:=ih p' Hsup
      refine ⟨fun i=>q i+e i,r,?_,hr,?_⟩
      · intro i hi
        change q i+e i=0
        rw [hq i (by omega)]
        have Hne:i≠k:=by omega
        simp [e,delta,Hne];grind
      · intro i
        rw [conv_add_left]
        have H:=Heq i
        dsimp [p'] at H
        grind

theorem sumN_sub (a b:Nat→R)(n:Nat):
    sumN (fun i=>a i-b i) n=sumN a n-sumN b n := by
  induction n with
  | zero=>simp [sumN];grind
  | succ n ih=>rw [sumN,ih,sumN,sumN];grind

theorem conv_sub_left (a b d:Nat→R)(n:Nat):
    conv (fun i=>a i-b i) d n=conv a d n-conv b d n := by
  unfold conv
  have H:(fun i=>(a i-b i)*d (n-i))=(fun i=>a i*d (n-i)-b i*d (n-i)):=by
    funext i;grind
  rw [H,sumN_sub]

theorem monic_division_unique (p d q r q' r':Nat→R)(N N' m:Nat)
    (hq:∀i,N≤i→q i=0)(hq':∀i,N'≤i→q' i=0)
    (hr:∀i,m≤i→r i=0)(hr':∀i,m≤i→r' i=0)
    (hd:∀i,m<i→d i=0)(hm:d m=1)
    (h:∀i,p i=conv q d i+r i)(h':∀i,p i=conv q' d i+r' i):
    q=q' ∧ r=r' := by
  have bound:∀i,max N N'≤i→q' i-q i=0:=by
    intro i hi
    rw [hq i (by omega),hq' i (by omega)]
    grind
  have rel:∀i,r i-r' i=conv (fun n=>q' n-q n) d i:=by
    intro i
    rw [conv_sub_left]
    have H:=h i
    have H':=h' i
    grind
  have hrEq:r=r' := funext (monic_remainder_unique r r' (fun i=>q' i-q i) d (max N N') m bound hd hm hr hr' rel)
  have hlow:∀i,m≤i→conv (fun n=>q' n-q n) d i=0:=by
    intro i _
    rw [←rel,hrEq]
    grind
  have hqEq:=monic_multiple_low_zero (fun i=>q' i-q i) d (max N N') m bound hd hm hlow
  refine ⟨funext ?_,hrEq⟩
  intro i
  have H:=hqEq i
  grind

variable {S:Type}[CommRing S]
structure Hom (R S:Type)[CommRing R][CommRing S] where
  f:R→S
  zero:f 0=0
  one:f 1=1
  add:∀a b,f (a+b)=f a+f b
  mul:∀a b,f (a*b)=f a*f b

theorem map_sumN (f:Hom R S)(a:Nat→R)(n:Nat):
    f.f (sumN a n)=sumN (fun i=>f.f (a i)) n := by
  induction n with
  | zero=>exact f.zero
  | succ n ih=>rw [sumN,f.add,ih,sumN]

theorem map_conv (f:Hom R S)(q d:Nat→R)(n:Nat):
    f.f (conv q d n)=conv (fun i=>f.f (q i)) (fun i=>f.f (d i)) n := by
  unfold conv
  rw [map_sumN f]
  congr 1
  funext i
  exact f.mul _ _

/-- A degree-bounded remainder transports under every ring hom, even if
    the hom has a kernel: compare with any actual target quotient/remainder. -/
theorem map_monic_division (f:Hom R S)(p d q r:Nat→R)(Q T:Nat→S)(N N' m:Nat)
    (hq:∀i,N≤i→q i=0)(hr:∀i,m≤i→r i=0)
    (hd:∀i,m<i→d i=0)(hm:d m=1)(h:∀i,p i=conv q d i+r i)
    (hQ:∀i,N'≤i→Q i=0)(hT:∀i,m≤i→T i=0)
    (hactual:∀i,f.f (p i)=conv Q (fun j=>f.f (d j)) i+T i):
    (fun i=>f.f (q i))=Q ∧ (fun i=>f.f (r i))=T := by
  apply monic_division_unique (fun i=>f.f (p i)) (fun i=>f.f (d i))
    (fun i=>f.f (q i)) (fun i=>f.f (r i)) Q T N N' m
  · intro i hi
    rw [hq i hi,f.zero]
  · exact hQ
  · intro i hi
    rw [hr i hi,f.zero]
  · exact hT
  · intro i hi
    rw [hd i hi,f.zero]
  · rw [hm,f.one]
  · intro i
    rw [h,f.add,map_conv]
  · exact hactual

#print axioms map_sumN
#print axioms map_conv
#print axioms map_monic_division
#print axioms sumN_sub
#print axioms conv_sub_left
#print axioms monic_division_unique
#print axioms sumN_add
#print axioms conv_add_left
#print axioms delta_conv
#print axioms monic_division_exists

#print axioms sumN_zero
#print axioms sumN_single
#print axioms monic_top_coeff
#print axioms finite_nonzero_top
#print axioms monic_multiple_low_zero
#print axioms conv_zero_left
#print axioms monic_remainder_unique
end RR1296D3MonicCoeffUniquenessCore

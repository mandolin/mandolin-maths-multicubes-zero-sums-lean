import D6SplitDescent
import D6CubicDetCore
import D6NewtonCore
namespace D6NormBridge
open D6InjectiveRing
variable {R S : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing S]
def addP : List R → List R → List R
  | [],ys => ys
  | xs,[] => xs
  | x::xs,y::ys => (x+y)::addP xs ys
def negP (xs : List R) : List R := xs.map (fun x=>-x)
def subP (xs ys : List R) : List R := addP xs (negP ys)
def scaleP (x : R) (ys : List R) : List R := ys.map (fun y=>x*y)
def mulP : List R → List R → List R
  | [],_ => []
  | x::xs,ys => addP (scaleP x ys) (0::mulP xs ys)
def evalP (e : Emb R S) (t : S) : List R → S
  | [] => 0
  | x::xs => e.f x+t*evalP e t xs
theorem evalP_add (e : Emb R S) (t : S) (xs ys : List R) :
  evalP e t (addP xs ys)=evalP e t xs+evalP e t ys := by
  induction xs generalizing ys with
  | nil => simp only [addP,evalP]; grind
  | cons x xs ih =>
    cases ys with
    | nil => simp only [addP,evalP]; grind
    | cons y ys => simp only [addP,evalP,e.add,ih]; grind
theorem evalP_neg (e : Emb R S) (t : S) (xs : List R) :
  evalP e t (negP xs)= -(evalP e t xs) := by
  induction xs with
  | nil => simp only [negP,List.map_nil,evalP]; grind
  | cons x xs ih =>
    change e.f (-x)+t*evalP e t (negP xs)= -(e.f x+t*evalP e t xs)
    rw [e.neg,ih]
    grind
theorem evalP_sub (e : Emb R S) (t : S) (xs ys : List R) :
  evalP e t (subP xs ys)=evalP e t xs-evalP e t ys := by
  unfold subP
  rw [evalP_add,evalP_neg,Lean.Grind.Ring.sub_eq_add_neg]
theorem evalP_scale (e : Emb R S) (t : S) (x : R) (xs : List R) :
  evalP e t (scaleP x xs)=e.f x*evalP e t xs := by
  induction xs with
  | nil => simp only [scaleP,List.map_nil,evalP]; grind
  | cons y ys ih =>
    change e.f (x*y)+t*evalP e t (scaleP x ys)=e.f x*(e.f y+t*evalP e t ys)
    rw [e.mul,ih]
    grind
theorem evalP_shift (e : Emb R S) (t : S) (xs : List R) :
  evalP e t (0::xs)=t*evalP e t xs := by
  simp only [evalP,e.zero]
  grind
theorem evalP_mul (e : Emb R S) (t : S) (xs ys : List R) :
  evalP e t (mulP xs ys)=evalP e t xs*evalP e t ys := by
  induction xs with
  | nil => simp only [mulP,evalP]; grind
  | cons x xs ih =>
    simp only [mulP,evalP_add,evalP_scale,ih,evalP,e.zero]
    grind
def stepP (c b a : R) (v : List R × List R × List R) : List R × List R × List R :=
  (scaleP a v.2.2,subP v.1 (scaleP b v.2.2),addP v.2.1 (scaleP c v.2.2))
def evalTriple (e : Emb R S) (t : S) (v : List R × List R × List R) : S×S×S :=
 (evalP e t v.1,evalP e t v.2.1,evalP e t v.2.2)
theorem eval_stepP (e : Emb R S) (t : S) (c b a : R) (v : List R×List R×List R) :
  evalTriple e t (stepP c b a v) = D6CubicDetCore.xstep (e.f c) (e.f b) (e.f a) (evalTriple e t v) := by
  unfold evalTriple stepP D6CubicDetCore.xstep D6CubicDetCore.step
  simp only [evalP_scale,evalP_sub,evalP_add]
def reduceP (c b a : R) : List R→List R×List R×List R
  | [] => ([],[],[])
  | k::ks =>
    let v := stepP c b a (reduceP c b a ks)
    (k::v.1,0::v.2.1,0::v.2.2)
-- note: k::v.1 = [k]+T*v.1
theorem eval_reduceP (e : Emb R S) (t : S) (c b a : R) (ks : List R) :
  evalTriple e t (reduceP c b a ks) =
    D6CubicDetCore.reduced (e.f c) (e.f b) (e.f a) t (ks.map e.f) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [reduceP,List.map_cons,D6CubicDetCore.reduced]
    change (e.f k+t*(evalTriple e t (stepP c b a (reduceP c b a ks))).1,
      evalP e t (0::(stepP c b a (reduceP c b a ks)).2.1),
      evalP e t (0::(stepP c b a (reduceP c b a ks)).2.2)) = _
    rw [evalP_shift,evalP_shift]
    change (e.f k+t*(evalTriple e t (stepP c b a (reduceP c b a ks))).1,
      t*(evalTriple e t (stepP c b a (reduceP c b a ks))).2.1,
      t*(evalTriple e t (stepP c b a (reduceP c b a ks))).2.2) = _
    rw [eval_stepP,ih]
def detP (c b a : R) (v : List R×List R×List R) : List R :=
  let (x,y,z) := v
  let (u,w,h) := stepP c b a v
  let (j,k,l) := stepP c b a (u,w,h)
  addP (subP (mulP x (subP (mulP w l) (mulP k h))) (mulP u (subP (mulP y l) (mulP k z)))) (mulP j (subP (mulP y h) (mulP w z)))
def normP (c b a : R) (ks : List R) : List R := detP c b a (reduceP c b a ks)
theorem eval_detP (e : Emb R S) (t : S) (c b a : R) (v : List R×List R×List R) :
  evalP e t (detP c b a v) =
    D6CubicDetCore.detG (e.f c) (e.f b) (e.f a) (evalTriple e t v).1 (evalTriple e t v).2.1 (evalTriple e t v).2.2 := by
  unfold detP
  rcases v with ⟨x,y,z⟩
  simp only [evalP_add,evalP_sub,evalP_mul]
  change evalP e t x*((evalTriple e t (stepP c b a (x,y,z))).2.1*(evalTriple e t (stepP c b a (stepP c b a (x,y,z)))).2.2-(evalTriple e t (stepP c b a (stepP c b a (x,y,z)))).2.1*(evalTriple e t (stepP c b a (x,y,z))).2.2) -
    (evalTriple e t (stepP c b a (x,y,z))).1*(evalP e t y*(evalTriple e t (stepP c b a (stepP c b a (x,y,z)))).2.2-(evalTriple e t (stepP c b a (stepP c b a (x,y,z)))).2.1*evalP e t z) +
    (evalTriple e t (stepP c b a (stepP c b a (x,y,z)))).1*(evalP e t y*(evalTriple e t (stepP c b a (x,y,z))).2.2-(evalTriple e t (stepP c b a (x,y,z))).2.1*evalP e t z) = _
  rw [eval_stepP e t c b a (stepP c b a (x,y,z)),eval_stepP]
  rfl
theorem eval_normP (e : Emb R S) (t : S) (c b a : R) (ks : List R) :
  evalP e t (normP c b a ks) =
    D6CubicDetCore.normPoly (e.f c) (e.f b) (e.f a) t (ks.map e.f) := by
  unfold normP
  rw [eval_detP,eval_reduceP]
  rfl
#print axioms evalP_mul
#print axioms eval_reduceP
#print axioms eval_detP
#print axioms eval_normP
theorem horner_evalP (e : Emb R S) (t p : S) (ks : List R) :
  D6CubicDetCore.horner p t (ks.map e.f)=evalP e (t*p) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons,D6CubicDetCore.horner,evalP,ih]
theorem eval_normP_split (e : Emb R S) (t : S) (coeff : R×R×R) (ks : List R)
    (p q r : S) (h1 : p+q+r=e.f coeff.1)
    (h2 : p*q+p*r+q*r=e.f coeff.2.1) (h3 : p*q*r=e.f coeff.2.2) :
    evalP e t (normP coeff.1 coeff.2.1 coeff.2.2 ks) =
      evalP e (t*p) ks*evalP e (t*q) ks*evalP e (t*r) ks := by
  rw [eval_normP,←h1,←h2,←h3,D6CubicDetCore.norm_horner,horner_evalP,horner_evalP,horner_evalP]
theorem evalP_map (e : Emb R S) (t : R) (ks : List R) :
    e.f (evalP (idEmb R) t ks)=evalP e (e.f t) ks := by
  induction ks with
  | nil => exact e.zero
  | cons k ks ih =>
    simp only [evalP,e.add,e.mul,ih]
    rfl
def traceSeq (c : R×R×R) (n : Nat) : R :=
    (D6CubicDetCore.traceState c.1 c.2.1 c.2.2 n).1
def mapTriple (e : Emb R S) (v : R×R×R) : S×S×S := (e.f v.1,e.f v.2.1,e.f v.2.2)
theorem map_num (e : Emb R S) (n : Nat) :
    e.f (@OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n)) =
      @OfNat.ofNat S n (Lean.Grind.Semiring.ofNat n) := by
  have hr : @OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n)=@NatCast.natCast R Lean.Grind.Semiring.natCast n := Lean.Grind.Semiring.ofNat_eq_natCast n
  have hs : @OfNat.ofNat S n (Lean.Grind.Semiring.ofNat n)=@NatCast.natCast S Lean.Grind.Semiring.natCast n := Lean.Grind.Semiring.ofNat_eq_natCast n
  rw [hr,e.castNat,←hs]
theorem traceState_map (e : Emb R S) (c b a : R) (n : Nat) :
    mapTriple e (D6CubicDetCore.traceState c b a n)=D6CubicDetCore.traceState (e.f c) (e.f b) (e.f a) n := by
  induction n with
  | zero =>
    unfold D6CubicDetCore.traceState mapTriple
    dsimp
    rw [map_num e 3,map_sub,e.mul,e.mul,map_num e 2]
  | succ n ih =>
    simp only [D6CubicDetCore.traceState]
    have hp : ∀ v : R×R×R, mapTriple e (D6CubicDetCore.traceStep c b a v)=D6CubicDetCore.traceStep (e.f c) (e.f b) (e.f a) (mapTriple e v) := by
      intro v
      unfold mapTriple D6CubicDetCore.traceStep
      simp only [e.add,map_sub,e.mul]
    rw [hp,ih]
theorem traceSeq_map (e : Emb R S) (c : R×R×R) (n : Nat) :
    e.f (traceSeq c n)=traceSeq (mapTriple e c) n := by
  exact congrArg Prod.fst (traceState_map e c.1 c.2.1 c.2.2 n)
theorem rp_pwr (x : R) (n : Nat) : D6CubicDetCore.rp x n=D6NewtonCore.pwr x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [D6CubicDetCore.rp,D6NewtonCore.pwr,ih]
theorem traceSeq_root (e : Emb R S) (c : R×R×R) (p q r : S)
    (h1 : p+q+r=e.f c.1) (h2 : p*q+p*r+q*r=e.f c.2.1) (h3 : p*q*r=e.f c.2.2)
    (n : Nat) :
  e.f (traceSeq c n)=D6NewtonCore.powers (D6NewtonCore.tripleList (p,q,r)) n := by
  rw [traceSeq_map]
  unfold traceSeq mapTriple
  dsimp
  rw [←h1,←h2,←h3,D6CubicDetCore.traceState_split]
  simp only [D6CubicDetCore.powerSum3,rp_pwr,D6NewtonCore.tripleList,D6NewtonCore.powers]
  grind
theorem signs_map (e : Emb R S) (n : Nat) :
    e.f (D6NewtonCore.signs n)=D6NewtonCore.signs n := by
  induction n with
  | zero => exact e.one
  | succ n ih => simp only [D6NewtonCore.signs,e.neg,ih]
theorem conv_map (e : Emb R S) (F E : Nat→R) (off n : Nat) :
    e.f (D6NewtonCore.conv F E off n)=D6NewtonCore.conv (fun i=>e.f (F i)) (fun i=>e.f (E i)) off n := by
  induction n generalizing off with
  | zero => exact e.mul _ _
  | succ n ih => simp only [D6NewtonCore.conv,e.add,e.mul,ih]
theorem pwr_map (e : Emb R S) (x : R) (n : Nat) :
  e.f (D6NewtonCore.pwr x n)=D6NewtonCore.pwr (e.f x) n := by
  induction n with
  | zero => exact e.one
  | succ n ih => simp only [D6NewtonCore.pwr,e.mul,ih]
theorem evalThrough_map (e : Emb R S) (E : Nat→R) (t : R) (n : Nat) :
    e.f (D6NewtonCore.evalThrough E t n)=D6NewtonCore.evalThrough (fun i=>e.f (E i)) (e.f t) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [D6NewtonCore.evalThrough,e.add,e.mul,ih,pwr_map]
#print axioms eval_normP_split
#print axioms traceSeq_root
#print axioms conv_map
#print axioms evalThrough_map
def normOne (A : R×R×R) (ks : List R) : List R := normP A.1 A.2.1 A.2.2 ks
def normFour (A B C D : R×R×R) : List R :=
  normOne A (normOne B (normOne C (normOne D [1,1])))
theorem eval_normOne_roots (e : Emb R S) (t : S) (A : R×R×R) (P : S×S×S) (ks : List R)
    (h1 : P.1+P.2.1+P.2.2=e.f A.1)
    (h2 : P.1*P.2.1+P.1*P.2.2+P.2.1*P.2.2=e.f A.2.1)
    (h3 : P.1*P.2.1*P.2.2=e.f A.2.2) :
    evalP e t (normOne A ks)=D6NewtonCore.normOnRoots (D6NewtonCore.tripleList P) (fun u=>evalP e u ks) t := by
  unfold normOne
  rw [eval_normP_split e t A ks P.1 P.2.1 P.2.2 h1 h2 h3,D6NewtonCore.normOnRoots_triple]
theorem eval_normOne_has (e : Emb R S) (t : S) (A : R×R×R) (P : S×S×S) (ks : List R)
    (h : P.1+P.2.1+P.2.2=e.f A.1 ∧ P.1*P.2.1+P.1*P.2.2+P.2.1*P.2.2=e.f A.2.1 ∧ P.1*P.2.1*P.2.2=e.f A.2.2) :
    evalP e t (normOne A ks)=D6NewtonCore.normOnRoots (D6NewtonCore.tripleList P) (fun u=>evalP e u ks) t :=
  eval_normOne_roots e t A P ks h.1 h.2.1 h.2.2
def RootEq (e : Emb R S) (A : R×R×R) (P : S×S×S) : Prop :=
    P.1+P.2.1+P.2.2=e.f A.1 ∧ P.1*P.2.1+P.1*P.2.2+P.2.1*P.2.2=e.f A.2.1 ∧ P.1*P.2.1*P.2.2=e.f A.2.2
theorem eval_normFour_roots (e : Emb R S) (t : S) (A B C D : R×R×R) (P Q U V : S×S×S)
    (ha : RootEq e A P) (hb : RootEq e B Q) (hc : RootEq e C U) (hd : RootEq e D V) :
    evalP e t (normFour A B C D)=D6NewtonCore.normOnRoots (D6NewtonCore.tripleList P)
      (D6NewtonCore.normOnRoots (D6NewtonCore.tripleList Q)
        (D6NewtonCore.normOnRoots (D6NewtonCore.tripleList U)
          (D6NewtonCore.normOnRoots (D6NewtonCore.tripleList V) (fun u=>1+u)))) t := by
  unfold normFour
  rw [eval_normOne_has e t A P _ ha]
  apply D6NewtonCore.normOnRoots_congr
  intro a
  rw [eval_normOne_has e a B Q _ hb]
  apply D6NewtonCore.normOnRoots_congr
  intro b
  rw [eval_normOne_has e b C U _ hc]
  apply D6NewtonCore.normOnRoots_congr
  intro c
  rw [eval_normOne_has e c D V _ hd]
  apply D6NewtonCore.normOnRoots_congr
  intro d
  simp only [evalP,e.one]
  grind
def signedTrace (A B C D : R×R×R) : Nat→R :=
  D6NewtonCore.srcSigned (traceSeq A) (traceSeq B) (traceSeq C) (traceSeq D)
theorem signedTrace_transport (e : Emb R S) (A B C D : R×R×R) :
    (fun n=>e.f (signedTrace A B C D n)) =
    D6NewtonCore.srcSigned (fun n=>e.f (traceSeq A n)) (fun n=>e.f (traceSeq B n))
      (fun n=>e.f (traceSeq C n)) (fun n=>e.f (traceSeq D n)) := by
  funext n
  unfold signedTrace D6NewtonCore.srcSigned
  simp only [e.mul,signs_map]
theorem Newton81_eval_nonSplit (A B C D : R×R×R) (E : Nat→R) (t : R)
    (cancel : CancelNat R) (e0 : E 0=1)
    (rec : ∀ n : Nat, n<81 →
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*E (n+1) =
         D6NewtonCore.conv (signedTrace A B C D) E 0 n) :
    evalP (idEmb R) t (normFour A B C D)=D6NewtonCore.evalThrough E t 81 := by
  obtain ⟨K,i,hK,e,he⟩ := simultaneous_cancel [A,B,C,D] cancel
  letI := i
  obtain ⟨p1,p2,p3,ha1,ha2,ha3⟩ := (he A (by simp)).exists_roots
  obtain ⟨q1,q2,q3,hb1,hb2,hb3⟩ := (he B (by simp)).exists_roots
  obtain ⟨u1,u2,u3,hc1,hc2,hc3⟩ := (he C (by simp)).exists_roots
  obtain ⟨v1,v2,v3,hd1,hd2,hd3⟩ := (he D (by simp)).exists_roots
  have ha : RootEq e A (p1,p2,p3) := ⟨ha1,ha2,ha3⟩
  have hb : RootEq e B (q1,q2,q3) := ⟨hb1,hb2,hb3⟩
  have hc : RootEq e C (u1,u2,u3) := ⟨hc1,hc2,hc3⟩
  have hd : RootEq e D (v1,v2,v3) := ⟨hd1,hd2,hd3⟩
  have e0' : e.f (E 0)=1 := by rw [e0,e.one]
  have rec' : ∀ n : Nat, n<81 →
      (@NatCast.natCast K Lean.Grind.Semiring.natCast (n+1))*e.f (E (n+1)) =
         D6NewtonCore.conv (D6NewtonCore.srcSigned (fun i=>e.f (traceSeq A i)) (fun i=>e.f (traceSeq B i))
            (fun i=>e.f (traceSeq C i)) (fun i=>e.f (traceSeq D i))) (fun i=>e.f (E i)) 0 n := by
    intro n hn
    have h := congrArg e.f (rec n hn)
    rw [e.mul,e.castNat,conv_map,signedTrace_transport] at h
    exact h
  apply e.inject
  rw [evalP_map,evalThrough_map,eval_normFour_roots e (e.f t) A B C D (p1,p2,p3) (q1,q2,q3) (u1,u2,u3) (v1,v2,v3) ha hb hc hd]
  symm
  exact D6NewtonCore.actual81_source_eval (p1,p2,p3) (q1,q2,q3) (u1,u2,u3) (v1,v2,v3)
    (fun n=>e.f (traceSeq A n)) (fun n=>e.f (traceSeq B n)) (fun n=>e.f (traceSeq C n)) (fun n=>e.f (traceSeq D n))
    (fun n=>e.f (E n)) (e.f t)
    (traceSeq_root e A p1 p2 p3 ha1 ha2 ha3) (traceSeq_root e B q1 q2 q3 hb1 hb2 hb3)
    (traceSeq_root e C u1 u2 u3 hc1 hc2 hc3) (traceSeq_root e D v1 v2 v3 hd1 hd2 hd3)
    hK e0' rec'
#print axioms eval_normFour_roots
#print axioms Newton81_eval_nonSplit
def nc (n : Nat) : R := @NatCast.natCast R Lean.Grind.Semiring.natCast n
theorem nc_succ (n : Nat) : (nc (n+1):R)=nc n+1 := by
  have hn : @OfNat.ofNat R n (Lean.Grind.Semiring.ofNat n)=nc n := Lean.Grind.Semiring.ofNat_eq_natCast n
  have hn1 : @OfNat.ofNat R (n+1) (Lean.Grind.Semiring.ofNat (n+1))=nc (n+1) := Lean.Grind.Semiring.ofNat_eq_natCast (n+1)
  have h := @Lean.Grind.Semiring.ofNat_succ R _ n
  rw [hn,hn1] at h
  exact h
theorem nc_add (m n : Nat) : (nc (m+n):R)=nc m+nc n := by
  induction n with
  | zero =>
    have h : (nc 0:R)=0 := (Lean.Grind.Semiring.ofNat_eq_natCast (α:=R) 0).symm
    simp only [Nat.add_zero,h]; grind
  | succ n ih => simp only [Nat.add_succ,nc_succ,ih]; grind
def syn (k : R) : List R → List R
  | [] => []
  | [_] => []
  | _::y::ys => evalP (idEmb R) k (y::ys)::syn k (y::ys)
theorem syn_length (k : R) (xs : List R) : (syn k xs).length=xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp only [syn,List.length_cons] at *; omega
theorem eval_syn (k t : R) (xs : List R) :
    evalP (idEmb R) t xs-evalP (idEmb R) k xs=(t-k)*evalP (idEmb R) t (syn k xs) := by
  induction xs with
  | nil => simp only [evalP,syn]; grind
  | cons x xs ih =>
    cases xs with
    | nil => simp only [evalP,syn]; grind
    | cons y ys =>
      change evalP (idEmb R) t (x::y::ys)-evalP (idEmb R) k (x::y::ys) =
        (t-k)*(evalP (idEmb R) k (y::ys)+t*evalP (idEmb R) t (syn k (y::ys)))
      change x+t*evalP (idEmb R) t (y::ys)-(x+k*evalP (idEmb R) k (y::ys)) =
        (t-k)*(evalP (idEmb R) k (y::ys)+t*evalP (idEmb R) t (syn k (y::ys)))
      grind
def allZero (xs : List R) : Prop := ∀ x ∈ xs, x=0
theorem allZero_eval (xs : List R) (t : R) (h : allZero xs) :
    evalP (idEmb R) t xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hz : allZero xs := fun y hy=>h y (List.mem_cons_of_mem x hy)
    change x+t*evalP (idEmb R) t xs=0
    rw [hx,ih hz]
    grind
theorem allZero_from_syn (k : R) (xs : List R)
    (he : evalP (idEmb R) k xs=0) (hs : allZero (syn k xs)) : allZero xs := by
  induction xs with
  | nil => simp [allZero]
  | cons x xs ih =>
    cases xs with
    | nil =>
      change x+k*0=0 at he
      have hx : x=0 := by grind
      simp [allZero,hx]
    | cons y ys =>
      have hy : evalP (idEmb R) k (y::ys)=0 := hs _ (by simp [syn])
      have hs' : allZero (syn k (y::ys)) := fun z hz=>hs z (by simpa only [syn] using List.mem_cons_of_mem (evalP (idEmb R) k (y::ys)) hz)
      have htail := ih hy hs'
      change x+k*evalP (idEmb R) k (y::ys)=0 at he
      have hx : x=0 := by grind
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · rw [h,hx]
      · exact htail z h
theorem zero_of_nat_roots_bound (cancel : CancelNat R) (m : Nat) :
    ∀ (xs : List R), xs.length ≤ m → ∀ k : Nat,
      (∀ n : Nat, evalP (idEmb R) (nc (k+n)) xs=0) → allZero xs := by
  induction m with
  | zero =>
    intro xs hlen k h
    cases xs with
    | nil => simp [allZero]
    | cons x xs => simp at hlen
  | succ m ih =>
    intro xs hlen k h
    cases xs with
    | nil => simp [allZero]
    | cons x xs =>
      have he : evalP (idEmb R) (nc k) (x::xs)=0 := h 0
      apply allZero_from_syn (nc k) (x::xs) he
      apply ih (syn (nc k) (x::xs))
      · rw [syn_length]
        simp only [List.length_cons] at *
        omega
      · intro n
        have hkn : k+1+n=k+(n+1) := by omega
        have hd : (nc (k+1+n):R)-nc k=nc (n+1) := by
          rw [hkn,nc_add]
          grind
        have ht : evalP (idEmb R) (nc (k+1+n)) (x::xs)=0 := by rw [hkn]; exact h (n+1)
        have hs := eval_syn (nc k) (nc (k+1+n)) (x::xs)
        rw [ht,he,hd] at hs
        have hz : (nc (n+1):R)*evalP (idEmb R) (nc (k+1+n)) (syn (nc k) (x::xs))=(nc (n+1):R)*0 := by grind
        exact cancel n _ _ hz
theorem zero_of_nat_roots (cancel : CancelNat R) (xs : List R) (k : Nat)
    (h : ∀ n : Nat, evalP (idEmb R) (nc (k+n)) xs=0) : allZero xs :=
  zero_of_nat_roots_bound cancel xs.length xs (Nat.le_refl _) k h
#print axioms eval_syn
#print axioms zero_of_nat_roots
def coeffAt : List R→Nat→R
  | [],_ => 0
  | x::_,0 => x
  | _::xs,n+1 => coeffAt xs n
theorem coeffAt_add (xs ys : List R) (n : Nat) :
    coeffAt (addP xs ys) n=coeffAt xs n+coeffAt ys n := by
  induction xs generalizing ys n with
  | nil => simp only [addP,coeffAt]; grind
  | cons x xs ih =>
    cases ys with
    | nil => simp only [addP,coeffAt]; grind
    | cons y ys =>
      cases n with
      | zero => rfl
      | succ n => exact ih ys n
theorem coeffAt_neg (xs : List R) (n : Nat) :
    coeffAt (negP xs) n= -(coeffAt xs n) := by
  induction xs generalizing n with
  | nil => simp only [negP,List.map_nil,coeffAt]; grind
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n
theorem coeffAt_sub (xs ys : List R) (n : Nat) :
    coeffAt (subP xs ys) n=coeffAt xs n-coeffAt ys n := by
  rw [subP,coeffAt_add,coeffAt_neg,Lean.Grind.Ring.sub_eq_add_neg]
theorem allZero_coeff (xs : List R) (h : allZero xs) (n : Nat) :
    coeffAt xs n=0 := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => exact h x (by simp)
    | succ n => exact ih (fun y hy=>h y (List.mem_cons_of_mem x hy)) n
theorem coeff_equal_of_eval (cancel : CancelNat R) (xs ys : List R)
    (h : ∀ t : R, evalP (idEmb R) t xs=evalP (idEmb R) t ys) (n : Nat) :
    coeffAt xs n=coeffAt ys n := by
  have hz : allZero (subP xs ys) := by
    apply zero_of_nat_roots cancel (subP xs ys) 0
    intro i
    rw [evalP_sub,h]
    grind
  have hn := allZero_coeff _ hz n
  rw [coeffAt_sub] at hn
  grind
def coeffList (E : Nat→R) : Nat→List R
  | 0 => [E 0]
  | n+1 => coeffList E n ++ [E (n+1)]
theorem coeffList_length (E : Nat→R) (n : Nat) : (coeffList E n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [coeffList,List.length_append,List.length_cons,List.length_nil,ih]
theorem evalP_append_id (t : R) (xs ys : List R) :
    evalP (idEmb R) t (xs++ys)=evalP (idEmb R) t xs + D6NewtonCore.pwr t xs.length*evalP (idEmb R) t ys := by
  induction xs with
  | nil => simp only [List.nil_append,evalP,List.length_nil,D6NewtonCore.pwr]; grind
  | cons x xs ih =>
    change x+t*evalP (idEmb R) t (xs++ys)=x+t*evalP (idEmb R) t xs +
      (t*D6NewtonCore.pwr t xs.length)*evalP (idEmb R) t ys
    rw [ih]
    grind
theorem eval_coeffList (E : Nat→R) (t : R) (n : Nat) :
    evalP (idEmb R) t (coeffList E n)=D6NewtonCore.evalThrough E t n := by
  induction n with
  | zero => change E 0+t*0=E 0; grind
  | succ n ih =>
    rw [coeffList,evalP_append_id,coeffList_length,ih]
    change D6NewtonCore.evalThrough E t n+D6NewtonCore.pwr t (n+1)*(E (n+1)+t*0)=
      D6NewtonCore.evalThrough E t n+E (n+1)*D6NewtonCore.pwr t (n+1)
    grind
theorem coeffAt_append_lt (xs ys : List R) (i : Nat) (h : i<xs.length) :
    coeffAt (xs++ys) i=coeffAt xs i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)
theorem coeffAt_append_ge (xs ys : List R) (i : Nat) :
    coeffAt (xs++ys) (xs.length+i)=coeffAt ys i := by
  induction xs with
  | nil => simp [coeffAt]
  | cons x xs ih =>
    have h : (x::xs).length+i=(xs.length+i)+1 := by simp; omega
    rw [h]
    exact ih
theorem coeffList_read (E : Nat→R) (n i : Nat) (hi : i≤n) : coeffAt (coeffList E n) i=E i := by
  induction n with
  | zero =>
    have h : i=0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases h : i≤n
    · rw [coeffList,coeffAt_append_lt]
      · exact ih h
      · rw [coeffList_length]; omega
    · have h' : i=n+1 := by omega
      subst i
      rw [coeffList]
      have hh : n+1=(coeffList E n).length+0 := by rw [coeffList_length]
      rw [hh,coeffAt_append_ge]
      rfl
theorem coeffAt_above (xs : List R) (n : Nat) (h : xs.length≤n) : coeffAt xs n=0 := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n => exact ih n (Nat.le_of_succ_le_succ h)
theorem Newton81_coeff_nonSplit (A B C D : R×R×R) (E : Nat→R)
    (cancel : CancelNat R) (e0 : E 0=1)
    (rec : ∀ n : Nat, n<81 →
      (@NatCast.natCast R Lean.Grind.Semiring.natCast (n+1))*E (n+1) =
         D6NewtonCore.conv (signedTrace A B C D) E 0 n) :
    ∀ n, coeffAt (normFour A B C D) n=if n≤81 then E n else 0 := by
  intro n
  have h : coeffAt (normFour A B C D) n=coeffAt (coeffList E 81) n := by
    apply coeff_equal_of_eval cancel
    intro t
    rw [eval_coeffList]
    exact Newton81_eval_nonSplit A B C D E t cancel e0 rec
  rw [h]
  split
  · exact coeffList_read E 81 n (by assumption)
  · apply coeffAt_above
    rw [coeffList_length]
    omega
#print axioms coeff_equal_of_eval
#print axioms Newton81_coeff_nonSplit
def pairRead (r : R) (x : PairAlg r) : R×R := (x.lo,x.mid)
def pairMake (r : R) (x : R×R) : PairAlg r := ⟨x.1,x.2⟩
def pairFact (r c B a : R) : PairAlg r×PairAlg r×PairAlg r :=
  ((quadEmb r 0 0).f c, pairMake r (0,B),pairMake r (0,a))
theorem pairRead_mul (r : R) (x y : PairAlg r) :
    pairRead r (x*y)=D6CubicDetCore.pmul r (pairRead r x) (pairRead r y) := by
  rw [physical_pair_mul]
  rfl
theorem pairRead_add (r : R) (x y : PairAlg r) :
    pairRead r (x+y)=D6CubicDetCore.padd (pairRead r x) (pairRead r y) := by
  rfl
theorem pairRead_sub (r : R) (x y : PairAlg r) :
    pairRead r (x-y)=D6CubicDetCore.psub (pairRead r x) (pairRead r y) := by
  rfl
def viewTrace (r : R) (v : PairAlg r×PairAlg r×PairAlg r) : (R×R)×(R×R)×(R×R) :=
  (pairRead r v.1,pairRead r v.2.1,pairRead r v.2.2)
def physicalTraceState (r c B a : R) : Nat → (R×R)×(R×R)×(R×R)
  | 0 => ((3,0),(c,0),(c*c,-2*B))
  | n+1 =>
    let v := physicalTraceState r c B a n
    (v.2.1,v.2.2,D6CubicDetCore.pairTraceNext r c B a v.1 v.2.1 v.2.2)
theorem pair_trace_transition (r c B a : R) (v : PairAlg r×PairAlg r×PairAlg r) :
    viewTrace r (D6CubicDetCore.traceStep (pairFact r c B a).1 (pairFact r c B a).2.1 (pairFact r c B a).2.2 v) =
    ((viewTrace r v).2.1,(viewTrace r v).2.2,D6CubicDetCore.pairTraceNext r c B a (viewTrace r v).1 (viewTrace r v).2.1 (viewTrace r v).2.2) := by
  unfold viewTrace D6CubicDetCore.traceStep
  simp only [pairRead_add,pairRead_sub,pairRead_mul]
  rw [D6CubicDetCore.sourcePairTraceNext_eq]
  rfl
theorem pair_trace_seed (r c B a : R) :
    viewTrace r (D6CubicDetCore.traceState (pairFact r c B a).1 (pairFact r c B a).2.1 (pairFact r c B a).2.2 0)
       = physicalTraceState r c B a 0 := by
  unfold D6CubicDetCore.traceState viewTrace physicalTraceState
  dsimp only
  rw [pairRead_sub,pairRead_mul,pairRead_mul,D6CubicDetCore.sourcePairSeed2_eq]
  rfl
theorem pair_trace_actual (r c B a : R) (n : Nat) :
    viewTrace r (D6CubicDetCore.traceState (pairFact r c B a).1 (pairFact r c B a).2.1 (pairFact r c B a).2.2 n)
       = physicalTraceState r c B a n := by
  induction n with
  | zero => exact pair_trace_seed r c B a
  | succ n ih =>
    simp only [D6CubicDetCore.traceState,pair_trace_transition,ih,physicalTraceState]
theorem pair_trace_read (r c B a : R) (n : Nat) :
   pairRead r (traceSeq (pairFact r c B a) n)=(physicalTraceState r c B a n).1 :=
  congrArg Prod.fst (pair_trace_actual r c B a n)
def pairCoeff (r : R) (E Ep : Nat→R) (n : Nat) : PairAlg r := ⟨E n-r*Ep n,Ep n⟩
theorem pairCoeff_read (r : R) (E Ep : Nat→R) (n : Nat) :
    pairRead r (pairCoeff r E Ep n)=(E n-r*Ep n,Ep n) := rfl
theorem pairCoeff_total (r : R) (E Ep : Nat→R) (n : Nat) :
    D6CubicDetCore.total r (pairRead r (pairCoeff r E Ep n))=E n := by
  unfold D6CubicDetCore.total pairRead pairCoeff
  dsimp
  grind
theorem physical_pair_coeff_nonSplit (r : R) (A B C D : R×R×R) (E Ep : Nat→R)
    (cancel : CancelNat R) (e0 : pairCoeff r E Ep 0=1)
    (rec : ∀ n : Nat, n<81 →
      (@NatCast.natCast (PairAlg r) Lean.Grind.Semiring.natCast (n+1))*pairCoeff r E Ep (n+1) =
         D6NewtonCore.conv
           (signedTrace (pairFact r A.1 A.2.1 A.2.2) (pairFact r B.1 B.2.1 B.2.2)
             (pairFact r C.1 C.2.1 C.2.2) (pairFact r D.1 D.2.1 D.2.2))
           (pairCoeff r E Ep) 0 n) :
    ∀ n, pairRead r (coeffAt (normFour (pairFact r A.1 A.2.1 A.2.2)
      (pairFact r B.1 B.2.1 B.2.2) (pairFact r C.1 C.2.1 C.2.2)
      (pairFact r D.1 D.2.1 D.2.2)) n) =
       if n≤81 then (E n-r*Ep n,Ep n) else (0,0) := by
  intro n
  rw [Newton81_coeff_nonSplit _ _ _ _ (pairCoeff r E Ep) (pair_cancel r cancel) e0 rec]
  split <;> rfl
#print axioms pair_trace_transition
#print axioms pair_trace_seed
#print axioms pair_trace_actual
#print axioms pair_trace_read
#print axioms pairCoeff_total
#print axioms physical_pair_coeff_nonSplit
end D6NormBridge

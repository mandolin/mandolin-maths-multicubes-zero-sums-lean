import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Field.Basic
namespace D5InitialSeed
variable {K : Type*} [Field K]
structure Five where
  x1 : K
  x2 : K
  x3 : K
  x4 : K
  x5 : K

end D5InitialSeed
namespace D5InitialDegree
open D5InitialSeed

/-- Target P slots are coefficients (degree zero); only the three
    free seed coordinates c0,r,w contribute degree. -/
inductive E where
  | lit : Nat → E
  | pi : Fin 5 → E
  | c | r | w
  | add : E→E→E
  | sub : E→E→E
  | mul : E→E→E
  | neg : E→E
  | pow : E→Nat→E

def deg : E→Nat
  | .lit _ | .pi _ => 0
  | .c | .r | .w => 1
  | .add a b | .sub a b => max (deg a) (deg b)
  | .mul a b => deg a+deg b
  | .neg a => deg a
  | .pow a k => deg a*k

variable {K : Type*} [Field K]
def coeff (P : Five (K:=K)) (i:Fin 5) : K :=
  if i.val=0 then P.x1 else if i.val=1 then P.x2 else
  if i.val=2 then P.x3 else if i.val=3 then P.x4 else P.x5

def eval (P:Five (K:=K)) (c r w:K) : E→K
  | .lit n => n
  | .pi i => coeff P i
  | .c => c
  | .r => r
  | .w => w
  | .add a b => eval P c r w a+eval P c r w b
  | .sub a b => eval P c r w a-eval P c r w b
  | .mul a b => eval P c r w a*eval P c r w b
  | .neg a => -eval P c r w a
  | .pow a n => (eval P c r w a)^n

open E
def eT := mul (mul (lit 6) c) r
def eD := mul (lit 3) (pow r 2)
def eK := sub (sub (pow c 6) (lit 1)) (mul (lit 4) (pow w 3))
def s1 := sub (add (neg (mul eT (pow c 2))) eD) eK
def s2 := add eT (mul c (add eD eK))
def s3 := add (sub (neg (mul eT (pow c 2))) eD) eK
def s4 := sub eT (mul c (add eD eK))
def s5 := mul (mul (lit 2) eT) w

-- A=tau^-1 S in exactly the verified order.
def a1 := s2
def a2 := s3
def a3 := s1
def a4 := s4
def a5 := s5

def d0 := add (add (add (add (mul (pow a1 2) (pi 0))
  (mul (pow a2 2) (pi 1))) (mul (pow a3 2) (pi 2)))
  (mul (pow a4 2) (pi 3))) (mul (pow a5 2) (pi 4))
def q0 := add (add (add (add (mul (pow (pi 0) 2) a1)
  (mul (pow (pi 1) 2) a2)) (mul (pow (pi 2) 2) a3))
  (mul (pow (pi 3) 2) a4)) (mul (pow (pi 4) 2) a5)

def x0 := sub (mul d0 (pi 0)) (mul q0 a1)
def y0 := sub (mul d0 (pi 1)) (mul q0 a2)
def w0 := sub (mul d0 (pi 2)) (mul q0 a3)
def l0 := sub (mul d0 (pi 3)) (mul q0 a4)
def z0 := sub (mul d0 (pi 4)) (mul q0 a5)

def u0 := add x0 y0
def v0 := add w0 l0
def p0 := sub x0 y0
def q1 := sub w0 l0

-- All actual equations of each bad list, not just selected elements.
def bad1 : List E := [u0,v0]
def bad2 : List E := [mul u0 (add y0 w0),add (mul u0 p0) (mul v0 q1),
  mul v0 (add x0 l0)]
def bad3 : List E := [mul u0 p0,mul v0 q1]


end D5InitialDegree
namespace D5Sparse
abbrev Mon := Nat × Nat × Nat × Nat × Nat
abbrev Term := Mon × Int
abbrev Poly := List Term
def plus (a b:Mon):Mon := (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2.1+b.2.2.2.1,a.2.2.2.2+b.2.2.2.2)
def mzero : Mon := (0,0,0,0,0)
def mvar (j:Fin 5):Mon := if j=0 then (1,0,0,0,0) else if j=1 then (0,1,0,0,0) else if j=2 then (0,0,1,0,0) else if j=3 then (0,0,0,1,0) else (0,0,0,0,1)
def con (n:Int):Poly := [(mzero,n)]
def var (j:Fin 5):Poly := [(mvar j,1)]
def insert (t:Term) : Poly→Poly
  | [] => [t]
  | u::p => if t.1=u.1 then [(u.1,t.2+u.2)]++p else u::insert t p
def add (a:Poly) : Poly→Poly
  | [] => a
  | t::p => add (insert t a) p
def scale (n:Int) (a:Poly):Poly := a.map (fun t=>(t.1,n*t.2))
def mulTerm (t:Term)(p:Poly):Poly := p.map (fun u=>(plus t.1 u.1,t.2*u.2))
def mul (a:Poly) : Poly→Poly
  | [] => []
  | t::p => add (mul a p) (mulTerm t a)
def pow (a:Poly) : Nat→Poly
  | 0 => con 1
  | k+1 => mul (pow a k) a
def isZero (p:Poly):Bool := p.all (fun t=>t.2==0)

variable {K:Type*} [Field K]
def mev (x:Fin 5→K) (m:Mon):K :=
    x 0^m.1*x 1^m.2.1*x 2^m.2.2.1*x 3^m.2.2.2.1*x 4^m.2.2.2.2
def tev (x:Fin 5→K) (t:Term):K := (t.2:K)*mev x t.1
def ev (x:Fin 5→K) : Poly→K
  | [] => 0
  | t::p => tev x t+ev x p

theorem mev_plus (x:Fin 5→K) (a b:Mon) : mev x (plus a b)=mev x a*mev x b := by
  simp only [mev,plus,pow_add]
  ring

theorem ev_con (x:Fin 5→K)(n:Int) : ev x (con n)=n := by simp [con,ev,tev,mev,mzero]
theorem ev_var (x:Fin 5→K)(j:Fin 5) : ev x (var j)=x j := by
  fin_cases j <;> simp [var,ev,tev,mev,mvar]
theorem ev_insert (x:Fin 5→K) (t:Term) (p:Poly) :
    ev x (insert t p)=tev x t+ev x p := by
  induction p with
  | nil => simp [insert,ev]
  | cons u p ih =>
    by_cases h:t.1=u.1
    · simp only [insert,h,if_pos, List.singleton_append,ev,tev,Int.cast_add]
      ring
    · simp [insert,h,ev,ih]
      ring

theorem ev_add (x:Fin 5→K) (a b:Poly) : ev x (add a b)=ev x a+ev x b := by
  induction b generalizing a with
  | nil => simp [add,ev]
  | cons t p ih =>
    simp only [add,ih,ev_insert,ev]
    ring
theorem ev_scale (x:Fin 5→K) (n:Int) (a:Poly) : ev x (scale n a)=(n:K)*ev x a := by
  induction a with
  | nil => simp [scale,ev]
  | cons t p ih =>
    simp only [scale,List.map_cons,ev,tev,Int.cast_mul]
    change (n:K)*(t.2:K)*mev x t.1 + ev x (scale n p)=_
    rw [ih]
    ring
theorem ev_mulTerm (x:Fin 5→K)(t:Term)(p:Poly) :
    ev x (mulTerm t p)=tev x t*ev x p := by
  induction p with
  | nil => simp [mulTerm,ev]
  | cons u p ih =>
    simp only [mulTerm,List.map_cons,ev,tev,Int.cast_mul,mev_plus]
    change (t.2:K)*(u.2:K)*(mev x t.1*mev x u.1)+ev x (mulTerm t p)=_
    rw [ih]
    simp only [tev]
    ring
theorem ev_mul (x:Fin 5→K)(a b:Poly):ev x (mul a b)=ev x a*ev x b := by
  induction b with
  | nil => simp [mul,ev]
  | cons t p ih =>
    simp only [mul,ev_add,ih,ev_mulTerm,ev]
    ring
theorem ev_pow (x:Fin 5→K)(a:Poly)(n:Nat):ev x (pow a n)=ev x a^n := by
  induction n with
  | zero => simp [pow,ev_con]
  | succ n ih => simp [pow,ev_mul,ih,pow_succ]
theorem ev_isZero (x:Fin 5→K)(a:Poly)(h:isZero a=true):ev x a=0 := by
  induction a with
  | nil => rfl
  | cons t p ih =>
    have hh : t.2=0 ∧ isZero p=true := by simpa [isZero] using h
    simp [ev,tev,hh.1,ih hh.2]

#print axioms ev_isZero
#print axioms ev_mul
end D5Sparse
namespace D5ActualSparse
open D5InitialDegree
open D5InitialSeed
open D5Sparse
variable {K:Type*} [Field K]
def compile (c r w:Int):E→Poly
  | .lit n => con n
  | .pi i => var i
  | .c => con c
  | .r => con r
  | .w => con w
  | .add a b => add (compile c r w a) (compile c r w b)
  | .sub a b => add (compile c r w a) (scale (-1) (compile c r w b))
  | .mul a b => mul (compile c r w a) (compile c r w b)
  | .neg a => scale (-1) (compile c r w a)
  | .pow a n => D5Sparse.pow (compile c r w a) n

theorem ev_compile (P:Five (K:=K)) (c r w:Int) (e:E) :
  ev (coeff P) (compile c r w e)=D5InitialDegree.eval P c r w e := by
  induction e <;> simp_all [compile,D5InitialDegree.eval,ev_con,ev_var,ev_add,ev_scale,ev_mul,ev_pow,sub_eq_add_neg]

abbrev Sample := Int × Int × Int × E × Int
def row (s:Sample):Poly := scale s.2.2.2.2 (compile s.1 s.2.1 s.2.2.1 s.2.2.2.1)
def val (P:Five (K:=K))(s:Sample):K :=
  (s.2.2.2.2:K)*D5InitialDegree.eval P (s.1:K) (s.2.1:K) (s.2.2.1:K) s.2.2.2.1
def sumRows : List Sample→Poly
  | [] => []
  | s::ss => add (sumRows ss) (row s)
def sumVals (P:Five (K:=K)):List Sample→K
  | [] => 0
  | s::ss => sumVals P ss+val P s
theorem ev_sumRows (P:Five (K:=K))(ss:List Sample) :
  ev (coeff P) (sumRows ss)=sumVals P ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [sumRows,sumVals,row,val,ev_add,ev_scale,ev_compile,ih]
theorem check_sound (P:Five (K:=K)) (ss:List Sample)
    (h:isZero (sumRows ss)=true) : sumVals P ss=0 := by
  rw [←ev_sumRows]
  exact ev_isZero _ _ h
theorem sumVals_zero (P:Five (K:=K))(ss:List Sample)
    (h:∀s∈ss,D5InitialDegree.eval P (s.1:K) (s.2.1:K) (s.2.2.1:K) s.2.2.2.1=0) :
    sumVals P ss=0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs:=h s (by simp)
    rw [sumVals,ih (fun t ht=>h t (by simp [ht]))]
    simp [val,hs]
#print axioms ev_compile
#print axioms check_sound
#print axioms sumVals_zero
end D5ActualSparse
namespace D5ListDense
open D5Sparse D5InitialSeed D5InitialDegree D5ActualSparse
variable {K:Type*} [Field K]
def asSparse (mo:List Mon) (v:List Int):Poly := List.zip mo v
def lev (x:Fin 5→K) (mo:List Mon) (v:List Int):K := ev x (asSparse mo v)
def addV (a b:List Int):List Int := List.zipWith (·+·) a b
def scaleV (c:Int) (a:List Int):List Int := a.map (c*·)
def zeroV (n:Nat):List Int := List.replicate n 0
def allZeroV (a:List Int):Bool := a.all (·==0)
def combine (n:Nat):List (Int×List Int)→List Int
  | [] => zeroV n
  | t::ts => addV (scaleV t.1 t.2) (combine n ts)

theorem lev_cons (x:Fin 5→K)(m:Mon)(ms:List Mon)(v:Int)(vs:List Int) :
  lev x (m::ms) (v::vs)=(v:K)*mev x m + lev x ms vs := rfl
theorem lev_add (x:Fin 5→K)(mo:List Mon)(a b:List Int)
    (ha:a.length=mo.length) (hb:b.length=mo.length) :
    lev x mo (addV a b)=lev x mo a+lev x mo b := by
  induction mo generalizing a b with
  | nil => simp [lev,asSparse,ev]
  | cons m ms ih =>
    cases a with
    | nil => simp at ha
    | cons i is =>
      cases b with
      | nil => simp at hb
      | cons j js =>
        have hi : is.length=ms.length := by simpa using ha
        have hj : js.length=ms.length := by simpa using hb
        simp only [addV,List.zipWith_cons_cons,lev_cons,Int.cast_add]
        change ((i:K)+(j:K))*mev x m+lev x ms (addV is js)=_
        rw [ih _ _ hi hj]
        ring
theorem lev_scale (x:Fin 5→K)(mo:List Mon)(a:List Int)(c:Int) :
    lev x mo (scaleV c a)=(c:K)*lev x mo a := by
  induction mo generalizing a with
  | nil => simp [lev,asSparse,ev]
  | cons m ms ih =>
    cases a with
    | nil => simp [lev,asSparse,scaleV,ev]
    | cons i is =>
      simp only [scaleV,List.map_cons,lev_cons,Int.cast_mul]
      change (c:K)*(i:K)*mev x m+lev x ms (scaleV c is)=_
      rw [ih]
      ring
theorem lev_zero (x:Fin 5→K)(mo:List Mon)(n:Nat) :
    lev x mo (zeroV n)=0 := by
  induction mo generalizing n with
  | nil => simp [lev,asSparse,ev]
  | cons m ms ih =>
    cases n with
    | zero => simp [lev,asSparse,zeroV,ev]
    | succ n =>
      simpa only [zeroV,List.replicate_succ,lev_cons,Int.cast_zero,zero_mul,zero_add] using ih n

theorem combine_length (n:Nat)(rows:List (Int×List Int))
    (h:∀r∈rows,r.2.length=n) : (combine n rows).length=n := by
  induction rows with
  | nil => simp [combine,zeroV]
  | cons t ts ih =>
    have ht:=h t (by simp)
    have hs:=ih (fun r hr=>h r (by simp [hr]))
    simp [combine,addV,scaleV,List.length_zipWith,ht,hs]
def evalCombo (x:Fin 5→K)(mo:List Mon):List (Int×List Int)→K
  | [] => 0
  | t::ts => (t.1:K)*lev x mo t.2+evalCombo x mo ts

theorem lev_combine (x:Fin 5→K)(mo:List Mon)(rows:List (Int×List Int))
    (h:∀r∈rows,r.2.length=mo.length) :
    lev x mo (combine mo.length rows)=evalCombo x mo rows := by
  induction rows with
  | nil => simp [combine,evalCombo,lev_zero]
  | cons t ts ih =>
    have ht:=h t (by simp)
    have hs : ∀r∈ts,r.2.length=mo.length := fun r hr=>h r (by simp [hr])
    simp only [combine,evalCombo]
    rw [lev_add _ _ _ _ (by simp [scaleV,ht]) (combine_length _ _ hs),lev_scale,ih hs]

theorem lev_allZero (x:Fin 5→K)(mo:List Mon)(a:List Int)
    (h:allZeroV a=true):lev x mo a=0 := by
  induction mo generalizing a with
  | nil => simp [lev,asSparse,ev]
  | cons m ms ih =>
    cases a with
    | nil => simp [lev,asSparse,ev]
    | cons t ts =>
      have H:t=0 ∧ allZeroV ts=true := by simpa [allZeroV] using h
      simp [lev_cons,H.1,ih _ H.2]

theorem dense_list_identity (x:Fin 5→K)(mo:List Mon)(rows:List (Int×List Int))
    (hlen:∀r∈rows,r.2.length=mo.length)
    (hzero:allZeroV (combine mo.length rows)=true) : evalCombo x mo rows=0 := by
  rw [←lev_combine _ _ _ hlen]
  exact lev_allZero _ _ _ hzero

theorem sparse_list_sound (x:Fin 5→K)(p:Poly)(mo:List Mon)(v:List Int)
    (h:isZero (add p (scale (-1) (asSparse mo v)))=true) :
    ev x p=lev x mo v := by
  have H:=ev_isZero x _ h
  rw [ev_add,ev_scale] at H
  change ev x p+((-1:Int):K)*lev x mo v=0 at H
  simp at H
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using H)

theorem evalCombo_zip_last (x:Fin 5→K) (mo:List Mon)
    (cs:List Int)(rs:List (List Int))(a:Int)(t:List Int)
    (hlen:cs.length=rs.length)
    (hz:∀r∈rs,lev x mo r=0) :
    evalCombo x mo (List.zip (cs++[a]) (rs++[t]))=(a:K)*lev x mo t := by
  induction cs generalizing rs with
  | nil =>
    have hr:rs=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst rs
    simp [evalCombo]
  | cons c cs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      have hlen' : cs.length=rs.length := by simpa using hlen
      have h0:=hz r (by simp)
      have h1 : ∀u∈rs,lev x mo u=0 := fun u hu=>hz u (by simp [hu])
      simp [evalCombo,h0,ih rs hlen' h1]

theorem row_lev_eq (P:Five (K:=K))(c r w:Int)(e:E)(mo:List Mon)(v:List Int)
    (h:isZero (add (compile c r w e) (scale (-1) (asSparse mo v)))=true) :
    lev (coeff P) mo v = D5InitialDegree.eval P c r w e := by
  rw [←ev_compile]
  exact (sparse_list_sound _ _ _ _ h).symm

theorem checked_target_zero (P:Five (K:=K))(mo:List Mon)(cs:List Int)(rs:List (List Int))
    (a:Int)(t:List Int)(e:E)
    (hlen:cs.length=rs.length)
    (hrows:∀r∈rs,lev (coeff P) mo r=0)
    (hrowlength:∀r∈List.zip (cs++[a]) (rs++[t]),r.2.length=mo.length)
    (hzero:allZeroV (combine mo.length (List.zip (cs++[a]) (rs++[t])))=true)
    (ht:isZero (add (compile 0 0 0 e) (scale (-1) (asSparse mo t)))=true) :
    (a:K)*D5InitialDegree.eval P 0 0 0 e=0 := by
  have H:=dense_list_identity (coeff P) mo _ hrowlength hzero
  rw [evalCombo_zip_last _ _ _ _ _ _ hlen hrows,row_lev_eq P 0 0 0 e mo t ht] at H
  simpa using H

#print axioms checked_target_zero

#print axioms lev_add
#print axioms lev_combine
#print axioms dense_list_identity
#print axioms sparse_list_sound
end D5ListDense
namespace D5ActualSparse
open D5InitialSeed D5InitialDegree
variable {K:Type*} [Field K]
theorem sumVals_append (P:Five (K:=K)) (a b:List Sample) :
    sumVals P (a++b)=sumVals P a+sumVals P b := by
  induction a with
  | nil => simp [sumVals]
  | cons t ts ih =>
    simp only [List.cons_append,sumVals,ih]
    ring
theorem check_split (P:Five (K:=K)) (rows targets:List Sample)
    (h:D5Sparse.isZero (sumRows (rows++targets))=true)
    (hrows:∀s∈rows,D5InitialDegree.eval P (s.1:K) (s.2.1:K) (s.2.2.1:K) s.2.2.2.1=0) :
    sumVals P targets=0 := by
  have H:=check_sound P _ h
  rw [sumVals_append,sumVals_zero P rows hrows,zero_add] at H
  exact H
theorem check_single (P:Five (K:=K)) (rows:List Sample) (e:E) (s:Int)
    (h:D5Sparse.isZero (sumRows (rows++[(0,0,0,e,s)]))=true)
    (hrows:∀t∈rows,D5InitialDegree.eval P (t.1:K) (t.2.1:K) (t.2.2.1:K) t.2.2.2.1=0) :
    (s:K)*D5InitialDegree.eval P 0 0 0 e=0 := by
  have H:=check_split P rows [(0,0,0,e,s)] h hrows
  simpa [sumVals,val] using H
theorem actual_bad_vanish (P:Five (K:=K)) (rows:List Sample) (bad:List E)
    (hmem:∀t∈rows,t.2.2.2.1∈bad)
    (hbad:∀c r w:K,∀e∈bad,D5InitialDegree.eval P c r w e=0) :
    ∀t∈rows,D5InitialDegree.eval P (t.1:K) (t.2.1:K) (t.2.2.1:K) t.2.2.2.1=0 :=
  fun t ht=>hbad _ _ _ _ (hmem t ht)
#print axioms check_split
#print axioms check_single
#print axioms actual_bad_vanish
end D5ActualSparse

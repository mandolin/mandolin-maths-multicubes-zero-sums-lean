import D5ListDenseCore
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Ring.GrindInstances
namespace D5Nonvanishing
variable {K : Type*} [Field K]

/-- Low-to-high coefficients, Horner evaluation. Trailing zero
    coefficients are allowed. No polynomial normalization is assumed. -/
def eval (x : K) : List K → K
  | [] => 0
  | a::ps => a+x*eval x ps

def quot (r : K) : List K → List K
  | [] => []
  | [_] => []
  | _::b::ps => eval r (b::ps)::quot r (b::ps)

def AllZero : List K → Prop
  | [] => True
  | a::ps => a=0 ∧ AllZero ps

theorem quotient_length (r : K) (p : List K) :
    (quot r p).length=p.length-1 := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    cases ps with
    | nil => rfl
    | cons b bs =>
      simp only [quot,List.length_cons] at *
      omega

/-- Exact divided-difference polynomial, including repeated roots.
    The quotient construction has no division by x-r. -/
theorem difference_identity (r x : K) (p : List K) :
    eval x p-eval r p=(x-r)*eval x (quot r p) := by
  induction p with
  | nil => simp [eval,quot]
  | cons a ps ih =>
    cases ps with
    | nil => simp [eval,quot]
    | cons b bs =>
      change (a+x*eval x (b::bs))-(a+r*eval r (b::bs)) =
        (x-r)*(eval r (b::bs)+x*eval x (quot r (b::bs)))
      rw [add_sub_add_left_eq_sub]
      calc
        x*eval x (b::bs)-r*eval r (b::bs) =
          x*(eval x (b::bs)-eval r (b::bs))+(x-r)*eval r (b::bs) := by
            rw [mul_sub,sub_mul,sub_add_sub_cancel]
        _ = x*((x-r)*eval x (quot r (b::bs)))+(x-r)*eval r (b::bs) := by rw [ih]
        _ = (x-r)*(eval r (b::bs)+x*eval x (quot r (b::bs))) := by
          rw [mul_add]
          ac_rfl

theorem eval_all_zero (x:K) (p:List K) (h:AllZero p) : eval x p=0 := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    change a=0 ∧ AllZero ps at h
    simp [eval,h.1,ih h.2]

theorem all_zero_members (p:List K) (h:AllZero p) :
    ∀ a∈p,a=0 := by
  induction p with
  | nil => simp
  | cons a ps ih =>
    change a=0 ∧ AllZero ps at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact ih h.2 b hb

theorem root_and_zero_quot (r:K) (p:List K)
    (hroot : eval r p=0) (hq : AllZero (quot r p)) : AllZero p := by
  induction p with
  | nil => trivial
  | cons a ps ih =>
    cases ps with
    | nil =>
      change a=0 ∧ True
      exact ⟨by simpa [eval] using hroot,trivial⟩
    | cons b bs =>
      change eval r (b::bs)=0 ∧ AllZero (quot r (b::bs)) at hq
      have HH := ih hq.1 hq.2
      change a+r*eval r (b::bs)=0 at hroot
      rw [hq.1,mul_zero,add_zero] at hroot
      exact ⟨hroot,HH⟩

/-- A polynomial with at most N coefficients, zero at N distinct
    field elements, has every coefficient zero. No finite-field size
    bound is assumed; hence valid in all characteristics. -/
theorem all_zero_of_grid (xs:List K) (hn:xs.Nodup) (p:List K)
    (hlen:p.length≤xs.length) (hz:∀x∈xs,eval x p=0) : AllZero p := by
  induction xs generalizing p with
  | nil =>
    have hp : p=[] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst p
    trivial
  | cons r xs ih =>
    have hnod := List.nodup_cons.mp hn
    have hroot : eval r p=0 := hz r (by simp)
    have hlenq : (quot r p).length≤xs.length := by
      rw [quotient_length]
      simp only [List.length_cons] at hlen
      omega
    have hq : ∀x∈xs,eval x (quot r p)=0 := by
      intro x hx
      have E := difference_identity r x p
      rw [hz x (by simp [hx]),hroot,sub_self] at E
      have hn0 : x-r≠0 := fun H => hnod.1 (by rwa [← sub_eq_zero.mp H])
      exact (mul_eq_zero.mp E.symm).resolve_left hn0
    exact root_and_zero_quot r p hroot (ih hnod.2 (quot r p) hlenq hq)

theorem univ_grid_nonvanish (xs:List K) (hn:xs.Nodup) (p:List K)
    (hlen:p.length≤xs.length) (hp:∃a∈p,a≠0) :
    ∃x∈xs,eval x p≠0 := by
  classical
  by_contra H
  have hz : ∀x∈xs,eval x p=0 := by
    intro x hx
    by_contra h
    exact H ⟨x,hx,h⟩
  obtain ⟨a,ha,hanz⟩ := hp
  exact hanz (all_zero_members p (all_zero_of_grid xs hn p hlen hz) a ha)

end D5Nonvanishing

namespace D5InitialDegree
open D5InitialSeed E
theorem actual_degree_caps :
    ([a1,a2,a3,a4,a5].all (fun e=>decide (deg e≤7))=true) ∧
    deg d0≤14 ∧ deg q0≤7 ∧
    ([x0,y0,w0,l0,z0].all (fun e=>decide (deg e≤14))=true) ∧
    (bad1.all (fun e=>decide (deg e≤14))=true) ∧
    (bad2.all (fun e=>decide (deg e≤28))=true) ∧
    (bad3.all (fun e=>decide (deg e≤28))=true) := by decide

theorem chosen_seven_caps (e1 e2 e3:E)
    (h1:e1∈bad1) (h2:e2∈bad2) (h3:e3∈bad3) :
    let f := [d0,q0,c,r,e1,e2,e3]
    f.length=7 ∧ ∀ e∈f,deg e≤28 := by
  dsimp only
  have H1 : deg e1≤14 :=
    of_decide_eq_true ((List.all_eq_true.mp actual_degree_caps.2.2.2.2.1) e1 h1)
  have H2 : deg e2≤28 :=
    of_decide_eq_true ((List.all_eq_true.mp actual_degree_caps.2.2.2.2.2.1) e2 h2)
  have H3 : deg e3≤28 :=
    of_decide_eq_true ((List.all_eq_true.mp actual_degree_caps.2.2.2.2.2.2) e3 h3)
  refine ⟨rfl,?_⟩
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.le_trans actual_degree_caps.2.1 (by decide)
  · exact Nat.le_trans actual_degree_caps.2.2.1 (by decide)
  · decide
  · decide
  · omega
  · exact H2
  · exact H3


end D5InitialDegree
namespace D5InitialGrid
open D5InitialDegree
open D5InitialSeed
open D5Nonvanishing
variable {K : Type*} [Field K]

def addP : List K→List K→List K
  | [],bs => bs
  | as,[] => as
  | a::as,b::bs => (a+b)::addP as bs
def scaleP (a:K) (ps:List K) : List K := ps.map (fun b=>a*b)
def mulP : List K→List K→List K
  | [],_ => []
  | [a],bs => scaleP a bs
  | a::b::as,bs => addP (scaleP a bs) (0::mulP (b::as) bs)
def powP (as:List K) : Nat→List K
  | 0 => [1]
  | n+1 => mulP as (powP as n)

theorem eval_addP (x:K) (as bs:List K) :
    D5Nonvanishing.eval x (addP as bs)=D5Nonvanishing.eval x as+D5Nonvanishing.eval x bs := by
  induction as generalizing bs with
  | nil => simp [addP,D5Nonvanishing.eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [addP,D5Nonvanishing.eval]
    | cons b bs =>
      simp only [addP,D5Nonvanishing.eval,ih]
      grind

theorem eval_scaleP (x a:K) (ps:List K) :
    D5Nonvanishing.eval x (scaleP a ps)=a*D5Nonvanishing.eval x ps := by
  induction ps with
  | nil => simp [scaleP,D5Nonvanishing.eval]
  | cons b bs ih =>
    change a*b+x*D5Nonvanishing.eval x (scaleP a bs)=a*(b+x*D5Nonvanishing.eval x bs)
    rw [ih]
    grind

theorem eval_mulP (x:K) (as bs:List K) :
    D5Nonvanishing.eval x (mulP as bs)=D5Nonvanishing.eval x as*D5Nonvanishing.eval x bs := by
  induction as with
  | nil => simp [mulP,D5Nonvanishing.eval]
  | cons a as ih =>
    cases as with
    | nil => simp [mulP,eval_scaleP,D5Nonvanishing.eval]
    | cons b as =>
      rw [mulP,eval_addP,eval_scaleP]
      change a*D5Nonvanishing.eval x bs + (0+x*D5Nonvanishing.eval x (mulP (b::as) bs)) =
        (a+x*D5Nonvanishing.eval x (b::as))*D5Nonvanishing.eval x bs
      rw [ih]
      grind

theorem eval_powP (x:K) (as:List K) (n:Nat) :
    D5Nonvanishing.eval x (powP as n)=(D5Nonvanishing.eval x as)^n := by
  induction n with
  | zero => simp [powP,D5Nonvanishing.eval]
  | succ n ih => rw [powP,eval_mulP,ih,pow_succ]; exact mul_comm _ _

theorem addP_length (as bs:List K) :
    (addP as bs).length≤max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [addP]
  | cons a as ih =>
    cases bs with
    | nil => simp [addP]
    | cons b bs =>
      simp only [addP,List.length_cons]
      have E := ih bs
      omega

theorem scaleP_length (a:K) (ps:List K) : (scaleP a ps).length=ps.length := by
  simp [scaleP]

theorem mulP_length (as bs:List K) :
    (mulP as bs).length≤as.length+bs.length-1 := by
  induction as with
  | nil => simp [mulP]
  | cons a as ih =>
    cases as with
    | nil => simp [mulP,scaleP]
    | cons b as =>
      rw [mulP]
      have E := addP_length (scaleP a bs) (0::mulP (b::as) bs)
      rw [scaleP_length,List.length_cons] at E
      simp only [List.length_cons] at ih ⊢
      omega

theorem powP_length (as:List K) (d n:Nat) (h:as.length≤d+1) :
    (powP as n).length≤d*n+1 := by
  induction n with
  | zero => simp [powP]
  | succ n ih =>
    rw [powP,Nat.mul_succ]
    have E := mulP_length as (powP as n)
    omega

/-- Coefficient expansion with one chosen variable free, and all
    other seed variables temporarily fixed in the same field. -/
def coeffAlong (P:Five (K:=K)) (c r w:K) (i:Fin 3) : E→List K
  | .lit n => [n]
  | .pi j => [coeff P j]
  | .c => if i=0 then [0,1] else [c]
  | .r => if i=1 then [0,1] else [r]
  | .w => if i=2 then [0,1] else [w]
  | .add a b => addP (coeffAlong P c r w i a) (coeffAlong P c r w i b)
  | .sub a b => addP (coeffAlong P c r w i a) (scaleP (-1) (coeffAlong P c r w i b))
  | .mul a b => mulP (coeffAlong P c r w i a) (coeffAlong P c r w i b)
  | .neg a => scaleP (-1) (coeffAlong P c r w i a)
  | .pow a n => powP (coeffAlong P c r w i a) n

theorem coeffAlong_eval (P:Five (K:=K)) (c r w x:K) (i:Fin 3) (e:E) :
    D5Nonvanishing.eval x (coeffAlong P c r w i e)=
      D5InitialDegree.eval P (if i=0 then x else c) (if i=1 then x else r)
        (if i=2 then x else w) e := by
  induction e with
  | lit n => simp [coeffAlong,D5Nonvanishing.eval,D5InitialDegree.eval]
  | pi j => simp [coeffAlong,D5Nonvanishing.eval,D5InitialDegree.eval]
  | c => by_cases h:i=0 <;> simp [coeffAlong,h,D5Nonvanishing.eval,D5InitialDegree.eval]
  | r => by_cases h:i=1 <;> simp [coeffAlong,h,D5Nonvanishing.eval,D5InitialDegree.eval]
  | w => by_cases h:i=2 <;> simp [coeffAlong,h,D5Nonvanishing.eval,D5InitialDegree.eval]
  | add a b ha hb => simpa only [coeffAlong,eval_addP,D5InitialDegree.eval] using congrArg₂ (·+·) ha hb
  | sub a b ha hb => simp only [coeffAlong,eval_addP,eval_scaleP,ha,hb,D5InitialDegree.eval]; grind
  | mul a b ha hb => simpa only [coeffAlong,eval_mulP,D5InitialDegree.eval] using congrArg₂ (·*·) ha hb
  | neg a ha => simp only [coeffAlong,eval_scaleP,ha,D5InitialDegree.eval]; grind
  | pow a n ha => simp only [coeffAlong,eval_powP,ha,D5InitialDegree.eval]

/-- Formal degree reflection: structural degree of the actual
    source expression bounds every one-variable coefficient list. -/
theorem coeffAlong_length (P:Five (K:=K)) (c r w:K) (i:Fin 3) (e:E) :
    (coeffAlong P c r w i e).length≤deg e+1 := by
  induction e with
  | lit n => simp [coeffAlong,deg]
  | pi j => simp [coeffAlong,deg]
  | c => by_cases h:i=0 <;> simp [coeffAlong,h,deg]
  | r => by_cases h:i=1 <;> simp [coeffAlong,h,deg]
  | w => by_cases h:i=2 <;> simp [coeffAlong,h,deg]
  | add a b ha hb =>
    simp only [coeffAlong,deg]
    have H := addP_length (coeffAlong P c r w i a) (coeffAlong P c r w i b)
    omega
  | sub a b ha hb =>
    simp only [coeffAlong,deg]
    have H := addP_length (coeffAlong P c r w i a) (scaleP (-1) (coeffAlong P c r w i b))
    rw [scaleP_length] at H
    omega
  | mul a b ha hb =>
    simp only [coeffAlong,deg]
    have H := mulP_length (coeffAlong P c r w i a) (coeffAlong P c r w i b)
    omega
  | neg a ha => simpa only [coeffAlong,scaleP_length,deg] using ha
  | pow a n ha => exact powP_length (coeffAlong P c r w i a) (deg a) n ha

/-- Actual AST expression evaluated on a line in one seed
    coordinate: zero on a sufficiently long distinct grid means
    zero on all values of that coordinate. Other coordinates and P
    do not change. -/
theorem extend_one_coordinate (P:Five (K:=K)) (c r w:K) (i:Fin 3)
    (e:E) (xs:List K) (hn:xs.Nodup) (hl:deg e+1≤xs.length)
    (hz:∀x∈xs,D5InitialDegree.eval P (if i=0 then x else c)
      (if i=1 then x else r) (if i=2 then x else w) e=0) :
    ∀ x:K,D5InitialDegree.eval P (if i=0 then x else c)
      (if i=1 then x else r) (if i=2 then x else w) e=0 := by
  have hcoeff := all_zero_of_grid xs hn (coeffAlong P c r w i e)
    (Nat.le_trans (coeffAlong_length P c r w i e) hl)
    (fun x hx => (coeffAlong_eval P c r w x i e).trans (hz x hx))
  intro x
  rw [← coeffAlong_eval P c r w x i e]
  exact eval_all_zero x _ hcoeff

/-- Same actual three-dimensional grid, not a different point
    for different failure conditions. -/
theorem actual_grid_zero_transfer (P:Five (K:=K)) (e:E)
    (cs rs ws : List K)
    (hcn:cs.Nodup) (hrn:rs.Nodup) (hwn:ws.Nodup)
    (hcl:deg e+1≤cs.length) (hrl:deg e+1≤rs.length) (hwl:deg e+1≤ws.length)
    (hz:∀c∈cs,∀r∈rs,∀w∈ws,D5InitialDegree.eval P c r w e=0) :
    ∀ c r w:K,D5InitialDegree.eval P c r w e=0 := by
  have HC (r:K) (hr:r∈rs) (w:K) (hw:w∈ws) (c:K) :
      D5InitialDegree.eval P c r w e=0 := by
    have H := extend_one_coordinate P 0 r w 0 e cs hcn hcl
    exact H (fun x hx=>by simpa using hz x hx r hr w hw) c
  have HR (c:K) (w:K) (hw:w∈ws) (r:K) :
      D5InitialDegree.eval P c r w e=0 := by
    have H := extend_one_coordinate P c 0 w 1 e rs hrn hrl
    exact H (fun x hx=>by simpa using HC x hx w hw c) r
  intro c r w
  have H := extend_one_coordinate P c r 0 2 e ws hwn hwl
  exact H (fun x hx=>by simpa using HR c x hx r) w

/-- If actual geometry supplies one nonzero value over the field,
    the actual bounded grid contains a nonzero value. -/
theorem actual_grid_nonzero (P:Five (K:=K)) (e:E)
    (cs rs ws:List K)
    (hcn:cs.Nodup) (hrn:rs.Nodup) (hwn:ws.Nodup)
    (hcl:deg e+1≤cs.length) (hrl:deg e+1≤rs.length) (hwl:deg e+1≤ws.length)
    (hx:∃ c r w:K,D5InitialDegree.eval P c r w e≠0) :
    ∃c∈cs,∃r∈rs,∃w∈ws,D5InitialDegree.eval P c r w e≠0 := by
  classical
  by_contra H
  have HZ : ∀ c∈cs,∀ r∈rs,∀ w∈ws,D5InitialDegree.eval P c r w e=0 := by
    intro c hc r hr w hw
    by_contra H'
    exact H ⟨c,hc,r,hr,w,hw,H'⟩
  obtain ⟨c,r,w,h⟩ := hx
  exact h (actual_grid_zero_transfer P e cs rs ws hcn hrn hwn hcl hrl hwl HZ c r w)

/-- The exact seven-factor product for §1, after selecting a
    genuinely nonzero representative of each E-list. -/
def sevenProduct (e1 e2 e3:E) : E :=
  E.mul (E.mul (E.mul (E.mul (E.mul (E.mul d0 q0) E.c) E.r) e1) e2) e3

theorem sevenProduct_degree (e1 e2 e3:E)
    (h1:e1∈bad1) (h2:e2∈bad2) (h3:e3∈bad3) :
    deg (sevenProduct e1 e2 e3)≤196 := by
  have cap := (chosen_seven_caps e1 e2 e3 h1 h2 h3).2
  have H0 := cap d0 (by simp)
  have Hq := cap q0 (by simp)
  have Hc := cap E.c (by simp)
  have Hr := cap E.r (by simp)
  have H1 := cap e1 (by simp)
  have H2 := cap e2 (by simp)
  have H3 := cap e3 (by simp)
  change deg d0+deg q0+deg E.c+deg E.r+deg e1+deg e2+deg e3≤196
  omega

/-- Actual same-target finite-field good points. Geometry must
    supply a simultaneous nonzero point over an algebraically
    closed working field (e.g. algebraic closure of F_p). The lists
    cs,rs,ws can be the embedded F_p itself. All seven actual
    conditions then hold at ONE triple in the original field.
    The coarse degree threshold 196 < 1009 is actually checked. -/
theorem actual_seven_good_grid (P:Five (K:=K)) (e1 e2 e3:E)
    (h1:e1∈bad1) (h2:e2∈bad2) (h3:e3∈bad3)
    (cs rs ws:List K)
    (hcn:cs.Nodup) (hrn:rs.Nodup) (hwn:ws.Nodup)
    (hcl:197≤cs.length) (hrl:197≤rs.length) (hwl:197≤ws.length)
    (hgeom : ∃ c r w:K,
      D5InitialDegree.eval P c r w d0≠0 ∧ D5InitialDegree.eval P c r w q0≠0 ∧
      c≠0 ∧ r≠0 ∧ D5InitialDegree.eval P c r w e1≠0 ∧
      D5InitialDegree.eval P c r w e2≠0 ∧ D5InitialDegree.eval P c r w e3≠0) :
    ∃ c∈cs,∃ r∈rs,∃ w∈ws,
      D5InitialDegree.eval P c r w d0≠0 ∧ D5InitialDegree.eval P c r w q0≠0 ∧
      c≠0 ∧ r≠0 ∧ D5InitialDegree.eval P c r w e1≠0 ∧
      D5InitialDegree.eval P c r w e2≠0 ∧ D5InitialDegree.eval P c r w e3≠0 := by
  let e := sevenProduct e1 e2 e3
  have Hdeg : deg e≤196 := sevenProduct_degree e1 e2 e3 h1 h2 h3
  obtain ⟨c0,r0,w0,hd0,hq0,hc0,hr0,h01,h02,h03⟩ := hgeom
  have Hgeom : ∃ c r w:K,D5InitialDegree.eval P c r w e≠0 := by
    refine ⟨c0,r0,w0,?_⟩
    change D5InitialDegree.eval P c0 r0 w0 d0 *
      D5InitialDegree.eval P c0 r0 w0 q0 * c0 * r0 *
      D5InitialDegree.eval P c0 r0 w0 e1 *
      D5InitialDegree.eval P c0 r0 w0 e2 *
      D5InitialDegree.eval P c0 r0 w0 e3 ≠ 0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hd0 hq0) hc0) hr0) h01) h02) h03
  obtain ⟨c,hc,r,hr,w,hw,H⟩ := actual_grid_nonzero P e cs rs ws hcn hrn hwn
    (by omega) (by omega) (by omega) Hgeom
  change D5InitialDegree.eval P c r w d0 * D5InitialDegree.eval P c r w q0 * c * r *
    D5InitialDegree.eval P c r w e1 * D5InitialDegree.eval P c r w e2 *
    D5InitialDegree.eval P c r w e3 ≠ 0 at H
  refine ⟨c,hc,r,hr,w,hw,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (intro H0; simp [H0] at H)

end D5InitialGrid

namespace D5InitialCommonGood
open D5InitialSeed D5InitialDegree D5InitialGrid
variable {K:Type*} [Field K]

/-- Interpret each actual seed AST as a genuine multivariate
    polynomial over the same target coefficient field. -/
noncomputable def poly (P : Five (K:=K)) : E→MvPolynomial (Fin 3) K
  | .lit n => MvPolynomial.C n
  | .pi i => MvPolynomial.C (coeff P i)
  | .c => MvPolynomial.X 0
  | .r => MvPolynomial.X 1
  | .w => MvPolynomial.X 2
  | .add a b => poly P a+poly P b
  | .sub a b => poly P a-poly P b
  | .mul a b => poly P a*poly P b
  | .neg a => -poly P a
  | .pow a n => (poly P a)^n

theorem eval_poly (P:Five (K:=K)) (v:Fin 3→K) (e:E) :
    MvPolynomial.eval v (poly P e)=D5InitialDegree.eval P (v 0) (v 1) (v 2) e := by
  induction e <;> simp_all [poly,D5InitialDegree.eval]

theorem nonzero_poly_of_sample (P:Five (K:=K)) (e:E)
    (h:∃c r w:K,D5InitialDegree.eval P c r w e≠0) :
    poly P e≠0 := by
  obtain ⟨c,r,w,H⟩ := h
  intro hz
  let v : Fin 3→K := ![c,r,w]
  have E := eval_poly P v e
  rw [hz,map_zero] at E
  exact H E.symm

theorem common_nonzero_infinite [Infinite K] (P:Five (K:=K)) (e1 e2 e3:E)
    (hd:∃c r w:K,D5InitialDegree.eval P c r w d0≠0)
    (hq:∃c r w:K,D5InitialDegree.eval P c r w q0≠0)
    (h1:∃c r w:K,D5InitialDegree.eval P c r w e1≠0)
    (h2:∃c r w:K,D5InitialDegree.eval P c r w e2≠0)
    (h3:∃c r w:K,D5InitialDegree.eval P c r w e3≠0) :
    ∃c r w:K,D5InitialDegree.eval P c r w d0≠0 ∧
      D5InitialDegree.eval P c r w q0≠0 ∧ c≠0 ∧ r≠0 ∧
      D5InitialDegree.eval P c r w e1≠0 ∧ D5InitialDegree.eval P c r w e2≠0 ∧
      D5InitialDegree.eval P c r w e3≠0 := by
  classical
  let f := poly P d0*poly P q0*MvPolynomial.X 0*MvPolynomial.X 1*poly P e1*poly P e2*poly P e3
  have hf : f≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (nonzero_poly_of_sample P d0 hd) (nonzero_poly_of_sample P q0 hq))
      (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
      (nonzero_poly_of_sample P e1 h1)) (nonzero_poly_of_sample P e2 h2))
      (nonzero_poly_of_sample P e3 h3)
  have H : ∃ v:Fin 3→K,MvPolynomial.eval v f≠0 := by
    by_contra H0
    apply hf
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    by_contra Hv
    exact H0 ⟨v,Hv⟩
  obtain ⟨v,hv⟩ := H
  simp only [f,map_mul,eval_poly,MvPolynomial.eval_X] at hv
  refine ⟨v 0,v 1,v 2,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (intro hz; simp [hz] at hv)

/-- Actual coefficient vector mapped along a field embedding, in
    original order. -/
def mapFive {F K:Type*} [Field F] [Field K] (φ:F→+*K) (P:Five (K:=F)) : Five (K:=K) :=
  ⟨φ P.x1,φ P.x2,φ P.x3,φ P.x4,φ P.x5⟩

theorem coeff_map {F K:Type*} [Field F] [Field K]
    (φ:F→+*K) (P:Five (K:=F)) (i:Fin 5) :
    coeff (mapFive φ P) i=φ (coeff P i) := by
  fin_cases i <;> rfl

theorem eval_map {F K:Type*} [Field F] [Field K]
    (φ:F→+*K) (P:Five (K:=F)) (c r w:F) (e:E) :
    D5InitialDegree.eval (mapFive φ P) (φ c) (φ r) (φ w) e =
      φ (D5InitialDegree.eval P c r w e) := by
  induction e <;> simp_all [D5InitialDegree.eval,coeff_map]

theorem nonzero_sample_map {F K:Type*} [Field F] [Field K]
    (φ:F→+*K) (P:Five (K:=F)) (e:E)
    (h:∃c r w:F,D5InitialDegree.eval P c r w e≠0) :
    ∃c r w:K,D5InitialDegree.eval (mapFive φ P) c r w e≠0 := by
  obtain ⟨c,r,w,H⟩ := h
  refine ⟨φ c,φ r,φ w,?_⟩
  rw [eval_map]
  intro H0
  apply H
  exact φ.injective (by simpa using H0)

/-- Actual same-target finite-field common good point, with no
    geometric irreducibility/dominance premise. Each of the five
    nonzero sample hypotheses may be supplied independently by
    the explicit coefficient certificates. Over the algebraic
    closure the domain of multivariate polynomials gives ONE
    common good point. The actual source grid theorem then returns
    a single triple in the original finite field. -/
theorem finite_field_common_good {F:Type*} [Field F] [Fintype F]
    (P:Five (K:=F)) (e1 e2 e3:E)
    (h1:e1∈bad1) (h2:e2∈bad2) (h3:e3∈bad3)
    (hcard:197≤Fintype.card F)
    (hd:∃c r w:F,D5InitialDegree.eval P c r w d0≠0)
    (hq:∃c r w:F,D5InitialDegree.eval P c r w q0≠0)
    (he1:∃c r w:F,D5InitialDegree.eval P c r w e1≠0)
    (he2:∃c r w:F,D5InitialDegree.eval P c r w e2≠0)
    (he3:∃c r w:F,D5InitialDegree.eval P c r w e3≠0) :
    ∃c r w:F,D5InitialDegree.eval P c r w d0≠0 ∧
      D5InitialDegree.eval P c r w q0≠0 ∧ c≠0 ∧ r≠0 ∧
      D5InitialDegree.eval P c r w e1≠0 ∧
      D5InitialDegree.eval P c r w e2≠0 ∧
      D5InitialDegree.eval P c r w e3≠0 := by
  classical
  let φ : F→+*AlgebraicClosure F := algebraMap F _
  let Q := mapFive φ P
  let xs : List (AlgebraicClosure F) := (Finset.univ : Finset F).toList.map φ
  have hxs : xs.Nodup := List.Nodup.map φ.injective (Finset.nodup_toList _)
  have hxl : 197≤xs.length := by
    simpa [xs,Finset.length_toList] using hcard
  have hgeom := common_nonzero_infinite Q e1 e2 e3
    (nonzero_sample_map φ P d0 hd) (nonzero_sample_map φ P q0 hq)
    (nonzero_sample_map φ P e1 he1) (nonzero_sample_map φ P e2 he2)
    (nonzero_sample_map φ P e3 he3)
  obtain ⟨c,hc,r,hr,w,hw,hd0,hq0,hc0,hr0,he10,he20,he30⟩ :=
    actual_seven_good_grid Q e1 e2 e3 h1 h2 h3 xs xs xs hxs hxs hxs hxl hxl hxl hgeom
  obtain ⟨cf,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨rf,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨wf,_,rfl⟩ := List.mem_map.mp hw
  change D5InitialDegree.eval (mapFive φ P) (φ cf) (φ rf) (φ wf) d0≠0 at hd0
  change D5InitialDegree.eval (mapFive φ P) (φ cf) (φ rf) (φ wf) q0≠0 at hq0
  change D5InitialDegree.eval (mapFive φ P) (φ cf) (φ rf) (φ wf) e1≠0 at he10
  change D5InitialDegree.eval (mapFive φ P) (φ cf) (φ rf) (φ wf) e2≠0 at he20
  change D5InitialDegree.eval (mapFive φ P) (φ cf) (φ rf) (φ wf) e3≠0 at he30
  rw [eval_map] at hd0 hq0 he10 he20 he30
  exact ⟨cf,rf,wf,fun h=>hd0 (by simp [h]),fun h=>hq0 (by simp [h]),
    fun h=>hc0 (by simp [h]),fun h=>hr0 (by simp [h]),
    fun h=>he10 (by simp [h]),fun h=>he20 (by simp [h]),fun h=>he30 (by simp [h])⟩

#print axioms eval_poly
#print axioms common_nonzero_infinite
#print axioms eval_map
#print axioms finite_field_common_good
end D5InitialCommonGood

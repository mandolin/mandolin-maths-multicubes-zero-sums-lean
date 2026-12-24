import D6FSpectrum
import D6FTensor
import Mathlib.Tactic.LinearCombination
namespace GammaActualRawAST.Cof137
open Tensor Spectrum
variable {A : Type*} [CommRing A]
def sixTensorMul (d : Fin 16→A) (U V : Fin 16→Six A) (k : Fin 16) : Six A :=
  Six.sum fun ij : Fin 16×Fin 16 =>
    if xorAt ij.1 ij.2=k then (oldMul (U ij.1) (V ij.2)).scale (d (andAt ij.1 ij.2))
    else Six.zero
def sixTensorKp (ds : Fin 16→A) (K : Fin 16→Six A) : Nat→Fin 16→Six A
  | 0 => fun i=>if i=0 then ⟨1,0,0,0,0,0⟩ else Six.zero
  | n+1 => sixTensorMul ds (sixTensorKp ds K n) K

def eval3 (u : A) (p : P3 A) : A := p.1+u*p.2.1+u^2*p.2.2
def eval6 (u ii : A) (x : Six A) : A :=
  eval3 u (x.a,x.b,x.c)+ii*eval3 u (x.d,x.e,x.f)

theorem eval3_cub (u : A) (h : u^3=2) (p q : P3 A) :
    eval3 u (cub p q)=eval3 u p*eval3 u q := by
  unfold eval3 cub
  linear_combination -(p.2.1*q.2.2+p.2.2*q.2.1+u*p.2.2*q.2.2)*h
theorem eval6_oldMul (u ii : A) (hu : u^3=2) (hi : ii^2= -1) (x y : Six A) :
    eval6 u ii (oldMul x y)=eval6 u ii x*eval6 u ii y := by
  let a : P3 A := (x.a,x.b,x.c)
  let b : P3 A := (x.d,x.e,x.f)
  let c : P3 A := (y.a,y.b,y.c)
  let d : P3 A := (y.d,y.e,y.f)
  have t (p q : P3 A) :
      eval3 u (cub p q)=eval3 u p*eval3 u q := eval3_cub u hu p q
  calc
    _ = (eval3 u (cub a c)-eval3 u (cub b d))+ii*(eval3 u (cub a d)+eval3 u (cub b c)) := by
      simp only [a,b,c,d,oldMul,eval6,eval3]; ring
    _ = _ := by
      rw [t,t,t,t]
      change _ = (eval3 u a+ii*eval3 u b)*(eval3 u c+ii*eval3 u d)
      linear_combination -eval3 u b*eval3 u d*hi
theorem eval6_scale (u ii s : A) (x : Six A) :
    eval6 u ii (x.scale s)=s*eval6 u ii x := by simp [eval6,eval3,Six.scale,Six.map]; ring
theorem eval6_sum {ι : Type*} [Fintype ι] (u ii : A) (x : ι→Six A) :
    eval6 u ii (Six.sum x)=∑i,eval6 u ii (x i) := by
  simp only [eval6,eval3,Six.sum,mul_add,Finset.mul_sum,Finset.sum_add_distrib]

theorem exact_tensor_six_eval (u ii : A) (hu : u^3=2) (hi : ii^2= -1)
    (ds : Fin 16→A) (U V : Fin 16→Six A) (k : Fin 16) :
    eval6 u ii (sixTensorMul ds U V k)=
      tensorMul ds (fun i=>eval6 u ii (U i)) (fun i=>eval6 u ii (V i)) k := by
  classical
  rw [sixTensorMul,eval6_sum,Fintype.sum_prod_type]
  unfold tensorMul
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Prod.fst,Prod.snd]
  by_cases h : xorAt i j=k
  · rw [if_pos h,if_pos h,eval6_scale,eval6_oldMul u ii hu hi]
    ring
  · simp [h,eval6,eval3,Six.zero]

theorem exact_tensorKp_eval (u ii : A) (hu : u^3=2) (hi : ii^2= -1)
    (ds : Fin 16→A) (K : Fin 16→Six A) (n : Nat) (j : Fin 16) :
    eval6 u ii (sixTensorKp ds K n j)=tensorKp ds (fun i=>eval6 u ii (K i)) n j := by
  induction n generalizing j with
  | zero => simp only [sixTensorKp,tensorKp,tensorOne]; split_ifs <;> simp [eval6,eval3,Six.zero]
  | succ n ih => simp only [sixTensorKp,tensorKp,exact_tensor_six_eval u ii hu hi,ih]

def slotWithTensorPowers {F : Type*} [Field F] (x : Fin 137→F)
    (ds : Fin 16→F) (L : Fin 16→Six F) (n out : Six F) (K : Fin 16→Six F)
    (c : F) (j : Fin 4) : F×F×F×F :=
  slotViaPhysicalSpectrum x ds L n out (fun i=>sixTensorKp ds K i.val) c j
theorem actual_q_with_tensorPowers {F : Type*} [Field F] (x : Fin 137→F)
    (ds : Fin 16→F) (L : Fin 16→Six F) (n out : Six F) (K : Fin 16→Six F)
    (c : F) (j : Fin 4) :
    (slotWithTensorPowers x ds L n out K c j).1=(oldAdj out).1 := rfl
#print axioms exact_tensor_six_eval
#print axioms exact_tensorKp_eval
#print axioms actual_q_with_tensorPowers
end GammaActualRawAST.Cof137

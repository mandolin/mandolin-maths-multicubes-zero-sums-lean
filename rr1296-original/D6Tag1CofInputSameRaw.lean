import D6Tag1SameRawFibreSpecs
import D6Tag1CofactorPoint
set_option linter.all false
set_option maxHeartbeats 580000
namespace D6Tag1ActualUpperPorts
open D6FormalActualPorts GammaActualRawAST.Cof137 D6Tag1CofactorPoint
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
structure CofInputScalars (A : Type*) where
  R : A
  q : A
  mu : Fin 4→A
  sig : Fin 4→A
  lam : Fin 4→A
  b : Fin 4→A
  t2 : Fin 4→A
  t3 : Fin 4→A
  Q : Fin 4→Fin 6→A
def cofactorErrAt (raw : Fin 137→A) (c : CofInputScalars A) (j : Fin 4) : A :=
  let v := readBlock raw j
  let f := valFactor c.R (factorK j) v
  let δ := v.t^2+c.R*v.n
  4096*actualErr c.R f.d δ (factorK j : A) v.P v.Y v.Z v.L v.N
    (c.mu j) (c.sig j) (c.lam j) (c.b j) f.c f.B f.a
    (c.Q j 0) (c.Q j 1) (c.Q j 2) (c.Q j 3) (c.Q j 4) (c.Q j 5)
def cofactorFourPorts (raw : Fin 137→A) (c : CofInputScalars A) : FourLowerPorts A :=
  let p := fun j =>
    let v := readBlock raw j
    pointCoors c.R v (valFactor c.R (factorK j) v).d (c.mu j) (c.sig j) (c.lam j)
  ⟨fun j=>pConst (p j).1,fun j=>pConst (p j).2.1,fun j=>pConst (p j).2.2,fun j=>pConst (cofactorErrAt raw c j)⟩
structure CofRegularWitness (raw : Fin 137→A) (c : CofInputScalars A) (j : Fin 4) : Prop where
  one : let v := readBlock raw j; c.mu j^2-(v.t^2+c.R*v.n)*c.lam j^2=c.q*c.Q j 0
  two : let v := readBlock raw j; c.mu j*c.sig j-(v.t^2+c.R*v.n)*c.lam j*c.b j=c.q*c.Q j 1
  three : let v := readBlock raw j; c.sig j^2-(v.t^2+c.R*v.n)*c.b j^2=c.q*c.Q j 2
  four : c.lam j*c.mu j-c.b j*c.t2 j=c.q*c.Q j 3
  five : c.lam j*c.t2 j-c.b j*c.t3 j=c.q*c.Q j 4
  six : c.lam j*c.sig j-c.b j*c.mu j=c.q*c.Q j 5
  last : let f := valFactor c.R (factorK j) (readBlock raw j)
    c.t3 j=f.c*c.t2 j-c.R*f.B*c.mu j+c.R*f.a*c.sig j
theorem cofactorPorts_regular (φ : A→+*K) (d : Fin 364→A)
    (raw : Fin 137→A) (c : CofInputScalars A) (j : Fin 4) (h : CofRegularWitness raw c j) :
    let p := cofactorFourPorts raw c
    value φ d (p.x j)^3+(if j=3 then 4 else 16)*value φ d (p.z j)^3-
      value φ d (p.y j)^2*value φ d (p.z j)=φ c.q*value φ d (p.E j) := by
  let v := readBlock raw j
  let k := (factorK j : A)
  let δ := v.t^2+c.R*v.n
  let f := valFactor c.R (factorK j) v
  have hb := actual_point_ideal_residual c.R c.q δ k v.P v.Y v.Z v.L v.N
    (c.mu j) (c.sig j) (c.lam j) (c.b j) (c.t2 j) (c.t3 j)
    (c.Q j 0) (c.Q j 1) (c.Q j 2) (c.Q j 3) (c.Q j 4) (c.Q j 5)
    h.one h.two h.three h.four h.five h.six h.last
  dsimp only at hb
  change (c.R*v.P*c.mu j-f.d*v.L*c.sig j)^3+k*(c.R*v.Z*c.mu j-f.d*v.N*c.sig j)^3-
    (v.Y*c.lam j)^2*(c.R*v.Z*c.mu j-f.d*v.N*c.sig j)=
      c.q*actualErr c.R f.d δ k v.P v.Y v.Z v.L v.N (c.mu j) (c.sig j) (c.lam j) (c.b j) f.c f.B f.a
      (c.Q j 0) (c.Q j 1) (c.Q j 2) (c.Q j 3) (c.Q j 4) (c.Q j 5) at hb
  have hb1 := integral_tower_scaling c.q k (c.R*v.P*c.mu j-f.d*v.L*c.sig j) (v.Y*c.lam j)
    (c.R*v.Z*c.mu j-f.d*v.N*c.sig j)
    (actualErr c.R f.d δ k v.P v.Y v.Z v.L v.N (c.mu j) (c.sig j) (c.lam j) (c.b j) f.c f.B f.a
      (c.Q j 0) (c.Q j 1) (c.Q j 2) (c.Q j 3) (c.Q j 4) (c.Q j 5))
    (by simpa only [pow_two] using hb)
  have hk : φ k=if j=3 then 4 else 16 := by fin_cases j <;> simp [k,factorK,map_ofNat]
  have hm := congrArg φ hb1
  simpa only [cofactorFourPorts,cofactorErrAt,pointCoors,value_const,map_mul,map_add,map_sub,map_pow,map_ofNat,hk,show (16:A)^3=4096 by norm_num] using hm
#print axioms cofactorPorts_regular
end D6Tag1ActualUpperPorts





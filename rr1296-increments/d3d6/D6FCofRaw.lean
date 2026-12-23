import D6FRawAST
namespace GammaActualRawAST.Cof137
open IntegralTower137
variable {r : Type*} [Fintype r] [DecidableEq r]
abbrev G (r : Type*) := Gate r (Fin 137)
def phaseIndex (j : Fin 4) (i : Fin 7) : Fin 137 := ⟨12+7*j.val+i.val, by omega⟩
def phaseIn (j : Fin 4) (i : Fin 7) : G r := actualGate (phaseIndex j i)

structure Block (A : Type*) where
  t : A
  n : A
  P : A
  Y : A
  Z : A
  L : A
  N : A
def readBlock {A : Type*} [CommRing A] (x : Fin 137→A) (j : Fin 4) : Block A :=
  ⟨inputEmbed x (phaseIndex j 0),inputEmbed x (phaseIndex j 1),
   inputEmbed x (phaseIndex j 2),inputEmbed x (phaseIndex j 3),
   inputEmbed x (phaseIndex j 4),inputEmbed x (phaseIndex j 5),inputEmbed x (phaseIndex j 6)⟩

def factorK (j : Fin 4) : Int := if j.val=3 then 4 else 16

structure Fact (A : Type*) where
  c : A
  B : A
  a : A
  d : A

def valFactor {A : Type*} [CommRing A] (r0 : A) (k : Int) (v : Block A) : Fact A :=
  let δ:= v.t^2+r0*v.n
  let a := v.L^3+(k:A)*v.N^3
  let b := 3*r0*(v.P*v.L^2+(k:A)*v.Z*v.N^2)
  let c := 3*r0^2*δ*(v.L*v.P^2+(k:A)*v.N*v.Z^2)-v.Y^2*v.N
  let d1 := r0^2*δ*(v.P^3+(k:A)*v.Z^3)-v.Y^2*v.Z
  ⟨c,δ*b*d1,a*δ*r0*d1*d1,r0*d1⟩

instance : Add (G r) := ⟨.add⟩
instance : Neg (G r) := ⟨.neg⟩
instance : Sub (G r) := ⟨fun a b=>.add a (.neg b)⟩
instance : Mul (G r) := ⟨.mul⟩
instance : Pow (G r) Nat := ⟨.pow⟩
instance (n : Nat) : OfNat (G r) n := ⟨.literal n⟩
def gateFactor (r0 : G r) (j : Fin 4) : Fact (G r) :=
  let t := phaseIn j 0
  let n := phaseIn j 1
  let P := phaseIn j 2
  let Y := phaseIn j 3
  let Z := phaseIn j 4
  let L := phaseIn j 5
  let N := phaseIn j 6
  let k : G r := .literal (factorK j)
  let δ:=t^2+r0*n
  let a := L^3+k*N^3
  let b := 3*r0*(P*L^2+k*Z*N^2)
  let c := 3*r0^2*δ*(L*P^2+k*N*Z^2)-Y^2*N
  let d1 := r0^2*δ*(P^3+k*Z^3)-Y^2*Z
  ⟨c,δ*b*d1,a*δ*r0*d1*d1,r0*d1⟩

variable {A : Type*} [CommRing A]
def Fact.map (f : A→Port r A) (a : Fact A) : Fact (Port r A) := ⟨f a.c,f a.B,f a.a,f a.d⟩
def Fact.run (v : Fact (G r)) (roots : r→A) (x : Fin 137→A) : Fact (Port r A) :=
  ⟨v.c.run roots x,v.B.run roots x,v.a.run roots x,v.d.run roots x⟩
@[simp] theorem pmul_plain (a b : A) : pmul (plain a : Port r A) (plain b)=plain (a*b) := rfl
@[simp] theorem ppow_plain (a : A) (n : Nat) : ppow (plain a : Port r A) n=plain (a^n) := by simp [ppow,plain]
@[simp] theorem pneg_plain (a : A) : pneg (plain a : Port r A)=plain (-a) := rfl

@[simp] theorem add_run (a b : G r) (ρ : r→A) (x : Fin 137→A) :
    (a+b).run ρ x=padd ρ (a.run ρ x) (b.run ρ x) := rfl
@[simp] theorem sub_run (a b : G r) (ρ : r→A) (x : Fin 137→A) :
    (a-b).run ρ x=padd ρ (a.run ρ x) (pneg (b.run ρ x)) := rfl
@[simp] theorem pow_run (a : G r) (n : Nat) (ρ : r→A) (x : Fin 137→A) :
    (a^n).run ρ x=ppow (a.run ρ x) n := rfl
@[simp] theorem mul_run (a b : G r) (ρ : r→A) (x : Fin 137→A) :
    (a*b).run ρ x=pmul (a.run ρ x) (b.run ρ x) := rfl
@[simp] theorem num_run (n : Nat) (ρ : r→A) (x : Fin 137→A) :
    (OfNat.ofNat n : G r).run ρ x=plain (n:A) := by
  change plain (((n:Int):A)) = _
  simp
@[simp] theorem phase_run (j : Fin 4) (i : Fin 7) (ρ : r→A) (x : Fin 137→A) :
    (phaseIn j i : G r).run ρ x=plain (inputEmbed x (phaseIndex j i)) :=
  raw137_entry_exact ρ x (phaseIndex j i)

theorem actual_four_cof_factor (r0 : G r) (R : A) (j : Fin 4)
    (ρ : r→A) (x : Fin 137→A) (hR : r0.run ρ x=plain R) :
    (gateFactor r0 j).run ρ x=(valFactor R (factorK j) (readBlock x j)).map plain := by
  simp [Fact.run,Fact.map,gateFactor,valFactor,readBlock,Gate.run,add_plain,hR,sub_eq_add_neg]

structure Phase (A : Type*) where
  tau : A
  ds : A
  err : A
def phaseStep (r0 t n : A) (T : List (Phase A)) : List (Phase A) :=
  let δ:=t*t+r0*n
  T ++ T.map (fun a=>⟨a.tau*t,a.ds*δ,a.err*δ+a.tau^2*n⟩)
def phaseTape (r0 : A) (b : List (Block A)) : List (Phase A) :=
  b.foldl (fun a p=>phaseStep r0 p.t p.n a) [⟨1,1,0⟩]
theorem step_preserves (r0 t n : A) (Q : List (Phase A))
    (h : ∀a∈Q,a.ds=a.tau^2+r0*a.err) :
    ∀a∈phaseStep r0 t n Q,a.ds=a.tau^2+r0*a.err := by
  intro a ha
  rcases List.mem_append.mp ha with h0|h1
  · exact h a h0
  · rcases List.mem_map.mp h1 with ⟨b,hb,rfl⟩
    dsimp
    rw [h b hb]
    ring
theorem tape_preserves (r0 : A) (Q : List (Phase A))
    (h : ∀a∈Q,a.ds=a.tau^2+r0*a.err) (b : List (Block A)) :
    ∀a∈ b.foldl (fun a p=>phaseStep r0 p.t p.n a) Q, a.ds=a.tau^2+r0*a.err := by
  induction b generalizing Q with
  | nil => exact h
  | cons p b ih => exact ih _ (step_preserves r0 p.t p.n Q h)
theorem actual_four_phase_tape (r0 : A) (x : Fin 137→A) :
    ∀a ∈ phaseTape r0 (List.ofFn (readBlock x)),a.ds=a.tau^2+r0*a.err := by
  apply tape_preserves
  simp
theorem phaseStep_length (r0 t n : A) (Q : List (Phase A)) :
    (phaseStep r0 t n Q).length=2*Q.length := by
  simp [phaseStep]; omega
theorem tape_length (r0 : A) (Q : List (Phase A)) (b : List (Block A)) :
    (b.foldl (fun a p=>phaseStep r0 p.t p.n a) Q).length=2^b.length*Q.length := by
  induction b generalizing Q with
  | nil => simp
  | cons p b ih =>
    simp only [List.foldl_cons, List.length_cons, ih,phaseStep_length]
    ring
theorem actual_phase_tape16 (r0 : A) (x : Fin 137→A) :
    (phaseTape r0 (List.ofFn (readBlock x))).length=16 := by
  rw [phaseTape,tape_length]
  simp
#print axioms actual_four_cof_factor
#print axioms actual_four_phase_tape
#print axioms actual_phase_tape16

def pointCoors {A : Type*} [CommRing A] (R : A) (v : Block A)
    (d mu s lm : A) : A × A × A :=
  (16*(R*v.P*mu-d*v.L*s),16*(v.Y*lm),16*(R*v.Z*mu-d*v.N*s))
def actualPointGate (r0 mu sig lm : G r) (j : Fin 4) : G r × G r × G r :=
  let ff := gateFactor r0 j
  ((.literal 16 : G r)*(r0*phaseIn j 2*mu-ff.d*phaseIn j 5*sig),
   (.literal 16 : G r)*(phaseIn j 3*lm),
   (.literal 16 : G r)*(r0*phaseIn j 4*mu-ff.d*phaseIn j 6*sig))
theorem actual_four_point_scaled (r0 mu sig lm : G r) (R M S L : A) (j : Fin 4)
    (ρ : r→A) (x : Fin 137→A)
    (hR : r0.run ρ x=plain R) (hm : mu.run ρ x=plain M)
    (hs : sig.run ρ x=plain S) (hl : lm.run ρ x=plain L) :
    let P := actualPointGate r0 mu sig lm j
    let p := pointCoors R (readBlock x j) (valFactor R (factorK j) (readBlock x j)).d M S L
    (P.1.run ρ x,P.2.1.run ρ x,P.2.2.run ρ x)=(plain p.1,plain p.2.1,plain p.2.2) := by
  have hd := congrArg Fact.d (actual_four_cof_factor r0 R j ρ x hR)
  change (gateFactor r0 j).d.run ρ x=plain _ at hd
  simp [actualPointGate,pointCoors,readBlock,Gate.run,add_plain,sub_eq_add_neg,hR,hm,hs,hl,hd]
#print axioms actual_four_point_scaled

/-- The first three moments are (m0,m1,m2)=(0,1,c). Iterate the same three-register update
    as the actual production list, without materializing any 81-step gate tree. -/
def momentState (R : A) (ff : Fact A) : Nat → A×A×A
  | 0 => (0,1,ff.c)
  | n+1 =>
    let t:=momentState R ff n
    (t.2.1,t.2.2,ff.c*t.2.2-R*ff.B*t.2.1+R*ff.a*t.1)
def gateMomentState (R : G r) (ff : Fact (G r)) : Nat → G r×G r×G r
  | 0 => (.literal 0,.literal 1,ff.c)
  | n+1 =>
    let t:=gateMomentState R ff n
    (t.2.1,t.2.2,ff.c*t.2.2-R*ff.B*t.2.1+R*ff.a*t.1)
theorem actual_moments_register (r0 : G r) (R : A)
    (j : Fin 4) (ρ : r→A) (x : Fin 137→A)
    (hR : r0.run ρ x=plain R) (n : Nat) :
    let t := gateMomentState r0 (gateFactor r0 j) n
    let w := momentState R (valFactor R (factorK j) (readBlock x j)) n
    (t.1.run ρ x,t.2.1.run ρ x,t.2.2.run ρ x)=(plain w.1,plain w.2.1,plain w.2.2) := by
  have ht := actual_four_cof_factor r0 R j ρ x hR
  have hc := congrArg Fact.c ht
  have hb := congrArg Fact.B ht
  have ha := congrArg Fact.a ht
  change (gateFactor r0 j).c.run ρ x=plain _ at hc
  change (gateFactor r0 j).B.run ρ x=plain _ at hb
  change (gateFactor r0 j).a.run ρ x=plain _ at ha
  induction n with
  | zero => simp [gateMomentState,momentState,Gate.run,hc]
  | succ n ih =>
    dsimp only at ih
    have h0 := congrArg Prod.fst ih
    have h1 := congrArg (fun p=>p.2.1) ih
    have h2 := congrArg (fun p=>p.2.2) ih
    dsimp only at h0 h1 h2
    simp [gateMomentState,momentState,h0,h1,h2,hc,hb,ha,hR,add_plain,sub_eq_add_neg]
#print axioms actual_moments_register
end GammaActualRawAST.Cof137

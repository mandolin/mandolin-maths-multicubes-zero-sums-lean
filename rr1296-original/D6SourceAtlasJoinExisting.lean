import D6SourceAtlasGamma364
namespace D6ActualAtlasJoin
structure Quad (R : Type) where
  n : R
  h : R
  s : R
  z : R
  q : R

variable {R : Type} [Lean.Grind.CommRing R]
def err (x : Quad R) : R := 4*x.z^3-x.s^6+x.h^6-x.n*x.q
def neutral : Quad R := ⟨1,0,0,0,0⟩
def joint (x y : Quad R) : Quad R :=
  let ⟨n,H,S,Z,Q⟩ := x
  let ⟨m,G,U,V,T⟩ := y
  ⟨n*m,m*H+n*G,m*S+n*U,m*m*Z+n*n*V,
    m^5*Q+n^5*T+12*m*n*(m*m*Z*Z*V+n*n*Z*V*V)
    +6*m^4*(H^5*G-S^5*U)
    +15*m^3*n*(H^4*G^2-S^4*U^2)
    +20*m^2*n^2*(H^3*G^3-S^3*U^3)
    +15*m*n^3*(H^2*G^4-S^2*U^4)
    +6*n^4*(H*G^5-S*U^5)⟩
theorem actual_joint_err (x y : Quad R) :
    err (joint x y) = y.n^6*err x+x.n^6*err y := by
  cases x
  cases y
  simp only [err,joint]
  grind
theorem actual_joint_neutral_right (x : Quad R) : joint x neutral = x := by
  cases x
  simp only [joint,neutral, Quad.mk.injEq]
  grind
theorem actual_joint_neutral_left (x : Quad R) : joint neutral x = x := by
  cases x
  simp only [joint,neutral, Quad.mk.injEq]
  grind

def literal (gamma : Nat → R → Quad R) (select : Nat → R)
    (acc : Quad R) (tags : List Nat) : Quad R :=
  tags.foldl (fun a j => joint a (gamma j (select j))) acc
def compact [DecidableEq R] (gamma : Nat → R → Quad R) (select : Nat → R)
    (acc : Quad R) (tags : List Nat) : Quad R :=
  tags.foldl (fun a j => if select j = 0 then a else joint a (gamma j (select j))) acc

theorem actual_literal_valid (gamma : Nat → R → Quad R) (select : Nat → R)
    (acc : Quad R) (tags : List Nat) (ha : err acc = 0)
    (hgamma : ∀ j, j ∈ tags → err (gamma j (select j)) = 0) :
    err (literal gamma select acc tags) = 0 := by
  induction tags generalizing acc with
  | nil => exact ha
  | cons j js ih =>
    apply ih
    · rw [actual_joint_err, ha, hgamma j (by simp)]
      grind
    · intro k hk
      exact hgamma k (by simp [hk])

theorem actual_compact_eq_literal [DecidableEq R]
    (gamma : Nat → R → Quad R) (select : Nat → R) (acc : Quad R) (tags : List Nat)
    (hneutral : ∀ j, j ∈ tags → select j = 0 → gamma j (select j) = neutral) :
    compact gamma select acc tags = literal gamma select acc tags := by
  induction tags generalizing acc with
  | nil => rfl
  | cons j js ih =>
    change compact gamma select (if select j = 0 then acc else joint acc (gamma j (select j))) js
      = literal gamma select (joint acc (gamma j (select j))) js
    have heq : (if select j = 0 then acc else joint acc (gamma j (select j))) =
        joint acc (gamma j (select j)) := by
      split
      · rename_i hz
        rw [hneutral j (by simp) hz,actual_joint_neutral_right]
      · rfl
    rw [heq]
    exact ih _ (by intro k hk; exact hneutral k (by simp [hk]))

#print axioms actual_joint_err
#print axioms actual_literal_valid
#print axioms actual_compact_eq_literal
def low2 : List (Nat × Bool) := [(0,true),(1,false),(2,false),(2,true),(3,true)]
def old : List Nat :=
  (low2.flatMap fun p => (List.range 4).flatMap fun b =>
    (List.range 3).map fun o => 3*(2*(4*p.1+b)+p.2.toNat)+o) ++ (List.range 15).map (96+·)
theorem actual_count_and_bounds : old.length = 75 ∧ old.Nodup ∧
    (old.take 60).all (· < 96) = true ∧ old.drop 60 = (List.range 15).map (96+·) := by decide +kernel

def expand (x : List Int) : List Int := x.take 338 ++ List.replicate 22 0 ++ x.drop 338
def rise (x : List Int) := expand (x ++ [1])
def line (x : List Int) := x.take 2 ++ List.replicate 511 0
theorem actual_atlas_expand_len (x : List Int) (hx : x.length = 490) : (rise x).length = 513 := by
  simp [rise,expand,hx]
theorem actual_atlas_line_len (x : List Int) (hx : x.length = 2) : (line x).length = 513 := by
  simp only [line,List.length_append,List.length_take,List.length_replicate,hx]; decide
#print axioms actual_count_and_bounds
#print axioms actual_atlas_expand_len
#print axioms actual_atlas_line_len
def f6 (x y n : R) : R :=
    6*x^5*y + 15*x^4*y^2*n + 20*x^3*y^3*n^2
    +15*x^2*y^4*n^3 + 6*x*y^5*n^4 + y^6*n^5
def cerr (x y n : R) : R := y*(3*x*x+3*n*x*y+n*n*y*y)
def normalize (x : Quad R) (h a b c : R) : Quad R :=
    ⟨x.n,h*x.h+x.n*a,h*x.s+x.n*b,h*h*x.z+x.n*c,
      h^6*x.q + 4*cerr (h*h*x.z) c x.n - f6 (h*x.s) b x.n + f6 (h*x.h) a x.n⟩
theorem actual_zero_normalizer (x : Quad R) :
    normalize x 0 0 0 0 = ⟨x.n,0,0,0,0⟩ := by
  cases x
  simp only [normalize,f6,cerr,Quad.mk.injEq]
  grind
theorem actual_gamma_neutral_from_modulus_one (x : Quad R) (hn : x.n = 1) :
    normalize x 0 0 0 0 = neutral := by rw [actual_zero_normalizer,hn]; rfl

def gammaNeutralPose (rr : List Int) : List Int :=
    [1] ++ List.replicate 135 0 ++ [1] ++ rr ++ List.replicate 11 0 ++ [0,1] ++
    List.replicate 9 0 ++ [1] ++ List.replicate 32 0 ++ [1] ++ List.replicate 8 0 ++
    List.replicate 32 0 ++ [1] ++ List.replicate 4 0
theorem actual_neutral_port_exact (rr : List Int) (hlen : rr.length = 126) :
    (gammaNeutralPose rr).length = 364 ∧
    (gammaNeutralPose rr).drop 327 = List.replicate 32 0 ++ [1,0,0,0,0] := by
  constructor
  · simp only [gammaNeutralPose, List.length_append,List.length_cons,List.length_nil,List.length_replicate,hlen]
  · have drop_eq (a b : List Int) (ha : a.length = 327) :
        (a ++ b).drop 327 = b := by rw [←ha, List.drop_left]
    -- The actual frozen phi tail starts at slot 327.
    rw [show gammaNeutralPose rr =
        ([1] ++ List.replicate 135 0 ++ [1] ++ rr ++ List.replicate 11 0 ++ [0,1] ++
        List.replicate 9 0 ++ [1] ++ List.replicate 32 0 ++ [1] ++ List.replicate 8 0)
        ++ (List.replicate 32 0 ++ [1] ++ List.replicate 4 0) by
          unfold gammaNeutralPose; simp only [List.append_assoc]]
    rw [drop_eq]
    · rfl
    · simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,hlen]

#print axioms actual_gamma_neutral_from_modulus_one
#print axioms actual_neutral_port_exact
end D6ActualAtlasJoin

namespace D6AtlasNeutralActual
open D6ActualAtlasJoin
def toQuad (v : ℤ×ℤ×ℤ×ℤ×ℤ) : Quad ℤ := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩
def splice (neutralRaw input : Fin 364→ℤ) (e : ℤ) (i : Fin 364) : ℤ :=
  if 327 ≤ i.val ∧ i.val < 360 then (if i.val=359 then 1 else 0)
  else neutralRaw i+(input i-neutralRaw i)*e
theorem actual_zero_splice (base input : Fin 364→ℤ) (h : ∀ i : Fin 364,
    327 ≤ i.val → i.val < 360 → base i=(if i.val=359 then 1 else 0)) :
    splice base input 0=base := by
  funext i
  unfold splice
  split
  · rename_i hi
    exact (h i hi.1 hi.2).symm
  · simp

end D6AtlasNeutralActual

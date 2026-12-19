import Multicubes.RR1296Dimensions
namespace Multicubes
def rrColumnCount (n : ℕ) := 3*n-3
def rrRowCount (n : ℕ) := 3*n-9
def rrBlockRows : List ℕ := [3,3,6,6,2,4,8,8,2]
theorem rr_master_rows : rrBlockRows.sum = 42 := by decide
theorem rr_master_cols : rrColumnCount 23 = 66 := by decide
theorem rr_first_free_columns :
    ([18,19,20,21,22,23] : List ℕ).Nodup ∧
    ([18,19,20,21,22,23] : List ℕ).all (fun j => j < rrColumnCount 9) = true := by decide
theorem rr_last_free_columns :
    ([60,61,62,63,64,65] : List ℕ).Nodup ∧
    ([60,61,62,63,64,65] : List ℕ).all (fun j => j < rrColumnCount 23) = true := by decide

/-- Original Python mp(n): b-major, then ascending a. -/
def rrMonomials (n : ℕ) : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun b => (List.range (n - 2*b + 1)).map fun a => (a,b)

def rrInfinityMonomials (n : ℕ) : List (ℕ × ℕ) :=
  (rrMonomials n).map fun (a,b) => (a + 23 - n,b)

theorem rrMasterMonomials_count : (rrMonomials 23).length = 66 := by decide

theorem rrMonomials_range_count :
    ∀ n : Fin 15, (rrMonomials (n.val+9)).length = rrColumnCount (n.val+9) := by decide

theorem rrInfinityMonomials_master :
    ∀ n : Fin 15, (rrInfinityMonomials (n.val+9)).all
      (fun m => (rrMonomials 23).contains m) = true := by decide

theorem rrFiniteMonomials_master :
    ∀ n : Fin 15, (rrMonomials (n.val+9)).all
      (fun m => (rrMonomials 23).contains m) = true := by decide


/-- Fixed blocks 0,1,4,5,8 from the original fixed() construction.
    The parameter u represents the cube root of two. -/
def rrSimpleJet {K : Type*} [Field K] (u : K)
    (g h a b : ℕ) : K :=
  if g = 0 then
    if a = h then (-u / 2)^b else 0
  else if g = 1 then
    if 23-a-2*b = h then (u / 2)^b else 0
  else if g = 4 then
    if b = h then (-1)^a else 0
  else if g = 5 then
    if b = h/2 then
      if a%3 = h%2 then 1 else if a%3 = 2 then -1 else 0
    else 0
  else if g = 8 then
    if b = h then 1 else 0
  else 0

def rrSimpleJetBlock {K : Type*} [Field K] (u : K) (g : Fin 9) :
    Matrix (Fin (rrBlockRows.getD g.val 0)) (Fin 66) K :=
  fun h j =>
    let m := (rrMonomials 23).getD j.val (0,0)
    rrSimpleJet u g.val h.val m.1 m.2

theorem rrSimpleJet_origin {K : Type*} [Field K] (u : K) :
    rrSimpleJet u 0 0 0 2 = (u / 2)^2 := by
  simp [rrSimpleJet]
  ring

theorem rrSimpleJet_branch_test :
    rrSimpleJet (2 : ℚ) 5 1 2 0 = -1 := by decide

end Multicubes

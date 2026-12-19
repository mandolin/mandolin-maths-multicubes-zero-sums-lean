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

end Multicubes

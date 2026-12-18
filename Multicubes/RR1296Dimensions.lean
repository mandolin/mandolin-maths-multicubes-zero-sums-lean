import Multicubes.RR1296Labels
namespace Multicubes
def rrH (b : RRLabel) : ℕ := (11 + rrWeight b) / 3
def rrL (b : RRLabel) : ℕ := 3*rrH b-9-rrWeight b
theorem rr_dimension_arithmetic (n : ℕ) (h : 9 ≤ n) :
    (n+1)+(n-1)+(n-3) = 3*n-3 := by omega
theorem rr_free_columns (n : ℕ) (h : 9 ≤ n) :
    (3*n-3)-(3*n-9)=6 := by omega
theorem rr_jet_rows (d h l n : ℕ)
    (hh : 3*h=9+d+l) (hn : n=6+h) :
    d+l+18=3*n-9 := by omega
theorem rr_rounding (d : ℕ) :
    9+d ≤ 3*((11+d)/3) ∧ 3*((11+d)/3) ≤ 11+d := by omega
end Multicubes

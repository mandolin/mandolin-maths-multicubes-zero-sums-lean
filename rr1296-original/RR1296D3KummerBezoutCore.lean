import Lean
namespace RR1296D3KummerBezout
structure Cert where
  fibre : Nat
  fixed : Nat
  d : List Nat
  q : List Nat
  a : List Nat
  b : List Nat

def entries : List Cert := [
 ⟨0,6,[55426,0,0,1], [38493,23854,23856,62345,2], [77850,16512,40361,22745], [50569,40481,38652]⟩,
 ⟨0,7,[55426,0,0,1], [38493,76195,23856,37704,2], [78033,65993,46335,67702], [79889,73387,66198]⟩,
 ⟨1,6,[1,0,0,36591], [38493,23854,23856,62345,2], [68770,66534,23600,96910], [63485,31429,51473]⟩,
 ⟨1,7,[1,0,0,36591], [38493,76195,23856,37704,2], [58904,70895,33423,45677], [19123,80253,75768]⟩,
 ⟨2,6,[1,0,0,66952,0,0,1], [38493,23854,23856,62345,2], [7351,13619,35406,46752], [39681,9713,44121,77358,13790,76673]⟩,
 ⟨2,7,[1,0,0,66952,0,0,1], [38493,76195,23856,37704,2], [50147,80253,18153,36333], [7006,71790,4215,52408,48079,31858]⟩,
 ⟨3,6,[99203,0,0,0,0,0,850], [38493,23854,23856,62345,2], [18165,91298,94268,955], [98712,84230,80471,76875,47671,94370]⟩,
 ⟨3,7,[99203,0,0,0,0,0,850], [38493,76195,23856,37704,2], [18165,8751,94268,99094], [98712,15819,80471,23174,47671,5679]⟩
]

def coef (l : List Nat) (j : Nat) : Nat := (l[j]?).getD 0
def mulCoef (l r : List Nat) (n : Nat) : Nat :=
  ((List.range (n+1)).map (fun j => coef l j * coef r (n-j))).sum
def combination (c : Cert) (n : Nat) : Nat :=
  (mulCoef c.a c.d n + mulCoef c.b c.q n) % 100049

def checkOne (c : Cert) : Bool :=
  ((List.range 10).all fun n => combination c n == (if n=0 then 1 else 0))
  && decide (c.a.length+c.d.length ≤ 11 ∧ c.b.length+c.q.length ≤ 11)
theorem checks_all : entries.all checkOne = true := by decide
theorem eight_coefficients (i n : Nat) (hi:i<8) (hn:n<10) :
  combination (entries[i]?.getD ⟨0,0,[],[],[],[]⟩) n = (if n=0 then 1 else 0) := by
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
  have k : n=0∨n=1∨n=2∨n=3∨n=4∨n=5∨n=6∨n=7∨n=8∨n=9 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst i <;>
   rcases k with k|k|k|k|k|k|k|k|k|k <;> subst n <;> decide

theorem actual_degrees (i : Nat) (hi:i<8) :
  let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
  c.a.length+c.d.length ≤ 11 ∧ c.b.length+c.q.length ≤ 11 := by
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst i <;> decide
#print axioms checks_all
#print axioms eight_coefficients
#print axioms actual_degrees
end RR1296D3KummerBezout


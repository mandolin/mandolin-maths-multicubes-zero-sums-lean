import D6DirectWeightedBasisCore
namespace D6DirectListSum
open D6DirectWeightedBasisCore D6InjectiveRing
def sumR {R:Type}[Lean.Grind.CommRing R] : List R→R
 | []=>0
 | x::xs=>x+sumR xs
theorem scalarRow_map_sum {R:Type}[Lean.Grind.CommRing R] (js:List Nat)
 (N:Nat→Six R)(W:Nat→R)(T:Nat→Six R)(u i:R):
 scalarRow (js.map (fun j=>(j,N j))) W T u i=
 sumR (js.map (fun j=>eval6 u i (N j)*W j*eval6 u i (T j))) := by
 induction js with
 | nil=>rfl
 | cons j js ih=>simp only [List.map_cons,scalarRow,sumR,ih]
theorem sumR_append {R:Type}[Lean.Grind.CommRing R](a b:List R):
 sumR (a++b)=sumR a+sumR b:=by
 induction a with
 | nil=>simp only [List.nil_append,sumR];grind
 | cons x xs ih=>simp only [List.cons_append,sumR,ih];grind
theorem sumR_range_succ {R:Type}[Lean.Grind.CommRing R](n:Nat)(f:Nat→R):
 sumR ((List.range (n+1)).map f)=sumR ((List.range n).map f)+f n:=by
 rw [List.range_succ,List.map_append,sumR_append]
 simp [sumR]
 grind
#print axioms scalarRow_map_sum
#print axioms sumR_append
#print axioms sumR_range_succ
end D6DirectListSum


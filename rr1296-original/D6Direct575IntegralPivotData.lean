import D6Direct575Data
import RR1296PortableChecker
namespace D6Direct575IntegralPivotData
open D6Direct575Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
def D : Int := 8
def CRow : Nat → List (Nat×Six Int)
 | 0 => [(0,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,4,0⟩,⟨0,0,0⟩⟩)]
 | 1 => [(1,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,-4,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,8,0⟩,⟨0,0,0⟩⟩)]
 | 2 => [(2,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,-4,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,4,0⟩,⟨0,0,0⟩⟩)]
 | 3 => [(0,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨0,0,-1⟩,⟨0,0,0⟩⟩),(8,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,2⟩,⟨0,0,0⟩⟩),(15,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,0,-2⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,-4,2⟩,⟨0,0,0⟩⟩)]
 | 4 => [(0,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨-6,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-6,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨6,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,0,-1⟩,⟨0,0,0⟩⟩),(10,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,6⟩,⟨0,0,0⟩⟩),(14,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨8,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,4,-4⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,-8,6⟩,⟨0,0,0⟩⟩)]
 | 5 => [(0,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,0,-1⟩,⟨0,0,0⟩⟩),(12,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,6⟩,⟨0,0,0⟩⟩),(14,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,4,-6⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,-4,8⟩,⟨0,0,0⟩⟩)]
 | 6 => [(0,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,4⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,0,-4⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,4,4⟩,⟨0,0,0⟩⟩)]
 | 7 => [(1,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,-4,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,8,0⟩,⟨0,0,0⟩⟩)]
 | 8 => [(2,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,-4,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,4,0⟩,⟨0,0,0⟩⟩)]
 | 9 => [(0,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨0,0,1⟩,⟨0,0,0⟩⟩),(8,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,2⟩,⟨0,0,0⟩⟩),(15,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,0,-2⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,-4,2⟩,⟨0,0,0⟩⟩)]
 | 10 => [(0,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨-6,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-6,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨6,0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,0,1⟩,⟨0,0,0⟩⟩),(10,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,2⟩,⟨0,0,0⟩⟩),(14,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨8,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,4,-4⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,-8,2⟩,⟨0,0,0⟩⟩)]
 | 11 => [(0,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(1,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨-2,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,0,1⟩,⟨0,0,0⟩⟩),(12,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,4,2⟩,⟨0,0,0⟩⟩),(14,⟨⟨-4,0,0⟩,⟨0,0,0⟩⟩),(15,⟨⟨4,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨0,4,-2⟩,⟨0,0,0⟩⟩),(17,⟨⟨0,-4,0⟩,⟨0,0,0⟩⟩)]
 | 12 => [(5,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩)]
 | 13 => [(4,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩)]
 | 14 => [(3,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩)]
 | 15 => [(13,⟨⟨8,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨8,0,0⟩,⟨0,0,0⟩⟩)]
 | 16 => [(13,⟨⟨8,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨-8,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨16,0,0⟩,⟨0,0,0⟩⟩)]
 | 17 => [(13,⟨⟨8,0,0⟩,⟨0,0,0⟩⟩),(16,⟨⟨-8,0,0⟩,⟨0,0,0⟩⟩),(17,⟨⟨8,0,0⟩,⟨0,0,0⟩⟩)]
 | _ => []
def swapC (j:Nat):Nat:=if 12≤j ∧ j<18 then j+1 else if j=18 then 12 else j
def unswapC (j:Nat):Nat:=if j=12 then 18 else if 13≤j ∧ j<19 then j-1 else j
theorem small_inv (j:Fin 19):swapC (unswapC j.val)=j.val:=by revert j;decide +kernel
theorem swap_invol (j:Nat):swapC (unswapC j)=j:=by
 by_cases h:j<19
 · exact small_inv ⟨j,h⟩
 · have h1:¬(12≤j ∧ j<18):=by omega
   have h2:j≠18:=by omega
   have h3:j≠12:=by omega
   have h4:¬(13≤j ∧ j<19):=by omega
   simp [swapC,unswapC,h1,h2,h3,h4]
theorem small_uninv (j:Fin 19):unswapC (swapC j.val)=j.val:=by revert j;decide +kernel
theorem unswap_invol (j:Nat):unswapC (swapC j)=j:=by
 by_cases h:j<19
 · exact small_uninv ⟨j,h⟩
 · have h1:¬(12≤j ∧ j<18):=by omega
   have h2:j≠18:=by omega
   have h3:j≠12:=by omega
   have h4:¬(13≤j ∧ j<19):=by omega
   simp [swapC,unswapC,h1,h2,h3,h4]
theorem unswap_lt (j:Nat)(hj:j<42):unswapC j<42:=by unfold unswapC;split <;> (try split) <;> omega
theorem swap_lt (j:Nat)(hj:j<42):swapC j<42:=by unfold swapC;split <;> (try split) <;> omega
theorem swap_range:((List.range 42).map swapC).Perm (List.range 42):=by decide +kernel
theorem pivot_exact:((List.range 18).map swapC)=pivot:=by decide +kernel
theorem keep_exact:((List.range 24).map (fun j=>swapC (18+j)))=keep:=by decide +kernel
def ARow (r:Nat):List (Nat×Six Int):=(rows[r]?.getD []).map (fun z=>(unswapC z.1,z.2))
def A (r c:Nat):Six Int:=D6Direct522Data.lookup c (ARow r)
def C (r c:Nat):Six Int:=D6Direct522Data.lookup c (CRow r)
def oneScale (_:Nat):Int:=1
def leftDot (r c:Nat):Six Int:=rowDotRec (CRow r) oneScale (fun j=>A j c)
def rightDot (r c:Nat):Six Int:=rowDotRec ((ARow r).filter (fun z=>decide (z.1<18))) oneScale (fun j=>C j c)
def diag (r c:Nat):Six Int:=if r=c then ⟨⟨D,0,0⟩,zero3⟩ else zero6
theorem lookup_swap (row:List (Nat×Six Int))(c:Nat):D6Direct522Data.lookup c (row.map (fun z=>(unswapC z.1,z.2)))=D6Direct522Data.lookup (swapC c) row:=by
 induction row with
 | nil=>rfl
 | cons x xs ih=>
   cases x with
   | mk t v=>
     by_cases h:c=unswapC t
     · have hh:swapC c=t:=by rw [h,swap_invol]
       simp [D6Direct522Data.lookup,h,hh,swap_invol]
     · have hh:swapC c≠t:=by intro H;apply h;rw [←H,unswap_invol]
       simp [D6Direct522Data.lookup,h,hh,ih]
theorem A_eq (r c:Nat)(hr:r<18): A r c=rowAt r (swapC c):=by unfold A ARow rowAt;exact lookup_swap _ _
#print axioms small_inv
#print axioms small_uninv
#print axioms unswap_invol
#print axioms swap_invol
#print axioms unswap_lt
#print axioms swap_range
#print axioms pivot_exact
#print axioms keep_exact
#print axioms lookup_swap
#print axioms A_eq
end D6Direct575IntegralPivotData

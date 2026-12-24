import D6SourceE17Cubic
set_option linter.all false
namespace AtlasD6E17
open Finset
variable {R:Type*}[CommRing R]
def minor (a b c:C3 R):R:=
 a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def kern (C:Fin 5→C3 R)(i:Fin 5):Fin 5→R:= match i.val with
 | 0=> ![minor (C 1) (C 2) (C 3),-minor (C 0) (C 2) (C 3),minor (C 0) (C 1) (C 3),-minor (C 0) (C 1) (C 2),0]
 | 1=> ![minor (C 1) (C 2) (C 4),-minor (C 0) (C 2) (C 4),minor (C 0) (C 1) (C 4),0,-minor (C 0) (C 1) (C 2)]
 | 2=> ![minor (C 1) (C 3) (C 4),-minor (C 0) (C 3) (C 4),0,minor (C 0) (C 1) (C 4),-minor (C 0) (C 1) (C 3)]
 | 3=> ![minor (C 2) (C 3) (C 4),0,-minor (C 0) (C 3) (C 4),minor (C 0) (C 2) (C 4),-minor (C 0) (C 2) (C 3)]
 | _=> ![0,minor (C 2) (C 3) (C 4),-minor (C 1) (C 3) (C 4),minor (C 1) (C 2) (C 4),-minor (C 1) (C 2) (C 3)]
def comp (C:C3 R)(j:Fin 3):R:= ![C.1,C.2.1,C.2.2] j
theorem kern_zero (C:Fin 5→C3 R)(i:Fin 5)(j:Fin 3):∑ k,kern C i k*comp (C k) j=0:=by
 fin_cases i <;> fin_cases j <;> simp [kern,comp,minor,Fin.sum_univ_succ] <;> ring
def combine (C:Fin 5→C3 R)(w:Fin 5→R)(k:Fin 5):R:=∑ i,kern C i k*w i
theorem combine_zero (C:Fin 5→C3 R)(w:Fin 5→R)(j:Fin 3):
 ∑ k,combine C w k*comp (C k) j=0:=by
 unfold combine
 simp only [Finset.sum_mul]
 rw [Finset.sum_comm]
 apply Finset.sum_eq_zero
 intro i hi
 have h:∑ k,kern C i k* w i*comp (C k) j=w i*∑ k,kern C i k*comp (C k) j:=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro k hk;ring
 rw [h,kern_zero,mul_zero]
def columns (β:C3 R)(q s:R):Fin 5→C3 R:=
 let ⟨x,y,z⟩:=mul β β
 ![(x,y,z),(2*z,x,y),(2*y,2*z,x),scale (-q*s*s) rU,scale (-1) sU]
def outV (β:C3 R)(q s:R)(w:Fin 5→R):C3 R:=
 let a:=combine (columns β q s) w
 (a 0,a 1,a 2)
def outDB (β:C3 R)(q s:R)(w:Fin 5→R):R:=combine (columns β q s) w 3
def outt (β:C3 R)(q s:R)(w:Fin 5→R):R:=combine (columns β q s) w 4
theorem actual_kernel (β:C3 R)(q s:R)(w:Fin 5→R):
 mul (mul β β) (outV β q s w)=add (scale (q*s*s*outDB β q s w) rU) (scale (outt β q s w) sU):=by
 let c:=columns β q s
 let v:=combine c w
 have h0:=combine_zero c w 0
 have h1:=combine_zero c w 1
 have h2:=combine_zero c w 2
 rcases β with ⟨a,b,d⟩
 simp [c,v,comp,columns,mul,scale,rU,sU,Fin.sum_univ_succ] at h0 h1 h2
 unfold outV outDB outt
 simp [columns,mul,add,scale,rU,sU,Prod.mk.injEq]
 constructor
 · linear_combination h0
 constructor
 · linear_combination h1
 · linear_combination h2
#print axioms kern_zero
#print axioms actual_kernel
end AtlasD6E17

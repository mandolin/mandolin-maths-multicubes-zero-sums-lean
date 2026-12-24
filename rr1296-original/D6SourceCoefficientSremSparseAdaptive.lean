import D6SourceCoefficientPhysicalSremBank
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6Aux
variable {R:Type*}[CommRing R][DecidableEq R]
def sparseProductSum {n:Nat}(a b:Fin n→R):R:=
 ∑ j ∈ Finset.univ.filter (fun j=>a j≠0 ∧ b j≠0),a j*b j
theorem sparseProductSum_eq {n:Nat}(a b:Fin n→R):
 sparseProductSum a b=∑ j,a j*b j:=by
 unfold sparseProductSum
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro j _
 by_cases ha:a j=0
 · simp [ha]
 · by_cases hb:b j=0
   · simp [hb]
   · simp [ha,hb]
def sparseSremNext (a b c d:Fin 81→R)(e:Fin 82→R)(n:Nat)(p:Vector R n):R:=
 sparseProductSum (fun j:Fin (n+1)=>coef80 a j.val) (fun j=>coef80 b (n-j.val)) -
 sparseProductSum (fun j:Fin (n+1)=>coef80 c j.val) (fun j=>coef80 d (n-j.val)) -
 sparseProductSum (fun j:Fin n=>p[j.val]'j.isLt) (fun j=>coef81 e (n-j.val))
theorem sparseSremNext_eq (a b c d:Fin 81→R)(e:Fin 82→R)(n:Nat)(p:Vector R n):
 sparseSremNext a b c d e n p=sremNext a b c d e n p:=by
 simp only [sparseSremNext,sremNext,sparseProductSum_eq,Finset.sum_sub_distrib]
def sparseSremBank (a b c d:Fin 81→R)(e:Fin 82→R):(n:Nat)→Vector R (n+1)
 | 0=>#v[sparseSremNext a b c d e 0 #v[]]
 | n+1=>let p:=sparseSremBank a b c d e n;p.push (sparseSremNext a b c d e (n+1) p)
theorem sparseSremBank_eq (a b c d:Fin 81→R)(e:Fin 82→R)(n:Nat):
 sparseSremBank a b c d e n=sremBank a b c d e n:=by
 induction n with
 | zero=>simp [sparseSremBank,sremBank,sparseSremNext_eq]
 | succ n ih=>simp only [sparseSremBank,sremBank,ih,sparseSremNext_eq]
def sparseSremBank80 (a b c d:Fin 81→R)(e:Fin 82→R):Fin 80→R:=
 let p:=sparseSremBank a b c d e 79
 fun j=>p[j.val]'j.isLt
theorem sparseSremBank80_eq (a b c d:Fin 81→R)(e:Fin 82→R):
 sparseSremBank80 a b c d e=sremBank80 a b c d e:=by
 unfold sparseSremBank80 sremBank80
 rw [sparseSremBank_eq]
def nnz {n:Nat}(a:Fin n→R):Nat:=(Finset.univ.filter (fun j=>a j≠0)).card
def sremSparseCost (a b c d:Fin 81→R)(e:Fin 82→R):Nat:=
 nnz a*nnz b+nnz c*nnz d+80*nnz (fun j:Fin 81=>e ⟨j.val+1,by omega⟩)
def adaptiveSremBank80 (a b c d:Fin 81→R)(e:Fin 82→R):Fin 80→R:=
 if e 0=1 ∧ sremSparseCost a b c d e≤4000 then sparseSremBank80 a b c d e else sremBank80 a b c d e
theorem adaptiveSremBank80_eq (a b c d:Fin 81→R)(e:Fin 82→R):
 adaptiveSremBank80 a b c d e=sremBank80 a b c d e:=by
 unfold adaptiveSremBank80
 split_ifs with h
 · exact sparseSremBank80_eq _ _ _ _ _
 · rfl
#print axioms sparseProductSum_eq
#print axioms sparseSremBank80_eq
#print axioms adaptiveSremBank80_eq
end D6RationalStartupAST


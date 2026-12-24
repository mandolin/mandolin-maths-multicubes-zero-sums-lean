import D6SourceGeneralHTag
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial GammaActualFixedBasis GammaActualKxLane GammaActualAllFixedNat GammaActualIntegralFixedHandoff D6LiteralTapes
variable {K:Type*}[Field K][CharZero K]
def generalAB (r:Nat):Fin ((r+4)+(r+2)+r)→Nat×Nat:=
 Fin.addCases (Fin.addCases (fun j:Fin (r+4)=>(j.val,0)) (fun j:Fin (r+2)=>(j.val,1))) (fun j:Fin r=>(j.val,2))
def generalBasis (r:Nat)(T:LabelBasis r):Matrix (Fin ((r+4)+(r+2)+r)) (Fin 24) (Six K):=fun j c k=>(T j c k:K)
lemma generalAB_A (r:Nat)(j:Fin (r+4)):generalAB r ⟨j.val,by omega⟩=(j.val,0):=by
 change generalAB r (Fin.castAdd r (Fin.castAdd (r+2) j))=_
 simp [generalAB]
lemma generalAB_B (r:Nat)(j:Fin (r+2)):generalAB r ⟨r+4+j.val,by omega⟩=(j.val,1):=by
 change generalAB r (Fin.castAdd r (Fin.natAdd (r+4) j))=_
 simp [generalAB]
lemma generalAB_C (r:Nat)(j:Fin r):generalAB r ⟨r+4+(r+2)+j.val,by omega⟩=(j.val,2):=by
 change generalAB r (Fin.natAdd ((r+4)+(r+2)) j)=_
 simp [generalAB]
lemma generalInitialPair_low (r:Nat)(T:LabelBasis r)(a:Fin 24→K)(u i:K)(j:Fin ((r+4)+(r+2)+r)):
 GammaActualKxLane.value u i (generalInitialPair r T a j).c=fixedStart u i (generalBasis r T) a j:=rfl
lemma generalInitialPair_ev (r:Nat)(T:LabelBasis r)(a:Fin 24→K)(u i q:K)(j:Fin ((r+4)+(r+2)+r)):
 (generalInitialPair r T a j).ev u i q=fixedStart u i (generalBasis r T) a j:=by
 rw [Pair.ev,generalInitialPair_low]
 simp [generalInitialPair]
theorem generalPack_old (r:Nat)(T:LabelBasis r)(a:Fin 24→K)(f:Pair K→K)(u i:K)
 (hf:∀j,f (generalInitialPair r T a j)=fixedStart u i (generalBasis r T) a j):
  generalPackA r T f a=GammaIntegralJetRows.pack (generalAB r) (fixedStart u i (generalBasis r T) a) 0 ∧
  generalPackB r T f a=GammaIntegralJetRows.pack (generalAB r) (fixedStart u i (generalBasis r T) a) 1 ∧
  generalPackC r T f a=GammaIntegralJetRows.pack (generalAB r) (fixedStart u i (generalBasis r T) a) 2:=by
 unfold generalPackA generalPackB generalPackC GammaIntegralJetRows.pack polyOf
 simp only [Fin.sum_univ_add,generalAB,Fin.addCases_left,Fin.addCases_right,hf]
 simp only [show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (0:Nat)≠1 by decide,show (2:Nat)≠1 by decide,show (0:Nat)≠2 by decide,show (1:Nat)≠2 by decide,if_true,if_false,Finset.sum_const_zero,add_zero,zero_add]
 constructor
 · rfl
 · constructor <;> rfl
#print axioms generalPack_old
end AtlasD6SourceCell

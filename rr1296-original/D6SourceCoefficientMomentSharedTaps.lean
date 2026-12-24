import D6SourceCoefficientMomentSharedSpectral
set_option linter.all false
namespace D6RationalStartupAST
open D6ActualJbase AtlasD6GenericStart
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def momentProductBank (mom:Fin 4→Nat→B):Fin 81→FourProducts B:=
 freezeFn (fun i=>fourProducts (fun j=>mom j i.val))
def zeroTap (b:Fin 81→FourProducts B):Fin 81→B:=
 freezeFn (fun i=>(-1:B)^i.val*(b i).all)
def shiftedTap (mom:Fin 4→Nat→B)(b:Fin 81→FourProducts B)(j:Fin 4)(s:Nat):Fin 81→B:=
 freezeFn (fun i=>(-1:B)^i.val*((b i).except j* mom j (i.val+s)))
theorem zeroTap_eq (mom:Fin 4→Nat→B)(j:Fin 4)(i:Fin 81):
 zeroTap (momentProductBank mom) i=(-1:B)^i.val*∏ t:Fin 4,mom t (i.val+shAt j 0 t):=by
 unfold zeroTap momentProductBank
 simp only [freezeFn_eq]
 exact congrArg (fun v=>(-1:B)^i.val*v) (allMomentProd_eq mom j i.val)
theorem shiftedTap_eq (mom:Fin 4→Nat→B)(j:Fin 4)(s:Nat)(i:Fin 81):
 shiftedTap mom (momentProductBank mom) j s i=(-1:B)^i.val*∏ t:Fin 4,mom t (i.val+shAt j s t):=by
 unfold shiftedTap momentProductBank
 simp only [freezeFn_eq]
 exact congrArg (fun v=>(-1:B)^i.val*v) (shiftMomentProd_eq mom j s i.val)
def denseConv81 (e:Vector (B×B) 82)(m:Fin 81→B)(n:Fin 81):B:=
 ∑ i:Fin (n.val+1), m ⟨i.val,by omega⟩ * (e[n.val-i.val]'(by omega)).1
variable [DecidableEq B]
def sparseConv81 (e:Vector (B×B) 82)(m:Fin 81→B)(n:Fin 81):B:=
 sparseProductSum (fun i:Fin (n.val+1)=>m ⟨i.val,by omega⟩)
 (fun i=>(e[n.val-i.val]'(by omega)).1)
theorem sparseConv81_eq (e:Vector (B×B) 82)(m:Fin 81→B)(n:Fin 81):
 sparseConv81 e m n=denseConv81 e m n:=by
 unfold sparseConv81 denseConv81
 rw [sparseProductSum_eq]
def conv81 (e:Vector (B×B) 82)(m:Fin 81→B):Fin 81→B:=
 if nnz m*nnz (fun i:Fin 81=>(e[i.val]'(by omega)).1)≤4000 then freezeFn (sparseConv81 e m) else freezeFn (denseConv81 e m)
theorem conv81_eq (e:Vector (B×B) 82)(m:Fin 81→B):conv81 e m=denseConv81 e m:=by
 unfold conv81
 split_ifs
 · rw [freezeFn_eq]
   funext n
   exact sparseConv81_eq e m n
 · rw [freezeFn_eq]
theorem convZeroTap_eq (e:Vector (B×B) 82)(mom:Fin 4→Nat→B)(j:Fin 4):
 conv81 e (zeroTap (momentProductBank mom))=extraFromBanks e mom (shAt j 0):=by
 funext n
 rw [conv81_eq]
 unfold denseConv81 extraFromBanks
 apply Finset.sum_congr rfl
 intro i _
 rw [zeroTap_eq mom j]
theorem convShiftedTap_eq (e:Vector (B×B) 82)(mom:Fin 4→Nat→B)(j:Fin 4)(s:Nat):
 conv81 e (shiftedTap mom (momentProductBank mom) j s)=extraFromBanks e mom (shAt j s):=by
 funext n
 rw [conv81_eq]
 unfold denseConv81 extraFromBanks
 apply Finset.sum_congr rfl
 intro i _
 rw [shiftedTap_eq mom j s]
#print axioms sparseConv81_eq
#print axioms convZeroTap_eq
#print axioms convShiftedTap_eq
end
end D6RationalStartupAST

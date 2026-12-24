import D6SourceCoefficientMomentComplementProducts
set_option linter.all false
namespace D6RationalStartupAST
open MvPolynomial AtlasD6GenericStart
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasD6ActualSpectrumPair AtlasCofSpectral
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
abbrev FactorKey (B:Type*) := B×B×B
def factKey (ff:Fact B):FactorKey B:=(ff.c,ff.B,ff.a)
theorem actualFactKey_eq (f:P→+*B)(j:Fin 4):factKey (fAST f j)=factAST f j:=by
 unfold factKey fAST factAST valFactor blockAST factorK
 split_ifs <;> simp_all [Fin.ext_iff]
structure FactorBanks (B:Type*) where
 trace:Vector (B×B) 82
 moment:Vector B 83
def buildFactorBanks (r:B)(k:FactorKey B):FactorBanks B:=
 let c:=k.1;let b:=k.2.1;let a:=k.2.2
 ⟨D6RationalSpectralAST.traceBank r c b a,
  D6RationalSpectralAST.rec3Bank 0 1 c (fun x y z=>c*z-r*b*y+r*a*x) 80⟩
theorem buildTrace_read (r:B)(k:FactorKey B)(i:Fin 82):
 (buildFactorBanks r k).trace[i.val]'i.isLt=AtlasPolynomialLift.trace r k.1 k.2.1 k.2.2 i.val:=
 D6RationalSpectralAST.traceBank_read _ _ _ _ _
theorem buildMoment_read (r:B)(ff:Fact B)(i:Fin 83):
 (buildFactorBanks r (factKey ff)).moment[i.val]'i.isLt=momAt r ff i.val:=by
 change (D6RationalSpectralAST.rec3Bank 0 1 ff.c (momStep r ff) 80)[i.val]'i.isLt=_
 rw [D6RationalSpectralAST.rec3Bank_read,momAt_seq]
 rfl
variable [DecidableEq B]
def lookupFactorBanks (k:FactorKey B):List (FactorKey B×FactorBanks B)→Option (FactorBanks B)
 | []=>none
 | x::xs=>if x.1=k then some x.2 else lookupFactorBanks k xs
def factorBanksTable (r:B)(keys:List (FactorKey B)):List (FactorKey B×FactorBanks B):=
 keys.eraseDups.map (fun k=>(k,buildFactorBanks r k))
theorem lookupFactorBanks_exact (r:B)(keys:List (FactorKey B))(k:FactorKey B)(hk:k∈keys):
 lookupFactorBanks k (keys.map (fun t=>(t,buildFactorBanks r t)))=some (buildFactorBanks r k):=by
 induction keys with
 | nil=>simp at hk
 | cons a as ih=>
   simp only [List.map_cons,lookupFactorBanks]
   split
   · rename_i h;subst a;rfl
   · rename_i hne
     exact ih ((List.mem_cons.mp hk).resolve_left (fun h=>hne h.symm))
theorem factorBanksTable_hit (r:B)(keys:List (FactorKey B))(k:FactorKey B)(hk:k∈keys):
 lookupFactorBanks k (factorBanksTable r keys)=some (buildFactorBanks r k):=
 lookupFactorBanks_exact r keys.eraseDups k (List.mem_eraseDups.mpr hk)
def readFactorBanks (r:B)(tab:List (FactorKey B×FactorBanks B))(k:FactorKey B):FactorBanks B:=
 match lookupFactorBanks k tab with
 | some x=>x
 | none=>buildFactorBanks r k
theorem readFactorBanks_hit (r:B)(keys:List (FactorKey B))(k:FactorKey B)(hk:k∈keys):
 readFactorBanks r (factorBanksTable r keys) k=buildFactorBanks r k:=by
 unfold readFactorBanks
 rw [factorBanksTable_hit _ _ _ hk]
def actualFactorKeys (f:P→+*B):List (FactorKey B):=(List.finRange 4).map (factAST f)
theorem actualFactorKeys_mem (f:P→+*B)(j:Fin 4):factAST f j∈actualFactorKeys f:=
 List.mem_map.mpr ⟨j,by simp,rfl⟩
def sharedFactorBanks (f:P→+*B):Fin 4→FactorBanks B:=
 let tab:=factorBanksTable (rAST f) (actualFactorKeys f)
 freezeFn (fun j=>readFactorBanks (rAST f) tab (factAST f j))
theorem sharedFactorBanks_read (f:P→+*B)(j:Fin 4):
 sharedFactorBanks f j=buildFactorBanks (rAST f) (factAST f j):=by
 unfold sharedFactorBanks
 rw [freezeFn_eq,readFactorBanks_hit _ _ _ (actualFactorKeys_mem f j)]
#print axioms actualFactKey_eq
#print axioms buildMoment_read
#print axioms factorBanksTable_hit
#print axioms sharedFactorBanks_read
end
end D6RationalStartupAST



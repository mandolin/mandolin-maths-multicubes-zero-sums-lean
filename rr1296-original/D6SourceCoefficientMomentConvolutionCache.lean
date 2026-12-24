import D6SourceCoefficientMomentSharedTaps
set_option linter.all false
namespace D6RationalStartupAST
open D6ActualJbase
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B][DecidableEq B]
abbrev ConvKey (B:Type*) := Fin 81→B
def lookupConv81 (k:ConvKey B):List (ConvKey B×(Fin 81→B))→Option (Fin 81→B)
 | []=>none
 | x::xs=>if x.1=k then some x.2 else lookupConv81 k xs
def convTable81 (e:Vector (B×B) 82)(keys:List (ConvKey B)):List (ConvKey B×(Fin 81→B)):=
 keys.eraseDups.map (fun k=>(k,conv81 e k))
theorem lookupConv81_exact (e:Vector (B×B) 82)(keys:List (ConvKey B))(k:ConvKey B)(hk:k∈keys):
 lookupConv81 k (keys.map (fun t=>(t,conv81 e t)))=some (conv81 e k):=by
 induction keys with
 | nil=>simp at hk
 | cons a as ih=>
   simp only [List.map_cons,lookupConv81]
   split
   · rename_i h;subst a;rfl
   · rename_i hne
     exact ih ((List.mem_cons.mp hk).resolve_left (fun h=>hne h.symm))
theorem convTable81_hit (e:Vector (B×B) 82)(keys:List (ConvKey B))(k:ConvKey B)(hk:k∈keys):
 lookupConv81 k (convTable81 e keys)=some (conv81 e k):=
 lookupConv81_exact e keys.eraseDups k (List.mem_eraseDups.mpr hk)
def readConv81 (e:Vector (B×B) 82)(tab:List (ConvKey B×(Fin 81→B)))(k:ConvKey B):Fin 81→B:=
 match lookupConv81 k tab with
 | some x=>x
 | none=>conv81 e k
theorem readConv81_hit (e:Vector (B×B) 82)(keys:List (ConvKey B))(k:ConvKey B)(hk:k∈keys):
 readConv81 e (convTable81 e keys) k=conv81 e k:=by
 unfold readConv81
 rw [convTable81_hit _ _ _ hk]
def nineTapKeys (mom:Fin 4→Nat→B)(bank:Fin 81→FourProducts B):List (ConvKey B):=
 zeroTap bank::((List.finRange 4).map (fun j=>shiftedTap mom bank j 1)++
  (List.finRange 4).map (fun j=>shiftedTap mom bank j 2))
theorem nineTapKeys_zero (mom:Fin 4→Nat→B)(bank:Fin 81→FourProducts B):
 zeroTap bank∈nineTapKeys mom bank:=by simp [nineTapKeys]
theorem nineTapKeys_one (mom:Fin 4→Nat→B)(bank:Fin 81→FourProducts B)(j:Fin 4):
 shiftedTap mom bank j 1∈nineTapKeys mom bank:=by
 unfold nineTapKeys
 apply List.mem_cons.mpr;right
 apply List.mem_append.mpr;left
 exact List.mem_map.mpr ⟨j,by simp,rfl⟩
theorem nineTapKeys_two (mom:Fin 4→Nat→B)(bank:Fin 81→FourProducts B)(j:Fin 4):
 shiftedTap mom bank j 2∈nineTapKeys mom bank:=by
 unfold nineTapKeys
 apply List.mem_cons.mpr;right
 apply List.mem_append.mpr;right
 exact List.mem_map.mpr ⟨j,by simp,rfl⟩
structure MomentW (B:Type*) where
 w0:Fin 81→B
 w1:Fin 4→Fin 81→B
 w2:Fin 4→Fin 81→B
def sharedW (e:Vector (B×B) 82)(mom:Fin 4→Nat→B):MomentW B:=
 let prodBank:=momentProductBank mom
 let tab:=convTable81 e (nineTapKeys mom prodBank)
 ⟨readConv81 e tab (zeroTap prodBank),
 freezeFn (fun j=>readConv81 e tab (shiftedTap mom prodBank j 1)),
 freezeFn (fun j=>readConv81 e tab (shiftedTap mom prodBank j 2))⟩
theorem sharedW0_eq (e:Vector (B×B) 82)(mom:Fin 4→Nat→B)(j:Fin 4):
 (sharedW e mom).w0=extraFromBanks e mom (shAt j 0):=by
 unfold sharedW
 dsimp only
 rw [readConv81_hit _ _ _ (nineTapKeys_zero _ _),convZeroTap_eq _ _ j]
theorem sharedW1_eq (e:Vector (B×B) 82)(mom:Fin 4→Nat→B)(j:Fin 4):
 (sharedW e mom).w1 j=extraFromBanks e mom (shAt j 1):=by
 unfold sharedW
 dsimp only
 rw [freezeFn_eq,readConv81_hit _ _ _ (nineTapKeys_one _ _ j),convShiftedTap_eq]
theorem sharedW2_eq (e:Vector (B×B) 82)(mom:Fin 4→Nat→B)(j:Fin 4):
 (sharedW e mom).w2 j=extraFromBanks e mom (shAt j 2):=by
 unfold sharedW
 dsimp only
 rw [freezeFn_eq,readConv81_hit _ _ _ (nineTapKeys_two _ _ j),convShiftedTap_eq]
#print axioms convTable81_hit
#print axioms sharedW0_eq
#print axioms sharedW1_eq
#print axioms sharedW2_eq
end
end D6RationalStartupAST

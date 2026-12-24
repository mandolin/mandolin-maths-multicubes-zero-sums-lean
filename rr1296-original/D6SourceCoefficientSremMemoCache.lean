import D6SourceCoefficientSremSparseAdaptive
set_option linter.all false
namespace D6RationalStartupAST
variable {R:Type*}[CommRing R][DecidableEq R]
def eTailCost (e:Fin 82→R):Nat:=80*nnz (fun j:Fin 81=>e ⟨j.val+1,by omega⟩)
theorem eTailCost_le (a b c d:Fin 81→R)(e:Fin 82→R):
 eTailCost e≤sremSparseCost a b c d e:=by
 unfold eTailCost sremSparseCost
 omega
def adaptiveEarlySremBank80 (a b c d:Fin 81→R)(e:Fin 82→R):Fin 80→R:=
 if e 0=1 ∧ eTailCost e≤4000 ∧ sremSparseCost a b c d e≤4000 then sparseSremBank80 a b c d e else sremBank80 a b c d e
theorem adaptiveEarlySremBank80_eq (a b c d:Fin 81→R)(e:Fin 82→R):
 adaptiveEarlySremBank80 a b c d e=adaptiveSremBank80 a b c d e:=by
 have h:(e 0=1 ∧ eTailCost e≤4000 ∧ sremSparseCost a b c d e≤4000)↔(e 0=1 ∧ sremSparseCost a b c d e≤4000):=by
   constructor
   · exact fun x=>⟨x.1,x.2.2⟩
   · exact fun x=>⟨x.1,(eTailCost_le _ _ _ _ _).trans x.2,x.2⟩
 unfold adaptiveEarlySremBank80 adaptiveSremBank80
 by_cases H:e 0=1 ∧ sremSparseCost a b c d e≤4000
 · rw [if_pos (h.mpr H),if_pos H]
 · rw [if_neg (fun k=>H (h.mp k)),if_neg H]
structure SremArgs (R:Type*) where
 a:Fin 81→R
 b:Fin 81→R
 c:Fin 81→R
 d:Fin 81→R
 deriving DecidableEq
def evalSremArgs (e:Fin 82→R)(k:SremArgs R):Fin 80→R:=
 adaptiveEarlySremBank80 k.a k.b k.c k.d e
def lookupSremCache (k:SremArgs R):List (SremArgs R×(Fin 80→R))→Option (Fin 80→R)
 | []=>none
 | x::xs=>if x.1=k then some x.2 else lookupSremCache k xs
def sremCache (e:Fin 82→R)(keys:List (SremArgs R)):List (SremArgs R×(Fin 80→R)):=
 keys.eraseDups.map (fun k=>(k,evalSremArgs e k))
theorem lookupSremCache_exact (e:Fin 82→R)(keys:List (SremArgs R))(k:SremArgs R)(hk:k∈keys):
 lookupSremCache k (keys.map (fun t=>(t,evalSremArgs e t)))=some (evalSremArgs e k):=by
 induction keys with
 | nil=>simp at hk
 | cons a as ih=>
   simp only [List.map_cons,lookupSremCache]
   split
   · rename_i h;subst a;rfl
   · rename_i hne
     exact ih ((List.mem_cons.mp hk).resolve_left (fun h=>hne h.symm))
theorem sremCache_hit (e:Fin 82→R)(keys:List (SremArgs R))(k:SremArgs R)(hk:k∈keys):
 lookupSremCache k (sremCache e keys)=some (evalSremArgs e k):=
 lookupSremCache_exact e keys.eraseDups k (List.mem_eraseDups.mpr hk)
def readSremCache (e:Fin 82→R)(tab:List (SremArgs R×(Fin 80→R)))(k:SremArgs R):Fin 80→R:=
 match lookupSremCache k tab with
 | some x=>x
 | none=>evalSremArgs e k
theorem readSremCache_hit (e:Fin 82→R)(keys:List (SremArgs R))(k:SremArgs R)(hk:k∈keys):
 readSremCache e (sremCache e keys) k=evalSremArgs e k:=by
 unfold readSremCache
 rw [sremCache_hit _ _ _ hk]
def sremEightKeys (w0:Fin 81→R)(w1 w2 w3:Fin 4→Fin 81→R):List (SremArgs R):=
 ((List.finRange 4).map fun j=>⟨w1 j,w1 j,w0,w2 j⟩)++
 ((List.finRange 4).map fun j=>⟨w1 j,w2 j,w0,w3 j⟩)
theorem sremEightKeys_mem1 (w0:Fin 81→R)(w1 w2 w3:Fin 4→Fin 81→R)(j:Fin 4):
 ⟨w1 j,w1 j,w0,w2 j⟩∈sremEightKeys w0 w1 w2 w3:=by
 unfold sremEightKeys
 apply List.mem_append.mpr;left
 exact List.mem_map.mpr ⟨j,by simp,rfl⟩
theorem sremEightKeys_mem2 (w0:Fin 81→R)(w1 w2 w3:Fin 4→Fin 81→R)(j:Fin 4):
 ⟨w1 j,w2 j,w0,w3 j⟩∈sremEightKeys w0 w1 w2 w3:=by
 unfold sremEightKeys
 apply List.mem_append.mpr;right
 exact List.mem_map.mpr ⟨j,by simp,rfl⟩
theorem sremMemo1_eq (e:Fin 82→R)(w0:Fin 81→R)(w1 w2 w3:Fin 4→Fin 81→R)(j:Fin 4):
 readSremCache e (sremCache e (sremEightKeys w0 w1 w2 w3)) ⟨w1 j,w1 j,w0,w2 j⟩ =
 adaptiveSremBank80 (w1 j) (w1 j) w0 (w2 j) e:=by
 rw [readSremCache_hit _ _ _ (sremEightKeys_mem1 _ _ _ _ j)]
 exact adaptiveEarlySremBank80_eq _ _ _ _ _
theorem sremMemo2_eq (e:Fin 82→R)(w0:Fin 81→R)(w1 w2 w3:Fin 4→Fin 81→R)(j:Fin 4):
 readSremCache e (sremCache e (sremEightKeys w0 w1 w2 w3)) ⟨w1 j,w2 j,w0,w3 j⟩ =
 adaptiveSremBank80 (w1 j) (w2 j) w0 (w3 j) e:=by
 rw [readSremCache_hit _ _ _ (sremEightKeys_mem2 _ _ _ _ j)]
 exact adaptiveEarlySremBank80_eq _ _ _ _ _
#print axioms sremCache_hit
#print axioms sremMemo1_eq
#print axioms sremMemo2_eq
end D6RationalStartupAST




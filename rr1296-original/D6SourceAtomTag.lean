import D6SourceNor
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def isKx : AT→Bool
 | .scalar _=>false
 | .kx _=>true
def allKx (a:List AT):Prop:=∀x∈a,isKx x=true
lemma atomAdd_tag (d:I→A)(x y:AT):isKx (atomAdd d x y)=(isKx x||isKx y):=by cases x<;>cases y<;>rfl
lemma atomMul_tag (d:I→A)(u i q eu ei:C0)(x y:AT):isKx (atomMul d u i q eu ei x y)=(isKx x||isKx y):=by cases x<;>cases y<;>rfl
lemma atomNeg_tag (x:AT):isKx (atomNeg x)=isKx x:=by cases x<;>rfl
lemma atOrZero_tag (a:List AT)(ha:allKx a)(k:Nat)(hk:k<a.length):isKx (atOrZero a k)=true:=by
 unfold atOrZero
 rw [List.getElem?_eq_getElem hk,Option.getD_some]
 exact ha _ (List.getElem_mem hk)
lemma polyIndexPairs_mem (m n k:Nat)(p:Nat×Nat)(hp:p∈polyIndexPairs m n k):p.1<m∧p.2<n∧p.1+p.2=k:=by
 unfold polyIndexPairs at hp
 obtain ⟨hh,hk⟩:=List.mem_filter.mp hp
 obtain ⟨a,ha,hp⟩:=List.mem_flatMap.mp hh
 obtain ⟨b,hb,h⟩:=List.mem_map.mp hp
 subst p
 exact ⟨List.mem_range.mp ha,List.mem_range.mp hb,by simpa using hk⟩
lemma polyIndexPairs_nonempty (m n k:Nat)(hm:0<m)(hn:0<n)(hk:k<m+n-1):∃p,p∈polyIndexPairs m n k:=by
 let a:=min k (m-1)
 let b:=k-a
 have ha:a<m:=by dsimp [a];omega
 have hb:b<n:=by dsimp [b,a];omega
 have hab:a+b=k:=by dsimp [b,a];omega
 refine ⟨(a,b),?_⟩
 unfold polyIndexPairs
 apply List.mem_filter.mpr
 constructor
 · exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩
 · simp [hab]
lemma atomFold_tag (d:I→A)(u i q eu ei:C0)(a b:List AT)(L:List (Nat×Nat))(z:AT):
 isKx (L.foldl (fun h p=>atomAdd d h (atomMul d u i q eu ei (atOrZero a p.1) (atOrZero b p.2))) z)=
 (isKx z || L.any (fun p=>isKx (atOrZero a p.1)||isKx (atOrZero b p.2))):=by
 induction L generalizing z with
 | nil=>simp
 | cons p L ih=>simp [List.foldl_cons,ih,atomAdd_tag,atomMul_tag,Bool.or_assoc]
theorem atomPolyMul_allKx (d:I→A)(u i q eu ei:C0)(a b:List AT)(ha:0<a.length)(hb:0<b.length)
 (h:allKx a∨allKx b):allKx (atomPolyMul d u i q eu ei a b):=by
 intro x hx
 unfold atomPolyMul at hx
 obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hx
 rw [atomFold_tag]
 simp only [isKx,Bool.false_or,List.any_eq_true]
 obtain ⟨p,hp⟩:=polyIndexPairs_nonempty a.length b.length k ha hb (List.mem_range.mp hk)
 have hh:=polyIndexPairs_mem _ _ _ p hp
 refine ⟨p,hp,?_⟩
 rw [Bool.or_eq_true]
 rcases h with h|h
 · exact Or.inl (atOrZero_tag a h p.1 hh.1)
 · exact Or.inr (atOrZero_tag b h p.2 hh.2.1)
theorem atomPolyAdd_allKx (d:I→A)(a b:List AT)(ha:allKx a)(hb:allKx b):allKx (atomPolyAdd d a b):=by
 intro x hx
 unfold atomPolyAdd at hx
 obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hx
 rw [atomAdd_tag]
 have hh:=List.mem_range.mp hk
 by_cases ha':k<a.length
 · simp [atOrZero_tag a ha k ha']
 · have hb':k<b.length:=by omega
   simp [atOrZero_tag b hb k hb']
theorem atomPolyNeg_allKx (a:List AT)(ha:allKx a):allKx (atomPolyNeg a):=by
 intro x hx
 obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
 rw [atomNeg_tag]
 exact ha y hy
theorem atomPolyScale_allKx (d:I→A)(u i q eu ei:C0)(a:List AT)(b:AT)(ha:allKx a):allKx (atomPolyScale d u i q eu ei a b):=by
 intro x hx
 obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
 rw [atomMul_tag,ha y hy]
 simp
#print axioms atomPolyMul_allKx
#print axioms atomPolyAdd_allKx
end AtlasD6SourceCell
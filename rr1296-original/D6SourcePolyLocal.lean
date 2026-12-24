import D6SourceAtomLocal
import D6SourcePoly
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality D6FormalActualPorts
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def LocalAtomList (S:I→Prop)(a:(I→A)→List AT):Prop:=
 (∃ n:Nat,∀d,(a d).length=n) ∧ ∀ k,AtomLocal S (fun d=>atOrZero (a d) k)
lemma localList_ofFn {S:I→Prop}{n:Nat}{a:(I→A)→Fin n→AT}(ha:∀j,AtomLocal S (fun d=>a d j)):
 LocalAtomList S (fun d=>List.ofFn (a d)):=by
 refine ⟨⟨n,fun d=>by simp⟩,?_⟩
 intro k
 by_cases h:k<n
 · have he:(fun d=>atOrZero (List.ofFn (a d)) k)=(fun d=>a d ⟨k,h⟩):=by
     funext d; simp [atOrZero,h]
   rw [he]; exact ha ⟨k,h⟩
 · have he:(fun d=>atOrZero (List.ofFn (a d)) k)=(fun _=>(.scalar 0:AT)):=by
     funext d; simp [atOrZero,h]
   rw [he]; exact localAtom_scalar (fun _ _ _=>rfl)
lemma localPolyFold {S:I→Prop}{u i q eu ei:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {a b:(I→A)→List AT}(ha:LocalAtomList S a)(hb:LocalAtomList S b)(ps:List (Nat×Nat)){h:(I→A)→AT}(hh:AtomLocal S h):
 AtomLocal S (fun d=>ps.foldl (fun h p=>atomAdd d h (atomMul d (u d) (i d) (q d) (eu d) (ei d) (atOrZero (a d) p.1) (atOrZero (b d) p.2))) (h d)):=by
 induction ps generalizing h with
 | nil=>exact hh
 | cons p ps ih=>exact ih (localAtom_add hh (localAtom_mul hu hi hq heu hei (ha.2 p.1) (hb.2 p.2)))
lemma localPolyMul {S:I→Prop}{u i q eu ei:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {a b:(I→A)→List AT}(ha:LocalAtomList S a)(hb:LocalAtomList S b):
 LocalAtomList S (fun d=>atomPolyMul d (u d) (i d) (q d) (eu d) (ei d) (a d) (b d)):=by
 obtain ⟨m,hm⟩:=ha.1
 obtain ⟨n,hn⟩:=hb.1
 have h:(fun d=>atomPolyMul d (u d) (i d) (q d) (eu d) (ei d) (a d) (b d))=
   (fun d=>List.ofFn (fun k:Fin (m+n-1)=>(polyIndexPairs m n k.val).foldl (fun h p=>atomAdd d h (atomMul d (u d) (i d) (q d) (eu d) (ei d) (atOrZero (a d) p.1) (atOrZero (b d) p.2))) (.scalar 0))) :=by
   funext d
   unfold atomPolyMul
   rw [hm d,hn d]
   apply List.ext_getElem
   · simp
   · intro j h1 h2; simp
 rw [h]
 apply localList_ofFn
 intro k
 exact localPolyFold hu hi hq heu hei ha hb _ (localAtom_scalar (fun _ _ _=>rfl))
#print axioms localPolyMul
end AtlasD6SourceCell

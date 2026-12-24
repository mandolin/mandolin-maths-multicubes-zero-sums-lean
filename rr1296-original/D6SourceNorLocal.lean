import D6SourcePolyLocal
import D6SourceHLocal
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality D6FormalActualPorts
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
lemma localPolyAdd {S:I→Prop}{a b:(I→A)→List AT}(ha:LocalAtomList S a)(hb:LocalAtomList S b):
 LocalAtomList S (fun d=>atomPolyAdd d (a d) (b d)):=by
 obtain ⟨m,hm⟩:=ha.1
 obtain ⟨n,hn⟩:=hb.1
 have h:(fun d=>atomPolyAdd d (a d) (b d))=(fun d=>List.ofFn (fun k:Fin (max m n)=>atomAdd d (atOrZero (a d) k.val) (atOrZero (b d) k.val))):=by
   funext d
   unfold atomPolyAdd
   rw [hm d,hn d]
   apply List.ext_getElem
   · simp
   · intro j h1 h2; simp
 rw [h]
 exact localList_ofFn (fun k=>localAtom_add (ha.2 k.val) (hb.2 k.val))
lemma localPolyMap {S:I→Prop}{a:(I→A)→List AT}(ha:LocalAtomList S a)(f:(I→A)→AT→AT)(hf:∀x:(I→A)→AT,AtomLocal S x→AtomLocal S (fun d=>f d (x d))):
 LocalAtomList S (fun d=>(a d).map (f d)):=by
 obtain ⟨m,hm⟩:=ha.1
 have h:(fun d=>(a d).map (f d))=(fun d=>List.ofFn (fun k:Fin m=>f d (atOrZero (a d) k.val))):=by
   funext d
   apply List.ext_getElem
   · simp [hm d]
   · intro j h1 h2
     have hj:j < (a d).length:=by simpa using h1
     simp [atOrZero,List.getElem?_eq_getElem hj]
 rw [h]
 exact localList_ofFn (fun k=>hf _ (ha.2 k.val))
lemma localPolyNeg {S:I→Prop}{a:(I→A)→List AT}(ha:LocalAtomList S a):LocalAtomList S (fun d=>atomPolyNeg (a d)):=
 localPolyMap ha (fun _=>atomNeg) (fun _ hx=>localAtom_neg hx)
lemma localPolyScale {S:I→Prop}{u i q eu ei:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {a:(I→A)→List AT}{b:(I→A)→AT}(ha:LocalAtomList S a)(hb:AtomLocal S b):
 LocalAtomList S (fun d=>atomPolyScale d (u d) (i d) (q d) (eu d) (ei d) (a d) (b d)):=
 localPolyMap ha (fun d x=>atomMul d (u d) (i d) (q d) (eu d) (ei d) x (b d)) (fun _ hx=>localAtom_mul hu hi hq heu hei hx hb)
lemma localPolyCb {S:I→Prop}{u i q eu ei:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {a:(I→A)→List AT}(ha:LocalAtomList S a):LocalAtomList S (fun d=>atomPolyCb d (u d) (i d) (q d) (eu d) (ei d) (a d)):=
 localPolyMul hu hi hq heu hei ha (localPolyMul hu hi hq heu hei ha ha)
theorem localAtomNor {S:I→Prop}{u i q eu ei:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {a b c P:(I→A)→List AT}(ha:LocalAtomList S a)(hb:LocalAtomList S b)(hc:LocalAtomList S c)(hP:LocalAtomList S P):
 LocalAtomList S (fun d=>atomNor d (u d) (i d) (q d) (eu d) (ei d) (a d) (b d) (c d) (P d)):=by
 unfold atomNor atomPolySub
 apply localPolyAdd
 · apply localPolyAdd
   · exact localPolyCb hu hi hq heu hei ha
   · apply localPolyMul hu hi hq heu hei hP
     apply localPolyAdd
     · exact localPolyCb hu hi hq heu hei hb
     · exact localPolyMul hu hi hq heu hei hP (localPolyCb hu hi hq heu hei hc)
 · apply localPolyNeg
   apply localPolyScale hu hi hq heu hei
   · exact localPolyMul hu hi hq heu hei hP (localPolyMul hu hi hq heu hei (localPolyMul hu hi hq heu hei ha hb) hc)
   · exact localAtom_scalar (fun _ _ _=>rfl)
#print axioms localAtomNor
end AtlasD6SourceCell

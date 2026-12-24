import D6SourceKxMap
import D6CleanPortLocality
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality D6FormalActualPorts
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
def CellLocal (S:I→Prop)(f:(I→A)→C0):Prop:=
 (∀d,DenSupport S (toPort (f d))) ∧ ∀d e,Agree S d e→f d=f e
lemma localCell_port {S:I→Prop}{f:(I→A)→C0}(hf:CellLocal S f):Local S (fun d=>toPort (f d)):=
 ⟨hf.1,fun d e h=>congrArg toPort (hf.2 d e h)⟩
lemma port_to_localCell {S:I→Prop}{f:(I→A)→Port I A}(hf:Local S f):CellLocal S (fun d=>Cell.localized (f d)):=
 ⟨hf.1,fun d e h=>congrArg Cell.localized (hf.2 d e h)⟩
lemma localCell_plain (S:I→Prop)(a:A):CellLocal S (fun _=>(.plain a:C0)):=
 ⟨fun _=>den_const S a,fun _ _ _=>rfl⟩
lemma localCell_add {S:I→Prop}{f g:(I→A)→C0}(hf:CellLocal S f)(hg:CellLocal S g):
 CellLocal S (fun d=>add d (f d) (g d)):=by
 refine ⟨fun d=>by rw [add_port];exact add_support d (hf.1 d) (hg.1 d),?_⟩
 intro d e h
 dsimp only
 rw [hf.2 d e h,hg.2 d e h]
 have ha (x y:C0)(hx:DenSupport S (toPort x))(hy:DenSupport S (toPort y)):add d x y=add e x y:=by
   cases x <;> cases y <;> simp only [add]
   all_goals try rfl
   all_goals apply congrArg Cell.localized
   all_goals exact add_agree h hx hy
 exact ha (f e) (g e) (hf.1 e) (hg.1 e)
lemma localCell_mul {S:I→Prop}{f g:(I→A)→C0}(hf:CellLocal S f)(hg:CellLocal S g):
 CellLocal S (fun d=>mul (f d) (g d)):=⟨fun d=>by rw [mul_port];exact mul_support (hf.1 d) (hg.1 d),fun d e h=>congrArg₂ mul (hf.2 d e h) (hg.2 d e h)⟩
lemma localCell_neg {S:I→Prop}{f:(I→A)→C0}(hf:CellLocal S f):
 CellLocal S (fun d=>neg (f d)):=⟨fun d=>by rw [neg_port];exact neg_support (hf.1 d),fun d e h=>congrArg neg (hf.2 d e h)⟩
lemma localCell_leftTerm {S:I→Prop}{f g:(I→A)→C0}(hf:CellLocal S f)(hg:CellLocal S g):
 CellLocal S (fun d=>sourceLeftTerm (f d) (g d)):=by
 refine ⟨?_,?_⟩
 · intro d
   unfold sourceLeftTerm
   dsimp only
   split
   · rw [mul_port];exact mul_support (hf.1 d) (hg.1 d)
   · exact den_const S 0
 · intro d e h
   exact congrArg₂ sourceLeftTerm (hf.2 d e h) (hg.2 d e h)
lemma localCell_fold {S:I→Prop}(L:List ((I→A)→C0))(x:(I→A)→C0)(hx:CellLocal S x)(hl:∀f∈L,CellLocal S f):
 CellLocal S (fun d=>(L.map fun f=>f d).foldl (add d) (x d)):=by
 induction L generalizing x with
 | nil=>exact hx
 | cons y L ih=>
   have hy:=hl y (by simp)
   have hL:∀f∈L,CellLocal S f:=fun f hf=>hl f (by simp [hf])
   simpa only [List.map_cons,List.foldl_cons] using ih (fun d=>add d (x d) (y d)) (localCell_add hx hy) hL
lemma localCell_finSum {S:I→Prop}{n:Nat}(x:Fin n→(I→A)→C0)(hx:∀j,CellLocal S (x j)):
 CellLocal S (fun d=>cellSum d (List.ofFn fun j:Fin n=>x j d)):=by
 have h:=localCell_fold (List.ofFn x) _ (localCell_plain S 0) (by intro f hf;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hf; exact hx j)
 simpa only [List.map_ofFn,Function.comp_def,cellSum] using h
lemma localCell_mono {S:I→Prop}{u i:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(j:Fin 6):
 CellLocal S (fun d=>sourceMono (u d) (i d) j):=by
 unfold sourceMono
 split_ifs
 · exact localCell_plain S 1
 · exact hu
 · exact localCell_mul hu hu
 · exact hi
 · exact localCell_mul hi hu
 · exact localCell_mul (localCell_mul hi hu) hu
lemma localCell_low {S:I→Prop}{u i:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(c:Fin 6→(I→A)→C0)(hc:∀j,CellLocal S (c j)):
 CellLocal S (fun d=>sourceKxLow d (u d) (i d) (fun j=>c j d)):=by
 unfold sourceKxLow
 exact localCell_finSum _ (fun j=>localCell_leftTerm (hc j) (localCell_mono hu hi j))
lemma localCell_val {S:I→Prop}{u i q e:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(he:CellLocal S e)(c:Fin 6→(I→A)→C0)(hc:∀j,CellLocal S (c j)):
 CellLocal S (fun d=>sourceKxVal d (u d) (i d) (q d) (fun j=>c j d) (e d)):=
 localCell_add (localCell_low hu hi c hc) (localCell_mul hq he)
#print axioms localCell_add
#print axioms localCell_val
end AtlasD6SourceCell
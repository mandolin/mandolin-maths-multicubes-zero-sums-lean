import D6SourceKxLocal
import D6SourceAtomMap
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality D6FormalActualPorts
variable {I A:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
local notation "AT" => SourceAtom I A
def PlainLocal (S:I→Prop)(a:(I→A)→A):Prop:=∀d e,Agree S d e→a d=a e
lemma localCell_plainFun {S:I→Prop}{a:(I→A)→A}(ha:PlainLocal S a):
 CellLocal S (fun d=>(.plain (a d):C0)):=⟨fun d=>den_const S (a d),fun d e h=>congrArg Cell.plain (ha d e h)⟩
def AtomLocal (S:I→Prop)(x:(I→A)→AT):Prop:=
 (∃a:(I→A)→A,(∀d,x d=.scalar (a d))∧PlainLocal S a)∨
 ∃a:(I→A)→SourceKx I A,(∀d,x d=.kx (a d))∧KxLocal S a
lemma localAtom_scalar {S:I→Prop}{a:(I→A)→A}(ha:PlainLocal S a):AtomLocal S (fun d=>(.scalar (a d):AT)):=
 Or.inl ⟨a,fun _=>rfl,ha⟩
lemma localAtom_kx {S:I→Prop}{a:(I→A)→SourceKx I A}(ha:KxLocal S a):AtomLocal S (fun d=>(.kx (a d):AT)):=
 Or.inr ⟨a,fun _=>rfl,ha⟩
lemma localKx_add {S:I→Prop}{x y:(I→A)→SourceKx I A}(hx:KxLocal S x)(hy:KxLocal S y):
 KxLocal S (fun d=>sourceKxAdd d (x d) (y d)):=
 ⟨fun j=>localCell_add (hx.1 j) (hy.1 j),localCell_add hx.2 hy.2⟩
lemma localKx_neg {S:I→Prop}{x:(I→A)→SourceKx I A}(hx:KxLocal S x):
 KxLocal S (fun d=>sourceKxNeg (x d)):=
 ⟨fun j=>localCell_neg (hx.1 j),localCell_neg hx.2⟩
lemma localKx_scalarMul {S:I→Prop}{x:(I→A)→SourceKx I A}{a:(I→A)→A}(hx:KxLocal S x)(ha:PlainLocal S a):
 KxLocal S (fun d=>sourceKxScalarMul (.plain (a d)) (x d)):=
 ⟨fun j=>localCell_mul (hx.1 j) (localCell_plainFun ha),localCell_mul hx.2 (localCell_plainFun ha)⟩
lemma localKx_scalarAdd {S:I→Prop}{x:(I→A)→SourceKx I A}{a:(I→A)→A}(hx:KxLocal S x)(ha:PlainLocal S a):
 KxLocal S (fun d=>sourceKxScalarAdd d (.plain (a d)) (x d)):=by
 refine ⟨?_,hx.2⟩
 intro j
 by_cases h:j=0
 · subst j;exact localCell_add (hx.1 0) (localCell_plainFun ha)
 · simpa only [sourceKxScalarAdd,if_neg h] using localCell_add (hx.1 j) (localCell_plain S 0)
lemma localAtom_add {S:I→Prop}{x y:(I→A)→AT}(hx:AtomLocal S x)(hy:AtomLocal S y):
 AtomLocal S (fun d=>atomAdd d (x d) (y d)):=by
 rcases hx with ⟨a,ha,hla⟩|⟨a,ha,hla⟩ <;> rcases hy with ⟨b,hb,hlb⟩|⟨b,hb,hlb⟩
 · exact Or.inl ⟨fun d=>a d+b d,fun d=>by dsimp only;rw [ha d,hb d];rfl,fun d e h=>congrArg₂ HAdd.hAdd (hla d e h) (hlb d e h)⟩
 · exact Or.inr ⟨fun d=>sourceKxScalarAdd d (.plain (a d)) (b d),fun d=>by dsimp only;rw [ha d,hb d];rfl,localKx_scalarAdd hlb hla⟩
 · exact Or.inr ⟨fun d=>sourceKxScalarAdd d (.plain (b d)) (a d),fun d=>by dsimp only;rw [ha d,hb d];rfl,localKx_scalarAdd hla hlb⟩
 · exact Or.inr ⟨fun d=>sourceKxAdd d (a d) (b d),fun d=>by dsimp only;rw [ha d,hb d];rfl,localKx_add hla hlb⟩
lemma localAtom_neg {S:I→Prop}{x:(I→A)→AT}(hx:AtomLocal S x):
 AtomLocal S (fun d=>atomNeg (x d)):=by
 rcases hx with ⟨a,ha,hla⟩|⟨a,ha,hla⟩
 · exact Or.inl ⟨fun d=> -a d,fun d=>by dsimp only;rw [ha d];rfl,fun d e h=>congrArg Neg.neg (hla d e h)⟩
 · exact Or.inr ⟨fun d=>sourceKxNeg (a d),fun d=>by dsimp only;rw [ha d];rfl,localKx_neg hla⟩
lemma localAtom_mul {S:I→Prop}{u i q eu ei:(I→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei)
 {x y:(I→A)→AT}(hx:AtomLocal S x)(hy:AtomLocal S y):
 AtomLocal S (fun d=>atomMul d (u d) (i d) (q d) (eu d) (ei d) (x d) (y d)):=by
 rcases hx with ⟨a,ha,hla⟩|⟨a,ha,hla⟩ <;> rcases hy with ⟨b,hb,hlb⟩|⟨b,hb,hlb⟩
 · exact Or.inl ⟨fun d=>a d*b d,fun d=>by dsimp only;rw [ha d,hb d];rfl,fun d e h=>congrArg₂ HMul.hMul (hla d e h) (hlb d e h)⟩
 · exact Or.inr ⟨fun d=>sourceKxScalarMul (.plain (a d)) (b d),fun d=>by dsimp only;rw [ha d,hb d];rfl,localKx_scalarMul hlb hla⟩
 · exact Or.inr ⟨fun d=>sourceKxScalarMul (.plain (b d)) (a d),fun d=>by dsimp only;rw [ha d,hb d];rfl,localKx_scalarMul hla hlb⟩
 · exact Or.inr ⟨fun d=>sourceKxMul d (u d) (i d) (q d) (eu d) (ei d) (a d) (b d),fun d=>by dsimp only;rw [ha d,hb d];rfl,localKx_mul hu hi hq heu hei hla hlb⟩
lemma localAtom_asKx {S:I→Prop}{x:(I→A)→AT}(hx:AtomLocal S x):
 KxLocal S (fun d=>(x d).asKx):=by
 rcases hx with ⟨a,ha,hla⟩|⟨a,ha,hla⟩
 · have h:(fun d=>(x d).asKx)=(fun d=>sourceScalarKx (a d)):=by funext d;rw [ha d];rfl
   rw [h]
   refine ⟨?_,localCell_plain S 0⟩
   intro j
   by_cases he:j=0
   · subst j;exact localCell_plainFun hla
   · simpa only [sourceScalarKx,if_neg he] using localCell_plain S 0
 · have h:(fun d=>(x d).asKx)=a:=by funext d;rw [ha d];rfl
   rwa [h]
#print axioms localAtom_mul
#print axioms localAtom_asKx
end AtlasD6SourceCell
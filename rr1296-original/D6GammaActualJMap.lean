import D6GammaSourceMap
namespace AtlasD6GammaActualJMap
open AtlasD6GammaLanes AtlasD6GammaSourceMap
variable {K A:Type*}[CommRing K][CommRing A]
open AtlasD6GammaFrontExpr in
lemma jp_map (φ:K→+*A)(ctx:Ctx K)(a:J K)(n:Nat):
 jm φ (jp ctx a n)=jp (cm φ ctx) (jm φ a) n:=by
 induction n with
 | zero=>simp [jp,jc,jm]
 | succ n ih=>simp [jp,ih]
open AtlasD6GammaFrontExpr in
lemma je_map (φ:K→+*A)(ctx:Ctx K)(u:Fin 8→J K)(e:E):
 jm φ (je ctx u e)=je (cm φ ctx) (fun i=>jm φ (u i)) e:=by
 induction e with
 | var i=>rfl
 | lit n=>simp [je,jc,jm]
 | add a b ia ib=>simp [je,ia,ib]
 | mul a b ia ib=>simp [je,ia,ib]
 | neg a ia=>simp [je,ia]
 | sub a b ia ib=>simp [je,ia,ib]
 | pow a n ia=>simp [je,jp_map,ia]
open AtlasD6GammaActualFrontLane AtlasD6GammaFrontExpr in
theorem frontJ_map (φ:K→+*A)(ctx:Ctx K)(s H C L v0 v1 v2:K):
 (fun i=>jm φ (frontJ ctx s H C L v0 v1 v2 i))=frontJ (cm φ ctx) (φ s) (φ H) (φ C) (φ L) (φ v0) (φ v1) (φ v2):=by
 funext i
 unfold frontJ
 rw [je_map]
 have h:(fun i=>jm φ (![jc s,jc H,jx,jc C,jc L,jc v0,jc v1,jc v2] i))=![jc (φ s),jc (φ H),jx,jc (φ C),jc (φ L),jc (φ v0),jc (φ v1),jc (φ v2)]:=by
  funext i;fin_cases i <;> simp [jm,jc,jx]
 rw [h]
open AtlasD6GammaSplitJSource in
lemma jpow_map (φ:K→+*A)(ctx:Ctx K)(a:J K)(n:Nat):
 jm φ (jpow ctx a n)=jpow (cm φ ctx) (jm φ a) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [jpow,ih]
open AtlasD6GammaSplitJSource AtlasD6GammaExpression in
lemma jeval_map (φ:K→+*A)(ctx:Ctx K)(u:Fin 7→J K)(e:Expr):
 jm φ (jeval ctx u e)=jeval (cm φ ctx) (fun i=>jm φ (u i)) e:=by
 induction e <;> simp_all [jeval,jpow_map]
open AtlasD6GammaSplitJSource in
theorem splitJ_map (φ:K→+*A)(ctx:Ctx K)(s H j b c:K):
 (fun i=>jm φ (splitJ ctx s H j b c i))=splitJ (cm φ ctx) (φ s) (φ H) (φ j) (φ b) (φ c):=by
 funext i
 unfold splitJ
 rw [jeval_map]
 have h:(fun i=>jm φ (![jc s,jc H,jx,jc j,jc b,jc c,jzero] i))=![jc (φ s),jc (φ H),jx,jc (φ j),jc (φ b),jc (φ c),jzero]:=by
  funext i;fin_cases i <;> simp [jm,jc,jx,jzero]
 rw [h]
#print axioms frontJ_map
#print axioms splitJ_map
end AtlasD6GammaActualJMap
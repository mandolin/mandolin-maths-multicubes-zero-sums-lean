import D6CleanActualNeutral
namespace AtlasD6RelativeMap
open AtlasD6DnormMap D6Tag1DnormActual D6ActualJbase
variable {R S:Type*}[CommRing R][CommRing S]
lemma mulK_map (φ:R→+*S)(d:Nat→R)(k:Nat)(i j m:Fin (2^k)):
 φ (mulK d k i j m)=mulK (φ∘d) k i j m := by
 unfold mulK
 split <;> simp [prefix_map]
lemma mulAt_map (φ:R→+*S)(d:Nat→R)(k:Nat)(a b:Fin (2^k)→R):
 φ∘mulAt d k a b=mulAt (φ∘d) k (φ∘a) (φ∘b) := by
 funext m
 simp [mulAt,mulK_map,Function.comp_def]
lemma join_map (φ:R→+*S)(k:Nat)(a b:Fin (2^k)→R):
 φ∘join k a b=join k (φ∘a) (φ∘b) := by
 funext i
 unfold join Function.comp
 split <;> simp [*]
lemma smul_map (φ:R→+*S)(c:R){n:Nat}(a:Fin n→R):
 φ∘(c•a)=φ c•(φ∘a) := by
 funext i
 simp [Pi.smul_apply,Function.comp_def]
lemma low_map (φ:R→+*S)(k:Nat)(a:Fin (2^(k+1))→R):φ∘lower k a=lower k (φ∘a):=rfl
lemma high_map (φ:R→+*S)(k:Nat)(a:Fin (2^(k+1))→R):φ∘upper k a=upper k (φ∘a):=rfl
theorem L_map (φ:R→+*S)(d:Nat→R)(k:Nat)(a:Fin (2^k)→R):
 φ∘actualL d k a=actualL (φ∘d) k (φ∘a) := by
 induction k with
 | zero=>funext i;simp [actualL]
 | succ k ih=>
   simp only [actualL,join_map,mulAt_map,smul_map,ih,normW_map,low_map,high_map,map_neg,map_one]
#print axioms L_map
end AtlasD6RelativeMap
import D6CleanNuBase
namespace AtlasD6NuEnd
open AtlasD6TowerRecursion AtlasD6CubicFirst AtlasD6NuTower AtlasD6NuBottom D6Tag1DnormActual D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
lemma re_adj_mul {δ:B}(a b:Quad B δ)(c:B):
 (qAdj a c*b).re=c*lowAfterAdj a b := by
 simp [qAdj,lowAfterAdj,QuadraticAlgebra.re_mul];ring
lemma readL_mul_down {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(U X:Fin (2^(k+1))→S)(c:S):
 ((extendTape h).read (mulAt d (k+1) (c • actualL d (k+1) U) X)).re =
 (f c*h.read (actualL d k (normW d k (lower k U) (upper k U)))) *
 lowAfterAdj ((extendTape h).read U) ((extendTape h).read X) := by
 rw [(extendTape h).read_mul,(extendTape h).read_smul,extend_adj]
 have he (a:Quad B (f (d k)))(z:B):
  ((CMap (f (d k))) (f c))*qAdj a z=qAdj a (f c*z) := by
  apply QuadraticAlgebra.ext <;> simp [qAdj,CMap,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
 rw [show ((CMap (f (d k))).comp f) c=CMap (f (d k)) (f c) from rfl,he,re_adj_mul]
lemma readL_times {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(U X:Fin (2^(k+1))→S)(c:S):
 ((CMap (f (d k))) (f c) * (extendTape h).read (actualL d (k+1) U) * (extendTape h).read X).re =
 (f c*h.read (actualL d k (normW d k (lower k U) (upper k U)))) *
 lowAfterAdj ((extendTape h).read U) ((extendTape h).read X) := by
 rw [←readL_mul_down h U X c,(extendTape h).read_mul,(extendTape h).read_smul]
 rfl

lemma readL_down_any {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(U:Fin (2^(k+1))→S)(Y:Quad B (f (d k)))(c:S):
 (CMap (f (d k)) (f c) * (extendTape h).read (actualL d (k+1) U) * Y).re =
 (f c*h.read (actualL d k (normW d k (lower k U) (upper k U)))) *
 lowAfterAdj ((extendTape h).read U) Y := by
 rw [extend_adj]
 simp [qAdj,lowAfterAdj,CMap,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
 ring
lemma cubic_read_coeff (x:Fin 6→ℚ)(y:Base):
 (cubDecode ((fBase (AtlasSixBridge.enc (AtlasSix.barOf x))*y).re)).c0 =
 cNu (cubDecode (normU (fBase (AtlasSixBridge.enc x))))
  (cubDecode (lowAfterAdj (fBase (AtlasSixBridge.enc x)) y)) := by
 rw [base_bar,re_adj_mul]
 let w:=lowAfterAdj (fBase (AtlasSixBridge.enc x)) y
 change (cubDecode (cubEncode (cAdj (cubDecode (normU (fBase (AtlasSixBridge.enc x))))) * w)).c0 = _
 rw [←cubEncode_decode w,←cubEncode_mul,cubDecode_encode]
 simp [cmul,cAdj,cNu,w]
 ring
#print axioms readL_down_any
#print axioms cubic_read_coeff
end AtlasD6NuEnd

import RR1296D4B2ActualQuadNormAdj
import D6CleanNuCombine
set_option maxHeartbeats 1500000
namespace RR1296D4B2ActualTowerAdjProduct
open RR1296D4B2ActualQuadNormAdj
open AtlasD6TowerRecursion AtlasD6CubicFirst AtlasD6NuCombine AtlasSixBridge D6Tag1DnormActual D6ActualJbase
variable {S B:Type*} [CommRing S] [CommRing B]
lemma qAdj_mul_norm {d:B}(z:Quad B d)(c:B) : z*qAdj z c=CMap d (normU z*c) := by
  have h1:qAdj z c=⟨z.re*c,-z.im*c⟩ := by apply QuadraticAlgebra.ext <;> simp [qAdj] <;> ring
  have h2:normU z=z.re^2-d*z.im^2 := by simp [normU] <;> ring
  rw [h1,h2]
  exact actual_quad_adj_product d z c
lemma actualL_product_extend {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(U:Fin (2^(k+1))→S) :
    (extendTape h).read U*(extendTape h).read (actualL d (k+1) U)=
       CMap (f (d k)) (h.read (normW d k (lower k U) (upper k U))*h.read (actualL d k (normW d k (lower k U) (upper k U)))) := by
  rw [extend_adj,qAdj_mul_norm,extend_norm]
noncomputable def actualL_product_four (d:Nat→S)(f:S→+*B)(U:Fin 16→S) := by
  let h0:=baseTape d f
  let h1:=extendTape h0
  let h2:=extendTape h1
  let h3:=extendTape h2
  let h4:=extendTape h3
  let U3:=normW d 3 (lower 3 U) (upper 3 U)
  let U2:=normW d 2 (lower 2 U3) (upper 2 U3)
  let U1:=normW d 1 (lower 1 U2) (upper 1 U2)
  let U0:=normW d 0 (lower 0 U1) (upper 0 U1)
  have H0: h0.read U0*h0.read (actualL d 0 U0)=h0.read U0 := by simp [h0,baseTape,actualL]
  have H1:=actualL_product_extend h0 U1
  have H2:=actualL_product_extend h1 U2
  have H3:=actualL_product_extend h2 U3
  have H4:=actualL_product_extend h3 U
  exact H4.trans (congrArg (CMap _) (H3.trans (congrArg (CMap _) (H2.trans (congrArg (CMap _) (H1.trans (congrArg (CMap _) H0)))))))
#print axioms actualL_product_extend
#print axioms actualL_product_four
end RR1296D4B2ActualTowerAdjProduct




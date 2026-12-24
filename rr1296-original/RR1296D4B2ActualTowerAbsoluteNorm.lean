import RR1296D4B2ActualCubicNorm
namespace RR1296D4B2ActualTowerAbsoluteNorm
open RR1296D4B2ActualCubicNorm RR1296D4B2ActualQuadNormAdj AtlasD6CubicFirst AtlasD6PhysicalN AtlasD6TowerRecursion D6Tag1DnormActual D6ActualJbase AtlasSixBridge
lemma normU_eq_algebra_norm {B:Type*}[CommRing B](d:B)(z:Quad B d) : Algebra.norm B z=normU z := actual_quad_relative_norm d z
lemma absolute_norm_read_step {B S K:Type*}[CommRing B][CommRing S][CommRing K][Algebra K B][Module.Free K B] {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(U:Fin (2^(k+1))→S) :
    Algebra.norm K ((extendTape h).read U)=Algebra.norm K (h.read (normW d k (lower k U) (upper k U))) := by
  rw [actual_quad_absolute_norm]
  change Algebra.norm K (normU ((extendTape h).read U))=_
  rw [extend_norm]
lemma absolute_normU {B K:Type*}[CommRing B][CommRing K][Algebra K B][Module.Free K B](d:B)(z:Quad B d) : Algebra.norm K z=Algebra.norm K (normU z) := actual_quad_absolute_norm d z
lemma actual_tower_absolute_norm (raw:Fin 137→ℤ) :
   Algebra.norm ℚ (actualPackedU raw bc bu bi bu_cube bi_square)= (AtlasRaw137.exactStart raw).r*AtlasSix.rOf (actualOut raw) := by
   letI := (D6ActualJbase.cubicMod_monic (K:=ℚ)).free_adjoinRoot
   letI := (D6ActualJbase.cubicMod_monic (K:=ℚ)).finite_adjoinRoot
   have E := totalNormActual raw
   rw [absolute_normU,absolute_normU,absolute_normU,absolute_normU,absolute_normU,actual_cubic_norm]
   exact E
#print axioms absolute_norm_read_step
#print axioms actual_tower_absolute_norm
end RR1296D4B2ActualTowerAbsoluteNorm


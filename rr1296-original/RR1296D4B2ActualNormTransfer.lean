import RR1296D4B2ActualTowerAbsoluteNorm
namespace RR1296D4B2ActualNormTransfer
open RR1296D4B2ActualTowerAbsoluteNorm AtlasD6CubicFirst AtlasD6PhysicalN AtlasD6TowerRecursion D6Tag1DnormActual D6ActualJbase AtlasSixBridge
variable {K:Type*}[Field K][CharZero K][Algebra ℚ K]
lemma actual_tower_norm_transfer (raw:Fin 137→ℤ)(e:_ ≃ₐ[ℚ] K) (a:K)(ha:e (actualPackedU raw bc bu bi bu_cube bi_square)=a):
 Algebra.norm ℚ a=(AtlasRaw137.exactStart raw).r*AtlasSix.rOf (actualOut raw) := by
 rw [←ha]
 exact (Algebra.norm_eq_of_algEquiv e (actualPackedU raw bc bu bi bu_cube bi_square)).trans (actual_tower_absolute_norm raw)
#print axioms actual_tower_norm_transfer
end RR1296D4B2ActualNormTransfer



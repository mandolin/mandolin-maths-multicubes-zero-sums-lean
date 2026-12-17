import Multicubes.Family

namespace Multicubes

-- V3, Explicit five-cube atlas: polynomial quotient of mixed terms.
def atlasD (n H S Z Q : ℤ) : ℤ := 4*Z^3-S^6+H^6-n*Q

-- The mixed sixth-power terms divided by m*n.
def mixedSixQuot (m n H G : ℤ) : ℤ :=
  6*m^4*H^5*G + 15*m^3*n*H^4*G^2 +
  20*m^2*n^2*H^3*G^3 + 15*m*n^3*H^2*G^4 +
  6*n^4*H*G^5

theorem mixedSix_identity (m n H G : ℤ) :
    (m*H+n*G)^6 = m^6*H^6+n^6*G^6+
      m*n*mixedSixQuot m n H G := by
  unfold mixedSixQuot
  ring

def atlasQuot (n H S Z Q m G U V R : ℤ) : ℤ :=
  m^5*Q+n^5*R + 12*m^3*n*Z^2*V + 12*m*n^3*Z*V^2
    - mixedSixQuot m n S U + mixedSixQuot m n H G

theorem atlas_compose_identity (n H S Z Q m G U V R : ℤ) :
    atlasD (n*m) (m*H+n*G) (m*S+n*U) (m^2*Z+n^2*V)
      (atlasQuot n H S Z Q m G U V R) =
      m^6*atlasD n H S Z Q + n^6*atlasD m G U V R := by
  unfold atlasD atlasQuot mixedSixQuot
  ring

theorem atlas_compose_zero (n H S Z Q m G U V R : ℤ)
    (h : atlasD n H S Z Q = 0) (h' : atlasD m G U V R = 0) :
    atlasD (n*m) (m*H+n*G) (m*S+n*U) (m^2*Z+n^2*V)
      (atlasQuot n H S Z Q m G U V R) = 0 := by
  rw [atlas_compose_identity, h, h']
  ring

theorem atlas_neutral (n H S Z Q : ℤ) :
    atlasQuot n H S Z Q 1 0 0 0 0 = Q := by
  simp [atlasQuot, mixedSixQuot]

end Multicubes

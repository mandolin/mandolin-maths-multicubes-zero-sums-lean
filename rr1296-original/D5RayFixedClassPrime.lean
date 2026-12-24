import D5RayTransportCommonField
import D5RayExactPrimeField
namespace D5RayFixedClassPrime
open D5RayActualGroup D5RayCompositumFiber D5RayActualCompositum D5RayTransportCommonField D5RayNumberFieldLifts D5RayActualFrobPrime D5RayExactPrimeField NumberField Polynomial
open scoped NumberField
attribute [local instance] Ideal.Quotient.field
variable {E M R L:Type*}[Field E][NumberField E][Field M][CharZero M][Field R][Field L][NumberField L]
  [Algebra E M][Algebra E R][Algebra E L][Algebra M L][Algebra R L]
  [IsScalarTower E M L][IsScalarTower E R L][Normal E M][Normal E R][Normal E L]
variable {A:Type*}[CommGroup A]
/-- All data fixed before the ray-prime selection. A single conjugacy
class supplies the requested ray field restriction and the actual six
root signs; the common integer denominator is independent of the prime. -/
structure Prepared (D:Data E M)(ray:Aut E R) where
  k : Aut E L
  n : ℤ
  n_ne : n≠0
  a : Fin 7→𝓞 E
  ta : Fin 3→𝓞 L
  ra : Fin 3→𝓞 L
  ha : ∀i,(a i:E)=(n:E)*baseValues (liftedData D : Data E L) i
  ht : ∀i,(ta i:L)=(n:L)*(liftedData D : Data E L).tau i
  hr : ∀i,(ra i:L)=(n:L)*(liftedData D : Data E L).rho i
  coherent : ∀v:Aut E L,
    (AlgEquiv.restrictNormalHom R) (v*k*v⁻¹)=ray ∧
    D5RaySigned.admissible (encode (liftedData D : Data E L) (v*k*v⁻¹))
theorem prepare (D:Data E M)(artin:Aut E R≃*A)(ray:Aut E R)
    (hT:∀i j:Fin 3,∃g:Aut E M,g (D.tau i)=D.tau j):
    Nonempty (Prepared (L:=L) D ray):=by
  obtain ⟨n,hn,a,t,r,ha,ht,hr⟩:=actual_common_lifts (liftedData D : Data E L)
  obtain ⟨k,hR,hM,_⟩:=common_normal_ray_fiber (L:=L) D artin ray hT
  refine ⟨⟨k,n,hn,a,t,r,ha,ht,hr,?_⟩⟩
  intro v
  constructor
  · apply artin.injective
    simp only [map_mul,map_inv,hR]
    simp
  · rw [lift_encode]
    change D5RaySigned.admissible (encode D ((AlgEquiv.restrictNormalHom M) (v*k*v⁻¹)))
    rw [map_mul,map_mul,map_inv]
    change D5RaySigned.admissible (encode D (conjAuto ((AlgEquiv.restrictNormalHom M) v) ((AlgEquiv.restrictNormalHom M) k)))
    rw [encode_conj]
    exact conjugacy_admissible _ _ hM
/-- At any actually selected degree-one prime over the fixed base ideal,
arithmetic Frobenius in the chosen conjugacy class gives BOTH the actual
ray restriction and the original F_p[X]/(4X³+1) unit square, with
coefficients reduced from that same fixed source. -/
theorem selected_prime (D:Data E M)(ray:Aut E R)(w:Prepared (L:=L) D ray)
    (v:Aut E L)(Q:Ideal (𝓞 L))[Q.IsMaximal][(Q.under (𝓞 E)).IsMaximal]
    (hnQ:(w.n:𝓞 L)∉Q)
    (p:ℕ)(hp:p.Prime)[Fintype (F (E:=E) Q)](hcard:Fintype.card (F (E:=E) Q)=p)
    (Hf:(RingOfIntegers.mapAlgHom (k:=E) (v*w.k*v⁻¹)).IsArithFrobAt Q):
    letI : Fact p.Prime:=⟨hp⟩
    let φ: F (E:=E) Q≃+* ZMod p:=(ZMod.ringEquivOfPrime _ hp hcard).symm
    (AlgEquiv.restrictNormalHom R) (v*w.k*v⁻¹)=ray ∧
    ∃z:AdjoinRoot (C (4:ZMod p)*X^3+1),IsUnit z∧z^2=
      AdjoinRoot.mk (C (4:ZMod p)*X^3+1)
        (C (φ (baseRes Q w.n (w.a 1)))*(C (φ (baseRes Q w.n (w.a 2)))-X)):=by
  letI : Fact p.Prime:=⟨hp⟩
  exact ⟨(w.coherent v).1,actual_Fp_square Q (liftedData D : Data E L) (v*w.k*v⁻¹)
    (w.coherent v).2 w.n w.n_ne hnQ w.a w.ta w.ra w.ha w.ht w.hr p hp hcard Hf⟩
#print axioms prepare
#print axioms selected_prime
end D5RayFixedClassPrime

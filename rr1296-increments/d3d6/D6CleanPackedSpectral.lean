import D6CleanPackedWeighted
namespace AtlasD6PackedSpectral
open AtlasD6PackedPower AtlasD6PackedRead AtlasD6PackedWeighted AtlasD6TowerRecursion AtlasD6PhysicalRead AtlasD6PhysicalAux AtlasD6PhysicalProduction AtlasSixBridge AtlasRaw137 D6ActualJbase D6Tag1DnormActual AtlasD6CubicFirst Polynomial
variable {B:Type*}[CommRing B]
theorem read_weighted_poly (raw:Fin 137→ℤ)(X:Fin 16→Fin 6→ℚ)(c:ℚ)(n:Nat)(co:Fin (n+1)→ℚ)
 (f:AtlasSixBridge.W→+*B)(h:TapeHom (normInputs raw).2.1 4 f)(hu:h.read (AtlasD6NeutralNorm.unity 4)=1)
 (p:ℚ[X])(hc:∀i,co i=p.coeff i.val):
 h.read (fun i=>enc (weightedTape (srcDs raw (exactStart raw).r) X c n co i)) =
 physicalEv (f.comp scalarHom) (h.read (fun i=>enc (X i))) ((f.comp scalarHom) c) n p := by
 refine (read_weighted raw X c n co f h hu).trans ?_
 rw [physicalEv_terms,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp only [hc]
 exact Fin.sum_univ_eq_sum_range (fun k=>(f.comp scalarHom) (p.coeff k)*(h.read (fun i=>enc (X i)))^k*((f.comp scalarHom) c)^(n-k)) (n+1)
noncomputable def read_spectrum (raw:Fin 137→ℤ)(X:Fin 16→Fin 6→ℚ)(c:ℚ)(j:Fin 4)
 (f:AtlasSixBridge.W→+*B)(h:TapeHom (normInputs raw).2.1 4 f)(hu:h.read (AtlasD6NeutralNorm.unity 4)=1) :=
 abstract_actual_spectrum_identity raw (exactStart raw).r j (f.comp scalarHom)
 (h.read (fun i=>enc (X i))) ((f.comp scalarHom) c)
 (fun n co=>h.read (fun i=>enc (weightedTape (srcDs raw (exactStart raw).r) X c n co i)))
 (fun n co p hp=>read_weighted_poly raw X c n co f h hu p hp)
noncomputable def actualPackedSpectrum (raw:Fin 137→ℤ)(X:Fin 16→Fin 6→ℚ)(c:ℚ)(j:Fin 4) :=
 read_spectrum raw X c j _ (packFour (normInputs raw).2.1 fBase) (unit_four (normInputs raw).2.1 fBase)
#print axioms read_weighted_poly
#print axioms read_spectrum
#print axioms actualPackedSpectrum
end AtlasD6PackedSpectral

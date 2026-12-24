import RR1296D4B2ActualKernelSeedReverse
namespace RR1296D4B2ActualKernelSeedInteger
open Matrix RR1296D4B2ActualKernelSeedReverse
variable {R S ι ρ:Type*}[CommRing R][CommRing S][Fintype ι][DecidableEq ι][Fintype ρ]
lemma d6_raw_map (φ:R→+*S)(M:Matrix ι ι R)(F:Matrix ι ρ R)(b:ρ→R):
 (fun j=>φ (D6Tag1RealCenteredKernel.raw M F b j))=D6Tag1RealCenteredKernel.raw (φ.mapMatrix M) (F.map φ) (fun j=>φ (b j)):=by
 funext j
 cases j with
 | inl i =>
  simp only [D6Tag1RealCenteredKernel.raw,Sum.elim_inl,Pi.neg_apply,map_neg]
  congr 1
  rw [←RingHom.map_adjugate]
  simp [mulVec,dotProduct,map_sum,map_mul]
 | inr i =>
  simp [D6Tag1RealCenteredKernel.raw,smul_eq_mul,RingHom.map_det,map_mul,Pi.smul_apply]
lemma actual_integer_kernel_center_seed (q:ℕ)[Fact q.Prime](M:Matrix (Fin 18) (Fin 18) ℤ)(F:Matrix (Fin 18) (Fin 6) ℤ)
 (hdet:((M.det:ℤ):ZMod q)≠0)(x:Fin 18→ℤ)(y:Fin 6→ℤ)
 (hker:(Int.castRingHom (ZMod q)).mapMatrix M*ᵥ(fun j=>(x j:ZMod q))+
 F.map (Int.castRingHom (ZMod q))*ᵥ(fun j=>(y j:ZMod q))=0):
 ∃ b:Fin 6→ℤ,∃ δ:Fin 18⊕Fin 6→ℤ, D6Tag1RealCenteredKernel.raw M F b+(q:ℤ) • δ=Sum.elim x y := by
 let φ:=Int.castRingHom (ZMod q)
 have hdet':(φ.mapMatrix M).det≠0:=by rw [←RingHom.map_det];exact hdet
 obtain ⟨b,hb⟩:=actual_integer_kernel_seed_reverse q (φ.mapMatrix M) (F.map φ) hdet' _ _ hker
 change D6Tag1RealCenteredKernel.raw (φ.mapMatrix M) (F.map φ) (fun j=>φ (b j))=Sum.elim (fun j=>φ (x j)) (fun j=>φ (y j)) at hb
 have H (j:Fin 18⊕Fin 6):((D6Tag1RealCenteredKernel.raw M F b j:ℤ):ZMod q)=((Sum.elim x y j:ℤ):ZMod q):=by
  change φ (D6Tag1RealCenteredKernel.raw M F b j)=φ (Sum.elim x y j)
  rw [show φ (D6Tag1RealCenteredKernel.raw M F b j)=D6Tag1RealCenteredKernel.raw (φ.mapMatrix M) (F.map φ) (fun k=>φ (b k)) j from congrFun (d6_raw_map φ M F b) j,hb]
  cases j <;> rfl
 have G (j:Fin 18⊕Fin 6):∃ δ:ℤ,D6Tag1RealCenteredKernel.raw M F b j+(q:ℤ)*δ=Sum.elim x y j:=RR1296D4B2ActualNeutralWitness.neutral_center q _ _ (H j)
 choose δ hd using G
 exact ⟨b,δ,funext hd⟩
#print axioms actual_integer_kernel_center_seed
end RR1296D4B2ActualKernelSeedInteger




import D6SourceCoefficientSpectralFraction
set_option linter.all false
namespace AtlasD6CoefficientSpectrum
open MvPolynomial
noncomputable section
local instance : CharZero K where
 cast_injective := by
  intro m n h
  apply (Nat.cast_injective (R:=R))
  apply IsFractionRing.injective R K
  simpa using h
def rI:R:=X 0
def cI (j:Fin 4):R:=X ⟨1+j.val,by omega⟩
def bI (j:Fin 4):R:=X ⟨5+j.val,by omega⟩
def aI (j:Fin 4):R:=X ⟨9+j.val,by omega⟩
def pairP (n:Nat):P×P:=
 AtlasPolynomialLift.newt (fun k=>C ((k:ℚ)⁻¹)) (castP rI)
 (AtlasPolynomialLift.tr4 (castP rI) (castP∘cI) (castP∘bI) (castP∘aI)) n
theorem pairP_f (n:Nat):AtlasPolynomialLift.pair f (pairP n)=
 AtlasSpectral.newton (algebraMap R K rI)
 (AtlasSpectral.tr4 (algebraMap R K rI) (algebraMap R K∘cI) (algebraMap R K∘bI) (algebraMap R K∘aI)) n:=by
 unfold pairP
 rw [AtlasPolynomialLift.physical_pair_map _ _ (fun n=>by simp [f]),f_cast]
 simp only [Function.comp_def,f_cast]
theorem pairP_ep_lift (n:Nat)(hn:2≤n):∃ b:R,castP b=(pairP n).2:=by
 obtain ⟨p,hp⟩:=AtlasSpectral.actualE_integral (K:=K) (AlgebraicClosure K) rI cI bI aI n
 have hpair:=pairP_f n
 have h2:=congrArg Prod.snd hpair
 simp only [AtlasPolynomialLift.pair] at h2
 have hpm:castP p=X (0:Fin 13)*(pairP n).2:=by
   apply f_inj
   have hX: f (X (0:Fin 13))=algebraMap R K rI:=by simp [f,rI]
   rw [f_cast,map_mul,hX,h2,hp,AtlasSpectral.split_high _ _ _ _ _ hn]
   rfl
 exact ep_from_X_mul hpm
theorem pairP_ep_lift_all (n:Nat):∃ b:R,castP b=(pairP n).2:=by
 by_cases hn:2≤n
 · exact pairP_ep_lift n hn
 · have h:n=0∨n=1:=by omega
   rcases h with rfl|rfl
   · refine ⟨0,?_⟩
     apply f_inj
     rw [map_zero,map_zero]
     have h:=congrArg Prod.snd (pairP_f 0)
     simp only [AtlasPolynomialLift.pair] at h
     rw [h]
     exact (AtlasSpectral.ep0 _ _ _ _).symm
   · refine ⟨0,?_⟩
     apply f_inj
     rw [map_zero,map_zero]
     have h:=congrArg Prod.snd (pairP_f 1)
     simp only [AtlasPolynomialLift.pair] at h
     rw [h]
     exact (AtlasSpectral.ep1 _ _ _ _).symm
theorem pairP_e_lift_all (n:Nat):∃ b:R,castP b=(pairP n).1+castP rI*(pairP n).2:=by
 obtain ⟨p,hp⟩:=AtlasSpectral.actualE_integral (K:=K) (AlgebraicClosure K) rI cI bI aI n
 refine ⟨p,?_⟩
 apply f_inj
 rw [f_cast,map_add,map_mul,f_cast,hp]
 have h1:=congrArg Prod.fst (pairP_f n)
 have h2:=congrArg Prod.snd (pairP_f n)
 simp only [AtlasPolynomialLift.pair] at h1 h2
 rw [h1,h2]
 rfl
#print axioms pairP_ep_lift_all
#print axioms pairP_e_lift_all
end
end AtlasD6CoefficientSpectrum

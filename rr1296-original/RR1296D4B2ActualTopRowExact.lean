import RR1296D4B2ActualIntegerTopUnit
import RR1296D4B2ActualRowRecovery
namespace RR1296D4B2ActualTopRowExact
open Module Polynomial Matrix RR1296D4B2ActualIntegerTopUnit RR1296D4B2ActualMatrixReduction RR1296D4B2ActualIdealIndex RR1296D4B2ActualRowRecovery
noncomputable def actualThetaInt (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f) : AdjoinRoot f→+ℤ where
  toFun x := ((actualMulMatrix33 f hf hd a).adjugate*ᵥ(basis33 f hf hd).equivFun x) 32
  map_zero' := by simp
  map_add' x y := by rw [map_add,Matrix.mulVec_add]; rfl
noncomputable def actualThetaMod (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f) (n : ℕ) : AdjoinRoot f→+ZMod n :=
  (Int.castRingHom (ZMod n)).toAddMonoidHom.comp (actualThetaInt f hf hd a)
@[simp] theorem actualThetaInt_one (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f) :
    actualThetaInt f hf hd a 1=actualTopH f hf hd a := rfl
theorem actualThetaInt_mul_a (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (a x : AdjoinRoot f) :
    actualThetaInt f hf hd a (a*x)=(Algebra.norm ℤ a)*((basis33 f hf hd).equivFun x) 32 := by
  let M := actualMulMatrix33 f hf hd a
  let b := basis33 f hf hd
  letI := hf.free_adjoinRoot
  letI := hf.finite_adjoinRoot
  have H : M*ᵥb.equivFun x=b.equivFun (a*x) := by
    have E := LinearMap.toMatrix_mulVec_repr b b (Algebra.lmul ℤ (AdjoinRoot f) a) x
    rw [←Basis.equivFun_apply,←Basis.equivFun_apply] at E
    exact E
  have Hd : M.det=Algebra.norm ℤ a := by rw [Algebra.norm_apply,←LinearMap.det_toMatrix b]; rfl
  change (M.adjugate*ᵥb.equivFun (a*x)) 32=(Algebra.norm ℤ a)*(b.equivFun x) 32
  rw [←H,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,Hd]
theorem actualThetaMod_kills_alpha (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f) (n : ℕ)
    (hnorm : (n:ℤ)∣Algebra.norm ℤ a) (x : AdjoinRoot f) : actualThetaMod f hf hd a n (a*x)=0 := by
  change ((actualThetaInt f hf hd a (a*x):ℤ):ZMod n)=0
  rw [actualThetaInt_mul_a,Int.cast_mul,(CharP.intCast_eq_zero_iff (ZMod n) n (Algebra.norm ℤ a)).mpr hnorm,zero_mul]
theorem actual_top_row_original_HSZ_modn (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f)
    (n : ℕ) (hn : 0<n) (t y : ℤ) (hroot : (n:ℤ)∣f.eval t) (g : ℤ[X]) (hg : ((g.eval t:ℤ):ZMod n)=(y:ZMod n))
    (hnorm : (n:ℤ)∣Algebra.norm ℤ a)
    (hsum : Ideal.span ({a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t) :
    let H0 := actualTopH f hf hd a
    let S0 := actualThetaInt f hf hd a (1+18*AdjoinRoot.root f)
    let Z0 := 3*H0*actualThetaInt f hf hd a (AdjoinRoot.mk f g)
    IsCoprime (n:ℤ) H0 ∧ (S0:ZMod n)=(H0:ZMod n)*(1+18*(t:ZMod n)) ∧ (Z0:ZMod n)=3*(H0:ZMod n)^2*(y:ZMod n) := by
  let θ := actualThetaMod f hf hd a n
  have hkill (x : AdjoinRoot f) (hx : x∈sourceIdeal f n t) : θ x=0 := by
    rw [←hsum] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [map_add,actualThetaMod_kills_alpha f hf hd a n hnorm,zero_add]
    have E : AdjoinRoot.of f (n:ℤ)*d=n • d := by simp [nsmul_eq_mul]
    rw [E,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have H := exact_source_projective_row_recovery f n hn t y hroot g hg θ hkill
  refine ⟨actual_integer_topH_coprime f hf hd n t hroot a hsum,?_ ,?_⟩
  · exact H.1
  · push_cast
    exact H.2
#print axioms actualThetaInt_mul_a
#print axioms actual_top_row_original_HSZ_modn
end RR1296D4B2ActualTopRowExact


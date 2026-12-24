
import D6ActualJbaseTower
set_option linter.all false
namespace D6ActualJbase
open Polynomial AdjoinRoot
variable {K : Type*} [CommRing K] [Nontrivial K]
noncomputable def cubicMod : K[X] := X^3-C 2
theorem cubicMod_monic : (cubicMod : K[X]).Monic := by
  unfold cubicMod
  rw [sub_eq_add_neg]
  apply monic_X_pow_add
  rw [degree_neg]
  exact (degree_C_le : (C (2:K)).degree ≤ 0).trans_lt (by decide)
theorem cubicMod_degree : (cubicMod : K[X]).degree=3 := by
  have h0 : ((X:K[X])^3).degree=3 := degree_X_pow 3
  unfold cubicMod
  rw [sub_eq_add_neg,degree_add_eq_left_of_degree_lt]
  · exact h0
  · rw [degree_neg,h0]
    exact lt_of_le_of_lt degree_C_le (by decide)
noncomputable def cubPoly (x : Cub K) : K[X] := C x.c0+C x.c1*X+C x.c2*X^2
noncomputable def cubEncode (x : Cub K) : AdjoinRoot (cubicMod (K:=K)) := mk _ (cubPoly x)
noncomputable def cubDecode (x : AdjoinRoot (cubicMod (K:=K))) : Cub K :=
  let p := modByMonicHom cubicMod_monic x
  ⟨p.coeff 0,p.coeff 1,p.coeff 2⟩
theorem cubPoly_degree (x : Cub K) : (cubPoly x).degree < (3:Nat) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  unfold cubPoly
  rw [coeff_add,coeff_add,coeff_C,coeff_C_mul,coeff_C_mul,coeff_X,coeff_X_pow]
  have h0:k≠0:=by omega
  have h1:k≠1:=by omega
  have h2:k≠2:=by omega
  simp [h0,h1,h2,Ne.symm h1,Ne.symm h2]
theorem cubDecode_encode (x : Cub K) : cubDecode (cubEncode x)=x := by
  have h : (cubPoly x)%ₘ(cubicMod (K:=K))=cubPoly x := (modByMonic_eq_self_iff cubicMod_monic).2
    (by rw [cubicMod_degree]; exact cubPoly_degree x)
  unfold cubDecode cubEncode
  rw [modByMonicHom_mk,h]
  cases x
  simp [cubPoly,coeff_add,coeff_C_mul,coeff_X_pow]
theorem cubEncode_decode (x : AdjoinRoot (cubicMod (K:=K))) : cubEncode (cubDecode x)=x := by
  obtain ⟨p,hp⟩ := mk_surjective x
  rw [←hp]
  let Z : K[X] := p%ₘ cubicMod
  have hZ : Z.degree < (3:Nat) := by
    have h := degree_modByMonic_lt p (cubicMod_monic (K:=K))
    rw [cubicMod_degree] at h
    exact h
  have h : cubPoly (⟨Z.coeff 0,Z.coeff 1,Z.coeff 2⟩ : Cub K)=Z := by
    ext k
    rcases lt_or_ge k 3 with hk|hk
    · interval_cases k <;> simp [cubPoly,coeff_add,coeff_C_mul,coeff_X_pow]
    · have h0:k≠0:=by omega
      have h1:k≠1:=by omega
      have h2:k≠2:=by omega
      have hz : Z.coeff k=0 := coeff_eq_zero_of_degree_lt (hZ.trans_le (by exact_mod_cast hk))
      simp [cubPoly,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X,h0,h1,h2,Ne.symm h1,Ne.symm h2,hz]
  simp only [cubEncode,cubDecode,modByMonicHom_mk]
  rw [h,GammaActualActiveFloor.remMk _ _ cubicMod_monic]
theorem cubEncode_mul (x y : Cub K) : cubEncode (cmul x y)=cubEncode x*cubEncode y := by
  let r := root (cubicMod (K:=K))
  have h3 : r^3=2 := by
    have H := mk_self (f:=cubicMod (K:=K))
    change mk (cubicMod (K:=K)) (X^3-C 2)=0 at H
    simp only [map_sub,map_pow,mk_X,AdjoinRoot.mk_C,map_ofNat] at H
    exact sub_eq_zero.mp H
  have h4 : r^4=2*r := by rw [show (4:Nat)=3+1 by decide,pow_add,h3,pow_one]
  simp only [cubEncode,cubPoly,cmul,map_add,map_mul,map_pow,AdjoinRoot.mk_C,mk_X,map_ofNat]
  dsimp only [r] at h3 h4
  linear_combination -(of (cubicMod (K:=K)) x.c1 * of _ y.c2+
      of _ x.c2 * of _ y.c1)*h3 - (of _ x.c2 * of _ y.c2)*h4
#print axioms cubEncode_decode
#print axioms cubEncode_mul
end D6ActualJbase


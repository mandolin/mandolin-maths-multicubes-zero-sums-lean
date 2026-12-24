import D5LocalPhaseFamily
namespace D5OuterPrecisionRecover
open D5ActualCommonScale D5LocalPhaseFamily D5PhaseVectorReplay

theorem pow_bound_pos (p:PrimePlace)(n:ℕ):0<(p.val:ℝ)^(-(n:ℤ)):=by
  apply zpow_pos
  exact_mod_cast p.property.pos

theorem pow_bound_le_one (p:PrimePlace)(n:ℕ):(p.val:ℝ)^(-(n:ℤ))≤1:=by
  apply zpow_le_one_of_nonpos₀
  · exact_mod_cast p.property.one_lt.le
  · omega

/-- A true p-adic field point close to an integral point at precision
    p^-n is itself integral and has exactly that residue. -/
theorem close_integral (p:PrimePlace)(n:ℕ)(z:LF p)(x:ℤ_[p.val])
    (h:‖z-(x:LF p)‖≤(p.val:ℝ)^(-(n:ℤ))):
    ∃ y:ℤ_[p.val],(y:LF p)=z ∧ PadicInt.toZModPow n y=PadicInt.toZModPow n x:=by
  have hz:‖z‖≤1:=by
    calc
      _=‖z-(x:LF p)+(x:LF p)‖:=by rw [sub_add_cancel]
      _≤max ‖z-(x:LF p)‖ ‖(x:LF p)‖:=Padic.nonarchimedean _ _
      _≤1:=max_le (h.trans (pow_bound_le_one p n)) x.property
  let y:ℤ_[p.val]:=⟨z,hz⟩
  refine ⟨y,rfl,?_⟩
  have h':‖y-x‖≤(p.val:ℝ)^(-(n:ℤ)):=h
  have H: y-x∈(Ideal.span {((p.val:ℤ_[p.val])^n)}:Ideal ℤ_[p.val]):=
    (PadicInt.norm_le_pow_iff_mem_span_pow (y-x) n).mp h'
  rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at H
  exact H

noncomputable def precision (p:PrimePlace)(V:ℚ)(n:ℕ):ℝ:=
  min ‖(V:LF p)‖ 1 * (p.val:ℝ)^(-(n:ℤ))

theorem precision_pos (p:PrimePlace)(V:ℚ)(hV:V≠0)(n:ℕ):0<precision p V n:=by
  have hv:(V:LF p)≠0:=by exact_mod_cast hV
  exact mul_pos (lt_min (norm_pos_iff.mpr hv) zero_lt_one) (pow_bound_pos p n)

noncomputable def encode (p:PrimePlace)(V:ℚ)(x:Fin 8→ℤ_[p.val]):Fin 8→LF p:=
  fun i=>if i.val<3 then (V:LF p)*(x i:LF p) else (x i:LF p)

noncomputable def decode (p:PrimePlace)(V:ℚ)(x:Fin 8→LF p):Fin 8→LF p:=
  fun i=>if i.val<3 then x i/(V:LF p) else x i

theorem encoded_target (p:PrimePlace)(U V:ℚ)(x:Fin 8→ℤ_[p.val]):
    targetVec ((U*V:ℚ):LF p) (vAt p U V x) (lAt p U V x)=encode p V x:=by
  funext i
  fin_cases i <;> rfl

/-- Recover actual original f coefficients after dividing real w by V.
    Loss of precision at p|V is fully covered by norm(V) in epsilon,
    not overlooked. The common local scale u still multiplies all 8. -/
theorem decode_precision (p:PrimePlace)(V:ℚ)(hV:V≠0)(n:ℕ)
    (x:Fin 8→ℤ_[p.val])(u:ℤ_[p.val]ˣ)(g:Fin 8→LF p)
    (h:dist g (fun i=>((u:ℤ_[p.val]):LF p)*encode p V x i)<precision p V n):
    ∃ y:Fin 8→ℤ_[p.val],∀ i,(y i:LF p)=decode p V g i ∧
      PadicInt.toZModPow n (y i)=PadicInt.toZModPow n ((u:ℤ_[p.val])*x i):=by
  have hv:(V:LF p)≠0:=by exact_mod_cast hV
  let t:Fin 8→LF p:=fun i=>((u:ℤ_[p.val]):LF p)*encode p V x i
  have ht:∀ i,dist (g i) (t i)≤dist g t:=
    (dist_pi_le_iff dist_nonneg).mp le_rfl
  have hB:∀ i,‖decode p V g i-(((u:ℤ_[p.val])*x i:ℤ_[p.val]):LF p)‖≤(p.val:ℝ)^(-(n:ℤ)):=by
    intro i
    have hi:=lt_of_le_of_lt (ht i) h
    rw [dist_eq_norm] at hi
    by_cases H:i.val<3
    · have HE:decode p V g i-(((u:ℤ_[p.val])*x i:ℤ_[p.val]):LF p)=(g i-t i)/(V:LF p):=by
        unfold decode t encode
        rw [if_pos H,if_pos H]
        change g i/(V:LF p)-((u:ℤ_[p.val]):LF p)*(x i:LF p)=
          (g i-((u:ℤ_[p.val]):LF p)*((V:LF p)*(x i:LF p)))/(V:LF p)
        field_simp <;> ring
      rw [HE,norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr hv)).2
      calc
        _≤precision p V n:=hi.le
        _≤_:=by
          unfold precision
          rw [mul_comm ((p.val:ℝ)^(-(n:ℤ)))]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_bound_pos p n).le
    · have HE:decode p V g i-(((u:ℤ_[p.val])*x i:ℤ_[p.val]):LF p)=g i-t i:=by
        unfold decode t encode
        rw [if_neg H,if_neg H]
        rfl
      rw [HE]
      calc
        _≤precision p V n:=hi.le
        _≤_:=by
          unfold precision
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right ‖(V:LF p)‖ 1) (pow_bound_pos p n).le
  have H:∀ i,∃ y:ℤ_[p.val],(y:LF p)=decode p V g i ∧
     PadicInt.toZModPow n y=PadicInt.toZModPow n ((u:ℤ_[p.val])*x i):=
    fun i=>close_integral p n _ _ (hB i)
  choose y hy using H
  exact ⟨y,hy⟩

def decodeQ (V:ℚ)(g:Fin 8→ℚ):Fin 8→ℚ:=fun i=>if i.val<3 then g i/V else g i

theorem decode_base_change (p:PrimePlace)(V:ℚ)(g:Fin 8→ℚ):
    decode p V (fun i=>(g i:LF p))=fun i=>((decodeQ V g i:ℚ):LF p):=by
  funext i
  unfold decode decodeQ
  split <;> simp only [Rat.cast_div]

#print axioms close_integral
#print axioms decode_precision
#print axioms decode_base_change
end D5OuterPrecisionRecover

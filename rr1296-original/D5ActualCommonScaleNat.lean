import D5ActualCommonScale
namespace D5ActualCommonScaleNat
open D5ActualCommonScale D5CommonScale

noncomputable def Rnat (ps:List PrimePlace)(e:PrimePlace→ℕ):ℕ:=
  (ps.map (fun p=>p.val^e p)).prod

theorem Rnat_pos (ps:List PrimePlace)(e:PrimePlace→ℕ):0<Rnat ps e:=by
  induction ps with
  | nil=>simp [Rnat]
  | cons q ps ih=>
    simp only [Rnat,List.map_cons,List.prod_cons]
    exact Nat.mul_pos (Nat.pow_pos q.property.pos) ih

theorem commonScale_coe (ps:List PrimePlace)(e:PrimePlace→ℕ):
    ((commonScale primeScalar e ps:ℚˣ):ℚ)=(Rnat ps e:ℚ):=by
  classical
  induction ps with
  | nil=>simp [commonScale,Rnat]
  | cons q ps ih=>
    simp only [commonScale,Units.val_mul,Units.val_pow_eq_pow_val,ih,Rnat,List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_pow]
    rfl

/-- The global scale in §40 is a positive ordinary integer prime
    power product, not merely an arbitrary rational unit. -/
theorem actual_common_scale_integer (ps:List PrimePlace)(hn:ps.Nodup)(s:∀ p:PrimePlace,LU p)
    (hs:∀ p,p∈ps→0≤v p (s p)):
    ∃ R:ℕ,0<R ∧
      (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,((u:ℤ_[p.val]):LF p)=((s p:LU p):LF p)/(R:LF p)) ∧
      (∀ p,p∉ps→Padic.valuation (R:LF p)=0):=by
  classical
  let e:PrimePlace→ℕ:=fun p=>Int.toNat (v p (s p))
  let r:=commonScale primeScalar e ps
  let R:=Rnat ps e
  have hr:(r:ℚ)=(R:ℚ):=commonScale_coe ps e
  have he:∀ p,p∈ps→v p (s p)=(e p:ℤ):=by
    intro p hp
    exact (Int.toNat_of_nonneg (hs p hp)).symm
  let V:PrimePlace→ℚˣ→ℤ:=fun p z=>v p (emb p z)
  have H1:∀ p,V p 1=0:=by intro p;simp [V,v_one]
  have Hm:∀ p a b,V p (a*b)=V p a+V p b:=by intro p a b;simp [V,map_mul,v_mul]
  have Hv (p:PrimePlace):v p (emb p r)=if p∈ps then (e p:ℤ) else 0:=
    by
      have H:=commonScale_valuation V primeScalar e ps H1 Hm vprime hn p
      by_cases hp:p∈ps
      · rw [if_pos hp]; simpa [V,r,hp] using H
      · rw [if_neg hp]; simpa [V,r,hp] using H
  have HR(p:PrimePlace):((emb p r:LU p):LF p)=(R:LF p):=by
    change ((r:ℚ):LF p)=(R:LF p)
    rw [hr,Rat.cast_natCast]
  refine ⟨R,Rnat_pos ps e,?_,?_⟩
  · intro p hp
    let x:LF p:=((s p/emb p r:LU p):LF p)
    have hv:x.valuation=0:=by
      change v p (s p/emb p r)=0
      rw [valuation_div (v p) (v_mul p),Hv,if_pos hp,he p hp,Int.sub_self]
    have hnorm:‖x‖=1:=by rw [Padic.norm_eq_zpow_neg_valuation (Units.ne_zero _),hv,neg_zero,zpow_zero]
    refine ⟨PadicInt.mkUnits hnorm,?_⟩
    rw [PadicInt.mkUnits_eq hnorm]
    dsimp only [x]
    rw [Units.val_div_eq_div_val,HR]
  · intro p hp
    rw [←HR p]
    exact (Hv p).trans (if_neg hp)

#print axioms commonScale_coe
#print axioms actual_common_scale_integer
end D5ActualCommonScaleNat

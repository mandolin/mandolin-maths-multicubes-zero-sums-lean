import D5ActualPadicAvoid
namespace D5AtlasRawArbitraryCRT
open D5ActualCommonScale D5ActualPadicCRT D5ActualPadicAvoid MvPolynomial
/-- The n actual p-adic integer coordinates arise simultaneously from
    one ordinary integer vector. Every translate by the same product
    of prime powers retains ALL prescribed residues. -/
theorem actual_n_ET_CRT (n:ℕ)(ps:List PrimePlace)(hn:ps.Nodup)(e:PrimePlace→ℕ)
    (d:∀ p,Fin n→ℤ_[p.val]):
    ∃ x:Fin n→ℤ,∀ y:Fin n→ℤ,∀ p,p∈ps→∀ i:Fin n,
      PadicInt.toZModPow (e p)
        ((x i + ((ps.map (fun q=>q.val^e q)).prod:ℤ) * y i :ℤ):ℤ_[p.val]) =
      PadicInt.toZModPow (e p) (d p i):=by
  classical
  have h:∀ i:Fin n,∃ z:ℕ,∀ p,p∈ps→z ≡ (PadicInt.toZModPow (e p) (d p i)).val [MOD p.val^e p]:=
    fun i=>crt_places ps hn e (fun p=>(PadicInt.toZModPow (e p) (d p i)).val)
  choose x hx using h
  refine ⟨fun i=>(x i:ℤ),?_⟩
  intro y p hp i
  haveI : NeZero (p.val^e p) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  have hz:((x i:ℕ):ZMod (p.val^e p))=PadicInt.toZModPow (e p) (d p i):=by
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (e p) (d p i))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx i p hp)
  have hm:(((ps.map (fun q=>q.val^e q)).prod:ℕ):ZMod (p.val^e p))=0:=
    (ZMod.natCast_eq_zero_iff _ _).mpr (selected_modulus_dvd ps e p hp)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,map_add,map_mul,map_natCast,hm,zero_mul,add_zero,hz]

/-- One point in the original same-target CRT lattice can avoid any
    prescribed nonzero rational polynomial. Its factors may represent
    actual norm and denominator guards; only their proven nonzeroness
    is needed here. -/
theorem actual_n_CRT_avoid (n:ℕ)(ps:List PrimePlace)(hn:ps.Nodup)(e:PrimePlace→ℕ)
    (d:∀ p,Fin n→ℤ_[p.val])(P:MvPolynomial (Fin n) ℚ)(hP:P≠0):
    ∃ x:Fin n→ℤ,
      MvPolynomial.eval (fun i=>(x i:ℚ)) P≠0 ∧
      ∀ p,p∈ps→∀ i:Fin n,
        PadicInt.toZModPow (e p) ((x i:ℤ):ℤ_[p.val]) =
        PadicInt.toZModPow (e p) (d p i):=by
  obtain ⟨a,ha⟩:=actual_n_ET_CRT n ps hn e d
  let M:ℕ:=(ps.map (fun q=>q.val^e q)).prod
  have hm:∀ l:List PrimePlace,(l.map (fun q=>q.val^e q)).prod≠0:=by
    intro l
    induction l with
    | nil=>simp
    | cons q l ih=>
      simp only [List.map_cons,List.prod_cons]
      exact mul_ne_zero (pow_ne_zero _ q.property.ne_zero) ih
  have hM:M≠0:=hm ps
  let f:Fin n→ℤ→ℚ:=fun i z=>(a i:ℚ)+(M:ℚ)*(z:ℚ)
  have hf:∀ i,Function.Injective (f i):=by
    intro i x y h
    have hM':(M:ℚ)≠0:=by exact_mod_cast hM
    have H:(M:ℚ)*(x:ℚ)=(M:ℚ)*(y:ℚ):=add_left_cancel h
    exact_mod_cast mul_left_cancel₀ hM' H
  obtain ⟨y,hy⟩:=integer_grid_nonzero n P hP f hf
  refine ⟨fun i=>a i+(M:ℤ)*y i,?_,?_⟩
  · simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using hy
  · exact ha y

#print axioms actual_n_ET_CRT
#print axioms actual_n_CRT_avoid
end D5AtlasRawArbitraryCRT


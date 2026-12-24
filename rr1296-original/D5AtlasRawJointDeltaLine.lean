import D5AtlasRawEndpointCRT
import D5AtlasRawLineGroups
namespace D5AtlasRawJointDeltaLine
open Polynomial D5AtlasRawEndpointCRT D5AtlasRawLineGroups
variable {n j k:ℕ}
noncomputable def restrict (a h:Fin n→ℤ)(f:MvPolynomial (Fin n) ℤ):ℤ[X]:=
  MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (a i)+Polynomial.X*Polynomial.C (h i)) f
theorem restrict_eval {K:Type}[Field K](a h:Fin n→ℤ)(f:MvPolynomial (Fin n) ℤ)(t:K):
    Polynomial.eval₂ (Int.castRingHom K) t (restrict a h f)=
      MvPolynomial.eval₂ (Int.castRingHom K) (fun i=>(a i:K)+t*(h i:K)) f:=by
  change Polynomial.eval₂RingHom (Int.castRingHom K) t (MvPolynomial.eval₂ Polynomial.C _ f)=_
  rw [MvPolynomial.eval₂_comp_left]
  have H:(Polynomial.eval₂RingHom (Int.castRingHom K) t).comp Polynomial.C=Int.castRingHom K:=by ext; simp
  rw [H]
  congr 1
  funext i
  change Polynomial.eval₂ (Int.castRingHom K) t (Polynomial.C (a i)+Polynomial.X*Polynomial.C (h i))=_
  rw [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_C,Polynomial.eval₂_X]
  rfl
/-- All guard lists share one genuine integer vector. The nonzero
    direction polynomial is an explicit geometric input: its
    nonvanishing implies *each* restricted list has no common
    geometric root. The original base vector stays fixed. -/
theorem joint_delta (S:Finset ℕ)(hS:∀ p∈S,p.Prime)(e0:ℕ→ℕ)
    (he0:∀ p∈S,1≤e0 p)
    (a:Fin n→ℤ)(f:Fin j→Fin k→MvPolynomial (Fin n) ℤ)
    (hA:∀ l,∃ i,MvPolynomial.eval a (f l i)≠0)
    (hGood:∀ p:ℕ,p.Prime→p∉S→∃ z:Fin n→ZMod p,good p f z)
    (D:MvPolynomial (Fin n) ℚ)(hD:D≠0)
    (hgeom:∀ h:Fin n→ℤ,MvPolynomial.eval (fun i=>(h i:ℚ)) D≠0→
      ∀ t:AlgebraicClosure ℚ,∀ l,∃ i,
        MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ))
          (fun z=>(a z:AlgebraicClosure ℚ)+t*(h z:AlgebraicClosure ℚ)) (f l i)≠0)
    (G:(Fin n→ℤ)→ℤ[X])(hG:∀ h,G h≠0):
    ∃ x:Fin n→ℤ,∃ h:Fin n→ℤ,∃ t:ℕ,
      x=(fun i=>a i+(t:ℤ)*h i)∧(G h).eval (t:ℤ)≠0∧
      (∀ p∈S,∀ i,(x i:ZMod (p^e0 p))=(a i:ZMod (p^e0 p)))∧
      ∀ p:ℕ,p.Prime→p∉S→good p f (fun i=>(x i:ZMod p)):=by
  obtain ⟨h,hD0,hCRT,hEndpoints⟩:=endpoints S hS e0 a f hA hGood D hD
  let g:Fin j→Fin k→ℤ[X]:=fun l i=>restrict a h (f l i)
  have Hg(t:AlgebraicClosure ℚ)(l:Fin j):∃ i,
      Polynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) t (g l i)≠0:=by
    obtain ⟨i,hi⟩:=hgeom h hD0 t l
    exact ⟨i,by simp only [g,restrict_eval];exact hi⟩
  have hend(p:ℕ)(hp:p.Prime)(hs:p∉S):
      letI:Fact p.Prime:=⟨hp⟩
      (∀ l,∃ i,Polynomial.eval₂ (Int.castRingHom (ZMod p)) 0 (g l i)≠0)∨
      (∀ l,∃ i,Polynomial.eval₂ (Int.castRingHom (ZMod p)) 1 (g l i)≠0):=by
    letI:Fact p.Prime:=⟨hp⟩
    rcases hEndpoints p hp hs with H|H
    · left
      intro l
      obtain ⟨i,hi⟩:=H l
      exact ⟨i,by simp only [g,restrict_eval]; simpa using hi⟩
    · right
      intro l
      obtain ⟨i,hi⟩:=H l
      exact ⟨i,by simp only [g,restrict_eval]; simpa [Int.cast_add] using hi⟩
  obtain ⟨t,ht,hGt,hAll⟩:=line_groups S hS e0 he0 g (G h) (hG h) Hg hend
  refine ⟨fun i=>a i+(t:ℤ)*h i,h,t,rfl,hGt,?_,?_⟩
  · intro p hp i
    rw [Int.cast_add,Int.cast_mul,hCRT p hp i,mul_zero,add_zero]
  · intro p hp hs l
    letI:Fact p.Prime:=⟨hp⟩
    obtain ⟨i,hi⟩:=hAll p hp hs l
    refine ⟨i,?_⟩
    simp only [g,restrict_eval] at hi
    simpa [Int.cast_add,Int.cast_mul,Int.cast_natCast] using hi
/-- Actual nonzero scalar guard at the selected basepoint remains
    nonzero at the common final line point. -/
theorem joint_delta_actual_guard (S:Finset ℕ)(hS:∀ p∈S,p.Prime)(e0:ℕ→ℕ)
    (he0:∀ p∈S,1≤e0 p)
    (a:Fin n→ℤ)(f:Fin j→Fin k→MvPolynomial (Fin n) ℤ)
    (hA:∀ l,∃ i,MvPolynomial.eval a (f l i)≠0)
    (hGood:∀ p:ℕ,p.Prime→p∉S→∃ z:Fin n→ZMod p,good p f z)
    (D:MvPolynomial (Fin n) ℚ)(hD:D≠0)
    (hgeom:∀ h:Fin n→ℤ,MvPolynomial.eval (fun i=>(h i:ℚ)) D≠0→
      ∀ t:AlgebraicClosure ℚ,∀ l,∃ i,
        MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ))
          (fun z=>(a z:AlgebraicClosure ℚ)+t*(h z:AlgebraicClosure ℚ)) (f l i)≠0)
    (G:MvPolynomial (Fin n) ℤ)(hG:MvPolynomial.eval a G≠0):
    ∃ x:Fin n→ℤ,MvPolynomial.eval x G≠0∧
      (∀ p∈S,∀ i,(x i:ZMod (p^e0 p))=(a i:ZMod (p^e0 p)))∧
      ∀ p:ℕ,p.Prime→p∉S→good p f (fun i=>(x i:ZMod p)):=by
  have hd(h:Fin n→ℤ):restrict a h G≠0:=by
    intro E
    have H:=restrict_eval (K:=ℚ) a h G 0
    rw [E,eval₂_zero] at H
    have Hc:MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun i=>(a i:ℚ)) G=(MvPolynomial.eval a G:ℚ):=by
      exact (MvPolynomial.eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a G).symm
    simp only [zero_mul,add_zero,Hc,Int.cast_eq_zero] at H
    exact hG (by exact_mod_cast H.symm)
  obtain ⟨x,h,t,rfl,hGt,hCRT,hAll⟩:=joint_delta S hS e0 he0 a f hA hGood D hD hgeom (fun h=>restrict a h G) hd
  refine ⟨_,?_,hCRT,hAll⟩
  intro E
  apply hGt
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_zero]
  change (Int.castRingHom ℚ) ((restrict a h G).eval (t:ℤ))=0
  rw [←Polynomial.eval₂_at_apply]
  have H:=restrict_eval (K:=ℚ) a h G (t:ℚ)
  have Hc:=MvPolynomial.eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) (fun i=>a i+(t:ℤ)*h i) G
  rw [RingHom.comp_id] at Hc
  have Ef:(fun i=>(a i:ℚ)+(t:ℚ)*(h i:ℚ))=(Int.castRingHom ℚ) ∘ (fun i=>a i+(t:ℤ)*h i):=by
    funext i
    simp [Function.comp_def,Int.cast_add,Int.cast_mul]
  change Polynomial.eval₂ (Int.castRingHom ℚ) (t:ℚ) (restrict a h G)=0
  rw [H,Ef,←Hc]
  change (Int.castRingHom ℚ) (MvPolynomial.eval (fun i=>a i+(t:ℤ)*h i) G)=0
  rw [E,map_zero]
#print axioms joint_delta_actual_guard
#print axioms restrict_eval
#print axioms joint_delta
end D5AtlasRawJointDeltaLine









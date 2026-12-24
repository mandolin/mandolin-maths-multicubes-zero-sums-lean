import D6AtlasIntegralBasis
open Matrix
namespace AtlasJacobiTransport
variable {R : Type*} [CommRing R]
def J (A : Matrix (Fin 6) (Fin 6) R) (phi z : Fin 6→R) : Fin 6→R :=
   fun j=>AtlasJacobi.productionJ A j phi z
def e0 : Fin 6→R := AtlasJacobi.unitCol 0
def pair (phi z : Fin 6→R) : R:=∑ i,phi i*z i
lemma contract (A : Matrix (Fin 6) (Fin 6) R) (phi z : Fin 6→R) :
    A *ᵥ J A phi z =
      pair phi (A.adjugate *ᵥ e0) • z - pair phi (A.adjugate *ᵥ z) • e0 := by
  exact AtlasJacobi.global_adjugate A phi z
lemma adj_sim_reg (A B C : Matrix (Fin 6) (Fin 6) R) (h : A*C=C*B)
    (hr : IsLeftRegular C.det) : A.adjugate*C=C*B.adjugate := by
  have h' := congrArg Matrix.adjugate h
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib] at h'
  have H : C.det • (A.adjugate*C)=C.det • (C*B.adjugate) := by
    calc
      _ = (C*C.adjugate)*(A.adjugate*C) := by
        rw [Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
      _ = C*(C.adjugate*A.adjugate)*C := by simp only [Matrix.mul_assoc]
      _ = C*(B.adjugate*C.adjugate)*C := by rw [h']
      _ = (C*B.adjugate)*(C.adjugate*C) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  ext i j
  exact hr (congrArg (fun M:Matrix (Fin 6) (Fin 6) R=>M i j) H)
lemma covariance_regular (A B C : Matrix (Fin 6) (Fin 6) R)
    (phi psi z : Fin 6→R) (hAB : A*C=C*B) (hC : IsLeftRegular C.det)
    (hA : IsLeftRegular A.det) (h0 : C *ᵥ e0=e0)
    (hp : ∀ y, pair phi (C *ᵥ y)=pair psi y) :
    J A phi (C *ᵥ z)=C *ᵥ J B psi z := by
  have hAdj := adj_sim_reg A B C hAB hC
  have hvec (v : Fin 6→R) : A.adjugate *ᵥ (C *ᵥ v)=C *ᵥ (B.adjugate *ᵥ v) := by
    rw [Matrix.mulVec_mulVec,hAdj,←Matrix.mulVec_mulVec]
  have hg : pair phi (A.adjugate *ᵥ e0)=pair psi (B.adjugate *ᵥ e0) := by
    calc
      _ = pair phi (A.adjugate *ᵥ (C *ᵥ e0)) := by rw [h0]
      _ = _ := by rw [hvec,hp]
  have hz : pair phi (A.adjugate *ᵥ (C *ᵥ z))=pair psi (B.adjugate *ᵥ z) := by rw [hvec,hp]
  have he : A *ᵥ J A phi (C *ᵥ z)=A *ᵥ (C *ᵥ J B psi z) := by
    calc
      _ = pair psi (B.adjugate *ᵥ e0) • (C *ᵥ z)-pair psi (B.adjugate *ᵥ z) • e0 := by
        rw [contract,hg,hz]
      _ = C *ᵥ (pair psi (B.adjugate *ᵥ e0) • z-pair psi (B.adjugate *ᵥ z) • e0) := by
        rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,h0]
      _ = C *ᵥ (B *ᵥ J B psi z) := by rw [contract]
      _ = _ := by rw [Matrix.mulVec_mulVec,←hAB,←Matrix.mulVec_mulVec]
  have h := congrArg (fun v=>A.adjugate *ᵥ v) he
  simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  rw [←Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mulVec] at h
  funext i
  exact hA (congrFun h i)
lemma J_map {S : Type*} [CommRing S] (f : R→+*S) (A : Matrix (Fin 6) (Fin 6) R)
    (phi z : Fin 6→R) (j : Fin 6) :
    f (J A phi z j)=J (A.map f) (f ∘ phi) (f ∘ z) j := by
  unfold J AtlasJacobi.productionJ
  simp only [map_sum,map_mul,map_pow,map_neg,map_one,apply_ite,Function.comp_apply,RingHom.map_det]
  rfl
#print axioms adj_sim_reg
#print axioms covariance_regular
#print axioms J_map
end AtlasJacobiTransport
namespace AtlasJacobiTransport
open Polynomial Matrix
variable {R : Type*} [CommRing R]
lemma pair_mulVec (phi : Fin 6→R) (C : Matrix (Fin 6) (Fin 6) R) (y : Fin 6→R) :
    pair phi (C *ᵥ y) = ∑ j, pair phi (fun i=>C i j)*y j := by
  unfold pair Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma phi_row (C : Matrix (Fin 6) (Fin 6) R) (phi psi : Fin 6→R)
    (hp : ∀ y,pair phi (C *ᵥ y)=pair psi y) (j : Fin 6) :
    pair phi (fun i=>C i j)=psi j := by
  calc
    _ = pair phi (C *ᵥ Pi.single j 1) := by rw [Matrix.mulVec_single_one]; rfl
    _ = _ := by rw [hp]; simp [pair,Pi.single_apply]
lemma map_pair {S : Type*} [CommRing S] (f : R→+*S)
    (C : Matrix (Fin 6) (Fin 6) R) (phi psi : Fin 6→R)
    (hp : ∀ y,pair phi (C *ᵥ y)=pair psi y) (v : Fin 6→S) :
    pair (f ∘ phi) (C.map f *ᵥ v)=pair (f ∘ psi) v := by
  rw [pair_mulVec]
  unfold pair
  apply Finset.sum_congr rfl
  intro j hj
  have h := congrArg f (phi_row C phi psi hp j)
  simp only [pair,map_sum,map_mul] at h
  simp only [Function.comp_apply,Matrix.map_apply]
  rw [h]
lemma map_e0 {S : Type*} [CommRing S] (f : R→+*S) :
    (f ∘ (e0:Fin 6→R))=(e0:Fin 6→S) := by
  funext i
  by_cases h:i=0 <;> simp [e0,AtlasJacobi.unitCol,h]
lemma map_unit {S : Type*} [CommRing S] (f : R→+*S) (C : Matrix (Fin 6) (Fin 6) R)
    (h0 : C *ᵥ e0=e0) : C.map f *ᵥ e0=e0 := by
  have h := funext (RingHom.map_mulVec f C (e0:Fin 6→R))
  change f ∘ (C *ᵥ e0) = C.map f *ᵥ (f ∘ (e0:Fin 6→R)) at h
  rw [h0,map_e0] at h
  exact h.symm
lemma covariance (A B C : Matrix (Fin 6) (Fin 6) ℚ) (phi psi z : Fin 6→ℚ)
    (hAB : A*C=C*B) (hc : C.det≠0) (h0 : C *ᵥ e0=e0)
    (hp : ∀ y,pair phi (C *ᵥ y)=pair psi y) :
    J A phi (C *ᵥ z)=C *ᵥ J B psi z := by
  let f : ℚ→+*Polynomial ℚ := Polynomial.C
  let g : Polynomial ℚ→+*ℚ := Polynomial.evalRingHom 0
  let A' := A.map f+(Polynomial.X : Polynomial ℚ) • (1:Matrix (Fin 6) (Fin 6) (Polynomial ℚ))
  let B' := B.map f+(Polynomial.X : Polynomial ℚ) • (1:Matrix (Fin 6) (Fin 6) (Polynomial ℚ))
  let C' := C.map f
  have hAB' : A'*C'=C'*B' := by
    have h := congrArg f.mapMatrix hAB
    simp only [map_mul] at h
    change A.map f*C.map f=C.map f*B.map f at h
    simp only [A',B',C',add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,h]
  have hC' : IsLeftRegular C'.det := by
    have hn : C'.det≠0 := by
      change (f.mapMatrix C).det≠0
      rw [←RingHom.map_det]
      exact Polynomial.C_ne_zero.mpr hc
    intro a b h
    exact mul_left_cancel₀ hn h
  have hA' : IsRegular A'.det := by
    refine Polynomial.Monic.isRegular ?_
    simp only [A',f,Polynomial.Monic.def, ←Polynomial.leadingCoeff_det_X_one_add_C A,add_comm]
  have H := covariance_regular A' B' C' (f ∘ phi) (f ∘ psi) (f ∘ z)
    hAB' hC' hA'.left (map_unit f C h0) (map_pair f C phi psi hp)
  have eA : A'.map g=A := by ext i j; simp [A',f,g,Matrix.map_apply]
  have eB : B'.map g=B := by ext i j; simp [B',f,g,Matrix.map_apply]
  have eC : C'.map g=C := by ext i j; simp [C',f,g,Matrix.map_apply]
  have ef (v : Fin 6→ℚ) : g ∘ (f ∘ v)=v := by funext i; simp [f,g]
  have ez : g ∘ (C' *ᵥ (f ∘ z)) = C *ᵥ z := by
    have h := funext (RingHom.map_mulVec g C' (f ∘ z))
    change g ∘ (C' *ᵥ (f ∘ z)) = C'.map g *ᵥ (g ∘ (f ∘ z)) at h
    rw [eC,ef] at h
    exact h
  have ej : g ∘ J B' (f ∘ psi) (f ∘ z)=J B psi z := by
    funext j
    change g (J B' (f ∘ psi) (f ∘ z) j)=J B psi z j
    rw [J_map,eB,ef,ef]
  funext j
  have h := congrArg (fun v=>g (v j)) H
  change g (J A' (f ∘ phi) (C' *ᵥ (f ∘ z)) j)=g ((C' *ᵥ J B' (f ∘ psi) (f ∘ z)) j) at h
  rw [J_map,eA,ef,ez] at h
  rw [RingHom.map_mulVec] at h
  change J A phi (C *ᵥ z) j=(C'.map g *ᵥ (g ∘ J B' (f ∘ psi) (f ∘ z))) j at h
  rw [eC,ej] at h
  exact h
#print axioms covariance
end AtlasJacobiTransport
namespace AtlasIntegralBasis
open AtlasJacobiTransport
lemma jac_lattice_q (x phi z : Fin 6→ℚ) :
    AtlasSix.actualJ (old x) (phiOld phi) (old z)=old (J (newMat x) phi z) := by
  have he : (e0:Fin 6→ℚ)=AtlasSix.one6:=AtlasSix.one_unit
  have h0 : basisMat *ᵥ (e0:Fin 6→ℚ)=e0 := by rw [he,basis_one]
  have hp : ∀ y : Fin 6→ℚ, pair (phiOld phi) (basisMat *ᵥ y)=pair phi y := by
    intro y
    rw [basis_action]
    exact dual_dot phi y
  have h := covariance (AtlasSix.matOf (old x)) (newMat x) basisMat (phiOld phi) phi z
    (similarity x) basis_nonzero h0 hp
  rw [basis_action,basis_action] at h
  exact h
lemma jac_integral (x phi z : Fin 6→Int) :
    AtlasSix.actualJ (old (fun i=>(x i:ℚ))) (phiOld (fun i=>(phi i:ℚ))) (old (fun i=>(z i:ℚ))) =
      old (fun i=>(J (R:=Int) (newMat (R:=Int) x) phi z i:ℚ)) := by
  rw [jac_lattice_q,←newMat_cast]
  have h := funext (J_map (Int.castRingHom ℚ) (newMat x) phi z)
  change (fun i => (J (R:=Int) (newMat (R:=Int) x) phi z i:ℚ)) =
      J ((Int.castRingHom ℚ).mapMatrix (newMat x)) (fun i=>(phi i:ℚ)) (fun i=>(z i:ℚ)) at h
  rw [h]
#print axioms jac_lattice_q
#print axioms jac_integral
end AtlasIntegralBasis

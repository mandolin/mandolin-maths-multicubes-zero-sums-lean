import D6AtlasRawStartIntegrated
open Matrix
namespace AtlasIntegralBasis
variable {R : Type*} [CommRing R]
def k2 (x : Fin 6→R) : Fin 6→R :=
  ![2*(x 0-x 3),-2*x 5,x 1-2*x 4,2*x 3,2*(x 2-x 5),x 1]
def knew (x : Fin 6→R) : Fin 6→R :=
  ![x 0+x 3,2*x 5,x 4-x 1,x 3,x 5-x 2,-x 1]
def old (x : Fin 6→ℚ) : Fin 6→ℚ := fun i=>k2 x i/2
def newMul (x y : Fin 6→R) : Fin 6→R :=
 ![x 0*y 0-2*x 1*y 5-2*x 2*y 4-2*x 3*y 3-2*x 4*y 2+4*x 4*y 5-2*x 5*y 1+4*x 5*y 4,
   x 0*y 1+x 1*y 0-2*x 2*y 5-2*x 3*y 4-2*x 4*y 3-2*x 5*y 2+4*x 5*y 5,
   x 0*y 2+x 1*y 1+x 2*y 0-2*x 3*y 5-2*x 4*y 4-2*x 5*y 3,
   x 0*y 3+x 1*y 2-2*x 1*y 5+x 2*y 1-2*x 2*y 4+x 3*y 0-2*x 3*y 3-2*x 4*y 2+2*x 4*y 5-2*x 5*y 1+2*x 5*y 4,
   x 0*y 4+x 1*y 3+x 2*y 2-2*x 2*y 5+x 3*y 1-2*x 3*y 4+x 4*y 0-2*x 4*y 3-2*x 5*y 2+2*x 5*y 5,
   x 0*y 5+x 1*y 4+x 2*y 3+x 3*y 2-2*x 3*y 5+x 4*y 1-2*x 4*y 4+x 5*y 0-2*x 5*y 3]
lemma old_mul (x y : Fin 6→ℚ) : AtlasSix.mul (old x) (old y)=old (newMul x y) := by
  funext i
  fin_cases i <;> simp [AtlasSix.mul,old,k2,newMul] <;> ring
lemma old_inv (x : Fin 6→ℚ) : knew (old x)=x := by
  funext i
  fin_cases i <;> simp [knew,old,k2] <;> ring
lemma old_surj (x : Fin 6→ℚ) : old (knew x)=x := by
  funext i
  fin_cases i <;> simp [knew,old,k2] <;> ring
lemma newMul_cast (x y : Fin 6→Int) :
    (fun i => (newMul (R:=Int) x y i : ℚ))=newMul (fun i=>(x i:ℚ)) (fun i=>(y i:ℚ)) := by
  funext i
  fin_cases i <;> simp [newMul]
lemma lattice_closed (x y : Fin 6→Int) :
    AtlasSix.mul (old (fun i=>(x i:ℚ))) (old (fun i=>(y i:ℚ))) =
      old (fun i=>(newMul (R:=Int) x y i:ℚ)) := by rw [newMul_cast,old_mul]
def basisMat : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1,0,0,-1,0,0;0,0,0,0,0,-1;0,1/2,0,0,-1,0;
     0,0,0,1,0,0;0,0,1,0,0,-1;0,1/2,0,0,0,0]
def invBasis : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1,0,0,1,0,0;0,0,0,0,0,2;0,-1,0,0,1,0;
     0,0,0,1,0,0;0,0,-1,0,0,1;0,-1,0,0,0,0]
-- Actual knew row2 is x4 - x1, hence the -1 in column1.
lemma basis_action (x : Fin 6→ℚ) : basisMat *ᵥ x=old x := by
  funext i
  fin_cases i <;> simp [basisMat,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,old,k2] <;> ring
lemma inv_action (x : Fin 6→ℚ) : invBasis *ᵥ x=knew x := by
  funext i
  fin_cases i <;> simp [invBasis,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,knew] <;> ring
lemma basis_inverse : basisMat*invBasis=1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←Matrix.mulVec_mulVec,inv_action,basis_action,old_surj,Matrix.one_mulVec]
lemma basis_nonzero : basisMat.det≠0 := by
  intro h
  have e:=congrArg Matrix.det basis_inverse
  rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at e
  exact zero_ne_one e
def newMat (x : Fin 6→R) : Matrix (Fin 6) (Fin 6) R := fun i j=>newMul x (Pi.single j 1) i
lemma newMat_action (x y : Fin 6→R) : newMat x *ᵥ y=newMul x y := by
  funext i
  fin_cases i <;> simp [newMat,newMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.single_apply] <;> ring
lemma newMat_cast (x : Fin 6→Int) :
    (Int.castRingHom ℚ).mapMatrix (newMat x)=newMat (fun i=>(x i:ℚ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [newMat,newMul,Pi.single_apply,RingHom.mapMatrix_apply]
lemma similarity (x : Fin 6→ℚ) : AtlasSix.matOf (old x)*basisMat=basisMat*newMat x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  simp only [←Matrix.mulVec_mulVec,basis_action,AtlasSix.matrix_action,newMat_action,old_mul]
lemma norm_lattice (x : Fin 6→ℚ) : AtlasSix.rOf (old x)=(newMat x).det := by
  have h:=congrArg Matrix.det (similarity x)
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm basisMat.det _,mul_left_inj' basis_nonzero] at h
  rw [AtlasSix.matOf,AtlasSix.detNorm] at h
  exact h
lemma r_integral (x : Fin 6→Int) :
    AtlasSix.rOf (old (fun i=>(x i:ℚ)))=((newMat x).det:ℚ) := by
  rw [norm_lattice,←newMat_cast]
  exact (RingHom.map_det (Int.castRingHom ℚ) (newMat x)).symm
#print axioms old_mul
#print axioms lattice_closed
#print axioms r_integral
end AtlasIntegralBasis
namespace AtlasIntegralBasis
lemma adj_similarity (x : Fin 6→ℚ) :
    (AtlasSix.matOf (old x)).adjugate*basisMat=basisMat*(newMat x).adjugate := by
  let A:=AtlasSix.matOf (old x)
  let B:=newMat x
  have h : A*basisMat=basisMat*B := similarity x
  have h' := congrArg Matrix.adjugate h
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib] at h'
  have H : basisMat.det • (A.adjugate*basisMat)=basisMat.det • (basisMat*B.adjugate) := by
    calc
      _ = (basisMat*basisMat.adjugate)*(A.adjugate*basisMat) := by
        rw [Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
      _ = basisMat*(basisMat.adjugate*A.adjugate)*basisMat := by simp only [Matrix.mul_assoc]
      _ = basisMat*(B.adjugate*basisMat.adjugate)*basisMat := by rw [h']
      _ = (basisMat*B.adjugate)*(basisMat.adjugate*basisMat) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  ext i j
  exact mul_left_cancel₀ basis_nonzero (congrArg (fun M: Matrix (Fin 6) (Fin 6) ℚ=>M i j) H)
lemma basis_one : basisMat *ᵥ (AtlasSix.one6:Fin 6→ℚ) = AtlasSix.one6 := by
  rw [basis_action]
  funext i
  fin_cases i <;> simp [old,k2,AtlasSix.one6]
lemma bar_new (x : Fin 6→ℚ) :
  AtlasSix.barOf (old x)=old ((newMat x).adjugate *ᵥ AtlasSix.one6) := by
  let A:=AtlasSix.matOf (old x)
  have hb : A.adjugate *ᵥ (AtlasSix.one6:Fin 6→ℚ) = AtlasSix.barOf (old x) :=
    AtlasSix.barAdjVec _ _ _ _ _ _
  calc
    _ = A.adjugate *ᵥ (AtlasSix.one6:Fin 6→ℚ) := hb.symm
    _ = A.adjugate *ᵥ (basisMat *ᵥ (AtlasSix.one6:Fin 6→ℚ)) := by rw [basis_one]
    _ = (A.adjugate*basisMat) *ᵥ (AtlasSix.one6:Fin 6→ℚ) := by rw [Matrix.mulVec_mulVec]
    _ = (basisMat*(newMat x).adjugate) *ᵥ (AtlasSix.one6:Fin 6→ℚ) := by
      rw [show A.adjugate*basisMat=basisMat*(newMat x).adjugate from adj_similarity x]
    _ = basisMat *ᵥ ((newMat x).adjugate *ᵥ (AtlasSix.one6:Fin 6→ℚ)) := by rw [Matrix.mulVec_mulVec]
    _ = _ := basis_action _
lemma bar_integral (x : Fin 6→Int) :
  AtlasSix.barOf (old (fun i=>(x i:ℚ))) =
    old (fun i=>(((newMat x).adjugate *ᵥ (AtlasSix.one6:Fin 6→Int)) i:ℚ)) := by
  rw [bar_new,←newMat_cast,←RingHom.map_adjugate]
  have hm := funext (RingHom.map_mulVec (Int.castRingHom ℚ) (newMat x).adjugate (AtlasSix.one6:Fin 6→Int))
  change (fun i : Fin 6 => (((newMat x).adjugate *ᵥ (AtlasSix.one6:Fin 6→Int)) i:ℚ)) =
    (Int.castRingHom ℚ).mapMatrix (newMat x).adjugate *ᵥ (fun i => ((AtlasSix.one6:Fin 6→Int) i:ℚ)) at hm
  have h1 : (fun i => ((AtlasSix.one6:Fin 6→Int) i:ℚ))=(AtlasSix.one6:Fin 6→ℚ) := by
    funext i; fin_cases i <;> simp [AtlasSix.one6]
  rw [h1] at hm
  rw [hm]
def phiOld {R : Type*} [CommRing R] (v : Fin 6→R) : Fin 6→R :=
  ![v 0,-v 2-v 5,-v 4,v 0+v 3,v 2,2*v 1+v 4]
lemma dual_dot (phi x : Fin 6→ℚ) : AtlasSix.dot6 (phiOld phi) (old x)=AtlasSix.dot6 phi x := by
  simp [AtlasSix.dot6,Fin.sum_univ_succ,phiOld,old,k2]
  ring
lemma dual_dot_integral (phi x : Fin 6→Int) :
  AtlasSix.dot6 (phiOld (fun i=>(phi i:ℚ))) (old (fun i=>(x i:ℚ))) =
    (AtlasSix.dot6 (R:=Int) phi x:ℚ) := by rw [dual_dot]; simp [AtlasSix.dot6]
#print axioms adj_similarity
#print axioms bar_integral
#print axioms dual_dot_integral
end AtlasIntegralBasis

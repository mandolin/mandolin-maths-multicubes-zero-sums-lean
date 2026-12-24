import D6SourceSevenBVDPhysical
import D6SourceSevenSplitLocalPhysical
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
theorem Braw_firstsec_X (lam Y H BB T e b s h n Q k:R)(sh:Fin 8→R[X])(sk sl:R[X])
 (hE:3*H^6+12*BB^3+16*T^2=n*Q):
 let row:=splitPolyRow lam (BslotBase Y H BB T e b s h) sh
 let fs:=correctedFace lam n (BslotAlter Y H e Q) 4 row
 let W:=rowSeedWithFaces row (fun j=>(fs j).divX)
 ∀j,X∣sec (sourceL2 lam k 0 sk sl) W j:=by
 dsimp only
 let row:=splitPolyRow lam (BslotBase Y H BB T e b s h) sh
 let fs:=correctedFace lam n (BslotAlter Y H e Q) 4 row
 let W:=rowSeedWithFaces row (fun j=>(fs j).divX)
 let L2:=sourceL2 lam k 0 sk sl
 have hu:(row 0).eval 0=0:=by unfold row;rw [splitPolyRow_eval];simp [u2Weighted,unit2Weights,BslotBase]
 have hsum:(W 0).eval 0+(W 2).eval 0=0:=by
   change evalRingHom 0 (rowSeedWithFaces row (fun j=>(fs j).divX) 0)+evalRingHom 0 (rowSeedWithFaces row (fun j=>(fs j).divX) 2)=0
   rw [map_rowSeedWithFaces,map_rowSeedWithFaces]
   unfold rowSeedWithFaces seedFace coreSeed
   simp only [Matrix.cons_val_zero,coe_evalRingHom]
   simp [hu]
 intro j
 change X∣sec L2 W j
 apply Polynomial.X_dvd_iff.mpr
 rw [coeff_zero_eq_eval_zero,eval_sec]
 have hL:(fun j=>(L2 j).eval 0)=fun j=>lam*(![k,0,-k,0,0]:Fin 5→R) j:=by funext i;simpa only [neg_zero] using sourceL2_eval lam k 0 sk sl i
 have hline:(![k,0,-k,0,0]:Fin 5→R)=(fun i=>k*(![1,0,-1,0,0]:Fin 5→R) i):=by funext i;fin_cases i <;> simp
 rw [hL,sec_scale_left,hline,sec_scale_left,sec_axis_02]
 simp [hsum]
theorem Bslot_local_order28 (lam Y H BB T e b s h n Q k:R)(sh:Fin 8→R[X])(sk sl:R[X])(A L1:Fin 5→R[X])
 (hE:3*H^6+12*BB^3+16*T^2=n*Q)(j:Fin 5):
 let row:=splitPolyRow lam (BslotBase Y H BB T e b s h) sh
 let fs:=correctedFace lam n (BslotAlter Y H e Q) 4 row
 X^28∣secTriple A L1 (sourceL2 lam k 0 sk sl) (rowSeedWithFaces row fs) j:=by
 dsimp only
 let row:=splitPolyRow lam (BslotBase Y H BB T e b s h) sh
 let fs:=correctedFace lam n (BslotAlter Y H e Q) 4 row
 let W:=rowSeedWithFaces row (fun j=>(fs j).divX)
 let L2:=sourceL2 lam k 0 sk sl
 have h0:∀j,(fs j).eval 0=0:=correctedFace_eval0 lam n (BslotAlter Y H e Q) 4 (BslotBase Y H BB T e b s h) sh rfl (BslotBase_faces Y H BB T e b s h n Q hE)
 have hraw:rowSeedWithFaces row fs=fun j=>X^3*W j:=rawSeed_X3_factor row fs h0
 have h1:∀j,X∣sec L2 W j:=Braw_firstsec_X lam Y H BB T e b s h n Q k sh sk sl hE
 classical
 choose q hq using h1
 change X^28∣secTriple A L1 L2 (rowSeedWithFaces row fs) j
 rw [hraw]
 have he:sec L2 W=fun j=>X^1*q j:=by funext i;rw [pow_one];exact hq i
 rw [local_first_cut A L1 L2 W q X 1 he]
 exact ⟨sec A (sec L1 q) j,rfl⟩
theorem seed_X3_full_order24 (row:Fin 8→R[X])(fs:Fin 7→R[X])(h0:∀j,(fs j).eval 0=0)(A L1 L2:Fin 5→R[X])(j:Fin 5):
 X^24∣secTriple A L1 L2 (rowSeedWithFaces row fs) j:=by
 let W:=rowSeedWithFaces row (fun j=>(fs j).divX)
 have he:rowSeedWithFaces row fs=fun j=>X^3*W j:=rawSeed_X3_factor row fs h0
 rw [local_seed_cut A L1 L2 _ W X 3 he]
 exact ⟨secTriple A L1 L2 W j,rfl⟩
theorem Vslot_local_order24 (lam Y H BB T e a s h n Q:R)(sh:Fin 8→R[X])(A L1 L2:Fin 5→R[X])
 (hE:3*H^6+12*BB^3+16*T^2=n*Q)(j:Fin 5):
 let row:=splitPolyRow lam (VslotBase Y H BB T e a s h) sh
 let fs:=correctedFace lam n (VslotAlter Y H e Q) 1 row
 X^24∣secTriple A L1 L2 (rowSeedWithFaces row fs) j:=by
 dsimp only
 exact seed_X3_full_order24 _ _ (correctedFace_eval0 lam n (VslotAlter Y H e Q) 1 (VslotBase Y H BB T e a s h) sh rfl (VslotBase_faces Y H BB T e a s h n Q hE)) A L1 L2 j
theorem Dslot_local_order24 (lam U V X Y L e s:R)(sh:Fin 8→R[X])(A L1 L2:Fin 5→R[X])
 (hE:U^3+V^3+3*(U*X*X+V*Y*Y)+4*L^3=0)(j:Fin 5):
 let row:=splitPolyRow lam (DslotBase U V X Y L e s) sh
 (Polynomial.X)^24∣secTriple A L1 L2 (faceSeedRow row) j:=by
 dsimp only
 rw [←rowSeedWithFaces_actual]
 exact seed_X3_full_order24 _ _ (rawFace_eval0_zero lam (DslotBase U V X Y L e s) sh (DslotBase_faces U V X Y L e s hE)) A L1 L2 j
#print axioms Braw_firstsec_X
#print axioms Bslot_local_order28
#print axioms Vslot_local_order24
#print axioms Dslot_local_order24
end AtlasD6SevenActual

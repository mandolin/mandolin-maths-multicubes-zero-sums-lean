import D6SourceCoefficientPhysicalLattice
import D6AtlasJbaseFinal
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasIntegralBasis AtlasSixBridge AtlasD6RingMap D6ActualJbase AtlasJbaseFinal
noncomputable section
def iFinal (u e x y z w:Fin 6→LocalPI):LocalPI:=
 (∑ i:Fin 6,e i*eCoeff u i)+(∑ i:Fin 6,∑ j:Fin 6,x i*y j*xyCoeff u i j)-(∑ i:Fin 6,∑ j:Fin 6,z i*w j*xyCoeff u i j)
theorem linE_hom {A B:Type*}[CommRing A][CommRing B](f:A→+*B)(u e:Fin 6→A):
 f (linE u e)=linE (f∘u) (f∘e):=by
 simp [linE,old2,nm,re3,im3,cub,Pi.add_apply,Function.comp_def,map_ofNat]
theorem bilinXY_hom {A B:Type*}[CommRing A][CommRing B](f:A→+*B)(u x y:Fin 6→A):
 f (bilinXY u x y)=bilinXY (f∘u) (f∘x) (f∘y):=by
 simp [bilinXY,old2,nm,re3,im3,cub,AtlasJbaseFinal.quad,down,Pi.add_apply,Function.comp_def,map_ofNat]
theorem basis_hom {A B:Type*}[CommRing A][CommRing B](f:A→+*B)(i:Fin 6):
 f∘(fun j:Fin 6=>if j=i then (1:A) else 0)=(fun j=>if j=i then (1:B) else 0):=by funext j;by_cases h:j=i <;> simp [Function.comp_def,h]
theorem eCoeff_eval (v:Fin 364→ℤ)(u:Fin 6→LocalPI)(i:Fin 6):MvPolynomial.eval v (eCoeff u i)=eCoeff (MvPolynomial.eval v∘u) i:=by
 have h:=congrArg (MvPolynomial.eval v) (linE_coeff u i)
 rw [linE_hom,basis_hom,map_mul,map_ofNat,linE_coeff] at h
 exact (mul_left_cancel₀ (show (64:ℤ)≠0 by norm_num) h).symm
theorem xyCoeff_eval (v:Fin 364→ℤ)(u:Fin 6→LocalPI)(i j:Fin 6):MvPolynomial.eval v (xyCoeff u i j)=xyCoeff (MvPolynomial.eval v∘u) i j:=by
 have h:=congrArg (MvPolynomial.eval v) (bilinXY_coeff u i j)
 rw [bilinXY_hom,basis_hom,basis_hom,map_mul,map_ofNat,bilinXY_coeff] at h
 exact (mul_left_cancel₀ (show (64:ℤ)≠0 by norm_num) h).symm
theorem ev_iFinal (v:Fin 364→ℤ)(u e x y z w:Fin 6→LocalPI):
 MvPolynomial.eval v (iFinal u e x y z w)=
 (∑ i:Fin 6,MvPolynomial.eval v (e i)*eCoeff (MvPolynomial.eval v∘u) i)+
 (∑ i:Fin 6,∑ j:Fin 6,MvPolynomial.eval v (x i)*MvPolynomial.eval v (y j)*xyCoeff (MvPolynomial.eval v∘u) i j)-
 (∑ i:Fin 6,∑ j:Fin 6,MvPolynomial.eval v (z i)*MvPolynomial.eval v (w j)*xyCoeff (MvPolynomial.eval v∘u) i j):=by
 simp only [iFinal,map_sub,map_add,map_sum,map_mul,eCoeff_eval,xyCoeff_eval]
theorem oldPhys_cast_eq (u:Fin 6→ℤ):old (castVec u)=oldPhys (fun i=>(u i:ℚ)):=by
 funext i
 fin_cases i <;> simp [old,castVec,k2,oldPhys,old2,Pi.smul_apply,smul_eq_mul] <;> ring
theorem finalRaw_explicit_Z (u e x y z w:Fin 6→ℤ):
 finalRaw (old (castVec u)) (old (castVec e)) (old (castVec x)) (old (castVec y)) (old (castVec z)) (old (castVec w)) =
 (((∑ i:Fin 6,e i*eCoeff u i)+(∑ i:Fin 6,∑ j:Fin 6,x i*y j*xyCoeff u i j)-(∑ i:Fin 6,∑ j:Fin 6,z i*w j*xyCoeff u i j)):ℤ):=by
 let S:=∑ i:Fin 6,e i*eCoeff u i
 let T:=∑ i:Fin 6,∑ j:Fin 6,x i*y j*xyCoeff u i j
 let V:=∑ i:Fin 6,∑ j:Fin 6,z i*w j*xyCoeff u i j
 have h1:=linE_reassemble u e (eCoeff u) (linE_coeff u)
 have h2:=bilinXY_reassemble u x y (xyCoeff u) (bilinXY_coeff u)
 have h3:=bilinXY_reassemble u z w (xyCoeff u) (bilinXY_coeff u)
 have h1':64*linRaw (oldPhys (fun i=>(u i:ℚ))) (oldPhys (fun i=>(e i:ℚ)))=64*(S:ℚ):=by
   rw [linPhys,←linE_cast,h1]
   simp [S,Int.cast_sum,Int.cast_mul]
 have h2':64*bilinRaw (oldPhys (fun i=>(u i:ℚ))) (oldPhys (fun i=>(x i:ℚ))) (oldPhys (fun i=>(y i:ℚ)))=64*(T:ℚ):=by
   rw [bilinPhys,←bilinXY_cast,h2]
   simp [T,Int.cast_sum,Int.cast_mul]
 have h3':64*bilinRaw (oldPhys (fun i=>(u i:ℚ))) (oldPhys (fun i=>(z i:ℚ))) (oldPhys (fun i=>(w i:ℚ)))=64*(V:ℚ):=by
   rw [bilinPhys,←bilinXY_cast,h3]
   simp [V,Int.cast_sum,Int.cast_mul]
 simp_rw [oldPhys_cast_eq]
 change finalRaw (oldPhys (fun i=>(u i:ℚ))) (oldPhys (fun i=>(e i:ℚ))) (oldPhys (fun i=>(x i:ℚ))) (oldPhys (fun i=>(y i:ℚ))) (oldPhys (fun i=>(z i:ℚ))) (oldPhys (fun i=>(w i:ℚ)))=((S+T-V:ℤ):ℚ)
 unfold finalRaw
 push_cast
 linarith
theorem finalRawP_mem (u e x y z w:WP364)
 (hu:u∈intOrderP)(he:e∈intOrderP)(hx:x∈intOrderP)(hy:y∈intOrderP)(hz:z∈intOrderP)(hw:w∈intOrderP):
 hasIntegralCoeffs (finalRaw (decode u) (decode e) (decode x) (decode y) (decode z) (decode w)):=by
 obtain ⟨u',rfl⟩:=hu
 obtain ⟨e',rfl⟩:=he
 obtain ⟨x',rfl⟩:=hx
 obtain ⟨y',rfl⟩:=hy
 obtain ⟨z',rfl⟩:=hz
 obtain ⟨w',rfl⟩:=hw
 refine ⟨iFinal u' e' x' y' z' w',?_⟩
 apply coeff_eq_of_eval
 intro v
 rw [ev_cast_local,ev_iFinal,AtlasD6JMap.final_map]
 have h (z:WP364):ev v∘decode z=decode (workMap (ev v) z):=(work_decode _ _).symm
 simp only [h,eval_intEncP,intEnc,decode_enc]
 exact (finalRaw_explicit_Z _ _ _ _ _ _).symm
#print axioms eCoeff_eval
#print axioms xyCoeff_eval
#print axioms finalRawP_mem
end
end AtlasD6CoefficientActual




import D6SourceSevenUnit2Stability
import D6SourceSevenUnit3CoeffLift
set_option linter.all false
namespace AtlasD6SevenActual
variable {R T:Type*}[CommRing R][CommRing T]
def normalizedRowSeed (row:Fin 8→R)(nf:Fin 7→R)(d8:R):Fin 5→R:=
 seed2small (row 0) (row 1) (row 6) (row 7) (nf 0) (rowM row) d8
   (nf 1) (nf 2) (nf 3) (nf 4) (nf 5) (nf 6)
theorem map_normalizedRowSeed (f:R→+*T)(row:Fin 8→R)(nf:Fin 7→R)(d8:R)(j:Fin 5):
 f (normalizedRowSeed row nf d8 j)=normalizedRowSeed (fun i=>f (row i)) (fun i=>f (nf i)) (f d8) j:=by
 unfold normalizedRowSeed
 rw [map_seed2small,map_rowM]
theorem faceSeedRow_normalized (row:Fin 8→R)(nf:Fin 7→R)(d8:R)
 (hF:∀j,rowFaces row j=16*nf j)(hd:rowD4 row=8*d8):
 faceSeedRow row=fun j=>16^4*normalizedRowSeed row nf d8 j:=by
 unfold faceSeedRow faceSeed normalizedRowSeed
 dsimp only
 change coreSeed (row 0) (row 1) (row 6) (row 7) (rowFaces row 0) (rowM row)
   (seedR (row 0) (row 1) (rowD4 row) (rowFaces row 1) (rowFaces row 2) (rowFaces row 3) (rowFaces row 4) (rowFaces row 5) (rowFaces row 6))
   (seedI (row 0) (row 1) (rowD4 row) (rowFaces row 1) (rowFaces row 2) (rowFaces row 3) (rowFaces row 4) (rowFaces row 5) (rowFaces row 6))
   (seedJ (row 0) (row 1) (rowD4 row) (rowFaces row 1) (rowFaces row 2) (rowFaces row 3) (rowFaces row 4) (rowFaces row 5) (rowFaces row 6))=_
 rw [hd,hF 0,hF 1,hF 2,hF 3,hF 4,hF 5,hF 6]
 exact seed2_factor16 _ _ _ _ _ _ _ _ _ _ _ _ _
def u2WeightedFaces (lam:R)(nf:Fin 7→R):Fin 7→R:=fun j=>lam^(unit2FaceWeights j)*nf j
theorem normalizedRowSeed_weighted (lam:R)(row:Fin 8→R)(nf:Fin 7→R)(d8:R):
 normalizedRowSeed (u2Weighted lam row) (u2WeightedFaces lam nf) (lam^3*d8)=fun j=>lam^28*normalizedRowSeed row nf d8 j:=by
 unfold normalizedRowSeed
 rw [rowM_weighted]
 convert seed2small_weighted lam (row 0) (row 1) (row 6) (row 7) (nf 0) (rowM row) d8 (nf 1) (nf 2) (nf 3) (nf 4) (nf 5) (nf 6) using 2 <;>
 simp [u2Weighted,u2WeightedFaces,unit2Weights,unit2FaceWeights]
theorem weighted_normalized_faces (lam:R)(row:Fin 8→R)(nf:Fin 7→R)(hF:∀j,rowFaces row j=16*nf j)(j:Fin 7):
 rowFaces (u2Weighted lam row) j=16*u2WeightedFaces lam nf j:=by
 rw [rowFaces_weighted,hF]
 unfold u2WeightedFaces
 ring
theorem weighted_normalized_D4 (lam:R)(row:Fin 8→R)(d8:R)(hd:rowD4 row=8*d8):
 rowD4 (u2Weighted lam row)=8*(lam^3*d8):=by rw [rowD4_weighted,hd];ring
theorem normalizedRowSeed_perturbed (row sh:Fin 8→R)(nf:Fin 7→R)(d8:R)
 (hF:∀j,rowFaces row j=16*nf j)(hd:rowD4 row=8*d8)
 (hz:∀j,(8:R)∣normalizedRowSeed row nf d8 j)(k:Fin 5):
 (2:R)^19∣faceSeedRow (fun j=>row j+128*sh j) k:=by
 classical
 let b:Fin 8→R:=fun j=>row j+128*sh j
 have h1:∀j,∃q,rowFaces b j=16*(nf j+8*q):=by
   intro j
   apply lift16_shift128
   rw [←hF]
   exact rowFaces_shift128 row sh j
 choose q hq using h1
 have h2:∃q,rowD4 b=8*(d8+16*q):=by
   apply lift8_shift128
   rw [←hd]
   exact rowD4_shift128 row sh
 obtain ⟨qd,hqd⟩:=h2
 let nf':Fin 7→R:=fun j=>nf j+8*q j
 rw [faceSeedRow_normalized b nf' (d8+16*qd) hq hqd]
 have h8z:modIdeal (8:R) (8:R)=0:=modIdeal_const _
 have h16z:modIdeal (8:R) (16:R)=0:=by
   apply (modIdeal_exact (8:R) _).2
   exact ⟨2,by ring⟩
 have hb:(fun j=>modIdeal (8:R) (b j))=(fun j=>modIdeal (8:R) (row j)):=by
   funext j
   unfold b
   have h128:modIdeal (8:R) (128:R)=0:=(modIdeal_exact (8:R) _).2 ⟨16,by ring⟩
   rw [map_add,map_mul,h128,zero_mul,add_zero]
 have hn:(fun j=>modIdeal (8:R) (nf' j))=(fun j=>modIdeal (8:R) (nf j)):=by
   funext j
   unfold nf'
   rw [map_add,map_mul,h8z,zero_mul,add_zero]
 have hs:modIdeal (8:R) (d8+16*qd)=modIdeal (8:R) d8:=by rw [map_add,map_mul,h16z,zero_mul,add_zero]
 have hsmall: (8:R)∣normalizedRowSeed b nf' (d8+16*qd) k:=by
   apply (modIdeal_exact (8:R) _).1
   rw [map_normalizedRowSeed,hb,hn,hs,←map_normalizedRowSeed]
   exact (modIdeal_exact _ _).2 (hz k)
 obtain ⟨a,ha⟩:=hsmall
 change (2:R)^19∣16^4*normalizedRowSeed b nf' (d8+16*qd) k
 rw [ha]
 exact ⟨a,by ring⟩
theorem normalizedRowSeed_weighted_perturbed (lam:R)(row sh:Fin 8→R)(nf:Fin 7→R)(d8:R)
 (hF:∀j,rowFaces row j=16*nf j)(hd:rowD4 row=8*d8)
 (hz:∀j,(8:R)∣normalizedRowSeed row nf d8 j)(k:Fin 5):
 (2:R)^19∣faceSeedRow (fun j=>u2Weighted lam row j+128*sh j) k:=by
 apply normalizedRowSeed_perturbed (u2Weighted lam row) sh (u2WeightedFaces lam nf) (lam^3*d8)
   (weighted_normalized_faces lam row nf hF) (weighted_normalized_D4 lam row d8 hd)
 intro j
 rw [normalizedRowSeed_weighted]
 obtain ⟨a,ha⟩:=hz j
 change (8:R)∣lam^28*normalizedRowSeed row nf d8 j
 rw [ha]
 exact ⟨lam^28*a,by ring⟩
#print axioms faceSeedRow_normalized
#print axioms normalizedRowSeed_weighted
#print axioms normalizedRowSeed_perturbed
#print axioms normalizedRowSeed_weighted_perturbed
end AtlasD6SevenActual


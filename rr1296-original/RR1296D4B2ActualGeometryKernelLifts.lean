import RR1296D4B2ActualNumberFieldGammaFull
namespace RR1296D4B2ActualGeometryKernelLifts
open Matrix D6ActualProjectedTagOne GammaActualFixedBasis D6Tag1ActualBasis D6LiteralTapes
set_option maxHeartbeats 1000000
lemma kernel_split (p:ℕ)[Fact p.Prime](V:Matrix (Fin 18) (Fin 24) (ZMod p))(a:Fin 24→ZMod p)
 (h:V*ᵥa=0):
 left18 V*ᵥ(fun j=>a (col (.inl j)))+right6 V*ᵥ(fun j=>a (col (.inr j)))=0:=by
 classical
 funext i
 have H:=congrFun h i
 change (∑ j,V i j*a j)=0 at H
 change ((∑ j,V i (col (.inl j))*a (col (.inl j)))+(∑ j,V i (col (.inr j))*a (col (.inr j))))=0
 calc
  _ = ∑ j:Fin 18 ⊕ Fin 6,V i (col j)*a (col j) := (Fintype.sum_sum_type (fun j:Fin 18 ⊕ Fin 6=>V i (col j)*a (col j))).symm
  _ = ∑ j:Fin 24,V i j*a j := Equiv.sum_comp col (fun j=>V i j*a j)
  _ = 0 := H
lemma geometry_kernel_integer_lifts (p:ℕ)[Fact p.Prime](V:Matrix (Fin 18) (Fin 24) (ZMod p))(a:Fin 24→ZMod p)
 (h:V*ᵥa=0):
 ∃cL:Fin 18→ℤ,∃cR:Fin 6→ℤ,
 (∀j:Fin 24,((Sum.elim cL cR (col.symm j):ℤ):ZMod p)=a j) ∧
 left18 V*ᵥ(fun j=>(cL j:ZMod p))+right6 V*ᵥ(fun j=>(cR j:ZMod p))=0:=by
 choose cL hL using fun j:Fin 18=>ZMod.intCast_surjective (a (col (.inl j)))
 choose cR hR using fun j:Fin 6=>ZMod.intCast_surjective (a (col (.inr j)))
 refine ⟨cL,cR,?_,?_⟩
 · intro j
   have hK:col (col.symm j)=j:=col.apply_symm_apply j
   rcases hj:col.symm j with l|r
   · rw [hj] at hK
     change (cL l:ZMod p)=a j
     rw [←hK];exact hL l
   · rw [hj] at hK
     change (cR r:ZMod p)=a j
     rw [←hK];exact hR r
 · rw [show (fun j=>(cL j:ZMod p))=(fun j=>a (col (.inl j))) from funext hL,show (fun j=>(cR j:ZMod p))=(fun j=>a (col (.inr j))) from funext hR]
   exact kernel_split p V a h
#print axioms geometry_kernel_integer_lifts
end RR1296D4B2ActualGeometryKernelLifts


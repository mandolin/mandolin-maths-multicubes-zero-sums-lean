import RR1296D4B2GeneralPhysicalKernelCenter
namespace RR1296D4B2GeneralGeometryKernelLifts
open Matrix D6FormalActualPorts AtlasD6SourceCell RR1296D4B2GeneralPhysicalKernelCenter
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma general_kernel_split (p:ℕ)[Fact p.Prime](C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) (ZMod p))(a:Fin 24→ZMod p)
 (h:V*ᵥa=0):
 leftGeneral C V*ᵥ(fun j=>a (C (.inl j)))+rightGeneral C V*ᵥ(fun j=>a (C (.inr j)))=0:=by
 classical
 funext i
 have H:=congrFun h i
 change (∑ j,V i j*a j)=0 at H
 change ((∑ j,V i (C (.inl j))*a (C (.inl j)))+(∑ j,V i (C (.inr j))*a (C (.inr j))))=0
 calc
  _ = ∑ j:Fin 18 ⊕ Fin 6,V i (C j)*a (C j) := (Fintype.sum_sum_type (fun j:Fin 18 ⊕ Fin 6=>V i (C j)*a (C j))).symm
  _ = ∑ j:Fin 24,V i j*a j := Equiv.sum_comp C (fun j=>V i j*a j)
  _ = 0 := H
lemma general_geometry_kernel_reverse (p:ℕ)[Fact p.Prime](raw:Fin 364→ℤ)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PortInt)
 (G:Matrix (Fin 18) (Fin 24) (ZMod p))(a:Fin 24→ZMod p)
 (HV:V.map (fun b=>(b.num:ZMod p))=G)
 (hdet:(leftGeneral C G).det≠0)(hker:G*ᵥa=0):
 ∃w:Fin 364→ℤ,(∀k,k.val<175→w k=raw k) ∧ w 181+w 182*(p:ℤ)=1 ∧
 ∀j:Fin 24,((aaGeneral one w (p:ℤ) C V j).num:ZMod p)=a j:=by
 choose cL hL using fun j:Fin 18=>ZMod.intCast_surjective (a (C (.inl j)))
 choose cR hR using fun j:Fin 6=>ZMod.intCast_surjective (a (C (.inr j)))
 have HK:=general_kernel_split p C G a hker
 have HL:(Int.castRingHom (ZMod p)).mapMatrix ((leftGeneral C V).map (fun a=>a.num))=leftGeneral C G:=by
  rw [←HV];ext i j;rfl
 have HR:(rightGeneral C V).map (fun a=>(a.num:ZMod p))=rightGeneral C G:=by
  rw [←HV];ext i j;rfl
 have Hdet:(((leftGeneral C V).map (fun a=>a.num)).det:ZMod p)≠0:=by
  have H:=congrArg Matrix.det HL
  rw [←RingHom.map_det] at H
  change (Int.castRingHom (ZMod p)) ((leftGeneral C V).map (fun a=>a.num)).det≠0
  rw [H];exact hdet
 have Hker:(Int.castRingHom (ZMod p)).mapMatrix ((leftGeneral C V).map (fun a=>a.num))*ᵥ(fun j=>(cL j:ZMod p))+
  ((rightGeneral C V).map (fun a=>(a.num:ZMod p)))*ᵥ(fun j=>(cR j:ZMod p))=0:=by
  rw [HL,HR,show (fun j=>(cL j:ZMod p))=(fun j=>a (C (.inl j))) from funext hL,
    show (fun j=>(cR j:ZMod p))=(fun j=>a (C (.inr j))) from funext hR]
  exact HK
 obtain ⟨w,hlo,h181,hw⟩:=actual_general_physical_kernel_center raw p C V cL cR Hdet Hker
 refine ⟨w,hlo,h181,?_⟩
 intro j
 change ((kCenterGeneral one w (p:ℤ) C V (C.symm j)).1.num:ZMod p)=a j
 rw [hw]
 have H:C (C.symm j)=j:=C.apply_symm_apply j
 rcases Hj:C.symm j with l|r
 · rw [Hj] at H
   change (cL l:ZMod p)=a j
   rw [←H];exact hL l
 · rw [Hj] at H
   change (cR r:ZMod p)=a j
   rw [←H];exact hR r
#print axioms general_geometry_kernel_reverse
end RR1296D4B2GeneralGeometryKernelLifts

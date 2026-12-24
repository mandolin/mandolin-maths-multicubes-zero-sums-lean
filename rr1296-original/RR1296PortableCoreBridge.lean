import RR1296PortableChecker
namespace RR1296PortableCoreBridge
open RR1296Portable

theorem canonical_idem (a:Pack) : residue (residue a)=residue a := by
  cases a
  simp [residue,Int.emod_emod]

theorem natPack_mod (a:Fin 6→Nat) : residue (natPack a)=natPack (fun i=>a i % 100049) := by
  simp [residue,natPack,Int.natCast_emod]

theorem range9_finRange : List.range 9=(List.finRange 9).map Fin.val := by decide +kernel

theorem nfix_formula (k:Nat) : nfix k=weight k+tagL k := by
  unfold nfix descriptors
  change (([0,1,2,3,4,5,6,7,8] : List Nat).flatMap
    (fun g=>(List.range (selectedRows k g)).map (fun h=>(g,h)))).length = _
  simp [selectedRows,weight,List.flatMap_cons,List.length_append,List.length_map,List.length_range] <;> omega

theorem tagL_le_two (k:Nat) : tagL k≤2 := by
  unfold tagL tagH
  omega

theorem weight_tagL (k:Nat) : weight k+tagL k=3*tagH k-9 := by
  unfold tagL tagH
  omega

theorem fixed_width (k:Nat) : nfix k+24=rankWidth k := by
  rw [nfix_formula,weight_tagL]
  unfold rankWidth tagN tagH
  omega

theorem all_label_dimensions (k:Nat)(hk:k<1296) : LabelDimensions k (nfix k) (rankWidth k) :=
  ⟨hk,rfl,rfl,fixed_width k⟩

theorem desc_valid (k:Nat)(r:Fin (nfix k)) :
    (desc k r.val).1<9 ∧ (desc k r.val).2<selectedRows k (desc k r.val).1 := by
  have hr : r.val < (descriptors k).length := r.isLt
  have H : desc k r.val ∈ descriptors k := by
    unfold desc
    rw [List.getElem?_eq_getElem hr]
    exact List.getElem_mem hr
  unfold descriptors at H
  obtain ⟨g,hg,hm⟩:=List.mem_flatMap.mp H
  obtain ⟨h,hh,he⟩:=List.mem_map.mp hm
  rw [←he]
  exact ⟨List.mem_range.mp hg,List.mem_range.mp hh⟩

theorem selected_period (k:Nat)(g:Fin 9) : selectedRows k g.val≤groupPeriod g.val := by
  have h0 : flag k 0<2 := Nat.mod_lt _ (by decide)
  have h1 : flag k 1<2 := Nat.mod_lt _ (by decide)
  have h2 : flag k 2<2 := Nat.mod_lt _ (by decide)
  have h3 : flag k 3<2 := Nat.mod_lt _ (by decide)
  have t0 : trit k 0<3 := Nat.mod_lt _ (by decide)
  have t1 : trit k 1<3 := Nat.mod_lt _ (by decide)
  have t2 : trit k 2<3 := Nat.mod_lt _ (by decide)
  have t3 : trit k 3<3 := Nat.mod_lt _ (by decide)
  have hL := tagL_le_two k
  have H : g.val=0∨g.val=1∨g.val=2∨g.val=3∨g.val=4∨g.val=5∨g.val=6∨g.val=7∨g.val=8 := by
    have hg:=g.isLt
    omega
  rcases H with h|h|h|h|h|h|h|h|h <;> rw [h] <;> simp [selectedRows,groupPeriod] <;> omega

theorem desc_period (k:Nat)(r:Fin (nfix k)) :
    (desc k r.val).2<groupPeriod (desc k r.val).1 := by
  have H:=desc_valid k r
  exact Nat.lt_of_lt_of_le H.2 (selected_period k ⟨(desc k r.val).1,H.1⟩)

theorem monomials_count (N:Nat)(hN:4≤N) : (monomials N).length=3*N-3 := by
  unfold monomials
  change (([0,1,2]:List Nat).flatMap (fun b=>(List.range (N-2*b+1)).map (fun a=>(a,b)))).length = _
  simp [List.flatMap_cons,List.length_append,List.length_map,List.length_range] <;> omega

theorem portable_monomial_count (k:Nat) : (monomials (tagN k)).length=rankWidth k := by
  apply monomials_count
  unfold tagN
  omega

theorem splitL_val {f n:Nat}(h:f+24=n)(j:Fin f) : (splitL h j).val=j.val := rfl
theorem splitR_val {f n:Nat}(h:f+24=n)(j:Fin 24) : (splitR h j).val=f+j.val := rfl

#print axioms canonical_idem
#print axioms natPack_mod
#print axioms range9_finRange
#print axioms nfix_formula
#print axioms tagL_le_two
#print axioms fixed_width
#print axioms all_label_dimensions
#print axioms desc_valid
#print axioms desc_period
#print axioms portable_monomial_count
#print axioms splitL_val
#print axioms splitR_val
end RR1296PortableCoreBridge
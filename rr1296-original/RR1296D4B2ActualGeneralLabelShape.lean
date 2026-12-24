import RR1296D4B2OldRowsPhysicalMatrix
import PinnedD3ShapeExtract
namespace RR1296D4B2ActualGeneralLabelShape
open GammaActualAllFixedNat GammaActualFixedStartJoined Multicubes AtlasD6SourceCell
set_option maxHeartbeats 1200000
def tagOfLabel (b:RRLabel):Tag:=
 ⟨decide ((b.1 0).val=1),decide ((b.1 1).val=1),decide ((b.1 2).val=1),decide ((b.1 3).val=1),
 (b.2 0).val,(b.2 1).val,(b.2 2).val,(b.2 3).val⟩
lemma flag_fin2 (a:Fin 2):flag (decide (a.val=1))=a.val:=by fin_cases a <;> decide
lemma actual_tag_weight (b:RRLabel):(tagOfLabel b).d=rrWeight b:=by
 simp [tagOfLabel,Tag.d,labelD,rrWeight,Fin.sum_univ_four,flag_fin2]
 omega
lemma actual_tag_n (b:RRLabel):(tagOfLabel b).n=rrN b:=by
 simp [Tag.n,labelh,actual_tag_weight,rrN,Nat.add_comm]
lemma actual_tag_l (b:RRLabel):(tagOfLabel b).l=rrL b:=by
 simp [Tag.l,labell,labelh,actual_tag_weight,rrL,rrH]
lemma actual_tag_n_bounds (b:RRLabel):9≤(tagOfLabel b).n ∧ (tagOfLabel b).n≤23:=by
 rw [actual_tag_n]
 have h0:rrWeight b≤40:=by
  unfold rrWeight
  simp only [Fin.sum_univ_four]
  have h₀: (b.1 0).val≤1:=by omega
  have h₁: (b.1 1).val≤1:=by omega
  have h₂: (b.1 2).val≤1:=by omega
  have h₃: (b.1 3).val≤1:=by omega
  have h₄: (b.2 0).val≤2:=by omega
  have h₅: (b.2 1).val≤2:=by omega
  have h₆: (b.2 2).val≤2:=by omega
  have h₇: (b.2 3).val≤2:=by omega
  change 3*(b.1 0).val+3*(b.1 1).val+6*(b.1 2).val+6*(b.1 3).val+
    (1*(b.2 0).val+2*(b.2 1).val+4*(b.2 2).val+4*(b.2 3).val)≤40
  omega
 unfold rrN
 omega
lemma actual_general_label_monomial_count (b:RRLabel):
 (labelRank (tagOfLabel b)+4)+(labelRank (tagOfLabel b)+2)+labelRank (tagOfLabel b)=rrColumnCount (rrN b):=by
 have H:=actual_tag_n_bounds b
 unfold labelRank rrColumnCount
 rw [←actual_tag_n]
 omega
lemma rrMonomials_append (r:Nat)(hr:1≤r):
 rrMonomials (r+3)=
 ((List.range (r+4)).map (fun a=>(a,0)))++
 ((List.range (r+2)).map (fun a=>(a,1)))++
 ((List.range r).map (fun a=>(a,2))):=by
 unfold rrMonomials
 rw [show List.range 3=[0,1,2] by decide]
 have h0:r+3-2*0+1=r+4:=by omega
 have h1:r+3-2*1+1=r+2:=by omega
 have h2:r+3-2*2+1=r:=by omega
 simp [List.flatMap,List.append_assoc,h0,h1,h2,show r-1+1=r by omega]
#print axioms actual_tag_weight
#print axioms actual_tag_n_bounds
#print axioms rrMonomials_append
end RR1296D4B2ActualGeneralLabelShape




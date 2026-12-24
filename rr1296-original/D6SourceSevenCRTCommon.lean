import D6SourceSevenMacro
set_option linter.all false
namespace AtlasD6SevenActual
open Finset
variable {R:Type*}[CommRing R]
def sevenWeights : Fin 12→Nat := ![1,1,2,2,1,1,3,2,1,1,1,1]
theorem sevenWeights_pos (j:Fin 12):0<sevenWeights j:=by fin_cases j <;> decide
def M9 (n:Fin 7→R):Fin 9→R:=
 fun i=>if h:i.val<7 then (n ⟨i.val,h⟩)^(1+if i.val=1 then 1 else 0) else if i.val=7 then 128 else 9
def mask9 (M k:Fin 9→R)(i:Fin 9):R:=k i*∏ h ∈ Finset.univ.erase i,M h
def beta9 (M k:Fin 9→R)(i a:Fin 9):R:=k a*∏ h ∈ (Finset.univ.erase a).erase i,M h
def commonCoord (M k:Fin 9→R)(rows:Fin 9→Fin 12→R)(noise:Fin 12→R)(j:Fin 12):R:=
 (∑ i,(mask9 M k i)^sevenWeights j*rows i j)+(∏ i,M i)*noise j
def deltaCoord (M k:Fin 9→R)(rows:Fin 9→Fin 12→R)(noise:Fin 12→R)(i:Fin 9)(j:Fin 12):R:=
 (∏ h ∈ Finset.univ.erase i,M h)*noise j+
 M i^(sevenWeights j-1)*∑ a ∈ Finset.univ.erase i,(beta9 M k i a)^sevenWeights j*rows a j
lemma beta_mask (M k:Fin 9→R)(i a:Fin 9)(h:i≠a):
 mask9 M k a=M i*beta9 M k i a:=by
 unfold mask9 beta9
 rw [←Finset.mul_prod_erase (s:=Finset.univ.erase a) M (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)]
 ring
theorem actual_common_crt (M k:Fin 9→R)(rows:Fin 9→Fin 12→R)(noise:Fin 12→R)(i:Fin 9)(j:Fin 12):
 commonCoord M k rows noise j=(mask9 M k i)^sevenWeights j*rows i j+M i*deltaCoord M k rows noise i j:=by
 unfold commonCoord deltaCoord
 rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)]
 rw [←Finset.mul_prod_erase (s:=Finset.univ) M (Finset.mem_univ i)]
 have hh: M i*M i^(sevenWeights j-1)=M i^sevenWeights j:=by
   rw [←pow_succ',show sevenWeights j-1+1=sevenWeights j by have:=sevenWeights_pos j;omega]
 have HS:(∑ a ∈ Finset.univ.erase i,(mask9 M k a)^sevenWeights j*rows a j)
     =M i^sevenWeights j*∑ a ∈ Finset.univ.erase i,(beta9 M k i a)^sevenWeights j*rows a j:=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro a ha
   have h: i≠a:=(Finset.mem_erase.mp ha).1.symm
   rw [beta_mask M k i a h,mul_pow]
   ring
 rw [HS]
 calc
  _=(mask9 M k i)^sevenWeights j*rows i j+M i*((∏ h ∈ Finset.univ.erase i,M h)*noise j)+
    (M i*M i^(sevenWeights j-1))*∑ a ∈ Finset.univ.erase i,(beta9 M k i a)^sevenWeights j*rows a j:=by rw [hh];ring
  _=_:=by ring
#print axioms actual_common_crt
end AtlasD6SevenActual

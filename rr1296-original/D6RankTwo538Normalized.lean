import D6RankTwo538CrossAll
namespace D6RankTwo538Normalized
open D6RankTwo538Base D6RankTwo538CrossAll D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.Field K]
theorem compare_physical_normalized (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct538Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (27+j)=if j=k then 1 else 0)
 (j:Nat)(hj:j<51):
 (e.f D6Direct536IntegralPivotData.D*D6RankTwo538.det e u i) * (physical e u i k j-e.f (D6Direct538Data.lc[k]?.getD 0)*v j)=0:=by
 let c:=e.f (D6Direct538Data.lc[k]?.getD 0)
 let x:=physical e u i k
 let y:=fun j=>c*v j
 have hx:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct538Source.sourceRow r j))*x j))=0:=by
   intro r hr;exact actual_physical_kernel e u i hu hi r k hr hk
 have hy:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct538Source.sourceRow r j))*y j))=0:=by
   intro r hr
   have E:sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct538Source.sourceRow r j))*y j))=
      c*sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct538Source.sourceRow r j))*v j)):=by
     rw [←sumR_mul_left]
     apply sumR_congr
     intro j hj
     unfold y
     grind
   rw [E,hv r hr];grind
 have hf:∀j:Nat,27≤j→j<51→x j=y j:=by
   intro j hj htop
   let s:=j-27
   have hb:s<24:=by dsimp [s];omega
   have hh:j=27+s:=by dsimp [s];omega
   rw [hh]
   unfold x y
   rw [physical_free_eval e u i s k hb hk,hfree s hb]
   by_cases H:s=k <;> simp [H,c] <;> grind
 change (e.f D6Direct536IntegralPivotData.D*D6RankTwo538.det e u i)*(x j-y j)=0
 by_cases h:j<27
 · have Hprefix:∀r:Nat,r<27→sumR ((List.range 27).map (fun k=>eval6 u i (map6 e (D6Direct538Source.sourceRow r k))*(x k-y k)))=0:=by
     intro r hr
     exact prefix_difference_zero 27 24 (fun j=>eval6 u i (map6 e (D6Direct538Source.sourceRow r j))) x y (hx r hr) (hy r hr) hf
   exact source_kernel_cancel e u i hu hi (fun j=>x j-y j) Hprefix j h
 · rw [hf j (by omega) hj];grind
theorem normalized_reference_exact (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct538Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (27+j)=if j=k then 1 else 0)
 (hcancel:∀z:K,(e.f D6Direct536IntegralPivotData.D*D6RankTwo538.det e u i)*z=0→z=0)(j:Nat)(hj:j<51):
 physical e u i k j=e.f (D6Direct538Data.lc[k]?.getD 0)*v j:=by
 have H:=hcancel _ (compare_physical_normalized e u i hu hi k hk v hv hfree j hj)
 grind

#print axioms compare_physical_normalized
#print axioms normalized_reference_exact
theorem normalized_reference538_field {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→L)
 (hv:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct538Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (27+j)=if j=k then 1 else 0)(j:Nat)(hj:j<51):
 physical e u i k j=e.f (D6Direct538Data.lc[k]?.getD 0)*v j:=by
 apply normalized_reference_exact e u i hu hi k hk v hv hfree _ j hj
 exact field_scale_cancel e u i hu hi
#print axioms normalized_reference538_field
end D6RankTwo538Normalized


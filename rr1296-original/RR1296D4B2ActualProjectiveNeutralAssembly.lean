import RR1296D4B2ActualProjectiveRawPatch
namespace RR1296D4B2ActualProjectiveNeutralAssembly
open Matrix D6Tag1ActualProjective D6FormalActualPorts AtlasD6ActualLowerBank AtlasD6ActualEarlyRoots RR1296D4B2ActualNeutralWitness RR1296D4B2ActualProjectiveRawPatch
lemma actual_projective_neutral_assembly (raw:Fin 364→ℤ)(q:ℕ)[Fact q.Prime](x y z X Y e:Fin 4→ℤ)
 (hz:∀j,(((band j:ℤ)*z j:ℤ):ZMod q)≠0)
 (hX:∀j,(X j:ZMod q)*(((band j:ℤ)*z j:ℤ):ZMod q)=(x j:ZMod q))
 (hY:∀j,(Y j:ZMod q)*(((band j:ℤ)*z j:ℤ):ZMod q)=(y j:ZMod q))
 (hy1:(Y 1:ZMod q)≠0)(hx2:(X 2:ZMod q)≠0)(hy3p:((Y 3+2:ℤ):ZMod q)≠0)(hy3m:((Y 3-2:ℤ):ZMod q)≠0):
 ∃ w:Fin 364→ℤ,(∀k,k.val<143→w k=raw k) ∧
 let d:=lower (fun _=>1) w (q:ℤ) x y z
 (∀j:Fin 4,d (iRead j)=1 ∧ d (cRead j)=1 ∧
 (projective d w (q:ℤ) j (pConst (x j)) (pConst (y j)) (pConst (z j)) (pConst (e j))).1.num=X j ∧
 (projective d w (q:ℤ) j (pConst (x j)) (pConst (y j)) (pConst (z j)) (pConst (e j))).2.1.num=Y j) ∧
 d 167=1 ∧ d 169=1 ∧ d 171=1 ∧ d 173=1:=by
 classical
 have HH (j:Fin 4):=neutral_projective_witness q (x j) (y j) (z j) (band j:ℤ) (X j) (Y j) (hz j) (hX j) (hY j)
 choose η ξ jx jy h using HH
 obtain ⟨a,b,hab⟩:=neutral_inverse q (Y 1) hy1
 obtain ⟨c,f,hcf⟩:=neutral_inverse q (X 2) hx2
 obtain ⟨g,h0,s,t,gh,st⟩:=neutral_last_variable_pair q (Y 3) hy3p hy3m
 let B:Fin 4→Fin 6→ℤ:=fun j=>![η j,ξ j,1,0,jx j,jy j]
 let L:Fin 8→ℤ:=![a,b,c,f,g,h0,s,t]
 let w:=patchProject raw B L
 let d:=lower (fun _=>1) w (q:ℤ) x y z
 have Hraw (j:Fin 4):w (iRead j)=η j ∧ w (iNext j)=ξ j ∧ w (cRead j)=1 ∧ w (cNext j)=0 ∧ w (rxRead j)=jx j ∧ w (ryRead j)=jy j:=by
  simpa [w,B] using patchProject_reads raw B L j
 have Hi (j:Fin 4):d (iRead j)=1:=by
  change lower (fun _=>1) w (q:ℤ) x y z (iRead j)=1
  rw [lower_i, (Hraw j).1,(Hraw j).2.1]
  change η j*((band j:ℤ)*z j)+ξ j*(q:ℤ)=1
  exact (h j).1
 have Hc (j:Fin 4):d (cRead j)=1:=by change lower (fun _=>1) w (q:ℤ) x y z (cRead j)=1;rw [lower_c,(Hraw j).2.2.1,(Hraw j).2.2.2.1,zero_mul,add_zero]
 have Hnx (j:Fin 4):(projective d w (q:ℤ) j (pConst (x j)) (pConst (y j)) (pConst (z j)) (pConst (e j))).1.num=X j:=by
  change (projectXY d w (q:ℤ) j (pConst (z j)) (pConst (x j)) false).1.num=X j
  simp only [project_num,Bool.false_eq_true,if_false,(Hraw j).2.2.1,(Hraw j).1,(Hraw j).2.2.2.2.1,Hi,one_mul,mul_one]
  exact (h j).2.1
 have Hny (j:Fin 4):(projective d w (q:ℤ) j (pConst (x j)) (pConst (y j)) (pConst (z j)) (pConst (e j))).2.1.num=Y j:=by
  change (projectXY d w (q:ℤ) j (pConst (z j)) (pConst (y j)) true).1.num=Y j
  simp only [project_num,if_true,(Hraw j).2.2.1,(Hraw j).1,(Hraw j).2.2.2.2.2,Hi,one_mul,mul_one]
  exact (h j).2.2
 have Ha:w 167=a:=patchProject_late raw B L 0
 have Hb:w 168=b:=patchProject_late raw B L 1
 have Hcc:w 169=c:=patchProject_late raw B L 2
 have Hf:w 170=f:=patchProject_late raw B L 3
 have Hg:w 171=g:=patchProject_late raw B L 4
 have Hh:w 172=h0:=patchProject_late raw B L 5
 have Hs:w 173=s:=patchProject_late raw B L 6
 have Ht:w 174=t:=patchProject_late raw B L 7
 obtain ⟨D1,D2,D3,D4⟩:=lower_late (fun _=>1) w (q:ℤ) x y z e
 change d 167=w 167*(projective d w (q:ℤ) 1 (pConst (x 1)) (pConst (y 1)) (pConst (z 1)) (pConst (e 1))).2.1.num+w 168*(q:ℤ) at D1
 change d 169=w 169*(projective d w (q:ℤ) 2 (pConst (x 2)) (pConst (y 2)) (pConst (z 2)) (pConst (e 2))).1.num+w 170*(q:ℤ) at D2
 change d 171=w 171*(pAdd d (projective d w (q:ℤ) 3 (pConst (x 3)) (pConst (y 3)) (pConst (z 3)) (pConst (e 3))).2.1 (pConst 2)).num+w 172*(q:ℤ) at D3
 change d 173=w 173*(D6PhysicalMovingInputs.f3Value d w (q:ℤ) (projective d w (q:ℤ) 3 (pConst (x 3)) (pConst (y 3)) (pConst (z 3)) (pConst (e 3))).2.1).num+w 174*(q:ℤ) at D4
 have H167:d 167=1:=by rw [D1,Ha,Hb,Hny];exact hab
 have H169:d 169=1:=by rw [D2,Hcc,Hf,Hnx];exact hcf
 have H171:d 171=1:=by
  rw [D3,Hg,Hh]
  change g*(pAdd d (projectXY d w (q:ℤ) 3 (pConst (z 3)) (pConst (y 3)) true).1 (pConst 2)).num+h0*(q:ℤ)=1
  rw [y_plus_two_num,(Hraw 3).2.2.1,(Hraw 3).1,(Hraw 3).2.2.2.2.2,Hc,Hi,one_mul,mul_one,mul_one]
  rw [ (h 3).2.2]
  exact gh
 have H173:d 173=1:=by
  rw [D4,Hs,Ht]
  change s*(D6PhysicalMovingInputs.f3Value d w (q:ℤ) (projectXY d w (q:ℤ) 3 (pConst (z 3)) (pConst (y 3)) true).1).num+t*(q:ℤ)=1
  rw [f3_num,H171,Hg,Hc,Hi,one_mul,mul_one]
  exact st
 exact ⟨w,fun k hk=>patchProject_low raw B L k hk,fun j=>⟨Hi j,Hc j,Hnx j,Hny j⟩,H167,H169,H171,H173⟩
#print axioms actual_projective_neutral_assembly
end RR1296D4B2ActualProjectiveNeutralAssembly



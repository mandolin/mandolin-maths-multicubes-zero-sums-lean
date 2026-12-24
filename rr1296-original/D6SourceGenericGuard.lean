import D6SourceFullBankPoly
import D6CleanGenericGuard
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6ActualNeutral AtlasD6ActualLowerSession AtlasD6ActualLowerProduct AtlasD6ActualLowerBank AtlasD6ActualStartupSession AtlasD6ActualStartupValues AtlasD6ActualLateSimpleRoots AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6DenseSpecialization D6Tag1ActualCRT
noncomputable section
lemma sourceNeutral_roots:∀j:Fin 364,sourceD (sourceFullBase (fun _=>1) neutral) neutral j=1:=by
 intro j
 simp only [sourceD,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,sourceBaseAllSupport,sourceFullBase,sourceBase215,sourceBase228,lateBase]
 simp only [q_neutral,ctrXi,ctrEta,rawQ,neutral]
 norm_num
 norm_num [a171,rawQ,neutral]
def sourceBank:Fin 364→PP:=sourceFullBankP (fun _=>1)
def sourceGuard:PP:=pQ364 * ∏ j:Fin 364,sourceBank j
lemma evalSourceBank (v:Fin 364→ℤ)(j:Fin 364):ev v (sourceBank j)=sourceD (sourceFullBase (fun _=>1) v) v j:=by
 have h:=congrFun (evalSourceFullBank v (fun _=>1)) j
 have h1:(ev v∘(fun _:Fin 364=>(1:PP)))=(fun _:Fin 364=>(1:ℚ)):=funext (fun _=>map_one (ev v))
 rw [h1] at h
 exact h
lemma evalSourceNeutral:ev neutral sourceGuard=1:=by
 simp only [sourceGuard,map_mul,evalq,q_neutral,map_prod,evalSourceBank,sourceNeutral_roots,Finset.prod_const_one,one_mul]
theorem sourceGuard_ne_zero:sourceGuard≠0:=by
 intro h
 have ht:=evalSourceNeutral
 rw [h,map_zero] at ht
 norm_num at ht
theorem allSourceRoots_of_guard (v:Fin 364→ℤ)(h:ev v sourceGuard≠0):
 (q v≠0) ∧ ∀j,sourceD (sourceFullBase (fun _=>1) v) v j≠0:=by
 simp only [sourceGuard,map_mul,evalq,map_prod,evalSourceBank,mul_ne_zero_iff] at h
 exact ⟨h.1,fun j hj=>h.2 (Finset.prod_eq_zero (Finset.mem_univ j) hj)⟩
theorem sourceSpecialize (p:PP)(H:∀v:Fin 364→ℤ,q v≠0→(∀j,sourceD (sourceFullBase (fun _=>1) v) v j≠0)→ev v p=0):p=0:=by
 apply guard_grid_zero p sourceGuard sourceGuard_ne_zero
 intro v hv
 exact H v (allSourceRoots_of_guard v hv).1 (allSourceRoots_of_guard v hv).2
#print axioms sourceGuard_ne_zero
#print axioms sourceSpecialize
end
end AtlasD6SourceCell

import D6GammaSplitNoGuardChain
namespace AtlasD6GammaSplitAllField
open AtlasD6GammaSplitSource AtlasD6GammaSplitNoGuardChain AtlasD6GammaRawFirst
variable {K:Type*}[Field K][CharZero K]
lemma zero_ends (R B G T U:K):rawFirst 0 R B G T U 0=0:=by
 funext i
 simp [rawFirst,polar,cross,Fin.sum_univ_succ]
theorem actual_split_all_field (s H0 x j b c:K)(hx:x^3=2*(s^6-H0^6)):
 rawFirst (rawSource s H0 x j b c 0) (rawSource s H0 x j b c 1) (rawSource s H0 x j b c 2) (rawSource s H0 x j b c 3) (rawSource s H0 x j b c 4) (rawSource s H0 x j b c 5) (rawSource s H0 x j b c 6)=0:=by
 by_cases hH: H0=0
 · have hHB:HB s H0 x j b c=0:=by simp [HB,W,hH]
   have h0:rawSource s H0 x j b c 0=0:=by change H0*HB s H0 x j b c=0;rw [hHB,mul_zero]
   have h6:rawSource s H0 x j b c 6=0:=by change HB s H0 x j b c*s=0;rw [hHB,zero_mul]
   rw [h0,h6];apply zero_ends
 by_cases hs:sig s H0 j=0
 · have hs':s*j=0:=by simpa [sig,div_eq_zero_iff,hH] using hs
   have hHB:HB s H0 x j b c=0:=by unfold HB;rw [show 8*s*j=8*(s*j) by ring,hs'];simp
   have h0:rawSource s H0 x j b c 0=0:=by change H0*HB s H0 x j b c=0;rw [hHB,mul_zero]
   have h6:rawSource s H0 x j b c 6=0:=by change HB s H0 x j b c*s=0;rw [hHB,zero_mul]
   rw [h0,h6];apply zero_ends
 by_cases hD:DD H0 x j b c=0
 · have hHB:HB s H0 x j b c=0:=by simp [HB,hD]
   have h0:rawSource s H0 x j b c 0=0:=by change H0*HB s H0 x j b c=0;rw [hHB,mul_zero]
   have h6:rawSource s H0 x j b c 6=0:=by change HB s H0 x j b c*s=0;rw [hHB,zero_mul]
   rw [h0,h6];apply zero_ends
 exact actual_split_noguard _ _ _ _ _ _ hx hH hs hD
#print axioms actual_split_all_field
end AtlasD6GammaSplitAllField
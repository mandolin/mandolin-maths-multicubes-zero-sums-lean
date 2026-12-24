import RR1296D4B2ActualNeutralClear
namespace RR1296D4B2ActualNeutralWitness
lemma neutral_inverse (q:ℕ)[Fact q.Prime](a:ℤ)(ha:(a:ZMod q)≠0):∃ η ξ:ℤ,η*a+ξ*(q:ℤ)=1 := by
 have hu:IsUnit (a:ZMod q):=isUnit_iff_ne_zero.mpr ha
 have hc:= (ZMod.coe_int_isUnit_iff_isCoprime a q).mp hu
 obtain ⟨η,ξ,h⟩:=hc.symm
 exact ⟨η,ξ,h⟩
lemma neutral_center (q:ℕ)(a b:ℤ)(h:(a:ZMod q)=(b:ZMod q)):∃ j:ℤ,a+(q:ℤ)*j=b:=by
 have H:((b-a:ℤ):ZMod q)=0:=by push_cast;rw [h];ring
 obtain ⟨j,hj⟩:=(CharP.intCast_eq_zero_iff (ZMod q) q _).mp H
 exact ⟨j,by linear_combination -hj⟩
lemma neutral_inverse_residue (q:ℕ)[Fact q.Prime](a η ξ:ℤ)(h:η*a+ξ*(q:ℤ)=1): (η:ZMod q)*(a:ZMod q)=1 := by
 have H:=congrArg (fun x:ℤ=>(x:ZMod q)) h
 simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,add_zero,Int.cast_one] using H
lemma neutral_projective_witness (q:ℕ)[Fact q.Prime](x y z k X Y:ℤ)(hz:((k*z:ℤ):ZMod q)≠0)
 (hX:(X:ZMod q)*((k*z:ℤ):ZMod q)=(x:ZMod q))(hY:(Y:ZMod q)*((k*z:ℤ):ZMod q)=(y:ZMod q)):
 ∃ η ξ jx jy:ℤ,η*(k*z)+ξ*(q:ℤ)=1 ∧ η*x+(q:ℤ)*jx=X ∧ η*y+(q:ℤ)*jy=Y:=by
 obtain ⟨η,ξ,h⟩:=neutral_inverse q (k*z) hz
 have H:=neutral_inverse_residue q (k*z) η ξ h
 have HX:((η*x:ℤ):ZMod q)=(X:ZMod q):=by push_cast;rw [←hX];linear_combination (X:ZMod q)*H
 have HY:((η*y:ℤ):ZMod q)=(Y:ZMod q):=by push_cast;rw [←hY];linear_combination (Y:ZMod q)*H
 obtain ⟨jx,hjx⟩:=neutral_center q (η*x) X HX
 obtain ⟨jy,hjy⟩:=neutral_center q (η*y) Y HY
 exact ⟨η,ξ,jx,jy,h,hjx,hjy⟩
lemma neutral_last_variable_pair (q:ℕ)[Fact q.Prime](y:ℤ)(hp:((y+2:ℤ):ZMod q)≠0)(hm:((y-2:ℤ):ZMod q)≠0):
 ∃ a b c d:ℤ,a*(y+2)+b*(q:ℤ)=1 ∧ c*(1-4*a)+d*(q:ℤ)=1:=by
 obtain ⟨a,b,hab⟩:=neutral_inverse q (y+2) hp
 have H:=neutral_inverse_residue q (y+2) a b hab
 have G:((1-4*a:ℤ):ZMod q)≠0:=by
  intro hc
  have E:=congrArg (fun z:ZMod q=>z*((y+2:ℤ):ZMod q)) hc
  rw [zero_mul] at E
  have E2:((y-2:ℤ):ZMod q)=0:=by push_cast at H E ⊢;linear_combination E+4*H
  exact hm E2
 obtain ⟨c,d,hcd⟩:=neutral_inverse q (1-4*a) G
 exact ⟨a,b,c,d,hab,hcd⟩
#print axioms neutral_projective_witness
#print axioms neutral_last_variable_pair
end RR1296D4B2ActualNeutralWitness

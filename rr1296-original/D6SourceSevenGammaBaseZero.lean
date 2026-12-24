import D6SourceSevenGammaNorm
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
theorem gamma_base_zero (U V j α A B E K a b e x y z:R)
 (hV:V≠0)(hj:j≠0)(hUV:U*V= -j^2)
 (hp0:V*a+j*x= -K*α*A)(hp1:V*b+j*y=K*(A-α*B))(hp2:V*e+j*z=K*B)
 (hq0:V*a-j*x=(K*E)*α^2)(hq1:V*b-j*y=(K*E)*α)(hq2:V*e-j*z=K*E):
 let d:=4*α^3
 seedR U V d a b e x y z=0 ∧ seedI U V d a b e x y z=0 ∧ seedJ U V d a b e x y z=0 ∧
 (V*psi d x y z a b e-j*N d x y z)=0:=by
 dsimp only
 let d:=4*α^3
 let r:=seedR U V d a b e x y z
 let i:=seedI U V d a b e x y z
 let Z:=seedJ U V d a b e x y z
 let q:=V*psi d x y z a b e-j*N d x y z
 have hzero:U*V+j^2=0:=by rw [hUV];ring
 have hp: V^2*r+V*j*i=0:=by
   have hN:N d (V*a+j*x) (V*b+j*y) (V*e+j*z)=0:=by rw [hp0,hp1,hp2]; exact gammaNormLinear α A B K
   rw [gammaNormPlus U V j,hzero,zero_mul,add_zero] at hN
   exact hN
 have hq:V^2*r-V*j*i=0:=by
   have hN:N d (V*a-j*x) (V*b-j*y) (V*e-j*z)=0:=by rw [hq0,hq1,hq2]; exact gammaNormRank1 α (K*E)
   rw [gammaNormMinus U V j,hzero,zero_mul,add_zero] at hN
   exact hN
 have hr0:2*V^2*r=0:=by linear_combination hp+hq
 have h2:(2:R)≠0:=by norm_num
 have hr:r=0:=(mul_eq_zero.mp hr0).resolve_left (mul_ne_zero h2 (pow_ne_zero _ hV))
 have hi:i=0:=by
   rw [hr,mul_zero,zero_add] at hp
   exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hV hj)
 have hJ:Z=0:=by
   have hh:=gamma_J_pm U V j d a b e x y z hUV
   rw [hp0,hp1,hp2,hq0,hq1,hq2] at hh
   have hz:V*Z=0:=by
     dsimp only [d] at hh
     linear_combination hh
   exact (mul_eq_zero.mp hz).resolve_left hV
 have hQ:q=0:=by
   have hψ:psi d (V*a-j*x) (V*b-j*y) (V*e-j*z) x y z=0:=by
     rw [hq0,hq1,hq2]
     exact gammaPsiRank1 α (K*E) x y z
   rw [gammaPsiMinus U V j,hzero,zero_mul,add_zero] at hψ
   change V*i-2*j*q=0 at hψ
   rw [hi,mul_zero,zero_sub,neg_eq_zero] at hψ
   exact (mul_eq_zero.mp hψ).resolve_left (mul_ne_zero h2 hj)
 exact ⟨hr,hi,hJ,hQ⟩
#print axioms gamma_base_zero
end AtlasD6SevenActual

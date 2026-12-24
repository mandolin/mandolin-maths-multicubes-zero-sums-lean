import D5CayleyEval
namespace D5CayleyTarget
variable {K:Type*}[Field K]

/-- On a nonzero norm fiber, actual scalar Cayley sends the original
    pair to a prescribed pair whenever the plus ratio is not -1. -/
theorem cayley_target (A j r s r' s':K)(h2:(2:K)≠0)(hj:j^2= -A)(hj0:j≠0)
    (hn:r^2+A*s^2=r'^2+A*s'^2)(hb:r^2+A*s^2≠0)
    (hplus:r'+j*s'+(r+j*s)≠0):
    ∃ L:K,1+A*L^2≠0 ∧
      (1-A*L^2)*r-2*A*L*s=(1+A*L^2)*r' ∧
      (1-A*L^2)*s+2*L*r=(1+A*L^2)*s':=by
  let u:=r+j*s
  let v:=r-j*s
  let u':=r'+j*s'
  let v':=r'-j*s'
  have hUV:u*v=r^2+A*s^2:=by unfold u v;linear_combination -s^2*hj
  have hUV':u'*v'=r^2+A*s^2:=by unfold u' v';linear_combination -s'^2*hj-hn
  have hu:u≠0:=by intro H;rw [H,zero_mul] at hUV;exact hb hUV.symm
  have hu':u'≠0:=by intro H;rw [H,zero_mul] at hUV';exact hb hUV'.symm
  have hsum:u'+u≠0:=hplus
  let L:=(u'-u)/(j*(u'+u))
  have Hp:1+j*L=2*u'/(u'+u):=by unfold L;field_simp;ring
  have Hm:1-j*L=2*u/(u'+u):=by unfold L;field_simp;ring
  have hP:1+j*L≠0:=by rw [Hp]; exact div_ne_zero (mul_ne_zero h2 hu') hsum
  have hM:1-j*L≠0:=by rw [Hm]; exact div_ne_zero (mul_ne_zero h2 hu) hsum
  let D:=1+A*L^2
  let R:=(1-A*L^2)*r-2*A*L*s
  let S:=(1-A*L^2)*s+2*L*r
  have HD:D=(1+j*L)*(1-j*L):=by unfold D;linear_combination L^2*hj
  have hd:D≠0:=by rw [HD];exact mul_ne_zero hP hM
  have Hplus:(1+j*L)*u=(1-j*L)*u':=by rw [Hp,Hm];ring
  have Hminus:(1-j*L)*v=(1+j*L)*v':=by
    apply mul_left_cancel₀ (mul_ne_zero hu hu')
    linear_combination u'* (1-j*L)*hUV-u*(1+j*L)*hUV'
      -(r^2+A*s^2)*Hplus
  have HRp:R+j*S=(1+j*L)^2*u:=by unfold R S u;linear_combination -(L^2*r+j*L^2*s+2*L*s)*hj
  have HRm:R-j*S=(1-j*L)^2*v:=by unfold R S v;linear_combination -(L^2*r-j*L^2*s+2*L*s)*hj
  have HP':R+j*S=D*u':=by rw [HRp,HD];linear_combination (1+j*L)*Hplus
  have HM':R-j*S=D*v':=by rw [HRm,HD];linear_combination (1-j*L)*Hminus
  refine ⟨L,hd,?_,?_⟩
  · change R=D*r'
    apply mul_left_cancel₀ h2
    change R+j*S=D*(r'+j*s') at HP'
    change R-j*S=D*(r'-j*s') at HM'
    linear_combination HP'+HM'
  · change S=D*s'
    apply mul_left_cancel₀ (mul_ne_zero h2 hj0)
    change R+j*S=D*(r'+j*s') at HP'
    change R-j*S=D*(r'-j*s') at HM'
    linear_combination HP'-HM'

#print axioms cayley_target
end D5CayleyTarget

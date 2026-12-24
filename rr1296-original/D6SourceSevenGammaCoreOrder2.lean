import D6SourceSevenGammaBaseZero
import D6SourceSevenGammaRank1Order2
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
theorem gamma_core_order2 (U V j t h D d a b e x y z:R[X])(α K A B E:R)
 (hV:V.eval 0≠0)(hj:j.eval 0≠0)
 (hUV:(U*V+j^2).eval 0=0)(ht:t.eval 0=j.eval 0*h.eval 0)
 (hd:d.eval 0=4*α^3)
 (hp0:(V*a+j*x).eval 0= -K*α*A)(hp1:(V*b+j*y).eval 0=K*(A-α*B))(hp2:(V*e+j*z).eval 0=K*B)
 (hq0:(V*a-j*x).eval 0=(K*E)*α^2)(hq1:(V*b-j*y).eval 0=(K*E)*α)(hq2:(V*e-j*z).eval 0=K*E)
 (k:Fin 5):
 X^2∣coreSeed U V t h D (t*t+U*V*h*h)
   (seedR U V d a b e x y z) (seedI U V d a b e x y z) (seedJ U V d a b e x y z) k:=by
 let r:=seedR U V d a b e x y z
 let i:=seedI U V d a b e x y z
 let J:=seedJ U V d a b e x y z
 let q:=V*psi d x y z a b e-j*N d x y z
 let M:=t*t+U*V*h*h
 have huv:U.eval 0*V.eval 0= -(j.eval 0)^2:=by
   simp at hUV
   linear_combination hUV
 have hb:=gamma_base_zero (U.eval 0) (V.eval 0) (j.eval 0) α A B E K
    (a.eval 0) (b.eval 0) (e.eval 0) (x.eval 0) (y.eval 0) (z.eval 0)
    hV hj huv (by simpa using hp0) (by simpa using hp1) (by simpa using hp2)
    (by simpa using hq0) (by simpa using hq1) (by simpa using hq2)
 dsimp only at hb
 have hr:r.eval 0=0:=by simpa [r,seedR,N,psi,hd] using hb.1
 have hi:i.eval 0=0:=by simpa [i,seedI,N,psi,hd] using hb.2.1
 have hJ:J.eval 0=0:=by simpa [J,seedJ,hd] using hb.2.2.1
 have hq:q.eval 0=0:=by simpa [q,N,psi,hd] using hb.2.2.2
 have hm:M.eval 0=0:=by
   simp [M,ht]
   linear_combination (h.eval 0)^2*huv
 have hN:=gamma_rank1_order2 α (K*E) d (V*a-j*x) (V*b-j*y) (V*e-j*z) hd hq0 hq1 hq2
 have hN1:= (Polynomial.X_pow_dvd_iff.mp hN) 1 (by decide)
 rw [coeff_one_deriv,gammaNormMinus U V j] at hN1
 change ((V^2*r-V*j*i+(U*V+j^2)*q).derivative.eval 0)=0 at hN1
 simp [derivative_mul,derivative_pow,hr,hi,hq,hUV] at hN1
 have hh:V.eval 0*(V.eval 0*r.derivative.eval 0-j.eval 0*i.derivative.eval 0)=0:=by
   linear_combination hN1
 have hri:V.eval 0*r.derivative.eval 0-j.eval 0*i.derivative.eval 0=0:=(mul_eq_zero.mp hh).resolve_left hV
 have hx:(i*t-V*r*h).derivative.eval 0=0:=by
   simp [derivative_mul,hr,hi,ht]
   linear_combination -(h.eval 0)*hri
 have hy:(r*t+U*i*h).derivative.eval 0=0:=by
   simp [derivative_mul,hr,hi,ht]
   apply (mul_eq_zero.mp (show V.eval 0* (r.derivative.eval 0*(j.eval 0*h.eval 0)+ U.eval 0*i.derivative.eval 0*h.eval 0)=0 by
     linear_combination (j.eval 0*h.eval 0)*hri+(i.derivative.eval 0*h.eval 0)*huv)).resolve_left hV
 simp [derivative_mul,hr,hi] at hx hy
 change X^2∣coreSeed U V t h D M r i J k
 rw [Polynomial.X_pow_dvd_iff]
 intro n hn
 have hn':n=0∨n=1:=by omega
 rcases hn' with rfl|rfl
 · rw [Polynomial.coeff_zero_eq_eval_zero]
   fin_cases k <;> simp [coreSeed,hm,hr,hi,hJ]
 · rw [coeff_one_deriv]
   fin_cases k <;> simp [coreSeed,derivative_mul,derivative_pow,hm,hr,hi,hJ,hx,hy]
#print axioms gamma_core_order2
end AtlasD6SevenActual


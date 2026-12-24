import RR1296D4B2ActualGammaIdempotentWitness
import Mathlib.Data.ZMod.Basic
namespace RR1296D4B2ActualScalarEll
variable {S T : Type*} [CommRing S] [CommRing T]
def rho (bar : S) (phi : S→+ℤ) : S→+ℤ where
  toFun z := phi (bar*z)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]
theorem actual_rho_kills_principal (r : ℕ) (x bar : S) (phi : S→+ℤ) (hx : bar*x=(r:S)) (z : S) :
    rho bar phi (x*z)=(r:ℤ)*phi z := by
  change phi (bar*(x*z))=_
  rw [←mul_assoc,hx,←nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
theorem actual_rho_kernel_factor (r:ℕ) [NeZero r] (x bar : S) (phi : S→+ℤ) (hx : bar*x=(r:S))
    (eval : S→+*ZMod r) (hker : ∀ z,eval z=0→∃ y,z=x*y) (h1 : rho bar phi 1=1) (z : S) :
    (rho bar phi z : ZMod r)=eval z := by
  let a : ℤ := (eval z).val
  have ha : (a:ZMod r)=eval z := by simp [a,ZMod.natCast_zmod_val]
  have H : eval (z-(a:S))=0 := by simp [ha]
  obtain ⟨y,hy⟩ := hker _ H
  have E : rho bar phi (z-(a:S))=(r:ℤ)*phi y := hy ▸ actual_rho_kills_principal r x bar phi hx y
  have E1 : rho bar phi (a:S)=a := by
    rw [←zsmul_one,map_zsmul,h1,zsmul_eq_mul,mul_one]
    simp
  rw [map_sub,E1] at E
  have F := congrArg (fun t : ℤ => (t:ZMod r)) E
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,sub_eq_zero] at F
  exact F.trans ha
theorem actual_scalar_ell_witness (r:ℕ) [NeZero r] (x bar : S) (phi : S→+ℤ) (hx : bar*x=(r:S))
    (eval : S→+*ZMod r) (hker : ∀ z,eval z=0→∃ y,z=x*y) (h1 : rho bar phi 1=1)
    (lowerEval : T→+*S) (beta : T) (hbeta : eval (lowerEval beta)=0) :
    ∃ l : ℤ,rho bar phi (lowerEval beta)=(r:ℤ)*l := by
  have EH := actual_rho_kernel_factor r x bar phi hx eval hker h1 (lowerEval beta)
  rw [hbeta,ZMod.intCast_zmod_eq_zero_iff_dvd] at EH
  exact EH
#print axioms actual_rho_kills_principal
#print axioms actual_rho_kernel_factor
#print axioms actual_scalar_ell_witness
end RR1296D4B2ActualScalarEll


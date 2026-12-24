import RR1296D4B2OldRowsPhysicalMatrix
import PinnedD3ShapeExtract
namespace RR1296D4B2OldQuarticSourcePolys
open Polynomial GammaActualAllFixedNat GammaActualG7G8 GammaActualQuarticChartFixed
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1500000
noncomputable def cD (u:K)(r:Bool):K[X]:=
 let m:K:=if r then -1 else 1
 X^4+C (m^3*(u+u^2))*X^3+
    C (m^2*(2+u+u^2/2))*X^2+C (m*(1+u+u^2/2))*X+C (u^2/2)
noncomputable def cZ (u:K)(r:Bool):K[X]:=
 let m:K:=if r then -1 else 1
 C (-1-u/2-u^2/2)+C (m*(-2-3*u/2-u^2))*X+
 C (m^2*(-1-3*u/2-u^2))*X^2+C (m^3*(-1-u^2/2))*X^3
lemma oldD_source (u:K)(r:Bool):oldD (masterQuarticD u r)=cD u r:=by
 have h16:C (1/16:K)*16=1:=by
  change C (1/16:K)*C (16:K)=C 1
  rw [←C_mul];norm_num
 have hhalf:C (1/2:K)=C (1/16:K)*8:=by
  change C (1/2:K)=C (1/16:K)*C 8
  rw [←C_mul];norm_num
 cases r <;> simp [oldD,masterQuarticD,cD,D,reflectX]
 all_goals
  simp only [map_add,map_mul,map_pow,map_neg,map_ofNat,div_eq_mul_inv]
  ring_nf
 all_goals rw [hhalf]
 · linear_combination h16*(C u*X+C u*X^2+C u*X^3+C u^2*X^3+X+2*X^2+X^4)
 · linear_combination h16*(-(C u*X)+C u*X^2-C u*X^3-C u^2*X^3-X+2*X^2+X^4)
lemma oldZ_source (u:K)(r:Bool):oldZ (masterQuarticZ u r)=cZ u r:=by
 have h32:C (1/32:K)*32=1:=by
  change C (1/32:K)*C (32:K)=C 1
  rw [←C_mul];norm_num
 have hhalf:C (1/2:K)=C (1/32:K)*16:=by
  change C (1/2:K)=C (1/32:K)*C 16
  rw [←C_mul];norm_num
 cases r <;> simp [oldZ,masterQuarticZ,cZ,Z,reflectX]
 all_goals
  simp only [map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat,div_eq_mul_inv]
  ring_nf
 all_goals rw [hhalf]
 · linear_combination h32*(-1-C u^2*X-C u^2*X^2-2*X-X^2-X^3)
 · linear_combination h32*(-1+C u^2*X-C u^2*X^2+2*X-X^2+X^3)
#print axioms oldD_source
#print axioms oldZ_source
end RR1296D4B2OldQuarticSourcePolys


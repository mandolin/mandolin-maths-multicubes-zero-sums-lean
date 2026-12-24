import D5AtlasRawBetaIFT
import D5GlobalEtaSameTarget
namespace D5AtlasRawPhaseIFT
open QuadraticAlgebra D5SixNormBridge
variable {K:Type*}[Field K]
/-- A continuous Hilbert90 phase choice through an ARBITRARY given
base lambda, rather than the chart 1+rho which may vanish at rho=-1. -/
def adjusted (A:K)(N H L0:Q A):Q A:=
  (L0+H*star L0*star N*QuadraticAlgebra.C (QuadraticAlgebra.norm N)⁻¹)*QuadraticAlgebra.C (2:K)⁻¹
theorem norm_mul_star (A:K)(q:Q A):q*star q=QuadraticAlgebra.C (QuadraticAlgebra.norm q):=by
  ext <;> simp [QuadraticAlgebra.norm_def,re_mul,im_mul,re_star,im_star] <;> ring
theorem star_C (A c:K):star (QuadraticAlgebra.C c:Q A)=QuadraticAlgebra.C c:=by
  ext <;> simp [re_star,im_star]
theorem C_inv_norm (A:K)(N:Q A)(hn:QuadraticAlgebra.norm N≠0):
    QuadraticAlgebra.C (QuadraticAlgebra.norm N) * (QuadraticAlgebra.C (QuadraticAlgebra.norm N)⁻¹:Q A)=1:=by
  ext <;> simp [re_mul,im_mul,hn]
theorem adjusted_phase (A:K)(N H L0:Q A)(hn:QuadraticAlgebra.norm N≠0)
    (hNorm:QuadraticAlgebra.norm H=QuadraticAlgebra.norm N):
    N*adjusted A N H L0=H*star (adjusted A N H L0):=by
  let c:Q A:=QuadraticAlgebra.C (QuadraticAlgebra.norm N)⁻¹
  let t:Q A:=QuadraticAlgebra.C (2:K)⁻¹
  have hNc:N*star N*c=1:=by rw [norm_mul_star,C_inv_norm A N hn]
  have hHc:H*star H*c=1:=by rw [norm_mul_star,hNorm,C_inv_norm A N hn]
  have E:(adjusted A N H L0)= (L0+H*star L0*star N*c)*t:=rfl
  rw [E,star_mul,star_add,star_mul,star_mul,star_mul,star_star,star_star]
  change N*((L0+H*star L0*star N*c)*t)=H*(star t*(star L0+star c*(N*(L0*star H))))
  have hc:star c=c:=star_C A _
  have ht:star t=t:=star_C A _
  rw [hc,ht]
  calc
    _=(N*L0+H*star L0*(N*star N*c))*t:=by ring
    _=(N*L0+H*star L0)*t:=by rw [hNc,mul_one]
    _=(H*star L0+N*L0*(H*star H*c))*t:=by rw [hHc,mul_one,add_comm]
    _=_:=by ring
theorem adjusted_base (A:K)(N H L0:Q A)(hn:QuadraticAlgebra.norm N≠0)(h2:(2:K)≠0)
    (hBase:N*L0=H*star L0):adjusted A N H L0=L0:=by
  let c:Q A:=QuadraticAlgebra.C (QuadraticAlgebra.norm N)⁻¹
  have hNc:N*star N*c=1:=by rw [norm_mul_star,C_inv_norm A N hn]
  unfold adjusted
  rw [←hBase]
  have E:(N*L0*star N*c)=L0:=by calc
    _=L0*(N*star N*c):=by ring
    _=L0:=by rw [hNc,mul_one]
  change (L0+(N*L0*star N*c))*QuadraticAlgebra.C (2:K)⁻¹=L0
  rw [E]
  have hT:(QuadraticAlgebra.C (2:K):Q A)*QuadraticAlgebra.C (2:K)⁻¹=1:=by ext <;> simp [re_mul,im_mul,h2]
  have hTwo:(QuadraticAlgebra.C (2:K):Q A)=1+1:=by ext <;> simp [←one_add_one_eq_two]
  rw [hTwo] at hT
  calc
    _=L0*((1+1)*QuadraticAlgebra.C (2:K)⁻¹):=by ring
    _=L0:=by rw [hT,mul_one]
#print axioms norm_mul_star
#print axioms C_inv_norm
#print axioms adjusted_phase
#print axioms adjusted_base
end D5AtlasRawPhaseIFT



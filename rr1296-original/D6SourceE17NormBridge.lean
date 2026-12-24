import D6SourceE17Kernel
set_option linter.all false
namespace AtlasD6E17
variable {R:Type*}[CommRing R]
def gamma0 (β:C3 R)(DB z:R):C3 R:=scale (9*DB*z*z) (mul sU (mul (adj β) (adj β)))
def n1 (β:C3 R)(DB z q:R)(V:C3 R):R:=
 3*(mul (adj (gamma0 β DB z)) V).1+3*q*(mul (adj V) (gamma0 β DB z)).1+q*q*norm V
def r0 (β:C3 R)(DB z:R):R:=81*DB*DB*(norm β)*(norm β)*z^3
def dd (β:C3 R)(DB z q:R)(V:C3 R):R:=r0 β DB z*r0 β DB z+q*DB*n1 β DB z q V
def astar (β:C3 R)(DB z q s t:R):R:=81*DB*(norm β)*(norm β)*z*z+3*DB*(q*s)^2+9*q*t
lemma gamma_transport (β:C3 R)(DB z:R):
 mul (mul β β) (gamma0 β DB z)=scale (9*DB*z*z*(norm β)^2) sU:=by
 rcases β with ⟨a,b,c⟩
 simp only [gamma0,mul,scale,adj,norm,sU,Prod.mk.injEq]
 constructor;ring;constructor <;> ring
lemma gamma_norm (β:C3 R)(DB z:R):
 norm (gamma0 β DB z)=6561*DB^3*(norm β)^4*z^6:=by
 unfold gamma0
 rw [norm_scale,norm_mul,norm_mul,norm_adj]
 simp only [norm,sU]
 ring
lemma D_norm (β:C3 R)(DB z q:R)(V:C3 R):
 dd β DB z q V=DB*norm (add (gamma0 β DB z) (scale q V)):=by
 rw [norm_add,gamma_norm]
 unfold dd r0 n1
 ring
theorem actual_norm_bridge (β:C3 R)(DB z q s t:R)(V:C3 R)
 (h:mul (mul β β) V=add (scale (q*s*s*DB) rU) (scale t sU)):
 (astar β DB z q s t)^3*DB=81*dd β DB z q V*(norm β)^2+432*DB^4*q^6*s^6:=by
 let U:=9*DB*z*z*(norm β)^2+q*t
 let W:=q*q*s*s*DB
 have hg:mul (mul β β) (add (gamma0 β DB z) (scale q V))=add (scale U sU) (scale W rU):=by
   rw [mul_distrib,gamma_transport,mul_scale,h]
   simp only [U,W,scale,add,rU,sU,Prod.mk.injEq]
   constructor;ring;constructor <;> ring
 have hn:=congrArg norm hg
 rw [norm_mul,norm_mul] at hn
 have hD:=D_norm β DB z q V
 have hr:=norm_RS U W
 have hA:astar β DB z q s t=9*U+3*W:=by unfold astar U W;ring
 have hR:(9*U+3*W)^3=81*norm (add (scale U sU) (scale W rU))+432*W^3:=by linear_combination -hr
 rw [hA,hD,hR]
 unfold W
 linear_combination (-81*DB)*hn
#print axioms gamma_transport
#print axioms actual_norm_bridge
end AtlasD6E17

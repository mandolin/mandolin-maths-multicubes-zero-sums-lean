import D6SourceSevenMacro
set_option linter.all false
namespace AtlasD6E17
variable {R:Type*}[CommRing R]
abbrev C3 (R:Type*):=R×R×R
def mul (v w:C3 R):C3 R:=let ⟨a,b,c⟩:=v;let ⟨x,y,z⟩:=w;(a*x+2*(b*z+c*y),a*y+b*x+2*c*z,a*z+b*y+c*x)
def adj (v:C3 R):C3 R:=let ⟨a,b,c⟩:=v;(a*a-2*b*c,2*c*c-a*b,b*b-a*c)
def norm (v:C3 R):R:=let ⟨a,b,c⟩:=v;a^3+2*b^3+4*c^3-6*a*b*c
def scale (s:R)(v:C3 R):C3 R:=(s*v.1,s*v.2.1,s*v.2.2)
def add (v w:C3 R):C3 R:=(v.1+w.1,v.2.1+w.2.1,v.2.2+w.2.2)
def rU : C3 R:=(-1,-1,1)
def sU : C3 R:=(1,-1,1)
lemma mul_assoc (u v w:C3 R):mul (mul u v) w=mul u (mul v w):=by
 rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩;rcases w with ⟨g,h,i⟩
 simp only [mul,Prod.mk.injEq];constructor;ring;constructor <;> ring
lemma mul_comm (u v:C3 R):mul u v=mul v u:=by
 rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩
 simp only [mul,Prod.mk.injEq];constructor;ring;constructor <;> ring
lemma adj_mul (u:C3 R):mul u (adj u)=(norm u,0,0):=by
 rcases u with ⟨a,b,c⟩
 simp only [mul,adj,norm,Prod.mk.injEq];constructor;ring;constructor <;> ring
lemma mul_distrib (u v w:C3 R):mul u (add v w)=add (mul u v) (mul u w):=by
 rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩;rcases w with ⟨g,h,i⟩
 simp only [mul,add,Prod.mk.injEq];constructor;ring;constructor <;> ring
lemma mul_scale (s:R)(u v:C3 R):mul u (scale s v)=scale s (mul u v):=by
 rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩
 simp only [mul,scale,Prod.mk.injEq];constructor;ring;constructor <;> ring
lemma norm_mul (u v:C3 R):norm (mul u v)=norm u*norm v:=by
 rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩
 simp only [norm,mul];ring
lemma norm_adj (u:C3 R):norm (adj u)=norm u^2:=by
 rcases u with ⟨a,b,c⟩;simp only [norm,adj];ring
lemma norm_scale (s:R)(u:C3 R):norm (scale s u)=s^3*norm u:=by
 rcases u with ⟨a,b,c⟩;simp only [norm,scale];ring
lemma norm_add (q:R)(u v:C3 R):
 norm (add u (scale q v))=norm u+q*(3*(mul (adj u) v).1+3*q*(mul (adj v) u).1+q*q*norm v):=by
 rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩
 simp only [norm,add,scale,mul,adj];ring
lemma norm_RS (u w:R):81*norm (add (scale u sU) (scale w rU))=(9*u+3*w)^3-432*w^3:=by
 simp only [norm,add,scale,sU,rU];ring
#print axioms adj_mul
#print axioms norm_mul
#print axioms norm_add
#print axioms norm_RS
end AtlasD6E17

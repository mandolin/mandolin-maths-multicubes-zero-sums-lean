import Mathlib.Tactic.Ring
namespace D6Tag1DnormActual
variable {S : Type*} [CommRing S]
def extra (ea eb delta b ns : S) := ea - delta*eb - b*b*ns
def hnext (a b τ h bar e : S) := (a-b*τ)*h + bar*e
theorem source_devW (a b τ r ns δ ea eb a2 b2 : S)
    (hδ : δ=τ*τ+r*ns) (ha : a2=a*a+r*ea) (hb : b2=b*b+r*eb) :
    a2-δ*b2 = (a-b*τ)*(a+b*τ)+r*extra ea eb δ b ns := by
  rw [ha,hb,hδ]
  unfold extra
  ring
theorem source_step (x h bar a b τ r ns δ ea eb a2 b2 : S)
    (hx : x*bar=r) (hV : a+b*τ=x*h)
    (hδ : δ=τ*τ+r*ns) (ha : a2=a*a+r*ea) (hb : b2=b*b+r*eb) :
    a2-δ*b2=x*hnext a b τ h bar (extra ea eb δ b ns) := by
  rw [source_devW a b τ r ns δ ea eb a2 b2 hδ ha hb,hV,←hx]
  unfold hnext
  ring
theorem source_init (x bar r J l c e1 γ z ρ zA eUt U : S)
    (hx : x*bar=r) (hz : z=1+e1*zA) (hc : c=γ-ρ+r*l)
    (hJ : x*J=γ*z-ρ)
    (hU : U=c^80*(c+e1*(γ*zA))+r*eUt) :
    U=x*((J+bar*l)*c^80+bar*eUt) := by
  have hab : c+e1*(γ*zA)=x*J+r*l := by
    rw [hc,hJ,hz]
    ring
  rw [hU,hab]
  generalize c^80 = cp
  rw [←hx]
  ring
#print axioms source_step
#print axioms source_init
end D6Tag1DnormActual


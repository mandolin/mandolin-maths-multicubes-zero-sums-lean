import D6SourceRootRelabel
import D6CleanPrimitiveLocality
set_option linter.all false
namespace AtlasD6SourceRootRelabel
open D6FormalActualPorts D6Tag1ActualProjective
variable {I J A:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][CommRing A]
noncomputable section
lemma unitRelabel (e:I↪J)(i:I):portRelabel e (unitPort (A:=A) i)=unitPort (e i):=by
 unfold portRelabel unitPort
 congr 1
 funext j
 by_cases h:∃k,e k=j
 · obtain ⟨k,rfl⟩:=h
   rw [denRelabel_in]
   by_cases hk:k=i <;> simp [hk,e.injective.eq_iff]
 · rw [denRelabel_out e _ j h]
   have hji:j≠e i:=fun a=>h ⟨i,a.symm⟩
   simp [hji]
theorem inverseRelabel (e:I↪J)(D:J→A)(i:I)(p:Port I A)(η ξ:A):
 (portRelabel e (physInv (D∘e) i p η ξ).1,portRelabel e (physInv (D∘e) i p η ξ).2)=physInv D (e i) (portRelabel e p) η ξ:=by
 unfold physInv
 simp only [portRelabel_mul,portRelabel_const,unitRelabel]
 have h:m D (portRelabel e p).den=m (D∘e) p.den:=monRelabel e D p.den
 rw [h]
theorem centerRelabel (e:I↪J)(D:J→A)(i:I)(p:Port I A)(q η ξ v:A):
 (portRelabel e (physCenter (D∘e) i p q η ξ v).1,portRelabel e (physCenter (D∘e) i p q η ξ v).2)=physCenter D (e i) (portRelabel e p) q η ξ v:=by
 unfold physCenter
 simp only [portRelabel_mul,portRelabel_const,unitRelabel,addRelabel,portRelabel_neg]
#print axioms inverseRelabel
#print axioms centerRelabel
end
end AtlasD6SourceRootRelabel
import RR1296D4B2ActualUpperRawLocality
import RR1296D4B2ActualNeutralClear
namespace RR1296D4B2ActualPhysicalSemantic
open Polynomial D6FormalActualPorts D6Tag1ActualCRT D6Tag1ActualUpperPorts AtlasD6ActualFinalPoly RR1296D4B2ActualNeutralClear
set_option maxHeartbeats 1000000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
abbrev PT:=Port (Fin 364) ℤ
lemma semantic_congr (raw d:Fin 364→ℤ)(q:ℤ)(D Y E D' Y' E':ℚ[X])(hm:D.Monic)(hn:D.natDegree=9)(hm':D'.Monic)(hn':D'.natDegree=9)(hD:D=D')(hY:Y=Y')(hE:E=E'):
 sameBankUpper φ d raw q 1 D Y E hm hn=sameBankUpper φ d raw q 1 D' Y' E' hm' hn':=by subst D';subst Y';subst E';rfl
lemma physical_semantic (raw:Fin 364→ℤ)(q:ℤ)(Dp:Fin 10→PT)(Yp Ep:Fin 9→PT)(D Y E:ℚ[X])
 (hld:bankPoly φ one Dp=D)(hly:bankPoly φ one Yp=Y)(hle:bankPoly φ one Ep=E)(hm:D.Monic)(hn:D.natDegree=9):
 readPhysicalUpper φ one (upperDirect one raw q Dp Yp Ep)=sameBankUpper φ one raw q 1 D Y E hm hn:=by
 have hm0:(bankPoly φ one Dp).Monic:=by rwa [hld]
 have hn0:(bankPoly φ one Dp).natDegree=9:=by rwa [hld]
 have hd:∀i:Fin 364,φ (one i)≠0:=by intro;simp
 have Hr:=physicalSameChartUpper_reads φ one raw hd q Dp Yp Ep hm0 hn0
 rw [upper_same] at Hr
 exact Hr.trans (semantic_congr raw one q _ _ _ _ _ _ hm0 hn0 hm hn hld hly hle)
lemma physical_int_translations (P:PhysicalUpper ℤ)(R:ActualUpperResult ℚ)(hR:readPhysicalUpper φ one P=R)
 (n:ℕ)(H S Z:ℤ)(hN:R.N=(n:ℚ))(h:∃ l jh js jz:ℤ,(H:ℚ)=(l:ℚ)*R.H+R.N*(jh:ℚ)∧(S:ℚ)=(l:ℚ)*R.S+R.N*(js:ℚ)∧(Z:ℚ)=(l:ℚ)^2*R.Z+R.N*(jz:ℚ)):
 P.N.num=(n:ℤ)∧∃ l jh js jz:ℤ,H=l*P.H.num+(n:ℤ)*jh∧S=l*P.S.num+(n:ℤ)*js∧Z=l^2*P.Z.num+(n:ℤ)*jz:=by
 subst R
 rw [actual_neutral_read φ one (fun _=>rfl) P] at hN h
 dsimp only at hN h
 simp only [Int.coe_castRingHom] at hN h
 have hN':P.N.num=(n:ℤ):=by exact_mod_cast hN
 obtain ⟨l,jh,js,jz,Hh,Hs,Hz⟩:=h
 rw [hN] at Hh Hs Hz
 refine ⟨hN', l,jh,js,jz,?_,?_,?_⟩
 · exact_mod_cast Hh
 · exact_mod_cast Hs
 · exact_mod_cast Hz
#print axioms physical_semantic
#print axioms physical_int_translations
end RR1296D4B2ActualPhysicalSemantic

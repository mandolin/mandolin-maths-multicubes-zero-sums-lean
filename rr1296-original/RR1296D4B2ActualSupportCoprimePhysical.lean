import RR1296D4B2ActualSupportCoprimeDet
import RR1296D4B2ActualSupportNeutralPatch
namespace RR1296D4B2ActualSupportCoprimePhysical
open Polynomial Matrix D6FormalActualPorts D6LiteralAdjMV RR1296D4B2ActualSupportCoprimeDet RR1296D4B2ActualSupportNeutralPatch
abbrev PT:=Port (Fin 364) ℤ
lemma physical_coprime_support_unit (q n:ℕ)[Fact q.Prime](D H:(ZMod q)[X]) (hD:D.Monic)(hd:D.natDegree=n+1)
 (hDe:D=pref D.coeff (n+1)+X^(n+1))(hc:IsCoprime H D)(b:ℕ→PT)(input:List PT)
 (hb:∀k,value (Int.castRingHom (ZMod q)) (fun _=>1) (b k)=D.coeff k)
 (ht:pref (value (Int.castRingHom (ZMod q)) (fun _=>1) ∘ padded input) (n+1+(input.length-(n+1)))=H):
 (((actualSupportD (fun _=>1) n b input).1.num:ℤ):ZMod q)≠0:=by
 have E:=(actual_support_ports (Int.castRingHom (ZMod q)) (fun _=>1) (fun _=>by simp) n H D hD (by rw [degree_eq_natDegree hD.ne_zero,hd];norm_cast) hDe b input hb ht).1
 have Hdet:=support_coeff_det_ne_zero n D H hD hd hc
 change value (Int.castRingHom (ZMod q)) (fun _=>1) (actualSupportD (fun _=>1) n b input).1=_ at E
 simp only [value,m,one_pow,Finset.prod_const_one,map_one,div_one] at E
 change (Int.castRingHom (ZMod q)) (actualSupportD (fun _=>1) n b input).1.num≠0
 rw [E];exact Hdet
#print axioms physical_coprime_support_unit
end RR1296D4B2ActualSupportCoprimePhysical


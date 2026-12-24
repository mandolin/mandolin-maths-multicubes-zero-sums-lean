import D6SourceSevenGammaLocalStripBinding
import D6SourceSevenGammaSlotFirstCuts
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
noncomputable local instance sgLocalExactCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
theorem sgLocalB_first (tag:Fin 16)(pos:Bool)(j:Fin 5):
 X∣sec (sgLocalL2 tag pos 0) (sgLocalWstrip tag pos 0) j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 unfold sgLocalWstrip
 rw [sgLocalFs_B,sgLocalRow8_other tag pos 0 (by decide) (by decide),sgLocalBase8_B,sgLocalL2_B]
 exact Braw_firstsec_X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sgE17B_rel j
theorem sgLocalN_first (tag:Fin 16)(pos:Bool)(j:Fin 5):
 X^3∣sec (sgLocalL2 tag pos 1) (sgLocalWstrip tag pos 1) j:=by
 rw [sgLocalL2_N,sgLocalWstrip_N]
 exact sgN_first_cut_order3 _ _ _ j
theorem sgLocaln1_second (tag:Fin 16)(pos:Bool)(j:Fin 5):
 X^3∣sec (sgLocalL1 tag pos 4) (sec (sgLocalL2 tag pos 4) (sgLocalWraw tag pos 4)) j:=by
 rw [sgLocalL1_n1,sgLocalL2_n1,sgLocalWraw_n1]
 exact sgSplit1_second_cut_order3 _ _ _ _ _ j
theorem sgLocaln0_final (tag:Fin 16)(pos:Bool)(j:Fin 5):
 X^3∣sgLocalRawTriple tag pos 5 j:=by
 unfold sgLocalRawTriple sgLocalA
 rw [sgLocalL1_n0,sgLocalL2_n0,sgLocalWraw_n0]
 exact sgSplit0_local_order3 tag _ _ _ _ _ j
theorem sgLocalGamma_seed (tag:Fin 16)(pos:Bool)(j:Fin 5):
 X^2∣sgLocalWraw tag pos 6 j:=by
 rw [sgLocalWraw_Gamma]
 exact sgGammaSeed_X2 _ j
noncomputable def sgLocalFirstQ (tag:Fin 16)(pos:Bool)(i:Fin 7)(k:Nat):Fin 5→SevenGammaR:=
 let n:=sgMods i
 sec (eval5 n (sgLocalA tag)) (sec (eval5 n (sgLocalL1 tag pos i))
  (fun j=>realJetCut k n (sec (sgLocalL2 tag pos i) (sgLocalWstrip tag pos i) j)))
noncomputable def sgLocalStripQ (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 5→SevenGammaR:=
 let n:=sgMods i
 secTriple (eval5 n (sgLocalA tag)) (eval5 n (sgLocalL1 tag pos i)) (eval5 n (sgLocalL2 tag pos i))
  (fun j=>realJetCut 0 n (sgLocalWstrip tag pos i j))
noncomputable def sgLocalSecondQ (tag:Fin 16)(pos:Bool):Fin 5→SevenGammaR:=
 let n:=sgMods 4
 sec (eval5 n (sgLocalA tag)) (fun j=>realJetCut 3 n (sec (sgLocalL1 tag pos 4) (sec (sgLocalL2 tag pos 4) (sgLocalWraw tag pos 4)) j))
noncomputable def sgLocalFinalQ (tag:Fin 16)(pos:Bool):Fin 5→SevenGammaR:=
 fun j=>realJetCut 3 (sgMods 5) (sgLocalRawTriple tag pos 5 j)
noncomputable def sgLocalGammaQ (tag:Fin 16)(pos:Bool):Fin 5→SevenGammaR:=
 let n:=sgMods 6
 secTriple (eval5 n (sgLocalA tag)) (eval5 n (sgLocalL1 tag pos 6)) (eval5 n (sgLocalL2 tag pos 6))
 (fun j=>realJetCut 2 n (sgLocalWraw tag pos 6 j))
noncomputable def sgLocalCutQ (tag:Fin 16)(pos:Bool):Fin 7→Fin 5→SevenGammaR:=
 ![sgLocalFirstQ tag pos 0 1,sgLocalFirstQ tag pos 1 3,sgLocalStripQ tag pos 2,sgLocalStripQ tag pos 3,
 sgLocalSecondQ tag pos,sgLocalFinalQ tag pos,sgLocalGammaQ tag pos]
theorem sgLocalCutQ_exact (tag:Fin 16)(pos:Bool)(i:Fin 7)(j:Fin 5):
 (sgMods i)^sevenPowers i*sgLocalCutQ tag pos i j=sgRaw5 tag pos j:=by
 rw [←sgLocalRaw_at_modulus tag pos i]
 change _=(sgLocalRawTriple tag pos i j).eval (sgMods i)
 symm
 fin_cases i
 · change (sgLocalRawTriple tag pos 0 j).eval (sgMods 0)=(sgMods 0)^28*sgLocalFirstQ tag pos 0 1 j
   unfold sgLocalRawTriple sgLocalFirstQ
   rw [sgLocalWraw_strip tag pos 0 (by decide)]
   exact local_first_cut_eval_dvd 1 _ _ _ _ _ (fun k=>by simpa only [pow_one] using sgLocalB_first tag pos k) j
 · change (sgLocalRawTriple tag pos 1 j).eval (sgMods 1)=(sgMods 1)^36*sgLocalFirstQ tag pos 1 3 j
   unfold sgLocalRawTriple sgLocalFirstQ
   rw [sgLocalWraw_strip tag pos 1 (by decide)]
   exact local_first_cut_eval_dvd 3 _ _ _ _ _ (sgLocalN_first tag pos) j
 · change (sgLocalRawTriple tag pos 2 j).eval (sgMods 2)=(sgMods 2)^24*sgLocalStripQ tag pos 2 j
   unfold sgLocalRawTriple sgLocalStripQ
   exact local_stripped_seed_eval_exact _ _ _ _ _ _ (sgLocalWraw_strip tag pos 2 (by decide)) j
 · change (sgLocalRawTriple tag pos 3 j).eval (sgMods 3)=(sgMods 3)^24*sgLocalStripQ tag pos 3 j
   unfold sgLocalRawTriple sgLocalStripQ
   exact local_stripped_seed_eval_exact _ _ _ _ _ _ (sgLocalWraw_strip tag pos 3 (by decide)) j
 · change (sgLocalRawTriple tag pos 4 j).eval (sgMods 4)=(sgMods 4)^6*sgLocalSecondQ tag pos j
   unfold sgLocalRawTriple sgLocalSecondQ
   exact local_second_cut_eval_dvd 3 _ _ _ _ _ (sgLocaln1_second tag pos) j
 · change (sgLocalRawTriple tag pos 5 j).eval (sgMods 5)=(sgMods 5)^3*sgLocalFinalQ tag pos j
   unfold sgLocalFinalQ
   exact local_final_cut_eval_exact 3 _ _ (sgLocaln0_final tag pos) j
 · change (sgLocalRawTriple tag pos 6 j).eval (sgMods 6)=(sgMods 6)^16*sgLocalGammaQ tag pos j
   unfold sgLocalRawTriple sgLocalGammaQ
   exact local_seed_cut_eval_dvd 2 _ _ _ _ _ (sgLocalGamma_seed tag pos) j
#print axioms sgLocalB_first
#print axioms sgLocalN_first
#print axioms sgLocaln1_second
#print axioms sgLocaln0_final
#print axioms sgLocalGamma_seed
#print axioms sgLocalCutQ_exact
end AtlasD6SevenActual



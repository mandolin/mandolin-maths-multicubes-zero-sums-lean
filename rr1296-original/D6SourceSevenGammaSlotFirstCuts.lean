import D6SourceSevenActualPhysicalRows
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
noncomputable local instance sgCutFirstCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
theorem sgN_first_cut_order3 (sh:Fin 8→SevenGammaR[X])(sk sl:SevenGammaR[X])(j:Fin 5):
 X^3∣sec (NlocalL2 sgNMask (sgTail 68) (sgTail 69) sk sl)
 (NstripW sgNMask (sgTail 57) (sgTail 58) (sgTail 59) (sgTail 60) (sgTail 61) (sgTail 62) (sgTail 63) (sgTail 64) (sgTail 65) (sgTail 68) (sgTail 69) sh) j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 exact Nlocal_first_sec_order3 _ _ _ _ _ _ _ _ _ _ _ _ sh sk sl N_eval_scalar_nonzero j
theorem sgSplit1_second_cut_order3 (sh:Fin 8→SevenGammaR[X])(si sj sk sl:SevenGammaR[X])(j:Fin 5):
 let W:=faceSeedRow (splitPolyRow sgLamSplit1 sgRow1 sh)
 let L1:=sourceL1 sgLamSplit1 (sgTail 88) (sgTail 89) si sj
 let L2:=sourceL2 sgLamSplit1 1 0 sk sl
 X^3∣sec L1 (sec L2 W) j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 dsimp only
 let W:=faceSeedRow (splitPolyRow sgLamSplit1 sgRow1 sh)
 let L1:=sourceL1 sgLamSplit1 (sgTail 88) (sgTail 89) si sj
 let L2:=sourceL2 sgLamSplit1 1 0 sk sl
 let s:=splitSourceScalar (split1W (sgTail 88) (sgTail 89)) sgLamSplit1 1 (sgTail 85) (sgTail 86) (sgTail 87)
 have hrho:=sgSplit_tail_ne 85 (by decide) (by decide)
 have hell:=sgSplit_tail_ne 86 (by decide) (by decide)
 have hr:=sgSplit_tail_ne 87 (by decide) (by decide)
 have hv:=split1_sourceV_ne (sgTail 88) (sgTail 89) (sgTail 85) hrho sgSplit_sum_ne
 have hg:=split1_sourceG_ne (sgTail 88) (sgTail 89) (sgTail 85) hrho sgSplit_sum_ne sgSplit_diff_ne
 have hs:sgLamSplit1*s^2*(sgTail 88+sgTail 89)≠0:=split1_source_contact_nonzero _ _ _ _ _ _ hrho sgLamSplit1_ne hell hr sgSplit_sum_ne sgSplit_diff_ne
 have hW:∀j,(W j).eval 0=s*(![sgTail 89,-sgTail 88,sgTail 88,-sgTail 89,0]:Fin 5→SevenGammaR) j:=
   splitSourceSeed_eval_prop (split1W (sgTail 88) (sgTail 89)) sgLamSplit1 1 (sgTail 85) (sgTail 86) (sgTail 87) sh (split1W_U _ _) (split1W_valid _ _) one_ne_zero hv hg
 have hL1:∀j,(L1 j).eval 0=sgLamSplit1*(![sgTail 88,-sgTail 88,sgTail 89,-sgTail 89,0]:Fin 5→SevenGammaR) j:=sourceL1_eval _ _ _ _ _
 have hL2:∀j,(L2 j).eval 0=sgLamSplit1*(![1,0,-1,0,0]:Fin 5→SevenGammaR) j:=by simpa only [neg_zero] using sourceL2_eval sgLamSplit1 1 0 sk sl
 exact sec_contact_from_eval L1 (sec L2 W) _ hs (sourceL1_valid _ _ _ _ _) (sec_valid _ _ (sourceL2_valid _ _ _ _ _) (splitPolySeed_valid _ _ _)) (split_n1_eval_contact _ _ _ _ _ _ _ hL1 hL2 hW) j
#print axioms sgN_first_cut_order3
#print axioms sgSplit1_second_cut_order3
end AtlasD6SevenActual

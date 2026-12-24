import D6SourceSevenGammaNScalarActual
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
noncomputable local instance sgNPhysicalCR : CommRing SevenGammaR := Ideal.Quotient.commRing _
noncomputable def sgNMask:SevenGammaR:=N_actual_mask_prod sgTail sgN
theorem sgN_actual_local_order36 (sh:Fin 8→SevenGammaR[X])(sk sl:SevenGammaR[X])(A L1:Fin 5→SevenGammaR[X])(j:Fin 5):
 X^36∣secTriple A L1 (NlocalL2 sgNMask (sgTail 68) (sgTail 69) sk sl)
   (faceSeedRow (NrowWeighted sgNMask (sgTail 57) (sgTail 58) (sgTail 59) (sgTail 60) (sgTail 61) (sgTail 62) (sgTail 63) (sgTail 64) (sgTail 65) (sgTail 68) (sgTail 69) sh)) j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain (Fin 149)
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 exact Nlocal_full_order36 sgNMask (sgTail 57) (sgTail 58) (sgTail 59) (sgTail 60) (sgTail 61) (sgTail 62) (sgTail 63) (sgTail 64) (sgTail 65) (sgTail 68) (sgTail 69) sh sk sl A L1 N_eval_scalar_nonzero j
#print axioms sgN_actual_local_order36
end AtlasD6SevenActual



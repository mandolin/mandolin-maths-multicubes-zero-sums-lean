import D6SourceAtlasLiteralCorrected
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6ActualNeutral
open D6FormalActualPorts
noncomputable section
theorem neutral_atlas_raw : ∀i:Fin 364,atlasBase i=AtlasD6ActualNeutral.neutral i:=by decide +kernel
theorem neutral_gamma_local (zero:Bool):
 localRawRead (gamma364Raw zero AtlasD6ActualNeutral.neutral) 0=AtlasD6ActualNeutral.neutral:=by
 funext i
 simp [gamma364Raw,localRawRead]
theorem neutral_gamma_eta (zero:Bool):pEta (rawUpperQ (gamma364Raw zero AtlasD6ActualNeutral.neutral)) 0=0:=by
 norm_num [pEta,rawUpperQ,gamma364Raw,AtlasD6ActualNeutral.neutral]
theorem neutral_gamma_xi (zero:Bool):pXi (rawUpperQ (gamma364Raw zero AtlasD6ActualNeutral.neutral)) 0=1:=by
 norm_num [pXi,rawUpperQ,gamma364Raw,AtlasD6ActualNeutral.neutral]
theorem neutral_gamma_alpha0 (zero:Bool):∀k:Fin 33,
 pAlpha0 (rawUpperQ (gamma364Raw zero AtlasD6ActualNeutral.neutral)) 0 k=if k.val=0 then 1 else 0:=by
 intro k
 fin_cases k <;> norm_num [pAlpha0,rawUpperQ,gamma364Raw,AtlasD6ActualNeutral.neutral]
theorem neutral_gamma_alphaTail (zero:Bool):∀k:Fin 9,
 pAlphaTail (rawUpperQ (gamma364Raw zero AtlasD6ActualNeutral.neutral)) 0 k=if k.val=0 then 1 else 0:=by
 intro k
 fin_cases k <;> norm_num [pAlphaTail,rawUpperQ,gamma364Raw,AtlasD6ActualNeutral.neutral]
#print axioms neutral_atlas_raw
#print axioms neutral_gamma_local
#print axioms neutral_gamma_alpha0
#print axioms neutral_gamma_alphaTail
end
end AtlasD6SourceMultiCRT

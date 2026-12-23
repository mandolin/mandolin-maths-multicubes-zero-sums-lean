import D6CleanUniversalStage
namespace AtlasD6ExactStartAdapter
open AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6ActualFinalPoly AtlasD6ActualLatePoly
noncomputable section
def Pstart:Start PP:=⟨rawP,pQ364,pB364,pBU364,pBI364,peU364,peI364,pointsP⟩
lemma eqb137 (base:Fin 364→PP):b137 Pstart base=AtlasD6PolyBankLow.b137P base:=rfl
lemma eqb181 (base:Fin 364→PP):b181 Pstart base=AtlasD6PolyBankLow.b181P base:=rfl
lemma eqdbank (base:Fin 364→PP):dbank Pstart base=AtlasD6PolyBankLow.dbankP base:=by
 unfold dbank AtlasD6PolyBankLow.dbankP
 rw [eqb181,eqb137]
 rfl
lemma eqdX (d:Fin 364→PP)(j:Fin 4):dX Pstart d j=AtlasD6SupportBankMap.dPX d j:=rfl
lemma eqh0 (d:Fin 364→PP):h0 Pstart d=AtlasD6SupportBankMap.h0P d:=rfl
lemma eqh1 (d:Fin 364→PP):h1 Pstart d=AtlasD6SupportBankMap.h1P d:=by
 unfold h1 AtlasD6SupportBankMap.h1P
 rw [eqh0,eqdX]
lemma eqh2 (d:Fin 364→PP):h2 Pstart d=AtlasD6SupportBankMap.h2P d:=by
 unfold h2 AtlasD6SupportBankMap.h2P
 rw [eqh1,eqdX]
lemma eqh3 (d:Fin 364→PP):h3 Pstart d=AtlasD6SupportBankMap.h3P d:=by
 unfold h3 AtlasD6SupportBankMap.h3P
 rw [eqh2,eqdX]
lemma eqsup (j:Fin 4)(d:Fin 364→PP):sup Pstart j d=AtlasD6SupportBankMap.supP j d:=by
 unfold sup AtlasD6SupportBankMap.supP
 simp only [eqdX,eqh0,eqh1,eqh2,eqh3]
lemma eqAllSupport (base:Fin 364→PP):allSupport Pstart base=AtlasD6PolySupportFull.allSupportP base:=by
 unfold allSupport AtlasD6PolySupportFull.allSupportP
 simp only [eqdbank,eqsup]
 rfl
lemma eqdpFull (base:Fin 364→PP):dpFull Pstart base=AtlasD6FullBankMap.dpFull base:=by
 unfold dpFull AtlasD6FullBankMap.dpFull
 rw [eqdbank,eqAllSupport]
lemma equ (d:Fin 364→PP):u Pstart d=AtlasD6G4Map.uP d:=rfl
lemma eqii (d:Fin 364→PP):ii Pstart d=AtlasD6G4Map.iP d:=rfl
lemma eqaa (d:Fin 364→PP):aa Pstart d=AtlasD6G4Map.aaP d:=by
 unfold aa AtlasD6G4Map.aaP
 rw [equ,eqii]
 rfl
lemma eqeu (d:Fin 364→PP):eu Pstart d=AtlasD6G4Map.euP d:=rfl
lemma eqei (d:Fin 364→PP):ei Pstart d=AtlasD6G4Map.eiP d:=rfl
lemma eqg0 (d:Fin 364→PP):g0 Pstart d=AtlasD6G4Map.G0P d:=by
 unfold g0 AtlasD6G4Map.G0P
 rw [equ,eqii,eqaa,eqeu,eqei]
 rfl
lemma eqg1 (d:Fin 364→PP):g1 Pstart d=AtlasD6G4Map.G1P d:=by
 unfold g1 AtlasD6G4Map.G1P
 rw [eqdX,eqg0]
lemma eqg2 (d:Fin 364→PP):g2 Pstart d=AtlasD6G4Map.G2P d:=by
 unfold g2 AtlasD6G4Map.G2P
 rw [eqdX,eqg1]
lemma eqg3 (d:Fin 364→PP):g3 Pstart d=AtlasD6G4Map.G3P d:=by
 unfold g3 AtlasD6G4Map.G3P
 rw [eqdX,eqg2]
lemma eqg4 (d:Fin 364→PP):g4 Pstart d=AtlasD6G4Map.G4P d:=by
 unfold g4 AtlasD6G4Map.G4P
 rw [eqdX,eqg3]
lemma eqlate (base:Fin 364→PP):late Pstart base=AtlasD6FullBankMap.lateP base:=rfl
lemma eqroot215 (base:Fin 364→PP):root215 Pstart base=AtlasD6FullBankMap.root215P base:=by
 unfold root215 AtlasD6FullBankMap.root215P
 simp only [eqg4,eqdpFull]
 rfl
lemma eqa (d:Fin 364→PP):aPack Pstart d=AtlasD6FullBankMap.Ap d:=by
 unfold aPack AtlasD6FullBankMap.Ap
 rw [equ,eqii,eqaa]
lemma eqb (d:Fin 364→PP):bPack Pstart d=AtlasD6FullBankMap.Bp d:=by
 unfold bPack AtlasD6FullBankMap.Bp
 rw [equ,eqii,eqaa]
lemma eqc (d:Fin 364→PP):cPack Pstart d=AtlasD6FullBankMap.Cp d:=by
 unfold cPack AtlasD6FullBankMap.Cp
 rw [equ,eqii,eqaa]
lemma eqproj (d:Fin 364→PP):proj Pstart d=AtlasD6FullBankMap.projP d:=by
 unfold proj AtlasD6FullBankMap.projP
 rw [eqg4,eqa,eqb,eqc]
 rfl
lemma eqroot228 (base:Fin 364→PP):root228 Pstart base=AtlasD6FullBankMap.root228P base:=by
 unfold root228 AtlasD6FullBankMap.root228P
 simp only [eqproj,eqdpFull]
 rfl
theorem sameBank:AtlasD6UniversalBank.bank Pstart=bankP:=by
 unfold AtlasD6UniversalBank.bank bankP lateBaseP
 rw [eqdpFull,eqroot228,eqroot215,eqlate]
 rfl
#print axioms sameBank
end
end AtlasD6ExactStartAdapter

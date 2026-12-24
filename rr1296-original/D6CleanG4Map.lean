import D6CleanLiftMap
import D6CleanActualG4Locality
namespace AtlasD6G4Map
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6BasisMap AtlasD6FourCoeffMap AtlasD6LiftMap AtlasD6H0Map AtlasD6SupportBankMap AtlasD6PolySupportFull AtlasD6PolyPoints364 AtlasD6PolyEmbed364 AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualG4Locality AtlasD6ActualFourFold AtlasD6StartupErrorPorts AtlasD6ActualStartupLift
open D6FormalActualPorts D6PhysicalH0Exact D6PhysicalQuotient D6Tag1ActualUpperPorts
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma eu_map (f:A→+*B)(d raw:Fin 364→A)(q b bU eU:A):
 portMap f (euPort d raw q b bU eU)=euPort (f∘d) (f∘raw) (f q) (f b) (f bU) (f eU):=by
 unfold euPort fixedLead137
 simp [add_map,mul_map,pow_map,const_map,inv1,inv2,center2,map_ofNat]
lemma ei_map (f:A→+*B)(d raw:Fin 364→A)(q b bI eI:A):
 portMap f (eiPort d raw q b bI eI)=eiPort (f∘d) (f∘raw) (f q) (f b) (f bI) (f eI):=by
 unfold eiPort fixedLead137
 simp [add_map,mul_map,pow_map,const_map,neg_map,inv1,inv2,center2,map_ofNat]
lemma quot_map (f:A→+*B)(d:Fin 364→A){n l:Nat}(D:Nat→PA)(G:Fin l→PA)(k:Fin (l-n)):
 portMap f (quotTape d (n:=n) D G k)=quotTape (f∘d) (n:=n) (portMap f∘D) (portMap f∘G) k:=by
 unfold quotTape
 rw [dv_map]
 congr 1
 funext j
 rw [Function.comp_apply,padded_map,List.map_ofFn]
noncomputable section
local notation "PT" => Port (Fin 364) PP
def uP (d:Fin 364→PP):PT:=actual_u_from_lower d rawP pQ364 pB364 pBU364
def iP (d:Fin 364→PP):PT:=actual_i_from_lower d rawP pQ364 pB364 pBI364
def aaP (d:Fin 364→PP):Fin 24→PT:=(realFourCoeffs d rawP pQ364 pointsP (uP d) (iP d)).aa
def euP (d:Fin 364→PP):PT:=euPort d rawP pQ364 pB364 pBU364 peU364
def eiP (d:Fin 364→PP):PT:=eiPort d rawP pQ364 pB364 pBI364 peI364
def G0P (d:Fin 364→PP):Fin 28→PT:=(lift d (uP d) (iP d) (pConst pQ364) (euP d) (eiP d) (aaP d)).1
lemma evalUP (v:Fin 364→ℤ)(d:Fin 364→PP):
 portMap (ev v) (uP d)=actual_u_from_lower (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bU (v137 v)):=by
 simp only [uP,startup_u_map,evalRaw,evalq,evalb,evalbu]
lemma evalIP (v:Fin 364→ℤ)(d:Fin 364→PP):
 portMap (ev v) (iP d)=actual_i_from_lower (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bI (v137 v)):=by
 simp only [iP,startup_i_map,evalRaw,evalq,evalb,evalbi]
lemma evalAaP (v:Fin 364→ℤ)(d:Fin 364→PP):
 portMap (ev v)∘aaP d=(realFourCoeffs (ev v∘d) (rawQ v) (q v) (P v) (portMap (ev v) (uP d)) (portMap (ev v) (iP d))).aa := by
 simp only [aaP,actual_aa_map,evalRaw,evalq,points_map]
lemma evalG0P (v:Fin 364→ℤ)(d:Fin 364→PP):
 portMap (ev v)∘G0P d=G0 v (ev v∘d) := by
 unfold G0P G0
 rw [lift_Gmap,const_map,evalq,evalAaP,evalUP,evalIP]
 simp only [euP,eiP,eu_map,ei_map,evalRaw,evalq,evalb,evalbu,evalbi,evaleu,evalei]
def G1P (d:Fin 364→PP):Fin 25→PT:=quotTape d (n:=3) (padded (List.ofFn (dPX d 0))) (G0P d)
def G2P (d:Fin 364→PP):Fin 22→PT:=quotTape d (n:=3) (padded (List.ofFn (dPX d 1))) (G1P d)
def G3P (d:Fin 364→PP):Fin 16→PT:=quotTape d (n:=6) (padded (List.ofFn (dPX d 2))) (G2P d)
def G4P (d:Fin 364→PP):Fin 10→PT:=quotTape d (n:=6) (padded (List.ofFn (dPX d 3))) (G3P d)
lemma evalPad (v:Fin 364→ℤ)(d:Fin 364→PP)(j:Fin 4):
 portMap (ev v)∘padded (List.ofFn (dPX d j))=padded (List.ofFn (fourStageD (ev v∘d) (rawQ v) (q v) (P v) j)):=by
 funext k;rw [Function.comp_apply,padded_map,List.map_ofFn,evalDX]
lemma evalG1P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘G1P d=G1 v (ev v∘d) :=by
 funext k;change portMap (ev v) (G1P d k)=_
 unfold G1P
 rw [quot_map,evalPad,evalG0P];rfl
lemma evalG2P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘G2P d=G2 v (ev v∘d) :=by
 funext k;change portMap (ev v) (G2P d k)=_
 unfold G2P
 rw [quot_map,evalPad,evalG1P];rfl
lemma evalG3P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘G3P d=G3 v (ev v∘d) :=by
 funext k;change portMap (ev v) (G3P d k)=_
 unfold G3P
 rw [quot_map,evalPad,evalG2P];rfl
theorem evalG4P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘G4P d=G4 v (ev v∘d) :=by
 funext k;change portMap (ev v) (G4P d k)=_
 unfold G4P
 rw [quot_map,evalPad,evalG3P];rfl
#print axioms evalG4P
end
end AtlasD6G4Map
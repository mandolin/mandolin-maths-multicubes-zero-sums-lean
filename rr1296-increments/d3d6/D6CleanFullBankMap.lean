import D6CleanG4Map
import D6CleanAllActualRoots
namespace AtlasD6FullBankMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6BasisMap AtlasD6FourCoeffMap AtlasD6LiftMap AtlasD6H0Map AtlasD6SupportBankMap AtlasD6PolySupportFull AtlasD6PolyBankLow AtlasD6PolyPoints364 AtlasD6PolyEmbed364 AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualG4Locality AtlasD6ActualFourFold AtlasD6G4Map AtlasD6Root215 AtlasD6ActualRoot228 AtlasD6ActualLateSimpleRoots AtlasD6AllActualRoots
open D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6LiteralTapes D6LiteralAdjMV D6Tag1ActualCRT
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma lead215_map (f:A→+*B)(G:Fin 10→PA):
 portMap f (lead215 G)=lead215 (portMap f∘G):=by simp [lead215,mul_map,const_map,map_ofNat]
lemma D0Tape_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA):
 portMap f∘D0Tape d raw q G=D0Tape (f∘d) (f∘raw) (f q) (portMap f∘G):=by
 funext k
 unfold D0Tape monic9Tape
 simp only [Function.comp_apply]
 split
 · simp [pair217,lowerLeadInv,lowerD0Center,center1,inv1,mul_map,const_map,lead215_map,map_ofNat]
 · simp [const_map]
lemma projection_map (f:A→+*B)(d:Fin 364→A)(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA):
 portMap f∘projectionR d a b c=projectionR (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext k;exact (by simp [Function.comp_apply,projectionR,add_map,neg_map,mulTape_map])
noncomputable section
local notation "PT" => Port (Fin 364) PP
def lateP (base:Fin 364→PP)(i:Fin 364):PP:=
 if i=217 then rawP 217+rawP 218*pQ364 else
 if i=230 then rawP 230+rawP 231*pQ364 else
 if i=241 then rawP 241+rawP 242*pQ364 else
 if i=252 then rawP 252+rawP 253*pQ364 else
 if i=274 then ctrEta rawP+ctrXi rawP*pQ364 else base i
lemma evLate (v:Fin 364→ℤ)(base:Fin 364→PP):
 ev v∘lateP base=lateBase (ev v∘base) v:=by
 funext j
 simp only [Function.comp_apply,lateP,lateBase,ctrEta,ctrXi]
 split_ifs <;> simp [evalq,show ∀j,ev v (rawP j)=rawQ v j from congrFun (evalRaw v)]
def dpFull (base:Fin 364→PP):Fin 364→PP:=dbankP (allSupportP base)
lemma evDpFull (v:Fin 364→ℤ)(base:Fin 364→PP):
 ev v∘dpFull base=d (ev v∘base) v:=by
 unfold dpFull d B
 rw [evalDbank,evalAllSupport]
def root215P (base:Fin 364→PP)(i:Fin 364):PP:=
 if i=215 then rawP 215*(lead215 (G4P (dpFull base))).num+rawP 216*pQ364 else base i
lemma evRoot215 (v:Fin 364→ℤ)(base:Fin 364→PP):
 ev v∘root215P base=base215 (ev v∘base) v:=by
 have hl:=congrArg Port.num (lead215_map (ev v) (G4P (dpFull base)))
 rw [evalG4P,evDpFull] at hl
 change ev v (lead215 (G4P (dpFull base))).num=_ at hl
 funext j
 simp only [Function.comp_apply,root215P,base215]
 split_ifs <;> simp [hl,lead,evalq,show ∀j,ev v (rawP j)=rawQ v j from congrFun (evalRaw v)]
def Ap (d:Fin 364→PP):Fin 12→PT:=A_pack d (uP d) (iP d) (aaP d)
def Bp (d:Fin 364→PP):Fin 10→PT:=B_pack d (uP d) (iP d) (aaP d)
def Cp (d:Fin 364→PP):Fin 8→PT:=C_pack d (uP d) (iP d) (aaP d)
lemma evalAp (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘Ap d=(AA v (ev v∘d)).a := by
 funext j;change portMap (ev v) (A_pack d (uP d) (iP d) (aaP d) j)=_
 unfold A_pack
 rw [startRead_map,evalAaP,evalUP,evalIP];rfl
lemma evalBp (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘Bp d=(AA v (ev v∘d)).b := by
 funext j;change portMap (ev v) (B_pack d (uP d) (iP d) (aaP d) j)=_
 unfold B_pack
 rw [startRead_map,evalAaP,evalUP,evalIP];rfl
lemma evalCp (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘Cp d=(AA v (ev v∘d)).c := by
 funext j;change portMap (ev v) (C_pack d (uP d) (iP d) (aaP d) j)=_
 unfold C_pack
 rw [startRead_map,evalAaP,evalUP,evalIP];rfl
def projP (d:Fin 364→PP):PT:=(actualSupportD d 8 (padded (List.ofFn (D0Tape d rawP pQ364 (G4P d)))) (List.ofFn (projectionR d (Ap d) (Bp d) (Cp d)))).1
lemma evalProj (v:Fin 364→ℤ)(d:Fin 364→PP):
 portMap (ev v) (projP d)=proj v (ev v∘d):=by
 unfold projP proj
 rw [support_map,List.map_ofFn,projection_map,evalAp,evalBp,evalCp]
 have hd:portMap (ev v)∘D0Tape d rawP pQ364 (G4P d)=D0Tape (ev v∘d) (rawQ v) (q v) (G4 v (ev v∘d)):=by
   rw [D0Tape_map,evalRaw,evalq,evalG4P]
 have hp:portMap (ev v)∘padded (List.ofFn (D0Tape d rawP pQ364 (G4P d)))=padded (List.ofFn (D0Tape (ev v∘d) (rawQ v) (q v) (G4 v (ev v∘d)))):=by
   funext j;rw [Function.comp_apply,padded_map,List.map_ofFn,hd]
 rw [hp]
def root228P (base:Fin 364→PP)(i:Fin 364):PP:=
 if i=228 then rawP 228*(projP (dpFull base)).num+rawP 229*pQ364 else base i
lemma evRoot228 (v:Fin 364→ℤ)(base:Fin 364→PP):
 ev v∘root228P base=base228 (ev v∘base) v:=by
 have hp:=congrArg Port.num (evalProj v (dpFull base))
 rw [evDpFull] at hp
 change ev v (projP (dpFull base)).num=_ at hp
 funext j
 simp only [Function.comp_apply,root228P,base228]
 split_ifs <;> simp [hp,evalq,show ∀j,ev v (rawP j)=rawQ v j from congrFun (evalRaw v)]
def fullBankP (base:Fin 364→PP):Fin 364→PP:=dpFull (root228P (root215P (lateP base)))
theorem evalFullBank (v:Fin 364→ℤ)(base:Fin 364→PP):
 ev v∘fullBankP base=d (fullBase (ev v∘base) v) v:=by
 unfold fullBankP fullBase
 rw [evDpFull,evRoot228,evRoot215,evLate]
#print axioms evalFullBank
end
end AtlasD6FullBankMap
import D6SourceCoefficientActualGammaQuotientAST
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6UniversalStart AtlasD6PortMap AtlasD6FourMap AtlasD6SourceLabel AtlasD6CoefficientActual
open D6FormalActualPorts D6Tag1ActualUpperPorts GammaActualRawAST.Cof137 D6Tag1CofactorPoint
noncomputable section
def rebaseStart {A:Type*}(s:Start A)(r:Fin 364→A):Start A:={s with raw:=r}
theorem labelStartQ_prefix (v w:Fin 364→ℤ)(h:v137 v=v137 w):
 labelStartQ v=rebaseStart (labelStartQ w) (rawQ v):=by
 have hr:raw137Of364 (rawQ v)=raw137Of364 (rawQ w):=by
   funext i
   exact congrArg (fun z:ℤ=>(z:ℚ)) (congrFun h i)
 have hp:P v=P w:=by
   unfold P raw364CofactorPoints
   rw [hr,h]
 unfold labelStartQ rebaseStart
 simp only [q,h,hp]
theorem scalarCast_eval (v:Fin 364→ℤ):
 (ev v).comp localCoeffCast=(Int.castRingHom ℚ).comp (MvPolynomial.eval v):=by
 ext i <;> simp [ev,localCoeffCast]
def scalarStartI (v:Fin 364→ℤ):Start ℤ:=
 mapStart (MvPolynomial.eval v) explicitStart22
theorem scalarStartI_cast (v:Fin 364→ℤ):
 mapStart (Int.castRingHom ℚ) (scalarStartI v)=labelStartQ v:=by
 rw [scalarStartI,mapStart_comp',←scalarCast_eval,←mapStart_comp',explicitStart22_exact,evalStart]
def extractScalarPort {I:Type*}(p:Port I ℚ):Port I ℤ:=⟨p.num.num,p.den⟩
theorem extractScalarPort_cast {I:Type*}(p:Port I ℤ):
 extractScalarPort (portMap (Int.castRingHom ℚ) p)=p:=by
 cases p
 simp [extractScalarPort,portMap]
def extractScalarFour (p:FourLowerPorts ℚ):FourLowerPorts ℤ:=
 ⟨extractScalarPort∘p.x,extractScalarPort∘p.y,extractScalarPort∘p.z,extractScalarPort∘p.E⟩
theorem extractScalarFour_cast (p:FourLowerPorts ℤ):
 extractScalarFour (portFourMap (Int.castRingHom ℚ) p)=p:=by
 cases p
 simp [extractScalarFour,portFourMap,Function.comp_def,extractScalarPort_cast]
def extractScalarStart (s:Start ℚ):Start ℤ:=
 ⟨fun i=>(s.raw i).num,s.q.num,s.b.num,s.bU.num,s.bI.num,s.eU.num,s.eI.num,extractScalarFour s.pts⟩
theorem extractScalarStart_cast (s:Start ℤ):
 extractScalarStart (mapStart (Int.castRingHom ℚ) s)=s:=by
 cases s
 simp [extractScalarStart,mapStart,Function.comp_def,extractScalarFour_cast]
theorem scalarStartI_extract (v:Fin 364→ℤ):
 extractScalarStart (labelStartQ v)=scalarStartI v:=by
 rw [←scalarStartI_cast,extractScalarStart_cast]
theorem scalarStartI_prefix (v w:Fin 364→ℤ)(h:v137 v=v137 w):
 scalarStartI v=rebaseStart (scalarStartI w) v:=by
 rw [←scalarStartI_extract v,labelStartQ_prefix v w h]
 have hh:extractScalarStart (rebaseStart (labelStartQ w) (rawQ v))=rebaseStart (extractScalarStart (labelStartQ w)) v:=by
   simp [extractScalarStart,rebaseStart,rawQ]
 rw [hh,scalarStartI_extract]
def padPrefix (u:Fin 137→ℤ)(i:Fin 364):ℤ:=
 if h:i.val<137 then u ⟨i.val,h⟩ else 0
theorem padPrefix_exact (u:Fin 137→ℤ):v137 (padPrefix u)=u:=by
 funext i;simp [v137,padPrefix,i.isLt]
def scalarPrefixCore (u:Fin 137→ℤ):Start ℤ:=
 extractScalarStart (labelStartQ (padPrefix u))
theorem scalarPrefixCore_exact (v:Fin 364→ℤ):
 rebaseStart (scalarPrefixCore (v137 v)) v=scalarStartI v:=by
 unfold scalarPrefixCore
 rw [scalarStartI_extract]
 symm
 exact scalarStartI_prefix v (padPrefix (v137 v)) (padPrefix_exact _).symm
#print axioms labelStartQ_prefix
#print axioms scalarStartI_cast
#print axioms scalarStartI_extract
#print axioms scalarPrefixCore_exact
end
end AtlasD6SourceMultiCRT


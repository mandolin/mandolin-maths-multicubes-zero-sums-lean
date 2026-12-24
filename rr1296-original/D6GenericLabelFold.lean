import D6GenericLabelBasis
namespace AtlasD6GenericLabelFold
open D6PhysicalActualELiteral D6LiteralAdjMV D6ActualMovingTwo Polynomial D6FormalActualPorts D6LiteralTapes D6Tag1PhysicalOrchestration AtlasD6GenericLabelFibre GammaActualActiveFloor
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def labelStep (d raw:Fin 364→A)(j:Fin 4){n h l m na nb nc:Nat}(st:Stage A h l m)(a:Fin na→PT)(b:Fin nb→PT)(c:Fin nc→PT)(f:RawFibre A n):=
 useFibre d st (label_materializeFibre d raw j a b c st.H f)
structure LabelSpecs (φ:A→+*K)(d raw:Fin 364→A)(q:A)(j:Fin 4){n h na nb nc:Nat}
 (a:Fin na→PT)(b:Fin nb→PT)(c:Fin nc→PT)(H:Fin h→PT)(f:RawFibre A n):Prop where
 monic:(pol φ d f.D).Monic
 degree:(pol φ d f.D).natDegree=n+1
 norm:((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.v
 product:(pol φ d a+pol φ d b*pol φ d f.z+pol φ d c*(pol φ d f.z)^2)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.u
 root:d (supportRead j)=raw (supportRead j)*(actualSupportD d n (padded (List.ofFn f.D)) (List.ofFn H)).1.num+raw (supportReadNext j)*q
lemma labelStep_preserves (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(j:Fin 4)
 {n h l m na nb nc:Nat}(st:Stage A h l m)(a:Fin na→PT)(b:Fin nb→PT)(c:Fin nc→PT)(f:RawFibre A n)
 (hr:residual φ d q (norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)) st)
 (hf:LabelSpecs φ d raw q j a b c st.H f):
 residual φ d q (norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)) (labelStep d raw j st a b c f):=by
 exact useFibre_preserves φ d hd q _ st _ hr (label_fibre_legal φ d raw hd q j st a b c f hf.monic hf.degree hf.norm hf.product hf.root)
noncomputable def fold4 (d raw:Fin 364→A){h m na nb nc:Nat}(st:Stage A h 28 m)(a:Fin na→PT)(b:Fin nb→PT)(c:Fin nc→PT)
 (f0 f1:RawFibre A 2)(f2 f3:RawFibre A 5):=
 labelStep d raw 3 (labelStep d raw 2 (labelStep d raw 1 (labelStep d raw 0 st a b c f0) a b c f1) a b c f2) a b c f3
theorem fold4_residual (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)
 {h m na nb nc:Nat}(st:Stage A h 28 m)(a:Fin na→PT)(b:Fin nb→PT)(c:Fin nc→PT)
 (f0 f1:RawFibre A 2)(f2 f3:RawFibre A 5)
 (hr:residual φ d q (norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)) st)
 (h0:LabelSpecs φ d raw q 0 a b c st.H f0)
 (h1:LabelSpecs φ d raw q 1 a b c (labelStep d raw 0 st a b c f0).H f1)
 (h2:LabelSpecs φ d raw q 2 a b c (labelStep d raw 1 (labelStep d raw 0 st a b c f0) a b c f1).H f2)
 (h3:LabelSpecs φ d raw q 3 a b c (labelStep d raw 2 (labelStep d raw 1 (labelStep d raw 0 st a b c f0) a b c f1) a b c f2).H f3):
 residual φ d q (norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)) (fold4 d raw st a b c f0 f1 f2 f3):=
 labelStep_preserves φ d raw hd q 3 _ _ _ _ f3 (labelStep_preserves φ d raw hd q 2 _ _ _ _ f2 (labelStep_preserves φ d raw hd q 1 _ _ _ _ f1 (labelStep_preserves φ d raw hd q 0 _ _ _ _ f0 hr h0) h1) h2) h3
#print axioms fold4_residual
end AtlasD6GenericLabelFold
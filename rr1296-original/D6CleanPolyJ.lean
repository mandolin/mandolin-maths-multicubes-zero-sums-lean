import D6CleanPolyTape
namespace AtlasD6JMap
open AtlasD6RelativeMap AtlasD6DnormMap D6Tag1DnormActual AtlasJbaseFinal
variable {R S:Type*}[CommRing R][CommRing S]
lemma sub_map (φ:R→+*S){n:Nat}(a b:Fin n→R):φ∘(a-b)=(φ∘a)-(φ∘b) := by funext i;simp [Function.comp_def]
lemma step_map (φ:R→+*S)(d:Nat→R)(k:Nat)(u x:Fin (2^(k+1))→R):
 φ∘jStep d k u x=jStep (φ∘d) k (φ∘u) (φ∘x) := by
 simp only [jStep,sub_map,smul_map,mulAt_map,low_map,high_map];rfl
lemma highJ_map (φ:R→+*S)(d:Nat→R)(k:Nat)(x y z w:Fin (2^(k+1))→R):
 φ∘jHigh d k x y z w=jHigh (φ∘d) k (φ∘x) (φ∘y) (φ∘z) (φ∘w) := by
 simp only [jHigh,sub_map,mulAt_map,high_map]
lemma estep_map (φ:R→+*S)(d:Nat→R)(k:Nat)(u e x y z w:Fin (2^(k+1))→R):
 φ∘jEStep d k u e x y z w=jEStep (φ∘d) k (φ∘u) (φ∘e) (φ∘x) (φ∘y) (φ∘z) (φ∘w) := by
 simp only [jEStep,sub_map,smul_map,mulAt_map,low_map,highJ_map];rfl
def stateMap (φ:R→+*S){k:Nat}(P:JState R k):JState S k:=⟨φ∘P.U,φ∘P.E,φ∘P.X,φ∘P.Y,φ∘P.Z,φ∘P.W⟩
lemma down_map (φ:R→+*S)(d:Nat→R)(k:Nat)(P:JState R (k+1)):
 stateMap φ (jDown d k P)=jDown (φ∘d) k (stateMap φ P) := by
 simp [stateMap,jDown,normW_map,low_map,high_map,estep_map,step_map]
theorem iter_map (φ:R→+*S)(d:Nat→R)(k:Nat)(P:JState R k):
 stateMap φ (jIter d k P)=jIter (φ∘d) k (stateMap φ P) := by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [jIter,jIter,ih,down_map]
lemma final_map (φ:R→+*S)(u e x y z w:Fin 6→R):
 φ (finalRaw u e x y z w)=finalRaw (φ∘u) (φ∘e) (φ∘x) (φ∘y) (φ∘z) (φ∘w) := by
 have h2:φ (2:R)=(2:S):=map_natCast φ 2
 have h4:φ (4:R)=(4:S):=map_natCast φ 4
 simp [finalRaw,linRaw,bilinRaw,nm,re3,im3,cub,quad,down,Pi.add_apply,h2,h4]
#print axioms iter_map
#print axioms final_map
end AtlasD6JMap
namespace AtlasD6PolyJ
open AtlasD6JMap AtlasD6PolyNu AtlasD6PolyQ AtlasD6GenericStart AtlasD6RingMap AtlasD6PolyTape AtlasSixBridge AtlasEmbed AtlasRaw137 D6Tag1DnormActual AtlasJbaseFinal AtlasD6PhysicalPairLaw
noncomputable section
def pJ (X Y Z V E:Fin 16→WP):P :=
 let J:=jIter pD 4 ⟨pUP,E,X,Y,Z,V⟩
 finalRaw (decode (J.U 0)) (decode (J.E 0)) (decode (J.X 0)) (decode (J.Y 0)) (decode (J.Z 0)) (decode (J.W 0))
def pQval (X Y Z V E:Fin 16→WP):P:=pR*pJ X Y Z V E
lemma evalJ (v:Fin 137→ℤ)(X Y Z V E:Fin 16→WP):
 readEval (embed v) (pJ X Y Z V E)=actualJbase v (Jphys v (workMap (readEval (embed v))∘X) (workMap (readEval (embed v))∘Y) (workMap (readEval (embed v))∘Z) (workMap (readEval (embed v))∘V) (workMap (readEval (embed v))∘E)) := by
 let f:=readEval (embed v)
 let wf:=workMap f
 let J:=jIter pD 4 ⟨pUP,E,X,Y,Z,V⟩
 have hJ:stateMap wf J=jIter (normInputs (embed v)).2.1 4 (Jphys v (wf∘X) (wf∘Y) (wf∘Z) (wf∘V) (wf∘E)) := by
   unfold J
   rw [iter_map,evalD]
   simp only [stateMap,Jphys]
   rw [show wf∘pUP=Uphys v from evalUP v]
 have h (x:WP):f∘decode x=decode (wf x):=(work_decode f x).symm
 unfold pJ actualJbase
 dsimp only
 rw [final_map]
 change finalRaw (f∘decode (J.U 0)) (f∘decode (J.E 0)) (f∘decode (J.X 0)) (f∘decode (J.Y 0)) (f∘decode (J.Z 0)) (f∘decode (J.W 0))=_
 simp only [h]
 change finalRaw (decode ((stateMap wf J).U 0)) (decode ((stateMap wf J).E 0)) (decode ((stateMap wf J).X 0)) (decode ((stateMap wf J).Y 0)) (decode ((stateMap wf J).Z 0)) (decode ((stateMap wf J).W 0))=_
 rw [hJ]
theorem evalQval (v:Fin 137→ℤ)(X Y Z V E:Fin 16→WP):
 readEval (embed v) (pQval X Y Z V E)=Q v (workMap (readEval (embed v))∘X) (workMap (readEval (embed v))∘Y) (workMap (readEval (embed v))∘Z) (workMap (readEval (embed v))∘V) (workMap (readEval (embed v))∘E) := by
 rw [pQval,map_mul,evalR,evalJ];rfl
#print axioms evalQval
end
end AtlasD6PolyJ
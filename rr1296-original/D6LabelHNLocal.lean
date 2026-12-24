import D6LabelLocal
import D6CleanLiftLocality
set_option linter.all false
namespace AtlasD6LabelHNLocal
open AtlasD6PortLocality AtlasD6KxLocality AtlasD6PExprLocality AtlasD6LiftLocality AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr AtlasD6PhysicalLitSource AtlasD6LabelLocal AtlasD6GenericLabelHN AtlasD6GenericLabelDV
open D6Tag1FixedDV D6FormalActualPorts GammaActualAllFixedNat GammaActualFixedStartJoined
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
local notation "KP" => PhysicalKx (Fin 364) A
local notation "EX" => PE (Fin 364) A
lemma EL_labelH (S:Fin 364→Prop)(x:Tag)(k:Nat):ELocal (A:=A) S (fun _=>labelPH x k):=by
 unfold labelPH
 exact EL_pmul _ _
  (EL_pmul _ _ (EL_pmul _ _ (EL_pmul _ _ (EL_pmul _ _ (EL_pmul _ _
    (EL_pmul _ _ (EL_pwr _ (EL_litPE S 1 0 0 0 3) (flag x.b0)) (EL_pwr _ (EL_padd _ _ (EL_litPE S 1 0 0 0 6) (EL_litPE S 64 0 0 0 0)) (flag x.b2)))
    (EL_pwr _ (EL_padd _ _ (EL_padd _ _ (EL_litPE S 1 0 0 0 6) (EL_litPE S 0 0 0 16 3)) (EL_litPE S (-64) 0 0 0 0)) (flag x.b3)))
    (EL_pwr _ (EL_padd _ _ (EL_litPE S 1 0 0 0 1) (EL_litPE S 2 0 0 0 0)) x.b4))
    (EL_pwr _ (EL_padd _ _ (EL_padd _ _ (EL_litPE S 1 0 0 0 2) (EL_litPE S 2 0 0 0 1)) (EL_litPE S 4 0 0 0 0)) x.b5))
    (EL_pwr _ (EL_quartic S false) x.b6)) (EL_pwr _ (EL_quartic S true) x.b7))
  (EL_pwr _ (EL_block9 S) x.l) k
lemma EL_labelPack {S:Fin 364→Prop}{w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)
 (a:(Fin 364→A)→Fin 24→PT)(ha:∀j,Local S (fun d=>a d j))(b k:Nat):
 ELocal S (fun d=>labelPackPE ab B d (a d) b k):=by
 unfold labelPackPE
 apply EL_sums
 intro r
 split
 · exact ELocal.lit _ ⟨coeff_local B a ha r,const_local S 0⟩
 · exact EL_zero S
lemma EL_labelN {S:Fin 364→Prop}{w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)
 (a:(Fin 364→A)→Fin 24→PT)(ha:∀j,Local S (fun d=>a d j))(k:Nat):
 ELocal S (fun d=>labelNPE ab B d (a d) k):=
 EL_norm _ _ _ _ (EL_pP S) (EL_labelPack ab B a ha 0) (EL_labelPack ab B a ha 1) (EL_labelPack ab B a ha 2) k
theorem labelH_local {S:Fin 364→Prop}(x:Tag)(u i q eu ei:(Fin 364→A)→PT)
 (hu:Local S u)(hi:Local S i)(hq:Local S q)(heu:Local S eu)(hei:Local S ei)(k:Nat):
 KLocal S (fun d=>labelH x d (u d) (i d) (q d) (eu d) (ei d) k):=
 EL_replay u i q eu ei hu hi hq heu hei _ (EL_labelH S x k)
theorem labelN_local {S:Fin 364→Prop}{w:Nat}(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)
 (u i q eu ei:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(hq:Local S q)(heu:Local S eu)(hei:Local S ei)
 (a:(Fin 364→A)→Fin 24→PT)(ha:∀j,Local S (fun d=>a d j))(k:Nat):
 KLocal S (fun d=>labelN ab B d (u d) (i d) (q d) (eu d) (ei d) (a d) k):=
 EL_replay u i q eu ei hu hi hq heu hei _ (EL_labelN ab B a ha k)
theorem labelLift_local {S:Fin 364→Prop}{w:Nat}(x:Tag)(ab:Fin w→Nat×Nat)(B:Fin w→Fin 24→Fin 6→ℤ)
 (u i q eu ei:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(hq:Local S q)(heu:Local S eu)(hei:Local S ei)
 (a:(Fin 364→A)→Fin 24→PT)(ha:∀j,Local S (fun d=>a d j))(tail:Nat)(k:Fin 28):
 Local S (fun d=>(labelStartupLift d (u d) (i d) (q d) (eu d) (ei d) x.dH tail
    (labelH x d (u d) (i d) (q d) (eu d) (ei d)) (labelN ab B d (u d) (i d) (q d) (eu d) (ei d) (a d))).1 k):=by
 let HH:=fun d=>labelH x d (u d) (i d) (q d) (eu d) (ei d)
 let NN:=fun d=>labelN ab B d (u d) (i d) (q d) (eu d) (ei d) (a d)
 have hh:∀j,KLocal S (fun d=>HH d j):=labelH_local x u i q eu ei hu hi hq heu hei
 have hn:∀j,KLocal S (fun d=>NN d j):=labelN_local ab B u i q eu ei hu hi hq heu hei a ha
 exact kxval_local u i q hu hi hq _ (dv_local u i q eu ei hu hi hq heu hei HH NN hh hn x.dH 28 (x.dH+k.val))
#print axioms labelH_local
#print axioms labelLift_local
end AtlasD6LabelHNLocal
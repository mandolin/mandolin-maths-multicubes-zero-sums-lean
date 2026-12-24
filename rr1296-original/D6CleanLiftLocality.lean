import D6CleanPExprLocality
namespace AtlasD6LiftLocality
open AtlasD6PortLocality AtlasD6KxLocality AtlasD6PExprLocality AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr AtlasD6PhysicalLitSource AtlasD6ActualNExpr AtlasD6ActualStarterHN AtlasD6ActualStartupLift D6Tag1FixedDV D6FormalActualPorts
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
local notation "KP" => PhysicalKx (Fin 364) A
local notation "EX" => PE (Fin 364) A
lemma EL_pwr {S:Fin 364→Prop}(a:(Fin 364→A)→Nat→EX)(ha:∀k,ELocal S (fun d=>a d k))(n k:Nat):
 ELocal S (fun d=>pwrPE (a d) n k) := by
 induction n generalizing k with
 | zero=>exact EL_litPE S 1 0 0 0 0 k
 | succ n ih=>exact EL_pmul _ _ ih ha k
lemma EL_quartic (S:Fin 364→Prop)(r:Bool)(k:Nat):ELocal (A:=A) S (fun _=>pQuartic r k) :=
 EL_padd _ _ (EL_padd _ _ (EL_padd _ _ (EL_padd _ _ (EL_litPE S 1 0 0 0 4)
 (EL_litPE S 0 _ _ 0 3)) (EL_litPE S 8 4 2 0 2)) (EL_litPE S _ _ _ 0 1)) (EL_litPE S 0 0 8 0 0) k
lemma EL_block9 (S:Fin 364→Prop)(k:Nat):ELocal (A:=A) S (fun _=>pBlock9 k) :=
 EL_padd _ _ (EL_litPE S 1 0 0 0 1) (EL_litPE S (-2) 0 0 0 0) k
lemma EL_H (S:Fin 364→Prop)(k:Nat):ELocal (A:=A) S (fun _=>pH k) := by
 unfold pH
 exact EL_pmul _ _
  (EL_pmul _ _ (EL_pmul _ _ (EL_pmul _ _ (EL_pmul _ _ (EL_pmul _ _
    (EL_pmul _ _ (EL_pwr _ (EL_litPE S 1 0 0 0 3) 0) (EL_pwr _ (EL_litPE S 1 0 0 0 6) 0))
    (EL_pwr _ (EL_litPE S 1 0 0 0 6) 0)) (EL_pwr _ (EL_litPE S 1 0 0 0 1) 0))
    (EL_pwr _ (EL_litPE S 1 0 0 0 2) 0)) (EL_pwr _ (EL_quartic S false) 0)) (EL_pwr _ (EL_quartic S true) 1))
  (EL_pwr _ (EL_block9 S) 2) k
lemma row_local {S:Fin 364→Prop}(u i q eu ei:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(hq:Local S q)(heu:Local S eu)(hei:Local S ei)
 (D a:(Fin 364→A)→Nat→KP)(hD:∀k,KLocal S (fun d=>D d k))(ha:∀k,KLocal S (fun d=>a d k))(n m k:Nat):
 KLocal S (fun d=>row (kxSub d) (fun x y=>kxMul d (u d) (i d) (q d) (eu d) (ei d) y x) (D d) n m (a d) k) := by
 unfold row
 split
 · exact kxsub_local _ _ (ha k) (kxmul_local u i q eu ei hu hi hq heu hei _ _ (hD _) (ha _))
 · exact ha _
lemma dv_local {S:Fin 364→Prop}(u i q eu ei:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(hq:Local S q)(heu:Local S eu)(hei:Local S ei)
 (D a:(Fin 364→A)→Nat→KP)(hD:∀k,KLocal S (fun d=>D d k))(ha:∀k,KLocal S (fun d=>a d k))(n m k:Nat):
 KLocal S (fun d=>sourceDV (kxSub d) (kxMul d (u d) (i d) (q d) (eu d) (ei d)) (D d) n (a d) m k) := by
 induction m generalizing a with
 | zero=>exact ha k
 | succ m ih=>exact ih _ (fun j=>row_local u i q eu ei hu hi hq heu hei D a hD ha n m j)
theorem lift_G_local {S:Fin 364→Prop}(u i q eu ei:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(hq:Local S q)(heu:Local S eu)(hei:Local S ei)
 (a:(Fin 364→A)→Fin 24→PT)(ha:∀k,Local S (fun d=>a d k))(k:Fin 28):
 Local S (fun d=>(lift d (u d) (i d) (q d) (eu d) (ei d) (a d)).1 k) := by
 let HH:=fun d=>H d (u d) (i d) (q d) (eu d) (ei d)
 let NN:=fun d=>N d (u d) (i d) (q d) (eu d) (ei d) (a d)
 have hh:∀j,KLocal S (fun d=>HH d j):=fun j=>EL_replay u i q eu ei hu hi hq heu hei _ (EL_H S j)
 have hn:∀j,KLocal S (fun d=>NN d j):=by
   intro j
   unfold NN N
   by_cases hj:j<34
   · simp only [hj,if_true];exact EL_replay u i q eu ei hu hi hq heu hei _ (EL_nPE a ha j)
   · simp only [hj,if_false];exact EL_replay u i q eu ei hu hi hq heu hei _ (EL_zero S)
 exact kxval_local u i q hu hi hq _ (dv_local u i q eu ei hu hi hq heu hei HH NN hh hn 6 28 (6+k.val))
#print axioms lift_G_local
end AtlasD6LiftLocality
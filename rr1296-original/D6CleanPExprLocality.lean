import D6CleanKxLocality
namespace AtlasD6PExprLocality
open AtlasD6PortLocality AtlasD6KxLocality AtlasD6BasisLocality AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr AtlasD6ActualNExpr AtlasD6PhysicalLitSource D6Tag1FixedDV D6FormalActualPorts
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
local notation "KP" => PhysicalKx (Fin 364) A
local notation "EX" => PE (Fin 364) A
inductive ELocal (S:Fin 364→Prop):((Fin 364→A)→EX)→Prop
 | lit (f:(Fin 364→A)→KP) : KLocal S f → ELocal S (fun d=>PE.lit (f d))
 | plus (f g:(Fin 364→A)→EX) : ELocal S f→ELocal S g→ELocal S (fun d=>PE.plus (f d) (g d))
 | neg (f:(Fin 364→A)→EX) : ELocal S f→ELocal S (fun d=>PE.neg (f d))
 | times (f g:(Fin 364→A)→EX) : ELocal S f→ELocal S g→ELocal S (fun d=>PE.times (f d) (g d))
lemma EL_replay {S:Fin 364→Prop}(u i q eu ei:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(hq:Local S q)(heu:Local S eu)(hei:Local S ei)
 (f:(Fin 364→A)→EX)(hf:ELocal S f):
 KLocal S (fun d=>replay d (u d) (i d) (q d) (eu d) (ei d) (f d)) := by
 induction hf with
 | lit f h=>exact h
 | plus f g hf hg ha hb=>exact ⟨fun j=>add_local (ha.1 j) (hb.1 j),add_local ha.2 hb.2⟩
 | neg f hf ha=>exact ⟨fun j=>neg_local (ha.1 j),neg_local ha.2⟩
 | times f g hf hg ha hb=>exact kxmul_local u i q eu ei hu hi hq heu hei _ _ ha hb
lemma EL_zero (S:Fin 364→Prop):ELocal (A:=A) S (fun _=>zlit) :=
 ELocal.lit _ ⟨fun _=>const_local S 0,const_local S 0⟩
lemma EL_int (S:Fin 364→Prop)(c:ℤ):ELocal (A:=A) S (fun _=>intLit c) :=
 ELocal.lit _ ⟨fun _=>const_local S _,const_local S 0⟩
lemma EL_sums {S:Fin 364→Prop}{T:Type*}(l:List T)(f:T→(Fin 364→A)→EX)(hf:∀t,ELocal S (f t)):
 ELocal S (fun d=>sumsPE (l.map (fun t=>f t d))) := by
 induction l with
 | nil=>exact EL_zero S
 | cons t ts ih=>exact ELocal.plus _ _ (hf t) ih
lemma EL_pmul {S:Fin 364→Prop}(x y:(Fin 364→A)→Nat→EX)
 (hx:∀k,ELocal S (fun d=>x d k))(hy:∀k,ELocal S (fun d=>y d k))(k:Nat):
 ELocal S (fun d=>pMulE (x d) (y d) k) := by
 unfold pMulE
 exact EL_sums _ _ (fun ab=>ELocal.times _ _ (hx ab.1) (hy ab.2))
lemma EL_padd {S:Fin 364→Prop}(x y:(Fin 364→A)→Nat→EX)
 (hx:∀k,ELocal S (fun d=>x d k))(hy:∀k,ELocal S (fun d=>y d k))(k:Nat):
 ELocal S (fun d=>pAddE (x d) (y d) k) :=
 ELocal.plus _ _ (hx k) (hy k)
lemma EL_psub {S:Fin 364→Prop}(x y:(Fin 364→A)→Nat→EX)
 (hx:∀k,ELocal S (fun d=>x d k))(hy:∀k,ELocal S (fun d=>y d k))(k:Nat):
 ELocal S (fun d=>pSubE (x d) (y d) k) :=
 ELocal.plus _ _ (hx k) (ELocal.neg _ (hy k))
lemma EL_cube {S:Fin 364→Prop}(x:(Fin 364→A)→Nat→EX)(hx:∀k,ELocal S (fun d=>x d k))(k:Nat):
 ELocal S (fun d=>pCubeE (x d) k) :=
 EL_pmul _ _ hx (EL_pmul _ _ hx hx) k
lemma EL_scale3 {S:Fin 364→Prop}(x:(Fin 364→A)→Nat→EX)(hx:∀k,ELocal S (fun d=>x d k))(k:Nat):
 ELocal S (fun d=>pScale3E (x d) k) :=
 ELocal.times _ _ (EL_int S 3) (hx k)
lemma EL_norm {S:Fin 364→Prop}(P a b c:(Fin 364→A)→Nat→EX)
 (hp:∀k,ELocal S (fun d=>P d k))(ha:∀k,ELocal S (fun d=>a d k))(hb:∀k,ELocal S (fun d=>b d k))(hc:∀k,ELocal S (fun d=>c d k))(k:Nat):
 ELocal S (fun d=>pNorE (P d) (a d) (b d) (c d) k) :=
 EL_psub _ _ (EL_padd _ _ (EL_cube _ ha) (EL_pmul _ _ hp (EL_padd _ _ (EL_cube _ hb) (EL_pmul _ _ hp (EL_cube _ hc)))))
 (EL_scale3 _ (EL_pmul _ _ (EL_pmul _ _ ha hb) (EL_pmul _ _ hc hp))) k
lemma EL_litPE (S:Fin 364→Prop)(a b c e:ℤ)(n k:Nat):ELocal (A:=A) S (fun _=>litPE a b c e n k) := by
 by_cases h:k=n
 · simp only [litPE,h,if_true,kxPE];exact ELocal.lit _ ⟨fun _=>const_local S _,const_local S 0⟩
 · simp only [litPE,h,if_false];exact EL_zero S
lemma EL_pP (S:Fin 364→Prop)(k:Nat):ELocal (A:=A) S (fun _=>pP k) :=
 EL_padd _ _ (EL_litPE S 128 0 0 0 6) (EL_litPE S (-8192) 0 0 0 0) k
lemma EL_pack {S:Fin 364→Prop}(a:(Fin 364→A)→Fin 24→PT)(ha:∀j,Local S (fun d=>a d j))(b k:Nat):
 ELocal S (fun d=>packPE d (a d) b k) := by
 unfold packPE
 apply EL_sums
 intro r
 split
 · exact ELocal.lit _ ⟨startCoeff_local a ha r,const_local S 0⟩
 · exact EL_zero S
theorem EL_nPE {S:Fin 364→Prop}(a:(Fin 364→A)→Fin 24→PT)(ha:∀j,Local S (fun d=>a d j))(k:Nat):
 ELocal S (fun d=>nPE d (a d) k) :=
 EL_norm _ _ _ _ (EL_pP S) (EL_pack a ha 0) (EL_pack a ha 1) (EL_pack a ha 2) k
lemma EL_constLit (S:Fin 364→Prop)(x:KP)(h:KLocal S (fun _=>x)):
 ELocal S (fun _=>PE.lit x) := ELocal.lit _ h
#print axioms EL_nPE
#print axioms EL_replay
end AtlasD6PExprLocality

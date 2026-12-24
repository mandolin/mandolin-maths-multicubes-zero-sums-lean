import RR1296D4B2ActualRescaledResidue
import D6Tag1ProjectionClosure
namespace RR1296D4B2ActualProjectionResidue
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalProjectionZ D6LiteralTapes D6LiteralAdjMV D6Tag1ProjectionClosure
set_option maxHeartbeats 1400000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
abbrev PT:=Port (Fin 364) ℤ
lemma actual_D0_modq (p:ℕ)[Fact p.Prime](raw:Fin 364→ℤ)(G:Fin 10→PT)
 (h215:raw 215*(lead215 G).num+raw 216*(p:ℤ)=1)(h217:raw 217+raw 218*(p:ℤ)=1):
 let φ:=Int.castRingHom (ZMod p)
 pol φ one (D0Tape one raw (p:ℤ) G)=C (value φ one (G 9))⁻¹*pol φ one G:=by
 dsimp only
 let φ:=Int.castRingHom (ZMod p)
 have hd:∀i:Fin 364,φ (one i)≠0:=by intro;simp [φ]
 have H:=D0_binding φ one raw hd (p:ℤ) G h215.symm h217.symm
 have A:=a215_exact φ one raw hd (p:ℤ) G h215.symm
 have Hmul:value φ one (a215 one raw G)*value φ one (G 9)=1:=by simpa [φ] using A
 have hg:value φ one (G 9)≠0:=by intro hz;rw [hz,mul_zero] at Hmul;exact zero_ne_one Hmul
 have ha:value φ one (a215 one raw G)=(value φ one (G 9))⁻¹:=by
  apply (mul_right_cancel₀ hg);rw [Hmul,inv_mul_cancel₀ hg]
 simpa [GammaActualLowerPortalJoined.monicDen,φ,ha] using H
lemma remainder_unique {K:Type*}[Field K](D R N inv z:K[X])(hm:D.Monic)(hz:z.degree<D.degree)
 (hi:(inv*R)%ₘ D=1%ₘ D)(hZ:AdjoinRoot.mk D (z*R)=AdjoinRoot.mk D N):
 ((N*inv)%ₘ D)=z:=by
 have hi0:AdjoinRoot.mk D (inv*R)=1:=by
  have H:=congrArg (AdjoinRoot.mk D) hi
  simpa only [GammaActualActiveFloor.remMk D _ hm,map_one] using H
 have hi1:AdjoinRoot.mk D inv*AdjoinRoot.mk D R=1:=by simpa only [map_mul] using hi0
 have hZ0:AdjoinRoot.mk D z*AdjoinRoot.mk D R=AdjoinRoot.mk D N:=by simpa only [map_mul] using hZ
 have H:AdjoinRoot.mk D (N*inv)=AdjoinRoot.mk D z:=by
  rw [map_mul,←hZ0,mul_assoc,mul_comm (AdjoinRoot.mk D R),hi1,mul_one]
 have Hd:=congrArg (AdjoinRoot.modByMonicHom hm) H
 rw [AdjoinRoot.modByMonicHom_mk hm,AdjoinRoot.modByMonicHom_mk hm,(modByMonic_eq_self_iff hm).mpr hz] at Hd
 exact Hd
lemma actual_project_Z_modq (p:ℕ)[Fact p.Prime](raw:Fin 364→ℤ)(G:Fin 10→PT)(A:Fin 12→PT)(B:Fin 10→PT)(C0:Fin 8→PT)
 (h228:raw 228*(actualSupportD one 8 (padded (List.ofFn (D0Tape one raw (p:ℤ) G))) (List.ofFn (projectionR one A B C0))).1.num+raw 229*(p:ℤ)=1)
 (h230:raw 230+raw 231*(p:ℤ)=1)(Zbar:(ZMod p)[X])
 (hdeg:Zbar.degree<(pol (Int.castRingHom (ZMod p)) one (D0Tape one raw (p:ℤ) G)).degree)
 (hZ:let φ:=Int.castRingHom (ZMod p)
  let D:=pol φ one (D0Tape one raw (p:ℤ) G)
  AdjoinRoot.mk D (Zbar*((pol φ one B)^2-pol φ one A*pol φ one C0))=
  AdjoinRoot.mk D (GammaActualLowerTerminal.P*(pol φ one C0)^2-pol φ one A*pol φ one B)):
 tap (Int.castRingHom (ZMod p)) one (lateZ one raw (p:ℤ) G A B C0)=Zbar:=by
 let φ:=Int.castRingHom (ZMod p)
 have hd:∀i:Fin 364,φ (one i)≠0:=by intro;simp [φ]
 let D0:=D0Tape one raw (p:ℤ) G
 let D:=pol φ one D0
 let bD:=padded (List.ofFn D0)
 obtain ⟨hm,hn,hb⟩:=D0Tape_spec φ one raw (p:ℤ) G
 have Hi:=actual_228_rem φ one raw hd (p:ℤ) G A B C0 h228.symm
 dsimp only at Hi
 have HZ:=actual_Z_230_from_228 φ one raw hd (p:ℤ) bD D hm hn hb h230.symm A B C0
 dsimp only at HZ
 have hq:φ (p:ℤ)=0:=by simp [φ]
 rw [hq,map_zero,zero_mul,add_zero] at Hi HZ
 let inv:=tap φ one (projectInvTape one raw bD (List.ofFn (projectionR one A B C0)))
 let R:=(pol φ one B)^2-pol φ one A*pol φ one C0
 let N:=GammaActualLowerTerminal.P*(pol φ one C0)^2-pol φ one A*pol φ one B
 have Hinv:(inv*R)%ₘ D=1%ₘ D:=Hi
 have Htarget:AdjoinRoot.mk D (Zbar*R)=AdjoinRoot.mk D N:=hZ
 have HU:=remainder_unique D R N inv Zbar hm hdeg Hinv Htarget
 exact HZ.trans HU
#print axioms actual_D0_modq
#print axioms actual_project_Z_modq
end RR1296D4B2ActualProjectionResidue

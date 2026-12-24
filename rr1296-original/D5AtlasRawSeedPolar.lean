import D5AtlasRawSeedLinear
namespace D5AtlasRawSeedPolar
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawSeedQuadratic D5AtlasRawSeedLinear
variable {K:Type*}[Field K][CharZero K]
theorem polar_d_exists (P:Fin 5→K)(hP:∃ k,P k≠0):∃ c r w:K,polar (Sraw c r w) P≠0:=by
  by_contra! H
  let z:Fin 15→K:=![P 0,0,0,0,0,P 1,0,0,0,P 2,0,0,P 3,0,P 4]
  have E:=quad_test z (fun c r w=>by
    convert H c r w using 1
    simp [qform,z,polar,pow_two]
    ring)
  obtain ⟨k,hk⟩:=hP
  fin_cases k
  · exact hk (by simpa [z] using E 0)
  · exact hk (by simpa [z] using E 5)
  · exact hk (by simpa [z] using E 9)
  · exact hk (by simpa [z] using E 12)
  · exact hk (by simpa [z] using E 14)
theorem polar_q_exists (P:Fin 5→K)(hP:∃ k,P k≠0):∃ c r w:K,polar P (Sraw c r w)≠0:=by
  by_contra! H
  let z:Fin 15→K:=![P 0^2,P 1^2,P 2^2,P 3^2,P 4^2,0,0,0,0,0,0,0,0,0,0]
  have E:=quad_test z (fun c r w=>by
    have J:=congrArg (fun y=>Sraw c r w 0*y) (H c r w)
    simp only [mul_zero] at J
    convert J using 1
    simp [qform,z,polar,pow_two]
    ring)
  obtain ⟨k,hk⟩:=hP
  fin_cases k
  · exact hk (square_zero (by simpa [z] using E 0 : P 0^2=0))
  · exact hk (square_zero (by simpa [z] using E 1 : P 1^2=0))
  · exact hk (square_zero (by simpa [z] using E 2 : P 2^2=0))
  · exact hk (square_zero (by simpa [z] using E 3 : P 3^2=0))
  · exact hk (square_zero (by simpa [z] using E 4 : P 4^2=0))
theorem chart_uvx (P:Fin 5→K)(hP:∃ k,P k≠0):
    (∃ c r w:K,(secant (Sraw c r w) P) 1+(secant (Sraw c r w) P) 2≠0)∧
    (∃ c r w:K,(secant (Sraw c r w) P) 0+(secant (Sraw c r w) P) 3≠0)∧
    (∃ c r w:K,(secant (Sraw c r w) P) 2-(secant (Sraw c r w) P) 1≠0):=by
  obtain ⟨a,b,c,H⟩:=two_support (![0,1,1,0,0]:Fin 5→K) P 1 2 (by decide) (by simp) (by simp)
    (by intro k h1 h2;fin_cases k <;> simp_all) hP
  obtain ⟨d,e,f,J⟩:=two_support (![1,0,0,1,0]:Fin 5→K) P 0 3 (by decide) (by simp) (by simp)
    (by intro k h1 h2;fin_cases k <;> simp_all) hP
  obtain ⟨g,h,i,M⟩:=two_support (![0,-1,1,0,0]:Fin 5→K) P 1 2 (by decide) (by simp) (by simp)
    (by intro k h1 h2;fin_cases k <;> simp_all) hP
  refine ⟨⟨a,b,c,?_⟩,⟨d,e,f,?_⟩,⟨g,h,i,?_⟩⟩
  · simpa [lin] using H
  · simpa [lin] using J
  · simpa [lin,sub_eq_add_neg,add_comm] using M
#print axioms polar_d_exists
#print axioms polar_q_exists
#print axioms chart_uvx
end D5AtlasRawSeedPolar



import D5PadicGeneralUnitPhase
import D5CayleyNorm
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
namespace D5CayleyDegree
open MvPolynomial
structure Tri (R:Type*) where
  r:R
  a:R
  e:R

variable {R:Type*}[CommRing R]
def add (v w:Tri R):Tri R:=⟨v.r+w.r,v.a+w.a,v.e+w.e⟩
def sub (v w:Tri R):Tri R:=⟨v.r-w.r,v.a-w.a,v.e-w.e⟩
def scale (k:R)(v:Tri R):Tri R:=⟨k*v.r,k*v.a,k*v.e⟩
def mul (d:R)(v w:Tri R):Tri R:=
  ⟨v.r*w.r+d*(v.a*w.e+v.e*w.a),v.r*w.a+v.a*w.r+d*v.e*w.e,v.r*w.e+v.a*w.a+v.e*w.r⟩
def one :Tri R:=⟨1,0,0⟩
def adj (d:R)(v:Tri R):Tri R:=⟨v.r^2-d*v.a*v.e,d*v.e^2-v.r*v.a,v.a^2-v.r*v.e⟩
def norm (d:R)(v:Tri R):R:=D5NormDivisibility.N d v.r v.a v.e
def delta (v w:Tri R):R:=v.e*w.a-w.e*v.a

/-- The explicit denominator polynomial in three L coordinates. -/
def Dpoly (d A:R)(L:Tri R):Tri R:=add one (scale A (mul d L L))
def Rnum (d A:R)(r s L:Tri R):Tri R:=
  sub (mul d (sub one (scale A (mul d L L))) r) (scale (2*A) (mul d L s))
def Snum (d A:R)(r s L:Tri R):Tri R:=
  add (mul d (sub one (scale A (mul d L L))) s) (scale 2 (mul d L r))
/-- One scalar bad polynomial, actual common denominator and actual Delta numerator. -/
def bad (d A:R)(r s L:Tri R):R:=
  let D:=Dpoly d A L
  norm d D*delta (mul d (Rnum d A r s L) (adj d D)) (mul d (Snum d A r s L) (adj d D))

variable {K:Type*}[Field K]
abbrev P := MvPolynomial (Fin 3) K
def B (v:Tri (P (K:=K)))(n:ℕ):Prop:=
  v.r.totalDegree≤n ∧ v.a.totalDegree≤n ∧ v.e.totalDegree≤n

theorem dm {x y:P (K:=K)}{m n:ℕ}(hx:x.totalDegree≤m)(hy:y.totalDegree≤n):
    (x*y).totalDegree≤m+n:=(totalDegree_mul _ _).trans (Nat.add_le_add hx hy)
theorem da {x y:P (K:=K)}{m n:ℕ}(hx:x.totalDegree≤m)(hy:y.totalDegree≤n):
    (x+y).totalDegree≤max m n:=(totalDegree_add _ _).trans (max_le_max hx hy)
theorem ds {x y:P (K:=K)}{m n:ℕ}(hx:x.totalDegree≤m)(hy:y.totalDegree≤n):
    (x-y).totalDegree≤max m n:=(totalDegree_sub _ _).trans (max_le_max hx hy)
theorem dp {x:P (K:=K)}{m:ℕ}(hx:x.totalDegree≤m)(n:ℕ):
    (x^n).totalDegree≤m*n:=by
  exact (totalDegree_pow _ _).trans (by rw [Nat.mul_comm m n]; exact Nat.mul_le_mul_left n hx)

theorem B_mono (v:Tri (P (K:=K))){m n:ℕ}(h:B v m)(hmn:m≤n):B v n:=
  ⟨h.1.trans hmn,h.2.1.trans hmn,h.2.2.trans hmn⟩
theorem B_add (v w:Tri (P (K:=K))){m n:ℕ}(hv:B v m)(hw:B w n):B (add v w) (max m n):=
  ⟨da hv.1 hw.1,da hv.2.1 hw.2.1,da hv.2.2 hw.2.2⟩
theorem B_sub (v w:Tri (P (K:=K))){m n:ℕ}(hv:B v m)(hw:B w n):B (sub v w) (max m n):=
  ⟨ds hv.1 hw.1,ds hv.2.1 hw.2.1,ds hv.2.2 hw.2.2⟩
theorem B_scale (k:P (K:=K))(v:Tri (P (K:=K))){m n:ℕ}(hk:k.totalDegree≤m)(hv:B v n):B (scale k v) (m+n):=
  ⟨dm hk hv.1,dm hk hv.2.1,dm hk hv.2.2⟩

theorem B_mul (d:P (K:=K))(v w:Tri (P (K:=K))){m n:ℕ}(hd:d.totalDegree≤0)(hv:B v m)(hw:B w n):
    B (mul d v w) (m+n):=by
  obtain ⟨vr,va,ve⟩:=hv
  obtain ⟨wr,wa,we⟩:=hw
  refine ⟨?_,?_,?_⟩
  · exact (da (dm vr wr) (dm hd (da (dm va we) (dm ve wa)))).trans (by omega)
  · exact (da (da (dm vr wa) (dm va wr)) (dm (dm hd ve) we)).trans (by omega)
  · exact (da (da (dm vr we) (dm va wa)) (dm ve wr)).trans (by omega)

theorem B_adj (d:P (K:=K))(v:Tri (P (K:=K))){m:ℕ}(hd:d.totalDegree≤0)(hv:B v m):
    B (adj d v) (2*m):=by
  obtain ⟨vr,va,ve⟩:=hv
  refine ⟨?_,?_,?_⟩
  · exact (ds (dp vr 2) (dm (dm hd va) ve)).trans (by omega)
  · exact (ds (dm hd (dp ve 2)) (dm vr va)).trans (by omega)
  · exact (ds (dp va 2) (dm vr ve)).trans (by omega)

theorem B_norm (d:P (K:=K))(v:Tri (P (K:=K))){m:ℕ}(hd:d.totalDegree≤0)(hv:B v m):
    (norm d v).totalDegree≤3*m:=by
  obtain ⟨vr,va,ve⟩:=hv
  have h3:((3:P (K:=K))).totalDegree≤0:=by exact le_of_eq (by simpa only [map_ofNat] using (totalDegree_C (σ:=Fin 3) (3:K)))
  unfold norm D5NormDivisibility.N
  exact (ds (da (da (dp vr 3) (dm hd (dp va 3))) (dm (dp hd 2) (dp ve 3)))
    (dm (dm (dm (dm h3 hd) vr) va) ve)).trans (by omega)
theorem B_delta (v w:Tri (P (K:=K))){m n:ℕ}(hv:B v m)(hw:B w n):
    (delta v w).totalDegree≤m+n:=by
  exact (ds (dm hv.2.2 hw.2.1) (dm hw.2.2 hv.2.1)).trans (by omega)

theorem B_one :B (one:Tri (P (K:=K))) 0:=by simp [B,one]
theorem constBound (x:K):(C x:P (K:=K)).totalDegree≤0:=by simp

/-- Actual bad polynomial degree 18, not estimated by a sample. -/
theorem actual_bad_degree (d A:K)(r s:Tri K):
    let rP:Tri (P (K:=K)):=⟨C r.r,C r.a,C r.e⟩
    let sP:Tri (P (K:=K)):=⟨C s.r,C s.a,C s.e⟩
    let L:Tri (P (K:=K)):=⟨X 0,X 1,X 2⟩
    (bad (C d) (C A) rP sP L).totalDegree≤18:=by
  let rP:Tri (P (K:=K)):=⟨C r.r,C r.a,C r.e⟩
  let sP:Tri (P (K:=K)):=⟨C s.r,C s.a,C s.e⟩
  let L:Tri (P (K:=K)):=⟨X 0,X 1,X 2⟩
  have hr:B rP 0:=⟨constBound _,constBound _,constBound _⟩
  have hs:B sP 0:=⟨constBound _,constBound _,constBound _⟩
  have hL:B L 1:=by simp [B,L]
  have hd:=constBound d
  have hA:=constBound A
  have h2:((2:P (K:=K))).totalDegree≤0:=by exact le_of_eq (by simpa only [map_ofNat] using (totalDegree_C (σ:=Fin 3) (2:K)))
  have hm:B (scale (C A) (mul (C d) L L)) 2:=B_scale _ _ hA (B_mul _ _ _ hd hL hL)
  have hD:B (Dpoly (C d) (C A) L) 2:=B_add _ _ B_one hm
  have hminus:B (sub one (scale (C A) (mul (C d) L L))) 2:=B_sub _ _ B_one hm
  have hR:B (Rnum (C d) (C A) rP sP L) 2:=by
    apply B_mono _ (B_sub _ _ (B_mul _ _ _ hd hminus hr) (B_scale _ _ (dm h2 hA) (B_mul _ _ _ hd hL hs)))
    decide
  have hS:B (Snum (C d) (C A) rP sP L) 2:=by
    apply B_mono _ (B_add _ _ (B_mul _ _ _ hd hminus hs) (B_scale _ _ h2 (B_mul _ _ _ hd hL hr)))
    decide
  exact dm (B_norm _ _ hd hD) (B_delta _ _ (B_mul _ _ _ hd hR (B_adj _ _ hd hD))
    (B_mul _ _ _ hd hS (B_adj _ _ hd hD)))

#print axioms actual_bad_degree
end D5CayleyDegree

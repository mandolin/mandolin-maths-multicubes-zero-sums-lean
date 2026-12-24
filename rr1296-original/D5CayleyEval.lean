import D5CayleyDegree
namespace D5CayleyEval
open D5CayleyDegree MvPolynomial
variable {R S:Type*}[CommRing R][CommRing S]
def mapTri (i:R→+*S)(v:Tri R):Tri S:=⟨i v.r,i v.a,i v.e⟩

theorem map_add (i:R→+*S)(v w:Tri R):
    mapTri i (add v w)=add (mapTri i v) (mapTri i w):=by simp [mapTri,add,_root_.map_add]
theorem map_sub (i:R→+*S)(v w:Tri R):
    mapTri i (sub v w)=sub (mapTri i v) (mapTri i w):=by simp [mapTri,sub,_root_.map_sub]
theorem map_scale (i:R→+*S)(k:R)(v:Tri R):
    mapTri i (scale k v)=scale (i k) (mapTri i v):=by simp [mapTri,scale,map_mul]
theorem map_mul_tri (i:R→+*S)(d:R)(v w:Tri R):
    mapTri i (mul d v w)=mul (i d) (mapTri i v) (mapTri i w):=by simp [mapTri,mul,_root_.map_mul,_root_.map_add]
theorem map_one_tri (i:R→+*S):mapTri i (one:Tri R)=one:=by simp [mapTri,one]
theorem map_adj (i:R→+*S)(d:R)(v:Tri R):
    mapTri i (adj d v)=adj (i d) (mapTri i v):=by simp [mapTri,adj,_root_.map_mul,_root_.map_sub,map_pow]
theorem map_norm (i:R→+*S)(d:R)(v:Tri R):
    i (norm d v)=norm (i d) (mapTri i v):=by simp [D5CayleyDegree.norm,D5NormDivisibility.N,mapTri,_root_.map_add,_root_.map_sub,_root_.map_mul,map_pow,map_ofNat]
theorem map_delta (i:R→+*S)(v w:Tri R):
    i (delta v w)=delta (mapTri i v) (mapTri i w):=by simp [delta,mapTri,_root_.map_mul,_root_.map_sub]

theorem map_bad (i:R→+*S)(d A:R)(r s L:Tri R):
    i (bad d A r s L)=bad (i d) (i A) (mapTri i r) (mapTri i s) (mapTri i L):=by
  simp only [bad,Dpoly,Rnum,Snum,_root_.map_mul,map_norm,map_delta,map_mul_tri,map_adj,map_add,map_sub,map_scale,map_one_tri,map_ofNat]

/-- The proven degree-18 polynomial's evaluation is exactly the
    actual triple-expression bad certificate over the original field. -/
theorem actual_bad_eval {K:Type*}[Field K](d A:K)(r s:Tri K)(v:Fin 3→K):
    let rP:Tri (MvPolynomial (Fin 3) K):=⟨C r.r,C r.a,C r.e⟩
    let sP:Tri (MvPolynomial (Fin 3) K):=⟨C s.r,C s.a,C s.e⟩
    let L:Tri (MvPolynomial (Fin 3) K):=⟨X 0,X 1,X 2⟩
    MvPolynomial.eval v (bad (C d) (C A) rP sP L)=bad d A r s ⟨v 0,v 1,v 2⟩:=by
  dsimp only
  rw [map_bad (MvPolynomial.eval v)]
  cases r <;> cases s <;> simp [mapTri]

#print axioms map_bad
#print axioms actual_bad_eval
end D5CayleyEval

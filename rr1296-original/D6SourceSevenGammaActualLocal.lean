import D6SourceSevenGammaCoreOrder2
import D6SourceSevenGammaFaceAll
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
theorem gamma_actual_seed_order2 (U V a b e s t h d:R[X])
 (u0 v0 j0 α A B E h0:R)(huv:u0*v0= -j0^2)(hv0:v0≠0)(hj0:j0≠0)
 (hU:U.eval 0=u0)(hV:V.eval 0=v0)(ha:a.eval 0=gammaAB j0 α A B E)
 (hb:b.eval 0=gammaBA v0 α A B E)(he:e.eval 0=j0*(B+E))(hs:s.eval 0=v0*(B-E))
 (ht:t.eval 0=j0*h0)(hh:h.eval 0=h0)(hd:d.eval 0=4*α^3)(k:Fin 5):
 let D:=faceD U V a b e s
 let m:=t*t+U*V*h*h
 let L:=faceL U V d m e s
 let f0:=faceF0 U V a b e s L
 let g0:=faceG0 U V a b e s L
 X^2∣coreSeed U V t h D m
  (seedR U V d f0 (D*a) (D*e) g0 (D*b) (D*s))
  (seedI U V d f0 (D*a) (D*e) g0 (D*b) (D*s))
  (seedJ U V d f0 (D*a) (D*e) g0 (D*b) (D*s)) k:=by
 dsimp only
 let D:=faceD U V a b e s
 let m:=t*t+U*V*h*h
 let L:=faceL U V d m e s
 have hm:m.eval 0=0:=by simp [m,ht,hh,hU,hV,huv];ring
 have hd0:D.eval 0=faceD u0 v0 (gammaAB j0 α A B E) (gammaBA v0 α A B E) (j0*(B+E)) (v0*(B-E)):=by
   simp [D,faceD,hU,hV,ha,hb,he,hs]
 have hL:L.eval 0=faceL u0 v0 (4*α^3) 0 (j0*(B+E)) (v0*(B-E)):=by
   simp [L,faceL,hU,hV,hd,hm,he,hs]
 have pm:=gamma_face_pm_all u0 v0 j0 α A B E huv
 dsimp only at pm
 let K:=2*(D.eval 0)*v0*j0
 rcases pm with ⟨p0,p1,p2,q0,q1,q2⟩
 apply gamma_core_order2 (j:=C j0) (α:=α) (K:=K) (A:=A) (B:=B) (E:=E)
 · simpa [hV] using hv0
 · simpa using hj0
 · simp [hU,hV,huv]
 · simp [ht,hh]
 · exact hd
 · simpa [K,D,m,L,faceF0,faceG0,faceP,hU,hV,ha,hb,he,hs,hL,hd0,hd,hm] using p0
 · simpa [K,D,faceD,hU,hV,ha,hb,he,hs,hd0] using p1
 · simpa [K,D,faceD,hU,hV,ha,hb,he,hs,hd0] using p2
 · simpa [K,D,m,L,faceF0,faceG0,faceP,hU,hV,ha,hb,he,hs,hL,hd0,hd,hm] using q0
 · simpa [K,D,faceD,hU,hV,ha,hb,he,hs,hd0] using q1
 · simpa [K,D,faceD,hU,hV,ha,hb,he,hs,hd0] using q2
#print axioms gamma_actual_seed_order2
end AtlasD6SevenActual

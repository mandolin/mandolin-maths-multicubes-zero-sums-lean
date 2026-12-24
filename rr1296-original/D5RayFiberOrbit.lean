import D5RaySameTarget
namespace D5RayFiberOrbit
open D5RaySigned D5RayOrbit

/-- A single admissible element in the prescribed abelian ray fiber
    has return and no sign flip simultaneously on all root orbits. -/
theorem same_ray_fiber_no_flip {A:Type*}[CommGroup A]
    (H:G→Prop)(f:G→A)
    (hM:∀a b,H a→H b→H (mul a b))
    (hI:∀a,H a→H (inv a))
    (hfM:∀a b,H a→H b→f (mul a b)=f a*f b)
    (hfI:∀a,H a→f (inv a)=(f a)⁻¹)
    (h g:G)(hh:H h)(hg:H g)(h3:threeCycle h):
    ∃k:G,H k ∧ f k=f g ∧ admissible k ∧
      ∀i:Fin 3,iterPos k i (orbitLen k i)=i ∧ iterSign k i (orbitLen k i)=false := by
  obtain ⟨k,hk,hkA,hkf⟩:=abelian_ray_fiber H f hM hI hfM hfI h g hh hg h3
  exact ⟨k,hk,hkf,hkA,fun i=>⟨orbit_return k i,(admissible_no_flip k).mp hkA i⟩⟩

#print axioms same_ray_fiber_no_flip
end D5RayFiberOrbit

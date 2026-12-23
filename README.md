# Multicubes — zero sums

Lean 4 formalization project for integer polynomial parametrizations of zero sums of cubes.

Status: RR1296 geometric witness milestone verified in Lean 4.30.0; no complete integer coverage theorem is claimed verified.

The unconditional theorem `Multicubes.rrEllipticWitness` and the injectivity theorem `Multicubes.rrQuadComplex4_injective` in `Multicubes/RR1296AggregateFinal.lean` passed [CI run 51331874157](https://github.com/mandolin/mandolin-maths-multicubes-zero-sums-lean/actions/runs/51331874157) at commit `50b5fd50b95c9134f8d6758d7fdcc92db59610b5`. Both depend only on `propext`, `Classical.choice`, and `Quot.sound`. The witness simultaneously satisfies the elliptic locus, active unit conditions and all 1296 designated leading determinant nonvanishing conditions. This is not a proof of the full integer parametrization coverage theorem. Remaining integration and coverage obligations are tracked separately. External verification order: Prove2Me, then Palomar.

# RR1296 D3/D6 staged integration

Target: Lean 4.30.0, repository-pinned Mathlib. Independent of completed D12-C.

- 577 imported source modules, including the additional eight D6 modules and sixteen kernel/residual D3 modules.
- CI compiles 441 dependency-closed modules: 427 D6 modules and 14 additional D3 modules. The remaining 136 D3 modules are staged but excluded from CI until the missing original provider RR1296D4AProjectionRootClassification and its transitive dependencies are supplied; see blocked-d3.txt.
- The later supplied revision of D6GammaExpression is used where upstream packs overlap.
- D6 mathematical identities and single-active-slot statements are distinct from exact reproduction of the original Python circuit. The highest-place formal denominator record is known to differ from the original Python source. Original-source port-by-port equivalence and actual denominator-clearing output remain pending; no full production-program equivalence is claimed.
- OldRows remains a stated condition; multiple active slots and full integer coverage remain open in this integration.
- No CI success is claimed until the workflow actually passes. Audit rejects axioms outside propext, Classical.choice, Quot.sound in all included #print axioms output.

The 16 kernel/residual modules retain the original local theorem hypotheses. Their exact inverse statements are for the current Lean circuit; domain-value equivalence does not establish original Python symbol-by-symbol or denominator-clearing multiplier equivalence. Re-audit after the upstream high-padding fix is required. The raw private archives and local logs are not published.

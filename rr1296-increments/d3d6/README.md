# RR1296 staged D3/D4A/D6 integration

Target Lean 4.30.0, pinned repository Mathlib. No rerun of the C/D12-C 1296 certificates.

- 729 source modules in a dependency-closed build order (577 existing, 13 D4A, 139 old prerequisites including the main-label adapter). This is a source dependency check, not a successful Lean build.
- Separate D4A workflow compiles its 154-module closure (the 13 new D4A modules, 139 older providers, and two existing D6 providers). It does not depend on the rest of the D6 workflow.
- Original 4.33.1 D3 baseline names from Multicubes are isolated in D3Isolated. The label adapter uses the actual main RRLabel, rrWeight and rrN without redefining them. Old shape declarations are retained in the isolated namespace; their complete declaration identity to main C requires a future formal seam audit. No existing main source overwritten.
- All 136 previously blocked D3 modules now have a source dependency order; CI still must verify elaboration and axiom audits. No whole-coverage claim.
- D6 mathematical identities are distinct from exact Python reproduction: highest-place formal denominator record differs from original source; exact producer equivalence is pending. D3 inverse statements are about the current Lean circuit, not original-Python symbol-by-symbol or clearing multiplier equivalence.
- OldRows remains a condition; multiple active slots and full integer coverage remain open. Audit rejects axioms outside propext, Classical.choice, Quot.sound. Raw private archives and logs are not published.

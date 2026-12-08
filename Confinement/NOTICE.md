# Third-party code

The .lean files in this folder are by Bharath G. Srivats, Apache License 2.0 (see LICENSE).
Source: https://github.com/bharathsrivats/fisher-lorentz-formalization
Commit: 43ed001196379b1a9421e77cdb03144209210a5a  (copied 2026-12-08)
Only the `Confinement` library without `Audit.lean` was copied.

Modified to build with Lean/Mathlib v4.36.0 instead of v4.33.0 (no statements changed):
  Expansion.lean   Finset.prod_le_prod -> Finset.prod_le_prod₀
  Clustering.lean  measurable_pi_lambda -> Measurable.of_eval;
                   explicit function arguments for four uses of integrable_dup

The area law proved here is their work, not this project's.

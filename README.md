# Generalized quadrangles of order (s, s² − s)

Formalization of Eric Swartz's revised ten-page manuscript GQnonexistence(2).pdf, dated 28 December 2026. The source is pinned to Lean 4.19.0 and mathlib v4.19.0. The full commit of mathlib is c44e0c8ee63ca166450922a373c7409c5d26b00b. All dependencies are recorded in lake-manifest.json.

## Changes for the ten-page revision

The theorem statements and hypotheses are unchanged. The main file now follows the proof of Lemma 2.6(ii) in the order printed on page 8. The proof of Equation (1) on page 9 explicitly invokes Lemma 2.7. The public names from the earlier version are preserved.

| Page | Manuscript | Formal check |
| --- | --- | --- |
| 1 | Both sets are nonempty | `Swartz.IsGQ.inhabited` and `Swartz.IsGQ.lines_nonempty` |
| 2 | The perpendicular consists of points collinear with every member of the set | `GQ.mem_perp`, `GQ.perp_singleton`, `GQ.perp_triple` |
| 4–5 | Lemma 2.3(iv) holds for every q, including p | `GQ.F_at_root` has no condition on q |
| 6 | Lemma 2.4(iv)–(v) | `GQ.KLinear_root`, `GQ.K_projection`, `GQ.K_entries` |
| 7 | Lemma 2.6(i) sums over q-perp | `GQ.D_on_root` uses `G.cone a` with a = q |
| 8 | Reproduction evaluates at p, and the vector vanishes there | `GQ.D_cross` applies `GQ.K_pair` at p, then `GQ.D_at_root` |
| 8 | Self-adjointness and scaling on the target | `GQ.D_norm` uses `GQ.F_selfAdjoint` and `GQ.F_fixes` |
| 9 | Equation (1) and trace | `GQ.cone_product`, `GQ.idempotent`, `GQ.trace_formula` |

## Reproduce the check

Unzip the archive. From the SwartzGQ directory containing lakefile.toml, with Lean's elan and Git installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads precompiled mathlib dependencies. The first build on a new computer needs internet access unless those dependencies and the toolchain are already available. No generated project binaries are shipped. The finite examples can take longer than the general proof.

The expected build message is `Build completed successfully.` The audit prints the incidence axioms, public theorem statements, and transitive axiom dependencies. With Bash and Python 3 you can instead run `bash verify.sh` after fetching the cache. This runs the build and checks all 149 axiom reports against the allowlist of `propext`, `Classical.choice`, and `Quot.sound`. The included verification.txt records a successful run. Some declarations use fewer axioms. There is no use of `sorry`, `admit`, custom axioms, or `native_decide`. The finite checks use `decide +kernel`.

For the manuscript proof alone run `lake build SwartzGQ`. To re-elaborate its source directly, use `lake env lean SwartzGQ.lean`. This file imports only mathlib. The examples and audit depend on the main file, never the reverse.

## Public results

All public statements quantify over arbitrary finite point and line types. The relation `I : P → L → Prop` need not have a supplied decision procedure.

| Manuscript | Declaration |
| --- | --- |
| Point-line axioms | `Swartz.IsGQ` |
| Duality | `Swartz.IsGQ.dual` |
| Main theorem, s ≥ 3 | `Swartz.theorem_1_1` |
| Dual nonexistence, t ≥ 3 | `Swartz.dual_theorem_1_1` |
| Corollary, t < s² implies t ≤ s² − s − 1 when s ≥ 3 | `Swartz.corollary_1_2` |
| Divisibility and both Higman inequalities | `Swartz.parameter_bounds` |
| Order (2, 2) | `Swartz.Small.example_2_2` in Examples.lean |
| Bound attained at (3, 5) | `Swartz.Sharp.example_3_5_incidence` in Examples.lean |

The revised draft explicitly requires nonempty point and line sets. Lean takes point nonemptiness as a field. The degree t+1 is positive, so line nonemptiness follows in the same generality. The conversions `Swartz.IsGQ.toGQ` and `GQ.incidence_axioms` connect the point-line presentation and the line-set model. The first conversion uses positive line order so that distinct lines have distinct point sets.

## Reading the proof

The following names belong to the GQ namespace. All weights and matrix entries lie in ℚ. The notation `G.cone p` includes p. The perpendicular of a set is its common neighborhood, as defined on page 2. In particular, `G.centers p x y` is an intersection of three closed neighborhoods. The parameter equation in the projection lemmas is written as t = s(s−1) in ℚ to avoid truncated subtraction. The final statements use the natural numbers and the printed s² − s.

| Paper | Principal declarations |
| --- | --- |
| Section 2, spaces | `Balanced`, `Root`, `balancedSpace`, `rootSpace`, `balanced_iff_eigen` |
| Lemma 2.1 | `total_zero`, `cone_sum` |
| Lemma 2.2 | `e_values`, `e_bal`, `e_pair` |
| Lemma 2.3 | `F_eval`, `F_pair`, `F_selfAdjoint`, `F_root`, `F_fixes`, `F_projection`, `F_at_root` |
| Lemma 2.4 | `K_root`, `K_pair`, `K_gram`, `K_symm`, `KLinear_matrix`, `K_projection`, `K_entries` |
| Lemma 2.5 | `Dmap`, `D_root`, `D_at_root` |
| Lemma 2.6 | `root_pair_K`, `D_on_root`, `D_cross`, `D_norm`, `deficit_identity`, `deficit_nonnegative` |
| Lemma 2.7 | `sum_deficits`, `line_lower`, `saturated`, `lemma_2_7` |
| Equation (1) | `cone_product` |
| Section 3 | `compression`, `idempotent`, `trace_nat`, `compression_trace`, `trace_formula`, `impossible_trace`, `obstruction` |
| Corollary 1.2 | `full_idempotent`, `multiplicity`, `classical_gap`, `corollary_1_2` |

The definition `G.D p q f` keeps the base point p explicit. Its restriction `Dmap` is a linear map from the root space at p to the root space at q. Orthogonal projection over ℚ is expressed using the ordinary dot product, membership of the image, identity on the target, and orthogonality of the residual. Lemma 2.7 is obtained from saturation by the equality case in Lemma 2.6, and used in Equation (1).

The classical bound cited for the corollary is proved internally. The trace of the full balanced projection gives an integer r satisfying (s+t)r = s²(st+1). For d = s² − t, this forces s+t to divide d(2s−d). If 0 < d < s then 0 < d(2s−d) < s+t. Theorem 1.1 excludes the remaining equality d = s.

Examples.lean verifies the pairs and partitions model on a six-set for (2, 2). For (3, 5) it uses 64 six-bit vectors and the translates of six four-element subspaces. The two examples are independent of the obstruction. Historical statements about other authors, their classifications and their automorphism results are outside the formalization.

The main source adapts the earlier GQNonexistence.lean and a point-count calculation from GQTriadMoments.lean in the author's saved work. Those files are not required for this project. They use overlapping declaration names, so keep them out of this project's imports.

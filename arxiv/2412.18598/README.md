# Relative Sizes of Iterated Sumsets (`arXiv:2412.18598`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to `main.tex` in `arXiv:2412.18598v3` (revised 2025-01-05).

### 1. Ambient group in Theorem 1.2 (`main.tex`, line 113)

- **Source statement**: Theorem 1.2 states "there exist finite subsets `A_1, ..., A_n ⊆ G`", leaving `G` unbound even though the surrounding discussion (lines 110 and 118) explicitly specifies the integer setting `ℤ` (and notes the general infinite-abelian-group case as an open problem).
- **Counterexample**: `erratum_thm_extension_finite_group` in [`Extension.lean`](Papers/arxiv_2412_18598/Extension.lean) shows that for `G = ZMod 2`, `n = 2`, `H = 1`, `τ 0 = ![1, 2]`, and `τInf = ![2, 1]`, no `A : Fin 2 → Finset (ZMod 2)` satisfies both the order-`1` and higher-order conditions.
- **Amended formalization**: `thm_extension` in [`Extension.lean`](Papers/arxiv_2412_18598/Extension.lean) takes `A : Fin n → Finset ℤ`, matching the integer setting of lines 110, 118, and Section 3.

### 2. Parameter range for `Z(u, v_i, w)` (`main.tex`, lines 242–243)

- **Source statement**: Section 3.1 chooses `u, v_1, ..., v_n, w` satisfying
  `max((h + 1) * u, w / (h + 2)) ≤ v_1 < ... < v_n ≤ min((h + 2) * u, w / (h + 1))`.
- **Discrepancies**:
  1. When `(h + 1) * u < v_i` and `(h + 1) * v_i < w`, the inner intervals of `h • Z(u, v_i, w)` do not overlap, so `#(h • Z(u, v_i, w))` takes the constant value `(h + 1)^2 * (h * u + 1)` rather than strictly increasing with `v_i`. `erratum_Z_bounds_counterexample` in [`Extension.lean`](Papers/arxiv_2412_18598/Extension.lean) exhibits `h = 2, u = 10, v₁ = 33, v₂ = 34, w = 130`, where all stated inequalities hold yet `#(2 • Z(10, 33, 130)) = #(2 • Z(10, 34, 130))`. The intended inner interval is `h * u < v_i ≤ (h + 1) * u`.
  2. Equality at the right endpoint `(h + 1) * v_n = w` allows outer translates at order `h` to touch, lowering `#(h • Z(u, v_n, w))`. `erratum_Z_endpoint_counterexample` in [`Extension.lean`](Papers/arxiv_2412_18598/Extension.lean) exhibits `h = 2, u = 10, v₁ = 33, v₂ = 34, w = 102`, where the weak inequality `(h + 1) * v₂ ≤ w` holds yet `#(2 • Z(10, 34, 102)) < #(2 • Z(10, 33, 102))`. Thus the upper outer bound must be strict: `(h + 1) * v_i < w`.
- **Amended formalization**: `card_nsmul_nestedTwoIntervalSet_strictMono`, `card_nsmul_nestedTwoIntervalSet_eq_of_lt`, `nsmul_nestedTwoIntervalSet_eq_Icc_of_gt`, and explicit common-`w` parameters `extW`, `extU`, `extV` in [`Extension.lean`](Papers/arxiv_2412_18598/Extension.lean) use `h * u < v_i ≤ (h + 1) * u` and `w ≤ (h + 2) * v_i`, `(h + 1) * v_i < w` (indexed by `h : Fin H` for sumset order `(h : ℕ) + 1`).

### 3. Multiplicity ordering in the proof of Proposition 2.3 (`main.tex`, lines 179–181)

- **Source text**: The proposition statement itself is true as stated (`prop_putting_together_the_pieces` in [`MainTheorem.lean`](Papers/arxiv_2412_18598/MainTheorem.lean)). However, the proof text chooses increasing multiplicities `μ_1 < ... < μ_H` and states that the `j > h` factor is independent of `k`.
- **Note**: Condition (2) gives `|h' B_{j,i}|` constant for `h' > j`, meaning that at sumset order `h` it is the `j < h` factors that are constant across `k`, while the `j > h` factors can vary and must be dominated by choosing `μ_1 > ... > μ_H` in decreasing order. `erratum_putting_pieces_increasing_mu` in [`Alternative.lean`](Papers/arxiv_2412_18598/Alternative.lean) constructs `B : Fin 2 → Fin 2 → Finset ℤ` satisfying both hypotheses of Proposition 2.3 for which `#(1 • B 1 (σ 1 0)) ≠ #(1 • B 1 (σ 1 1))` and every choice `μ₀ < μ₁` inverts the desired order at `h = 1`.

### 4. Index-count and gap phrasing in Sections 4.2–4.3 (`main.tex`, lines 362, 369, 394)

- **Source text**:
  1. Line 362 writes `ω(C) ⊆ [d M^{C_max + γ + 1}]` (missing `+ 1` on `d`, since `[d] = {0, ..., d}` has `d + 1` indices).
  2. Line 369 defines `h' := ⌊h / d⌋` instead of `⌊h / (d + 1)⌋`. When `d = 1`, `(d + 1) * h' = 2 * h > h`, so `∑_{i=0}^d h' (M^{α_i} · [M])` need not be contained in `h • A`. `erratum_lem_sumset_at_scales_h_div_d` in [`Alternative.lean`](Papers/arxiv_2412_18598/Alternative.lean) exhibits `d = 1, α = ![0, 1], γ = 2, M = 4, h = 16`, where `320` belongs to the `h'`-sumset with `h' = h / d = 16` while `h • A ⊆ [0, 256]`. Using `h' := ⌊h / (d + 1)⌋` in [`ScaleEstimate.lean`](Papers/arxiv_2412_18598/ScaleEstimate.lean) yields the full lower bound in `lem_sumset_at_scales`.
  3. Line 394 states that adjacent elements never differ by `γ_r` or `γ_r + 1`, whereas Lemma 4.4 assumes the pairwise gap condition `|α_i - α_j| ≤ γ - 1 ∨ γ + 2 ≤ |α_i - α_j|` (which holds for the generalized arithmetic progressions constructed in Proposition 4.5).

## Source & Attribution

- **Title**: *Relative sizes of iterated sumsets*
- **Author(s)**: Noah Kravitz
- **Copyright**: Copyright © 2025 Noah Kravitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.18598 (`arXiv:2412.18598v3`, revised 2025-01-05); DOI: https://doi.org/10.1016/j.jnt.2025.01.007; *Journal of Number Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2412.18598v3`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Noah Kravitz's paper *Relative sizes of iterated sumsets* (`arXiv:2412.18598v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All theorems, propositions, and lemmas from Sections 1–4 of the paper are formalized on standard Mathlib additive-group and finset sumset types (`Finset G`, `h • A`, `Equiv.Perm (Fin n)`), using the coordinatewise relative-order predicate `HasSameRelOrder`. Two minor statement adjustments in Section 3 (making the ambient group `ℤ` explicit in `thm_extension` and correcting the parameter bounds on `v_i` in `Z(u, v, w)`) and two minor proof-step slips in Sections 2.2 and 4.2 are documented with compiling Lean counterexamples in `## Formalization Notes`.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Preliminaries, relative order, Freiman map | [`Basic.lean`](Papers/arxiv_2412_18598/Basic.lean) | `HasSameRelOrder`, `nsmul_piFinset`, `nsmul_union_eq_biUnion`, `nsmul_Icc_int`, `baseBHom`, `card_nsmul_image_baseBHom` |
| Section 2.1 (Theorem 1.1) | [`MainTheorem.lean`](Papers/arxiv_2412_18598/MainTheorem.lean) | `thm_main` |
| Section 2.2 (Proposition 2.3) | [`MainTheorem.lean`](Papers/arxiv_2412_18598/MainTheorem.lean) | `prop_putting_together_the_pieces_uniform`, `prop_putting_together_the_pieces` |
| Section 2.3 (Proposition 2.1) | [`MainTheorem.lean`](Papers/arxiv_2412_18598/MainTheorem.lean) | `sparseZModSet`, `nsmul_sparseZModSet_eq`, `card_nsmul_sparseZModSet_lt`, `card_nsmul_sparseZModSet_eq_pow`, `prop_positive` |
| Section 2.4 (Proposition 2.2) | [`MainTheorem.lean`](Papers/arxiv_2412_18598/MainTheorem.lean) | `twoIntervalSet`, `nsmul_twoIntervalSet_eq_biUnion`, `card_nsmul_twoIntervalSet_lt`, `nsmul_twoIntervalSet_eq_Icc`, `prop_zero` |
| Section 3.1 (`Z(u, v, w)`) | [`Extension.lean`](Papers/arxiv_2412_18598/Extension.lean) | `nestedTwoIntervalSet`, `card_nsmul_nestedTwoIntervalSet_strictMono`, `card_nsmul_nestedTwoIntervalSet_eq_of_lt`, `nsmul_nestedTwoIntervalSet_eq_Icc_of_gt`, `extW`, `extU`, `extV` |
| Section 3.2 (Theorem 1.2) | [`Extension.lean`](Papers/arxiv_2412_18598/Extension.lean) | `image_baseBHom_piFinset_Icc`, `thm_extension` |
| Section 4.1 (Lemma 4.2, Lemma 4.3) | [`ScaleEstimate.lean`](Papers/arxiv_2412_18598/ScaleEstimate.lean) | `lem_sumset_of_union`, `lem_sumset_full_expansion`, `card_add_eq_mul_of_gap` |
| Section 4.2 (Lemma 4.4) | [`ScaleEstimate.lean`](Papers/arxiv_2412_18598/ScaleEstimate.lean) | `clumpRel`, `clumpSetoid`, `clumpExponent`, `lem_sumset_at_scales`, `lem_sumset_at_scales_pow` |
| Section 4.3 (Proposition 4.5, Theorem 4.1) | [`Alternative.lean`](Papers/arxiv_2412_18598/Alternative.lean) | `altGamma`, `altAlpha`, `prop_main_construction`, `thm_old` |
| Counterexamples for source notes | [`Extension.lean`](Papers/arxiv_2412_18598/Extension.lean), [`Alternative.lean`](Papers/arxiv_2412_18598/Alternative.lean) | `erratum_thm_extension_finite_group`, `erratum_Z_bounds_counterexample`, `erratum_Z_endpoint_counterexample`, `erratum_putting_pieces_increasing_mu`, `erratum_lem_sumset_at_scales_h_div_d` |

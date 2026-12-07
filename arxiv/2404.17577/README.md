# Formalization of `arXiv:2404.17577` (Roon–Sims)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of Eric B. Roon and Robert Sims, *"On Quasi-Locality and
Decay of Correlations for Long-Range Models of Open Quantum Spin Systems"* (`arXiv:2404.17577v1`,
*J. Phys. A: Math. and Theor.* 2024, DOI `10.1088/1751-8121/ad8609`), from
`RoonSims_26.04.2024.tex`.

## Formalization Notes

Formal verification of Eric B. Roon and Robert Sims, *"On Quasi-Locality and Decay of Correlations
for Long-Range Models of Open Quantum Spin Systems"* (`arXiv:2404.17577v1`,
`RoonSims_26.04.2024.tex`, DOI `10.1088/1751-8121/ad8609`)
uncovered five minor mathematical discrepancies in the compiled source preprint. Each is proved as
an explicit counterexample theorem on canonical quantum spin/operator carriers alongside its sharp
amended theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Corollary 2.3 — finite-range `F`-norm upper bound**
   - **Location**: Section 2.2, Corollary 2.3, Eqs. (2.32) and (2.34).
   - **Note**: Counting subsets `Z ⊆ b_x(R₀)` containing both `x` and `y` yields
     `2^(|b_x(R₀)| - 1)` when `x = y` (rather than `2^(|b_x(R₀)| - 2)`), and `ν`-regularity
     (Eq. (2.14)) gives `|b_x(R₀)| ≤ κ (⌊R₀⌋ + 1)^ν` (rather than `κ R₀^ν` for
     non-integer `R₀ > 0` or `κ R₀^ν - 2`).
   - **Counterexample & Repair (`Papers/arxiv_2404_17577/LongRangeLRB.lean`)**:
     - `Papers.arxiv_2404_17577.cor_frLRB_frub_literal_counterexample` provides a counterexample to
       the literal Eq. (2.32) bound on a 1-site `Unit` spin system with `F ≡ 1`, `κ = ν = R₀ = 1`.
     - `Papers.arxiv_2404_17577.cor_frLRB_frub` proves the sharp bound
       `‖ℒ‖_F ≤ ‖ℒ‖_∞ * 2^(κ (⌊R₀⌋ + 1)^ν - 1) / F(R₀)` (`cor_frLRB_frub_one_add` gives the
       `(1 + R₀)^ν` form). The second part, Eq. (2.33), holds verbatim (`cor_frLRB_strong_LRB`).

2. **Theorem 2.6 — missing factor `κ` in the explicit constant in Eq. (2.51)**
   - **Location**: Section 2.2, Theorem 2.6, Eq. (2.51) vs. proof display Eq. (2.59).
   - **Note**: Proof display Eq. (2.59) carries a factor `κ` inside the second summand multiplying
     `2^(2 α_ε) 2^(1 - δ) (c_ε + C_F) / C_F`, which was dropped when transcribing to the theorem
     statement Eq. (2.51).
   - **Formalization (`Papers/arxiv_2404_17577/LongRangeLRB.lean`)**:
     - `Papers.arxiv_2404_17577.thm_poly_dec_lrb_explicit` proves Eq. (2.50) with the exact explicit
       constant from Eq. (2.59), and `thm_poly_dec_lrb` proves the existential statement Eq. (2.50).

3. **Theorem 2.9 — factor of `2` in Eq. (2.72) vs. Eq. (2.77) and `R = r` at `r = 1`**
   - **Location**: Section 2.3, Theorem 2.9, Eq. (2.72) vs. proof display Eq. (2.77).
   - **Note**: Equation (2.72) writes `κ 2^(2 α_ε) 2^(1 - δ)` inside `C`, whereas the proof
     estimate Eq. (2.77) gives `κ 2^(2 α_ε) 2^(2 - δ)` (a factor of `2` larger; when `α_ε < δ`, the
     combined `|X(r)|` factor `2 * 2^α_ε` in the first line of Eq. (2.77) exceeds
     `2^(2 α_ε) 2^(1 - δ)`). Because `1 + α_ε < 2 α_ε + (2 - δ)` holds unconditionally for
     `α_ε > 0` and `δ < 1`, the Eq. (2.77) constant holds universally. Separately, under the choice
     `R = r^(1 - δ)` in the proof of Theorem 2.9, the proof states `R < r` and `d(X, Z) > r - R > 0`
     for all `r ≥ 1`, whereas at `r = 1` equality `R = r = 1` holds (`d(X, Z) > r - R ≥ 0` remains
     valid and supports the same Theorem 2.1 application).
   - **Formalization (`Papers/arxiv_2404_17577/StrictlyLocalPoly.lean`, `CorrelationDecay.lean`,
     `FixedPointCorrelations.lean`)**:
     - `Papers.arxiv_2404_17577.slPolyConst` uses the unconditional Eq. (2.77) constant;
       `thm_sl_app_poly_dec_explicit`, `thm_sl_app_poly_dec`,
       `thm_sl_app_poly_dec_decoupled_explicit`, `lem_poly_cor_dec`, `lem_poly_cor_dec_decoupled`,
       and `lem_poly_cor_dec_2` all establish the corresponding bounds with `slPolyConst`.

4. **Theorem 3.2 — interaction terms bridging `X(r)` and `Y(r)` inside `(X ∪ Y)(r)`**
   - **Location**: Section 3.1, Theorem 3.2, Eqs. (3.2)–(3.3) and proof Eq. (3.6).
   - **Note**: Proof Eq. (3.6) asserts `T_t^{(X ∪ Y)(r)}(A B) = T_t^{X(r)}(A) T_t^{Y(r)}(B)`
     when `d(X, Y) > 2r` (so `X(r)` and `Y(r)` are disjoint). Because `(X ∪ Y)(r) = X(r) ∪ Y(r)`
     still contains pairs of sites with one endpoint in `X(r)` and one in `Y(r)`, dissipative terms
     `L_Z` supported on bridging sets `Z ⊆ X(r) ∪ Y(r)` remain active in `T_t^{(X ∪ Y)(r)}`. Thus
     Eq. (3.2) does not hold as stated with the coupled error `corrGen` (`C_{A,B}^Λ(r, t)` using
     `T_t^{(X ∪ Y)(r)}(A B)`), even for a product initial state and zero `corrGen`.
   - **Counterexample & Repair (`Papers/arxiv_2404_17577/SpatiallyDecayingCounterexample.lean`,
     `SpatiallyDecayingStates.lean`, `StrictlyLocal.lean`, `StrictlyLocalPolyDecoupled.lean`,
     `CorrelationDecay.lean`, `FixedPointCorrelations.lean`)**:
     - `Papers.arxiv_2404_17577.thm_g_decaying_literal_counterexample` constructs a concrete
       2-qutrit counterexample on `ℤ` (`Λ = {0, 3}`, `X = {0}`, `Y = {3}`, `r = 1`, `t = 1`) with
       product state `ω` and pure-dephasing bridging interaction where `G = 0`, `corrGen = 0`, yet
       `|ω(T_1^Λ(A B)) - ω(T_1^Λ(A)) ω(T_1^Λ(B))| = 1 - e^(-2) > 0`.
     - `Papers.arxiv_2404_17577.thm_g_decaying` proves the adjusted formulation replacing `corrGen`
       with the decoupled approximation error `corrGenDecoupled` (which measures
       `‖T_t^Λ(A B) - T_t^{X(r)}(A) T_t^{Y(r)}(B)‖`), supported by `thm_gen_sl_app_decoupled`,
       `thm_sl_app_poly_dec_decoupled_explicit`, `lem_gen_cor_dec_decoupled`,
       `lem_poly_cor_dec_decoupled`, `lem_gen_fp_dec`, and `lem_poly_cor_dec_2`.

5. **Theorem A.8 — uniqueness of fixed density matrix in `(b)`**
   - **Location**: Appendix A, Theorem A.8.
   - **Note**: Condition `(b)` asks only for the existence of *a* fixed density matrix `ρ_π`
     without uniqueness, under which the fixed-point projection `P₀` of `T_t^†` need not be rank
     one, and `(b) → (a)` fails.
   - **Counterexample & Repair (`Papers/arxiv_2404_17577/RapidMixing.lean`)**:
     - `Papers.arxiv_2404_17577.thm_rapid_mixing_literal_counterexample` exhibits `L = 0` on
       `M₂(ℂ)` (`T_t = id`, `P₀ = id`): `(1/2) I` is a fixed density matrix, there are no nonzero
       periodic points, and `η(T_t^†) = 0 → 0`, yet `T'_t` has no dynamical fixed point.
     - `Papers.arxiv_2404_17577.thm_rapid_mixing` proves the sharp equivalence `(a) ↔ (b')`
       requiring uniqueness of the fixed density matrix `ρ_π`, complemented by the completely
       depolarizing witness `thm_rapid_mixing_nonvacuity_finTwo`.

## Source & Attribution

- **Title**: *On Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems*
- **Author(s)**: Eric B. Roon, Robert Sims
- **Copyright**: Copyright © 2024 Eric B. Roon, Robert Sims (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17577v1 (`arXiv:2404.17577v1`, canonical: https://arxiv.org/abs/2404.17577); DOI: https://doi.org/10.1088/1751-8121/ad8609; J. Phys. A: Math. and Theor. (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes 100% of compiled definitions, lemmas, propositions, theorems, corollaries,
  and remarks in `RoonSims_26.04.2024.tex`, including full constructive and operator-algebraic
  proofs of completely positive / unital contractivity (`‖T_t‖_{cb} ≤ 1`) via trace-adjoint duality
  with `Matrix.gklsGenerator` and Paulsen's CB norm theorem, all finite-range/long-range/strictly
  local Lieb–Robinson bounds, Section 3 correlation decay for spatially decaying and steady states,
  and the Appendix A rapid-mixing semigroup theory (Theorem A.1 and Theorem A.8). Five minor
  mathematical discrepancies in the source preprint are proved with explicit counterexamples and
  adjusted formulations; see [Formalization Notes](#formalization-notes).

## Module Map

- Top-level export: `Papers/arxiv_2404_17577.lean` (`Papers.arxiv_2404_17577`)
- Reusable upstream library leaf: `PaperLib/Analysis/Subadditive/ContinuousFekete.lean`
  (positive-argument subadditive functions and continuous-time Fekete's lemma)

### Section 2 — Locality and Lieb–Robinson Bounds
- `Papers/arxiv_2404_17577/Setup.lean`: finite-subset metric geometry (`setDist`, `setDiam`,
  `localInflation`), decay functions `IsFFunction`, `fNorm`, `convConst`, `tailDecay`, and
  `IsNuRegular` / `IsNuSurfaceRegular` (Eqs. (2.14) and (2.16)).
- `Papers/arxiv_2404_17577/DecayBounds.lean`: power-law decay `powerLawF`, `cEpsilon`, `expTail`,
  convolution and tail bounds (Section 2.1–2.3, including Eqs. (2.13), (2.40), (2.53)–(2.55),
  (2.57), and (2.60)–(2.61)).
- `Papers/arxiv_2404_17577/LocalAlgebra.lean`: `Config`, `LocalAlg`, `localInclusion`,
  `extendMap` with CB norm invariance (Eq. (2.9)), and `IsCBZero` / `commutatorCB`.
- `Papers/arxiv_2404_17577/SpinSystem.lean`: `heisenbergLindblad` (Eq. (2.4)),
  `DissipativeInteraction`, `qdsSubSemigroup` / `qdsSemigroup` / `qdsApproxSemigroup`, UCP
  contractivity, Duhamel integral formulas, `fNormInteraction`, and `infNormInteraction`.
- `Papers/arxiv_2404_17577/FiniteRangeLRB.lean`: `thm_appLRB` (Theorem 2.1) and `thm_NVZ_LRB`
  (Theorem 2.2).
- `Papers/arxiv_2404_17577/LongRangeLRB.lean`: `cor_frLRB_frub_literal_counterexample`,
  `cor_frLRB_frub`, `cor_frLRB_frub_one_add`, `cor_frLRB_strong_LRB` (Corollary 2.3), `thm_dyn_diff`
  (Theorem 2.4), `thm_gen_LRB` (Theorem 2.5), `thm_poly_dec_lrb_explicit`, and `thm_poly_dec_lrb`
  (Theorem 2.6).
- `Papers/arxiv_2404_17577/StrictlyLocal.lean`: `surfaceSets`, `lem_NOS` (Lemma 2.7),
  `thm_gen_sl_app` (Theorem 2.8), and decoupled companion `thm_gen_sl_app_decoupled`.
- `Papers/arxiv_2404_17577/StrictlyLocalPoly.lean`: `slPolyConst` (Eq. (2.77)),
  `thm_sl_app_poly_dec_explicit`, and `thm_sl_app_poly_dec` (Theorem 2.9).
- `Papers/arxiv_2404_17577/StrictlyLocalPolyDecoupled.lean`:
  `thm_sl_app_poly_dec_decoupled_explicit` and `thm_sl_app_poly_dec_decoupled`.

### Section 3 — Decay of Correlations
- `Papers/arxiv_2404_17577/SpatiallyDecayingStates.lean`: `HasSpatialCorrelationsGovernedBy`
  (Definition 3.1), `IsProductState`, `normalizedTraceState`, `corrGen`,
  `corrGenDecoupled`, and repaired `thm_g_decaying` (Theorem 3.2) / `thm_g_decaying_product_state`.
- `Papers/arxiv_2404_17577/SpatiallyDecayingCounterexample.lean`:
  `thm_g_decaying_literal_counterexample` refuting literal Eq. (3.2) with coupled `corrGen`.
- `Papers/arxiv_2404_17577/CorrelationDecay.lean`: `lem_gen_cor_dec` (Lemma 3.3),
  `lem_gen_cor_dec_decoupled`, `lem_poly_cor_dec` (Lemma 3.4), and `lem_poly_cor_dec_decoupled`.
- `Papers/arxiv_2404_17577/FixedPointCorrelations.lean`: `IsLocalDynamicalFixedPoint`
  (Definition 3.5), `cor_exponential_local_steady_state` (Corollary A.2),
  `thm_steadystate1` (Theorem 3.6), `lem_gen_fp_dec` (Lemma 3.7), `lem_gen_fp_dec_exp_bound`, and
  `lem_poly_cor_dec_2` (Lemma 3.8).

### Appendix A — Semigroups, Steady States, and Rapid Mixing
- `Papers/arxiv_2404_17577/SemigroupAppendix.lean`: `lem_subspace_semigroup` (Lemma A.3),
  `lem_appendix_growth_bound` (Lemma A.5), `lyapunov_theorem` (Lemma A.6), `lem_exp_decay`
  (Lemma A.7), `IsDynamicalFixedPoint`, and `thm_exponential_steady_state` (Theorem A.1).
- `Papers/arxiv_2404_17577/DensityStates.lean`: `IsDensityMatrix`, `densityStateEquiv`,
  trace-norm/operator-norm duality, and Schrödinger adjoint semigroups `schrodingerSemigroup`.
- `Papers/arxiv_2404_17577/RapidMixing.lean`: `IsPeriodicPoint`, `periodicPoint_equiv_schrodinger`,
  `sup_state_apply_eq_two_mul_mixingCoeff`, `thm_rapid_mixing_literal_counterexample`, repaired
  `thm_rapid_mixing` (Theorem A.8), non-vacuity witness `thm_rapid_mixing_nonvacuity_finTwo`, and
  `rmk_rapid_mixing_transpose`.

## Formalization Context

- Corollary 2.3: `cor_frLRB_frub_literal_counterexample` refutes literal Eq. (2.32); repaired in
  `cor_frLRB_frub`.
- Theorem 2.6: explicit constant Eq. (2.51) omits `κ` present in proof display Eq. (2.59);
  repaired in `thm_poly_dec_lrb_explicit`.
- Theorem 2.9: Eq. (2.72) omits a factor of `2` compared to proof display Eq. (2.77) (and the proof
  omits equality `R = r = 1` at `r = 1`); repaired via `slPolyConst` (propagating into
  `lem_poly_cor_dec` and `lem_poly_cor_dec_2`).
- Theorem 3.2: proof Eq. (3.6) omits interactions bridging `X(r)` and `Y(r)`; refuted for
  coupled `corrGen` in `thm_g_decaying_literal_counterexample` and repaired via `corrGenDecoupled`
  in `thm_g_decaying` (propagating into `lem_gen_cor_dec_decoupled`,
  `lem_poly_cor_dec_decoupled`, `lem_gen_fp_dec`, and `lem_poly_cor_dec_2`).
- Theorem A.8: condition `(b)` lacks uniqueness of the fixed density matrix; refuted in
  `thm_rapid_mixing_literal_counterexample` and repaired in `thm_rapid_mixing`.

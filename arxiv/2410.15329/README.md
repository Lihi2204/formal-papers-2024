# Formalization of *All In: Give me your money!* (`arXiv:2410.15329v1`)

## Source & Attribution

- **Title**: *All In: Give me your money!*
- **Author(s)**: Angel Y. He, Mark Holmes
- **Copyright**: Copyright © 2024 Angel Y. He, Mark Holmes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15329 (`arXiv:2410.15329v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes the results of Angel Y. He and Mark Holmes (`arXiv:2410.15329v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

1. **Three-Player "All In" Gambler's Ruin Markov Chain (`Papers/arxiv_2410_15329/MarkovGame.lean`)**:
   - Models the six-outcome single-round transition kernel `allInKernel` on `ℝ × ℝ × ℝ` (Figure 1) and constructs the discrete-time Markov chain trajectory distribution via `TauCeti.Probability.markovChainLaw`.
   - Defines the player-1 elimination probability `loseProb x y z` (`f(x, y, z)`) and exact round-`n` elimination probability `roundElimFormula n x y z` (`h_n(x, y, z)`), proving the base formula (Equation (2)), the 6-branch recurrence (Equation (3)), second-and-third coordinate symmetry `f(x, y, z) = f(x, z, y)`, scale invariance `f(k x, k y, k z) = f(x, y, z)` for `k > 0`, diagonal value `f(x, x, x) = 1/3`, uniform upper bounds `f(x, y, z) ≤ 4/5` and `f(x, z, z) ≤ 2/3` (Lemma 2, Equation (1)), the finite-horizon truncation lower bound (Lemma 3), and explicit two-round expansions on `0 < x < y < z` (Appendix A).
2. **Partition Algorithm and Two-Stage MILP Reduction (`Papers/arxiv_2410_15329/MILPReduction.lean`)**:
   - Defines cumulative differences `deltaSum n x y z` (`Δ_n(x, y, z)`, Equation (7)) and thresholds `thresholdAlpha n` (`α_n = (1/2)^n (4/5)`), proving finite range of `h_n` and `Δ_n`, soundness of the `MeshItUp` partition algorithm (Algorithm 1), finite attainment of the infimum and reduction to MILP (Lemma 6, Corollary 6.1, Lemma 7), equality of optimal objective values and feasibility between strict and `ε`-tightened non-strict homogeneous cones (Theorem 8, Corollary 8.1), the one-step decomposition identity (Equation (15)), and the generalized comparison framework (Section 4.2).
3. **Verified Polyhedral Branch-and-Bound Certificates (`Papers/arxiv_2410_15329/PolyhedralCert.lean`, `CertSwapXY.lean`, `CertSwapYZ.lean`)**:
   - Replaces external floating-point MILP solver runs with a kernel-checked rational branch-and-bound certificate verifier (`BndCert.check` / `BndCert.sound`) backed by homogeneous rational Farkas infeasibility certificates (`farkasValid_unsat`).
   - Proves Lemma 4 (`lemma_swap_xy1`): for all `0 < x < y < z`, `Δ₃(x, y, z) - α₃ ≥ -1/60`, `h₄(x, y, z) - h₄(y, x, z) ≥ -11/648`, and `Δ₄(x, y, z) ≥ 43/648 > 1/20`.
   - Proves Lemma 5 (`lemma_swap_yz1`): for all `0 < x < y < z`, `Δ₃(y, z, x) - α₃ ≥ -23/1080`, `h₄(y, z, x) - h₄(z, y, x) ≥ -7/324`, and `Δ₄(y, z, x) ≥ 37/648 > 1/20`.
4. **Main Theorem, Sharpness Witnesses, and Open Conjecture (`Papers/arxiv_2410_15329/MainTheorem.lean`)**:
   - Proves Theorem 1 (`want_to_swap`): for all `0 < x < y < z`, `f(x, y, z) > f(y, x, z) > f(z, x, y)`.
   - Proves exact attainment of the Section 5.1 lower bounds at `(4, 5, 6)` (`Δ₃(4, 5, 6) - α₃ = -1/60`) and `(7, 8, 23)` (`h₄(7, 8, 23) - h₄(8, 7, 23) = -11/648`).
   - Defines Conjecture 9 (`EqualStackConjecture`) as an explicit `Prop` (`∀ x y z : ℝ, 0 < x → x < y → 0 < z → f(y, y, z) < f(x, y, z)`).

## Formalization Notes

- **Proof of Theorem 1**: In the display prose of the proof of Theorem 1 in the source preprint (Equation (9)), `Δ₄(z, y, x)` is written where `Δ₄(y, z, x)` is intended by Lemma 5; the formal proof (`want_to_swap` in `Papers/arxiv_2410_15329/MainTheorem.lean`) applies `lemma_swap_yz1` directly to `Δ₄(y, z, x)`.
- **Kernel-Verified Rational Certificates**: Rather than relying on an external floating-point MILP solver for Sections 5.1–5.2, the formalization establishes Lemmas 4 and 5 inside the Lean 4 kernel using exact rational branch-and-bound trees and homogeneous Farkas infeasibility certificates (`BndCert.sound` and `farkasValid_unsat` in `Papers/arxiv_2410_15329/PolyhedralCert.lean`).

## Module Map

| Source Section / Label | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1–2 (Figure 1, Equations (1)–(3), Lemma 2, Lemma 3), Appendix A | [`Papers/arxiv_2410_15329/MarkovGame.lean`](Papers/arxiv_2410_15329/MarkovGame.lean) | `allInKernel`, `loseProb`, `roundElimFormula`, `elimAtRound_eq_roundElimFormula`, `loseProb_le_four_fifths`, `loseProb_eq_stacks_le_two_thirds`, `loseProb_sub_loseProb_ge`, `roundElimFormula_two_of_lt` |
| Section 2–4 (Equation (7), Algorithm 1, Lemma 6, Corollary 6.1, Lemma 7, Theorem 8, Corollary 8.1, Equation (15), Section 4.2) | [`Papers/arxiv_2410_15329/MILPReduction.lean`](Papers/arxiv_2410_15329/MILPReduction.lean) | `deltaSum`, `thresholdAlpha`, `deltaSum_gt_of_partition`, `exists_subregion_deltaSum_le_iff_sInf_le`, `strictHomOptVal_eq_tightenedHomOptVal`, `deltaSum_sub_alpha_succ`, `generalized_loseProb_gt_of_deltaSum` |
| Section 3.1, Section 4.1 | [`Papers/arxiv_2410_15329/PolyhedralCert.lean`](Papers/arxiv_2410_15329/PolyhedralCert.lean) | `LinForm`, `LinAtom`, `SymPoly`, `symRoundElim`, `symDeltaSum`, `farkasValid_unsat`, `BndCert`, `BndCert.sound` |
| Section 5.1 (Lemma 4) | [`Papers/arxiv_2410_15329/CertSwapXY.lean`](Papers/arxiv_2410_15329/CertSwapXY.lean), [`CertXYDefs.lean`](Papers/arxiv_2410_15329/CertXYDefs.lean), [`CertXYCheck.lean`](Papers/arxiv_2410_15329/CertXYCheck.lean) | `delta3_sub_alpha3_ge_neg_one_sixtieth`, `roundElim4_sub_swap_ge_neg_eleven_648`, `lemma_swap_xy1` |
| Section 5.2 (Lemma 5) | [`Papers/arxiv_2410_15329/CertSwapYZ.lean`](Papers/arxiv_2410_15329/CertSwapYZ.lean), [`CertYZDefs.lean`](Papers/arxiv_2410_15329/CertYZDefs.lean), [`CertYZCheck.lean`](Papers/arxiv_2410_15329/CertYZCheck.lean) | `delta3_yzx_sub_alpha3_ge`, `roundElim4_yzx_sub_zyx_ge`, `lemma_swap_yz1` |
| Section 1 (Theorem 1), Section 5.1, Section 5.3 (Conjecture 9) | [`Papers/arxiv_2410_15329/MainTheorem.lean`](Papers/arxiv_2410_15329/MainTheorem.lean) | `want_to_swap`, `want_to_swap_ordered`, `EqualStackConjecture`, `sharpness_delta3_4_5_6`, `sharpness_diff4_7_8_23` |
| Root re-export | [`Papers/arxiv_2410_15329.lean`](Papers/arxiv_2410_15329/) | Re-exports all modules above |

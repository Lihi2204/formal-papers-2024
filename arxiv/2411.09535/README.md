# Adaptive dynamics of direct reciprocity with $N$ rounds of memory

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nataliya A. Balabanova, Manh Hong Duong, and Christian Hilbe,
*Adaptive dynamics of direct reciprocity with $N$ rounds of memory* (`arXiv:2411.09535v2`).

All definitions, lemmas, propositions, theorems, corollaries, and counterexamples reside in
`namespace Papers.arxiv_2411_09535` and are proved under standard Lean axioms without `sorry`.

## Source & Attribution

- **Title**: *Adaptive dynamics of direct reciprocity with N rounds of memory*
- **Author(s)**: Nataliya A. Balabanova, Manh Hong Duong, Christian Hilbe
- **Copyright**: Copyright © 2024 Nataliya A. Balabanova, Manh Hong Duong, Christian Hilbe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09535 (`arXiv:2411.09535v2`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, corollary, observation, and
explicit formula in `main.tex` (`arXiv:2411.09535v2`, Sections 2–5
and Appendix Eqs. (A.1)–(A.4)) is formalized under standard Lean axioms. Prose-only
introduction/conclusion sections and numerical phase-portrait illustrations carry no additional
theorem obligations, and Appendix Eq. (A.3) (`main.tex:2078-2083`) is an unfinished placeholder
(`dfk`) in the preprint. Nine minor compiled discrepancies are documented under
[Formalization Notes](#formalization-notes) below, each paired with a formal counterexample theorem
and a sharp repaired theorem used in all downstream proofs.

## Module Map

| Module | Sections / Contents |
| :--- | :--- |
| [`Papers/arxiv_2411_09535.lean`](Papers/arxiv_2411_09535/) | Umbrella export module importing all 12 submodules |
| [`Defs.lean`](Papers/arxiv_2411_09535/Defs.lean) | State indexing (`Fin (2 ^ (2 * N))`), Definition 2.3 (`dualState`), `StrategySpace N`, `transitionMatrix`, `payoffVec`, `pressDysonDet`, `symmMatrix` ($J_N^1, \dots, J_N^8$), adaptive vector fields, `CountingSpace` |
| [`ModelAndMarkov.lean`](Papers/arxiv_2411_09535/ModelAndMarkov.lean) | Section 2: row-stochasticity, primitivity, unique positive `stationaryDist`, `expectedPayoff`, Lemmas 2.4–2.5, Remark 2.6, Lemma 2.7, and repaired Lemma 5.3 + counterexample |
| [`ActionPlayerSymmetries.lean`](Papers/arxiv_2411_09535/ActionPlayerSymmetries.lean) | Sections 3.1–3.2 & Lemma 3.7: orthogonality and recursion of $J_N^k$, Theorem 3.1, Observation 3.2, Lemma 3.3, Theorem 3.4 (+ literal-typo counterexample), Lemmas 3.5–3.7 |
| [`AdmissibleMatrices.lean`](Papers/arxiv_2411_09535/AdmissibleMatrices.lean) | Section 3.3 (Part 1): `HasMemoryNStructure`, `IsAdmissibleMatrix`, `IsGameSymmetryMatrix`, repaired Lemma 3.8 ($\pm$ permutation classification) + $O = -I$ counterexample |
| [`AdmissibleSymmetries.lean`](Papers/arxiv_2411_09535/AdmissibleSymmetries.lean) | Section 3.3 (Parts 2–4): Lemma 3.9, Remark 3.10, $J^3, J^4$ strategy transforms (+ literal-formula counterexamples), Theorem 3.11, Lemmas 3.13–3.14, Example 3.15, Lemmas 3.17–3.18 |
| [`Z2SymmetryDynamics.lean`](Papers/arxiv_2411_09535/Z2SymmetryDynamics.lean) | Sections 4.1, 4.2.2 & 4.2.4: smoothness/gradient toolkit, Lemmas 4.3–4.4, Theorems 4.1–4.2 ($\mathbb{Z}_2$-symmetry), Lemma 4.6, Theorem 4.14, Lemma 4.16 |
| [`ReactiveAndMem1Appendix.lean`](Papers/arxiv_2411_09535/ReactiveAndMem1Appendix.lean) | Sections 2.3 & 4.2.1 (reactive strategies and circle invariant), Appendix Eqs. (A.1)–(A.2) explicit memory-1 flows, Theorem 2.2 (counting invariance), counterexamples for literal Theorems 4.1–4.2 |
| [`Mem1AntisymmDynamics.lean`](Papers/arxiv_2411_09535/Mem1AntisymmDynamics.lean) | Section 4.2.2: Eqs. (4.7)–(4.8) explicit memory-1 anti-symmetric flow, Lemma 4.8 ($G_1, G_2, G_3$ invariants, norm bound, finite-time exit from $C_1$) |
| [`PerturbationDynamics.lean`](Papers/arxiv_2411_09535/PerturbationDynamics.lean) | Section 4.2.3 (general & 4D): Lemma 4.9 (Grönwall perturbation), repaired Lemma 4.10 (MVT + disconnected counterexample), Remark 4.11 (coordinatewise Lipschitz), 4D memory-1 closeness & escape |
| [`CountingPerturbation.lean`](Papers/arxiv_2411_09535/CountingPerturbation.lean) | Section 4.2.3 & Appendix Eq. (A.4): counting tube domain, exact desingularized equations (+ Eq. (A.4) factor counterexample), equilibrium locus (+ edge/boundary counterexamples), Theorem 4.12, Corollary 4.13 |
| [`AntisymmetricInvariants.lean`](Papers/arxiv_2411_09535/AntisymmetricInvariants.lean) | Section 5: Lemma 5.6 ($J_N^2$ eigenspace dimensions), Lemmas 5.7–5.8 (+ Eq. (5.5) counterexample), Observation 5.9, Proposition 5.5 gradient orthogonality for all $N \ge 1$ |
| [`AntisymmetricDynamics.lean`](Papers/arxiv_2411_09535/AntisymmetricDynamics.lean) | Section 5: Lemma 5.1 (TFT zero payoff), Remark 5.2 ($N = 2$ non-equidistance), Lemma 5.4 & Eq. (5.3) (reparameterization), Proposition 5.5 (trajectory invariants), `standing_hypotheses_jointly_nonvacuous` |

## Principal Results Index

- **Markov Model & Press–Dyson Payoff (Section 2)**:
  - Unique positive stationary distribution and expected payoff: `stationaryDist_unique`, `stationaryDist_pos`, `expectedPayoff_eq_dotProduct` (`ModelAndMarkov.lean`)
  - Theorem 2.2 (counting-strategy invariance): `counting_subspace_invariant_on_trajectory` (`ReactiveAndMem1Appendix.lean`)
  - Lemma 2.4 (recursive block transition matrix): `transitionMatrix_eq_block_rec` (`ModelAndMarkov.lean`)
  - Lemma 2.5 & Remark 2.6 (recursive payoff vector): `payoffVec_prependOldestRound`, `rawPayoffVec_apply_eq_sum` (`ModelAndMarkov.lean`)
  - Lemma 2.7 (Press–Dyson determinant payoff formula): `expectedPayoff_eq_payoffDet`, `expectedPayoff_one_eq_pressDyson4x4` (`ModelAndMarkov.lean`)
- **Action, Player, and General Symmetries (Section 3)**:
  - Theorem 3.1 & Observation 3.2 (exchanging $C$ and $D$): `transitionMatrix_actionSwapStrategy_eq_skewTranspose`, `transitionMatrix_actionSwapStrategy_eq_conj` (`ActionPlayerSymmetries.lean`)
  - Lemma 3.3 (equal-gains payoff symmetry): `neg_payoffVec_add_ones_eq_actionSwap`, `exists_const_neg_payoffVec_add_ones_eq_actionSwap` (`ActionPlayerSymmetries.lean`)
  - Theorem 3.4 & Lemmas 3.5–3.6 (exchanging $\mathbf{p}$ and $\mathbf{q}$): `playerSwapMatrix_conj_transitionMatrix`, `payoffDet_eq_symm_add_antisymm`, `symmPayoffDet_comm`, `antisymmPayoffDet_swap` (`ActionPlayerSymmetries.lean`)
  - Lemma 3.7 (orthogonal invariance of stationary distributions and payoffs): `orthogonal_vecMul_conj_fixed_iff`, `inner_matVec_orthogonal` (`ActionPlayerSymmetries.lean`)
  - Lemma 3.8 (repaired signed-permutation classification): `isPermutationMatrix_or_neg_of_isAdmissible` (`AdmissibleMatrices.lean`)
  - Lemma 3.9, Remark 3.10, $J^3/J^4$ coordinate changes (+ counterexamples), Theorem 3.11, Lemmas 3.13–3.14, Example 3.15, Lemmas 3.17–3.18 (memory-1, memory-2, and general memory-$N$ symmetry classification): `isPermutationMatrix_and_isAdmissible_one_iff`, `admissiblePerm1Subgroup`, `symmTransformStrategies_one_two`, `symmTransformStrategies_one_three`, `counterexample_J3_coord_change_literal`, `counterexample_J4_coord_change_literal`, `isAdmissibleMatrix_symmMatrix`, `isPermutationMatrix_and_isAdmissible_two_iff`, `isPermutationMatrix_and_isAdmissible_iff`, `orthogonal_and_isAdmissible_iff` (`AdmissibleSymmetries.lean`)
- **Adaptive Dynamics & Perturbation Analysis (Section 4 & Appendix A)**:
  - Lemmas 4.3–4.4 & Theorems 4.1–4.2 ($\mathbb{Z}_2$-symmetry): `isTrajectoryOn_neg_time_iff`, `adaptiveField_add_smul_ones`, `isTrajectoryOn_actionSwapStrategy_neg`, `isTrajectoryOn_actionSwapStrategy_neg_donation`, `isTrajectoryOn_actionSwapStrategy_neg_mem1` (`Z2SymmetryDynamics.lean`)
  - Sections 2.3 & 4.2.1 (reactive strategies): `payoffDet_reactiveToMemory1`, `reactiveFields_eq`, `reactiveCircleInv_conserved_and_opposite` (`ReactiveAndMem1Appendix.lean`)
  - Lemma 4.6, Theorem 4.14, Lemma 4.16 (symmetric–antisymmetric decomposition): `adaptiveField_eq_antisymm_add_symm`, `symmAdaptiveField_eq_gradient_diag`, `donation_payoffVec_playerSwap` (`Z2SymmetryDynamics.lean`)
  - Appendix Eqs. (A.1)–(A.2) & Eqs. (4.7)–(4.8): `adaptiveField_one_eq_appendix`, `antisymmAdaptiveField_one_eq_explicit` (`ReactiveAndMem1Appendix.lean`, `Mem1AntisymmDynamics.lean`)
  - Lemma 4.8 (memory-1 anti-symmetric invariants & finite-time exit): `inner_gradient_mem1Inv_antisymmField`, `mem1Inv_const_along_antisymm_trajectory`, `not_forall_mem_openStrategyCube_antisymm_pd` (`Mem1AntisymmDynamics.lean`)
  - Lemmas 4.9–4.10 & Remark 4.11: `norm_traj_perturbation_le`, `exists_abs_sub_le_norm_gradient_mul`, `exists_abs_sub_le_norm_gradient_mul_of_convex`, `lipschitzOnWith_of_coord` (`PerturbationDynamics.lean`)
  - Theorem 4.12 & Corollary 4.13 (counting-strategy perturbation closeness, finite-time escape, non-periodicity): `counting_perturbation_closeness`, `counting_finite_time_escape`, `counting_no_forward_invariant_trajectory`, `counting_no_periodic_trajectory` (`CountingPerturbation.lean`)
- **Memory-$N$ Anti-Symmetric Dynamics (Section 5)**:
  - Lemma 5.1 (Tit-for-Tat zero anti-symmetric payoff and singular limit): `pressDysonDet_antisymm_tft_right`, `antisymmPayoffDet_tft_right`, `pressDysonDet_onesVec_tft_right_lt_zero`, `desingAntisymmField_tft_eq_zero`, `mem1_antisymmAdaptiveField_tft_directional_limits`, `counterexample_lemma5_1_singular_tft` (`AntisymmetricDynamics.lean`)
  - Remark 5.2 ($N = 2$ non-equidistance from TFT): `remark5_2_not_equidistant_from_tft` (`AntisymmetricDynamics.lean`)
  - Lemma 5.3 (repaired denominator sign): `pressDysonDet_onesVec_lt_zero` (`ModelAndMarkov.lean`)
  - Lemma 5.4 & Eq. (5.3) (reparameterized vector field): `antisymmAdaptiveField_eq_smul_desingAntisymmField` (`AntisymmetricDynamics.lean`)
  - Lemmas 5.6–5.8 & Observation 5.9 ($J_N^2$ eigenspaces and column permutation): `finrank_playerSwap_neg_one`, `finrank_playerSwap_pos_one`, `pressDysonDet_eq_zero_of_playerSwap_neg`, `dualState_boundary_indices`, `observation5_9_orbits_and_eigenvectors` (`AntisymmetricInvariants.lean`)
  - Proposition 5.5 (memory-$N$ anti-symmetric invariants): `inner_gradient_invDiff_desingAntisymmField` (`AntisymmetricInvariants.lean`), `invDiff_const_along_antisymm_trajectory` (`AntisymmetricDynamics.lean`)
  - Joint standing-hypothesis non-vacuity: `standing_hypotheses_jointly_nonvacuous` (`AntisymmetricDynamics.lean`)

## Formalization Notes

During formalization of `main.tex` (`arXiv:2411.09535v2`), nine
minor typographical or hypothesis-statement discrepancies in the compiled preprint were resolved
with formal counterexample theorems (under standard Lean axioms) and sharp repaired theorems used
throughout all downstream proofs:

1. **Theorem 3.4 (`main.tex:654`, `arXiv:2411.09535v2`) — Typo in anti-symmetry identity**:
   The printed statement writes $A_a(\mathbf{p}, \mathbf{q}) = -A_a(\mathbf{q}, \mathbf{q})$
   instead of $A_a(\mathbf{p}, \mathbf{q}) = -A_a(\mathbf{q}, \mathbf{p})$.
   - Counterexample: `Papers.arxiv_2411_09535.counterexample_thm3_4_literal` (`ActionPlayerSymmetries.lean`).
   - Sharp repair: `Papers.arxiv_2411_09535.antisymmPayoffDet_swap`.

2. **Lemma 3.8 (`main.tex:821-841`, `arXiv:2411.09535v2`) — Missing $\pm 1$ sign for admissible orthogonal matrices**:
   The printed lemma states that every admissible orthogonal matrix $O$ is a permutation matrix,
   whereas conjugation $O \mathbf{M}_N O^T$ is invariant under $O \mapsto -O$ and the eigenvector
   step (`main.tex:838`) forces $O^T \mathbf{1} = \pm \mathbf{1}$ (so $O = -I$ and $-J_N^k$ are
   also orthogonal and admissible).
   - Counterexample: `Papers.arxiv_2411_09535.counterexample_lemma3_8_neg_one` (`AdmissibleMatrices.lean`).
   - Sharp repair: `Papers.arxiv_2411_09535.isPermutationMatrix_or_neg_of_isAdmissible` (yielding
     `isPermutationMatrix_and_isAdmissible_iff` for $\{J_N^1, \dots, J_N^8\}$ and
     `orthogonal_and_isAdmissible_iff` for $\{\pm J_N^1, \dots, \pm J_N^8\}$).

3. **Section 3.3 (`main.tex:927-953`, `arXiv:2411.09535v2`) — Swapped $q'_{CD}$ and $q'_{DC}$ in $J^3$ and $J^4$ coordinate changes**:
   For $J^3$ (`main.tex:935-936`) the preprint prints $q'_{CD} = 1 - q_{CC}, q'_{DC} = 1 - q_{DD}$,
   and for $J^4$ (`main.tex:950-951`) it prints $q'_{CD} = p_{DD}, q'_{DC} = p_{CC}$. Accounting for
   the dual-state index swap between $CD$ and $DC$ for the second player yields
   $q'_{CD} = 1 - q_{DD}, q'_{DC} = 1 - q_{CC}$ for $J^3$ and $q'_{CD} = p_{CC}, q'_{DC} = p_{DD}$
   for $J^4$.
   - Counterexamples: `Papers.arxiv_2411_09535.counterexample_J3_coord_change_literal` and
     `Papers.arxiv_2411_09535.counterexample_J4_coord_change_literal` (`AdmissibleSymmetries.lean`).
   - Sharp repair: `Papers.arxiv_2411_09535.symmTransformStrategies_one_two`,
     `Papers.arxiv_2411_09535.symmTransformStrategies_one_three`, and
     `Papers.arxiv_2411_09535.symmMatrix_conj_transitionMatrix`.

4. **Theorems 4.1 and 4.2 (`main.tex:1267, 1273`, `arXiv:2411.09535v2`) — Coordinate and time-sign misprints in $\mathbb{Z}_2$-symmetry**:
   Theorem 4.1 (`main.tex:1267`) prints the fourth coordinate as $1 - p_{DD}(-t)$ instead of
   $1 - p_{CC}(-t)$, and Theorem 4.2 (`main.tex:1273`) prints the final coordinate as
   $1 - p_{CC\ldots C}(t)$ instead of $1 - p_{CC\ldots C}(-t)$.
   - Counterexamples: `Papers.arxiv_2411_09535.counterexample_thm4_1_literal_slot4` and
     `Papers.arxiv_2411_09535.counterexample_thm4_2_literal_pos_time` (`ReactiveAndMem1Appendix.lean`).
   - Sharp repair: `Papers.arxiv_2411_09535.isTrajectoryOn_actionSwapStrategy_neg_mem1`,
     `Papers.arxiv_2411_09535.isTrajectoryOn_actionSwapStrategy_neg_donation`, and
     `Papers.arxiv_2411_09535.isTrajectoryOn_actionSwapStrategy_neg` (`Z2SymmetryDynamics.lean`).

5. **Lemma 4.10 (`main.tex:1575-1580`, `arXiv:2411.09535v2`) — Missing convexity / segment-inclusion hypothesis**:
   The printed multivariable mean-value bound omits the assumption that the closed segment $[x, y]$
   lies in $U$ (failing on disconnected open sets for locally constant functions with $\nabla f \equiv 0$).
   - Counterexample: `Papers.arxiv_2411_09535.counterexample_lemma4_10_disconnected_open` (`PerturbationDynamics.lean`).
   - Sharp repair: `Papers.arxiv_2411_09535.exists_abs_sub_le_norm_gradient_mul` (assuming
     `segment ℝ x y ⊆ U`) and
     `Papers.arxiv_2411_09535.exists_abs_sub_le_norm_gradient_mul_of_convex` (assuming `Convex ℝ U`).

6. **Section 4.2.3 & Appendix Eq. (A.4) (`main.tex:1589, 1591, 1599, 2078-2094`, `arXiv:2411.09535v2`) — Counting-strategy factor, singular edge, and boundary signs**:
   - The polynomial right-hand side of Eq. (A.4) (`main.tex:2088-2094`) omits the overall factor
     $f_2 - f_3 = -(b + c)$ (and Eq. (A.3) at `main.tex:2078-2083` contains the unfinished
     placeholder `dfk`).
     Counterexample: `Papers.arxiv_2411_09535.counterexample_appendix_A4_omitted_factor`;
     repair: `Papers.arxiv_2411_09535.countingDenomFactor_sq_smul_antisymm_eq` and
     `Papers.arxiv_2411_09535.countingDenomFactor_sq_smul_countingAntisymmField` (`CountingPerturbation.lean`).
   - Lines 1589 and 1591 print the singular equilibrium / tube-center edge as $q_0 = 1, q_2 = 0$
     and $q_1 = 1, q_2 = 0$, whereas under $q_0 = p_{DD}, q_1 = p_{CD} = p_{DC}, q_2 = p_{CC}$
     (Section 2.5, `main.tex:286`) the unique vanishing edge on $[0, 1]^3$ is $q_0 = 0, q_2 = 1$.
     Counterexamples: `Papers.arxiv_2411_09535.counterexample_counting_edge_q0_one_q2_zero`,
     `Papers.arxiv_2411_09535.counterexample_counting_edge_q1_one_q2_zero`, and
     `Papers.arxiv_2411_09535.counterexample_counting_edge_swap`;
     repair: `Papers.arxiv_2411_09535.countingDenomFactor_eq_zero_iff`,
     `Papers.arxiv_2411_09535.appendixCountingAntisymmPoly_eq_zero_iff_of_mem`,
     `Papers.arxiv_2411_09535.desingCountingAntisymm_eq_zero_iff_of_mem`, and Theorem 4.12 /
     Corollary 4.13 on `countingTubeDomain ε₁`.
   - Line 1599 states that both $\dot{q}_0 < 0$ and $\dot{q}_2 < 0$ on
     $0 \le q_0 < 1, 0 \le q_1 \le 1, 0 < q_2 \le 1$, whereas $\dot{q}_0^a = 0$ on the face
     $q_2 = 1$ and $\dot{q}_2^a = 0$ on the face $q_0 = 0$.
     Counterexamples: `Papers.arxiv_2411_09535.counterexample_counting_sign_boundary_q2_one` and
     `Papers.arxiv_2411_09535.counterexample_counting_sign_boundary_q0_zero`;
     repair: `Papers.arxiv_2411_09535.countingAntisymmField_zero_lt_zero_of_lt_one`,
     `Papers.arxiv_2411_09535.countingAntisymmField_two_lt_zero_of_pos`, and
     `Papers.arxiv_2411_09535.desingCountingAntisymm_sum02_le`.

7. **Lemma 5.3 (`main.tex:1683-1696`, `arXiv:2411.09535v2`) — Sign of the Press–Dyson denominator**:
   The printed lemma claims $\det(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{q}), \mathbf{1}_N) > 0$
   on $C_N = (0, 1)^{2^{2N}}$. Because $\mathbf{M}_N(\mathbf{p}, \mathbf{q}) - I$ has $2^{2N} - 1$
   (odd) eigenvalues with strictly negative real part, the determinant is strictly **negative** on
   $C_N \times C_N$ for every $N \ge 1$ (e.g., $-1$ at $N = 1$, $\mathbf{p} = \mathbf{q} = \tfrac{1}{2}\mathbf{1}_1$).
   - Counterexample: `Papers.arxiv_2411_09535.counterexample_lemma5_3_not_pos` (`ModelAndMarkov.lean`).
   - Sharp repair: `Papers.arxiv_2411_09535.pressDysonDet_onesVec_lt_zero` (providing
     `pressDysonDet_onesVec_ne_zero` for Lemma 5.4 and Proposition 5.5, with orientation-reversing
     time reparameterization).

8. **Lemma 5.8, Eq. (5.5) (`main.tex:1854-1856`, `arXiv:2411.09535v2`) — Off-by-one boundary column indices**:
   The right-hand column of 1-based boundary values for $\mu$ prints
   $\mu(2^{2N} - 4) = 2^{2N} - 4$, $\mu(2^{2N} - 3) = \mu(2^{2N} - 2)$,
   $\mu(2^{2N} - 2) = \mu(2^{2N} - 3)$, and $\mu(2^{2N}) = \mu(2^{2N})$.
   - Counterexample: `Papers.arxiv_2411_09535.counterexample_lemma5_8_literal_one_based` (`AntisymmetricInvariants.lean`).
   - Sharp repair: `Papers.arxiv_2411_09535.dualState_boundary_indices` (0-based indices
     $0 \mapsto 0, 1 \mapsto 2, 2 \mapsto 1, 3 \mapsto 3$,
     $2^{2N}-4 \mapsto 2^{2N}-4, 2^{2N}-3 \mapsto 2^{2N}-2, 2^{2N}-2 \mapsto 2^{2N}-3, 2^{2N}-1 \mapsto 2^{2N}-1$,
     corresponding in 1-based indexing to $\mu(2^{2N}-3)=2^{2N}-3$, $\mu(2^{2N}-2)=2^{2N}-1$,
     $\mu(2^{2N}-1)=2^{2N}-2$, $\mu(2^{2N})=2^{2N}$).

9. **Lemma 5.1 (`main.tex:1671-1676`, `arXiv:2411.09535v2`) — Singular $0/0$ indeterminacy of the un-reparameterized adaptive field at $\mathrm{TFT}$**:
   The printed lemma deduces from $A_a(\mathbf{p}, \mathrm{TFT}) = 0$ that
   $\left.\frac{\partial}{\partial \mathbf{p}} A_a(\mathbf{p}, \mathrm{TFT})\right|_{\mathbf{p}=\mathrm{TFT}} = 0$
   and hence $\mathrm{TFT}$ is a stationary point of the anti-symmetric adaptive dynamics. While
   $\det(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathrm{TFT}), \mathbf{1}_N) < 0$ for all interior
   $\mathbf{p} \in C_N$ (`pressDysonDet_onesVec_tft_right_lt_zero`) so $A_a(\mathbf{p}, \mathrm{TFT}) = 0$
   holds genuinely without division by zero on $C_N$, at $(\mathbf{p}, \mathbf{q}) = (\mathrm{TFT}, \mathrm{TFT})$
   the Press–Dyson denominator vanishes (`pressDysonDet_onesVec_tft_self_eq_zero`), giving $0/0$
   indeterminacy in the payoff ratio. For $N = 1$ with $f_{CD} \ne f_{DC}$ (e.g., the donation game
   $U = \begin{pmatrix} 1 & -1 \\ 2 & 0 \end{pmatrix}$), approaching $\mathrm{TFT}$ along distinct
   rays inside $C_1$ produces distinct nonzero limits of `antisymmAdaptiveField 1 f`, so the
   un-reparameterized field has no continuous extension or limit at $\mathrm{TFT}$.
   - Counterexample: `Papers.arxiv_2411_09535.counterexample_lemma5_1_singular_tft` and
     `Papers.arxiv_2411_09535.mem1_antisymmAdaptiveField_tft_directional_limits`
     (`AntisymmetricDynamics.lean`).
   - Sharp repair: `Papers.arxiv_2411_09535.pressDysonDet_onesVec_tft_right_lt_zero`,
     `Papers.arxiv_2411_09535.gradient_antisymmPayoffDet_tft_eq_zero`, and
     `Papers.arxiv_2411_09535.desingAntisymmField_tft_eq_zero` (stationarity of the polynomial
     desingularized vector field).

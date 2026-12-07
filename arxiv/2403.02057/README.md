# Revisiting Fixed-Point Quantum Search: Proof of the Quasi-Chebyshev Lemma

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Guanzhong Li, Shiguang Feng, and Lvzhou Li,
*Revisiting fixed-point quantum search: proof of the quasi-Chebyshev lemma* (`arXiv:2403.02057`).

All definitions, lemmas, claims, remarks, and theorems in `main.tex` are formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Revisiting fixed-point quantum search: proof of the quasi-Chebyshev lemma*
- **Author(s)**: Guanzhong Li, Shiguang Feng, Lvzhou Li
- **Publication / Preprint History**: Original preprint posted to arXiv in 2024 (`arXiv:2403.02057`); accepted revision published in *Frontiers of Computer Science* in 2025 (DOI: https://doi.org/10.1007/s11704-025-50626-3). This formalization corresponds to the 2025 accepted arXiv revision (`arXiv:2403.02057v3`).
- **Copyright**: Copyright © 2024–2025 Guanzhong Li, Shiguang Feng, Lvzhou Li (2024 arXiv preprint copyright; 2025 journal publication; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02057 (`arXiv:2403.02057`); DOI: https://doi.org/10.1007/s11704-025-50626-3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The formalization lives entirely in `namespace Papers.arxiv_2403_02057` and is exported via
`Papers/arxiv_2403_02057.lean`:

- **`Papers/arxiv_2403_02057/Defs.lean`**: Defines `arccot`, the periodic tangent sequence
  `tanTerm L n = tan(nπ / L)`, scaled tangents `scaledTan` / `scaledTanZMod`, quasi-Chebyshev
  angles `quasiChebyshevAngle`, recursive quasi-Chebyshev polynomials `quasiChebyshevPoly`,
  numerators `quasiChebyshevNum` ($N_n^\gamma$), denominators `quasiChebyshevDen` ($D_n(\gamma)$),
  cyclic $L$-star tilings `StarTiling`, $n$-line tilings `LineTiling`, their weights, rotation,
  and reflection, the generalized Grover operators `phaseShiftState` ($S_0(\beta)$),
  `phaseShiftMarked` ($S_M(\alpha)$), `generalizedGrover` ($G(\alpha, \beta)$), and
  `groverProcedure`, the fixed-point angle schedule `fixedPointAlpha` / `fixedPointBeta`, and
  the finite-dimensional computational-basis marked subspace `markedSubspace`.
- **`Papers/arxiv_2403_02057/TangentSum.lean`**: Proves periodicity, oddness, injectivity, and
  the tangent difference identity for `tanTerm L` (odd $L$), Vieta's elementary symmetric sum
  (Eq. (55)), and the cyclic tangent product sum identity (Lemma 9, Eq. (53)).
- **`Papers/arxiv_2403_02057/Combinatorics.lean`**: Proves the combinatorial interpretations of
  $N_n^\gamma(x)$ on the $n$-line (Claim, Section 4.2.1), $N_L^\gamma(x)$ on modified $L$-star
  tilings (Lemma 6), $2 N_L^\gamma(x)$ on all $L$-star tilings (Lemma 5), and
  $2 \gamma^L T_L(x/\gamma)$ on $L$-star tilings with domino weight $-\gamma^2$ (Lemma 7), the
  type A vs. type B tiling weight identity (Lemma 8), and Eq. (41)
  ($N_L^\gamma(x) = \gamma^L T_L(x/\gamma)$).
- **`Papers/arxiv_2403_02057/QuasiChebyshev.lean`**: Proves the rational phase parameterization
  $e^{-2i\arctan t} = (1 - it)/(1 + it)$, the factorization $N_n^\gamma = D_n a_n^\gamma$,
  Remark 1 ($D_n(\gamma) = N_n^\gamma(1)$), the polynomial factorization of $T_L(X)$ (Eq. (45))
  and denominator identity $D_L(\gamma) = \gamma^L T_L(1/\gamma)$ (Lemma 4, Eq. (42)), and the
  quasi-Chebyshev lemma $a_L^\gamma(x) = T_L(x/\gamma) / T_L(1/\gamma)$ (Lemma 1 and its
  Section 4 restatement, Lemma 3) in complex, real, and polynomial forms.
- **`Papers/arxiv_2403_02057/FixedPointSearch.lean`**: Proves unitarity of $S_0(\beta)$,
  $S_M(\alpha)$, $G(\alpha, \beta)$, and `groverProcedure`, the failure amplitude formula
  $\|\Pi_M^\perp |\psi_l\rangle\| = |a_L(x)|$ (Lemma 2), the explicit success amplitude formula
  (Eq. (23)), the hyperbolic bound $1/T_L(1/\gamma) \le \delta$ (Eqs. (26)–(29)), Theorem 1
  (Yoder–Low–Chuang fixed-point quantum search) on arbitrary complex inner product spaces and on
  `EuclideanSpace ℂ ι`, and a concrete 2-qubit joint non-vacuity witness.

## Source Correspondence

| Source result (`main.tex`) | Lean declaration (`Papers.arxiv_2403_02057`) |
| :--- | :--- |
| Eq. (1) (Section 2) | `phaseShiftState`, `phaseShiftMarked`, `generalizedGrover`, `starProjection_markedSubspace` |
| Eq. (2) (Section 2) | `groverProcedure`, `fixedPointAlpha`, `fixedPointBeta` |
| Theorem 1 (Section 2) | `fixed_point_quantum_search`, `fixed_point_quantum_search_euclidean`, `fixed_point_quantum_search_nonvacuous` |
| Lemma 1 (Section 3.1) & Lemma 3 (Section 4 restatement) | `quasiChebyshevPoly_eval_eq`, `quasiChebyshevPoly_eval_real`, `quasiChebyshevPoly_eq`, `quasiChebyshevPoly_natDegree`, `quasiChebyshevPoly_eval_neg` |
| Lemma 2 (Section 3.2) | `failure_amplitude_eq_norm_quasiChebyshev` |
| Eq. (21) (Section 3.3) | `phaseAngle_fixedPoint_eq` |
| Eq. (23) (Section 3.3) | `fixed_point_success_amplitude` |
| Eqs. (26)–(29) (Section 3.3) | `two_mul_le_log_one_add_div_one_sub`, `inv_chebyshevT_le_delta` |
| Section 4.1 factorization (Eqs. (33)–(40)) | `exp_neg_I_mul_two_mul_arctan`, `quasiChebyshevNum_eq_C_den_mul_poly` |
| Eq. (41) (Section 4.1) | `quasiChebyshevNum_eval_eq_pow_mul_chebyshevT` |
| Lemma 4 (Eqs. (42), (45), Section 4.1) | `chebyshevT_eq_prod_tan_sq`, `quasiChebyshevDen_eq_prod_one_add_sq`, `quasiChebyshevDen_eq_pow_mul_chebyshevT` |
| Remark 1 (Section 4.1) | `quasiChebyshevDen_eq_num_eval_one` |
| Lemma 5 (Section 4.2.1) | `two_mul_num_eval_eq_sum_starTilingWeight` |
| Lemma 6 (Section 4.2.1) | `num_eval_eq_sum_modifiedStarTilingWeight` |
| Claim (Section 4.2.1) | `num_eval_eq_sum_lineTilingWeight` |
| Lemma 7 (Section 4.2.2) | `quasiChebyshevNum_one_eq_chebyshevT`, `two_mul_pow_chebyshevT_eq_sum_starTilingWeight` |
| Lemma 8 (Section 4.2.3) | `sum_typeAWeight_eq_sum_typeBWeight` |
| Eq. (55) (Section 4.2.3) | `sum_powersetCard_prod_I_mul_tan` |
| Lemma 9 (Eq. (53), Section 4.2.3) | `sum_prod_I_mul_tan_eq` |

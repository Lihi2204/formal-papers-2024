# Boundedness of the Bergman Projection on Weighted Mixed-Norm Lebesgue Spaces of the Upper-Half Space (`arXiv:2401.02507v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Boundedness of the Bergman projection on some weighted mixed norm Lebesgue spaces of the upper-half space*
- **Author(s)**: Jean-Marcel Tanoh Dje, Felix Ofori, Benoit F. Sehba
- **Copyright**: Copyright © 2024 Jean-Marcel Tanoh Dje, Felix Ofori, Benoit F. Sehba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02507 (`arXiv:2401.02507v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes in Lean 4 (`v4.36.0`, exported by `Papers/arxiv_2401_02507.lean`) all results from Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, *"Boundedness of the Bergman projection on some weighted mixed norm Lebesgue spaces of the upper-half space"* (`arXiv:2401.02507v1`, `main.tex`).

- **Axiom status**: Every declaration across all 20 modules of `Papers.arxiv_2401_02507` and the supporting reusable module `PaperLib.Analysis.Interpolation.MixedLpDuality` compiles with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or conjectures are assumed.
- **Canonical carriers**: Weighted mixed-norm spaces $L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, Bergman spaces $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, and weighted sequence spaces $\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ are built directly on `MeasureTheory.MixedLp`, `MeasureTheory.Lp`, `UpperHalfPlane`, and Banach duality from `Mathlib`, `TauCeti`, `PaperLib.Analysis.Interpolation.MixedLp`, and `PaperLib.Analysis.Interpolation.MixedLpDuality`.
- **Source refinements**: Three statements in `arXiv:2401.02507v1` require minor repairs relative to their literal compiled formulation (`thm:derivcharact`, `lem:intervals` (iii) via `main.tex:598`, and `thm:atomicdecomp` atom weight), and `lem:estimate-p-norm` replaces a reversed Jensen step in its proof with Minkowski's integral inequality followed by Hölder's inequality. Each statement-level divergence is accompanied by a compiling Lean 4 counterexample under standard Lean axioms and a proved repaired theorem; see `## Formalization Notes` below.

## Formalization Notes

Three compiled claims in `main.tex` (`arXiv:2401.02507v1`) do not hold as literally stated under all standing hypotheses; each is paired with a compiling counterexample and a repaired proof under standard Lean axioms:

1. **Missing decay hypothesis in the derivative characterization (`thm:derivcharact`, `main.tex:557–563`, `arXiv:2401.02507v1`)**:
   - *Counterexample*: `Papers.arxiv_2401_02507.exists_counterexample_derivcharact_constant` (via `not_memMixedBergman_const_one` in `DerivativeCharCauchy.lean`) shows that the constant holomorphic function $f(z) = 1$ satisfies $y f'(x + iy) = 0 \in L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ while $1 \notin A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. The proof at `main.tex:580–581` writes $f(x + iy) = -\int_y^\infty f'(x + iv)\,dv$, which already requires vertical vanishing at $\infty$.
   - *Repaired theorem*: `Papers.arxiv_2401_02507.memMixedBergman_iff_memProdLp_im_mul_deriv` (`DerivativeChar.lean`) restores the full equivalence for all $k \in \mathbb{R}$ under vertical vanishing `∀ x : ℝ, Tendsto (fun y : ℝ ↦ f (uhpCoord (y, x))) atTop (nhds 0)`.
2. **Lower-bound denominator on $\gamma$ and disjointness of $J'_j$ (`lem:intervals` (iii) via `main.tex:598, 629`, `arXiv:2401.02507v1`)**:
   - *Counterexample*: `Papers.arxiv_2401_02507.exists_counterexample_whitneyIntervalJ'_not_pairwise_disjoint` (`WhitneyDecomposition.lean`) exhibits $\delta = 1/2$ and $\gamma = \log((1 + \delta^2/20)/(1 - \delta^2/20)) / (2 \log 2)$ satisfying the literal display at `main.tex:598` (which has $4 \log 2$ in both denominators) while $1 \in J'_0 \cap J'_1$, so the intervals $J'_j$ are not pairwise disjoint.
   - *Repaired theorem*: Replacing the denominators $4 \log 2$ by $\log 2$ (`gammaMin δ < γ` and `γ < gammaMax δ`) restores all parts of `lem:intervals`, including `pairwise_disjoint_whitneyIntervalJ'`, and all downstream sampling and atomic decomposition theorems (`Sampling.lean`, `SamplingTheorem.lean`, `SamplingRestriction.lean`, `AtomicDecomposition.lean`).
3. **Atom normalization and norm expressions in `thm:atomicdecomp` (`main.tex:778–794, 837`, `arXiv:2401.02507v1`)**:
   - *Counterexample*: `Papers.arxiv_2401_02507.exists_counterexample_atomicdecomp_unnormalized` (`AtomicDecomposition.lean`) constructs $\lambda \in \ell^{2,3}_{\omega^0,0}$ whose literal un-normalized summands $\lambda_{0,j} 2^{\gamma j(\alpha + 1 + q/p)} K_\alpha(\cdot, z_{0,j})$ from `main.tex:782` have unbounded norms in $A^{2,3}_{\omega^0,0}(\mathbb{C}_+)$ as $j \to +\infty$, so the series cannot converge unconditionally in $A^{2,3}_{\omega^0,0}(\mathbb{C}_+)$. Moreover, `eq:ineqatomdecomp` (`main.tex:785`) and `eq:reverseineqatomdecomp` (`main.tex:790`) write $|F(z_{l,j})|^p$ in place of $|\lambda_{l,j}|^p$ (compare `main.tex:814, 839–840`).
   - *Repaired theorems*: Using the normalized atom $a_{l,j}(z) = 2^{\gamma j(\alpha + 2)} K_\alpha(z, z_{l,j})$ derived in the adjoint calculation (`main.tex:815`) and the sequence norm $\|\lambda\|_{\ell^{p,q}_{\omega^k,\alpha}}$, `hasSum_atomicSynthesis`, `norm_atomicSynthesis_le`, and `exists_atomic_decomp` formalize the full atomic decomposition.

In addition, the proof of `lem:estimate-p-norm` (`main.tex:715–718`) applies Jensen's inequality in the concave case $q < p$; `SamplingSliceBound.lean` (`slice_eLpNorm_rpow_le_Ioo`) proves the stated inequality directly by applying Minkowski's integral inequality in $L^p(\mathbb{R})$ before Hölder's inequality for $q \ge 1$.

## Module Architecture

Supporting reusable module:
- `PaperLib/Analysis/Interpolation/MixedLpDuality.lean`: Triangle inequalities, `MemProdLp`/`MixedLp` API, completeness (`MixedLp.instCompleteSpace`), product-simple density, iterated $L^q(L^r)$ identification (`MixedLp.toLpLp`), reflexivity (`MixedLp.surjective_inclusionInDoubleDual`), and full Banach space dual representation (`MixedLp.dualEquiv`) for $1 < q, r < \infty$.

Paper modules in `Papers/arxiv_2401_02507/`:
- `Weights.lean`: Admissible growth functions $\mathscr{L} \cup \mathscr{U}$, weights $\omega = \mathcal{T}_\Phi^{\vec{\varepsilon}}$ and $\omega_0$, scaling bounds, and weighted interval and Forelli–Rudin estimates (`lem:omegainterval1`, `lem:omegainterval2`, `lem:FR1`, `lem:FR2`).
- `HilbertOperator.lean` & `HilbertOperatorLp.lean`: Positive-line measure $L^p((0,\infty), \omega^k(y)y^\alpha\,dy)$, Hilbert-type operator $H_\beta$, Schur's test (`schur_lintegral_bound`), and complete characterization for $1 \le p < \infty$ (`thm:q1`, `thm:qlarge`, `thm:main2`).
- `BergmanSpaces.lean`: Upper half-plane spaces $L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ and $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, translation/dilation scaling, Bergman kernel $K_\beta$, projection $P_\beta$, positive operator $P_\beta^+$, and Hardy space $H^p(\mathbb{C}_+)$.
- `BergmanProjectionSufficiency.lean`, `BergmanProjectionNecessity.lean`, & `BergmanProjection.lean`: Boundedness predicates for $P_\beta$ and $P_\beta^+$ and full equivalence with $\alpha + 1 < q(\beta + 1)$ (`prop:main1`, `prop:largep`, `thm:main1`), plus intended-domain non-vacuity witness `exists_witness_bergmanProj_and_hilbertOp_bounded`.
- `DerivativeCharCauchy.lean` & `DerivativeChar.lean`: Constant-function counterexample, Cauchy disk-average estimates, Minkowski's integral inequality, `prop:basicineq` (i), horizontal slice norm monotonicity, and repaired `thm:derivcharact`.
- `BergmanReproducing.lean`, `BergmanDensity.lean`, `BergmanDuality.lean`, & `BergmanDualSpace.lean`: Pointwise/slice growth and vanishing at infinity (`prop:basicineq`), completeness of $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, vertical-shift continuity/convergence (`prop:densityomega`), density of $A^{p,q}_\alpha(\mathbb{C}_+)$ (`prop:densitypqrho`), Bergman reproducing identity (`prop:boundednessP1rho`), and Banach duality (`pro:duality`).
- `WhitneyDecomposition.lean`: Bergman metric/balls, $\delta$-lattice, counterexample and repaired `lem:intervals`, and Whitney-box / Bergman-ball inclusions.
- `WeightedMixedSeq.lean`: Weighted mixed-norm sequence spaces $\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ and duality (`lem:dualsmallspaces`).
- `Sampling.lean`, `SamplingSliceBound.lean`, `SamplingTheorem.lean`, `SamplingRestriction.lean`, & `AtomicDecomposition.lean`: Carleson-type estimate (`pro:mainppm6`), Bergman ball mean-value inequalities (`lem:stepsampling`), horizontal $L^p$ slice sampling (`lem:estimate-p-norm`), Sampling Theorem (`thm:sampling`), normalized atoms and restriction operator $R$, and repaired Atomic Decomposition (`thm:atomicdecomp`) with un-normalized counterexample.

## Paper Coverage Map

All 23 formal mathematical items (9 Lemmas, 7 Propositions, 7 Theorems) and the 2 source remarks are covered:

| Source item (`main.tex`) | Status | Lean declaration(s) |
| :--- | :--- | :--- |
| Section 1 definitions (`ll. 93–158`, `190–194`) | Formalized | `IsGrowthFunction`, `InClassU`, `InClassL`, `IsAdmissibleGrowth`, `weightOmega`, `hilbertOp`, `MixedBergmanSpace`, `bergmanKernel`, `bergmanProj`, `bergmanProjPos` |
| `thm:main1` (`ll. 175–187`) | Proved | `bergmanProj_bounded_iff` (`BergmanProjection.lean`) |
| `thm:main2` (`ll. 199–208`) | Proved | `hilbertOp_bounded_iff` (`HilbertOperatorLp.lean`) |
| Remark 1 (`ll. 215–218`) | Discussion | Conceptual context for reducing weight theory to parameter condition (`HilbertOperator.lean`, `BergmanProjection.lean`) |
| `lem:omegainterval1` (`ll. 234–239`) | Proved (general `k ∈ ℝ`) | `integral_weightOmega_neg_rpow_mul_rpow_Ioo_equiv`, `integrableOn_weightOmega_neg_rpow_mul_rpow_Ioo` (`Weights.lean`) |
| `lem:omegainterval2` (`ll. 257–262`) | Proved (general `s ∈ ℝ`) | `integral_weightOmega_rpow_mul_rpow_Ioo_equiv`, `integrableOn_weightOmega_rpow_mul_rpow_Ioo` (`Weights.lean`) |
| `lem:FR1` (`ll. 276–281`) | Proved (general `k ∈ ℝ`) | `integral_weightOmega_neg_rpow_forelliRudin_Ioi_equiv`, `integrableOn_weightOmega_neg_rpow_forelliRudin_Ioi` (`Weights.lean`) |
| `lem:FR2` (`ll. 301–306`) | Proved (general `s ∈ ℝ`) | `integral_weightOmega_rpow_forelliRudin_Ioi_equiv`, `integrableOn_weightOmega_rpow_forelliRudin_Ioi` (`Weights.lean`) |
| `thm:q1` (`ll. 316–323`) | Proved | `hilbertOp_bounded_iff_of_eq_one` (`HilbertOperatorLp.lean`) |
| `thm:qlarge` (`ll. 350–357`) | Proved | `hilbertOp_bounded_iff_of_one_lt`, `hilbertOpCLM_of_lt` (`HilbertOperatorLp.lean`) |
| Remark 2 (`ll. 387–389`) | Proved in method | Direct testing necessity handled inside `HilbertOperatorLp.lean` (`k > 0`) |
| `prop:main1` (`ll. 394–406`) | Proved | `bergmanProj_bounded_iff_of_one_lt` (`BergmanProjection.lean`) |
| `prop:largep` (`ll. 459–470`) | Proved | `bergmanProj_bounded_iff_of_eq_one` (`BergmanProjection.lean`) |
| `prop:basicineq` (`ll. 495–510`) | Proved (general `k ∈ ℝ` & $\omega_0$) | `exists_const_pointwise_bound_mixedBergman`, `exists_const_pointwise_bound_mixedBergman_neg`, `exists_slice_eLpNorm_bound_mixedBergman`, `exists_slice_eLpNorm_bound_mixedBergman_neg`, `tendsto_slice_cocompact_zero`, `tendsto_upperHalfPlane_cocompact_zero` (`BergmanReproducing.lean`), `exists_pointwise_bound_mixedBergman` (`DerivativeChar.lean`) |
| `prop:densityomega` (`ll. 512–518`) | Proved (general `k ∈ ℝ`) | `antitoneOn_slice_eLpNorm` (`DerivativeChar.lean`), `continuousOn_slice_eLpNorm`, `memMixedBergman_verticalShift`, `tendsto_verticalShift_mixedBergman` (`BergmanDensity.lean`) |
| `prop:densitypqrho` (`ll. 529–532`) | Proved | `dense_unweighted_mixedBergman` (`BergmanDensity.lean`) |
| `prop:boundednessP1rho` (`ll. 543–546`) | Proved (and general `k ∈ ℝ`) | `bergmanProj_eq_self`, `bergmanProj_eq_self_all_k` (`BergmanDuality.lean`) |
| `pro:duality` (`ll. 551–554`) | Proved | `exists_unique_bergmanDual_repr`, `bergmanDualEquiv`, `bergmanDualEquiv_apply` (`BergmanDualSpace.lean`) |
| `thm:derivcharact` (`ll. 557–563`) | Refuted & Repaired | Counterexample `exists_counterexample_derivcharact_constant` (`DerivativeCharCauchy.lean`); repaired `memMixedBergman_iff_memProdLp_im_mul_deriv` (`DerivativeChar.lean`) |
| `lem:intervals` (`ll. 598, 624–633`) | Refuted & Repaired | Counterexample `exists_counterexample_whitneyIntervalJ'_not_pairwise_disjoint`; repaired `iUnion_whitneyIntervalJ`, `iUnion_whitneyIntervalI`, `pairwise_disjoint_whitneyIntervalI'`, `pairwise_disjoint_whitneyIntervalJ'`, `finite_and_ncard_whitneyIntervalI_le`, `finite_and_ncard_whitneyIntervalJ_le`, `exists_uniform_bound_whitneyIntervalJ` (`WhitneyDecomposition.lean`) |
| `pro:mainppm6` (`ll. 665–670`) | Proved | `uniform_atomicCarlesonIntegral_le`, `atomicCarlesonIntegral_le`, `toReal_atomicCarlesonIntegral_le` (`Sampling.lean`) |
| `lem:stepsampling` (`ll. 694–700`) | Proved | `norm_rpow_le_bergmanBall_integral`, `norm_sub_rpow_le_bergmanBall_integral_of_radius`, `norm_sub_rpow_le_bergmanBall_integral` (`Sampling.lean`) |
| `lem:estimate-p-norm` (`ll. 702–707`) | Proved (proof repaired) | `slice_eLpNorm_rpow_le_Ioo` (`SamplingSliceBound.lean`) |
| `thm:sampling` (`ll. 725–735`) | Proved (repaired `γ`) | `tsum_whitneyLattice_le_eMixedUhNorm`, `real_tsum_whitneyLattice_le`, `exists_delta_eMixedUhNorm_le_tsum_whitneyLattice`, `exists_delta_norm_mixedBergman_le_tsum_whitneyLattice` (`SamplingTheorem.lean`) |
| `lem:dualsmallspaces` (`ll. 769–775`) | Proved | `mixedSeqDualEquiv`, `exists_unique_seqDual_repr` (`WeightedMixedSeq.lean`) |
| `thm:atomicdecomp` (`ll. 778–794`) | Refuted & Repaired | Counterexample `exists_counterexample_atomicdecomp_unnormalized`; repaired `atomicSynthesis`, `hasSum_atomicSynthesis`, `norm_atomicSynthesis_le`, `exists_atomic_decomp` (`AtomicDecomposition.lean`) |

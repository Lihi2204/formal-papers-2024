# Interpolation between domains of powers of operators in quaternionic Banach spaces (`arXiv:2402.10383v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Fabrizio Colombo and Peter Schlosser,
*Interpolation between domains of powers of operators in quaternionic Banach spaces*
(`arXiv:2402.10383v1`, DOI `10.1090/proc/17020`, *Proceedings of the American Mathematical Society*).

## Formalization Notes

Reference source: `main.tex`
(Fabrizio Colombo and Peter Schlosser, *Interpolation between domains of powers of operators in quaternionic Banach spaces*, `arXiv:2402.10383v1`).

### Note

#### 1. Missing hypothesis $\theta_0 \neq \theta_1$ in Theorem 2.11 and Corollary 2.12 (`lines 271–287`)

- **Source location**: Section 2, Theorem 2.11 (`lines 271–280`) and Corollary 2.12 (`lines 282–287`) in `main.tex` (`arXiv:2402.10383v1`).
- **Note**: Theorem 2.11 states $(E_0, E_1)_{\theta, p} = (X, Y)_{(1 - \theta)\theta_0 + \theta\theta_1, p}$ (with equivalent norms) for arbitrary $\theta_0, \theta_1, \theta \in (0, 1)$, and Corollary 2.12 states $((X, Y)_{\theta_0, p_0}, (X, Y)_{\theta_1, p_1})_{\theta, p} = (X, Y)_{(1 - \theta)\theta_0 + \theta\theta_1, p}$ without requiring $\theta_0 \neq \theta_1$ (a condition present in the cited Theorem 1.3.5 of A. Lunardi, *Interpolation Theory*, 2018). When $\theta_0 = \theta_1$ and $E_0 = E_1 = (X, Y)_{\theta_0, p_0}$, the reiterated space collapses to $(X, Y)_{\theta_0, p_0}$ rather than $(X, Y)_{\theta_0, p}$, which differs whenever $p \neq p_0$ on a non-degenerate couple.
- **Lean counterexamples**:
  - `Papers.arxiv_2402_10383.QuatCompatibleCouple.range_interpCouple_same_eq` in [`Reiteration.lean`](Papers/arxiv_2402_10383/Reiteration.lean) proves the general diagonal collapse $((X, Y)_{\theta_0, p_0}, (X, Y)_{\theta_0, p_0})_{\theta, p} = (X, Y)_{\theta_0, p_0}$ inside $X + Y$.
  - `Papers.arxiv_2402_10383.counterexample_corollary_2_12_theta_eq` and `Papers.arxiv_2402_10383.counterexample_theorem_2_11_theta_eq` in [`Reiteration.lean`](Papers/arxiv_2402_10383/Reiteration.lean) instantiate the infinite-dimensional right quaternionic Banach couple `weightedQuatL2Couple` ($\ell^2(\mathbb{N}; \mathbb{H})$ and $\ell^2_1(\mathbb{N}; \mathbb{H})$ embedded in $\mathbb{N} \to \mathbb{H}$) at $\theta_0 = \theta_1 = \theta = 1/2$, $p_0 = p_1 = 1$, and $p = 2$, witnessing with $a_j = 2^{-j/2}(j + 1)^{-1}$ that $((X, Y)_{1/2, 1}, (X, Y)_{1/2, 1})_{1/2, 2} \subsetneq (X, Y)_{1/2, 2}$ in $X + Y$ (and in $\mathbb{N} \to \mathbb{H}$), with no compatible continuous right $\mathbb{H}$-linear isomorphism.
- **Amended formalization**: [`Reiteration.lean`](Papers/arxiv_2402_10383/Reiteration.lean) formalizes Theorem 2.11 (`QuatCompatibleCouple.reiterateInterpEquiv`) and Corollary 2.12 (`QuatCompatibleCouple.interpScaleReiterateEquiv`) with the hypothesis `hθne : θ₀ ≠ θ₁`.

### Minor Proof Notes

The statements of Lemma 3.4 and Theorem 3.5 in `arXiv:2402.10383v1` hold verbatim as stated, while their intermediate source proof displays contain the following minor typographical slips addressed in our proofs:

- **Sign of $2 s_0 T$ in trinomial expansions (`lines 373, 405, 449`)**: Equation (3.3) (`line 308`) defines $Q_s(T) = T^2 - 2 s_0 T + |s|^2$ (consistent with `lines 531, 540`), so the trinomial decomposition of $I = Q_s(T)^m Q_s^{-m}(T)$ uses $-2 s_0 T$ rather than $+2 s_0 T$ (`eq_sum_trinomial_iteratedMulSResolventOp` in [`MinimalGrowthPowers.lean`](Papers/arxiv_2402_10383/MinimalGrowthPowers.lean)).
- **Constants and exponents in the proof of Theorem 3.5 (`lines 424, 428–430, 437, 455, 467–472`)**: Lines 424, 428–430, and 437 write $(1 + M)^{\lceil n/2 \rceil}$ instead of $(1 + 3M)^{\lceil n/2 \rceil}$; line 455 writes $t^{n-\beta-\gamma}$ instead of $t^{n-\beta-2\gamma}$; line 472 omits the factor $4^n$ before $(1 + 3M)^n \frac{\|x\|}{t^n}$; and for odd $n$ (`lines 465–468`), splitting at $2\alpha + \beta \ge n$ vs $2\alpha + \beta < n$ handles the $2\alpha + \beta = n$ terms via bounded $Q^{-(n-1)/2}(T) T^n Q^{-(n+1)/2}(T) x$, establishing Eq. (3.15) with no change to Theorem 3.5 (`psiResolvent_le_kFunctional` and `kFunctional_inv_pow_le_psiResolvent` in [`ResolventCharacterization.lean`](Papers/arxiv_2402_10383/ResolventCharacterization.lean)).

## Source & Attribution

- **Title**: *Interpolation between domains of powers of operators in quaternionic Banach spaces*
- **Author(s)**: Fabrizio Colombo, Peter Schlosser
- **Copyright**: Copyright © 2024 Fabrizio Colombo, Peter Schlosser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10383 (`arXiv:2402.10383v1`); DOI: https://doi.org/10.1090/proc/17020; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2402.10383v1` (staged source `main.tex`).
- **Coverage**: Formalizes all compiled definitions, lemmas, propositions, theorems, corollaries, and examples in Sections 2 and 3 inside `namespace Papers.arxiv_2402_10383`, built on `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Discrepancies & reiteration side condition**: Theorem 2.11 and Corollary 2.12 in `arXiv:2402.10383v1` omit the distinct-exponent hypothesis $\theta_0 \neq \theta_1$; we prove them under $\theta_0 \neq \theta_1$ and commit compiling $\theta_0 = \theta_1$ counterexamples on weighted quaternionic $\ell^2(\mathbb{N}, \mathbb{H})$ (see `## Formalization Notes`). Theorem 3.5 also corrects minor constant/exponent typos in the source proof while proving Eq. (3.7)–(3.15) as stated.

## Module Overview & Source Correspondence

Root module: [`Papers/arxiv_2402_10383.lean`](Papers/arxiv_2402_10383/).

| Source section & label | Content | Formal declarations & modules |
|:--- |:--- |:--- |
| Section 2 (`lines 91–132`, Def. 2.1) | Quaternions, slices $\mathbb{S}, \mathbb{C}_i, [s]$, right $\mathbb{H}$-Banach spaces, $\mathcal{B}(X, Y)$ | [`slicePlane`](Papers/arxiv_2402_10383/Foundations.lean), [`sAxialSphere_eq_setOf_imaginaryUnitSphere`](Papers/arxiv_2402_10383/Foundations.lean), [`instNormQuatCLM`](Papers/arxiv_2402_10383/Foundations.lean), [`toRealCLM`](Papers/arxiv_2402_10383/Foundations.lean) |
| Section 2 (Def. 2.2, `lines 136–149`) | Right linear unbounded operators, $\lambda T$, graph norm, closedness | [`realSMulPMap`](Papers/arxiv_2402_10383/Foundations.lean), [`DomainSpace`](Papers/arxiv_2402_10383/Foundations.lean), [`IsClosedQuatOp`](Papers/arxiv_2402_10383/Foundations.lean), [`isClosedQuatOp_iff_isClosed_graph`](Papers/arxiv_2402_10383/Foundations.lean), [`exists_clm_of_domain_eq_top_of_isClosedQuatOp`](Papers/arxiv_2402_10383/Foundations.lean) |
| Section 2 (Defs. 2.3–2.5, Eq. (2.1)–(2.3)) | Interpolation couples, $X \cap Y$, $X + Y$, $K$-functional, $L^p_*$, $(X, Y)_{\theta, p}$ | [`QuatCompatibleCouple`](Papers/arxiv_2402_10383/Foundations.lean), [`QuatCompatibleCouple.kFunctional`](Papers/arxiv_2402_10383/Foundations.lean), [`eLpNorm_multHaar_eq_rpow_comp`](Papers/arxiv_2402_10383/Foundations.lean), [`QuatCompatibleCouple.InterpSpace`](Papers/arxiv_2402_10383/Foundations.lean) |
| Section 2 (Lem. 2.6, Thm. 2.7) | Properties of $(X, Y)_{\theta, p}$ (i)–(vi) and operator interpolation | [`interpSymmEquiv`](Papers/arxiv_2402_10383/Foundations.lean), [`interpReflEquiv`](Papers/arxiv_2402_10383/Foundations.lean), [`subsingleton_interpSpace_of_subsingleton_inter`](Papers/arxiv_2402_10383/Foundations.lean), [`interpInclusion`](Papers/arxiv_2402_10383/Foundations.lean), [`orderedInclusion`](Papers/arxiv_2402_10383/Foundations.lean), [`denseRange_ofInter`](Papers/arxiv_2402_10383/Foundations.lean), [`interpMap`](Papers/arxiv_2402_10383/Foundations.lean), [`opNorm_interpMap_le`](Papers/arxiv_2402_10383/Foundations.lean) |
| Section 2 (Def. 2.8, Prop. 2.9) | Classes $J_\theta(X, Y)$ and $K_\theta(X, Y)$, equivalence characterizations | [`InClassJ`](Papers/arxiv_2402_10383/Foundations.lean), [`InClassK`](Papers/arxiv_2402_10383/Foundations.lean), [`inClassJ_iff_exists_clm_of_interpSpace_one`](Papers/arxiv_2402_10383/Foundations.lean), [`inClassK_iff_exists_clm_to_interpSpace_top`](Papers/arxiv_2402_10383/Foundations.lean), [`interpSpace_inClassJ_and_inClassK`](Papers/arxiv_2402_10383/Foundations.lean) |
| Section 2 (Example 2.10, `lines 261–267`) | $C^1_b(\mathbb{R}^n, \mathbb{H}) \in J_{1/2}(C^0_b, C^2_b) \cap K_{1/2}(C^0_b, C^2_b)$ yet $\neq (C^0_b, C^2_b)_{1/2, p}$ | [`BoundedContDiffQuat`](Papers/arxiv_2402_10383/BoundedContDiff.lean), [`ckQuatCouple`](Papers/arxiv_2402_10383/BoundedContDiff.lean), [`boundedContDiffQuat_one_inClassJ`](Papers/arxiv_2402_10383/BoundedContDiff.lean), [`boundedContDiffQuat_one_inClassK`](Papers/arxiv_2402_10383/ExampleCk.lean), [`boundedContDiffQuat_one_intermediate_not_interpSpace`](Papers/arxiv_2402_10383/ExampleCk.lean) |
| Section 2 (Thm. 2.11, Cor. 2.12, `lines 271–287`) | Reiteration theorem and scale corollary ($\theta_0 \neq \theta_1$), $\theta_0 = \theta_1$ counterexamples | [`reiterateInterpEquiv`](Papers/arxiv_2402_10383/Reiteration.lean), [`interpScaleReiterateEquiv`](Papers/arxiv_2402_10383/Reiteration.lean), [`counterexample_theorem_2_11_theta_eq`](Papers/arxiv_2402_10383/Reiteration.lean), [`counterexample_corollary_2_12_theta_eq`](Papers/arxiv_2402_10383/Reiteration.lean) |
| Section 3 (Def. 3.1, Eq. (3.2)–(3.3)) | Iterated operators $T^n$, Neumann series, $Q_s(T)$, $\rho_S(T)$, $\sigma_S(T)$, $T^n Q_s^{-m}(T)$ | [`iteratedOp`](Papers/arxiv_2402_10383/UnboundedSSpectrum.lean), [`DomainPowSpace`](Papers/arxiv_2402_10383/UnboundedSSpectrum.lean), [`tsum_pow_op_smul_inv_eq`](Papers/arxiv_2402_10383/UnboundedSSpectrum.lean), [`sPencilOp`](Papers/arxiv_2402_10383/UnboundedSSpectrum.lean), [`sResolventSetOp`](Papers/arxiv_2402_10383/UnboundedSSpectrum.lean), [`sResolventOp`](Papers/arxiv_2402_10383/UnboundedSSpectrum.lean), [`iteratedMulSResolventOp`](Papers/arxiv_2402_10383/UnboundedSSpectrum.lean) |
| Section 3 (Def. 3.2, Lem. 3.3, Lem. 3.4) | Minimal-growth operators along $S_\omega$, resolvent power estimates, $D(T^m) \hookrightarrow D(T^n)$, ray calculus | [`IsMinimalGrowthOp`](Papers/arxiv_2402_10383/MinimalGrowthPowers.lean), [`norm_iteratedMulSResolventOp_le`](Papers/arxiv_2402_10383/MinimalGrowthPowers.lean), [`completeSpace_domainPowSpace`](Papers/arxiv_2402_10383/MinimalGrowthPowers.lean), [`domainPowSpaceEmbedCLM`](Papers/arxiv_2402_10383/MinimalGrowthPowers.lean), [`hasDerivAt_pow_smul_sResolventOp_pow_apply`](Papers/arxiv_2402_10383/MinimalGrowthPowers.lean), [`diagMultOp`](Papers/arxiv_2402_10383/MinimalGrowthPowers.lean), [`isMinimalGrowthOp_diagMultOp`](Papers/arxiv_2402_10383/MinimalGrowthPowers.lean) |
| Section 3 (Thm. 3.5) | Resolvent characterization of $(X, D(T^n))_{\theta, p}$ and norm equivalence ($n \ge 1$) | [`psiResolvent`](Papers/arxiv_2402_10383/ResolventCharacterization.lean), [`resolventStarNorm`](Papers/arxiv_2402_10383/ResolventCharacterization.lean), [`mem_range_domainPowOrigInterp_iff_memLp`](Papers/arxiv_2402_10383/ResolventCharacterization.lean), [`exists_norm_equiv_resolventStarNorm`](Papers/arxiv_2402_10383/ResolventCharacterization.lean), [`nonvacuity_resolventCharacterization_diagMultOp`](Papers/arxiv_2402_10383/ResolventCharacterization.lean) |
| Section 3 (Thm. 3.6, Thm. 3.7) | $D(T^k) \in J_{(k-n)/(m-n)}(D(T^n), D(T^m)) \cap K_{(k-n)/(m-n)}(D(T^n), D(T^m))$ and domain reiteration | [`domainPowCouple`](Papers/arxiv_2402_10383/DomainIntermediate.lean), [`exists_norm_domainPowSpace_le_rpow_mul_rpow`](Papers/arxiv_2402_10383/DomainIntermediate.lean), [`domainPowSpace_inClassJ`](Papers/arxiv_2402_10383/DomainIntermediate.lean), [`exists_kFunctional_domainPowCouple_le`](Papers/arxiv_2402_10383/DomainIntermediate.lean), [`domainPowSpace_inClassK`](Papers/arxiv_2402_10383/DomainIntermediate.lean), [`domainPowReiterateEquiv`](Papers/arxiv_2402_10383/DomainIntermediate.lean), [`nonvacuity_domainIntermediate_diagMultOp`](Papers/arxiv_2402_10383/DomainIntermediate.lean) |

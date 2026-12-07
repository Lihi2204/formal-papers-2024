# Formalization of `arXiv:2401.10434`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some coefficient estimates on complex valued kernel $\alpha$-harmonic mappings*
- **Author(s)**: Bo-Yong Long (Boyong Long)
- **Copyright**: Copyright © 2024 Bo-Yong Long (arXiv preprint `arXiv:2401.10434v1`); © 2026 journal version (DOI: https://doi.org/10.1007/s00605-026-02245-8), retained under CC BY 4.0.
- **Source**: https://arxiv.org/abs/2401.10434v1 (`arXiv:2401.10434v1`, 2024 preprint); DOI: https://doi.org/10.1007/s00605-026-02245-8 (*Monatshefte für Mathematik*, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This Lean 4 formalization covers every definition, representation theorem, lemma, proposition,
theorem, and remark in Bo-Yong Long's paper (`arXiv:2401.10434v1`, 535 compiled lines in
`some_coefficient_estimates_on__complex_valued_kernel__alpha-_harmonic_mappings.tex`)
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
imported or added axiomatic pillars and zero `sorry`s.

Three mathematical discrepancies in the compiled source text were identified during formalization,
formally refuted by standard-Lean-axioms counterexample theorems, and paired with their sharp
repaired formulations (detailed in [Formalization Notes](#formalization-notes)):

1. **Theorem 1.2 (repaired)**: the Heinz-type lower bound
   $|c_1|^2 + \frac{3\sqrt{3}}{\pi}|c_0|^2 + (\alpha+1)^{-2}|c_{-1}|^2 \ge \frac{27}{4\pi^2}$
   (`heinz_type_lemma`, `heinz_type_lemma_wirtinger`) requires univalence
   (`Set.InjOn u Complex.openUnitDisk`), without which $u(z) = z^2$ violates it for every
   $\alpha > -1$ (`heinz_type_lemma_unrepaired_disproof`). Sharpness of $\frac{27}{4\pi^2}$ is
   proved at $\alpha = 0$ as an infimum over smooth univalent harmonic surjections
   $\mathbb{D} \to \mathbb{D}$ via a self-contained $C^3$ Radó--Kneser--Choquet theorem
   (`rkc_smooth_circle_diffeo`, `heinz_sharpness_alpha_zero`).
2. **Lemma 2.1(1) (repaired)**: strict inequality $P_{\alpha,1}(x) > (\alpha+1)^{-1}$ holds for
   $\alpha > 0$ on $[0, 1)$ (`lemma2_1_pos`) and non-strictly for $\alpha \ge 0$ (`lemma2_1_nonneg`),
   failing strictly at $\alpha = 0$ (`lemma2_1_zero_alpha_disproof`, `not_lemma2_1_unrepaired`).
3. **Lemma 2.2 and Remark 1(2) (repaired & refuted)**: $g(\alpha) = \Gamma(\alpha+1)/\Gamma(\alpha/2+1)^2$
   satisfies $g(\alpha) > 1$ (not $< 1$) on $(-1, 0)$ (`lemma2_2_repaired`,
   `not_lemma2_2_unrepaired`). While the $L^1$ estimate $|U_\alpha(z)| \le g(\alpha)$ holds for all
   $\alpha > -1$ (`norm_extremalU_le_gAlpha`), $U_\alpha(\mathbb{D})$ always has $1$ in its closure
   (`tendsto_extremalU_radial_zero_one`, `not_closure_image_extremalU_subset_disk`), can exit
   $\mathbb{D}$ for $\alpha \in (-1, 0)$ (`exists_norm_extremalU_gt_one`), and misses $-3/4 \in \mathbb{D}$
   when $\alpha = 0$ (`not_extremalU_zero_image_eq_disk`).

## Main Results and Source Correspondence

| Source item (`some_coefficient_estimates...tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Weighted Laplacian $\Delta_{\alpha,z}$, $P_{\alpha,k}$, $\mathcal{P}_\alpha$, $H_\alpha$, $S_{H_\alpha}$, $S^o_{H_\alpha}$, $TS_{H_\alpha}$, $TS^o_{H_\alpha}$ (`L67-191`) | `alphaWeight`, `alphaLaplacian`, `IsAlphaHarmonic`, `kernelP`, `poissonKernelAlpha`, `HasUnitConvergenceRadius`, `HasAlphaSeries`, `IsAlphaSensePreservingOnDisk`, `HAlpha`, `SHAlpha`, `SOHAlpha`, `TSHAlpha`, `TSOHAlpha`, `kernelP_one_eq_beta` | `Kernel.lean` |
| Poisson kernel expansion `(1.5)` & Remark 1 $L^1$ bound `(0.6)` (`L329-332`, `L363-365`) | `poissonKernelAlpha_hasAlphaSeries`, `poissonKernelAlpha_hasSum`, `integral_norm_poissonKernelAlpha_le` | `PoissonKernel.lean` |
| Theorem 1.1 (equations `(1.5)` and `(1.6)`, `L103-118`) | `isAlphaHarmonic_iff_exists_hasAlphaSeries`, `contDiffOn_of_hasAlphaSeries`, `alphaHarmonic_of_hasAlphaSeries`, `hasAlphaSeries_of_isAlphaHarmonic`, `HasAlphaSeries.unique_coeffs`, `shAlpha_coeff_neg_one_norm_lt_one` | `Representation.lean` |
| Lemma 2.1 (`L233-237`) & Lemma 2.2 (`L245-254`) | `lemma2_1_pos`, `lemma2_1_nonneg`, `lemma2_1_neg`, `not_lemma2_1_unrepaired`, `lemma2_2_repaired`, `one_le_gAlpha`, `not_lemma2_2_unrepaired` | `SpecialBounds.lean` |
| Boundary limit of $P_{\alpha,k}$, Parseval inequality `(2.9)`, $L^2$ boundary representation `(2.6)-(2.8)` | `tendsto_kernelP_one`, `parseval_alphaSeries_tsum_le_one`, `exists_boundaryFunc_of_hasAlphaSeries_norm_le_one`, `poissonKernelAlpha_integral_eq_one` | `BoundaryLimit.lean` |
| Shell kernel bounds, a.e. radial limits, crosscut non-separation, and monotone/antitone lift $\theta$ | `norm_poissonKernelAlpha_le`, `exists_boundaryFunc_of_injOn_image_eq`, `interval_constancy_of_eq`, `exists_monotone_or_antitone_boundary_lift` | `RadialBoundary.lean`, `RadialCrosscut.lean`, `BoundaryLift.lean` |
| Hall's inequality `(2.5)`, Fourier shift `(2.2)-(2.4)`, Steklov mollification, and Heinz bound from boundary lift | `hallDiscreteObj_le`, `hallJ_le_of_monotone`, `hall_integral_ineq_of_monotone`, `parseval_shift_hallJ_eq`, `hallM_parseval_upper_bound`, `heinz_coeff_lower_bound_of_monotone_or_antitone` | `HallDiscrete.lean`, `HallInequality.lean`, `BoundaryHall.lean` |
| Remark 1 extremal mapping $U_\alpha$ (`L345-368`) | `extremalBoundary`, `extremalU`, `norm_extremalU_le_gAlpha`, `hasAlphaSeries_extremalU`, `extremalU_coeffs`, `tendsto_extremalU_radial_zero_one`, `not_closure_image_extremalU_subset_disk`, `exists_norm_extremalU_gt_one` | `HeinzExtremal.lean` |
| Smooth ($C^3$) Radó--Kneser--Choquet theorem ($\alpha = 0$) | `norm_rkcFourier_le_div_cube`, `rkc_hopf_inj_near_one`, `complexJacobian_rkcPoisson_pos`, `rkc_smooth_circle_diffeo` | `SmoothRKCFourier.lean`, `SmoothRKCHopf.lean`, `SmoothRKCJacobian.lean`, `SmoothRKC.lean` |
| Theorem 1.2 (eq. `(1.7)`, `L143-151`) + notes & $\alpha = 0$ sharpness | `heinz_type_lemma`, `heinz_type_lemma_wirtinger`, `heinz_type_lemma_unrepaired_disproof`, `not_heinz_type_lemma_unrepaired`, `not_extremalU_zero_image_eq_disk`, `heinz_sharpness_alpha_zero`, `heinz_type_lemma_id_witness` | `HeinzLemma.lean` |
| Theorem 1.3 (`L161-166`) & Proposition 1.4 (`L174-176`) | `schwarz_rigidity`, `not_complexJacobian_zero_gt_one`, `not_exists_sensePreserving_complexJacobian_zero_gt_one`, `schwarz_rigidity_id_witness` | `SchwarzRigidity.lean` |
| Theorem 1.5 (eq. `(1.8)`, `L196-208`) | `typicallyReal_denom_pos`, `typicallyReal_coeff_bound`, `typicallyReal_coeff_bound_beta`, `typicallyReal_coeff_bound_gamma`, `typicallyReal_id_witness_nonneg`, `typicallyReal_id_witness_neg`, `typicallyReal_affine_witness_zero` | `TypicallyReal.lean` |

## Module Structure

- `Papers/arxiv-2401.10434.lean`: Umbrella export module importing all 19 leaf modules below.
- `Papers/arxiv-2401.10434/Kernel.lean`: Weighted Laplace operator $\Delta_{\alpha,z}$, kernels $P_{\alpha,k}$ and $\mathcal{P}_\alpha$, series condition, sense-preserving predicates, and subclasses $H_\alpha$, $S_{H_\alpha}$, $S^o_{H_\alpha}$, $TS_{H_\alpha}$, $TS^o_{H_\alpha}$.
- `Papers/arxiv-2401.10434/PoissonKernel.lean`: Series expansion of $\mathcal{P}_\alpha(ze^{-i\varphi})$ and Remark 1 $L^1$ bound `(0.6)`.
- `Papers/arxiv-2401.10434/Representation.lean`: Proof of Theorem 1.1 (`isAlphaHarmonic_iff_exists_hasAlphaSeries`), regularity, and coefficient uniqueness.
- `Papers/arxiv-2401.10434/SpecialBounds.lean`: Repaired Lemma 2.1 and Lemma 2.2 together with literal refutations.
- `Papers/arxiv-2401.10434/BoundaryLimit.lean`: Radial limits of $P_{\alpha,k}$, Parseval inequality `(2.9)`, $L^2$ boundary limits, and Poisson representation `(2.6)`.
- `Papers/arxiv-2401.10434/RadialBoundary.lean`, `RadialCrosscut.lean`, `BoundaryLift.lean`: Almost-everywhere radial limits, crosscut non-separation, and extraction of a monotone/antitone boundary lift $\theta$.
- `Papers/arxiv-2401.10434/HallDiscrete.lean`, `HallInequality.lean`, `BoundaryHall.lean`: Discrete and integral Hall inequalities `(2.5)`, Parseval shift identity `(2.2)`--`(2.3)`, and boundary Heinz lower bound `(1.7)`.
- `Papers/arxiv-2401.10434/HeinzExtremal.lean`: Analysis of $U_\alpha$ and refutation of Remark 1(2) for $\alpha \in (-1, 0)$ and $\alpha > -1$.
- `Papers/arxiv-2401.10434/SmoothRKCFourier.lean`, `SmoothRKCHopf.lean`, `SmoothRKCJacobian.lean`, `SmoothRKC.lean`: Four-step proof of the $C^3$ Radó--Kneser--Choquet theorem (`rkc_smooth_circle_diffeo`).
- `Papers/arxiv-2401.10434/HeinzLemma.lean`: Repaired Theorem 1.2, $u(z) = z^2$ counterexample, non-surjectivity of $U_0$, sharpness at $\alpha = 0$, and non-vacuity witness.
- `Papers/arxiv-2401.10434/SchwarzRigidity.lean`: Theorem 1.3, Proposition 1.4, and non-vacuity witness.
- `Papers/arxiv-2401.10434/TypicallyReal.lean`: Theorem 1.5 (including Beta and Gamma forms) and non-vacuity witnesses.

## Formalization Notes

This document records mathematical discrepancies identified during formalization of Bo-Yong Long
(Boyong Long), *"Some coefficient estimates on complex valued kernel $\alpha$-harmonic mappings"*
(`arXiv:2401.10434v1`, DOI `10.1007/s00605-026-02245-8`, compiled manuscript
`some_coefficient_estimates_on__complex_valued_kernel__alpha-_harmonic_mappings.tex`).
All counterexample, refutation, and repaired proofs below hold under standard Lean axioms.

---

### 1. Theorem 1.2 (`L143-151`, eq. `(1.7)`): Omitted Univalence Hypothesis

- **Compiled statement**: For $\alpha > -1$, if $u(z)$ is a complex-valued kernel
  $\alpha$-harmonic mapping of the form `(1.5)` mapping $\mathbb{D}$ onto $\mathbb{D}$, then
  $$|c_1|^2 + \frac{3\sqrt{3}}{\pi}|c_0|^2 + \frac{1}{(\alpha + 1)^2}|c_{-1}|^2 \ge \frac{27}{4\pi^2}.$$
- **Discrepancy**: Without univalence of $u$ on $\mathbb{D}$, the inequality does not hold.
  In the proof (`L268-269`), obtaining a nondecreasing boundary lift $\theta$ with shift
  $\theta(\varphi + 2\pi) = \theta(\varphi) + 2\pi$ requires $u$ to be injective on $\mathbb{D}$:
  for every $\alpha > -1$, the holomorphic monomial $u(z) = z^2$ is $\alpha$-harmonic
  (`isAlphaHarmonic_pow`), admits an $\alpha$-harmonic series with $c_2 = 1$ and $c_k = 0$ for
  $k \ne 2$, is sense-preserving on $\mathbb{D}$, and maps $\mathbb{D}$ onto $\mathbb{D}$, yet
  $c_1 = c_0 = c_{-1} = 0$ gives left-hand side $0 < \frac{27}{4\pi^2}$.
- **Formalization & repair**:
  - Counterexample and literal quantified refutation for all $\alpha > -1$:
    `Papers.arxiv_2401_10434.heinz_type_lemma_unrepaired_disproof` and
    `Papers.arxiv_2401_10434.not_heinz_type_lemma_unrepaired`
    (`Papers/arxiv-2401.10434/HeinzLemma.lean`).
  - Repaired theorem with `Set.InjOn u Complex.openUnitDisk`:
    `Papers.arxiv_2401_10434.heinz_type_lemma` and
    `Papers.arxiv_2401_10434.heinz_type_lemma_wirtinger`
    (`Papers/arxiv-2401.10434/HeinzLemma.lean`).

---

### 2. Lemma 2.1(1) (`L233-237`): Strict Inequality at $\alpha = 0$

- **Compiled statement**: For $\alpha \in [0, +\infty)$, Lemma 2.1(1) states
  $1 \ge P_{\alpha,1} > (1 + \alpha)^{-1}$.
- **Discrepancy**: At $\alpha = 0$, $P_{0,1}(x) = \int_0^1 1\,dt = 1 = (1 + 0)^{-1}$ for every
  $x$, so the strict inequality $P_{\alpha,1} > (1 + \alpha)^{-1}$ fails at $\alpha = 0$ (and at the
  boundary point $x = 1$ for all $\alpha \ge 0$). The downstream proof of Theorem 1.5 (`L473`)
  only uses $P_{\alpha,1}(r^2) \le 1$ together with $|c_{-1}| < 1$ to obtain
  $1 - c_{-1} P_{\alpha,1}(r^2) > 0$, so Theorem 1.5 holds unaffected.
- **Formalization & repair**:
  - Counterexample and literal quantified refutation:
    `Papers.arxiv_2401_10434.lemma2_1_zero_alpha_disproof` and
    `Papers.arxiv_2401_10434.not_lemma2_1_unrepaired`
    (`Papers/arxiv-2401.10434/SpecialBounds.lean`).
  - Repaired bounds: `Papers.arxiv_2401_10434.lemma2_1_pos` (strict on $[0, 1)$ when
    $\alpha > 0$), `Papers.arxiv_2401_10434.lemma2_1_pos_Ioo` (strict on both sides on $(0, 1)$
    when $\alpha > 0$), and `Papers.arxiv_2401_10434.lemma2_1_nonneg` (non-strict
    $(\alpha + 1)^{-1} \le P_{\alpha,1}(x) \le 1$ for $\alpha \ge 0$ and $x \in [0, 1)$)
    (`Papers/arxiv-2401.10434/SpecialBounds.lean`).

---

### 3. Lemma 2.2 (`L245-254`), Introduction (`L153`), and Remark 1(2) (`L361-368`): Reversed Inequality for $g(\alpha)$ and Mapping Behavior of $U_\alpha$

- **Compiled statements**:
  1. Lemma 2.2 (`L245-254`) defines $g(\alpha) = \Gamma(\alpha + 1) / \Gamma(\alpha / 2 + 1)^2$
     and states $g(\alpha) < 1$ for $\alpha \in (-1, 0)$, writing
     $\frac{d}{d\alpha}(\log g(\alpha)) = \psi(\alpha + 1) - \psi(\alpha / 2 + 1) < 0$ and
     deducing $g(\alpha) < g(0) = 1$ from monotonicity.
  2. Using Lemma 2.2, `L153` and Remark 1(2) (`L365-368`) assert that for $\alpha \in (-1, 0)$,
     $|U_\alpha(z)| \le g(\alpha) < 1$ on $\mathbb{D}$ and $U_\alpha(\mathbb{D})$ is a relatively
     compact subset of $\mathbb{D}$.
  3. At `L353-355`, the paper invokes $U_\alpha$ to assert sharpness of `(1.7)` in Theorem 1.2,
     even though Remark 1(2) notes that at $\alpha = 0$, $U_0(\mathbb{D})$ is an equilateral
     triangle inside $\mathbb{T}$ (hence not onto $\mathbb{D}$).
- **Discrepancies**:
  1. Since $\frac{d}{d\alpha}(\log g(\alpha)) < 0$ on $(-1, 0)$ and $g(0) = 1$, $g$ is strictly
     *decreasing* on $(-1, 0]$, so $g(\alpha) > g(0) = 1$ (rather than $< 1$) for all
     $\alpha \in (-1, 0)$. For example, $g(-1/2) > 1$.
  2. The $L^1$ kernel estimate $(2\pi)^{-1} \int_0^{2\pi} |\mathcal{P}_\alpha(z e^{-i\varphi})|\,d\varphi \le g(\alpha)$
     and hence $|U_\alpha(z)| \le g(\alpha)$ are valid for all $\alpha > -1$ and $z \in \mathbb{D}$.
     However, for every $\alpha > -1$, the radial boundary limit satisfies
     $\lim_{r \to 1^-} U_\alpha(r) = 1$, so $1 \in \overline{U_\alpha(\mathbb{D})} \setminus \mathbb{D}$
     and $\overline{U_\alpha(\mathbb{D})} \not\subseteq \mathbb{D}$ ($U_\alpha(\mathbb{D})$ is not
     relatively compact in $\mathbb{D}$). Moreover, at $\alpha = -3999/4000 \in (-1, 0)$ and
     $z = -19/20 \in \mathbb{D}$, $\|U_\alpha(z)\| > 1$, so $U_\alpha$ is not a self-map of
     $\mathbb{D}$ in general when $\alpha \in (-1, 0)$.
  3. At $\alpha = 0$, $\mathrm{Re}(U_0(z)) \ge -1/2$ for every $z \in \mathbb{D}$, so
     $-3/4 \in \mathbb{D} \setminus U_0(\mathbb{D})$ and $U_0(\mathbb{D}) \ne \mathbb{D}$.
     Sharpness of `(1.7)` at $\alpha = 0$ holds as an infimum over smooth univalent harmonic
     surjections $\mathbb{D} \to \mathbb{D}$ approximating the boundary function of $U_0$ via the
     smooth ($C^3$) Radó--Kneser--Choquet theorem (`rkc_smooth_circle_diffeo`).
- **Formalization & repair**:
  - Refutations and repairs of Lemma 2.2:
    `Papers.arxiv_2401_10434.lemma2_2_neg_half_disproof`,
    `Papers.arxiv_2401_10434.not_lemma2_2_unrepaired`,
    `Papers.arxiv_2401_10434.lemma2_2_repaired`,
    `Papers.arxiv_2401_10434.strictAntiOn_gAlpha_Ioc`,
    `Papers.arxiv_2401_10434.strictMonoOn_gAlpha_Ici`, and
    `Papers.arxiv_2401_10434.one_le_gAlpha` (`Papers/arxiv-2401.10434/SpecialBounds.lean`).
  - Valid Remark 1 upper bound and refutations of Remark 1(2) / `L153`:
    `Papers.arxiv_2401_10434.norm_extremalU_le_gAlpha`,
    `Papers.arxiv_2401_10434.tendsto_extremalU_radial_zero_one`,
    `Papers.arxiv_2401_10434.not_closure_image_extremalU_subset_disk`, and
    `Papers.arxiv_2401_10434.exists_norm_extremalU_gt_one`
    (`Papers/arxiv-2401.10434/HeinzExtremal.lean`), together with
    `Papers.arxiv_2401_10434.not_extremalU_zero_image_eq_disk`
    (`Papers/arxiv-2401.10434/HeinzLemma.lean`).
  - Sharpness at $\alpha = 0$ via smooth Radó--Kneser--Choquet approximations:
    `Papers.arxiv_2401_10434.rkc_smooth_circle_diffeo` (`Papers/arxiv-2401.10434/SmoothRKC.lean`)
    and `Papers.arxiv_2401_10434.heinz_sharpness_alpha_zero`
    (`Papers/arxiv-2401.10434/HeinzLemma.lean`).

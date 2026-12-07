# Formalization of `arXiv:2408.08646v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Mauro Piccioni and Jacek Wesołowski,
> *Reversible Markov kernels and involutions on product spaces*,
> `arXiv:2408.08646v1` (`2024-08-16`).

## Formalization Notes

Source checked: Mauro Piccioni and Jacek Wesołowski, *Reversible Markov kernels and involutions on product spaces*, compiled text of `RMK.tex` (`arXiv:2408.08646v1`, `2024-08-16`).

---

### 1. Measurability / Standard Borel Hypotheses in Proposition 2 and Corollary 1

- **Source location**: Section 3, Proposition 2 (`\label{twobasic}`, `RMK.tex:301`) and Corollary 1 (`\label{fgf}`, `RMK.tex:356`) of `arXiv:2408.08646v1`.
- **Note**: Proposition 2 assumes that $f : \mathcal{X} \times \mathcal{U} \to \mathcal{X}$ generates a $\mu$-reversible kernel, satisfies the assumptions of Proposition 1, and has measurable canonical augmentation $g_f$, concluding that $(f, g_f)$ preserves $\mu \otimes \nu$. Corollary 1 states the corresponding existence equivalence under the same assumptions. On arbitrary measurable spaces $(\mathcal{X}, \mathcal{U})$, measurability of $f$ and $g_f$ alone does not ensure measurability of the fixed-first-coordinate locus $F = \{(x, u) : f(x, u) = x\}$, the off-diagonal uniquely accessible set $U_f \setminus D$, or the restriction of $\sigma$ (`uniqueWitness f`) to $U_f \setminus D$ (which are used in the change-of-variables step $\Pr((X, \sigma(X, f(X, U))) \in B \cap F^c)$). When $\mathcal{X}$ and $\mathcal{U}$ are standard Borel spaces (`StandardBorelSpace`), all three measurability properties hold automatically via Lusin–Souslin, so Proposition 2 and Corollary 1 hold without extra assumptions.
- **Formal counterexample**: `prop_twobasic_general_counterexample` and `cor_fgf_general_counterexample` in `Reversibility.lean` equip $\mathbb{R}$ with the countable–cocountable $\sigma$-algebra (`CocountableReal`), take $\mathcal{U} = \{\mathrm{false}, \mathrm{true}\}$, $f(x, \mathrm{true}) = x + 1$, $f(x, \mathrm{false}) = x - 1$ (so $g_f(x, u) = \neg u$ is measurable and $F = \emptyset$ is measurable), $\mu = \mathrm{cocountableProb}$ ($0$ on countable sets, $1$ on cocountable sets), and $\nu = \frac{3}{4}\delta_{\mathrm{true}} + \frac{1}{4}\delta_{\mathrm{false}}$. The kernel is $\mu$-reversible, yet $(f, g_f)$ swaps the two $\mathrm{Bool}$ atoms of mass $3/4$ and $1/4$ and therefore preserves no product probability measure $\mu' \otimes \nu$.
- **Formalized statements**: `prop_twobasic_of_measurable`, `cor_fgf_of_measurable`, and `cor_fgf_exists_of_measurable` prove the conclusions on general measurable spaces under explicit measurability hypotheses for $F$, $U_f \setminus D$, and $\sigma|_{U_f \setminus D}$; `prop_twobasic`, `cor_fgf`, and `cor_fgf_exists` in `Reversibility.lean` establish the unconditional versions on standard Borel spaces.

---

### 2. Non-Degeneracy (`non-Dirac`) Hypothesis in Examples 4 and 5

- **Source location**: Section 3, Example 4 (`\label{ex:char}`, `RMK.tex:351`) and Example 5 (`RMK.tex:366–376`) of `arXiv:2408.08646v1`.
- **Note**: Example 4 states that when $U$ is not Gamma distributed on $\mathbb{R}_+$, the Matsumoto–Yor kernel $K(x, \cdot) = \Pr((x + U)^{-1} \in \cdot)$ is never reversible. Example 5 characterizes the product probability measures on $(0, 1)^2$ preserved by $(f, g_f) = (\frac{1 - u}{1 - ux}, 1 - ux)$ as $\{\mathrm{Beta}_I(p, q) \otimes \mathrm{Beta}_I(p + q, p) : p, q > 0\}$. Both characterization statements omit the hypothesis that the marginal distribution ($\nu$ or $\mu$) is not a Dirac point mass: any fixed point $(x_0, u_0)$ of the involution $(f, g_f)$ produces an invariant Dirac product measure $\delta_{x_0} \otimes \delta_{u_0}$ and a $\delta_{x_0}$-reversible kernel for a non-Gamma / non-Beta law $\delta_{u_0}$. (By contrast, the second sentence of Example 5—that for $U \sim \mathrm{Beta}_I(a, b)$ the kernel is reversible if and only if $a > b$—requires no additional assumption because $\mathrm{Beta}_I(a, b)$ is non-Dirac, and is proved unconditionally in `example5_beta_kernel_reversible_iff`.)
- **Formal counterexamples**:
  - `example4_dirac_counterexample` (`LetacWesolowski.lean`) and `example4_dirac_reversibility_witness` (`Examples.lean`) verify that $\mu_0 = \delta_{1/2}$ and $\nu_0 = \delta_{3/2}$ on $\mathbb{R}_+$ satisfy $f(1/2, 3/2) = 1/2$ and $g_f(1/2, 3/2) = 3/2$, so $\mu_0 \otimes \nu_0$ is preserved and the Matsumoto–Yor kernel is $\mu_0$-reversible while $\nu_0$ is not a Gamma distribution.
  - `seshadri_wesolowski_dirac_counterexample` (`SeshadriWesolowski.lean`) verifies that $\mu_0 = \delta_{1/2}$ and $\nu_0 = \delta_{2/3}$ on $(0, 1)$ satisfy $f(1/2, 2/3) = 1/2$ and $g_f(1/2, 2/3) = 2/3$, so $\mu_0 \otimes \nu_0$ is preserved while $\nu_0$ is not a Beta distribution.
- **Amended statements**: `letac_wesolowski_of_invariant` (`LetacWesolowski.lean`), `example4_not_reversible_of_not_gamma`, `example4_reversible_exists_iff` (`Examples.lean`), `seshadri_wesolowski_of_invariant`, `seshadri_wesolowski_of_invariant_left` (`SeshadriWesolowski.lean`), and `example5_invariant_product_laws_iff`, `example5_invariant_product_laws_iff_left` (`Examples.lean`) explicitly assume non-Diracness.

---

### 3. Bernoulli Parameter in Sethuraman's Beta Walk Stationary Law (Example 6)

- **Source location**: Section 3, Example 6 (`RMK.tex:382`) of `arXiv:2408.08646v1`.
- **Note**: For the Beta walk forward map $f(x, (u_0, u_1)) = (1 - u_1)x + u_0 u_1$ on $(0, 1) \times (\{0, 1\} \times (0, 1))$, the compiled text states that $f(X, (U_0, U_1)) \stackrel{d}{=} X$ when $X \sim \mathrm{Beta}_I(a_0, a_1)$, $U_0 \sim \mathrm{Bernoulli}(\frac{a_1}{a_0 + a_1})$, and $U_1 \sim \mathrm{Beta}_I(1, a_0 + a_1)$ are independent. With $u_0 = 1$ moving the state toward $1$ and $u_0 = 0$ toward $0$, stationarity requires $\Pr(U_0 = 1) = \frac{a_0}{a_0 + a_1}$ rather than $\frac{a_1}{a_0 + a_1}$: taking expectations yields
  $$\mathbb{E}[f(X, (U_0, U_1))] = \frac{a_0 + a_1}{1 + a_0 + a_1} \cdot \frac{a_0}{a_0 + a_1} + \frac{\Pr(U_0 = 1)}{1 + a_0 + a_1},$$
  which equals $\mathbb{E}[X] = \frac{a_0}{a_0 + a_1}$ if and only if $\Pr(U_0 = 1) = \frac{a_0}{a_0 + a_1}$.
- **Formal counterexample**: `sethuraman_betaWalk_typo_counterexample` and `sethuraman_betaWalk_typo_hasLaw_false` in `Examples.lean` take $a_0 = 1$, $a_1 = 2$ (so $X \sim \mathrm{Beta}_I(1, 2)$ has mean $1/3$) and $U_0 \sim \mathrm{Bernoulli}(a_1 / (a_0 + a_1)) = \mathrm{Bernoulli}(2/3)$, proving that the pushed-forward distribution has mean $5/12 \neq 1/3$ and hence does not equal $\mathrm{Beta}_I(1, 2)$.
- **Amended statements**: `sethuraman_betaWalk_stationary`, `sethuraman_betaWalk_hasLaw_pair`, and `sethuraman_betaWalk_hasLaw` in `Examples.lean` establish Sethuraman's stationarity theorem with $U_0 \sim \mathrm{Bernoulli}(a_0 / (a_0 + a_1))$.

---

### 4. Scope of $p < q$ in Proposition 3 (Reflecting Random Walk)

- **Source location**: Section 4, Proposition 3 (`RMK.tex:472`) of `arXiv:2408.08646v1`.
- **Note**: For independent $X$ on $\mathbb{N}_0$ ($\Pr(X = 0) < 1$) and $U \in \{-1, 0, 1\}$ with $\Pr(U = 1) = p$, $\Pr(U = 0) = r$, $\Pr(U = -1) = q$, and $p q > 0$, Proposition 3 asserts that independence of $Y = (X + U)^+$ and $V = -U - 2(X + U)^-$ implies unconditionally that $p < q$, before splitting into (i) $r > 0$ and (ii) $r = 0$. In fact, as seen in the paper's own equations at `RMK.tex:526` and `RMK.tex:543`, independence forces $0 < p' < q$ and $0 < p < q'$ (where $p' = \Pr(V = 1)$, $q' = \Pr(V = -1)$). When $r > 0$ (where $q' = q$) or when $r = 0$ and $p' = p$, this implies $p < q$; however, when $r = 0$ and $p' \neq p$, the conditional geometric family of part (ii) exists even when $p \geq q$.
- **Formal counterexample**: `prop_reflectingWalk_char_counterexample` in `ReflectingWalk.lean` constructs an explicit probability space with $p = 2/3$, $q = 1/3$, $r = 0$, $p' = 1/6$, $q' = 5/6$ ($\rho^2 = 2/5 \in (0, 1)$) satisfying $\Pr(X = 0) < 1$, $p q > 0$, independence of $X$ and $U$, and independence of $Y$ and $V$, while $q = 1/3 < 2/3 = p$.
- **Formalized statement**: `prop_reflectingWalk_char` in `ReflectingWalk.lean` proves $0 < p' < q$ and $0 < p < q'$ unconditionally, deduces $p < q$ in part (i) ($r > 0$) and in the subcase $p' = p$ of part (ii) ($r = 0$), and proves all remaining conclusions of parts (i) and (ii) intact.

## Source & Attribution

- **Title**: *Reversible Markov kernels and involutions on product spaces*
- **Author(s)**: Mauro Piccioni, Jacek Wesołowski
- **Copyright**: Copyright © 2024 Mauro Piccioni, Jacek Wesołowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08646 (`arXiv:2408.08646v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized text**: Compiled body of `RMK.tex` (`arXiv:2408.08646v1`, abstract through Section 5, Example 8, stopping strictly before the trailing `\begin{comment}` block in lines 652–660).
- **Source discrepancies**: Four statement-level discrepancies identified in `arXiv:2408.08646v1`—standard Borel/measurability assumptions in Proposition 2 and Corollary 1, non-Dirac assumptions in Examples 4 and 5, the Bernoulli parameter in Sethuraman's Beta walk stationary law in Example 6, and the `r = 0` scope of `p < q` in Proposition 3—are documented with verified Lean counterexamples and amended theorems in `## Formalization Notes`.

## Modules & Section Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2408_08646`, exported via `Papers/arxiv_2408_08646.lean`:

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Basic.lean` | Section 1 (`intro`, eqs. `ker`, `xfu`), Section 2 (Prop. 1 `basic`, Ex. 2–3, Rem. 1 `KdV`) | `randFunKernel`, `isReversible_randFunKernel_iff_identDistrib`, `isReversible_randFunKernel_of_involutive_measurePreserving`, `accessibleSet`, `uniqueAccessibleSet`, `augmentationFun`, `augmentationMap`, `prop_basic`, `myF`, `myFTilde`, `PosDefMat`, `existsUnique_posDefMat_mul_self`, `matrixKummerF`, `kdvF`, `involutive_kdv_iff`, `kdvG₁`, `kdvG₂` |
| `Reversibility.lean` | Section 2 Rem. 1 necessity; Section 3 (Prop. 2 `twobasic`, Cor. 1 `fgf`, Rem. 3 KdV measures) | `accessibleSet_symmetric_of_involutive`, `prop_twobasic_of_measurable`, `cor_fgf_of_measurable`, `prop_twobasic`, `cor_fgf`, `cor_fgf_exists`, `CocountableReal`, `prop_twobasic_general_counterexample`, `cor_fgf_general_counterexample`, `kdvMu`, `kdvNu`, `kdv_map_g1_eq`, `isReversible_kdvF`, `kdv_map_g2_ne` |
| `SeshadriWesolowski.lean` | Section 3, Example 5 (Seshadri–Wesołowski Beta involution & characterization) | `UnitIoo`, `swF`, `coe_augmentationFun_swF`, `involutive_augmentationMap_swF`, `unitIooBeta`, `map_augmentationMap_swF_beta`, `seshadri_wesolowski_of_invariant`, `seshadri_wesolowski_of_invariant_left`, `seshadri_wesolowski_dirac_counterexample` |
| `LetacWesolowski.lean` | Section 1, Example 1 & Section 3, Example 4 (Matsumoto–Yor & Letac–Wesołowski) | `posRealGIG`, `posRealGamma`, `map_augmentationMap_myF_gig_gamma`, `randFunKernel_myF_apply_eq`, `randFunKernel_myF_apply_eq_inv_sub`, `isReversible_randFunKernel_myF_gig_gamma`, `letac_wesolowski_of_invariant`, `example4_dirac_counterexample` |
| `Burke1D.lean` | Section 3, Remark 2 (1D stationary Markov chain & Burke output sequence) | `burkeStepSeq`, `burkeOutputSeq`, `hasLaw_burkeStepSeq`, `hasLaw_burkeStepSeq_shift`, `hasLaw_burkeState_indep`, `hasLaw_burkeOutputSeq`, `iIndepFun_burkeOutputSeq`, `identDistrib_burkeStepSeq_of_burkeOutputSeq` |
| `BurkeField.lean` | Section 3, Remark 2 (2D `ℕ × ℕ` field, dual kernel, `ℤ × ℤ` Kolmogorov extension) | `burkeField2D`, `burkeNatLaw`, `map_shift_burkeNatLaw`, `hasLaw_fieldX_col`, `iIndepFun_fieldU_col`, `iIndepFun_fieldX_row`, `burkeDualKernel`, `isReversible_burkeDualKernel`, `hasLaw_fieldU_row`, `burkeZ2Family`, `burkeZ2Law`, `map_shift_burkeZ2Law`, `ae_burkeZ2Law_rec`, `map_eval_burkeZ2Law`, `burkeZ2CrosasLaw`, `map_shift_burkeZ2CrosasLaw`, `ae_burkeZ2CrosasLaw_rec` |
| `Examples.lean` | Section 3, Examples 4–6 (Matsumoto–Yor, Seshadri–Wesołowski, Beta walk) | `example4_reversibility_gamma`, `example4_not_reversible_of_not_gamma`, `example4_reversible_exists_iff`, `example5_invariant_product_laws_iff`, `example5_beta_kernel_reversible_iff`, `betaWalkF`, `augmentationFun_betaWalkF`, `sethuraman_betaWalk_stationary`, `sethuraman_betaWalk_hasLaw`, `sethuraman_betaWalk_typo_counterexample`, `betaWalk_no_invariant_product_measure`, `betaWalk_not_reversible`, `betaWalk_not_identDistrib` |
| `ReflectingWalk.lean` | Section 4, Example 7 & Proposition 3 (reflecting random walk on `ℕ`) | `WalkStep`, `rwF`, `rwG`, `rwGSwapped`, `accessibleSet_rwF`, `uniqueAccessibleSet_rwF`, `eq_rwG_or_rwGSwapped_of_involutive`, `walkNu`, `walkGeoParam`, `isReversible_randFunKernel_rwF`, `map_augmentationMap_rwF`, `prop_reflectingWalk_char`, `prop_reflectingWalk_char_counterexample` |
| `SkorokhodRosenblatt.lean` | Section 5 (Skorokhod & Rosenblatt representation, Example 8 Gaussian AR(1)) | `unitLebesgue`, `OpenIvl`, `kernelCdf`, `skF`, `coe_augmentationFun_skF`, `randFunKernel_skF_eq`, `skorokhod_augmentation_laws`, `rosenblattCdf`, `condDistrib_skF_ae_eq`, `rosenblattCdf_skF_law_and_indep`, `gaussK`, `gaussMu`, `gaussF`, `gaussG`, `gaussH`, `cov_gauss_ar1_eq_zero`, `map_gaussH_eq`, `isReversible_gaussK` |

## Verification

Built and checked using scoped Lean targets under `Papers.arxiv_2408_08646`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_08646'
lake exe axioms --module 'Papers.arxiv_2408_08646'
```

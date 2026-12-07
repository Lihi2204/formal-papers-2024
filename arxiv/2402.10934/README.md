# Projective Hölder–Minkowski Colors (`arXiv:2402.10934`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies between the compiled source preprint `article.tex` (`arXiv:2402.10934`) and standard real/complex analysis using `Real.rpow` and the principal branch `Complex.cpow`, together with the sharp amended theorems and compiling Lean 4 counterexamples in [`Papers/arxiv_2402_10934/Errata.lean`](Papers/arxiv_2402_10934/Errata.lean).

---

### 1. Branch-Cut Restriction for Periodic Factor Separation (`subsec_RPFT`, `article.tex:580-590`)

- **Source statement**: Section 9.1 (`subsec_RPFT`) factors $e^{i\omega t}$ out of $H_p((x_0(\omega) e^{i\omega t}, a_0), (x_1(\omega) e^{i\omega t}, a_1))$ for complex coefficients $x_0(\omega), x_1(\omega)$, arbitrary real $p$, and arbitrary $\omega t \in \mathbb{R}$.
- **Note**: Under principal `Complex.cpow`, $(z e^{i\omega t})^p$ and $w^{1/p}$ jump across the principal branch cut $(-\infty, 0]$ when $\omega t$ or $p \omega t$ crosses $(-\pi, \pi]$.
- **Counterexample**: `erratum_rpft_exp_factor` (`Errata.lean`) proves that at $p = 2$, $x_0 = x_1 = 1$, $\omega = \pi$, $t = 1$ ($e^{i\omega t} = -1$), `hpComplex 2` gives $(\sqrt{2}, \sqrt{2})$ rather than $(-\sqrt{2}, \sqrt{2})$.
- **Amended statements**: `hpComplex_exp_factor_one` / `proj_hpComplex_exp_factor_one` (unconditional on $\mathbb{C}$ for $p = 1$), `hpComplex_exp_factor_of_arg` / `proj_hpComplex_exp_factor_of_arg` (complex amplitudes $x_0, x_1 \in \mathbb{C}$, $p \neq 0$, on the exact branch-safe argument domain), `hpComplex_exp_factor_sector` / `proj_hpComplex_exp_factor_sector` (complex amplitudes in the branch-safe sector $|p \arg x_i| < \pi / 2$ with $|p \arg x_i| + |p \omega t| < \pi$), and `hpComplex_exp_factor_pos` / `proj_hpComplex_exp_factor_pos` ($p \neq 0$, positive real amplitudes $x_0, x_1 > 0$, and $|\omega t| < \min(\pi, \pi / |p|)$) in `HolderMinkowskiOps.lean`.

---

### 2. Unexponentiated `p → 0` Display and Unnormalized Limit (`article.tex:609`, `themMink0` Remark 1, `article.tex:626-668`)

- **Source statements**:
  1. Section 9.3 (`article.tex:609`) displays $\lim_{p \to 0} C(H_p(v_0, v_1)) = \frac{a_0 x_0 a_1 x_1}{a_0 a_1} = x_0 x_1$ (missing the $1/2$ exponents later written in `article.tex:672`).
  2. Theorem 9.1 (`themMink0`) claims $\lim_{p \to 0} (a_0 x_0^p + a_1 x_1^p)^{1/p} = x_0^{a_0 / (a_0 + a_1)} x_1^{a_1 / (a_0 + a_1)}$ for all positive $x_0, x_1, a_0, a_1 > 0$, and **Remark 1** asserts that this holds even when $a_0 + a_1 \neq 1$.
- **Discrepancies**:
  1. For $a_0 = a_1 = 1$ and $x_0 = x_1 = 2$, $\lim_{p \to 0} C(H_p) = \sqrt{x_0 x_1} = 2 \neq 4 = x_0 x_1$.
  2. In `themMink0`'s proof (`article.tex:634-649`), L'Hôpital's rule is applied to $\ln(a_0 x_0^p + a_1 x_1^p) / p$ assuming $\ln(a_0 + a_1) = 0$. When $a_0 + a_1 \neq 1$, $(a_0 x_0^p + a_1 x_1^p)^{1/p}$ has distinct one-sided limits: as $p \to 0^+$, it converges to $0$ if $a_0 + a_1 < 1$ and diverges to $+\infty$ if $a_0 + a_1 > 1$ (and vice versa as $p \to 0^-$).
- **Counterexamples**:
  - `erratum_classical_zero_display` (`Errata.lean`) proves `C(H_p((2, 1), (2, 1)))` does not tend to $2 \cdot 2 = 4$ as $p \to 0$.
  - `erratum_themMink0_unnormalized` (`Errata.lean`) proves that for $a_0 = a_1 = x_0 = x_1 = 1$ ($a_0 + a_1 = 2 \neq 1$), $(1 \cdot 1^p + 1 \cdot 1^p)^{1/p} = 2^{1/p}$ does not converge to $1^{1/2} \cdot 1^{1/2} = 1$ as $p \to 0$.
- **Amended statements**: `tendsto_rpow_weighted_sum_zero` (`HolderMinkowskiOps.lean`) assumes the normalization $a_0 + a_1 = 1$, and `tendsto_proj_hpReal_zero` recovers the projective limit $\lim_{p \to 0} C(H_p((a_0 x_0, a_0), (a_1 x_1, a_1))) = \sqrt{x_0 x_1}$ without normalizing $a_0 + a_1$ because the projective numerator and denominator weights each receive equal $1/2$ exponents.

---

### 3. Sign Restriction on Power Qualitative Similarity (`lemma1`, `article.tex:796-805`)

- **Source statement**: Section 9.7, Lemma 9.5 (`lemma1`) states that $F_y(z) = z^\gamma$ is qualitatively proportional to $F_x(z) = z$ (`F_y ∝_+ F_x`) for all nonzero real exponents $\gamma \neq 0$ (written $a$ in the proof).
- **Note**: On $(0, \infty)$, $z \mapsto z^\gamma$ is strictly decreasing when $\gamma < 0$, so there is no monotone increasing function $f$ with $z^\gamma = f(z)$.
- **Counterexample**: `erratum_lemma1_neg_gamma` (`Errata.lean`) proves that $z \mapsto z^{-1}$ fails `QualitativelyProportionalOn (Set.Ioi 0)` relative to $z \mapsto z$ (at $z_0 = 1 < z_1 = 2$, $1^{-1} = 1 > 1/2 = 2^{-1}$).
- **Formalized statement**: `rpow_qualitativelyProportionalOn_id` (`QualitativeAndInverse.lean`) assumes $0 < \gamma$ on $[0, \infty)$. Theorem 9.6 (`them4`, `hpProjFun_qualitativelyProportionalOn_arith`) nevertheless holds for every $p \neq 0$, because when $p < 0$ both $z \mapsto z^p$ and the outer power $(\cdot)^{1/p}$ reverse monotonicity, so their composition $F_p(z)$ remains strictly increasing in $z$.

---

### 4. Domain, Branch-Cut, and Scale-Sign Restrictions (`them1`, `them2`, `them3`, `article.tex:592-783`)

- **Source statements**: Theorems 9.2 (`them1`), 9.3 (`them2`), and 9.4 (`them3`) (Sections 9.4–9.6) are stated using the multivalued convention $(z^p)^{1/p} = z$ from `subsec_remark` (`article.tex:596-597`) across real and complex operands and real exponents $p \in \mathbb{R}$.
- **Discrepancies under standard single-valued powers (`Real.rpow` and principal `Complex.cpow`)**:
  1. **Weak averaging (`them1`)**: Stated over complex numbers $S$ with $x_1 / x_0 > 0$, $a_1 / a_0 > 0$ and all $p \in \mathbb{R}$ (`article.tex:702` omits $p \neq 0$, where $(\cdot)^{1/p}$ is undefined, though the $p \to 0$ geometric-mean limit $\sqrt{x_0 x_1}$ satisfies $x_0 \le \sqrt{x_0 x_1} \le x_1$ by `proj_hpReal_geom_between`). Under principal `Complex.cpow`, for $p = 2$ on negative same-ray numbers ($x_0 = -1, x_1 = -2, a_0 = a_1 = 1$), $x_1 / x_0 = 2 > 0$ and $a_1 / a_0 = 1 > 0$, yet `C(H₂)` evaluates to $+\sqrt{5/2}$, giving ratio $-\sqrt{5/2} < 1$.
  2. **Associativity (`them2`) on `HMColor ℂ` for $0 < |p| < 1$**: For $1 \le |p|$ ($1 \le p$ or $p \le -1$), $\arg(w^{1/p}) = \arg(w)/p \in (-\pi/|p|, \pi/|p|] \subseteq (-\pi, \pi]$, so $(w^{1/p})^p = w$ holds unconditionally on $\mathbb{C}$ (`hpComplex_assoc_of_one_le_abs`). For $0 < |p| < 1$, multiplying the argument by $1/p$ can wrap across the principal branch cut $(-\infty, 0]$, breaking associativity.
  3. **Scale invariance (`them3`) for negative scalars / nonpositive entries**: For $p = 2$, $a = -1$, and $x_0 = x_1 = 1$, `Real.rpow` gives $C(H_2(((-1) \cdot 1, 1), ((-1) \cdot 1, 1))) = 1 \neq -1 = (-1) \cdot C(H_2((1, 1), (1, 1)))$, and likewise under principal `Complex.cpow`.
- **Counterexamples**:
  - `erratum_them1_complex_neg_ray` (`Errata.lean`) proves failure of `them1` on same-ray negative complex inputs at $p = 2$.
  - `erratum_them2_complex_assoc_lt_one` (`Errata.lean`) proves that at $p = 2/3$, `hpComplex (2/3)` fails associativity on the points $v_0 = (-1, 1)$, $v_1 = (e^{-3\pi i / 4}, 1)$, $v_2 = (1, 1)$.
  - `erratum_them3_neg_scale` (`Errata.lean`) proves failure of `them3` at $p = 2$, $a = -1$.
- **Amended statements**:
  - `proj_hpReal_one_isStrongAveraging`, `proj_hpComplex_one_strongAveraging`, `proj_hpReal_isWeakAveraging` ($p \neq 0$, positive real weights and colors), `proj_hpReal_geom_between` ($p \to 0$ limit), `proj_hpComplex_one_weakAveraging` ($p = 1$ on same-ray complex weights/colors), and `proj_hpComplex_weakAveraging_of_arg` ($p \neq 0$ on the branch-safe complex sector $-\pi < p \cdot \arg \le \pi$).
  - `hpReal_assoc_pos` ($p \neq 0$, positive entries), `hpReal_assoc_nonneg` ($p > 0$, nonnegative entries), and `hpComplex_assoc_of_one_le_abs` ($1 \le |p|$, all of `HMColor ℂ`).
  - `proj_hpReal_scale_invariant` ($p \neq 0$, $0 < a$ and positive weights/colors), `hpComplex_posReal_smul`, and `proj_hpComplex_posReal_scale_invariant` ($p \neq 0$, $0 < a$ on all of `HMColor ℂ`).

---

### 5. Branch-Cut and Integrality Conditions for Identity and Inverses (`them5`, `them6`, `article.tex:853-887`)

- **Source statements**: In Section 10 (`sec_minkinverse`):
  - Theorem 10.1 (`them5`) states that $(0, 0)$ is an identity element for `H_p` on all elements $(x, a)$.
  - Theorem 10.2 (`them6`) states that $(x e^{i(2n+1)\pi/p}, a e^{i(2n+1)\pi/p})$ is an inverse of $(x, a)$ under `H_p` for any $n \in \mathbb{N}$ without restricting $p$ to integers.
- **Discrepancies under principal `Complex.cpow` and non-singular evaluation**:
  1. When combining $(x, a)$ with $(0, 0)$ for $p \neq 1$, $(x^p + 0^p)^{1/p} = (x^p)^{1/p}$ returns the principal $p$-th root of $x^p$, which differs from $x$ whenever $p \cdot \arg(x) \notin (-\pi, \pi]$, and for $p < 0$, $0^p$ is singular ($1/0$).
  2. In Theorem 10.2 (`them6`), $v^p + (v^{-1_p})^p = 0$ identically; hence when $p < 0$, the outer exponent $1/p < 0$ evaluates $0^{1/p}$ at a division-by-zero singularity (so $(0, 0)$ is not a continuous limit near `hmInv` for $p < 0$), and when $p \notin \mathbb{Z}$, $(e^{i(2n+1)\pi/p} \cdot x)^p$ need not equal $-x^p$ because the principal power $(u v)^p$ can jump by $e^{2\pi i k p} \neq 1$. Under standard non-singular evaluation, both Theorem 10.1 (`them5`) and Theorem 10.2 (`them6`) require $p > 0$ (with integer $p \in \mathbb{N}$ for Theorem 10.2 (`them6`)).
- **Counterexamples**:
  - `erratum_them5_complex_id` (`Errata.lean`) proves `hpComplex 2 (-1, 1) (0, 0) = (1, 1) ≠ (-1, 1)`.
  - `erratum_them6_non_int_inv` (`Errata.lean`) proves that for $p = 1/2$, $n = 0$, $v = (1, 1)$, `hmInv (1/2) 0 (1, 1) = (1, 1)` and `hpComplex (1/2) (1, 1) (hmInv (1/2) 0 (1, 1)) = (4, 4) ≠ (0, 0)`.
  - `erratum_them6_neg_int_singularity` (`Errata.lean`) proves that at $p = -1$, $n = 0$, $v = (1, 1)$, the inner sum vanishes at outer exponent $-1 < 0$ and `‖(hpComplex (-1) v ⟨-(1 + ε), -1⟩).x‖ → +∞` as $\varepsilon \to 0^+$.
- **Amended statements**: `hpReal_zero_right` / `hpReal_zero_left` (nonnegative real pairs, $0 < p$), `hpComplex_one_zero_right` / `hpComplex_one_zero_left` (all of `HMColor ℂ` at $p = 1$), `hpComplex_zero_right_of_arg` / `hpComplex_zero_left_of_arg` ($0 < p$, sector $-\pi < p \cdot \arg \le \pi$), `hpComplex_hmInv_eq_zero_of_nat` ($p \in \mathbb{N}$, $0 < p$ on all of `HMColor ℂ`), `hmInv_injOn_range` ($p$ distinct inverses for $n < p$), and `hpReal_odd_inv` / `hpReal_even_no_inv` (real odd vs even integer inverse classification).

---

### 6. Morphological Limit Normalization Typo in Section 12.1 (`article.tex:1144-1147`)

- **Source display**: Section 12.1 states the $p \to -\infty$ filter formula with denominator $\max(w_{(i,j)})$, matching equal weights $w_{(i,j)} = w_0$ when $\min(w) = \max(w)$, whereas the $n$-ary limit $\lim_{p \to -\infty} (\sum w_i^p c_i^p / \sum w_i^p)^{1/p}$ for general positive weights equals $\min_i (w_i c_i) / \min_i w_i$.
- **Counterexample**: `erratum_filter_atBot_den` (`Errata.lean`) proves that for positive weights `w = ![1, 2]` and colors `c = ![1, 1]`, the $p \to -\infty$ filter limit equals $1$, whereas $\min_i (w_i c_i) / \max_i w_i = 1 / 2 \neq 1$.
- **Formalized statement**: `tendsto_proj_hpRealFinset_atBot` (`AlgebrasApplications.lean`).

---

### 7. Excluded Endpoint in Two-Point Affine Line Parametrization (`them01`, `article.tex:1369-1392`)

- **Source statement**: Appendix A, Theorem A.2 (`them01`) states that for two points $(a_0 x_0, a_0)$ and $(a_1 x_1, a_1)$ with $s_1 = a_1 / a_0 \in \mathbb{R}$ (and the following remark for $s_1 \in \mathbb{C}$), the projection $C((a_0 x_0, a_0) + (a_1 x_1, a_1))$ can attain any point on the affine line through $(x_0, 1)$ and $(x_1, 1)$ (resp. any point in $\mathbb{C}$).
- **Discrepancies**:
  1. When $a_0 \neq 0$ and $x_0 \neq x_1$, the second endpoint $x_1$ (corresponding to $t = 1$, i.e. the limit $|s_1| \to \infty$ or $a_0 = 0$) is unattainable by any finite $a_1$ with $a_0 + a_1 \neq 0$ (and $s_1 = -1$, i.e. $a_0 + a_1 = 0$, yields a vector $(a_0(x_0 - x_1), 0)$ at infinity).
  2. On $\mathbb{C}$, spanning all of $\mathbb{C} \setminus \{x_1\}$ also requires $x_0 \neq x_1$ (if $x_0 = x_1$, every sum with $a_0 + a_1 \neq 0$ projects to $x_0$).
- **Counterexamples**:
  - `erratum_them01_endpoint_unattainable` and `erratum_them01_endpoint_real_complex` (`Errata.lean`) prove over any field (and concretely at $a_0 = 1, x_0 = 0, x_1 = 1$ over $\mathbb{R}$ and $\mathbb{C}$) that no $a_1$ with $a_0 + a_1 \neq 0$ gives projection $x_1$, and `erratum_them01_base_forces_zero` shows recovering $x_0$ forces $a_1 = 0$.
- **Amended statements**: `proj_add_two_points_eq_line`, `exists_ratio_proj_add_eq`, `exists_ratio_proj_add_eq_of_ne_zero` ($t \neq 1$), and `exists_complex_ratio_proj_add_eq` ($x_0 \neq x_1, y \neq x_1$) in `ProjectiveSpace.lean`.

## Source & Attribution

- **Title**: *Projective Holder-Minkowski Colors: A Generalized Set of Commutative & Associative Operations with Inverse Elements for Representing and Manipulating Colors*
- **Author(s)**: Ergun Akleman, Somyung (David) Oh, Youyou Wang, Bekir Tevfik Akgun, Jianer Chen
- **Copyright**: Copyright © 2024 Ergun Akleman, Somyung (David) Oh, Youyou Wang, Bekir Tevfik Akgun, Jianer Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10934 (`arXiv:2402.10934v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, theorems, lemmas, and algebraic models in `article.tex` (`arXiv:2402.10934`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Formalized Scope and Clarifications

- **Real and complex power conventions**: The real operators `hpReal` use `Real.rpow`, while the complex operators `hpComplex` use the standard principal branch `Complex.cpow`. Several statements in the source preprint assume a multivalued algebraic identity $(z^p)^{1/p} = z$ or omit domain/normalization hypotheses; these are formalized with the sharp validity hypotheses in Lean, and concrete counterexamples under principal branches and `Real.rpow` are formalized in `Papers/arxiv_2402_10934/Errata.lean` and documented in `## Formalization Notes`.
- **Empirical figures and shader renders**: Empirical 3D rendering images, photographs, and GLSL fragment shader timing remarks (`fig_teaser`, `fig_filterscircle`, `fig_photos/00a`, etc.) are visual/experimental examples rather than formal mathematical propositions and are omitted; the mathematical models behind them (Gooch shading formulas, $n$-ary low-pass filter limits, and barycentric/polynomial conversions) are formalized.

## Section-to-Module Mapping

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 6.1 (`subsec_Lp`) | `ProjectiveSpace.lean` | `IsDistanceFunction`, `IsDistanceFunction.toAddGroupNorm`, `addGroupNorm_isDistanceFunction`, `piLp_isDistanceFunction`, `piLp_norm_eq_rpow_sum`, `rpow_sum_isDistanceFunction` |
| Section 7 (`sec_AoCPS`) | `ProjectiveSpace.lean` | `HMColor`, `HMColor.proj`, `HMColor.projPair`, `HMColor.proj_smul`, `HMColor.smul_unit_ne_self` |
| Appendix A (`section_APAPS`) | `ProjectiveSpace.lean` | `hmColor_add_assoc`, `proj_sum_eq_weighted_avg`, `projPair_sum_eq_weighted_avg`, `proj_sum_partitionOfUnity_iff_nonneg`, `proj_sum_strict_partitionOfUnity_iff_pos`, `proj_add_two_points_eq_line`, `proj_add_two_points_mem_segment_iff`, `exists_ratio_proj_add_eq`, `exists_complex_ratio_proj_add_eq`, `linear_barycentric_eq_poly`, `bilinear_barycentric_eq_poly` |
| Sections 8–9.1 (`subsec_RPFT`) | `HolderMinkowskiOps.lean` | `hpReal`, `hpComplex`, `ColorWaveSignal`, `hpComplex_exp_factor_one`, `proj_hpComplex_exp_factor_one`, `hpComplex_exp_factor_of_arg`, `proj_hpComplex_exp_factor_of_arg`, `hpComplex_exp_factor_sector`, `proj_hpComplex_exp_factor_sector`, `hpComplex_exp_factor_pos`, `proj_hpComplex_exp_factor_pos` |
| Section 9.3 (Theorem 9.1 `themMink0` & classical means) | `HolderMinkowskiOps.lean` | `proj_hpReal_one`, `proj_hpReal_neg_one`, `tendsto_rpow_weighted_sum_zero`, `tendsto_proj_hpReal_zero`, `tendsto_proj_hpReal_atTop`, `tendsto_proj_hpReal_atBot` |
| Sections 9.4–9.6 | `HolderMinkowskiOps.lean` | `IsStrongAveraging`, `IsWeakAveraging`, `proj_hpReal_one_isStrongAveraging`, `proj_hpComplex_one_strongAveraging`, `proj_hpReal_isWeakAveraging`, `proj_hpReal_geom_between`, `proj_hpComplex_one_weakAveraging`, `proj_hpComplex_weakAveraging_of_arg`, `hpReal_comm`, `hpComplex_comm`, `hpReal_assoc_pos`, `hpReal_assoc_nonneg`, `hpComplex_assoc_of_one_le_abs`, `proj_hpReal_scale_invariant`, `hpComplex_posReal_smul`, `proj_hpComplex_posReal_scale_invariant` |
| Section 9.7 | `QualitativeAndInverse.lean` | `QualitativelyProportionalOn`, `qualitativelyProportionalOn_iff_mono`, `qualitativelyProportionalOn_iff_ratio_nonneg`, `rpow_qualitativelyProportionalOn_id`, `hpProjFun_qualitativelyProportionalOn_arith` |
| Section 10 (`sec_minkinverse`) | `QualitativeAndInverse.lean` | `hpReal_zero_right`, `hpComplex_one_zero_right`, `hpComplex_zero_right_of_arg`, `hpComplex_zero_left_of_arg`, `hmInv`, `hpComplex_hmInv_eq_zero_of_nat`, `hmInv_injOn_range`, `hpReal_odd_inv`, `hpReal_even_no_inv` |
| Section 11 (`sec_Algebras`, `subsec_matrices`) | `AlgebrasApplications.lean` | `vectorSubmodule`, `barycentricCurve`, `barycentricCurve_proj_mem_convexHull`, `matrix_mulVec_minkowski`, `IsProjAlphaMatrix`, `projAlphaSubalgebra`, `exists_noncomm_material_matrices`, `exists_noncomm_projAlpha_matrices` |
| Section 12 (`sec_Applications`) | `AlgebrasApplications.lean` | `hpRealFinset`, `proj_hpRealFinset_between`, `proj_hpRealFinset_one`, `tendsto_proj_hpRealFinset_atTop`, `tendsto_proj_hpRealFinset_atBot`, `overOp`, `overOp_assoc`, `overOp_mem_unitInterval` |
| Section 13 (Discussion / Gooch formula) | `AlgebrasApplications.lean` | `proj_hpReal_gooch`, `hpComplex_gooch_inv_cancel`, `tendsto_gooch_max_cos_zero`, `tendsto_gooch_h1_hp_max_cos_zero` |
| Compiled formalization notes counterexamples | `Errata.lean` | `erratum_rpft_exp_factor`, `erratum_classical_zero_display`, `erratum_themMink0_unnormalized`, `erratum_them1_complex_neg_ray`, `erratum_lemma1_neg_gamma`, `erratum_them3_neg_scale`, `erratum_them5_complex_id`, `erratum_them6_non_int_inv`, `erratum_them6_neg_int_singularity`, `erratum_them2_complex_assoc_lt_one`, `erratum_filter_atBot_den`, `erratum_them01_endpoint_unattainable`, `erratum_them01_endpoint_real_complex`, `erratum_them01_base_forces_zero` |

## Dependencies

- **Upstream**: Mathlib (`AddGroupNorm`, `PiLp`, `Real.rpow`, `Complex.cpow`, `ConvexHull`, `Matrix`, `Subalgebra`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Modules**: [`Papers/arxiv_2402_10934/`](Papers/arxiv_2402_10934/) (`ProjectiveSpace.lean`, `HolderMinkowskiOps.lean`, `QualitativeAndInverse.lean`, `AlgebrasApplications.lean`, `Errata.lean`)

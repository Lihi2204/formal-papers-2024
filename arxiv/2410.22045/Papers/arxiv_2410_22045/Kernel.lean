module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana and Hunduma Legesse
Geleta, "Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc", arXiv:2410.22045
(v1), https://arxiv.org/abs/2410.22045v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2410_22045/README.md.
-/

public import Papers.arxiv_2410_22045.HilbertSpace

/-!
# Growth Estimates and Reproducing Kernel on $H_h^2(\mathbb{D})$

This module formalizes Section 4 of Tseganesh Getachew Gebrehana and Hunduma Legesse Geleta,
*"Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc"* (`arXiv:2410.22045v1`),
establishing pointwise growth estimates on the open unit disc `Metric.ball (0 : ℂ) 1`, constructing
the canonical reproducing kernel $K_\alpha \in H_h^2(\mathbb{D})$, proving its reproducing
property, uniqueness, and exact Hilbert-space norm, bridging it to Mathlib's `RKHS.kerFun`,
and supplying counterexamples to the unadjusted kernel formula together with a non-polynomial
infinite-series witness.

## Main declarations

* `Papers.arxiv_2410_22045.HarmonicHardySpace.one_sub_norm_sq_pos`,
  `HarmonicHardySpace.sqrt_one_sub_norm_sq_pos`,
  `HarmonicHardySpace.norm_apply_le_add_norm_components_div_sqrt`,
  `HarmonicHardySpace.norm_apply_le_two_mul_norm_div_sqrt`,
  `HarmonicHardySpace.norm_diskFunction_le_two_mul_norm_div_sqrt`: pointwise growth bounds
  $|f(z)| \le (\|h\|_{H_h^2} + \|g\|_{H_h^2}) / \sqrt{1 - |z|^2}$ and
  $|f(z)| \le 2 \|f\|_{H_h^2} / \sqrt{1 - |z|^2}$ on `Metric.ball (0 : ℂ) 1`.
* `HarmonicHardySpace.one_sub_conj_mul_ne_zero_of_norm_lt_one`,
  `HarmonicHardySpace.one_sub_mul_conj_ne_zero_of_norm_lt_one`,
  `HarmonicHardySpace.norm_conj_mul_lt_one_of_mem_ball`,
  `HarmonicHardySpace.reproducingKernel`, `HarmonicHardySpace.diskFunction_reproducingKernel_eq`,
  `HarmonicHardySpace.reproducingKernel_apply`,
  `HarmonicHardySpace.reproducingKernel_apply_eq_poisson`: denominator nonvanishing guards and
  the canonical reproducing kernel
  $K_\alpha(z) = (1 - \overline{\alpha} z)^{-1} + (1 - \alpha \overline{z})^{-1} - 1$.
* `HarmonicHardySpace.inner_reproducingKernel`, `HarmonicHardySpace.eq_reproducingKernel_iff`,
  `HarmonicHardySpace.reproducingKernel_eq_rkhs_kerFun`: reproducing identity
  $\langle K_\alpha, f \rangle = f(\alpha)$ (conjugate-linear in the first slot), uniqueness, and
  identification with `RKHS.kerFun HarmonicHardySpace α 1`.
* `HarmonicHardySpace.norm_reproducingKernel_sq`, `HarmonicHardySpace.norm_reproducingKernel`,
  `HarmonicHardySpace.ofReal_norm_reproducingKernel_sq_eq_apply_self`,
  `HarmonicHardySpace.norm_apply_le_sharp`,
  `HarmonicHardySpace.norm_apply_le_sqrt_two_mul_norm_div_sqrt`,
  `HarmonicHardySpace.norm_reproducingKernel_apply_self`: exact kernel norm
  $\|K_\alpha\|_{H_h^2}^2 = (1 + |\alpha|^2)/(1 - |\alpha|^2)$ and the sharp Cauchy–Schwarz
  growth estimate with equality at $f = K_z$.
* `HarmonicHardySpace.unadjustedKernel`, `HarmonicHardySpace.inner_unadjustedKernel_const_one`,
  `HarmonicHardySpace.inner_unadjustedKernel_const_one_ne_eval`,
  `HarmonicHardySpace.norm_unadjustedKernel_zero_sq_ne`: counterexamples for the unadjusted
  formula without the $-1$ constant correction.
* `HarmonicHardySpace.geometricHarmonicWitness`,
  `HarmonicHardySpace.geometricHarmonicWitness_apply`,
  `HarmonicHardySpace.not_differentiableOn_geometricHarmonicWitness_diskFunction`,
  `HarmonicHardySpace.norm_geometricHarmonicWitness_sq`: explicit non-holomorphic, non-polynomial
  infinite-series element $f(z) = (1 - z/2)^{-1} + (\overline{z}/3)/(1 - \overline{z}/3) \in
  H_h^2(\mathbb{D})$ with $\|f\|^2 = 35/24$.

## Source correspondence

Corresponds to `arXiv:2410.22045v1`, Section 4 (`main.tex`, lines 252–315):

* Section 4, growth estimate (`main.tex`, lines 256–273):
  `HarmonicHardySpace.one_sub_norm_sq_pos`, `HarmonicHardySpace.sqrt_one_sub_norm_sq_pos`,
  `HarmonicHardySpace.norm_apply_le_add_norm_components_div_sqrt`,
  `HarmonicHardySpace.norm_apply_le_two_mul_norm_div_sqrt`,
  `HarmonicHardySpace.norm_diskFunction_le_two_mul_norm_div_sqrt`,
  `HarmonicHardySpace.norm_apply_le_sharp`,
  `HarmonicHardySpace.norm_apply_le_sqrt_two_mul_norm_div_sqrt`.
* Section 4, reproducing kernel (`main.tex`, lines 275–309):
  `HarmonicHardySpace.reproducingKernel`, `HarmonicHardySpace.diskFunction_reproducingKernel_eq`,
  `HarmonicHardySpace.reproducingKernel_apply`,
  `HarmonicHardySpace.reproducingKernel_apply_eq_poisson`,
  `HarmonicHardySpace.inner_reproducingKernel`, `HarmonicHardySpace.eq_reproducingKernel_iff`,
  `HarmonicHardySpace.reproducingKernel_eq_rkhs_kerFun`.
* Section 4, kernel norm (`main.tex`, lines 311–314):
  `HarmonicHardySpace.norm_reproducingKernel_sq`, `HarmonicHardySpace.norm_reproducingKernel`,
  `HarmonicHardySpace.ofReal_norm_reproducingKernel_sq_eq_apply_self`,
  `HarmonicHardySpace.norm_reproducingKernel_apply_self`.

## Formalization Notes

* **Missing $-1$ constant correction in the reproducing kernel and its norm (`main.tex`,
  lines 278, 306, and 313)**:
  In `arXiv:2410.22045v1`, the reproducing kernel is written as
  $K_\alpha^{\mathrm{raw}}(z) = (1 - \overline{\alpha} z)^{-1} + (1 - \alpha \overline{z})^{-1}$
  and its squared norm as $2 / (1 - |\alpha|^2)$. Because the anti-analytic constant term $b_0$ is
  normalized to $0$ ($b_0 = 0$), the anti-analytic series starts at $n = 1$ rather than $n = 0$:
  $\sum_{n=1}^\infty (\alpha \overline{z})^n = (1 - \alpha \overline{z})^{-1} - 1$. Thus the
  genuine reproducing kernel satisfying $\langle K_\alpha, f \rangle = f(\alpha)$ for all
  $f \in H_h^2(\mathbb{D})$ is
  $K_\alpha(z) = (1 - \overline{\alpha} z)^{-1} + (1 - \alpha \overline{z})^{-1} - 1$
  (`HarmonicHardySpace.reproducingKernel_apply`), with squared norm
  $\|K_\alpha\|_{H_h^2}^2 = (1 + |\alpha|^2) / (1 - |\alpha|^2)$
  (`HarmonicHardySpace.norm_reproducingKernel_sq`). The unadjusted kernel
  $K_\alpha^{\mathrm{raw}} = K_\alpha + 1$ fails the reproducing property on the constant
  function $1 \in H_h^2(\mathbb{D})$ for every $\alpha \in \mathbb{D}$
  (`HarmonicHardySpace.inner_unadjustedKernel_const_one_ne_eval`), and at $\alpha = 0$
  satisfies $\|K_0^{\mathrm{raw}}\|_{H_h^2}^2 = 4 \neq 2$
  (`HarmonicHardySpace.norm_unadjustedKernel_zero_sq_ne`).
-/

public section

namespace Papers.arxiv_2410_22045

namespace HarmonicHardySpace

open Complex (conj_conj norm_conj ofReal_inj ofReal_mul ofReal_one ofReal_pow ofReal_sub
  planarWirtingerDerivBar planarWirtingerDerivBar_of_differentiableAt)
open Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Growth estimate on the open unit disc -/

/-- For `z` in the open unit disc `Metric.ball (0 : ℂ) 1`, `1 - ‖(z : ℂ)‖^2 > 0`. -/
theorem one_sub_norm_sq_pos (z : ball (0 : ℂ) 1) : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := by
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  nlinarith [norm_nonneg (z : ℂ)]

/-- For `z` in the open unit disc `Metric.ball (0 : ℂ) 1`, `√(1 - ‖(z : ℂ)‖^2) > 0`. -/
theorem sqrt_one_sub_norm_sq_pos (z : ball (0 : ℂ) 1) :
    0 < Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) :=
  Real.sqrt_pos.mpr (one_sub_norm_sq_pos z)

/-- Component-norm pointwise growth estimate on `Metric.ball (0 : ℂ) 1`:
`‖f z‖ ≤ (‖f.analyticComponent‖ + ‖f.antiAnalyticComponent‖) / √(1 - ‖(z : ℂ)‖^2)`. -/
theorem norm_apply_le_add_norm_components_div_sqrt (f : HarmonicHardySpace)
    (z : ball (0 : ℂ) 1) :
    ‖f z‖ ≤
      (‖f.analyticComponent‖ + ‖f.antiAnalyticComponent‖) / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  have ha_le : ‖f.analyticPart z‖ ≤ ‖f.analyticComponent‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
    rw [f.analyticPart_eq_tsum]
    exact (norm_tsum_le_tsum_norm (f.summable_norm_analyticCoeff_mul_pow hz)).trans
      (f.tsum_norm_analyticCoeff_mul_pow_le hz)
  have hb_le :
      ‖conj (f.antiAnalyticPart z)‖ ≤
        ‖f.antiAnalyticComponent‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
    rw [norm_conj, f.antiAnalyticPart_eq_tsum]
    exact (norm_tsum_le_tsum_norm (f.summable_norm_antiAnalyticCoeff_mul_pow hz)).trans
      (f.tsum_norm_antiAnalyticCoeff_mul_pow_le hz)
  rw [f.apply_eq_add_conj z, add_div]
  exact (norm_add_le _ _).trans (add_le_add ha_le hb_le)

/-- Pointwise growth estimate on `Metric.ball (0 : ℂ) 1`:
`‖f z‖ ≤ 2 * ‖f‖ / √(1 - ‖(z : ℂ)‖^2)`. -/
theorem norm_apply_le_two_mul_norm_div_sqrt (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    ‖f z‖ ≤ 2 * ‖f‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
  have hsum : ‖f.analyticComponent‖ + ‖f.antiAnalyticComponent‖ ≤ 2 * ‖f‖ := by
    linarith [f.norm_analyticComponent_le, f.norm_antiAnalyticComponent_le]
  exact (norm_apply_le_add_norm_components_div_sqrt f z).trans
    (div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg _))

/-- Pointwise growth estimate for `f.diskFunction` on `Metric.ball (0 : ℂ) 1`:
`‖f.diskFunction z‖ ≤ 2 * ‖f‖ / √(1 - ‖z‖^2)`. -/
theorem norm_diskFunction_le_two_mul_norm_div_sqrt (f : HarmonicHardySpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f.diskFunction z‖ ≤ 2 * ‖f‖ / Real.sqrt (1 - ‖z‖ ^ 2) := by
  let w : ball (0 : ℂ) 1 := ⟨z, hz⟩
  change ‖f.diskFunction w‖ ≤ 2 * ‖f‖ / Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2)
  rw [f.diskFunction_coe w]
  exact norm_apply_le_two_mul_norm_div_sqrt f w

/-! ### Denominator guards and the reproducing kernel -/

/-- If `‖conj α * z‖ < 1`, then `1 - conj α * z ≠ 0`. -/
theorem one_sub_conj_mul_ne_zero_of_norm_lt_one {α z : ℂ} (h : ‖conj α * z‖ < 1) :
    1 - conj α * z ≠ 0 := by
  intro h0
  have h1 : conj α * z = 1 := (sub_eq_zero.mp h0).symm
  rw [h1, norm_one] at h
  exact lt_irrefl 1 h

/-- If `‖conj α * z‖ < 1`, then `1 - α * conj z ≠ 0`. -/
theorem one_sub_mul_conj_ne_zero_of_norm_lt_one {α z : ℂ} (h : ‖conj α * z‖ < 1) :
    1 - α * conj z ≠ 0 := by
  have h' : ‖α * conj z‖ < 1 := by
    simpa only [map_mul, conj_conj, norm_conj] using
      (by simpa only [norm_conj] using h : ‖conj (conj α * z)‖ < 1)
  intro h0
  have h1 : α * conj z = 1 := (sub_eq_zero.mp h0).symm
  rw [h1, norm_one] at h'
  exact lt_irrefl 1 h'

/-- For `α, z ∈ Metric.ball (0 : ℂ) 1`, `‖conj α * z‖ < 1`. -/
theorem norm_conj_mul_lt_one_of_mem_ball (α z : ball (0 : ℂ) 1) :
    ‖conj (α : ℂ) * (z : ℂ)‖ < 1 := by
  have hα : ‖(α : ℂ)‖ < 1 := mem_ball_zero_iff.mp α.2
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  rw [norm_mul, norm_conj]
  nlinarith [norm_nonneg (α : ℂ), norm_nonneg (z : ℂ)]

private lemma summable_reproducingKernel_coeffs (α : ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦
      ‖(conj (α : ℂ)) ^ n‖ ^ 2 + ‖if n = 0 then (0 : ℂ) else (conj (α : ℂ)) ^ n‖ ^ 2) := by
  have hα2 : ‖(α : ℂ)‖ ^ 2 < 1 := by
    have hα : ‖(α : ℂ)‖ < 1 := mem_ball_zero_iff.mp α.2
    nlinarith [norm_nonneg (α : ℂ)]
  have hgeom : Summable (fun n : ℕ ↦ (‖(α : ℂ)‖ ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg _) hα2
  have ha : Summable (fun n : ℕ ↦ ‖(conj (α : ℂ)) ^ n‖ ^ 2) :=
    hgeom.congr fun n ↦ by rw [norm_pow, norm_conj, ← pow_mul, mul_comm, pow_mul]
  have hb : Summable (fun n : ℕ ↦ ‖if n = 0 then (0 : ℂ) else (conj (α : ℂ)) ^ n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]) ha
  exact ha.add hb

/-- The canonical reproducing kernel $K_\alpha \in H_h^2(\mathbb{D})$ at
`α : Metric.ball (0 : ℂ) 1`, with analytic coefficients `(conj α)^n` (`n ≥ 0`) and
anti-analytic coefficients `0` (`n = 0`) and `(conj α)^n` (`n ≥ 1`). -/
noncomputable def reproducingKernel (α : ball (0 : ℂ) 1) : HarmonicHardySpace :=
  ofCoeffs (fun n : ℕ ↦ (conj (α : ℂ)) ^ n)
    (fun n : ℕ ↦ if n = 0 then 0 else (conj (α : ℂ)) ^ n) rfl
    (summable_reproducingKernel_coeffs α)

/-- Analytic coefficients of `reproducingKernel α`. -/
@[simp, grind =]
theorem analyticCoeff_reproducingKernel (α : ball (0 : ℂ) 1) (n : ℕ) :
    (reproducingKernel α).analyticCoeff n = (conj (α : ℂ)) ^ n := by
  simp [reproducingKernel]

/-- Anti-analytic coefficients of `reproducingKernel α`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_reproducingKernel (α : ball (0 : ℂ) 1) (n : ℕ) :
    (reproducingKernel α).antiAnalyticCoeff n = if n = 0 then 0 else (conj (α : ℂ)) ^ n := by
  simp [reproducingKernel]

/-- Positive-index anti-analytic coefficients of `reproducingKernel α`. -/
theorem antiAnalyticCoeff_reproducingKernel_succ (α : ball (0 : ℂ) 1) (n : ℕ) :
    (reproducingKernel α).antiAnalyticCoeff (n + 1) = (conj (α : ℂ)) ^ (n + 1) := by
  simp

private lemma tsum_antiAnalytic_geometric (w : ℂ) (hw : ‖w‖ < 1) :
    (∑' n : ℕ, (if n = 0 then (0 : ℂ) else w ^ n)) = 1 / (1 - w) - 1 := by
  have hsum : Summable (fun n : ℕ ↦ w ^ n) := (hasSum_geometric_of_norm_lt_one hw).summable
  have htsum : (∑' n : ℕ, w ^ n) = 1 / (1 - w) := by
    rw [tsum_geometric_of_norm_lt_one hw, one_div]
  have hsplit := hsum.tsum_eq_zero_add
  rw [pow_zero, htsum] at hsplit
  have htail : (∑' n : ℕ, (if n = 0 then (0 : ℂ) else w ^ n)) = ∑' n : ℕ, w ^ (n + 1) := by
    have hsum_ite : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else w ^ n) := by
      rw [← summable_nat_add_iff 1]
      exact ((summable_nat_add_iff 1).mpr hsum).congr fun n ↦ by simp
    rw [hsum_ite.tsum_eq_zero_add]
    have h0 : (if (0 : ℕ) = 0 then (0 : ℂ) else w ^ 0) = 0 := rfl
    rw [h0, zero_add]
    refine tsum_congr fun n ↦ ?_
    simp
  rw [htail]
  linear_combination -hsplit

/-- Closed-form kernel formula on the domain `‖conj (α : ℂ) * z‖ < 1`:
`(reproducingKernel α).diskFunction z = 1 / (1 - conj α * z) + 1 / (1 - α * conj z) - 1`. -/
theorem diskFunction_reproducingKernel_eq (α : ball (0 : ℂ) 1) {z : ℂ}
    (hz : ‖conj (α : ℂ) * z‖ < 1) :
    (reproducingKernel α).diskFunction z =
      1 / (1 - conj (α : ℂ) * z) + 1 / (1 - (α : ℂ) * conj z) - 1 := by
  have han : (reproducingKernel α).analyticPart z = 1 / (1 - conj (α : ℂ) * z) := by
    rw [analyticPart_eq_tsum]
    have hfun : (fun n : ℕ ↦ (reproducingKernel α).analyticCoeff n * z ^ n) =
        fun n : ℕ ↦ (conj (α : ℂ) * z) ^ n := by
      ext n
      rw [analyticCoeff_reproducingKernel, mul_pow]
    rw [hfun, tsum_geometric_of_norm_lt_one hz, one_div]
  have hanti : (reproducingKernel α).antiAnalyticPart z = 1 / (1 - conj (α : ℂ) * z) - 1 := by
    rw [antiAnalyticPart_eq_tsum]
    have hfun : (fun n : ℕ ↦ (reproducingKernel α).antiAnalyticCoeff n * z ^ n) =
        fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (conj (α : ℂ) * z) ^ n := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn, mul_pow]
    rw [hfun, tsum_antiAnalytic_geometric _ hz]
  rw [diskFunction_eq_add_conj, han, hanti, map_sub, map_div₀, map_one, map_sub, map_one,
    map_mul, conj_conj]
  ring

/-- Pointwise evaluation of `reproducingKernel α` on `Metric.ball (0 : ℂ) 1`:
`reproducingKernel α z = 1 / (1 - conj α * z) + 1 / (1 - α * conj z) - 1`. -/
theorem reproducingKernel_apply (α z : ball (0 : ℂ) 1) :
    reproducingKernel α z =
      1 / (1 - conj (α : ℂ) * (z : ℂ)) + 1 / (1 - (α : ℂ) * conj (z : ℂ)) - 1 := by
  rw [← diskFunction_coe,
    diskFunction_reproducingKernel_eq α (norm_conj_mul_lt_one_of_mem_ball α z)]

/-- Real-numerator Poisson-kernel form of `reproducingKernel α z`:
`reproducingKernel α z = ((1 - ‖α‖^2 * ‖z‖^2 : ℝ) : ℂ) / (‖1 - conj α * z‖^2 : ℂ)`. -/
theorem reproducingKernel_apply_eq_poisson (α z : ball (0 : ℂ) 1) :
    reproducingKernel α z =
      ((1 - ‖(α : ℂ)‖ ^ 2 * ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) /
        (‖1 - conj (α : ℂ) * (z : ℂ)‖ ^ 2 : ℂ) := by
  have hw : ‖conj (α : ℂ) * (z : ℂ)‖ < 1 := norm_conj_mul_lt_one_of_mem_ball α z
  have h1 : 1 - conj (α : ℂ) * (z : ℂ) ≠ 0 := one_sub_conj_mul_ne_zero_of_norm_lt_one hw
  have h2 : 1 - (α : ℂ) * conj (z : ℂ) ≠ 0 := one_sub_mul_conj_ne_zero_of_norm_lt_one hw
  have hden :
      (1 - conj (α : ℂ) * (z : ℂ)) * (1 - (α : ℂ) * conj (z : ℂ)) =
        (‖1 - conj (α : ℂ) * (z : ℂ)‖ ^ 2 : ℂ) := by
    have hconj : 1 - (α : ℂ) * conj (z : ℂ) = conj (1 - conj (α : ℂ) * (z : ℂ)) := by
      simp only [map_sub, map_one, map_mul, conj_conj]
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  have hden_ne : (‖1 - conj (α : ℂ) * (z : ℂ)‖ ^ 2 : ℂ) ≠ 0 := by
    rw [← hden]
    exact mul_ne_zero h1 h2
  have hnum :
      (1 - (α : ℂ) * conj (z : ℂ)) + (1 - conj (α : ℂ) * (z : ℂ)) -
        (1 - conj (α : ℂ) * (z : ℂ)) * (1 - (α : ℂ) * conj (z : ℂ)) =
        ((1 - ‖(α : ℂ)‖ ^ 2 * ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have hα : conj (α : ℂ) * (α : ℂ) = ((‖(α : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      norm_cast
    have hz : (z : ℂ) * conj (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hmul :
        (conj (α : ℂ) * (z : ℂ)) * ((α : ℂ) * conj (z : ℂ)) =
          ((‖(α : ℂ)‖ ^ 2 : ℝ) : ℂ) * ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hα, ← hz]
      ring
    calc
      (1 - (α : ℂ) * conj (z : ℂ)) + (1 - conj (α : ℂ) * (z : ℂ)) -
          (1 - conj (α : ℂ) * (z : ℂ)) * (1 - (α : ℂ) * conj (z : ℂ))
          = 1 - (conj (α : ℂ) * (z : ℂ)) * ((α : ℂ) * conj (z : ℂ)) := by ring
      _ = 1 - ((‖(α : ℂ)‖ ^ 2 : ℝ) : ℂ) * ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
      _ = ((1 - ‖(α : ℂ)‖ ^ 2 * ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          rw [ofReal_sub, ofReal_one, ofReal_mul]
  rw [reproducingKernel_apply]
  have hfrac :
      1 / (1 - conj (α : ℂ) * (z : ℂ)) + 1 / (1 - (α : ℂ) * conj (z : ℂ)) - 1 =
        ((1 - (α : ℂ) * conj (z : ℂ)) + (1 - conj (α : ℂ) * (z : ℂ)) -
          (1 - conj (α : ℂ) * (z : ℂ)) * (1 - (α : ℂ) * conj (z : ℂ))) /
          ((1 - conj (α : ℂ) * (z : ℂ)) * (1 - (α : ℂ) * conj (z : ℂ))) := by
    field_simp [h1, h2]
  rw [hfrac, hnum, hden]

/-! ### Reproducing property, uniqueness, `RKHS` bridge, and kernel norm -/

/-- Reproducing property of `reproducingKernel α`: `⟪reproducingKernel α, f⟫_ℂ = f α`. -/
@[simp]
theorem inner_reproducingKernel (α : ball (0 : ℂ) 1) (f : HarmonicHardySpace) :
    ⟪reproducingKernel α, f⟫_ℂ = f α := by
  rw [inner_eq_tsum]
  have hterm :
      (fun n : ℕ ↦
        f.analyticCoeff n * conj ((reproducingKernel α).analyticCoeff n) +
          conj (f.antiAnalyticCoeff n) * (reproducingKernel α).antiAnalyticCoeff n) =
        fun n : ℕ ↦
          f.analyticCoeff n * (α : ℂ) ^ n + conj (f.antiAnalyticCoeff n * (α : ℂ) ^ n) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, map_mul, map_pow]
  have hα : ‖(α : ℂ)‖ < 1 := mem_ball_zero_iff.mp α.2
  have ha : Summable (fun n : ℕ ↦ f.analyticCoeff n * (α : ℂ) ^ n) :=
    f.summable_analyticCoeff_mul_pow hα
  have hb : Summable (fun n : ℕ ↦ conj (f.antiAnalyticCoeff n * (α : ℂ) ^ n)) :=
    (f.hasSum_conj_antiAnalyticPart α.2).summable
  rw [hterm, ha.tsum_add hb, ← f.apply_eq_tsum α]

/-- Uniqueness characterization of the reproducing kernel in `HarmonicHardySpace`. -/
theorem eq_reproducingKernel_iff (α : ball (0 : ℂ) 1) (K : HarmonicHardySpace) :
    K = reproducingKernel α ↔ ∀ f : HarmonicHardySpace, ⟪K, f⟫_ℂ = f α := by
  refine ⟨fun hK f ↦ hK ▸ inner_reproducingKernel α f, fun hK ↦ ?_⟩
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [hK f, inner_reproducingKernel]

/-- Identification of `reproducingKernel α` with Mathlib's abstract `RKHS.kerFun`. -/
theorem reproducingKernel_eq_rkhs_kerFun (α : ball (0 : ℂ) 1) :
    reproducingKernel α = RKHS.kerFun HarmonicHardySpace α 1 := by
  symm
  refine (eq_reproducingKernel_iff α (RKHS.kerFun HarmonicHardySpace α 1)).mpr fun f ↦ ?_
  rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]

/-- Self-evaluation of `reproducingKernel α` equals its squared norm:
`((‖reproducingKernel α‖^2 : ℝ) : ℂ) = reproducingKernel α α`. -/
theorem ofReal_norm_reproducingKernel_sq_eq_apply_self (α : ball (0 : ℂ) 1) :
    ((‖reproducingKernel α‖ ^ 2 : ℝ) : ℂ) = reproducingKernel α α := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (reproducingKernel α)
  rw [inner_reproducingKernel] at h
  exact_mod_cast h.symm

/-- Exact squared norm of the reproducing kernel:
`‖reproducingKernel α‖^2 = (1 + ‖(α : ℂ)‖^2) / (1 - ‖(α : ℂ)‖^2)`. -/
theorem norm_reproducingKernel_sq (α : ball (0 : ℂ) 1) :
    ‖reproducingKernel α‖ ^ 2 = (1 + ‖(α : ℂ)‖ ^ 2) / (1 - ‖(α : ℂ)‖ ^ 2) := by
  have hpos : 0 < 1 - ‖(α : ℂ)‖ ^ 2 := one_sub_norm_sq_pos α
  have hden_real : ‖1 - conj (α : ℂ) * (α : ℂ)‖ ^ 2 = (1 - ‖(α : ℂ)‖ ^ 2) ^ 2 := by
    have hconj : conj (α : ℂ) * (α : ℂ) = ((‖(α : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      norm_cast
    have hsub : 1 - conj (α : ℂ) * (α : ℂ) = ((1 - ‖(α : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hconj, ← ofReal_one, ← ofReal_sub]
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hcast :
      ((‖reproducingKernel α‖ ^ 2 : ℝ) : ℂ) =
        (((1 + ‖(α : ℂ)‖ ^ 2) / (1 - ‖(α : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
    rw [ofReal_norm_reproducingKernel_sq_eq_apply_self, reproducingKernel_apply_eq_poisson,
      ← ofReal_pow, hden_real]
    push_cast
    have hne : (1 - (‖(α : ℂ)‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp [hne]
    ring
  exact ofReal_inj.mp hcast

/-- Exact norm of the reproducing kernel:
`‖reproducingKernel α‖ = √((1 + ‖(α : ℂ)‖^2) / (1 - ‖(α : ℂ)‖^2))`. -/
theorem norm_reproducingKernel (α : ball (0 : ℂ) 1) :
    ‖reproducingKernel α‖ = Real.sqrt ((1 + ‖(α : ℂ)‖ ^ 2) / (1 - ‖(α : ℂ)‖ ^ 2)) := by
  rw [← norm_reproducingKernel_sq α, Real.sqrt_sq (norm_nonneg _)]

/-- Sharp Cauchy–Schwarz pointwise growth estimate on `Metric.ball (0 : ℂ) 1`:
`‖f z‖ ≤ ‖f‖ * √((1 + ‖(z : ℂ)‖^2) / (1 - ‖(z : ℂ)‖^2))`. -/
theorem norm_apply_le_sharp (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖f‖ * Real.sqrt ((1 + ‖(z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2)) := by
  calc
    ‖f z‖ = ‖⟪reproducingKernel z, f⟫_ℂ‖ := by rw [inner_reproducingKernel]
    _ ≤ ‖reproducingKernel z‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = ‖f‖ * Real.sqrt ((1 + ‖(z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2)) := by
          rw [norm_reproducingKernel, mul_comm]

/-- Improved √2 pointwise growth estimate on `Metric.ball (0 : ℂ) 1`:
`‖f z‖ ≤ √2 * ‖f‖ / √(1 - ‖(z : ℂ)‖^2)`. -/
theorem norm_apply_le_sqrt_two_mul_norm_div_sqrt (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    ‖f z‖ ≤ Real.sqrt 2 * ‖f‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  have hpos : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := one_sub_norm_sq_pos z
  have hle : (1 + ‖(z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2) ≤ 2 / (1 - ‖(z : ℂ)‖ ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ hpos.le
    nlinarith [norm_nonneg (z : ℂ)]
  have hsqrt :
      Real.sqrt ((1 + ‖(z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2)) ≤
        Real.sqrt 2 / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
    rw [← Real.sqrt_div (by positivity)]
    exact Real.sqrt_le_sqrt hle
  calc
    ‖f z‖ ≤ ‖f‖ * Real.sqrt ((1 + ‖(z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2)) :=
      norm_apply_le_sharp f z
    _ ≤ ‖f‖ * (Real.sqrt 2 / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsqrt (norm_nonneg f)
    _ = Real.sqrt 2 * ‖f‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by ring

/-- Sharpness of `norm_apply_le_sharp`: equality holds at `f = reproducingKernel z`. -/
theorem norm_reproducingKernel_apply_self (z : ball (0 : ℂ) 1) :
    ‖reproducingKernel z z‖ =
      ‖reproducingKernel z‖ * Real.sqrt ((1 + ‖(z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2)) := by
  rw [← ofReal_norm_reproducingKernel_sq_eq_apply_self z, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), sq, ← norm_reproducingKernel z]

/-! ### Counterexamples for the unadjusted kernel formula -/

/-- The unadjusted kernel `reproducingKernel α + const 1`, whose evaluation agrees with the raw
sum `(1 - conj α * z)⁻¹ + (1 - α * conj z)⁻¹` without subtracting `1`. -/
noncomputable def unadjustedKernel (α : ball (0 : ℂ) 1) : HarmonicHardySpace :=
  reproducingKernel α + const 1

/-- Pointwise evaluation of `unadjustedKernel α` on `Metric.ball (0 : ℂ) 1`. -/
theorem unadjustedKernel_apply (α z : ball (0 : ℂ) 1) :
    unadjustedKernel α z =
      1 / (1 - conj (α : ℂ) * (z : ℂ)) + 1 / (1 - (α : ℂ) * conj (z : ℂ)) := by
  change (reproducingKernel α + const 1) z = _
  rw [RKHS.coe_add, Pi.add_apply, reproducingKernel_apply, const_apply]
  ring

/-- Inner product of `unadjustedKernel α` against `const 1` equals `2`. -/
theorem inner_unadjustedKernel_const_one (α : ball (0 : ℂ) 1) :
    ⟪unadjustedKernel α, const 1⟫_ℂ = 2 := by
  change ⟪reproducingKernel α + const 1, const 1⟫_ℂ = 2
  rw [inner_add_left, inner_reproducingKernel, const_apply, inner_self_eq_norm_sq_to_K,
    norm_const, norm_one]
  norm_num

/-- Counterexample showing `unadjustedKernel α` fails the reproducing property on `const 1` for
every `α ∈ Metric.ball (0 : ℂ) 1`. -/
theorem inner_unadjustedKernel_const_one_ne_eval (α : ball (0 : ℂ) 1) :
    ⟪unadjustedKernel α, const 1⟫_ℂ ≠ (const 1) α := by
  rw [inner_unadjustedKernel_const_one, const_apply]
  norm_num

/-- Counterexample at `α₀ = 0`: `‖unadjustedKernel α₀‖^2 = 4 ≠ 2 / (1 - ‖(α₀ : ℂ)‖^2)`. -/
theorem norm_unadjustedKernel_zero_sq_ne :
    let α₀ : ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    ‖unadjustedKernel α₀‖ ^ 2 = 4 ∧ ‖unadjustedKernel α₀‖ ^ 2 ≠ 2 / (1 - ‖(α₀ : ℂ)‖ ^ 2) := by
  intro α₀
  have hinner : ⟪reproducingKernel α₀, const 1⟫_ℂ = 1 := by
    rw [inner_reproducingKernel, const_apply]
  have hk_sq : ‖reproducingKernel α₀‖ ^ 2 = 1 := by
    rw [norm_reproducingKernel_sq]
    simp [α₀]
  have hunadj_sq : ‖unadjustedKernel α₀‖ ^ 2 = 4 := by
    change ‖reproducingKernel α₀ + const 1‖ ^ 2 = 4
    rw [norm_add_sq (𝕜 := ℂ), hk_sq, norm_const, norm_one, hinner]
    norm_num
  refine ⟨hunadj_sq, ?_⟩
  rw [hunadj_sq]
  simp [α₀]

/-! ### Non-polynomial infinite-series witness in $H_h^2(\mathbb{D})$ -/

private lemma summable_geometricHarmonicWitness_coeffs :
    Summable (fun n : ℕ ↦
      ‖(1 / 2 : ℂ) ^ n‖ ^ 2 + ‖if n = 0 then (0 : ℂ) else (1 / 3 : ℂ) ^ n‖ ^ 2) := by
  have ha : Summable (fun n : ℕ ↦ ‖(1 / 2 : ℂ) ^ n‖ ^ 2) := by
    refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).congr
      fun n ↦ ?_
    rw [norm_pow, norm_div, norm_one, Complex.norm_ofNat, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hb_base : Summable (fun n : ℕ ↦ ‖(1 / 3 : ℂ) ^ n‖ ^ 2) := by
    refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 9 : ℝ) < 1)).congr
      fun n ↦ ?_
    rw [norm_pow, norm_div, norm_one, Complex.norm_ofNat, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hb : Summable (fun n : ℕ ↦ ‖if n = 0 then (0 : ℂ) else (1 / 3 : ℂ) ^ n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]) hb_base
  exact ha.add hb

/-- Explicit non-polynomial, genuinely non-holomorphic infinite-series element of
`HarmonicHardySpace`, representing $f(z) = (1 - z/2)^{-1} + (\overline{z}/3)/(1 - \overline{z}/3)$
on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def geometricHarmonicWitness : HarmonicHardySpace :=
  ofCoeffs (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n)
    (fun n : ℕ ↦ if n = 0 then 0 else (1 / 3 : ℂ) ^ n) rfl
    summable_geometricHarmonicWitness_coeffs

/-- Analytic coefficients of `geometricHarmonicWitness`. -/
@[simp, grind =]
theorem analyticCoeff_geometricHarmonicWitness (n : ℕ) :
    geometricHarmonicWitness.analyticCoeff n = (1 / 2 : ℂ) ^ n := by
  simp [geometricHarmonicWitness]

/-- Anti-analytic coefficients of `geometricHarmonicWitness`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_geometricHarmonicWitness (n : ℕ) :
    geometricHarmonicWitness.antiAnalyticCoeff n = if n = 0 then 0 else (1 / 3 : ℂ) ^ n := by
  simp [geometricHarmonicWitness]

/-- Closed-form evaluation of `geometricHarmonicWitness` on `Metric.ball (0 : ℂ) 1`:
`geometricHarmonicWitness z =`
`  1 / (1 - (z : ℂ) / 2) + conj ((z : ℂ) / 3) / (1 - conj (z : ℂ) / 3)`. -/
theorem geometricHarmonicWitness_apply (z : ball (0 : ℂ) 1) :
    geometricHarmonicWitness z =
      1 / (1 - (z : ℂ) / 2) + conj ((z : ℂ) / 3) / (1 - conj (z : ℂ) / 3) := by
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  have hz2 : ‖(z : ℂ) / 2‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hz3 : ‖(z : ℂ) / 3‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have han : geometricHarmonicWitness.analyticPart z = 1 / (1 - (z : ℂ) / 2) := by
    rw [analyticPart_eq_tsum]
    have hfun : (fun n : ℕ ↦ geometricHarmonicWitness.analyticCoeff n * (z : ℂ) ^ n) =
        fun n : ℕ ↦ ((z : ℂ) / 2) ^ n := by
      ext n
      rw [analyticCoeff_geometricHarmonicWitness, ← mul_pow]
      ring
    rw [hfun, tsum_geometric_of_norm_lt_one hz2, one_div]
  have hanti :
      geometricHarmonicWitness.antiAnalyticPart z = 1 / (1 - (z : ℂ) / 3) - 1 := by
    rw [antiAnalyticPart_eq_tsum]
    have hfun : (fun n : ℕ ↦ geometricHarmonicWitness.antiAnalyticCoeff n * (z : ℂ) ^ n) =
        fun n : ℕ ↦ if n = 0 then (0 : ℂ) else ((z : ℂ) / 3) ^ n := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn, div_pow]
        ring
    rw [hfun, tsum_antiAnalytic_geometric _ hz3]
  have hne : 1 - conj (z : ℂ) / 3 ≠ 0 := by
    intro h0
    have h1 : conj (z : ℂ) / 3 = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖conj (z : ℂ) / 3‖ < 1 := by
      have hconj : ‖conj ((z : ℂ) / 3)‖ < 1 := by simpa [norm_conj] using hz3
      simpa only [map_div₀, map_ofNat] using hconj
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  rw [geometricHarmonicWitness.apply_eq_add_conj z, han, hanti, map_sub, map_div₀, map_one,
    map_sub, map_one, map_div₀, map_ofNat]
  have hright :
      1 / (1 - conj (z : ℂ) / 3) - 1 =
        conj ((z : ℂ) / 3) / (1 - conj (z : ℂ) / 3) := by
    rw [map_div₀, map_ofNat]
    have hmul :
        (1 / (1 - conj (z : ℂ) / 3) - 1) * (1 - conj (z : ℂ) / 3) =
          conj (z : ℂ) / 3 := by
      rw [sub_mul, div_mul_cancel₀ _ hne, one_mul]
      ring
    exact (eq_div_iff hne).mpr hmul
  rw [hright, map_div₀, map_ofNat]

/-- Every analytic coefficient of `geometricHarmonicWitness` is nonzero. -/
theorem geometricHarmonicWitness_analyticCoeff_ne_zero (n : ℕ) :
    geometricHarmonicWitness.analyticCoeff n ≠ 0 := by
  rw [analyticCoeff_geometricHarmonicWitness]
  exact pow_ne_zero n (by norm_num)

/-- Every positive-index anti-analytic coefficient of `geometricHarmonicWitness` is nonzero. -/
theorem geometricHarmonicWitness_antiAnalyticCoeff_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    geometricHarmonicWitness.antiAnalyticCoeff n ≠ 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [antiAnalyticCoeff_geometricHarmonicWitness]
  simp only [hn0, ite_false]
  exact pow_ne_zero n (by norm_num)

/-- `geometricHarmonicWitness.diskFunction` is not complex-differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_differentiableOn_geometricHarmonicWitness_diskFunction :
    ¬ DifferentiableOn ℂ geometricHarmonicWitness.diskFunction (ball (0 : ℂ) 1) := by
  intro hd
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hdiff0 : DifferentiableAt ℂ geometricHarmonicWitness.diskFunction 0 :=
    (hd 0 h0_mem).differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hbar0 : planarWirtingerDerivBar geometricHarmonicWitness.diskFunction 0 = 0 :=
    planarWirtingerDerivBar_of_differentiableAt hdiff0
  have hbar_val :
      planarWirtingerDerivBar geometricHarmonicWitness.diskFunction 0 =
        conj (deriv geometricHarmonicWitness.antiAnalyticPart 0) :=
    geometricHarmonicWitness.planarWirtingerDerivBar_diskFunction h0_mem
  have hderiv_sum := geometricHarmonicWitness.hasSum_deriv_antiAnalyticPart h0_mem
  have hfun :
      (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℂ) * geometricHarmonicWitness.antiAnalyticCoeff (n + 1) * (0 : ℂ) ^ n) =
        fun n : ℕ ↦ if n = 0 then (1 / 3 : ℂ) else 0 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  rw [hfun] at hderiv_sum
  have hderiv0 : deriv geometricHarmonicWitness.antiAnalyticPart 0 = (1 / 3 : ℂ) :=
    hderiv_sum.unique (hasSum_ite_eq 0 (1 / 3 : ℂ))
  rw [hbar_val, hderiv0] at hbar0
  have hzero : (1 / 3 : ℂ) = 0 := by
    simpa only [map_div₀, map_one, map_ofNat] using hbar0
  norm_num at hzero

/-- Exact squared norm of `geometricHarmonicWitness`: `‖geometricHarmonicWitness‖^2 = 35 / 24`. -/
theorem norm_geometricHarmonicWitness_sq :
    ‖geometricHarmonicWitness‖ ^ 2 = 35 / 24 := by
  have ha_sum : Summable (fun n : ℕ ↦ ‖geometricHarmonicWitness.analyticCoeff n‖ ^ 2) :=
    geometricHarmonicWitness.summable_analyticCoeff_sq
  have hb_sum : Summable (fun n : ℕ ↦ ‖geometricHarmonicWitness.antiAnalyticCoeff n‖ ^ 2) :=
    geometricHarmonicWitness.summable_antiAnalyticCoeff_sq
  have ha_tsum :
      (∑' n : ℕ, ‖geometricHarmonicWitness.analyticCoeff n‖ ^ 2) = 4 / 3 := by
    have hfun : (fun n : ℕ ↦ ‖geometricHarmonicWitness.analyticCoeff n‖ ^ 2) =
        fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
      ext n
      rw [analyticCoeff_geometricHarmonicWitness, norm_pow, norm_div, norm_one,
        Complex.norm_ofNat, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hfun, tsum_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)]
    norm_num
  have hb_tsum :
      (∑' n : ℕ, ‖geometricHarmonicWitness.antiAnalyticCoeff n‖ ^ 2) = 1 / 8 := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 9 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 9 : ℝ) < 1)
    have hgeom_val : (∑' n : ℕ, (1 / 9 : ℝ) ^ n) = 9 / 8 := by
      rw [tsum_geometric_of_lt_one (by positivity) (by norm_num : (1 / 9 : ℝ) < 1)]
      norm_num
    have hsplit := hgeom.tsum_eq_zero_add
    rw [pow_zero, hgeom_val] at hsplit
    have hfun : (fun n : ℕ ↦ ‖geometricHarmonicWitness.antiAnalyticCoeff n‖ ^ 2) =
        fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (1 / 9 : ℝ) ^ n := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [antiAnalyticCoeff_geometricHarmonicWitness, hn, ite_false, norm_pow,
          norm_div, norm_one, Complex.norm_ofNat]
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
    have hsum_ite : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (1 / 9 : ℝ) ^ n) := by
      rw [← summable_nat_add_iff 1]
      exact ((summable_nat_add_iff 1).mpr hgeom).congr fun n ↦ by simp
    rw [hfun, hsum_ite.tsum_eq_zero_add]
    have h0 : (if (0 : ℕ) = 0 then (0 : ℝ) else (1 / 9 : ℝ) ^ 0) = 0 := rfl
    rw [h0, zero_add]
    have htail : (∑' n : ℕ, if n + 1 = 0 then (0 : ℝ) else (1 / 9 : ℝ) ^ (n + 1)) =
        ∑' n : ℕ, (1 / 9 : ℝ) ^ (n + 1) :=
      tsum_congr fun n ↦ by simp
    rw [htail]
    linarith
  rw [norm_sq_eq_tsum, ha_sum.tsum_add hb_sum, ha_tsum, hb_tsum]
  norm_num

end HarmonicHardySpace

end Papers.arxiv_2410_22045

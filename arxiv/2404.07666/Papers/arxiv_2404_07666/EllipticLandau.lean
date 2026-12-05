module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Sheng Liu, Hao XU, "On the elliptic
   harmonic mappings and sense-preserving harmonic mappings", arXiv:2404.07666,
   https://arxiv.org/abs/2404.07666, DOI: https://doi.org/10.1007/s00605-024-02019-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Papers.arxiv_2404_07666.Classes

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Papers.arxiv_2404_07666.BoundedStretchLandau
import Papers.arxiv_2404_07666.KeyLemmas

/-!
# Landau-Bloch Type Theorems for $(K, K')$-Elliptic and $K$-Quasiregular Harmonic Mappings

This module proves Theorems 1 and 2 and Corollaries 1 and 2 from Section 2 of Liu and Xu
(`main.tex`, lines 446–531 and 726–809), establishing improved
sharp Landau-Bloch univalence and schlicht-disk radii for $(K, K')$-elliptic and $K$-quasiregular
harmonic mappings with bounded minimal directional stretch `λ_f(z) < Λ`.

## Main declarations

* `Papers.arxiv_2404_07666.alluKumarEllipticRadius`,
  `Papers.arxiv_2404_07666.alluKumarEllipticSchlichtRadius`,
  `Papers.arxiv_2404_07666.alluKumarJacobianRadius`,
  `Papers.arxiv_2404_07666.alluKumarJacobianSchlichtRadius`: benchmark radii
  $\rho_1, R_1, \rho_2, R_2$ from Theorems C and D (`AK2022`).
* `Papers.arxiv_2404_07666.elliptic_landau_minStretch` (**Theorem 1**, `HLP-th1`): improved
  radii $r_1 \ge 1/(K\Lambda + \sqrt{K'}) > \rho_1$ and $\sigma_1 > R_1$ when $\lambda_f(0) = 1$,
  plus $K = 1, K' = 0$ sharpness (`elliptic_landau_minStretch_sharp`).
* `Papers.arxiv_2404_07666.quasiregular_landau_minStretch` (**Corollary 1**, `HLP-cr1`):
  $K' = 0$ specialization with $r_2 = 1/(K\Lambda)$ and $\sigma_2$, plus $K = 1$ sharpness
  (`quasiregular_landau_minStretch_sharp`).
* `Papers.arxiv_2404_07666.elliptic_landau_jacobian_one` (**Theorem 2**, `HLP-th3`): improved
  radii $r_3$ and $\sigma_3$ when $J_f(0) = 1$ with $\Lambda > 1/\sqrt{K+K'}$, plus $K = 1,
  K' = 0$ sharpness (`elliptic_landau_jacobian_one_sharp`).
* `Papers.arxiv_2404_07666.quasiregular_landau_jacobian_one` (**Corollary 2**, `HLP-cr2`):
  $K' = 0$ specialization with $r_3' = 1/(K^{3/2}\Lambda) > \rho_2$ and $\sigma_3' > R_2$, plus
  $K = 1$ sharpness (`quasiregular_landau_jacobian_one_sharp`).

## Source correspondence

Corresponds to `main.tex`, Sections 2 and 4.1–4.3:

* Theorem 1 (`\label{HLP-th1}`, lines 446–455, 726–759): `elliptic_landau_minStretch`,
  `elliptic_landau_minStretch_sharp`.
* Corollary 1 (`\label{HLP-cr1}`, lines 481–489): `quasiregular_landau_minStretch`,
  `quasiregular_landau_minStretch_sharp`.
* Theorem 2 (`\label{HLP-th3}`, lines 491–501, 763–800): `elliptic_landau_jacobian_one`,
  `elliptic_landau_jacobian_one_sharp`.
* Corollary 2 (`\label{HLP-cr2}`, lines 506–512, 802–808): `quasiregular_landau_jacobian_one`,
  `quasiregular_landau_jacobian_one_sharp`.

## Formalization Notes

None for the theorem statements; in the proof of Corollary 2 (`line 807`), the printed symbol `R_3`
refers to the benchmark radius `R_2` of Theorem D (`line 420`), and in Corollaries 1–2 (`lines
488, 511`) the printed integrand numerator `Λ z - 1` defines `-landauBoundedStretchExtremal Λ`,
which also has `λ_f(0) = J_f(0) = 1` and gives sharpness.
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

section BenchmarkRadii

/-- Theorem C (`AK2022`) benchmark univalence radius $\rho_1 = 1 / (1 + K\Lambda + \sqrt{K'})$. -/
@[expose] noncomputable def alluKumarEllipticRadius (K K' Λ : ℝ) : ℝ :=
  1 / (1 + K * Λ + Real.sqrt K')

lemma alluKumarEllipticRadius_def (K K' Λ : ℝ) :
    alluKumarEllipticRadius K K' Λ = 1 / (1 + K * Λ + Real.sqrt K') := rfl

/-- Theorem C (`AK2022`) benchmark schlicht-disk radius
$R_1 = 1 + (K\Lambda + \sqrt{K'}) \ln(1 - \rho_1)$. -/
@[expose] noncomputable def alluKumarEllipticSchlichtRadius (K K' Λ : ℝ) : ℝ :=
  1 + (K * Λ + Real.sqrt K') * Real.log (1 - alluKumarEllipticRadius K K' Λ)

lemma alluKumarEllipticSchlichtRadius_def (K K' Λ : ℝ) :
    alluKumarEllipticSchlichtRadius K K' Λ =
      1 + (K * Λ + Real.sqrt K') * Real.log (1 - alluKumarEllipticRadius K K' Λ) := rfl

/-- Theorem D (`AK2022`) benchmark univalence radius $\rho_2 = 1 / (1 + K^{3/2}\Lambda)$. -/
@[expose] noncomputable def alluKumarJacobianRadius (K Λ : ℝ) : ℝ :=
  1 / (1 + K * Real.sqrt K * Λ)

lemma alluKumarJacobianRadius_def (K Λ : ℝ) :
    alluKumarJacobianRadius K Λ = 1 / (1 + K * Real.sqrt K * Λ) := rfl

/-- Theorem D (`AK2022`) benchmark schlicht-disk radius
$R_2 = 1/\sqrt{K} + K\Lambda \ln(1 - \rho_2)$. -/
@[expose] noncomputable def alluKumarJacobianSchlichtRadius (K Λ : ℝ) : ℝ :=
  1 / Real.sqrt K + K * Λ * Real.log (1 - alluKumarJacobianRadius K Λ)

lemma alluKumarJacobianSchlichtRadius_def (K Λ : ℝ) :
    alluKumarJacobianSchlichtRadius K Λ =
      1 / Real.sqrt K + K * Λ * Real.log (1 - alluKumarJacobianRadius K Λ) := rfl

end BenchmarkRadii

section ComparisonHelpers

private lemma schlicht_func_gt_alluKumar {x : ℝ} (hx : 1 < x) :
    x + (x ^ 3 - x) * Real.log (1 - 1 / x ^ 2) >
      1 + x * Real.log (1 - 1 / (1 + x)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx2_gt : 1 < x ^ 2 := by nlinarith
  have h1_inv_pos : 0 < 1 - 1 / x ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hx0)]
    exact hx2_gt
  have h1_inv_lt : 1 - 1 / x ^ 2 < 1 := by
    linarith [div_pos (one_pos : (0 : ℝ) < 1) (sq_pos_of_pos hx0)]
  have hG := log_gt_half_sub_inv h1_inv_pos h1_inv_lt
  have hx3 : 0 < x ^ 3 - x := by nlinarith
  have hne : 1 - 1 / x ^ 2 ≠ 0 := h1_inv_pos.ne'
  have h_alg : x + (x ^ 3 - x) * (((1 - 1 / x ^ 2) - (1 - 1 / x ^ 2)⁻¹) / 2) =
      1 / (2 * x) := by
    field_simp [hx0.ne', hne]
    ring
  have hstep1 : 1 / (2 * x) < x + (x ^ 3 - x) * Real.log (1 - 1 / x ^ 2) := by
    calc 1 / (2 * x) = x + (x ^ 3 - x) * (((1 - 1 / x ^ 2) - (1 - 1 / x ^ 2)⁻¹) / 2) :=
          h_alg.symm
      _ < x + (x ^ 3 - x) * Real.log (1 - 1 / x ^ 2) := by gcongr
  have hstep2 : 1 / (2 * (x + 1 / 2)) < 1 / (2 * x) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have hH := one_add_mul_log_div_lt hx.le
  have heq_arg : x / (1 + x) = 1 - 1 / (1 + x) := by
    field_simp [show 1 + x ≠ 0 by linarith]
    ring
  rw [heq_arg] at hH
  linarith

private lemma schlicht_func_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    1 / r₁ + (1 / r₁ ^ 3 - 1 / r₁) * Real.log (1 - r₁ ^ 2) ≤
      1 / r₂ + (1 / r₂ ^ 3 - 1 / r₂) * Real.log (1 - r₂ ^ 2) := by
  let g : ℝ → ℝ := fun r ↦ 1 / r + (1 / r ^ 3 - 1 / r) * Real.log (1 - r ^ 2)
  have hderiv : ∀ r ∈ Icc r₁ r₂, HasDerivAt g
      (((r ^ 2 - 3) * Real.log (1 - r ^ 2) - 3 * r ^ 2) / r ^ 4) r := by
    intro r hr
    have hr0 : 0 < r := hr₁.trans_le hr.1
    have hr1 : r < 1 := hr.2.trans_lt hr₂
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / r ^ 2) r := by
      simpa only [one_div, neg_div] using hasDerivAt_inv hr0.ne'
    have hinv3 : HasDerivAt (fun t : ℝ ↦ 1 / t ^ 3 - 1 / t)
        ((-3 * r ^ 2) / r ^ 6 - (-1 / r ^ 2)) r := by
      have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * r ^ 2) r := by
        simpa using hasDerivAt_pow 3 r
      have hdiv3 := (hasDerivAt_const r (1 : ℝ)).div hd3 (pow_ne_zero 3 hr0.ne')
      have hdiv3' : HasDerivAt (fun t : ℝ ↦ 1 / t ^ 3) (-3 * r ^ 2 / r ^ 6) r := by
        convert hdiv3 using 1
        ring
      exact hdiv3'.sub hinv
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t ^ 2)) ((-2 * r) / (1 - r ^ 2)) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r := by
        have h := (hasDerivAt_pow 2 r).const_sub 1
        convert h using 1
        ring
      exact hsq.log h1r2.ne'
    have hmul := hinv3.mul hlog
    convert hinv.add hmul using 1
    field_simp [hr0.ne', h1r2.ne']
    ring
  have hmono : MonotoneOn g (Icc r₁ r₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
      (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr0 : 0 < r := hr₁.trans hr.1
    have hr1 : r < 1 := hr.2.trans hr₂
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    rw [(hderiv r (Ioo_subset_Icc_self hr)).deriv]
    refine div_nonneg ?_ (pow_nonneg hr0.le 4)
    have hlog_le2 : Real.log (1 - r ^ 2) ≤ -(r ^ 2) - r ^ 4 / 2 := by
      let ψ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) (r ^ 2), HasDerivAt ψ (-(t ^ 2) / (1 - t)) t := by
        intro t ht
        have ht1 : 0 < 1 - t := by nlinarith [ht.2]
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
          have hs : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub 1
          exact hs.log ht1.ne'
        have h2 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + t) t := by
          have h' := (hasDerivAt_id t).fun_add ((hasDerivAt_pow 2 t).div_const 2)
          simpa using h'
        have hadd : HasDerivAt ψ (-1 / (1 - t) + (1 + t)) t := by
          have h' := h1.fun_add h2
          convert h' using 1
          ext s
          simp [ψ, add_assoc]
        refine hadd.congr_deriv ?_
        field_simp [ht1.ne']
        ring
      have hψ_anti : AntitoneOn ψ (Icc (0 : ℝ) (r ^ 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (r ^ 2))
          (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦
            (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hψ_deriv t (Ioo_subset_Icc_self ht)).deriv]
        have ht1 : 0 < 1 - t := by nlinarith [ht.2]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) ht1.le
      have hψ_le := hψ_anti ⟨le_rfl, sq_nonneg r⟩ ⟨sq_nonneg r, le_rfl⟩ (sq_nonneg r)
      rw [hψ0] at hψ_le
      dsimp [ψ] at hψ_le
      linarith
    have h3_neg : r ^ 2 - 3 ≤ 0 := by nlinarith
    have hmul2 := mul_le_mul_of_nonpos_left hlog_le2 h3_neg
    have h_alg2 : (r ^ 2 - 3) * (-(r ^ 2) - r ^ 4 / 2) - 3 * r ^ 2 =
        r ^ 4 * (1 - r ^ 2) / 2 := by ring
    have h_pos2 : 0 ≤ r ^ 4 * (1 - r ^ 2) / 2 := by positivity
    linarith
  exact hmono ⟨le_rfl, hr₁₂⟩ ⟨hr₁₂, le_rfl⟩ hr₁₂

end ComparisonHelpers

section MainResults

/-- **Theorem 1 (`HLP-th1`)**: let `f` be a $(K, K')$-elliptic harmonic mapping on
`Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
`minDirectionalStretch f z < Λ` for all `z ∈ Metric.ball 0 1`. Then `1 < Λ`, `f` is univalent
on `Metric.ball 0 r₁`, and `f '' Metric.ball 0 r₁` contains a schlicht disk `Metric.ball 0 σ₁`,
where
$r_1 = \frac{2}{K\Lambda + \sqrt{K^2\Lambda^2 + 4K'}} \ge \frac{1}{K\Lambda + \sqrt{K'}} > \rho_1$
and $\sigma_1 > R_1$. When `K = 1` and `K' = 0`, `r₁ = 1 / Λ` and `σ₁` are sharp. -/
theorem elliptic_landau_minStretch {K K' Λ : ℝ} {f : ℂ → ℂ}
    (hf : IsEllipticHarmonicOn K K' f (ball 0 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z < Λ) :
    1 < Λ ∧
      let r₁ := ellipticLandauRadius K K' Λ
      let σ₁ := ellipticLandauSchlichtRadius K K' Λ
      let ρ₁ := alluKumarEllipticRadius K K' Λ
      let R₁ := alluKumarEllipticSchlichtRadius K K' Λ
      1 / (K * Λ + Real.sqrt K') ≤ r₁ ∧ ρ₁ < 1 / (K * Λ + Real.sqrt K') ∧
        0 < σ₁ ∧ R₁ < σ₁ ∧
        Set.InjOn f (ball 0 r₁) ∧ ball (0 : ℂ) σ₁ ⊆ f '' ball 0 r₁ ∧ IsSchlichtDisk f 0 σ₁ := by
  have hΛ : 1 < Λ := by
    have := hlam 0 (mem_ball_self one_pos)
    linarith
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hK : 1 ≤ K := hf.one_le
  have hK' : 0 ≤ K' := hf.k'_nonneg
  set Λ₁ := ellipticStretchBound K K' Λ
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z < Λ₁ := fun z hz ↦ by
    simpa [Λ₁, ellipticStretchBound_def, mul_pow] using
      hf.maxDirectionalStretch_lt hz hΛ0 (hlam z hz)
  obtain ⟨hΛ₁, hR₁_pos, hinj, hcov, hschlicht⟩ :=
    landau_bounded_stretch hf.harmonicOnNhd hf0 hlam0 hmax
  set r₁ := ellipticLandauRadius K K' Λ
  set σ₁ := ellipticLandauSchlichtRadius K K' Λ
  set ρ₁ := alluKumarEllipticRadius K K' Λ
  set R₁ := alluKumarEllipticSchlichtRadius K K' Λ
  have hr₁_eq : r₁ = 1 / Λ₁ := by
    dsimp [r₁, Λ₁]
    rw [ellipticLandauRadius_eq_inv, one_div]
  have hσ₁_eq : σ₁ = Λ₁ + (Λ₁ ^ 3 - Λ₁) * Real.log (1 - 1 / Λ₁ ^ 2) := by
    dsimp [σ₁]
    rw [ellipticLandauSchlichtRadius_def, show ellipticLandauRadius K K' Λ = 1 / Λ₁ from hr₁_eq]
    have hne : Λ₁ ≠ 0 := (zero_lt_one.trans hΛ₁).ne'
    field_simp [hne]
  have h_bound_upper : Λ₁ ≤ K * Λ + Real.sqrt K' := by
    dsimp [Λ₁]
    rw [ellipticStretchBound_def]
    have hsq : Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K') ≤ K * Λ + 2 * Real.sqrt K' := by
      refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      have hK'_sq : Real.sqrt K' ^ 2 = K' := Real.sq_sqrt hK'
      nlinarith [mul_nonneg (by positivity : 0 ≤ K * Λ) (Real.sqrt_nonneg K')]
    linarith
  have h_pos_denom : 0 < K * Λ + Real.sqrt K' := by
    nlinarith [Real.sqrt_nonneg K']
  have h_gt_one : 1 < K * Λ + Real.sqrt K' := by
    nlinarith [Real.sqrt_nonneg K']
  have hr₁_ge : 1 / (K * Λ + Real.sqrt K') ≤ r₁ := by
    rw [hr₁_eq]
    exact div_le_div_of_nonneg_left one_pos.le (zero_lt_one.trans hΛ₁) h_bound_upper
  have hρ₁_lt : ρ₁ < 1 / (K * Λ + Real.sqrt K') := by
    dsimp [ρ₁]
    rw [alluKumarEllipticRadius_def]
    exact div_lt_div_of_pos_left one_pos h_pos_denom (by linarith)
  have hσ₁_gt : R₁ < σ₁ := by
    have hr_ub_pos : 0 < 1 / (K * Λ + Real.sqrt K') := div_pos one_pos h_pos_denom
    have hr₁_lt1 : r₁ < 1 := hr₁_eq ▸ (div_lt_one (zero_lt_one.trans hΛ₁)).mpr hΛ₁
    have hmono := schlicht_func_mono hr_ub_pos hr₁_ge hr₁_lt1
    set X := K * Λ + Real.sqrt K'
    have h_rewrite_ub : 1 / (1 / X) + (1 / (1 / X) ^ 3 - 1 / (1 / X)) * Real.log (1 - (1 / X) ^ 2) =
        X + (X ^ 3 - X) * Real.log (1 - 1 / X ^ 2) := by
      have hXne : X ≠ 0 := h_pos_denom.ne'
      field_simp [hXne]
    have hcomp_ak := schlicht_func_gt_alluKumar h_gt_one
    have hR₁_eq : R₁ = 1 + X * Real.log (1 - 1 / (1 + X)) := by
      dsimp [R₁, alluKumarEllipticSchlichtRadius, alluKumarEllipticRadius, X]
      ring_nf
    rw [hR₁_eq]
    dsimp [σ₁]
    rw [ellipticLandauSchlichtRadius_def]
    have h_σ_le : X + (X ^ 3 - X) * Real.log (1 - 1 / X ^ 2) ≤
        1 / r₁ + (1 / r₁ ^ 3 - 1 / r₁) * Real.log (1 - r₁ ^ 2) := by
      simpa only [← h_rewrite_ub] using hmono
    linarith
  refine ⟨hΛ, hr₁_ge, hρ₁_lt, ?_, hσ₁_gt, ?_, ?_, ?_⟩
  · simpa [hσ₁_eq] using hR₁_pos
  · simpa [hr₁_eq] using hinj
  · simpa [hr₁_eq, hσ₁_eq] using hcov
  · simpa [hσ₁_eq] using hschlicht

/-- Sharpness of Theorem 1 when `K = 1, K' = 0`: `ellipticLandauRadius 1 0 Λ = 1 / Λ`,
`ellipticLandauSchlichtRadius 1 0 Λ = Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2)`, and both are
attained sharply by `landauBoundedStretchExtremal Λ`. -/
theorem elliptic_landau_minStretch_sharp {Λ : ℝ} (hΛ : 1 < Λ) :
    IsEllipticHarmonicOn 1 0 (landauBoundedStretchExtremal Λ) (ball 0 1) ∧
      landauBoundedStretchExtremal Λ 0 = 0 ∧
      minDirectionalStretch (landauBoundedStretchExtremal Λ) 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch (landauBoundedStretchExtremal Λ) z < Λ) ∧
      ellipticLandauRadius 1 0 Λ = 1 / Λ ∧
      ellipticLandauSchlichtRadius 1 0 Λ = Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2) ∧
      (∀ r : ℝ, ellipticLandauRadius 1 0 Λ < r →
        ¬ Set.InjOn (landauBoundedStretchExtremal Λ) (ball 0 r)) ∧
      ((ellipticLandauSchlichtRadius 1 0 Λ : ℝ) : ℂ) ∉
        landauBoundedStretchExtremal Λ '' ball 0 (ellipticLandauRadius 1 0 Λ) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hr1 : ellipticLandauRadius 1 0 Λ = 1 / Λ := by
    rw [ellipticLandauRadius_def]
    simp [Real.sqrt_sq hΛ0.le]
    ring
  have hs1 : ellipticLandauSchlichtRadius 1 0 Λ =
      Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2) := by
    rw [ellipticLandauSchlichtRadius_def, hr1]
    field_simp [hΛ0.ne']
  obtain ⟨hharm, hf0, hmin0, hmax, hnot_inj, hnmem, _⟩ := landau_bounded_stretch_sharp hΛ
  have hd := differentiableOn_landauBoundedStretchExtremal hΛ.le
  have hmin_eq : ∀ z ∈ ball (0 : ℂ) 1,
      minDirectionalStretch (landauBoundedStretchExtremal Λ) z =
        maxDirectionalStretch (landauBoundedStretchExtremal Λ) z := fun z hz ↦ by
    have hda := hd.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [minDirectionalStretch_apply, maxDirectionalStretch_apply,
      planarWirtingerDerivBar_of_differentiableAt hda, norm_zero, sub_zero, add_zero, abs_norm]
  refine ⟨isEllipticHarmonicOn_iff.mpr ⟨le_rfl, le_rfl, hharm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    hf0, hmin0, fun z hz ↦ ?_, hr1, hs1, ?_, ?_⟩
  · have hda := hd.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [complexJacobian_of_differentiableAt hda]
    exact sq_nonneg _
  · have hda := hd.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [maxDirectionalStretch_apply, complexJacobian_of_differentiableAt hda,
      planarWirtingerDeriv_of_differentiableAt hda, planarWirtingerDerivBar_of_differentiableAt hda,
      norm_zero, add_zero, one_mul, add_zero]
  · rw [hmin_eq z hz]
    exact hmax z hz
  · intro r hr
    rw [hr1] at hr
    exact hnot_inj r hr
  · simpa only [hr1, hs1] using hnmem

/-- **Corollary 1 (`HLP-cr1`)**: $K$-quasiregular specialization (`K' = 0`) of Theorem 1. If `f`
is $K$-quasiregular harmonic on `Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`,
and `minDirectionalStretch f z < Λ` on `Metric.ball 0 1`, then `f` is univalent on
`Metric.ball 0 (1 / (K * Λ))` and covers the schlicht disk of radius
$K\Lambda + (K^3\Lambda^3 - K\Lambda)\ln(1 - 1/(K^2\Lambda^2))$. When `K = 1`, this is sharp
with extremal `landauBoundedStretchExtremal Λ`. -/
theorem quasiregular_landau_minStretch {K Λ : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K f (ball 0 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z < Λ) :
    1 < Λ ∧
      let r₂ := 1 / (K * Λ)
      let σ₂ := K * Λ + (K ^ 3 * Λ ^ 3 - K * Λ) * Real.log (1 - 1 / (K ^ 2 * Λ ^ 2))
      0 < σ₂ ∧ Set.InjOn f (ball 0 r₂) ∧ ball (0 : ℂ) σ₂ ⊆ f '' ball 0 r₂ ∧
        IsSchlichtDisk f 0 σ₂ := by
  have h1 := elliptic_landau_minStretch (hf.isEllipticHarmonicOn le_rfl) hf0 hlam0 hlam
  obtain ⟨hΛ, _, _, hσ_pos, _, hinj, hcov, hsch⟩ := h1
  have hK0 : 0 < K := zero_lt_one.trans_le hf.one_le
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hKL : 0 ≤ K * Λ := mul_nonneg hK0.le hΛ0.le
  have hr_eq : ellipticLandauRadius K 0 Λ = 1 / (K * Λ) := by
    rw [ellipticLandauRadius_def, mul_zero, add_zero,
      show K ^ 2 * Λ ^ 2 = (K * Λ) ^ 2 by ring, Real.sqrt_sq hKL]
    ring
  have hσ_eq : ellipticLandauSchlichtRadius K 0 Λ =
      K * Λ + (K ^ 3 * Λ ^ 3 - K * Λ) * Real.log (1 - 1 / (K ^ 2 * Λ ^ 2)) := by
    rw [ellipticLandauSchlichtRadius_def, hr_eq]
    have hKL_ne : K * Λ ≠ 0 := mul_ne_zero hK0.ne' hΛ0.ne'
    field_simp [hKL_ne]
  refine ⟨hΛ, ?_, ?_, ?_, ?_⟩
  · simpa [hσ_eq] using hσ_pos
  · simpa [hr_eq] using hinj
  · simpa [hr_eq, hσ_eq] using hcov
  · simpa [hσ_eq] using hsch

/-- Sharpness of Corollary 1 (`HLP-cr1`) when `K = 1`: `landauBoundedStretchExtremal Λ` (and
equivalently `-landauBoundedStretchExtremal Λ`, corresponding to the printed integrand `Λ z - 1`)
satisfies all hypotheses and shows `1 / Λ` and `Λ + (Λ^3 - Λ) ln (1 - 1 / Λ^2)` are sharp. -/
theorem quasiregular_landau_minStretch_sharp {Λ : ℝ} (hΛ : 1 < Λ) :
    IsQuasiregularHarmonicOn 1 (landauBoundedStretchExtremal Λ) (ball 0 1) ∧
      landauBoundedStretchExtremal Λ 0 = 0 ∧
      minDirectionalStretch (landauBoundedStretchExtremal Λ) 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch (landauBoundedStretchExtremal Λ) z < Λ) ∧
      (∀ r : ℝ, 1 / Λ < r → ¬ Set.InjOn (landauBoundedStretchExtremal Λ) (ball 0 r)) ∧
      (((Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2) : ℝ) : ℂ) ∉
        landauBoundedStretchExtremal Λ '' ball 0 (1 / Λ)) := by
  obtain ⟨hE, hf0, hmin0, hlam, hr1, hs1, hnot_inj, hnmem⟩ := elliptic_landau_minStretch_sharp hΛ
  rw [isEllipticHarmonicOn_zero_iff] at hE
  rw [hr1] at hnot_inj hnmem
  rw [hs1] at hnmem
  exact ⟨hE, hf0, hmin0, hlam, hnot_inj, hnmem⟩

/-- **Theorem 2 (`HLP-th3`)**: let `f` be a $(K, K')$-elliptic harmonic mapping on
`Metric.ball 0 1` with `f 0 = 0`, `complexJacobian f 0 = 1`, and `minDirectionalStretch f z < Λ`
for all `z ∈ Metric.ball 0 1`. Then `1 / √(K + K') < Λ`, `f` is univalent on
`Metric.ball 0 r₃`, and `f '' Metric.ball 0 r₃` contains the schlicht disk `Metric.ball 0 σ₃`,
where $r_3 = \frac{2}{\sqrt{K + K'}(K\Lambda + \sqrt{K^2\Lambda^2 + 4K'})}$ and
$\sigma_3 = \frac{1}{\sqrt{K + K'}}\left\{\frac{1}{r_3} +
\left(\frac{1}{r_3^3} - \frac{1}{r_3}\right)\ln(1 - r_3^2)\right\}$.
When `K = 1` and `K' = 0`, `r₃ = 1 / Λ` and `σ₃` are sharp. -/
theorem elliptic_landau_jacobian_one {K K' Λ : ℝ} {f : ℂ → ℂ}
    (hf : IsEllipticHarmonicOn K K' f (ball 0 1)) (hf0 : f 0 = 0)
    (hJ0 : complexJacobian f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z < Λ) :
    1 / Real.sqrt (K + K') < Λ ∧
      let r₃ := ellipticJacobianLandauRadius K K' Λ
      let σ₃ := ellipticJacobianLandauSchlichtRadius K K' Λ
      0 < σ₃ ∧ Set.InjOn f (ball 0 r₃) ∧ ball (0 : ℂ) σ₃ ⊆ f '' ball 0 r₃ ∧
        IsSchlichtDisk f 0 σ₃ := by
  have hK : 1 ≤ K := hf.one_le
  have hK' : 0 ≤ K' := hf.k'_nonneg
  have hKK' : 0 < K + K' := by linarith
  have hsqrt_pos : 0 < Real.sqrt (K + K') := Real.sqrt_pos.mpr hKK'
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hLam0_sq : maxDirectionalStretch f 0 ^ 2 ≤ K + K' := by
    have := hf.stretch_sq_le h0
    rwa [hJ0, mul_one] at this
  have hLam0_le : maxDirectionalStretch f 0 ≤ Real.sqrt (K + K') := by
    rw [← Real.sqrt_sq (maxDirectionalStretch_nonneg f 0)]
    exact Real.sqrt_le_sqrt hLam0_sq
  have hJ0_fac : maxDirectionalStretch f 0 * minDirectionalStretch f 0 = 1 := by
    have hpos_J0 : 0 < complexJacobian f 0 := by linarith
    have h_lt : ‖planarWirtingerDerivBar f 0‖ < ‖planarWirtingerDeriv f 0‖ :=
      (complexJacobian_pos_iff_norm_lt f 0).mp hpos_J0
    rw [maxDirectionalStretch_apply, minDirectionalStretch_apply,
      abs_of_pos (sub_pos.mpr h_lt)]
    have hsq : (‖planarWirtingerDeriv f 0‖ + ‖planarWirtingerDerivBar f 0‖) *
        (‖planarWirtingerDeriv f 0‖ - ‖planarWirtingerDerivBar f 0‖) =
        complexJacobian f 0 := by
      rw [complexJacobian_apply]
      ring
    linarith
  have hlam0_pos : 0 < minDirectionalStretch f 0 := by
    by_contra hle
    have hzero : minDirectionalStretch f 0 = 0 :=
      le_antisymm (not_lt.mp hle) (minDirectionalStretch_nonneg f 0)
    rw [hzero, mul_zero] at hJ0_fac
    exact zero_ne_one hJ0_fac
  have hLam0_pos : 0 < maxDirectionalStretch f 0 := by
    by_contra hle
    have hzero : maxDirectionalStretch f 0 = 0 :=
      le_antisymm (not_lt.mp hle) (maxDirectionalStretch_nonneg f 0)
    rw [hzero, zero_mul] at hJ0_fac
    exact zero_ne_one hJ0_fac
  have hlam0_ge : 1 / Real.sqrt (K + K') ≤ minDirectionalStretch f 0 := by
    have h_eq : minDirectionalStretch f 0 = 1 / maxDirectionalStretch f 0 := by
      field_simp [hLam0_pos.ne']
      linarith
    rw [h_eq]
    exact div_le_div_of_nonneg_left one_pos.le hLam0_pos hLam0_le
  have hΛ : 1 / Real.sqrt (K + K') < Λ := hlam0_ge.trans_lt (hlam 0 h0)
  have hΛ0 : 0 < Λ := (div_pos one_pos hsqrt_pos).trans hΛ
  set lam₀ := minDirectionalStretch f 0
  let F : ℂ → ℂ := fun z ↦ f z / (lam₀ : ℂ)
  have hF_harm : HarmonicOnNhd F (ball 0 1) := by
    have hscale : F = fun z ↦ ((lam₀⁻¹ : ℝ) : ℂ) * f z := by
      ext z
      simp [F, div_eq_inv_mul, mul_comm]
    rw [hscale]
    intro z hz
    obtain ⟨h, g, hh, hg, -, hfg⟩ :=
      exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf.harmonicOnNhd
    have hh' : AnalyticOnNhd ℂ (fun w ↦ ((lam₀⁻¹ : ℝ) : ℂ) * h w) (ball 0 1) :=
      analyticOnNhd_const.mul hh
    have hg' : AnalyticOnNhd ℂ (fun w ↦ ((lam₀⁻¹ : ℝ) : ℂ) * g w) (ball 0 1) :=
      analyticOnNhd_const.mul hg
    exact (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
      simp [hfg w hw, map_mul, conj_ofReal]; ring)).mp
      (harmonicOnNhd_add_conj_of_analyticOnNhd hh' hg' z hz)
  have hF0 : F 0 = 0 := by simp [F, hf0]
  have hF_wirt : ∀ z ∈ ball (0 : ℂ) 1,
      maxDirectionalStretch F z = maxDirectionalStretch f z / lam₀ ∧
      minDirectionalStretch F z = minDirectionalStretch f z / lam₀ := by
    intro z hz
    obtain ⟨h, g, hh, hg, -, hfg⟩ :=
      exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf.harmonicOnNhd
    have hev_f : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    have hev_F : F =ᶠ[𝓝 z] fun w ↦ (h w / (lam₀ : ℂ)) + conj (g w / (lam₀ : ℂ)) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
        simp [F, hfg w hw, map_div₀, conj_ofReal, add_div]
    have hda := (hh z hz).differentiableAt
    have hdb := (hg z hz).differentiableAt
    have hda' : DifferentiableAt ℂ (fun w ↦ h w / (lam₀ : ℂ)) z := hda.div_const _
    have hdb' : DifferentiableAt ℂ (fun w ↦ g w / (lam₀ : ℂ)) z := hdb.div_const _
    have hd_h : deriv (fun w ↦ h w / (lam₀ : ℂ)) z = deriv h z / (lam₀ : ℂ) :=
      (hda.hasDerivAt.div_const (lam₀ : ℂ)).deriv
    have hd_g : deriv (fun w ↦ g w / (lam₀ : ℂ)) z = deriv g z / (lam₀ : ℂ) :=
      (hdb.hasDerivAt.div_const (lam₀ : ℂ)).deriv
    rw [maxDirectionalStretch_apply, hev_F.planarWirtingerDeriv, hev_F.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda' hdb', planarWirtingerDerivBar_add_conj hda' hdb',
      norm_conj, hd_h, hd_g, norm_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hlam0_pos.le, maxDirectionalStretch_apply, hev_f.planarWirtingerDeriv,
      hev_f.planarWirtingerDerivBar, planarWirtingerDeriv_add_conj hda hdb,
      planarWirtingerDerivBar_add_conj hda hdb, norm_conj]
    rw [minDirectionalStretch_apply, hev_F.planarWirtingerDeriv, hev_F.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda' hdb', planarWirtingerDerivBar_add_conj hda' hdb',
      norm_conj, hd_h, hd_g, norm_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hlam0_pos.le, minDirectionalStretch_apply, hev_f.planarWirtingerDeriv,
      hev_f.planarWirtingerDerivBar, planarWirtingerDeriv_add_conj hda hdb,
      planarWirtingerDerivBar_add_conj hda hdb, norm_conj]
    constructor
    · ring
    · rw [← sub_div, abs_div, abs_of_pos hlam0_pos]
  have hF_lam0 : minDirectionalStretch F 0 = 1 := by
    rw [(hF_wirt 0 h0).2]
    exact div_self hlam0_pos.ne'
  set Λ_F := Real.sqrt (K + K') * ellipticStretchBound K K' Λ
  have hF_max : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch F z < Λ_F := fun z hz ↦ by
    rw [(hF_wirt z hz).1]
    have hlt := hf.maxDirectionalStretch_lt hz hΛ0 (hlam z hz)
    have h_eb : (K * Λ + Real.sqrt ((K * Λ) ^ 2 + 4 * K')) / 2 = ellipticStretchBound K K' Λ := by
      rw [ellipticStretchBound_def]; ring_nf
    rw [h_eb] at hlt
    have hlam_inv : 1 / lam₀ ≤ Real.sqrt (K + K') := by
      rw [div_le_iff₀ hlam0_pos, mul_comm]
      rw [div_le_iff₀ hsqrt_pos] at hlam0_ge
      exact hlam0_ge
    have h_eb_nn : 0 ≤ ellipticStretchBound K K' Λ :=
      (maxDirectionalStretch_nonneg f z).trans hlt.le
    calc maxDirectionalStretch f z / lam₀
        < ellipticStretchBound K K' Λ / lam₀ := div_lt_div_of_pos_right hlt hlam0_pos
      _ = (1 / lam₀) * ellipticStretchBound K K' Λ := by ring
      _ ≤ Real.sqrt (K + K') * ellipticStretchBound K K' Λ :=
          mul_le_mul_of_nonneg_right hlam_inv h_eb_nn
  obtain ⟨hΛ_F_gt1, hRF_pos, hinj_F, hcov_F, _⟩ :=
    landau_bounded_stretch hF_harm hF0 hF_lam0 hF_max
  set r₃ := ellipticJacobianLandauRadius K K' Λ
  set σ₃ := ellipticJacobianLandauSchlichtRadius K K' Λ
  have hr₃_eq : r₃ = 1 / Λ_F := by
    dsimp [r₃, Λ_F]
    rw [ellipticJacobianLandauRadius_def, ellipticStretchBound_def]
    have hden : Real.sqrt (K + K') ≠ 0 := hsqrt_pos.ne'
    field_simp [hden]
  have hΛ_F_pos : 0 < Λ_F := zero_lt_one.trans hΛ_F_gt1
  have hr₃_pos : 0 < r₃ := hr₃_eq ▸ div_pos one_pos hΛ_F_pos
  have hr₃_lt1 : r₃ < 1 := hr₃_eq ▸ (div_lt_one hΛ_F_pos).mpr hΛ_F_gt1
  set σ_F := Λ_F + (Λ_F ^ 3 - Λ_F) * Real.log (1 - 1 / Λ_F ^ 2)
  have hσ_F_eq : σ_F = 1 / r₃ + (1 / r₃ ^ 3 - 1 / r₃) * Real.log (1 - r₃ ^ 2) := by
    dsimp [σ_F]
    rw [hr₃_eq]
    field_simp [hΛ_F_pos.ne']
  have hσ₃_eq : σ₃ = (1 / Real.sqrt (K + K')) * σ_F := by
    dsimp [σ₃]
    rw [ellipticJacobianLandauSchlichtRadius_def]
    dsimp only
    rw [← hσ_F_eq]
  have hσ₃_pos : 0 < σ₃ := by
    rw [hσ₃_eq]
    exact mul_pos (div_pos one_pos hsqrt_pos) hRF_pos
  have hinj_f : Set.InjOn f (ball 0 r₃) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rw [← hr₃_eq] at hinj_F
    apply hinj_F hz₁ hz₂
    simp [F, heq]
  have hcov_f : ball (0 : ℂ) σ₃ ⊆ f '' ball 0 r₃ := by
    intro w hw
    have hw_norm : ‖w‖ < σ₃ := mem_ball_zero_iff.mp hw
    have hw_F_mem : w / (lam₀ : ℂ) ∈ ball (0 : ℂ) σ_F := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hlam0_pos.le,
        div_lt_iff₀ hlam0_pos]
      have h1 : σ₃ ≤ σ_F * lam₀ := by
        rw [hσ₃_eq, mul_comm σ_F lam₀]
        exact mul_le_mul_of_nonneg_right hlam0_ge hRF_pos.le
      exact hw_norm.trans_le h1
    obtain ⟨z, hz_ball, hz_eq⟩ := hcov_F hw_F_mem
    rw [← hr₃_eq] at hz_ball
    refine ⟨z, hz_ball, ?_⟩
    have hz_eq' : f z / (lam₀ : ℂ) = w / (lam₀ : ℂ) := hz_eq
    exact div_left_inj₀ (ofReal_ne_zero.mpr hlam0_pos.ne') |>.mp hz_eq'
  have hsch_f : IsSchlichtDisk f 0 σ₃ := by
    obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ :=
      exists_open_connected_preimage_ball_of_continuousOn_of_injOn isOpen_ball
        (hf.harmonicOnNhd.continuousOn.mono (ball_subset_ball hr₃_lt1.le)) hinj_f hσ₃_pos hcov_f
    exact ⟨hσ₃_pos, _, hΩ_sub.trans (ball_subset_ball hr₃_lt1.le), hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩
  exact ⟨hΛ, hσ₃_pos, hinj_f, hcov_f, hsch_f⟩

/-- Sharpness of Theorem 2 when `K = 1, K' = 0`. -/
theorem elliptic_landau_jacobian_one_sharp {Λ : ℝ} (hΛ : 1 < Λ) :
    IsEllipticHarmonicOn 1 0 (landauBoundedStretchExtremal Λ) (ball 0 1) ∧
      landauBoundedStretchExtremal Λ 0 = 0 ∧
      complexJacobian (landauBoundedStretchExtremal Λ) 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch (landauBoundedStretchExtremal Λ) z < Λ) ∧
      ellipticJacobianLandauRadius 1 0 Λ = 1 / Λ ∧
      ellipticJacobianLandauSchlichtRadius 1 0 Λ =
        Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2) ∧
      (∀ r : ℝ, ellipticJacobianLandauRadius 1 0 Λ < r →
        ¬ Set.InjOn (landauBoundedStretchExtremal Λ) (ball 0 r)) ∧
      ((ellipticJacobianLandauSchlichtRadius 1 0 Λ : ℝ) : ℂ) ∉
        landauBoundedStretchExtremal Λ '' ball 0 (ellipticJacobianLandauRadius 1 0 Λ) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  obtain ⟨hE, hf0, _, hlam, _, _, hnot_inj, hnmem⟩ := elliptic_landau_minStretch_sharp hΛ
  have hr3 : ellipticJacobianLandauRadius 1 0 Λ = 1 / Λ := by
    rw [ellipticJacobianLandauRadius_def]
    simp [Real.sqrt_sq hΛ0.le]
    ring
  have hs3 : ellipticJacobianLandauSchlichtRadius 1 0 Λ =
      Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2) := by
    rw [ellipticJacobianLandauSchlichtRadius_def, hr3]
    simp only [add_zero, Real.sqrt_one, div_self one_ne_zero, one_mul, one_div, inv_inv, inv_pow]
  have hJ0 : complexJacobian (landauBoundedStretchExtremal Λ) 0 = 1 := by
    have hda := (differentiableOn_landauBoundedStretchExtremal hΛ.le).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    rw [complexJacobian_of_differentiableAt hda, deriv_landauBoundedStretchExtremal_zero hΛ.le,
      norm_one, one_pow]
  have hr1 : ellipticLandauRadius 1 0 Λ = 1 / Λ := by
    rw [ellipticLandauRadius_def]
    simp [Real.sqrt_sq hΛ0.le]
    ring
  have hs1 : ellipticLandauSchlichtRadius 1 0 Λ =
      Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2) := by
    rw [ellipticLandauSchlichtRadius_def, hr1]
    field_simp [hΛ0.ne']
  refine ⟨hE, hf0, hJ0, hlam, hr3, hs3, ?_, ?_⟩
  · intro r hr
    rw [hr3] at hr
    exact hnot_inj r (hr1 ▸ hr)
  · simpa only [hr3, hs3, ← hr1, ← hs1] using hnmem

/-- **Corollary 2 (`HLP-cr2`)**: $K$-quasiregular specialization (`K' = 0`) of Theorem 2,
improving Theorem D (`AK2022`). -/
theorem quasiregular_landau_jacobian_one {K Λ : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K f (ball 0 1)) (hf0 : f 0 = 0)
    (hJ0 : complexJacobian f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z < Λ) :
    1 / Real.sqrt K < Λ ∧
      let r₃' := 1 / (K * Real.sqrt K * Λ)
      let σ₃' := K * Λ + (K ^ 4 * Λ ^ 3 - K * Λ) * Real.log (1 - 1 / (K ^ 3 * Λ ^ 2))
      let ρ₂ := alluKumarJacobianRadius K Λ
      let R₂ := alluKumarJacobianSchlichtRadius K Λ
      ρ₂ < r₃' ∧ R₂ < σ₃' ∧ 0 < σ₃' ∧
        Set.InjOn f (ball 0 r₃') ∧ ball (0 : ℂ) σ₃' ⊆ f '' ball 0 r₃' ∧
        IsSchlichtDisk f 0 σ₃' := by
  have h2 := elliptic_landau_jacobian_one (hf.isEllipticHarmonicOn le_rfl) hf0 hJ0 hlam
  obtain ⟨hΛ, hσ_pos, hinj, hcov, hsch⟩ := h2
  have hK : 1 ≤ K := hf.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  have hΛ0 : 0 < Λ := (div_pos one_pos hsqrtK).trans (by simpa using hΛ)
  have hr_eq : ellipticJacobianLandauRadius K 0 Λ = 1 / (K * Real.sqrt K * Λ) := by
    rw [ellipticJacobianLandauRadius_def, add_zero, mul_zero, add_zero,
      show K ^ 2 * Λ ^ 2 = (K * Λ) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hK0.le hΛ0.le)]
    field_simp [hsqrtK.ne', hK0.ne', hΛ0.ne']
    ring
  have hσ_eq : ellipticJacobianLandauSchlichtRadius K 0 Λ =
      K * Λ + (K ^ 4 * Λ ^ 3 - K * Λ) * Real.log (1 - 1 / (K ^ 3 * Λ ^ 2)) := by
    rw [ellipticJacobianLandauSchlichtRadius_def, add_zero, hr_eq]
    dsimp only
    have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
    rw [show 1 / (1 / (K * Real.sqrt K * Λ)) = K * Real.sqrt K * Λ from one_div_one_div _,
      show 1 / (1 / (K * Real.sqrt K * Λ)) ^ 3 = (K * Real.sqrt K * Λ) ^ 3 by
        rw [one_div, one_div, inv_pow, inv_inv],
      show (K * Real.sqrt K * Λ) ^ 3 = K ^ 4 * Real.sqrt K * Λ ^ 3 by
        calc (K * Real.sqrt K * Λ) ^ 3 =
              K ^ 3 * (Real.sqrt K ^ 2 * Real.sqrt K) * Λ ^ 3 := by ring
          _ = K ^ 3 * (K * Real.sqrt K) * Λ ^ 3 := by rw [hsqK]
          _ = K ^ 4 * Real.sqrt K * Λ ^ 3 := by ring,
      show (1 / (K * Real.sqrt K * Λ)) ^ 2 = 1 / (K ^ 3 * Λ ^ 2) by
        rw [div_pow, one_pow, show (K * Real.sqrt K * Λ) ^ 2 = K ^ 3 * Λ ^ 2 by
          calc (K * Real.sqrt K * Λ) ^ 2 = K ^ 2 * (Real.sqrt K ^ 2) * Λ ^ 2 := by ring
            _ = K ^ 2 * K * Λ ^ 2 := by rw [hsqK]
            _ = K ^ 3 * Λ ^ 2 := by ring]]
    field_simp [hsqrtK.ne']
  set X := K * Real.sqrt K * Λ
  have hX_gt1 : 1 < X := by
    have h_gt : 1 / Real.sqrt K < Λ := by simpa using hΛ
    have h_mul := mul_lt_mul_of_pos_left h_gt hsqrtK
    rw [mul_one_div_cancel hsqrtK.ne'] at h_mul
    dsimp [X]
    nlinarith [h_mul, one_le_mul_of_one_le_of_one_le hK (Real.one_le_sqrt.mpr hK)]
  have hρ₂_lt : alluKumarJacobianRadius K Λ < 1 / X := by
    rw [alluKumarJacobianRadius_def]
    exact div_lt_div_of_pos_left one_pos (zero_lt_one.trans hX_gt1) (by linarith)
  have hR₂_lt : alluKumarJacobianSchlichtRadius K Λ <
      K * Λ + (K ^ 4 * Λ ^ 3 - K * Λ) * Real.log (1 - 1 / (K ^ 3 * Λ ^ 2)) := by
    have hcomp := schlicht_func_gt_alluKumar hX_gt1
    have hdiv := div_lt_div_of_pos_right hcomp hsqrtK
    have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
    have hpow2 : X ^ 2 = K ^ 3 * Λ ^ 2 := by
      dsimp [X]
      calc (K * Real.sqrt K * Λ) ^ 2 = K ^ 2 * (Real.sqrt K ^ 2) * Λ ^ 2 := by ring
        _ = K ^ 2 * K * Λ ^ 2 := by rw [hsqK]
        _ = K ^ 3 * Λ ^ 2 := by ring
    have hlhs : (1 + X * Real.log (1 - 1 / (1 + X))) / Real.sqrt K =
        alluKumarJacobianSchlichtRadius K Λ := by
      rw [alluKumarJacobianSchlichtRadius_def, alluKumarJacobianRadius_def]
      dsimp [X]
      field_simp [hsqrtK.ne']
    have hrhs : (X + (X ^ 3 - X) * Real.log (1 - 1 / X ^ 2)) / Real.sqrt K =
        K * Λ + (K ^ 4 * Λ ^ 3 - K * Λ) * Real.log (1 - 1 / (K ^ 3 * Λ ^ 2)) := by
      have hX3 : X ^ 3 = K ^ 4 * Real.sqrt K * Λ ^ 3 := by
        calc X ^ 3 = X ^ 2 * X := by ring
          _ = K ^ 3 * Λ ^ 2 * (K * Real.sqrt K * Λ) := by rw [hpow2]
          _ = K ^ 4 * Real.sqrt K * Λ ^ 3 := by ring
      rw [hpow2, hX3]
      dsimp [X]
      field_simp [hsqrtK.ne']
    linarith
  refine ⟨by simpa using hΛ, hρ₂_lt, hR₂_lt, ?_, ?_, ?_, ?_⟩
  · simpa [hσ_eq] using hσ_pos
  · simpa [hr_eq] using hinj
  · simpa [hr_eq, hσ_eq] using hcov
  · simpa [hσ_eq] using hsch

/-- Sharpness of Corollary 2 (`HLP-cr2`) when `K = 1`: `landauBoundedStretchExtremal Λ` (and
equivalently `-landauBoundedStretchExtremal Λ`, matching the printed integrand `Λ z - 1`) satisfies
all hypotheses and shows `1 / Λ` and `Λ + (Λ^3 - Λ) ln (1 - 1 / Λ^2)` are sharp. -/
theorem quasiregular_landau_jacobian_one_sharp {Λ : ℝ} (hΛ : 1 < Λ) :
    IsQuasiregularHarmonicOn 1 (landauBoundedStretchExtremal Λ) (ball 0 1) ∧
      landauBoundedStretchExtremal Λ 0 = 0 ∧
      complexJacobian (landauBoundedStretchExtremal Λ) 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch (landauBoundedStretchExtremal Λ) z < Λ) ∧
      (∀ r : ℝ, 1 / Λ < r → ¬ Set.InjOn (landauBoundedStretchExtremal Λ) (ball 0 r)) ∧
      (((Λ + (Λ ^ 3 - Λ) * Real.log (1 - 1 / Λ ^ 2) : ℝ) : ℂ) ∉
        landauBoundedStretchExtremal Λ '' ball 0 (1 / Λ)) := by
  obtain ⟨hE, hf0, hJ0, hlam, hr3, hs3, hnot_inj, hnmem⟩ :=
    elliptic_landau_jacobian_one_sharp hΛ
  rw [isEllipticHarmonicOn_zero_iff] at hE
  rw [hr3] at hnot_inj hnmem
  rw [hs3] at hnmem
  exact ⟨hE, hf0, hJ0, hlam, hnot_inj, hnmem⟩

end MainResults

end Papers.arxiv_2404_07666

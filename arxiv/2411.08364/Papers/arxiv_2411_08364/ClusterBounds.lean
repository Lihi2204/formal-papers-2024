module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08364.Defs

import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic
import PaperLib.Analysis.Complex.LittlewoodRectangle.Rectangle
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.GammaRatio
import Papers.arxiv_2411_08364.Strip
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Non-Critical-Strip $a$-Value Cluster Bounds

This module proves the vertical-cluster upper bound on $N_a(T, U) - N_{a,\varepsilon}(T, U)$
for general $L$-function approximations $\zeta_N(s)$ and its Riemann zeta specialization
$\tilde{Z}_N(s)$ (Roy and You, `arXiv:2411.08364`, Theorem 1.4 `\label{Cluster}` and Remark 1.8),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_cluster_bound_of_F_bound`: parametric
  cluster bound given an explicit polynomial-in-$N$ growth bound with $\mu < 2A\gamma$.
* `GeneralDirichletSeries.aValue_cluster_bound`: Theorem 1.4, bounding $N_a(T, U) -
  N_{a,\varepsilon}(T, U)$ by
  $O_a(\varepsilon^{-1} U \log N + \varepsilon^{-1} N^{2\gamma} \log(T + U))$.
* `Papers.arxiv_2411_08364.riemannZetaSeries_cluster_of_one_lt_gamma`: specialization to
  `riemannZetaSeries` for every $\gamma > 1$.

## Source correspondence

`main.tex` (`arXiv:2411.08364`):
* Section 1, Theorem 1.4 (`\label{Cluster}`, `main.tex:248-259`) and Section 5 (`main.tex:704-760`):
  `GeneralDirichletSeries.exists_cluster_bound_of_F_bound`,
  `GeneralDirichletSeries.aValue_cluster_bound`
* Section 1, Remark 1.8 (`main.tex:303-308`): `riemannZetaSeries_cluster_of_one_lt_gamma`

## Formalization Notes

In `main.tex:738`, the proof of Theorem 1.4 takes the right edge at $\sigma_r = \sigma_a N^\gamma$,
which yields an error $O(U N^\gamma)$ when $a = a_1$; the formalization uses a fixed
$N$-independent right abscissa $\sigma_R > \delta / 2$ instead. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace GeneralDirichletSeries

/-! ### 1. Fixed-$N$-Independent Right Abscissa Bounds -/

private lemma mul_rpow_neg_lt_of_le {C b ε x : ℝ} (hC : 0 < C) (hb : 1 < b) (hε : 0 < ε)
    (hx : (Real.log (C / ε) + 1) / Real.log b ≤ x) :
    C * b ^ (-x) < ε := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have h1 : Real.log (C / ε) + 1 ≤ x * Real.log b := (div_le_iff₀ hlogb_pos).mp hx
  have h2 : -x * Real.log b < -Real.log (C / ε) := by linarith
  have h3 : Real.log b * (-x) < Real.log (ε / C) := by
    rw [Real.log_div hε.ne' hC.ne']
    rw [Real.log_div hC.ne' hε.ne'] at h2
    linarith
  have hexp : b ^ (-x) < ε / C := by
    rw [Real.rpow_def_of_pos hb_pos, ← Real.exp_log (div_pos hε hC)]
    exact Real.exp_lt_exp.mpr h3
  calc C * b ^ (-x) < C * (ε / C) := mul_lt_mul_of_pos_left hexp hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma isArgLift_const_cpow_add_mul_I {lam : ℝ} (hlam : 0 < lam)
    (σ a b : ℝ) :
    Complex.IsArgLift (fun t : ℝ ↦ (lam : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) a b
      (fun t ↦ t * Real.log lam) := by
  refine ⟨(continuous_id.mul continuous_const).continuousOn, fun t _ ↦ ?_⟩
  dsimp only
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hnorm : ‖(lam : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ = lam ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam]
    simp
  rw [hnorm, Complex.cpow_def_of_ne_zero hlam_ne, ← Complex.ofReal_log hlam.le,
    Real.rpow_def_of_pos hlam σ, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma prod_rpow_of_pos {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x) (f : ι → ℝ) :
    ∏ i ∈ s, x ^ (f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hx]

private lemma exists_fixed_sigma_G_decay (d : GeneralDirichletSeries)
    {ε₀ μ ν c γ : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hγ : 0 < γ)
    (hμγ : μ < 2 * d.A * γ) :
    ∃ σ_R T_R : ℝ, d.δ / 2 + 1 ≤ σ_R ∧ 0 < σ_R ∧ 0 < T_R ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ s : ℂ, σ_R ≤ s.re → T_R * (N : ℝ) ^ γ ≤ |s.im| →
        ‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re < ε₀ := by
  have : Nonempty (Fin d.k) := ⟨⟨0, d.k_pos⟩⟩
  obtain ⟨σ₀, t₀, c₀, hσ₀, ht₀, hc₀, hinvG⟩ := d.exists_norm_inv_G_ge
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ d.α Finset.univ_nonempty
  set α_min : ℝ := d.α i_min
  have hα_min : 0 < α_min := d.α_pos i_min
  have hη : 0 < 2 * d.A * γ - μ := sub_pos.mpr hμγ
  let σ_R : ℝ := max σ₀ (max (|d.δ| + 1) ((γ * d.A * |d.δ| + ν) / (2 * d.A * γ - μ) + 1))
  have hσ_R_δ : d.δ / 2 + 1 ≤ σ_R := by
    have h1 : d.δ / 2 + 1 ≤ |d.δ| + 1 := by linarith [le_abs_self d.δ, abs_nonneg d.δ]
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hσ_R_pos : 0 < σ_R := by
    have h1 : (1 : ℝ) ≤ |d.δ| + 1 := by linarith [abs_nonneg d.δ]
    exact lt_of_lt_of_le zero_lt_one (h1.trans ((le_max_left _ _).trans (le_max_right _ _)))
  let M₁ : ℝ := max 1 (d.lamFactor ^ 2 * c)
  let M₂ : ℝ := max 1 (c₀⁻¹ * d.lamFactor ^ (-d.δ) * ε₀⁻¹)
  let K_base : ℝ := 2 * M₁ * M₂
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hM₂ : 1 ≤ M₂ := le_max_left _ _
  have hK_ge2 : 2 ≤ K_base := by
    have : 1 ≤ M₁ * M₂ := one_le_mul_of_one_le_of_one_le hM₁ hM₂
    dsimp [K_base]
    linarith
  have hK_pos : 0 < K_base := by linarith
  let T_R : ℝ := max t₀ ((2 * Real.exp 1 / α_min) * K_base ^ (1 / d.A))
  have hT_R : 0 < T_R := lt_of_lt_of_le ht₀ (le_max_left _ _)
  refine ⟨σ_R, T_R, hσ_R_δ, hσ_R_pos, hT_R, fun {N} hN s hsre hsim ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hNγ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN1 hγ.le
  have hsim_t₀ : t₀ ≤ |s.im| := by
    have h1 : T_R ≤ T_R * (N : ℝ) ^ γ := le_mul_of_one_le_right hT_R.le hNγ_ge1
    exact (le_max_left _ _).trans (h1.trans hsim)
  have hsim_ne : s.im ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hsim_t₀
    linarith
  have hsre_σ₀ : σ₀ ≤ s.re := (le_max_left _ _).trans hsre
  have hsre_absδ : |d.δ| + 1 ≤ s.re :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hsre
  have hsre_ge1 : 1 ≤ s.re := by linarith [abs_nonneg d.δ]
  have hsre_pos : 0 < s.re := by linarith
  have h2s_sub_δ_ge : s.re ≤ 2 * s.re - d.δ := by linarith [le_abs_self d.δ]
  have h2s_sub_δ_pos : 0 < 2 * s.re - d.δ := by linarith
  have hexp_le : μ * s.re + ν ≤ γ * d.A * (2 * s.re - d.δ) := by
    have hlin : (γ * d.A * |d.δ| + ν) / (2 * d.A * γ - μ) ≤ s.re := by
      have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hsre
      linarith
    have hmul : γ * d.A * |d.δ| + ν ≤ s.re * (2 * d.A * γ - μ) := (div_le_iff₀ hη).mp hlin
    have hδ_le : d.δ ≤ |d.δ| := le_abs_self d.δ
    have hA_pos : 0 < d.A := d.A_pos
    have hAγ_nn : 0 ≤ γ * d.A := by positivity
    have hmul_exp : γ * d.A * |d.δ| + ν ≤ 2 * (γ * d.A * s.re) - μ * s.re := by
      calc γ * d.A * |d.δ| + ν ≤ s.re * (2 * d.A * γ - μ) := hmul
        _ = 2 * (γ * d.A * s.re) - μ * s.re := by ring
    have hle_abs : γ * d.A * d.δ ≤ γ * d.A * |d.δ| := mul_le_mul_of_nonneg_left hδ_le hAγ_nn
    calc μ * s.re + ν ≤ 2 * (γ * d.A * s.re) - γ * d.A * d.δ := by linarith
      _ = γ * d.A * (2 * s.re - d.δ) := by ring
  have hfactor : ∀ i : Fin d.k,
      K_base ^ ((d.α i / d.A) * (2 * s.re - d.δ)) *
          (N : ℝ) ^ (γ * d.α i * (2 * s.re - d.δ)) ≤
        (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^ (d.α i * (2 * s.re - d.δ)) := by
    intro i
    have hαi : 0 < d.α i := d.α_pos i
    have hαi_le : α_min ≤ d.α i := hi_min i (Finset.mem_univ i)
    have him_le_norm : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hTR_prod : (2 * Real.exp 1 / α_min) * K_base ^ (1 / d.A) * (N : ℝ) ^ γ ≤ |s.im| := by
      have h1 : (2 * Real.exp 1 / α_min) * K_base ^ (1 / d.A) ≤ T_R := le_max_right _ _
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hsim
    have hnorm_prod : 2 * Real.exp 1 * (K_base ^ (1 / d.A) * (N : ℝ) ^ γ) ≤ ‖(d.α i : ℂ) * s‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hαi.le]
      calc 2 * Real.exp 1 * (K_base ^ (1 / d.A) * (N : ℝ) ^ γ)
          = α_min * ((2 * Real.exp 1 / α_min) * K_base ^ (1 / d.A) * (N : ℝ) ^ γ) := by
              field_simp [hα_min.ne']
        _ ≤ d.α i * |s.im| := mul_le_mul hαi_le hTR_prod (by positivity) hαi.le
        _ ≤ d.α i * ‖s‖ := mul_le_mul_of_nonneg_left him_le_norm hαi.le
    have hbase_le : K_base ^ (1 / d.A) * (N : ℝ) ^ γ ≤ ‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1) :=
      (le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).mpr (by linarith)
    have hpow_le : (K_base ^ (1 / d.A) * (N : ℝ) ^ γ) ^ (d.α i * (2 * s.re - d.δ)) ≤
        (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^ (d.α i * (2 * s.re - d.δ)) :=
      Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    have heq_lhs : (K_base ^ (1 / d.A) * (N : ℝ) ^ γ) ^ (d.α i * (2 * s.re - d.δ)) =
        K_base ^ ((d.α i / d.A) * (2 * s.re - d.δ)) *
          (N : ℝ) ^ (γ * d.α i * (2 * s.re - d.δ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK_pos.le,
        ← Real.rpow_mul hN_pos.le]
      congr 2 <;> ring
    rwa [← heq_lhs]
  have hprod_ge : K_base ^ (2 * s.re - d.δ) * (N : ℝ) ^ (γ * d.A * (2 * s.re - d.δ)) ≤
      ∏ i : Fin d.k, (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^ (d.α i * (2 * s.re - d.δ)) := by
    have h1 : ∏ i : Fin d.k, (K_base ^ ((d.α i / d.A) * (2 * s.re - d.δ)) *
          (N : ℝ) ^ (γ * d.α i * (2 * s.re - d.δ))) ≤
        ∏ i : Fin d.k, (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^ (d.α i * (2 * s.re - d.δ)) :=
      Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ hfactor i)
    have hsum1 : ∑ i : Fin d.k, (d.α i / d.A) * (2 * s.re - d.δ) = 2 * s.re - d.δ := by
      rw [← Finset.sum_mul, ← Finset.sum_div, ← d.A_def, div_self d.A_pos.ne', one_mul]
    have hsum2 : ∑ i : Fin d.k, γ * d.α i * (2 * s.re - d.δ) = γ * d.A * (2 * s.re - d.δ) := by
      calc ∑ i : Fin d.k, γ * d.α i * (2 * s.re - d.δ)
          = ∑ i : Fin d.k, d.α i * (γ * (2 * s.re - d.δ)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin d.k, d.α i) * (γ * (2 * s.re - d.δ)) := (Finset.sum_mul _ _ _).symm
        _ = γ * d.A * (2 * s.re - d.δ) := by rw [← d.A_def]; ring
    rw [Finset.prod_mul_distrib, prod_rpow_of_pos Finset.univ hK_pos,
      prod_rpow_of_pos Finset.univ hN_pos, hsum1, hsum2] at h1
    exact h1
  have hK_pow_ge : K_base ^ s.re ≤ K_base ^ (2 * s.re - d.δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) h2s_sub_δ_ge
  have hN_pow_ge : (N : ℝ) ^ (μ * s.re + ν) ≤ (N : ℝ) ^ (γ * d.A * (2 * s.re - d.δ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
  have hM₁_ge : d.lamFactor ^ (2 * s.re) * c ^ s.re ≤ M₁ ^ s.re := by
    have hle : d.lamFactor ^ 2 * c ≤ M₁ := le_max_right _ _
    calc d.lamFactor ^ (2 * s.re) * c ^ s.re
        = (d.lamFactor ^ (2 : ℝ)) ^ s.re * c ^ s.re := by
            rw [← Real.rpow_mul d.lamFactor_pos.le]
      _ = (d.lamFactor ^ 2 * c) ^ s.re := by
            rw [Real.rpow_two, ← Real.mul_rpow (sq_nonneg _) hc.le]
      _ ≤ M₁ ^ s.re := Real.rpow_le_rpow (by positivity) hle hsre_pos.le
  have hM₂_ge : c₀⁻¹ * d.lamFactor ^ (-d.δ) * ε₀⁻¹ ≤ M₂ ^ s.re := by
    have h1 : c₀⁻¹ * d.lamFactor ^ (-d.δ) * ε₀⁻¹ ≤ M₂ := le_max_right _ _
    have h2 : M₂ ≤ M₂ ^ s.re := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM₂ hsre_ge1
    exact h1.trans h2
  have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ s.re := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hsre_ge1
  have hK_split : 2 * (d.lamFactor ^ (2 * s.re) * c ^ s.re) *
        (c₀⁻¹ * d.lamFactor ^ (-d.δ) * ε₀⁻¹) ≤ K_base ^ s.re := by
    have hlamF_pos : 0 < d.lamFactor := d.lamFactor_pos
    dsimp [K_base]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have hp1 : 0 ≤ d.lamFactor ^ (2 * s.re) * c ^ s.re := by positivity
    have hp2 : 0 ≤ (2 : ℝ) ^ s.re * M₁ ^ s.re := by positivity
    have h12 : 2 * (d.lamFactor ^ (2 * s.re) * c ^ s.re) ≤ (2 : ℝ) ^ s.re * M₁ ^ s.re :=
      mul_le_mul h2_ge hM₁_ge hp1 (by positivity)
    exact mul_le_mul h12 hM₂_ge (by positivity) hp2
  have hlam_cancel : c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
      (2 * (d.lamFactor ^ (2 * s.re) * c ^ s.re) * (c₀⁻¹ * d.lamFactor ^ (-d.δ) * ε₀⁻¹)) =
      2 * (c ^ s.re * ε₀⁻¹) := by
    have hprod_lam : d.lamFactor ^ (d.δ - 2 * s.re) * d.lamFactor ^ (2 * s.re) *
        d.lamFactor ^ (-d.δ) = 1 := by
      rw [← Real.rpow_add d.lamFactor_pos, ← Real.rpow_add d.lamFactor_pos]
      ring_nf
      exact Real.rpow_zero d.lamFactor
    calc c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
          (2 * (d.lamFactor ^ (2 * s.re) * c ^ s.re) * (c₀⁻¹ * d.lamFactor ^ (-d.δ) * ε₀⁻¹))
        = 2 * (c₀ * c₀⁻¹) *
            (d.lamFactor ^ (d.δ - 2 * s.re) * d.lamFactor ^ (2 * s.re) * d.lamFactor ^ (-d.δ)) *
            (c ^ s.re * ε₀⁻¹) := by ring
      _ = 2 * (c ^ s.re * ε₀⁻¹) := by rw [mul_inv_cancel₀ hc₀.ne', hprod_lam]; ring
  have hinv_lt : (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re * ε₀⁻¹ < ‖(d.G s)⁻¹‖ := by
    have hstrict : (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re * ε₀⁻¹ <
        2 * (c ^ s.re * ε₀⁻¹) * (N : ℝ) ^ (μ * s.re + ν) := by
      have hpos_t : 0 < (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re * ε₀⁻¹ := by positivity
      linarith
    have hchain : 2 * (c ^ s.re * ε₀⁻¹) * (N : ℝ) ^ (μ * s.re + ν) ≤
        c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
          (K_base ^ (2 * s.re - d.δ) * (N : ℝ) ^ (γ * d.A * (2 * s.re - d.δ))) := by
      rw [← hlam_cancel]
      have hfac1 : 0 ≤ c₀ * d.lamFactor ^ (d.δ - 2 * s.re) := by positivity [d.lamFactor_pos]
      have hfac2 : (2 * (d.lamFactor ^ (2 * s.re) * c ^ s.re) *
            (c₀⁻¹ * d.lamFactor ^ (-d.δ) * ε₀⁻¹)) * (N : ℝ) ^ (μ * s.re + ν) ≤
          K_base ^ (2 * s.re - d.δ) * (N : ℝ) ^ (γ * d.A * (2 * s.re - d.δ)) :=
        mul_le_mul (hK_split.trans hK_pow_ge) hN_pow_ge (by positivity) (by positivity)
      calc c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
              (2 * (d.lamFactor ^ (2 * s.re) * c ^ s.re) * (c₀⁻¹ * d.lamFactor ^ (-d.δ) * ε₀⁻¹)) *
              (N : ℝ) ^ (μ * s.re + ν)
          = c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
              ((2 * (d.lamFactor ^ (2 * s.re) * c ^ s.re) *
                (c₀⁻¹ * d.lamFactor ^ (-d.δ) * ε₀⁻¹)) * (N : ℝ) ^ (μ * s.re + ν)) := by ring
        _ ≤ c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
              (K_base ^ (2 * s.re - d.δ) * (N : ℝ) ^ (γ * d.A * (2 * s.re - d.δ))) :=
            mul_le_mul_of_nonneg_left hfac2 hfac1
    have hinv_ge := hinvG s hsre_σ₀ hsim_t₀
    have hleft_le : c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
          (K_base ^ (2 * s.re - d.δ) * (N : ℝ) ^ (γ * d.A * (2 * s.re - d.δ))) ≤
        c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
          ∏ i : Fin d.k, (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^ (d.α i * (2 * s.re - d.δ)) :=
      mul_le_mul_of_nonneg_left hprod_ge (by positivity [d.lamFactor_pos])
    exact hstrict.trans_le (hchain.trans (hleft_le.trans hinv_ge))
  have hG_pos : 0 < ‖d.G s‖ := norm_pos_iff.mpr (d.G_ne_zero_of_im_ne_zero hsim_ne)
  rw [norm_inv] at hinv_lt
  have hlt1 : ‖d.G s‖ * ((N : ℝ) ^ (μ * s.re + ν) * c ^ s.re * ε₀⁻¹) < 1 := by
    calc ‖d.G s‖ * ((N : ℝ) ^ (μ * s.re + ν) * c ^ s.re * ε₀⁻¹)
        < ‖d.G s‖ * ‖d.G s‖⁻¹ := mul_lt_mul_of_pos_left hinv_lt hG_pos
      _ = 1 := mul_inv_cancel₀ hG_pos.ne'
  calc ‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re
      = (‖d.G s‖ * ((N : ℝ) ^ (μ * s.re + ν) * c ^ s.re * ε₀⁻¹)) * ε₀ := by
        field_simp [hε₀.ne']
    _ < 1 * ε₀ := mul_lt_mul_of_pos_right hlt1 hε₀
    _ = ε₀ := one_mul ε₀

private lemma exists_fixed_right_sigma (d : GeneralDirichletSeries)
    {C_F μ ν : ℝ} (hC : 0 < C_F)
    (hF : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν))
    {γ : ℝ} (hγ : 0 < γ) (hμγ : μ < 2 * d.A * γ) (a : ℂ) :
    ∃ σ_R T_R c_R : ℝ, d.δ / 2 + 1 ≤ σ_R ∧ 0 < T_R ∧ 0 < c_R ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, σ_R ≤ s.re → T_R * (N : ℝ) ^ γ ≤ |s.im| → d.h N a s ≠ 0) ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ t : ℝ, T_R * (N : ℝ) ^ γ ≤ |t| →
        c_R ≤ ‖d.h N a ((σ_R : ℂ) + (t : ℂ) * I)‖) ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ {T₁ T₂ : ℝ}, T_R * (N : ℝ) ^ γ ≤ T₁ → T₁ ≤ T₂ →
        ∀ {θ : ℝ → ℝ},
          Complex.IsArgLift (fun t ↦ d.h N a ((σ_R : ℂ) + (t : ℂ) * I)) T₁ T₂ θ →
          θ T₂ - θ T₁ ≤ Real.pi) := by
  by_cases ha : a = d.a 1
  · set δ₂ : ℝ := ‖d.a 2‖
    have hδ₂ : 0 < δ₂ := norm_pos_iff.mpr d.a_two_ne_zero
    obtain ⟨σ_F, C₂, hC₂, hF₂⟩ := d.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le
    have hlam2_pos : 0 < d.lam 2 := d.lam_pos (by norm_num)
    have hratio : 1 < d.lam 3 / d.lam 2 := (one_lt_div hlam2_pos).mpr d.lam_two_lt_lam_three
    let σ_F' : ℝ := max 1 (max σ_F ((Real.log (C₂ / (δ₂ / 4)) + 1) /
      Real.log (d.lam 3 / d.lam 2)))
    obtain ⟨σ_G, T_R, hσ_G_δ, hσ_G, hT_R, hG⟩ := d.exists_fixed_sigma_G_decay
      (ε₀ := δ₂ / (4 * C_F)) (by positivity) hlam2_pos hγ hμγ
    let σ_R : ℝ := max σ_F' σ_G
    have hσ_R_δ : d.δ / 2 + 1 ≤ σ_R := hσ_G_δ.trans (le_max_right _ _)
    let c_R : ℝ := (δ₂ / 2) * (d.lam 2) ^ (-σ_R)
    have hc_R : 0 < c_R := by positivity
    have hball : ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, σ_R ≤ s.re → T_R * (N : ℝ) ^ γ ≤ |s.im| →
        d.h N a s * (d.lam 2 : ℂ) ^ s ∈ Metric.ball (d.a 2) (δ₂ / 2) := by
      intro N hN s hsre hsim
      have hN1 : 1 ≤ N := by omega
      have hsre_F' : σ_F' ≤ s.re := (le_max_left _ _).trans hsre
      have hsre_F : σ_F ≤ s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hsre_F'
      have hsre_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hsre_F')
      have hsre_G : σ_G ≤ s.re := (le_max_right _ _).trans hsre
      have hterm1 : ‖(d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2‖ < δ₂ / 4 :=
        (hF₂ N hN s hsre_F).trans_lt (mul_rpow_neg_lt_of_le hC₂ hratio (by positivity)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hsre_F'))
      have hterm2 : ‖d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s‖ < δ₂ / 4 := by
        have hG_bd := hG hN1 s hsre_G hsim
        have hF_bd := (hF N hN1 s).2
        rw [abs_of_pos hsre_pos] at hF_bd
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos s]
        calc ‖d.G s‖ * ‖d.F N ((d.δ : ℂ) - s)‖ * (d.lam 2) ^ s.re
            ≤ ‖d.G s‖ * (C_F * (N : ℝ) ^ (μ * s.re + ν)) * (d.lam 2) ^ s.re := by gcongr
          _ = C_F * (‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * (d.lam 2) ^ s.re) := by ring
          _ < C_F * (δ₂ / (4 * C_F)) := mul_lt_mul_of_pos_left hG_bd hC
          _ = δ₂ / 4 := by field_simp [hC.ne']
      have heq : d.h N a s * (d.lam 2 : ℂ) ^ s - d.a 2 =
          ((d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2) +
            d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s := by
        rw [d.h_def, d.zetaApprox_def, ha]; ring
      rw [Metric.mem_ball, Complex.dist_eq, heq]
      exact (norm_add_le _ _).trans_lt (by linarith)
    refine ⟨σ_R, T_R, c_R, hσ_R_δ, hT_R, hc_R, ?_, ?_, ?_⟩
    · intro N hN s hsre hsim hz
      have hmem := hball hN s hsre hsim
      rw [hz, zero_mul, Metric.mem_ball, Complex.dist_eq, zero_sub, norm_neg] at hmem
      linarith
    · intro N hN t ht
      set s : ℂ := (σ_R : ℂ) + (t : ℂ) * I
      have hsre : s.re = σ_R := by simp [s]
      have hsim : |s.im| = |t| := by simp [s]
      have hmem := hball hN s (by rw [hsre]) (by rw [hsim]; exact ht)
      rw [Metric.mem_ball, Complex.dist_eq] at hmem
      have hnorm_gt : δ₂ / 2 < ‖d.h N a s‖ * (d.lam 2) ^ σ_R := by
        have htri : δ₂ - ‖d.h N a s * (d.lam 2 : ℂ) ^ s‖ ≤
            ‖d.h N a s * (d.lam 2 : ℂ) ^ s - d.a 2‖ := by
          have h1 := norm_sub_le (d.h N a s * (d.lam 2 : ℂ) ^ s - d.a 2)
            (d.h N a s * (d.lam 2 : ℂ) ^ s)
          rw [sub_sub_cancel_left, norm_neg] at h1
          dsimp [δ₂]; linarith
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos s, hsre] at htri
        linarith
      have hlam_pos : 0 < (d.lam 2) ^ σ_R := Real.rpow_pos_of_pos hlam2_pos σ_R
      have hmul : (δ₂ / 2) * (d.lam 2) ^ (-σ_R) < ‖d.h N a s‖ := by
        rw [Real.rpow_neg hlam2_pos.le, ← div_eq_mul_inv, div_lt_iff₀ hlam_pos]
        exact hnorm_gt
      exact hmul.le
    · intro N hN T₁ T₂ hT₁ hT₁₂ θ hθ
      have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (by positivity : 0 < T_R * (N : ℝ) ^ γ) hT₁
      have hcont : ContinuousOn
          (fun t : ℝ ↦ d.h N a ((σ_R : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) :=
        (d.analyticOnNhd_h_upperHalfPlane N a).continuousOn.comp (by fun_prop) fun t ht ↦ by
          simp [lt_of_lt_of_le hT₁_pos ht.1]
      have hpow_cont : ContinuousOn
          (fun t : ℝ ↦ (d.lam 2 : ℂ) ^ ((σ_R : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) := by
        refine Continuous.continuousOn ?_
        have hne : (d.lam 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam2_pos.ne'
        simp_rw [Complex.cpow_def_of_ne_zero hne]
        fun_prop
      have hpow_lift := isArgLift_const_cpow_add_mul_I hlam2_pos σ_R T₁ T₂
      have hball' : ∀ t ∈ Icc T₁ T₂,
          d.h N a ((σ_R : ℂ) + (t : ℂ) * I) * (d.lam 2 : ℂ) ^ ((σ_R : ℂ) + (t : ℂ) * I) ∈
            Metric.ball (d.a 2) (δ₂ / 2) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht.1
        refine hball hN _ (by simp) ?_
        simpa [abs_of_pos ht_pos] using hT₁.trans ht.1
      have hlt := Complex.abs_sub_argLift_lt_pi_of_mem_ball hT₁₂ (hcont.mul hpow_cont)
        (hθ.mul hpow_lift) (half_pos hδ₂) (half_le_self hδ₂.le) hball'
      have hnonneg : 0 ≤ (T₂ - T₁) * Real.log (d.lam 2) :=
        mul_nonneg (sub_nonneg.mpr hT₁₂) d.log_lam_two_pos.le
      have hsub := (abs_lt.mp hlt).2
      linarith
  · set δ₁ : ℝ := ‖d.a 1 - a‖
    have hδ₁ : 0 < δ₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha))
    obtain ⟨σ_F, C₁, hC₁, hF₁⟩ := d.exists_norm_F_sub_a_one_le
    let σ_F' : ℝ := max 1 (max σ_F ((Real.log (C₁ / (δ₁ / 4)) + 1) / Real.log (d.lam 2)))
    obtain ⟨σ_G, T_R, hσ_G_δ, hσ_G, hT_R, hG⟩ := d.exists_fixed_sigma_G_decay
      (ε₀ := δ₁ / (4 * C_F)) (by positivity) zero_lt_one hγ hμγ
    let σ_R : ℝ := max σ_F' σ_G
    have hσ_R_δ : d.δ / 2 + 1 ≤ σ_R := hσ_G_δ.trans (le_max_right _ _)
    let c_R : ℝ := δ₁ / 2
    have hc_R : 0 < c_R := half_pos hδ₁
    have hball : ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, σ_R ≤ s.re → T_R * (N : ℝ) ^ γ ≤ |s.im| →
        d.h N a s ∈ Metric.ball (d.a 1 - a) (δ₁ / 2) := by
      intro N hN s hsre hsim
      have hN1 : 1 ≤ N := by omega
      have hsre_F' : σ_F' ≤ s.re := (le_max_left _ _).trans hsre
      have hsre_F : σ_F ≤ s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hsre_F'
      have hsre_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hsre_F')
      have hsre_G : σ_G ≤ s.re := (le_max_right _ _).trans hsre
      have hterm1 : ‖d.F N s - d.a 1‖ < δ₁ / 4 :=
        (hF₁ N hN1 s hsre_F).trans_lt (mul_rpow_neg_lt_of_le hC₁ d.one_lt_lam_two (by positivity)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hsre_F'))
      have hterm2 : ‖d.G s * d.F N ((d.δ : ℂ) - s)‖ < δ₁ / 4 := by
        have hG_bd := hG hN1 s hsre_G hsim
        rw [Real.one_rpow, mul_one] at hG_bd
        have hF_bd := (hF N hN1 s).2
        rw [abs_of_pos hsre_pos] at hF_bd
        rw [norm_mul]
        calc ‖d.G s‖ * ‖d.F N ((d.δ : ℂ) - s)‖
            ≤ ‖d.G s‖ * (C_F * (N : ℝ) ^ (μ * s.re + ν)) := by gcongr
          _ = C_F * (‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν)) := by ring
          _ < C_F * (δ₁ / (4 * C_F)) := mul_lt_mul_of_pos_left hG_bd hC
          _ = δ₁ / 4 := by field_simp [hC.ne']
      have heq : d.h N a s - (d.a 1 - a) = (d.F N s - d.a 1) + d.G s * d.F N ((d.δ : ℂ) - s) := by
        rw [d.h_def, d.zetaApprox_def]; ring
      rw [Metric.mem_ball, Complex.dist_eq, heq]
      exact (norm_add_le _ _).trans_lt (by linarith)
    refine ⟨σ_R, T_R, c_R, hσ_R_δ, hT_R, hc_R, ?_, ?_, ?_⟩
    · intro N hN s hsre hsim hz
      have hmem := hball hN s hsre hsim
      rw [hz, Metric.mem_ball, Complex.dist_eq, zero_sub, norm_neg] at hmem
      linarith
    · intro N hN t ht
      set s : ℂ := (σ_R : ℂ) + (t : ℂ) * I
      have hsre : s.re = σ_R := by simp [s]
      have hsim : |s.im| = |t| := by simp [s]
      have hmem := hball hN s (by rw [hsre]) (by rw [hsim]; exact ht)
      rw [Metric.mem_ball, Complex.dist_eq] at hmem
      have htri : δ₁ - ‖d.h N a s‖ ≤ ‖d.h N a s - (d.a 1 - a)‖ := by
        have h1 := norm_sub_le (d.h N a s - (d.a 1 - a)) (d.h N a s)
        rw [sub_sub_cancel_left, norm_neg] at h1
        dsimp [δ₁]; linarith
      dsimp [c_R]; linarith
    · intro N hN T₁ T₂ hT₁ hT₁₂ θ hθ
      have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (by positivity : 0 < T_R * (N : ℝ) ^ γ) hT₁
      have hcont : ContinuousOn
          (fun t : ℝ ↦ d.h N a ((σ_R : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) :=
        (d.analyticOnNhd_h_upperHalfPlane N a).continuousOn.comp (by fun_prop) fun t ht ↦ by
          simp [lt_of_lt_of_le hT₁_pos ht.1]
      have hball' : ∀ t ∈ Icc T₁ T₂,
          d.h N a ((σ_R : ℂ) + (t : ℂ) * I) ∈ Metric.ball (d.a 1 - a) (δ₁ / 2) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht.1
        refine hball hN _ (by simp) ?_
        simpa [abs_of_pos ht_pos] using hT₁.trans ht.1
      have hlt := Complex.abs_sub_argLift_lt_pi_of_mem_ball hT₁₂ hcont hθ
        (half_pos hδ₁) (half_le_self hδ₁.le) hball'
      exact (abs_lt.mp hlt).2.le

/-! ### 2. Right-Half-Strip Zero Bound -/

private lemma eq_zero_of_divisor_toNat_ne_zero (d : GeneralDirichletSeries) (N : ℕ) (a : ℂ)
    {s : ℂ} (hs : 0 < s.im)
    (hne : (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im} s).toNat ≠ 0) :
    d.h N a s = 0 := by
  by_contra hnz
  have ha : AnalyticAt ℂ (d.h N a) s := d.analyticOnNhd_h_upperHalfPlane N a s hs
  have hm : MeromorphicOn (d.h N a) {w : ℂ | 0 < w.im} :=
    (d.analyticOnNhd_h_upperHalfPlane N a).meromorphicOn
  rw [hm.divisor_eq_analyticOrderNatAt ha hs, Int.toNat_natCast] at hne
  have h0 : analyticOrderNatAt (d.h N a) s = 0 := by
    rw [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr hnz, ENat.toNat_zero]
  exact hne h0

private theorem zeroCount_right_strip_le (d : GeneralDirichletSeries)
    {C_F μ ν : ℝ} (hC : 0 < C_F) (hμ : 0 < μ) (hν : 0 < ν)
    (hF : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν))
    {γ : ℝ} (hγ : 0 < γ) (hμγ : μ < 2 * d.A * γ) (a : ℂ) :
    ∃ T_a C₁ C₂ : ℝ, 0 < T_a ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T U ε : ℝ},
        T_a * (N : ℝ) ^ γ ≤ T → 0 ≤ U → 0 < ε →
          (TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
            {s : ℂ | d.δ / 2 + ε ≤ s.re ∧ T < s.im ∧ s.im < T + U} : ℝ) ≤
            C₁ * (U * Real.log (N : ℝ)) / ε +
            C₂ * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) / ε := by
  obtain ⟨σ_R, T_R, c_R, hσ_R_δ, hT_R, hc_R, hR_nz, hR_lb, hR_arg⟩ :=
    d.exists_fixed_right_sigma hC hF hγ hμγ a
  obtain ⟨T₀, hT₀, hstrip⟩ := d.exists_strip_bounds_of_F_bound hC hμ hν hF hγ hμγ
  obtain ⟨σ₀_a, hσ₀_a, ha_strip⟩ := hstrip a
  let σ_a' : ℝ := max σ₀_a (|d.δ / 2| + |σ_R| + 1)
  have hσ_a' : 0 < σ_a' := lt_of_lt_of_le hσ₀_a (le_max_left _ _)
  have hleft_hor : ∃ T_l : ℝ, 0 < T_l ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ t : ℝ, T_l ≤ t →
      1 < ‖d.h N a (((-(σ_a' * (N : ℝ) ^ γ) : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
    refine ⟨T₀, hT₀, fun {N} hN t ht ↦ ?_⟩
    have hσ_le : σ₀_a ≤ σ_a' := le_max_left _ _
    refine (ha_strip hN _ (by simp [ht])).2.1 ?_
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hσ_le (by positivity)
  obtain ⟨T_h, C_h, hT_h, hC_h, hhor⟩ := d.exists_horiz_argLift_bound a hσ_a' hγ hleft_hor
  let T_base : ℝ := max 2 (max T_R (max T₀ T_h))
  let T_a : ℝ := T_base + 1 + 16 * σ_a'
  have hT_a : 0 < T_a := by dsimp [T_a, T_base]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K_v : ℝ := Real.log (2 * C_F + ‖a‖ + 1) / Real.log 2 + μ * |d.δ / 2| + ν +
    |Real.log c_R| / Real.log 2
  have hK_v : 0 < K_v := by
    have h1 : 0 ≤ Real.log (2 * C_F + ‖a‖ + 1) := Real.log_nonneg (by linarith [norm_nonneg a])
    dsimp [K_v]; positivity
  let K_h : ℝ := (σ_R - d.δ / 2) * (4 * C_h + Real.pi / Real.log 2)
  have hσ_R_sub_pos : 1 ≤ σ_R - d.δ / 2 := by linarith
  have hK_h : 0 < K_h := by dsimp [K_h]; positivity [Real.pi_pos]
  let C₁ : ℝ := K_v / (2 * Real.pi)
  let C₂ : ℝ := (K_v / (2 * γ * Real.log 2) + K_h) / (2 * Real.pi)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity [Real.pi_pos]
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity [Real.pi_pos]
  refine ⟨T_a, C₁, C₂, hT_a, hC₁, hC₂, fun {N} hN {T U ε} hT hU hε ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hNγ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge1 hγ.le
  have hT_base_ge2 : 2 ≤ T_base := le_max_left _ _
  have hT_R_le : T_R ≤ T_base := (le_max_left _ _).trans (le_max_right _ _)
  have hT₀_le : T₀ ≤ T_base := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hT_h_le : T_h ≤ T_base :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hT_expand : (T_base + 1) * (N : ℝ) ^ γ + 16 * σ_a' * (N : ℝ) ^ γ ≤ T := by
    calc (T_base + 1) * (N : ℝ) ^ γ + 16 * σ_a' * (N : ℝ) ^ γ
        = T_a * (N : ℝ) ^ γ := by dsimp [T_a]; ring
      _ ≤ T := hT
  have hT_ge_TR : T_R * (N : ℝ) ^ γ + 1 + 16 * σ_a' * (N : ℝ) ^ γ ≤ T := by
    have h1 : T_R * (N : ℝ) ^ γ + 1 ≤ (T_base + 1) * (N : ℝ) ^ γ := by
      have hmul : T_R * (N : ℝ) ^ γ ≤ T_base * (N : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_right hT_R_le (by positivity)
      linarith [hNγ_ge1]
    linarith
  have hT_ge_base : T_base + 1 + 16 * σ_a' * (N : ℝ) ^ γ ≤ T := by
    have h1 : T_base + 1 ≤ (T_base + 1) * (N : ℝ) ^ γ :=
      le_mul_of_one_le_right (by positivity) hNγ_ge1
    linarith
  have hT_ge2 : 2 ≤ T := by linarith [show 0 < 16 * σ_a' * (N : ℝ) ^ γ by positivity]
  have hTU_ge2 : 2 ≤ T + U := by linarith
  have hlogTU_pos : 0 < Real.log (T + U) :=
    hlog2_pos.trans_le (Real.log_le_log zero_lt_two hTU_ge2)
  rcases eq_or_lt_of_le hU with rfl | hU_pos
  · have hemp : {s : ℂ | d.δ / 2 + ε ≤ s.re ∧ T < s.im ∧ s.im < T + 0} = ∅ := by
      ext s; simp only [add_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h1; exact not_lt.mpr h1.le
    rw [hemp, TauCeti.zeroCount_empty, Nat.cast_zero]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    positivity
  let U_uhp : Set ℂ := {s : ℂ | 0 < s.im}
  let S_right : Set ℂ := {s : ℂ | d.δ / 2 + ε ≤ s.re ∧ T < s.im ∧ s.im < T + U}
  let K_box : Set ℂ :=
    Rectangle ((d.δ / 2 : ℂ) + ((T - 1 / 4 : ℝ) : ℂ) * I)
      ((σ_R : ℂ) + ((T + U + 1 / 4 : ℝ) : ℂ) * I)
  have hK_box_im : ∀ s ∈ K_box, T - 1 / 4 ≤ s.im ∧ s.im ≤ T + U + 1 / 4 := by
    intro s hs
    have him := hs.2
    rw [show ((d.δ / 2 : ℂ) + ((T - 1 / 4 : ℝ) : ℂ) * I).im = T - 1 / 4 by simp,
      show ((σ_R : ℂ) + ((T + U + 1 / 4 : ℝ) : ℂ) * I).im = T + U + 1 / 4 by simp,
      uIcc_of_le (by linarith)] at him
    exact him
  have hK_box_re : ∀ s ∈ K_box, d.δ / 2 ≤ s.re ∧ s.re ≤ σ_R := by
    intro s hs
    have hre := hs.1
    rw [show ((d.δ / 2 : ℂ) + ((T - 1 / 4 : ℝ) : ℂ) * I).re = d.δ / 2 by simp,
      show ((σ_R : ℂ) + ((T + U + 1 / 4 : ℝ) : ℂ) * I).re = σ_R by simp,
      uIcc_of_le (by linarith)] at hre
    exact hre
  have hK_sub : K_box ⊆ U_uhp := fun s hs ↦ by
    have := (hK_box_im s hs).1
    dsimp [U_uhp]; linarith
  have hne0 : d.h N a ((σ_R : ℂ) + (T : ℂ) * I) ≠ 0 := by
    refine hR_nz hN _ (by simp) ?_
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, abs_of_pos (by linarith : 0 < T)]
    linarith [show 0 < 16 * σ_a' * (N : ℝ) ^ γ by positivity]
  have hZ_fin : {s ∈ K_box | d.h N a s = 0}.Finite :=
    d.finite_zeros_h_of_isCompact (by simp; linarith) hne0
      (isCompact_uIcc.reProdIm isCompact_uIcc) hK_sub
  let Z_im : Set ℝ := Complex.im '' {s ∈ K_box | d.h N a s = 0}
  have hZ_im_fin : Z_im.Finite := hZ_fin.image Complex.im
  obtain ⟨T₁, hT₁_mem, hT₁_nZ⟩ :=
    ((Set.Ioo_infinite (by linarith : T - 1 / 4 < T)).sdiff hZ_im_fin).nonempty
  obtain ⟨T₂, hT₂_mem, hT₂_nZ⟩ :=
    ((Set.Ioo_infinite (by linarith : T + U < T + U + 1 / 4)).sdiff hZ_im_fin).nonempty
  have hT₁₂ : T₁ < T₂ := by linarith [hT₁_mem.2, hT₂_mem.1]
  have hT₁_pos : 0 < T₁ := by linarith [hT₁_mem.1]
  have hT₂_pos : 0 < T₂ := by linarith [hT₁_pos, hT₁₂]
  have hT₁_TR : T_R * (N : ℝ) ^ γ ≤ T₁ := by
    linarith [hT₁_mem.1, show 0 < 16 * σ_a' * (N : ℝ) ^ γ by positivity]
  have hT₁_hor : max T_h (16 * σ_a' * (N : ℝ) ^ γ) ≤ T₁ := by
    have h1 : T_h ≤ T₁ := by
      linarith [hT₁_mem.1, show 0 < 16 * σ_a' * (N : ℝ) ^ γ by positivity]
    have h2 : 16 * σ_a' * (N : ℝ) ^ γ ≤ T₁ := by linarith [hT₁_mem.1]
    exact max_le h1 h2
  have hT₂_hor : max T_h (16 * σ_a' * (N : ℝ) ^ γ) ≤ T₂ :=
    hT₁_hor.trans hT₁₂.le
  set z : ℂ := (d.δ / 2 : ℂ) + (T₁ : ℂ) * I
  set w : ℂ := (σ_R : ℂ) + (T₂ : ℂ) * I
  have hz_re : z.re = d.δ / 2 := by simp [z]
  have hw_re : w.re = σ_R := by simp [w]
  have hz_im : z.im = T₁ := by simp [z]
  have hw_im : w.im = T₂ := by simp [w]
  have hre_le : z.re ≤ w.re := by rw [hz_re, hw_re]; linarith
  have him_le : z.im ≤ w.im := by rw [hz_im, hw_im]; exact hT₁₂.le
  have hU_open : IsOpen U_uhp := isOpen_lt continuous_const Complex.continuous_im
  have hRU : Rectangle z w ⊆ U_uhp := fun s hs ↦ by
    have him := hs.2
    rw [uIcc_of_le him_le, hz_im, hw_im] at him
    exact lt_of_lt_of_le hT₁_pos him.1
  have hbot_nz : ∀ σ ∈ Icc (d.δ / 2) σ_R, d.h N a ((σ : ℂ) + (T₁ : ℂ) * I) ≠ 0 := by
    intro σ hσ h0
    have hsK : (σ : ℂ) + (T₁ : ℂ) * I ∈ K_box := by
      refine ⟨?_, ?_⟩
      · rw [show ((d.δ / 2 : ℂ) + ((T - 1 / 4 : ℝ) : ℂ) * I).re = d.δ / 2 by simp,
          show ((σ_R : ℂ) + ((T + U + 1 / 4 : ℝ) : ℂ) * I).re = σ_R by simp,
          uIcc_of_le (by linarith)]
        simpa using hσ
      · rw [show ((d.δ / 2 : ℂ) + ((T - 1 / 4 : ℝ) : ℂ) * I).im = T - 1 / 4 by simp,
          show ((σ_R : ℂ) + ((T + U + 1 / 4 : ℝ) : ℂ) * I).im = T + U + 1 / 4 by simp,
          uIcc_of_le (by linarith)]
        exact ⟨by simpa using hT₁_mem.1.le, by simpa using by linarith [hT₁_mem.2]⟩
    exact hT₁_nZ ⟨(σ : ℂ) + (T₁ : ℂ) * I, ⟨hsK, h0⟩, by simp⟩
  have htop_nz : ∀ σ ∈ Icc (d.δ / 2) σ_R, d.h N a ((σ : ℂ) + (T₂ : ℂ) * I) ≠ 0 := by
    intro σ hσ h0
    have hsK : (σ : ℂ) + (T₂ : ℂ) * I ∈ K_box := by
      refine ⟨?_, ?_⟩
      · rw [show ((d.δ / 2 : ℂ) + ((T - 1 / 4 : ℝ) : ℂ) * I).re = d.δ / 2 by simp,
          show ((σ_R : ℂ) + ((T + U + 1 / 4 : ℝ) : ℂ) * I).re = σ_R by simp,
          uIcc_of_le (by linarith)]
        simpa using hσ
      · rw [show ((d.δ / 2 : ℂ) + ((T - 1 / 4 : ℝ) : ℂ) * I).im = T - 1 / 4 by simp,
          show ((σ_R : ℂ) + ((T + U + 1 / 4 : ℝ) : ℂ) * I).im = T + U + 1 / 4 by simp,
          uIcc_of_le (by linarith)]
        exact ⟨by simpa using by linarith [hT₂_mem.1], by simpa using hT₂_mem.2.le⟩
    exact hT₂_nZ ⟨(σ : ℂ) + (T₂ : ℂ) * I, ⟨hsK, h0⟩, by simp⟩
  have hright_nz : ∀ t ∈ Icc T₁ T₂, d.h N a ((σ_R : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht.1
    exact hR_nz hN _ (by simp) (by simpa [abs_of_pos ht_pos] using hT₁_TR.trans ht.1)
  have hcont_uhp : ContinuousOn (d.h N a) U_uhp :=
    (d.analyticOnNhd_h_upperHalfPlane N a).continuousOn
  have hcont_bot : ContinuousOn
      (fun σ : ℝ ↦ d.h N a ((σ : ℂ) + (T₁ : ℂ) * I)) (Icc (d.δ / 2) σ_R) :=
    hcont_uhp.comp (by fun_prop) fun σ _ ↦ by simp [U_uhp, hT₁_pos]
  have hcont_top : ContinuousOn
      (fun σ : ℝ ↦ d.h N a ((σ : ℂ) + (T₂ : ℂ) * I)) (Icc (d.δ / 2) σ_R) :=
    hcont_uhp.comp (by fun_prop) fun σ _ ↦ by simp [U_uhp, hT₂_pos]
  have hcont_right : ContinuousOn
      (fun t : ℝ ↦ d.h N a ((σ_R : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) :=
    hcont_uhp.comp (by fun_prop) fun t ht ↦ by
      simp [U_uhp, lt_of_lt_of_le hT₁_pos ht.1]
  obtain ⟨θ_bot, θ_top, θ_right, hθ_bot, hθ_top, hθ_right, hbot_r, htop_r⟩ :=
    exists_three_edge_argLift (by linarith : d.δ / 2 ≤ σ_R) hT₁₂.le
      hcont_bot hcont_top hcont_right hbot_nz htop_nz hright_nz
  let g : ℂ → ℕ := fun s ↦ (MeromorphicOn.divisor (d.h N a) U_uhp s).toNat
  have hS_sub_Z : S_right ∩ Function.support g ⊆ {s ∈ K_box | d.h N a s = 0} := by
    intro s ⟨hsS, hsg⟩
    have hs_im_pos : 0 < s.im := by linarith [hsS.2.1]
    have hhs : d.h N a s = 0 := d.eq_zero_of_divisor_toNat_ne_zero N a hs_im_pos hsg
    have hsre_lt : s.re < σ_R := by
      by_contra hnot
      rw [not_lt] at hnot
      exact hR_nz hN s hnot (by
        rw [abs_of_pos hs_im_pos]
        linarith [hsS.2.1, show 0 < 16 * σ_a' * (N : ℝ) ^ γ by positivity]) hhs
    have hsK : s ∈ K_box := by
      refine ⟨?_, ?_⟩
      · rw [show ((d.δ / 2 : ℂ) + ((T - 1 / 4 : ℝ) : ℂ) * I).re = d.δ / 2 by simp,
          show ((σ_R : ℂ) + ((T + U + 1 / 4 : ℝ) : ℂ) * I).re = σ_R by simp,
          uIcc_of_le (by linarith)]
        exact ⟨by linarith [hsS.1], hsre_lt.le⟩
      · rw [show ((d.δ / 2 : ℂ) + ((T - 1 / 4 : ℝ) : ℂ) * I).im = T - 1 / 4 by simp,
          show ((σ_R : ℂ) + ((T + U + 1 / 4 : ℝ) : ℂ) * I).im = T + U + 1 / 4 by simp,
          uIcc_of_le (by linarith)]
        exact ⟨by linarith [hsS.2.1], by linarith [hsS.2.2]⟩
    exact ⟨hsK, hhs⟩
  have hS_fin : (S_right ∩ Function.support g).Finite := hZ_fin.subset hS_sub_Z
  let T_fin : Finset ℂ := hS_fin.toFinset
  have hT_fin_sub_Rect : (T_fin : Set ℂ) ⊆ Rectangle z w := by
    intro s hs
    have hs_mem : s ∈ S_right ∩ Function.support g := hS_fin.mem_toFinset.mp hs
    have hs_im_pos : 0 < s.im := by linarith [hs_mem.1.2.1]
    have hhs : d.h N a s = 0 := d.eq_zero_of_divisor_toNat_ne_zero N a hs_im_pos hs_mem.2
    have hsre_lt : s.re < σ_R := by
      by_contra hnot
      rw [not_lt] at hnot
      exact hR_nz hN s hnot (by
        rw [abs_of_pos hs_im_pos]
        linarith [hs_mem.1.2.1, show 0 < 16 * σ_a' * (N : ℝ) ^ γ by positivity]) hhs
    refine ⟨?_, ?_⟩
    · rw [hz_re, hw_re, uIcc_of_le (by linarith)]
      exact ⟨by linarith [hs_mem.1.1], hsre_lt.le⟩
    · rw [hz_im, hw_im, uIcc_of_le hT₁₂.le]
      exact ⟨by linarith [hT₁_mem.2, hs_mem.1.2.1], by linarith [hT₂_mem.1, hs_mem.1.2.2]⟩
  have hrect_le := Complex.littlewood_rectangle_le (f := d.h N a) (U := U_uhp) (z := z) (w := w)
    hre_le him_le hU_open hRU (d.analyticOnNhd_h_upperHalfPlane N a)
    (by simpa only [hz_re, hw_re, hz_im] using hbot_nz)
    (by simpa only [hz_re, hw_re, hw_im] using htop_nz)
    (by simpa only [hw_re, hz_im, hw_im] using hright_nz)
    (by simpa only [hz_re, hw_re, hz_im] using hθ_bot)
    (by simpa only [hz_re, hw_re, hw_im] using hθ_top)
    (by simpa only [hw_re, hz_im, hw_im] using hθ_right)
    (by simpa only [hw_re, hz_im] using hbot_r)
    (by simpa only [hw_re, hw_im] using htop_r)
    T_fin hT_fin_sub_Rect
  simp only [hz_re, hz_im, hw_re, hw_im] at hrect_le
  have hcount_eq : TauCeti.zeroCount (d.h N a) U_uhp S_right =
      ∑ ρ ∈ T_fin, analyticOrderNatAt (d.h N a) ρ := by
    rw [TauCeti.zeroCount_def]
    have hS_eq : S_right ∩ Function.support g =
        (T_fin : Set ℂ) ∩ Function.support g := by
      ext ρ
      have hmem : ρ ∈ (T_fin : Set ℂ) ↔ ρ ∈ S_right ∩ Function.support g := hS_fin.mem_toFinset
      simp only [Set.mem_inter_iff, hmem]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h2⟩, fun ⟨h1, _⟩ ↦ h1⟩
    rw [finsum_mem_eq_sum_of_inter_support_eq g hS_eq]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hs_mem : ρ ∈ S_right := (hS_fin.mem_toFinset.mp hρ).1
    have hρ_uhp : ρ ∈ U_uhp := by dsimp [U_uhp]; linarith [hs_mem.2.1]
    have hm : MeromorphicOn (d.h N a) U_uhp := (d.analyticOnNhd_h_upperHalfPlane N a).meromorphicOn
    have ha_an : AnalyticAt ℂ (d.h N a) ρ := d.analyticOnNhd_h_upperHalfPlane N a ρ hρ_uhp
    dsimp [g]
    rw [hm.divisor_eq_analyticOrderNatAt ha_an hρ_uhp, Int.toNat_natCast]
  have hcount_mul_ε :
      ε * (TauCeti.zeroCount (d.h N a) U_uhp S_right : ℝ) ≤
        ∑ ρ ∈ T_fin, (analyticOrderNatAt (d.h N a) ρ : ℝ) * (ρ.re - d.δ / 2) := by
    rw [hcount_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hρ_S : ρ ∈ S_right := (hS_fin.mem_toFinset.mp hρ).1
    have hle : ε ≤ ρ.re - d.δ / 2 := by linarith [hρ_S.1]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  have hint_left : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖d.h N a (((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖) volume T₁ T₂ := by
    refine MeromorphicOn.intervalIntegrable_log_norm fun t ht ↦ ?_
    rw [uIcc_of_le hT₁₂.le] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht.1
    have hφ_an : AnalyticAt ℝ (fun x : ℝ ↦ ((d.δ / 2 : ℝ) : ℂ) + (x : ℂ) * I) t :=
      analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const)
    have hf_an : AnalyticAt ℝ (d.h N a) (((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I) :=
      (d.analyticOnNhd_h_upperHalfPlane N a _ (show 0 < (((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I).im by
        rw [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
          mul_zero, add_zero]
        exact ht_pos)).restrictScalars
    exact (hf_an.comp_of_eq hφ_an rfl).meromorphicAt
  have hint_right : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖d.h N a ((σ_R : ℂ) + (t : ℂ) * I)‖) volume T₁ T₂ :=
    ((hcont_right.norm.log fun t ht ↦ (norm_pos_iff.mpr (hright_nz t ht)).ne').mono
      (by rw [uIcc_of_le hT₁₂.le])).intervalIntegrable
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two hN_ge2
  have hlogN_pos : 0 < Real.log (N : ℝ) := hlog2_pos.trans_le hlogN_ge
  let M_left : ℝ := (2 * C_F + ‖a‖ + 1) * (N : ℝ) ^ (μ * |d.δ / 2| + ν)
  have hM_left_ge1 : 1 ≤ M_left := by
    have h1 : 1 ≤ 2 * C_F + ‖a‖ + 1 := by linarith [norm_nonneg a]
    have h2 : 1 ≤ (N : ℝ) ^ (μ * |d.δ / 2| + ν) := Real.one_le_rpow hN_ge1 (by positivity)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hv_pt : ∀ t ∈ Icc T₁ T₂,
      Real.log ‖d.h N a (((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ -
        Real.log ‖d.h N a ((σ_R : ℂ) + (t : ℂ) * I)‖ ≤ K_v * Real.log (N : ℝ) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht.1
    set s_l : ℂ := ((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I
    have hF_bd := hF N hN1 s_l
    have hs_l_re : s_l.re = d.δ / 2 := by simp [s_l]
    rw [hs_l_re] at hF_bd
    have hG_bd : ‖d.G s_l‖ = 1 := d.norm_G_critical_line ht_pos.ne'
    have hNpow_ge1 : 1 ≤ (N : ℝ) ^ (μ * |d.δ / 2| + ν) := Real.one_le_rpow hN_ge1 (by positivity)
    have hnorm_l : ‖d.h N a s_l‖ ≤ M_left := by
      rw [d.h_def, d.zetaApprox_def]
      have hG_F2 : ‖d.G s_l‖ * ‖d.F N ((d.δ : ℂ) - s_l)‖ ≤
          C_F * (N : ℝ) ^ (μ * |d.δ / 2| + ν) := by
        rw [hG_bd, one_mul]
        exact hF_bd.2
      have ha_bd : ‖a‖ ≤ ‖a‖ * (N : ℝ) ^ (μ * |d.δ / 2| + ν) :=
        le_mul_of_one_le_right (norm_nonneg a) hNpow_ge1
      have htri : ‖d.F N s_l + d.G s_l * d.F N ((d.δ : ℂ) - s_l) - a‖ ≤
          ‖d.F N s_l‖ + ‖d.G s_l‖ * ‖d.F N ((d.δ : ℂ) - s_l)‖ + ‖a‖ := by
        have h1 := norm_sub_le (d.F N s_l + d.G s_l * d.F N ((d.δ : ℂ) - s_l)) a
        have h2 := norm_add_le (d.F N s_l) (d.G s_l * d.F N ((d.δ : ℂ) - s_l))
        rw [norm_mul] at h2
        linarith
      have hsum : ‖d.F N s_l‖ + ‖d.G s_l‖ * ‖d.F N ((d.δ : ℂ) - s_l)‖ + ‖a‖ ≤
          (2 * C_F + ‖a‖) * (N : ℝ) ^ (μ * |d.δ / 2| + ν) := by
        have h1 := add_le_add (add_le_add hF_bd.1 hG_F2) ha_bd
        linarith
      have hle_M : (2 * C_F + ‖a‖) * (N : ℝ) ^ (μ * |d.δ / 2| + ν) ≤ M_left := by
        dsimp [M_left]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact htri.trans (hsum.trans hle_M)
    have hlog_l : Real.log ‖d.h N a s_l‖ ≤ Real.log M_left := by
      rcases eq_or_lt_of_le (norm_nonneg (d.h N a s_l)) with h0 | hpos
      · rw [← h0, Real.log_zero]
        exact Real.log_nonneg hM_left_ge1
      · exact Real.log_le_log hpos hnorm_l
    have hlog_M_bd : Real.log M_left ≤
        (Real.log (2 * C_F + ‖a‖ + 1) / Real.log 2 + μ * |d.δ / 2| + ν) * Real.log (N : ℝ) := by
      have hp1 : 0 < 2 * C_F + ‖a‖ + 1 := by linarith [norm_nonneg a]
      have hp2 : 0 < (N : ℝ) ^ (μ * |d.δ / 2| + ν) := by positivity
      dsimp only [M_left]
      rw [Real.log_mul hp1.ne' hp2.ne', Real.log_rpow hN_pos]
      have h1 : Real.log (2 * C_F + ‖a‖ + 1) ≤
          (Real.log (2 * C_F + ‖a‖ + 1) / Real.log 2) * Real.log (N : ℝ) := by
        calc Real.log (2 * C_F + ‖a‖ + 1)
            = (Real.log (2 * C_F + ‖a‖ + 1) / Real.log 2) * Real.log 2 := by
              field_simp [hlog2_pos.ne']
          _ ≤ (Real.log (2 * C_F + ‖a‖ + 1) / Real.log 2) * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_left hlogN_ge
                (div_nonneg (Real.log_nonneg (by linarith [norm_nonneg a])) hlog2_pos.le)
      linarith
    have hright_ge : c_R ≤ ‖d.h N a ((σ_R : ℂ) + (t : ℂ) * I)‖ :=
      hR_lb hN t (by rw [abs_of_pos ht_pos]; exact hT₁_TR.trans ht.1)
    have hlog_r_neg : -Real.log ‖d.h N a ((σ_R : ℂ) + (t : ℂ) * I)‖ ≤
        (|Real.log c_R| / Real.log 2) * Real.log (N : ℝ) := by
      have h1 : -Real.log ‖d.h N a ((σ_R : ℂ) + (t : ℂ) * I)‖ ≤ -Real.log c_R :=
        neg_le_neg (Real.log_le_log hc_R hright_ge)
      have h2 : -Real.log c_R ≤ |Real.log c_R| := neg_le_abs _
      have h3 : |Real.log c_R| ≤ (|Real.log c_R| / Real.log 2) * Real.log (N : ℝ) := by
        calc |Real.log c_R| = (|Real.log c_R| / Real.log 2) * Real.log 2 := by
              field_simp [hlog2_pos.ne']
          _ ≤ (|Real.log c_R| / Real.log 2) * Real.log (N : ℝ) := by gcongr
      exact h1.trans (h2.trans h3)
    dsimp only [K_v]
    linarith [hlog_l, hlog_M_bd, hlog_r_neg]
  have hv_int :
      (∫ t in T₁..T₂, Real.log ‖d.h N a (((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ -
        Real.log ‖d.h N a ((σ_R : ℂ) + (t : ℂ) * I)‖) ≤
      K_v * (U * Real.log (N : ℝ)) +
        (K_v / (2 * γ * Real.log 2)) * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) := by
    have hmono := intervalIntegral.integral_mono_on hT₁₂.le (hint_left.sub hint_right)
      intervalIntegrable_const hv_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : T₂ - T₁ ≤ U + 1 / 2 := by linarith [hT₁_mem.1, hT₂_mem.2]
    have hmul_len : (T₂ - T₁) * (K_v * Real.log (N : ℝ)) ≤
        K_v * (U * Real.log (N : ℝ)) + (K_v / 2) * Real.log (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hlen (mul_nonneg hK_v.le hlogN_pos.le)
      linarith
    have hlogN_le_pow : Real.log (N : ℝ) ≤ (1 / γ) * (N : ℝ) ^ (2 * γ) := by
      have h1 : γ * Real.log (N : ℝ) ≤ (N : ℝ) ^ γ := by
        have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) ^ γ)
        rw [Real.log_rpow hN_pos] at hlog
        linarith
      have h2 : (N : ℝ) ^ γ ≤ (N : ℝ) ^ (2 * γ) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      rw [one_div_mul_eq_div, le_div_iff₀ hγ, mul_comm]
      exact h1.trans h2
    have hrem : (K_v / 2) * Real.log (N : ℝ) ≤
        (K_v / (2 * γ * Real.log 2)) * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) := by
      have h1 : (K_v / 2) * Real.log (N : ℝ) ≤ (K_v / 2) * ((1 / γ) * (N : ℝ) ^ (2 * γ)) :=
        mul_le_mul_of_nonneg_left hlogN_le_pow (by positivity)
      have h2 : 1 ≤ Real.log (T + U) / Real.log 2 :=
        (one_le_div hlog2_pos).mpr (Real.log_le_log zero_lt_two hTU_ge2)
      calc (K_v / 2) * Real.log (N : ℝ)
          ≤ ((K_v / 2) * ((1 / γ) * (N : ℝ) ^ (2 * γ))) * 1 := by linarith
        _ ≤ ((K_v / 2) * ((1 / γ) * (N : ℝ) ^ (2 * γ))) * (Real.log (T + U) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (K_v / (2 * γ * Real.log 2)) * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) := by ring
    exact hmono.trans (hmul_len.trans (by linarith))
  have hh_pt : ∀ σ ∈ Icc (d.δ / 2) σ_R,
      θ_top σ - θ_bot σ ≤ (4 * C_h + Real.pi / Real.log 2) *
        ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) := by
    intro σ hσ
    have hsub_int : Icc σ σ_R ⊆ Icc (d.δ / 2) σ_R := Icc_subset_Icc hσ.1 le_rfl
    have hσ_lo : -(σ_a' * (N : ℝ) ^ γ) ≤ σ := by
      have h1 : |d.δ / 2| ≤ σ_a' := by
        dsimp [σ_a']
        linarith [le_max_right σ₀_a (|d.δ / 2| + |σ_R| + 1), abs_nonneg σ_R]
      have h2 : σ_a' ≤ σ_a' * (N : ℝ) ^ γ := le_mul_of_one_le_right hσ_a'.le hNγ_ge1
      linarith [neg_abs_le (d.δ / 2), hσ.1]
    have hσ_hi : σ_R ≤ σ_a' * (N : ℝ) ^ γ := by
      have h1 : σ_R ≤ σ_a' := by
        dsimp [σ_a']
        linarith [le_max_right σ₀_a (|d.δ / 2| + |σ_R| + 1), abs_nonneg (d.δ / 2), le_abs_self σ_R]
      exact h1.trans (le_mul_of_one_le_right hσ_a'.le hNγ_ge1)
    have htop_bd := hhor hN (by simpa [mul_assoc] using hT₂_hor) hσ_lo hσ.2 hσ_hi
      (fun x hx ↦ htop_nz x (hsub_int hx)) (hθ_top.mono hsub_int)
    have hbot_bd := hhor hN (by simpa [mul_assoc] using hT₁_hor) hσ_lo hσ.2 hσ_hi
      (fun x hx ↦ hbot_nz x (hsub_int hx)) (hθ_bot.mono hsub_int)
    have hright_bd := hR_arg hN hT₁_TR hT₁₂.le hθ_right
    have hlogT₁_le : Real.log T₁ ≤ Real.log T₂ := Real.log_le_log hT₁_pos hT₁₂.le
    have hT₂_sq : T₂ ≤ (T + U) ^ 2 := by
      have hsq : 2 * (T + U) ≤ (T + U) * (T + U) :=
        mul_le_mul_of_nonneg_right hTU_ge2 (by linarith)
      have h2 : T + U + 1 / 4 ≤ (T + U) ^ 2 := by
        calc T + U + 1 / 4 ≤ 2 * (T + U) := by linarith [hTU_ge2]
          _ ≤ (T + U) * (T + U) := hsq
          _ = (T + U) ^ 2 := (sq (T + U)).symm
      exact hT₂_mem.2.le.trans h2
    have hlogT₂_le : Real.log T₂ ≤ 2 * Real.log (T + U) := by
      calc Real.log T₂ ≤ Real.log ((T + U) ^ 2) := Real.log_le_log hT₂_pos hT₂_sq
        _ = 2 * Real.log (T + U) := by rw [Real.log_pow]; norm_num
    have hNγ_le : (N : ℝ) ^ γ ≤ (N : ℝ) ^ (2 * γ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hpi_bd : Real.pi ≤ (Real.pi / Real.log 2) * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) := by
      have h1 : 1 ≤ (N : ℝ) ^ (2 * γ) := Real.one_le_rpow hN_ge1 (by positivity)
      have h2 : Real.log 2 ≤ Real.log (T + U) := Real.log_le_log zero_lt_two hTU_ge2
      calc Real.pi = (Real.pi / Real.log 2) * (1 * Real.log 2) := by field_simp [hlog2_pos.ne']
        _ ≤ (Real.pi / Real.log 2) * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) := by gcongr
    have hsplit : θ_top σ - θ_bot σ =
        (θ_top σ - θ_top σ_R) + (θ_right T₂ - θ_right T₁) + (θ_bot σ_R - θ_bot σ) := by
      linarith [hbot_r, htop_r]
    have h1 : θ_top σ - θ_top σ_R ≤ 2 * C_h * (N : ℝ) ^ (2 * γ) * Real.log (T + U) := by
      have ha1 := (abs_le.mp htop_bd).1
      have hlogT₂_nn : 0 ≤ Real.log T₂ := Real.log_nonneg (by linarith [hT₂_mem.1, hTU_ge2])
      have ha2 : C_h * (N : ℝ) ^ γ * Real.log T₂ ≤
          C_h * (N : ℝ) ^ (2 * γ) * (2 * Real.log (T + U)) := by gcongr
      linarith
    have h2 : θ_bot σ_R - θ_bot σ ≤ 2 * C_h * (N : ℝ) ^ (2 * γ) * Real.log (T + U) := by
      have hb1 := (abs_le.mp hbot_bd).2
      have hb2 : C_h * (N : ℝ) ^ γ * Real.log T₁ ≤
          C_h * (N : ℝ) ^ (2 * γ) * (2 * Real.log (T + U)) := by
        have h12 : Real.log T₁ ≤ 2 * Real.log (T + U) := hlogT₁_le.trans hlogT₂_le
        have hlogT₁_nn : 0 ≤ Real.log T₁ := Real.log_nonneg (by linarith [hT₁_mem.1])
        gcongr
      linarith
    linarith [hsplit, h1, h2, hright_bd, hpi_bd]
  have hh_int : (∫ σ in (d.δ / 2)..σ_R, θ_top σ - θ_bot σ) ≤
      K_h * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) := by
    have hcont_diff : ContinuousOn (fun σ ↦ θ_top σ - θ_bot σ) (uIcc (d.δ / 2) σ_R) := by
      rw [uIcc_of_le (by linarith)]
      exact hθ_top.1.sub hθ_bot.1
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (hcont_diff.intervalIntegrable (μ := volume)) intervalIntegrable_const hh_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans_eq (by dsimp [K_h]; ring)
  have hcomb : 2 * Real.pi * (ε * (TauCeti.zeroCount (d.h N a) U_uhp S_right : ℝ)) ≤
      K_v * (U * Real.log (N : ℝ)) +
        (K_v / (2 * γ * Real.log 2) + K_h) * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) := by
    have h1 := (mul_le_mul_of_nonneg_left hcount_mul_ε (by positivity)).trans hrect_le
    linarith [hv_int, hh_int]
  have hden_pos : 0 < 2 * Real.pi * ε := by positivity [Real.pi_pos]
  rw [show 2 * Real.pi * (ε * (TauCeti.zeroCount (d.h N a) U_uhp S_right : ℝ)) =
      (2 * Real.pi * ε) * (TauCeti.zeroCount (d.h N a) U_uhp S_right : ℝ) by ring] at hcomb
  calc (TauCeti.zeroCount (d.h N a) U_uhp S_right : ℝ)
      ≤ (K_v * (U * Real.log (N : ℝ)) +
          (K_v / (2 * γ * Real.log 2) + K_h) * ((N : ℝ) ^ (2 * γ) * Real.log (T + U))) /
          (2 * Real.pi * ε) := (le_div_iff₀' hden_pos).mpr hcomb
    _ = C₁ * (U * Real.log (N : ℝ)) / ε + C₂ * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) / ε := by
        dsimp [C₁, C₂]; ring

/-! ### 3. Reflection and Main Cluster Bound (Theorem 1.4 and Remark 1.8) -/

private lemma shift_conj_F_bound (d : GeneralDirichletSeries) (a : ℂ)
    {C_F μ ν : ℝ} (_hC : 0 < C_F) (hμ : 0 < μ) (hν : 0 < ν)
    (hF : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν)) :
    ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖((d.shift a).conj).F N s‖ ≤ (C_F + ‖a‖) * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖((d.shift a).conj).F N ((((d.shift a).conj).δ : ℂ) - s)‖ ≤
        (C_F + ‖a‖) * (N : ℝ) ^ (μ * |s.re| + ν) := by
  intro N hN s
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (μ * |s.re| + ν) := Real.one_le_rpow hN1 (by positivity)
  have hconj_re : (starRingEnd ℂ s).re = s.re := by simp
  have hbd := hF N hN (starRingEnd ℂ s)
  rw [hconj_re] at hbd
  constructor
  · have h1 := (d.shift a).F_conj N (starRingEnd ℂ s)
    rw [Complex.conj_conj, d.shift_F hN] at h1
    rw [h1, Complex.norm_conj]
    calc ‖d.F N (starRingEnd ℂ s) - a‖
        ≤ ‖d.F N (starRingEnd ℂ s)‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) + ‖a‖ * (N : ℝ) ^ (μ * |s.re| + ν) :=
          add_le_add hbd.1 (le_mul_of_one_le_right (norm_nonneg a) hNpow)
      _ = (C_F + ‖a‖) * (N : ℝ) ^ (μ * |s.re| + ν) := by ring
  · have hbar : (((d.shift a).conj).δ : ℂ) - s =
        starRingEnd ℂ ((d.δ : ℂ) - starRingEnd ℂ s) := by
      rw [conj_δ, shift_δ]; simp [map_sub, Complex.conj_ofReal]
    have h1 := (d.shift a).F_conj N ((d.δ : ℂ) - starRingEnd ℂ s)
    rw [← hbar, d.shift_F hN] at h1
    rw [h1, Complex.norm_conj]
    calc ‖d.F N ((d.δ : ℂ) - starRingEnd ℂ s) - a‖
        ≤ ‖d.F N ((d.δ : ℂ) - starRingEnd ℂ s)‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) + ‖a‖ * (N : ℝ) ^ (μ * |s.re| + ν) :=
          add_le_add hbd.2 (le_mul_of_one_le_right (norm_nonneg a) hNpow)
      _ = (C_F + ‖a‖) * (N : ℝ) ^ (μ * |s.re| + ν) := by ring

private lemma h_eq_G_mul_conj_shift_conj_map (d : GeneralDirichletSeries) {N : ℕ} (hN : 1 ≤ N)
    (a : ℂ) {w : ℂ} (hw : w.im ≠ 0) :
    d.h N a w = d.G w *
      starRingEnd ℂ (((d.shift a).conj).h N (-starRingEnd ℂ a) ((d.δ : ℂ) - starRingEnd ℂ w)) := by
  rw [d.h_reflection hN a hw]
  congr 1
  have hbar : starRingEnd ℂ ((d.δ : ℂ) - w) = (d.δ : ℂ) - starRingEnd ℂ w := by
    simp [map_sub, Complex.conj_ofReal]
  have hconj := congrArg (starRingEnd ℂ) ((d.shift a).zetaApprox_conj N ((d.δ : ℂ) - w))
  rw [Complex.conj_conj, hbar] at hconj
  rw [GeneralDirichletSeries.h_def, map_sub, map_neg, Complex.conj_conj, sub_neg_eq_add, hconj]

private lemma analyticOrderNatAt_h_eq_shift_conj (d : GeneralDirichletSeries) {N : ℕ}
    (hN : 1 ≤ N) (a : ℂ) {s : ℂ} (hs : 0 < s.im) :
    analyticOrderNatAt (d.h N a) s =
      analyticOrderNatAt (((d.shift a).conj).h N (-starRingEnd ℂ a))
        ((d.δ : ℂ) - starRingEnd ℂ s) := by
  set d' : GeneralDirichletSeries := (d.shift a).conj
  set a' : ℂ := -starRingEnd ℂ a
  let φ : ℂ → ℂ := fun w ↦ (d.δ : ℂ) - starRingEnd ℂ w
  set s' : ℂ := φ s
  have hs' : 0 < s'.im := by simpa [s', φ] using hs
  have hf_an : AnalyticAt ℂ (d.h N a) s := d.analyticOnNhd_h_upperHalfPlane N a s hs
  have hg_an : AnalyticAt ℂ (d'.h N a') s' := d'.analyticOnNhd_h_upperHalfPlane N a' s' hs'
  have hφ_cont : Continuous φ := continuous_const.sub Complex.continuous_conj
  have hφ_inv : ∀ w : ℂ, φ (φ w) = w := fun w ↦ by simp [φ, map_sub, Complex.conj_ofReal]
  have hU_nhds : {w : ℂ | 0 < w.im} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hs
  have hev_eq : ∀ᶠ w in 𝓝 s, d.h N a w = d.G w * starRingEnd ℂ (d'.h N a' (φ w)) := by
    filter_upwards [hU_nhds] with w hw
    exact d.h_eq_G_mul_conj_shift_conj_map hN a hw.ne'
  have hev_G_ne : ∀ᶠ w in 𝓝 s, d.G w ≠ 0 := by
    filter_upwards [hU_nhds] with w hw
    exact d.G_ne_zero_of_im_ne_zero hw.ne'
  by_cases htop : analyticOrderAt (d.h N a) s = ⊤
  · have hz_s : ∀ᶠ w in 𝓝 s, d.h N a w = 0 := analyticOrderAt_eq_top.mp htop
    have hz_s' : ∀ᶠ z in 𝓝 s', d'.h N a' z = 0 := by
      have htend : Tendsto φ (𝓝 s') (𝓝 s) := by
        simpa [s', hφ_inv s] using (hφ_cont.continuousAt (x := s')).tendsto
      have hz_pre : ∀ᶠ w in 𝓝 s, d'.h N a' (φ w) = 0 := by
        filter_upwards [hz_s, hev_eq, hev_G_ne] with w hw heq hG
        rw [heq] at hw
        have h0 := (mul_eq_zero.mp hw).resolve_left hG
        exact (map_eq_zero (starRingEnd ℂ)).mp h0
      filter_upwards [htend.eventually hz_pre] with z hz
      simpa [hφ_inv z] using hz
    have htop' : analyticOrderAt (d'.h N a') s' = ⊤ := analyticOrderAt_eq_top.mpr hz_s'
    change analyticOrderNatAt (d.h N a) s = analyticOrderNatAt (d'.h N a') s'
    simp only [analyticOrderNatAt, htop, htop', ENat.toNat_top]
  · have htop' : analyticOrderAt (d'.h N a') s' ≠ ⊤ := by
      intro h0
      have hz_s' : ∀ᶠ z in 𝓝 s', d'.h N a' z = 0 := analyticOrderAt_eq_top.mp h0
      have htend : Tendsto φ (𝓝 s) (𝓝 s') := (hφ_cont.continuousAt (x := s)).tendsto
      have hz_s : ∀ᶠ w in 𝓝 s, d.h N a w = 0 := by
        filter_upwards [htend.eventually hz_s', hev_eq] with w hw heq
        rw [heq, hw, map_zero, mul_zero]
      exact htop (analyticOrderAt_eq_top.mpr hz_s)
    set m : ℕ := analyticOrderNatAt (d.h N a) s
    set n : ℕ := analyticOrderNatAt (d'.h N a') s'
    have hm_eq : analyticOrderAt (d.h N a) s = (m : ℕ∞) := (ENat.natCast_toNat htop).symm
    have hn_eq : analyticOrderAt (d'.h N a') s' = (n : ℕ∞) := (ENat.natCast_toNat htop').symm
    have hθ_f : (d.h N a) =Θ[𝓝 s] fun w ↦ (w - s) ^ m :=
      (hf_an.analyticOrderAt_eq_natCast_iff_isTheta).mp hm_eq
    have hθ_g : (d'.h N a') =Θ[𝓝 s'] fun z ↦ (z - s') ^ n :=
      (hg_an.analyticOrderAt_eq_natCast_iff_isTheta).mp hn_eq
    have hθ_g_comp : (fun w ↦ d'.h N a' (φ w)) =Θ[𝓝 s] fun w ↦ (φ w - s') ^ n :=
      hθ_g.comp_tendsto (hφ_cont.continuousAt (x := s)).tendsto
    have hG_cont : ContinuousAt d.G s := (d.analyticAt_G_of_im_ne_zero hs.ne').continuousAt
    have hGs_pos : 0 < ‖d.G s‖ := norm_pos_iff.mpr (d.G_ne_zero_of_im_ne_zero hs.ne')
    have hG_nhds : ∀ᶠ w in 𝓝 s, ‖d.G s‖ / 2 ≤ ‖d.G w‖ ∧ ‖d.G w‖ ≤ 2 * ‖d.G s‖ := by
      have h1 : ∀ᶠ w in 𝓝 s, ‖d.G s‖ / 2 < ‖d.G w‖ :=
        hG_cont.norm.eventually (eventually_gt_nhds (by linarith))
      have h2 : ∀ᶠ w in 𝓝 s, ‖d.G w‖ < 2 * ‖d.G s‖ :=
        hG_cont.norm.eventually (eventually_lt_nhds (by linarith))
      filter_upwards [h1, h2] with w hw1 hw2
      exact ⟨hw1.le, hw2.le⟩
    have hf_to_g : (d.h N a) =O[𝓝 s] fun w ↦ d'.h N a' (φ w) := by
      refine Asymptotics.isBigO_iff.mpr ⟨2 * ‖d.G s‖, ?_⟩
      filter_upwards [hev_eq, hG_nhds] with w heq hG
      rw [heq, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right hG.2 (norm_nonneg _)
    have hg_to_f : (fun w ↦ d'.h N a' (φ w)) =O[𝓝 s] d.h N a := by
      refine Asymptotics.isBigO_iff.mpr ⟨2 / ‖d.G s‖, ?_⟩
      filter_upwards [hev_eq, hG_nhds] with w heq hG
      rw [heq, norm_mul, Complex.norm_conj]
      calc ‖d'.h N a' (φ w)‖
          = (2 / ‖d.G s‖) * ((‖d.G s‖ / 2) * ‖d'.h N a' (φ w)‖) := by
            field_simp [hGs_pos.ne']
        _ ≤ (2 / ‖d.G s‖) * (‖d.G w‖ * ‖d'.h N a' (φ w)‖) := by gcongr; exact hG.1
    have hθ_fg : (d.h N a) =Θ[𝓝 s] fun w ↦ d'.h N a' (φ w) := ⟨hf_to_g, hg_to_f⟩
    have hθ_pow : (fun w ↦ (φ w - s') ^ n) =Θ[𝓝 s] fun w ↦ (w - s) ^ n := by
      rw [← Asymptotics.isTheta_norm_left, ← Asymptotics.isTheta_norm_right]
      refine Filter.EventuallyEq.isTheta (Filter.Eventually.of_forall fun w ↦ ?_)
      have heq : φ w - s' = -(starRingEnd ℂ (w - s)) := by
        dsimp [s', φ]; simp [map_sub]
      dsimp only
      rw [norm_pow, norm_pow, heq, norm_neg, Complex.norm_conj]
    have hθ_mn : (fun w ↦ (w - s) ^ m) =Θ[𝓝 s] fun w ↦ (w - s) ^ n :=
      (hθ_f.symm.trans hθ_fg).trans (hθ_g_comp.trans hθ_pow)
    exact TauCeti.isTheta_pow_sub_pow_sub_iff.mp hθ_mn

private theorem zeroCount_left_strip_eq_right_strip (d : GeneralDirichletSeries)
    {N : ℕ} (hN : 1 ≤ N) (a : ℂ) {ε T U : ℝ} (hT : 0 < T) :
    TauCeti.zeroCount (d.h N a) {w : ℂ | 0 < w.im}
        {s : ℂ | s.re ≤ d.δ / 2 - ε ∧ T < s.im ∧ s.im < T + U} =
      TauCeti.zeroCount (((d.shift a).conj).h N (-starRingEnd ℂ a)) {w : ℂ | 0 < w.im}
        {s : ℂ | ((d.shift a).conj).δ / 2 + ε ≤ s.re ∧ T < s.im ∧ s.im < T + U} := by
  let d' : GeneralDirichletSeries := (d.shift a).conj
  let a' : ℂ := -starRingEnd ℂ a
  let φ : ℂ → ℂ := fun w ↦ (d.δ : ℂ) - starRingEnd ℂ w
  let e : ℂ ≃ ℂ := ⟨φ, φ, fun w ↦ by simp [φ, map_sub, Complex.conj_ofReal],
    fun w ↦ by simp [φ, map_sub, Complex.conj_ofReal]⟩
  let U_uhp : Set ℂ := {w : ℂ | 0 < w.im}
  let S_left : Set ℂ := {s : ℂ | s.re ≤ d.δ / 2 - ε ∧ T < s.im ∧ s.im < T + U}
  let S_right' : Set ℂ := {s : ℂ | d'.δ / 2 + ε ≤ s.re ∧ T < s.im ∧ s.im < T + U}
  have hm : MeromorphicOn (d.h N a) U_uhp := (d.analyticOnNhd_h_upperHalfPlane N a).meromorphicOn
  have hm' : MeromorphicOn (d'.h N a') U_uhp :=
    (d'.analyticOnNhd_h_upperHalfPlane N a').meromorphicOn
  have hd'_δ : d'.δ = d.δ := by simp [d']
  have hmem_iff : ∀ s : ℂ, s ∈ S_left ↔ e s ∈ S_right' := fun s ↦ by
    have hre : (e s).re = d.δ - s.re := by simp [e, φ]
    have him : (e s).im = s.im := by simp [e, φ]
    simp only [S_left, S_right', Set.mem_ofPred_eq, hre, him, hd'_δ]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, h3⟩
  have hterm : ∀ s : ℂ,
      S_left.indicator (fun s ↦ (MeromorphicOn.divisor (d.h N a) U_uhp s).toNat) s =
        S_right'.indicator (fun w ↦ (MeromorphicOn.divisor (d'.h N a') U_uhp w).toNat) (e s) := by
    intro s
    by_cases hs : s ∈ S_left
    · have hs' : e s ∈ S_right' := (hmem_iff s).mp hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
      have hs_uhp : s ∈ U_uhp := by dsimp [U_uhp]; linarith [hs.2.1]
      have hs'_uhp : e s ∈ U_uhp := by dsimp [U_uhp]; linarith [hs'.2.1]
      rw [hm.divisor_eq_analyticOrderNatAt (d.analyticOnNhd_h_upperHalfPlane N a s hs_uhp) hs_uhp,
        hm'.divisor_eq_analyticOrderNatAt
          (d'.analyticOnNhd_h_upperHalfPlane N a' (e s) hs'_uhp) hs'_uhp,
        Int.toNat_natCast, Int.toNat_natCast]
      exact d.analyticOrderNatAt_h_eq_shift_conj hN a hs_uhp
    · have hs' : e s ∉ S_right' := fun h ↦ hs ((hmem_iff s).mpr h)
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
  rw [TauCeti.zeroCount_def, TauCeti.zeroCount_def, finsum_mem_def, finsum_mem_def]
  change (∑ᶠ s : ℂ, S_left.indicator
      (fun z ↦ (MeromorphicOn.divisor (d.h N a) U_uhp z).toNat) s) =
    ∑ᶠ w : ℂ, S_right'.indicator
      (fun z ↦ (MeromorphicOn.divisor (d'.h N a') U_uhp z).toNat) w
  simp_rw [hterm]
  exact finsum_comp_equiv e

/-- Parametric vertical-cluster upper bound on $N_a(T, U) - N_{a,\varepsilon}(T, U)$ given an
explicit polynomial-in-$N$ growth bound for $F_N(s)$ and $F_N(\delta - s)$ with $\mu < 2A\gamma$. -/
theorem exists_cluster_bound_of_F_bound (d : GeneralDirichletSeries)
    {C_F μ ν : ℝ} (hC : 0 < C_F) (hμ : 0 < μ) (hν : 0 < ν)
    (hF : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν))
    {γ : ℝ} (hγ : 0 < γ) (hμγ : μ < 2 * d.A * γ) (a : ℂ) :
    ∃ T_a C₁ C₂ : ℝ, 0 < T_a ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T U ε : ℝ},
        T_a * (N : ℝ) ^ γ ≤ T → 0 ≤ U → 0 < ε →
          ((d.aValueCount N a T U : ℝ) - (d.aValueStripCount N a ε T U : ℝ)) ≤
            C₁ * (U * Real.log (N : ℝ)) / ε +
            C₂ * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) / ε := by
  let d' : GeneralDirichletSeries := (d.shift a).conj
  let a' : ℂ := -starRingEnd ℂ a
  have hC' : 0 < C_F + ‖a‖ := by positivity
  have hF' := d.shift_conj_F_bound a hC hμ hν hF
  have hμγ' : μ < 2 * d'.A * γ := by simpa [d'] using hμγ
  obtain ⟨T_a1, C1_1, C2_1, hT_a1, hC1_1, hC2_1, hbd1⟩ :=
    d.zeroCount_right_strip_le hC hμ hν hF hγ hμγ a
  obtain ⟨T_a2, C1_2, C2_2, hT_a2, hC1_2, hC2_2, hbd2⟩ :=
    d'.zeroCount_right_strip_le hC' hμ hν hF' hγ hμγ' a'
  obtain ⟨T₀, hT₀, hstrip⟩ := d.exists_strip_bounds_of_F_bound hC hμ hν hF hγ hμγ
  obtain ⟨σ₀_a, hσ₀_a, ha_strip⟩ := hstrip a
  let T_a : ℝ := max T₀ (max T_a1 T_a2)
  let C₁ : ℝ := C1_1 + C1_2
  let C₂ : ℝ := C2_1 + C2_2
  refine ⟨T_a, C₁, C₂, lt_of_lt_of_le hT₀ (le_max_left _ _), add_pos hC1_1 hC1_2,
    add_pos hC2_1 hC2_2, fun {N} hN {T U ε} hT hU hε ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNγ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge1 hγ.le
  have hT_T₀ : T₀ ≤ T := by
    have h1 : T₀ ≤ T_a := le_max_left _ _
    have h2 : T_a ≤ T_a * (N : ℝ) ^ γ :=
      le_mul_of_one_le_right (lt_of_lt_of_le hT₀ h1).le hNγ_ge1
    exact h1.trans (h2.trans hT)
  have hT_pos : 0 < T := lt_of_lt_of_le hT₀ hT_T₀
  have hT1 : T_a1 * (N : ℝ) ^ γ ≤ T :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity)).trans hT
  have hT2 : T_a2 * (N : ℝ) ^ γ ≤ T :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity)).trans hT
  let U_uhp : Set ℂ := {s : ℂ | 0 < s.im}
  let S_all : Set ℂ := {s : ℂ | T < s.im ∧ s.im < T + U}
  let S_strip : Set ℂ := {s : ℂ | |s.re - d.δ / 2| < ε ∧ T < s.im ∧ s.im < T + U}
  let S_right : Set ℂ := {s : ℂ | d.δ / 2 + ε ≤ s.re ∧ T < s.im ∧ s.im < T + U}
  let S_left : Set ℂ := {s : ℂ | s.re ≤ d.δ / 2 - ε ∧ T < s.im ∧ s.im < T + U}
  let g : ℂ → ℕ := fun s ↦ (MeromorphicOn.divisor (d.h N a) U_uhp s).toNat
  have hS_strip_sub : S_strip ⊆ S_all := fun _ hs ↦ ⟨hs.2.1, hs.2.2⟩
  have hS_sdiff : S_all \ S_strip = S_right ∪ S_left := by
    ext s
    simp only [Set.mem_sdiff, S_all, S_strip, S_right, S_left, Set.mem_union, Set.mem_ofPred_eq,
      not_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      have habs : ε ≤ |s.re - d.δ / 2| := not_lt.mp fun hlt ↦ hnot hlt h1 h2
      rcases le_abs.mp habs with hr | hl
      · exact Or.inl ⟨by linarith, h1, h2⟩
      · exact Or.inr ⟨by linarith, h1, h2⟩
    · rintro (⟨hr, h1, h2⟩ | ⟨hl, h1, h2⟩)
      · refine ⟨⟨h1, h2⟩, fun habs _ _ ↦ ?_⟩
        linarith [(abs_lt.mp habs).2]
      · refine ⟨⟨h1, h2⟩, fun habs _ _ ↦ ?_⟩
        linarith [(abs_lt.mp habs).1]
  have hdisj : Disjoint S_right S_left := Set.disjoint_left.mpr fun s hr hl ↦ by
    linarith [hr.1, hl.1]
  have hS_all_fin : (S_all ∩ Function.support g).Finite := by
    let r : ℝ := σ₀_a * (N : ℝ) ^ γ
    let K : Set ℂ := Rectangle (((-r : ℝ) : ℂ) + (T : ℂ) * I) ((r : ℂ) + ((T + U : ℝ) : ℂ) * I)
    have hK : IsCompact K := isCompact_uIcc.reProdIm isCompact_uIcc
    have hKU : K ⊆ U_uhp := fun s hs ↦ by
      have him := hs.2
      rw [show (((-r : ℝ) : ℂ) + (T : ℂ) * I).im = T by simp,
        show ((r : ℂ) + ((T + U : ℝ) : ℂ) * I).im = T + U by simp,
        uIcc_of_le (by linarith)] at him
      exact lt_of_lt_of_le hT_pos him.1
    have hfinK : (K ∩ Function.support (MeromorphicOn.divisor (d.h N a) U_uhp)).Finite :=
      MeromorphicOn.divisor_finite_inter_support_of_isCompact hK hKU Subset.rfl
    refine hfinK.subset fun s ⟨hsS, hsg⟩ ↦ ?_
    have hz : d.h N a s = 0 := d.eq_zero_of_divisor_toNat_ne_zero N a (lt_trans hT_pos hsS.1) hsg
    have hre : |s.re| < r := (ha_strip hN s (hT_T₀.trans hsS.1.le)).2.2 hz
    have hr_nn : 0 ≤ r := by positivity
    refine ⟨⟨?_, ?_⟩, fun hdiv0 ↦ hsg (by simp [g, hdiv0])⟩
    · rw [show (((-r : ℝ) : ℂ) + (T : ℂ) * I).re = -r by simp,
        show ((r : ℂ) + ((T + U : ℝ) : ℂ) * I).re = r by simp,
        uIcc_of_le (by linarith : -r ≤ r)]
      exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩
    · rw [show (((-r : ℝ) : ℂ) + (T : ℂ) * I).im = T by simp,
        show ((r : ℂ) + ((T + U : ℝ) : ℂ) * I).im = T + U by simp,
        uIcc_of_le (by linarith)]
      exact ⟨hsS.1.le, hsS.2.le⟩
  have hS_right_fin : (S_right ∩ Function.support g).Finite :=
    hS_all_fin.subset fun _ hs ↦ ⟨⟨hs.1.2.1, hs.1.2.2⟩, hs.2⟩
  have hS_left_fin : (S_left ∩ Function.support g).Finite :=
    hS_all_fin.subset fun _ hs ↦ ⟨⟨hs.1.2.1, hs.1.2.2⟩, hs.2⟩
  have hadd := TauCeti.zeroCount_add_sdiff hS_strip_sub hS_all_fin
  rw [hS_sdiff, TauCeti.zeroCount_union hdisj hS_right_fin hS_left_fin] at hadd
  have hdiff_eq : (d.aValueCount N a T U : ℝ) - (d.aValueStripCount N a ε T U : ℝ) =
      (TauCeti.zeroCount (d.h N a) U_uhp S_right : ℝ) +
        (TauCeti.zeroCount (d.h N a) U_uhp S_left : ℝ) := by
    rw [d.aValueCount_def, d.aValueStripCount_def]
    have hadd_real : (TauCeti.zeroCount (d.h N a) U_uhp S_strip : ℝ) +
        ((TauCeti.zeroCount (d.h N a) U_uhp S_right : ℝ) +
          (TauCeti.zeroCount (d.h N a) U_uhp S_left : ℝ)) =
        (TauCeti.zeroCount (d.h N a) U_uhp S_all : ℝ) := by exact_mod_cast hadd
    linarith
  have hright_le := hbd1 hN hT1 hU hε
  have hleft_le : (TauCeti.zeroCount (d.h N a) U_uhp S_left : ℝ) ≤
      C1_2 * (U * Real.log (N : ℝ)) / ε +
        C2_2 * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) / ε := by
    have heq := d.zeroCount_left_strip_eq_right_strip hN1 a hT_pos (ε := ε) (U := U)
    dsimp [U_uhp, S_left]
    rw [heq]
    exact hbd2 hN hT2 hU hε
  rw [hdiff_eq]
  calc (TauCeti.zeroCount (d.h N a) U_uhp S_right : ℝ) +
        (TauCeti.zeroCount (d.h N a) U_uhp S_left : ℝ)
      ≤ (C1_1 * (U * Real.log (N : ℝ)) / ε +
          C2_1 * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) / ε) +
        (C1_2 * (U * Real.log (N : ℝ)) / ε +
          C2_2 * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) / ε) := add_le_add hright_le hleft_le
    _ = C₁ * (U * Real.log (N : ℝ)) / ε + C₂ * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) / ε := by
        dsimp [C₁, C₂]; ring

/-- Vertical-cluster upper bound on $N_a(T, U) - N_{a,\varepsilon}(T, U)$ for any general
Dirichlet series: there exist $T_a, \gamma, C_1, C_2 > 0$ such that for all $N \ge 2$,
$T \ge T_a N^\gamma$, $U \ge 0$, and $\varepsilon > 0$,
$N_a(T, U) - N_{a,\varepsilon}(T, U) \le C_1 \frac{U \log N}{\varepsilon} +
C_2 \frac{N^{2\gamma} \log(T + U)}{\varepsilon}$. -/
theorem aValue_cluster_bound (d : GeneralDirichletSeries) (a : ℂ) :
    ∃ T_a γ C₁ C₂ : ℝ, 0 < T_a ∧ 0 < γ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T U ε : ℝ},
        T_a * (N : ℝ) ^ γ ≤ T → 0 ≤ U → 0 < ε →
          ((d.aValueCount N a T U : ℝ) - (d.aValueStripCount N a ε T U : ℝ)) ≤
            C₁ * (U * Real.log (N : ℝ)) / ε +
            C₂ * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) / ε := by
  obtain ⟨C_F, μ, ν, hC, hμ, hν, hF⟩ := d.exists_norm_F_rpow_bound
  set γ : ℝ := (μ + 1) / (2 * d.A)
  have hA_pos : 0 < d.A := d.A_pos
  have hγ : 0 < γ := div_pos (by positivity) (by positivity)
  have hμγ : μ < 2 * d.A * γ := by
    dsimp [γ]
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨T_a, C₁, C₂, hT_a, hC₁, hC₂, hbd⟩ :=
    d.exists_cluster_bound_of_F_bound hC hμ hν hF hγ hμγ a
  exact ⟨T_a, γ, C₁, C₂, hT_a, hγ, hC₁, hC₂, hbd⟩

end GeneralDirichletSeries

/-- Specialization of the vertical-cluster bound to `riemannZetaSeries` ($\tilde{Z}_N(s)$) for
every exponent $\gamma > 1$. -/
theorem riemannZetaSeries_cluster_of_one_lt_gamma {γ : ℝ} (hγ : 1 < γ) (a : ℂ) :
    ∃ T_a C₁ C₂ : ℝ, 0 < T_a ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T U ε : ℝ},
        T_a * (N : ℝ) ^ γ ≤ T → 0 ≤ U → 0 < ε →
          ((riemannZetaSeries.aValueCount N a T U : ℝ) -
            (riemannZetaSeries.aValueStripCount N a ε T U : ℝ)) ≤
            C₁ * (U * Real.log (N : ℝ)) / ε +
            C₂ * ((N : ℝ) ^ (2 * γ) * Real.log (T + U)) / ε := by
  refine riemannZetaSeries.exists_cluster_bound_of_F_bound (C_F := 1) (μ := 1) (ν := 2)
    zero_lt_one zero_lt_one zero_lt_two (fun N hN s ↦ ?_) (zero_lt_one.trans hγ)
    (by simp [riemannZetaSeries_A, hγ]) a
  obtain ⟨h1, h2⟩ := riemannZetaSeries_norm_F_le hN s
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · simpa [one_mul] using h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  · simpa [riemannZetaSeries_δ, one_mul] using h2

end Papers.arxiv_2411_08364

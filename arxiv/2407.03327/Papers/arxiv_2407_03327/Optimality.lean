module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import Papers.arxiv_2407_03327.EstimateC
public import Papers.arxiv_2407_03327.MinimalRadius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Section 4: Sharp Minimal-Radius Optimality Theorems, Non-Vacuity Witnesses, and Case-1 Errata

Completes Section 4 of `arXiv:2407.03327v1` in Lean with standard axioms:
1. Algebraic threshold equivalence `rpow_neg_inv_le_nat_iff` and the shared information-parameter
   bridge `infoParam_optimality_bridge`.
2. Sharp two-sided minimal-radius power-scale optimality theorems in both metrics, together with
   explicit realization by the hyperbolic-cross truncation method $\mathcal{D}_n^{(r,r)}$:
   * `minimalRadiusC_sharp_order` (Theorem 4.2 / `\label{Th5.2}`).
   * `minimalRadiusL2_sharp_order` (Theorem 4.4 / `\label{Th5.5}`).
3. Concrete joint non-vacuity witnesses for `Th1`, `Th2`, `Th5.2`, and `Th5.5` with nontrivial
   functions, nontrivial $\delta$-perturbations, and strictly positive finite minimal radii.
4. Rigorous Case-1 counterexamples (`th5_1_counterexample_without_r_le_N` and
   `th5_4_counterexample_without_r_le_N`) proving that Theorems 4.1 and
   4.3 fail when the natural asymptotic hypothesis $r \le N$ is omitted.

## Main declarations

* `Papers.arxiv_2407_03327.rpow_neg_inv_le_nat_iff`,
  `Papers.arxiv_2407_03327.exists_nat_in_hcInfoParam_window`,
  `Papers.arxiv_2407_03327.infoParam_optimality_bridge`.
* `Papers.arxiv_2407_03327.minimalRadiusC_sharp_order` (`Th5.2`),
  `Papers.arxiv_2407_03327.minimalRadiusL2_sharp_order` (`Th5.5`).
* `Papers.arxiv_2407_03327.hc_accuracy_L2_witness`,
  `Papers.arxiv_2407_03327.hc_accuracy_C_witness`,
  `Papers.arxiv_2407_03327.minimalRadiusC_sharp_order_witness`,
  `Papers.arxiv_2407_03327.minimalRadiusL2_sharp_order_witness`.
* `Papers.arxiv_2407_03327.th5_1_counterexample_without_r_le_N`,
  `Papers.arxiv_2407_03327.th5_4_counterexample_without_r_le_N`.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex` (`arXiv:2407.03327v1`), Section 4:
  - Theorem 4.1 threshold condition & repair: `rpow_neg_inv_le_nat_iff`,
    `th5_1_counterexample_without_r_le_N`.
  - Theorem 4.2: `minimalRadiusC_sharp_order`.
  - Theorem 4.3 threshold condition & repair: `rpow_neg_inv_le_nat_iff`,
    `th5_4_counterexample_without_r_le_N`.
  - Theorem 4.4: `minimalRadiusL2_sharp_order`.

## Formalization Notes

* Case-1 discrepancy on Theorems 4.1 and 4.3: both stated bounds
  fail without the implicit asymptotic assumption `r ≤ N` (verified here at `r = 8, N = 1, s = 1,
  μ = 150, p = ⊤, δ = 1/2`), and hold sharply under `r ≤ N`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Papers.arxiv_2407_03327

/-! ### 1. Threshold Equivalence, Information-Parameter Window, and Optimality Bridge -/

/-- Equivalence between the negative-power lower-bound threshold
$N \ge (r^\mu \delta / \widetilde{c})^{-1/(\mu + 1/s - 1/p)}$ of Theorems 4.1
and 4.3 and its direct algebraic form
$\widetilde{c}\, r^{-\mu} N^{-\mu - 1/s + 1/p} \le \delta$. -/
theorem rpow_neg_inv_le_nat_iff {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) {s μ : ℝ}
    (p : ℝ≥0∞) (hΔ : 0 < μ + 1 / s - invExp p) {δ : ℝ} (hδ0 : 0 < δ) :
    ((r : ℝ) ^ μ * δ / constTilde s μ) ^ (-(1 / (μ + 1 / s - invExp p))) ≤ (N : ℝ) ↔
      constTilde s μ * (r : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ - 1 / s + invExp p) ≤ δ := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htp : 0 < constTilde s μ := constTilde_pos s μ
  set D : ℝ := μ + 1 / s - invExp p
  set X : ℝ := (r : ℝ) ^ μ * δ / constTilde s μ
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hND_pos : 0 < (N : ℝ) ^ D := Real.rpow_pos_of_pos hNpos D
  have hX_inv : (X ^ (-(1 / D))) ^ D = X⁻¹ := by
    rw [← Real.rpow_mul hXpos.le, neg_mul, one_div_mul_cancel hΔ.ne', Real.rpow_neg_one]
  have hN_inv : ((N : ℝ) ^ D)⁻¹ = (N : ℝ) ^ (-μ - 1 / s + invExp p) := by
    rw [← Real.rpow_neg hNpos.le]; congr 1; dsimp [D]; ring
  have hcr_pos : 0 < constTilde s μ * (r : ℝ) ^ (-μ) := by positivity
  have hX_div : X = δ / (constTilde s μ * (r : ℝ) ^ (-μ)) := by
    dsimp [X]
    rw [Real.rpow_neg hrpos.le]
    field_simp [htp.ne', (Real.rpow_pos_of_pos hrpos μ).ne']
  constructor
  · intro hle
    have hp1 : X⁻¹ ≤ (N : ℝ) ^ D := by
      have hpow := Real.rpow_le_rpow (by positivity) hle hΔ.le
      rwa [hX_inv] at hpow
    have hp2 : (N : ℝ) ^ (-μ - 1 / s + invExp p) ≤ X := by
      rw [← hN_inv]
      exact (inv_le_comm₀ hXpos hND_pos).mp hp1
    rw [hX_div, le_div_iff₀ hcr_pos] at hp2
    linarith
  · intro hle
    have hp2 : (N : ℝ) ^ (-μ - 1 / s + invExp p) ≤ X := by
      rw [hX_div, le_div_iff₀ hcr_pos]
      linarith
    have hp1 : X⁻¹ ≤ (N : ℝ) ^ D := by
      rw [← hN_inv] at hp2
      exact (inv_le_comm₀ hXpos hND_pos).mpr hp2
    have hpow := Real.rpow_le_rpow (inv_pos.mpr hXpos).le hp1 (one_div_pos.mpr hΔ).le
    have hX_lhs : (X⁻¹) ^ (1 / D) = X ^ (-(1 / D)) := by
      rw [← Real.rpow_neg_one X, ← Real.rpow_mul hXpos.le, neg_one_mul]
    have hN_rhs : ((N : ℝ) ^ D) ^ (1 / D) = (N : ℝ) := by
      rw [← Real.rpow_mul hNpos.le, mul_one_div_cancel hΔ.ne', Real.rpow_one]
    rwa [hX_lhs, hN_rhs] at hpow

/-- Existence of an integer information cardinality `N ≥ max 2 r` inside any prescribed asymptotic
window $c_1 N_*(\delta) \le N \le c_2 N_*(\delta)$ ($0 < c_1 < c_2$) for sufficiently small
$\delta > 0$. -/
theorem exists_nat_in_hcInfoParam_window (r : ℕ) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s) (p : ℝ≥0∞)
    (hΔ : 0 < μ - invExp p + 1 / s) (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) :
    ∃ δ₀ ∈ Set.Ioc 0 (Real.exp (-2)), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ N : ℕ, max 2 r ≤ N ∧ c₁ * hcInfoParam s μ p δ ≤ (N : ℝ) ∧
        (N : ℝ) ≤ c₂ * hcInfoParam s μ p δ := by
  set Δ : ℝ := μ - invExp p + 1 / s
  set M : ℕ := max 2 r
  set T : ℝ := max 1 (max ((M : ℝ) / c₁) (1 / (c₂ - c₁)))
  set L₀ : ℝ := max 2 (4 * T ^ Δ)
  have hL₀2 : 2 ≤ L₀ := le_max_left 2 _
  have hδ₀_mem : Real.exp (-L₀) ∈ Set.Ioc 0 (Real.exp (-2)) :=
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith)⟩
  refine ⟨Real.exp (-L₀), hδ₀_mem, fun {δ} hδ0 hδle ↦ ?_⟩
  have hδe : δ ≤ Real.exp (-2) := hδle.trans hδ₀_mem.2
  have hδ1 : δ < 1 := hδe.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hL_ge : L₀ ≤ Real.log (1 / δ) := le_log_one_div_of_le_exp_neg hδ0 hδle
  have hlog2 : 2 ≤ Real.log (1 / δ) := hL₀2.trans hL_ge
  have hT_pos : 0 < T := by positivity
  have hinfo_ge_T : T ≤ hcInfoParam s μ p δ := by
    have hL4 : T ^ Δ ≤ Real.log (1 / δ) / 4 := by
      have := (le_max_right 2 (4 * T ^ Δ)).trans hL_ge
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hL4 (one_div_nonneg.mpr hΔ.le)
    rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hΔ.ne', Real.rpow_one] at hrpow
    have hopt := hrpow.trans (hcOptParam_ge_log_div_four_rpow hs p hΔ hδ0 hδe)
    rw [← hcOptParam_mul_log_eq_hcInfoParam hδ0 hδ1 hΔ.ne']
    nlinarith [hcOptParam_pos (s := s) (μ := μ) p hδ0 hδ1]
  have hM_le : (M : ℝ) ≤ c₁ * hcInfoParam s μ p δ := by
    have hMT : (M : ℝ) / c₁ ≤ T := (le_max_left _ _).trans (le_max_right 1 _)
    have := mul_le_mul_of_nonneg_left (hMT.trans hinfo_ge_T) hc₁.le
    rwa [mul_div_cancel₀ _ hc₁.ne'] at this
  have hgap_le : 1 ≤ (c₂ - c₁) * hcInfoParam s μ p δ := by
    have hgap : 1 / (c₂ - c₁) ≤ T := (le_max_right _ _).trans (le_max_right 1 _)
    have hsub : 0 < c₂ - c₁ := sub_pos.mpr hc₂
    have := mul_le_mul_of_nonneg_left (hgap.trans hinfo_ge_T) hsub.le
    rwa [mul_one_div_cancel hsub.ne'] at this
  refine ⟨Nat.ceil (c₁ * hcInfoParam s μ p δ), ?_, Nat.le_ceil _, ?_⟩
  · exact_mod_cast hM_le.trans (Nat.le_ceil _)
  · have hceil_lt : (Nat.ceil (c₁ * hcInfoParam s μ p δ) : ℝ) < c₁ * hcInfoParam s μ p δ + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hc₁.le (hcInfoParam_pos p hδ0 hδ1).le)
    linarith

/-- Shared bridge for Section 4 optimality theorems (`Th5.2` and `Th5.5`): for sufficiently small
$\delta > 0$, any $N \in [c_1 N_*(\delta), c_2 N_*(\delta)]$ satisfies $r \le N$, $2 \le N$, the
lower-bound threshold condition of Theorems 4.1/4.3, and the two-sided $N$ vs. $\delta$ scale
conversion bounds for arbitrary exponents `E₁ > 0` and `L₁ ≥ 0`. -/
theorem infoParam_optimality_bridge {r : ℕ} (hr : 1 ≤ r) {s μ E₁ L₁ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hE₁ : 0 < E₁)
    (hL₁ : 0 ≤ L₁) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ ∈ Set.Ioc 0 (Real.exp (-2)), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {N : ℕ},
      c₁ * hcInfoParam s μ p δ ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * hcInfoParam s μ p δ →
        r ≤ N ∧ 2 ≤ N ∧
        constTilde s μ * (r : ℝ) ^ (-μ) *
          (N : ℝ) ^ (-μ - 1 / s + (if p = ⊤ then 0 else 1 / p.toReal)) ≤ δ ∧
        c₂ ^ (-E₁) * (δ * Real.log (1 / δ) ^ (-μ)) ^
            (E₁ / (μ - invExp p + 1 / s)) ≤ (N : ℝ) ^ (-E₁) ∧
        (δ * Real.log (1 / δ) ^ (1 / s - invExp p)) ^ (E₁ / (μ - invExp p + 1 / s)) *
            Real.log (1 / δ) ^ L₁ ≤
          (c₂ ^ E₁ * (4 * (μ - invExp p + 1 / s)) ^ (E₁ + L₁)) *
            (N : ℝ) ^ (-E₁) * Real.log (N : ℝ) ^ (E₁ + L₁) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hμ1 : 1 < μ := by linarith
  set Δ : ℝ := μ - invExp p + 1 / s
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith [invExp_le_one hp]
  set M : ℕ := max 2 r
  set T : ℝ := max 1 ((M : ℝ) / c₁)
  set M₀ : ℝ := constTilde s μ * (r : ℝ) ^ (-μ) * c₁ ^ (-Δ)
  set L₀ : ℝ := max 2 (max (4 * T ^ Δ) (max (4 * Δ * max 0 (-Real.log c₁)) M₀))
  have hL₀2 : 2 ≤ L₀ := le_max_left 2 _
  have hδ₀_mem : Real.exp (-L₀) ∈ Set.Ioc 0 (Real.exp (-2)) :=
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith)⟩
  refine ⟨Real.exp (-L₀), hδ₀_mem, fun {δ} hδ0 hδle {N} hNc₁ hNc₂ ↦ ?_⟩
  have hδe : δ ≤ Real.exp (-2) := hδle.trans hδ₀_mem.2
  have hδ1 : δ < 1 := hδe.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  set L : ℝ := Real.log (1 / δ)
  have hL_ge : L₀ ≤ L := le_log_one_div_of_le_exp_neg hδ0 hδle
  have hL2 : 2 ≤ L := hL₀2.trans hL_ge
  have hLpos : 0 < L := by linarith
  have hT_pos : 0 < T := by positivity
  have hinfo_ge_T : T ≤ hcInfoParam s μ p δ := by
    have hL4 : T ^ Δ ≤ L / 4 := by
      have := ((le_max_left _ _).trans (le_max_right 2 _)).trans hL_ge
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hL4 (one_div_nonneg.mpr hΔ.le)
    rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hΔ.ne', Real.rpow_one] at hrpow
    have hopt := hrpow.trans (hcOptParam_ge_log_div_four_rpow hs p hΔ hδ0 hδe)
    rw [← hcOptParam_mul_log_eq_hcInfoParam hδ0 hδ1 hΔ.ne']
    nlinarith [hcOptParam_pos (s := s) (μ := μ) p hδ0 hδ1]
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by
    have hMT : (M : ℝ) / c₁ ≤ T := le_max_right 1 _
    have hmul := mul_le_mul_of_nonneg_left (hMT.trans hinfo_ge_T) hc₁.le
    rw [mul_div_cancel₀ _ hc₁.ne'] at hmul
    exact hmul.trans hNc₁
  have hMN : M ≤ N := by exact_mod_cast hM_le_N
  have hrN : r ≤ N := (le_max_right 2 r).trans hMN
  have h2N : 2 ≤ N := (le_max_left 2 r).trans hMN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hinfo_pos : 0 < hcInfoParam s μ p δ := hcInfoParam_pos p hδ0 hδ1
  have hopt_pos : 0 < hcOptParam s μ p δ := hcOptParam_pos p hδ0 hδ1
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  have hδL_pos : 0 < δ * L ^ (-μ) := mul_pos hδ0 (Real.rpow_pos_of_pos hLpos _)
  have hinfo_inv : hcInfoParam s μ p δ = (δ * L ^ (-μ)) ^ (-(1 / Δ)) := by
    rw [hcInfoParam_def, Real.rpow_neg hδL_pos.le, ← Real.inv_rpow hδL_pos.le]
    congr 1
    rw [mul_inv, Real.rpow_neg hLpos.le, inv_inv]
  have hinfo_pow_neg_Δ : hcInfoParam s μ p δ ^ (-Δ) = δ * L ^ (-μ) := by
    rw [hinfo_inv, ← Real.rpow_mul hδL_pos.le, neg_mul_neg, one_div_mul_cancel hΔ.ne',
      Real.rpow_one]
  have hinfo_pow_neg_E : hcInfoParam s μ p δ ^ (-E₁) = (δ * L ^ (-μ)) ^ (E₁ / Δ) := by
    rw [hinfo_inv, ← Real.rpow_mul hδL_pos.le]
    congr 1; ring
  have hN_cond : constTilde s μ * (r : ℝ) ^ (-μ) *
      (N : ℝ) ^ (-μ - 1 / s + (if p = ⊤ then 0 else 1 / p.toReal)) ≤ δ := by
    rw [← invExp_def, show -μ - 1 / s + invExp p = -Δ by dsimp [Δ]; ring]
    have hNr : (N : ℝ) ^ (-Δ) ≤ (c₁ * hcInfoParam s μ p δ) ^ (-Δ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hinfo_pos) hNc₁ (by linarith)
    rw [Real.mul_rpow hc₁.le hinfo_pos.le, hinfo_pow_neg_Δ] at hNr
    have hM₀_le : M₀ ≤ L ^ μ := by
      have hM₀L : M₀ ≤ L := ((le_max_right _ _).trans (le_max_right _ _) |>.trans
        (le_max_right 2 _)).trans hL_ge
      have hL1_le : L ≤ L ^ μ := by
        conv_lhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hμ1.le
      exact hM₀L.trans hL1_le
    calc constTilde s μ * (r : ℝ) ^ (-μ) * (N : ℝ) ^ (-Δ)
        ≤ constTilde s μ * (r : ℝ) ^ (-μ) * (c₁ ^ (-Δ) * (δ * L ^ (-μ))) :=
          mul_le_mul_of_nonneg_left hNr (by have := constTilde_pos s μ; positivity)
      _ = M₀ * (δ * L ^ (-μ)) := by dsimp [M₀]; ring
      _ ≤ L ^ μ * (δ * L ^ (-μ)) :=
          mul_le_mul_of_nonneg_right hM₀_le hδL_pos.le
      _ = δ * (L ^ μ * L ^ (-μ)) := by ring
      _ = δ := by rw [← Real.rpow_add hLpos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hδ_lo : c₂ ^ (-E₁) * (δ * L ^ (-μ)) ^ (E₁ / Δ) ≤ (N : ℝ) ^ (-E₁) := by
    have hNr : (c₂ * hcInfoParam s μ p δ) ^ (-E₁) ≤ (N : ℝ) ^ (-E₁) :=
      Real.rpow_le_rpow_of_nonpos hNpos hNc₂ (by linarith)
    rwa [Real.mul_rpow hc₂_pos.le hinfo_pos.le, hinfo_pow_neg_E] at hNr
  have hN_hi : (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁ ≤
      (c₂ ^ E₁ * (4 * Δ) ^ (E₁ + L₁)) * (N : ℝ) ^ (-E₁) * Real.log (N : ℝ) ^ (E₁ + L₁) := by
    have hbase_eq : δ * L ^ (1 / s - invExp p) = (δ * L ^ (-μ)) * L ^ Δ := by
      rw [mul_assoc, ← Real.rpow_add hLpos]
      congr 2; dsimp [Δ]; ring
    have hLΔ_pow : (L ^ Δ) ^ (E₁ / Δ) = L ^ E₁ := by
      rw [← Real.rpow_mul hLpos.le, mul_div_cancel₀ _ hΔ.ne']
    have hrate_eq : (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁ =
        hcInfoParam s μ p δ ^ (-E₁) * L ^ (E₁ + L₁) := by
      rw [hbase_eq, Real.mul_rpow hδL_pos.le (Real.rpow_nonneg hLpos.le _), hLΔ_pow,
        ← hinfo_pow_neg_E, mul_assoc, ← Real.rpow_add hLpos]
    have hinfo_le_N : hcInfoParam s μ p δ ^ (-E₁) ≤ c₂ ^ E₁ * (N : ℝ) ^ (-E₁) := by
      have hmul := mul_le_mul_of_nonneg_left hδ_lo (Real.rpow_nonneg hc₂_pos.le E₁)
      rw [← mul_assoc, ← Real.rpow_add hc₂_pos, add_neg_cancel, Real.rpow_zero, one_mul,
        ← hinfo_pow_neg_E] at hmul
      exact hmul
    have hL_le_logN : L ≤ (4 * Δ) * Real.log (N : ℝ) := by
      have hlog1 : Real.log c₁ + Real.log (hcOptParam s μ p δ * L) ≤ Real.log (N : ℝ) := by
        rw [← Real.log_mul hc₁.ne' (mul_pos hopt_pos hLpos).ne',
          hcOptParam_mul_log_eq_hcInfoParam hδ0 hδ1 hΔ.ne']
        exact Real.log_le_log (mul_pos hc₁ hinfo_pos) hNc₁
      rw [Real.log_mul hopt_pos.ne' hLpos.ne'] at hlog1
      have hlog_opt := log_hcOptParam_ge hs p hΔ hδ0 hδe
      have hlogL_nn : 0 ≤ Real.log L := (Real.log_pos (by linarith)).le
      have hneg_logc : -Real.log c₁ ≤ L / (4 * Δ) := by
        have h4 : 4 * Δ * max 0 (-Real.log c₁) ≤ L :=
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right 2 _)).trans hL_ge
        exact (le_max_right 0 (-Real.log c₁)).trans
          ((le_div_iff₀ (by positivity)).mpr (by linarith))
      have hsum_log : (1 / (4 * Δ)) * L ≤ Real.log (N : ℝ) := by
        have hhalf : (1 / (4 * Δ)) * L = (1 / (2 * Δ)) * L - L / (4 * Δ) := by
          field_simp [hΔ.ne']; ring
        linarith
      have h4pos : 0 < 4 * Δ := by positivity
      exact (mul_le_mul_of_nonneg_left hsum_log h4pos.le).trans_eq' (by field_simp [h4pos.ne'])
    have hLpow : L ^ (E₁ + L₁) ≤ (4 * Δ) ^ (E₁ + L₁) * Real.log (N : ℝ) ^ (E₁ + L₁) := by
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      rw [← Real.mul_rpow (by positivity) hlogN_nn]
      exact Real.rpow_le_rpow hLpos.le hL_le_logN (by linarith)
    calc (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁
        = hcInfoParam s μ p δ ^ (-E₁) * L ^ (E₁ + L₁) := hrate_eq
      _ ≤ (c₂ ^ E₁ * (N : ℝ) ^ (-E₁)) * ((4 * Δ) ^ (E₁ + L₁) * Real.log (N : ℝ) ^ (E₁ + L₁)) :=
          mul_le_mul hinfo_le_N hLpow (by positivity) (by positivity)
      _ = (c₂ ^ E₁ * (4 * Δ) ^ (E₁ + L₁)) * (N : ℝ) ^ (-E₁) * Real.log (N : ℝ) ^ (E₁ + L₁) := by
          ring
  exact ⟨hrN, h2N, hN_cond, hδ_lo, hN_hi⟩

/-! ### 2. Sharp Power-Scale Optimality Theorems (`Th5.2` and `Th5.5`) -/

/-- **Theorem 4.2**: Sharp order estimates (in the power scale) for the minimal
radius of Galerkin information in the uniform metric $C(Q)$:
for $1 \le r$, $1 \le s < \infty$, $\mu > 2r - 1/s + 3/2$, $1 \le p \le \infty$, and
$N \asymp \bigl(\delta^{-1} \ln^\mu(1/\delta)\bigr)^{1/(\mu - 1/p + 1/s)}$,
$$N^{-\mu + 2r - 1/s + 3/2} \preceq R_{N,\delta}^{(r,r)}(L^\mu_{s,2}, C, \ell_p) \preceq
  N^{-\mu + 2r - 1/s + 3/2} \ln^{\mu - 2r + 1/2} N$$
and
$$\bigl(\delta \ln^{-\mu}(1/\delta)\bigr)^{\frac{\mu - 2r + 1/s - 3/2}{\mu - 1/p + 1/s}} \preceq
  R_{N,\delta}^{(r,r)}(L^\mu_{s,2}, C, \ell_p) \preceq
  \bigl(\delta \ln^{1/s - 1/p}(1/\delta)\bigr)^{\frac{\mu - 2r + 1/s - 3/2}{\mu - 1/p + 1/s}}
    \ln^{2 - 1/s}(1/\delta),$$
with the upper bound realized by the hyperbolic-cross truncation method $\mathcal{D}_n^{(r,r)}$
(`truncationAlgoC r (hyperbolicCross r n)`) at
$n \asymp \bigl(\delta^{-1} \ln^{1/p - 1/s}(1/\delta)\bigr)^{1/(\mu - 1/p + 1/s)}$. -/
theorem minimalRadiusC_sharp_order {r : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ ∈ Set.Ioc 0 (Real.exp (-2)), ∃ A₁ A₂ B₁ B₂ κ₁ κ₂ : ℝ,
      0 < A₁ ∧ 0 < A₂ ∧ 0 < B₁ ∧ 0 < B₂ ∧ 0 < κ₁ ∧ κ₁ < κ₂ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {N : ℕ},
        c₁ * hcInfoParam s μ p δ ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * hcInfoParam s μ p δ →
        2 ≤ N ∧
        ENNReal.ofReal (A₁ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2)) ≤
          minimalRadiusC r N s μ p δ ∧
        minimalRadiusC r N s μ p δ ≤
          ENNReal.ofReal (A₂ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) *
            Real.log (N : ℝ) ^ (μ - 2 * (r : ℝ) + 1 / 2)) ∧
        ENNReal.ofReal (B₁ * (δ * Real.log (1 / δ) ^ (-μ)) ^
            ((μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s))) ≤
          minimalRadiusC r N s μ p δ ∧
        minimalRadiusC r N s μ p δ ≤ ENNReal.ofReal (B₂ * hcErrorRateC r s μ p δ) ∧
        ∃ n : ℕ, 4 * r ^ 2 ≤ n ∧
          κ₁ * hcOptParam s μ p δ ≤ (n : ℝ) ∧ (n : ℝ) ≤ κ₂ * hcOptParam s μ p δ ∧
          (hyperbolicCross r n).card ≤ N ∧
          algoErrorC r s μ p δ (hyperbolicCross r n)
              (truncationAlgoC r (hyperbolicCross r n)) ≤
            ENNReal.ofReal (B₂ * hcErrorRateC r s μ p δ) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  set E₁ : ℝ := μ - 2 * (r : ℝ) + 1 / s - 3 / 2
  set L₁ : ℝ := 2 - 1 / s
  set Δ : ℝ := μ - invExp p + 1 / s
  have hE₁ : 0 < E₁ := by dsimp [E₁]; linarith
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; linarith
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith [invExp_le_one hp]
  have hμL2 : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ := by linarith
  obtain ⟨δ₁, hδ₁, hbridge⟩ := infoParam_optimality_bridge hr hs hμL2 hp hE₁ hL₁ hc₁ hc₂
  obtain ⟨δ₂, hδ₂, κ₁, κ₂, hκ₁, hκlt, hcard⟩ :=
    exists_hc_param_card_le hr hs hμL2 p hp hc₁
  obtain ⟨B₂, hB₂, hacc⟩ := hc_accuracy_C hr hs hμ hp hκ₁ hκlt.le
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set A₁ : ℝ := constLine r s μ / 2
  set B₁ : ℝ := A₁ * c₂ ^ (-E₁)
  set A₂ : ℝ := B₂ * (c₂ ^ E₁ * (4 * Δ) ^ (E₁ + L₁))
  have hA₁ : 0 < A₁ := half_pos (constLine_pos hr s μ)
  have hB₁ : 0 < B₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  refine ⟨min δ₁ δ₂, ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans hδ₁.2⟩,
    A₁, A₂, B₁, B₂, κ₁, κ₂, hA₁, hA₂, hB₁, hB₂, hκ₁, hκlt,
    fun {δ} hδ0 hδle {N} hNc₁ hNc₂ ↦ ?_⟩
  obtain ⟨hrN, h2N, hNcond, hδ_lo, hN_hi⟩ :=
    hbridge hδ0 (hδle.trans (min_le_left _ _)) hNc₁ hNc₂
  obtain ⟨n, hnM, hnκ₁, hnκ₂, hncard⟩ :=
    hcard hδ0 (hδle.trans (min_le_right _ _)) hNc₁
  have hn2 : 2 ≤ n := (le_max_left 2 (4 * r ^ 2)).trans hnM
  have hn4r : 4 * r ^ 2 ≤ n := (le_max_right 2 (4 * r ^ 2)).trans hnM
  have hδe : δ ≤ Real.exp (-2) := hδle.trans ((min_le_left _ _).trans hδ₁.2)
  have hrad_lo := minimalRadiusC_ge_constLine_mul_rpow hr hrN hs hμ hp hδ0.le hNcond
  have hδ_lo' : B₁ * (δ * Real.log (1 / δ) ^ (-μ)) ^ (E₁ / Δ) ≤
      A₁ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
    rw [show -μ + 2 * (r : ℝ) - 1 / s + 3 / 2 = -E₁ by dsimp [E₁]; ring]
    simpa only [B₁, mul_assoc] using mul_le_mul_of_nonneg_left hδ_lo hA₁.le
  have hrad_δ_lo := (ENNReal.ofReal_le_ofReal hδ_lo').trans hrad_lo
  have hhc_err : algoErrorC r s μ p δ (hyperbolicCross r n)
      (truncationAlgoC r (hyperbolicCross r n)) ≤ ENNReal.ofReal (B₂ * hcErrorRateC r s μ p δ) :=
    algoErrorC_truncationAlgoC_le fun f hf fDelta hpert ↦ by
      rw [← hcTruncationC_def]
      exact hacc hδ0 hδe hn2 hnκ₁ hnκ₂ hf hpert
  have hrad_δ_hi : minimalRadiusC r N s μ p δ ≤ ENNReal.ofReal (B₂ * hcErrorRateC r s μ p δ) :=
    (minimalRadiusC_le_truncationAlgoC (admissibleDomain_hyperbolicCross r n) hncard s μ p δ).trans
      hhc_err
  have hN_hi' : B₂ * hcErrorRateC r s μ p δ ≤
      A₂ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) *
        Real.log (N : ℝ) ^ (μ - 2 * (r : ℝ) + 1 / 2) := by
    rw [hcErrorRateC_def, show -μ + 2 * (r : ℝ) - 1 / s + 3 / 2 = -E₁ by dsimp [E₁]; ring,
      show μ - 2 * (r : ℝ) + 1 / 2 = E₁ + L₁ by dsimp [E₁, L₁]; ring]
    exact (mul_le_mul_of_nonneg_left hN_hi hB₂.le).trans_eq (by dsimp [A₂]; ring)
  have hrad_N_hi : minimalRadiusC r N s μ p δ ≤
      ENNReal.ofReal (A₂ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) *
        Real.log (N : ℝ) ^ (μ - 2 * (r : ℝ) + 1 / 2)) :=
    hrad_δ_hi.trans (ENNReal.ofReal_le_ofReal hN_hi')
  exact ⟨h2N, hrad_lo, hrad_N_hi, hrad_δ_lo, hrad_δ_hi, n, hn4r, hnκ₁, hnκ₂, hncard, hhc_err⟩

/-- **Theorem 4.4**: Sharp order estimates (in the power scale) for the minimal
radius of Galerkin information in the integral metric $L_2(Q)$:
for $1 \le r$, $1 \le s < \infty$, $\mu > 2r - 1/s + 1/2$, $1 \le p \le \infty$, and
$N \asymp \bigl(\delta^{-1} \ln^\mu(1/\delta)\bigr)^{1/(\mu - 1/p + 1/s)}$,
$$N^{-\mu + 2r - 1/s + 1/2} \preceq R_{N,\delta}^{(r,r)}(L^\mu_{s,2}, L_2, \ell_p) \preceq
  N^{-\mu + 2r - 1/s + 1/2} \ln^{\mu - 2r + 1} N$$
and
$$\bigl(\delta \ln^{-\mu}(1/\delta)\bigr)^{\frac{\mu - 2r + 1/s - 1/2}{\mu - 1/p + 1/s}} \preceq
  R_{N,\delta}^{(r,r)}(L^\mu_{s,2}, L_2, \ell_p) \preceq
  \bigl(\delta \ln^{1/s - 1/p}(1/\delta)\bigr)^{\frac{\mu - 2r + 1/s - 1/2}{\mu - 1/p + 1/s}}
    \ln^{3/2 - 1/s}(1/\delta),$$
with the upper bound realized by the hyperbolic-cross truncation method $\mathcal{D}_n^{(r,r)}$
(`truncationAlgoL2 r (hyperbolicCross r n)`) at
$n \asymp \bigl(\delta^{-1} \ln^{1/p - 1/s}(1/\delta)\bigr)^{1/(\mu - 1/p + 1/s)}$. -/
theorem minimalRadiusL2_sharp_order {r : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ ∈ Set.Ioc 0 (Real.exp (-2)), ∃ A₁ A₂ B₁ B₂ κ₁ κ₂ : ℝ,
      0 < A₁ ∧ 0 < A₂ ∧ 0 < B₁ ∧ 0 < B₂ ∧ 0 < κ₁ ∧ κ₁ < κ₂ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {N : ℕ},
        c₁ * hcInfoParam s μ p δ ≤ (N : ℝ) → (N : ℝ) ≤ c₂ * hcInfoParam s μ p δ →
        2 ≤ N ∧
        ENNReal.ofReal (A₁ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ≤
          minimalRadiusL2 r N s μ p δ ∧
        minimalRadiusL2 r N s μ p δ ≤
          ENNReal.ofReal (A₂ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) *
            Real.log (N : ℝ) ^ (μ - 2 * (r : ℝ) + 1)) ∧
        ENNReal.ofReal (B₁ * (δ * Real.log (1 / δ) ^ (-μ)) ^
            ((μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ - invExp p + 1 / s))) ≤
          minimalRadiusL2 r N s μ p δ ∧
        minimalRadiusL2 r N s μ p δ ≤ ENNReal.ofReal (B₂ * hcErrorRateL2 r s μ p δ) ∧
        ∃ n : ℕ, 4 * r ^ 2 ≤ n ∧
          κ₁ * hcOptParam s μ p δ ≤ (n : ℝ) ∧ (n : ℝ) ≤ κ₂ * hcOptParam s μ p δ ∧
          (hyperbolicCross r n).card ≤ N ∧
          algoErrorL2 r s μ p δ (hyperbolicCross r n)
              (truncationAlgoL2 r (hyperbolicCross r n)) ≤
            ENNReal.ofReal (B₂ * hcErrorRateL2 r s μ p δ) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  set E₁ : ℝ := μ - 2 * (r : ℝ) + 1 / s - 1 / 2
  set L₁ : ℝ := 3 / 2 - 1 / s
  set Δ : ℝ := μ - invExp p + 1 / s
  have hE₁ : 0 < E₁ := by dsimp [E₁]; linarith
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; linarith
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith [invExp_le_one hp]
  obtain ⟨δ₁, hδ₁, hbridge⟩ := infoParam_optimality_bridge hr hs hμ hp hE₁ hL₁ hc₁ hc₂
  obtain ⟨δ₂, hδ₂, κ₁, κ₂, hκ₁, hκlt, hcard⟩ :=
    exists_hc_param_card_le hr hs hμ p hp hc₁
  obtain ⟨B₂, hB₂, hacc⟩ := hc_accuracy_L2 hr hs hμ hp hκ₁ hκlt.le
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set A₁ : ℝ := constDoubleLine r s μ
  set B₁ : ℝ := A₁ * c₂ ^ (-E₁)
  set A₂ : ℝ := B₂ * (c₂ ^ E₁ * (4 * Δ) ^ (E₁ + L₁))
  have hA₁ : 0 < A₁ := constDoubleLine_pos hr s μ
  have hB₁ : 0 < B₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  refine ⟨min δ₁ δ₂, ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans hδ₁.2⟩,
    A₁, A₂, B₁, B₂, κ₁, κ₂, hA₁, hA₂, hB₁, hB₂, hκ₁, hκlt,
    fun {δ} hδ0 hδle {N} hNc₁ hNc₂ ↦ ?_⟩
  obtain ⟨hrN, h2N, hNcond, hδ_lo, hN_hi⟩ :=
    hbridge hδ0 (hδle.trans (min_le_left _ _)) hNc₁ hNc₂
  obtain ⟨n, hnM, hnκ₁, hnκ₂, hncard⟩ :=
    hcard hδ0 (hδle.trans (min_le_right _ _)) hNc₁
  have hn2 : 2 ≤ n := (le_max_left 2 (4 * r ^ 2)).trans hnM
  have hn4r : 4 * r ^ 2 ≤ n := (le_max_right 2 (4 * r ^ 2)).trans hnM
  have hδe : δ ≤ Real.exp (-2) := hδle.trans ((min_le_left _ _).trans hδ₁.2)
  have hrad_lo := minimalRadiusL2_ge_constDoubleLine_mul_rpow hr hrN hs hμ hp hδ0.le hNcond
  have hδ_lo' : B₁ * (δ * Real.log (1 / δ) ^ (-μ)) ^ (E₁ / Δ) ≤
      A₁ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) := by
    rw [show -μ + 2 * (r : ℝ) - 1 / s + 1 / 2 = -E₁ by dsimp [E₁]; ring]
    simpa only [B₁, mul_assoc] using mul_le_mul_of_nonneg_left hδ_lo hA₁.le
  have hrad_δ_lo := (ENNReal.ofReal_le_ofReal hδ_lo').trans hrad_lo
  have hhc_err : algoErrorL2 r s μ p δ (hyperbolicCross r n)
      (truncationAlgoL2 r (hyperbolicCross r n)) ≤ ENNReal.ofReal (B₂ * hcErrorRateL2 r s μ p δ) :=
    algoErrorL2_truncationAlgoL2_le fun f hf fDelta hpert ↦ by
      rw [← hcTruncationL2_def]
      exact hacc hδ0 hδe hn2 hnκ₁ hnκ₂ hf hpert
  have hrad_δ_hi : minimalRadiusL2 r N s μ p δ ≤ ENNReal.ofReal (B₂ * hcErrorRateL2 r s μ p δ) :=
    (minimalRadiusL2_le_truncationAlgoL2 (admissibleDomain_hyperbolicCross r n) hncard s μ p
      δ).trans hhc_err
  have hN_hi' : B₂ * hcErrorRateL2 r s μ p δ ≤
      A₂ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) *
        Real.log (N : ℝ) ^ (μ - 2 * (r : ℝ) + 1) := by
    rw [hcErrorRateL2_def, show -μ + 2 * (r : ℝ) - 1 / s + 1 / 2 = -E₁ by dsimp [E₁]; ring,
      show μ - 2 * (r : ℝ) + 1 = E₁ + L₁ by dsimp [E₁, L₁]; ring]
    exact (mul_le_mul_of_nonneg_left hN_hi hB₂.le).trans_eq (by dsimp [A₂]; ring)
  have hrad_N_hi : minimalRadiusL2 r N s μ p δ ≤
      ENNReal.ofReal (A₂ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) *
        Real.log (N : ℝ) ^ (μ - 2 * (r : ℝ) + 1)) :=
    hrad_δ_hi.trans (ENNReal.ofReal_le_ofReal hN_hi')
  exact ⟨h2N, hrad_lo, hrad_N_hi, hrad_δ_lo, hrad_δ_hi, n, hn4r, hnκ₁, hnκ₂, hncard, hhc_err⟩

/-! ### 3. Joint Non-Vacuity Witnesses for `Th1`, `Th2`, `Th5.2`, and `Th5.5` -/

private lemma unit_mode_one_one_witness {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ (f : L2Square) (fDelta : ℕ × ℕ → ℝ),
      f ≠ 0 ∧ InSmoothnessUnitBall 2 4 f ∧ mixedDerivC 1 f ≠ 0 ∧
      mixedDerivL2 1 f ≠ 0 ∧ IsDeltaPerturbation 2 δ f fDelta ∧ fDelta ≠ coeffSeq f := by
  let f : L2Square := tensorLegendreHilbertBasis (1, 1)
  let fDelta : ℕ × ℕ → ℝ := fun kj ↦ fourierLegendreCoeff f kj.1 kj.2 +
    (if kj = (0, 0) then δ else 0)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hc := congrArg (fun g ↦ fourierLegendreCoeff g 1 1) h0
    rw [fourierLegendreCoeff_zero, fourierLegendreCoeff_basis, ite_eq_left ⟨rfl, rfl⟩] at hc
    exact one_ne_zero hc
  have hf_ball : InSmoothnessUnitBall 2 4 f := by
    have hmem := memSmoothnessSpace_of_support_subset_finset (by norm_num : (0 : ℝ) < 2) 4
      (f := f) {(1, 1)} fun kj hkj ↦ by
        simp only [Finset.mem_singleton, Prod.ext_iff] at hkj
        dsimp only [f]
        rw [fourierLegendreCoeff_basis, ite_eq_right (fun h ↦ hkj ⟨h.1.symm, h.2.symm⟩)]
    refine ⟨hmem.1, ?_⟩
    have hns : smoothnessNorm 2 4 f ^ (2 : ℝ) = 1 := by
      rw [hmem.2, Finset.sum_singleton, mul_one, barNat_one, Real.one_rpow, one_mul]
      dsimp only [f]
      rw [fourierLegendreCoeff_basis, ite_eq_left ⟨rfl, rfl⟩, abs_one, Real.one_rpow]
    have hnn := smoothnessNorm_nonneg 2 4 f
    have hpow := Real.rpow_le_rpow (by positivity) hns.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul hnn, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      Real.one_rpow] at hpow
  have hf_mdC : mixedDerivC 1 f = tensorLegendreDerivC 1 1 1 := by
    rw [mixedDerivC_def]
    refine (tsum_eq_single (1, 1) fun kj hkj ↦ ?_).trans ?_
    · rw [ne_eq, Prod.ext_iff] at hkj
      dsimp only [f]
      rw [fourierLegendreCoeff_basis, ite_eq_right (fun h ↦ hkj ⟨h.1.symm, h.2.symm⟩), zero_smul]
    · dsimp only [f]
      rw [fourierLegendreCoeff_basis, ite_eq_left ⟨rfl, rfl⟩, one_smul]
  have hf_mdC_ne : mixedDerivC 1 f ≠ 0 := by
    rw [hf_mdC]
    intro h0
    let q1 : UnitSquare := (⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩)
    have hev := congrArg (fun g : ContSquare ↦ g q1) h0
    rw [ContinuousMap.zero_apply, tensorLegendreDerivC_apply_eq,
      iterate_derivative_orthonormalLegendrePoly_self 1, Polynomial.eval_C] at hev
    have hpos : 0 < Real.sqrt (((1 : ℕ) : ℝ) + 1 / 2) *
        (((2 * 1 : ℕ).factorial : ℝ) / ((2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ))) := by
      positivity
    exact (mul_pos hpos hpos).ne' hev
  have hf_mdL2_ne : mixedDerivL2 1 f ≠ 0 := by
    have hceq := contToL2_mixedDerivC_eq le_rfl (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : 2 * ((1 : ℕ) : ℝ) - 1 / 2 + 3 / 2 < 4) hf_ball.1
    rw [← hceq]
    intro h0
    exact hf_mdC_ne (contToL2_injective (h0.trans (map_zero contToL2).symm))
  have hpert : IsDeltaPerturbation 2 δ f fDelta := by
    let ξ : ℕ × ℕ → ℝ := fun kj ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj
    have hξ_eq : ∀ kj : ℕ × ℕ, ξ kj = if kj = (0, 0) then -δ else 0 := fun kj ↦ by
      dsimp [ξ, fDelta]; split_ifs <;> ring
    have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hmem : Memℓp ξ 2 := by
      rw [memℓp_gen_iff h2pos]
      refine summable_of_ne_finset_zero (s := {(0, 0)}) fun kj hkj ↦ ?_
      rw [Finset.mem_singleton] at hkj
      rw [hξ_eq kj, ite_eq_right hkj, Real.norm_eq_abs, abs_zero, Real.zero_rpow h2pos.ne']
    have hnorm : ellPNorm 2 ξ ≤ δ := by
      rw [ellPNorm_toReal_eq_rpow_tsum h2pos hmem, ENNReal.toReal_ofNat]
      rw [tsum_eq_single (0, 0) fun kj hkj ↦ by
        rw [hξ_eq kj, ite_eq_right hkj, abs_zero, Real.zero_rpow two_ne_zero]]
      rw [hξ_eq (0, 0), ite_eq_left rfl, abs_neg, abs_of_nonneg hδ0.le, Real.rpow_two,
        ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le, show (2 : ℕ) * (1 / (2 : ℝ)) = 1 by norm_num,
        Real.rpow_one]
    exact ⟨hmem, hnorm⟩
  have hfDelta_ne : fDelta ≠ coeffSeq f := by
    intro h
    have h0 := congrFun h (0, 0)
    simp only [fDelta, coeffSeq_apply, ↓reduceIte, add_eq_left] at h0
    exact hδ0.ne' h0
  exact ⟨f, fDelta, hf_ne, hf_ball, hf_mdC_ne, hf_mdL2_ne, hpert, hfDelta_ne⟩

/-- Concrete simultaneous non-vacuity witness for `hc_accuracy_L2` (`Th1`) and
`hc_algo_accuracy_and_card_L2` (`Cor1`) at `r = 1, s = 2, μ = 4, p = 2`, exhibiting valid
`(δ, n, f, fDelta)` with `f ≠ 0`, `mixedDerivL2 1 f ≠ 0`, and nontrivial perturbation. -/
theorem hc_accuracy_L2_witness :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ Real.exp (-2) ∧ 0 < C ∧
      ∃ n : ℕ, 4 * 1 ^ 2 ≤ n ∧
        ∃ f : L2Square, f ≠ 0 ∧ InSmoothnessUnitBall 2 4 f ∧ mixedDerivL2 1 f ≠ 0 ∧
          ∃ fDelta : ℕ × ℕ → ℝ, IsDeltaPerturbation 2 δ f fDelta ∧ fDelta ≠ coeffSeq f ∧
            ‖mixedDerivL2 1 f - hcTruncationL2 1 n fDelta‖ ≤ C * hcErrorRateL2 1 2 4 2 δ := by
  obtain ⟨δ₀, hδ₀, C, K₁, K₂, M₁, M₂, hC, _, _, _, _, hcor⟩ :=
    hc_algo_accuracy_and_card_L2 (r := 1) le_rfl (s := 2) (μ := 4) (by norm_num)
      (by norm_num : 2 * ((1 : ℕ) : ℝ) - 1 / 2 + 1 / 2 < 4) (p := 2) (by norm_num)
  obtain ⟨n, hn4r, hacc, _⟩ := hcor hδ₀.1 le_rfl
  obtain ⟨f, fDelta, hf_ne, hf_ball, _, hf_mdL2_ne, hpert, hfDelta_ne⟩ :=
    unit_mode_one_one_witness hδ₀.1
  exact ⟨δ₀, C, hδ₀.1, hδ₀.2, hC, n, hn4r, f, hf_ne, hf_ball, hf_mdL2_ne, fDelta, hpert,
    hfDelta_ne, hacc hf_ball hpert⟩

/-- Concrete simultaneous non-vacuity witness for `hc_accuracy_C` (`Th2`) and
`hc_algo_accuracy_and_card_C` (`Cor2`) at `r = 1, s = 2, μ = 4, p = 2`, exhibiting valid
`(δ, n, f, fDelta)` with `f ≠ 0`, `mixedDerivC 1 f ≠ 0`, and nontrivial perturbation. -/
theorem hc_accuracy_C_witness :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ Real.exp (-2) ∧ 0 < C ∧
      ∃ n : ℕ, 4 * 1 ^ 2 ≤ n ∧
        ∃ f : L2Square, f ≠ 0 ∧ InSmoothnessUnitBall 2 4 f ∧ mixedDerivC 1 f ≠ 0 ∧
          ∃ fDelta : ℕ × ℕ → ℝ, IsDeltaPerturbation 2 δ f fDelta ∧ fDelta ≠ coeffSeq f ∧
            ‖mixedDerivC 1 f - hcTruncationC 1 n fDelta‖ ≤ C * hcErrorRateC 1 2 4 2 δ := by
  obtain ⟨δ₀, hδ₀, C, K₁, K₂, M₁, M₂, hC, _, _, _, _, hcor⟩ :=
    hc_algo_accuracy_and_card_C (r := 1) le_rfl (s := 2) (μ := 4) (by norm_num)
      (by norm_num : 2 * ((1 : ℕ) : ℝ) - 1 / 2 + 3 / 2 < 4) (p := 2) (by norm_num)
  obtain ⟨n, hn4r, hacc, _⟩ := hcor hδ₀.1 le_rfl
  obtain ⟨f, fDelta, hf_ne, hf_ball, hf_mdC_ne, _, hpert, hfDelta_ne⟩ :=
    unit_mode_one_one_witness hδ₀.1
  exact ⟨δ₀, C, hδ₀.1, hδ₀.2, hC, n, hn4r, f, hf_ne, hf_ball, hf_mdC_ne, fDelta, hpert,
    hfDelta_ne, hacc hf_ball hpert⟩

/-- Concrete non-vacuity witness for `minimalRadiusC_sharp_order` (`Th5.2`) at
`r = 1, s = 2, μ = 4, p = 2, c₁ = 1, c₂ = 2`, inhabiting `δ`, `N ∈ [N_*, 2 N_*]`, `n`, and
`0 < minimalRadiusC < ⊤`. -/
theorem minimalRadiusC_sharp_order_witness :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N n : ℕ, 2 ≤ N ∧ 4 ≤ n ∧
      1 * hcInfoParam 2 4 2 δ ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * hcInfoParam 2 4 2 δ ∧
      (hyperbolicCross 1 n).card ≤ N ∧
      0 < minimalRadiusC 1 N 2 4 2 δ ∧ minimalRadiusC 1 N 2 4 2 δ < ⊤ := by
  have hμ : 2 * ((1 : ℕ) : ℝ) - 1 / 2 + 3 / 2 < 4 := by norm_num
  have hμL2 : 2 * ((1 : ℕ) : ℝ) - 1 / 2 + 1 / 2 < 4 := by norm_num
  have hΔ : 0 < (4 : ℝ) - invExp 2 + 1 / 2 := by
    have := invExp_le_one (p := (2 : ℝ≥0∞)) (by norm_num)
    linarith
  obtain ⟨δ₁, hδ₁, A₁, A₂, B₁, B₂, κ₁, κ₂, hA₁, _, _, hB₂, _, _, hsharp⟩ :=
    minimalRadiusC_sharp_order (r := 1) le_rfl (s := 2) (μ := 4) (c₁ := 1) (c₂ := 2)
      (by norm_num) hμ (p := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ₂, hδ₂, hwin⟩ :=
    exists_nat_in_hcInfoParam_window 1 (s := 2) (μ := 4) (c₁ := 1) (c₂ := 2)
      (by norm_num) 2 hΔ (by norm_num) (by norm_num)
  let δ : ℝ := min δ₁ δ₂
  have hδ0 : 0 < δ := lt_min hδ₁.1 hδ₂.1
  obtain ⟨N, _, hNc₁, hNc₂⟩ := hwin hδ0 (min_le_right _ _)
  obtain ⟨h2N, hrad_lo, _, _, hrad_hi, n, hn4, _, _, hcard, _⟩ :=
    hsharp hδ0 (min_le_left _ _) hNc₁ hNc₂
  have hlo_pos : 0 < A₁ * (N : ℝ) ^ (-(4 : ℝ) + 2 * (1 : ℕ) - 1 / 2 + 3 / 2) := by positivity
  have hpos : 0 < minimalRadiusC 1 N 2 4 2 δ :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hlo_pos) hrad_lo
  have hfin : minimalRadiusC 1 N 2 4 2 δ < ⊤ :=
    lt_of_le_of_lt hrad_hi ENNReal.ofReal_lt_top
  exact ⟨δ, hδ0, N, n, h2N, hn4, hNc₁, hNc₂, hcard, hpos, hfin⟩

/-- Concrete non-vacuity witness for `minimalRadiusL2_sharp_order` (`Th5.5`) at
`r = 1, s = 2, μ = 4, p = 2, c₁ = 1, c₂ = 2`, inhabiting `δ`, `N ∈ [N_*, 2 N_*]`, `n`, and
`0 < minimalRadiusL2 < ⊤`. -/
theorem minimalRadiusL2_sharp_order_witness :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N n : ℕ, 2 ≤ N ∧ 4 ≤ n ∧
      1 * hcInfoParam 2 4 2 δ ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * hcInfoParam 2 4 2 δ ∧
      (hyperbolicCross 1 n).card ≤ N ∧
      0 < minimalRadiusL2 1 N 2 4 2 δ ∧ minimalRadiusL2 1 N 2 4 2 δ < ⊤ := by
  have hμ : 2 * ((1 : ℕ) : ℝ) - 1 / 2 + 1 / 2 < 4 := by norm_num
  have hΔ : 0 < (4 : ℝ) - invExp 2 + 1 / 2 := by
    have := invExp_le_one (p := (2 : ℝ≥0∞)) (by norm_num)
    linarith
  obtain ⟨δ₁, hδ₁, A₁, A₂, B₁, B₂, κ₁, κ₂, hA₁, _, _, hB₂, _, _, hsharp⟩ :=
    minimalRadiusL2_sharp_order (r := 1) le_rfl (s := 2) (μ := 4) (c₁ := 1) (c₂ := 2)
      (by norm_num) hμ (p := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ₂, hδ₂, hwin⟩ :=
    exists_nat_in_hcInfoParam_window 1 (s := 2) (μ := 4) (c₁ := 1) (c₂ := 2)
      (by norm_num) 2 hΔ (by norm_num) (by norm_num)
  let δ : ℝ := min δ₁ δ₂
  have hδ0 : 0 < δ := lt_min hδ₁.1 hδ₂.1
  obtain ⟨N, _, hNc₁, hNc₂⟩ := hwin hδ0 (min_le_right _ _)
  obtain ⟨h2N, hrad_lo, _, _, hrad_hi, n, hn4, _, _, hcard, _⟩ :=
    hsharp hδ0 (min_le_left _ _) hNc₁ hNc₂
  have hlo_pos : 0 < A₁ * (N : ℝ) ^ (-(4 : ℝ) + 2 * (1 : ℕ) - 1 / 2 + 1 / 2) := by positivity
  have hpos : 0 < minimalRadiusL2 1 N 2 4 2 δ :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hlo_pos) hrad_lo
  have hfin : minimalRadiusL2 1 N 2 4 2 δ < ⊤ :=
    lt_of_le_of_lt hrad_hi ENNReal.ofReal_lt_top
  exact ⟨δ, hδ0, N, n, h2N, hn4, hNc₁, hNc₂, hcard, hpos, hfin⟩

/-! ### 4. Case-1 Counterexamples Showing `Th5.1` and `Th5.4` Require `r ≤ N` -/

private lemma norm_tensorLegendreDerivC_le {r k j : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) (hj : r ≤ j) :
    ‖tensorLegendreDerivC r k j‖ ≤
      (4 : ℝ) ^ (r + 1) * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) + 1 / 2) := by
  have hk1 : 1 ≤ k := hr.trans hk
  have hj1 : 1 ≤ j := hr.trans hj
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  let K : ℕ := max k j + 1
  have h1 := norm_sum_tensorLegendreDerivC_le hr {(k, j)} (fun _ ↦ (1 : ℝ)) K fun kj hkj ↦ by
    rw [Finset.mem_singleton] at hkj; subst hkj
    exact ⟨by omega, by omega⟩
  simp only [Finset.sum_singleton, one_smul, abs_one, one_mul] at h1
  have hsub : Finset.range (k + 1 - r) ×ˢ Finset.range (j + 1 - r) ⊆
      Finset.range K ×ˢ Finset.range K :=
    Finset.product_subset_product (Finset.range_mono (by omega)) (Finset.range_mono (by omega))
  have hsum_eq :
      ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range K,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
            chainFactor2D r l m k j) =
      ∑ lm ∈ Finset.range (k + 1 - r) ×ˢ Finset.range (j + 1 - r),
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
            chainFactor2D r lm.1 lm.2 k j) := by
    rw [← Finset.sum_product', Finset.sum_subset hsub]
    intro lm _ hnot
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hnot
    have hzero : chainFactor2D r lm.1 lm.2 k j = 0 := by
      rw [chainFactor2D_def]
      rcases hnot with h1 | h2
      · rw [chainFactor_eq_zero_of_lt (by omega : k < lm.1 + r), zero_mul]
      · rw [chainFactor_eq_zero_of_lt (by omega : j < lm.2 + r), mul_zero]
    rw [hzero, mul_zero, mul_zero]
  have hterm : ∀ lm ∈ Finset.range (k + 1 - r) ×ˢ Finset.range (j + 1 - r),
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
        (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
          chainFactor2D r lm.1 lm.2 k j) ≤
      (k : ℝ) * (j : ℝ) * (4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2)) := by
    intro lm hlm
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hlm
    have hl_le : (lm.1 : ℝ) + 1 / 2 ≤ (k : ℝ) := by
      have : (lm.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : lm.1 + 1 ≤ k)
      linarith
    have hm_le : (lm.2 : ℝ) + 1 / 2 ≤ (j : ℝ) := by
      have : (lm.2 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : lm.2 + 1 ≤ j)
      linarith
    have hmuller := hc_muller_weight_le (l := lm.1) (m := lm.2) hr hk hj
    exact mul_le_mul (mul_le_mul hl_le hm_le (by positivity) (by positivity))
      hmuller (mul_nonneg (by positivity) (chainFactor2D_nonneg r lm.1 lm.2 k j)) (by positivity)
  have hcard : ((Finset.range (k + 1 - r) ×ˢ Finset.range (j + 1 - r)).card : ℝ) ≤
      (k : ℝ) * (j : ℝ) := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast (by omega : k + 1 - r ≤ k))
      (by exact_mod_cast (by omega : j + 1 - r ≤ j)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum_le :
      (∑ lm ∈ Finset.range (k + 1 - r) ×ˢ Finset.range (j + 1 - r),
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
            chainFactor2D r lm.1 lm.2 k j)) ≤
      4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) + 1 / 2) := by
    have hs1 : (∑ lm ∈ Finset.range (k + 1 - r) ×ˢ Finset.range (j + 1 - r),
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
            chainFactor2D r lm.1 lm.2 k j)) ≤
        ((k : ℝ) * (j : ℝ)) *
          ((k : ℝ) * (j : ℝ) * (4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2))) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    refine hs1.trans_eq ?_
    calc (k : ℝ) * (j : ℝ) * ((k : ℝ) * (j : ℝ) * (4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2)))
        = 4 * (((k : ℝ) * (j : ℝ)) ^ (2 : ℕ) * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2)) := by
          ring
      _ = 4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) + 1 / 2) := by
          rw [← Real.rpow_natCast ((k : ℝ) * (j : ℝ)) 2,
            ← Real.rpow_add (mul_pos hkpos hjpos)]
          congr 2; push_cast; ring
  rw [hsum_eq] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_)
  rw [pow_succ]; ring

private lemma truncationMethodC_empty (r : ℕ) (fDelta : ℕ × ℕ → ℝ) :
    truncationMethodC r ∅ fDelta = 0 := by
  ext q; simp [truncationMethodC_apply]

private lemma truncationMethodL2_empty (r : ℕ) (fDelta : ℕ × ℕ → ℝ) :
    truncationMethodL2 r ∅ fDelta = 0 := by
  rw [truncationMethodL2_eq_contToL2, truncationMethodC_empty, map_zero]

private lemma mixedDerivC_unitBall_r8_le {f : L2Square} (hf : InSmoothnessUnitBall 1 150 f) :
    ‖mixedDerivC 8 f‖ ≤ (2 : ℝ) ^ (-783 : ℝ) := by
  have hμ : 2 * ((8 : ℕ) : ℝ) - 1 / (1 : ℝ) + 3 / 2 < 150 := by norm_num
  rw [← sub_zero (mixedDerivC 8 f), ← truncationMethodC_empty 8 (coeffSeq f)]
  refine norm_mixedDerivC_sub_truncation_le (n := 8) (by norm_num) le_rfl hμ hf.1 fun M _ ↦ ?_
  rw [Finset.sdiff_empty]
  simp_rw [norm_smul, Real.norm_eq_abs]
  refine sum_smoothness_mul_le_of_one hf (boxDomain 8 M)
    (fun kj ↦ ‖tensorLegendreDerivC 8 kj.1 kj.2‖) (by positivity) fun kj hkj ↦ ?_
  obtain ⟨hk8, _, hj8, _⟩ := mem_boxDomain_iff.mp hkj
  have hbar : barNat (kj.1 * kj.2) = (kj.1 : ℝ) * (kj.2 : ℝ) := by
    rw [barNat_of_one_le (by nlinarith : 1 ≤ kj.1 * kj.2), Nat.cast_mul]
  have hkjpos : (0 : ℝ) < (kj.1 : ℝ) * (kj.2 : ℝ) := by
    have : (8 : ℝ) ≤ (kj.1 : ℝ) := by exact_mod_cast hk8
    have : (8 : ℝ) ≤ (kj.2 : ℝ) := by exact_mod_cast hj8
    positivity
  have hkj_ge : (64 : ℝ) ≤ (kj.1 : ℝ) * (kj.2 : ℝ) := by
    have : (8 : ℝ) ≤ (kj.1 : ℝ) := by exact_mod_cast hk8
    have : (8 : ℝ) ≤ (kj.2 : ℝ) := by exact_mod_cast hj8
    nlinarith
  have hnorm_kj := norm_tensorLegendreDerivC_le (by norm_num : 1 ≤ 8) hk8 hj8
  calc barNat (kj.1 * kj.2) ^ (-(150 : ℝ)) * ‖tensorLegendreDerivC 8 kj.1 kj.2‖
      ≤ ((kj.1 : ℝ) * (kj.2 : ℝ)) ^ (-(150 : ℝ)) *
          ((4 : ℝ) ^ (8 + 1) * ((kj.1 : ℝ) * (kj.2 : ℝ)) ^ (2 * ((8 : ℕ) : ℝ) + 1 / 2)) := by
        rw [hbar]
        exact mul_le_mul_of_nonneg_left hnorm_kj (by positivity)
    _ = (4 : ℝ) ^ 9 * ((kj.1 : ℝ) * (kj.2 : ℝ)) ^ (-(267 / 2 : ℝ)) := by
        rw [← mul_left_comm, ← Real.rpow_add hkjpos]
        congr 2; push_cast; ring
    _ ≤ (4 : ℝ) ^ 9 * (64 : ℝ) ^ (-(267 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hkj_ge (by norm_num)
    _ = (2 : ℝ) ^ (-783 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num,
          ← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)) 9,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add two_pos]
        congr 1; push_cast; ring

private lemma counterexample_threshold_and_tilde :
    constTilde 1 150 * ((8 : ℕ) : ℝ) ^ (-(150 : ℝ)) *
        ((1 : ℕ) : ℝ) ^ (-(150 : ℝ) - 1 / 1 + invExp ⊤) ≤ 1 / 2 ∧
      (((8 : ℕ) : ℝ) ^ (150 : ℝ) * (1 / 2) / constTilde 1 150) ^
          (-(1 / ((150 : ℝ) + 1 / 1 - invExp ⊤))) ≤ ((1 : ℕ) : ℝ) ∧
      (2 : ℝ) ^ (-301 : ℝ) ≤ constTilde 1 150 ∧
      (8192 : ℝ) ≤ ((2 * 8)! : ℝ) / ((8 ! : ℝ) ^ 2) := by
  have h1_4 : (1 : ℝ) ≤ (4 : ℝ) ^ ((1 : ℝ) * 150) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have htilde_eq : constTilde 1 150 = (1 + (4 : ℝ) ^ ((1 : ℝ) * 150))⁻¹ := by
    rw [constTilde_def, neg_div, div_one, Real.rpow_neg_one]
  have htilde_le : constTilde 1 150 ≤ 1 / 2 := by
    rw [htilde_eq]
    have h2 : (2 : ℝ) ≤ 1 + (4 : ℝ) ^ ((1 : ℝ) * 150) := by linarith
    simpa only [one_div] using inv_anti₀ (by norm_num) h2
  have hr_le : ((8 : ℕ) : ℝ) ^ (-(150 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hcond : constTilde 1 150 * ((8 : ℕ) : ℝ) ^ (-(150 : ℝ)) *
      ((1 : ℕ) : ℝ) ^ (-(150 : ℝ) - 1 / 1 + invExp ⊤) ≤ 1 / 2 := by
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact (mul_le_mul_of_nonneg_right htilde_le (by positivity)).trans
      ((mul_le_of_le_one_right (by norm_num) hr_le))
  have hrpow_cond : (((8 : ℕ) : ℝ) ^ (150 : ℝ) * (1 / 2) / constTilde 1 150) ^
      (-(1 / ((150 : ℝ) + 1 / 1 - invExp ⊤))) ≤ ((1 : ℕ) : ℝ) :=
    (rpow_neg_inv_le_nat_iff (r := 8) (N := 1) (by norm_num) le_rfl (s := 1) (μ := 150)
      ⊤ (by simp [invExp_top]; norm_num) (by norm_num)).mpr hcond
  have htilde_ge : (2 : ℝ) ^ (-301 : ℝ) ≤ constTilde 1 150 := by
    rw [htilde_eq]
    have hsum_le : 1 + (4 : ℝ) ^ ((1 : ℝ) * 150) ≤ 2 * (4 : ℝ) ^ ((1 : ℝ) * 150) := by linarith
    have h2 : 2 * (4 : ℝ) ^ ((1 : ℝ) * 150) = (2 : ℝ) ^ (301 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_one_add' zero_le_two (by norm_num : (1 : ℝ) + 2 * (1 * 150) ≠ 0)]
      congr 1; norm_num
    rw [h2] at hsum_le
    rw [Real.rpow_neg zero_le_two]
    exact inv_anti₀ (by positivity) hsum_le
  have hchoose : (8192 : ℝ) ≤ ((2 * 8)! : ℝ) / ((8 ! : ℝ) ^ 2) := by
    have h8 : Nat.factorial 8 = 40320 := by simp only [Nat.factorial_succ, Nat.factorial_zero]
    have h16 : Nat.factorial 16 = 20922789888000 := by
      simp only [Nat.factorial_succ, Nat.factorial_zero]
    rw [show 2 * 8 = 16 from rfl, h8, h16]
    norm_num
  exact ⟨hcond, hrpow_cond, htilde_ge, hchoose⟩

private lemma norm_contToL2_le (g : ContSquare) : ‖contToL2 g‖ ≤ 2 * ‖g‖ := by
  have hint_sq : ‖contToL2 g‖ ^ 2 = ∫ q : UnitSquare, (g q) ^ 2 ∂squareMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_contToL2 g] with q hq
    rw [hq, RCLike.inner_apply, RCLike.conj_to_real, sq]
  have hmeas_int : intervalMeasure Set.univ = 2 := by
    rw [intervalMeasure_def, MeasurableEmbedding.comap_apply
      (MeasurableEmbedding.subtype_coe measurableSet_Icc), Subtype.coe_image_univ,
      Real.volume_Icc]
    norm_num
  have hmeas_sq : (squareMeasure Set.univ).toReal = 4 := by
    rw [squareMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod, hmeas_int]
    norm_num
  have hconst_int : ∫ _ : UnitSquare, ‖g‖ ^ 2 ∂squareMeasure = 4 * ‖g‖ ^ 2 := by
    rw [integral_const, smul_eq_mul, Measure.real_def, hmeas_sq]
  have hcont_sq : Integrable (fun q : UnitSquare ↦ (g q) ^ 2) squareMeasure :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconst_mem : Integrable (fun _ : UnitSquare ↦ ‖g‖ ^ 2) squareMeasure :=
    integrable_const (‖g‖ ^ 2)
  have hpt : ∀ q : UnitSquare, (g q) ^ 2 ≤ ‖g‖ ^ 2 := fun q ↦ by
    have hq : |g q| ≤ ‖g‖ := (Real.norm_eq_abs (g q)) ▸ ContinuousMap.norm_coe_le_norm g q
    nlinarith [abs_nonneg (g q), sq_abs (g q)]
  have hle_sq : ‖contToL2 g‖ ^ 2 ≤ (2 * ‖g‖) ^ 2 := by
    rw [hint_sq]
    calc ∫ q : UnitSquare, (g q) ^ 2 ∂squareMeasure
        ≤ ∫ _ : UnitSquare, ‖g‖ ^ 2 ∂squareMeasure :=
          integral_mono hcont_sq hconst_mem hpt
      _ = 4 * ‖g‖ ^ 2 := hconst_int
      _ = (2 * ‖g‖) ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hle_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _))] at hsqrt

/-- **Case-1 counterexample for Theorem 4.1 without `r ≤ N`**:
at `r = 8, N = 1, s = 1, μ = 150, p = ⊤, δ = 1/2`, every explicit hypothesis of Theorem 4.1
holds (including the threshold $N \ge (r^\mu \delta / \widetilde{c})^{-1/(\mu + 1/s - 1/p)}$), yet
$R_{N,\delta}^{(r,r)}(L^\mu_{s,2}, C, \ell_p) < \frac{\overline{c}}{2} N^{-\mu + 2r - 1/s + 3/2}$
by over $2^{29}$. -/
theorem th5_1_counterexample_without_r_le_N :
    (1 : ℕ) ≤ 8 ∧ (1 : ℕ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
      2 * ((8 : ℕ) : ℝ) - 1 / (1 : ℝ) + 3 / 2 < (150 : ℝ) ∧ (1 : ℝ≥0∞) ≤ ⊤ ∧
      (((8 : ℕ) : ℝ) ^ (150 : ℝ) * (1 / 2) / constTilde 1 150) ^
          (-(1 / ((150 : ℝ) + 1 / 1 - invExp ⊤))) ≤ ((1 : ℕ) : ℝ) ∧
      minimalRadiusC 8 1 1 150 ⊤ (1 / 2) <
        ENNReal.ofReal ((constLine 8 1 150 / 2) *
          ((1 : ℕ) : ℝ) ^ (-(150 : ℝ) + 2 * ((8 : ℕ) : ℝ) - 1 / 1 + 3 / 2)) := by
  obtain ⟨_, hrpow, htilde_ge, hchoose⟩ := counterexample_threshold_and_tilde
  refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, le_top, hrpow, ?_⟩
  have hup : minimalRadiusC 8 1 1 150 ⊤ (1 / 2) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-783 : ℝ)) := by
    refine (minimalRadiusC_le_truncationAlgoC (admissibleDomain_empty 8) (by simp) 1 150 ⊤
      (1 / 2)).trans (algoErrorC_truncationAlgoC_le fun f hf _ _ ↦ ?_)
    rw [truncationMethodC_empty, sub_zero]
    exact mixedDerivC_unitBall_r8_le hf
  have hline_ge : (2 : ℝ) ^ (-754 : ℝ) ≤ (constLine 8 1 150 / 2) *
      ((1 : ℕ) : ℝ) ^ (-(150 : ℝ) + 2 * ((8 : ℕ) : ℝ) - 1 / 1 + 3 / 2) := by
    rw [Nat.cast_one, Real.one_rpow, mul_one, constLine_def]
    have hsqrt : (2 : ℝ) ≤ Real.sqrt ((8 : ℝ) + 1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have hdenom : (4 : ℝ) ^ (8 : ℕ) * ((8 : ℕ) : ℝ) ^ (150 : ℝ) = (2 : ℝ) ^ (466 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)) 8,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; norm_num
    rw [hdenom]
    have hnum_ge : (2 : ℝ) ^ (-301 : ℝ) * 2 / (2 : ℝ) ^ (466 : ℝ) * 8192 / 2 ≤
        constTilde 1 150 * Real.sqrt ((8 : ℝ) + 1 / 2) / (2 : ℝ) ^ (466 : ℝ) *
          (((2 * 8)! : ℝ) / ((8 ! : ℝ) ^ 2)) / 2 := by
      have h1 : (2 : ℝ) ^ (-301 : ℝ) * 2 ≤ constTilde 1 150 * Real.sqrt ((8 : ℝ) + 1 / 2) :=
        mul_le_mul htilde_ge hsqrt zero_le_two (constTilde_pos 1 150).le
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (466 : ℝ))
      have hnonneg : 0 ≤ constTilde 1 150 * Real.sqrt ((8 : ℝ) + 1 / 2) / (2 : ℝ) ^ (466 : ℝ) :=
        div_nonneg (mul_nonneg (constTilde_pos 1 150).le (Real.sqrt_nonneg _)) (by positivity)
      have h3 := mul_le_mul h2 hchoose (by norm_num) hnonneg
      exact div_le_div_of_nonneg_right h3 zero_le_two
    refine hnum_ge.trans_eq' ?_
    calc (2 : ℝ) ^ (-301 : ℝ) * 2 / (2 : ℝ) ^ (466 : ℝ) * 8192 / 2
        = (2 : ℝ) ^ (-301 : ℝ) * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-466 : ℝ) *
            (2 : ℝ) ^ (13 : ℝ) * (2 : ℝ) ^ (-1 : ℝ) := by
          simp only [Real.rpow_one, Real.rpow_neg zero_le_two, div_eq_mul_inv]
          norm_num
      _ = (2 : ℝ) ^ (-754 : ℝ) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
            ← Real.rpow_add two_pos]
          congr 1; norm_num
  have hlt_real : (2 : ℝ) ^ (-783 : ℝ) < (2 : ℝ) ^ (-754 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  exact lt_of_le_of_lt hup ((ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by positivity)
    hline_ge)).mpr (lt_of_lt_of_le hlt_real hline_ge))

/-- **Case-1 counterexample for Theorem 4.3 without `r ≤ N`**:
at `r = 8, N = 1, s = 1, μ = 150, p = ⊤, δ = 1/2`, every explicit hypothesis of Theorem 4.3
holds (including the threshold $N \ge (r^\mu \delta / \widetilde{c})^{-1/(\mu + 1/s - 1/p)}$), yet
$R_{N,\delta}^{(r,r)}(L^\mu_{s,2}, L_2, \ell_p) < \overline{\overline{c}} N^{-\mu + 2r - 1/s + 1/2}$
by over $2^{17}$. -/
theorem th5_4_counterexample_without_r_le_N :
    (1 : ℕ) ≤ 8 ∧ (1 : ℕ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
      2 * ((8 : ℕ) : ℝ) - 1 / (1 : ℝ) + 1 / 2 < (150 : ℝ) ∧ (1 : ℝ≥0∞) ≤ ⊤ ∧
      (((8 : ℕ) : ℝ) ^ (150 : ℝ) * (1 / 2) / constTilde 1 150) ^
          (-(1 / ((150 : ℝ) + 1 / 1 - invExp ⊤))) ≤ ((1 : ℕ) : ℝ) ∧
      minimalRadiusL2 8 1 1 150 ⊤ (1 / 2) <
        ENNReal.ofReal (constDoubleLine 8 1 150 *
          ((1 : ℕ) : ℝ) ^ (-(150 : ℝ) + 2 * ((8 : ℕ) : ℝ) - 1 / 1 + 1 / 2)) := by
  obtain ⟨_, hrpow, htilde_ge, hchoose⟩ := counterexample_threshold_and_tilde
  refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, le_top, hrpow, ?_⟩
  have hup : minimalRadiusL2 8 1 1 150 ⊤ (1 / 2) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-782 : ℝ)) := by
    refine (minimalRadiusL2_le_truncationAlgoL2 (admissibleDomain_empty 8) (by simp) 1 150 ⊤
      (1 / 2)).trans (algoErrorL2_truncationAlgoL2_le fun f hf _ _ ↦ ?_)
    rw [truncationMethodL2_empty, sub_zero, ← contToL2_mixedDerivC_eq (by norm_num) le_rfl
      (by norm_num : 2 * ((8 : ℕ) : ℝ) - 1 / 1 + 3 / 2 < 150) hf.1]
    calc ‖contToL2 (mixedDerivC 8 f)‖
        ≤ 2 * ‖mixedDerivC 8 f‖ := norm_contToL2_le _
      _ ≤ 2 * (2 : ℝ) ^ (-783 : ℝ) :=
          mul_le_mul_of_nonneg_left (mixedDerivC_unitBall_r8_le hf) zero_le_two
      _ = (2 : ℝ) ^ (-782 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add two_pos]; congr 1; norm_num
  have hline_ge : (2 : ℝ) ^ (-765 : ℝ) ≤ constDoubleLine 8 1 150 *
      ((1 : ℕ) : ℝ) ^ (-(150 : ℝ) + 2 * ((8 : ℕ) : ℝ) - 1 / 1 + 1 / 2) := by
    rw [Nat.cast_one, Real.one_rpow, mul_one, constDoubleLine_def]
    have hsqrt : (2 : ℝ) ≤ Real.sqrt ((8 : ℝ) + 1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have hpow2_le : (2 : ℝ) ^ (4 * ((8 : ℕ) : ℝ) - 3 / 2) ≤ (2 : ℝ) ^ (31 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hpow8_eq : ((8 : ℕ) : ℝ) ^ ((150 : ℝ) - 1) = (2 : ℝ) ^ (447 : ℝ) := by
      rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; norm_num
    have hdenom_le : (2 : ℝ) ^ (4 * ((8 : ℕ) : ℝ) - 3 / 2) * ((8 : ℕ) : ℝ) ^ ((150 : ℝ) - 1) ≤
        (2 : ℝ) ^ (478 : ℝ) := by
      rw [hpow8_eq]
      refine (mul_le_mul_of_nonneg_right hpow2_le (by positivity)).trans_eq ?_
      rw [← Real.rpow_add two_pos]; congr 1; norm_num
    have hdenom_pos : 0 < (2 : ℝ) ^ (4 * ((8 : ℕ) : ℝ) - 3 / 2) * ((8 : ℕ) : ℝ) ^ ((150 : ℝ) - 1) :=
      mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (by norm_num) _)
    have hnum_ge : (2 : ℝ) ^ (-301 : ℝ) * 2 / (2 : ℝ) ^ (478 : ℝ) * 8192 ≤
        constTilde 1 150 * Real.sqrt ((8 : ℝ) + 1 / 2) /
          ((2 : ℝ) ^ (4 * ((8 : ℕ) : ℝ) - 3 / 2) * ((8 : ℕ) : ℝ) ^ ((150 : ℝ) - 1)) *
          (((2 * 8)! : ℝ) / ((8 ! : ℝ) ^ 2)) := by
      have h1 : (2 : ℝ) ^ (-301 : ℝ) * 2 ≤ constTilde 1 150 * Real.sqrt ((8 : ℝ) + 1 / 2) :=
        mul_le_mul htilde_ge hsqrt zero_le_two (constTilde_pos 1 150).le
      have h2 := div_le_div_of_nonneg_right h1 hdenom_pos.le
      have h3 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-301 : ℝ) * 2)
        hdenom_pos hdenom_le
      have hnonneg : 0 ≤ constTilde 1 150 * Real.sqrt ((8 : ℝ) + 1 / 2) /
          ((2 : ℝ) ^ (4 * ((8 : ℕ) : ℝ) - 3 / 2) * ((8 : ℕ) : ℝ) ^ ((150 : ℝ) - 1)) :=
        div_nonneg (mul_nonneg (constTilde_pos 1 150).le (Real.sqrt_nonneg _)) hdenom_pos.le
      exact mul_le_mul (h3.trans h2) hchoose (by norm_num) hnonneg
    refine hnum_ge.trans_eq' ?_
    calc (2 : ℝ) ^ (-301 : ℝ) * 2 / (2 : ℝ) ^ (478 : ℝ) * 8192
        = (2 : ℝ) ^ (-301 : ℝ) * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-478 : ℝ) *
            (2 : ℝ) ^ (13 : ℝ) := by
          simp only [Real.rpow_one, Real.rpow_neg zero_le_two, div_eq_mul_inv]; norm_num
      _ = (2 : ℝ) ^ (-765 : ℝ) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; norm_num
  have hlt_real : (2 : ℝ) ^ (-782 : ℝ) < (2 : ℝ) ^ (-765 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  exact lt_of_le_of_lt hup ((ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by positivity)
    hline_ge)).mpr (lt_of_lt_of_le hlt_real hline_ge))

end Papers.arxiv_2407_03327

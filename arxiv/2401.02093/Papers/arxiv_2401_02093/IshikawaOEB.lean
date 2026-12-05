module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Phuong Tran, Thanh-Nhan Nguyen,
   Thai-Hung Nguyen, Tan-Phuc Nguyen, Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, and
   Trung-Hieu Huynh, "A new approach to convergence analysis of iterative models with
   optimal error bounds", arXiv:2401.02093 (v1), https://arxiv.org/abs/2401.02093v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02093.Defs

import Papers.arxiv_2401_02093.SeriesLemmas
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Optimal Upper and Lower Error Bounds for Ishikawa-Type Iterative Processes

This module formalizes Section 3 of Minh-Phuong Tran et al., *"A new approach to convergence
analysis of iterative models with optimal error bounds"* (`arXiv:2401.02093v1`), establishing
exact optimal upper and lower error bound (OUEB and OLEB) sequences and their zero-limit
characterizations for both the two-mapping Ishikawa iteration (`\label{xn-I}`) and the
modified Ishikawa iteration (`\label{xn-IM}`).

## Main declarations

- **Ishikawa OUEB (`\label{theo-IA}`)**: `ouebIshikawaFactor`, `ouebIshikawa`,
  `isOptimalUpperErrorBoundOn_ishikawa`, `tendsto_ouebIshikawa_zero_iff_of_pos`,
  `tendsto_ouebIshikawa_zero_iff`, `tendsto_ouebIshikawa_zero_iff_of_lt_one`,
  `tendsto_ouebIshikawa_zero_iff_of_eq_one`,
  `tendsto_ouebIshikawa_zero_of_lt_one_of_not_summable`,
  `tendsto_ouebIshikawa_zero_of_eq_one_of_not_summable`.
- **Ishikawa OLEB (`\label{theo-IB}`)**: `olebIshikawaFactor`, `olebIshikawa`, `olebIshikawa_pos`,
  `isOptimalLowerErrorBoundOn_ishikawa`, `tendsto_olebIshikawa_zero_iff`.
- **Modified Ishikawa OUEB (`\label{theo-IM-A}`)**: `ouebModIshikawaFactor`, `ouebModIshikawa`,
  `isOptimalUpperErrorBoundOn_modifiedIshikawa`, `tendsto_ouebModIshikawa_zero_iff_of_pos`,
  `tendsto_ouebModIshikawa_zero_iff`, `tendsto_ouebModIshikawa_zero_of_not_summable`.
- **Modified Ishikawa OLEB (`\label{theo-IM-B}`)**: `olebModIshikawaFactor`, `olebModIshikawa`,
  `olebModIshikawa_pos`, `isOptimalLowerErrorBoundOn_modifiedIshikawa`,
  `tendsto_olebModIshikawa_zero_iff`.

## Source correspondence

- `\label{theo-IA}` (`\label{U-IA}`, `\label{U-IA-0}`, `\label{U-IA-1st}`, `\label{U-IA-2sd}`):
  `ouebIshikawa`, `isOptimalUpperErrorBoundOn_ishikawa`,
  `tendsto_ouebIshikawa_zero_iff_of_pos`, `tendsto_ouebIshikawa_zero_iff_of_lt_one`,
  `tendsto_ouebIshikawa_zero_iff_of_eq_one`.
- `\label{theo-IB}` (`\label{L-IB}`, `\label{L-IB-1}`): `olebIshikawa`,
  `isOptimalLowerErrorBoundOn_ishikawa`, `tendsto_olebIshikawa_zero_iff`.
- `\label{theo-IM-A}` (`\label{U-IM-A}`, `\label{U-IM-A-1st}`): `ouebModIshikawa`,
  `isOptimalUpperErrorBoundOn_modifiedIshikawa`, `tendsto_ouebModIshikawa_zero_iff_of_pos`.
- `\label{theo-IM-B}` (`\label{L-IM-B}`, `\label{L-IM-B1}`): `olebModIshikawa`,
  `isOptimalLowerErrorBoundOn_modifiedIshikawa`, `tendsto_olebModIshikawa_zero_iff`.

## Formalization notes

- In Theorem 3.1 and Theorem 3.4, the zero-limit equivalences require positive step factors
  (repaired in `tendsto_ouebIshikawa_zero_iff_of_pos` and
  `tendsto_ouebModIshikawa_zero_iff_of_pos`; full disjunctions with vanishing factors are given
  in `tendsto_ouebIshikawa_zero_iff` and `tendsto_ouebModIshikawa_zero_iff`).
- In the proofs of Theorem 3.3 and Theorem 3.5, the affine reflection witnesses
  $T_2(x) = -\alpha_2 x + (1 + \alpha_2)x^*$ need not map $\Omega$ into $\Omega$; we prove
  optimality on every nontrivial convex $\Omega$ via Hahn–Banach segment clamping onto a segment
  inside $\Omega$. See `ExamplesAndErrata` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds

open Filter Topology

section WitnessHelpers

private def clampReal (r s : ℝ) : ℝ := max (-r) (min r s)

private lemma clampReal_abs_le {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : |clampReal r s| ≤ r := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self hr) (min_le_left _ _)⟩

private lemma clampReal_zero {r : ℝ} (hr : 0 ≤ r) : clampReal r 0 = 0 := by
  simp [clampReal, min_eq_right hr, max_eq_right (neg_nonpos.mpr hr)]

private lemma clampReal_eq_self {r s : ℝ} (hs : |s| ≤ r) : clampReal r s = s := by
  rcases abs_le.mp hs with ⟨h1, h2⟩
  simp [clampReal, min_eq_right h2, max_eq_right h1]

private lemma clampReal_sub_le {r a b : ℝ} : clampReal r a - clampReal r b ≤ |a - b| := by
  unfold clampReal
  rcases le_total (min r a) (-r) with ha | ha
  · rw [max_eq_left ha]
    have hb : -r ≤ max (-r) (min r b) := le_max_left _ _
    linarith [abs_nonneg (a - b)]
  · rw [max_eq_right ha]
    have hmin : min r b ≤ max (-r) (min r b) := le_max_right _ _
    have hdiff : min r a - min r b ≤ |a - b| := by
      rcases le_total b r with hb | hb
      · rw [min_eq_right hb]
        exact (sub_le_sub_right (min_le_right r a) b).trans (le_abs_self _)
      · rw [min_eq_left hb]
        exact (sub_nonpos.mpr (min_le_left r a)).trans (abs_nonneg _)
    linarith

private lemma abs_clampReal_sub_le (r a b : ℝ) : |clampReal r a - clampReal r b| ≤ |a - b| :=
  abs_le.mpr ⟨by linarith [clampReal_sub_le (r := r) (a := b) (b := a), abs_sub_comm a b],
    clampReal_sub_le⟩

private lemma one_sub_add_mul_mem {α s : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 1 - s + α * s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have : 0 ≤ α * s := mul_nonneg hα.1 hs.1
    linarith [hs.2]
  · nlinarith [hα.2, hs.1]

private lemma norm_sub_norm_add_le {X : Type*} [NormedAddCommGroup X] (u v : X) :
    ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
  have h := norm_add_le (u + v) (-v)
  simp only [add_neg_cancel_right, norm_neg] at h
  linarith

private lemma norm_krasnoselskiiAvg_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {α : ℝ} {T : X → X} (hT : IsNonexpansiveWithOn Ω α T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x xStar : X}
    (hx : x ∈ Ω) (hxStar : xStar ∈ Ω) (hfp : Function.IsFixedPt T xStar) :
    ‖krasnoselskiiAvg t T x - xStar‖ ≤ (1 - t + α * t) * ‖x - xStar‖ := by
  have hdiff : krasnoselskiiAvg t T x - xStar = (1 - t) • (x - xStar) + t • (T x - T xStar) := by
    rw [krasnoselskiiAvg_apply, hfp.eq]
    module
  rw [hdiff]
  calc ‖(1 - t) • (x - xStar) + t • (T x - T xStar)‖
      ≤ ‖(1 - t) • (x - xStar)‖ + ‖t • (T x - T xStar)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x - xStar‖ + t * ‖T x - T xStar‖ := by
        rw [norm_smul_of_nonneg (sub_nonneg.mpr ht.2), norm_smul_of_nonneg ht.1]
    _ ≤ (1 - t) * ‖x - xStar‖ + t * (α * ‖x - xStar‖) := by
        gcongr
        · exact ht.1
        · exact hT.norm_sub_le hx hxStar
    _ = (1 - t + α * t) * ‖x - xStar‖ := by ring

private lemma krasnoselskiiAvg_step_mem_and_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩconv : Convex ℝ Ω) {α : ℝ} {T : X → X}
    (hT : IsNonexpansiveWithOn Ω α T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x xStar : X} (hx : x ∈ Ω) (hxStar : xStar ∈ Ω) (hfp : Function.IsFixedPt T xStar) :
    krasnoselskiiAvg t T x ∈ Ω ∧
      ‖krasnoselskiiAvg t T x - xStar‖ ≤ (1 - t + α * t) * ‖x - xStar‖ :=
  ⟨mapsTo_krasnoselskiiAvg hΩconv hT.mapsTo ht hx,
    norm_krasnoselskiiAvg_sub_le hT ht hx hxStar hfp⟩

private lemma krasnoselskiiAvg_line_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    {xStar u : X} {c α r s : ℝ} {T : X → X} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hc : |c| = α)
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hT : ∀ t : ℝ, |t| ≤ r → T (xStar + t • u) = xStar + (c * t) • u)
    {t : ℝ} (ht : |t| ≤ r) :
    krasnoselskiiAvg s T (xStar + t • u) = xStar + ((1 - s + c * s) * t) • u ∧
      |(1 - s + c * s) * t| ≤ r := by
  rw [krasnoselskiiAvg_apply, hT t ht]
  refine ⟨by module, ?_⟩
  have hcoef : |1 - s + c * s| ≤ 1 := by
    calc |1 - s + c * s| ≤ |1 - s| + |c * s| := abs_add_le _ _
      _ = (1 - s) + α * s := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_mul, hc, abs_of_nonneg hs.1]
      _ ≤ 1 := (one_sub_add_mul_mem hα hs).2
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hcoef).trans ht

private lemma le_norm_krasnoselskiiAvg_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {α : ℝ} {T : X → X} (hT : IsNonexpansiveWithOn Ω α T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x xStar : X}
    (hx : x ∈ Ω) (hxStar : xStar ∈ Ω) (hfp : Function.IsFixedPt T xStar) :
    (1 - t - α * t) * ‖x - xStar‖ ≤ ‖krasnoselskiiAvg t T x - xStar‖ := by
  have hdiff : krasnoselskiiAvg t T x - xStar = (1 - t) • (x - xStar) + t • (T x - T xStar) := by
    rw [krasnoselskiiAvg_apply, hfp.eq]
    module
  rw [hdiff]
  calc (1 - t - α * t) * ‖x - xStar‖
      = (1 - t) * ‖x - xStar‖ - t * (α * ‖x - xStar‖) := by ring
    _ ≤ (1 - t) * ‖x - xStar‖ - t * ‖T x - T xStar‖ := by
        gcongr
        · exact ht.1
        · exact hT.norm_sub_le hx hxStar
    _ = ‖(1 - t) • (x - xStar)‖ - ‖t • (T x - T xStar)‖ := by
        rw [norm_smul_of_nonneg (sub_nonneg.mpr ht.2), norm_smul_of_nonneg ht.1]
    _ ≤ ‖(1 - t) • (x - xStar) + t • (T x - T xStar)‖ := norm_sub_norm_add_le _ _

private lemma exists_clamped_line_witness {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} (hΩne : Ω.Nonempty) (hΩconv : Convex ℝ Ω) {α₁ α₂ c₁ c₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (hc₁ : |c₁| = α₁) (hc₂ : |c₂| = α₂)
    (step : ℕ → (X → X) → (X → X) → X → X) (fac : ℕ → ℝ)
    (hfac_mem : ∀ k : ℕ, fac k ∈ Set.Icc (0 : ℝ) 1)
    (hstep_line : ∀ (xStar u : X) (r : ℝ) (T₁ T₂ : X → X),
      (∀ t : ℝ, |t| ≤ r → T₁ (xStar + t • u) = xStar + (c₁ * t) • u) →
      (∀ t : ℝ, |t| ≤ r → T₂ (xStar + t • u) = xStar + (c₂ * t) • u) →
      ∀ (n : ℕ) (t : ℝ), |t| ≤ r →
        step n T₁ T₂ (xStar + t • u) = xStar + (fac n * t) • u) :
    ∃ T₁ T₂ : X → X, IsNonexpansiveWithOn Ω α₁ T₁ ∧ IsNonexpansiveWithOn Ω α₂ T₂ ∧
      ∃ xStar ∈ commonFixedPointsOn Ω T₁ T₂, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) ∧
        ∀ n : ℕ, ‖iterSeq step T₁ T₂ x₀ (n + 1) - xStar‖ =
          (∏ k ∈ Finset.range (n + 1), fac k) * ‖x₀ - xStar‖ := by
  by_cases hΩnt : Ω.Nontrivial
  · rcases hΩnt with ⟨p, hp, q, hq, hpq⟩
    have hv_ne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hv_norm_ne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
    have hv_norm_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr hv_ne
    obtain ⟨g, hg_norm, hg_v⟩ := exists_dual_vector ℝ (q - p) hv_norm_ne
    let xStar : X := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
    have hxStar_mem : xStar ∈ Ω := hΩconv hp hq (by norm_num) (by norm_num) (by norm_num)
    let r : ℝ := (1 / 2 : ℝ) * ‖q - p‖
    have hr_pos : 0 < r := by positivity
    let u : X := ‖q - p‖⁻¹ • (q - p)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hv_norm_ne]
    have hgu : g u = 1 := by
      dsimp [u]
      rw [map_smul, smul_eq_mul, hg_v]
      simp [hv_norm_ne]
    have hline_mem : ∀ t : ℝ, |t| ≤ r → xStar + t • u ∈ Ω := by
      intro t ht
      have ht_bound : |t * ‖q - p‖⁻¹| ≤ 1 / 2 := by
        rw [abs_mul, abs_inv, abs_of_pos hv_norm_pos]
        calc |t| * ‖q - p‖⁻¹ ≤ r * ‖q - p‖⁻¹ := by gcongr
          _ = 1 / 2 := by dsimp [r]; field_simp [hv_norm_ne]
      rcases abs_le.mp ht_bound with ⟨hlo, hhi⟩
      have hconv_eq : xStar + t • u =
          (1 / 2 - t * ‖q - p‖⁻¹) • p + (1 / 2 + t * ‖q - p‖⁻¹) • q := by
        dsimp [xStar, u]
        rw [smul_smul]
        module
      rw [hconv_eq]
      exact hΩconv hp hq (by linarith) (by linarith) (by ring)
    let mkT : ℝ → X → X := fun c x ↦ xStar + (c * clampReal r (g (x - xStar))) • u
    have mkT_ne : ∀ {c α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → |c| = α →
        IsNonexpansiveWithOn Ω α (mkT c) := by
      intro c α hα hc
      refine ⟨hα, fun x _ ↦ hline_mem _ ?_, fun x _ y _ ↦ ?_⟩
      · rw [abs_mul, hc]
        calc α * |clampReal r (g (x - xStar))| ≤ 1 * r :=
              mul_le_mul hα.2 (clampReal_abs_le hr_pos.le _) (abs_nonneg _) zero_le_one
          _ = r := one_mul r
      · dsimp [mkT]
        rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu_norm, mul_one, ← mul_sub,
          Real.norm_eq_abs, abs_mul, hc]
        refine mul_le_mul_of_nonneg_left ?_ hα.1
        calc |clampReal r (g (x - xStar)) - clampReal r (g (y - xStar))|
            ≤ |g (x - xStar) - g (y - xStar)| := abs_clampReal_sub_le _ _ _
          _ = ‖g (x - y)‖ := by rw [← map_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs]
          _ ≤ ‖g‖ * ‖x - y‖ := g.le_opNorm _
          _ = ‖x - y‖ := by rw [hg_norm, one_mul]
    have mkT_fp : ∀ c : ℝ, Function.IsFixedPt (mkT c) xStar := by
      intro c
      dsimp [Function.IsFixedPt, mkT]
      rw [sub_self, map_zero, clampReal_zero hr_pos.le, mul_zero, zero_smul, add_zero]
    have mkT_line : ∀ c t : ℝ, |t| ≤ r → mkT c (xStar + t • u) = xStar + (c * t) • u := by
      intro c t ht
      dsimp [mkT]
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, hgu, mul_one, clampReal_eq_self ht]
    have hq_line : q = xStar + r • u := by
      dsimp [xStar, r, u]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_norm_ne, mul_one]
      module
    have hq_ne_xStar : q ≠ xStar := by
      intro h
      have h0 : q - xStar = 0 := sub_eq_zero.mpr h
      rw [hq_line, add_sub_cancel_left, smul_eq_zero] at h0
      rcases h0 with hr0 | hu0
      · exact hr_pos.ne' hr0
      · have h1 : ‖u‖ = 0 := by rw [hu0, norm_zero]
        linarith [hu_norm]
    let s : ℕ → ℝ := fun n ↦ (∏ k ∈ Finset.range n, fac k) * r
    have hs_mem : ∀ n : ℕ, s n ∈ Set.Icc (0 : ℝ) r := by
      intro n
      have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range n, fac k :=
        Finset.prod_nonneg fun k _ ↦ (hfac_mem k).1
      have hprod_le_one : ∏ k ∈ Finset.range n, fac k ≤ 1 :=
        (Finset.prod_le_prod₀ (fun k _ ↦ (hfac_mem k).1)
          (fun k _ ↦ (hfac_mem k).2)).trans_eq Finset.prod_const_one
      exact ⟨mul_nonneg hprod_nonneg hr_pos.le, mul_le_of_le_one_left hr_pos.le hprod_le_one⟩
    have hiter : ∀ n : ℕ, iterSeq step (mkT c₁) (mkT c₂) q n = xStar + s n • u := by
      intro n
      induction n with
      | zero => simp [s, hq_line]
      | succ k ih =>
        rw [iterSeq_succ, ih, hstep_line xStar u r (mkT c₁) (mkT c₂)
          (mkT_line c₁) (mkT_line c₂) k (s k)
          (by rw [abs_of_nonneg (hs_mem k).1]; exact (hs_mem k).2)]
        congr 1
        dsimp [s]
        rw [Finset.prod_range_succ]
        ring_nf
    refine ⟨mkT c₁, mkT c₂, mkT_ne hα₁ hc₁, mkT_ne hα₂ hc₂, xStar,
      mem_commonFixedPointsOn_iff.mpr ⟨hxStar_mem, mkT_fp c₁, mkT_fp c₂⟩,
      q, hq, fun _ ↦ hq_ne_xStar, fun n ↦ ?_⟩
    rw [hiter (n + 1), add_sub_cancel_left, norm_smul, hu_norm, mul_one, hq_line,
      add_sub_cancel_left, norm_smul, hu_norm, mul_one]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hs_mem (n + 1)).1, abs_of_pos hr_pos]
    rfl
  · obtain ⟨p, hp⟩ := hΩne
    have hsub : ∀ ⦃x y : X⦄, x ∈ Ω → y ∈ Ω → x = y := by
      intro x y hx hy
      by_contra hxy
      exact hΩnt ⟨x, hx, y, hy, hxy⟩
    have hid_ne : ∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → IsNonexpansiveWithOn Ω α id := by
      intro α hα
      refine ⟨hα, Set.mapsTo_id Ω, fun x hx y hy ↦ ?_⟩
      rw [hsub hx hy]
      simp
    have hid_fp : Function.IsFixedPt (id : X → X) p := rfl
    have hstep_id : ∀ n : ℕ, step n id id p = p := by
      intro n
      have heq := hstep_line p 0 0 id id
        (fun t _ ↦ by simp) (fun t _ ↦ by simp) n 0 (by simp)
      simpa using heq
    refine ⟨id, id, hid_ne hα₁, hid_ne hα₂, p,
      mem_commonFixedPointsOn_iff.mpr ⟨hp, hid_fp, hid_fp⟩, p, hp,
      fun hnt ↦ absurd hnt hΩnt, fun n ↦ ?_⟩
    rw [iterSeq_fixedPt hstep_id (n + 1), sub_self, norm_zero, mul_zero]

end WitnessHelpers

section IshikawaOUEB

/-- Single-step contraction factor $1 - b_k + \alpha_2 b_k (1 - a_k + \alpha_1 a_k)$ of the
Ishikawa OUEB sequence (`\label{U-IA}`). -/
def ouebIshikawaFactor (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - b k + α₂ * b k * (1 - a k + α₁ * a k)

/-- Definitional equality for `ouebIshikawaFactor`. -/
theorem ouebIshikawaFactor_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    ouebIshikawaFactor α₁ α₂ a b k = 1 - b k + α₂ * b k * (1 - a k + α₁ * a k) := rfl

/-- Evaluation formula for `ouebIshikawaFactor`. -/
@[simp, grind =]
theorem ouebIshikawaFactor_apply (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    ouebIshikawaFactor α₁ α₂ a b k = 1 - b k + α₂ * b k * (1 - a k + α₁ * a k) := rfl

/-- Optimal upper error bound sequence $\mathcal{U}_n^{\mathrm{I}}$ for the Ishikawa iterative
process (`\label{U-IA}`). -/
def ouebIshikawa (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), ouebIshikawaFactor α₁ α₂ a b k

/-- Definitional equality for `ouebIshikawa`. -/
theorem ouebIshikawa_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    ouebIshikawa α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ouebIshikawaFactor α₁ α₂ a b k := rfl

/-- Evaluation formula for `ouebIshikawa`. -/
@[simp, grind =]
theorem ouebIshikawa_apply (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    ouebIshikawa α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ouebIshikawaFactor α₁ α₂ a b k := rfl

/-- Membership of the Ishikawa OUEB single-step factor in $[0, 1]$. -/
theorem ouebIshikawaFactor_mem {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ouebIshikawaFactor α₁ α₂ a b k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ouebIshikawaFactor_apply]
  have h1 := one_sub_add_mul_mem hα₁ (ha k)
  refine ⟨?_, ?_⟩
  · have : 0 ≤ α₂ * b k * (1 - a k + α₁ * a k) :=
      mul_nonneg (mul_nonneg hα₂.1 (hb k).1) h1.1
    linarith [(hb k).2]
  · have : α₂ * b k * (1 - a k + α₁ * a k) ≤ b k :=
      (mul_le_of_le_one_right (mul_nonneg hα₂.1 (hb k).1) h1.2).trans
        (mul_le_of_le_one_left (hb k).1 hα₂.2)
    linarith

/-- Nonnegativity of `ouebIshikawa`. -/
theorem ouebIshikawa_nonneg {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ ouebIshikawa α₁ α₂ a b n :=
  Finset.prod_nonneg fun k _ ↦ (ouebIshikawaFactor_mem hα₁ hα₂ ha hb k).1

/-- Optimal upper error bound (OUEB) for the Ishikawa process (`\label{U-IA}`): for any convex
nonempty $\Omega$ in a real normed space, $\alpha_1, \alpha_2 \in [0, 1]$, and
$(a_n), (b_n) \subseteq [0, 1]$, `ouebIshikawa α₁ α₂ a b` is an OUEB on $\Omega$. -/
theorem isOptimalUpperErrorBoundOn_ishikawa {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} (hΩne : Ω.Nonempty) (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) :
    IsOptimalUpperErrorBoundOn Ω α₁ α₂ (ishikawaStep a b) (ouebIshikawa α₁ α₂ a b) := by
  refine ⟨⟨ouebIshikawa_nonneg hα₁ hα₂ ha hb, fun T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n ↦ ?_⟩, ?_⟩
  · obtain ⟨hxStar_mem, hxStar_fp₁, hxStar_fp₂⟩ := mem_commonFixedPointsOn_iff.mp hxStar
    have hmem : ∀ m : ℕ, iterSeq (ishikawaStep a b) T₁ T₂ x₀ m ∈ Ω :=
      iterSeq_mem (fun k ↦ mapsTo_ishikawaStep hΩconv ha hb hT₁.mapsTo hT₂.mapsTo k) hx₀
    have hstep : ∀ k : ℕ, ‖iterSeq (ishikawaStep a b) T₁ T₂ x₀ (k + 1) - xStar‖ ≤
        ouebIshikawaFactor α₁ α₂ a b k * ‖iterSeq (ishikawaStep a b) T₁ T₂ x₀ k - xStar‖ := by
      intro k
      set x := iterSeq (ishikawaStep a b) T₁ T₂ x₀ k
      set y := krasnoselskiiAvg (a k) T₁ x
      obtain ⟨hy_mem, hy_bound⟩ := krasnoselskiiAvg_step_mem_and_bound hΩconv hT₁ (ha k) (hmem k)
        hxStar_mem hxStar_fp₁
      have hx_diff : iterSeq (ishikawaStep a b) T₁ T₂ x₀ (k + 1) - xStar =
          (1 - b k) • (x - xStar) + b k • (T₂ y - T₂ xStar) := by
        rw [iterSeq_succ, ishikawaStep_apply, hxStar_fp₂.eq]
        module
      rw [hx_diff]
      calc ‖(1 - b k) • (x - xStar) + b k • (T₂ y - T₂ xStar)‖
          ≤ ‖(1 - b k) • (x - xStar)‖ + ‖b k • (T₂ y - T₂ xStar)‖ := norm_add_le _ _
        _ = (1 - b k) * ‖x - xStar‖ + b k * ‖T₂ y - T₂ xStar‖ := by
            rw [norm_smul_of_nonneg (sub_nonneg.mpr (hb k).2), norm_smul_of_nonneg (hb k).1]
        _ ≤ (1 - b k) * ‖x - xStar‖ + b k * (α₂ * ‖y - xStar‖) := by
            gcongr; exacts [(hb k).1, hT₂.norm_sub_le hy_mem hxStar_mem]
        _ ≤ (1 - b k) * ‖x - xStar‖ + b k * (α₂ * ((1 - a k + α₁ * a k) * ‖x - xStar‖)) := by
            gcongr; exacts [(hb k).1, hα₂.1]
        _ = ouebIshikawaFactor α₁ α₂ a b k * ‖x - xStar‖ := by
            rw [ouebIshikawaFactor_apply]; ring
    induction n with
    | zero => simpa [ouebIshikawa_apply] using hstep 0
    | succ k ih =>
      rw [ouebIshikawa_apply, Finset.prod_range_succ, mul_right_comm,
        mul_comm _ (ouebIshikawaFactor α₁ α₂ a b (k + 1))]
      exact (hstep (k + 1)).trans (mul_le_mul_of_nonneg_left ih
        (ouebIshikawaFactor_mem hα₁ hα₂ ha hb (k + 1)).1)
  · refine exists_clamped_line_witness hΩne hΩconv hα₁ hα₂
      (abs_of_nonneg hα₁.1) (abs_of_nonneg hα₂.1) (ishikawaStep a b)
      (ouebIshikawaFactor α₁ α₂ a b) (ouebIshikawaFactor_mem hα₁ hα₂ ha hb) ?_
    intro xStar u r T₁ T₂ hT₁ hT₂ k t ht
    obtain ⟨hy, hbound⟩ := krasnoselskiiAvg_line_eq hα₁ (abs_of_nonneg hα₁.1) (ha k) hT₁ ht
    rw [ishikawaStep_apply, hy, hT₂ _ hbound, ouebIshikawaFactor_apply]
    module

private lemma one_sub_ouebIshikawaFactor_eq (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    1 - ouebIshikawaFactor α₁ α₂ a b k = b k * ((1 - α₂) + α₂ * (1 - α₁) * a k) := by
  rw [ouebIshikawaFactor_apply]
  ring

private lemma summable_one_sub_ouebIshikawaFactor_iff {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k ↦ 1 - ouebIshikawaFactor α₁ α₂ a b k) ↔
      Summable (fun k ↦ (1 - α₂) * b k + if α₂ = 1 then (1 - α₁) * (a k * b k) else 0) := by
  by_cases h2 : α₂ = 1
  · subst h2
    simp only [one_sub_ouebIshikawaFactor_eq, ite_true]
    have heq : (fun k ↦ b k * (1 - 1 + 1 * (1 - α₁) * a k)) =
        (fun k ↦ (1 - 1) * b k + (1 - α₁) * (a k * b k)) := by
      ext k; ring
    rw [heq]
  · have h2_lt : α₂ < 1 := lt_of_le_of_ne hα₂.2 h2
    have h2_pos : 0 < 1 - α₂ := sub_pos.mpr h2_lt
    simp only [one_sub_ouebIshikawaFactor_eq, h2, ite_false, add_zero]
    have h_le_b : ∀ k : ℕ, (1 - α₂) * b k ≤ b k * ((1 - α₂) + α₂ * (1 - α₁) * a k) := fun k ↦ by
      have : 0 ≤ b k * (α₂ * (1 - α₁) * a k) :=
        mul_nonneg (hb k).1 (mul_nonneg (mul_nonneg hα₂.1 (sub_nonneg.mpr hα₁.2)) (ha k).1)
      linarith
    have hb_le_one : ∀ k : ℕ, b k * ((1 - α₂) + α₂ * (1 - α₁) * a k) ≤ b k := fun k ↦ by
      have hcoef : (1 - α₂) + α₂ * (1 - α₁) * a k ≤ 1 := by
        have h1 : α₂ * (1 - α₁) * a k ≤ α₂ :=
          (mul_le_of_le_one_right (mul_nonneg hα₂.1 (sub_nonneg.mpr hα₁.2)) (ha k).2).trans
            (mul_le_of_le_one_right hα₂.1 (by linarith [hα₁.1]))
        linarith
      nlinarith [(hb k).1]
    have hnn : ∀ k : ℕ, 0 ≤ b k * ((1 - α₂) + α₂ * (1 - α₁) * a k) := fun k ↦ by
      rw [← one_sub_ouebIshikawaFactor_eq]
      exact sub_nonneg.mpr (ouebIshikawaFactor_mem hα₁ hα₂ ha hb k).2
    rw [summable_mul_left_iff h2_pos.ne']
    exact ⟨fun hsum ↦ (summable_mul_left_iff h2_pos.ne').mp
        (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg h2_pos.le (hb k).1) h_le_b hsum),
      fun hsum ↦ Summable.of_nonneg_of_le hnn hb_le_one hsum⟩

/-- Exact zero-limit characterization of `ouebIshikawa` for arbitrary
$(a_k), (b_k) \subseteq [0, 1]$, including vanishing-factor cases. -/
theorem tendsto_ouebIshikawa_zero_iff {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (ouebIshikawa α₁ α₂ a b) atTop (𝓝 0) ↔
      (∃ k : ℕ, ouebIshikawaFactor α₁ α₂ a b k = 0) ∨
        ¬ Summable (fun k ↦ (1 - α₂) * b k + if α₂ = 1 then (1 - α₁) * (a k * b k) else 0) := by
  have hd : ∀ k : ℕ, 1 - ouebIshikawaFactor α₁ α₂ a b k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hm := ouebIshikawaFactor_mem hα₁ hα₂ ha hb k
    exact ⟨sub_nonneg.mpr hm.2, sub_le_self 1 hm.1⟩
  have heq : ouebIshikawa α₁ α₂ a b =
      fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - (1 - ouebIshikawaFactor α₁ α₂ a b k)) := by
    ext n; simp [ouebIshikawa_apply]
  rw [heq, tendsto_prod_range_one_sub_zero_iff_mem_Icc hd,
    summable_one_sub_ouebIshikawaFactor_iff hα₁ hα₂ ha hb]
  refine or_congr ?_ Iff.rfl
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- Zero-limit characterization of `ouebIshikawa` under positive step factors
`∀ k, 0 < ouebIshikawaFactor α₁ α₂ a b k` (`\label{U-IA-0}`): `ouebIshikawa α₁ α₂ a b` tends to
$0$ iff $(1 - \alpha_2) \sum b_k + \chi_{\{\alpha_2=1\}}(1 - \alpha_1)\sum a_k b_k = +\infty$. -/
theorem tendsto_ouebIshikawa_zero_iff_of_pos {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : ℕ, 0 < ouebIshikawaFactor α₁ α₂ a b k) :
    Tendsto (ouebIshikawa α₁ α₂ a b) atTop (𝓝 0) ↔
      ¬ Summable (fun k ↦ (1 - α₂) * b k + if α₂ = 1 then (1 - α₁) * (a k * b k) else 0) := by
  rw [tendsto_ouebIshikawa_zero_iff hα₁ hα₂ ha hb]
  exact or_iff_right fun ⟨k, hk⟩ ↦ (hpos k).ne' hk

/-- Zero-limit characterization of `ouebIshikawa` when $\alpha_2 \in [0, 1)$ and all step
factors are positive (`\label{U-IA-1st}`):
$\lim_{n \to \infty} \mathcal{U}_n^{\mathrm{I}} = 0 \iff \sum_{k=0}^\infty b_k = +\infty$. -/
theorem tendsto_ouebIshikawa_zero_iff_of_lt_one {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) (hα₂lt : α₂ < 1)
    {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : ℕ, 0 < ouebIshikawaFactor α₁ α₂ a b k) :
    Tendsto (ouebIshikawa α₁ α₂ a b) atTop (𝓝 0) ↔ ¬ Summable b := by
  rw [tendsto_ouebIshikawa_zero_iff_of_pos hα₁ hα₂ ha hb hpos]
  simp [hα₂lt.ne, summable_mul_left_iff (sub_pos.mpr hα₂lt).ne']

/-- Zero-limit characterization of `ouebIshikawa` when $\alpha_2 = 1$, $\alpha_1 \in [0, 1)$, and
all step factors are positive (`\label{U-IA-2sd}`):
$\lim_{n \to \infty} \mathcal{U}_n^{\mathrm{I}} = 0 \iff \sum_{k=0}^\infty a_k b_k = +\infty$. -/
theorem tendsto_ouebIshikawa_zero_iff_of_eq_one {α₁ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₁lt : α₁ < 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : ℕ, 0 < ouebIshikawaFactor α₁ 1 a b k) :
    Tendsto (ouebIshikawa α₁ 1 a b) atTop (𝓝 0) ↔ ¬ Summable (fun k ↦ a k * b k) := by
  rw [tendsto_ouebIshikawa_zero_iff_of_pos hα₁ ⟨zero_le_one, le_rfl⟩ ha hb hpos]
  simp [summable_mul_left_iff (sub_pos.mpr hα₁lt).ne']

/-- Unconditional sufficiency for $\mathcal{U}_n^{\mathrm{I}} \to 0$ when $\alpha_2 < 1$ and
$\sum b_k = +\infty$ (without assuming positive factors). -/
theorem tendsto_ouebIshikawa_zero_of_lt_one_of_not_summable {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) (hα₂lt : α₂ < 1)
    {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ¬ Summable b) :
    Tendsto (ouebIshikawa α₁ α₂ a b) atTop (𝓝 0) := by
  refine (tendsto_ouebIshikawa_zero_iff hα₁ hα₂ ha hb).mpr (Or.inr ?_)
  simpa [hα₂lt.ne, summable_mul_left_iff (sub_pos.mpr hα₂lt).ne'] using hsum

/-- Unconditional sufficiency for $\mathcal{U}_n^{\mathrm{I}} \to 0$ when $\alpha_2 = 1$,
$\alpha_1 < 1$, and $\sum a_k b_k = +\infty$ (without assuming positive factors). -/
theorem tendsto_ouebIshikawa_zero_of_eq_one_of_not_summable {α₁ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₁lt : α₁ < 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ¬ Summable (fun k ↦ a k * b k)) :
    Tendsto (ouebIshikawa α₁ 1 a b) atTop (𝓝 0) := by
  refine (tendsto_ouebIshikawa_zero_iff hα₁ ⟨zero_le_one, le_rfl⟩ ha hb).mpr (Or.inr ?_)
  simpa [summable_mul_left_iff (sub_pos.mpr hα₁lt).ne'] using hsum

end IshikawaOUEB

section IshikawaOLEB

/-- Single-step lower factor $1 - b_k - \alpha_2 b_k (1 - a_k + \alpha_1 a_k)$ of the Ishikawa OLEB
sequence (`\label{L-IB}`). -/
def olebIshikawaFactor (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - b k - α₂ * b k * (1 - a k + α₁ * a k)

/-- Definitional equality for `olebIshikawaFactor`. -/
theorem olebIshikawaFactor_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    olebIshikawaFactor α₁ α₂ a b k = 1 - b k - α₂ * b k * (1 - a k + α₁ * a k) := rfl

/-- Evaluation formula for `olebIshikawaFactor`. -/
@[simp, grind =]
theorem olebIshikawaFactor_apply (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    olebIshikawaFactor α₁ α₂ a b k = 1 - b k - α₂ * b k * (1 - a k + α₁ * a k) := rfl

/-- Optimal lower error bound sequence $\mathcal{L}_n^{\mathrm{I}}$ for the Ishikawa iterative
process (`\label{L-IB}`). -/
def olebIshikawa (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), olebIshikawaFactor α₁ α₂ a b k

/-- Definitional equality for `olebIshikawa`. -/
theorem olebIshikawa_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    olebIshikawa α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), olebIshikawaFactor α₁ α₂ a b k := rfl

/-- Evaluation formula for `olebIshikawa`. -/
@[simp, grind =]
theorem olebIshikawa_apply (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    olebIshikawa α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), olebIshikawaFactor α₁ α₂ a b k := rfl

private lemma olebIshikawaFactor_le_one {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    olebIshikawaFactor α₁ α₂ a b k ≤ 1 := by
  rw [olebIshikawaFactor_apply]
  have h1 := one_sub_add_mul_mem hα₁ (ha k)
  have : 0 ≤ α₂ * b k * (1 - a k + α₁ * a k) := mul_nonneg (mul_nonneg hα₂.1 (hb k).1) h1.1
  linarith [(hb k).1]

/-- Positivity of `olebIshikawa` under `\label{A-theo-IB}`. -/
theorem olebIshikawa_pos {α₁ α₂ : ℝ} {a b : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < olebIshikawaFactor α₁ α₂ a b k) (n : ℕ) :
    0 < olebIshikawa α₁ α₂ a b n :=
  Finset.prod_pos fun k _ ↦ hpos k

/-- Optimal lower error bound (OLEB) for the Ishikawa process (`\label{L-IB}`): for any convex
nonempty $\Omega$ in a real normed space, $\alpha_1, \alpha_2 \in [0, 1]$,
$(a_n), (b_n) \subseteq [0, 1]$, and positive factors `\label{A-theo-IB}`,
`olebIshikawa α₁ α₂ a b` is an OLEB on $\Omega$. -/
theorem isOptimalLowerErrorBoundOn_ishikawa {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} (hΩne : Ω.Nonempty) (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : ℕ, 0 < olebIshikawaFactor α₁ α₂ a b k) :
    IsOptimalLowerErrorBoundOn Ω α₁ α₂ (ishikawaStep a b) (olebIshikawa α₁ α₂ a b) := by
  refine ⟨⟨fun n ↦ (olebIshikawa_pos hpos n).le,
      fun T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n ↦ ?_⟩, ?_⟩
  · obtain ⟨hxStar_mem, hxStar_fp₁, hxStar_fp₂⟩ := mem_commonFixedPointsOn_iff.mp hxStar
    have hmem : ∀ m : ℕ, iterSeq (ishikawaStep a b) T₁ T₂ x₀ m ∈ Ω :=
      iterSeq_mem (fun k ↦ mapsTo_ishikawaStep hΩconv ha hb hT₁.mapsTo hT₂.mapsTo k) hx₀
    have hstep : ∀ k : ℕ,
        olebIshikawaFactor α₁ α₂ a b k * ‖iterSeq (ishikawaStep a b) T₁ T₂ x₀ k - xStar‖ ≤
          ‖iterSeq (ishikawaStep a b) T₁ T₂ x₀ (k + 1) - xStar‖ := by
      intro k
      set x := iterSeq (ishikawaStep a b) T₁ T₂ x₀ k
      set y := krasnoselskiiAvg (a k) T₁ x
      obtain ⟨hy_mem, hy_bound⟩ := krasnoselskiiAvg_step_mem_and_bound hΩconv hT₁ (ha k) (hmem k)
        hxStar_mem hxStar_fp₁
      have hx_diff : iterSeq (ishikawaStep a b) T₁ T₂ x₀ (k + 1) - xStar =
          (1 - b k) • (x - xStar) + b k • (T₂ y - T₂ xStar) := by
        rw [iterSeq_succ, ishikawaStep_apply, hxStar_fp₂.eq]
        module
      rw [hx_diff]
      calc olebIshikawaFactor α₁ α₂ a b k * ‖x - xStar‖
          = (1 - b k) * ‖x - xStar‖ - b k * (α₂ * ((1 - a k + α₁ * a k) * ‖x - xStar‖)) := by
            rw [olebIshikawaFactor_apply]; ring
        _ ≤ (1 - b k) * ‖x - xStar‖ - b k * (α₂ * ‖y - xStar‖) := by
            gcongr; exacts [(hb k).1, hα₂.1]
        _ ≤ (1 - b k) * ‖x - xStar‖ - b k * ‖T₂ y - T₂ xStar‖ := by
            gcongr; exacts [(hb k).1, hT₂.norm_sub_le hy_mem hxStar_mem]
        _ = ‖(1 - b k) • (x - xStar)‖ - ‖b k • (T₂ y - T₂ xStar)‖ := by
            rw [norm_smul_of_nonneg (sub_nonneg.mpr (hb k).2), norm_smul_of_nonneg (hb k).1]
        _ ≤ ‖(1 - b k) • (x - xStar) + b k • (T₂ y - T₂ xStar)‖ := norm_sub_norm_add_le _ _
    induction n with
    | zero => simpa [olebIshikawa_apply] using hstep 0
    | succ k ih =>
      rw [olebIshikawa_apply, Finset.prod_range_succ, mul_right_comm,
        mul_comm _ (olebIshikawaFactor α₁ α₂ a b (k + 1))]
      exact (mul_le_mul_of_nonneg_left ih (hpos (k + 1)).le).trans (hstep (k + 1))
  · refine exists_clamped_line_witness hΩne hΩconv hα₁ hα₂
      (abs_of_nonneg hα₁.1) (by rw [abs_neg, abs_of_nonneg hα₂.1]) (ishikawaStep a b)
      (olebIshikawaFactor α₁ α₂ a b)
      (fun k ↦ ⟨(hpos k).le, olebIshikawaFactor_le_one hα₁ hα₂ ha hb k⟩) ?_
    intro xStar u r T₁ T₂ hT₁ hT₂ k t ht
    obtain ⟨hy, hbound⟩ := krasnoselskiiAvg_line_eq hα₁ (abs_of_nonneg hα₁.1) (ha k) hT₁ ht
    rw [ishikawaStep_apply, hy, hT₂ _ hbound, olebIshikawaFactor_apply]
    module

/-- Zero-limit characterization of `olebIshikawa` under `\label{A-theo-IB}` (`\label{L-IB-1}`):
for $\alpha_1, \alpha_2 \in [0, 1]$ and $(a_n), (b_n) \subseteq [0, 1]$ with positive factors,
$\lim_{n \to \infty} \mathcal{L}_n^{\mathrm{I}} = 0 \iff \sum_{k=0}^\infty b_k = +\infty$. -/
theorem tendsto_olebIshikawa_zero_iff {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : ℕ, 0 < olebIshikawaFactor α₁ α₂ a b k) :
    Tendsto (olebIshikawa α₁ α₂ a b) atTop (𝓝 0) ↔ ¬ Summable b := by
  let d : ℕ → ℝ := fun k ↦ 1 - olebIshikawaFactor α₁ α₂ a b k
  have hd : ∀ k : ℕ, d k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦
    ⟨sub_nonneg.mpr (olebIshikawaFactor_le_one hα₁ hα₂ ha hb k),
      sub_lt_self 1 (hpos k)⟩
  have heq : olebIshikawa α₁ α₂ a b = fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - d k) := by
    ext n; simp [olebIshikawa_apply, d]
  rw [heq, tendsto_prod_range_one_sub_zero_iff hd]
  have hb_le_d : ∀ k : ℕ, b k ≤ d k := fun k ↦ by
    change b k ≤ 1 - olebIshikawaFactor α₁ α₂ a b k
    rw [olebIshikawaFactor_apply]
    have h1 := one_sub_add_mul_mem hα₁ (ha k)
    have : 0 ≤ α₂ * b k * (1 - a k + α₁ * a k) := mul_nonneg (mul_nonneg hα₂.1 (hb k).1) h1.1
    linarith
  have hd_le_2b : ∀ k : ℕ, d k ≤ 2 * b k := fun k ↦ by
    change 1 - olebIshikawaFactor α₁ α₂ a b k ≤ 2 * b k
    rw [olebIshikawaFactor_apply]
    have h1 := one_sub_add_mul_mem hα₁ (ha k)
    have : α₂ * b k * (1 - a k + α₁ * a k) ≤ b k :=
      (mul_le_of_le_one_right (mul_nonneg hα₂.1 (hb k).1) h1.2).trans
        (mul_le_of_le_one_left (hb k).1 hα₂.2)
    linarith
  exact not_congr ⟨fun hsum ↦ Summable.of_nonneg_of_le (fun k ↦ (hb k).1) hb_le_d hsum,
    fun hsum ↦ Summable.of_nonneg_of_le (fun k ↦ (hd k).1) hd_le_2b (hsum.mul_left 2)⟩

end IshikawaOLEB

section ModIshikawaOUEB

/-- Single-step contraction factor $(1 - a_k + \alpha_1 a_k)(1 - b_k + \alpha_2 b_k)$ of the
modified Ishikawa OUEB sequence (`\label{U-IM-A}`). -/
def ouebModIshikawaFactor (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - a k + α₁ * a k) * (1 - b k + α₂ * b k)

/-- Definitional equality for `ouebModIshikawaFactor`. -/
theorem ouebModIshikawaFactor_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    ouebModIshikawaFactor α₁ α₂ a b k = (1 - a k + α₁ * a k) * (1 - b k + α₂ * b k) := rfl

/-- Evaluation formula for `ouebModIshikawaFactor`. -/
@[simp, grind =]
theorem ouebModIshikawaFactor_apply (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    ouebModIshikawaFactor α₁ α₂ a b k = (1 - a k + α₁ * a k) * (1 - b k + α₂ * b k) := rfl

/-- Optimal upper error bound sequence $\mathcal{U}_n^{\mathrm{IM}}$ for the modified Ishikawa
iterative process (`\label{U-IM-A}`). -/
def ouebModIshikawa (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), ouebModIshikawaFactor α₁ α₂ a b k

/-- Definitional equality for `ouebModIshikawa`. -/
theorem ouebModIshikawa_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    ouebModIshikawa α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ouebModIshikawaFactor α₁ α₂ a b k := rfl

/-- Evaluation formula for `ouebModIshikawa`. -/
@[simp, grind =]
theorem ouebModIshikawa_apply (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    ouebModIshikawa α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), ouebModIshikawaFactor α₁ α₂ a b k := rfl

/-- Membership of the modified Ishikawa OUEB single-step factor in $[0, 1]$. -/
theorem ouebModIshikawaFactor_mem {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ouebModIshikawaFactor α₁ α₂ a b k ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := one_sub_add_mul_mem hα₁ (ha k)
  have h2 := one_sub_add_mul_mem hα₂ (hb k)
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Nonnegativity of `ouebModIshikawa`. -/
theorem ouebModIshikawa_nonneg {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ ouebModIshikawa α₁ α₂ a b n :=
  Finset.prod_nonneg fun k _ ↦ (ouebModIshikawaFactor_mem hα₁ hα₂ ha hb k).1

/-- Optimal upper error bound (OUEB) for the modified Ishikawa process (`\label{U-IM-A}`): for any
convex nonempty $\Omega$ in a real normed space, $\alpha_1, \alpha_2 \in [0, 1]$, and
$(a_n), (b_n) \subseteq [0, 1]$, `ouebModIshikawa α₁ α₂ a b` is an OUEB on $\Omega$. -/
theorem isOptimalUpperErrorBoundOn_modifiedIshikawa {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩne : Ω.Nonempty) (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) :
    IsOptimalUpperErrorBoundOn Ω α₁ α₂ (modifiedIshikawaStep a b) (ouebModIshikawa α₁ α₂ a b) := by
  refine ⟨⟨ouebModIshikawa_nonneg hα₁ hα₂ ha hb, fun T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n ↦ ?_⟩, ?_⟩
  · obtain ⟨hxStar_mem, hxStar_fp₁, hxStar_fp₂⟩ := mem_commonFixedPointsOn_iff.mp hxStar
    have hmem : ∀ m : ℕ, iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ m ∈ Ω :=
      iterSeq_mem (fun k ↦ mapsTo_modifiedIshikawaStep hΩconv ha hb hT₁.mapsTo hT₂.mapsTo k) hx₀
    have hstep : ∀ k : ℕ, ‖iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (k + 1) - xStar‖ ≤
        ouebModIshikawaFactor α₁ α₂ a b k *
          ‖iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ k - xStar‖ := by
      intro k
      set x := iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ k
      set y := krasnoselskiiAvg (a k) T₁ x
      obtain ⟨hy_mem, hy_bound⟩ := krasnoselskiiAvg_step_mem_and_bound hΩconv hT₁ (ha k) (hmem k)
        hxStar_mem hxStar_fp₁
      have hx_bound : ‖krasnoselskiiAvg (b k) T₂ y - xStar‖ ≤
          (1 - b k + α₂ * b k) * ‖y - xStar‖ :=
        norm_krasnoselskiiAvg_sub_le hT₂ (hb k) hy_mem hxStar_mem hxStar_fp₂
      rw [iterSeq_succ, modifiedIshikawaStep_apply]
      calc ‖krasnoselskiiAvg (b k) T₂ y - xStar‖
          ≤ (1 - b k + α₂ * b k) * ‖y - xStar‖ := hx_bound
        _ ≤ (1 - b k + α₂ * b k) * ((1 - a k + α₁ * a k) * ‖x - xStar‖) := by
            gcongr
            exact (one_sub_add_mul_mem hα₂ (hb k)).1
        _ = ouebModIshikawaFactor α₁ α₂ a b k * ‖x - xStar‖ := by
            rw [ouebModIshikawaFactor_apply]; ring
    induction n with
    | zero => simpa [ouebModIshikawa_apply] using hstep 0
    | succ k ih =>
      rw [ouebModIshikawa_apply, Finset.prod_range_succ, mul_right_comm,
        mul_comm _ (ouebModIshikawaFactor α₁ α₂ a b (k + 1))]
      exact (hstep (k + 1)).trans (mul_le_mul_of_nonneg_left ih
        (ouebModIshikawaFactor_mem hα₁ hα₂ ha hb (k + 1)).1)
  · refine exists_clamped_line_witness hΩne hΩconv hα₁ hα₂
      (abs_of_nonneg hα₁.1) (abs_of_nonneg hα₂.1) (modifiedIshikawaStep a b)
      (ouebModIshikawaFactor α₁ α₂ a b) (ouebModIshikawaFactor_mem hα₁ hα₂ ha hb) ?_
    intro xStar u r T₁ T₂ hT₁ hT₂ k t ht
    obtain ⟨hy, hbound⟩ := krasnoselskiiAvg_line_eq hα₁ (abs_of_nonneg hα₁.1) (ha k) hT₁ ht
    obtain ⟨hx, _⟩ := krasnoselskiiAvg_line_eq hα₂ (abs_of_nonneg hα₂.1) (hb k) hT₂ hbound
    rw [modifiedIshikawaStep_apply, hy, hx, ouebModIshikawaFactor_apply]
    module

private lemma summable_one_sub_mul_one_sub_iff {u v : ℕ → ℝ}
    (hu : ∀ k : ℕ, u k ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ k : ℕ, v k ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k ↦ 1 - (1 - u k) * (1 - v k)) ↔ Summable (fun k ↦ u k + v k) := by
  have hid : ∀ k : ℕ, 1 - (1 - u k) * (1 - v k) = u k + v k - u k * v k := fun k ↦ by ring
  have hlo : ∀ k : ℕ, (1 / 2 : ℝ) * (u k + v k) ≤ u k + v k - u k * v k := fun k ↦ by
    nlinarith [(hu k).1, (hu k).2, (hv k).1, (hv k).2]
  have hhi : ∀ k : ℕ, u k + v k - u k * v k ≤ u k + v k := fun k ↦ by
    nlinarith [(hu k).1, (hv k).1]
  simp_rw [hid]
  constructor
  · intro hsum
    have h1 := Summable.of_nonneg_of_le (fun k ↦ by linarith [(hu k).1, (hv k).1]) hlo hsum
    exact (summable_mul_left_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp h1
  · intro hsum
    exact Summable.of_nonneg_of_le
      (fun k ↦ by nlinarith [(hu k).1, (hu k).2, (hv k).1, (hv k).2]) hhi hsum

/-- Exact zero-limit characterization of `ouebModIshikawa` for arbitrary
$(a_k), (b_k) \subseteq [0, 1]$, including vanishing-factor cases. -/
theorem tendsto_ouebModIshikawa_zero_iff {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (ouebModIshikawa α₁ α₂ a b) atTop (𝓝 0) ↔
      (∃ k : ℕ, ouebModIshikawaFactor α₁ α₂ a b k = 0) ∨
        ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k) := by
  let u : ℕ → ℝ := fun k ↦ (1 - α₁) * a k
  let v : ℕ → ℝ := fun k ↦ (1 - α₂) * b k
  have hu : ∀ k : ℕ, u k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨mul_nonneg (sub_nonneg.mpr hα₁.2) (ha k).1,
      (mul_le_mul (by linarith [hα₁.1]) (ha k).2 (ha k).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hv : ∀ k : ℕ, v k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨mul_nonneg (sub_nonneg.mpr hα₂.2) (hb k).1,
      (mul_le_mul (by linarith [hα₂.1]) (hb k).2 (hb k).1 zero_le_one).trans_eq (one_mul 1)⟩
  let d : ℕ → ℝ := fun k ↦ 1 - ouebModIshikawaFactor α₁ α₂ a b k
  have hd_eq : ∀ k : ℕ, d k = 1 - (1 - u k) * (1 - v k) := fun k ↦ by
    change 1 - ouebModIshikawaFactor α₁ α₂ a b k = 1 - (1 - u k) * (1 - v k)
    rw [ouebModIshikawaFactor_apply]; dsimp [u, v]; ring
  have hd : ∀ k : ℕ, d k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hm := ouebModIshikawaFactor_mem hα₁ hα₂ ha hb k
    exact ⟨sub_nonneg.mpr hm.2, sub_le_self 1 hm.1⟩
  have heq : ouebModIshikawa α₁ α₂ a b = fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - d k) := by
    ext n; simp [ouebModIshikawa_apply, d]
  rw [heq, tendsto_prod_range_one_sub_zero_iff_mem_Icc hd]
  have hd_sum : Summable d ↔ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k) := by
    have hfun : d = fun k ↦ 1 - (1 - u k) * (1 - v k) := funext hd_eq
    rw [hfun]
    exact summable_one_sub_mul_one_sub_iff hu hv
  rw [hd_sum]
  refine or_congr ?_ Iff.rfl
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by change 1 - ouebModIshikawaFactor α₁ α₂ a b k = 1 at hk; linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by change 1 - ouebModIshikawaFactor α₁ α₂ a b k = 1; linarith⟩⟩

/-- Zero-limit characterization of `ouebModIshikawa` under positive step factors
`∀ k, 0 < ouebModIshikawaFactor α₁ α₂ a b k` (`\label{U-IM-A-1st}`): `ouebModIshikawa α₁ α₂ a b`
tends to $0$ iff $(1 - \alpha_1) \sum a_k + (1 - \alpha_2) \sum b_k = +\infty$. -/
theorem tendsto_ouebModIshikawa_zero_iff_of_pos {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : ℕ, 0 < ouebModIshikawaFactor α₁ α₂ a b k) :
    Tendsto (ouebModIshikawa α₁ α₂ a b) atTop (𝓝 0) ↔
      ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k) := by
  rw [tendsto_ouebModIshikawa_zero_iff hα₁ hα₂ ha hb]
  exact or_iff_right fun ⟨k, hk⟩ ↦ (hpos k).ne' hk

/-- Unconditional sufficiency for $\mathcal{U}_n^{\mathrm{IM}} \to 0$ when
$(1 - \alpha_1) \sum a_k + (1 - \alpha_2) \sum b_k = +\infty$ (without assuming positive
factors). -/
theorem tendsto_ouebModIshikawa_zero_of_not_summable {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k)) :
    Tendsto (ouebModIshikawa α₁ α₂ a b) atTop (𝓝 0) :=
  (tendsto_ouebModIshikawa_zero_iff hα₁ hα₂ ha hb).mpr (Or.inr hsum)

end ModIshikawaOUEB

section ModIshikawaOLEB

/-- Single-step lower factor $(1 - a_k - \alpha_1 a_k)(1 - b_k - \alpha_2 b_k)$ of the modified
Ishikawa OLEB sequence (`\label{L-IM-B}`). -/
def olebModIshikawaFactor (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - a k - α₁ * a k) * (1 - b k - α₂ * b k)

/-- Definitional equality for `olebModIshikawaFactor`. -/
theorem olebModIshikawaFactor_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    olebModIshikawaFactor α₁ α₂ a b k = (1 - a k - α₁ * a k) * (1 - b k - α₂ * b k) := rfl

/-- Evaluation formula for `olebModIshikawaFactor`. -/
@[simp, grind =]
theorem olebModIshikawaFactor_apply (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    olebModIshikawaFactor α₁ α₂ a b k = (1 - a k - α₁ * a k) * (1 - b k - α₂ * b k) := rfl

/-- Optimal lower error bound sequence $\mathcal{L}_n^{\mathrm{IM}}$ for the modified Ishikawa
iterative process (`\label{L-IM-B}`). -/
def olebModIshikawa (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), olebModIshikawaFactor α₁ α₂ a b k

/-- Definitional equality for `olebModIshikawa`. -/
theorem olebModIshikawa_def (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    olebModIshikawa α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), olebModIshikawaFactor α₁ α₂ a b k := rfl

/-- Evaluation formula for `olebModIshikawa`. -/
@[simp, grind =]
theorem olebModIshikawa_apply (α₁ α₂ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    olebModIshikawa α₁ α₂ a b n =
      ∏ k ∈ Finset.range (n + 1), olebModIshikawaFactor α₁ α₂ a b k := rfl

/-- Positivity of `olebModIshikawa` under `\label{A-IM-B}`. -/
theorem olebModIshikawa_pos {α₁ α₂ : ℝ} {a b : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < 1 - a k - α₁ * a k ∧ 0 < 1 - b k - α₂ * b k) (n : ℕ) :
    0 < olebModIshikawa α₁ α₂ a b n :=
  Finset.prod_pos fun k _ ↦ mul_pos (hpos k).1 (hpos k).2

private lemma olebModIshikawaFactor_mem {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : ℕ, 0 < 1 - a k - α₁ * a k ∧ 0 < 1 - b k - α₂ * b k) (k : ℕ) :
    olebModIshikawaFactor α₁ α₂ a b k ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 1 - a k - α₁ * a k ≤ 1 := by linarith [(ha k).1, mul_nonneg hα₁.1 (ha k).1]
  have h2 : 1 - b k - α₂ * b k ≤ 1 := by linarith [(hb k).1, mul_nonneg hα₂.1 (hb k).1]
  exact ⟨(mul_pos (hpos k).1 (hpos k).2).le,
    (mul_le_mul h1 h2 (hpos k).2.le zero_le_one).trans_eq (one_mul 1)⟩

/-- Optimal lower error bound (OLEB) for the modified Ishikawa process (`\label{L-IM-B}`): for
any convex nonempty $\Omega$ in a real normed space, $\alpha_1, \alpha_2 \in [0, 1]$,
$(a_n), (b_n) \subseteq [0, 1]$, and positive factors `\label{A-IM-B}`,
`olebModIshikawa α₁ α₂ a b` is an OLEB on $\Omega$. -/
theorem isOptimalLowerErrorBoundOn_modifiedIshikawa {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩne : Ω.Nonempty) (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : ℕ, 0 < 1 - a k - α₁ * a k ∧ 0 < 1 - b k - α₂ * b k) :
    IsOptimalLowerErrorBoundOn Ω α₁ α₂ (modifiedIshikawaStep a b)
      (olebModIshikawa α₁ α₂ a b) := by
  refine ⟨⟨fun n ↦ (olebModIshikawa_pos hpos n).le,
      fun T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n ↦ ?_⟩, ?_⟩
  · obtain ⟨hxStar_mem, hxStar_fp₁, hxStar_fp₂⟩ := mem_commonFixedPointsOn_iff.mp hxStar
    have hmem : ∀ m : ℕ, iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ m ∈ Ω :=
      iterSeq_mem (fun k ↦ mapsTo_modifiedIshikawaStep hΩconv ha hb hT₁.mapsTo hT₂.mapsTo k) hx₀
    have hstep : ∀ k : ℕ,
        olebModIshikawaFactor α₁ α₂ a b k *
          ‖iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ k - xStar‖ ≤
          ‖iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (k + 1) - xStar‖ := by
      intro k
      set x := iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ k
      set y := krasnoselskiiAvg (a k) T₁ x
      have hx_mem : x ∈ Ω := hmem k
      have hy_mem : y ∈ Ω := mapsTo_krasnoselskiiAvg hΩconv hT₁.mapsTo (ha k) hx_mem
      have hy_lower : (1 - a k - α₁ * a k) * ‖x - xStar‖ ≤ ‖y - xStar‖ :=
        le_norm_krasnoselskiiAvg_sub hT₁ (ha k) hx_mem hxStar_mem hxStar_fp₁
      have hx_lower : (1 - b k - α₂ * b k) * ‖y - xStar‖ ≤
          ‖krasnoselskiiAvg (b k) T₂ y - xStar‖ :=
        le_norm_krasnoselskiiAvg_sub hT₂ (hb k) hy_mem hxStar_mem hxStar_fp₂
      rw [iterSeq_succ, modifiedIshikawaStep_apply]
      calc olebModIshikawaFactor α₁ α₂ a b k * ‖x - xStar‖
          = (1 - b k - α₂ * b k) * ((1 - a k - α₁ * a k) * ‖x - xStar‖) := by
            rw [olebModIshikawaFactor_apply]; ring
        _ ≤ (1 - b k - α₂ * b k) * ‖y - xStar‖ :=
            mul_le_mul_of_nonneg_left hy_lower (hpos k).2.le
        _ ≤ ‖krasnoselskiiAvg (b k) T₂ y - xStar‖ := hx_lower
    induction n with
    | zero => simpa [olebModIshikawa_apply] using hstep 0
    | succ k ih =>
      rw [olebModIshikawa_apply, Finset.prod_range_succ, mul_right_comm,
        mul_comm _ (olebModIshikawaFactor α₁ α₂ a b (k + 1))]
      exact (mul_le_mul_of_nonneg_left ih
        (olebModIshikawaFactor_mem hα₁ hα₂ ha hb hpos (k + 1)).1).trans (hstep (k + 1))
  · refine exists_clamped_line_witness hΩne hΩconv hα₁ hα₂
      (by rw [abs_neg, abs_of_nonneg hα₁.1]) (by rw [abs_neg, abs_of_nonneg hα₂.1])
      (modifiedIshikawaStep a b) (olebModIshikawaFactor α₁ α₂ a b)
      (olebModIshikawaFactor_mem hα₁ hα₂ ha hb hpos) ?_
    intro xStar u r T₁ T₂ hT₁ hT₂ k t ht
    obtain ⟨hy, hbound⟩ :=
      krasnoselskiiAvg_line_eq hα₁ (by rw [abs_neg, abs_of_nonneg hα₁.1]) (ha k) hT₁ ht
    obtain ⟨hx, _⟩ :=
      krasnoselskiiAvg_line_eq hα₂ (by rw [abs_neg, abs_of_nonneg hα₂.1]) (hb k) hT₂ hbound
    rw [modifiedIshikawaStep_apply, hy, hx, olebModIshikawaFactor_apply]
    module

/-- Zero-limit characterization of `olebModIshikawa` under `\label{A-IM-B}` (`\label{L-IM-B1}`):
for $\alpha_1, \alpha_2 \in [0, 1]$ and $(a_n), (b_n) \subseteq [0, 1]$ with positive factors,
$\lim_{n \to \infty} \mathcal{L}_n^{\mathrm{IM}} = 0$ iff
$\sum_{k=0}^\infty (a_k + b_k) = +\infty$. -/
theorem tendsto_olebModIshikawa_zero_iff {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : ℕ, 0 < 1 - a k - α₁ * a k ∧ 0 < 1 - b k - α₂ * b k) :
    Tendsto (olebModIshikawa α₁ α₂ a b) atTop (𝓝 0) ↔ ¬ Summable (fun k ↦ a k + b k) := by
  let u : ℕ → ℝ := fun k ↦ (1 + α₁) * a k
  let v : ℕ → ℝ := fun k ↦ (1 + α₂) * b k
  have hu : ∀ k : ℕ, u k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨mul_nonneg (by linarith [hα₁.1]) (ha k).1, by dsimp [u]; linarith [(hpos k).1]⟩
  have hv : ∀ k : ℕ, v k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨mul_nonneg (by linarith [hα₂.1]) (hb k).1, by dsimp [v]; linarith [(hpos k).2]⟩
  let d : ℕ → ℝ := fun k ↦ 1 - olebModIshikawaFactor α₁ α₂ a b k
  have hd_eq : ∀ k : ℕ, d k = 1 - (1 - u k) * (1 - v k) := fun k ↦ by
    change 1 - olebModIshikawaFactor α₁ α₂ a b k = 1 - (1 - u k) * (1 - v k)
    rw [olebModIshikawaFactor_apply]; dsimp [u, v]; ring
  have hd : ∀ k : ℕ, d k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦
    ⟨sub_nonneg.mpr (olebModIshikawaFactor_mem hα₁ hα₂ ha hb hpos k).2,
      sub_lt_self 1 (mul_pos (hpos k).1 (hpos k).2)⟩
  have heq : olebModIshikawa α₁ α₂ a b = fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - d k) := by
    ext n; simp [olebModIshikawa_apply, d]
  rw [heq, tendsto_prod_range_one_sub_zero_iff hd]
  have hd_sum : Summable d ↔ Summable (fun k ↦ u k + v k) := by
    have hfun : d = fun k ↦ 1 - (1 - u k) * (1 - v k) := funext hd_eq
    rw [hfun]
    exact summable_one_sub_mul_one_sub_iff hu hv
  rw [hd_sum]
  refine not_congr ⟨fun hsum ↦ Summable.of_nonneg_of_le (fun k ↦ add_nonneg (ha k).1 (hb k).1)
      (fun k ↦ by
        dsimp [u, v]
        have : 0 ≤ α₁ * a k := mul_nonneg hα₁.1 (ha k).1
        have : 0 ≤ α₂ * b k := mul_nonneg hα₂.1 (hb k).1
        linarith) hsum,
    fun hsum ↦ Summable.of_nonneg_of_le (fun k ↦ add_nonneg (hu k).1 (hv k).1)
      (fun k ↦ by
        dsimp [u, v]
        have : α₁ * a k ≤ a k := mul_le_of_le_one_left (ha k).1 hα₁.2
        have : α₂ * b k ≤ b k := mul_le_of_le_one_left (hb k).1 hα₂.2
        linarith) (hsum.mul_left 2)⟩

end ModIshikawaOLEB

end Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub Aliyev, "The extremal values of the
   ratio of differences of power mean, arithmetic mean, and geometric mean", arXiv:2405.11947,
   https://arxiv.org/abs/2405.11947, DOI: https://doi.org/10.1007/s00009-025-02937-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11947.CurveDerivatives
public import Papers.arxiv_2405_11947.Reduction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Monotonicity Intervals and Extremal Values of `f(x)` (`arXiv:2405.11947`)

Formalizes the Section 3 monotonicity analysis of `f(x) = (g(x) - 1 / n) / (p(x) - 1 / n)` on
`[0, (n - 1)⁻¹]` (`arXiv:2405.11947`, `impan-article-2020Train.tex`), including `f'(x)`, strict
ratio bounds at `μ₁..μ₄`, endpoint comparisons near `0` and `(n - 1)⁻¹`, all five monotonicity
shapes of `fCurve n (1 / α)`, and interior attainment and bounds for `ν₁..ν₄` and `ω₁..ω₄`.
Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_11947.hasDerivAt_fCurve`, `strictRatio_at_right_endpoint`,
  `strictRatio_at_left_endpoint`.
- `Papers.arxiv_2405_11947.exists_fCurve_gt_zero_of_btwn`,
  `exists_fCurve_lt_zero_of_one_two_lt`, `exists_fCurve_gt_end_of_gt_two`.
- `Papers.arxiv_2405_11947.fCurve_shape_neg`, `fCurve_shape_gt_one`,
  `fCurve_shape_half_one_lt`, `fCurve_strictMono_mid`, `fCurve_shape_zero_half_lt`.
- `Papers.arxiv_2405_11947.nu1_attained`..`nu4_attained`,
  `omega1_lt_zero`..`omega4_lt_inv_alpha`.

## Source correspondence & errata

- `impan-article-2020Train.tex`, Section 3 (lines 427–482, 514).
- Errata: None.
-/

public section

open Filter PaperLib Set
open scoped Topology

namespace Papers.arxiv_2405_11947

private lemma cast_sub_one_pos {n : ℕ} (hn : 1 < n) : (0 : ℝ) < (n : ℝ) - 1 := by
  linarith [show (1 : ℝ) < n by exact_mod_cast hn]

private lemma continuousOn_gCurve {n : ℕ} (hn : 1 < n) :
    ContinuousOn (gCurve n) (Set.Icc 0 ((n : ℝ) - 1)⁻¹) := by
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  rw [show gCurve n = fun x ↦ geomMean hn₀ (twoPointTuple n x) from
    funext fun x ↦ (geomMean_twoPointTuple_eq_gCurve hn₀ x).symm]
  exact (continuousOn_geomMean_unitSimplex hn₀).comp (continuous_twoPointTuple n).continuousOn
    fun _ ht ↦ twoPointTuple_mem_unitSimplex hn ht.1 ht.2

private lemma continuousOn_pCurve {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) :
    ContinuousOn (pCurve n r) (Set.Icc 0 ((n : ℝ) - 1)⁻¹) := by
  have hn₀ := Nat.zero_lt_of_lt hn
  rw [show pCurve n r = fun x ↦
      Real.powerMean ((1 / r : ℝ) : EReal) hn₀ (twoPointTuple n x) from
    funext fun x ↦ (powerMean_twoPointTuple_eq_pCurve hn hr0 x).symm]
  exact (continuousOn_powerMean_unitSimplex hr0 hn₀).comp
    (continuous_twoPointTuple n).continuousOn fun _ ht ↦
      twoPointTuple_mem_unitSimplex hn ht.1 ht.2

private lemma r_cases {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    (r < 0 ∨ 1 < r) ∨ (0 < r ∧ r < 1) :=
  hr0.lt_or_gt.elim (fun h ↦ .inl (.inl h)) fun h ↦
    hr1.lt_or_gt.elim (fun h1 ↦ .inr ⟨h, h1⟩) fun h1 ↦ .inl (.inr h1)

private lemma pCurve_sub_inv_neg {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0 ∨ 1 < r)
    {x : ℝ} (hx : x ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) :
    pCurve n r x < (n : ℝ)⁻¹ := by
  have hr0 : r ≠ 0 := hr.elim ne_of_lt fun h ↦ by linarith
  have hinv := inv_mem_Ioo hn
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · simpa only [pCurve_inv hn hr0] using (strictMonoOn_of_deriv_pos (convex_Icc 0 (n : ℝ)⁻¹)
      ((continuousOn_pCurve hn hr0).mono (Set.Icc_subset_Icc_right hinv.2.le)) fun _ ht ↦
        pCurve_deriv_pos_left hn hr (interior_Icc (a := (0 : ℝ)) ▸ ht))
      ⟨hx.1, hlt.le⟩ ⟨hinv.1.le, le_rfl⟩ hlt
  · simpa only [pCurve_inv hn hr0] using (strictAntiOn_of_deriv_neg
      (convex_Icc (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹)
      ((continuousOn_pCurve hn hr0).mono (Set.Icc_subset_Icc_left hinv.1.le)) fun _ ht ↦
        pCurve_deriv_neg_right hn hr (interior_Icc (a := (n : ℝ)⁻¹) ▸ ht))
      ⟨le_rfl, hinv.2.le⟩ ⟨hgt.le, hx.2⟩ hgt

private lemma pCurve_sub_inv_pos {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) :
    (n : ℝ)⁻¹ < pCurve n r x := by
  have hinv := inv_mem_Ioo hn
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · simpa only [pCurve_inv hn hr0.ne'] using (strictAntiOn_of_deriv_neg (convex_Icc 0 (n : ℝ)⁻¹)
      ((continuousOn_pCurve hn hr0.ne').mono (Set.Icc_subset_Icc_right hinv.2.le)) fun _ ht ↦
        pCurve_deriv_neg_left hn hr0 hr1 (interior_Icc (a := (0 : ℝ)) ▸ ht))
      ⟨hx.1, hlt.le⟩ ⟨hinv.1.le, le_rfl⟩ hlt
  · simpa only [pCurve_inv hn hr0.ne'] using (strictMonoOn_of_deriv_pos
      (convex_Icc (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹)
      ((continuousOn_pCurve hn hr0.ne').mono (Set.Icc_subset_Icc_left hinv.1.le)) fun _ ht ↦
        pCurve_deriv_pos_right hn hr0 hr1 (interior_Icc (a := (n : ℝ)⁻¹) ▸ ht))
      ⟨le_rfl, hinv.2.le⟩ ⟨hgt.le, hx.2⟩ hgt

private lemma pCurve_sub_inv_ne_zero {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) :
    pCurve n r x - (n : ℝ)⁻¹ ≠ 0 :=
  (r_cases hr0 hr1).elim (fun h ↦ (sub_neg.mpr (pCurve_sub_inv_neg hn h hx hx_ne)).ne)
    fun ⟨hp0, hl1⟩ ↦ (sub_pos.mpr (pCurve_sub_inv_pos hn hp0 hl1 hx hx_ne)).ne'

/-! ### 1. Derivative formula for `fCurve` and endpoint derivative signs at `μ₁..μ₄` -/

/-- Derivative of `fCurve n r` on `(0, (n - 1)⁻¹) \ {n⁻¹}` (`1 < n`, `r ≠ 0, 1`). -/
theorem hasDerivAt_fCurve {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) :
    HasDerivAt (fCurve n r)
      ((deriv (gCurve n) x / deriv (pCurve n r) x - fCurve n r x) *
        (deriv (pCurve n r) x / (pCurve n r x - (n : ℝ)⁻¹))) x := by
  have hp_sub_ne := pCurve_sub_inv_ne_zero hn hr0 hr1 (Set.Ioo_subset_Icc_self hx) hx_ne
  have hp'_ne := pCurve_deriv_ne_zero hn hr0 hr1 hx hx_ne
  have hev : fCurve n r =ᶠ[𝓝 x]
      fun t ↦ (gCurve n t - (n : ℝ)⁻¹) / (pCurve n r t - (n : ℝ)⁻¹) :=
    Eventually.mono (isOpen_compl_singleton.mem_nhds hx_ne) fun _ ht ↦ fCurve_of_ne_inv r ht
  have hg_d := (hasDerivAt_gCurve hn hx).differentiableAt.hasDerivAt.sub_const (n : ℝ)⁻¹
  have hp_d := (hasDerivAt_pCurve hn hr0 hx).differentiableAt.hasDerivAt.sub_const (n : ℝ)⁻¹
  refine ((hg_d.fun_div hp_d hp_sub_ne).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [fCurve_of_ne_inv r hx_ne]
  generalize pCurve n r x - (n : ℝ)⁻¹ = pp at hp_sub_ne ⊢
  field_simp [hp_sub_ne, hp'_ne]

private lemma continuousAt_deriv_div {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) (hμ_ne : μ ≠ (n : ℝ)⁻¹) :
    ContinuousAt (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) μ :=
  ((continuousOn_gDerivDivPDeriv hn hr0 hr1 μ hμ).continuousAt
    (isOpen_Ioo.mem_nhds hμ)).congr_of_eventuallyEq
    (Eventually.mono (isOpen_compl_singleton.mem_nhds hμ_ne)
      fun _ hx ↦ (gDerivDivPDeriv_of_ne_inv n r hx).symm)

private lemma exists_fCurve_eq_deriv_div {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {u v μ : ℝ} (hu : 0 ≤ u) (hv : v ≤ ((n : ℝ) - 1)⁻¹) (huv : u < v)
    (hμ_end : (μ = v ∧ u = (n : ℝ)⁻¹) ∨ (μ = u ∧ v = (n : ℝ)⁻¹)) :
    ∃ ξ ∈ Set.Ioo u v, fCurve n r μ = deriv (gCurve n) ξ / deriv (pCurve n r) ξ := by
  have hcc := Set.Icc_subset_Icc hu hv; have hoo := Set.Ioo_subset_Ioo hu hv
  obtain ⟨ξ, hξ, hcmvt⟩ := exists_ratio_deriv_eq_ratio_slope (gCurve n) huv
    ((continuousOn_gCurve hn).mono hcc)
    (fun _ ht ↦ (hasDerivAt_gCurve hn (hoo ht)).differentiableAt.differentiableWithinAt)
    (pCurve n r) ((continuousOn_pCurve hn hr0).mono hcc)
    (fun _ ht ↦ (hasDerivAt_pCurve hn hr0 (hoo ht)).differentiableAt.differentiableWithinAt)
  have hξ_ne : ξ ≠ (n : ℝ)⁻¹ := by
    rcases hμ_end with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> linarith [hξ.1, hξ.2]
  have hμ_ne : μ ≠ (n : ℝ)⁻¹ := by rcases hμ_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hμ_cc : μ ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹ := by
    rcases hμ_end with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨ξ, hξ, ?_⟩
  rw [fCurve_of_ne_inv r hμ_ne, div_eq_div_iff (pCurve_sub_inv_ne_zero hn hr0 hr1 hμ_cc hμ_ne)
    (pCurve_deriv_ne_zero hn hr0 hr1 (hoo hξ) hξ_ne)]
  rcases hμ_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [gCurve_inv (Nat.zero_lt_of_lt hn), pCurve_inv hn hr0] at hcmvt; linarith

/-- If `μ ∈ (n⁻¹, (n - 1)⁻¹)` and `g' / p'` is strictly decreasing (resp. increasing) on
`(n⁻¹, μ)`, then `g'(μ) / p'(μ) < f(μ)` (resp. `f(μ) < g'(μ) / p'(μ)`). -/
theorem strictRatio_at_right_endpoint {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) :
    (StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ μ) →
      deriv (gCurve n) μ / deriv (pCurve n r) μ < fCurve n r μ) ∧
    (StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ μ) →
      fCurve n r μ < deriv (gCurve n) μ / deriv (pCurve n r) μ) := by
  have hinv := inv_mem_Ioo hn
  obtain ⟨ξ, hξ, hf_eq⟩ :=
    exists_fCurve_eq_deriv_div hn hr0 hr1 hinv.1.le hμ.2.le hμ.1 (.inl ⟨rfl, rfl⟩)
  have hc := continuousAt_deriv_div hn hr0 hr1 ⟨hinv.1.trans hμ.1, hμ.2⟩ hμ.1.ne'; rw [hf_eq]
  exact ⟨fun h ↦ Real.strictAntiOn_Ioc_of_strictAntiOn_Ioo h hc.continuousWithinAt
      ⟨hξ.1, hξ.2.le⟩ ⟨hμ.1, le_rfl⟩ hξ.2,
    fun h ↦ Real.strictMonoOn_Ioc_of_strictMonoOn_Ioo h hc.continuousWithinAt
      ⟨hξ.1, hξ.2.le⟩ ⟨hμ.1, le_rfl⟩ hξ.2⟩

/-- If `μ ∈ (0, n⁻¹)` and `g' / p'` is strictly decreasing (resp. increasing) on `(μ, n⁻¹)`,
then `f(μ) < g'(μ) / p'(μ)` (resp. `g'(μ) / p'(μ) < f(μ)`). -/
theorem strictRatio_at_left_endpoint {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 (n : ℝ)⁻¹) :
    (StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo μ (n : ℝ)⁻¹) →
      fCurve n r μ < deriv (gCurve n) μ / deriv (pCurve n r) μ) ∧
    (StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo μ (n : ℝ)⁻¹) →
      deriv (gCurve n) μ / deriv (pCurve n r) μ < fCurve n r μ) := by
  have hinv := inv_mem_Ioo hn
  obtain ⟨ξ, hξ, hf_eq⟩ :=
    exists_fCurve_eq_deriv_div hn hr0 hr1 hμ.1.le hinv.2.le hμ.2 (.inr ⟨rfl, rfl⟩)
  have hc := continuousAt_deriv_div hn hr0 hr1 ⟨hμ.1, hμ.2.trans hinv.2⟩ hμ.2.ne; rw [hf_eq]
  exact ⟨fun h ↦ Real.strictAntiOn_Ico_of_strictAntiOn_Ioo h hc.continuousWithinAt
      ⟨le_rfl, hμ.2⟩ ⟨hξ.1.le, hξ.2⟩ hξ.1,
    fun h ↦ Real.strictMonoOn_Ico_of_strictMonoOn_Ioo h hc.continuousWithinAt
      ⟨le_rfl, hμ.2⟩ ⟨hξ.1.le, hξ.2⟩ hξ.1⟩

/-! ### 2. Local endpoint comparison lemmas near `0` and `(n - 1)⁻¹` -/

private lemma gCurve_lower_near_zero {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx0 : 0 < x) (hx_half : x < (2 * (n : ℝ))⁻¹) :
    (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹) * x ^ (1 - (n : ℝ)⁻¹) ≤ gCurve n x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hnt : (n : ℝ) * x < 1 / 2 :=
    (mul_lt_mul_of_pos_left hx_half hn_pos).trans_eq (by field_simp [hn_pos.ne'])
  have hmul : (1 / 2 : ℝ) * x ^ (n - 1) ≤ x ^ (n - 1) * (1 - ((n : ℝ) - 1) * x) :=
    (mul_comm _ (1 / 2 : ℝ)).symm ▸ mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hx0.le _)
  have hrp := Real.rpow_le_rpow (by positivity) hmul (inv_nonneg.mpr hn_pos.le)
  rw [Real.mul_rpow (by positivity) (pow_nonneg hx0.le _)] at hrp
  rw [gCurve_apply]; refine le_trans ?_ hrp
  rw [← Real.rpow_natCast x (n - 1), ← Real.rpow_mul hx0.le, Nat.cast_sub hn.le, Nat.cast_one,
    show ((n : ℝ) - 1) * (n : ℝ)⁻¹ = 1 - (n : ℝ)⁻¹ by field_simp [hn_pos.ne'], mul_comm]

private lemma exists_pos_lt3 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ x, 0 < x ∧ x < a ∧ x < b ∧ x < c :=
  let hm := lt_min ha (lt_min hb hc); let hx := half_lt_self hm
  ⟨min a (min b c) / 2, half_pos hm, hx.trans_le (min_le_left _ _),
    hx.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩

private lemma mul_rpow_lt_of_lt {L C q p₁ p₂ x : ℝ} (hL : 0 < L) (hC : 0 < C) (hq : 0 < q)
    (hx : 0 < x) (hp : p₁ = q + p₂) (hx_bd : x < ((L / C)⁻¹) ^ q⁻¹) :
    L * x ^ p₁ < C * x ^ p₂ := by
  have hA : 0 < L / C := div_pos hL hC
  have hxq : x ^ q < (L / C)⁻¹ := by
    simpa only [← Real.rpow_mul (inv_pos.mpr hA).le, inv_mul_cancel₀ hq.ne', Real.rpow_one] using
      Real.rpow_lt_rpow hx.le hx_bd hq
  calc L * x ^ p₁ = ((L / C) * x ^ q) * (C * x ^ p₂) := by
        rw [hp, Real.rpow_add hx]; field_simp [hC.ne']
    _ < 1 * (C * x ^ p₂) := mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_left hxq hA).trans_eq
        (mul_inv_cancel₀ hA.ne')) (mul_pos hC (Real.rpow_pos_of_pos hx _))
    _ = C * x ^ p₂ := one_mul _

private lemma mul_rpow_lt_mul_gCurve {n : ℕ} (hn : 1 < n) {L K q p x : ℝ} (hL : 0 < L)
    (hK : 0 < K) (hq : 0 < q) (hx : 0 < x) (hx_half : x < (2 * (n : ℝ))⁻¹)
    (hp : p = q + (1 - (n : ℝ)⁻¹))
    (hx_bd : x < ((L / (K * (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹)))⁻¹) ^ q⁻¹) :
    L * x ^ p < K * gCurve n x :=
  (mul_rpow_lt_of_lt hL (mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _))
    hq hx hp hx_bd).trans_le (mul_assoc K _ _ ▸
      mul_le_mul_of_nonneg_left (gCurve_lower_near_zero hn hx hx_half) hK.le)

private lemma rpow_sub_rpow_mvt {r a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ξ ∈ Set.Ioo a b, b ^ r - a ^ r = r * ξ ^ (r - 1) * (b - a) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r)
    (fun t ↦ r * t ^ (r - 1)) hab (continuousOn_id.rpow_const fun t ht ↦
      Or.inl (ha.trans_le ht.1).ne') fun t ht ↦
        Real.hasDerivAt_rpow_const (Or.inl (ha.trans ht.1).ne')
  exact ⟨ξ, hξ, ((eq_div_iff (sub_pos.mpr hab).ne').mp hslope).symm⟩

private lemma fCurve_lt_of_p_gt {n : ℕ} (hn_pos : (0 : ℝ) < n) {r a x : ℝ}
    (ha_ne : a ≠ (n : ℝ)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) (hga : gCurve n a = 0)
    (hpa : (n : ℝ)⁻¹ < pCurve n r a) (hpx : (n : ℝ)⁻¹ < pCurve n r x)
    (h_lt : pCurve n r a - pCurve n r x < (n : ℝ) * (pCurve n r a - (n : ℝ)⁻¹) * gCurve n x) :
    fCurve n r a < fCurve n r x := by
  have hm := mul_lt_mul_of_pos_left h_lt (inv_pos.mpr hn_pos)
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul,
    mul_comm _ (gCurve n x)] at hm
  rw [fCurve_of_ne_inv r ha_ne, fCurve_of_ne_inv r hx_ne, hga, zero_sub,
    div_lt_div_iff₀ (sub_pos.mpr hpa) (sub_pos.mpr hpx)]; linarith

private lemma fCurve_lt_fCurve_of_p_lt {n : ℕ} (hn_pos : (0 : ℝ) < n) {r a x : ℝ}
    (ha_ne : a ≠ (n : ℝ)⁻¹) (hx_ne : x ≠ (n : ℝ)⁻¹) (hga : gCurve n a = 0)
    (hpa : pCurve n r a < (n : ℝ)⁻¹) (hpx : pCurve n r x < (n : ℝ)⁻¹) :
    (pCurve n r x - pCurve n r a < (n : ℝ) * ((n : ℝ)⁻¹ - pCurve n r a) * gCurve n x →
      fCurve n r x < fCurve n r a) ∧
    ((n : ℝ) * ((n : ℝ)⁻¹ - pCurve n r a) * gCurve n x < pCurve n r x - pCurve n r a →
      fCurve n r a < fCurve n r x) := by
  rw [fCurve_of_ne_inv r ha_ne, fCurve_of_ne_inv r hx_ne, hga, zero_sub,
    ← neg_div_neg_eq (-(n : ℝ)⁻¹), neg_neg, neg_sub, ← neg_div_neg_eq (gCurve n x - _),
    neg_sub, neg_sub, div_lt_div_iff₀ (sub_pos.mpr hpx) (sub_pos.mpr hpa),
    div_lt_div_iff₀ (sub_pos.mpr hpa) (sub_pos.mpr hpx)]
  constructor <;> intro h <;> have hm := mul_lt_mul_of_pos_left h (inv_pos.mpr hn_pos) <;>
    · rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hm; nlinarith

/-- Endpoint comparison near `0` for `0 < r < 1`: `f` exceeds `f(0)` immediately to the right of
`0`. -/
theorem exists_fCurve_gt_zero_of_btwn {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {b : ℝ} (hb : b ∈ Set.Ioo 0 (n : ℝ)⁻¹) :
    ∃ x ∈ Set.Ioo 0 b, fCurve n r 0 < fCurve n r x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hn1_pos := cast_sub_one_pos hn; have hinv := inv_mem_Ioo hn
  let M : ℝ := ((n : ℝ) - 1) / ((1 / 2 : ℝ) ^ (1 / r))
  have hp0_gt :=
    pCurve_sub_inv_pos hn hr0 hr1 ⟨le_rfl, (inv_pos.mpr hn1_pos).le⟩ (inv_pos.mpr hn_pos).ne
  let K : ℝ := (n : ℝ) * (pCurve n r 0 - (n : ℝ)⁻¹)
  have hK_pos : 0 < K := mul_pos hn_pos (sub_pos.mpr hp0_gt)
  obtain ⟨x, hx_pos, hxb, hx_half, hx_bd⟩ := exists_pos_lt3 b (2 * (n : ℝ))⁻¹
    (((M / (K * (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹)))⁻¹) ^ n) hb.1 (by positivity)
    (pow_pos (inv_pos.mpr (div_pos (by positivity) (mul_pos hK_pos (by positivity)))) _)
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hx_pos, (hxb.trans hb.2).trans hinv.2⟩
  have hderiv_bd : ∀ t ∈ Set.Ioo 0 x, |deriv (pCurve n r) t| ≤ M := fun t ht ↦ by
    have ht_oo : t ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨ht.1, ht.2.trans hx_oo.2⟩
    have hlast := one_sub_mul_pos hn ht_oo.2
    have hnt : (n : ℝ) * t < 1 / 2 :=
      (mul_lt_mul_of_pos_left (ht.2.trans hx_half) hn_pos).trans_eq (by field_simp [hn_pos.ne'])
    have hexp1 : 0 < 1 / r - 1 := sub_pos.mpr ((one_lt_div hr0).mpr hr1)
    have h1r : 0 < 1 / r := one_div_pos.mpr hr0
    have ht_le1 : t ≤ 1 := ((ht.2.trans hx_half).trans (inv_lt_one_of_one_lt₀ (by linarith))).le
    have hdiff_abs : |t ^ (1 / r - 1) - (1 - ((n : ℝ) - 1) * t) ^ (1 / r - 1)| ≤ 1 :=
      abs_sub_le_iff.mpr
        ⟨by linarith [Real.rpow_le_one ht.1.le ht_le1 hexp1.le,
            Real.rpow_nonneg hlast.le (1 / r - 1)],
          by linarith [Real.rpow_le_one hlast.le (by linarith [mul_pos hn1_pos ht.1]) hexp1.le,
            Real.rpow_nonneg ht.1.le (1 / r - 1)]⟩
    have hS_ge : (1 / 2 : ℝ) ^ (1 / r) ≤
        ((n : ℝ) - 1) * t ^ (1 / r) + (1 - ((n : ℝ) - 1) * t) ^ (1 / r) := by
      linarith [mul_nonneg hn1_pos.le (Real.rpow_nonneg ht.1.le (1 / r)), Real.rpow_le_rpow
        (by norm_num) (by linarith [ht.1] : (1 / 2 : ℝ) ≤ 1 - ((n : ℝ) - 1) * t) h1r.le]
    have hp_le1 : pCurve n r t ≤ 1 := by
      have h1 := Real.rpow_le_one ht.1.le ht_le1 h1r.le
      have h2 := Real.rpow_le_one hlast.le (by linarith [mul_pos hn1_pos ht.1]) h1r.le
      rw [pCurve_of_pos_coords hn r ht_oo.1 ht_oo.2]
      exact Real.rpow_le_one (div_nonneg (add_nonneg (mul_nonneg hn1_pos.le
        (Real.rpow_nonneg ht.1.le _)) (Real.rpow_nonneg hlast.le _)) hn_pos.le)
        ((div_le_one hn_pos).mpr (by nlinarith)) hr0.le
    rw [(hasDerivAt_pCurve hn hr0.ne' ht_oo).deriv, abs_mul, abs_of_pos (pCurve_pos hn r ht_oo),
      abs_div, abs_mul, abs_of_pos hn1_pos,
      abs_of_pos ((by positivity : 0 < (1 / 2 : ℝ) ^ (1 / r)).trans_le hS_ge)]
    exact (mul_le_mul (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hdiff_abs hn1_pos.le) (by positivity) hS_ge)
      hp_le1 (pCurve_pos hn r ht_oo).le (by positivity)).trans_eq (by ring)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (pCurve n r) (deriv (pCurve n r)) hx_pos
    ((continuousOn_pCurve hn hr0.ne').mono (Set.Icc_subset_Icc le_rfl hx_oo.2.le)) fun t ht ↦
      (hasDerivAt_pCurve hn hr0.ne' ⟨ht.1, ht.2.trans hx_oo.2⟩).differentiableAt.hasDerivAt
  have hp_sub : pCurve n r 0 - pCurve n r x ≤ M * x := by
    have h2 : pCurve n r x - pCurve n r 0 = deriv (pCurve n r) ξ * x := by
      rw [hslope]; field_simp [hx_pos.ne']; ring
    nlinarith [neg_le_abs (deriv (pCurve n r) ξ), hderiv_bd ξ hξ]
  have hMx_lt := mul_rpow_lt_mul_gCurve hn (by positivity : 0 < M) hK_pos
    (inv_pos.mpr hn_pos) hx_pos hx_half (show (1 : ℝ) = (n : ℝ)⁻¹ + (1 - (n : ℝ)⁻¹) by ring)
    (by rwa [inv_inv, Real.rpow_natCast])
  exact ⟨x, ⟨hx_pos, hxb⟩, fCurve_lt_of_p_gt hn_pos (inv_pos.mpr hn_pos).ne (hxb.trans hb.2).ne
    (gCurve_zero hn) hp0_gt
    (pCurve_sub_inv_pos hn hr0 hr1 (Set.Ioo_subset_Icc_self hx_oo) (hxb.trans hb.2).ne)
    (hp_sub.trans_lt (by rwa [Real.rpow_one] at hMx_lt))⟩

/-- Endpoint comparison near `0` for `1 < r` and `n < r / (r - 1)`: `f` takes values strictly below
`f(0)` immediately to the right of `0`. -/
theorem exists_fCurve_lt_zero_of_one_two_lt {n : ℕ} (hn : 1 < n) {r : ℝ} (hr1 : 1 < r)
    (hnr : (n : ℝ) < r / (r - 1)) {b : ℝ} (hb : b ∈ Set.Ioo 0 (n : ℝ)⁻¹) :
    ∃ x ∈ Set.Ioo 0 b, fCurve n r x < fCurve n r 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hn1_pos := cast_sub_one_pos hn; have hinv := inv_mem_Ioo hn
  have hr0 : 0 < r := zero_lt_one.trans hr1; let q : ℝ := 1 / r - (1 - (n : ℝ)⁻¹)
  have hq_pos : 0 < q := by
    have h1 : ((n : ℝ) - 1) * r < n := by linarith [(lt_div_iff₀ (sub_pos.mpr hr1)).mp hnr]
    dsimp only [q]; rw [show 1 - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / n by field_simp [hn_pos.ne']]
    exact sub_pos.mpr ((div_lt_div_iff₀ hn_pos hr0).mpr (by linarith))
  have hp0_lt :=
    pCurve_sub_inv_neg hn (.inr hr1) ⟨le_rfl, (inv_pos.mpr hn1_pos).le⟩ (inv_pos.mpr hn_pos).ne
  let L : ℝ := (n : ℝ) ^ (-r) * r * (2 : ℝ) ^ (r - 1) * ((n : ℝ) - 1)
  let K : ℝ := (n : ℝ) * ((n : ℝ)⁻¹ - pCurve n r 0)
  have hK_pos : 0 < K := mul_pos hn_pos (sub_pos.mpr hp0_lt)
  obtain ⟨x, hx_pos, hxb, hx_half, hx_bd⟩ := exists_pos_lt3 b (2 * (n : ℝ))⁻¹
    (min ((((n : ℝ) - 1)⁻¹) ^ r) (((L / (K * (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹)))⁻¹) ^ q⁻¹))
    hb.1 (by positivity) (lt_min (by positivity) (Real.rpow_pos_of_pos
      (inv_pos.mpr (div_pos (by positivity) (mul_pos hK_pos (by positivity)))) _))
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hx_pos, (hxb.trans hb.2).trans hinv.2⟩
  let y : ℝ := ((n : ℝ) - 1) * x ^ (1 / r); have hy_pos : 0 < y := by positivity
  have hy_le1 : y ≤ 1 := by
    have hpow : x ^ (1 / r) ≤ ((n : ℝ) - 1)⁻¹ := by
      simpa only [← Real.rpow_mul (inv_pos.mpr hn1_pos).le, mul_one_div_cancel hr0.ne',
        Real.rpow_one] using
        Real.rpow_le_rpow hx_pos.le (lt_min_iff.mp hx_bd).1.le (one_div_nonneg.mpr hr0.le)
    exact (mul_le_mul_of_nonneg_left hpow hn1_pos.le).trans_eq (mul_inv_cancel₀ hn1_pos.ne')
  have hp_le : pCurve n r x ≤ (n : ℝ) ^ (-r) * (1 + y) ^ r := by
    have hlast := one_sub_mul_pos hn hx_oo.2
    have h1 := Real.rpow_le_one hlast.le (by linarith [mul_nonneg hn1_pos.le hx_pos.le])
      (one_div_nonneg.mpr hr0.le)
    rw [pCurve_of_pos_coords hn r hx_oo.1 hx_oo.2]
    refine (Real.rpow_le_rpow (div_nonneg (by positivity) hn_pos.le) (div_le_div_of_nonneg_right
      (by dsimp only [y]; linarith : ((n : ℝ) - 1) * x ^ (1 / r) +
        (1 - ((n : ℝ) - 1) * x) ^ (1 / r) ≤ 1 + y) hn_pos.le) hr0.le).trans_eq ?_
    rw [Real.div_rpow (by linarith) hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
      mul_comm]
  obtain ⟨ξ, hξ, hslope⟩ := rpow_sub_rpow_mvt (r := r) zero_lt_one (by linarith : (1 : ℝ) < 1 + y)
  have hp_sub_le : pCurve n r x - pCurve n r 0 ≤ L * x ^ (1 / r) := by
    rw [Real.one_rpow, add_sub_cancel_left] at hslope
    have hξ_le2 : ξ ^ (r - 1) ≤ (2 : ℝ) ^ (r - 1) := Real.rpow_le_rpow
      (zero_lt_one.trans hξ.1).le (hξ.2.le.trans (by linarith)) (sub_pos.mpr hr1).le
    rw [pCurve_zero hn hr0.ne', ite_eq_left_iff.mpr (absurd hr0)]
    calc pCurve n r x - (n : ℝ) ^ (-r) ≤ (n : ℝ) ^ (-r) * ((1 + y) ^ r - 1) := by linarith
      _ ≤ (n : ℝ) ^ (-r) * (r * (2 : ℝ) ^ (r - 1) * y) := mul_le_mul_of_nonneg_left
          (hslope ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le2 hr0.le)
            hy_pos.le) (Real.rpow_nonneg hn_pos.le _)
      _ = L * x ^ (1 / r) := by dsimp only [L, y]; ring
  have hLx_lt := mul_rpow_lt_mul_gCurve hn (by positivity : 0 < L) hK_pos hq_pos hx_pos hx_half
    (show 1 / r = q + (1 - (n : ℝ)⁻¹) by dsimp only [q]; ring) (lt_min_iff.mp hx_bd).2
  exact ⟨x, ⟨hx_pos, hxb⟩, (fCurve_lt_fCurve_of_p_lt hn_pos (inv_pos.mpr hn_pos).ne
    (hxb.trans hb.2).ne (gCurve_zero hn) hp0_lt
    (pCurve_sub_inv_neg hn (.inr hr1) (Set.Ioo_subset_Icc_self hx_oo)
      (hxb.trans hb.2).ne)).1 (hp_sub_le.trans_lt hLx_lt)⟩

/-- Endpoint comparison near `(n - 1)⁻¹` for `2 < r` and `n < r`: `f` takes values strictly
above `f((n - 1)⁻¹)` immediately to the left of `(n - 1)⁻¹`. -/
theorem exists_fCurve_gt_end_of_gt_two {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : 2 < r)
    (hnr : (n : ℝ) < r) {a : ℝ} (ha : a ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) :
    ∃ x ∈ Set.Ioo a ((n : ℝ) - 1)⁻¹, fCurve n r ((n : ℝ) - 1)⁻¹ < fCurve n r x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hn1_pos := cast_sub_one_pos hn; have hinv := inv_mem_Ioo hn
  have hr1 : 1 < r := (by linarith); have hr0 : 0 < r := zero_lt_one.trans hr1
  let e : ℝ := ((n : ℝ) - 1)⁻¹; have he_pos : 0 < e := inv_pos.mpr hn1_pos
  have hpe_lt := pCurve_sub_inv_neg hn (.inr hr1) ⟨he_pos.le, le_rfl⟩ hinv.2.ne'
  let S0 : ℝ := ((n : ℝ) - 1) ^ (1 - 1 / r); have hS0_pos : 0 < S0 := by positivity
  let c0 : ℝ := (r / (n : ℝ)) * (S0 / (n : ℝ)) ^ (r - 1)
  let D : ℝ := (n : ℝ) * ((n : ℝ)⁻¹ - pCurve n r e)
  have hD_pos : 0 < D := mul_pos hn_pos (sub_pos.mpr hpe_lt)
  let q : ℝ := (n : ℝ)⁻¹ - 1 / r
  have hq_pos : 0 < q := by
    dsimp only [q]; rw [one_div]; exact sub_pos.mpr ((inv_lt_inv₀ hr0 hn_pos).mpr hnr)
  have hp1r : 0 < 1 - 1 / r := by linarith [(div_lt_one hr0).mpr hr1]
  obtain ⟨u, hu_pos, hu_a, hu_bd1, hu_bd2⟩ := exists_pos_lt3 (1 - ((n : ℝ) - 1) * a)
    ((2 * S0) ^ (-(1 - 1 / r)⁻¹)) (((D / (c0 / 2))⁻¹) ^ q⁻¹) (one_sub_mul_pos hn ha.2)
    (by positivity) (Real.rpow_pos_of_pos (inv_pos.mpr (div_pos hD_pos (by positivity))) _)
  have hu_lt1 : u < 1 := by linarith [mul_pos hn1_pos (hinv.1.trans ha.1)]
  let x : ℝ := e - u / ((n : ℝ) - 1)
  have hx_last : 1 - ((n : ℝ) - 1) * x = u := by dsimp only [x, e]; field_simp [hn1_pos.ne']; ring
  have hax : a < x := lt_of_mul_lt_mul_left (by linarith) hn1_pos.le
  have hxe : x < e := sub_lt_self e (div_pos hu_pos hn1_pos)
  have hx_oo : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨(hinv.1.trans ha.1).trans hax, hxe⟩
  have hg_le : gCurve n x ≤ u ^ ((n : ℝ)⁻¹) := by
    have hxpow : x ^ (n - 1) ≤ 1 := pow_le_one₀ hx_oo.1.le (hxe.le.trans (inv_le_one_of_one_le₀
      (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn])))
    rw [gCurve_apply, hx_last]
    exact Real.rpow_le_rpow (mul_nonneg (pow_nonneg hx_oo.1.le _) hu_pos.le) (by nlinarith)
      (inv_nonneg.mpr hn_pos.le)
  have hterm_ge : S0 - S0 * u ≤ ((n : ℝ) - 1) * x ^ (1 / r) := by
    have hS0_eq : ((n : ℝ) - 1) * e ^ (1 / r) = S0 := by
      dsimp only [S0, e]; rw [Real.inv_rpow hn1_pos.le, ← Real.rpow_neg hn1_pos.le]
      nth_rw 1 [← Real.rpow_one ((n : ℝ) - 1)]; rw [← Real.rpow_add hn1_pos, ← sub_eq_add_neg]
    rw [show x = (1 - u) * e by dsimp only [x, e]; field_simp [hn1_pos.ne'],
      Real.mul_rpow (by linarith) he_pos.le, ← mul_assoc,
      mul_right_comm ((n : ℝ) - 1) ((1 - u) ^ (1 / r)), hS0_eq]
    have h1 : 1 - u ≤ (1 - u) ^ (1 / r) :=
      Real.self_le_rpow_of_le_one (by linarith) (by linarith) ((div_le_one hr0).mpr hr1.le)
    linarith [mul_le_mul_of_nonneg_left h1 hS0_pos.le]
  let S : ℝ := ((n : ℝ) - 1) * x ^ (1 / r) + u ^ (1 / r)
  have hS_sub_ge : (1 / 2 : ℝ) * u ^ (1 / r) ≤ S - S0 := by
    have hu_1r : u ^ (1 - 1 / r) < (2 * S0)⁻¹ := by
      simpa only [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * S0), neg_mul,
        inv_mul_cancel₀ hp1r.ne', Real.rpow_neg_one] using Real.rpow_lt_rpow hu_pos.le hu_bd1 hp1r
    have hS0u : S0 * u ≤ (1 / 2 : ℝ) * u ^ (1 / r) := by
      calc S0 * u = (S0 * u ^ (1 - 1 / r)) * u ^ (1 / r) := by
            rw [mul_assoc, ← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ (1 / 2 : ℝ) * u ^ (1 / r) := mul_le_mul_of_nonneg_right
            ((mul_lt_mul_of_pos_left hu_1r hS0_pos).trans_eq (by field_simp [hS0_pos.ne'])).le
            (Real.rpow_nonneg hu_pos.le _)
    dsimp only [S]; linarith
  have hS_gt : S0 < S := by linarith [(by positivity : 0 < (1 / 2 : ℝ) * u ^ (1 / r))]
  obtain ⟨ξ, hξ, hslope⟩ :=
    rpow_sub_rpow_mvt (r := r) (div_pos hS0_pos hn_pos) (div_lt_div_of_pos_right hS_gt hn_pos)
  have hpx_ge : (c0 / 2) * u ^ (1 / r) ≤ pCurve n r x - pCurve n r e := by
    have hpe_eq : pCurve n r e = (S0 / (n : ℝ)) ^ r := by
      rw [pCurve_inv_sub_one hn hr0.ne', ite_eq_left_iff.mpr (absurd hr0),
        Real.div_rpow hS0_pos.le hn_pos.le]
      congr 1; dsimp only [S0]; rw [← Real.rpow_mul hn1_pos.le]; congr 1; field_simp [hr0.ne']
    have hξ_ge := Real.rpow_le_rpow (div_pos hS0_pos hn_pos).le hξ.1.le (sub_pos.mpr hr1).le
    have hrhs : (S / (n : ℝ)) ^ r - (S0 / (n : ℝ)) ^ r =
        (r / (n : ℝ)) * ξ ^ (r - 1) * (S - S0) := by rw [hslope]; ring
    rw [pCurve_of_pos_coords hn r hx_oo.1 hx_oo.2, hx_last, hpe_eq]
    change c0 / 2 * u ^ (1 / r) ≤ (S / (n : ℝ)) ^ r - (S0 / (n : ℝ)) ^ r
    rw [hrhs]
    calc (c0 / 2) * u ^ (1 / r) = c0 * ((1 / 2 : ℝ) * u ^ (1 / r)) := by ring
      _ ≤ c0 * (S - S0) := mul_le_mul_of_nonneg_left hS_sub_ge (by positivity)
      _ ≤ (r / (n : ℝ)) * ξ ^ (r - 1) * (S - S0) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hξ_ge (by positivity)) (sub_pos.mpr hS_gt).le
  have hD_lt : D * gCurve n x < pCurve n r x - pCurve n r e :=
    (mul_le_mul_of_nonneg_left hg_le hD_pos.le).trans_lt
      ((mul_rpow_lt_of_lt hD_pos (by positivity) hq_pos hu_pos
        (show (n : ℝ)⁻¹ = q + 1 / r by dsimp only [q]; ring) hu_bd2).trans_le hpx_ge)
  exact ⟨x, ⟨hax, hxe⟩, (fCurve_lt_fCurve_of_p_lt hn_pos hinv.2.ne' (ha.1.trans hax).ne'
    (gCurve_inv_sub_one hn) hpe_lt
    (pCurve_sub_inv_neg hn (.inr hr1) (Set.Ioo_subset_Icc_self hx_oo)
      (ha.1.trans hax).ne')).2 hD_lt⟩

/-! ### 3. Monotonicity intervals of `fCurve n (1 / α)` across all regimes -/

private lemma strictMonoOn_Icc_union {f : ℝ → ℝ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (h1 : StrictMonoOn f (Set.Icc a m)) (h2 : StrictMonoOn f (Set.Icc m b)) :
    StrictMonoOn f (Set.Icc a b) := fun _ hx _ hy hxy ↦
  (le_or_gt _ m).elim (fun hym ↦ h1 ⟨hx.1, hxy.le.trans hym⟩ ⟨hy.1, hym⟩ hxy) fun hmy ↦
    (le_or_gt m _).elim (fun hmx ↦ h2 ⟨hmx, hx.2⟩ ⟨hmy.le, hy.2⟩ hxy) fun hxm ↦
      (h1 ⟨hx.1, hxm.le⟩ ⟨ham, le_rfl⟩ hxm).trans (h2 ⟨le_rfl, hmb⟩ ⟨hmy.le, hy.2⟩ hmy)

private lemma strictAntiOn_Icc_union {f : ℝ → ℝ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (h1 : StrictAntiOn f (Set.Icc a m)) (h2 : StrictAntiOn f (Set.Icc m b)) :
    StrictAntiOn f (Set.Icc a b) := fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp
  (strictMonoOn_Icc_union ham hmb (fun _ hu _ hv huv ↦ neg_lt_neg (h1 hu hv huv))
    (fun _ hu _ hv huv ↦ neg_lt_neg (h2 hu hv huv)) hx hy hxy)

private lemma diffOn_gCurve {n : ℕ} (hn : 1 < n) {s : Set ℝ}
    (hs : s ⊆ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) : DifferentiableOn ℝ (gCurve n) s :=
  fun _ ht ↦ (hasDerivAt_gCurve hn (hs ht)).differentiableAt.differentiableWithinAt

private lemma diffOn_pCurve {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) {s : Set ℝ}
    (hs : s ⊆ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) : DifferentiableOn ℝ (pCurve n r) s :=
  fun _ ht ↦ (hasDerivAt_pCurve hn hr0 (hs ht)).differentiableAt.differentiableWithinAt

private lemma fCurve_Icc_of_quotient {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ ((n : ℝ) - 1)⁻¹) (huv : u ≤ v)
    (hninv : (n : ℝ)⁻¹ ∉ Set.Ioo u v) :
    (StrictMonoOn (fun t ↦ (gCurve n t - (n : ℝ)⁻¹) / (pCurve n r t - (n : ℝ)⁻¹))
      (Set.Ioo u v) → StrictMonoOn (fCurve n r) (Set.Icc u v)) ∧
    (StrictAntiOn (fun t ↦ (gCurve n t - (n : ℝ)⁻¹) / (pCurve n r t - (n : ℝ)⁻¹))
      (Set.Ioo u v) → StrictAntiOn (fCurve n r) (Set.Icc u v)) :=
  have hfc := (continuousOn_fCurve hr0 hr1 hn).mono (Set.Icc_subset_Icc hu hv)
  have heq : Set.EqOn (fun t ↦ (gCurve n t - (n : ℝ)⁻¹) / (pCurve n r t - (n : ℝ)⁻¹))
      (fCurve n r) (Set.Ioo u v) := fun _ ht ↦ (fCurve_of_ne_inv r fun h ↦ hninv (h ▸ ht)).symm
  ⟨fun hm ↦ Real.strictMonoOn_Icc_of_strictMonoOn_Ioo
      (fun _ hx _ hy hxy ↦ by rw [← heq hx, ← heq hy]; exact hm hx hy hxy)
      (hfc u (Set.left_mem_Icc.mpr huv)) (hfc v (Set.right_mem_Icc.mpr huv)),
    fun ha ↦ Real.strictAntiOn_Icc_of_strictAntiOn_Ioo
      (fun _ hx _ hy hxy ↦ by rw [← heq hx, ← heq hy]; exact ha hx hy hxy)
      (hfc u (Set.left_mem_Icc.mpr huv)) (hfc v (Set.right_mem_Icc.mpr huv))⟩

private lemma fCurve_mono_left_of {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {a : ℝ} (ha : 0 ≤ a) (han : a < (n : ℝ)⁻¹) :
    (StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo a (n : ℝ)⁻¹) →
      StrictMonoOn (fCurve n r) (Set.Icc a (n : ℝ)⁻¹)) ∧
    (StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo a (n : ℝ)⁻¹) →
      StrictAntiOn (fCurve n r) (Set.Icc a (n : ℝ)⁻¹)) :=
  let hinv := inv_mem_Ioo hn; let hoo := Set.Ioo_subset_Ioo ha hinv.2.le
  let hn₀ := Nat.zero_lt_of_lt hn; let hsub := Set.Icc_subset_Icc ha hinv.2.le
  let hIcc := fCurve_Icc_of_quotient hn hr0 hr1 ha hinv.2.le han.le fun h ↦ h.2.ne rfl
  let hp' : ∀ t ∈ Set.Ioo a (n : ℝ)⁻¹, deriv (pCurve n r) t ≠ 0 :=
    fun _ ht ↦ pCurve_deriv_ne_zero hn hr0 hr1 (hoo ht) ht.2.ne
  let cg := (continuousOn_gCurve hn).mono hsub; let cp := (continuousOn_pCurve hn hr0).mono hsub
  let dg := diffOn_gCurve hn hoo; let dp := diffOn_pCurve hn hr0 hoo
  ⟨fun hm ↦ hIcc.1 (by simpa only [gCurve_inv hn₀, pCurve_inv hn hr0] using
      Real.strictMonoOn_div_sub_right_of_deriv_div cg cp dg dp hp' hm),
    fun ha' ↦ hIcc.2 (by simpa only [gCurve_inv hn₀, pCurve_inv hn hr0] using
      Real.strictAntiOn_div_sub_right_of_deriv_div cg cp dg dp hp' ha')⟩

private lemma fCurve_mono_right_of {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {b : ℝ} (hnb : (n : ℝ)⁻¹ < b) (hb : b ≤ ((n : ℝ) - 1)⁻¹) :
    (StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ b) →
      StrictMonoOn (fCurve n r) (Set.Icc (n : ℝ)⁻¹ b)) ∧
    (StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ b) →
      StrictAntiOn (fCurve n r) (Set.Icc (n : ℝ)⁻¹ b)) :=
  let hinv := inv_mem_Ioo hn; let hoo := Set.Ioo_subset_Ioo hinv.1.le hb
  let hn₀ := Nat.zero_lt_of_lt hn; let hsub := Set.Icc_subset_Icc hinv.1.le hb
  let hIcc := fCurve_Icc_of_quotient hn hr0 hr1 hinv.1.le hb hnb.le fun h ↦ h.1.ne' rfl
  let hp' : ∀ t ∈ Set.Ioo (n : ℝ)⁻¹ b, deriv (pCurve n r) t ≠ 0 :=
    fun _ ht ↦ pCurve_deriv_ne_zero hn hr0 hr1 (hoo ht) ht.1.ne'
  let cg := (continuousOn_gCurve hn).mono hsub; let cp := (continuousOn_pCurve hn hr0).mono hsub
  let dg := diffOn_gCurve hn hoo; let dp := diffOn_pCurve hn hr0 hoo
  ⟨fun hm ↦ hIcc.1 (by simpa only [gCurve_inv hn₀, pCurve_inv hn hr0] using
      Real.strictMonoOn_div_sub_left_of_deriv_div cg cp dg dp hp' hm),
    fun ha' ↦ hIcc.2 (by simpa only [gCurve_inv hn₀, pCurve_inv hn hr0] using
      Real.strictAntiOn_div_sub_left_of_deriv_div cg cp dg dp hp' ha')⟩

private lemma exists_deriv_fCurve_of_lt {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {u v : ℝ} (huv : u < v) (hsub : Set.Icc u v ⊆ Set.Icc 0 ((n : ℝ) - 1)⁻¹)
    (hninv : (n : ℝ)⁻¹ ∉ Set.Ioo u v) :
    (fCurve n r v < fCurve n r u → ∃ ξ ∈ Set.Ioo u v, deriv (fCurve n r) ξ < 0) ∧
    (fCurve n r u < fCurve n r v → ∃ ξ ∈ Set.Ioo u v, 0 < deriv (fCurve n r) ξ) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fCurve n r) (deriv (fCurve n r)) huv
    ((continuousOn_fCurve hr0 hr1 hn).mono hsub) fun t ht ↦ (hasDerivAt_fCurve hn hr0 hr1
      ⟨(hsub (Set.left_mem_Icc.mpr huv.le)).1.trans_lt ht.1,
        ht.2.trans_le (hsub (Set.right_mem_Icc.mpr huv.le)).2⟩
      fun h ↦ hninv (h ▸ ht)).differentiableAt.hasDerivAt
  exact ⟨fun hlt ↦ ⟨ξ, hξ, hslope ▸ div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr huv)⟩,
    fun hlt ↦ ⟨ξ, hξ, hslope ▸ div_pos (sub_pos.mpr hlt) (sub_pos.mpr huv)⟩⟩

private noncomputable abbrev pSubLogDeriv (n : ℕ) (r t : ℝ) : ℝ :=
  deriv (fun s ↦ pCurve n r s - (n : ℝ)⁻¹) t / (pCurve n r t - (n : ℝ)⁻¹)

private lemma pSubLogDeriv_neg_left {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (n : ℝ)⁻¹) : pSubLogDeriv n r t < 0 := by
  have hcc : t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹ := ⟨ht.1.le, (ht.2.trans (inv_mem_Ioo hn).2).le⟩
  rw [pSubLogDeriv, deriv_sub_const]
  rcases r_cases hr0 hr1 with h | ⟨hp0, hl1⟩
  · exact div_neg_of_pos_of_neg (pCurve_deriv_pos_left hn h ht)
      (sub_neg.mpr (pCurve_sub_inv_neg hn h hcc ht.2.ne))
  · exact div_neg_of_neg_of_pos (pCurve_deriv_neg_left hn hp0 hl1 ht)
      (sub_pos.mpr (pCurve_sub_inv_pos hn hp0 hl1 hcc ht.2.ne))

private lemma pSubLogDeriv_pos_right {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) : 0 < pSubLogDeriv n r t := by
  have hcc : t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹ := ⟨((inv_mem_Ioo hn).1.trans ht.1).le, ht.2.le⟩
  rw [pSubLogDeriv, deriv_sub_const]
  rcases r_cases hr0 hr1 with h | ⟨hp0, hl1⟩
  · exact div_pos_of_neg_of_neg (pCurve_deriv_neg_right hn h ht)
      (sub_neg.mpr (pCurve_sub_inv_neg hn h hcc ht.1.ne'))
  · exact div_pos (pCurve_deriv_pos_right hn hp0 hl1 ht)
      (sub_pos.mpr (pCurve_sub_inv_pos hn hp0 hl1 hcc ht.1.ne'))

private lemma exists_deriv_of_right_endpoint {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0)
    (hr1 : r ≠ 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹) :
    (StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ μ) →
      ∃ x ∈ Set.Ioo μ ((n : ℝ) - 1)⁻¹, deriv (fCurve n r) x < 0) ∧
    (StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo (n : ℝ)⁻¹ μ) →
      ∃ x ∈ Set.Ioo μ ((n : ℝ) - 1)⁻¹, 0 < deriv (fCurve n r) x) := by
  have hμ_oo : μ ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨(inv_mem_Ioo hn).1.trans hμ.1, hμ.2⟩
  have hfd := hasDerivAt_fCurve hn hr0 hr1 hμ_oo hμ.1.ne'
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hfd.differentiableAt.hasDerivAt).mono_left
    (nhdsGT_le_nhdsNE μ)
  have hd : deriv (fCurve n r) μ =
      (deriv (gCurve n) μ / deriv (pCurve n r) μ - fCurve n r μ) * pSubLogDeriv n r μ := by
    rw [hfd.deriv, pSubLogDeriv, deriv_sub_const]
  have hp := pSubLogDeriv_pos_right hn hr0 hr1 hμ
  have hsr := strictRatio_at_right_endpoint hn hr0 hr1 hμ
  have mvt (y : ℝ) (hy : y ∈ Set.Ioo μ ((n : ℝ) - 1)⁻¹) := exists_deriv_fCurve_of_lt hn hr0 hr1
    hy.1 (Set.Icc_subset_Icc hμ_oo.1.le hy.2.le) fun h ↦ (hμ.1.trans h.1).ne rfl
  have hmem : ∀ᶠ y in 𝓝[>] μ, y ∈ Set.Ioo μ ((n : ℝ) - 1)⁻¹ := Ioo_mem_nhdsGT hμ.2
  refine ⟨fun ha ↦ ?_, fun hm ↦ ?_⟩
  · have hneg : deriv (fCurve n r) μ < 0 := hd ▸ mul_neg_of_neg_of_pos (sub_neg.mpr (hsr.1 ha)) hp
    obtain ⟨y, hy, hs⟩ := (hmem.and (hsl.eventually (Iio_mem_nhds hneg))).exists
    obtain ⟨x, hx, dx⟩ := (mvt y hy).1 (sub_neg.mp ((div_lt_iff₀ (sub_pos.mpr hy.1)).mp
      (slope_def_field (fCurve n r) μ y ▸ hs) |>.trans_eq (zero_mul _)))
    exact ⟨x, ⟨hx.1, hx.2.trans hy.2⟩, dx⟩
  · have hpos : 0 < deriv (fCurve n r) μ := hd ▸ mul_pos (sub_pos.mpr (hsr.2 hm)) hp
    obtain ⟨y, hy, hs⟩ := (hmem.and (hsl.eventually (Ioi_mem_nhds hpos))).exists
    obtain ⟨x, hx, dx⟩ := (mvt y hy).2 (sub_pos.mp ((zero_mul _).symm.trans_lt
      ((lt_div_iff₀ (sub_pos.mpr hy.1)).mp (slope_def_field (fCurve n r) μ y ▸ hs))))
    exact ⟨x, ⟨hx.1, hx.2.trans hy.2⟩, dx⟩

private lemma exists_deriv_of_left_endpoint {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0)
    (hr1 : r ≠ 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 (n : ℝ)⁻¹) :
    (StrictAntiOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo μ (n : ℝ)⁻¹) →
      ∃ x ∈ Set.Ioo 0 μ, deriv (fCurve n r) x < 0) ∧
    (StrictMonoOn (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) (Set.Ioo μ (n : ℝ)⁻¹) →
      ∃ x ∈ Set.Ioo 0 μ, 0 < deriv (fCurve n r) x) := by
  have hμ_oo : μ ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hμ.1, hμ.2.trans (inv_mem_Ioo hn).2⟩
  have hfd := hasDerivAt_fCurve hn hr0 hr1 hμ_oo hμ.2.ne
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hfd.differentiableAt.hasDerivAt).mono_left
    (nhdsLT_le_nhdsNE μ)
  have hd : deriv (fCurve n r) μ =
      (deriv (gCurve n) μ / deriv (pCurve n r) μ - fCurve n r μ) * pSubLogDeriv n r μ := by
    rw [hfd.deriv, pSubLogDeriv, deriv_sub_const]
  have hp := pSubLogDeriv_neg_left hn hr0 hr1 hμ
  have hsr := strictRatio_at_left_endpoint hn hr0 hr1 hμ
  have mvt (y : ℝ) (hy : y ∈ Set.Ioo 0 μ) := exists_deriv_fCurve_of_lt hn hr0 hr1 hy.2
    (Set.Icc_subset_Icc hy.1.le hμ_oo.2.le) fun h ↦ (h.2.trans hμ.2).ne rfl
  have hmem : ∀ᶠ y in 𝓝[<] μ, y ∈ Set.Ioo 0 μ := Ioo_mem_nhdsLT hμ.1
  refine ⟨fun ha ↦ ?_, fun hm ↦ ?_⟩
  · have hneg : deriv (fCurve n r) μ < 0 := hd ▸ mul_neg_of_pos_of_neg (sub_pos.mpr (hsr.1 ha)) hp
    obtain ⟨y, hy, hs⟩ := (hmem.and (hsl.eventually (Iio_mem_nhds hneg))).exists
    obtain ⟨x, hx, dx⟩ := (mvt y hy).1 (sub_pos.mp ((zero_mul _).symm.trans_lt
      ((div_lt_iff_of_neg (sub_neg.mpr hy.2)).mp (slope_def_field (fCurve n r) μ y ▸ hs))))
    exact ⟨x, ⟨hy.1.trans hx.1, hx.2⟩, dx⟩
  · have hpos : 0 < deriv (fCurve n r) μ := hd ▸ mul_pos_of_neg_of_neg (sub_neg.mpr (hsr.2 hm)) hp
    obtain ⟨y, hy, hs⟩ := (hmem.and (hsl.eventually (Ioi_mem_nhds hpos))).exists
    obtain ⟨x, hx, dx⟩ := (mvt y hy).2 (sub_neg.mp ((lt_div_iff_of_neg (sub_neg.mpr hy.2)).mp
      (slope_def_field (fCurve n r) μ y ▸ hs) |>.trans_eq (zero_mul _)))
    exact ⟨x, ⟨hy.1.trans hx.1, hx.2⟩, dx⟩

private lemma fCurve_trichotomy_solve {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ ((n : ℝ) - 1)⁻¹)
    (hninv : (n : ℝ)⁻¹ ∉ Set.Ioo a b) (uShape : Bool) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Ioo a b) (hx₂ : x₂ ∈ Set.Ioo a b)
    (hd₁ : if uShape then deriv (fCurve n r) x₁ < 0 else 0 < deriv (fCurve n r) x₁)
    (hd₂ : if uShape then 0 < deriv (fCurve n r) x₂ else deriv (fCurve n r) x₂ < 0)
    (hreg : let D := fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x
      let sPos := ∀ t ∈ Set.Ioo a b, 0 < pSubLogDeriv n r t
      let sNeg := ∀ t ∈ Set.Ioo a b, pSubLogDeriv n r t < 0
      if uShape then (sPos ∧ StrictMonoOn D (Set.Ioo a b)) ∨ (sNeg ∧ StrictAntiOn D (Set.Ioo a b))
      else (sNeg ∧ StrictMonoOn D (Set.Ioo a b)) ∨ (sPos ∧ StrictAntiOn D (Set.Ioo a b))) :
    ∃ c ∈ Set.Ioo a b,
      (if uShape then StrictAntiOn (fCurve n r) (Set.Icc a c)
        else StrictMonoOn (fCurve n r) (Set.Icc a c)) ∧
      (if uShape then StrictMonoOn (fCurve n r) (Set.Icc c b)
        else StrictAntiOn (fCurve n r) (Set.Icc c b)) := by
  let f₁ : ℝ → ℝ := fun t ↦ gCurve n t - (n : ℝ)⁻¹
  let f₂ : ℝ → ℝ := fun t ↦ pCurve n r t - (n : ℝ)⁻¹
  have hoo := Set.Ioo_subset_Ioo ha hb
  have hne : ∀ t ∈ Set.Ioo a b, t ≠ (n : ℝ)⁻¹ := fun _ ht h ↦ hninv (h ▸ ht)
  have hf₁ := (diffOn_gCurve hn hoo).sub_const (n : ℝ)⁻¹
  have hf₂ := (diffOn_pCurve hn hr0 hoo).sub_const (n : ℝ)⁻¹
  have hf2_ne : ∀ t ∈ Set.Ioo a b, f₂ t ≠ 0 := fun t ht ↦
    pCurve_sub_inv_ne_zero hn hr0 hr1 (Set.Ioo_subset_Icc_self (hoo ht)) (hne t ht)
  have hf2'_ne : ∀ t ∈ Set.Ioo a b, deriv f₂ t ≠ 0 := fun t ht ↦ by
    rw [deriv_sub_const]; exact pCurve_deriv_ne_zero hn hr0 hr1 (hoo ht) (hne t ht)
  have hdQ {t : ℝ} (ht : t ∈ Set.Ioo a b) := EventuallyEq.deriv_eq
    (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (fCurve_of_ne_inv r (hne s hs)).symm)
  have hIcc {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :=
    fCurve_Icc_of_quotient hn hr0 hr1 (ha.trans hu) (hv.trans hb) huv
      fun h ↦ hninv ⟨hu.trans_lt h.1, h.2.trans_le hv⟩
  have hdD : (fun x ↦ deriv (gCurve n) x / deriv (pCurve n r) x) =
      fun x ↦ deriv f₁ x / deriv f₂ x := by ext x; simp only [f₁, f₂, deriv_sub_const]
  cases uShape <;> simp only [Bool.false_eq_true, ↓reduceIte, hdD] at hd₁ hd₂ hreg ⊢
  · obtain ⟨c, hc, hm, ha'⟩ := exists_capShape_of_trichotomy (hreg.elim
      (fun ⟨hs, hm⟩ ↦ quotient_trichotomy_neg hf₁ hf₂ hf2_ne hf2'_ne hs hm)
      (fun ⟨hs, ha'⟩ ↦ quotient_trichotomy_of_deriv_div_strictAnti_pos
        hf₁ hf₂ hf2_ne hf2'_ne hs ha'))
      hx₁ hx₂ (by rwa [hdQ hx₁]) (by rwa [hdQ hx₂])
    exact ⟨c, hc, (hIcc le_rfl hc.2.le hc.1.le).1 (hm.mono Set.Ioo_subset_Ioc_self),
      (hIcc hc.1.le le_rfl hc.2.le).2 (ha'.mono Set.Ioo_subset_Ico_self)⟩
  · obtain ⟨c, hc, ha', hm⟩ := exists_uShape_of_trichotomy (hreg.elim
      (fun ⟨hs, hm⟩ ↦ quotient_trichotomy_pos hf₁ hf₂ hf2_ne hf2'_ne hs hm)
      (fun ⟨hs, ha'⟩ ↦ quotient_trichotomy_of_deriv_div_strictAnti_neg
        hf₁ hf₂ hf2_ne hf2'_ne hs ha'))
      hx₁ hx₂ (by rwa [hdQ hx₁]) (by rwa [hdQ hx₂])
    exact ⟨c, hc, (hIcc le_rfl hc.2.le hc.1.le).2 (ha'.mono Set.Ioo_subset_Ioc_self),
      (hIcc hc.1.le le_rfl hc.2.le).1 (hm.mono Set.Ioo_subset_Ico_self)⟩

/-- Monotonicity shape of `fCurve n (1 / α)` for `α < 0` (`2 < n`): strictly decreasing on
`[0, c₁]` and strictly increasing on `[c₁, (n - 1)⁻¹]` for some `c₁ ∈ (n⁻¹, (n - 1)⁻¹)`. -/
theorem fCurve_shape_neg {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : α < 0) :
    ∃ c₁ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹,
      StrictAntiOn (fCurve n (1 / α)) (Set.Icc 0 c₁) ∧
        StrictMonoOn (fCurve n (1 / α)) (Set.Icc c₁ ((n : ℝ) - 1)⁻¹) := by
  have hn1 := Nat.lt_of_succ_lt hn; have hinv := inv_mem_Ioo hn1
  have hr_neg : 1 / α < 0 := one_div_neg.mpr hα
  have hr1 : (1 / α : ℝ) ≠ 1 := (hr_neg.trans zero_lt_one).ne
  obtain ⟨μ₁, hμ₁, _, _, _, _, _, _, _, hR2, hR3, hM⟩ := gDeriv_div_pDeriv_mono_neg hn hr_neg
  have h0μ₁ := strictAntiOn_Icc_union hinv.1.le hμ₁.1.le
    ((fCurve_mono_left_of hn1 hr_neg.ne hr1 le_rfl hinv.1).2 hR2)
    ((fCurve_mono_right_of hn1 hr_neg.ne hr1 hμ₁.1 hμ₁.2.le).2 hR3)
  have hμ₁_oo : μ₁ ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hinv.1.trans hμ₁.1, hμ₁.2⟩
  obtain ⟨x₁, hx₁, hx₁_neg⟩ := (exists_deriv_of_right_endpoint hn1 hr_neg.ne hr1 hμ₁).1 hR3
  have hfμ₁_lt1 : fCurve n (1 / α) μ₁ < fCurve n (1 / α) ((n : ℝ) - 1)⁻¹ := by
    simpa only [fCurve_zero hn1 hr_neg.ne, fCurve_inv_sub_one hn1 hr_neg.ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hr_neg.not_gt] using
      h0μ₁ ⟨le_rfl, hμ₁_oo.1.le⟩ ⟨hμ₁_oo.1.le, le_rfl⟩ hμ₁_oo.1
  obtain ⟨x₂, hx₂, hx₂_pos⟩ := (exists_deriv_fCurve_of_lt hn1 hr_neg.ne hr1 hμ₁.2
    (Set.Icc_subset_Icc hμ₁_oo.1.le le_rfl) (fun h ↦ by linarith [hμ₁.1, h.1])).2 hfμ₁_lt1
  obtain ⟨c₁, hc₁, hanti_R, hmono_R⟩ := fCurve_trichotomy_solve hn1 hr_neg.ne hr1 hμ₁_oo.1.le
    le_rfl (fun h ↦ by linarith [hμ₁.1, h.1]) true hx₁ hx₂ hx₁_neg hx₂_pos
    (.inl ⟨fun _ ht ↦ pSubLogDeriv_pos_right hn1 hr_neg.ne hr1 ⟨hμ₁.1.trans ht.1, ht.2⟩, hM⟩)
  exact ⟨c₁, ⟨hμ₁.1.trans hc₁.1, hc₁.2⟩,
    strictAntiOn_Icc_union hμ₁_oo.1.le hc₁.1.le h0μ₁ hanti_R, hmono_R⟩

/-- Monotonicity shape of `fCurve n (1 / α)` for `1 < α` (`2 < n`): strictly increasing on
`[0, c₂]` and strictly decreasing on `[c₂, (n - 1)⁻¹]` for some `c₂ ∈ (0, n⁻¹)`. -/
theorem fCurve_shape_gt_one {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : 1 < α) :
    ∃ c₂ ∈ Set.Ioo 0 (n : ℝ)⁻¹,
      StrictMonoOn (fCurve n (1 / α)) (Set.Icc 0 c₂) ∧
        StrictAntiOn (fCurve n (1 / α)) (Set.Icc c₂ ((n : ℝ) - 1)⁻¹) := by
  have hn1 := Nat.lt_of_succ_lt hn; have hinv := inv_mem_Ioo hn1
  have hr0 : 0 < 1 / α := one_div_pos.mpr (zero_lt_one.trans hα)
  have hr1 : 1 / α < 1 := (div_lt_one (zero_lt_one.trans hα)).mpr hα
  obtain ⟨μ₂, hμ₂, _, _, _, _, _, _, hM, _, hR2, hR3⟩ := gDeriv_div_pDeriv_mono_btwn hn hr0 hr1
  have hμ₂e := strictAntiOn_Icc_union hμ₂.2.le hinv.2.le
    ((fCurve_mono_left_of hn1 hr0.ne' hr1.ne hμ₂.1.le hμ₂.2).2 hR2)
    ((fCurve_mono_right_of hn1 hr0.ne' hr1.ne hinv.2 le_rfl).2 hR3)
  have hμ₂_oo : μ₂ ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hμ₂.1, hμ₂.2.trans hinv.2⟩
  obtain ⟨y₁, hy₁, hfy₁⟩ := exists_fCurve_gt_zero_of_btwn hn1 hr0 hr1 hμ₂
  obtain ⟨x₁, hx₁, hx₁_pos⟩ := (exists_deriv_fCurve_of_lt hn1 hr0.ne' hr1.ne hy₁.1
    (Set.Icc_subset_Icc le_rfl (hy₁.2.le.trans hμ₂_oo.2.le))
    (fun h ↦ by linarith [hy₁.2, hμ₂.2, h.2])).2 hfy₁
  obtain ⟨x₂, hx₂, hx₂_neg⟩ := (exists_deriv_of_left_endpoint hn1 hr0.ne' hr1.ne hμ₂).1 hR2
  obtain ⟨c₂, hc₂, hmono_L, hanti_L⟩ := fCurve_trichotomy_solve hn1 hr0.ne' hr1.ne le_rfl
    hμ₂_oo.2.le (fun h ↦ by linarith [hμ₂.2, h.2]) false ⟨hx₁.1, hx₁.2.trans hy₁.2⟩ hx₂
    hx₁_pos hx₂_neg
    (.inl ⟨fun _ ht ↦ pSubLogDeriv_neg_left hn1 hr0.ne' hr1.ne ⟨ht.1, ht.2.trans hμ₂.2⟩, hM⟩)
  exact ⟨c₂, ⟨hc₂.1, hc₂.2.trans hμ₂.2⟩, hmono_L,
    strictAntiOn_Icc_union hc₂.2.le hμ₂_oo.2.le hanti_L hμ₂e⟩

/-- Monotonicity shape of `fCurve n (1 / α)` for `1 / 2 < α < 1` and `n < 1 / (1 - α)` (`2 < n`):
strictly decreasing on `[0, c₃]` and strictly increasing on `[c₃, (n - 1)⁻¹]` for some
`c₃ ∈ (0, n⁻¹)`. -/
theorem fCurve_shape_half_one_lt {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 1 / 2 < α)
    (hα2 : α < 1) (hnα : (n : ℝ) < 1 / (1 - α)) :
    ∃ c₃ ∈ Set.Ioo 0 (n : ℝ)⁻¹,
      StrictAntiOn (fCurve n (1 / α)) (Set.Icc 0 c₃) ∧
        StrictMonoOn (fCurve n (1 / α)) (Set.Icc c₃ ((n : ℝ) - 1)⁻¹) := by
  have hn1 := Nat.lt_of_succ_lt hn; have hinv := inv_mem_Ioo hn1
  have hα0 : 0 < α := (by linarith); have hr1 : 1 < 1 / α := (one_lt_div hα0).mpr hα2
  have hr0 : (1 / α : ℝ) ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hr2 : 1 / α < 2 := by rw [div_lt_iff₀ hα0]; linarith
  have hnr : (n : ℝ) < (1 / α) / (1 / α - 1) := by
    rwa [show (1 / α) / (1 / α - 1) = 1 / (1 - α) by field_simp [hα0.ne']]
  obtain ⟨μ₃, hμ₃, _, _, _, _, _, _, hA, _, hR2, hR3⟩ :=
    gDeriv_div_pDeriv_mono_one_two_lt hn hr1 hr2 hnr
  have hμ₃e := strictMonoOn_Icc_union hμ₃.2.le hinv.2.le
    ((fCurve_mono_left_of hn1 hr0 hr1.ne' hμ₃.1.le hμ₃.2).1 hR2)
    ((fCurve_mono_right_of hn1 hr0 hr1.ne' hinv.2 le_rfl).1 hR3)
  have hμ₃_oo : μ₃ ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hμ₃.1, hμ₃.2.trans hinv.2⟩
  obtain ⟨y₁, hy₁, hfy₁⟩ := exists_fCurve_lt_zero_of_one_two_lt hn1 hr1 hnr hμ₃
  obtain ⟨x₁, hx₁, hx₁_neg⟩ := (exists_deriv_fCurve_of_lt hn1 hr0 hr1.ne' hy₁.1
    (Set.Icc_subset_Icc le_rfl (hy₁.2.le.trans hμ₃_oo.2.le))
    (fun h ↦ by linarith [hy₁.2, hμ₃.2, h.2])).1 hfy₁
  obtain ⟨x₂, hx₂, hx₂_pos⟩ := (exists_deriv_of_left_endpoint hn1 hr0 hr1.ne' hμ₃).2 hR2
  obtain ⟨c₃, hc₃, hanti_L, hmono_L⟩ := fCurve_trichotomy_solve hn1 hr0 hr1.ne' le_rfl
    hμ₃_oo.2.le (fun h ↦ by linarith [hμ₃.2, h.2]) true ⟨hx₁.1, hx₁.2.trans hy₁.2⟩ hx₂
    hx₁_neg hx₂_pos
    (.inr ⟨fun _ ht ↦ pSubLogDeriv_neg_left hn1 hr0 hr1.ne' ⟨ht.1, ht.2.trans hμ₃.2⟩, hA⟩)
  exact ⟨c₃, ⟨hc₃.1, hc₃.2.trans hμ₃.2⟩, hanti_L,
    strictMonoOn_Icc_union hc₃.2.le hμ₃_oo.2.le hmono_L hμ₃e⟩

/-- Strict monotonicity of `fCurve n (1 / α)` on `[0, (n - 1)⁻¹]` in the intermediate range
`(1 / 2 ≤ α < 1 ∧ 1 / (1 - α) ≤ n) ∨ (0 < α ≤ 1 / 2 ∧ 1 / α ≤ n)` (`2 < n`). -/
theorem fCurve_strictMono_mid {n : ℕ} (hn : 2 < n) {α : ℝ}
    (hα : (1 / 2 ≤ α ∧ α < 1 ∧ 1 / (1 - α) ≤ (n : ℝ)) ∨
      (0 < α ∧ α ≤ 1 / 2 ∧ 1 / α ≤ (n : ℝ))) :
    StrictMonoOn (fCurve n (1 / α)) (Set.Icc 0 ((n : ℝ) - 1)⁻¹) := by
  have hn1 := Nat.lt_of_succ_lt hn; have hinv := inv_mem_Ioo hn1
  have hr_cond : (1 < 1 / α ∧ 1 / α ≤ 2 ∧ (1 / α) / (1 / α - 1) ≤ (n : ℝ)) ∨
      (2 ≤ 1 / α ∧ 1 / α ≤ (n : ℝ)) := hα.elim
    (fun ⟨h1, h2, h3⟩ ↦ .inl ⟨(one_lt_div (by linarith)).mpr h2,
      by rw [div_le_iff₀ (by linarith)]; linarith,
      by rwa [show (1 / α) / (1 / α - 1) = 1 / (1 - α) by
        field_simp [(by linarith : 0 < α).ne']]⟩)
    fun ⟨h1, h2, h3⟩ ↦ .inr ⟨by rw [le_div_iff₀ h1]; linarith, h3⟩
  have hr1 : (1 / α : ℝ) ≠ 1 := hr_cond.elim (fun h ↦ h.1.ne') fun h ↦ by linarith
  have hr0 : (1 / α : ℝ) ≠ 0 := hr_cond.elim (fun h ↦ by linarith) fun h ↦ by linarith
  obtain ⟨_, _, hL, hR⟩ := gDeriv_div_pDeriv_mono_mid hn hr_cond
  exact strictMonoOn_Icc_union hinv.1.le hinv.2.le
    ((fCurve_mono_left_of hn1 hr0 hr1 le_rfl hinv.1).1 hL)
    ((fCurve_mono_right_of hn1 hr0 hr1 hinv.2 le_rfl).1 hR)

/-- Monotonicity shape of `fCurve n (1 / α)` for `0 < α < 1 / 2` and `n < 1 / α` (`2 < n`):
strictly increasing on `[0, c₄]` and strictly decreasing on `[c₄, (n - 1)⁻¹]` for some
`c₄ ∈ (n⁻¹, (n - 1)⁻¹)`. -/
theorem fCurve_shape_zero_half_lt {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 0 < α)
    (hα2 : α < 1 / 2) (hnα : (n : ℝ) < 1 / α) :
    ∃ c₄ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹,
      StrictMonoOn (fCurve n (1 / α)) (Set.Icc 0 c₄) ∧
        StrictAntiOn (fCurve n (1 / α)) (Set.Icc c₄ ((n : ℝ) - 1)⁻¹) := by
  have hn1 := Nat.lt_of_succ_lt hn; have hinv := inv_mem_Ioo hn1
  have hr2 : 2 < 1 / α := by rw [lt_div_iff₀ hα1]; linarith
  have hr1 : 1 < 1 / α := (by linarith); have hr0 : (1 / α : ℝ) ≠ 0 := by linarith
  obtain ⟨μ₄, hμ₄, _, _, _, _, _, _, _, hR2, hR3, hA⟩ := gDeriv_div_pDeriv_mono_gt_two hn hr2 hnα
  have h0μ₄ := strictMonoOn_Icc_union hinv.1.le hμ₄.1.le
    ((fCurve_mono_left_of hn1 hr0 hr1.ne' le_rfl hinv.1).1 hR2)
    ((fCurve_mono_right_of hn1 hr0 hr1.ne' hμ₄.1 hμ₄.2.le).1 hR3)
  have hμ₄_oo : μ₄ ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := ⟨hinv.1.trans hμ₄.1, hμ₄.2⟩
  obtain ⟨x₁, hx₁, hx₁_pos⟩ := (exists_deriv_of_right_endpoint hn1 hr0 hr1.ne' hμ₄).2 hR3
  obtain ⟨y₂, hy₂, hfy₂⟩ := exists_fCurve_gt_end_of_gt_two hn1 hr2 hnα hμ₄
  obtain ⟨x₂, hx₂, hx₂_neg⟩ := (exists_deriv_fCurve_of_lt hn1 hr0 hr1.ne' hy₂.2
    (Set.Icc_subset_Icc (hμ₄_oo.1.le.trans hy₂.1.le) le_rfl)
    (fun h ↦ by linarith [hμ₄.1, hy₂.1, h.1])).1 hfy₂
  obtain ⟨c₄, hc₄, hmono_R, hanti_R⟩ := fCurve_trichotomy_solve hn1 hr0 hr1.ne' hμ₄_oo.1.le le_rfl
    (fun h ↦ by linarith [hμ₄.1, h.1]) false hx₁ ⟨hy₂.1.trans hx₂.1, hx₂.2⟩ hx₁_pos
    hx₂_neg
    (.inr ⟨fun _ ht ↦ pSubLogDeriv_pos_right hn1 hr0 hr1.ne' ⟨hμ₄.1.trans ht.1, ht.2⟩, hA⟩)
  exact ⟨c₄, ⟨hμ₄.1.trans hc₄.1, hc₄.2⟩,
    strictMonoOn_Icc_union hμ₄_oo.1.le hc₄.1.le h0μ₄ hmono_R, hanti_R⟩

/-! ### 4. Interior attainment and sharp bounds for `ν₁..ν₄` and `ω₁..ω₄` -/

/-- Endpoint comparison for `1 < r` (`2 < n`): `f(0) < f((n - 1)⁻¹)`. -/
theorem fCurve_endpoint_lt_of_gt_one {n : ℕ} (hn : 2 < n) {r : ℝ} (hr1 : 1 < r) :
    fCurve n r 0 < fCurve n r ((n : ℝ) - 1)⁻¹ := by
  have hr0 : 0 < r := zero_lt_one.trans hr1; have hn2 : (2 : ℝ) < n := by exact_mod_cast hn
  rw [fCurve_zero (by omega) hr0.ne', fCurve_inv_sub_one (by omega) hr0.ne',
    ite_eq_left_iff.mpr (absurd hr0), ite_eq_left_iff.mpr (absurd hr0)]
  exact div_lt_div_of_pos_left (by positivity)
    (sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (by linarith) (sub_pos.mpr hr1)))
    (sub_lt_sub_left (Real.one_lt_rpow (by linarith) (sub_pos.mpr hr1)) _)

/-- Endpoint comparison for `0 < r < 1` (`2 < n`): `f((n - 1)⁻¹) < f(0)`. -/
theorem fCurve_endpoint_gt_of_pos_lt_one {n : ℕ} (hn : 2 < n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    fCurve n r ((n : ℝ) - 1)⁻¹ < fCurve n r 0 := by
  have hn2 : (2 : ℝ) < n := by exact_mod_cast hn
  have hb_lt1 : ((n : ℝ) - 1) ^ (r - 1) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (x := (n : ℝ) - 1) (by linarith) (sub_neg.mpr hr1)
  rw [fCurve_zero (by omega) hr0.ne', fCurve_inv_sub_one (by omega) hr0.ne',
    ite_eq_left_iff.mpr (absurd hr0), ite_eq_left_iff.mpr (absurd hr0)]
  simpa only [← div_neg, neg_sub] using neg_lt_neg (div_lt_div_of_pos_left
    (by positivity : 0 < (n : ℝ) ^ (r - 1))
    (sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (sub_neg.mpr hr1)))
    (sub_lt_sub_right hb_lt1 _))

/-- Conversion identity `f(0) / (f(0) - 1) = n ^ (r - 1)` for `1 < n`, `0 < r`, `r ≠ 1`. -/
theorem fCurve_div_sub_one_zero {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    fCurve n r 0 / (fCurve n r 0 - 1) = (n : ℝ) ^ (r - 1) := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have ha_ne1 : (n : ℝ) ^ (r - 1) ≠ 1 := hr1.lt_or_gt.elim
    (fun h ↦ ((Real.rpow_lt_rpow_of_exponent_lt hn1 (sub_neg.mpr h)).trans_eq
      (Real.rpow_zero _)).ne) fun h ↦ (Real.one_lt_rpow hn1 (sub_pos.mpr h)).ne'
  rw [fCurve_zero hn hr0.ne', ite_eq_left_iff.mpr (absurd hr0)]
  field_simp [sub_ne_zero.mpr ha_ne1]; ring

/-- Conversion identity `f((n - 1)⁻¹) / (f((n - 1)⁻¹) - 1) = (n / (n - 1)) ^ (r - 1)`
for `1 < n`, `0 < r`, `r ≠ 1`. -/
theorem fCurve_div_sub_one_inv_sub_one {n : ℕ} (hn : 1 < n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≠ 1) :
    fCurve n r ((n : ℝ) - 1)⁻¹ / (fCurve n r ((n : ℝ) - 1)⁻¹ - 1) =
      ((n : ℝ) / ((n : ℝ) - 1)) ^ (r - 1) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := cast_sub_one_pos hn
  have hne : (n : ℝ) ^ (r - 1) ≠ ((n : ℝ) - 1) ^ (r - 1) := hr1.lt_or_gt.elim
    (fun h ↦ (Real.rpow_lt_rpow_of_neg hn1_pos (by linarith) (sub_neg.mpr h)).ne)
    (fun h ↦ (Real.rpow_lt_rpow hn1_pos.le (by linarith) (sub_pos.mpr h)).ne')
  rw [fCurve_inv_sub_one hn hr0.ne', ite_eq_left_iff.mpr (absurd hr0),
    Real.div_rpow (Nat.cast_nonneg n) hn1_pos.le]
  field_simp [sub_ne_zero.mpr hne, (Real.rpow_pos_of_pos hn1_pos _).ne']; ring

private lemma div_sub_one_anti {y₁ y₂ : ℝ} (hy : y₁ < y₂) (hreg : y₂ < 1 ∨ 1 < y₁) :
    y₂ / (y₂ - 1) < y₁ / (y₁ - 1) := by
  have h1 : y₁ - 1 ≠ 0 := sub_ne_zero.mpr (hreg.elim (fun h ↦ (hy.trans h).ne) fun h ↦ h.ne')
  have h2 : y₂ - 1 ≠ 0 := sub_ne_zero.mpr (hreg.elim (fun h ↦ h.ne) fun h ↦ (h.trans hy).ne')
  rw [← sub_pos, show y₁ / (y₁ - 1) - y₂ / (y₂ - 1) = (y₂ - y₁) / ((y₁ - 1) * (y₂ - 1)) by
    field_simp [h1, h2]; ring]
  exact div_pos (sub_pos.mpr hy) (hreg.elim (fun _ ↦ by nlinarith) fun _ ↦ by nlinarith)

private lemma div_div_sub_one_self {r : ℝ} (hr1 : r ≠ 1) :
    (r / (r - 1)) / (r / (r - 1) - 1) = r := by
  field_simp [sub_ne_zero.mpr hr1]; ring

private lemma fCurve_csInf_eq_of_uShape {n : ℕ} {r a b c : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ ((n : ℝ) - 1)⁻¹) (hc : c ∈ Set.Ioo a b)
    (hanti : StrictAntiOn (fCurve n r) (Set.Icc 0 c))
    (hmono : StrictMonoOn (fCurve n r) (Set.Icc c ((n : ℝ) - 1)⁻¹)) :
    sInf (fCurve n r '' Set.Ioo a b) = fCurve n r c ∧
      (∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹, fCurve n r c ≤ fCurve n r t) ∧
      (∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹,
        fCurve n r t ≤ max (fCurve n r 0) (fCurve n r ((n : ℝ) - 1)⁻¹)) :=
  let hmin : ∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹, fCurve n r c ≤ fCurve n r t := fun _ ht ↦
    (le_total _ c).elim (fun h ↦ hanti.antitoneOn ⟨ht.1, h⟩ ⟨ha.trans hc.1.le, le_rfl⟩ h)
      fun h ↦ hmono.monotoneOn ⟨le_rfl, hc.2.le.trans hb⟩ ⟨h, ht.2⟩ h
  ⟨IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hc,
      fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩⟩, hmin,
    fun _ ht ↦ (le_total _ c).elim
      (fun h ↦ (hanti.antitoneOn ⟨le_rfl, ha.trans hc.1.le⟩ ⟨ht.1, h⟩ ht.1).trans
        (le_max_left _ _))
      fun h ↦ (hmono.monotoneOn ⟨h, ht.2⟩ ⟨hc.2.le.trans hb, le_rfl⟩ ht.2).trans
        (le_max_right _ _)⟩

private lemma fCurve_csSup_eq_of_capShape {n : ℕ} {r a b c : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ ((n : ℝ) - 1)⁻¹) (hc : c ∈ Set.Ioo a b)
    (hmono : StrictMonoOn (fCurve n r) (Set.Icc 0 c))
    (hanti : StrictAntiOn (fCurve n r) (Set.Icc c ((n : ℝ) - 1)⁻¹)) :
    sSup (fCurve n r '' Set.Ioo a b) = fCurve n r c ∧
      (∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹, fCurve n r t ≤ fCurve n r c) ∧
      (∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹,
        min (fCurve n r 0) (fCurve n r ((n : ℝ) - 1)⁻¹) ≤ fCurve n r t) :=
  let hmax : ∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹, fCurve n r t ≤ fCurve n r c := fun _ ht ↦
    (le_total _ c).elim (fun h ↦ hmono.monotoneOn ⟨ht.1, h⟩ ⟨ha.trans hc.1.le, le_rfl⟩ h)
      fun h ↦ hanti.antitoneOn ⟨le_rfl, hc.2.le.trans hb⟩ ⟨h, ht.2⟩ h
  ⟨IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hc,
      fun _ ⟨t, ht, h⟩ ↦ h ▸ hmax t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩⟩, hmax,
    fun _ ht ↦ (le_total _ c).elim
      (fun h ↦ (min_le_left _ _).trans
        (hmono.monotoneOn ⟨le_rfl, ha.trans hc.1.le⟩ ⟨ht.1, h⟩ ht.1))
      fun h ↦ (min_le_right _ _).trans
        (hanti.antitoneOn ⟨h, ht.2⟩ ⟨hc.2.le.trans hb, le_rfl⟩ ht.2)⟩

/-- Interior attainment and global bounds for `nu1 n α` (`α < 0`, `2 < n`). -/
theorem nu1_attained {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : α < 0) :
    ∃ c₁ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹,
      fCurve n (1 / α) c₁ = nu1 n α ∧ 0 < nu1 n α ∧
        nu1 n α < (1 / α) / (1 / α - 1) ∧
        ∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹, nu1 n α ≤ fCurve n (1 / α) t := by
  have hn1 := Nat.lt_of_succ_lt hn; have hinv := inv_mem_Ioo hn1
  obtain ⟨c₁, hc₁, hanti, hmono⟩ := fCurve_shape_neg hn hα
  obtain ⟨hnu, hmin, _⟩ := fCurve_csInf_eq_of_uShape hinv.1.le le_rfl hc₁ hanti hmono
  rw [← nu1_def] at hnu; refine ⟨c₁, hc₁, hnu.symm, ?_, ?_, fun t ht ↦ hnu.symm ▸ hmin t ht⟩
  · rw [hnu, ← qFun_twoPointTuple_eq_fCurve hn1 (one_div_neg.mpr hα).ne]
    exact (qFun_lt_one_of_pos (one_div_neg.mpr hα) hn1 (twoPointTuple_mem_unitSimplex hn1
      (hinv.1.trans hc₁.1).le hc₁.2.le) (twoPointTuple_pos hn1 (hinv.1.trans hc₁.1) hc₁.2)).1
  · rw [hnu, ← fCurve_inv n (1 / α)]
    exact hanti ⟨hinv.1.le, hc₁.1.le⟩ ⟨(hinv.1.trans hc₁.1).le, le_rfl⟩ hc₁.1

/-- `omega1 n α < 0` for `α < 0`, `2 < n`. -/
theorem omega1_lt_zero {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : α < 0) : omega1 n α < 0 := by
  obtain ⟨_, _, _, hpos, hlt, _⟩ := nu1_attained hn hα
  have hr : 1 / α < 0 := one_div_neg.mpr hα
  have h1 : (1 / α) / (1 / α - 1) < 1 := (div_lt_one_of_neg (by linarith)).mpr (by linarith)
  rw [omega1_def]; exact div_neg_of_pos_of_neg hpos (sub_neg.mpr (hlt.trans h1))

/-- `1 / α < omega1 n α` for `α < 0`, `2 < n`. -/
theorem inv_alpha_lt_omega1 {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : α < 0) : 1 / α < omega1 n α := by
  obtain ⟨_, _, _, _, hlt, _⟩ := nu1_attained hn hα
  have hr : 1 / α < 0 := one_div_neg.mpr hα
  have h := div_sub_one_anti hlt
    (.inl ((div_lt_one_of_neg (by linarith : 1 / α - 1 < 0)).mpr (by linarith)))
  rwa [div_div_sub_one_self (by linarith), ← omega1_def] at h

/-- Interior attainment and global bounds for `nu2 n α` (`1 < α`, `2 < n`). -/
theorem nu2_attained {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : 1 < α) :
    ∃ c₂ ∈ Set.Ioo 0 (n : ℝ)⁻¹,
      fCurve n (1 / α) c₂ = nu2 n α ∧ (1 / α) / (1 / α - 1) < nu2 n α ∧
        nu2 n α < 0 ∧ fCurve n (1 / α) 0 < nu2 n α ∧
        ∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹,
          fCurve n (1 / α) ((n : ℝ) - 1)⁻¹ ≤ fCurve n (1 / α) t ∧
            fCurve n (1 / α) t ≤ nu2 n α := by
  have hn1 := Nat.lt_of_succ_lt hn; have hinv := inv_mem_Ioo hn1
  have hr0 : 0 < 1 / α := one_div_pos.mpr (zero_lt_one.trans hα)
  have hr1 : 1 / α < 1 := (div_lt_one (zero_lt_one.trans hα)).mpr hα
  obtain ⟨c₂, hc₂, hmono, hanti⟩ := fCurve_shape_gt_one hn hα
  obtain ⟨hnu, hmax, hmin_e⟩ := fCurve_csSup_eq_of_capShape le_rfl hinv.2.le hc₂ hmono hanti
  rw [← nu2_def] at hnu
  refine ⟨c₂, hc₂, hnu.symm, ?_, ?_, ?_, fun t ht ↦ ⟨?_, hnu.symm ▸ hmax t ht⟩⟩
  · rw [hnu, ← fCurve_inv n (1 / α)]
    exact hanti ⟨le_rfl, (hc₂.2.trans hinv.2).le⟩ ⟨hc₂.2.le, hinv.2.le⟩ hc₂.2
  · rw [hnu, ← qFun_twoPointTuple_eq_fCurve hn1 hr0.ne']
    exact qFun_neg_of_pos_lt_one hr0 hr1 hn1
      (twoPointTuple_mem_unitSimplex hn1 hc₂.1.le (hc₂.2.trans hinv.2).le)
  · rw [hnu]; exact hmono ⟨le_rfl, hc₂.1.le⟩ ⟨hc₂.1.le, le_rfl⟩ hc₂.1
  · exact (min_eq_right (fCurve_endpoint_gt_of_pos_lt_one hn hr0 hr1).le) ▸ hmin_e t ht

/-- `omega2 n α < 1 / α` for `1 < α`, `2 < n`. -/
theorem omega2_lt_inv_alpha {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : 1 < α) : omega2 n α < 1 / α := by
  obtain ⟨_, _, _, hlt, hneg, _, _⟩ := nu2_attained hn hα
  simpa only [div_div_sub_one_self ((div_lt_one (zero_lt_one.trans hα)).mpr hα).ne,
    ← omega2_def] using div_sub_one_anti hlt (.inl (hneg.trans zero_lt_one))

/-- `omega2 n α < n ^ (1 / α - 1)` for `1 < α`, `2 < n`. -/
theorem omega2_lt_pow {n : ℕ} (hn : 2 < n) {α : ℝ} (hα : 1 < α) :
    omega2 n α < (n : ℝ) ^ (1 / α - 1) := by
  obtain ⟨_, _, _, _, hneg, hf0, _⟩ := nu2_attained hn hα
  simpa only [fCurve_div_sub_one_zero (Nat.lt_of_succ_lt hn)
      (one_div_pos.mpr (zero_lt_one.trans hα))
      ((div_lt_one (zero_lt_one.trans hα)).mpr hα).ne, ← omega2_def] using
    div_sub_one_anti hf0 (.inl (hneg.trans zero_lt_one))

/-- Interior attainment and global bounds for `nu3 n α`
(`1 / 2 < α < 1`, `2 < n`, `n < 1 / (1 - α)`). -/
theorem nu3_attained {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hnα : (n : ℝ) < 1 / (1 - α)) :
    ∃ c₃ ∈ Set.Ioo 0 (n : ℝ)⁻¹,
      fCurve n (1 / α) c₃ = nu3 n α ∧ 1 < nu3 n α ∧
        nu3 n α < (1 / α) / (1 / α - 1) ∧ nu3 n α < fCurve n (1 / α) 0 ∧
        ∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹,
          nu3 n α ≤ fCurve n (1 / α) t ∧
            fCurve n (1 / α) t ≤ fCurve n (1 / α) ((n : ℝ) - 1)⁻¹ := by
  have hn1 := Nat.lt_of_succ_lt hn; have hinv := inv_mem_Ioo hn1
  have hr1 : 1 < 1 / α := (one_lt_div (by linarith)).mpr hα2
  obtain ⟨c₃, hc₃, hanti, hmono⟩ := fCurve_shape_half_one_lt hn hα1 hα2 hnα
  obtain ⟨hnu, hmin, hmax_e⟩ := fCurve_csInf_eq_of_uShape le_rfl hinv.2.le hc₃ hanti hmono
  rw [← nu3_def] at hnu
  refine ⟨c₃, hc₃, hnu.symm, ?_, ?_, ?_, fun t ht ↦ ⟨hnu.symm ▸ hmin t ht, ?_⟩⟩
  · rw [hnu, ← qFun_twoPointTuple_eq_fCurve hn1 (by linarith)]
    exact one_lt_qFun_of_one_lt hr1 hn1
      (twoPointTuple_mem_unitSimplex hn1 hc₃.1.le (hc₃.2.trans hinv.2).le)
  · rw [hnu, ← fCurve_inv n (1 / α)]
    exact hmono ⟨le_rfl, (hc₃.2.trans hinv.2).le⟩ ⟨hc₃.2.le, hinv.2.le⟩ hc₃.2
  · rw [hnu]; exact hanti ⟨le_rfl, hc₃.1.le⟩ ⟨hc₃.1.le, le_rfl⟩ hc₃.1
  · exact (max_eq_right (fCurve_endpoint_lt_of_gt_one hn hr1).le) ▸ hmax_e t ht

/-- `n ^ (1 / α - 1) < omega3 n α` for `1 / 2 < α < 1`, `2 < n`, `n < 1 / (1 - α)`. -/
theorem pow_lt_omega3 {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hnα : (n : ℝ) < 1 / (1 - α)) : (n : ℝ) ^ (1 / α - 1) < omega3 n α := by
  obtain ⟨_, _, _, hgt1, _, hlt_f0, _⟩ := nu3_attained hn hα1 hα2 hnα
  simpa only [fCurve_div_sub_one_zero (Nat.lt_of_succ_lt hn) (one_div_pos.mpr (by linarith))
    ((one_lt_div (by linarith)).mpr hα2).ne', ← omega3_def] using
    div_sub_one_anti hlt_f0 (.inr hgt1)

/-- `1 / α < omega3 n α` for `1 / 2 < α < 1`, `2 < n`, `n < 1 / (1 - α)`. -/
theorem inv_alpha_lt_omega3 {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hnα : (n : ℝ) < 1 / (1 - α)) : 1 / α < omega3 n α := by
  obtain ⟨_, _, _, hgt1, hlt_inv, _, _⟩ := nu3_attained hn hα1 hα2 hnα
  simpa only [div_div_sub_one_self ((one_lt_div (by linarith)).mpr hα2).ne',
    ← omega3_def] using div_sub_one_anti hlt_inv (.inr hgt1)

/-- Interior attainment and global bounds for `nu4 n α`
(`0 < α < 1 / 2`, `2 < n`, `n < 1 / α`). -/
theorem nu4_attained {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 0 < α) (hα2 : α < 1 / 2)
    (hnα : (n : ℝ) < 1 / α) :
    ∃ c₄ ∈ Set.Ioo (n : ℝ)⁻¹ ((n : ℝ) - 1)⁻¹,
      fCurve n (1 / α) c₄ = nu4 n α ∧ (1 / α) / (1 / α - 1) < nu4 n α ∧
        fCurve n (1 / α) ((n : ℝ) - 1)⁻¹ < nu4 n α ∧
        ∀ t ∈ Set.Icc 0 ((n : ℝ) - 1)⁻¹,
          fCurve n (1 / α) 0 ≤ fCurve n (1 / α) t ∧ fCurve n (1 / α) t ≤ nu4 n α := by
  have hn1 := Nat.lt_of_succ_lt hn; have hinv := inv_mem_Ioo hn1
  have hr1 : 1 < 1 / α := by rw [one_lt_div hα1]; linarith
  obtain ⟨c₄, hc₄, hmono, hanti⟩ := fCurve_shape_zero_half_lt hn hα1 hα2 hnα
  obtain ⟨hnu, hmax, hmin_e⟩ := fCurve_csSup_eq_of_capShape hinv.1.le le_rfl hc₄ hmono hanti
  rw [← nu4_def] at hnu; refine ⟨c₄, hc₄, hnu.symm, ?_, ?_, fun t ht ↦ ⟨?_, hnu.symm ▸ hmax t ht⟩⟩
  · rw [hnu, ← fCurve_inv n (1 / α)]
    exact hmono ⟨hinv.1.le, hc₄.1.le⟩ ⟨(hinv.1.trans hc₄.1).le, le_rfl⟩ hc₄.1
  · rw [hnu]; exact hanti ⟨le_rfl, hc₄.2.le⟩ ⟨hc₄.2.le, le_rfl⟩ hc₄.2
  · exact (min_eq_left (fCurve_endpoint_lt_of_gt_one hn hr1).le) ▸ hmin_e t ht

/-- `omega4 n α < (n / (n - 1)) ^ (1 / α - 1)` for `0 < α < 1 / 2`, `2 < n`, `n < 1 / α`. -/
theorem omega4_lt_div_pow {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 0 < α) (hα2 : α < 1 / 2)
    (hnα : (n : ℝ) < 1 / α) :
    omega4 n α < ((n : ℝ) / ((n : ℝ) - 1)) ^ (1 / α - 1) := by
  have hn1 := Nat.lt_of_succ_lt hn
  obtain ⟨_, _, _, _, hfe_lt, _⟩ := nu4_attained hn hα1 hα2 hnα
  have hr1 : 1 < 1 / α := by rw [one_lt_div hα1]; linarith
  have hfe_gt1 : 1 < fCurve n (1 / α) ((n : ℝ) - 1)⁻¹ :=
    (qFun_twoPointTuple_eq_fCurve hn1 (zero_lt_one.trans hr1).ne' _).symm ▸
      one_lt_qFun_of_one_lt hr1 hn1
        (twoPointTuple_mem_unitSimplex hn1 (inv_pos.mpr (cast_sub_one_pos hn1)).le le_rfl)
  simpa only [fCurve_div_sub_one_inv_sub_one hn1 (zero_lt_one.trans hr1) hr1.ne',
    ← omega4_def] using div_sub_one_anti hfe_lt (.inr hfe_gt1)

/-- `omega4 n α < n ^ (1 / α - 1)` for `0 < α < 1 / 2`, `2 < n`, `n < 1 / α`. -/
theorem omega4_lt_pow {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 0 < α) (hα2 : α < 1 / 2)
    (hnα : (n : ℝ) < 1 / α) : omega4 n α < (n : ℝ) ^ (1 / α - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr1 : 1 < 1 / α := by rw [one_lt_div hα1]; linarith
  exact (omega4_lt_div_pow hn hα1 hα2 hnα).trans (Real.rpow_lt_rpow
    (div_nonneg hn_pos.le (cast_sub_one_pos (Nat.lt_of_succ_lt hn)).le)
    (div_lt_self hn_pos (by linarith [show (2 : ℝ) < n by exact_mod_cast hn])) (sub_pos.mpr hr1))

/-- `omega4 n α < 1 / α` for `0 < α < 1 / 2`, `2 < n`, `n < 1 / α`. -/
theorem omega4_lt_inv_alpha {n : ℕ} (hn : 2 < n) {α : ℝ} (hα1 : 0 < α) (hα2 : α < 1 / 2)
    (hnα : (n : ℝ) < 1 / α) : omega4 n α < 1 / α := by
  obtain ⟨_, _, _, hinv_lt, _, _⟩ := nu4_attained hn hα1 hα2 hnα
  have hr1 : 1 < 1 / α := by rw [one_lt_div hα1]; linarith
  simpa only [div_div_sub_one_self hr1.ne', ← omega4_def] using div_sub_one_anti hinv_lt
    (.inr (by rw [one_lt_div (sub_pos.mpr hr1)]; linarith))

end Papers.arxiv_2405_11947

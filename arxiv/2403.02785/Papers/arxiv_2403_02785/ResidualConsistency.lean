module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v1),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.SmoothTestCutoffs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Quadrature and Componentwise Discrete Residual Consistency

This module formalizes uniform spatial/temporal quadrature convergence and the componentwise
consistency of the Hamilton–Jacobi, balance, and smooth-tested Fokker–Planck discrete operators
for Section 7.2 of `arXiv:2403.02785v1` under standard Lean axioms:

* `uniform_discreteHJRes_consistency_on_compact`, `abs_discreteHJRes_div_le_linear`,
  `tendsto_discreteHJRes_smooth_pairing`: Hamilton–Jacobi residual consistency and linear growth.
* `uniform_discreteBalRes_consistency`: balance-condition residual consistency.
* `fpRes_duality_eq`, `tendsto_discreteFPRes_smooth_pairing`: discrete transport duality and
  Fokker–Planck consistency against smooth $C^2$ test functions.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory

/-! ### Section 1: Compact-Support Bounds, Quadrature, and HJ / Balance Consistency -/

/-- Uniform bound on `[-R, R] × [0, T]` extended globally for a continuous function vanishing
outside `|x| ≤ R`. -/
theorem compact_supp_bound {f : ℝ → ℝ → ℝ} {R T : ℝ}
    (hf : Continuous (Function.uncurry f)) (hf_supp : ∀ t x : ℝ, R < |x| → f x t = 0) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |f x t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (-R) R ×ˢ Set.Icc 0 T) hf.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  rcases le_or_gt |x| R with hx | hx
  · exact (by simpa [Real.norm_eq_abs] using hM₀ (x, t) ⟨abs_le.mp hx, ht⟩ : |f x t| ≤ M₀).trans
      (le_max_left _ _)
  · rw [hf_supp t x hx, abs_zero]; exact le_max_right _ _

/-- Equivalence of `∫ x : ℝ, f x` with `∫ x in (-B - 1)..(B + 1), f x` when `f x = 0` for
`B < |x|`. -/
theorem integral_real_eq_intervalIntegral_of_support {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf_supp : ∀ x : ℝ, B < |x| → f x = 0) :
    (∫ x : ℝ, f x) = ∫ x in (-B - 1)..(B + 1), f x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf_supp x ?_).symm
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hle | hgt
  · rw [abs_of_neg (by linarith)]; linarith
  · exact (by linarith : B < x).trans_le (le_abs_self x)

/-- Continuity in `t` of the spatial interval integral `∫ x in a..b, F x t` for continuous `F`. -/
theorem continuous_intervalIntegral_swap {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : Continuous (Function.uncurry F)) : Continuous (fun t : ℝ ↦ ∫ x in a..b, F x t) := by
  have hF' : Continuous (fun p : ℝ × ℝ ↦ F p.2 p.1) := hF.comp continuous_swap
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
    isCompact_uIcc).exists_bound_of_continuousOn hF'.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (x₀ := t₀) (bound := fun _ ↦ M)
    (Filter.Eventually.of_forall fun _ ↦
      (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    intervalIntegrable_const (Filter.Eventually.of_forall fun _ _ ↦
      (hF'.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with t ht
  exact Filter.Eventually.of_forall fun x hx ↦ hM (t, x) ⟨ht, Set.uIoc_subset_uIcc hx⟩

/-- Finite truncation of `∑' i : ℤ, F i` to `Icc (-⌈R / ρ⌉) ⌈R / ρ⌉` when `F i = 0` for
`R < |gridX ρ i|`. -/
theorem tsum_eq_sum_ceil_Icc {ρ R : ℝ} (hρ : 0 < ρ) (F : ℤ → ℝ)
    (hF : ∀ i : ℤ, R < |gridX ρ i| → F i = 0) :
    (∑' i : ℤ, F i) = ∑ i ∈ Finset.Icc (-(Nat.ceil (R / ρ) : ℤ)) (Nat.ceil (R / ρ) : ℤ), F i := by
  refine tsum_eq_sum fun i hi ↦ hF i ?_
  have hi_gt : (Nat.ceil (R / ρ) : ℤ) < |i| :=
    not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
  have hj1 : (Nat.ceil (R / ρ) : ℝ) + 1 ≤ |(i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (by omega : (Nat.ceil (R / ρ) : ℤ) + 1 ≤ |i|)
  rw [gridX_apply, abs_mul, abs_of_pos hρ]; nlinarith [(div_le_iff₀ hρ).mp (Nat.le_ceil (R / ρ))]

/-- Riemann-weighted `L¹` product bound over compactly supported grid values. -/
theorem abs_tsum_err_mul_compact_le {ρ R η M_f : ℝ} {err : ℤ → ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hR : 0 ≤ R) (hη : 0 ≤ η) (hM : 0 ≤ M_f)
    (hf_supp : ∀ x : ℝ, R < |x| → f x = 0) (hf_bd : ∀ x : ℝ, |f x| ≤ M_f)
    (herr : ∀ i : ℤ, |gridX ρ i| ≤ R → |err i| ≤ η) :
    |∑' i : ℤ, err i * f (gridX ρ i) * ρ| ≤ (2 * R + 3) * M_f * η := by
  let M : ℕ := Nat.ceil (R / ρ); let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  rw [tsum_eq_sum_ceil_Icc hρ _ fun j hj ↦ by rw [hf_supp _ hj, mul_zero, zero_mul]]
  have hterm : ∀ i ∈ S, |err i * f (gridX ρ i) * ρ| ≤ η * M_f * ρ := fun i _ ↦ by
    rcases le_or_gt |gridX ρ i| R with hle | hgt
    · rw [abs_mul, abs_mul, abs_of_pos hρ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (herr i hle) (hf_bd _) (abs_nonneg _) hη) hρ.le
    · rw [hf_supp _ hgt, mul_zero, zero_mul, abs_zero]; positivity
  have hcard : (S.card : ℝ) * ρ ≤ 2 * R + 3 := by
    rw [show S.card = 2 * M + 1 by dsimp only [S]; rw [Int.card_Icc]; omega]
    have hlt := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hR hρ.le)) hρ
    rw [add_mul, div_mul_cancel₀ _ hρ.ne', one_mul] at hlt; dsimp only [M]; push_cast; linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul,
    show (S.card : ℝ) * (η * M_f * ρ) = ((S.card : ℝ) * ρ) * (M_f * η) by ring]
  exact (mul_le_mul_of_nonneg_right hcard (mul_nonneg hM hη)).trans_eq (by ring)

/-- Riemann-weighted sum bound over compactly supported grid scalars. -/
theorem abs_tsum_compact_le {ρ R C : ℝ} {d : ℤ → ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hd_supp : ∀ i : ℤ, R < |gridX ρ i| → d i = 0)
    (hd_bd : ∀ i : ℤ, |gridX ρ i| ≤ R → |d i| ≤ C) :
    |∑' i : ℤ, d i * ρ| ≤ (2 * R + 3) * C := by
  simpa only [mul_one] using abs_tsum_err_mul_compact_le (err := d)
    (f := fun x ↦ if |x| ≤ R then 1 else 0) hρ hρ1 hR hC zero_le_one
    (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx))
    (fun x ↦ by split_ifs <;> norm_num) hd_bd
    |>.trans_eq' (congrArg abs <| tsum_congr fun i ↦ by
      by_cases hi : |gridX ρ i| ≤ R <;> simp [hi, fun h ↦ hd_supp i (not_le.mp h)])

/-- Uniform spatial quadrature convergence in `t ∈ [0, T]` for continuous compactly supported
`g(x, t)`. -/
theorem tendsto_spatial_quadrature_uniform {g : ℝ → ℝ → ℝ} {T B : ℝ} {ρ : ℕ → ℝ}
    (hB : 0 ≤ B) (hg : Continuous (Function.uncurry g)) (hg_supp : ∀ t x : ℝ, B < |x| → g x t = 0)
    (hρ : ∀ n, 0 < ρ n) (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ t ∈ Set.Icc 0 T,
      |(∑' i : ℤ, g (gridX (ρ n) i) t * ρ n) - ∫ x : ℝ, g x t| < ε := by
  let B₁ : ℝ := B + 2; let η : ℝ := ε / (2 * B₁ + 2)
  have hη : 0 < η := div_pos hε (by dsimp only [B₁]; positivity)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := Set.Icc (-B₁) B₁ ×ˢ Set.Icc 0 T) hg.continuousOn) η hη
  filter_upwards [(tendsto_order.mp hρ0).2 _ (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hδ)]
    with n hρ_lt t ht
  have hρ_half : ρ n < 1 / 2 := hρ_lt.trans_le (min_le_left _ _)
  have hρ_δ : ρ n < δ := hρ_lt.trans_le (min_le_right _ _)
  have hg_slice : Continuous (fun x ↦ g x t) := hg.comp (continuous_id'.prodMk continuous_const)
  let M : ℕ := Nat.ceil ((B + 1) / ρ n) + 1
  have hM_lo : B + 1 ≤ (M : ℝ) * ρ n := by
    have := (div_le_iff₀ (hρ n)).mp (Nat.le_ceil ((B + 1) / ρ n))
    dsimp only [M]; push_cast; linarith [hρ n]
  have hM_hi : (M : ℝ) * ρ n < B₁ := by
    have h1 := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ B + 1) (hρ n).le)) (hρ n)
    rw [add_mul, div_mul_cancel₀ _ (hρ n).ne', one_mul] at h1
    dsimp only [M, B₁]; push_cast; linarith
  let idx : ℕ → ℤ := fun m ↦ -(M : ℤ) + (m : ℤ); let a : ℕ → ℝ := fun m ↦ gridX (ρ n) (idx m)
  have hsum_eq : (∑' i : ℤ, g (gridX (ρ n) i) t * ρ n) =
      ∑ m ∈ Finset.range (2 * M), g (a m) t * ρ n := by
    rw [tsum_eq_sum (s := (Finset.range (2 * M)).image idx) fun i hi ↦ ?_,
      Finset.sum_image fun m₁ _ m₂ _ hm ↦ by dsimp only [idx] at hm; omega]
    have hout : (M : ℤ) ≤ |i| := by
      by_contra h; rw [not_le] at h; have := abs_lt.mp h
      exact hi (Finset.mem_image.mpr ⟨(i + M).toNat, Finset.mem_range.mpr (by omega),
        by dsimp only [idx]; omega⟩)
    have h1 : (M : ℝ) ≤ |(i : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hout
    rw [hg_supp t _ (by rw [gridX_apply, abs_mul, abs_of_pos (hρ n)]; nlinarith), zero_mul]
  have ha0 : a 0 = -(M : ℝ) * ρ n := by dsimp only [a, idx]; rw [gridX_apply]; push_cast; ring
  have ha2M : a (2 * M) = (M : ℝ) * ρ n := by dsimp only [a, idx]; rw [gridX_apply]; push_cast; ring
  have hint_eq : (∫ x : ℝ, g x t) =
      ∑ m ∈ Finset.range (2 * M), ∫ x in (a m)..(a (m + 1)), g x t := by
    rw [integral_real_eq_intervalIntegral_of_support (B := (M : ℝ) * ρ n - 1) (by linarith)
      (fun x hx ↦ hg_supp t x (by linarith)), show -((M : ℝ) * ρ n - 1) - 1 = a 0 by linarith,
      show (M : ℝ) * ρ n - 1 + 1 = a (2 * M) by linarith,
      ← intervalIntegral.sum_integral_adjacent_intervals fun m _ ↦ hg_slice.intervalIntegrable _ _]
  rw [hsum_eq, hint_eq, ← Finset.sum_sub_distrib]
  have hcell : ∀ m ∈ Finset.range (2 * M),
      |g (a m) t * ρ n - ∫ x in (a m)..(a (m + 1)), g x t| ≤ η * ρ n := by
    intro m hm; rw [Finset.mem_range] at hm
    have hstep : a (m + 1) - a m = ρ n := by
      dsimp only [a, idx]; rw [gridX_apply, gridX_apply]; push_cast; ring
    rw [show g (a m) t * ρ n = ∫ _x in (a m)..(a (m + 1)), g (a m) t by
      rw [intervalIntegral.integral_const, smul_eq_mul, hstep, mul_comm],
      ← intervalIntegral.integral_sub intervalIntegrable_const (hg_slice.intervalIntegrable _ _)]
    have hbd : ∀ x ∈ Set.uIoc (a m) (a (m + 1)), ‖g (a m) t - g x t‖ ≤ η := fun x hx ↦ by
      rw [Set.uIoc_of_le (by linarith [hρ n])] at hx
      have ham_lo : -(M : ℝ) * ρ n ≤ a m := by
        rw [← ha0]; dsimp only [a, idx]; rw [gridX_apply, gridX_apply]
        exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (hρ n).le
      have ham1_hi : a (m + 1) ≤ (M : ℝ) * ρ n := by
        rw [← ha2M]; dsimp only [a, idx]; rw [gridX_apply, gridX_apply]
        refine mul_le_mul_of_nonneg_right ?_ (hρ n).le
        exact_mod_cast (by omega : -(M : ℤ) + ((m + 1 : ℕ) : ℤ) ≤ -(M : ℤ) + ((2 * M : ℕ) : ℤ))
      have hd : dist (a m, t) (x, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_sub_comm, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2, hstep]
      have hlt := hmod (a m, t) ⟨⟨by linarith [hM_hi], by linarith [hρ n, hstep, hM_hi]⟩, ht⟩
        (x, t) ⟨⟨by linarith [hx.1, hM_hi], by linarith [hx.2, hM_hi]⟩, ht⟩ hd
      rw [Real.dist_eq] at hlt; simpa [Real.norm_eq_abs] using hlt.le
    simpa [Real.norm_eq_abs, hstep, abs_of_pos (hρ n)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (show ((2 * M : ℕ) : ℝ) * (η * ρ n) ≤ η * (2 * B₁) by push_cast; nlinarith).trans_lt
    (by dsimp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by dsimp [B₁]; positivity)]; linarith)

/-- Temporal Riemann sum convergence on `[0, T]` for sequences `aSeq n k → G (gridT (h n) k)`
uniformly in `k < N n`. -/
theorem tendsto_riemann_sum_Icc {G : ℝ → ℝ} {T : ℝ} {h : ℕ → ℝ} {N : ℕ → ℕ}
    {aSeq : ℕ → ℕ → ℝ} (hT : 0 < T) (hG : ContinuousOn G (Set.Icc 0 T))
    (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (ha : ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ k < N n, |aSeq n k - G (gridT (h n) k)| < ε) :
    Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (N n), h n * aSeq n k)
      Filter.atTop (nhds (∫ t in (0 : ℝ)..T, G t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (3 * T); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hG) η hη
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (((tendsto_order.mp hh0).2 δ hδ).and (ha η hη))
  refine ⟨N₀, fun n hn ↦ ?_⟩; rcases hN₀ n hn with ⟨hh_δ, ha_n⟩
  have hint : (∫ t in (0 : ℝ)..T, G t) =
      ∑ k ∈ Finset.range (N n), ∫ t in (gridT (h n) k)..(gridT (h n) (k + 1)), G t := by
    rw [← show gridT (h n) 0 = 0 by simp [gridT_apply],
      ← show gridT (h n) (N n) = T by rw [gridT_apply, hNh n],
      ← intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_]
    exact (hG.mono (Set.Icc_subset_Icc (gridT_mem_Icc (hh n) (hNh n) hk.le).1
      (gridT_mem_Icc (hh n) (hNh n) (Nat.succ_le_of_lt hk)).2)).intervalIntegrable_of_Icc
      (by rw [gridT_succ]; linarith [hh n])
  rw [Real.dist_eq, hint, ← Finset.sum_sub_distrib]
  have hcell : ∀ k ∈ Finset.range (N n),
      |h n * aSeq n k - ∫ t in (gridT (h n) k)..(gridT (h n) (k + 1)), G t| ≤ 2 * η * h n := by
    intro k hk; rw [Finset.mem_range] at hk
    set t₀ := gridT (h n) k; set t₁ := gridT (h n) (k + 1)
    have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
    have ht₁ := gridT_mem_Icc (hh n) (hNh n) (Nat.succ_le_of_lt hk)
    have hstep : t₁ - t₀ = h n := by dsimp only [t₀, t₁]; rw [gridT_succ]; ring
    have h1 : |h n * aSeq n k - h n * G t₀| ≤ η * h n := by
      rw [← mul_sub, abs_mul, abs_of_pos (hh n), mul_comm]
      exact mul_le_mul_of_nonneg_right (ha_n k hk).le (hh n).le
    have h2 : |h n * G t₀ - ∫ t in t₀..t₁, G t| ≤ η * h n := by
      rw [show h n * G t₀ = ∫ _t in t₀..t₁, G t₀ by
        rw [intervalIntegral.integral_const, smul_eq_mul, hstep],
        ← intervalIntegral.integral_sub intervalIntegrable_const
          ((hG.mono (Set.Icc_subset_Icc ht₀.1 ht₁.2)).intervalIntegrable_of_Icc
            (by linarith [hh n]))]
      have hbd : ∀ t ∈ Set.uIoc t₀ t₁, ‖G t₀ - G t‖ ≤ η := fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith [hh n])] at ht
        have hd : dist t₀ t < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]
        have hlt := hmod t₀ ht₀ t ⟨ht₀.1.trans ht.1.le, ht.2.trans ht₁.2⟩ hd
        rw [Real.dist_eq] at hlt; simpa [Real.norm_eq_abs] using hlt.le
      simpa [Real.norm_eq_abs, hstep, abs_of_pos (hh n)] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    linarith [abs_sub_le (h n * aSeq n k) (h n * G t₀) (∫ t in t₀..t₁, G t)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (N n : ℝ) * (2 * η * h n) = 2 * η * ((N n : ℝ) * h n) by ring, hNh n]
  dsimp only [η]; field_simp [hT.ne']; linarith

/-- Uniform convergence on compact spatial sets `|gridX (ρ n) i| ≤ K` of the divided discrete
Hamilton–Jacobi residual `discreteHJRes / h n` to `continuousHJResidual`. -/
theorem uniform_discreteHJRes_consistency_on_compact {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux K : ℝ} {u : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μSeq : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hμ : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖ (gridT (h n) k)) (μSeq n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ K →
      |discreteHJRes l₀ V (ρ n) (h n)
          (fun k' j ↦ u (gridX (ρ n) j) (gridT (h n) k')) (fun k' ↦ ϖ (gridT (h n) k'))
          (μSeq n) k i / h n -
        continuousHJResidual H u ϖ (gridX (ρ n) i) (gridT (h n) k)| < ε := by
  obtain ⟨R_α, hR_pos, hfb_bd, hcoerc⟩ := sampled_coercive_bound hLeg hu hϖ hT hu_dx
  filter_upwards [uniform_c2_step_expansion hu hR_pos.le hρ hh hNh hρ0 hh0 hratio (half_pos hε)]
    with n hexp k hk i hi_K
  set x₀ := gridX (ρ n) i; set t₀ := gridT (h n) k; set t₁ := gridT (h n) (k + 1)
  set uNext : ℤ → ℝ := fun j ↦ u (gridX (ρ n) j) t₁
  set p₀ := ϖ t₀ + deriv (fun y ↦ u y t₀) x₀; set αStar := marginalCostInv l₀ (-p₀)
  have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
  have ht₁ := gridT_mem_Icc (hh n) (hNh n) (Nat.succ_le_of_lt hk)
  have hu_lip : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ M_ux * |gridX (ρ n) i₁ - gridX (ρ n) i₂| :=
    fun i₁ i₂ ↦ slice_lip_of_deriv_bound hu hu_dx ht₁ _ _
  have hbdd := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ t₀)
    hLeg.1 (hρ n) (hh n) hu_lip i).1
  let αMin := slMinSelector l₀ V (ρ n) (h n) (ϖ t₀) uNext i
  have hmin : αMin ∈ slMinimizerSet l₀ V (ρ n) (h n) (ϖ t₀) uNext i :=
    (isLeast_slMinSelector_of_gridLipschitz hLeg.1 (hρ n) (hh n) hu_lip i).1
  have hαMin_bd : |αMin| ≤ R_α := by
    by_contra hgt; linarith [mem_slMinimizerSet_iff.mp hmin 0,
      hcoerc (hρ n) (hh n) (hNh n) k hk i αMin (not_le.mp hgt)]
  have hαStar_bd : |αStar| ≤ R_α := by
    have := hfb_bd t₀ ht₀ x₀; rwa [hLeg.deriv_p x₀ p₀, neg_neg] at this
  have hobj_decomp : ∀ β : ℝ, (-u x₀ t₀ + slObjective l₀ V (ρ n) (h n) (ϖ t₀) uNext i β) / h n =
      (u x₀ t₁ - u x₀ t₀) / h n +
        ((p1Interp (ρ n) uNext (charFoot (ρ n) (h n) i β) - u x₀ t₁) / h n -
          deriv (fun y ↦ u y t₀) x₀ * β) + (p₀ * β + l₀ β + V x₀) := fun β ↦ by
    rw [slObjective_apply]; dsimp only [p₀, uNext]; field_simp [(hh n).ne']; ring
  have he_t := (hexp k hk i hi_K).1
  have he_star := (hexp k hk i hi_K).2 αStar (abs_le.mp hαStar_bd)
  have he_min := (hexp k hk i hi_K).2 αMin (abs_le.mp hαMin_bd)
  have hH_eq := hLeg.apply_eq x₀ p₀; have hfy := hLeg.fenchel_young_le x₀ p₀ αMin
  rw [discreteHJRes_apply, integral_slObjective_eq_slStepOp (hμ n) hk i,
    continuousHJResidual_apply, abs_lt]
  have hhi_le : (-u x₀ t₀ + slStepOp l₀ V (ρ n) (h n) (ϖ t₀) uNext i) / h n ≤
      (-u x₀ t₀ + slObjective l₀ V (ρ n) (h n) (ϖ t₀) uNext i αStar) / h n :=
    div_le_div_of_nonneg_right (by linarith [slStepOp_le_slObjective hbdd αStar]) (hh n).le
  have hlo_eq := hobj_decomp αMin
  rw [hobj_decomp αStar] at hhi_le; rw [(mem_slMinimizerSet_iff_eq_slStepOp.mp hmin).2] at hlo_eq
  dsimp only [αStar] at hhi_le
  exact ⟨by linarith [(abs_lt.mp he_t).1, (abs_lt.mp he_min).1],
    by linarith [(abs_lt.mp he_t).2, (abs_lt.mp he_star).2]⟩

/-- Global linear growth bound on `|discreteHJRes / h n|` whenever `V` is Lipschitz and `u` has
globally bounded first spatial and temporal derivatives on `ℝ × [0, T]`. -/
theorem abs_discreteHJRes_div_le_linear {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux M_ut : ℝ} {Lv : NNReal} {u : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μSeq : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hV_lip : LipschitzWith Lv V)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hu_dt : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun s ↦ u x s) t| ≤ M_ut)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hμ : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖ (gridT (h n) k)) (μSeq n)) :
    ∃ C_hj ≥ 0, ∀ n : ℕ, ∀ k < N n, ∀ i : ℤ,
      |discreteHJRes l₀ V (ρ n) (h n)
          (fun k' j ↦ u (gridX (ρ n) j) (gridT (h n) k')) (fun k' ↦ ϖ (gridT (h n) k'))
          (μSeq n) k i / h n| ≤ C_hj * (1 + |gridX (ρ n) i|) := by
  obtain ⟨R_α, hR_pos, _, hcoerc⟩ := sampled_coercive_bound hLeg hu hϖ hT hu_dx
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
    hϖ.continuous.continuousOn
  let C_ϖ : ℝ := max C₀ 0
  have hM_ux0 : 0 ≤ M_ux := (abs_nonneg _).trans (hu_dx 0 ⟨le_rfl, hT.le⟩ 0)
  have hM_ut0 : 0 ≤ M_ut := (abs_nonneg _).trans (hu_dt 0 ⟨le_rfl, hT.le⟩ 0)
  let C_0 : ℝ := M_ut + M_ux * R_α + |l₀ 0| + |V 0| + (|deriv l₀ 0| + C_ϖ) * R_α
  let C_hj : ℝ := max C_0 (Lv : ℝ)
  refine ⟨C_hj, le_trans (NNReal.coe_nonneg Lv) (le_max_right _ _), fun n k hk i ↦ ?_⟩
  set x₀ := gridX (ρ n) i; set t₀ := gridT (h n) k; set t₁ := gridT (h n) (k + 1)
  set uNext : ℤ → ℝ := fun j ↦ u (gridX (ρ n) j) t₁
  have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
  have ht₁ := gridT_mem_Icc (hh n) (hNh n) (Nat.succ_le_of_lt hk)
  have hu_lip : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ M_ux * |gridX (ρ n) i₁ - gridX (ρ n) i₂| :=
    fun i₁ i₂ ↦ slice_lip_of_deriv_bound hu hu_dx ht₁ _ _
  have hbdd := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ t₀)
    hLeg.1 (hρ n) (hh n) hu_lip i).1
  have hut_bd : |u x₀ t₁ - u x₀ t₀| ≤ M_ut * h n :=
    slice_time_lip (hu.of_le (by norm_cast)) (hh n) (hNh n) hk hu_dt x₀
  have hV_bd : |V x₀| ≤ |V 0| + (Lv : ℝ) * |x₀| := by
    have := hV_lip.dist_le_mul x₀ 0; rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
    linarith [abs_sub_abs_le_abs_sub (V x₀) (V 0)]
  let αMin := slMinSelector l₀ V (ρ n) (h n) (ϖ t₀) uNext i
  have hmin : αMin ∈ slMinimizerSet l₀ V (ρ n) (h n) (ϖ t₀) uNext i :=
    (isLeast_slMinSelector_of_gridLipschitz hLeg.1 (hρ n) (hh n) hu_lip i).1
  have hα_bd : |αMin| ≤ R_α := by
    by_contra hgt; linarith [mem_slMinimizerSet_iff.mp hmin 0,
      hcoerc (hρ n) (hh n) (hNh n) k hk i αMin (not_le.mp hgt)]
  have hp_diff := abs_p1Interp_sub_le_of_gridLipschitz (hρ n) hu_lip
    (charFoot (ρ n) (h n) i αMin) x₀
  rw [p1Interp_gridX (hρ n), charFoot_apply, add_sub_cancel_left, abs_mul,
    abs_of_pos (hh n)] at hp_diff
  have hϖ_bd : |ϖ t₀| ≤ C_ϖ :=
    (by simpa [Real.norm_eq_abs] using hC₀ t₀ ht₀ : |ϖ t₀| ≤ C₀).trans (le_max_left _ _)
  rw [discreteHJRes_apply, integral_slObjective_eq_slStepOp (hμ n) hk i,
    abs_div, abs_of_pos (hh n), div_le_iff₀ (hh n)]
  have h1 : |-u x₀ t₀ + slStepOp l₀ V (ρ n) (h n) (ϖ t₀) uNext i| ≤
      (C_0 + (Lv : ℝ) * |x₀|) * h n := by
    rw [abs_le]; constructor
    · rw [← (mem_slMinimizerSet_iff_eq_slStepOp.mp hmin).2, slObjective_apply]
      have hq := hLeg.1.quadratic_lower_bound αMin
      have hd0 : -(|deriv l₀ 0| * R_α) ≤ deriv l₀ 0 * αMin :=
        le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hα_bd (abs_nonneg _)))
          (by simpa [abs_mul] using neg_abs_le (deriv l₀ 0 * αMin))
      have hw0 : -(C_ϖ * R_α) ≤ ϖ t₀ * αMin :=
        le_trans (neg_le_neg (mul_le_mul hϖ_bd hα_bd (abs_nonneg _) (le_max_right _ _)))
          (by simpa [abs_mul] using neg_abs_le (ϖ t₀ * αMin))
      have hp_lo : -(M_ux * R_α * h n) ≤
          p1Interp (ρ n) uNext (charFoot (ρ n) (h n) i αMin) - u x₀ t₁ := by
        have hmul := mul_le_mul_of_nonneg_left hα_bd (mul_nonneg hM_ux0 (hh n).le)
        have hlo' := (abs_le.mp hp_diff).1
        rw [charFoot_apply]; dsimp only [uNext, x₀] at hlo' ⊢; linarith
      have hcost_lo := mul_le_mul_of_nonneg_left (a := h n)
        (show -(|l₀ 0| + |V 0| + (Lv : ℝ) * |x₀| + (|deriv l₀ 0| + C_ϖ) * R_α) ≤
          l₀ αMin + V x₀ + ϖ t₀ * αMin by
          nlinarith [neg_abs_le (l₀ 0), (abs_le.mp hV_bd).1, sq_nonneg αMin, hLeg.1.2.1]) (hh n).le
      dsimp only [C_0]; linarith [(abs_le.mp hut_bd).1]
    · have h0 := slStepOp_le_zero_control (V := V) (l₀ := l₀) (ϖk := ϖ t₀) (hρ n) hbdd
      have hcost_hi := mul_le_mul_of_nonneg_left (a := h n)
        (show l₀ 0 + V x₀ ≤ |l₀ 0| + |V 0| + (Lv : ℝ) * |x₀| +
            M_ux * R_α + (|deriv l₀ 0| + C_ϖ) * R_α by
          have := mul_nonneg (add_nonneg (abs_nonneg (deriv l₀ 0)) (le_max_right C₀ 0)) hR_pos.le
          have := mul_nonneg hM_ux0 hR_pos.le
          linarith [le_abs_self (l₀ 0), (abs_le.mp hV_bd).2]) (hh n).le
      dsimp only [uNext] at h0; dsimp only [C_0]; linarith [(abs_le.mp hut_bd).2]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hh n).le)
  have hC0 : C_0 ≤ C_hj := le_max_left _ _; have hLv : (Lv : ℝ) ≤ C_hj := le_max_right _ _
  nlinarith [abs_nonneg x₀]

/-- Pairing consistency of the discrete Hamilton–Jacobi residual against any continuous compactly
supported density `m`. -/
theorem tendsto_discreteHJRes_smooth_pairing {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux R : ℝ} {m u : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μSeq : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hV : Continuous V) (hm : Continuous (Function.uncurry m))
    (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0) (hR : 0 < R)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hμ : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖ (gridT (h n) k)) (μSeq n)) :
    Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (N n), h n * ((ρ n) * ∑' i : ℤ,
        (discreteHJRes l₀ V (ρ n) (h n)
            (fun k' j ↦ u (gridX (ρ n) j) (gridT (h n) k')) (fun k' ↦ ϖ (gridT (h n) k'))
            (μSeq n) k i / h n) * m (gridX (ρ n) i) (gridT (h n) k)))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u ϖ x t * m x t)) := by
  have hc_hj : Continuous (Function.uncurry fun x t ↦ continuousHJResidual H u ϖ x t) := by
    have heq : (Function.uncurry fun x t ↦ continuousHJResidual H u ϖ x t) = fun z : ℝ × ℝ ↦
        deriv (fun s ↦ u z.1 s) z.2 -
          (H 0 (ϖ z.2 + deriv (fun y ↦ u y z.2) z.1) - V z.1 + V 0) := by
      ext ⟨x, t⟩; rw [Function.uncurry_apply_pair, continuousHJResidual_apply, hLeg.apply_eq x _,
        hLeg.apply_eq 0 _]; ring
    rw [heq]; exact (partial_t_contDiff hu).continuous.sub
      ((((hLeg.contDiff_two_p 0).continuous.comp ((hϖ.continuous.comp continuous_snd).add
        (partial_x_contDiff hu).continuous)).sub (hV.comp continuous_fst)).add continuous_const)
  let g : ℝ → ℝ → ℝ := fun x t ↦ continuousHJResidual H u ϖ x t * m x t
  have hg_cont : Continuous (Function.uncurry g) := hc_hj.mul hm
  have hg_supp : ∀ t x : ℝ, R < |x| → g x t = 0 :=
    fun t x hx ↦ by dsimp only [g]; rw [hm_supp t x hx, mul_zero]
  have hG_cont : Continuous (fun t : ℝ ↦ ∫ x : ℝ, g x t) := by
    rw [show (fun t : ℝ ↦ ∫ x : ℝ, g x t) = fun t ↦ ∫ x in (-R - 1)..(R + 1), g x t from
      funext fun t ↦ integral_real_eq_intervalIntegral_of_support hR.le (hg_supp t)]
    exact continuous_intervalIntegral_swap hg_cont
  obtain ⟨M_m, hM_m0, hm_bd⟩ := compact_supp_bound (T := T) hm hm_supp
  refine tendsto_riemann_sum_Icc hT hG_cont.continuousOn hh hNh hh0 fun ε hε ↦ ?_
  let η : ℝ := ε / (2 * ((2 * R + 3) * M_m + 1)); have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [(tendsto_order.mp hρ0).2 1 zero_lt_one,
    uniform_discreteHJRes_consistency_on_compact (K := R) hLeg hu hϖ hT hu_dx hρ hh hNh hρ0 hh0
      hratio hμ hη,
    tendsto_spatial_quadrature_uniform (T := T) hR.le hg_cont hg_supp hρ hρ0 (half_pos hε)]
    with n hρ1 hhj_n hquad_n k hk
  have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
  let dRes : ℤ → ℝ := fun i ↦ discreteHJRes l₀ V (ρ n) (h n)
    (fun k' j ↦ u (gridX (ρ n) j) (gridT (h n) k')) (fun k' ↦ ϖ (gridT (h n) k')) (μSeq n) k i / h n
  let cRes : ℤ → ℝ := fun i ↦ continuousHJResidual H u ϖ (gridX (ρ n) i) (gridT (h n) k)
  have hsum_split : (ρ n) * (∑' i : ℤ, dRes i * m (gridX (ρ n) i) (gridT (h n) k)) =
      (∑' i : ℤ, (dRes i - cRes i) * m (gridX (ρ n) i) (gridT (h n) k) * ρ n) +
        (∑' i : ℤ, g (gridX (ρ n) i) (gridT (h n) k) * ρ n) := by
    rw [tsum_eq_sum_ceil_Icc (hρ n) _ fun j hj ↦ by rw [hm_supp _ _ hj, mul_zero],
      tsum_eq_sum_ceil_Icc (hρ n) _ fun j hj ↦ by rw [hm_supp _ _ hj, mul_zero, zero_mul],
      tsum_eq_sum_ceil_Icc (hρ n) _ fun j hj ↦ by rw [hg_supp _ _ hj, zero_mul],
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [g, cRes]; ring
  rw [hsum_split, add_sub_assoc]
  have herr_le := abs_tsum_err_mul_compact_le (err := fun i ↦ dRes i - cRes i) (hρ n) hρ1.le
    hR.le hη.le hM_m0 (hm_supp _) (hm_bd _ ht₀) fun i hi ↦ (hhj_n k hk i hi).le
  have herr_lt : (2 * R + 3) * M_m * η < ε / 2 := by
    dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add (herr_le.trans_lt herr_lt) (hquad_n _ ht₀)).trans_eq (add_halves ε))

/-- Uniform convergence over `k < N n` of the divided discrete balance residual
`discreteBalRes / h n` to `continuousBalResidual`. -/
theorem uniform_discreteBalRes_consistency {l₀ V Q ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux R : ℝ} {m u : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μSeq : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hm : Continuous (Function.uncurry m)) (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0) (hR : 0 < R)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hμ : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖ (gridT (h n) k)) (μSeq n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ k < N n,
      |discreteBalRes Q (ρ n) (h n) (fun k' j ↦ m (gridX (ρ n) j) (gridT (h n) k')) (μSeq n) k /
          h n - continuousBalResidual H Q m u ϖ (gridT (h n) k)| < ε := by
  let flux : ℝ → ℝ → ℝ := fun x t ↦ deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t
  have hflux_cont : Continuous (Function.uncurry flux) :=
    (flux_c1_and_cont hLeg hϖ hu).continuous.mul hm
  have hflux_supp : ∀ t x : ℝ, R < |x| → flux x t = 0 :=
    fun t x hx ↦ by dsimp only [flux]; rw [hm_supp t x hx, mul_zero]
  obtain ⟨M_m, hM_m0, hm_bd⟩ := compact_supp_bound (T := T) hm hm_supp
  let η : ℝ := ε / (2 * ((2 * R + 3) * M_m + 1)); have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [(tendsto_order.mp hρ0).2 1 zero_lt_one,
    tendsto_relaxedControl_to_feedback (K := R) hLeg hu hϖ hT hu_dx hρ hh hNh hρ0 hh0 hratio hμ hη,
    tendsto_spatial_quadrature_uniform (T := T) hR.le hflux_cont hflux_supp hρ hρ0 (half_pos hε)]
    with n hρ1 hctrl hquad k hk
  have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
  let err : ℤ → ℝ := fun i ↦ -(∫ α, α ∂(μSeq n k i : Measure ℝ)) -
    deriv (H (gridX (ρ n) i)) (ϖ (gridT (h n) k) +
      deriv (fun z ↦ u z (gridT (h n) k)) (gridX (ρ n) i))
  have hbal_split : discreteBalRes Q (ρ n) (h n)
      (fun k' j ↦ m (gridX (ρ n) j) (gridT (h n) k')) (μSeq n) k / h n -
      continuousBalResidual H Q m u ϖ (gridT (h n) k) =
      (∑' i : ℤ, err i * m (gridX (ρ n) i) (gridT (h n) k) * ρ n) +
        ((∑' i : ℤ, flux (gridX (ρ n) i) (gridT (h n) k) * ρ n) -
          ∫ x : ℝ, flux x (gridT (h n) k)) := by
    rw [discreteBalRes_apply, continuousBalResidual_apply,
      show (-h n * ((∑' i : ℤ, (∫ α, α ∂(μSeq n k i : Measure ℝ)) *
          m (gridX (ρ n) i) (gridT (h n) k) * ρ n) - Q (gridT (h n) k))) / h n =
        -(∑' i : ℤ, (∫ α, α ∂(μSeq n k i : Measure ℝ)) * m (gridX (ρ n) i) (gridT (h n) k) * ρ n) +
          Q (gridT (h n) k) by rw [neg_mul, neg_div, mul_div_cancel_left₀ _ (hh n).ne']; ring]
    rw [tsum_eq_sum_ceil_Icc (hρ n) _ fun j hj ↦ by rw [hm_supp _ _ hj, mul_zero, zero_mul],
      tsum_eq_sum_ceil_Icc (hρ n) _ fun j hj ↦ by rw [hm_supp _ _ hj, mul_zero, zero_mul],
      tsum_eq_sum_ceil_Icc (hρ n) _ fun j hj ↦ by rw [hflux_supp _ _ hj, zero_mul],
      ← Finset.sum_neg_distrib]
    have hsum_eq : (∑ x ∈ Finset.Icc (-(Nat.ceil (R / ρ n) : ℤ)) (Nat.ceil (R / ρ n) : ℤ),
          -((∫ α, α ∂(μSeq n k x : Measure ℝ)) * m (gridX (ρ n) x) (gridT (h n) k) * ρ n)) =
        (∑ x ∈ Finset.Icc (-(Nat.ceil (R / ρ n) : ℤ)) (Nat.ceil (R / ρ n) : ℤ),
          err x * m (gridX (ρ n) x) (gridT (h n) k) * ρ n) +
        (∑ x ∈ Finset.Icc (-(Nat.ceil (R / ρ n) : ℤ)) (Nat.ceil (R / ρ n) : ℤ),
          flux (gridX (ρ n) x) (gridT (h n) k) * ρ n) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [err, flux]; ring
    rw [hsum_eq]; dsimp only [flux]; ring
  rw [hbal_split]
  have herr_le := abs_tsum_err_mul_compact_le (err := err) (hρ n) hρ1.le hR.le hη.le hM_m0
    (hm_supp _) (hm_bd _ ht₀) fun i hi ↦ by
      have h1 := (hctrl k hk i hi).1; dsimp only [err]
      rw [show -(∫ α, α ∂(μSeq n k i : Measure ℝ)) -
          deriv (H (gridX (ρ n) i)) (ϖ (gridT (h n) k) +
            deriv (fun z ↦ u z (gridT (h n) k)) (gridX (ρ n) i)) =
        -((∫ α, α ∂(μSeq n k i : Measure ℝ)) -
          (-deriv (H (gridX (ρ n) i)) (ϖ (gridT (h n) k) +
            deriv (fun z ↦ u z (gridT (h n) k)) (gridX (ρ n) i)))) by ring, abs_neg]
      exact h1.le
  have herr_lt : (2 * R + 3) * M_m * η < ε / 2 := by
    dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add (herr_le.trans_lt herr_lt) (hquad _ ht₀)).trans_eq (add_halves ε))

/-- Transport duality rewriting `ρ * ∑' i, (discreteFPRes / h) * v i` into forward-time and
adjoint interpolation differences. -/
theorem fpRes_duality_eq {ρ h R R_α : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hRα : 0 ≤ R_α)
    {m : ℕ → ℤ → ℝ} {v : ℤ → ℝ} {μ : ℕ → ℤ → ProbabilityMeasure ℝ} {k : ℕ}
    (hm_supp : ∀ l, ∀ j : ℤ, R < |gridX ρ j| → m l j = 0)
    (hμ_supp : ∀ j : ℤ, ((μ k j : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0) :
    ρ * (∑' i : ℤ, (discreteFPRes ρ h m μ k i / h) * v i) =
      ∑' i : ℤ, (((m (k + 1) i - m k i) / h) * v i -
        m k i * (((∫ α, p1Interp ρ v (charFoot ρ h i α) ∂(μ k i : Measure ℝ)) - v i) / h)) * ρ := by
  let M_x : ℕ := Nat.ceil (R / ρ)
  have hm_idx : ∀ l, ∀ j : ℤ, (M_x : ℤ) < |j| → m l j = 0 := fun l j hj ↦ hm_supp l j <| by
    have hj1 : (M_x : ℝ) + 1 ≤ |(j : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (by omega : (M_x : ℤ) + 1 ≤ |j|)
    rw [gridX_apply, abs_mul, abs_of_pos hρ]; nlinarith [(div_le_iff₀ hρ).mp (Nat.le_ceil (R / ρ))]
  have hdual := relaxedTransport_duality (h := h) (v := v) hρ (hm_idx k) hμ_supp hRα
  let M_out : ℕ := M_x + Nat.ceil (|h| * R_α / ρ) + 2
  let S_x : Finset ℤ := Finset.Icc (-(M_x : ℤ)) (M_x : ℤ)
  let S_out : Finset ℤ := Finset.Icc (-(M_out : ℤ)) (M_out : ℤ)
  have hsub : S_x ⊆ S_out :=
    Finset.Icc_subset_Icc (by dsimp [M_out]; omega) (by dsimp [M_out]; omega)
  have hout_gt : ∀ {M : ℕ} {i : ℤ}, i ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) → (M : ℤ) < |i| :=
    fun hi ↦ not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
  let push : ℤ → ℝ := fun i ↦
    ∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ k n : Measure ℝ)) * m k n
  have h1 : (∑' i : ℤ, (discreteFPRes ρ h m μ k i / h) * v i) =
      (∑ i ∈ S_out, m (k + 1) i * v i - ∑ i ∈ S_out, push i * v i) / h := by
    rw [tsum_eq_sum (s := S_out) fun i hi ↦ by
      rw [discreteFPRes_apply, hm_idx (k + 1) i
        ((by dsimp [M_out]; omega : (M_x : ℤ) ≤ M_out).trans_lt (hout_gt hi)),
        hdual.1 i (hout_gt hi), sub_self, zero_div, zero_mul]]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [discreteFPRes_apply]; dsimp only [push]; ring
  have h2 : ∑ i ∈ S_out, m (k + 1) i * v i = ∑ i ∈ S_x, m (k + 1) i * v i :=
    (Finset.sum_subset hsub fun i _ hi ↦ by rw [hm_idx (k + 1) i (hout_gt hi), zero_mul]).symm
  have h3 : ∑ i ∈ S_out, push i * v i =
      ∑ i ∈ S_x, m k i * ∫ α, p1Interp ρ v (charFoot ρ h i α) ∂(μ k i : Measure ℝ) :=
    (tsum_eq_sum (s := S_out) fun i hi ↦ by
      dsimp only [push]; rw [hdual.1 i (hout_gt hi), zero_mul]).symm.trans
      (hdual.2.trans (tsum_eq_sum fun i hi ↦ by rw [hm_idx k i (hout_gt hi), zero_mul]))
  rw [h1, h2, h3, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
    tsum_eq_sum (s := S_x) fun i hi ↦ by
      rw [hm_idx (k + 1) i (hout_gt hi), hm_idx k i (hout_gt hi)]; ring]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hh.ne']; ring

/-- Pairing consistency of the discrete Fokker–Planck residual against any smooth $C^2$ test
function `v` (`\eqref{eq:beta_I_identity}` transport duality and spatial integration by parts). -/
theorem tendsto_discreteFPRes_smooth_pairing {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux R : ℝ} {m u v : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μSeq : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hm : ContDiff ℝ 2 (Function.uncurry m)) (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0)
    (hR : 0 < R) (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hμ : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖ (gridT (h n) k)) (μSeq n)) :
    Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (N n), h n * ((ρ n) * ∑' i : ℤ,
        (discreteFPRes (ρ n) (h n) (fun k' j ↦ m (gridX (ρ n) j) (gridT (h n) k'))
            (μSeq n) k i / h n) * v (gridX (ρ n) i) (gridT (h n) (k + 1))))
      Filter.atTop
      (nhds (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * v x t)) := by
  let flux : ℝ → ℝ → ℝ := fun x t ↦ deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t
  have hflux_c1 : ContDiff ℝ 1 (Function.uncurry flux) :=
    (flux_c1_and_cont hLeg hϖ hu).mul (hm.of_le (by norm_cast))
  have hflux_supp : ∀ t x : ℝ, R < |x| → flux x t = 0 :=
    fun t x hx ↦ by dsimp only [flux]; rw [hm_supp t x hx, mul_zero]
  have hmt_supp : ∀ t x : ℝ, R < |x| → deriv (fun s ↦ m x s) t = 0 := fun t x hx ↦ by
    rw [funext fun s ↦ hm_supp s x hx, deriv_const]
  have hfp_supp : ∀ t x : ℝ, R < |x| → continuousFPResidual H m u ϖ x t = 0 := fun t x hx ↦ by
    rw [continuousFPResidual_apply, hmt_supp t x hx,
      deriv_eq_zero_of_abs_gt (hflux_supp t) hx, sub_self]
  let g : ℝ → ℝ → ℝ := fun x t ↦
    deriv (fun s ↦ m x s) t * v x t + flux x t * deriv (fun y ↦ v y t) x
  have hg_cont : Continuous (Function.uncurry g) :=
    ((partial_t_contDiff hm).continuous.mul hv.continuous).add
      (hflux_c1.continuous.mul (partial_x_contDiff hv).continuous)
  have hg_supp : ∀ t x : ℝ, R < |x| → g x t = 0 := fun t x hx ↦ by
    dsimp only [g]; rw [hmt_supp t x hx, hflux_supp t x hx, zero_mul, zero_mul, add_zero]
  have hibp : ∀ t : ℝ, (∫ x : ℝ, g x t) = ∫ x : ℝ, continuousFPResidual H m u ϖ x t * v x t := by
    intro t; set a := -R - 1; set b := R + 1
    rw [integral_real_eq_intervalIntegral_of_support hR.le (hg_supp t),
      integral_real_eq_intervalIntegral_of_support hR.le
        (fun x hx ↦ by rw [hfp_supp t x hx, zero_mul])]
    have hc_mtv : Continuous (fun x ↦ deriv (fun s ↦ m x s) t * v x t) :=
      ((partial_t_contDiff hm).continuous.mul hv.continuous).comp
        (continuous_id'.prodMk continuous_const)
    have hc_fx : Continuous (fun x ↦ deriv (fun y ↦ flux y t) x) :=
      (partial_x_continuous_of_c1 hflux_c1).comp (continuous_id'.prodMk continuous_const)
    have hc_vx : Continuous (fun x ↦ deriv (fun y ↦ v y t) x) :=
      (partial_x_contDiff hv).continuous.comp (continuous_id'.prodMk continuous_const)
    have hc_f : Continuous (fun x ↦ flux x t) :=
      hflux_c1.continuous.comp (continuous_id'.prodMk continuous_const)
    have hc_v : Continuous (fun x ↦ v x t) :=
      hv.continuous.comp (continuous_id'.prodMk continuous_const)
    have hibp_step := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := fun x ↦ flux x t) (u' := fun x ↦ deriv (fun y ↦ flux y t) x)
      (v := fun x ↦ v x t) (v' := fun x ↦ deriv (fun y ↦ v y t) x)
      (fun x _ ↦ hasDerivAt_slice_x hflux_c1 x t)
      (fun x _ ↦ hasDerivAt_slice_x (hv.of_le (by norm_cast)) x t)
      (hc_fx.intervalIntegrable a b) (hc_vx.intervalIntegrable a b)
    rw [hflux_supp t b (by dsimp [b]; rw [abs_of_pos (by linarith)]; linarith),
      hflux_supp t a (by dsimp [a]; rw [abs_of_neg (by linarith)]; linarith),
      zero_mul, zero_mul, sub_self, zero_sub] at hibp_step
    have hsplit_g : (∫ x in a..b, g x t) =
        (∫ x in a..b, deriv (fun s ↦ m x s) t * v x t) +
          ∫ x in a..b, flux x t * deriv (fun y ↦ v y t) x :=
      intervalIntegral.integral_add (hc_mtv.intervalIntegrable a b)
        ((hc_f.mul hc_vx).intervalIntegrable a b)
    have hsplit_fp : (∫ x in a..b, continuousFPResidual H m u ϖ x t * v x t) =
        (∫ x in a..b, deriv (fun s ↦ m x s) t * v x t) -
          ∫ x in a..b, deriv (fun y ↦ flux y t) x * v x t := by
      simp_rw [continuousFPResidual_apply, sub_mul]
      exact intervalIntegral.integral_sub (hc_mtv.intervalIntegrable a b)
        ((hc_fx.mul hc_v).intervalIntegrable a b)
    linarith
  simp_rw [← hibp]
  have hG_cont : Continuous (fun t : ℝ ↦ ∫ x : ℝ, g x t) := by
    rw [show (fun t : ℝ ↦ ∫ x : ℝ, g x t) = fun t ↦ ∫ x in (-R - 1)..(R + 1), g x t from
      funext fun t ↦ integral_real_eq_intervalIntegral_of_support hR.le (hg_supp t)]
    exact continuous_intervalIntegral_swap hg_cont
  obtain ⟨R_α, hRα_pos, _, hcoerc⟩ := sampled_coercive_bound hLeg hu hϖ hT hu_dx
  obtain ⟨M_m, _, hm_bd⟩ := compact_supp_bound (T := T) hm.continuous hm_supp
  obtain ⟨M_mt, _, hmt_bd⟩ :=
    compact_supp_bound (T := T) (partial_t_contDiff hm).continuous hmt_supp
  let K_R : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc 0 T
  have hKR : IsCompact K_R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_v, hMv⟩ := hKR.exists_bound_of_continuousOn hv.continuous.continuousOn
  obtain ⟨M_vx, hMvx⟩ :=
    hKR.exists_bound_of_continuousOn (partial_x_contDiff hv).continuous.continuousOn
  let B : ℝ := max (max M_m M_mt) (max (max M_v 0) (max M_vx 0)) + 1
  have hB1 : 1 ≤ B := by
    have : 0 ≤ max (max M_v 0) (max M_vx 0) := le_trans (le_max_right M_v 0) (le_max_left _ _)
    have : 0 ≤ max (max M_m M_mt) (max (max M_v 0) (max M_vx 0)) := le_trans this (le_max_right _ _)
    dsimp only [B]; linarith
  refine tendsto_riemann_sum_Icc hT hG_cont.continuousOn hh hNh hh0 fun ε hε ↦ ?_
  let η : ℝ := ε / (10 * (2 * R + 3) * B ^ 2); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ_v, hδ_v, hmod_v⟩ := Metric.uniformContinuousOn_iff.mp
    (hKR.uniformContinuousOn_of_continuous hv.continuous.continuousOn) η hη
  filter_upwards [(tendsto_order.mp hρ0).2 1 zero_lt_one, (tendsto_order.mp hh0).2 δ_v hδ_v,
    uniform_c2_step_expansion (K := R) hm hRα_pos.le hρ hh hNh hρ0 hh0 hratio hη,
    uniform_c2_step_expansion (K := R) hv hRα_pos.le hρ hh hNh hρ0 hh0 hratio hη,
    tendsto_relaxedControl_to_feedback (K := R) hLeg hu hϖ hT hu_dx hρ hh hNh hρ0 hh0 hratio hμ hη,
    tendsto_spatial_quadrature_uniform (T := T) hR.le hg_cont hg_supp hρ hρ0 (half_pos hε)]
    with n hρ1 hh_δv hexp_m hexp_v hctrl hquad k hk
  set t₀ := gridT (h n) k; set t₁ := gridT (h n) (k + 1)
  have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
  have ht₁ := gridT_mem_Icc (hh n) (hNh n) (Nat.succ_le_of_lt hk)
  let mGrid : ℕ → ℤ → ℝ := fun k' j ↦ m (gridX (ρ n) j) (gridT (h n) k')
  let vNext : ℤ → ℝ := fun j ↦ v (gridX (ρ n) j) t₁
  have hsupp_μ : ∀ j : ℤ, ((μSeq n k j : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0 :=
    fun j ↦ relaxed_support_of_coercive (hcoerc (hρ n) (hh n) (hNh n)) (hμ n) hk j
  rw [fpRes_duality_eq (hρ n) (hh n) hRα_pos.le (fun l j hj ↦ hm_supp _ _ hj) hsupp_μ]
  let D : ℤ → ℝ := fun i ↦ (((mGrid (k + 1) i - mGrid k i) / h n) * vNext i -
    mGrid k i * (((∫ α, p1Interp (ρ n) vNext (charFoot (ρ n) (h n) i α) ∂(μSeq n k i : Measure ℝ)) -
      vNext i) / h n))
  have hD_supp : ∀ i : ℤ, R < |gridX (ρ n) i| → D i = 0 := fun i hi ↦ by
    dsimp only [D, mGrid]; rw [hm_supp _ _ hi, hm_supp _ _ hi]; ring
  have hsum_split : (∑' i : ℤ, D i * ρ n) =
      (∑' i : ℤ, (D i - g (gridX (ρ n) i) t₀) * ρ n) + (∑' i : ℤ, g (gridX (ρ n) i) t₀ * ρ n) := by
    rw [tsum_eq_sum_ceil_Icc (hρ n) _ fun j hj ↦ by rw [hD_supp j hj, zero_mul],
      tsum_eq_sum_ceil_Icc (hρ n) _ fun j hj ↦ by
        rw [hD_supp j hj, hg_supp _ _ hj, sub_self, zero_mul],
      tsum_eq_sum_ceil_Icc (hρ n) _ fun j hj ↦ by rw [hg_supp _ _ hj, zero_mul],
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_split, add_sub_assoc]
  have hd_bd : ∀ i : ℤ, |gridX (ρ n) i| ≤ R → |D i - g (gridX (ρ n) i) t₀| ≤ 4 * B ^ 2 * η := by
    intro i hi; set x₀ := gridX (ρ n) i; have hx₀ : x₀ ∈ Set.Icc (-R) R := abs_le.mp hi
    have hB_m : |m x₀ t₀| ≤ B := (hm_bd t₀ ht₀ x₀).trans
      ((le_max_left M_m M_mt).trans ((le_max_left _ _).trans (by dsimp [B]; linarith)))
    have hB_mt : |deriv (fun s ↦ m x₀ s) t₀| ≤ B := (hmt_bd t₀ ht₀ x₀).trans
      ((le_max_right M_m M_mt).trans ((le_max_left _ _).trans (by dsimp [B]; linarith)))
    have hB_v1 : |v x₀ t₁| ≤ B :=
      (by simpa [Real.norm_eq_abs] using hMv (x₀, t₁) ⟨hx₀, ht₁⟩ : |v x₀ t₁| ≤ M_v).trans
        ((le_max_left M_v 0).trans ((le_max_left _ _).trans
          ((le_max_right _ _).trans (by dsimp [B]; linarith))))
    have hB_vx : |deriv (fun y ↦ v y t₀) x₀| ≤ B :=
      (by simpa [Real.norm_eq_abs] using hMvx (x₀, t₀) ⟨hx₀, ht₀⟩ : _ ≤ M_vx).trans
        ((le_max_left M_vx 0).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (by dsimp [B]; linarith))))
    have hv_diff : |v x₀ t₁ - v x₀ t₀| ≤ η := by
      have hd : dist (x₀, t₁) (x₀, t₀) < δ_v := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
          show t₁ = t₀ + h n from gridT_succ (h n) k, add_sub_cancel_left, abs_of_pos (hh n)]
        exact hh_δv
      have hlt := hmod_v (x₀, t₁) ⟨hx₀, ht₁⟩ (x₀, t₀) ⟨hx₀, ht₀⟩ hd
      rw [Real.dist_eq] at hlt; exact hlt.le
    have hp1 : |((m x₀ t₁ - m x₀ t₀) / h n) * v x₀ t₁ - deriv (fun s ↦ m x₀ s) t₀ * v x₀ t₀| ≤
        2 * B * η := by
      rw [show ((m x₀ t₁ - m x₀ t₀) / h n) * v x₀ t₁ - deriv (fun s ↦ m x₀ s) t₀ * v x₀ t₀ =
        ((m x₀ t₁ - m x₀ t₀) / h n - deriv (fun s ↦ m x₀ s) t₀) * v x₀ t₁ +
          deriv (fun s ↦ m x₀ s) t₀ * (v x₀ t₁ - v x₀ t₀) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith [mul_le_mul ((hexp_m k hk i hi).1.le) hB_v1 (abs_nonneg _) hη.le,
        mul_le_mul hB_mt hv_diff (abs_nonneg _) (by linarith)]
    let Q_v : ℝ → ℝ := fun α ↦ (p1Interp (ρ n) vNext (charFoot (ρ n) (h n) i α) - v x₀ t₁) / h n
    have hp_int : Integrable (fun α ↦ p1Interp (ρ n) vNext (charFoot (ρ n) (h n) i α))
        (μSeq n k i : Measure ℝ) := integrable_of_continuous_of_support
      ((continuous_p1Interp (hρ n) vNext).comp
        (show Continuous (charFoot (ρ n) (h n) i) by rw [charFoot_def]; fun_prop)) (hsupp_μ i)
    have hint_id := integrable_of_continuous_of_support continuous_id' (hsupp_μ i)
    have hQ_eq : ((∫ α, p1Interp (ρ n) vNext (charFoot (ρ n) (h n) i α) ∂(μSeq n k i : Measure ℝ)) -
        v x₀ t₁) / h n = ∫ α, Q_v α ∂(μSeq n k i : Measure ℝ) := by
      rw [show (∫ α, p1Interp (ρ n) vNext (charFoot (ρ n) (h n) i α) ∂(μSeq n k i : Measure ℝ)) -
          v x₀ t₁ = ∫ α, (p1Interp (ρ n) vNext (charFoot (ρ n) (h n) i α) - v x₀ t₁)
            ∂(μSeq n k i : Measure ℝ) by
        rw [integral_sub hp_int (integrable_const _), integral_const]; simp [Measure.real],
        ← integral_div]
    have hQ_int : Integrable Q_v (μSeq n k i : Measure ℝ) :=
      (hp_int.sub (integrable_const _)).div_const (h n)
    have hae_Q : ∀ᵐ α ∂(μSeq n k i : Measure ℝ), |Q_v α - deriv (fun y ↦ v y t₀) x₀ * α| ≤ η := by
      rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
      refine measure_mono_null (fun α hα ↦ ?_) (hsupp_μ i); by_contra hmem
      exact hα ((hexp_v k hk i hi).2 α (not_not.mp hmem)).le
    have hQ_err : |(∫ α, Q_v α ∂(μSeq n k i : Measure ℝ)) -
        deriv (fun y ↦ v y t₀) x₀ * ∫ α, α ∂(μSeq n k i : Measure ℝ)| ≤ η := by
      rw [← integral_const_mul, ← integral_sub hQ_int (hint_id.const_mul _)]
      exact abs_integral_le_integral_abs.trans
        ((integral_mono_ae (hQ_int.sub (hint_id.const_mul _)).abs (integrable_const η)
          hae_Q).trans_eq (by rw [integral_const]; simp [Measure.real]))
    set αStar := -deriv (H x₀) (ϖ t₀ + deriv (fun y ↦ u y t₀) x₀)
    have hα_err : |deriv (fun y ↦ v y t₀) x₀ * (∫ α, α ∂(μSeq n k i : Measure ℝ)) -
        deriv (fun y ↦ v y t₀) x₀ * αStar| ≤ B * η := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul hB_vx (hctrl k hk i hi).1.le (abs_nonneg _) (by linarith)
    have hp2 : |m x₀ t₀ * (∫ α, Q_v α ∂(μSeq n k i : Measure ℝ)) -
        m x₀ t₀ * (deriv (fun y ↦ v y t₀) x₀ * αStar)| ≤ B * (η + B * η) := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul hB_m ((abs_sub_le _ _ _).trans (add_le_add hQ_err hα_err)) (abs_nonneg _)
        (by linarith)
    have hDg : D i - g x₀ t₀ =
        (((m x₀ t₁ - m x₀ t₀) / h n) * v x₀ t₁ - deriv (fun s ↦ m x₀ s) t₀ * v x₀ t₀) -
        (m x₀ t₀ * (∫ α, Q_v α ∂(μSeq n k i : Measure ℝ)) -
          m x₀ t₀ * (deriv (fun y ↦ v y t₀) x₀ * αStar)) := by
      dsimp only [D, g, flux, mGrid, vNext, x₀, αStar]; rw [hQ_eq]; ring
    rw [hDg]; refine (abs_sub _ _).trans ((add_le_add hp1 hp2).trans ?_)
    have h1 : 0 ≤ B * ((B - 1) * η) :=
      mul_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hB1) hη.le)
    have h2 : 0 ≤ (B - 1) * η := mul_nonneg (sub_nonneg.mpr hB1) hη.le
    linarith
  have herr_le := abs_tsum_compact_le (hρ n) hρ1.le hR.le (by positivity)
    (fun i hi ↦ by rw [hD_supp i hi, hg_supp _ _ hi, sub_self]) hd_bd
  have herr_lt : (2 * R + 3) * (4 * B ^ 2 * η) < ε / 2 := by
    dsimp only [η]; rw [show (2 * R + 3) * (4 * B ^ 2 * (ε / (10 * (2 * R + 3) * B ^ 2))) =
      (4 * (2 * R + 3) * B ^ 2 * ε) / (10 * (2 * R + 3) * B ^ 2) by ring,
      div_lt_iff₀ (by positivity)]
    have hpos : 0 < (2 * R + 3) * B ^ 2 * ε := by positivity
    linarith
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add (herr_le.trans_lt herr_lt) (hquad _ ht₀)).trans_eq (add_halves ε))

end Papers.arxiv_2403_02785

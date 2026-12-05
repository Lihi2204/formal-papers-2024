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

public import Papers.arxiv_2403_02785.WeakCompactness
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Spacetime Measure Quadrature and Prokhorov Compactness

This module establishes the support, finite mass, cell-integral quadrature, and Prokhorov
sequential compactness properties of `discreteSpacetimeMeasure` for Section 7.2 (`Proposition 7.7`
`\label{prop:convergence}`, lines 1586–1666) of `arXiv:2403.02785v1`, proved in Lean under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02785.discreteSpacetimeMeasure_compl_eq_zero`,
  `Papers.arxiv_2403_02785.isFiniteMeasure_discreteSpacetimeMeasure`: compact support on
  `[-R, R + ρ] × [0, T]` and finite-measure status.
* `Papers.arxiv_2403_02785.integral_discreteSpacetimeMeasure_eq_sum`,
  `Papers.arxiv_2403_02785.discreteSpacetimeMeasure_univ_eq`,
  `Papers.arxiv_2403_02785.discreteSpacetimeMeasure_univ_le`,
  `Papers.arxiv_2403_02785.abs_integral_discreteSpacetimeMeasure_sub_sum_le`: exact cell-sum
  representation, total mass, and uniform quadrature error against discrete Riemann sums.
* `Papers.arxiv_2403_02785.exists_subseq_tendsto_discreteSpacetimeMeasure`: Prokhorov
  subsequence extraction on `ℝ × ℝ` via `TauCeti.finite_measure_subseq_limit`, support refinement
  to `[-R, R] × [0, T]`, and convergence of both measure integrals and discrete spacetime pairings
  for all continuous test functions.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Section 1: Support, Finite Mass, and Quadrature of `discreteSpacetimeMeasure` -/

private lemma gridX_succ (ρ : ℝ) (i : ℤ) : gridX ρ (i + 1) = gridX ρ i + ρ := by
  simp [gridX_apply, Int.cast_add]; ring

private lemma nat_floor_lt_of_nonneg_of_lt {t h : ℝ} {N : ℕ} (hh : 0 < h) (ht0 : 0 ≤ t)
    (htN : t < (N : ℝ) * h) : Nat.floor (t / h) < N := by
  by_contra hge
  have hle : (N : ℝ) * h ≤ (Nat.floor (t / h) : ℝ) * h :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hge)) hh.le
  have hfl := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht0 hh.le))
  linarith

private lemma ceil_grid_out {ρ R : ℝ} (hρ : 0 < ρ) :
    let M : ℕ := Nat.ceil (max R 0 / ρ) + 1
    ∀ i : ℤ, (M : ℤ) ≤ |i| → R < |gridX ρ i| := by
  intro M i hi
  have h1 : (M : ℝ) ≤ |(i : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hi
  have h2 : max R 0 / ρ < (M : ℝ) := by
    have := Nat.le_ceil (max R 0 / ρ)
    dsimp only [M]; push_cast; linarith
  rw [gridX_apply, abs_mul, abs_of_pos hρ]
  exact (le_max_left R 0).trans_lt
    (((div_lt_iff₀ hρ).mp h2).trans_le (mul_le_mul_of_nonneg_right h1 hρ.le))

/-- Support of `discreteSpacetimeMeasure ρ h T N m`: vanishes outside `[-R, R + ρ] × [0, T]` when
`m k i = 0` for `k < N` and `R < |gridX ρ i|`. -/
theorem discreteSpacetimeMeasure_compl_eq_zero {ρ h T R : ℝ} {N : ℕ} {m : ℕ → ℤ → ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hNh : (N : ℝ) * h = T)
    (hm_supp : ∀ k < N, ∀ i : ℤ, R < |gridX ρ i| → m k i = 0) :
    discreteSpacetimeMeasure ρ h T N m ((Set.Icc (-R) (R + ρ) ×ˢ Set.Icc 0 T)ᶜ) = 0 := by
  rw [discreteSpacetimeMeasure_def, spacetimeDensityMeasure_def]
  have hf_meas : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (stepGridDensity ρ h N m z.1 z.2)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_stepGridDensity ρ h N m)
  rw [MeasureTheory.withDensity_apply_eq_zero hf_meas]
  have hinter : {z : ℝ × ℝ | ENNReal.ofReal (stepGridDensity ρ h N m z.1 z.2) ≠ 0} ∩
      (Set.Icc (-R) (R + ρ) ×ˢ Set.Icc 0 T)ᶜ = ∅ := by
    ext ⟨x, t⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hpos, hmem⟩
    rw [stepGridDensity_apply] at hpos
    split_ifs at hpos with ht
    · have hk_lt : Nat.floor (t / h) < N :=
        nat_floor_lt_of_nonneg_of_lt hh ht.1 (hNh.symm ▸ ht.2.trans_eq hNh)
      have hj_le : |gridX ρ ⌊x / ρ⌋| ≤ R := by
        by_contra hgt
        rw [hm_supp _ hk_lt _ (not_le.mp hgt)] at hpos
        exact lt_irrefl _ hpos
      have hj_lo : gridX ρ ⌊x / ρ⌋ ≤ x := by
        rw [gridX_apply]; exact (le_div_iff₀ hρ).mp (Int.floor_le (x / ρ))
      have hj_hi : x < gridX ρ ⌊x / ρ⌋ + ρ := by
        have hlt := (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (x / ρ))
        rw [gridX_apply]; linarith
      have habs := abs_le.mp hj_le
      exact hmem ⟨⟨by linarith, by linarith⟩, ⟨ht.1, ht.2.le.trans hNh.le⟩⟩
    · exact absurd hpos (lt_irrefl _)
  rw [hinter, measure_empty]

/-- Finiteness of `discreteSpacetimeMeasure ρ h T N m` when `m` is compactly supported on `k < N`.
-/
theorem isFiniteMeasure_discreteSpacetimeMeasure {ρ h T R : ℝ} {N : ℕ} {m : ℕ → ℤ → ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hNh : (N : ℝ) * h = T)
    (hm_supp : ∀ k < N, ∀ i : ℤ, R < |gridX ρ i| → m k i = 0) :
    IsFiniteMeasure (discreteSpacetimeMeasure ρ h T N m) := by
  let K : Set (ℝ × ℝ) := Set.Icc (-R) (R + ρ) ×ˢ Set.Icc 0 T
  let M : ℕ := Nat.ceil (max R 0 / ρ) + 1
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let C_step : ℝ := ∑ k ∈ Finset.range N, ∑ i ∈ S, |m k i|
  have hC_nn : 0 ≤ C_step := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hstep_le : ∀ z : ℝ × ℝ, stepGridDensity ρ h N m z.1 z.2 ≤ C_step := fun ⟨x, t⟩ ↦ by
    rw [stepGridDensity_apply]; split_ifs with ht
    · have hk_lt : Nat.floor (t / h) < N := nat_floor_lt_of_nonneg_of_lt hh ht.1 ht.2
      by_cases hi : ⌊x / ρ⌋ ∈ S
      · refine (le_abs_self _).trans ?_
        have h1 : |m (Nat.floor (t / h)) ⌊x / ρ⌋| ≤ ∑ i ∈ S, |m (Nat.floor (t / h)) i| :=
          Finset.single_le_sum (f := fun i ↦ |m (Nat.floor (t / h)) i|)
            (fun _ _ ↦ abs_nonneg _) hi
        exact h1.trans (Finset.single_le_sum (f := fun k ↦ ∑ i ∈ S, |m k i|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk_lt))
      · have hij : (M : ℤ) < |⌊x / ρ⌋| :=
          not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
        rw [hm_supp _ hk_lt _ (ceil_grid_out hρ _ hij.le)]; exact hC_nn
    · exact hC_nn
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hcompl : discreteSpacetimeMeasure ρ h T N m Kᶜ = 0 :=
    discreteSpacetimeMeasure_compl_eq_zero hρ hh hNh hm_supp
  have hK_lt : discreteSpacetimeMeasure ρ h T N m K < ⊤ := by
    rw [discreteSpacetimeMeasure_def, spacetimeDensityMeasure_def,
      MeasureTheory.withDensity_apply _ hK_meas]
    have hle : (∫⁻ z in K, ENNReal.ofReal (stepGridDensity ρ h N m z.1 z.2)
        ∂volume.restrict (Set.univ ×ˢ Set.Ioc 0 T)) ≤ ENNReal.ofReal C_step * volume K := by
      refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hstep_le z)).trans ?_
      rw [lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply hK_meas]
      exact mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) bot_le
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
  refine ⟨?_⟩
  rw [← measure_add_measure_compl hK_meas, hcompl, add_zero]
  exact hK_lt

private lemma intervalIntegral_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ k < n, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ k ∈ Finset.range n, f k x) volume a b ∧
      (∫ x in a..b, ∑ k ∈ Finset.range n, f k x) = ∑ k ∈ Finset.range n, ∫ x in a..b, f k x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk) with ⟨hsum_int, hsum_eq⟩
    have hn_int := hf n (Nat.lt_succ_self n)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_range_succ]; exact hsum_int.add hn_int
    · simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add hsum_int hn_int, hsum_eq]

private lemma intervalIntegrable_adjacent_range {n : ℕ} {p : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ k < n, IntervalIntegrable f volume (p k) (p (k + 1))) :
    IntervalIntegrable f volume (p 0) (p n) := by
  induction n with
  | zero => exact IntervalIntegrable.refl
  | succ n ih =>
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).trans (hf n (Nat.lt_succ_self n))

private lemma sum_range_idx_eq_Icc (M : ℕ) (φ : ℤ → ℝ) :
    ∑ j ∈ Finset.range (2 * M + 1), φ (-(M : ℤ) + (j : ℤ)) =
      ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), φ i := by
  let idx : ℕ → ℤ := fun j ↦ -(M : ℤ) + (j : ℤ)
  have himg : (Finset.range (2 * M + 1)).image idx = Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    ext i; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc, idx]
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · rintro ⟨h1, h2⟩; refine ⟨(i + M).toNat, by omega, by omega⟩
  rw [← himg, Finset.sum_image]
  intro j₁ _ j₂ _ h; dsimp only [idx] at h; omega

/-- Exact cell-sum decomposition of `∫ g d(discreteSpacetimeMeasure ρ h T N m)` for continuous `g`
and nonnegative compactly supported `m`. -/
theorem integral_discreteSpacetimeMeasure_eq_sum {ρ h T R : ℝ} {N : ℕ} {m : ℕ → ℤ → ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hT : 0 < T) (hNh : (N : ℝ) * h = T)
    (hm_nn : ∀ k < N, ∀ i : ℤ, 0 ≤ m k i)
    (hm_supp : ∀ k < N, ∀ i : ℤ, R < |gridX ρ i| → m k i = 0)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    let M : ℕ := Nat.ceil (max R 0 / ρ) + 1
    (∫ z : ℝ × ℝ, g z ∂discreteSpacetimeMeasure ρ h T N m) =
      ∑ k ∈ Finset.range N, ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        m k i * ∫ x in (gridX ρ i)..(gridX ρ (i + 1)),
          ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t) := by
  intro M
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hm_out : ∀ k < N, ∀ i : ℤ, (M : ℤ) ≤ |i| → m k i = 0 :=
    fun k hk i hi ↦ hm_supp k hk i (ceil_grid_out hρ i hi)
  have hd_nn : ∀ z : ℝ × ℝ, 0 ≤ stepGridDensity ρ h N m z.1 z.2 := fun ⟨x, t⟩ ↦ by
    rw [stepGridDensity_apply]; split_ifs with ht
    · exact hm_nn _ (nat_floor_lt_of_nonneg_of_lt hh ht.1 ht.2) _
    · exact le_rfl
  rw [discreteSpacetimeMeasure_def, spacetimeDensityMeasure_def]
  have hd_meas : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (stepGridDensity ρ h N m z.1 z.2)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_stepGridDensity ρ h N m)
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun z : ℝ × ℝ ↦
      (ENNReal.ofReal (stepGridDensity ρ h N m z.1 z.2)).toReal • g z) =
      fun z : ℝ × ℝ ↦ stepGridDensity ρ h N m z.1 z.2 * g z := by
    ext z; rw [ENNReal.toReal_ofReal (hd_nn z), smul_eq_mul]
  rw [hcongr]
  let X_box : Set ℝ := Set.Ioc (gridX ρ (-(M : ℤ))) (gridX ρ ((M : ℤ) + 1))
  let K_set : Set (ℝ × ℝ) := X_box ×ˢ Set.Ioc 0 T
  have hK_meas : MeasurableSet K_set := measurableSet_Ioc.prod measurableSet_Ioc
  have hsub : K_set ⊆ Set.univ ×ˢ Set.Ioc 0 T := Set.prod_mono (Set.subset_univ _) le_rfl
  have hcompl : ∀ z ∈ (Set.univ ×ˢ Set.Ioc 0 T) \ K_set,
      stepGridDensity ρ h N m z.1 z.2 * g z = 0 := by
    rintro ⟨x, t⟩ ⟨hz_u, hz_nK⟩
    have hx_nX : x ∉ X_box := fun hx ↦ hz_nK ⟨hx, hz_u.2⟩
    have hi_ge : (M : ℤ) ≤ |⌊x / ρ⌋| := by
      simp only [X_box, Set.mem_Ioc, not_and_or, not_lt, not_le, gridX_apply] at hx_nX
      rcases hx_nX with hle | hgt
      · have hfl : ⌊x / ρ⌋ ≤ -(M : ℤ) := Int.floor_le_iff.mpr <|
          ((div_le_iff₀ hρ).mpr (by exact_mod_cast hle)).trans_lt (lt_add_one _)
        rw [abs_of_nonpos (by omega)]; omega
      · have h1 : (((M : ℤ) + 1 : ℤ) : ℝ) < x / ρ :=
          (lt_div_iff₀ hρ).mpr (by exact_mod_cast hgt)
        have h3 : (((M : ℤ) + 1 : ℤ) : ℝ) < (⌊x / ρ⌋ : ℝ) + 1 :=
          h1.trans (Int.lt_floor_add_one (x / ρ))
        have h4 : ((M : ℤ) + 1 : ℤ) < ⌊x / ρ⌋ + 1 := by exact_mod_cast h3
        rw [abs_of_nonneg (by omega)]; omega
    rw [stepGridDensity_apply]; split_ifs with ht
    · rw [hm_out _ (nat_floor_lt_of_nonneg_of_lt hh ht.1 ht.2) _ hi_ge, zero_mul]
    · rw [zero_mul]
  let M_step : ℝ := ∑ k ∈ Finset.range N, ∑ i ∈ S, |m k i|
  have hM_step_nn : 0 ≤ M_step :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hstep_bd : ∀ z : ℝ × ℝ, |stepGridDensity ρ h N m z.1 z.2| ≤ M_step := fun ⟨x, t⟩ ↦ by
    rw [stepGridDensity_apply]; split_ifs with ht
    · have hk_lt : Nat.floor (t / h) < N := nat_floor_lt_of_nonneg_of_lt hh ht.1 ht.2
      by_cases hi : ⌊x / ρ⌋ ∈ S
      · have h1 : |m (Nat.floor (t / h)) ⌊x / ρ⌋| ≤ ∑ i ∈ S, |m (Nat.floor (t / h)) i| :=
          Finset.single_le_sum (f := fun i ↦ |m (Nat.floor (t / h)) i|)
            (fun _ _ ↦ abs_nonneg _) hi
        exact h1.trans (Finset.single_le_sum (f := fun k ↦ ∑ i ∈ S, |m k i|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk_lt))
      · have hij : (M : ℤ) < |⌊x / ρ⌋| :=
          not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
        rw [hm_out _ hk_lt _ hij.le, abs_zero]; exact hM_step_nn
    · rw [abs_zero]; exact hM_step_nn
  let K_comp : Set (ℝ × ℝ) := Set.Icc (gridX ρ (-(M : ℤ))) (gridX ρ ((M : ℤ) + 1)) ×ˢ Set.Icc 0 T
  obtain ⟨C_g, hCg⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := K_comp) hg.continuousOn
  have hK_sub : K_set ⊆ K_comp := Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hmeas_fg : Measurable (fun z : ℝ × ℝ ↦ stepGridDensity ρ h N m z.1 z.2 * g z) :=
    (measurable_stepGridDensity ρ h N m).mul hg.measurable
  have hint_K : IntegrableOn (fun z : ℝ × ℝ ↦ stepGridDensity ρ h N m z.1 z.2 * g z) K_set := by
    refine IntegrableOn.mono_set (t := K_comp) ?_ hK_sub
    refine ((integrableOn_const (C := M_step * max C_g 0)
      ((isCompact_Icc.prod isCompact_Icc).measure_ne_top)).mono'
      hmeas_fg.aestronglyMeasurable ?_)
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hg_z : |g z| ≤ max C_g 0 :=
      (by simpa [Real.norm_eq_abs] using hCg z hz : |g z| ≤ C_g).trans (le_max_left _ _)
    exact mul_le_mul (hstep_bd z) hg_z (abs_nonneg _) hM_step_nn
  have hrest : (∫ z in Set.univ ×ˢ Set.Ioc 0 T, stepGridDensity ρ h N m z.1 z.2 * g z) =
      ∫ z in K_set, stepGridDensity ρ h N m z.1 z.2 * g z := by
    rw [← Measure.restrict_inter_add_sdiff (Set.univ ×ˢ Set.Ioc 0 T) hK_meas,
      Set.inter_eq_self_of_subset_right hsub]
    have hint_diff : IntegrableOn (fun z : ℝ × ℝ ↦ stepGridDensity ρ h N m z.1 z.2 * g z)
        ((Set.univ ×ˢ Set.Ioc 0 T) \ K_set) :=
      (integrableOn_zero (s := (Set.univ ×ˢ Set.Ioc 0 T) \ K_set)).congr_fun
        (fun z hz ↦ (hcompl z hz).symm)
        ((MeasurableSet.univ.prod measurableSet_Ioc).diff hK_meas)
    have hz_diff : (∫ z in (Set.univ ×ˢ Set.Ioc 0 T) \ K_set,
        stepGridDensity ρ h N m z.1 z.2 * g z) = 0 := by
      have hae0 : ∀ᵐ z ∂volume.restrict ((Set.univ ×ˢ Set.Ioc 0 T) \ K_set),
          stepGridDensity ρ h N m z.1 z.2 * g z = 0 := by
        rw [ae_restrict_iff' ((MeasurableSet.univ.prod measurableSet_Ioc).diff hK_meas)]
        exact Filter.Eventually.of_forall hcompl
      rw [integral_congr_ae hae0, integral_zero]
    rw [integral_add_measure hint_K hint_diff, hz_diff, add_zero]
  rw [hrest]
  have hint_prod : IntegrableOn (fun z : ℝ × ℝ ↦ stepGridDensity ρ h N m z.1 z.2 * g z)
      K_set (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hx_le : gridX ρ (-(M : ℤ)) ≤ gridX ρ ((M : ℤ) + 1) := by
    rw [gridX_apply, gridX_apply]; refine mul_le_mul_of_nonneg_right ?_ hρ.le
    exact_mod_cast (by omega : -(M : ℤ) ≤ (M : ℤ) + 1)
  rw [← intervalIntegral.integral_of_le hx_le]
  simp_rw [← intervalIntegral.integral_of_le hT.le]
  have hcell_t : ∀ (x : ℝ) (k : ℕ), k < N →
      IntervalIntegrable (fun t ↦ stepGridDensity ρ h N m x t * g (x, t))
        volume (gridT h k) (gridT h (k + 1)) ∧
      (∫ t in (gridT h k)..(gridT h (k + 1)), stepGridDensity ρ h N m x t * g (x, t)) =
        m k ⌊x / ρ⌋ * ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t) := by
    intro x k hk
    have hc_g : Continuous (fun t ↦ m k ⌊x / ρ⌋ * g (x, t)) :=
      continuous_const.mul (hg.comp (continuous_const.prodMk continuous_id'))
    have hcongr_t : Set.EqOn (fun t ↦ m k ⌊x / ρ⌋ * g (x, t))
        (fun t ↦ stepGridDensity ρ h N m x t * g (x, t))
        (Set.uIoo (gridT h k) (gridT h (k + 1))) := by
      intro t ht; dsimp only
      have htk_le : gridT h k ≤ gridT h (k + 1) := by rw [gridT_succ]; linarith
      rw [Set.uIoo_of_le htk_le] at ht
      have ht_co : t ∈ Set.Ico (gridT h k) (gridT h (k + 1)) := ⟨ht.1.le, ht.2⟩
      have ht0 : 0 ≤ t := (gridT_nonneg hh.le k).trans ht_co.1
      have htN : t < (N : ℝ) * h := ht_co.2.trans_le <| by
        rw [gridT_apply]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le
      rw [stepGridDensity_apply, ite_eq_left_iff.mpr (fun hneg ↦ absurd ⟨ht0, htN⟩ hneg)]
      have hfl : Nat.floor (t / h) = k := by
        rw [Nat.floor_eq_iff (div_nonneg ht0 hh.le)]
        have hlo := ht_co.1; have hhi := ht_co.2
        rw [gridT_apply] at hlo hhi
        exact ⟨(le_div_iff₀ hh).mpr hlo, (div_lt_iff₀ hh).mpr (by push_cast at hhi; exact hhi)⟩
      rw [hfl]
    refine ⟨(hc_g.intervalIntegrable _ _).congr_uIoo hcongr_t, ?_⟩
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have htk_le : gridT h k ≤ gridT h (k + 1) := by rw [gridT_succ]; linarith
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (gridT h (k + 1)))] with t ht1 hmem
    rw [Set.uIoc_of_le htk_le] at hmem
    exact (hcongr_t (by rw [Set.uIoo_of_le htk_le]; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩)).symm
  have ht_sum : ∀ x : ℝ, (∫ t in (0 : ℝ)..T, stepGridDensity ρ h N m x t * g (x, t)) =
      ∑ k ∈ Finset.range N, m k ⌊x / ρ⌋ * ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t) := by
    intro x
    rw [← show gridT h 0 = 0 by simp [gridT_apply],
      ← show gridT h N = T by rw [gridT_apply, hNh],
      ← intervalIntegral.sum_integral_adjacent_intervals (fun k hk ↦ (hcell_t x k hk).1)]
    exact Finset.sum_congr rfl fun k hk ↦ (hcell_t x k (Finset.mem_range.mp hk)).2
  simp_rw [ht_sum]
  let idx : ℕ → ℤ := fun j ↦ -(M : ℤ) + (j : ℤ)
  have hcell_x : ∀ k < N, ∀ j < 2 * M + 1,
      IntervalIntegrable (fun x ↦ m k ⌊x / ρ⌋ * ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t))
        volume (gridX ρ (idx j)) (gridX ρ (idx (j + 1))) ∧
      (∫ x in (gridX ρ (idx j))..(gridX ρ (idx (j + 1))),
          m k ⌊x / ρ⌋ * ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t)) =
        m k (idx j) * ∫ x in (gridX ρ (idx j))..(gridX ρ (idx (j + 1))),
          ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t) := by
    intro k _ j _
    have hc_I : Continuous (fun x ↦ ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t)) :=
      continuous_intervalIntegral_swap (F := fun t x ↦ g (x, t)) (hg.comp continuous_swap)
    have hc_mg : Continuous (fun x ↦ m k (idx j) *
        ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t)) := continuous_const.mul hc_I
    have hidx_succ : gridX ρ (idx (j + 1)) = gridX ρ (idx j + 1) := by
      dsimp only [idx]; rw [gridX_apply, gridX_apply]; push_cast; ring
    have hxi_le : gridX ρ (idx j) ≤ gridX ρ (idx (j + 1)) := by
      rw [hidx_succ, gridX_succ]; linarith
    have hcongr_x : Set.EqOn (fun x ↦ m k (idx j) *
          ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t))
        (fun x ↦ m k ⌊x / ρ⌋ * ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t))
        (Set.uIoo (gridX ρ (idx j)) (gridX ρ (idx (j + 1)))) := by
      intro x hx; dsimp only
      rw [Set.uIoo_of_le hxi_le, hidx_succ] at hx
      have hfl : ⌊x / ρ⌋ = idx j := Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hρ).mpr
        (by simpa [gridX_apply] using hx.1.le),
        (div_lt_iff₀ hρ).mpr (by simpa [gridX_apply, Int.cast_add, Int.cast_one, add_mul,
          one_mul] using hx.2)⟩
      rw [hfl]
    refine ⟨(hc_mg.intervalIntegrable _ _).congr_uIoo hcongr_x, ?_⟩
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (gridX ρ (idx (j + 1))))] with
      x hx1 hmem
    rw [Set.uIoc_of_le hxi_le] at hmem
    exact (hcongr_x (by rw [Set.uIoo_of_le hxi_le]; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩)).symm
  have hx_int : ∀ k < N, IntervalIntegrable
      (fun x ↦ m k ⌊x / ρ⌋ * ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t))
      volume (gridX ρ (-(M : ℤ))) (gridX ρ ((M : ℤ) + 1)) := fun k hk ↦ by
    have h0 : idx 0 = -(M : ℤ) := by dsimp [idx]; ring
    have hN : idx (2 * M + 1) = (M : ℤ) + 1 := by dsimp [idx]; omega
    rw [← h0, ← hN]
    exact intervalIntegrable_adjacent_range (p := fun j ↦ gridX ρ (idx j))
      fun j hj ↦ (hcell_x k hk j hj).1
  rw [(intervalIntegral_sum_range hx_int).2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN := Finset.mem_range.mp hk
  have h0 : idx 0 = -(M : ℤ) := by dsimp [idx]; ring
  have hN : idx (2 * M + 1) = (M : ℤ) + 1 := by dsimp [idx]; omega
  rw [← h0, ← hN, ← intervalIntegral.sum_integral_adjacent_intervals
    (fun j hj ↦ (hcell_x k hkN j hj).1)]
  rw [Finset.sum_congr rfl fun j hj ↦ (hcell_x k hkN j (Finset.mem_range.mp hj)).2]
  have heq_j : ∀ j ∈ Finset.range (2 * M + 1),
      m k (idx j) * ∫ x in (gridX ρ (idx j))..(gridX ρ (idx (j + 1))),
        ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t) =
      m k (idx j) * ∫ x in (gridX ρ (idx j))..(gridX ρ (idx j + 1)),
        ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t) := by
    intro j _
    rw [show idx (j + 1) = idx j + 1 by dsimp only [idx]; push_cast; ring]
  rw [Finset.sum_congr rfl heq_j]
  exact sum_range_idx_eq_Icc M fun i ↦ m k i *
    ∫ x in (gridX ρ i)..(gridX ρ (i + 1)), ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t)

/-- Total mass of `discreteSpacetimeMeasure ρ h T N m`. -/
theorem discreteSpacetimeMeasure_univ_eq {ρ h T R : ℝ} {N : ℕ} {m : ℕ → ℤ → ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hT : 0 < T) (hNh : (N : ℝ) * h = T)
    (hm_nn : ∀ k < N, ∀ i : ℤ, 0 ≤ m k i)
    (hm_supp : ∀ k < N, ∀ i : ℤ, R < |gridX ρ i| → m k i = 0) :
    discreteSpacetimeMeasure ρ h T N m Set.univ =
      ENNReal.ofReal (∑ k ∈ Finset.range N, h * ∑' i : ℤ, m k i * ρ) := by
  have : IsFiniteMeasure (discreteSpacetimeMeasure ρ h T N m) :=
    isFiniteMeasure_discreteSpacetimeMeasure hρ hh hNh hm_supp
  have h1 := integral_discreteSpacetimeMeasure_eq_sum hρ hh hT hNh hm_nn hm_supp
    (g := fun _ ↦ (1 : ℝ)) continuous_const
  dsimp only at h1
  rw [integral_const, smul_eq_mul, mul_one, Measure.real] at h1
  let M : ℕ := Nat.ceil (max R 0 / ρ) + 1
  have hcell : ∀ k < N, ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      m k i * ∫ _x in (gridX ρ i)..(gridX ρ (i + 1)),
        ∫ _t in (gridT h k)..(gridT h (k + 1)), (1 : ℝ) =
      h * ∑' i : ℤ, m k i * ρ := fun k hk ↦ by
    have hts : (∑' i : ℤ, m k i * ρ) =
        ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), m k i * ρ :=
      tsum_eq_sum fun i hi ↦ by
        have hij : (M : ℤ) < |i| := not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
        rw [hm_supp k hk i (ceil_grid_out hρ i hij.le), zero_mul]
    rw [hts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      mul_one, gridT_succ, add_sub_cancel_left, gridX_succ, add_sub_cancel_left]
    ring
  rw [Finset.sum_congr rfl fun k hk ↦ hcell k (Finset.mem_range.mp hk)] at h1
  rw [← h1, ENNReal.ofReal_toReal (measure_ne_top _ Set.univ)]

/-- Uniform mass upper bound on `discreteSpacetimeMeasure` from slice mass bounds `≤ C_m`. -/
theorem discreteSpacetimeMeasure_univ_le {ρ h T R C_m : ℝ} {N : ℕ} {m : ℕ → ℤ → ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hT : 0 < T) (hNh : (N : ℝ) * h = T)
    (hm_nn : ∀ k < N, ∀ i : ℤ, 0 ≤ m k i)
    (hm_supp : ∀ k < N, ∀ i : ℤ, R < |gridX ρ i| → m k i = 0)
    (hm_mass : ∀ k < N, (∑' i : ℤ, m k i * ρ) ≤ C_m) :
    discreteSpacetimeMeasure ρ h T N m Set.univ ≤ ENNReal.ofReal (T * C_m) := by
  rw [discreteSpacetimeMeasure_univ_eq hρ hh hT hNh hm_nn hm_supp]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ k ∈ Finset.range N, h * ∑' i : ℤ, m k i * ρ
      ≤ ∑ _k ∈ Finset.range N, h * C_m :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (hm_mass k (Finset.mem_range.mp hk)) hh.le
    _ = T * C_m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hNh]

/-- Spacetime quadrature error bound between `∫ g d(discreteSpacetimeMeasure)` and the discrete
Riemann sum `∑ k, h * ρ * ∑' i, g (x_i, t_k) m_{k,i}`. -/
theorem abs_integral_discreteSpacetimeMeasure_sub_sum_le {ρ h T R η C_m : ℝ} {N : ℕ}
    {m : ℕ → ℤ → ℝ} {g : ℝ × ℝ → ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hT : 0 < T)
    (hNh : (N : ℝ) * h = T) (hη : 0 ≤ η)
    (hm_nn : ∀ k < N, ∀ i : ℤ, 0 ≤ m k i)
    (hm_supp : ∀ k < N, ∀ i : ℤ, R < |gridX ρ i| → m k i = 0)
    (hm_mass : ∀ k < N, (∑' i : ℤ, m k i * ρ) ≤ C_m)
    (hg : Continuous g)
    (hosc : ∀ x₁ x₂ t₁ t₂ : ℝ, x₁ ∈ Set.Icc (-R) (R + ρ) → x₂ ∈ Set.Icc (-R) (R + ρ) →
      t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → |x₁ - x₂| ≤ ρ → |t₁ - t₂| ≤ h →
      |g (x₁, t₁) - g (x₂, t₂)| ≤ η) :
    |∫ z : ℝ × ℝ, g z ∂discreteSpacetimeMeasure ρ h T N m -
      ∑ k ∈ Finset.range N, h * (ρ * ∑' i : ℤ, g (gridX ρ i, gridT h k) * m k i)| ≤
      η * (T * C_m) := by
  let M : ℕ := Nat.ceil (max R 0 / ρ) + 1
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  rw [integral_discreteSpacetimeMeasure_eq_sum hρ hh hT hNh hm_nn hm_supp hg]
  have hsum_eq : ∑ k ∈ Finset.range N, h * (ρ * ∑' i : ℤ, g (gridX ρ i, gridT h k) * m k i) =
      ∑ k ∈ Finset.range N, ∑ i ∈ S, m k i * (g (gridX ρ i, gridT h k) * (ρ * h)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN := Finset.mem_range.mp hk
    rw [tsum_eq_sum (s := S) fun i hi ↦ by
      have hij : (M : ℤ) < |i| := not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
      rw [hm_supp k hkN i (ceil_grid_out hρ i hij.le), mul_zero], Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq, ← Finset.sum_sub_distrib]
  have hk_err : ∀ k ∈ Finset.range N,
      |(∑ i ∈ S, m k i * ∫ x in (gridX ρ i)..(gridX ρ (i + 1)),
          ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t)) -
        ∑ i ∈ S, m k i * (g (gridX ρ i, gridT h k) * (ρ * h))| ≤
        η * (h * ∑' i : ℤ, m k i * ρ) := by
    intro k hk; have hkN := Finset.mem_range.mp hk
    rw [← Finset.sum_sub_distrib]
    have hts : (∑' i : ℤ, m k i * ρ) = ∑ i ∈ S, m k i * ρ :=
      tsum_eq_sum fun i hi ↦ by
        have hij : (M : ℤ) < |i| := not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
        rw [hm_supp k hkN i (ceil_grid_out hρ i hij.le), zero_mul]
    rw [hts, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hm_nn k hkN i)]
    rcases le_or_gt |gridX ρ i| R with hiR | hiR
    · have hc1 : g (gridX ρ i, gridT h k) * (ρ * h) =
          ∫ x in (gridX ρ i)..(gridX ρ (i + 1)), ∫ t in (gridT h k)..(gridT h (k + 1)),
            g (gridX ρ i, gridT h k) := by
        rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
          smul_eq_mul, gridT_succ, add_sub_cancel_left, gridX_succ, add_sub_cancel_left]
        ring
      have hc_x : Continuous (fun x ↦ ∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t)) :=
        continuous_intervalIntegral_swap (F := fun t x ↦ g (x, t)) (hg.comp continuous_swap)
      rw [hc1, ← intervalIntegral.integral_sub (hc_x.intervalIntegrable _ _)
        (intervalIntegrable_const)]
      have hsub_x : ∀ x ∈ Set.uIoc (gridX ρ i) (gridX ρ (i + 1)),
          ‖(∫ t in (gridT h k)..(gridT h (k + 1)), g (x, t)) -
            (∫ _t in (gridT h k)..(gridT h (k + 1)), g (gridX ρ i, gridT h k))‖ ≤ η * h := by
        intro x hx
        rw [Set.uIoc_of_le (by rw [gridX_succ]; linarith)] at hx
        have hcx_t : Continuous (fun t ↦ g (x, t)) :=
          hg.comp (continuous_const.prodMk continuous_id')
        rw [← intervalIntegral.integral_sub (hcx_t.intervalIntegrable _ _) intervalIntegrable_const]
        have hbd_t : ∀ t ∈ Set.uIoc (gridT h k) (gridT h (k + 1)),
            ‖g (x, t) - g (gridX ρ i, gridT h k)‖ ≤ η := fun t ht ↦ by
          rw [Set.uIoc_of_le (by rw [gridT_succ]; linarith)] at ht
          have hx₀ : gridX ρ i ∈ Set.Icc (-R) (R + ρ) :=
            ⟨(abs_le.mp hiR).1, (abs_le.mp hiR).2.trans (by linarith)⟩
          have hx₁ : x ∈ Set.Icc (-R) (R + ρ) :=
            ⟨hx₀.1.trans hx.1.le, hx.2.trans (by rw [gridX_succ]; linarith [(abs_le.mp hiR).2])⟩
          have ht₀ := gridT_mem_Icc hh hNh hkN.le
          have ht₁ : t ∈ Set.Icc 0 T := ⟨ht₀.1.trans ht.1.le,
            ht.2.trans (gridT_mem_Icc hh hNh (Nat.succ_le_of_lt hkN)).2⟩
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hosc _ _ _ _ hx₀ hx₁ ht₀ ht₁
            (abs_le.mpr ⟨by rw [gridX_succ] at hx; linarith [hx.2], by linarith [hx.1]⟩)
            (abs_le.mpr ⟨by rw [gridT_succ] at ht; linarith [ht.2], by linarith [ht.1]⟩)
        simpa [Real.norm_eq_abs, gridT_succ, abs_of_pos hh] using
          intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
      have hix := intervalIntegral.norm_integral_le_of_norm_le_const hsub_x
      have hdx : |gridX ρ (i + 1) - gridX ρ i| = ρ := by
        rw [gridX_succ, add_sub_cancel_left, abs_of_pos hρ]
      rw [Real.norm_eq_abs, hdx] at hix
      exact (mul_le_mul_of_nonneg_left hix (hm_nn k hkN i)).trans_eq (by ring)
    · simp [hm_supp k hkN i hiR]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hk_err).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hη
  calc ∑ k ∈ Finset.range N, h * ∑' i : ℤ, m k i * ρ
      ≤ ∑ _k ∈ Finset.range N, h * C_m :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (hm_mass k (Finset.mem_range.mp hk)) hh.le
    _ = T * C_m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hNh]

/-! ### Section 2: Prokhorov Compactness and Weak Convergence of Discrete Measures -/

private def bcf_unit_cutoff {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ max 0 (min 1 (φ z)), continuous_const.max (continuous_const.min hφ)⟩ 1
    fun x y ↦ by
      have hx0 : 0 ≤ max (0 : ℝ) (min 1 (φ x)) := le_max_left _ _
      have hx1 : max (0 : ℝ) (min 1 (φ x)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hy0 : 0 ≤ max (0 : ℝ) (min 1 (φ y)) := le_max_left _ _
      have hy1 : max (0 : ℝ) (min 1 (φ y)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.dist_eq]; simp only [ContinuousMap.coe_mk]; rw [abs_le]; constructor <;> linarith

private lemma measure_gt_null_of_cutoff {μ : Measure (ℝ × ℝ)} {μSeq : ℕ → Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ]
    (hlim : ∀ g : (ℝ × ℝ) →ᵇ ℝ, Filter.Tendsto (fun n ↦ ∫ z, g z ∂μSeq n) Filter.atTop
      (nhds (∫ z, g z ∂μ)))
    {L : ℝ × ℝ → ℝ} (hL : Continuous L) {a : ℝ}
    (hev : ∀ δ > 0, ∀ᶠ n in Filter.atTop, ∀ᵐ z ∂μSeq n, L z ≤ a + δ / 2) :
    μ {z : ℝ × ℝ | a < L z} = 0 := by
  have heq : {z : ℝ × ℝ | a < L z} = ⋃ m : ℕ, {z : ℝ × ℝ | a + 1 / ((m : ℝ) + 1) ≤ L z} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hlt; obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩; have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  rw [heq]; refine measure_iUnion_null fun m ↦ ?_
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let f : (ℝ × ℝ) →ᵇ ℝ := bcf_unit_cutoff (φ := fun z ↦ (L z - (a + δ / 2)) * (2 / δ))
    ((hL.sub continuous_const).mul continuous_const)
  have hf_int0 : (∫ z : ℝ × ℝ, f z ∂μ) = 0 := by
    refine tendsto_nhds_unique (hlim f) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev δ hδ] with n hn
    have hae : (fun z ↦ f z) =ᵐ[μSeq n] fun _ ↦ (0 : ℝ) := hn.mono fun z hz ↦ by
      have hle : (L z - (a + δ / 2)) * (2 / δ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      dsimp only [f, bcf_unit_cutoff, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
    rw [integral_congr_ae hae, integral_zero]
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ by
    dsimp only [f, bcf_unit_cutoff, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    exact le_max_left _ _
  have hge := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hf_nn) (f.integrable μ) 1
  rw [one_mul, hf_int0] at hge
  have hsub : μ.real {z : ℝ × ℝ | a + δ ≤ L z} ≤ μ.real {z : ℝ × ℝ | 1 ≤ f z} := by
    rw [Measure.real, Measure.real]
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun z hz ↦ ?_)
    have h1 : 1 ≤ (L z - (a + δ / 2)) * (2 / δ) := by
      have hz' : a + δ ≤ L z := hz
      have hmul : (δ / 2) * (2 / δ) ≤ (L z - (a + δ / 2)) * (2 / δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rwa [show (δ / 2) * (2 / δ) = 1 by field_simp [hδ.ne']] at hmul
    exact le_max_of_le_right (le_min le_rfl h1)
  have hr : μ.real {z : ℝ × ℝ | a + δ ≤ L z} = 0 := le_antisymm (hsub.trans hge) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hr

private lemma discrete_sum_tendsto_of_measure_tendsto {T R C_m : ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {mSeq : ℕ → ℕ → ℤ → ℝ} {μ : Measure (ℝ × ℝ)} (hT : 0 < T) (hCm : 0 ≤ C_m)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0))
    (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hm_nn : ∀ n, ∀ k < N n, ∀ i : ℤ, 0 ≤ mSeq n k i)
    (hm_supp : ∀ n, ∀ k < N n, ∀ i : ℤ, R < |gridX (ρ n) i| → mSeq n k i = 0)
    (hm_mass : ∀ n, ∀ k < N n, (∑' i : ℤ, mSeq n k i * ρ n) ≤ C_m)
    (R_ρ : ℝ) (hRρ : ∀ n, ρ n ≤ R_ρ)
    (hmeas_lim : ∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
      (fun n ↦ ∫ z : ℝ × ℝ, g z ∂discreteSpacetimeMeasure (ρ n) (h n) T (N n) (mSeq n))
      Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ)))
    (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (N n), h n *
        (ρ n * ∑' i : ℤ, g (gridX (ρ n) i, gridT (h n) k) * mSeq n k i))
      Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ)) := by
  let R_all : ℝ := R + R_ρ + 1
  let K_all : Set (ℝ × ℝ) := Set.Icc (-R_all) R_all ×ˢ Set.Icc 0 T
  have hK_comp : IsCompact K_all := isCompact_Icc.prod isCompact_Icc
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / (2 * (T * C_m + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hg.continuousOn) η hη
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hmeas_lim g hg) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.mp hρ0).2 δ hδ).and ((tendsto_order.mp hh0).2 δ hδ))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rcases hN₂ n ((le_max_right _ _).trans hn) with ⟨hρδ, hhδ⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn)
  have hosc : ∀ x₁ x₂ t₁ t₂ : ℝ, x₁ ∈ Set.Icc (-R) (R + ρ n) → x₂ ∈ Set.Icc (-R) (R + ρ n) →
      t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → |x₁ - x₂| ≤ ρ n → |t₁ - t₂| ≤ h n →
      |g (x₁, t₁) - g (x₂, t₂)| ≤ η := fun x₁ x₂ t₁ t₂ hx₁ hx₂ ht₁ ht₂ hdx hdt ↦ by
    have hx₁' : x₁ ∈ Set.Icc (-R_all) R_all :=
      ⟨by dsimp [R_all]; linarith [hx₁.1, hRρ 0, hρ 0],
        by dsimp [R_all]; linarith [hx₁.2, hRρ n]⟩
    have hx₂' : x₂ ∈ Set.Icc (-R_all) R_all :=
      ⟨by dsimp [R_all]; linarith [hx₂.1, hRρ 0, hρ 0],
        by dsimp [R_all]; linarith [hx₂.2, hRρ n]⟩
    have hz₁ : (x₁, t₁) ∈ K_all := ⟨hx₁', ht₁⟩
    have hz₂ : (x₂, t₂) ∈ K_all := ⟨hx₂', ht₂⟩
    have hd : dist (x₁, t₁) (x₂, t₂) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hdx.trans_lt hρδ) (hdt.trans_lt hhδ)
    have hlt := hmod (x₁, t₁) hz₁ (x₂, t₂) hz₂ hd
    rw [Real.dist_eq] at hlt; exact hlt.le
  have hquad := abs_integral_discreteSpacetimeMeasure_sub_sum_le (hρ n) (hh n) hT (hNh n) hη.le
    (hm_nn n) (hm_supp n) (hm_mass n) hg hosc
  have hquad_lt : η * (T * C_m) < ε / 2 := by
    dsimp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  rw [Real.dist_eq] at h1 ⊢
  linarith [abs_sub_le (∑ k ∈ Finset.range (N n), h n *
      (ρ n * ∑' i : ℤ, g (gridX (ρ n) i, gridT (h n) k) * mSeq n k i))
    (∫ z : ℝ × ℝ, g z ∂discreteSpacetimeMeasure (ρ n) (h n) T (N n) (mSeq n))
    (∫ z : ℝ × ℝ, g z ∂μ),
    abs_sub_comm (∑ k ∈ Finset.range (N n), h n *
      (ρ n * ∑' i : ℤ, g (gridX (ρ n) i, gridT (h n) k) * mSeq n k i))
    (∫ z : ℝ × ℝ, g z ∂discreteSpacetimeMeasure (ρ n) (h n) T (N n) (mSeq n))]

/-- **Prokhorov compactness for discrete spacetime measures**: given vanishing grid parameters
`(ρ_n, h_n) → 0` with `N_n h_n = T` and nonnegative uniformly compactly supported densities of
uniformly bounded mass, there exist a strictly monotone subsequence `φ` and a finite Borel measure
`μ` supported on `[-R, R] × [0, T]` such that both `discreteSpacetimeMeasure` integrals and the
discrete grid pairings converge to `∫ g dμ` for every continuous `g : ℝ × ℝ → ℝ`. -/
theorem exists_subseq_tendsto_discreteSpacetimeMeasure {T R C_m : ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {mSeq : ℕ → ℕ → ℤ → ℝ} (hT : 0 < T) (hR : 0 < R) (hCm : 0 ≤ C_m)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0))
    (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hm_nn : ∀ n, ∀ k < N n, ∀ i : ℤ, 0 ≤ mSeq n k i)
    (hm_supp : ∀ n, ∀ k < N n, ∀ i : ℤ, R < |gridX (ρ n) i| → mSeq n k i = 0)
    (hm_mass : ∀ n, ∀ k < N n, (∑' i : ℤ, mSeq n k i * ρ n) ≤ C_m) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (ℝ × ℝ)), StrictMono φ ∧ IsFiniteMeasure μ ∧
      μ ((Set.Icc (-R) R ×ˢ Set.Icc 0 T)ᶜ) = 0 ∧
      (∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
        (fun n ↦ ∫ z : ℝ × ℝ, g z
          ∂discreteSpacetimeMeasure (ρ (φ n)) (h (φ n)) T (N (φ n)) (mSeq (φ n)))
        Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ))) ∧
      (∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
        (fun n ↦ ∑ k ∈ Finset.range (N (φ n)), h (φ n) *
          (ρ (φ n) * ∑' i : ℤ, g (gridX (ρ (φ n)) i, gridT (h (φ n)) k) * mSeq (φ n) k i))
        Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ))) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hρ0).2 1 zero_lt_one)
  let R_ρ : ℝ := 1 + ∑ k ∈ Finset.range N₀, ρ k
  have hRρ : ∀ n, ρ n ≤ R_ρ := fun n ↦ by
    by_cases hn : n < N₀
    · exact (Finset.single_le_sum (fun k _ ↦ (hρ k).le) (Finset.mem_range.mpr hn)).trans
        (by dsimp [R_ρ]; linarith)
    · exact ((hN₀ n (not_lt.mp hn)).le).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ (hρ k).le))
  let R_all : ℝ := R + R_ρ + 1
  let K_all : Set (ℝ × ℝ) := Set.Icc (-R_all) R_all ×ˢ Set.Icc 0 T
  let μSeq : ℕ → Measure (ℝ × ℝ) := fun n ↦ discreteSpacetimeMeasure (ρ n) (h n) T (N n) (mSeq n)
  have hcompl_all : ∀ n, μSeq n K_allᶜ = 0 := fun n ↦ by
    refine measure_mono_null (t := (Set.Icc (-R) (R + ρ n) ×ˢ Set.Icc 0 T)ᶜ) ?_
      (discreteSpacetimeMeasure_compl_eq_zero (hρ n) (hh n) (hNh n) (hm_supp n))
    intro z hz hmem
    exact hz ⟨⟨by dsimp [R_all]; linarith [hmem.1.1, hRρ 0, hρ 0],
      by dsimp [R_all]; linarith [hmem.1.2, hRρ n]⟩, hmem.2⟩
  let C_nn : ℝ≥0 := (T * C_m).toNNReal
  have hmass : ∀ n, μSeq n Set.univ ≤ (C_nn : ENNReal) := fun n ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (mul_nonneg hT.le hCm)]
    exact discreteSpacetimeMeasure_univ_le (hρ n) (hh n) hT (hNh n)
      (hm_nn n) (hm_supp n) (hm_mass n)
  have hTight : IsTightMeasureSet (Set.range μSeq) :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε _ ↦
      ⟨K_all, isCompact_Icc.prod isCompact_Icc, by
        rintro _ ⟨n, rfl⟩; rw [hcompl_all n]; exact bot_le⟩
  obtain ⟨μ, φ, hμ_fin, hφ_mono, _, hμ_tendsto⟩ :=
    TauCeti.finite_measure_subseq_limit μSeq C_nn hmass hTight
  have : IsFiniteMeasure μ := hμ_fin
  have hae_box : ∀ n, ∀ᵐ z ∂μSeq n, z ∈ Set.Icc (-R) (R + ρ n) ×ˢ Set.Icc 0 T := fun n ↦ by
    simpa [Set.compl_def] using
      ae_iff.mpr (discreteSpacetimeMeasure_compl_eq_zero (hρ n) (hh n) (hNh n) (hm_supp n))
  have hμ_left : μ {z : ℝ × ℝ | R < -z.1} = 0 :=
    measure_gt_null_of_cutoff hμ_tendsto continuous_fst.neg fun δ hδ ↦
      Filter.Eventually.of_forall fun n ↦ (hae_box (φ n)).mono fun z hz ↦ by
        change (-z.1 : ℝ) ≤ R + δ / 2; linarith [hz.1.1, hδ]
  have hμ_right : μ {z : ℝ × ℝ | R < z.1} = 0 :=
    measure_gt_null_of_cutoff hμ_tendsto continuous_fst fun δ hδ ↦ by
      filter_upwards [(tendsto_order.mp (hρ0.comp hφ_mono.tendsto_atTop)).2 (δ / 2)
        (half_pos hδ)] with n hρ_lt
      dsimp only [Function.comp_apply] at hρ_lt
      exact (hae_box (φ n)).mono fun z hz ↦ by linarith [hz.1.2, hρ_lt]
  have hμ_bot : μ {z : ℝ × ℝ | 0 < -z.2} = 0 :=
    measure_gt_null_of_cutoff hμ_tendsto continuous_snd.neg fun δ hδ ↦
      Filter.Eventually.of_forall fun n ↦ (hae_box (φ n)).mono fun z hz ↦ by
        change (-z.2 : ℝ) ≤ 0 + δ / 2; linarith [hz.2.1, hδ]
  have hμ_top : μ {z : ℝ × ℝ | T < z.2} = 0 :=
    measure_gt_null_of_cutoff hμ_tendsto continuous_snd fun δ hδ ↦
      Filter.Eventually.of_forall fun n ↦ (hae_box (φ n)).mono fun z hz ↦ by
        linarith [hz.2.2, hδ]
  have hμ_compl : μ ((Set.Icc (-R) R ×ˢ Set.Icc 0 T)ᶜ) = 0 := by
    have hsub : (Set.Icc (-R) R ×ˢ Set.Icc 0 T)ᶜ ⊆
        ({z : ℝ × ℝ | R < -z.1} ∪ {z : ℝ × ℝ | R < z.1}) ∪
        ({z : ℝ × ℝ | 0 < -z.2} ∪ {z : ℝ × ℝ | T < z.2}) := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hz
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rcases hz with (h1 | h2) | (h3 | h4)
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr h4)
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    exact ⟨measure_union_null_iff.mpr ⟨hμ_left, hμ_right⟩,
      measure_union_null_iff.mpr ⟨hμ_bot, hμ_top⟩⟩
  have hmeas_lim : ∀ g : ℝ × ℝ → ℝ, Continuous g → Filter.Tendsto
      (fun n ↦ ∫ z : ℝ × ℝ, g z ∂μSeq (φ n)) Filter.atTop (nhds (∫ z : ℝ × ℝ, g z ∂μ)) := by
    intro g hg
    let clampBox : ℝ × ℝ → ℝ × ℝ := fun z ↦
      (max (-R_all) (min R_all z.1), max 0 (min T z.2))
    have hclamp_mem : ∀ z, clampBox z ∈ K_all := fun z ↦
      ⟨⟨le_max_left _ _, max_le (by dsimp [R_all]; linarith [hRρ 0, hρ 0]) (min_le_left _ _)⟩,
        ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩⟩
    have hclamp_eq : ∀ z ∈ K_all, clampBox z = z := fun z hz ↦ Prod.ext
      (by dsimp [clampBox]; rw [min_eq_right hz.1.2, max_eq_right hz.1.1])
      (by dsimp [clampBox]; rw [min_eq_right hz.2.2, max_eq_right hz.2.1])
    have hclamp_cont : Continuous clampBox :=
      (continuous_const.max (continuous_const.min continuous_fst)).prodMk
        (continuous_const.max (continuous_const.min continuous_snd))
    obtain ⟨M_g, hMg⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := K_all) hg.continuousOn
    let g_b : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun z ↦ g (clampBox z), hg.comp hclamp_cont⟩ (2 * max M_g 0) fun x y ↦ by
      have hx : |g (clampBox x)| ≤ max M_g 0 :=
        (by simpa [Real.norm_eq_abs] using hMg _ (hclamp_mem x) : |g _| ≤ M_g).trans
          (le_max_left _ _)
      have hy : |g (clampBox y)| ≤ max M_g 0 :=
        (by simpa [Real.norm_eq_abs] using hMg _ (hclamp_mem y) : |g _| ≤ M_g).trans
          (le_max_left _ _)
      rw [Real.dist_eq]; simp only [ContinuousMap.coe_mk]
      linarith [abs_sub (g (clampBox x)) (g (clampBox y))]
    have heq_n : ∀ n, (∫ z : ℝ × ℝ, g z ∂μSeq (φ n)) = ∫ z : ℝ × ℝ, g_b z ∂μSeq (φ n) := fun n ↦
      integral_congr_ae <| by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (t := K_allᶜ) ?_ (hcompl_all (φ n))
        intro z hz hmem
        exact hz (congrArg g (hclamp_eq z hmem)).symm
    have heq_μ : (∫ z : ℝ × ℝ, g z ∂μ) = ∫ z : ℝ × ℝ, g_b z ∂μ := integral_congr_ae <| by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (t := (Set.Icc (-R) R ×ˢ Set.Icc 0 T)ᶜ) ?_ hμ_compl
      intro z hz hmem
      have hzK : z ∈ K_all :=
        ⟨⟨by dsimp [R_all]; linarith [hmem.1.1, hRρ 0, hρ 0],
          by dsimp [R_all]; linarith [hmem.1.2, hRρ 0, hρ 0]⟩, hmem.2⟩
      exact hz (congrArg g (hclamp_eq z hzK)).symm
    simp_rw [heq_n, heq_μ]
    exact hμ_tendsto g_b
  refine ⟨φ, μ, hφ_mono, hμ_fin, hμ_compl, hmeas_lim, ?_⟩
  exact discrete_sum_tendsto_of_measure_tendsto hT hCm
    (fun n ↦ hρ (φ n)) (fun n ↦ hh (φ n)) (fun n ↦ hNh (φ n))
    (hρ0.comp hφ_mono.tendsto_atTop) (hh0.comp hφ_mono.tendsto_atTop)
    (fun n ↦ hm_nn (φ n)) (fun n ↦ hm_supp (φ n)) (fun n ↦ hm_mass (φ n))
    R_ρ (fun n ↦ hRρ (φ n)) hmeas_lim

end Papers.arxiv_2403_02785

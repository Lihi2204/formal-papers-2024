module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Cruz-Zamorano,
   "Characterization of finite shift via Herglotz's representation", arXiv:2407.10664 (v1),
   https://arxiv.org/abs/2407.10664, DOI: https://doi.org/10.1016/j.jmaa.2024.128883. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10664.ParabolicDynamics

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Necessity of Finite First Herglotz Moment for Finite Shift

Formalizes the proof of necessity of the Herglotz moment conditions for parabolic half-plane
self-maps of finite shift in Francisco J. Cruz-Zamorano, *Characterization of finite shift via
Herglotz's representation* (`arXiv:2407.10664v1`, `main.tex`),
all proved under standard Lean axioms.

## Main declarations

- Orbit step and Stolz–Cesàro asymptotics: `uhpPommerenkeStep_ne_zero_of_isFiniteShiftUHP`,
  `exists_im_iterate_limit_of_isFiniteShiftUHP`, `exists_orbit_step_and_cesaro_of_isFiniteShiftUHP`.
- Telescoping product, series equivalence, Tonelli identity, and positive-axis second moment:
  `im_iterate_succ_eq_mul_prod`, `bddAbove_im_iterate_iff_prod_and_summable`,
  `tsum_ennreal_im_step_eq_lintegral`, `integrable_tsum_herglotz_and_eq_tsum_im_step`,
  `integrableOn_sq_Ioi_of_isFiniteShiftUHP_of_pos_step`.
- Half-line Herglotz decomposition, vertical monotonicity, and Fatou blowup:
  `isFiniteMeasure_herglotzPosWeightedMeasure`, `eq_add_herglotzTildeShift_add_parts`,
  `norm_herglotzPosPart_le`, `integrable_nevanlinnaKernel_herglotzNegMeasure`,
  `re_herglotzNegPart_ofReal`, `re_herglotzNegPart_eq_integral`,
  `hasDerivAt_re_nevanlinnaKernel_im`, `re_herglotzNegPart_ofReal_le`,
  `tendsto_integral_herglotzNegMeasure_atTop`.
- First Herglotz moment necessity and forward Herglotz regime dichotomy:
  `uhpPommerenkeStep_uhpReflect`, `integrable_abs_of_isFiniteShiftUHP`,
  `herglotz_cases_of_isFiniteShiftUHP`.

## Source correspondence

In `main.tex` (`arXiv:2407.10664v1`):

- `\label{subsec:proof1}`, `\label{eq:Delta}` (lines
  161–177): `uhpPommerenkeStep_ne_zero_of_isFiniteShiftUHP`,
  `exists_im_iterate_limit_of_isFiniteShiftUHP`, `exists_orbit_step_and_cesaro_of_isFiniteShiftUHP`.
- `\label{lemma:t2}` (lines 180–203): `im_iterate_succ_eq_mul_prod`,
  `bddAbove_im_iterate_iff_prod_and_summable`, `tsum_ennreal_im_step_eq_lintegral`,
  `integrable_tsum_herglotz_and_eq_tsum_im_step`,
  `integrableOn_sq_Ioi_of_isFiniteShiftUHP_of_pos_step`.
- `\label{eq:l1}`, `\label{eq:infty}` (lines 205–237):
  `isFiniteMeasure_herglotzPosWeightedMeasure`, `eq_add_herglotzTildeShift_add_parts`,
  `norm_herglotzPosPart_le`, `integrable_nevanlinnaKernel_herglotzNegMeasure`,
  `re_herglotzNegPart_ofReal`, `re_herglotzNegPart_eq_integral`,
  `hasDerivAt_re_nevanlinnaKernel_im`, `re_herglotzNegPart_ofReal_le`,
  `tendsto_integral_herglotzNegMeasure_atTop`.
- `\label{thm:shift}` forward direction (lines 96–104, 161–238):
  `integrable_abs_of_isFiniteShiftUHP`, `herglotz_cases_of_isFiniteShiftUHP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10664

open Complex Filter MeasureTheory Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate ENNReal NNReal

/-! ### Orbit Step and Stolz–Cesàro Horizontal Asymptotics -/

private lemma iterate_mem_uhp {f : ℂ → ℂ} (hf : IsParabolicAtInf f) {z₀ : ℂ}
    (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) : f^[n] z₀ ∈ upperHalfPlaneSet :=
  ((isNonEllipticUHP_iff.mp (isParabolicAtInf_iff.mp hf).1).2.1).iterate n hz₀

private lemma tendsto_div_mul_of_tendsto_sub {x : ℕ → ℝ} {Δ : ℝ} (hΔ : Δ ≠ 0)
    (hsub : Tendsto (fun n : ℕ ↦ x (n + 1) - x n) atTop (𝓝 Δ)) :
    Tendsto (fun n : ℕ ↦ x n / ((n : ℝ) * Δ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hΔ_abs : 0 < |Δ| := abs_pos.mpr hΔ
  let δ : ℝ := ε * |Δ| / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hsub) δ hδ
  let a : ℕ → ℝ := fun k ↦ x (k + 1) - x k - Δ
  let M : ℝ := ∑ j ∈ Finset.range N₁, |a j|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_bd : ∀ n : ℕ, ∑ k ∈ Finset.range n, |a k| ≤ M + (n : ℝ) * δ := fun n ↦ by
    induction n with
    | zero => simp [hM_nonneg]
    | succ n ih =>
        by_cases hn : n < N₁
        · have hle : ∑ k ∈ Finset.range (n + 1), |a k| ≤ M := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_of_lt hn)) fun _ _ _ ↦ abs_nonneg _
          linarith [show 0 ≤ ((n + 1 : ℕ) : ℝ) * δ by positivity]
        · rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
          have ha_lt := hN₁ n (le_of_not_gt hn)
          rw [Real.dist_eq] at ha_lt; dsimp only [a]; linarith
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((|x 0| + M) / δ)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ 1).trans hn)
  have hn_N₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have htel : x n - (n : ℝ) * Δ = x 0 + ∑ k ∈ Finset.range n, a k := by
    have h2 : ∑ k ∈ Finset.range n, a k =
        (∑ k ∈ Finset.range n, (x (k + 1) - x k)) - (n : ℝ) * Δ := by
      simp [a, Finset.sum_sub_distrib]
    linarith [Finset.sum_range_sub x n]
  rw [Real.dist_eq, div_sub_one (mul_ne_zero hn_pos.ne' hΔ), htel, abs_div, abs_mul,
    abs_of_pos hn_pos, div_lt_iff₀ (mul_pos hn_pos hΔ_abs)]
  have hnum_le : |x 0 + ∑ k ∈ Finset.range n, a k| ≤ |x 0| + M + (n : ℝ) * δ :=
    (abs_add_le _ _).trans <| (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _).trans <|
      by linarith [hsum_bd n]
  have hlt_nδ : |x 0| + M < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (hN₂.trans_le (Nat.cast_le.mpr hn_N₂))
  linarith [show 2 * ((n : ℝ) * δ) = ε * ((n : ℝ) * |Δ|) by dsimp [δ]; ring]

/-- For a parabolic self-map `f` of `ℍ` at `∞` of finite shift and any `z₀ ∈ ℍ`, the Pommerenke
step limit `uhpPommerenkeStep f z₀` is nonzero. -/
theorem uhpPommerenkeStep_ne_zero_of_isFiniteShiftUHP {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) : uhpPommerenkeStep f z₀ ≠ 0 :=
  hf.isPositiveHyperbolicStepUHP.forall_uhpPommerenkeStep_ne_zero z₀ hz₀

/-- For a parabolic self-map `f` of `ℍ` at `∞` of finite shift and any `z₀ ∈ ℍ`, the vertical
coordinates `(f^[n] z₀).im` converge monotonically up to a finite limit `Y > 0`. -/
theorem exists_im_iterate_limit_of_isFiniteShiftUHP {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    ∃ Y : ℝ, 0 < Y ∧ Tendsto (fun n : ℕ ↦ (f^[n] z₀).im) atTop (𝓝 Y) ∧
      (∀ n : ℕ, (f^[n] z₀).im ≤ Y) ∧ (∀ n : ℕ, z₀.im ≤ (f^[n] z₀).im) := by
  obtain ⟨Y, hY_pos, hY_tend, hY_le⟩ := hf.tendsto_im_iterate hz₀
  exact ⟨Y, hY_pos, hY_tend, hY_le, (isFiniteShiftUHP_iff.mp hf).1.im_le_im_iterate hz₀⟩

/-- Horizontal step convergence and Stolz–Cesàro asymptotics for finite-shift orbits in `ℍ`:
there exists `Y > 0` such that `(f^[n] z₀).im → Y`, `(f^[n+1] z₀).re - (f^[n] z₀).re → Δ` with
`Δ = uhpPommerenkeStep f z₀ * Y ≠ 0`, and `(f^[n] z₀).re / (n * Δ) → 1`. -/
theorem exists_orbit_step_and_cesaro_of_isFiniteShiftUHP {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    ∃ Y : ℝ, 0 < Y ∧ uhpPommerenkeStep f z₀ ≠ 0 ∧ uhpPommerenkeStep f z₀ * Y ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (f^[n] z₀).im) atTop (𝓝 Y) ∧ (∀ n : ℕ, (f^[n] z₀).im ≤ Y) ∧
      Tendsto (fun n : ℕ ↦ (f^[n + 1] z₀).re - (f^[n] z₀).re) atTop
        (𝓝 (uhpPommerenkeStep f z₀ * Y)) ∧
      Tendsto (fun n : ℕ ↦ (f^[n] z₀).re / ((n : ℝ) * (uhpPommerenkeStep f z₀ * Y)))
        atTop (𝓝 1) := by
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  have hL_ne := uhpPommerenkeStep_ne_zero_of_isFiniteShiftUHP hf hz₀
  obtain ⟨Y, hY_pos, hY_tend, hY_le, hy0_le⟩ := exists_im_iterate_limit_of_isFiniteShiftUHP hf hz₀
  have hΔ_ne : uhpPommerenkeStep f z₀ * Y ≠ 0 := mul_ne_zero hL_ne hY_pos.ne'
  have hstep : Tendsto (fun n : ℕ ↦ (f^[n + 1] z₀).re - (f^[n] z₀).re) atTop
      (𝓝 (uhpPommerenkeStep f z₀ * Y)) :=
    ((hf_par.tendsto_step_quot_uhpPommerenkeStep hz₀).mul hY_tend).congr fun n ↦
      div_mul_cancel₀ _ (lt_of_lt_of_le hz₀ (hy0_le n)).ne'
  exact ⟨Y, hY_pos, hL_ne, hΔ_ne, hY_tend, hY_le, hstep,
    tendsto_div_mul_of_tendsto_sub hΔ_ne hstep⟩

private lemma tendsto_re_iterate_atTop_of_pos_step {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (hpos : 0 < uhpPommerenkeStep f z₀) :
    Tendsto (fun n : ℕ ↦ (f^[n] z₀).re) atTop atTop := by
  obtain ⟨Y, hY_pos, _, _, _, _, _, hcesaro⟩ :=
    exists_orbit_step_and_cesaro_of_isFiniteShiftUHP hf hz₀
  have hΔ : 0 < uhpPommerenkeStep f z₀ * Y := mul_pos hpos hY_pos
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hΔ))
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hcesaro.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hgt
  linarith [(lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hΔ)).mp hgt]

/-! ### Telescoping Product, Series Equivalence, Tonelli Identity, and Second Moment -/

private lemma im_iterate_eq_mul_prod {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    ∀ N : ℕ, (f^[N] z₀).im = z₀.im *
      ∏ k ∈ Finset.range N, (1 + ((f^[k + 1] z₀).im - (f^[k] z₀).im) / (f^[k] z₀).im)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.prod_range_succ, ← mul_assoc, ← im_iterate_eq_mul_prod hf hz₀ N]
      have hy_pos : 0 < (f^[N] z₀).im := iterate_mem_uhp hf hz₀ N
      field_simp [hy_pos.ne']; ring

/-- Telescoping finite-product formula for `(f^[n+1] z₀).im` along a parabolic orbit in `ℍ`. -/
theorem im_iterate_succ_eq_mul_prod {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) :
    (f^[n + 1] z₀).im = z₀.im *
      ∏ k ∈ Finset.range (n + 1), (1 + ((f^[k + 1] z₀).im - (f^[k] z₀).im) / (f^[k] z₀).im) :=
  im_iterate_eq_mul_prod hf hz₀ (n + 1)

private lemma im_step_quot_nonneg {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) :
    0 ≤ ((f^[n + 1] z₀).im - (f^[n] z₀).im) / (f^[n] z₀).im := by
  have hzn : f^[n] z₀ ∈ upperHalfPlaneSet := iterate_mem_uhp hf hz₀ n
  have hle : (f^[n] z₀).im ≤ (f^[n + 1] z₀).im := by
    rw [Function.iterate_succ_apply']; exact hf.im_le_im hzn
  exact div_nonneg (sub_nonneg.mpr hle) (show 0 < (f^[n] z₀).im from hzn).le

private lemma one_add_sum_le_prod_one_add {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    ∀ N : ℕ, 1 + ∑ k ∈ Finset.range N, u k ≤ ∏ k ∈ Finset.range N, (1 + u k)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have ih := one_add_sum_le_prod_one_add hu N
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, u k := Finset.sum_nonneg fun k _ ↦ hu k
      calc 1 + (∑ k ∈ Finset.range N, u k + u N)
          ≤ (1 + ∑ k ∈ Finset.range N, u k) * (1 + u N) := by nlinarith [mul_nonneg hsum_nn (hu N)]
        _ ≤ (∏ k ∈ Finset.range N, (1 + u k)) * (1 + u N) :=
            mul_le_mul_of_nonneg_right ih (by linarith [hu N])

private lemma prod_one_add_le_exp_sum {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    ∀ N : ℕ, ∏ k ∈ Finset.range N, (1 + u k) ≤ Real.exp (∑ k ∈ Finset.range N, u k)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
      exact mul_le_mul (prod_one_add_le_exp_sum hu N)
        (by linarith [Real.add_one_le_exp (u N)]) (by linarith [hu N]) (Real.exp_nonneg _)

/-- Three-way equivalence for a parabolic orbit in `ℍ`: boundedness of `y_n = (f^[n] z₀).im`,
boundedness (and convergence to a positive finite limit) of the partial products
`∏_{k < N} (1 + (y_{k+1} - y_k) / y_k)`, and summability of `(y_{n+1} - y_n) / y_n`. -/
theorem bddAbove_im_iterate_iff_prod_and_summable {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    let u : ℕ → ℝ := fun n ↦ ((f^[n + 1] z₀).im - (f^[n] z₀).im) / (f^[n] z₀).im
    (BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im) ↔
      BddAbove (Set.range fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + u k))) ∧
    (BddAbove (Set.range fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + u k)) ↔
      ∃ P : ℝ, 0 < P ∧ Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + u k)) atTop (𝓝 P)) ∧
    (BddAbove (Set.range fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + u k)) ↔ Summable u) ∧
    (BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im) ↔ Summable u) := by
  intro u
  have hu : ∀ k, 0 ≤ u k := im_step_quot_nonneg hf hz₀
  have hy0 : 0 < z₀.im := hz₀
  have h1 : BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im) ↔
      BddAbove (Set.range fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + u k)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨M, hM⟩; refine ⟨M / z₀.im, ?_⟩; rintro _ ⟨N, rfl⟩; dsimp only
      rw [le_div_iff₀ hy0, mul_comm, ← im_iterate_eq_mul_prod hf hz₀ N]; exact hM ⟨N, rfl⟩
    · rintro ⟨B, hB⟩; refine ⟨z₀.im * B, ?_⟩; rintro _ ⟨N, rfl⟩; dsimp only
      rw [im_iterate_eq_mul_prod hf hz₀ N]; exact mul_le_mul_of_nonneg_left (hB ⟨N, rfl⟩) hy0.le
  have h2 : BddAbove (Set.range fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + u k)) ↔
      ∃ P : ℝ, 0 < P ∧ Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + u k)) atTop (𝓝 P) := by
    have hmono : Monotone (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + u k)) :=
      monotone_nat_of_le_succ fun N ↦ by
        rw [Finset.prod_range_succ]
        exact le_mul_of_one_le_right
          (Finset.prod_nonneg fun k _ ↦ by linarith [hu k]) (by linarith [hu N])
    refine ⟨fun hbd ↦ ⟨_, ?_, tendsto_atTop_ciSup hmono hbd⟩, fun ⟨_, _, ht⟩ ↦ ht.bddAbove_range⟩
    linarith [show (1 : ℝ) ≤ ⨆ N : ℕ, ∏ k ∈ Finset.range N, (1 + u k) by simpa using le_ciSup hbd 0]
  have h3 : BddAbove (Set.range fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + u k)) ↔ Summable u := by
    refine ⟨?_, fun hsum ↦ ⟨Real.exp (∑' k : ℕ, u k), ?_⟩⟩
    · rintro ⟨B, hB⟩; exact summable_of_sum_range_le hu (c := B - 1) fun N ↦ by
        linarith [(one_add_sum_le_prod_one_add hu N).trans (hB ⟨N, rfl⟩)]
    · rintro _ ⟨N, rfl⟩; exact (prod_one_add_le_exp_sum hu N).trans
        (Real.exp_le_exp.mpr (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ hu k))
  exact ⟨h1, h2, h3, h1.trans h3⟩

private lemma im_step_quot_eq_integral_herglotz {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2) / ((t - z.re) ^ 2 + z.im ^ 2)) (uhpHerglotzMeasure f) ∧
      ((f z).im - z.im) / z.im =
        ∫ t : ℝ, (1 + t ^ 2) / ((t - z.re) ^ 2 + z.im ^ 2) ∂(uhpHerglotzMeasure f) := by
  let μ : Measure ℝ := uhpHerglotzMeasure f
  have hy_pos : 0 < z.im := hz
  have hnormSq : ∀ t : ℝ, Complex.normSq ((t : ℂ) - z) = (t - z.re) ^ 2 + z.im ^ 2 := fun t ↦ by
    rw [Complex.normSq_apply]; simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]; ring
  have hker_int : Integrable (fun t : ℝ ↦ (TauCeti.nevanlinnaKernel z t).im) μ :=
    Complex.imCLM.integrable_comp (TauCeti.integrable_nevanlinnaKernel hz μ)
  have hfun_eq : (fun t : ℝ ↦ (1 + t ^ 2) / ((t - z.re) ^ 2 + z.im ^ 2)) =
      fun t : ℝ ↦ (TauCeti.nevanlinnaKernel z t).im / z.im := by
    ext t; rw [TauCeti.nevanlinnaKernel_im, hnormSq t]; field_simp [hy_pos.ne']
  refine ⟨hfun_eq ▸ hker_int.div_const z.im, ?_⟩
  have hrep := congrArg Complex.im (hf.eq_add_uhpHerglotz hz)
  simp only [add_im, ofReal_im, add_zero] at hrep
  rw [show (f z).im - z.im = (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ).im by linarith,
    Complex.im_integral_nevanlinnaKernel μ hz, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [hnormSq t]; field_simp [hy_pos.ne']

/-- Tonelli series-integral identity in `ℝ≥0∞` relating the telescoping vertical steps of a
parabolic orbit in `ℍ` to the Herglotz measure `uhpHerglotzMeasure f`. -/
theorem tsum_ennreal_im_step_eq_lintegral {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    ∑' n : ℕ, ENNReal.ofReal (((f^[n + 1] z₀).im - (f^[n] z₀).im) / (f^[n] z₀).im) =
      ∫⁻ t : ℝ, (∑' n : ℕ, ENNReal.ofReal
        ((1 + t ^ 2) / ((t - (f^[n] z₀).re) ^ 2 + (f^[n] z₀).im ^ 2)))
        ∂(uhpHerglotzMeasure f) := by
  let g : ℕ → ℝ → ℝ := fun n t ↦ (1 + t ^ 2) / ((t - (f^[n] z₀).re) ^ 2 + (f^[n] z₀).im ^ 2)
  have hg_meas : ∀ n : ℕ, Measurable (fun t : ℝ ↦ ENNReal.ofReal (g n t)) := fun _ ↦ by fun_prop
  have hterm : ∀ n : ℕ, ENNReal.ofReal (((f^[n + 1] z₀).im - (f^[n] z₀).im) / (f^[n] z₀).im) =
      ∫⁻ t : ℝ, ENNReal.ofReal (g n t) ∂(uhpHerglotzMeasure f) := fun n ↦ by
    obtain ⟨hint, heq⟩ := im_step_quot_eq_integral_herglotz hf (iterate_mem_uhp hf hz₀ n)
    rw [Function.iterate_succ_apply', heq]
    exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t ↦ by dsimp [g]; positivity)
  simp_rw [hterm]
  exact (lintegral_tsum fun n ↦ (hg_meas n).aemeasurable).symm

/-- Real-valued Tonelli identity for finite-shift orbits: the series
`∑' n, (1 + t^2) / ((t - x_n)^2 + y_n^2)` is integrable with respect to `uhpHerglotzMeasure f`
and its integral equals `∑' n, (y_{n+1} - y_n) / y_n`. -/
theorem integrable_tsum_herglotz_and_eq_tsum_im_step {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    Integrable (fun t : ℝ ↦ ∑' n : ℕ,
        (1 + t ^ 2) / ((t - (f^[n] z₀).re) ^ 2 + (f^[n] z₀).im ^ 2)) (uhpHerglotzMeasure f) ∧
    (∫ t : ℝ, (∑' n : ℕ, (1 + t ^ 2) / ((t - (f^[n] z₀).re) ^ 2 + (f^[n] z₀).im ^ 2))
      ∂(uhpHerglotzMeasure f)) =
      ∑' n : ℕ, ((f^[n + 1] z₀).im - (f^[n] z₀).im) / (f^[n] z₀).im := by
  let μ : Measure ℝ := uhpHerglotzMeasure f
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  let u : ℕ → ℝ := fun n ↦ ((f^[n + 1] z₀).im - (f^[n] z₀).im) / (f^[n] z₀).im
  let g : ℕ → ℝ → ℝ := fun n t ↦ (1 + t ^ 2) / ((t - (f^[n] z₀).re) ^ 2 + (f^[n] z₀).im ^ 2)
  have hu_nonneg : ∀ n, 0 ≤ u n := im_step_quot_nonneg hf_par hz₀
  have hg_nonneg : ∀ n t, 0 ≤ g n t := fun n t ↦ by dsimp [g]; positivity
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ by dsimp [g]; fun_prop
  have hu_sum : Summable u :=
    (bddAbove_im_iterate_iff_prod_and_summable hf_par hz₀).2.2.2.mp (hf.bddAbove_im_iterate hz₀)
  have htonelli := tsum_ennreal_im_step_eq_lintegral hf_par hz₀
  have htsum_u : ∑' n : ℕ, ENNReal.ofReal (u n) = ENNReal.ofReal (∑' n : ℕ, u n) :=
    (ENNReal.ofReal_tsum_of_nonneg hu_nonneg hu_sum).symm
  have hlint_lt : ∫⁻ t : ℝ, (∑' n : ℕ, ENNReal.ofReal (g n t)) ∂μ < ⊤ := by
    rw [← htonelli]; change ∑' n : ℕ, ENNReal.ofReal (u n) < ⊤
    rw [htsum_u]; exact ENNReal.ofReal_lt_top
  have hmeas_enn : Measurable (fun t : ℝ ↦ ∑' n : ℕ, ENNReal.ofReal (g n t)) :=
    Measurable.tsum fun n ↦ (hg_meas n).ennreal_ofReal
  have hsum_of_ne_top : ∀ {t : ℝ}, (∑' n : ℕ, ENNReal.ofReal (g n t)) ≠ ⊤ →
      Summable (fun n : ℕ ↦ g n t) := fun {t} hne ↦
    summable_of_sum_range_le (fun n ↦ hg_nonneg n t)
      (c := (∑' n : ℕ, ENNReal.ofReal (g n t)).toReal) fun N ↦
        (ENNReal.ofReal_le_iff_le_toReal hne).mp <| by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hg_nonneg k t]
          exact sum_le_tsum (Finset.range N)
  have hae_sum : ∀ᵐ t ∂μ, ENNReal.ofReal (∑' n : ℕ, g n t) = ∑' n : ℕ, ENNReal.ofReal (g n t) := by
    filter_upwards [ae_lt_top hmeas_enn hlint_lt.ne] with t ht
    exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hg_nonneg n t) (hsum_of_ne_top ht.ne)
  have hS_meas : Measurable (fun t : ℝ ↦ ∑' n : ℕ, g n t) := by
    have heq : (fun t : ℝ ↦ ∑' n : ℕ, g n t) =
        fun t : ℝ ↦ (∑' n : ℕ, ENNReal.ofReal (g n t)).toReal := funext fun t ↦ by
      by_cases hs : Summable (fun n : ℕ ↦ g n t)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hg_nonneg n t) hs,
          ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ hg_nonneg n t)]
      · have htop : (∑' n : ℕ, ENNReal.ofReal (g n t)) = ⊤ :=
          Classical.not_not.mp fun hne ↦ hs (hsum_of_ne_top hne)
        simp [tsum_eq_zero_of_not_summable hs, htop]
    exact heq ▸ hmeas_enn.ennreal_toReal
  have hS_nonneg : ∀ t : ℝ, 0 ≤ ∑' n : ℕ, g n t := fun t ↦ tsum_nonneg fun n ↦ hg_nonneg n t
  have hlint_eq := lintegral_congr_ae hae_sum
  refine ⟨⟨hS_meas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral]
    exact (lintegral_congr_ae (ae_of_all _ fun t ↦ Real.eNorm_eq_ofReal (hS_nonneg t))).trans_lt
      (hlint_eq.trans_lt hlint_lt)
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hS_nonneg) hS_meas.aestronglyMeasurable,
      hlint_eq, ← htonelli]
    change (∑' n : ℕ, ENNReal.ofReal (u n)).toReal = ∑' n : ℕ, u n
    rw [htsum_u, ENNReal.toReal_ofReal (tsum_nonneg hu_nonneg)]

/-- If `f` has finite shift on `ℍ` at `∞` with positive Pommerenke step at `z₀ ∈ ℍ`, then the
Herglotz measure `uhpHerglotzMeasure f` has finite second moment on `(0, +∞)`. -/
theorem integrableOn_sq_Ioi_of_isFiniteShiftUHP_of_pos_step {f : ℂ → ℂ}
    (hf : IsFiniteShiftUHP f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (hpos : 0 < uhpPommerenkeStep f z₀) :
    IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f) := by
  classical
  let μ : Measure ℝ := uhpHerglotzMeasure f
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  obtain ⟨Y, hY_pos, _, _, _, hY_le, hstep, _⟩ :=
    exists_orbit_step_and_cesaro_of_isFiniteShiftUHP hf hz₀
  let x : ℕ → ℝ := fun n ↦ (f^[n] z₀).re
  let y : ℕ → ℝ := fun n ↦ (f^[n] z₀).im
  let Δ : ℝ := uhpPommerenkeStep f z₀ * Y
  have hΔ_pos : 0 < Δ := mul_pos hpos hY_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hstep) (Δ / 2) (half_pos hΔ_pos)
  have hstep_bounds : ∀ n ≥ N, Δ / 2 ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ 3 * Δ / 2 :=
    fun n hn ↦ by
      obtain ⟨h1, h2⟩ := abs_lt.mp (by simpa only [Real.dist_eq] using hN n hn)
      exact ⟨by linarith, by linarith⟩
  have hx_growth : ∀ m : ℕ, x N + (m : ℝ) * (Δ / 2) ≤ x (N + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        have hb := (hstep_bounds (N + m) (Nat.le_add_right N m)).1
        rw [show N + (m + 1) = N + m + 1 by omega, Nat.cast_add, Nat.cast_one]; linarith
  have hex_close : ∀ t : ℝ, x N < t → ∃ k ≥ N, |t - x k| ≤ Δ := fun t ht ↦ by
    have hex_cross : ∃ j : ℕ, t ≤ x (N + (j + 1)) := by
      obtain ⟨K, hK⟩ := exists_nat_gt ((t - x N) / (Δ / 2))
      have hlt : (t - x N) / (Δ / 2) < ((K + 1 : ℕ) : ℝ) :=
        hK.trans_le (by exact_mod_cast Nat.le_succ K)
      exact ⟨K, by linarith [(div_lt_iff₀ (half_pos hΔ_pos)).mp hlt, hx_growth (K + 1)]⟩
    let j : ℕ := Nat.find hex_cross
    have hj_prev : x (N + j) < t := by
      rcases hfind : Nat.find hex_cross with _ | j'
      · simpa [j, hfind] using ht
      · simpa [j, hfind] using lt_of_not_ge (Nat.find_min hex_cross (by omega : j' < _))
    have hm_step : x (N + j + 1) - x (N + j) ≤ 3 * Δ / 2 :=
      (hstep_bounds (N + j) (Nat.le_add_right N j)).2
    have hm_le : t ≤ x (N + j + 1) := by simpa [Nat.add_assoc] using Nat.find_spec hex_cross
    by_cases hclose : t - x (N + j) ≤ Δ
    · exact ⟨N + j, Nat.le_add_right N j, (abs_of_pos (sub_pos.mpr hj_prev)).trans_le hclose⟩
    · exact ⟨N + j + 1, by omega, by rw [abs_of_nonpos (sub_nonpos.mpr hm_le)]; linarith⟩
  let g : ℕ → ℝ → ℝ := fun n t ↦ (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)
  have hden_pos : 0 < Δ ^ 2 + Y ^ 2 := by positivity
  have hlint_le : ∫⁻ t in Ioi (x N), ENNReal.ofReal ((1 + t ^ 2) / (Δ ^ 2 + Y ^ 2)) ∂μ < ⊤ := by
    have h1 := tsum_ennreal_im_step_eq_lintegral hf_par hz₀
    have hu_sum := (bddAbove_im_iterate_iff_prod_and_summable hf_par hz₀).2.2.2.mp
      (hf.bddAbove_im_iterate hz₀)
    have htotal : ∫⁻ t : ℝ, (∑' n : ℕ, ENNReal.ofReal (g n t)) ∂μ < ⊤ := by
      rw [← h1, ← ENNReal.ofReal_tsum_of_nonneg (im_step_quot_nonneg hf_par hz₀) hu_sum]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (setLIntegral_le_lintegral (Ioi (x N)) _) htotal)
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    obtain ⟨k, _, hk⟩ := hex_close t ht
    have hsq_t : (t - x k) ^ 2 ≤ Δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hΔ_pos])
    have hyk_pos : 0 < y k := iterate_mem_uhp hf_par hz₀ k
    have hsq_y : (y k) ^ 2 ≤ Y ^ 2 := by nlinarith [hyk_pos, hY_le k]
    have hden_k_pos : 0 < (t - x k) ^ 2 + (y k) ^ 2 := by positivity
    have hle_real : (1 + t ^ 2) / (Δ ^ 2 + Y ^ 2) ≤ g k t :=
      div_le_div_of_nonneg_left (by positivity) hden_k_pos (by linarith)
    exact (ENNReal.ofReal_le_ofReal hle_real).trans (le_tsum (fun n ↦ ENNReal.ofReal (g n t)) k)
  have hint_tail : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) / (Δ ^ 2 + Y ^ 2)) (Ioi (x N)) μ :=
    ⟨by fun_prop, lt_of_eq_of_lt
      (lintegral_congr_ae (ae_of_all _ fun t ↦ Real.eNorm_eq_ofReal (by positivity))) hlint_le⟩
  have hint_sq_tail : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi (max (x N) 0)) μ := by
    refine ((hint_tail.mono_set (Ioi_subset_Ioi (le_max_left _ _))).mul_const
      (Δ ^ 2 + Y ^ 2)).mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t), div_mul_cancel₀ _ hden_pos.ne']; linarith
  have hint_sq_bdd : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioc 0 (max (x N) 0)) μ :=
    (integrableOn_const (C := (max (x N) 0) ^ 2) (by simp)).mono' (by fun_prop) <|
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_right (x N) 0)]
  exact hint_sq_bdd.union hint_sq_tail

/-! ### Half-Line Herglotz Decomposition, Vertical Monotonicity, and Fatou Blowup -/

/-- When `t^2` is integrable on `(0, +∞)` with respect to `uhpHerglotzMeasure f`, the weighted
positive-axis measure `herglotzPosWeightedMeasure f` is a finite Borel measure on `ℝ`. -/
theorem isFiniteMeasure_herglotzPosWeightedMeasure {f : ℂ → ℂ}
    (hsq : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f)) :
    IsFiniteMeasure (herglotzPosWeightedMeasure f) := by
  rw [herglotzPosWeightedMeasure_def]
  have hint : IntegrableOn (fun t : ℝ ↦ 1 + t ^ 2) (Ioi 0) (uhpHerglotzMeasure f) :=
    (integrableOn_const (by simp)).add hsq
  exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral

/-- Half-line Herglotz decomposition `f(z) = z + β̃ + p₁(z) + p₀(z)` on `ℍ` whenever
`∫_{(0, +∞)} t^2 dμ(t) < +∞`. -/
theorem eq_add_herglotzTildeShift_add_parts {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    (hsq : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f))
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    f z = z + (herglotzTildeShift f : ℂ) + herglotzNegPart f z + herglotzPosPart f z := by
  let μ : Measure ℝ := uhpHerglotzMeasure f
  have hker_int : Integrable (TauCeti.nevanlinnaKernel z) μ :=
    TauCeti.integrable_nevanlinnaKernel hz μ
  have hsplit : ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ =
      (∫ t in Iic 0, TauCeti.nevanlinnaKernel z t ∂μ) +
        ∫ t in Ioi 0, TauCeti.nevanlinnaKernel z t ∂μ := by
    simpa [compl_Iic] using (integral_add_compl measurableSet_Iic hker_int).symm
  have ht_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ)) (Ioi 0) μ :=
    Complex.ofRealCLM.integrable_comp <|
      ((integrableOn_const (C := (1 : ℝ)) (by simp)).add hsq).mono'
        measurable_id.aestronglyMeasurable (ae_of_all _ fun t ↦ by
          dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
          nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t])
  have htz_ne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h ↦ by
    have him := congrArg Complex.im h
    simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at him
    exact hz.ne' him
  have halg : ∀ t : ℝ, TauCeti.nevanlinnaKernel z t + (t : ℂ) =
      ((1 + t ^ 2 : ℝ) : ℂ) * ((t : ℂ) - z)⁻¹ := fun t ↦ by
    rw [TauCeti.nevanlinnaKernel_def]; push_cast; field_simp [htz_ne t]; ring
  have hpos_int : IntegrableOn (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) * ((t : ℂ) - z)⁻¹) (Ioi 0) μ :=
    (funext fun t ↦ (halg t).symm) ▸ hker_int.integrableOn.add ht_int
  have hpos_part_eq : herglotzPosPart f z =
      ∫ t in Ioi 0, ((1 + t ^ 2 : ℝ) : ℂ) * ((t : ℂ) - z)⁻¹ ∂μ := by
    rw [herglotzPosPart_apply, herglotzPosWeightedMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have hioi_eq : ∫ t in Ioi 0, TauCeti.nevanlinnaKernel z t ∂μ =
      herglotzPosPart f z - ((∫ t in Ioi 0, t ∂μ : ℝ) : ℂ) := by
    have hsub := integral_sub hpos_int ht_int
    have hdiff : (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) * ((t : ℂ) - z)⁻¹ - (t : ℂ)) =
        TauCeti.nevanlinnaKernel z := funext fun t ↦ by linear_combination -(halg t)
    rw [hdiff, integral_complex_ofReal] at hsub
    rwa [hpos_part_eq]
  rw [hf.eq_add_uhpHerglotz hz, hsplit, ← herglotzNegMeasure_def, ← herglotzNegPart_apply,
    hioi_eq, herglotzTildeShift_def, Complex.ofReal_sub]
  ring

/-- Norm and real-part bounds on the positive-axis Cauchy integral `herglotzPosPart f z` on `ℍ`. -/
theorem norm_herglotzPosPart_le {f : ℂ → ℂ}
    (hsq : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f))
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    |(herglotzPosPart f z).re| ≤ ‖herglotzPosPart f z‖ ∧
      ‖herglotzPosPart f z‖ ≤ (herglotzPosWeightedMeasure f).real univ / z.im ∧
      (1 ≤ z.im → ‖herglotzPosPart f z‖ ≤ (herglotzPosWeightedMeasure f).real univ) := by
  have : IsFiniteMeasure (herglotzPosWeightedMeasure f) :=
    isFiniteMeasure_herglotzPosWeightedMeasure hsq
  have hy_pos : 0 < z.im := hz
  have hbd : ‖herglotzPosPart f z‖ ≤ (herglotzPosWeightedMeasure f).real univ / z.im := by
    rw [herglotzPosPart_apply]
    have hpt : ∀ t : ℝ, ‖((t : ℂ) - z)⁻¹‖ ≤ (z.im)⁻¹ := fun t ↦ by
      rw [norm_inv]
      exact inv_anti₀ hy_pos <| (by simp [abs_of_pos hy_pos] : z.im = |((t : ℂ) - z).im|).trans_le
        (Complex.abs_im_le_norm _)
    simpa [div_eq_inv_mul, mul_comm] using norm_integral_le_of_norm_le_const
      (μ := herglotzPosWeightedMeasure f) (C := (z.im)⁻¹) (ae_of_all _ hpt)
  exact ⟨Complex.abs_re_le_norm _, hbd, fun h1 ↦ hbd.trans (div_le_self measureReal_nonneg h1)⟩

/-- The Nevanlinna kernel `t ↦ (1 + tz) / (t - z)` is integrable with respect to
`herglotzNegMeasure f` at every `z ∈ ℂ` with `0 < z.re`. -/
theorem integrable_nevanlinnaKernel_herglotzNegMeasure (f : ℂ → ℂ) {z : ℂ} (hz : 0 < z.re) :
    Integrable (TauCeti.nevanlinnaKernel z) (herglotzNegMeasure f) := by
  rw [herglotzNegMeasure_def]
  exact (integrableOn_const (C := ‖z‖ + (1 + ‖z‖ ^ 2) / z.re) (by simp)).mono'
    (TauCeti.measurable_nevanlinnaKernel z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Iic).mono fun _ ht ↦
      TauCeti.norm_nevanlinnaKernel_le_of_nonpos hz ht)

/-- Real-axis formula for `herglotzNegPart f (x : ℂ)`. -/
theorem re_herglotzNegPart_ofReal (f : ℂ → ℂ) (x : ℝ) :
    (herglotzNegPart f (x : ℂ)).re =
      ∫ t : ℝ, (1 + t * x) / (t - x) ∂(herglotzNegMeasure f) := by
  rw [herglotzNegPart_apply, (funext fun t ↦ TauCeti.nevanlinnaKernel_ofReal x t),
    integral_complex_ofReal, ofReal_re]

private lemma re_nevanlinnaKernel_eq (z : ℂ) (t : ℝ) :
    (TauCeti.nevanlinnaKernel z t).re =
      (t - z.re + t ^ 2 * z.re - t * (z.re ^ 2 + z.im ^ 2)) / ((t - z.re) ^ 2 + z.im ^ 2) := by
  rw [TauCeti.nevanlinnaKernel_def, Complex.div_re, Complex.normSq_apply, ← add_div]
  congr 1 <;>
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re,
      add_im, one_im, mul_im, add_zero, zero_add, sub_im, zero_sub] <;>
    ring

/-- Real-part integral representation of `herglotzNegPart f z` on `{z ∈ ℂ | 0 < z.re}`. -/
theorem re_herglotzNegPart_eq_integral (f : ℂ → ℂ) {z : ℂ} (hz : 0 < z.re) :
    (herglotzNegPart f z).re =
      ∫ t : ℝ, (t - z.re + t ^ 2 * z.re - t * (z.re ^ 2 + z.im ^ 2)) /
        ((t - z.re) ^ 2 + z.im ^ 2) ∂(herglotzNegMeasure f) := by
  have hint := integrable_nevanlinnaKernel_herglotzNegMeasure f hz
  rw [herglotzNegPart_apply]
  change Complex.reCLM (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂(herglotzNegMeasure f)) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  exact integral_congr_ae (ae_of_all _ fun t ↦ re_nevanlinnaKernel_eq z t)

/-- Vertical derivative formula and nonnegativity for the real part of the Nevanlinna kernel when
`t < x` and `0 ≤ y`. -/
theorem hasDerivAt_re_nevanlinnaKernel_im {t x y : ℝ} (htx : t < x) :
    HasDerivAt
        (fun v : ℝ ↦ (t - x + t ^ 2 * x - t * (x ^ 2 + v ^ 2)) / ((t - x) ^ 2 + v ^ 2))
        (-(2 * y * (1 + t ^ 2) * (t - x)) / ((t - x) ^ 2 + y ^ 2) ^ 2) y ∧
      (0 ≤ y → 0 ≤ -(2 * y * (1 + t ^ 2) * (t - x)) / ((t - x) ^ 2 + y ^ 2) ^ 2) := by
  have hsub : t - x < 0 := sub_neg.mpr htx
  have hden_pos : 0 < (t - x) ^ 2 + y ^ 2 := by nlinarith
  have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hnum : HasDerivAt (fun v : ℝ ↦ t - x + t ^ 2 * x - t * (x ^ 2 + v ^ 2))
      (0 - t * (0 + 2 * y)) y :=
    (hasDerivAt_const y (t - x + t ^ 2 * x)).sub
      (((hasDerivAt_const y (x ^ 2)).add hpow).const_mul t)
  have hden : HasDerivAt (fun v : ℝ ↦ (t - x) ^ 2 + v ^ 2) (0 + 2 * y) y :=
    (hasDerivAt_const y ((t - x) ^ 2)).add hpow
  refine ⟨(hnum.div hden hden_pos.ne').congr_deriv (by congr 1; ring), fun hy ↦ div_nonneg ?_
    (by positivity)⟩
  nlinarith [mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by positivity : 0 ≤ 2 * y) (by positivity : 0 ≤ 1 + t ^ 2)) hsub.le]

/-- Vertical monotonicity of `(herglotzNegPart f z).re`: for every `z ∈ ℂ` with `0 < z.re`,
`(herglotzNegPart f (z.re : ℂ)).re ≤ (herglotzNegPart f z).re`. -/
theorem re_herglotzNegPart_ofReal_le (f : ℂ → ℂ) {z : ℂ} (hz : 0 < z.re) :
    (herglotzNegPart f (z.re : ℂ)).re ≤ (herglotzNegPart f z).re := by
  have hint_z := integrable_nevanlinnaKernel_herglotzNegMeasure f hz
  have hint_x := integrable_nevanlinnaKernel_herglotzNegMeasure f (z := (z.re : ℂ))
    (by simpa using hz)
  rw [herglotzNegPart_apply, herglotzNegPart_apply]
  change Complex.reCLM (∫ t : ℝ, TauCeti.nevanlinnaKernel (z.re : ℂ) t ∂(herglotzNegMeasure f)) ≤
    Complex.reCLM (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂(herglotzNegMeasure f))
  rw [← Complex.reCLM.integral_comp_comm hint_x, ← Complex.reCLM.integral_comp_comm hint_z]
  refine integral_mono_ae (Complex.reCLM.integrable_comp hint_x)
    (Complex.reCLM.integrable_comp hint_z) ?_
  filter_upwards [by rw [herglotzNegMeasure_def]; exact ae_restrict_mem measurableSet_Iic]
    with t (ht : t ≤ 0)
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [TauCeti.nevanlinnaKernel_ofReal, ofReal_re, re_nevanlinnaKernel_eq]
  have htx : t - z.re < 0 := by linarith
  have hxt : 0 < z.re - t := by linarith
  have hden_pos : 0 < (t - z.re) ^ 2 + z.im ^ 2 := by nlinarith
  have hdiff : (t - z.re + t ^ 2 * z.re - t * (z.re ^ 2 + z.im ^ 2)) /
        ((t - z.re) ^ 2 + z.im ^ 2) - (1 + t * z.re) / (t - z.re) =
      z.im ^ 2 * (1 + t ^ 2) / (((t - z.re) ^ 2 + z.im ^ 2) * (z.re - t)) := by
    field_simp [hden_pos.ne', htx.ne, hxt.ne']; ring
  linarith [div_nonneg (by positivity : 0 ≤ z.im ^ 2 * (1 + t ^ 2)) (mul_pos hden_pos hxt).le]

/-- Fatou blowup of the nonpositive-axis Herglotz integral: if `∫_{(-∞, 0)} |t| dμ(t) = +∞`, then
`∫_{(-∞, 0]} (1 + tx) / (t - x) dω(t) → +∞` as `x → +∞`. -/
theorem tendsto_integral_herglotzNegMeasure_atTop {f : ℂ → ℂ}
    (hdiv : ¬ IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) (uhpHerglotzMeasure f)) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (1 + t * x) / (t - x) ∂(herglotzNegMeasure f)) atTop atTop := by
  let μ : Measure ℝ := uhpHerglotzMeasure f
  let ω : Measure ℝ := herglotzNegMeasure f
  have : IsFiniteMeasure ω := by dsimp [ω]; rw [herglotzNegMeasure_def]; infer_instance
  have hlint_top : ∫⁻ t in Iio (0 : ℝ), ENNReal.ofReal (-t) ∂ω = ⊤ := by
    have hnot_hfi : ¬ HasFiniteIntegral (fun t : ℝ ↦ |t|) (μ.restrict (Iio 0)) := fun hhfi ↦
      hdiv ⟨continuous_abs.measurable.aestronglyMeasurable, hhfi⟩
    rw [HasFiniteIntegral, not_lt_top_iff] at hnot_hfi
    have hrest : ω.restrict (Iio 0) = μ.restrict (Iio 0) := by
      dsimp [ω]
      rw [herglotzNegMeasure_def, Measure.restrict_restrict_of_subset Iio_subset_Iic_self]
    rw [hrest, ← hnot_hfi]
    exact setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ by
      rw [Real.eNorm_eq_ofReal (abs_nonneg t), abs_of_neg ht]
  let k : ℝ → ℝ → ℝ := fun x t ↦ (1 + t * x) / (t - x)
  have hk_int : ∀ {x : ℝ}, 0 < x → Integrable (k x) ω := fun {x} hx ↦
    (Complex.reCLM.integrable_comp (integrable_nevanlinnaKernel_herglotzNegMeasure f
      (z := (x : ℂ)) (by simpa using hx))).congr (ae_of_all _ fun t ↦ by
        change (TauCeti.nevanlinnaKernel (x : ℂ) t).re = (1 + t * x) / (t - x)
        rw [TauCeti.nevanlinnaKernel_ofReal, ofReal_re])
  let g : ℝ → ℝ → ℝ := fun x ↦ if 0 < x then (Iio (-1 / x)).indicator (k x) else 0
  have hg_nonneg : ∀ x t : ℝ, 0 ≤ g x t := fun x t ↦ by
    dsimp only [g]; split_ifs with hx
    · refine indicator_nonneg (fun s hs ↦ ?_) t
      have hsx : s * x < -1 := by
        have h := mul_lt_mul_of_pos_right (show s < -1 / x from hs) hx
        rwa [div_mul_cancel₀ (-1 : ℝ) hx.ne'] at h
      have hden_neg : s - x < 0 := by
        linarith [show s < -1 / x from hs, div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hx]
      exact (div_pos_of_neg_of_neg (by linarith) hden_neg).le
    · exact le_rfl
  have hg_meas : ∀ x : ℝ, Measurable (fun t : ℝ ↦ ENNReal.ofReal (g x t)) := fun x ↦ by
    refine Measurable.ennreal_ofReal ?_; dsimp only [g]; split_ifs
    · exact Measurable.indicator (by dsimp [k]; fun_prop) measurableSet_Iio
    · exact measurable_const
  have hpt_liminf : ∀ t : ℝ, (Iio (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (-s)) t ≤
      liminf (fun x : ℝ ↦ ENNReal.ofReal (g x t)) atTop := fun t ↦ by
    by_cases ht : t < 0
    · rw [indicator_of_mem ht]
      have htend_real : Tendsto (fun x : ℝ ↦ g x t) atTop (𝓝 (-t)) := by
        have hev : ∀ᶠ x : ℝ in atTop, g x t = -t - (1 + t ^ 2) / (x - t) := by
          filter_upwards [eventually_gt_atTop (max 0 (-1 / t))] with x hx
          have hx_pos : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
          have ht_lt : t < -1 / x := by
            have h := mul_lt_mul_of_neg_left (lt_of_le_of_lt (le_max_right _ _) hx) ht
            rw [mul_div_cancel₀ (-1 : ℝ) ht.ne] at h; exact (lt_div_iff₀ hx_pos).mpr h
          dsimp only [g, k]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h, indicator_of_mem ht_lt]
          field_simp [show x - t ≠ 0 by linarith, show t - x ≠ 0 by linarith]; ring
        have hsub_atTop : Tendsto (fun x : ℝ ↦ x - t) atTop atTop := by
          simpa only [id_eq, sub_eq_add_neg] using
            tendsto_id.atTop_add (tendsto_const_nhds (x := -t))
        have hlim : Tendsto (fun x : ℝ ↦ -t - (1 + t ^ 2) / (x - t)) atTop (𝓝 (-t)) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := -t)).sub
            ((tendsto_const_nhds (x := 1 + t ^ 2)).div_atTop hsub_atTop)
        exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
      exact (((ENNReal.continuous_ofReal.tendsto (-t)).comp htend_real).liminf_eq).symm.le
    · rw [indicator_of_notMem ht]; exact bot_le
  have hfatou : ⊤ ≤ liminf (fun x : ℝ ↦ ∫⁻ t : ℝ, ENNReal.ofReal (g x t) ∂ω) atTop :=
    (hlint_top.symm.trans (lintegral_indicator measurableSet_Iio _).symm).trans_le <|
      (lintegral_mono hpt_liminf).trans (lintegral_liminf_le hg_meas)
  have htend_lint_top : Tendsto (fun x : ℝ ↦ ∫⁻ t : ℝ, ENNReal.ofReal (g x t) ∂ω) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun _ ↦
      eventually_lt_of_lt_liminf ((top_unique hfatou).symm ▸ ENNReal.coe_lt_top)
  have htend_partA : Tendsto (fun x : ℝ ↦ ∫ t in Iio (-1 / x), k x t ∂ω) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (ENNReal.tendsto_nhds_top_iff_nnreal.mp htend_lint_top) (Real.toNNReal (max M 0))]
      with x hx hgt
    have heq : g x = (Iio (-1 / x)).indicator (k x) := ite_eq_left_iff.mpr fun h ↦ absurd hx h
    have hg_int : Integrable (g x) ω := heq ▸ (hk_int hx).indicator measurableSet_Iio
    have hgt' : ENNReal.ofReal (max M 0) <
        ENNReal.ofReal (∫ t in Iio (-1 / x), k x t ∂ω) := by
      have h1 : ((Real.toNNReal (max M 0) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (max M 0) := rfl
      have h2 : ∫⁻ t : ℝ, ENNReal.ofReal (g x t) ∂ω =
          ENNReal.ofReal (∫ t in Iio (-1 / x), k x t ∂ω) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ (hg_nonneg x)),
          heq, integral_indicator measurableSet_Iio]
      rwa [h1, h2] at hgt
    exact ((le_max_left M 0).trans_lt (ENNReal.ofReal_lt_ofReal_iff'.mp hgt').1).le
  have htend_partB : Tendsto (fun x : ℝ ↦ ∫ t in (Iio (-1 / x))ᶜ, k x t ∂ω) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_const_nhds (x := ω.real univ)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h1 : ∀ᵐ t ∂ω, t ≤ 0 := by
      dsimp [ω]; rw [herglotzNegMeasure_def]; exact ae_restrict_mem measurableSet_Iic
    have hbd_ae : ∀ᵐ t ∂(ω.restrict (Iio (-1 / x))ᶜ), ‖k x t‖ ≤ x⁻¹ := by
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Iio.compl] with t ht1 ht2
      dsimp only [k]; rw [Real.norm_eq_abs, abs_div]
      have htx_ge : -1 ≤ t * x := by
        have h := mul_le_mul_of_nonneg_right (not_lt.mp ht2) hx.le
        rwa [div_mul_cancel₀ (-1 : ℝ) hx.ne'] at h
      have htx_le : t * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht1 hx.le
      have hnum_le : |1 + t * x| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      have hden_ge : x ≤ |t - x| := by rw [abs_of_neg (by linarith)]; linarith
      exact (div_le_div_of_nonneg_right hnum_le (abs_nonneg _)).trans <|
        (div_le_div_of_nonneg_left zero_le_one hx hden_ge).trans_eq (one_div x)
    have hmeas_le : (ω.restrict (Iio (-1 / x))ᶜ).real univ ≤ ω.real univ := by
      rw [measureReal_restrict_apply_univ]; exact measureReal_mono (subset_univ _)
    exact (norm_integral_le_of_norm_le_const hbd_ae).trans <|
      (mul_le_mul_of_nonneg_left hmeas_le (inv_nonneg.mpr hx.le)).trans_eq
        (by dsimp only [id]; rw [div_eq_mul_inv, mul_comm])
  refine (htend_partA.atTop_add htend_partB).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact integral_add_compl measurableSet_Iio (hk_int hx)

/-! ### Theorem 1.5 Part 1 and Forward Case Split -/

/-- Horizontal reflection negates the Pommerenke step parameter at the reflected basepoint. -/
theorem uhpPommerenkeStep_uhpReflect {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    uhpPommerenkeStep (Complex.uhpReflect f) (-starRingEnd ℂ z₀) = -uhpPommerenkeStep f z₀ := by
  refine Complex.uhpPommerenkeStep_eq_of_tendsto <|
    (hf.tendsto_step_quot_uhpPommerenkeStep hz₀).neg.congr fun n ↦ ?_
  have hre_n : ((Complex.uhpReflect f)^[n] (-starRingEnd ℂ z₀)).re = -(f^[n] z₀).re := by
    rw [uhpReflect_iterate f n z₀]; simp
  have hre_succ : ((Complex.uhpReflect f)^[n + 1] (-starRingEnd ℂ z₀)).re = -(f^[n + 1] z₀).re := by
    rw [uhpReflect_iterate f (n + 1) z₀]; simp
  have him_n : ((Complex.uhpReflect f)^[n] (-starRingEnd ℂ z₀)).im = (f^[n] z₀).im := by
    rw [uhpReflect_iterate f n z₀]; simp
  rw [hre_n, hre_succ, him_n]; ring

private lemma uhpReflect_I_pos_step {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    (hI : I ∈ upperHalfPlaneSet) (hneg : uhpPommerenkeStep f I < 0) :
    IsFiniteShiftUHP (Complex.uhpReflect f) ∧ 0 < uhpPommerenkeStep (Complex.uhpReflect f) I := by
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  refine ⟨(isFiniteShiftUHP_uhpReflect_iff hf_par).mpr hf, ?_⟩
  have heq := uhpPommerenkeStep_uhpReflect hf_par hI
  simp only [conj_I, neg_neg] at heq; linarith

private lemma integrable_abs_of_isFiniteShiftUHP_of_pos_step {f : ℂ → ℂ}
    (hf : IsFiniteShiftUHP f) (hI : I ∈ upperHalfPlaneSet)
    (hpos : 0 < uhpPommerenkeStep f I) :
    Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f) := by
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  have hsq := integrableOn_sq_Ioi_of_isFiniteShiftUHP_of_pos_step hf hI hpos
  by_contra hnot_int
  have hdiv_neg : ¬ IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) (uhpHerglotzMeasure f) := fun hneg ↦
    hnot_int (integrable_abs_of_neg_abs_pos_sq hneg hsq).1
  obtain ⟨Y, _, _, _, _, _, hstep_conv, _⟩ := exists_orbit_step_and_cesaro_of_isFiniteShiftUHP hf hI
  have hre_atTop := tendsto_re_iterate_atTop_of_pos_step hf hI hpos
  have hp1_atTop : Tendsto (fun n : ℕ ↦ (herglotzNegPart f (f^[n] I)).re) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_integral_herglotzNegMeasure_atTop hdiv_neg).comp hre_atTop)
    filter_upwards [hre_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    change ∫ t : ℝ, (1 + t * (f^[n] I).re) / (t - (f^[n] I).re) ∂(herglotzNegMeasure f) ≤
      (herglotzNegPart f (f^[n] I)).re
    rw [← re_herglotzNegPart_ofReal f (f^[n] I).re]
    exact re_herglotzNegPart_ofReal_le f hn
  let C : ℝ := herglotzTildeShift f - (herglotzPosWeightedMeasure f).real univ
  have hstep_atTop : Tendsto (fun n : ℕ ↦ (f^[n + 1] I).re - (f^[n] I).re) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_const_nhds (x := C)).add_atTop hp1_atTop)
    refine Eventually.of_forall fun n ↦ ?_
    have hzn : f^[n] I ∈ upperHalfPlaneSet := iterate_mem_uhp hf_par hI n
    have him_ge_one : 1 ≤ (f^[n] I).im := by simpa using hf_par.im_le_im_iterate hI n
    have hdecomp := congrArg Complex.re (eq_add_herglotzTildeShift_add_parts hf_par hsq hzn)
    rw [← Function.iterate_succ_apply' f n I] at hdecomp
    simp only [add_re, ofReal_re] at hdecomp
    obtain ⟨hp0_re, _, hp0_one⟩ := norm_herglotzPosPart_le hsq hzn
    have hp0_ge := neg_le_of_abs_le (hp0_re.trans (hp0_one him_ge_one))
    dsimp only [C]; linarith
  let Δ : ℝ := uhpPommerenkeStep f I * Y
  obtain ⟨_, hn1, hn2⟩ := ((hstep_conv.eventually (eventually_lt_nhds (lt_add_one Δ))).and
    (hstep_atTop.eventually (eventually_ge_atTop (Δ + 1)))).exists
  linarith

/-- First part of the Herglotz characterization of finite shift: every parabolic self-map of
`ℍ` at `∞` of finite shift has finite first Herglotz moment `∫_ℝ |t| dμ(t) < +∞`. -/
theorem integrable_abs_of_isFiniteShiftUHP {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f) :
    Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f) := by
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  have hI : I ∈ upperHalfPlaneSet := by change 0 < I.im; simp
  rcases lt_or_gt_of_ne (uhpPommerenkeStep_ne_zero_of_isFiniteShiftUHP hf hI) with hneg | hpos
  · obtain ⟨href_fs, href_pos⟩ := uhpReflect_I_pos_step hf hI hneg
    have hmeas_emb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
      (Homeomorph.neg ℝ).measurableEmbedding
    have hint_ref := integrable_abs_of_isFiniteShiftUHP_of_pos_step href_fs hI href_pos
    rw [hf_par.uhpReflect.2.2, hmeas_emb.integrable_map_iff] at hint_ref
    simpa [Function.comp_def] using hint_ref
  · exact integrable_abs_of_isFiniteShiftUHP_of_pos_step hf hI hpos

private lemma caseI_of_isFiniteShiftUHP_of_pos_step {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f)
    (hI : I ∈ upperHalfPlaneSet) (hpos : 0 < uhpPommerenkeStep f I) :
    FiniteShiftHerglotzCaseI f := by
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  have hmom := integrable_abs_of_isFiniteShiftUHP hf
  have hneg : IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) (uhpHerglotzMeasure f) := hmom.integrableOn
  have hsq := integrableOn_sq_Ioi_of_isFiniteShiftUHP_of_pos_step hf hI hpos
  obtain ⟨Y, hY_pos, _, _, _, _, hstep_Δ, _⟩ :=
    exists_orbit_step_and_cesaro_of_isFiniteShiftUHP hf hI
  have hΔ_pos : 0 < uhpPommerenkeStep f I * Y := mul_pos hpos hY_pos
  have horbit_qp : Tendsto (fun n : ℕ ↦ f^[n] I) atTop
      (comap Complex.re atTop ⊓ 𝓟 {z : ℂ | (1 : ℝ) ≤ z.im}) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_re_iterate_atTop_of_pos_step hf hI hpos),
      tendsto_principal.mpr (Eventually.of_forall fun n ↦ by
        simpa using hf_par.im_le_im_iterate hI n)⟩
  have htail_zero : Tendsto (fun n : ℕ ↦ (herglotzTail f (f^[n] I)).re) atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp
      ((tendsto_herglotzTail_quarterPlane hneg hsq zero_lt_one).comp horbit_qp)
  have hstep_drift : Tendsto (fun n : ℕ ↦ (f^[n + 1] I).re - (f^[n] I).re) atTop
      (𝓝 (herglotzDrift f)) := by
    refine (by simpa only [add_zero] using tendsto_const_nhds.add htail_zero :
      Tendsto (fun n : ℕ ↦ herglotzDrift f + (herglotzTail f (f^[n] I)).re) atTop
        (𝓝 (herglotzDrift f))).congr fun n ↦ ?_
    have hdecomp := congrArg Complex.re
      (eq_add_herglotzDrift_add_herglotzTail hf_par hmom (iterate_mem_uhp hf_par hI n))
    rw [← Function.iterate_succ_apply' f n I] at hdecomp
    simp only [add_re, ofReal_re] at hdecomp; linarith
  have hdrift_pos : 0 < herglotzDrift f := by linarith [tendsto_nhds_unique hstep_drift hstep_Δ]
  rw [herglotzDrift_def] at hdrift_pos
  exact finiteShiftHerglotzCaseI_iff.mpr ⟨hneg, hsq, by linarith⟩

/-- Forward implication of the Herglotz characterization of finite shift: if `f` has finite
shift on `ℍ` at `∞`, then `FiniteShiftHerglotzCaseI f` or `FiniteShiftHerglotzCaseII f`
holds. -/
theorem herglotz_cases_of_isFiniteShiftUHP {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f) :
    FiniteShiftHerglotzCaseI f ∨ FiniteShiftHerglotzCaseII f := by
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf).1
  have hI : I ∈ upperHalfPlaneSet := by change 0 < I.im; simp
  rcases lt_or_gt_of_ne (uhpPommerenkeStep_ne_zero_of_isFiniteShiftUHP hf hI) with hneg | hpos
  · obtain ⟨href_fs, href_pos⟩ := uhpReflect_I_pos_step hf hI hneg
    exact Or.inr ((finiteShiftHerglotzCaseI_uhpReflect_iff hf_par).mp
      (caseI_of_isFiniteShiftUHP_of_pos_step href_fs hI href_pos))
  · exact Or.inl (caseI_of_isFiniteShiftUHP_of_pos_step hf hI hpos)

end Papers.arxiv_2407_10664

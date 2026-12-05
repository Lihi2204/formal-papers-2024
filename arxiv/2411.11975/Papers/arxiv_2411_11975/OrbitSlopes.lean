module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Francisco J.
   Cruz-Zamorano, Luis Rodríguez-Piazza, "Examples in Discrete Iteration of Arbitrary Intervals
   of Slopes", arXiv:2411.11975, https://arxiv.org/abs/2411.11975v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11975.SeriesConstruction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Orbit Slope Subsequences in the Open Cone

Proof of Lemma 2.5 from Section 2: starting from
`z₀ = γ₀ / 2 ∈ openCone θ`, the orbit `zₙ = F^[n](z₀)` of `F = perturbedIdMap P` stays in
`openCone θ`, has strictly increasing real parts tending to `+∞` with step size at most
`γ₀ / 2`, traverses each trapezium `trapeziumRegion P k`, and (under `HasSmallArgCond P`) admits
strictly increasing subsequences whose arguments converge to `+θ` and `-θ`, respectively.

## Main declarations

* `Papers.arxiv_2411_11975.trapeziumRegion`: the trapezium
  `Ω_k = {z ∈ openCone θ | γ_k ≤ z.re ≤ γ_k ^ 2}`.
* `Papers.arxiv_2411_11975.orbit_mem_openCone`,
  `Papers.arxiv_2411_11975.orbit_re_strictMono`,
  `Papers.arxiv_2411_11975.orbit_re_step_le`,
  `Papers.arxiv_2411_11975.orbit_re_tendsto_atTop`.
* `Papers.arxiv_2411_11975.lower_estimate_norm_seriesTerm`: lower bound on `‖p_k(z)‖` in `Ω_k`.
* `Papers.arxiv_2411_11975.arg_seriesMap_ge_of_mem_trapezium`,
  `Papers.arxiv_2411_11975.arg_seriesMap_le_of_mem_trapezium`,
  `Papers.arxiv_2411_11975.slope_step_ge_tan_of_mem_trapezium`,
  `Papers.arxiv_2411_11975.slope_step_le_tan_of_mem_trapezium`.
* `Papers.arxiv_2411_11975.exists_trapezium_entry_exit`: entry and exit indices `N_k < Ñ_k`
  for each trapezium `Ω_k`.
* `Papers.arxiv_2411_11975.exists_subseq_arg_tendsto_pm_theta`: Lemma 2.5, giving strictly
  increasing subsequences with `arg(F^[n_k](z₀)) → θ` and `arg(F^[m_k](z₀)) → -θ`.

## Source correspondence

* Section 2 (`arXiv:2411.11975v1`): Lemma 2.5,
  equations `\label{eq:bound-for-the-x-step}`, and
  `\label{eq:estimate-quotient}`.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2411_11975

/-! ### Trapezium Regions -/

/-- The `k`-th trapezium region `Ω_k = {z ∈ openCone θ | γ_k ≤ z.re ≤ γ_k ^ 2}`. -/
def trapeziumRegion {θ : ℝ} (P : SlopeSeriesParams θ) (k : ℕ) : Set ℂ :=
  {z : ℂ | z ∈ openCone θ ∧ P.γ k ≤ z.re ∧ z.re ≤ P.γ k ^ 2}

/-- Unfolding lemma for `trapeziumRegion`. -/
theorem trapeziumRegion_def {θ : ℝ} (P : SlopeSeriesParams θ) (k : ℕ) :
    trapeziumRegion P k = {z : ℂ | z ∈ openCone θ ∧ P.γ k ≤ z.re ∧ z.re ≤ P.γ k ^ 2} := by
  rfl

/-- Membership characterization for `trapeziumRegion`. -/
@[simp, grind =]
theorem mem_trapeziumRegion_iff {θ : ℝ} {P : SlopeSeriesParams θ} {k : ℕ} {z : ℂ} :
    z ∈ trapeziumRegion P k ↔ z ∈ openCone θ ∧ P.γ k ≤ z.re ∧ z.re ≤ P.γ k ^ 2 := by
  rfl

/-! ### Orbit Invariance, Monotonicity, Step Bound, and Divergence -/

private theorem tan_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.tan θ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)

private theorem openCone_subset_slitPlane {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    {z : ℂ} (hz : z ∈ openCone θ) : z ∈ Complex.slitPlane := by
  rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ] at hz
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hz.1)

private theorem tan_arg_eq_im_div_re {z : ℂ} (hz : 0 < z.re) :
    Real.tan (Complex.arg z) = z.im / z.re := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz0,
    div_div_div_cancel_right₀ hnorm.ne']

private theorem initial_point_mem_openCone {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) : ((P.γ 0 / 2 : ℝ) : ℂ) ∈ openCone θ := by
  rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ]
  simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
  exact ⟨by linarith [P.γ_pos 0], mul_pos (by linarith [P.γ_pos 0]) (tan_pos_of_mem_Ioo hθ)⟩

/-- Starting from `z₀ = γ₀ / 2`, the entire orbit `F^[n](z₀)` remains in `openCone θ`. -/
theorem orbit_mem_openCone {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (n : ℕ) :
    (perturbedIdMap P)^[n] ((P.γ 0 / 2 : ℝ) : ℂ) ∈ openCone θ := by
  induction n with
  | zero => simpa using initial_point_mem_openCone hθ P
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact perturbedIdMap_mapsTo_openCone hθ P ih

/-- The real parts along the orbit `F^[n](γ₀ / 2)` are strictly increasing. -/
theorem orbit_re_strictMono {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) :
    StrictMono (fun n ↦ ((perturbedIdMap P)^[n] ((P.γ 0 / 2 : ℝ) : ℂ)).re) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  set z := (perturbedIdMap P)^[n] ((P.γ 0 / 2 : ℝ) : ℂ)
  have hz : z ∈ openCone θ := orbit_mem_openCone hθ P n
  have hp : seriesMap P z ∈ openCone θ :=
    seriesMap_mapsTo_openCone hθ P (openCone_subset_slitPlane hθ hz)
  have hp_re : 0 < (seriesMap P z).re :=
    ((mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp hp).1
  rw [Function.iterate_succ_apply', perturbedIdMap_def, Complex.add_re]
  linarith

private theorem norm_seriesTerm_le_step {θ : ℝ} (P : SlopeSeriesParams θ) (l : ℕ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖seriesTerm P l z‖ ≤ P.a l / P.γ l ^ P.ε l := by
  rw [norm_seriesTerm]
  have hlb : P.γ l ≤ ‖z + (P.γ l : ℂ)‖ := by
    calc P.γ l ≤ z.re + P.γ l := by linarith
      _ = (z + (P.γ l : ℂ)).re := by simp
      _ ≤ |(z + (P.γ l : ℂ)).re| := le_abs_self _
      _ ≤ ‖z + (P.γ l : ℂ)‖ := Complex.abs_re_le_norm _
  have hpow : P.γ l ^ P.ε l ≤ ‖z + (P.γ l : ℂ)‖ ^ P.ε l :=
    Real.rpow_le_rpow (P.γ_pos l).le hlb (P.ε_pos l).le
  exact div_le_div_of_nonneg_left (P.a_pos l).le (P.γ_rpow_ε_pos l) hpow

private theorem summable_norm_seriesTerm_of_re_nonneg {θ : ℝ} (P : SlopeSeriesParams θ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    Summable (fun l ↦ ‖seriesTerm P l z‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun l ↦ norm_seriesTerm_le_step P l hz) P.summable_step

/-- Upper bound on each horizontal step:
`Re(F^[n + 1](z₀)) - Re(F^[n](z₀)) ≤ γ₀ / 2`. -/
theorem orbit_re_step_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (n : ℕ) :
    ((perturbedIdMap P)^[n + 1] ((P.γ 0 / 2 : ℝ) : ℂ)).re -
      ((perturbedIdMap P)^[n] ((P.γ 0 / 2 : ℝ) : ℂ)).re ≤ P.γ 0 / 2 := by
  set z := (perturbedIdMap P)^[n] ((P.γ 0 / 2 : ℝ) : ℂ)
  have hz : z ∈ openCone θ := orbit_mem_openCone hθ P n
  have hz_re : 0 ≤ z.re := ((mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp hz).1.le
  have hnorm_sum : Summable (fun l ↦ ‖seriesTerm P l z‖) :=
    summable_norm_seriesTerm_of_re_nonneg P hz_re
  rw [Function.iterate_succ_apply', perturbedIdMap_def, Complex.add_re, add_sub_cancel_left]
  calc (seriesMap P z).re ≤ |(seriesMap P z).re| := le_abs_self _
    _ ≤ ‖seriesMap P z‖ := Complex.abs_re_le_norm _
    _ = ‖∑' l, seriesTerm P l z‖ := by rw [seriesMap_def]
    _ ≤ ∑' l, ‖seriesTerm P l z‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' l, P.a l / P.γ l ^ P.ε l :=
        hnorm_sum.tsum_le_tsum (fun l ↦ norm_seriesTerm_le_step P l hz_re) P.summable_step
    _ ≤ P.γ 0 / 2 := P.tsum_step_le

/-- The real parts along the orbit `F^[n](γ₀ / 2)` diverge to `+∞`. -/
theorem orbit_re_tendsto_atTop {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) :
    Tendsto (fun n ↦ ((perturbedIdMap P)^[n] ((P.γ 0 / 2 : ℝ) : ℂ)).re) atTop atTop := by
  set z₀ : ℂ := ((P.γ 0 / 2 : ℝ) : ℂ)
  set x : ℕ → ℝ := fun n ↦ ((perturbedIdMap P)^[n] z₀).re
  have hx_mono : StrictMono x := orbit_re_strictMono hθ P
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra hno
  push Not at hno
  have hM_bound : ∀ n, x n < M := fun n ↦ by
    obtain ⟨m, hm1, hm2⟩ := hno n
    exact lt_of_le_of_lt (hx_mono.monotone hm1) hm2
  have hM_pos : 0 < M := lt_trans (by dsimp only [x, z₀]; simpa using half_pos (P.γ_pos 0))
    (hM_bound 0)
  have htan_pos : 0 < Real.tan θ := tan_pos_of_mem_Ioo hθ
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  set B : ℝ := M * (1 + Real.tan θ) + P.γ 0
  have hB_pos : 0 < B := by positivity [P.γ_pos 0]
  set c : ℝ := (P.a 0 / B ^ P.ε 0) * Real.cos θ
  have hc_pos : 0 < c :=
    mul_pos (div_pos (P.a_pos 0) (Real.rpow_pos_of_pos hB_pos _)) hcos_pos
  have hstep : ∀ n, c ≤ x (n + 1) - x n := fun n ↦ by
    set z := (perturbedIdMap P)^[n] z₀
    have hz : z ∈ openCone θ := orbit_mem_openCone hθ P n
    have hz_slit : z ∈ Complex.slitPlane := openCone_subset_slitPlane hθ hz
    have hz_cone := (mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp hz
    have hz_re_lt : z.re < M := hM_bound n
    have hnorm_z : ‖z‖ ≤ M * (1 + Real.tan θ) := by
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ = z.re + |z.im| := by rw [abs_of_pos hz_cone.1]
        _ ≤ z.re + z.re * Real.tan θ := by linarith [hz_cone.2]
        _ = z.re * (1 + Real.tan θ) := by ring
        _ ≤ M * (1 + Real.tan θ) :=
            mul_le_mul_of_nonneg_right hz_re_lt.le (by linarith)
    have hnorm_add : ‖z + (P.γ 0 : ℂ)‖ ≤ B := by
      calc ‖z + (P.γ 0 : ℂ)‖ ≤ ‖z‖ + ‖(P.γ 0 : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + P.γ 0 := by rw [Complex.norm_real, Real.norm_of_nonneg (P.γ_pos 0).le]
        _ ≤ B := by linarith
    have hnorm_sum : Summable (fun l ↦ ‖seriesTerm P l z‖) :=
      summable_norm_seriesTerm_of_re_nonneg P hz_cone.1.le
    have hsum : Summable (fun l ↦ seriesTerm P l z) := hnorm_sum.of_norm
    have hre_sum : Summable (fun l ↦ (seriesTerm P l z).re) :=
      Summable.of_norm_bounded hnorm_sum fun l ↦ by
        simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (seriesTerm P l z)
    have hre_eq : (seriesMap P z).re = ∑' l, (seriesTerm P l z).re := by
      rw [seriesMap_def]
      exact (Complex.reCLM.hasSum hsum.hasSum).tsum_eq.symm
    have hre_nonneg : ∀ l, 0 ≤ (seriesTerm P l z).re := fun l ↦
      ((mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp
        (seriesTerm_mem_openCone hθ P l hz_slit)).1.le
    have hp0_le : (seriesTerm P 0 z).re ≤ (seriesMap P z).re := by
      rw [hre_eq]
      exact hre_sum.le_tsum 0 (fun l _ ↦ hre_nonneg l)
    have hp0_cone : seriesTerm P 0 z ∈ openCone θ := seriesTerm_mem_openCone hθ P 0 hz_slit
    have hp0_mem := (mem_openCone_iff).mp hp0_cone
    have hcos_ge : Real.cos θ ≤ Real.cos (Complex.arg (seriesTerm P 0 z)) := by
      have habs : |Complex.arg (seriesTerm P 0 z)| ≤ θ := (abs_lt.mpr hp0_mem.2).le
      rw [← Real.cos_abs (Complex.arg (seriesTerm P 0 z))]
      exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [hθ.2, Real.pi_pos]⟩
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ habs
    have hnorm_p0_ge : P.a 0 / B ^ P.ε 0 ≤ ‖seriesTerm P 0 z‖ := by
      rw [norm_seriesTerm]
      have hpos : 0 < ‖z + (P.γ 0 : ℂ)‖ := by
        have hre_pos : 0 < (z + (P.γ 0 : ℂ)).re := by simp; linarith [hz_cone.1, P.γ_pos 0]
        exact norm_pos_iff.mpr (fun h0 ↦ by rw [h0] at hre_pos; simp at hre_pos)
      exact div_le_div_of_nonneg_left (P.a_pos 0).le (Real.rpow_pos_of_pos hpos _)
        (Real.rpow_le_rpow hpos.le hnorm_add (P.ε_pos 0).le)
    have hre_p0_eq : (seriesTerm P 0 z).re =
        ‖seriesTerm P 0 z‖ * Real.cos (Complex.arg (seriesTerm P 0 z)) := by
      have h := Complex.cos_arg hp0_mem.1
      have hn : ‖seriesTerm P 0 z‖ ≠ 0 := (norm_pos_iff.mpr hp0_mem.1).ne'
      field_simp [hn] at h
      linarith
    have hstep_eq : x (n + 1) - x n = (seriesMap P z).re := by
      dsimp only [x]
      rw [Function.iterate_succ_apply', perturbedIdMap_def, Complex.add_re, add_sub_cancel_left]
    rw [hstep_eq]
    calc c = (P.a 0 / B ^ P.ε 0) * Real.cos θ := rfl
      _ ≤ ‖seriesTerm P 0 z‖ * Real.cos (Complex.arg (seriesTerm P 0 z)) :=
          mul_le_mul hnorm_p0_ge hcos_ge hcos_pos.le (norm_nonneg _)
      _ = (seriesTerm P 0 z).re := hre_p0_eq.symm
      _ ≤ (seriesMap P z).re := hp0_le
  have hlin : ∀ n : ℕ, x 0 + (n : ℝ) * c ≤ x n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hstep n
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - x 0) / c)
  have hMN : M < x 0 + (N : ℝ) * c := by
    have := (div_lt_iff₀ hc_pos).mp hN
    linarith
  linarith [hlin N, hM_bound N]

/-! ### Norm and Argument Perturbation Estimates on `trapeziumRegion P k` -/

/-- Lower estimate on the dominant term `‖p_k(z)‖` for `z ∈ trapeziumRegion P k`. -/
theorem lower_estimate_norm_seriesTerm {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (k : ℕ) {z : ℂ} (hz : z ∈ trapeziumRegion P k) :
    deltaConst θ * P.a k / P.γ k ^ (2 * P.ε k) ≤ ‖seriesTerm P k z‖ := by
  rw [mem_trapeziumRegion_iff] at hz
  obtain ⟨hz_cone, _hz_ge, hz_le⟩ := hz
  have hz_re_im := (mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp hz_cone
  have hγ_ge2 : 2 ≤ P.γ k := P.γ_ge_two k
  have hγ_pos : 0 < P.γ k := P.γ_pos k
  have hγ_le_sq : P.γ k ≤ P.γ k ^ 2 := by nlinarith
  have htan_pos : 0 < Real.tan θ := tan_pos_of_mem_Ioo hθ
  have hΔ_pos : 0 < deltaConst θ := deltaConst_pos θ
  have hΔ_lt1 : deltaConst θ < 1 := deltaConst_lt_one θ
  have hre_le : z.re + P.γ k ≤ 2 * P.γ k ^ 2 := by linarith
  have him_le : |z.im| ≤ P.γ k ^ 2 * Real.tan θ := by
    calc |z.im| ≤ z.re * Real.tan θ := hz_re_im.2.le
      _ ≤ P.γ k ^ 2 * Real.tan θ := mul_le_mul_of_nonneg_right hz_le htan_pos.le
  have hsqrt_pos : 0 < Real.sqrt (4 + (Real.tan θ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm_le : ‖z + (P.γ k : ℂ)‖ ≤ P.γ k ^ 2 * Real.sqrt (4 + (Real.tan θ) ^ 2) := by
    have hsq : ‖z + (P.γ k : ℂ)‖ ^ 2 ≤ (P.γ k ^ 2 * Real.sqrt (4 + (Real.tan θ) ^ 2)) ^ 2 := by
      have hre_sq : (z.re + P.γ k) ^ 2 ≤ (2 * P.γ k ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hz_re_im.1]) hre_le 2
      have him_sq : z.im ^ 2 ≤ (P.γ k ^ 2 * Real.tan θ) ^ 2 := by
        rw [← sq_abs z.im]
        exact pow_le_pow_left₀ (abs_nonneg _) him_le 2
      have hnorm_sq : ‖z + (P.γ k : ℂ)‖ ^ 2 = (z.re + P.γ k) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        ring
      have hrhs_sq : (P.γ k ^ 2 * Real.sqrt (4 + (Real.tan θ) ^ 2)) ^ 2 =
          (2 * P.γ k ^ 2) ^ 2 + (P.γ k ^ 2 * Real.tan θ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hnorm_le' : ‖z + (P.γ k : ℂ)‖ ≤ P.γ k ^ 2 / deltaConst θ := by
    rw [deltaConst_def, div_inv_eq_mul]
    exact hnorm_le
  have hnorm_pos : 0 < ‖z + (P.γ k : ℂ)‖ := by
    have hre_pos : 0 < (z + (P.γ k : ℂ)).re := by simp; linarith [hz_re_im.1]
    exact norm_pos_iff.mpr (fun h0 ↦ by rw [h0] at hre_pos; simp at hre_pos)
  have hrpow_le : ‖z + (P.γ k : ℂ)‖ ^ P.ε k ≤ P.γ k ^ (2 * P.ε k) / deltaConst θ ^ P.ε k := by
    calc ‖z + (P.γ k : ℂ)‖ ^ P.ε k ≤ (P.γ k ^ 2 / deltaConst θ) ^ P.ε k :=
          Real.rpow_le_rpow hnorm_pos.le hnorm_le' (P.ε_pos k).le
      _ = (P.γ k ^ 2) ^ P.ε k / deltaConst θ ^ P.ε k :=
          Real.div_rpow (by positivity) hΔ_pos.le (P.ε k)
      _ = P.γ k ^ (2 * P.ε k) / deltaConst θ ^ P.ε k := by
          rw [← Real.rpow_natCast (P.γ k) 2, ← Real.rpow_mul hγ_pos.le]
          norm_num
  have hΔ_rpow : deltaConst θ ≤ deltaConst θ ^ P.ε k := by
    calc deltaConst θ = deltaConst θ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ deltaConst θ ^ P.ε k :=
        Real.rpow_le_rpow_of_exponent_ge hΔ_pos hΔ_lt1.le (P.ε_lt_one hθ.2 k).le
  rw [norm_seriesTerm]
  have hden_pos : 0 < P.γ k ^ (2 * P.ε k) := Real.rpow_pos_of_pos hγ_pos _
  have hΔpow_pos : 0 < deltaConst θ ^ P.ε k := Real.rpow_pos_of_pos hΔ_pos _
  calc deltaConst θ * P.a k / P.γ k ^ (2 * P.ε k)
      ≤ deltaConst θ ^ P.ε k * P.a k / P.γ k ^ (2 * P.ε k) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hΔ_rpow (P.a_pos k).le) hden_pos.le
    _ = P.a k / (P.γ k ^ (2 * P.ε k) / deltaConst θ ^ P.ε k) := by field_simp
    _ ≤ P.a k / ‖z + (P.γ k : ℂ)‖ ^ P.ε k :=
        div_le_div_of_nonneg_left (P.a_pos k).le (Real.rpow_pos_of_pos hnorm_pos _) hrpow_le

private theorem abs_arg_one_add_le {R : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hR : ‖R‖ ≤ r) :
    0 < (1 + R).re ∧ |Complex.arg (1 + R)| ≤ 2 * r := by
  have hR_re : |R.re| ≤ r := le_trans (Complex.abs_re_le_norm R) hR
  have hre_pos : 0 < (1 + R).re := by
    have : -r ≤ R.re := (abs_le.mp hR_re).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  refine ⟨hre_pos, ?_⟩
  have hw0 : 1 + R ≠ 0 := by intro h0; rw [h0] at hre_pos; simp at hre_pos
  have hw_norm_pos : 0 < ‖1 + R‖ := norm_pos_iff.mpr hw0
  have harg_Ioo : Complex.arg (1 + R) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre_pos),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)⟩
  have hsin_le : |Real.sin (Complex.arg (1 + R))| ≤ r := by
    rw [Complex.sin_arg, abs_div, abs_of_pos hw_norm_pos, div_le_iff₀ hw_norm_pos]
    have hR_sq : R.re ^ 2 + R.im ^ 2 ≤ r ^ 2 := by
      have hsq : ‖R‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linarith
    have hw_sq : ‖1 + R‖ ^ 2 = (1 + R.re) ^ 2 + R.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      ring
    have hid : r ^ 2 * ((1 + R.re) ^ 2 + R.im ^ 2) - R.im ^ 2 =
        (R.re + r ^ 2) ^ 2 + (1 - r ^ 2) * (r ^ 2 - (R.re ^ 2 + R.im ^ 2)) := by ring
    have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hsq_goal : |(1 + R).im| ^ 2 ≤ (r * ‖1 + R‖) ^ 2 := by
      simp only [Complex.add_im, Complex.one_im, zero_add, sq_abs, mul_pow, hw_sq]
      nlinarith [sq_nonneg (R.re + r ^ 2)]
    exact le_of_sq_le_sq hsq_goal (mul_nonneg hr0 hw_norm_pos.le)
  have habs_le_pi2 : |Complex.arg (1 + R)| ≤ Real.pi / 2 := (abs_lt.mpr harg_Ioo).le
  have hsin_abs : Real.sin |Complex.arg (1 + R)| = |Real.sin (Complex.arg (1 + R))| := by
    rcases le_total 0 (Complex.arg (1 + R)) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [harg_Ioo.2, Real.pi_pos]))]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
      have hneg : 0 ≤ -Complex.arg (1 + R) := by linarith
      have hsin_pos := Real.sin_nonneg_of_nonneg_of_le_pi hneg
        (by linarith [harg_Ioo.1, Real.pi_pos])
      rw [Real.sin_neg] at hsin_pos
      linarith
  have hmul_le : 2 / Real.pi * |Complex.arg (1 + R)| ≤ r := by
    calc 2 / Real.pi * |Complex.arg (1 + R)| ≤ Real.sin |Complex.arg (1 + R)| :=
          Real.mul_le_sin (abs_nonneg _) habs_le_pi2
      _ = |Real.sin (Complex.arg (1 + R))| := hsin_abs
      _ ≤ r := hsin_le
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_le4 : Real.pi ≤ 4 := Real.pi_le_four
  have hbound1 : |Complex.arg (1 + R)| ≤ (Real.pi / 2) * r := by
    have h := mul_le_mul_of_nonneg_left hmul_le (show 0 ≤ Real.pi / 2 by positivity)
    have hlhs : Real.pi / 2 * (2 / Real.pi * |Complex.arg (1 + R)|) = |Complex.arg (1 + R)| := by
      field_simp
    linarith
  nlinarith

private theorem seriesMap_decomp_trapezium {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (hsmall : HasSmallArgCond P) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ trapeziumRegion P k) :
    ∃ R : ℂ, seriesMap P z = seriesTerm P k z * (1 + R) ∧
      ‖R‖ ≤ 1 / (k + 1 : ℝ) ∧
      Complex.arg (seriesMap P z) = Complex.arg (seriesTerm P k z) + Complex.arg (1 + R) ∧
      |Complex.arg (1 + R)| ≤ 2 / (k + 1 : ℝ) := by
  have hz_mem := (mem_trapeziumRegion_iff).mp hz
  have hz_re_im := (mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp hz_mem.1
  have hz_slit : z ∈ Complex.slitPlane := openCone_subset_slitPlane hθ hz_mem.1
  have hnorm_sum : Summable (fun l ↦ ‖seriesTerm P l z‖) :=
    summable_norm_seriesTerm_of_re_nonneg P hz_re_im.1.le
  have hsum : Summable (fun l ↦ seriesTerm P l z) := hnorm_sum.of_norm
  set S_pre : ℂ := ∑ l ∈ Finset.range k, seriesTerm P l z
  set S_tail : ℂ := ∑' j, seriesTerm P (k + 1 + j) z
  have hsplit : seriesMap P z = seriesTerm P k z + (S_pre + S_tail) := by
    rw [seriesMap_def, ← hsum.sum_add_tsum_nat_add (k + 1), Finset.sum_range_succ]
    have htail_eq : ∑' j, seriesTerm P (j + (k + 1)) z = S_tail := by
      dsimp only [S_tail]
      congr 1; funext j; congr 1; omega
    rw [htail_eq]
    ring
  have hpre_bound : ‖S_pre‖ ≤
      deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k)) := by
    have hterm : ∀ l ∈ Finset.range k, ‖seriesTerm P l z‖ ≤ P.a l / P.γ k ^ P.ε l := by
      intro l _hl
      rw [norm_seriesTerm]
      have hlb : P.γ k ≤ ‖z + (P.γ l : ℂ)‖ := by
        calc P.γ k ≤ z.re := hz_mem.2.1
          _ ≤ z.re + P.γ l := by linarith [P.γ_pos l]
          _ = (z + (P.γ l : ℂ)).re := by simp
          _ ≤ |(z + (P.γ l : ℂ)).re| := le_abs_self _
          _ ≤ ‖z + (P.γ l : ℂ)‖ := Complex.abs_re_le_norm _
      exact div_le_div_of_nonneg_left (P.a_pos l).le (Real.rpow_pos_of_pos (P.γ_pos k) _)
        (Real.rpow_le_rpow (P.γ_pos k).le hlb (P.ε_pos l).le)
    calc ‖S_pre‖ ≤ ∑ l ∈ Finset.range k, ‖seriesTerm P l z‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range k, P.a l / P.γ k ^ P.ε l := Finset.sum_le_sum hterm
      _ ≤ deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k)) := hsmall.sum_prefix_le k
  have htail_bound : ‖S_tail‖ ≤
      deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k)) := by
    have hnorm_tail : Summable (fun j ↦ ‖seriesTerm P (k + 1 + j) z‖) :=
      ((summable_nat_add_iff (k + 1)).mpr hnorm_sum).congr fun j ↦ by ring_nf
    have hstep_tail : Summable (fun j ↦ P.a (k + 1 + j) / P.γ (k + 1 + j) ^ P.ε (k + 1 + j)) :=
      ((summable_nat_add_iff (k + 1)).mpr P.summable_step).congr fun j ↦ by ring_nf
    calc ‖S_tail‖ ≤ ∑' j, ‖seriesTerm P (k + 1 + j) z‖ := norm_tsum_le_tsum_norm hnorm_tail
      _ ≤ ∑' j, P.a (k + 1 + j) / P.γ (k + 1 + j) ^ P.ε (k + 1 + j) :=
          hnorm_tail.tsum_le_tsum (fun j ↦ norm_seriesTerm_le_step P _ hz_re_im.1.le) hstep_tail
      _ ≤ deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k)) := hsmall.tsum_tail_le k
  have hrem_bound : ‖S_pre + S_tail‖ ≤
      (deltaConst θ * P.a k / P.γ k ^ (2 * P.ε k)) / (k + 1 : ℝ) := by
    have hadd : ‖S_pre + S_tail‖ ≤ ‖S_pre‖ + ‖S_tail‖ := norm_add_le _ _
    have hsum_eq : deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k)) +
        deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k)) =
        (deltaConst θ * P.a k / P.γ k ^ (2 * P.ε k)) / (k + 1 : ℝ) := by
      field_simp; ring
    linarith
  have hpk_cone : seriesTerm P k z ∈ openCone θ := seriesTerm_mem_openCone hθ P k hz_slit
  have hpk_mem := (mem_openCone_iff).mp hpk_cone
  have hpk_pos : 0 < ‖seriesTerm P k z‖ := norm_pos_iff.mpr hpk_mem.1
  have hpk_lb := lower_estimate_norm_seriesTerm hθ P k hz
  set R : ℂ := (S_pre + S_tail) / seriesTerm P k z
  have hfac : seriesMap P z = seriesTerm P k z * (1 + R) := by
    rw [hsplit]
    dsimp only [R]
    field_simp [hpk_mem.1]
  have hR_norm : ‖R‖ ≤ 1 / (k + 1 : ℝ) := by
    rw [norm_div, div_le_iff₀ hpk_pos]
    calc ‖S_pre + S_tail‖ ≤ (deltaConst θ * P.a k / P.γ k ^ (2 * P.ε k)) / (k + 1 : ℝ) :=
          hrem_bound
      _ ≤ ‖seriesTerm P k z‖ / (k + 1 : ℝ) :=
          div_le_div_of_nonneg_right hpk_lb (by positivity)
      _ = 1 / (k + 1 : ℝ) * ‖seriesTerm P k z‖ := by ring
  have hr_lt1 : 1 / (k + 1 : ℝ) < 1 := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_lt_one (by linarith)]
    linarith
  have h1R := abs_arg_one_add_le (by positivity) hr_lt1 hR_norm
  have h1R_ne : 1 + R ≠ 0 := by intro h0; rw [h0] at h1R; simp at h1R
  have harg_1R_Ioo : Complex.arg (1 + R) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl h1R.1),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h1R.1)⟩
  have harg_sum_Ioc :
      Complex.arg (seriesTerm P k z) + Complex.arg (1 + R) ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hpk_mem.2.1, hθ.2, harg_1R_Ioo.1],
      by linarith [hpk_mem.2.2, hθ.2, harg_1R_Ioo.2]⟩
  have harg_eq : Complex.arg (seriesMap P z) =
      Complex.arg (seriesTerm P k z) + Complex.arg (1 + R) := by
    rw [hfac, Complex.arg_mul hpk_mem.1 h1R_ne harg_sum_Ioc]
  have h2r : 2 * (1 / (k + 1 : ℝ)) = 2 / (k + 1 : ℝ) := by ring
  exact ⟨R, hfac, hR_norm, harg_eq, h2r ▸ h1R.2⟩

/-- Lower argument bound on `seriesMap P z` in the trapezium `trapeziumRegion P (2 * j + 1)`
(corresponding to paper's even index `2(j + 1)`). -/
theorem arg_seriesMap_ge_of_mem_trapezium {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (hsmall : HasSmallArgCond P) (j : ℕ) {z : ℂ}
    (hz : z ∈ trapeziumRegion P (2 * j + 1)) :
    θ - 2 * Real.pi * P.ε (2 * j + 1) - 2 / ((2 * j + 1 : ℕ) + 1 : ℝ) ≤
      Complex.arg (seriesMap P z) := by
  obtain ⟨R, _hfac, _hR, harg_eq, harg_R⟩ :=
    seriesMap_decomp_trapezium hθ P hsmall (k := 2 * j + 1) (by omega) hz
  have hz_slit : z ∈ Complex.slitPlane :=
    openCone_subset_slitPlane hθ ((mem_trapeziumRegion_iff).mp hz).1
  have hpk_arg := arg_seriesTerm_mem_Ioo_even hθ P j hz_slit
  have hR_lb : -(2 / ((2 * j + 1 : ℕ) + 1 : ℝ)) ≤ Complex.arg (1 + R) := (abs_le.mp harg_R).1
  have hpk_lb : θ - 2 * Real.pi * P.ε (2 * j + 1) < Complex.arg (seriesTerm P (2 * j + 1) z) :=
    hpk_arg.1
  linarith

/-- Upper argument bound on `seriesMap P z` in the trapezium `trapeziumRegion P (2 * j)` for
`1 ≤ j` (corresponding to paper's odd index `2j + 1 ≥ 3`). -/
theorem arg_seriesMap_le_of_mem_trapezium {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (hsmall : HasSmallArgCond P) {j : ℕ} (hj : 1 ≤ j) {z : ℂ}
    (hz : z ∈ trapeziumRegion P (2 * j)) :
    Complex.arg (seriesMap P z) ≤
      -θ + 2 * Real.pi * P.ε (2 * j) + 2 / ((2 * j : ℕ) + 1 : ℝ) := by
  obtain ⟨R, _hfac, _hR, harg_eq, harg_R⟩ :=
    seriesMap_decomp_trapezium hθ P hsmall (k := 2 * j) (by omega) hz
  have hz_slit : z ∈ Complex.slitPlane :=
    openCone_subset_slitPlane hθ ((mem_trapeziumRegion_iff).mp hz).1
  have hpk_arg := arg_seriesTerm_mem_Ioo_odd hθ P j hz_slit
  have hR_ub : Complex.arg (1 + R) ≤ 2 / ((2 * j : ℕ) + 1 : ℝ) := (abs_le.mp harg_R).2
  have hpk_ub : Complex.arg (seriesTerm P (2 * j) z) < -θ + 2 * Real.pi * P.ε (2 * j) :=
    hpk_arg.2
  linarith

/-- Lower slope-quotient bound on `trapeziumRegion P (2 * j + 1)`
whenever `0 < θ - 2 * π * ε_{2j+1} - 2 / (2j + 2)`. -/
theorem slope_step_ge_tan_of_mem_trapezium {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (hsmall : HasSmallArgCond P) (j : ℕ) {z : ℂ}
    (hz : z ∈ trapeziumRegion P (2 * j + 1))
    (hpos : 0 < θ - 2 * Real.pi * P.ε (2 * j + 1) - 2 / ((2 * j + 1 : ℕ) + 1 : ℝ)) :
    Real.tan (θ - 2 * Real.pi * P.ε (2 * j + 1) - 2 / ((2 * j + 1 : ℕ) + 1 : ℝ)) ≤
      ((perturbedIdMap P z).im - z.im) / ((perturbedIdMap P z).re - z.re) := by
  have hz_slit : z ∈ Complex.slitPlane :=
    openCone_subset_slitPlane hθ ((mem_trapeziumRegion_iff).mp hz).1
  have hp_cone : seriesMap P z ∈ openCone θ := seriesMap_mapsTo_openCone hθ P hz_slit
  have hp_re : 0 < (seriesMap P z).re := ((mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp hp_cone).1
  have hp_arg := ((mem_openCone_iff).mp hp_cone).2
  have harg_ge := arg_seriesMap_ge_of_mem_trapezium hθ P hsmall j hz
  set α : ℝ := θ - 2 * Real.pi * P.ε (2 * j + 1) - 2 / ((2 * j + 1 : ℕ) + 1 : ℝ)
  have hα_Ioo : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [harg_ge, hp_arg.2, hθ.2]⟩
  have hp_Ioo : Complex.arg (seriesMap P z) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hp_arg.1, hθ.2], by linarith [hp_arg.2, hθ.2]⟩
  have hstep_im : (perturbedIdMap P z).im - z.im = (seriesMap P z).im := by
    rw [perturbedIdMap_def, Complex.add_im, add_sub_cancel_left]
  have hstep_re : (perturbedIdMap P z).re - z.re = (seriesMap P z).re := by
    rw [perturbedIdMap_def, Complex.add_re, add_sub_cancel_left]
  rw [hstep_im, hstep_re, ← tan_arg_eq_im_div_re hp_re]
  exact Real.strictMonoOn_tan.monotoneOn hα_Ioo hp_Ioo harg_ge

/-- Upper slope-quotient bound (symmetric analogue of `\label{eq:estimate-quotient}`) on
`trapeziumRegion P (2 * j)` (`1 ≤ j`) whenever `-θ + 2 * π * ε_{2j} + 2 / (2j + 1) < 0`. -/
theorem slope_step_le_tan_of_mem_trapezium {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (hsmall : HasSmallArgCond P) {j : ℕ} (hj : 1 ≤ j) {z : ℂ}
    (hz : z ∈ trapeziumRegion P (2 * j))
    (hneg : -θ + 2 * Real.pi * P.ε (2 * j) + 2 / ((2 * j : ℕ) + 1 : ℝ) < 0) :
    ((perturbedIdMap P z).im - z.im) / ((perturbedIdMap P z).re - z.re) ≤
      Real.tan (-θ + 2 * Real.pi * P.ε (2 * j) + 2 / ((2 * j : ℕ) + 1 : ℝ)) := by
  have hz_slit : z ∈ Complex.slitPlane :=
    openCone_subset_slitPlane hθ ((mem_trapeziumRegion_iff).mp hz).1
  have hp_cone : seriesMap P z ∈ openCone θ := seriesMap_mapsTo_openCone hθ P hz_slit
  have hp_re : 0 < (seriesMap P z).re := ((mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp hp_cone).1
  have hp_arg := ((mem_openCone_iff).mp hp_cone).2
  have harg_le := arg_seriesMap_le_of_mem_trapezium hθ P hsmall hj hz
  set β : ℝ := -θ + 2 * Real.pi * P.ε (2 * j) + 2 / ((2 * j : ℕ) + 1 : ℝ)
  have hβ_Ioo : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [harg_le, hp_arg.1, hθ.2], by linarith [Real.pi_pos]⟩
  have hp_Ioo : Complex.arg (seriesMap P z) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hp_arg.1, hθ.2], by linarith [hp_arg.2, hθ.2]⟩
  have hstep_im : (perturbedIdMap P z).im - z.im = (seriesMap P z).im := by
    rw [perturbedIdMap_def, Complex.add_im, add_sub_cancel_left]
  have hstep_re : (perturbedIdMap P z).re - z.re = (seriesMap P z).re := by
    rw [perturbedIdMap_def, Complex.add_re, add_sub_cancel_left]
  rw [hstep_im, hstep_re, ← tan_arg_eq_im_div_re hp_re]
  exact Real.strictMonoOn_tan.monotoneOn hp_Ioo hβ_Ioo harg_le

/-! ### Entry and Exit Indices for the Trapezium Regions -/

/-- For each `k : ℕ`, the orbit `F^[n](γ₀ / 2)` enters `trapeziumRegion P k` at an index `N k`
with `x_{N k} ≤ γ_k + γ₀ / 2`, remains inside for `N k ≤ n < N' k`, and exits at `N' k` with
`γ_k ^ 2 < x_{N' k} ≤ γ_k ^ 2 + γ₀ / 2`; moreover `N'` is strictly increasing. -/
theorem exists_trapezium_entry_exit {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) :
    let z₀ : ℂ := ((P.γ 0 / 2 : ℝ) : ℂ)
    ∃ (N N' : ℕ → ℕ), StrictMono N' ∧ ∀ k,
      N k < N' k ∧
      ((perturbedIdMap P)^[N k] z₀).re ≤ P.γ k + P.γ 0 / 2 ∧
      (∀ n, N k ≤ n → n < N' k → (perturbedIdMap P)^[n] z₀ ∈ trapeziumRegion P k) ∧
      P.γ k ^ 2 < ((perturbedIdMap P)^[N' k] z₀).re ∧
      ((perturbedIdMap P)^[N' k] z₀).re ≤ P.γ k ^ 2 + P.γ 0 / 2 := by
  classical
  intro z₀
  set x : ℕ → ℝ := fun n ↦ ((perturbedIdMap P)^[n] z₀).re
  have hx_mono : StrictMono x := orbit_re_strictMono hθ P
  have hx_tend : Tendsto x atTop atTop := orbit_re_tendsto_atTop hθ P
  have hex_ge : ∀ k, ∃ n, P.γ k ≤ x n := fun k ↦
    (hx_tend.eventually_ge_atTop (P.γ k)).exists
  have hex_gt : ∀ k, ∃ n, P.γ k ^ 2 < x n := fun k ↦
    (hx_tend.eventually_gt_atTop (P.γ k ^ 2)).exists
  let N : ℕ → ℕ := fun k ↦ Nat.find (hex_ge k)
  let N' : ℕ → ℕ := fun k ↦ Nat.find (hex_gt k)
  have hN_spec : ∀ k, P.γ k ≤ x (N k) := fun k ↦ Nat.find_spec (hex_ge k)
  have hN'_spec : ∀ k, P.γ k ^ 2 < x (N' k) := fun k ↦ Nat.find_spec (hex_gt k)
  have hN_pos : ∀ k, 0 < N k := fun k ↦ by
    by_contra h0
    have hNk0 : N k = 0 := by omega
    have hle := hN_spec k
    rw [hNk0] at hle
    have hx0 : x 0 = P.γ 0 / 2 := by dsimp only [x, z₀]; simp
    have hγ0_le : P.γ 0 ≤ P.γ k := P.γ_strictMono.monotone (Nat.zero_le k)
    linarith [P.γ_pos 0]
  have hN_ub : ∀ k, x (N k) ≤ P.γ k + P.γ 0 / 2 := fun k ↦ by
    have hm_lt : N k - 1 < N k := Nat.sub_lt (hN_pos k) Nat.one_pos
    have hprev : x (N k - 1) < P.γ k := lt_of_not_ge (Nat.find_min (hex_ge k) hm_lt)
    have hstep := orbit_re_step_le hθ P (N k - 1)
    have hsucc : N k - 1 + 1 = N k := Nat.sub_add_cancel (hN_pos k)
    change x (N k - 1 + 1) - x (N k - 1) ≤ P.γ 0 / 2 at hstep
    rw [hsucc] at hstep
    linarith
  have hgap : ∀ k, P.γ k + P.γ 0 / 2 < P.γ k ^ 2 := fun k ↦ by
    have hγ_ge2 : 2 ≤ P.γ k := P.γ_ge_two k
    have hγ0_le : P.γ 0 ≤ P.γ k := P.γ_strictMono.monotone (Nat.zero_le k)
    nlinarith [P.γ_pos 0]
  have hN_lt_N' : ∀ k, N k < N' k := fun k ↦ by
    have hx_lt : x (N k) < x (N' k) :=
      lt_trans (lt_of_le_of_lt (hN_ub k) (hgap k)) (hN'_spec k)
    exact hx_mono.lt_iff_lt.mp hx_lt
  have hN'_ub : ∀ k, x (N' k) ≤ P.γ k ^ 2 + P.γ 0 / 2 := fun k ↦ by
    have hpos' : 0 < N' k := lt_trans (hN_pos k) (hN_lt_N' k)
    have hm_lt : N' k - 1 < N' k := Nat.sub_lt hpos' Nat.one_pos
    have hprev : x (N' k - 1) ≤ P.γ k ^ 2 := le_of_not_gt (Nat.find_min (hex_gt k) hm_lt)
    have hstep := orbit_re_step_le hθ P (N' k - 1)
    have hsucc : N' k - 1 + 1 = N' k := Nat.sub_add_cancel hpos'
    change x (N' k - 1 + 1) - x (N' k - 1) ≤ P.γ 0 / 2 at hstep
    rw [hsucc] at hstep
    linarith
  have hN'_mono : StrictMono N' := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h1 : x (N' k) ≤ P.γ k ^ 2 + P.γ 0 / 2 := hN'_ub k
    have h2 : P.γ k ^ 2 < P.γ (k + 1) := P.γ_sq_lt k
    have h3 : P.γ (k + 1) + P.γ 0 / 2 < P.γ (k + 1) ^ 2 := hgap (k + 1)
    have h4 : P.γ (k + 1) ^ 2 < x (N' (k + 1)) := hN'_spec (k + 1)
    exact hx_mono.lt_iff_lt.mp (by linarith)
  refine ⟨N, N', hN'_mono, fun k ↦ ⟨hN_lt_N' k, hN_ub k, ?_, hN'_spec k, hN'_ub k⟩⟩
  intro n hle hlt
  rw [mem_trapeziumRegion_iff]
  refine ⟨orbit_mem_openCone hθ P n, ?_, ?_⟩
  · exact le_trans (hN_spec k) (hx_mono.monotone hle)
  · exact le_of_not_gt (Nat.find_min (hex_gt k) hlt)

/-! ### Telescoping Slope Bounds and Lemma 2.5 -/

private theorem telescope_lower_bound {x y : ℕ → ℝ} {c : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ n, a ≤ n → n < b → c * (x (n + 1) - x n) ≤ y (n + 1) - y n) :
    c * (x b - x a) ≤ y b - y a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (Nat.le_add_right a d) fun n h1 h2 ↦ hstep n h1 (by omega)
    have hs := hstep (a + d) (Nat.le_add_right a d) (by omega)
    have heq : a + (d + 1) = a + d + 1 := by omega
    rw [heq]
    linarith

private theorem telescope_upper_bound {x y : ℕ → ℝ} {c : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ n, a ≤ n → n < b → y (n + 1) - y n ≤ c * (x (n + 1) - x n)) :
    y b - y a ≤ c * (x b - x a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (Nat.le_add_right a d) fun n h1 h2 ↦ hstep n h1 (by omega)
    have hs := hstep (a + d) (Nat.le_add_right a d) (by omega)
    have heq : a + (d + 1) = a + d + 1 := by omega
    rw [heq]
    linarith

private theorem tendsto_inv_gamma {θ : ℝ} (P : SlopeSeriesParams θ)
    {idx : ℕ → ℕ} (hidx : Tendsto idx atTop atTop) :
    Tendsto (fun j ↦ (P.γ (idx j))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (P.γ_tendsto_atTop.comp hidx)

private theorem tendsto_arg_of_tendsto_tan {θ α : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) {z : ℕ → ℂ}
    (hz : ∀ j, z j ∈ openCone θ)
    (htan : Tendsto (fun j ↦ (z j).im / (z j).re) atTop (𝓝 (Real.tan α))) :
    Tendsto (fun j ↦ Complex.arg (z j)) atTop (𝓝 α) := by
  have hcomp : Tendsto (fun j ↦ Real.arctan ((z j).im / (z j).re)) atTop
      (𝓝 (Real.arctan (Real.tan α))) :=
    (Real.continuous_arctan.tendsto _).comp htan
  rw [Real.arctan_tan hα.1 hα.2] at hcomp
  refine hcomp.congr fun j ↦ ?_
  have hj_re : 0 < (z j).re := ((mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp (hz j)).1
  have hj_arg := ((mem_openCone_iff).mp (hz j)).2
  rw [← tan_arg_eq_im_div_re hj_re]
  exact Real.arctan_tan (by linarith [hj_arg.1, hθ.2]) (by linarith [hj_arg.2, hθ.2])

/-- Lemma 2.5: assuming `HasSmallArgCond P` and
starting from `z₀ = γ₀ / 2`, there exist strictly increasing subsequences `nseq` and `mseq` such
that `arg(F^[nseq k](z₀)) → θ` and `arg(F^[mseq k](z₀)) → -θ` as `k → ∞`. -/
theorem exists_subseq_arg_tendsto_pm_theta {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (hsmall : HasSmallArgCond P) :
    let z₀ : ℂ := ((P.γ 0 / 2 : ℝ) : ℂ)
    (∃ nseq : ℕ → ℕ, StrictMono nseq ∧
      Tendsto (fun k ↦ Complex.arg ((perturbedIdMap P)^[nseq k] z₀)) atTop (𝓝 θ)) ∧
    (∃ mseq : ℕ → ℕ, StrictMono mseq ∧
      Tendsto (fun k ↦ Complex.arg ((perturbedIdMap P)^[mseq k] z₀)) atTop (𝓝 (-θ))) := by
  intro z₀
  set z : ℕ → ℂ := fun n ↦ (perturbedIdMap P)^[n] z₀
  set x : ℕ → ℝ := fun n ↦ (z n).re
  set y : ℕ → ℝ := fun n ↦ (z n).im
  obtain ⟨N, N', hN'_mono, hNN'⟩ := exists_trapezium_entry_exit hθ P
  have htan_pos : 0 < Real.tan θ := tan_pos_of_mem_Ioo hθ
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hx_mono : StrictMono x := orbit_re_strictMono hθ P
  constructor
  · -- Positive limit `+θ` along paper-even traps `k = 2 * j + 1`
    let idx : ℕ → ℕ := fun j ↦ 2 * j + 1
    have hidx_mono : StrictMono idx := fun a b hab ↦ by dsimp only [idx]; omega
    have hidx_top : Tendsto idx atTop atTop := hidx_mono.tendsto_atTop
    refine ⟨fun j ↦ N' (idx j), hN'_mono.comp hidx_mono, ?_⟩
    refine tendsto_arg_of_tendsto_tan hθ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      (fun j ↦ orbit_mem_openCone hθ P (N' (idx j))) ?_
    let α : ℕ → ℝ := fun j ↦
      θ - 2 * Real.pi * P.ε (idx j) - 2 / ((idx j : ℕ) + 1 : ℝ)
    have hα_tend : Tendsto α atTop (𝓝 θ) := by
      have hε : Tendsto (fun j ↦ 2 * Real.pi * P.ε (idx j)) atTop (𝓝 0) := by
        simpa using (P.ε_tendsto_zero.comp hidx_top).const_mul (2 * Real.pi)
      have hinv : Tendsto (fun j ↦ 2 / ((idx j : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun j : ℕ ↦ ((idx j : ℕ) + 1 : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hidx_top).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      simpa using (tendsto_const_nhds.sub hε).sub hinv
    have htan_α_tend : Tendsto (fun j ↦ Real.tan (α j)) atTop (𝓝 (Real.tan θ)) :=
      (Real.continuousAt_tan.mpr (by intro h; linarith [hcos_pos])).tendsto.comp hα_tend
    let L : ℕ → ℝ := fun j ↦
      (-(P.γ (idx j) + P.γ 0 / 2) * Real.tan θ +
        (P.γ (idx j) ^ 2 - P.γ (idx j) - P.γ 0 / 2) * Real.tan (α j)) /
        (P.γ (idx j) ^ 2 + P.γ 0 / 2)
    have hinv_γ : Tendsto (fun j ↦ (P.γ (idx j))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_gamma P hidx_top
    have hinv_γ2 : Tendsto (fun j ↦ ((P.γ (idx j))⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using hinv_γ.pow 2
    have hL_tend : Tendsto L atTop (𝓝 (Real.tan θ)) := by
      let num : ℕ → ℝ := fun j ↦
        -((P.γ (idx j))⁻¹ + (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) * Real.tan θ +
          (1 - (P.γ (idx j))⁻¹ - (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) * Real.tan (α j)
      let den : ℕ → ℝ := fun j ↦ 1 + (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2
      have hnum_tend : Tendsto num atTop (𝓝 (Real.tan θ)) := by
        have h1 : Tendsto (fun j ↦ -((P.γ (idx j))⁻¹ +
            (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) * Real.tan θ) atTop (𝓝 0) := by
          simpa using ((hinv_γ.add (hinv_γ2.const_mul (P.γ 0 / 2))).neg).mul_const (Real.tan θ)
        have h2 : Tendsto (fun j ↦ (1 - (P.γ (idx j))⁻¹ -
            (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) * Real.tan (α j)) atTop (𝓝 (Real.tan θ)) := by
          have hc : Tendsto (fun j ↦ 1 - (P.γ (idx j))⁻¹ -
              (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds.sub hinv_γ).sub (hinv_γ2.const_mul (P.γ 0 / 2))
          simpa using hc.mul htan_α_tend
        simpa [num] using h1.add h2
      have hden_tend : Tendsto den atTop (𝓝 1) := by
        simpa [den] using tendsto_const_nhds.add (hinv_γ2.const_mul (P.γ 0 / 2))
      have hdiv_tend : Tendsto (fun j ↦ num j / den j) atTop (𝓝 (Real.tan θ)) := by
        have h := hnum_tend.div hden_tend one_ne_zero
        rw [div_one] at h
        exact h
      refine hdiv_tend.congr fun j ↦ ?_
      have hγ_ne : P.γ (idx j) ≠ 0 := (P.γ_pos (idx j)).ne'
      dsimp only [num, den, L]
      field_simp [hγ_ne]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend tendsto_const_nhds ?_ ?_
    · filter_upwards [hα_tend.eventually (Ioi_mem_nhds hθ.1),
        hα_tend.eventually (Iio_mem_nhds hθ.2),
        hL_tend.eventually (Ioi_mem_nhds htan_pos)] with j hα_pos hα_lt hL_pos
      obtain ⟨hNlt, hNub, htrap, hN'gt, hN'ub⟩ := hNN' (idx j)
      have htan_α_pos : 0 < Real.tan (α j) := tan_pos_of_mem_Ioo ⟨hα_pos, hα_lt⟩
      have htele : Real.tan (α j) * (x (N' (idx j)) - x (N (idx j))) ≤
          y (N' (idx j)) - y (N (idx j)) := by
        refine telescope_lower_bound hNlt.le fun n h1 h2 ↦ ?_
        have hzn : z n ∈ trapeziumRegion P (2 * j + 1) := htrap n h1 h2
        have hq := slope_step_ge_tan_of_mem_trapezium hθ P hsmall j hzn hα_pos
        have hdx : 0 < x (n + 1) - x n := sub_pos.mpr (hx_mono (Nat.lt_succ_self n))
        have hstep_re : (perturbedIdMap P (z n)).re - (z n).re = x (n + 1) - x n := by
          dsimp only [x, z]; rw [Function.iterate_succ_apply']
        have hstep_im : (perturbedIdMap P (z n)).im - (z n).im = y (n + 1) - y n := by
          dsimp only [y, z]; rw [Function.iterate_succ_apply']
        rw [hstep_im, hstep_re] at hq
        exact (le_div_iff₀ hdx).mp hq
      have hyN_lb : -(P.γ (idx j) + P.γ 0 / 2) * Real.tan θ ≤ y (N (idx j)) := by
        have hcone := (mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp
          (orbit_mem_openCone hθ P (N (idx j)))
        have hy_gt : -(x (N (idx j)) * Real.tan θ) < y (N (idx j)) := (abs_lt.mp hcone.2).1
        have hmul : x (N (idx j)) * Real.tan θ ≤ (P.γ (idx j) + P.γ 0 / 2) * Real.tan θ :=
          mul_le_mul_of_nonneg_right hNub htan_pos.le
        linarith
      have hdx_lb : P.γ (idx j) ^ 2 - P.γ (idx j) - P.γ 0 / 2 ≤
          x (N' (idx j)) - x (N (idx j)) := by linarith
      set Numer : ℝ := -(P.γ (idx j) + P.γ 0 / 2) * Real.tan θ +
        (P.γ (idx j) ^ 2 - P.γ (idx j) - P.γ 0 / 2) * Real.tan (α j)
      have hyN'_lb : Numer ≤ y (N' (idx j)) := by
        have hmul := mul_le_mul_of_nonneg_left hdx_lb htan_α_pos.le
        dsimp only [Numer]
        linarith
      have hDen_pos : 0 < P.γ (idx j) ^ 2 + P.γ 0 / 2 := by positivity [P.γ_pos (idx j), P.γ_pos 0]
      have hNumer_pos : 0 < Numer := (div_pos_iff_of_pos_right hDen_pos).mp hL_pos
      have hxN'_pos : 0 < x (N' (idx j)) :=
        ((mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp
          (orbit_mem_openCone hθ P (N' (idx j)))).1
      calc L j = Numer / (P.γ (idx j) ^ 2 + P.γ 0 / 2) := rfl
        _ ≤ Numer / x (N' (idx j)) :=
            div_le_div_of_nonneg_left hNumer_pos.le hxN'_pos hN'ub
        _ ≤ y (N' (idx j)) / x (N' (idx j)) :=
            div_le_div_of_nonneg_right hyN'_lb hxN'_pos.le
    · refine Eventually.of_forall fun j ↦ ?_
      have hcone := (mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp
        (orbit_mem_openCone hθ P (N' (idx j)))
      have hy_ub : (z (N' (idx j))).im ≤ (z (N' (idx j))).re * Real.tan θ :=
        (abs_lt.mp hcone.2).2.le
      rw [mul_comm] at hy_ub
      exact (div_le_iff₀ hcone.1).mpr hy_ub
  · -- Negative limit `-θ` along paper-odd traps `k = 2 * (j + 1)`
    let idx : ℕ → ℕ := fun j ↦ 2 * (j + 1)
    have hidx_mono : StrictMono idx := fun a b hab ↦ by dsimp only [idx]; omega
    have hidx_top : Tendsto idx atTop atTop := hidx_mono.tendsto_atTop
    refine ⟨fun j ↦ N' (idx j), hN'_mono.comp hidx_mono, ?_⟩
    refine tendsto_arg_of_tendsto_tan hθ ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩
      (fun j ↦ orbit_mem_openCone hθ P (N' (idx j))) ?_
    let β : ℕ → ℝ := fun j ↦
      -θ + 2 * Real.pi * P.ε (idx j) + 2 / ((idx j : ℕ) + 1 : ℝ)
    have hβ_tend : Tendsto β atTop (𝓝 (-θ)) := by
      have hε : Tendsto (fun j ↦ 2 * Real.pi * P.ε (idx j)) atTop (𝓝 0) := by
        simpa using (P.ε_tendsto_zero.comp hidx_top).const_mul (2 * Real.pi)
      have hinv : Tendsto (fun j ↦ 2 / ((idx j : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun j : ℕ ↦ ((idx j : ℕ) + 1 : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hidx_top).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      simpa using (tendsto_const_nhds.add hε).add hinv
    have htan_β_tend : Tendsto (fun j ↦ Real.tan (β j)) atTop (𝓝 (Real.tan (-θ))) := by
      have hcos_neg : Real.cos (-θ) ≠ 0 := by rw [Real.cos_neg]; linarith
      exact (Real.continuousAt_tan.mpr hcos_neg).tendsto.comp hβ_tend
    let U : ℕ → ℝ := fun j ↦
      ((P.γ (idx j) + P.γ 0 / 2) * Real.tan θ +
        (P.γ (idx j) ^ 2 - P.γ (idx j) - P.γ 0 / 2) * Real.tan (β j)) /
        (P.γ (idx j) ^ 2 + P.γ 0 / 2)
    have hinv_γ : Tendsto (fun j ↦ (P.γ (idx j))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_gamma P hidx_top
    have hinv_γ2 : Tendsto (fun j ↦ ((P.γ (idx j))⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using hinv_γ.pow 2
    have hU_tend : Tendsto U atTop (𝓝 (Real.tan (-θ))) := by
      let num : ℕ → ℝ := fun j ↦
        ((P.γ (idx j))⁻¹ + (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) * Real.tan θ +
          (1 - (P.γ (idx j))⁻¹ - (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) * Real.tan (β j)
      let den : ℕ → ℝ := fun j ↦ 1 + (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2
      have hnum_tend : Tendsto num atTop (𝓝 (Real.tan (-θ))) := by
        have h1 : Tendsto (fun j ↦ ((P.γ (idx j))⁻¹ +
            (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) * Real.tan θ) atTop (𝓝 0) := by
          simpa using (hinv_γ.add (hinv_γ2.const_mul (P.γ 0 / 2))).mul_const (Real.tan θ)
        have h2 : Tendsto (fun j ↦ (1 - (P.γ (idx j))⁻¹ -
            (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) * Real.tan (β j)) atTop
            (𝓝 (Real.tan (-θ))) := by
          have hc : Tendsto (fun j ↦ 1 - (P.γ (idx j))⁻¹ -
              (P.γ 0 / 2) * ((P.γ (idx j))⁻¹) ^ 2) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds.sub hinv_γ).sub (hinv_γ2.const_mul (P.γ 0 / 2))
          simpa using hc.mul htan_β_tend
        simpa [num] using h1.add h2
      have hden_tend : Tendsto den atTop (𝓝 1) := by
        simpa [den] using tendsto_const_nhds.add (hinv_γ2.const_mul (P.γ 0 / 2))
      have hdiv_tend : Tendsto (fun j ↦ num j / den j) atTop (𝓝 (Real.tan (-θ))) := by
        have h := hnum_tend.div hden_tend one_ne_zero
        rw [div_one] at h
        exact h
      refine hdiv_tend.congr fun j ↦ ?_
      have hγ_ne : P.γ (idx j) ≠ 0 := (P.γ_pos (idx j)).ne'
      dsimp only [num, den, U]
      field_simp [hγ_ne]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_tend ?_ ?_
    · refine Eventually.of_forall fun j ↦ ?_
      have hcone := (mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp
        (orbit_mem_openCone hθ P (N' (idx j)))
      rw [Real.tan_neg, le_div_iff₀ hcone.1]
      linarith [(abs_lt.mp hcone.2).1]
    · have htan_neg_lt : Real.tan (-θ) < 0 := by rw [Real.tan_neg]; linarith
      filter_upwards [hβ_tend.eventually (Iio_mem_nhds (neg_lt_zero.mpr hθ.1)),
        hβ_tend.eventually (Ioi_mem_nhds (by linarith [hθ.2] : -(Real.pi / 2) < -θ)),
        hU_tend.eventually (Iio_mem_nhds htan_neg_lt)] with j hβ_neg hβ_gt hU_neg
      obtain ⟨hNlt, hNub, htrap, hN'gt, hN'ub⟩ := hNN' (idx j)
      have htan_β_neg : Real.tan (β j) < 0 := by
        have hpos : 0 < Real.tan (-β j) := tan_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.tan_neg] at hpos
        linarith
      have htele : y (N' (idx j)) - y (N (idx j)) ≤
          Real.tan (β j) * (x (N' (idx j)) - x (N (idx j))) := by
        refine telescope_upper_bound hNlt.le fun n h1 h2 ↦ ?_
        have hzn : z n ∈ trapeziumRegion P (2 * (j + 1)) := htrap n h1 h2
        have hq := slope_step_le_tan_of_mem_trapezium hθ P hsmall (Nat.succ_pos j) hzn hβ_neg
        have hdx : 0 < x (n + 1) - x n := sub_pos.mpr (hx_mono (Nat.lt_succ_self n))
        have hstep_re : (perturbedIdMap P (z n)).re - (z n).re = x (n + 1) - x n := by
          dsimp only [x, z]; rw [Function.iterate_succ_apply']
        have hstep_im : (perturbedIdMap P (z n)).im - (z n).im = y (n + 1) - y n := by
          dsimp only [y, z]; rw [Function.iterate_succ_apply']
        rw [hstep_im, hstep_re] at hq
        have := (div_le_iff₀ hdx).mp hq
        linarith
      have hyN_ub : y (N (idx j)) ≤ (P.γ (idx j) + P.γ 0 / 2) * Real.tan θ := by
        have hcone := (mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp
          (orbit_mem_openCone hθ P (N (idx j)))
        have hy_lt : y (N (idx j)) < x (N (idx j)) * Real.tan θ := (abs_lt.mp hcone.2).2
        have hmul : x (N (idx j)) * Real.tan θ ≤ (P.γ (idx j) + P.γ 0 / 2) * Real.tan θ :=
          mul_le_mul_of_nonneg_right hNub htan_pos.le
        linarith
      have hdx_lb : P.γ (idx j) ^ 2 - P.γ (idx j) - P.γ 0 / 2 ≤
          x (N' (idx j)) - x (N (idx j)) := by linarith
      set Numer : ℝ := (P.γ (idx j) + P.γ 0 / 2) * Real.tan θ +
        (P.γ (idx j) ^ 2 - P.γ (idx j) - P.γ 0 / 2) * Real.tan (β j)
      have hyN'_ub : y (N' (idx j)) ≤ Numer := by
        have hmul : Real.tan (β j) * (x (N' (idx j)) - x (N (idx j))) ≤
            Real.tan (β j) * (P.γ (idx j) ^ 2 - P.γ (idx j) - P.γ 0 / 2) :=
          mul_le_mul_of_nonpos_left hdx_lb htan_β_neg.le
        dsimp only [Numer]
        linarith
      have hDen_pos : 0 < P.γ (idx j) ^ 2 + P.γ 0 / 2 := by positivity [P.γ_pos (idx j), P.γ_pos 0]
      have hNumer_neg : Numer < 0 := (div_neg_iff.mp hU_neg).resolve_left (by
        rintro ⟨_, h⟩; linarith) |>.1
      have hxN'_pos : 0 < x (N' (idx j)) :=
        ((mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp
          (orbit_mem_openCone hθ P (N' (idx j)))).1
      calc y (N' (idx j)) / x (N' (idx j)) ≤ Numer / x (N' (idx j)) :=
            div_le_div_of_nonneg_right hyN'_ub hxN'_pos.le
        _ ≤ Numer / (P.γ (idx j) ^ 2 + P.γ 0 / 2) := by
            have hneg_le : (-Numer) / (P.γ (idx j) ^ 2 + P.γ 0 / 2) ≤
                (-Numer) / x (N' (idx j)) :=
              div_le_div_of_nonneg_left (by linarith) hxN'_pos hN'ub
            simp only [neg_div] at hneg_le
            linarith
        _ = U j := rfl

end Papers.arxiv_2411_11975

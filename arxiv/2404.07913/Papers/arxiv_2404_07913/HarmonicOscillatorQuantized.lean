module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07913.HarmonicOscillator2D
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Controlled Harmonic Oscillator: Quantized Horizons and Infinite-Horizon Limit

Formalization of Theorem 6 and Appendix A (`L1.tex:642-655, 942-995`) of Andrei Agrachev and
Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`.

## Main declarations

- `Papers.«arxiv-2404.07913».oscillatorQuantizedDelta`,
  `Papers.«arxiv-2404.07913».oscillatorQuantizedSign`,
  `Papers.«arxiv-2404.07913».oscillatorQuantizedPhase`,
  `Papers.«arxiv-2404.07913».oscillatorQuantizedHorizon`,
  `Papers.«arxiv-2404.07913».oscillatorQuantizedControl`:
  explicit $k$-pulse optimal trajectory parameters and bang-off-bang control.
- `Papers.«arxiv-2404.07913».oscillator_quantized_optimal`,
  `Papers.«arxiv-2404.07913».oscillator_quantized_cost_tendsto`,
  `Papers.«arxiv-2404.07913».oscillator_optCostInf_eq`,
  `Papers.«arxiv-2404.07913».oscillator_quantized_trajectory_tendsto`:
  Theorem 6 and Appendix A (`L1.tex:642-647, 946-995`).

## Source correspondence

Formalizes lines 642–655 and 942–995 (Theorem 6 and Appendix A) of
`L1.tex`.

## Formalization notes

See `README.md#formalization-notes` for the circle-center coordinate note at `L1.tex:643`.
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise Topology

namespace Papers.arxiv_2404_07913

/-! ### Private 2D Euclidean, Interval Integral, and Oscillator Trajectory Helpers -/

section Helpers

private lemma norm_euclid1 (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private def euclid1 (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ s)
private def euclid2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
@[simp] private lemma euclid2_apply0 (a b : ℝ) : (euclid2 a b).ofLp 0 = a := rfl
@[simp] private lemma euclid2_apply1 (a b : ℝ) : (euclid2 a b).ofLp 1 = b := rfl

private lemma euclid2_eq_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    x = y ↔ x.ofLp 0 = y.ofLp 0 ∧ x.ofLp 1 = y.ofLp 1 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
   fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma euclid2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]

private lemma aestronglyMeasurable_euclid1_of_real {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t ↦ euclid1 (f t)) μ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)).comp_aestronglyMeasurable hf

private lemma intervalIntegral_euclid2_apply {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    (∫ τ in a..b, f τ).ofLp i = ∫ τ in a..b, (f τ).ofLp i := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous }
  exact (L.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_coord0 {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : IsAdmissibleControl T u) :
    IntervalIntegrable (fun τ ↦ (u τ).ofLp 0) volume 0 T := by
  have hL : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine (IntegrableOn.of_bound measure_Icc_lt_top (hL.comp_aestronglyMeasurable hu.1) 1
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)).mono_set Ioc_subset_Icc_self
  simpa [norm_euclid1] using hu.2 t ht

private lemma intervalIntegrable_continuous_mul_coord0 (T a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) {g : ℝ → ℝ} (hg : Continuous g) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) :
    IntervalIntegrable (fun τ ↦ g τ * (u τ).ofLp 0) volume a b := by
  have hL : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  have haes : AEStronglyMeasurable (fun τ ↦ g τ * (u τ).ofLp 0) (volume.restrict (Icc a b)) :=
    hg.aestronglyMeasurable.mul ((hL.comp_aestronglyMeasurable hu.1).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).image (continuous_norm.comp hg)).bddAbove
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (IntegrableOn.of_bound measure_Icc_lt_top haes (max C 0)
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)).mono_set Ioc_subset_Icc_self
  calc ‖g τ * (u τ).ofLp 0‖ = |g τ| * |(u τ).ofLp 0| := by simp [Real.norm_eq_abs]
    _ ≤ max C 0 * 1 := by
        gcongr
        · exact (hC ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
        · simpa [norm_euclid1] using hu.2 τ (Icc_subset_Icc ha hb hτ)
    _ = max C 0 := mul_one _

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ τ ∈ Ioo a b, f τ = g τ) : (∫ τ in a..b, f τ) = ∫ τ in a..b, g τ := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ τ ∂volume, τ ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hne] with τ hτb hτI
  rw [Set.uIoc_of_le hab] at hτI
  exact hfg τ ⟨hτI.1, lt_of_le_of_ne hτI.2 hτb⟩

private lemma intervalIntegral_split2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c : ℝ} (hf : IntervalIntegrable f volume a c)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ τ in a..c, f τ) = (∫ τ in a..b, f τ) + ∫ τ in b..c, f τ :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (le_trans hab hbc)]; exact Icc_subset_Icc_right hbc))
    (hf.mono_set (by
      rw [Set.uIcc_of_le hbc, Set.uIcc_of_le (le_trans hab hbc)]
      exact Icc_subset_Icc_left hab))).symm

private lemma intervalIntegral_split3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c d : ℝ} (hf : IntervalIntegrable f volume a d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ τ in a..d, f τ) = (∫ τ in a..b, f τ) + (∫ τ in b..c, f τ) + ∫ τ in c..d, f τ := by
  have hbd : b ≤ d := le_trans hbc hcd
  rw [intervalIntegral_split2 hf hab hbd, intervalIntegral_split2 (hf.mono_set (by
    rw [Set.uIcc_of_le hbd, Set.uIcc_of_le (le_trans hab hbd)]
    exact Icc_subset_Icc_left hab)) hbc hcd, add_assoc]

/-- Extending an admissible finite-horizon control steering `x₀` to `0` at time `T` by `0` on
`(T, ∞)` yields an infinite-horizon admissible control with `x(t) → 0` and equal $L^1$ cost. -/
theorem isAdmissibleControl_extend_zero_inf {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) (hx : stateTrajectory A B x₀ u T = 0) :
    IsAdmissibleControlInf (extendControlByZero T u) ∧
      Tendsto (stateTrajectory A B x₀ (extendControlByZero T u)) atTop (𝓝 0) ∧
      costInf (extendControlByZero T u) = costFinite T u := by
  have hmeas_Ici : AEStronglyMeasurable (extendControlByZero T u) (volume.restrict (Ici 0)) := by
    have heq : extendControlByZero T u = (Iic T).indicator u := by
      ext t i; by_cases ht : t ≤ T <;> simp [extendControlByZero, ht]
    rw [heq, aestronglyMeasurable_indicator_iff measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ici]; exact hu.1
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖extendControlByZero T u t‖ ≤ 1 := fun t ht ↦ by
    by_cases htT : t ≤ T
    · rw [extendControlByZero_of_le htT]; exact hu.2 t ⟨ht, htT⟩
    · rw [extendControlByZero_of_gt (not_le.mp htT)]; simp
  have hint_Ici : IntegrableOn (extendControlByZero T u) (Ici 0) := by
    rw [← Icc_union_Ioi_eq_Ici hT]
    exact IntegrableOn.union
      (IntegrableOn.of_bound measure_Icc_lt_top
        (hmeas_Ici.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)) 1
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hbound t ht.1))
      ((integrableOn_zero (μ := volume) (s := Ioi T)).congr_fun
        (fun t ht ↦ (extendControlByZero_of_gt ht u).symm) measurableSet_Ioi)
  have hx_zero : ∀ t ≥ T, stateTrajectory A B x₀ (extendControlByZero T u) t = 0 := by
    intro t ht
    have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) (le_trans hT ht)
      (hu.extendControlByZero (T' := t))
    rw [stateTrajectory_eq_zero_iff] at hx ⊢
    rw [intervalIntegral_split2 hint hT ht,
      intervalIntegral.integral_congr (g := fun τ ↦ (matCLM (exp ((-τ) • A) * B)) (u τ))
        fun τ hτ ↦ by rw [Set.uIcc_of_le hT] at hτ; rw [extendControlByZero_of_le hτ.2]]
    have hright : (∫ τ in T..t, (matCLM (exp ((-τ) • A) * B)) (extendControlByZero T u τ)) = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
        rw [extendControlByZero_of_gt hτ.1, map_zero]
    rw [hright, add_zero, hx]
  have hcost : costInf (extendControlByZero T u) = costFinite T u := by
    have hdisj : Disjoint (Icc (0 : ℝ) T) (Ioi T) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [costInf_def, ← Icc_union_Ioi_eq_Ici hT, setIntegral_union hdisj measurableSet_Ioi
      (IntegrableOn.mono_set hint_Ici.norm Icc_subset_Ici_self)
      (IntegrableOn.mono_set hint_Ici.norm (Ioi_subset_Ici hT))]
    have h1 : (∫ t in Icc 0 T, ‖extendControlByZero T u t‖) = costFinite T u := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, costFinite_def,
        intervalIntegral.integral_of_le hT]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [extendControlByZero_of_le ht.2]
    have h2 : (∫ t in Ioi T, ‖extendControlByZero T u t‖) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        rw [extendControlByZero_of_gt ht, norm_zero]
    rw [h1, h2, add_zero]
  exact ⟨⟨hint_Ici, hbound⟩, tendsto_atTop_of_eventually_const (i₀ := T) hx_zero, hcost⟩

private noncomputable def oscillatorRotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else Real.sin θ)
    else (if j = 0 then -Real.sin θ else Real.cos θ)

private lemma oscillatorRotMat_zero : oscillatorRotMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [oscillatorRotMat]

private lemma exp_smul_oscillatorA (t : ℝ) :
    exp (t • oscillatorA) = oscillatorRotMat t := by
  let entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hexp_entry : ∀ (i j : Fin 2) (u : ℝ),
      HasDerivAt (fun r : ℝ ↦ exp (r • oscillatorA) i j)
        ((exp (u • oscillatorA) * oscillatorA) i j) u := fun i j u ↦
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const oscillatorA u)
  have hrot_entry : ∀ (i j : Fin 2) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ oscillatorRotMat r i j)
        ((oscillatorA * oscillatorRotMat s) i j) s := by
    intro i j s; fin_cases i <;> fin_cases j
    · simpa [oscillatorRotMat, Matrix.mul_apply] using (Real.hasDerivAt_cos s)
    · simpa [oscillatorRotMat, Matrix.mul_apply] using (Real.hasDerivAt_sin s)
    · simpa [oscillatorRotMat, Matrix.mul_apply, Pi.neg_def] using (Real.hasDerivAt_sin s).neg
    · simpa [oscillatorRotMat, Matrix.mul_apply] using (Real.hasDerivAt_cos s)
  ext i j
  let g : ℝ → ℝ := fun s ↦
    exp ((t - s) • oscillatorA) i 0 * oscillatorRotMat s 0 j +
      exp ((t - s) • oscillatorA) i 1 * oscillatorRotMat s 1 j
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hsum := ((HasDerivAt.scomp s (hexp_entry i 0 (t - s))
      ((hasDerivAt_id' s).const_sub t)).mul (hrot_entry 0 j s)).add
      ((HasDerivAt.scomp s (hexp_entry i 1 (t - s))
      ((hasDerivAt_id' s).const_sub t)).mul (hrot_entry 1 j s))
    dsimp only [Function.comp_def] at hsum
    have hzero :
        (-1 : ℝ) • (exp ((t - s) • oscillatorA) * oscillatorA) i 0 * oscillatorRotMat s 0 j +
          exp ((t - s) • oscillatorA) i 0 * (oscillatorA * oscillatorRotMat s) 0 j +
        ((-1 : ℝ) • (exp ((t - s) • oscillatorA) * oscillatorA) i 1 * oscillatorRotMat s 1 j +
          exp ((t - s) • oscillatorA) i 1 * (oscillatorA * oscillatorRotMat s) 1 j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    rwa [hzero] at hsum
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t 0
  have hgt : g t = oscillatorRotMat t i j := by fin_cases i <;> fin_cases j <;> simp [g]
  have hg0 : g 0 = exp (t • oscillatorA) i j := by
    fin_cases i <;> fin_cases j <;> simp [g, oscillatorRotMat_zero]
  linarith [hconst]

/-- Coordinate action of the harmonic oscillator matrix exponential $\exp(t A)$. -/
theorem oscillator_exp_smul_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (matCLM (exp (t • oscillatorA)) y).ofLp 0 = Real.cos t * y.ofLp 0 + Real.sin t * y.ofLp 1 ∧
      (matCLM (exp (t • oscillatorA)) y).ofLp 1 =
        -Real.sin t * y.ofLp 0 + Real.cos t * y.ofLp 1 := by
  rw [matCLM_apply, exp_smul_oscillatorA]
  simp [oscillatorRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Evaluation of $\exp(-\tau A) B w$ for the 2D harmonic oscillator. -/
theorem oscillator_exp_mul_B (τ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    matCLM (exp ((-τ) • oscillatorA) * oscillatorB) w =
      WithLp.toLp 2 ![-Real.sin τ * w.ofLp 0, Real.cos τ * w.ofLp 0] := by
  ext i; rw [matCLM_apply, exp_smul_oscillatorA]
  fin_cases i <;> simp [oscillatorRotMat, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Explicit coordinate formulas for the 2D harmonic oscillator trajectory `x(t; x₀, u)`. -/
theorem oscillator_stateTrajectory_coord {T : ℝ} (_hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (stateTrajectory oscillatorA oscillatorB x₀ u t).ofLp 0 =
        Real.cos t * (x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0) +
          Real.sin t * (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0) ∧
      (stateTrajectory oscillatorA oscillatorB x₀ u t).ofLp 1 =
        -Real.sin t * (x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0) +
          Real.cos t * (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t, Real.cos τ * (u τ).ofLp 0) := by
  have hint := intervalIntegrable_exp_mul_control (A := oscillatorA) (B := oscillatorB) ht0
    (hu.mono_horizon htT)
  have hi0 := intervalIntegral_euclid2_apply hint 0
  have hi1 := intervalIntegral_euclid2_apply hint 1
  simp only [oscillator_exp_mul_B, Matrix.cons_val_zero, Matrix.cons_val_one] at hi0 hi1
  have hsin_int : (∫ τ in (0 : ℝ)..t, -Real.sin τ * (u τ).ofLp 0) =
      -∫ τ in (0 : ℝ)..t, Real.sin τ * (u τ).ofLp 0 := by
    simp only [neg_mul, intervalIntegral.integral_neg]
  rw [stateTrajectory_def, (oscillator_exp_smul_apply t _).1, (oscillator_exp_smul_apply t _).2]
  simp only [WithLp.ofLp_add, Pi.add_apply, oscillator_exp_mul_B, hi0, hi1, hsin_int]
  exact ⟨by ring, by ring⟩

private lemma oscillator_stateTrajectory_eq_zero_iff {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsAdmissibleControl T u) :
    stateTrajectory oscillatorA oscillatorB x₀ u T = 0 ↔
      ∫ τ in (0 : ℝ)..T, Real.sin τ * (u τ).ofLp 0 = x₀.ofLp 0 ∧
        ∫ τ in (0 : ℝ)..T, Real.cos τ * (u τ).ofLp 0 = -x₀.ofLp 1 := by
  rw [euclid2_eq_iff]
  have hc := oscillator_stateTrajectory_coord (t := T) hT x₀ hu hT le_rfl
  simp only [WithLp.ofLp_zero, Pi.zero_apply, hc.1, hc.2]
  set A₀ := x₀.ofLp 0 - ∫ τ in (0 : ℝ)..T, Real.sin τ * (u τ).ofLp 0
  set B₀ := x₀.ofLp 1 + ∫ τ in (0 : ℝ)..T, Real.cos τ * (u τ).ofLp 0
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hid := Real.sin_sq_add_cos_sq T
    have hA : A₀ = 0 := by linear_combination Real.cos T * h0 - Real.sin T * h1 - A₀ * hid
    have hB : B₀ = 0 := by linear_combination Real.sin T * h0 + Real.cos T * h1 - B₀ * hid
    exact ⟨by linarith, by linarith⟩
  · have hA : A₀ = 0 := by dsimp [A₀]; linarith
    have hB : B₀ = 0 := by dsimp [B₀]; linarith
    rw [hA, hB]; exact ⟨by ring, by ring⟩

end Helpers

section HarmonicOscillatorQuantized

/-- Active pulse duration $\delta(k) = \arccos(1 - \|x_0\|^2 / (2 k^2))$ in Appendix A
(`L1.tex:980`). -/
@[expose] noncomputable def oscillatorQuantizedDelta (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  Real.arccos (1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2))

/-- Definitional unfolding of `oscillatorQuantizedDelta`. -/
theorem oscillatorQuantizedDelta_def (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    oscillatorQuantizedDelta x₀ k = Real.arccos (1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2)) := rfl

/-- Sign parameter $\varepsilon \in \{-1, 1\}$ for the $k$-pulse optimal trajectory. -/
@[expose] noncomputable def oscillatorQuantizedSign (x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ x₀.ofLp 0 then 1 else -1

/-- Definitional unfolding of `oscillatorQuantizedSign`. -/
theorem oscillatorQuantizedSign_def (x₀ : EuclideanSpace ℝ (Fin 2)) :
    oscillatorQuantizedSign x₀ = if 0 ≤ x₀.ofLp 0 then 1 else -1 := rfl

/-- Phase shift $t_0(k) \in [-\delta(k)/2, \pi - \delta(k)/2]$ aligning the $k$-pulse trajectory
with $x_0$. -/
@[expose] noncomputable def oscillatorQuantizedPhase (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  (if 0 ≤ x₀.ofLp 0 then Real.arccos (-x₀.ofLp 1 / ‖x₀‖) else Real.arccos (x₀.ofLp 1 / ‖x₀‖)) -
    oscillatorQuantizedDelta x₀ k / 2

/-- Definitional unfolding of `oscillatorQuantizedPhase`. -/
theorem oscillatorQuantizedPhase_def (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    oscillatorQuantizedPhase x₀ k =
      (if 0 ≤ x₀.ofLp 0 then Real.arccos (-x₀.ofLp 1 / ‖x₀‖) else Real.arccos (x₀.ofLp 1 / ‖x₀‖)) -
        oscillatorQuantizedDelta x₀ k / 2 := rfl

/-- Quantized finite horizon $T(k) \in [(k - 1)\pi, k\pi]$ in Theorem 6 (`L1.tex:643`). -/
@[expose] noncomputable def oscillatorQuantizedHorizon (x₀ : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) : ℝ :=
  if 0 ≤ oscillatorQuantizedPhase x₀ k ∧
      oscillatorQuantizedPhase x₀ k ≤ Real.pi - oscillatorQuantizedDelta x₀ k then
    oscillatorQuantizedPhase x₀ k + ((k : ℝ) - 1) * Real.pi + oscillatorQuantizedDelta x₀ k
  else (k : ℝ) * Real.pi

/-- Definitional unfolding of `oscillatorQuantizedHorizon`. -/
theorem oscillatorQuantizedHorizon_def (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    oscillatorQuantizedHorizon x₀ k =
      if 0 ≤ oscillatorQuantizedPhase x₀ k ∧
          oscillatorQuantizedPhase x₀ k ≤ Real.pi - oscillatorQuantizedDelta x₀ k then
        oscillatorQuantizedPhase x₀ k + ((k : ℝ) - 1) * Real.pi + oscillatorQuantizedDelta x₀ k
      else (k : ℝ) * Real.pi := rfl

/-- $k$-pulse bang-off-bang optimal control $u_k$ for the harmonic oscillator
(`L1.tex:948-984`). -/
@[expose] noncomputable def oscillatorQuantizedControl (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  let t₀ := oscillatorQuantizedPhase x₀ k
  let δ := oscillatorQuantizedDelta x₀ k
  let ε := oscillatorQuantizedSign x₀
  let m : ℤ := ⌊(t - t₀) / Real.pi⌋
  WithLp.toLp 2
    (fun _ : Fin 1 ↦ if t - t₀ - (m : ℝ) * Real.pi < δ then (-1 : ℝ) ^ m * ε else 0)

/-- Definitional unfolding of `oscillatorQuantizedControl`. -/
theorem oscillatorQuantizedControl_def (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (t : ℝ) :
    oscillatorQuantizedControl x₀ k t =
      let t₀ := oscillatorQuantizedPhase x₀ k
      let δ := oscillatorQuantizedDelta x₀ k
      let ε := oscillatorQuantizedSign x₀
      let m : ℤ := ⌊(t - t₀) / Real.pi⌋
      WithLp.toLp 2
        (fun _ : Fin 1 ↦ if t - t₀ - (m : ℝ) * Real.pi < δ then (-1 : ℝ) ^ m * ε else 0) :=
  rfl

/-- Scalar periodic bang-off-bang waveform of pulse width `δ`, phase `t₀`, and sign `ε`. -/
@[expose] noncomputable def uPer (t₀ δ ε t : ℝ) : ℝ :=
  let m : ℤ := ⌊(t - t₀) / Real.pi⌋
  if t - t₀ - (m : ℝ) * Real.pi < δ then (-1 : ℝ) ^ m * ε else 0

/-- Definitional unfolding of `uPer`. -/
theorem uPer_def (t₀ δ ε t : ℝ) :
    uPer t₀ δ ε t =
      let m : ℤ := ⌊(t - t₀) / Real.pi⌋
      if t - t₀ - (m : ℝ) * Real.pi < δ then (-1 : ℝ) ^ m * ε else 0 :=
  rfl

/-- Evaluation of the single coordinate of `oscillatorQuantizedControl` in terms of `uPer`. -/
theorem oscillatorQuantizedControl_apply0 (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (t : ℝ) :
    (oscillatorQuantizedControl x₀ k t).ofLp 0 =
      uPer (oscillatorQuantizedPhase x₀ k) (oscillatorQuantizedDelta x₀ k)
        (oscillatorQuantizedSign x₀) t :=
  rfl

/-- Borel measurability of the periodic bang-off-bang waveform `uPer t₀ δ ε`. -/
theorem uPer_measurable (t₀ δ ε : ℝ) : Measurable (uPer t₀ δ ε) := by
  have hm : Measurable fun t : ℝ ↦ ⌊(t - t₀) / Real.pi⌋ := by
    refine measurable_to_countable' fun m ↦ ?_
    have heq : ((fun t : ℝ ↦ ⌊(t - t₀) / Real.pi⌋) ⁻¹' {m}) =
        Set.Ico (t₀ + (m : ℝ) * Real.pi) (t₀ + ((m : ℝ) + 1) * Real.pi) := by
      ext t; simp only [mem_preimage, mem_singleton_iff, Int.floor_eq_iff, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [(le_div_iff₀ Real.pi_pos).mp h1],
          by linarith [(div_lt_iff₀ Real.pi_pos).mp h2]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith),
          (div_lt_iff₀ Real.pi_pos).mpr (by linarith)⟩⟩
    rw [heq]; exact measurableSet_Ico
  have hcast : Measurable fun t : ℝ ↦ (⌊(t - t₀) / Real.pi⌋ : ℝ) :=
    (measurable_of_countable (fun m : ℤ ↦ (m : ℝ))).comp hm
  have hcond : MeasurableSet {t : ℝ | t - t₀ - (⌊(t - t₀) / Real.pi⌋ : ℝ) * Real.pi < δ} :=
    measurableSet_lt
      ((measurable_id.sub measurable_const).sub (hcast.mul measurable_const)) measurable_const
  exact Measurable.ite hcond
    ((measurable_of_countable (fun m : ℤ ↦ (-1 : ℝ) ^ m * ε)).comp hm) measurable_const

/-- Pointwise amplitude bound `|uPer t₀ δ ε t| ≤ 1` whenever `|ε| ≤ 1`. -/
theorem uPer_abs_le_one {t₀ δ ε : ℝ} (hε : |ε| ≤ 1) (t : ℝ) : |uPer t₀ δ ε t| ≤ 1 := by
  dsimp [uPer]; split_ifs
  · rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]; exact hε
  · simp

/-- Interval integrability of `sin τ * uPer`, `cos τ * uPer`, and `|uPer|` on any `a..b`. -/
theorem uPer_intervalIntegrable (t₀ δ ε a b : ℝ) :
    IntervalIntegrable (fun τ ↦ Real.sin τ * uPer t₀ δ ε τ) volume a b ∧
    IntervalIntegrable (fun τ ↦ Real.cos τ * uPer t₀ δ ε τ) volume a b ∧
    IntervalIntegrable (fun τ ↦ |uPer t₀ δ ε τ|) volume a b := by
  have hu_le : ∀ τ : ℝ, |uPer t₀ δ ε τ| ≤ |ε| := fun τ ↦ by
    dsimp [uPer]; split_ifs
    · rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    · simp
  have hbound : ∀ {g : ℝ → ℝ}, Measurable g → (∀ τ, |g τ| ≤ |ε|) →
      IntervalIntegrable g volume a b := fun hg hgb ↦
    intervalIntegrable_iff.mpr (IntegrableOn.of_bound measure_Ioc_lt_top hg.aestronglyMeasurable |ε|
      (ae_of_all _ fun τ ↦ by rw [Real.norm_eq_abs]; exact hgb τ))
  have hm := uPer_measurable t₀ δ ε
  refine ⟨hbound (Real.continuous_sin.measurable.mul hm) fun τ ↦ ?_,
    hbound (Real.continuous_cos.measurable.mul hm) fun τ ↦ ?_,
    hbound hm.norm fun τ ↦ by rw [abs_abs]; exact hu_le τ⟩
  · rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one τ) (hu_le τ) (abs_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul _))
  · rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one τ) (hu_le τ) (abs_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul _))

private lemma uPer_eq_on_pulse {t₀ δ ε : ℝ} (m : ℤ) {t : ℝ}
    (ht1 : t₀ + (m : ℝ) * Real.pi ≤ t) (ht2 : t < t₀ + (m : ℝ) * Real.pi + δ)
    (hδπ : δ ≤ Real.pi) :
    uPer t₀ δ ε t = (-1 : ℝ) ^ m * ε := by
  have hfl : ⌊(t - t₀) / Real.pi⌋ = m := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith), (div_lt_iff₀ Real.pi_pos).mpr (by linarith)⟩
  dsimp [uPer]; rw [hfl, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]

private lemma uPer_eq_on_off {t₀ δ ε : ℝ} (hδ0 : 0 ≤ δ) (m : ℤ)
    {t : ℝ} (ht1 : t₀ + (m : ℝ) * Real.pi + δ ≤ t) (ht2 : t < t₀ + ((m : ℝ) + 1) * Real.pi) :
    uPer t₀ δ ε t = 0 := by
  have hfl : ⌊(t - t₀) / Real.pi⌋ = m := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith), (div_lt_iff₀ Real.pi_pos).mpr (by linarith)⟩
  dsimp [uPer]; rw [hfl, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith))]

private lemma uPer_pulse_integrals {t₀ δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ ≤ Real.pi) (m : ℤ) :
    (∫ τ in (t₀ + (m : ℝ) * Real.pi)..(t₀ + (m : ℝ) * Real.pi + δ),
        Real.sin τ * uPer t₀ δ ε τ) =
      ε * (Real.cos t₀ - Real.cos (t₀ + δ)) ∧
    (∫ τ in (t₀ + (m : ℝ) * Real.pi)..(t₀ + (m : ℝ) * Real.pi + δ),
        Real.cos τ * uPer t₀ δ ε τ) =
      ε * (Real.sin (t₀ + δ) - Real.sin t₀) ∧
    (∫ τ in (t₀ + (m : ℝ) * Real.pi)..(t₀ + (m : ℝ) * Real.pi + δ),
        |uPer t₀ δ ε τ|) = |ε| * δ := by
  let a := t₀ + (m : ℝ) * Real.pi
  let b := t₀ + (m : ℝ) * Real.pi + δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcos_a : Real.cos a = (-1 : ℝ) ^ m * Real.cos t₀ := by
    dsimp [a]; rw [Real.cos_add_int_mul_pi, mul_comm]
  have hcos_b : Real.cos b = (-1 : ℝ) ^ m * Real.cos (t₀ + δ) := by
    rw [show b = (t₀ + δ) + (m : ℝ) * Real.pi by dsimp [b]; ring, Real.cos_add_int_mul_pi,
      mul_comm]
  have hsin_a : Real.sin a = (-1 : ℝ) ^ m * Real.sin t₀ := by
    dsimp [a]; rw [Real.sin_add_int_mul_pi, mul_comm]
  have hsin_b : Real.sin b = (-1 : ℝ) ^ m * Real.sin (t₀ + δ) := by
    rw [show b = (t₀ + δ) + (m : ℝ) * Real.pi by dsimp [b]; ring, Real.sin_add_int_mul_pi,
      mul_comm]
  have hpow2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral_congr_Ioo hab (fun τ hτ ↦ by
        rw [uPer_eq_on_pulse m hτ.1.le hτ.2 hδπ, mul_comm]),
      intervalIntegral.integral_const_mul, integral_sin, hcos_a, hcos_b]
    linear_combination (ε * (Real.cos t₀ - Real.cos (t₀ + δ))) * hpow2
  · rw [intervalIntegral_congr_Ioo hab (fun τ hτ ↦ by
        rw [uPer_eq_on_pulse m hτ.1.le hτ.2 hδπ, mul_comm]),
      intervalIntegral.integral_const_mul, integral_cos, hsin_a, hsin_b]
    linear_combination (ε * (Real.sin (t₀ + δ) - Real.sin t₀)) * hpow2
  · rw [intervalIntegral_congr_Ioo hab (fun τ hτ ↦ by
        rw [uPer_eq_on_pulse m hτ.1.le hτ.2 hδπ, abs_mul, abs_zpow, abs_neg, abs_one,
          one_zpow, one_mul]),
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp [a, b]; ring

private lemma uPer_period_integrals {t₀ δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ ≤ Real.pi) (m : ℤ) :
    (∫ τ in (t₀ + (m : ℝ) * Real.pi)..(t₀ + ((m : ℝ) + 1) * Real.pi),
        Real.sin τ * uPer t₀ δ ε τ) =
      ε * (Real.cos t₀ - Real.cos (t₀ + δ)) ∧
    (∫ τ in (t₀ + (m : ℝ) * Real.pi)..(t₀ + ((m : ℝ) + 1) * Real.pi),
        Real.cos τ * uPer t₀ δ ε τ) =
      ε * (Real.sin (t₀ + δ) - Real.sin t₀) ∧
    (∫ τ in (t₀ + (m : ℝ) * Real.pi)..(t₀ + ((m : ℝ) + 1) * Real.pi),
        |uPer t₀ δ ε τ|) = |ε| * δ := by
  let a := t₀ + (m : ℝ) * Real.pi
  let b := t₀ + (m : ℝ) * Real.pi + δ
  let c := t₀ + ((m : ℝ) + 1) * Real.pi
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hbc : b ≤ c := by dsimp [b, c]; linarith
  obtain ⟨hint_sin, hint_cos, hint_abs⟩ := uPer_intervalIntegrable t₀ δ ε a c
  obtain ⟨hp_sin, hp_cos, hp_abs⟩ := uPer_pulse_integrals (t₀ := t₀) (ε := ε) hδ0 hδπ m
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral_split2 hint_sin hab hbc, intervalIntegral_congr_Ioo hbc
        (fun τ hτ ↦ by rw [uPer_eq_on_off hδ0 m hτ.1.le hτ.2, mul_zero]),
      intervalIntegral.integral_zero, add_zero]; exact hp_sin
  · rw [intervalIntegral_split2 hint_cos hab hbc, intervalIntegral_congr_Ioo hbc
        (fun τ hτ ↦ by rw [uPer_eq_on_off hδ0 m hτ.1.le hτ.2, mul_zero]),
      intervalIntegral.integral_zero, add_zero]; exact hp_cos
  · rw [intervalIntegral_split2 hint_abs hab hbc, intervalIntegral_congr_Ioo hbc
        (fun τ hτ ↦ by rw [uPer_eq_on_off hδ0 m hτ.1.le hτ.2, abs_zero]),
      intervalIntegral.integral_zero, add_zero]; exact hp_abs

private lemma uPer_sum_integrals {t₀ δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ ≤ Real.pi) (n : ℕ) :
    (∫ τ in t₀..(t₀ + (n : ℝ) * Real.pi), Real.sin τ * uPer t₀ δ ε τ) =
      (n : ℝ) * ε * (Real.cos t₀ - Real.cos (t₀ + δ)) ∧
    (∫ τ in t₀..(t₀ + (n : ℝ) * Real.pi), Real.cos τ * uPer t₀ δ ε τ) =
      (n : ℝ) * ε * (Real.sin (t₀ + δ) - Real.sin t₀) ∧
    (∫ τ in t₀..(t₀ + (n : ℝ) * Real.pi), |uPer t₀ δ ε τ|) =
      (n : ℝ) * (|ε| * δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := uPer_period_integrals (t₀ := t₀) (ε := ε) hδ0 hδπ (n : ℤ)
    have hcast : t₀ + ((n + 1 : ℕ) : ℝ) * Real.pi = t₀ + ((n : ℤ) + 1) * Real.pi := by
      push_cast; ring
    have hprev : t₀ + (n : ℝ) * Real.pi = t₀ + (n : ℤ) * Real.pi := by push_cast; ring
    obtain ⟨hsin1, hcos1, habs1⟩ := uPer_intervalIntegrable t₀ δ ε t₀ (t₀ + (n : ℝ) * Real.pi)
    obtain ⟨hsin2, hcos2, habs2⟩ := uPer_intervalIntegrable t₀ δ ε
      (t₀ + (n : ℝ) * Real.pi) (t₀ + ((n + 1 : ℕ) : ℝ) * Real.pi)
    refine ⟨?_, ?_, ?_⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals hsin1 hsin2,
        ih.1, hprev, hcast, hstep.1]; push_cast; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals hcos1 hcos2,
        ih.2.1, hprev, hcast, hstep.2.1]; push_cast; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals habs1 habs2,
        ih.2.2, hprev, hcast, hstep.2.2]; push_cast; ring

/-- Bound $\int_a^b |u_{\mathrm{per}}(\tau)|\,d\tau \le \delta$ over any interval of length
$b - a \le \pi$. -/
theorem uPer_interval_abs_le {t₀ δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ ≤ Real.pi)
    (hε : |ε| ≤ 1) {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ Real.pi) :
    (∫ τ in a..b, |uPer t₀ δ ε τ|) ≤ δ := by
  have hint_abs : ∀ x y : ℝ, IntervalIntegrable (fun τ ↦ |uPer t₀ δ ε τ|) volume x y :=
    fun x y ↦ (uPer_intervalIntegrable t₀ δ ε x y).2.2
  let m : ℤ := ⌊(a - t₀) / Real.pi⌋
  let p₀ := t₀ + (m : ℝ) * Real.pi
  let p₁ := t₀ + ((m : ℝ) + 1) * Real.pi
  let p₂ := t₀ + (((m + 1 : ℤ) : ℝ) + 1) * Real.pi
  have hp₀_le : p₀ ≤ a := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((a - t₀) / Real.pi))
    dsimp [p₀, m]; linarith
  have ha_lt_p₁ : a < p₁ := by
    have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((a - t₀) / Real.pi))
    dsimp [p₁, m]; linarith
  have hp_per1 := (uPer_period_integrals (t₀ := t₀) (ε := ε) hδ0 hδπ m).2.2
  have hp_per2 := (uPer_period_integrals (t₀ := t₀) (ε := ε) hδ0 hδπ (m + 1)).2.2
  by_cases hb_le : b ≤ p₁
  · have hsub : (∫ τ in a..b, |uPer t₀ δ ε τ|) ≤ ∫ τ in p₀..p₁, |uPer t₀ δ ε τ| := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (hint_abs p₀ p₁).1 (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc hp₀_le hb_le))
    have hmul : |ε| * δ ≤ δ := by nlinarith
    linarith [show (∫ τ in p₀..p₁, |uPer t₀ δ ε τ|) = |ε| * δ by exact hp_per1]
  · push Not at hb_le
    have hb_le_p₂ : b ≤ p₂ := by dsimp [p₁, p₂] at hb_le ⊢; push_cast; linarith
    have hsplit := intervalIntegral_split2 (hint_abs a b) ha_lt_p₁.le hb_le.le
    have hpart2 : (∫ τ in p₁..b, |uPer t₀ δ ε τ|) ≤ b - p₁ := by
      calc (∫ τ in p₁..b, |uPer t₀ δ ε τ|)
          ≤ ∫ _ in p₁..b, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hb_le.le (hint_abs p₁ b) intervalIntegrable_const
              fun τ _ ↦ uPer_abs_le_one hε τ
        _ = b - p₁ := by simp
    by_cases ha_off : p₀ + δ ≤ a
    · have hpart1 : (∫ τ in a..p₁, |uPer t₀ δ ε τ|) = 0 := by
        rw [intervalIntegral_congr_Ioo ha_lt_p₁.le (fun τ hτ ↦ by
          rw [uPer_eq_on_off hδ0 m (le_trans ha_off hτ.1.le) hτ.2, abs_zero]),
          intervalIntegral.integral_zero]
      have hpart2' : (∫ τ in p₁..b, |uPer t₀ δ ε τ|) ≤ ∫ τ in p₁..p₂, |uPer t₀ δ ε τ| := by
        rw [intervalIntegral.integral_of_le hb_le.le,
          intervalIntegral.integral_of_le (by dsimp [p₁, p₂]; push_cast; linarith)]
        exact setIntegral_mono_set (hint_abs p₁ p₂).1 (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc le_rfl hb_le_p₂))
      have hmul : |ε| * δ ≤ δ := by nlinarith
      have hp2_eq : (∫ τ in p₁..p₂, |uPer t₀ δ ε τ|) = |ε| * δ := by
        convert hp_per2 using 2; push_cast; ring
      linarith
    · push Not at ha_off
      have hle1 : p₀ + δ ≤ p₁ := by dsimp [p₀, p₁]; linarith
      have hsplit1 := intervalIntegral_split2 (hint_abs a p₁) ha_off.le hle1
      have h1a : (∫ τ in a..(p₀ + δ), |uPer t₀ δ ε τ|) ≤ p₀ + δ - a := by
        calc (∫ τ in a..(p₀ + δ), |uPer t₀ δ ε τ|)
            ≤ ∫ _ in a..(p₀ + δ), (1 : ℝ) :=
              intervalIntegral.integral_mono_on ha_off.le (hint_abs a (p₀ + δ))
                intervalIntegrable_const fun τ _ ↦ uPer_abs_le_one hε τ
          _ = p₀ + δ - a := by simp
      have h1b : (∫ τ in (p₀ + δ)..p₁, |uPer t₀ δ ε τ|) = 0 := by
        rw [intervalIntegral_congr_Ioo hle1 (fun τ hτ ↦ by
          rw [uPer_eq_on_off hδ0 m hτ.1.le hτ.2, abs_zero]), intervalIntegral.integral_zero]
      dsimp [p₀, p₁] at h1a hpart2; linarith [Real.pi_pos]

/-- Bound $\int_a^{a + n \cdot \mathrm{step}} |u_{\mathrm{per}}(\tau)|\,d\tau \le n\delta$ when
$0 \le \mathrm{step} \le \pi$. -/
theorem uPer_abs_integral_le_of_step {t₀ δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ ≤ Real.pi)
    (hε : |ε| ≤ 1) (a step : ℝ) (hstep0 : 0 ≤ step) (hstep_π : step ≤ Real.pi) (n : ℕ) :
    (∫ τ in a..(a + (n : ℝ) * step), |uPer t₀ δ ε τ|) ≤ (n : ℝ) * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep_n := uPer_interval_abs_le (t₀ := t₀) hδ0 hδπ hε
      (a := a + (n : ℝ) * step) (b := a + ((n + 1 : ℕ) : ℝ) * step)
      (by push_cast; linarith) (by push_cast; linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (uPer_intervalIntegrable t₀ δ ε a (a + (n : ℝ) * step)).2.2
      (uPer_intervalIntegrable t₀ δ ε (a + (n : ℝ) * step) (a + ((n + 1 : ℕ) : ℝ) * step)).2.2]
    push_cast at ih hstep_n ⊢; linarith

/-- Parameter bounds and trigonometric identities for `oscillatorQuantizedDelta`,
`oscillatorQuantizedSign`, and `oscillatorQuantizedPhase` when $1 \le k$ and $\|x_0\| \le k$. -/
theorem oscillator_quantized_params {x₀ : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hk : 1 ≤ k) (hxk : ‖x₀‖ ≤ (k : ℝ)) :
    let δ := oscillatorQuantizedDelta x₀ k
    let ε := oscillatorQuantizedSign x₀
    let t₀ := oscillatorQuantizedPhase x₀ k
    0 ≤ δ ∧ δ ≤ Real.pi / 3 ∧
      2 * (k : ℝ) * Real.sin (δ / 2) = ‖x₀‖ ∧
      ε ∈ ({-1, 1} : Set ℝ) ∧
      -δ / 2 ≤ t₀ ∧ t₀ ≤ Real.pi - δ / 2 ∧
      ε * Real.sin (t₀ + δ / 2) * ‖x₀‖ = x₀.ofLp 0 ∧
      -ε * Real.cos (t₀ + δ / 2) * ‖x₀‖ = x₀.ofLp 1 ∧
      (‖x₀‖ ^ 2 ≤ 2 * (k : ℝ) * |x₀.ofLp 0| → 0 ≤ t₀ ∧ t₀ ≤ Real.pi - δ) := by
  intro δ ε t₀
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have hsq_le : ‖x₀‖ ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith [norm_nonneg x₀]
  have hratio_le : ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have harg_ge : (1 / 2 : ℝ) ≤ 1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2) := by linarith
  have harg_le : 1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2) ≤ 1 := by
    linarith [show 0 ≤ ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2) by positivity]
  have hδ0 : 0 ≤ δ := Real.arccos_nonneg _
  have hδ_pi3 : δ ≤ Real.pi / 3 := by
    dsimp [δ, oscillatorQuantizedDelta]
    rw [← Real.arccos_cos (x := Real.pi / 3) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), Real.cos_pi_div_three]
    exact Real.arccos_le_arccos harg_ge
  have hcos_δ : Real.cos δ = 1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2) :=
    Real.cos_arccos (by linarith) harg_le
  have hsin_half : 2 * (k : ℝ) * Real.sin (δ / 2) = ‖x₀‖ := by
    have hsin_nonneg : 0 ≤ Real.sin (δ / 2) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hsq_sin : Real.sin (δ / 2) ^ 2 = (1 - Real.cos δ) / 2 := by
      have h2 := Real.cos_two_mul (δ / 2); rw [show 2 * (δ / 2) = δ by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (δ / 2)]
    rw [hcos_δ] at hsq_sin
    have hprod_sq : (2 * (k : ℝ) * Real.sin (δ / 2)) ^ 2 = ‖x₀‖ ^ 2 := by
      calc (2 * (k : ℝ) * Real.sin (δ / 2)) ^ 2 = 4 * (k : ℝ) ^ 2 * Real.sin (δ / 2) ^ 2 := by ring
        _ = 4 * (k : ℝ) ^ 2 * ((1 - (1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2))) / 2) := by rw [hsq_sin]
        _ = ‖x₀‖ ^ 2 := by field_simp [hkpos.ne']; ring
    have hmul_nonneg : 0 ≤ 2 * (k : ℝ) * Real.sin (δ / 2) := by positivity
    nlinarith [norm_nonneg x₀]
  have hε_mem : ε ∈ ({-1, 1} : Set ℝ) := by dsimp [ε, oscillatorQuantizedSign]; split_ifs <;> simp
  have hε2 : ε ^ 2 = 1 := by rcases hε_mem with h | h <;> rw [h] <;> norm_num
  let θ : ℝ := t₀ + δ / 2
  have hθ_eq : θ = if 0 ≤ x₀.ofLp 0 then Real.arccos (-x₀.ofLp 1 / ‖x₀‖)
      else Real.arccos (x₀.ofLp 1 / ‖x₀‖) := by dsimp [θ, t₀, oscillatorQuantizedPhase]; ring
  have hdiv_bounds : |x₀.ofLp 1 / ‖x₀‖| ≤ 1 := by
    by_cases hx0 : x₀ = 0
    · subst hx0; simp
    · have hnp : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
      rw [abs_div, abs_of_pos hnp, div_le_one hnp]
      nlinarith [euclid2_norm_sq x₀, sq_nonneg (x₀.ofLp 0), sq_abs (x₀.ofLp 1)]
  have hdiv_le := abs_le.mp hdiv_bounds
  have hneg_div_lo : -1 ≤ -x₀.ofLp 1 / ‖x₀‖ := by
    have : -1 ≤ -(x₀.ofLp 1 / ‖x₀‖) := by linarith [hdiv_le.2]
    rwa [← neg_div] at this
  have hneg_div_hi : -x₀.ofLp 1 / ‖x₀‖ ≤ 1 := by
    have : -(x₀.ofLp 1 / ‖x₀‖) ≤ 1 := by linarith [hdiv_le.1]
    rwa [← neg_div] at this
  have hθ0 : 0 ≤ θ := by rw [hθ_eq]; split_ifs <;> exact Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := by rw [hθ_eq]; split_ifs <;> exact Real.arccos_le_pi _
  have hcos_θ : Real.cos θ = -ε * (x₀.ofLp 1 / ‖x₀‖) := by
    rw [hθ_eq]; dsimp [ε, oscillatorQuantizedSign]; split_ifs
    · rw [Real.cos_arccos hneg_div_lo hneg_div_hi]; ring
    · rw [Real.cos_arccos hdiv_le.1 hdiv_le.2]; ring
  have hsin_θ : x₀ ≠ 0 → Real.sin θ = ε * (x₀.ofLp 0 / ‖x₀‖) := by
    intro hx0; have hnp : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
    have hsq : Real.sin θ ^ 2 = (ε * (x₀.ofLp 0 / ‖x₀‖)) ^ 2 := by
      have hid := Real.sin_sq_add_cos_sq θ; rw [hcos_θ] at hid
      have hnorm2 := euclid2_norm_sq x₀
      calc Real.sin θ ^ 2 = 1 - (-ε * (x₀.ofLp 1 / ‖x₀‖)) ^ 2 := by linarith
        _ = 1 - ε ^ 2 * ((x₀.ofLp 1) ^ 2 / ‖x₀‖ ^ 2) := by ring
        _ = (‖x₀‖ ^ 2 - (x₀.ofLp 1) ^ 2) / ‖x₀‖ ^ 2 := by rw [hε2, one_mul]; field_simp [hnp.ne']
        _ = (x₀.ofLp 0) ^ 2 / ‖x₀‖ ^ 2 := by rw [hnorm2]; ring
        _ = (ε * (x₀.ofLp 0 / ‖x₀‖)) ^ 2 := by rw [← one_mul ((x₀.ofLp 0) ^ 2 / _), ← hε2]; ring
    have hrhs_nonneg : 0 ≤ ε * (x₀.ofLp 0 / ‖x₀‖) := by
      dsimp [ε, oscillatorQuantizedSign]; split_ifs with h0
      · simp [div_nonneg h0 hnp.le]
      · push Not at h0; linarith [div_nonpos_of_nonpos_of_nonneg h0.le hnp.le]
    nlinarith [Real.sin_nonneg_of_mem_Icc ⟨hθ0, hθπ⟩]
  have hx0_id : ε * Real.sin (t₀ + δ / 2) * ‖x₀‖ = x₀.ofLp 0 := by
    change ε * Real.sin θ * ‖x₀‖ = x₀.ofLp 0
    by_cases hx0 : x₀ = 0
    · subst hx0; simp
    · have hnp : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0; rw [hsin_θ hx0]
      calc ε * (ε * (x₀.ofLp 0 / ‖x₀‖)) * ‖x₀‖ = ε ^ 2 * (x₀.ofLp 0 / ‖x₀‖ * ‖x₀‖) := by ring
        _ = x₀.ofLp 0 := by rw [hε2, one_mul, div_mul_cancel₀ _ hnp.ne']
  have hx1_id : -ε * Real.cos (t₀ + δ / 2) * ‖x₀‖ = x₀.ofLp 1 := by
    change -ε * Real.cos θ * ‖x₀‖ = x₀.ofLp 1
    by_cases hx0 : x₀ = 0
    · subst hx0; simp
    · have hnp : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0; rw [hcos_θ]
      calc -ε * (-ε * (x₀.ofLp 1 / ‖x₀‖)) * ‖x₀‖ = ε ^ 2 * (x₀.ofLp 1 / ‖x₀‖ * ‖x₀‖) := by ring
        _ = x₀.ofLp 1 := by rw [hε2, one_mul, div_mul_cancel₀ _ hnp.ne']
  have ht0_imp : ‖x₀‖ ^ 2 ≤ 2 * (k : ℝ) * |x₀.ofLp 0| → 0 ≤ t₀ ∧ t₀ ≤ Real.pi - δ := by
    intro hwedge
    by_cases hx0 : x₀ = 0
    · subst hx0
      have ht0_eq : t₀ = Real.pi / 2 := by
        dsimp [t₀, oscillatorQuantizedPhase, oscillatorQuantizedDelta]; simp [Real.arccos_zero]
      have hδ_eq : δ = 0 := by dsimp [δ, oscillatorQuantizedDelta]; simp
      rw [ht0_eq, hδ_eq]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · have hnp : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
      have hsq_sin : Real.sin (δ / 2) ^ 2 = ‖x₀‖ ^ 2 / (4 * (k : ℝ) ^ 2) := by
        calc Real.sin (δ / 2) ^ 2 = (2 * (k : ℝ) * Real.sin (δ / 2)) ^ 2 / (4 * (k : ℝ) ^ 2) := by
              field_simp [hkpos.ne']; ring
          _ = ‖x₀‖ ^ 2 / (4 * (k : ℝ) ^ 2) := by rw [hsin_half]
      have hsq_cos : Real.cos (δ / 2) ^ 2 = 1 - ‖x₀‖ ^ 2 / (4 * (k : ℝ) ^ 2) := by
        linarith [Real.sin_sq_add_cos_sq (δ / 2)]
      have hcos_sq_le : Real.cos θ ^ 2 ≤ Real.cos (δ / 2) ^ 2 := by
        rw [hcos_θ, hsq_cos]
        have hx0_div : ‖x₀‖ ^ 2 / (4 * (k : ℝ) ^ 2) ≤ (x₀.ofLp 0) ^ 2 / ‖x₀‖ ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc ‖x₀‖ ^ 2 * ‖x₀‖ ^ 2 = (‖x₀‖ ^ 2) ^ 2 := by ring
            _ ≤ (2 * (k : ℝ) * |x₀.ofLp 0|) ^ 2 := by nlinarith
            _ = (x₀.ofLp 0) ^ 2 * (4 * (k : ℝ) ^ 2) := by rw [mul_pow, sq_abs]; ring
        calc (-ε * (x₀.ofLp 1 / ‖x₀‖)) ^ 2 = (x₀.ofLp 1) ^ 2 / ‖x₀‖ ^ 2 := by
              have : (-ε * (x₀.ofLp 1 / ‖x₀‖)) ^ 2 = ε ^ 2 * ((x₀.ofLp 1) ^ 2 / ‖x₀‖ ^ 2) := by ring
              rw [this, hε2, one_mul]
          _ = 1 - (x₀.ofLp 0) ^ 2 / ‖x₀‖ ^ 2 := by
              rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← euclid2_norm_sq,
                div_self (pow_ne_zero 2 hnp.ne')]
          _ ≤ 1 - ‖x₀‖ ^ 2 / (4 * (k : ℝ) ^ 2) := by linarith
      have hcos_pos : 0 < Real.cos (δ / 2) :=
        Real.cos_pos_of_mem_Ioo (x := δ / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have habs_cos : |Real.cos θ| ≤ Real.cos (δ / 2) := by
        nlinarith [sq_abs (Real.cos θ), abs_nonneg (Real.cos θ)]
      have hcos_bounds := abs_le.mp habs_cos
      have hδ_le_θ : δ / 2 ≤ θ := by
        by_contra hlt; push Not at hlt
        linarith only [hcos_bounds.2,
          Real.cos_lt_cos_of_nonneg_of_le_pi hθ0 (by linarith only [hδ_pi3, Real.pi_pos]) hlt]
      have hθ_le_pi : θ ≤ Real.pi - δ / 2 := by
        by_contra hlt; push Not at hlt
        have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi
          (sub_nonneg.mpr hθπ) (by linarith only [hδ_pi3, Real.pi_pos])
          (by linarith only [hlt] : Real.pi - θ < δ / 2)
        rw [Real.cos_pi_sub] at h1; linarith only [hcos_bounds.1, h1]
      have hδ_le' : δ / 2 ≤ t₀ + δ / 2 := hδ_le_θ
      have hθπ' : t₀ + δ / 2 ≤ Real.pi - δ / 2 := hθ_le_pi
      have h1 : (t₀ + δ / 2) + δ / 2 ≤ Real.pi := le_sub_iff_add_le.mp hθπ'
      rw [add_assoc, add_halves] at h1
      have hδ_le'' : 0 + δ / 2 ≤ t₀ + δ / 2 := by simpa only [zero_add] using hδ_le'
      have h0_le_t0 : 0 ≤ t₀ := by
        have h := le_sub_iff_add_le.mpr hδ_le''
        rwa [add_sub_cancel_right] at h
      exact ⟨h0_le_t0, le_sub_iff_add_le.mpr h1⟩
  have hθ0' : 0 ≤ t₀ + δ / 2 := hθ0
  have h5 : -δ / 2 ≤ t₀ := by
    have : -(δ / 2) ≤ t₀ := neg_le_iff_add_nonneg.mpr hθ0'
    rwa [← neg_div] at this
  have hθπ_all : t₀ + δ / 2 ≤ Real.pi := hθπ
  have h6 : t₀ ≤ Real.pi - δ / 2 := le_sub_iff_add_le.mpr hθπ_all
  refine ⟨hδ0, hδ_pi3, hsin_half, hε_mem, h5, h6, hx0_id, hx1_id, ht0_imp⟩

private lemma oscillator_quantized_trig_sums {x₀ : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hk : 1 ≤ k) (hxk : ‖x₀‖ ≤ (k : ℝ)) :
    let δ := oscillatorQuantizedDelta x₀ k
    let ε := oscillatorQuantizedSign x₀
    let t₀ := oscillatorQuantizedPhase x₀ k
    (k : ℝ) * ε * (Real.cos t₀ - Real.cos (t₀ + δ)) = x₀.ofLp 0 ∧
      (k : ℝ) * ε * (Real.sin (t₀ + δ) - Real.sin t₀) = -x₀.ofLp 1 := by
  intro δ ε t₀
  obtain ⟨_, _, hsin_half, _, _, _, hx0_id, hx1_id, _⟩ := oscillator_quantized_params hk hxk
  have h1 : Real.cos t₀ - Real.cos (t₀ + δ) =
      2 * Real.sin (δ / 2) * Real.sin (t₀ + δ / 2) := by
    have hsub := Real.cos_sub (t₀ + δ / 2) (δ / 2)
    have hadd := Real.cos_add (t₀ + δ / 2) (δ / 2)
    rw [show t₀ + δ / 2 - δ / 2 = t₀ by ring] at hsub
    rw [show t₀ + δ / 2 + δ / 2 = t₀ + δ by ring] at hadd
    linarith
  have h2 : Real.sin (t₀ + δ) - Real.sin t₀ =
      2 * Real.sin (δ / 2) * Real.cos (t₀ + δ / 2) := by
    have hsub := Real.sin_sub (t₀ + δ / 2) (δ / 2)
    have hadd := Real.sin_add (t₀ + δ / 2) (δ / 2)
    rw [show t₀ + δ / 2 - δ / 2 = t₀ by ring] at hsub
    rw [show t₀ + δ / 2 + δ / 2 = t₀ + δ by ring] at hadd
    linarith
  refine ⟨?_, ?_⟩
  · calc (k : ℝ) * ε * (Real.cos t₀ - Real.cos (t₀ + δ))
        = ε * Real.sin (t₀ + δ / 2) * (2 * (k : ℝ) * Real.sin (δ / 2)) := by rw [h1]; ring
      _ = x₀.ofLp 0 := by rw [hsin_half, hx0_id]
  · calc (k : ℝ) * ε * (Real.sin (t₀ + δ) - Real.sin t₀)
        = -(-ε * Real.cos (t₀ + δ / 2) * (2 * (k : ℝ) * Real.sin (δ / 2))) := by rw [h2]; ring
      _ = -x₀.ofLp 1 := by rw [hsin_half, hx1_id]

/-- Admissibility, terminal steering $x(T_k; x_0, u_k) = 0$, and $L^1$ cost formula
$J_{T_k}(u_k) = k \delta(k)$ for the $k$-pulse control `oscillatorQuantizedControl`. -/
theorem oscillator_quantized_steer_and_cost {x₀ : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hk : 1 ≤ k) (hxk : ‖x₀‖ ≤ (k : ℝ)) :
    let T_k := oscillatorQuantizedHorizon x₀ k
    let u_k := oscillatorQuantizedControl x₀ k
    T_k ∈ Icc (((k : ℝ) - 1) * Real.pi) ((k : ℝ) * Real.pi) ∧
      IsAdmissibleControl T_k u_k ∧
      stateTrajectory oscillatorA oscillatorB x₀ u_k T_k = 0 ∧
      costFinite T_k u_k = (k : ℝ) * oscillatorQuantizedDelta x₀ k := by
  intro T_k u_k
  set δ := oscillatorQuantizedDelta x₀ k
  set ε := oscillatorQuantizedSign x₀
  set t₀ := oscillatorQuantizedPhase x₀ k
  obtain ⟨hδ0, hδ_pi3, _, hε_mem, _, ht0_hi, _, _, _⟩ := oscillator_quantized_params hk hxk
  obtain ⟨hk_sin, hk_cos⟩ := oscillator_quantized_trig_sums hk hxk
  have hδπ : δ ≤ Real.pi := by linarith [Real.pi_pos]
  have hε_abs : |ε| = 1 := by rcases hε_mem with h | h <;> dsimp [ε] at h ⊢ <;> rw [h] <;> norm_num
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hu_adm_any : ∀ T : ℝ, IsAdmissibleControl T u_k := fun T ↦
    ⟨aestronglyMeasurable_euclid1_of_real (uPer_measurable t₀ δ ε).aestronglyMeasurable,
      fun t _ ↦ by rw [norm_euclid1]; exact uPer_abs_le_one (by rw [hε_abs]) t⟩
  have hsum_k := uPer_sum_integrals (t₀ := t₀) (ε := ε) hδ0 hδπ k
  by_cases hcase1 : 0 ≤ t₀ ∧ t₀ ≤ Real.pi - δ
  · have hTk_eq : T_k = t₀ + ((k : ℝ) - 1) * Real.pi + δ := by
      dsimp [T_k, oscillatorQuantizedHorizon]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hcase1 h
    have hTk_mem : T_k ∈ Icc (((k : ℝ) - 1) * Real.pi) ((k : ℝ) * Real.pi) := by
      rw [hTk_eq]; exact ⟨by linarith [hcase1.1], by linarith [hcase1.2]⟩
    have hTk_nonneg : 0 ≤ T_k := le_trans (by nlinarith [Real.pi_pos]) hTk_mem.1
    let p₁ := t₀ + ((k : ℝ) - 1) * Real.pi
    have hp₁_cast : p₁ = t₀ + ((k - 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [p₁]; rw [Nat.cast_sub hk]; push_cast; ring
    have hm_eq : p₁ = t₀ + ((k - 1 : ℕ) : ℤ) * Real.pi := by rw [hp₁_cast]; push_cast; ring
    have hm_end : T_k = t₀ + ((k - 1 : ℕ) : ℤ) * Real.pi + δ := by
      rw [hTk_eq]; dsimp [p₁] at hm_eq; linarith
    have hpulse := uPer_pulse_integrals (t₀ := t₀) (ε := ε) hδ0 hδπ ((k - 1 : ℕ) : ℤ)
    have hsum_km1 := uPer_sum_integrals (t₀ := t₀) (ε := ε) hδ0 hδπ (k - 1)
    have hinit_zero : ∀ τ ∈ Ioo (0 : ℝ) t₀, uPer t₀ δ ε τ = 0 := fun τ hτ ↦
      uPer_eq_on_off hδ0 (-1) (by push_cast; linarith [hτ.1, hcase1.2])
        (by push_cast; linarith [hτ.2])
    have hp₁_le_Tk : p₁ ≤ T_k := by rw [hTk_eq]; dsimp [p₁]; linarith
    have ht₀_le_p₁ : t₀ ≤ p₁ := by dsimp [p₁]; nlinarith [Real.pi_pos]
    obtain ⟨hsin_all, hcos_all, habs_all⟩ := uPer_intervalIntegrable t₀ δ ε 0 T_k
    have hsin_tot : (∫ τ in (0 : ℝ)..T_k, Real.sin τ * (u_k τ).ofLp 0) = x₀.ofLp 0 := by
      change (∫ τ in (0 : ℝ)..T_k, Real.sin τ * uPer t₀ δ ε τ) = x₀.ofLp 0
      rw [intervalIntegral_split3 hsin_all hcase1.1 ht₀_le_p₁ hp₁_le_Tk,
        intervalIntegral_congr_Ioo hcase1.1 (fun τ hτ ↦ by rw [hinit_zero τ hτ, mul_zero]),
        intervalIntegral.integral_zero, hp₁_cast, hsum_km1.1, ← hp₁_cast,
        hm_eq, hm_end, hpulse.1, zero_add, Nat.cast_sub hk]
      push_cast; linarith
    have hcos_tot : (∫ τ in (0 : ℝ)..T_k, Real.cos τ * (u_k τ).ofLp 0) = -x₀.ofLp 1 := by
      change (∫ τ in (0 : ℝ)..T_k, Real.cos τ * uPer t₀ δ ε τ) = -x₀.ofLp 1
      rw [intervalIntegral_split3 hcos_all hcase1.1 ht₀_le_p₁ hp₁_le_Tk,
        intervalIntegral_congr_Ioo hcase1.1 (fun τ hτ ↦ by rw [hinit_zero τ hτ, mul_zero]),
        intervalIntegral.integral_zero, hp₁_cast, hsum_km1.2.1, ← hp₁_cast,
        hm_eq, hm_end, hpulse.2.1, zero_add, Nat.cast_sub hk]
      push_cast; linarith
    have hcost_tot : costFinite T_k u_k = (k : ℝ) * δ := by
      rw [costFinite_def,
        intervalIntegral.integral_congr (g := fun τ ↦ |uPer t₀ δ ε τ|) (fun τ _ ↦ norm_euclid1 _),
        intervalIntegral_split3 habs_all hcase1.1 ht₀_le_p₁ hp₁_le_Tk,
        intervalIntegral_congr_Ioo hcase1.1 (fun τ hτ ↦ by rw [hinit_zero τ hτ, abs_zero]),
        intervalIntegral.integral_zero, hp₁_cast, hsum_km1.2.2, ← hp₁_cast,
        hm_eq, hm_end, hpulse.2.2, hε_abs, one_mul, zero_add, Nat.cast_sub hk]
      push_cast; ring
    exact ⟨hTk_mem, hu_adm_any T_k,
      (oscillator_stateTrajectory_eq_zero_iff hTk_nonneg x₀ (hu_adm_any T_k)).mpr
        ⟨hsin_tot, hcos_tot⟩, hcost_tot⟩
  · have hTk_eq : T_k = (k : ℝ) * Real.pi := by
      dsimp [T_k, oscillatorQuantizedHorizon]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hcase1
    have hTk_mem : T_k ∈ Icc (((k : ℝ) - 1) * Real.pi) ((k : ℝ) * Real.pi) := by
      rw [hTk_eq]; exact ⟨by nlinarith [Real.pi_pos], le_rfl⟩
    have hTk_nonneg : 0 ≤ T_k := le_trans (by nlinarith [Real.pi_pos]) hTk_mem.1
    have huPer_shift_k : ∀ τ : ℝ,
        uPer t₀ δ ε (τ + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * uPer t₀ δ ε τ := by
      intro τ
      have hfl : ⌊(τ + (k : ℝ) * Real.pi - t₀) / Real.pi⌋ = ⌊(τ - t₀) / Real.pi⌋ + (k : ℤ) := by
        have : (τ + (k : ℝ) * Real.pi - t₀) / Real.pi = (τ - t₀) / Real.pi + (k : ℤ) := by
          field_simp [Real.pi_pos.ne']; push_cast; ring
        rw [this, Int.floor_add_intCast]
      dsimp [uPer]; rw [hfl]
      have hsub : τ + (k : ℝ) * Real.pi - t₀ -
          ((⌊(τ - t₀) / Real.pi⌋ + (k : ℤ) : ℤ) : ℝ) * Real.pi =
          τ - t₀ - (⌊(τ - t₀) / Real.pi⌋ : ℝ) * Real.pi := by push_cast; ring
      rw [hsub]; split_ifs
      · rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]; ring
      · simp
    have hpow2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hshift_int : ∀ {g : ℝ → ℝ},
        IntervalIntegrable g volume 0 t₀ →
        IntervalIntegrable g volume t₀ (t₀ + (k : ℝ) * Real.pi) →
        IntervalIntegrable g volume (t₀ + (k : ℝ) * Real.pi) ((k : ℝ) * Real.pi) →
        (∀ τ : ℝ, g (τ + (k : ℝ) * Real.pi) = g τ) →
        (∫ τ in (0 : ℝ)..(k : ℝ) * Real.pi, g τ) = ∫ τ in t₀..(t₀ + (k : ℝ) * Real.pi), g τ := by
      intro g h0t httk htkm hper
      rw [← intervalIntegral.integral_add_adjacent_intervals (h0t.trans httk) htkm,
        ← intervalIntegral.integral_add_adjacent_intervals h0t httk]
      have hcomp := intervalIntegral.integral_comp_add_right g ((k : ℝ) * Real.pi)
        (a := t₀) (b := 0)
      simp only [zero_add] at hcomp
      have hcongr : (∫ τ in t₀..(0 : ℝ), g (τ + (k : ℝ) * Real.pi)) = ∫ τ in t₀..(0 : ℝ), g τ :=
        intervalIntegral.integral_congr fun τ _ ↦ hper τ
      rw [← hcomp, hcongr, intervalIntegral.integral_symm (a := (0 : ℝ)) (b := t₀)]; ring
    have hsin_tot : (∫ τ in (0 : ℝ)..T_k, Real.sin τ * (u_k τ).ofLp 0) = x₀.ofLp 0 := by
      change (∫ τ in (0 : ℝ)..T_k, Real.sin τ * uPer t₀ δ ε τ) = x₀.ofLp 0
      rw [hTk_eq, hshift_int (uPer_intervalIntegrable t₀ δ ε 0 t₀).1
        (uPer_intervalIntegrable t₀ δ ε t₀ (t₀ + (k : ℝ) * Real.pi)).1
        (uPer_intervalIntegrable t₀ δ ε (t₀ + (k : ℝ) * Real.pi) ((k : ℝ) * Real.pi)).1
        (fun τ ↦ by
          rw [Real.sin_add_nat_mul_pi, huPer_shift_k]
          linear_combination (Real.sin τ * uPer t₀ δ ε τ) * hpow2),
        hsum_k.1, hk_sin]
    have hcos_tot : (∫ τ in (0 : ℝ)..T_k, Real.cos τ * (u_k τ).ofLp 0) = -x₀.ofLp 1 := by
      change (∫ τ in (0 : ℝ)..T_k, Real.cos τ * uPer t₀ δ ε τ) = -x₀.ofLp 1
      rw [hTk_eq, hshift_int (uPer_intervalIntegrable t₀ δ ε 0 t₀).2.1
        (uPer_intervalIntegrable t₀ δ ε t₀ (t₀ + (k : ℝ) * Real.pi)).2.1
        (uPer_intervalIntegrable t₀ δ ε (t₀ + (k : ℝ) * Real.pi) ((k : ℝ) * Real.pi)).2.1
        (fun τ ↦ by
          rw [Real.cos_add_nat_mul_pi, huPer_shift_k]
          linear_combination (Real.cos τ * uPer t₀ δ ε τ) * hpow2),
        hsum_k.2.1, hk_cos]
    have hcost_tot : costFinite T_k u_k = (k : ℝ) * δ := by
      rw [costFinite_def,
        intervalIntegral.integral_congr (g := fun τ ↦ |uPer t₀ δ ε τ|) (fun τ _ ↦ norm_euclid1 _),
        hTk_eq, hshift_int (uPer_intervalIntegrable t₀ δ ε 0 t₀).2.2
          (uPer_intervalIntegrable t₀ δ ε t₀ (t₀ + (k : ℝ) * Real.pi)).2.2
          (uPer_intervalIntegrable t₀ δ ε (t₀ + (k : ℝ) * Real.pi) ((k : ℝ) * Real.pi)).2.2
          (fun τ ↦ by
            rw [huPer_shift_k, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]),
        hsum_k.2.2, hε_abs, one_mul]
    exact ⟨hTk_mem, hu_adm_any T_k,
      (oscillator_stateTrajectory_eq_zero_iff hTk_nonneg x₀ (hu_adm_any T_k)).mpr
        ⟨hsin_tot, hcos_tot⟩, hcost_tot⟩

/-- Optimality of `oscillatorQuantizedControl` at the quantized horizon
$T_k = \text{oscillatorQuantizedHorizon}(x_0, k)$: $\mu_{T_k}(x_0) = J_{T_k}(u_k)$. -/
theorem oscillator_quantized_optCostFinite_eq {x₀ : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hk : 1 ≤ k) (hxk : ‖x₀‖ ≤ (k : ℝ)) :
    optCostFinite oscillatorA oscillatorB (oscillatorQuantizedHorizon x₀ k) x₀ =
      costFinite (oscillatorQuantizedHorizon x₀ k) (oscillatorQuantizedControl x₀ k) := by
  set T_k := oscillatorQuantizedHorizon x₀ k
  set u_k := oscillatorQuantizedControl x₀ k
  set t₀ := oscillatorQuantizedPhase x₀ k
  set δ := oscillatorQuantizedDelta x₀ k
  set ε := oscillatorQuantizedSign x₀
  obtain ⟨hTk_mem, hu_adm, hxT, _⟩ := oscillator_quantized_steer_and_cost hk hxk
  obtain ⟨hδ0, hδ_pi3, _, hε_mem, _, _, _, _, _⟩ := oscillator_quantized_params hk hxk
  have hδ0' : 0 ≤ δ := hδ0
  have hδπ : δ ≤ Real.pi := by linarith [Real.pi_pos]
  have hε_mem' : ε ∈ ({-1, 1} : Set ℝ) := hε_mem
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hTk_nonneg : 0 ≤ T_k := le_trans (by nlinarith [Real.pi_pos]) hTk_mem.1
  refine le_antisymm (optCostFinite_le_costFinite hTk_nonneg hu_adm hxT) ?_
  refine le_csInf ⟨costFinite T_k u_k, u_k, ⟨hu_adm, hxT⟩, rfl⟩ ?_
  rintro _ ⟨v, ⟨hv, hxv⟩, rfl⟩
  let θ := t₀ + δ / 2
  have hθ_def : θ = t₀ + δ / 2 := rfl
  have hcos_half_pos : 0 < Real.cos (δ / 2) :=
    Real.cos_pos_of_mem_Ioo (x := δ / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let R : ℝ := 1 / Real.cos (δ / 2)
  have hR_pos : 0 < R := div_pos zero_lt_one hcos_half_pos
  let f : ℝ → ℝ := fun t ↦ ε * R * Real.cos (t - θ)
  have hf_lin : ∀ w : ℝ → EuclideanSpace ℝ (Fin 1), IsAdmissibleControl T_k w →
      stateTrajectory oscillatorA oscillatorB x₀ w T_k = 0 →
      (∫ t in (0 : ℝ)..T_k, f t * (w t).ofLp 0) =
        ε * R * (Real.sin θ * x₀.ofLp 0 - Real.cos θ * x₀.ofLp 1) := by
    intro w hw hxw
    have hc := (oscillator_stateTrajectory_eq_zero_iff hTk_nonneg x₀ hw).mp hxw
    have hsin := intervalIntegrable_continuous_mul_coord0 T_k 0 T_k le_rfl hTk_nonneg le_rfl
      Real.continuous_sin hw
    have hcos := intervalIntegrable_continuous_mul_coord0 T_k 0 T_k le_rfl hTk_nonneg le_rfl
      Real.continuous_cos hw
    have heq : (fun t ↦ f t * (w t).ofLp 0) =
        fun t ↦ (ε * R * Real.sin θ) * (Real.sin t * (w t).ofLp 0) +
          (ε * R * Real.cos θ) * (Real.cos t * (w t).ofLp 0) := by
      ext t; dsimp [f]; rw [Real.cos_sub]; ring
    rw [heq, intervalIntegral.integral_add (hsin.const_mul _) (hcos.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc.1, hc.2]
    ring
  have hpt_le : ∀ t ∈ Icc 0 T_k,
      |(u_k t).ofLp 0| - f t * (u_k t).ofLp 0 ≤ |(v t).ofLp 0| - f t * (v t).ofLp 0 := by
    intro t ht
    have hv_b := abs_le.mp (by simpa [norm_euclid1] using hv.2 t ht)
    let m : ℤ := ⌊(t - t₀) / Real.pi⌋
    have hm_lo : t₀ + (m : ℝ) * Real.pi ≤ t := by
      have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((t - t₀) / Real.pi))
      dsimp [m]; linarith
    have hm_hi : t < t₀ + ((m : ℝ) + 1) * Real.pi := by
      have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((t - t₀) / Real.pi))
      dsimp [m]; linarith
    have hu_val : (u_k t).ofLp 0 =
        if t - t₀ - (m : ℝ) * Real.pi < δ then (-1 : ℝ) ^ m * ε else 0 := rfl
    rw [hu_val]
    clear_value t₀ δ θ
    split_ifs with hlt
    · have habs_le : |t - θ - (m : ℝ) * Real.pi| ≤ δ / 2 :=
        abs_le.mpr ⟨by rw [hθ_def]; linarith, by rw [hθ_def]; linarith⟩
      have hcos_ge : Real.cos (δ / 2) ≤ Real.cos (t - θ - (m : ℝ) * Real.pi) := by
        rw [← Real.cos_abs (t - θ - (m : ℝ) * Real.pi)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs_le
      have hcos_shift : Real.cos (t - θ) =
          (-1 : ℝ) ^ m * Real.cos (t - θ - (m : ℝ) * Real.pi) := by
        have harg : t - θ = (t - θ - (m : ℝ) * Real.pi) + (m : ℝ) * Real.pi := by ring
        calc Real.cos (t - θ)
            = Real.cos ((t - θ - (m : ℝ) * Real.pi) + (m : ℝ) * Real.pi) :=
              congrArg Real.cos harg
          _ = (-1 : ℝ) ^ m * Real.cos (t - θ - (m : ℝ) * Real.pi) :=
              Real.cos_add_int_mul_pi _ m
      have hf_m : f t = ((-1 : ℝ) ^ m * ε) * (R * Real.cos (t - θ - (m : ℝ) * Real.pi)) := by
        dsimp [f]; rw [hcos_shift]; ac_rfl
      have h1_le : 1 ≤ R * Real.cos (t - θ - (m : ℝ) * Real.pi) := by
        dsimp [R]; rw [one_div_mul_eq_div, le_div_iff₀ hcos_half_pos]; linarith
      have hpow2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
      have hε2 : ε ^ 2 = 1 := by rcases hε_mem' with h | h <;> rw [h] <;> norm_num
      have hu2 : ((-1 : ℝ) ^ m * ε) ^ 2 = 1 := by
        calc ((-1 : ℝ) ^ m * ε) ^ 2 = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ε ^ 2 := by ring
          _ = 1 := by rw [hpow2, hε2, mul_one]
      have habs_u : |(-1 : ℝ) ^ m * ε| = 1 := by
        nlinarith [sq_abs ((-1 : ℝ) ^ m * ε), abs_nonneg ((-1 : ℝ) ^ m * ε)]
      have huv_le : ((-1 : ℝ) ^ m * ε) * (v t).ofLp 0 ≤ |(v t).ofLp 0| := by
        calc ((-1 : ℝ) ^ m * ε) * (v t).ofLp 0 ≤ |((-1 : ℝ) ^ m * ε) * (v t).ofLp 0| :=
              le_abs_self _
          _ = |(-1 : ℝ) ^ m * ε| * |(v t).ofLp 0| := abs_mul _ _
          _ = |(v t).ofLp 0| := by rw [habs_u, one_mul]
      have hv_abs_le : |(v t).ofLp 0| ≤ 1 := by
        exact abs_le.mpr hv_b
      have hgoal : |(-1 : ℝ) ^ m * ε| - f t * ((-1 : ℝ) ^ m * ε) ≤
          |(v t).ofLp 0| - f t * (v t).ofLp 0 := by
        rw [habs_u, hf_m]
        have hterm1 : 1 - (-1 : ℝ) ^ m * ε * (R * Real.cos (t - θ - (m : ℝ) * Real.pi)) *
            ((-1 : ℝ) ^ m * ε) = 1 - R * Real.cos (t - θ - (m : ℝ) * Real.pi) := by
          calc 1 - (-1 : ℝ) ^ m * ε * (R * Real.cos (t - θ - (m : ℝ) * Real.pi)) *
                ((-1 : ℝ) ^ m * ε)
              = 1 - ((-1 : ℝ) ^ m * ε) ^ 2 *
                  (R * Real.cos (t - θ - (m : ℝ) * Real.pi)) := by ring
            _ = 1 - R * Real.cos (t - θ - (m : ℝ) * Real.pi) := by rw [hu2, one_mul]
        rw [hterm1]
        have hstep1 : 1 - R * Real.cos (t - θ - (m : ℝ) * Real.pi) ≤
            |(v t).ofLp 0| - |(v t).ofLp 0| * (R * Real.cos (t - θ - (m : ℝ) * Real.pi)) := by
          nlinarith only [h1_le, hv_abs_le]
        have hstep2 : |(v t).ofLp 0| - |(v t).ofLp 0| * (R * Real.cos (t - θ - (m : ℝ) * Real.pi)) ≤
            |(v t).ofLp 0| - (-1 : ℝ) ^ m * ε * (R * Real.cos (t - θ - (m : ℝ) * Real.pi)) *
              (v t).ofLp 0 := by
          have hmul_eq : (-1 : ℝ) ^ m * ε * (R * Real.cos (t - θ - (m : ℝ) * Real.pi)) *
              (v t).ofLp 0 =
              ((-1 : ℝ) ^ m * ε * (v t).ofLp 0) * (R * Real.cos (t - θ - (m : ℝ) * Real.pi)) := by
            ring
          rw [hmul_eq]
          nlinarith only [h1_le, huv_le]
        exact hstep1.trans hstep2
      exact hgoal
    · push Not at hlt
      simp only [abs_zero, mul_zero, sub_self]
      have hs1 : δ / 2 ≤ t - θ - (m : ℝ) * Real.pi := by rw [hθ_def]; linarith
      have hs2 : t - θ - (m : ℝ) * Real.pi ≤ Real.pi - δ / 2 := by rw [hθ_def]; linarith
      have hcos_le : Real.cos (t - θ - (m : ℝ) * Real.pi) ≤ Real.cos (δ / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hs1
      have hneg_le : -Real.cos (δ / 2) ≤ Real.cos (t - θ - (m : ℝ) * Real.pi) := by
        rw [show Real.cos (t - θ - (m : ℝ) * Real.pi) =
            -Real.cos (Real.pi - (t - θ - (m : ℝ) * Real.pi)) by rw [Real.cos_pi_sub, neg_neg]]
        linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith : δ / 2 ≤ Real.pi - (t - θ - (m : ℝ) * Real.pi))]
      have hε_abs : |ε| = 1 := by rcases hε_mem' with h | h <;> rw [h] <;> norm_num
      have hcos_shift : Real.cos (t - θ) =
          (-1 : ℝ) ^ m * Real.cos (t - θ - (m : ℝ) * Real.pi) := by
        have harg : t - θ = (t - θ - (m : ℝ) * Real.pi) + (m : ℝ) * Real.pi := by ring
        calc Real.cos (t - θ)
            = Real.cos ((t - θ - (m : ℝ) * Real.pi) + (m : ℝ) * Real.pi) :=
              congrArg Real.cos harg
          _ = (-1 : ℝ) ^ m * Real.cos (t - θ - (m : ℝ) * Real.pi) :=
              Real.cos_add_int_mul_pi _ m
      have hf_abs : |f t| ≤ 1 := by
        dsimp [f]
        rw [hcos_shift, abs_mul, abs_mul, abs_mul, hε_abs, one_mul,
          abs_of_pos hR_pos, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
        dsimp [R]; rw [one_div_mul_eq_div, div_le_one hcos_half_pos]
        exact abs_le.mpr ⟨hneg_le, hcos_le⟩
      have hmul_le : f t * (v t).ofLp 0 ≤ |f t| * |(v t).ofLp 0| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg ((v t).ofLp 0)]
  have hint_f_u := intervalIntegrable_continuous_mul_coord0 T_k 0 T_k le_rfl hTk_nonneg le_rfl
    (g := f) (continuous_const.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
    hu_adm
  have hint_f_v := intervalIntegrable_continuous_mul_coord0 T_k 0 T_k le_rfl hTk_nonneg le_rfl
    (g := f) (continuous_const.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
    hv
  have hint_diff := intervalIntegral.integral_mono_on hTk_nonneg
    ((intervalIntegrable_coord0 hTk_nonneg hu_adm).abs.sub hint_f_u)
    ((intervalIntegrable_coord0 hTk_nonneg hv).abs.sub hint_f_v) hpt_le
  rw [intervalIntegral.integral_sub (intervalIntegrable_coord0 hTk_nonneg hu_adm).abs hint_f_u,
    intervalIntegral.integral_sub (intervalIntegrable_coord0 hTk_nonneg hv).abs hint_f_v,
    hf_lin u_k hu_adm hxT, hf_lin v hv hxv] at hint_diff
  simp only [costFinite_def, norm_euclid1]; linarith

/-- **Theorem 6 and Appendix A (quantized optimal horizons, switching circles, and cost
formula for the harmonic oscillator)** (`L1.tex:642-647, 946-984`): for every $x_0 \in \mathbb{R}^2$
and every $k \in \mathbb{N}$ with $1 \le k$ and $\|x_0\| \le k$, the horizon
$T_k = \text{oscillatorQuantizedHorizon}(x_0, k) \in [(k - 1)\pi, k\pi]$ and control
$u_k = \text{oscillatorQuantizedControl}(x_0, k)$ steer $x_0$ to $0$ with optimal finite-horizon
cost $\mu_{T_k}(x_0) = J_{T_k}(u_k) = k \arccos(1 - \|x_0\|^2 / (2 k^2))$. Moreover, whenever
$\|x_0\|^2 \le 2 k |x_0^1|$, every switching point $t_s = t_0 + j\pi$ or $t_s = t_0 + j\pi + \delta$
($j < k$) lies on a circle $(x^1 - m)^2 + (x^2)^2 = m^2$ centered at $(m, 0)$ of radius $|m|$
for some $m \in \mathbb{Z}$ with $|m| \le k$. -/
theorem oscillator_quantized_optimal (x₀ : EuclideanSpace ℝ (Fin 2)) {k : ℕ}
    (hk : 1 ≤ k) (hxk : ‖x₀‖ ≤ (k : ℝ)) :
    let T_k := oscillatorQuantizedHorizon x₀ k
    let u_k := oscillatorQuantizedControl x₀ k
    let t₀ := oscillatorQuantizedPhase x₀ k
    let δ := oscillatorQuantizedDelta x₀ k
    T_k ∈ Icc (((k : ℝ) - 1) * Real.pi) ((k : ℝ) * Real.pi) ∧
      IsAdmissibleControl T_k u_k ∧
      stateTrajectory oscillatorA oscillatorB x₀ u_k T_k = 0 ∧
      optCostFinite oscillatorA oscillatorB T_k x₀ = costFinite T_k u_k ∧
      costFinite T_k u_k = (k : ℝ) * Real.arccos (1 - ‖x₀‖ ^ 2 / (2 * (k : ℝ) ^ 2)) ∧
      (‖x₀‖ ^ 2 ≤ 2 * (k : ℝ) * |x₀.ofLp 0| →
        ∀ j : ℕ, j < k →
          (∃ m : ℤ, |m| ≤ (k : ℤ) ∧
            ((stateTrajectory oscillatorA oscillatorB x₀ u_k
              (t₀ + (j : ℝ) * Real.pi)).ofLp 0 - (m : ℝ)) ^ 2 +
              ((stateTrajectory oscillatorA oscillatorB x₀ u_k
                (t₀ + (j : ℝ) * Real.pi)).ofLp 1) ^ 2 = (m : ℝ) ^ 2) ∧
          (∃ m : ℤ, |m| ≤ (k : ℤ) ∧
            ((stateTrajectory oscillatorA oscillatorB x₀ u_k
              (t₀ + (j : ℝ) * Real.pi + δ)).ofLp 0 - (m : ℝ)) ^ 2 +
              ((stateTrajectory oscillatorA oscillatorB x₀ u_k
                (t₀ + (j : ℝ) * Real.pi + δ)).ofLp 1) ^ 2 = (m : ℝ) ^ 2)) := by
  intro T_k u_k t₀ δ
  obtain ⟨hTk_mem, hu_adm, hxT, hcost⟩ := oscillator_quantized_steer_and_cost hk hxk
  obtain ⟨hδ0, hδ_pi3, _, _, _, _, _, _, ht0_imp⟩ := oscillator_quantized_params hk hxk
  obtain ⟨hk_sin, hk_cos⟩ := oscillator_quantized_trig_sums hk hxk
  have hδπ : δ ≤ Real.pi := by linarith [Real.pi_pos]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hTk_nonneg : 0 ≤ T_k := le_trans (by nlinarith [Real.pi_pos]) hTk_mem.1
  refine ⟨hTk_mem, hu_adm, hxT, oscillator_quantized_optCostFinite_eq hk hxk, hcost,
    fun hwedge j hj ↦ ?_⟩
  obtain ⟨ht0_nonneg, ht0_le_pi⟩ := ht0_imp hwedge
  have hTk_eq : T_k = t₀ + ((k : ℝ) - 1) * Real.pi + δ := by
    dsimp [T_k, oscillatorQuantizedHorizon]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht0_nonneg, ht0_le_pi⟩ h
  let ε := oscillatorQuantizedSign x₀
  let ε_int : ℤ := if 0 ≤ x₀.ofLp 0 then 1 else -1
  have hε_cast : (ε_int : ℝ) = ε := by dsimp [ε_int, ε, oscillatorQuantizedSign]; split_ifs <;> simp
  let t₁ := t₀ + (j : ℝ) * Real.pi
  let t₂ := t₀ + (j : ℝ) * Real.pi + δ
  have ht₁0 : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have ht₁₂ : t₁ ≤ t₂ := by dsimp [t₁, t₂]; linarith
  have ht₂_Tk : t₂ ≤ T_k := by
    rw [hTk_eq]; dsimp [t₂]
    have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have hinit_zero : ∀ τ ∈ Ioo (0 : ℝ) t₀, uPer t₀ δ ε τ = 0 := fun τ hτ ↦
    uPer_eq_on_off hδ0 (-1) (by push_cast; linarith [hτ.1, ht0_le_pi])
      (by push_cast; linarith [hτ.2])
  have hsum_j := uPer_sum_integrals (t₀ := t₀) (ε := ε) hδ0 hδπ j
  have ht₀_le_t₁ : t₀ ≤ t₁ := by dsimp [t₁]; nlinarith [Real.pi_pos]
  have hsin_t₁ : (∫ τ in (0 : ℝ)..t₁, Real.sin τ * (u_k τ).ofLp 0) =
      (j : ℝ) * ε * (Real.cos t₀ - Real.cos (t₀ + δ)) := by
    change (∫ τ in (0 : ℝ)..t₁, Real.sin τ * uPer t₀ δ ε τ) = _
    rw [intervalIntegral_split2 (uPer_intervalIntegrable t₀ δ ε 0 t₁).1 ht0_nonneg ht₀_le_t₁,
      intervalIntegral_congr_Ioo ht0_nonneg (fun τ hτ ↦ by rw [hinit_zero τ hτ, mul_zero]),
      intervalIntegral.integral_zero, zero_add]; exact hsum_j.1
  have hcos_t₁ : (∫ τ in (0 : ℝ)..t₁, Real.cos τ * (u_k τ).ofLp 0) =
      (j : ℝ) * ε * (Real.sin (t₀ + δ) - Real.sin t₀) := by
    change (∫ τ in (0 : ℝ)..t₁, Real.cos τ * uPer t₀ δ ε τ) = _
    rw [intervalIntegral_split2 (uPer_intervalIntegrable t₀ δ ε 0 t₁).2.1 ht0_nonneg ht₀_le_t₁,
      intervalIntegral_congr_Ioo ht0_nonneg (fun τ hτ ↦ by rw [hinit_zero τ hτ, mul_zero]),
      intervalIntegral.integral_zero, zero_add]; exact hsum_j.2.1
  have hrem_sin : x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t₁, Real.sin τ * (u_k τ).ofLp 0 =
      ((k : ℝ) - (j : ℝ)) * ε * (Real.cos t₀ - Real.cos (t₀ + δ)) := by
    rw [hsin_t₁, ← hk_sin]; ring
  have hrem_cos : x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t₁, Real.cos τ * (u_k τ).ofLp 0 =
      -((k : ℝ) - (j : ℝ)) * ε * (Real.sin (t₀ + δ) - Real.sin t₀) := by
    rw [hcos_t₁]; linarith [hk_cos]
  have hc_t₁ := oscillator_stateTrajectory_coord hTk_nonneg x₀ hu_adm ht₁0 (le_trans ht₁₂ ht₂_Tk)
  let r : ℝ := ((k : ℝ) - (j : ℝ)) * ((-1 : ℝ) ^ j * ε)
  have hcos_t1 : Real.cos t₁ = (-1 : ℝ) ^ j * Real.cos t₀ := by
    dsimp [t₁]; rw [Real.cos_add_nat_mul_pi, mul_comm]
  have hsin_t1 : Real.sin t₁ = (-1 : ℝ) ^ j * Real.sin t₀ := by
    dsimp [t₁]; rw [Real.sin_add_nat_mul_pi, mul_comm]
  have hx_t₁_0 : (stateTrajectory oscillatorA oscillatorB x₀ u_k t₁).ofLp 0 =
      r * (1 - Real.cos δ) := by
    rw [hc_t₁.1, hrem_sin, hrem_cos, hcos_t1, hsin_t1]
    have hcos_diff : Real.cos t₀ * (Real.cos t₀ - Real.cos (t₀ + δ)) -
        Real.sin t₀ * (Real.sin (t₀ + δ) - Real.sin t₀) = 1 - Real.cos δ := by
      have hid := Real.sin_sq_add_cos_sq t₀; rw [Real.cos_add, Real.sin_add]
      linear_combination (1 - Real.cos δ) * hid
    dsimp [r]
    calc (-1 : ℝ) ^ j * Real.cos t₀ *
            (((k : ℝ) - (j : ℝ)) * ε * (Real.cos t₀ - Real.cos (t₀ + δ))) +
          (-1 : ℝ) ^ j * Real.sin t₀ *
            (-((k : ℝ) - (j : ℝ)) * ε * (Real.sin (t₀ + δ) - Real.sin t₀))
        = ((k : ℝ) - (j : ℝ)) * ((-1 : ℝ) ^ j * ε) *
            (Real.cos t₀ * (Real.cos t₀ - Real.cos (t₀ + δ)) -
              Real.sin t₀ * (Real.sin (t₀ + δ) - Real.sin t₀)) := by ring
      _ = ((k : ℝ) - (j : ℝ)) * ((-1 : ℝ) ^ j * ε) * (1 - Real.cos δ) := by rw [hcos_diff]
  have hx_t₁_1 : (stateTrajectory oscillatorA oscillatorB x₀ u_k t₁).ofLp 1 =
      -r * Real.sin δ := by
    rw [hc_t₁.2, hrem_sin, hrem_cos, hcos_t1, hsin_t1]
    have hsin_diff : -Real.sin t₀ * (Real.cos t₀ - Real.cos (t₀ + δ)) -
        Real.cos t₀ * (Real.sin (t₀ + δ) - Real.sin t₀) = -Real.sin δ := by
      have hid := Real.sin_sq_add_cos_sq t₀; rw [Real.cos_add, Real.sin_add]
      linear_combination -Real.sin δ * hid
    dsimp [r]
    calc -((-1 : ℝ) ^ j * Real.sin t₀) *
            (((k : ℝ) - (j : ℝ)) * ε * (Real.cos t₀ - Real.cos (t₀ + δ))) +
          (-1 : ℝ) ^ j * Real.cos t₀ *
            (-((k : ℝ) - (j : ℝ)) * ε * (Real.sin (t₀ + δ) - Real.sin t₀))
        = ((k : ℝ) - (j : ℝ)) * ((-1 : ℝ) ^ j * ε) *
            (-Real.sin t₀ * (Real.cos t₀ - Real.cos (t₀ + δ)) -
              Real.cos t₀ * (Real.sin (t₀ + δ) - Real.sin t₀)) := by ring
      _ = -(((k : ℝ) - (j : ℝ)) * ((-1 : ℝ) ^ j * ε)) * Real.sin δ := by rw [hsin_diff]; ring
  let m₁ : ℤ := (-1 : ℤ) ^ j * ε_int * ((k : ℤ) - (j : ℤ))
  have hm₁_cast : (m₁ : ℝ) = r := by dsimp [m₁, r]; push_cast; rw [hε_cast]; ring
  have hm₁_abs : |m₁| ≤ (k : ℤ) := by
    dsimp [m₁]; rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hε_int_abs : |ε_int| = 1 := by dsimp [ε_int]; split_ifs <;> simp
    rw [hε_int_abs, one_mul, abs_of_nonneg (by omega)]; omega
  refine ⟨⟨m₁, hm₁_abs, ?_⟩, ?_⟩
  · rw [hx_t₁_0, hx_t₁_1, hm₁_cast]
    have hid := Real.sin_sq_add_cos_sq δ; linear_combination (r ^ 2) * hid
  · let m₂ : ℤ := (-1 : ℤ) ^ (j + 1) * ε_int * ((k : ℤ) - (j : ℤ) - 1)
    have hm₂_abs : |m₂| ≤ (k : ℤ) := by
      dsimp [m₂]; rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hε_int_abs : |ε_int| = 1 := by dsimp [ε_int]; split_ifs <;> simp
      rw [hε_int_abs, one_mul, abs_of_nonneg (by omega)]; omega
    refine ⟨m₂, hm₂_abs, ?_⟩
    have hsin_t₂ : (∫ τ in (0 : ℝ)..t₂, Real.sin τ * (u_k τ).ofLp 0) =
        (∫ τ in (0 : ℝ)..t₁, Real.sin τ * (u_k τ).ofLp 0) +
          (-1 : ℝ) ^ j * ε * (Real.cos t₁ - Real.cos t₂) := by
      change (∫ τ in (0 : ℝ)..t₂, Real.sin τ * uPer t₀ δ ε τ) =
        (∫ τ in (0 : ℝ)..t₁, Real.sin τ * uPer t₀ δ ε τ) + _
      rw [intervalIntegral_split2 (uPer_intervalIntegrable t₀ δ ε 0 t₂).1 ht₁0 ht₁₂]
      congr 1; rw [intervalIntegral_congr_Ioo ht₁₂ (fun τ hτ ↦ by
        rw [uPer_eq_on_pulse (j : ℤ) hτ.1.le hτ.2 hδπ, zpow_natCast, mul_comm]),
        intervalIntegral.integral_const_mul, integral_sin]
    have hcos_t₂ : (∫ τ in (0 : ℝ)..t₂, Real.cos τ * (u_k τ).ofLp 0) =
        (∫ τ in (0 : ℝ)..t₁, Real.cos τ * (u_k τ).ofLp 0) +
          (-1 : ℝ) ^ j * ε * (Real.sin t₂ - Real.sin t₁) := by
      change (∫ τ in (0 : ℝ)..t₂, Real.cos τ * uPer t₀ δ ε τ) =
        (∫ τ in (0 : ℝ)..t₁, Real.cos τ * uPer t₀ δ ε τ) + _
      rw [intervalIntegral_split2 (uPer_intervalIntegrable t₀ δ ε 0 t₂).2.1 ht₁0 ht₁₂]
      congr 1; rw [intervalIntegral_congr_Ioo ht₁₂ (fun τ hτ ↦ by
        rw [uPer_eq_on_pulse (j : ℤ) hτ.1.le hτ.2 hδπ, zpow_natCast, mul_comm]),
        intervalIntegral.integral_const_mul, integral_cos]
    have hc_t₂ := oscillator_stateTrajectory_coord hTk_nonneg x₀ hu_adm (le_trans ht₁0 ht₁₂) ht₂_Tk
    have hcos_t2 : Real.cos t₂ = Real.cos t₁ * Real.cos δ - Real.sin t₁ * Real.sin δ := by
      rw [show t₂ = t₁ + δ from rfl, Real.cos_add]
    have hsin_t2 : Real.sin t₂ = Real.sin t₁ * Real.cos δ + Real.cos t₁ * Real.sin δ := by
      rw [show t₂ = t₁ + δ from rfl, Real.sin_add]
    have hid1 := Real.sin_sq_add_cos_sq t₁
    have hid_δ := Real.sin_sq_add_cos_sq δ
    have htrig1 : (Real.cos t₁ * Real.cos δ - Real.sin t₁ * Real.sin δ) ^ 2 +
        (Real.sin t₁ * Real.cos δ + Real.cos t₁ * Real.sin δ) ^ 2 = 1 := by
      linear_combination (Real.sin δ ^ 2 + Real.cos δ ^ 2) * hid1 + hid_δ
    have htrig2 : (Real.cos t₁ * Real.cos δ - Real.sin t₁ * Real.sin δ) * Real.cos t₁ +
        (Real.sin t₁ * Real.cos δ + Real.cos t₁ * Real.sin δ) * Real.sin t₁ = Real.cos δ := by
      linear_combination Real.cos δ * hid1
    have htrig3 : (Real.sin t₁ * Real.cos δ + Real.cos t₁ * Real.sin δ) * Real.cos t₁ -
        (Real.cos t₁ * Real.cos δ - Real.sin t₁ * Real.sin δ) * Real.sin t₁ = Real.sin δ := by
      linear_combination Real.sin δ * hid1
    have hx_t₂_0_rel : (stateTrajectory oscillatorA oscillatorB x₀ u_k t₂).ofLp 0 =
        Real.cos δ * (stateTrajectory oscillatorA oscillatorB x₀ u_k t₁).ofLp 0 +
          Real.sin δ * (stateTrajectory oscillatorA oscillatorB x₀ u_k t₁).ofLp 1 +
          (-1 : ℝ) ^ j * ε * (1 - Real.cos δ) := by
      rw [hc_t₂.1, hc_t₁.1, hc_t₁.2, hsin_t₂, hcos_t₂, hcos_t2, hsin_t2]
      calc _ = (Real.cos t₁ * Real.cos δ - Real.sin t₁ * Real.sin δ) *
              (x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t₁, Real.sin τ * (u_k τ).ofLp 0) +
            (Real.sin t₁ * Real.cos δ + Real.cos t₁ * Real.sin δ) *
              (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t₁, Real.cos τ * (u_k τ).ofLp 0) +
            (-1 : ℝ) ^ j * ε *
              (((Real.cos t₁ * Real.cos δ - Real.sin t₁ * Real.sin δ) ^ 2 +
                (Real.sin t₁ * Real.cos δ + Real.cos t₁ * Real.sin δ) ^ 2) -
                ((Real.cos t₁ * Real.cos δ - Real.sin t₁ * Real.sin δ) * Real.cos t₁ +
                  (Real.sin t₁ * Real.cos δ + Real.cos t₁ * Real.sin δ) * Real.sin t₁)) := by ring
        _ = _ := by rw [htrig1, htrig2]; ring
    have hx_t₂_1_rel : (stateTrajectory oscillatorA oscillatorB x₀ u_k t₂).ofLp 1 =
        -Real.sin δ * (stateTrajectory oscillatorA oscillatorB x₀ u_k t₁).ofLp 0 +
          Real.cos δ * (stateTrajectory oscillatorA oscillatorB x₀ u_k t₁).ofLp 1 +
          (-1 : ℝ) ^ j * ε * Real.sin δ := by
      rw [hc_t₂.2, hc_t₁.1, hc_t₁.2, hsin_t₂, hcos_t₂, hcos_t2, hsin_t2]
      calc _ = -(Real.sin t₁ * Real.cos δ + Real.cos t₁ * Real.sin δ) *
              (x₀.ofLp 0 - ∫ τ in (0 : ℝ)..t₁, Real.sin τ * (u_k τ).ofLp 0) +
            (Real.cos t₁ * Real.cos δ - Real.sin t₁ * Real.sin δ) *
              (x₀.ofLp 1 + ∫ τ in (0 : ℝ)..t₁, Real.cos τ * (u_k τ).ofLp 0) +
            (-1 : ℝ) ^ j * ε *
              ((Real.sin t₁ * Real.cos δ + Real.cos t₁ * Real.sin δ) * Real.cos t₁ -
                (Real.cos t₁ * Real.cos δ - Real.sin t₁ * Real.sin δ) * Real.sin t₁) := by ring
        _ = _ := by rw [htrig3]; ring
    let r₂ : ℝ := ((k : ℝ) - (j : ℝ) - 1) * ((-1 : ℝ) ^ (j + 1) * ε)
    have hm₂_cast : (m₂ : ℝ) = r₂ := by dsimp [m₂, r₂]; push_cast; rw [hε_cast]; ring
    have hr_rel : r = (-r₂ + (-1 : ℝ) ^ j * ε) := by dsimp [r, r₂]; rw [pow_add, pow_one]; ring
    rw [hx_t₂_0_rel, hx_t₂_1_rel, hx_t₁_0, hx_t₁_1, hm₂_cast, hr_rel]
    have h0_simp : Real.cos δ * ((-r₂ + (-1 : ℝ) ^ j * ε) * (1 - Real.cos δ)) +
        Real.sin δ * (-(-r₂ + (-1 : ℝ) ^ j * ε) * Real.sin δ) +
        (-1 : ℝ) ^ j * ε * (1 - Real.cos δ) - r₂ = -r₂ * Real.cos δ := by
      linear_combination (r₂ - (-1 : ℝ) ^ j * ε) * hid_δ
    have h1_simp : -Real.sin δ * ((-r₂ + (-1 : ℝ) ^ j * ε) * (1 - Real.cos δ)) +
        Real.cos δ * (-(-r₂ + (-1 : ℝ) ^ j * ε) * Real.sin δ) +
        (-1 : ℝ) ^ j * ε * Real.sin δ = r₂ * Real.sin δ := by ring
    rw [h0_simp, h1_simp]; linear_combination (r₂ ^ 2) * hid_δ


end HarmonicOscillatorQuantized

end Papers.arxiv_2404_07913

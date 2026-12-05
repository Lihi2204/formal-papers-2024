module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   Aleksei Chechkin, "Riemann-Liouville fractional Brownian motion with random Hurst exponent",
   arXiv:2410.11546, https://arxiv.org/abs/2410.11546. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2410_11546.Defs

import PaperLib.Probability.Ergodic.ParzenCriterion
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Subset
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Preliminaries on Ergodicity, Jensen's Inequality, and Kolmogorov Continuity (`arXiv:2410.11546`)

This module formalizes the probabilistic, ergodic-theoretic, convex-analytic, and path-regularity
preliminaries of Section II of Woszczek, Wyłomańska, and Chechkin (`arXiv:2410.11546v1`), together
with the centered Gaussian absolute-moment and asymptotic-equivalence identities used throughout
Sections III–V.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2410_11546.IsInvariantSet`,
  `Papers.arxiv_2410_11546.ergodic_iff_invariant_trivial`,
  `Papers.arxiv_2410_11546.pathShiftBy`,
  `Papers.arxiv_2410_11546.isStationaryProcess_iff_forall_measurePreserving_pathShiftBy`,
  `Papers.arxiv_2410_11546.isErgodicProcess_iff_ergodic_pathShiftBy_one`:
  strictly invariant measurable sets, characterization of ergodicity of measure-preserving
  dynamical systems, and canonical shift dynamics `(ℝ^ℕ, 𝔅, ℙ ∘ X⁻¹, S_t)` for discrete-time
  real-valued stochastic processes.
* `Papers.arxiv_2410_11546.parzen_ergodic_iff`: Parzen's multidimensional characteristic-function
  criterion for ergodicity of strictly stationary discrete-time real-valued processes.
* `Papers.arxiv_2410_11546.jensen_integral_Ioo`,
  `Papers.arxiv_2410_11546.jensen_concave_integral_Ioo`,
  `Papers.arxiv_2410_11546.jensen_expectation_sq_le`,
  `Papers.arxiv_2410_11546.sq_integral_lt_integral_sq_iff`:
  open-interval convex and concave Jensen inequalities for probability measures, second-moment
  Jensen bound, and strictness characterization via non-degeneracy.
* `Papers.arxiv_2410_11546.kolmogorov_continuity_Icc`,
  `Papers.arxiv_2410_11546.exists_modification_holder_lt`:
  Kolmogorov's Hölder continuity theorem on `[0, 1]` and its multi-exponent upgrade yielding a
  single continuous modification simultaneously `κ`-Hölder almost surely for all `κ ∈ (0, H₁)`.
* `Papers.arxiv_2410_11546.integral_abs_rpow_gaussianReal`,
  `Papers.arxiv_2410_11546.absMomentConst_two`,
  `Papers.arxiv_2410_11546.isEquivalent_iff_tendsto_one`,
  `Papers.arxiv_2410_11546.isEquivalent_add_of_eventually_pos`:
  centered Gaussian `q`-th absolute moments in terms of `absMomentConst` and asymptotic
  equivalence rules for ratios and positive sums.

## Source correspondence

* `main.tex` (`arXiv:2410.11546v1`):
  - Definition II.1 (`\label{ergodicitygeneral}`, `main.tex:144-147`): `IsInvariantSet`,
    `ergodic_iff_invariant_trivial`, `ergodic_iff_invariant_prob_zero_or_one`, `pathShiftBy`,
    `isStationaryProcess_iff_measurePreserving_pathShiftBy_one`,
    `isStationaryProcess_iff_forall_measurePreserving_pathShiftBy`,
    `isErgodicProcess_iff_ergodic_pathShiftBy_one`, `isErgodicProcess_iff_invariant_trivial`.
  - Theorem II.1 (`\label{parzen}`, `main.tex:156-163`): `parzen_ergodic_iff`.
  - Theorem II.2 and probability form (`\label{jensenineq}`,
    `main.tex:165-175`): `jensen_integral_Ioo`, `jensen_concave_integral_Ioo`,
    `jensen_expectation_sq_le`, `sq_integral_lt_integral_sq_iff`.
  - Theorem II.3 (`\label{kolmogorov}`, `main.tex:177-183`): `kolmogorov_continuity_Icc`,
    `exists_modification_holder_lt`.
  - Asymptotic equivalence and Gaussian `q`-th absolute moment (`main.tex:243-246`,
    `\label{q-momentfbmre}` `main.tex:367-370`): `isEquivalent_iff_tendsto_one`,
    `isEquivalent_add_of_eventually_pos`, `integral_abs_rpow_gaussianReal`, `absMomentConst_two`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2410_11546

/-! ### Invariant Sets, Ergodic Dynamical Systems, and Canonical Path-Space Shifts -/

/-- Strict invariance of a subset `A ⊆ Y` under a state-space transformation `S : Y → Y`, defined
by `S ⁻¹' A = A`. -/
def IsInvariantSet {Y : Type*} (S : Y → Y) (A : Set Y) : Prop :=
  S ⁻¹' A = A

/-- Definitional expansion of `IsInvariantSet`. -/
theorem isInvariantSet_def {Y : Type*} (S : Y → Y) (A : Set Y) :
    IsInvariantSet S A = (S ⁻¹' A = A) := by rfl

/-- Characterization of `IsInvariantSet S A` as `S ⁻¹' A = A`. -/
@[simp]
theorem isInvariantSet_iff {Y : Type*} {S : Y → Y} {A : Set Y} :
    IsInvariantSet S A ↔ S ⁻¹' A = A := by rfl

/-- A measure-preserving transformation `S : Y → Y` is ergodic with respect to `μ` if and only if
every measurable strictly `S`-invariant subset `A` satisfies `μ A = 0` or `μ (Set.univ \ A) = 0`. -/
theorem ergodic_iff_invariant_trivial {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Y → Y} (hS : MeasurePreserving S μ μ) :
    Ergodic S μ ↔
      ∀ ⦃A : Set Y⦄, MeasurableSet A → IsInvariantSet S A →
        μ A = 0 ∨ μ (Set.univ \ A) = 0 := by
  constructor
  · intro hE A hA hinv
    rw [← compl_eq_univ_sdiff]
    exact hE.measure_self_or_compl_eq_zero hA.nullMeasurableSet
      (by rw [isInvariantSet_iff.mp hinv])
  · intro htriv
    refine Ergodic.of_preimage_eq hS fun A hA hinv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    rcases htriv hA (isInvariantSet_iff.mpr hinv) with h0 | h1
    · exact Or.inl (ae_eq_empty.mpr h0)
    · refine Or.inr ?_
      rw [← compl_eq_univ_sdiff] at h1
      exact ae_eq_univ.mpr h1

/-- Zero-one formulation of ergodicity on a probability space: a measure-preserving map `S` is
ergodic if and only if every measurable strictly `S`-invariant set has probability `0` or `1`. -/
theorem ergodic_iff_invariant_prob_zero_or_one {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {S : Y → Y} (hS : MeasurePreserving S μ μ) :
    Ergodic S μ ↔
      ∀ ⦃A : Set Y⦄, MeasurableSet A → IsInvariantSet S A → μ A = 0 ∨ μ A = 1 := by
  rw [ergodic_iff_invariant_trivial hS]
  refine forall_congr' fun A ↦ imp_congr_right fun hA ↦ imp_congr_right fun _ ↦ ?_
  rw [← compl_eq_univ_sdiff, prob_compl_eq_zero_iff hA]

/-- Canonical discrete-time shift `S_t : (ℕ → ℝ) → (ℕ → ℝ)` on the trajectory space `ℝ^ℕ`,
mapping a path `f` to `s ↦ f (s + t)`. -/
def pathShiftBy (t : ℕ) (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  f (s + t)

/-- Definitional expansion of `pathShiftBy`. -/
theorem pathShiftBy_def (t : ℕ) :
    pathShiftBy t = fun (f : ℕ → ℝ) (s : ℕ) ↦ f (s + t) := by rfl

/-- Coordinate evaluation of `pathShiftBy`. -/
@[simp]
theorem pathShiftBy_apply (t : ℕ) (f : ℕ → ℝ) (s : ℕ) :
    pathShiftBy t f s = f (s + t) := by rfl

/-- Shifting trajectories by `0` is the identity map on `ℕ → ℝ`. -/
@[simp]
theorem pathShiftBy_zero : pathShiftBy 0 = id := by
  funext f s
  simp

/-- Semigroup law `S_{t₁} (S_{t₂} f) = S_{t₁ + t₂} f` for `pathShiftBy`. -/
theorem pathShiftBy_comp_pathShiftBy (t₁ t₂ : ℕ) :
    pathShiftBy t₁ ∘ pathShiftBy t₂ = pathShiftBy (t₁ + t₂) := by
  funext f s
  simp [Nat.add_assoc]

/-- The unit-step trajectory shift `pathShiftBy 1` coincides with `TauCeti.Probability.shift ℝ`. -/
theorem pathShiftBy_one_eq_shift : pathShiftBy 1 = TauCeti.Probability.shift ℝ := by rfl

/-- Iterating `pathShiftBy 1` `t` times yields `pathShiftBy t`. -/
theorem iterate_pathShiftBy_one (t : ℕ) : (pathShiftBy 1)^[t] = pathShiftBy t := by
  rw [pathShiftBy_one_eq_shift, TauCeti.Probability.shift_iterate_eq_reindex, pathShiftBy_def]

/-- Measurability of `pathShiftBy t` with respect to the product cylinder `σ`-algebra on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_pathShiftBy (t : ℕ) : Measurable (pathShiftBy t) := by
  rw [← iterate_pathShiftBy_one, pathShiftBy_one_eq_shift]
  exact TauCeti.Probability.measurable_shift_iterate t

/-- A coordinatewise `μ`-almost everywhere measurable sequence `X : ℕ → Ω → ℝ` is strictly
stationary if and only if the unit shift `pathShiftBy 1` preserves its canonical path law
`μ.map (fun ω s ↦ X s ω)`. -/
theorem isStationaryProcess_iff_measurePreserving_pathShiftBy_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) μ) :
    IsStationaryProcess X μ ↔
      MeasurePreserving (pathShiftBy 1) (μ.map fun ω s ↦ X s ω) (μ.map fun ω s ↦ X s ω) := by
  rw [isStationaryProcess_iff, pathShiftBy_one_eq_shift, ← TauCeti.Probability.pathLaw_def]
  exact and_iff_right hX

/-- A coordinatewise `μ`-almost everywhere measurable sequence `X : ℕ → Ω → ℝ` is strictly
stationary if and only if every time shift `pathShiftBy t` (`t : ℕ`) preserves its canonical path
law `μ.map (fun ω s ↦ X s ω)`. -/
theorem isStationaryProcess_iff_forall_measurePreserving_pathShiftBy {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) μ) :
    IsStationaryProcess X μ ↔
      ∀ t : ℕ,
        MeasurePreserving (pathShiftBy t) (μ.map fun ω s ↦ X s ω) (μ.map fun ω s ↦ X s ω) := by
  constructor
  · intro hstat t
    rw [← iterate_pathShiftBy_one, pathShiftBy_one_eq_shift, ← TauCeti.Probability.pathLaw_def]
    exact hstat.measurePreserving_shift_iterate t
  · intro hall
    exact (isStationaryProcess_iff_measurePreserving_pathShiftBy_one hX).mpr (hall 1)

/-- A coordinatewise `μ`-almost everywhere measurable sequence `X : ℕ → Ω → ℝ` is ergodic if and
only if the unit shift `pathShiftBy 1` is ergodic with respect to its canonical path law
`μ.map (fun ω s ↦ X s ω)`. -/
theorem isErgodicProcess_iff_ergodic_pathShiftBy_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) μ) :
    IsErgodicProcess X μ ↔ Ergodic (pathShiftBy 1) (μ.map fun ω s ↦ X s ω) := by
  rw [isErgodicProcess_iff, pathShiftBy_one_eq_shift, ← TauCeti.Probability.pathLaw_def]
  exact and_iff_right hX

/-- Canonical path-space invariant-event characterization of ergodicity for a strictly stationary
discrete-time real-valued stochastic process `X : ℕ → Ω → ℝ`. -/
theorem isErgodicProcess_iff_invariant_trivial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsStationaryProcess X μ) :
    IsErgodicProcess X μ ↔
      ∀ ⦃A : Set (ℕ → ℝ)⦄, MeasurableSet A → IsInvariantSet (pathShiftBy 1) A →
        (μ.map fun ω s ↦ X s ω) A = 0 ∨ (μ.map fun ω s ↦ X s ω) (Set.univ \ A) = 0 := by
  have hmp : MeasurePreserving (pathShiftBy 1) (μ.map fun ω s ↦ X s ω) (μ.map fun ω s ↦ X s ω) :=
    (isStationaryProcess_iff_measurePreserving_pathShiftBy_one hX.aemeasurable).mp hX
  rw [isErgodicProcess_iff_ergodic_pathShiftBy_one hX.aemeasurable,
    ergodic_iff_invariant_trivial hmp]

/-! ### Parzen's Characteristic-Function Criterion for Ergodicity -/

/-- Parzen's characteristic-function criterion: a strictly stationary real-valued discrete-time
process `X : ℕ → Ω → ℝ` on a probability space `(Ω, μ)` is ergodic if and only if for every finite
dimension `K : ℕ`, index tuple `t : Fin K → ℕ`, frequency vector `z : Fin K → ℝ`, and shift
`h : ℕ`, the Cesàro averages of joint characteristic functions of shifted differences converge to
`‖𝔼[exp(i ∑_j z_j X(t_j + h))]‖ ^ 2`. -/
theorem parzen_ergodic_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsStationaryProcess X μ) :
    IsErgodicProcess X μ ↔
      ∀ (K : ℕ) (t : Fin K → ℕ) (z : Fin K → ℝ) (h : ℕ),
        Tendsto
          (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ∑ τ ∈ Finset.range (n + 1),
            ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
              (z j : ℂ) * ((X (t j + h) ω : ℂ) - (X (t j + h + τ) ω : ℂ))) ∂μ)
          atTop
          (𝓝 ((‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
            (z j : ℂ) * (X (t j + h) ω : ℂ)) ∂μ‖ ^ 2 : ℝ) : ℂ)) := by
  rw [isErgodicProcess_iff_parzen_shift hX]
  refine forall₄_congr fun K t z h ↦ ?_
  have hpref : ∀ n : ℕ, ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = ((n + 1 : ℝ) : ℂ)⁻¹ := fun n ↦ by
    rw [one_div, Complex.ofReal_inv]
  have hlim :
      ((‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
        (z j : ℂ) * (X (t j + h) ω : ℂ)) ∂μ‖ ^ 2 : ℝ) : ℂ) =
      (‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
        (z j : ℂ) * (X (t j + h) ω : ℂ)) ∂μ‖ : ℂ) ^ 2 := by
    push_cast
    rfl
  simp_rw [hpref, hlim]

/-! ### Jensen's Inequality on Open Intervals and Variance Non-Degeneracy -/

private lemma integral_mem_Ioo_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} {f : Ω → ℝ} (hf : Integrable f μ)
    (hmem : ∀ᵐ x ∂μ, f x ∈ Set.Ioo a b) :
    (∫ x, f x ∂μ) ∈ Set.Ioo a b := by
  constructor
  · have hnonneg : 0 ≤ᵐ[μ] fun x ↦ f x - a := by
      filter_upwards [hmem] with x hx
      change 0 ≤ f x - a
      linarith [hx.1]
    have hint : Integrable (fun x ↦ f x - a) μ := hf.sub (integrable_const a)
    have hpos : 0 < ∫ x, (f x - a) ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun heq ↦ ?_
      have hzero : (fun x ↦ f x - a) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp heq.symm
      have hbot : ∀ᵐ x ∂μ, False := by
        filter_upwards [hmem, hzero] with x hx hx0
        simp only [Pi.zero_apply] at hx0
        linarith [hx.1]
      obtain ⟨_, hx⟩ := hbot.exists
      exact hx
    rw [integral_sub hf (integrable_const a), integral_const] at hpos
    simp only [probReal_univ, smul_eq_mul, one_mul] at hpos
    linarith
  · have hnonneg : 0 ≤ᵐ[μ] fun x ↦ b - f x := by
      filter_upwards [hmem] with x hx
      change 0 ≤ b - f x
      linarith [hx.2]
    have hint : Integrable (fun x ↦ b - f x) μ := (integrable_const b).sub hf
    have hpos : 0 < ∫ x, (b - f x) ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun heq ↦ ?_
      have hzero : (fun x ↦ b - f x) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp heq.symm
      have hbot : ∀ᵐ x ∂μ, False := by
        filter_upwards [hmem, hzero] with x hx hx0
        simp only [Pi.zero_apply] at hx0
        linarith [hx.2]
      obtain ⟨_, hx⟩ := hbot.exists
      exact hx
    rw [integral_sub (integrable_const b) hf, integral_const] at hpos
    simp only [probReal_univ, smul_eq_mul, one_mul] at hpos
    linarith

private lemma convexOn_Ioo_exists_supporting_slope {a b m : ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Set.Ioo a b) φ) (hm : m ∈ Set.Ioo a b) :
    ∃ k : ℝ, ∀ y ∈ Set.Ioo a b, φ m + k * (y - m) ≤ φ y := by
  let S : Set ℝ := {c | ∃ x ∈ Set.Ioo a m, c = (φ m - φ x) / (m - x)}
  have hSne : S.Nonempty := ⟨(φ m - φ ((a + m) / 2)) / (m - (a + m) / 2),
    (a + m) / 2, ⟨by linarith [hm.1], by linarith [hm.1]⟩, rfl⟩
  have hub : ∀ z ∈ Set.Ioo m b, (φ z - φ m) / (z - m) ∈ upperBounds S := by
    intro z hz c ⟨x, hx, hc⟩
    rw [hc]
    exact hφ.slope_mono_adjacent ⟨hx.1, hx.2.trans hm.2⟩ ⟨hm.1.trans hz.1, hz.2⟩ hx.2 hz.1
  have hSbdd : BddAbove S :=
    ⟨(φ ((m + b) / 2) - φ m) / ((m + b) / 2 - m),
      hub ((m + b) / 2) ⟨by linarith [hm.2], by linarith [hm.2]⟩⟩
  refine ⟨sSup S, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y m with hlt | rfl | hgt
  · have hle : (φ m - φ y) / (m - y) ≤ sSup S :=
      le_csSup hSbdd ⟨y, ⟨hy.1, hlt⟩, rfl⟩
    have hmul : φ m - φ y ≤ sSup S * (m - y) :=
      (div_le_iff₀ (sub_pos.mpr hlt)).mp hle
    linarith
  · simp
  · have hle : sSup S ≤ (φ y - φ m) / (y - m) :=
      csSup_le hSne (hub y ⟨hgt, hy.2⟩)
    have hmul : sSup S * (y - m) ≤ φ y - φ m :=
      (le_div_iff₀ (sub_pos.mpr hgt)).mp hle
    linarith

private lemma convexOn_map_integral_le_Ioo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} {f : Ω → ℝ} (hf : Integrable f μ)
    (hmem : ∀ᵐ x ∂μ, f x ∈ Set.Ioo a b) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ioo a b) φ)
    (hφf : Integrable (φ ∘ f) μ) :
    φ (∫ x, f x ∂μ) ≤ ∫ x, (φ ∘ f) x ∂μ := by
  set m : ℝ := ∫ x, f x ∂μ
  have hm : m ∈ Set.Ioo a b := integral_mem_Ioo_ae hf hmem
  obtain ⟨k, hk⟩ := convexOn_Ioo_exists_supporting_slope hφ hm
  have hsub : Integrable (fun x ↦ f x - m) μ := hf.sub (integrable_const m)
  have hmul : Integrable (fun x ↦ k * (f x - m)) μ := hsub.const_mul k
  have hlin : Integrable (fun x ↦ φ m + k * (f x - m)) μ := (integrable_const (φ m)).add hmul
  have hle : (fun x ↦ φ m + k * (f x - m)) ≤ᵐ[μ] (φ ∘ f) := by
    filter_upwards [hmem] with x hx
    exact hk (f x) hx
  have hint := integral_mono_ae hlin hφf hle
  have hlhs : ∫ x, (φ m + k * (f x - m)) ∂μ = φ m := by
    rw [integral_add (integrable_const (φ m)) hmul, integral_const_mul,
      integral_sub hf (integrable_const m), integral_const, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    change φ m + k * (m - m) = φ m
    ring
  linarith

/-- Open-interval Jensen's inequality on a probability space: if `f : Ω → ℝ` is `μ`-integrable with
`f x ∈ (a, b)` for all `x`, and `φ : ℝ → ℝ` is convex on `(a, b)` with `φ ∘ f` integrable, then
`∫ x, f x ∂μ ∈ (a, b)` and `φ (∫ x, f x ∂μ) ≤ ∫ x, (φ ∘ f) x ∂μ`. -/
theorem jensen_integral_Ioo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} {f : Ω → ℝ} (hf : Integrable f μ)
    (hmem : ∀ x, f x ∈ Set.Ioo a b) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ioo a b) φ)
    (hφf : Integrable (φ ∘ f) μ) :
    (∫ x, f x ∂μ) ∈ Set.Ioo a b ∧ φ (∫ x, f x ∂μ) ≤ ∫ x, (φ ∘ f) x ∂μ := by
  have hae : ∀ᵐ x ∂μ, f x ∈ Set.Ioo a b := Filter.Eventually.of_forall hmem
  exact ⟨integral_mem_Ioo_ae hf hae, convexOn_map_integral_le_Ioo hf hae hφ hφf⟩

/-- Concave reverse Jensen's inequality on `(a, b)` for a probability measure `μ`: if `f : Ω → ℝ`
is `μ`-integrable with `f x ∈ (a, b)` for all `x`, and `φ : ℝ → ℝ` is concave on `(a, b)` with
`φ ∘ f` integrable, then `∫ x, f x ∂μ ∈ (a, b)` and `∫ x, (φ ∘ f) x ∂μ ≤ φ (∫ x, f x ∂μ)`. -/
theorem jensen_concave_integral_Ioo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} {f : Ω → ℝ} (hf : Integrable f μ)
    (hmem : ∀ x, f x ∈ Set.Ioo a b) {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ioo a b) φ)
    (hφf : Integrable (φ ∘ f) μ) :
    (∫ x, f x ∂μ) ∈ Set.Ioo a b ∧ ∫ x, (φ ∘ f) x ∂μ ≤ φ (∫ x, f x ∂μ) := by
  have hae : ∀ᵐ x ∂μ, f x ∈ Set.Ioo a b := Filter.Eventually.of_forall hmem
  refine ⟨integral_mem_Ioo_ae hf hae, ?_⟩
  have hneg := convexOn_map_integral_le_Ioo hf hae hφ.neg hφf.neg
  have hint : ∫ x, ((-φ) ∘ f) x ∂μ = -∫ x, (φ ∘ f) x ∂μ := by
    simpa [Function.comp_def] using integral_neg (fun x ↦ (φ ∘ f) x) (μ := μ)
  rw [Pi.neg_apply, hint] at hneg
  linarith

/-- Almost-everywhere open-interval Jensen's inequality on a probability space. -/
theorem jensen_integral_Ioo_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} {f : Ω → ℝ} (hf : Integrable f μ)
    (hmem : ∀ᵐ x ∂μ, f x ∈ Set.Ioo a b) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ioo a b) φ)
    (hφf : Integrable (φ ∘ f) μ) :
    (∫ x, f x ∂μ) ∈ Set.Ioo a b ∧ φ (∫ x, f x ∂μ) ≤ ∫ x, (φ ∘ f) x ∂μ :=
  ⟨integral_mem_Ioo_ae hf hmem, convexOn_map_integral_le_Ioo hf hmem hφ hφf⟩

private lemma integral_sub_mean_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ (Y ω - ∫ ω', Y ω' ∂μ) ^ 2) μ ∧
      ∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ = (∫ ω, Y ω ^ 2 ∂μ) - (∫ ω, Y ω ∂μ) ^ 2 := by
  set m : ℝ := ∫ ω, Y ω ∂μ
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hexp : (fun ω ↦ (Y ω - m) ^ 2) = fun ω ↦ (Y ω ^ 2 - 2 * m * Y ω) + m ^ 2 := by
    ext ω
    ring
  have hint_sub : Integrable (fun ω ↦ Y ω ^ 2 - 2 * m * Y ω) μ :=
    hY2.sub (hY1.const_mul (2 * m))
  have hint : Integrable (fun ω ↦ (Y ω - m) ^ 2) μ := by
    rw [hexp]
    exact hint_sub.add (integrable_const (m ^ 2))
  refine ⟨hint, ?_⟩
  rw [hexp, integral_add hint_sub (integrable_const (m ^ 2)),
    integral_sub hY2 (hY1.const_mul (2 * m)), integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change (∫ ω, Y ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ ω, Y ω ^ 2 ∂μ) - m ^ 2
  ring

/-- Quadratic Jensen's inequality on a probability space: for any square-integrable real random
variable `Y`, `(𝔼[Y]) ^ 2 ≤ 𝔼[Y ^ 2]`. -/
theorem jensen_expectation_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    (∫ ω, Y ω ∂μ) ^ 2 ≤ ∫ ω, Y ω ^ 2 ∂μ := by
  have h := (integral_sub_mean_sq hY).2
  have hnonneg : 0 ≤ ∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  linarith

/-- Strict quadratic Jensen characterization on a probability space: for `Y ∈ L²(μ)`,
`(𝔼[Y]) ^ 2 < 𝔼[Y ^ 2]` holds if and only if `Y` is not `μ`-almost surely constant. -/
theorem sq_integral_lt_integral_sq_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    (∫ ω, Y ω ∂μ) ^ 2 < ∫ ω, Y ω ^ 2 ∂μ ↔ ¬ ∃ c : ℝ, Y =ᵐ[μ] fun _ ↦ c := by
  set m : ℝ := ∫ ω, Y ω ∂μ
  obtain ⟨hint, heq⟩ := integral_sub_mean_sq hY
  have hnonneg : 0 ≤ ∫ ω, (Y ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hlt_iff : (∫ ω, Y ω ∂μ) ^ 2 < ∫ ω, Y ω ^ 2 ∂μ ↔ ∫ ω, (Y ω - m) ^ 2 ∂μ ≠ 0 := by
    change m ^ 2 < ∫ ω, Y ω ^ 2 ∂μ ↔ _
    constructor <;> intro h
    · linarith
    · exact lt_of_le_of_ne (jensen_expectation_sq_le hY) fun hEq ↦ h (by linarith)
  rw [hlt_iff, Ne, (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (Y ω - m)) hint)]
  refine not_congr ?_
  constructor
  · intro hae
    refine ⟨m, ?_⟩
    filter_upwards [hae] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  · rintro ⟨c, hc⟩
    have hm : m = c := by
      change ∫ ω, Y ω ∂μ = c
      rw [integral_congr_ae hc, integral_const]
      simp
    filter_upwards [hc] with ω hω
    simp [hω, hm]

/-! ### Kolmogorov Continuity Theorem on `[0, 1]` and Multi-Exponent Upgrade -/

/-- Kolmogorov's continuity theorem on `[0, 1]`: if `X : Set.Icc (0 : ℝ) 1 → Ω → ℝ` is
coordinatewise measurable and satisfies `𝔼[|X(t) - X(s)| ^ q] ≤ c * |t - s| ^ (1 + ε)` for positive
constants `q, c, ε`, then `X` admits a coordinatewise measurable modification `Y` whose sample
paths are `κ`-Hölder continuous for every `κ ∈ (0, ε / q)` (both universally in `ω` and hence
`P`-almost surely). -/
theorem kolmogorov_continuity_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) {q c ε : ℝ} (hq : 0 < q) (hc : 0 < c) (hε : 0 < ε)
    (hint : ∀ s t : Set.Icc (0 : ℝ) 1, Integrable (fun ω ↦ |X t ω - X s ω| ^ q) P)
    (hbound : ∀ s t : Set.Icc (0 : ℝ) 1,
      ∫ ω, |X t ω - X s ω| ^ q ∂P ≤ c * |(t : ℝ) - (s : ℝ)| ^ (1 + ε)) :
    ∃ Y : Set.Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t, Measurable (Y t)) ∧
      IsModification P X Y ∧
      (∀ᵐ ω ∂P, ∀ κ : ℝ≥0, (κ : ℝ) ∈ Set.Ioo 0 (ε / q) →
        ∃ C : ℝ≥0, HolderWith C κ (fun t ↦ Y t ω)) ∧
      (∀ (ω : Ω) (κ : ℝ≥0), (κ : ℝ) ∈ Set.Ioo 0 (ε / q) →
        ∃ C : ℝ≥0, HolderWith C κ (fun t ↦ Y t ω)) := by
  have hα : 1 < 1 + ε := lt_add_of_pos_right 1 hε
  obtain ⟨Y, hY_meas, hprob_eq, _, _, hY_hold⟩ :=
    exists_holderModification_of_isBounded_integral (Metric.isBounded_Icc (0 : ℝ) 1) hmeas
      hq hc.le hα (fun a b ↦ hint b a) (fun a b ↦ hbound b a)
  have hmod : IsModification P X Y := by
    rw [isModification_iff]
    intro t
    have hcompl : P {ω | X t ω = Y t ω}ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_eq_fun (hmeas t) (hY_meas t))).mpr (hprob_eq t)
    exact ae_iff.mpr hcompl
  have huniv : ∀ (ω : Ω) (κ : ℝ≥0), (κ : ℝ) ∈ Set.Ioo 0 (ε / q) →
      ∃ C : ℝ≥0, HolderWith C κ (fun t ↦ Y t ω) := by
    intro ω κ hκ
    have hlt : (κ : ℝ) < (1 + ε - 1) / q := by
      simpa only [add_sub_cancel_left] using hκ.2
    exact hY_hold ω κ hlt
  exact ⟨Y, hY_meas, hmod, Filter.Eventually.of_forall huniv, huniv⟩

/-- Multi-exponent Kolmogorov continuity theorem on `[0, 1]`: if `X : Set.Icc (0 : ℝ) 1 → Ω → ℝ`
is coordinatewise measurable and for some `0 < H₁` and every `q > 1 / H₁` there exists `C_q > 0`
such that `𝔼[|X(t) - X(s)| ^ q] ≤ C_q * |t - s| ^ (q * H₁)`, then there exists a single
coordinatewise measurable modification `Y` of `X` with everywhere continuous trajectories that are
`P`-almost surely `κ`-Hölder continuous simultaneously for all `κ ∈ (0, H₁)`. -/
theorem exists_modification_holder_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) {H₁ : ℝ} (hH₁ : 0 < H₁)
    (hmom : ∀ q : ℝ, 1 / H₁ < q → ∃ C : ℝ, 0 < C ∧
      ∀ s t : Set.Icc (0 : ℝ) 1,
        Integrable (fun ω ↦ |X t ω - X s ω| ^ q) P ∧
        ∫ ω, |X t ω - X s ω| ^ q ∂P ≤ C * |(t : ℝ) - (s : ℝ)| ^ (q * H₁)) :
    ∃ Y : Set.Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t, Measurable (Y t)) ∧
      IsModification P X Y ∧
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ᵐ ω ∂P, ∀ κ : ℝ≥0, (κ : ℝ) ∈ Set.Ioo 0 H₁ →
        ∃ K : ℝ≥0, HolderWith K κ (fun t ↦ Y t ω)) := by
  let qSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / H₁
  let εSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hq_gt : ∀ n : ℕ, 1 / H₁ < qSeq n := by
    intro n
    exact div_lt_div_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) hH₁
  have hq_pos : ∀ n : ℕ, 0 < qSeq n := fun n ↦ (one_div_pos.mpr hH₁).trans (hq_gt n)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by positivity
  have hexp_eq : ∀ n : ℕ, 1 + εSeq n = qSeq n * H₁ := by
    intro n
    dsimp [qSeq, εSeq]
    rw [div_mul_cancel₀ _ hH₁.ne']
    ring
  have hexists_n : ∀ n : ℕ, ∃ Yn : Set.Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t, Measurable (Yn t)) ∧
      IsModification P X Yn ∧
      (∀ (ω : Ω) (κ : ℝ≥0), (κ : ℝ) ∈ Set.Ioo 0 (εSeq n / qSeq n) →
        ∃ C : ℝ≥0, HolderWith C κ (fun t ↦ Yn t ω)) := by
    intro n
    obtain ⟨Cn, hCn_pos, hCn_bd⟩ := hmom (qSeq n) (hq_gt n)
    obtain ⟨Yn, hYn_meas, hYn_mod, _, hYn_hold⟩ :=
      kolmogorov_continuity_Icc hmeas (hq_pos n) hCn_pos (hε_pos n)
        (fun s t ↦ (hCn_bd s t).1)
        (fun s t ↦ by rw [hexp_eq n]; exact (hCn_bd s t).2)
    exact ⟨Yn, hYn_meas, hYn_mod, hYn_hold⟩
  choose YSeq hYSeq_meas hYSeq_mod hYSeq_hold using hexists_n
  have hYSeq_cont : ∀ (n : ℕ) (ω : Ω), Continuous (fun t ↦ YSeq n t ω) := by
    intro n ω
    have hrat_pos : 0 < εSeq n / qSeq n := div_pos (hε_pos n) (hq_pos n)
    let κ₀ : ℝ≥0 := Real.toNNReal (εSeq n / (2 * qSeq n))
    have hκ₀_coe : (κ₀ : ℝ) = εSeq n / (2 * qSeq n) := Real.coe_toNNReal _ (by positivity)
    have hκ₀_pos : 0 < (κ₀ : ℝ) := by
      rw [hκ₀_coe]
      positivity
    have hκ₀_mem : (κ₀ : ℝ) ∈ Set.Ioo 0 (εSeq n / qSeq n) := by
      refine ⟨hκ₀_pos, ?_⟩
      rw [hκ₀_coe]
      have : εSeq n / (2 * qSeq n) = (εSeq n / qSeq n) / 2 := by
        rw [mul_comm 2, div_mul_eq_div_div]
      linarith
    obtain ⟨C₀, hC₀⟩ := hYSeq_hold n ω κ₀ hκ₀_mem
    exact hC₀.continuous (NNReal.coe_pos.mp hκ₀_pos)
  have hindist : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) 1, YSeq 0 t ω = YSeq n t ω := by
    intro n
    exact ((hYSeq_mod 0).symm.trans (hYSeq_mod n)).indistinguishable_of_continuous
      (Filter.Eventually.of_forall (hYSeq_cont 0))
      (Filter.Eventually.of_forall (hYSeq_cont n))
  have hae_all : ∀ᵐ ω ∂P, ∀ n : ℕ, (fun t ↦ YSeq 0 t ω) = (fun t ↦ YSeq n t ω) := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hindist n] with ω hω
    funext t
    exact hω t
  refine ⟨YSeq 0, hYSeq_meas 0, hYSeq_mod 0, hYSeq_cont 0, ?_⟩
  filter_upwards [hae_all] with ω hω κ hκ
  obtain ⟨hκ_pos, hκ_lt⟩ := hκ
  have hsub_pos : 0 < H₁ - (κ : ℝ) := sub_pos.mpr hκ_lt
  obtain ⟨n, hn⟩ := exists_nat_gt (H₁ / (H₁ - (κ : ℝ)))
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt_n2 : H₁ / (H₁ - (κ : ℝ)) < (n : ℝ) + 2 := by
    linarith [hn]
  have hdiv_lt : H₁ / ((n : ℝ) + 2) < H₁ - (κ : ℝ) := by
    rw [div_lt_iff₀ hn2_pos]
    have hmul := (div_lt_iff₀ hsub_pos).mp hlt_n2
    linarith
  have hrat_eq : εSeq n / qSeq n = H₁ - H₁ / ((n : ℝ) + 2) := by
    dsimp [εSeq, qSeq]
    rw [div_div_eq_mul_div]
    field_simp [hn2_pos.ne']
    ring
  have hκ_mem_n : (κ : ℝ) ∈ Set.Ioo 0 (εSeq n / qSeq n) := by
    refine ⟨hκ_pos, ?_⟩
    rw [hrat_eq]
    linarith
  obtain ⟨K, hK⟩ := hYSeq_hold n ω κ hκ_mem_n
  exact ⟨K, hω n ▸ hK⟩

/-! ### Centered Gaussian Absolute Moments and Asymptotic Equivalence Helpers -/

/-- Strict positivity of the standard normal absolute moment factor `c_q` for `q > -1`. -/
theorem absMomentConst_pos {q : ℝ} (hq : -1 < q) : 0 < absMomentConst q := by
  rw [absMomentConst_apply]
  have h1 : 0 < (2 : ℝ) ^ (q / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have h2 : 0 < Real.Gamma ((q + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- At order `q = 0`, the standard normal absolute moment constant `c_0` equals `1`. -/
theorem absMomentConst_zero : absMomentConst 0 = 1 := by
  rw [absMomentConst_apply]
  have h0 : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [zero_div, Real.rpow_zero, one_mul, h0, Real.Gamma_one_half_eq,
    div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

/-- At order `q = 2`, the standard normal absolute moment constant `c_2` equals `1`. -/
theorem absMomentConst_two : absMomentConst 2 = 1 := by
  rw [absMomentConst_apply]
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have h32 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by ring
  rw [h1, Real.rpow_one, h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]

/-- Integrability of `x ↦ |x| ^ q` (`0 < q`) under `gaussianReal 0 v`. -/
theorem integrable_abs_rpow_id_gaussianReal (v : ℝ≥0) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (gaussianReal 0 v) := by
  let p : ℝ≥0 := Real.toNNReal q
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    simp [p, hq]
  have hptop : (p : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hmem : MemLp (id : ℝ → ℝ) p (gaussianReal 0 v) := memLp_id_gaussianReal p
  have hint := hmem.integrable_norm_rpow hp0 hptop
  have hp_toReal : (p : ℝ≥0∞).toReal = q := by
    simp [p, Real.coe_toNNReal q hq.le]
  simpa only [id_eq, Real.norm_eq_abs, hp_toReal] using hint

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hsplit := (integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf).symm
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := compl_Ioi
  have hneg : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [integral_Iic_eq_integral_Iio]
    have hmap : Measure.map Neg.neg (volume : Measure ℝ) = volume := Measure.map_neg_eq_self volume
    have h1 : ∫ x in Set.Iio (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
      have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
      simpa only [hmap, hpre] using
        hemb.setIntegral_map (μ := (volume : Measure ℝ)) f (Set.Iio (0 : ℝ))
    simpa only [heven] using h1
  rw [hsplit, hcompl, hneg, two_mul]

/-- Closed-form `q`-th absolute moment (`0 < q`) of `gaussianReal 0 v`:
`∫ x, |x| ^ q ∂(gaussianReal 0 v) = absMomentConst q * v ^ (q / 2)`. -/
theorem integral_abs_rpow_id_gaussianReal (v : ℝ≥0) {q : ℝ} (hq : 0 < q) :
    ∫ x : ℝ, |x| ^ q ∂(gaussianReal 0 v) = absMomentConst q * (v : ℝ) ^ (q / 2) := by
  by_cases hv : v = 0
  · subst hv
    have hq2 : q / 2 ≠ 0 := div_ne_zero hq.ne' two_ne_zero
    simp [gaussianReal_zero_var, Real.zero_rpow hq.ne', Real.zero_rpow hq2]
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hint_g : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v x * |x| ^ q) := by
      have hint0 := integrable_abs_rpow_id_gaussianReal v hq
      rw [gaussianReal_of_var_ne_zero 0 hv,
        integrable_withDensity_iff (measurable_gaussianPDF 0 v)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint0
      simpa only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v _),
        smul_eq_mul, mul_comm (|_| ^ q)] using hint0
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul]
    rw [integral_even_eq_two_mul_Ioi hint_g (fun x ↦ by simp [gaussianPDFReal_def])]
    have hcongr :
        ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 v x * |x| ^ q =
          (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            ∫ x in Set.Ioi (0 : ℝ), x ^ q * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      simp only [gaussianPDFReal_def, abs_of_pos hx, sub_zero]
      rw [show -x ^ 2 / (2 * (v : ℝ)) = -(2 * (v : ℝ))⁻¹ * x ^ 2 by ring]
      ring
    rw [hcongr]
    have hb : 0 < (2 * (v : ℝ))⁻¹ := inv_pos.mpr (by positivity)
    have hgamma := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := (2 * (v : ℝ))⁻¹)
      zero_lt_two (by linarith) hb
    have hcongr2 :
        ∫ x in Set.Ioi (0 : ℝ), x ^ q * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2) =
          ∫ x in Set.Ioi (0 : ℝ), x ^ q * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ (2 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_two]
    rw [hcongr2, hgamma, absMomentConst_apply]
    have h2v_pos : 0 < 2 * (v : ℝ) := by positivity
    have hpow_inv : ((2 * (v : ℝ))⁻¹) ^ (-(q + 1) / 2) = (2 * (v : ℝ)) ^ ((q + 1) / 2) := by
      rw [Real.inv_rpow h2v_pos.le, ← Real.rpow_neg h2v_pos.le]
      congr 1
      ring
    have hsqrt_split :
        Real.sqrt (2 * Real.pi * (v : ℝ)) =
          Real.sqrt (2 * (v : ℝ)) * Real.sqrt Real.pi := by
      rw [show 2 * Real.pi * (v : ℝ) = (2 * (v : ℝ)) * Real.pi by ring,
        Real.sqrt_mul h2v_pos.le]
    have hpow_split :
        (2 * (v : ℝ)) ^ ((q + 1) / 2) =
          (2 : ℝ) ^ (q / 2) * (v : ℝ) ^ (q / 2) * Real.sqrt (2 * (v : ℝ)) := by
      rw [show (q + 1) / 2 = q / 2 + 1 / 2 by ring, Real.rpow_add h2v_pos,
        Real.mul_rpow zero_le_two hv_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt2v_ne : Real.sqrt (2 * (v : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr h2v_pos
    have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [hpow_inv, hsqrt_split, hpow_split]
    field_simp [hsqrt2v_ne, hsqrtpi_ne]

/-- Centered Gaussian `q`-th absolute moment formula (`0 ≤ σ`, `0 < q`): if `Z : Ω → ℝ` has law
`gaussianReal 0 ((σ ^ 2).toNNReal)` under `P`, then `|Z| ^ q` is `P`-integrable and
`∫ ω, |Z ω| ^ q ∂P = absMomentConst q * σ ^ q`. -/
theorem integral_abs_rpow_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {σ q : ℝ} (hσ : 0 ≤ σ) (hq : 0 < q)
    (hZ : HasLaw Z (gaussianReal 0 ((σ ^ 2).toNNReal)) P) :
    Integrable (fun ω ↦ |Z ω| ^ q) P ∧ ∫ ω, |Z ω| ^ q ∂P = absMomentConst q * σ ^ q := by
  let v : ℝ≥0 := (σ ^ 2).toNNReal
  let φ : ℝ → ℝ := fun x ↦ |x| ^ q
  have hφ_meas : AEStronglyMeasurable φ (gaussianReal 0 v) := by
    have hcont : Continuous φ :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hq.le)
    exact hcont.aestronglyMeasurable
  have hint_id : Integrable φ (gaussianReal 0 v) := integrable_abs_rpow_id_gaussianReal v hq
  have hint_Z : Integrable (φ ∘ Z) P := by
    rw [← hZ.map_eq] at hint_id hφ_meas
    exact (integrable_map_measure hφ_meas hZ.aemeasurable).mp hint_id
  have heq : ∫ ω, (φ ∘ Z) ω ∂P = absMomentConst q * σ ^ q := by
    rw [hZ.integral_comp hφ_meas, integral_abs_rpow_id_gaussianReal v hq]
    have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
    rw [hv_coe, ← Real.rpow_two σ, ← Real.rpow_mul hσ]
    congr 2
    ring
  exact ⟨hint_Z, heq⟩

/-- Integrability component of `integral_abs_rpow_gaussianReal`. -/
theorem integrable_abs_rpow_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {σ q : ℝ} (hσ : 0 ≤ σ) (hq : 0 < q)
    (hZ : HasLaw Z (gaussianReal 0 ((σ ^ 2).toNNReal)) P) :
    Integrable (fun ω ↦ |Z ω| ^ q) P :=
  (integral_abs_rpow_gaussianReal hσ hq hZ).1

/-- Expectation identity component of `integral_abs_rpow_gaussianReal`. -/
theorem integral_abs_rpow_eq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {σ q : ℝ} (hσ : 0 ≤ σ) (hq : 0 < q)
    (hZ : HasLaw Z (gaussianReal 0 ((σ ^ 2).toNNReal)) P) :
    ∫ ω, |Z ω| ^ q ∂P = absMomentConst q * σ ^ q :=
  (integral_abs_rpow_gaussianReal hσ hq hZ).2

/-- Ratio characterization of asymptotic equivalence `f ~[l] g` for real-valued functions when `g`
is eventually nonzero along `l`: `f ~[l] g ↔ Tendsto (fun x ↦ f x / g x) l (𝓝 1)`. -/
theorem isEquivalent_iff_tendsto_one {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hg : ∀ᶠ x in l, g x ≠ 0) :
    f ~[l] g ↔ Tendsto (fun x ↦ f x / g x) l (𝓝 1) :=
  Asymptotics.isEquivalent_iff_tendsto_one hg

/-- Asymptotic equivalence of sums of functions whose comparison scales are eventually nonnegative
along `l`. -/
theorem isEquivalent_add_of_eventually_nonneg {α : Type*} {l : Filter α} {f₁ g₁ f₂ g₂ : α → ℝ}
    (hf₁ : f₁ ~[l] g₁) (hf₂ : f₂ ~[l] g₂)
    (hg₁ : ∀ᶠ x in l, 0 ≤ g₁ x) (hg₂ : ∀ᶠ x in l, 0 ≤ g₂ x) :
    (fun x ↦ f₁ x + f₂ x) ~[l] (fun x ↦ g₁ x + g₂ x) := by
  let g₁' : α → ℝ := fun x ↦ max (g₁ x) 0
  let g₂' : α → ℝ := fun x ↦ max (g₂ x) 0
  have heq₁ : g₁ =ᶠ[l] g₁' := hg₁.mono fun x hx ↦ (max_eq_left hx).symm
  have heq₂ : g₂ =ᶠ[l] g₂' := hg₂.mono fun x hx ↦ (max_eq_left hx).symm
  have hsum : (g₁' + g₂') =ᶠ[l] (g₁ + g₂) := (heq₁.symm).add (heq₂.symm)
  exact ((hf₁.trans_eventuallyEq heq₁).add_add_of_nonneg
    (fun x ↦ le_max_right _ _) (fun x ↦ le_max_right _ _)
    (hf₂.trans_eventuallyEq heq₂)).trans_eventuallyEq hsum

/-- Asymptotic equivalence of sums of functions whose comparison scales are eventually strictly
positive along `l`. -/
theorem isEquivalent_add_of_eventually_pos {α : Type*} {l : Filter α} {f₁ g₁ f₂ g₂ : α → ℝ}
    (hf₁ : f₁ ~[l] g₁) (hf₂ : f₂ ~[l] g₂)
    (hg₁ : ∀ᶠ x in l, 0 < g₁ x) (hg₂ : ∀ᶠ x in l, 0 < g₂ x) :
    (fun x ↦ f₁ x + f₂ x) ~[l] (fun x ↦ g₁ x + g₂ x) :=
  isEquivalent_add_of_eventually_nonneg hf₁ hf₂ (hg₁.mono fun _ h ↦ h.le)
    (hg₂.mono fun _ h ↦ h.le)

/-- Dominant-term asymptotic equivalence for a sum when the second comparison scale is little-`o`
of the first: if `f₁ ~[l] g₁`, `f₂ ~[l] g₂`, and `g₂ =o[l] g₁`, then `(f₁ + f₂) ~[l] g₁`. -/
theorem isEquivalent_add_left_of_isLittleO {α : Type*} {l : Filter α} {f₁ g₁ f₂ g₂ : α → ℝ}
    (hf₁ : f₁ ~[l] g₁) (hf₂ : f₂ ~[l] g₂) (h21 : g₂ =o[l] g₁) :
    (fun x ↦ f₁ x + f₂ x) ~[l] g₁ :=
  hf₁.add_isLittleO (hf₂.trans_isLittleO h21)

/-- Dominant-term asymptotic equivalence for a sum when the first comparison scale is little-`o`
of the second: if `f₁ ~[l] g₁`, `f₂ ~[l] g₂`, and `g₁ =o[l] g₂`, then `(f₁ + f₂) ~[l] g₂`. -/
theorem isEquivalent_add_right_of_isLittleO {α : Type*} {l : Filter α} {f₁ g₁ f₂ g₂ : α → ℝ}
    (hf₁ : f₁ ~[l] g₁) (hf₂ : f₂ ~[l] g₂) (h12 : g₁ =o[l] g₂) :
    (fun x ↦ f₁ x + f₂ x) ~[l] g₂ :=
  (hf₁.trans_isLittleO h12).add_isEquivalent hf₂

end Papers.arxiv_2410_11546

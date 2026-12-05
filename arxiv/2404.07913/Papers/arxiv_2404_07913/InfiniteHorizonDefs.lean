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

public import Papers.arxiv_2404_07913.Continuity
public import Papers.arxiv_2404_07913.Uniqueness
public import PaperLib.Analysis.ODE.HyperbolicLinear

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Infinite-Horizon $L^1$-Optimal Control and Hyperbolic Reduction

Formalization of Section 3 (`\section{Infinite Horizon}`, lines 364–464) of Andrei Agrachev and
Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07913».IsOptimalInf`: infinite-horizon $L^1$-optimality predicate.
- `Papers.«arxiv-2404.07913».isOpen_attainableSetInf`,
  `Papers.«arxiv-2404.07913».convex_attainableSetInf`: openness and convexity of
  $\mathcal{A}_\infty$ (`L1.tex:370`).
- `Papers.«arxiv-2404.07913».optCostInf_eq_iInf_optCostFinite`: Proposition 4 (`L1.tex:376–377`),
  $\mu_\infty(x_0) = \inf_{T > 0,\, x_0 \in \mathcal{A}_T} \mu_T(x_0)$.
- `Papers.«arxiv-2404.07913».unstableSubspace`, `Papers.«arxiv-2404.07913».stableSubspace`,
  `Papers.«arxiv-2404.07913».hyperbolicUnstableProj`,
  `Papers.«arxiv-2404.07913».unstableInputMatrix`,
  `Papers.«arxiv-2404.07913».exists_hyperbolic_exp_bounds`: hyperbolic spectral decomposition,
  invariant subspaces $E^+ \oplus E^- = \mathbb{R}^n$, exponential dichotomy estimates, and
  unstable projected system (`L1.tex:391–402`).
- `Papers.«arxiv-2404.07913».exists_optimalControlInf_of_isSpectrallyHyperbolic`,
  `Papers.«arxiv-2404.07913».ae_eq_of_isOptimalInf_of_isSpectrallyHyperbolic`: Theorem 3
  (`L1.tex:403–406`), existence, finite-time support, and a.e.-uniqueness of infinite-horizon
  optimal controls for hyperbolic systems.
- `Papers.«arxiv-2404.07913».continuousOn_optCostInf`: Corollary 2 (`L1.tex:442–443`), continuity
  of $\mu_\infty$ on $\mathcal{A}_\infty$ for hyperbolic systems.
- `Papers.«arxiv-2404.07913».isBounded_adjoint_ball`: Lemma 3 (`L1.tex:456–458`).
- `Papers.«arxiv-2404.07913».optimalInf_iff_normalPMP_of_antiHurwitz`,
  `Papers.«arxiv-2404.07913».optimalInf_iff_isNormalExtremal_of_antiHurwitz_of_eq_zero_gt`:
  Theorem 4 (`L1.tex:447–449`), Pontryagin characterization of infinite-horizon optimality when
  $E^+ = \mathbb{R}^n$.

## Source correspondence

Formalizes lines 364–464 of `L1.tex`.
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2404_07913

/-! ### Exponential Matrix Algebra and Infinite-Horizon Helpers -/

section Helpers

variable {n m : ℕ}

/-- Semigroup property `exp((s + t) • A) = exp(s • A) ∘ exp(t • A)` on Euclidean space. -/
theorem matCLM_exp_add (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matCLM (exp ((s + t) • A)) x = matCLM (exp (s • A)) (matCLM (exp (t • A)) x) := by
  have hcomm : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm, matCLM_mul]

/-- Cancellation `exp((-t) • A) (exp(t • A) x) = x`. -/
theorem matCLM_exp_neg_cancel (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matCLM (exp ((-t) • A)) (matCLM (exp (t • A)) x) = x := by
  rw [← matCLM_exp_add, neg_add_cancel, zero_smul, exp_zero, matCLM_one,
    ContinuousLinearMap.id_apply]

/-- Matrix exponential commutes with block reindexing. -/
theorem exp_reindex_eq {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
    exp (M.reindex e e) = (exp M).reindex e e := by
  let φ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ →+* Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.reindexAlgEquiv ℝ ℝ e).toRingHom
  have hcont : Continuous φ := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  open scoped Matrix.Norms.Operator in
  let +nondep : NormedAlgebra ℚ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
    .restrictScalars ℚ ℝ _
  open scoped Matrix.Norms.Operator in
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  exact (NormedSpace.map_exp φ hcont M).symm

/-- Restricting an infinite-horizon admissible control to `[0, T]` yields a finite-horizon
admissible control. -/
theorem isAdmissibleControl_of_inf {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControlInf u) :
    IsAdmissibleControl T u :=
  ⟨hu.1.mono_set Icc_subset_Ici_self |>.aestronglyMeasurable, fun t ht ↦ hu.2 t ht.1⟩

/-- Every finite-horizon admissible control on `[0, T]` is Bochner-integrable on `Icc 0 T`. -/
theorem integrableOn_Icc_of_isAdmissibleControl {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u) :
    IntegrableOn u (Icc 0 T) :=
  IntegrableOn.of_bound measure_Icc_lt_top hu.1 1
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.2 t ht)

/-- Concatenation of an admissible control `u₁` on `[0, T₁]` and `u₂` on `[0, T₂ - T₁]` is
admissible on `[0, T₂]`. -/
theorem isAdmissibleControl_splice {T₁ T₂ : ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} (hu₁ : IsAdmissibleControl T₁ u₁)
    (hu₂ : IsAdmissibleControl (T₂ - T₁) u₂) :
    IsAdmissibleControl T₂ (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)) := by
  classical
  let w : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  have hw₂ : AEStronglyMeasurable (fun t ↦ u₂ (t - T₁)) (volume.restrict (Icc T₁ T₂)) := by
    have hm : Measurable (fun t : ℝ ↦ t - T₁) := measurable_sub_const T₁
    refine hu₂.1.comp_quasiMeasurePreserving
      ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
    rw [Measure.restrict_apply hs] at h0
    have hpre : (fun t : ℝ ↦ t - T₁) ⁻¹' s ∩ Icc T₁ T₂ =
        (fun t : ℝ ↦ t - T₁) ⁻¹' (s ∩ Icc 0 (T₂ - T₁)) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun ⟨ht, h1, h2⟩ ↦ ⟨ht, by linarith, by linarith⟩,
        fun ⟨ht, h1, h2⟩ ↦ ⟨ht, by linarith, by linarith⟩⟩
    rw [hpre, ← Measure.map_apply hm (hs.inter measurableSet_Icc),
      (measurePreserving_sub_right volume T₁).map_eq, h0]
  have hw_eq : w = (Iic T₁).indicator u₁ + (Ioi T₁).indicator (fun t ↦ u₂ (t - T₁)) := by
    ext t i; by_cases ht : t ≤ T₁
    · simp [w, ht, Set.indicator_of_mem]
    · simp [w, ht, Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_not_ge ht))]
  have hmeas : AEStronglyMeasurable w (volume.restrict (Icc 0 T₂)) := by
    rw [hw_eq]
    refine AEStronglyMeasurable.add ?_ ?_
    · rw [aestronglyMeasurable_indicator_iff measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic]
      exact hu₁.1.mono_measure (Measure.restrict_mono
        (show Iic T₁ ∩ Icc 0 T₂ ⊆ Icc 0 T₁ from fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl)
    · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi]
      exact hw₂.mono_measure (Measure.restrict_mono
        (show Ioi T₁ ∩ Icc 0 T₂ ⊆ Icc T₁ T₂ from fun _ ht ↦ ⟨ht.1.le, ht.2.2⟩) le_rfl)
  refine ⟨hmeas, fun t ht ↦ ?_⟩
  by_cases ht₁ : t ≤ T₁
  · simp only [ht₁, ↓reduceIte]; exact hu₁.2 t ⟨ht.1, ht₁⟩
  · simp only [ht₁, ↓reduceIte]; exact hu₂.2 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩

/-- Splicing `u₁` on `[0, T₁]` with `u₂` steering `x(T₁; x₀, u₁)` to `0` in time `T₂ - T₁` steers
`x₀` to `0` at time `T₂`. -/
theorem stateTrajectory_splice_eq_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu₁ : IsAdmissibleControl T₁ u₁) (hu₂ : IsAdmissibleControl (T₂ - T₁) u₂)
    (hsteer₂ : stateTrajectory A B (stateTrajectory A B x₀ u₁ T₁) u₂ (T₂ - T₁) = 0) :
    stateTrajectory A B x₀ (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)) T₂ = 0 := by
  let w := fun t : ℝ ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  have hw := isAdmissibleControl_splice hu₁ hu₂
  rw [stateTrajectory_eq_zero_iff]
  have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) (hT₁.trans hT₁₂) hw
  have hint1 := hint.mono_set (by
    rw [uIcc_of_le hT₁, uIcc_of_le (hT₁.trans hT₁₂)]; exact Icc_subset_Icc_right hT₁₂)
  have hint2 := hint.mono_set (by
    rw [uIcc_of_le hT₁₂, uIcc_of_le (hT₁.trans hT₁₂)]; exact Icc_subset_Icc_left hT₁)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : (∫ τ in (0 : ℝ)..T₁, matCLM (exp ((-τ) • A) * B) (w τ)) =
      matCLM (exp ((-T₁) • A)) (stateTrajectory A B x₀ u₁ T₁) - x₀ := by
    have hc : (∫ τ in (0 : ℝ)..T₁, matCLM (exp ((-τ) • A) * B) (w τ)) =
        ∫ τ in (0 : ℝ)..T₁, matCLM (exp ((-τ) • A) * B) (u₁ τ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hT₁] at hτ; simp [w, hτ.2]
    rw [hc, stateTrajectory_def, matCLM_exp_neg_cancel, add_sub_cancel_left]
  have h2 : (∫ τ in T₁..T₂, matCLM (exp ((-τ) • A) * B) (w τ)) =
      matCLM (exp ((-T₁) • A)) (-stateTrajectory A B x₀ u₁ T₁) := by
    have hst := (stateTrajectory_eq_zero_iff A B (stateTrajectory A B x₀ u₁ T₁) u₂
      (T₂ - T₁)).mp hsteer₂
    have hst' : -stateTrajectory A B x₀ u₁ T₁ =
        ∫ τ in (0 : ℝ)..(T₂ - T₁), matCLM (exp ((-τ) • A) * B) (u₂ τ) := by
      rw [hst, neg_neg]
    rw [hst', ← (matCLM (exp ((-T₁) • A))).intervalIntegral_comp_comm
      (intervalIntegrable_exp_mul_control (A := A) (B := B) (sub_nonneg.mpr hT₁₂) hu₂)]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun τ ↦ matCLM (exp ((-τ) • A) * B) (w τ)) T₁ (a := 0) (b := T₂ - T₁)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp, intervalIntegral.integral_of_le (sub_nonneg.mpr hT₁₂),
      intervalIntegral.integral_of_le (sub_nonneg.mpr hT₁₂)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hgt : ¬ (T₁ + s ≤ T₁) := by linarith [hs.1]
    simp only [w, hgt, ↓reduceIte, add_sub_cancel_left, ← matCLM_mul]
    congr 2
    have hcomm : Commute ((-T₁) • A) ((-s) • A) :=
      ((Commute.refl A).smul_left (-T₁)).smul_right (-s)
    rw [show -(T₁ + s) = -T₁ + -s by ring, add_smul,
      Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_assoc]
  rw [h1, h2, map_neg]; abel

/-- The finite-horizon $L^1$ cost of a spliced control equals the sum of the two segment costs. -/
theorem costFinite_splice {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} (hu₁ : IsAdmissibleControl T₁ u₁)
    (hu₂ : IsAdmissibleControl (T₂ - T₁) u₂) :
    costFinite T₂ (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)) =
      costFinite T₁ u₁ + costFinite (T₂ - T₁) u₂ := by
  let w := fun t : ℝ ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  have hnorm := ((isAdmissibleControl_splice hu₁ hu₂).intervalIntegrable
    (hT₁.trans hT₁₂)).norm
  have hn1 := hnorm.mono_set (by
    rw [uIcc_of_le hT₁, uIcc_of_le (hT₁.trans hT₁₂)]; exact Icc_subset_Icc_right hT₁₂)
  have hn2 := hnorm.mono_set (by
    rw [uIcc_of_le hT₁₂, uIcc_of_le (hT₁.trans hT₁₂)]; exact Icc_subset_Icc_left hT₁)
  rw [costFinite_def, ← intervalIntegral.integral_add_adjacent_intervals hn1 hn2]
  have h1 : (∫ t in (0 : ℝ)..T₁, ‖w t‖) = costFinite T₁ u₁ :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hT₁] at ht; simp [w, ht.2]
  have h2 : (∫ t in T₁..T₂, ‖w t‖) = costFinite (T₂ - T₁) u₂ := by
    have hcomp := intervalIntegral.integral_comp_add_left (fun t ↦ ‖w t‖) T₁
      (a := 0) (b := T₂ - T₁)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp, costFinite_def, intervalIntegral.integral_of_le (sub_nonneg.mpr hT₁₂),
      intervalIntegral.integral_of_le (sub_nonneg.mpr hT₁₂)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hgt : ¬ (T₁ + s ≤ T₁) := by linarith [hs.1]
    simp [w, hgt]
  rw [h1, h2]

/-- Zero-extension of an admissible control on `[0, T]` belongs to `𝒰_∞`. -/
theorem isAdmissibleControlInf_extendControlByZero {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u) :
    IsAdmissibleControlInf (extendControlByZero T u) := by
  classical
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hind : IntegrableOn ((Icc 0 T).indicator u) (Ici 0) :=
      (integrableOn_Icc_of_isAdmissibleControl hu).integrable_indicator
        measurableSet_Icc |>.integrableOn
    refine hind.congr_fun (fun t (ht : 0 ≤ t) ↦ ?_) measurableSet_Ici
    by_cases htT : t ≤ T
    · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht, htT⟩), extendControlByZero_of_le htT]
    · rw [Set.indicator_of_notMem (h := fun (h : t ∈ Icc 0 T) ↦ htT h.2),
        extendControlByZero_of_gt (lt_of_not_ge htT)]
  · by_cases htT : t ≤ T
    · rw [extendControlByZero_of_le htT]; exact hu.2 t ⟨ht, htT⟩
    · rw [extendControlByZero_of_gt (lt_of_not_ge htT)]; simp

/-- Extending an admissible control on `[0, T]` (`0 ≤ T`) by zero preserves its $L^1$ cost. -/
theorem costInf_extendControlByZero {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    costInf (extendControlByZero T u) = costFinite T u := by
  rw [costInf_def, costFinite_def, intervalIntegral.integral_of_le hT]
  have hind : (∫ t in Ici (0 : ℝ), ‖extendControlByZero T u t‖) =
      ∫ t in Ici (0 : ℝ), (Ioc 0 T).indicator (fun s ↦ ‖u s‖) t := by
    refine setIntegral_congr_ae measurableSet_Ici ?_
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
    filter_upwards [hne0] with t ht0 ht_ici
    have ht_pos : 0 < t := lt_of_le_of_ne ht_ici ht0.symm
    by_cases htT : t ≤ T
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht_pos, htT⟩), extendControlByZero_of_le htT]
    · rw [Set.indicator_of_notMem (h := fun (h : t ∈ Ioc 0 T) ↦ htT h.2),
        extendControlByZero_of_gt (lt_of_not_ge htT), norm_zero]
  rw [hind, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc (0 : ℝ) T ⊆ Ici 0 from fun _ h ↦ h.1.le)]

/-- If `u` vanishes a.e. on `(T, t]`, the state at time `t` evolves freely from `x(T)`. -/
theorem stateTrajectory_eq_exp_sub_of_ae_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T t : ℝ} (hT : 0 ≤ T)
    (hTt : T ≤ t) {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl t u)
    (hzero : ∀ᵐ τ ∂volume.restrict (Ioc T t), u τ = 0) :
    stateTrajectory A B x₀ u t = matCLM (exp ((t - T) • A)) (stateTrajectory A B x₀ u T) := by
  have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) (hT.trans hTt) hu
  have hint1 := hint.mono_set (by
    rw [uIcc_of_le hT, uIcc_of_le (hT.trans hTt)]; exact Icc_subset_Icc_right hTt)
  have hint2 := hint.mono_set (by
    rw [uIcc_of_le hTt, uIcc_of_le (hT.trans hTt)]; exact Icc_subset_Icc_left hT)
  have hright : (∫ τ in T..t, matCLM (exp ((-τ) • A) * B) (u τ)) = 0 := by
    rw [intervalIntegral.integral_of_le hTt]
    exact MeasureTheory.integral_eq_zero_of_ae (hzero.mono fun τ hτ ↦ by simp [hτ])
  rw [stateTrajectory_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    hright, add_zero, stateTrajectory_def, ← matCLM_exp_add, sub_add_cancel]

/-- If `u` steers `x₀` to `0` at time `T`, its zero-extension keeps the state at `0` for `t ≥ T`. -/
theorem stateTrajectory_extendControlByZero_eq_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T t : ℝ} (hT : 0 ≤ T)
    (hTt : T ≤ t) {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl T u)
    (hxT : stateTrajectory A B x₀ u T = 0) :
    stateTrajectory A B x₀ (extendControlByZero T u) t = 0 := by
  have hzero : ∀ᵐ τ ∂volume.restrict (Ioc T t), extendControlByZero T u τ = 0 :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ extendControlByZero_of_gt hτ.1 u
  have heqT : stateTrajectory A B x₀ (extendControlByZero T u) T =
      stateTrajectory A B x₀ u T := by
    rw [stateTrajectory_def, stateTrajectory_def]
    congr 2
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hT] at hτ; rw [extendControlByZero_of_le hτ.2]
  rw [stateTrajectory_eq_exp_sub_of_ae_zero A B x₀ hT hTt hu.extendControlByZero hzero,
    heqT, hxT, map_zero]

/-- For `u ∈ 𝒰_∞` and `0 ≤ T`, the finite-horizon cost on `[0, T]` is bounded by `costInf u`. -/
theorem costFinite_le_costInf {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControlInf u) :
    costFinite T u ≤ costInf u := by
  rw [costFinite_def, costInf_def, intervalIntegral.integral_of_le hT]
  exact setIntegral_mono_set hu.1.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ht ↦ ht.1.le)

/-- Exponential decay `‖e^{t A}‖ ≤ K e^{-α t}` for a Hurwitz-stable matrix `A`. -/
theorem exists_exp_decay_of_isHurwitzStable {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖matCLM (exp (t • A))‖ ≤ K * Real.exp (-α * t) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  obtain ⟨K, α, hK, hα, hdec⟩ :=
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA).exists_exp_decay
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_⟩
  have heq : matCLM (exp (t • A)) = exp (t • L) := by
    ext x i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) (matCLM_exp_smul_eq A t x)
  rw [heq]; exact hdec t ht

/-- Exponential decay `‖e^{-t A}‖ ≤ K e^{-α t}` for `t ≥ 0` when `-A` is Hurwitz-stable. -/
theorem exists_exp_neg_decay_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    (hanti : (-A).IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖matCLM (exp ((-t) • A))‖ ≤ K * Real.exp (-α * t) := by
  obtain ⟨K, α, hK, hα, hdec⟩ := exists_exp_decay_of_isHurwitzStable hanti
  exact ⟨K, α, hK, hα, fun t ht ↦ by simpa [smul_neg, neg_smul] using hdec t ht⟩

/-- Exponential decay `‖e^{-t Aᵀ}‖ ≤ K e^{-α t}` for `t ≥ 0` when `-A` is Hurwitz-stable. -/
theorem exists_exp_neg_transpose_decay_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    (hanti : (-A).IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖matCLM (exp ((-t) • Aᵀ))‖ ≤ K * Real.exp (-α * t) := by
  have hantiT : (-Aᵀ).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff] at hanti ⊢
    intro z hz; rw [← Matrix.transpose_neg, Matrix.charpoly_transpose] at hz; exact hanti z hz
  exact exists_exp_neg_decay_of_antiHurwitz hantiT

/-- Integrability of `τ ↦ e^{-τ A} B u(τ)` on `[0, ∞)` when `-A` is Hurwitz-stable and
`u ∈ 𝒰_∞`. -/
theorem integrableOn_exp_mul_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin m) ℝ) (hanti : (-A).IsHurwitzStable)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControlInf u) :
    IntegrableOn (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) (Ici 0) := by
  obtain ⟨K, α, hK, hα, hdec⟩ := exists_exp_neg_decay_of_antiHurwitz hanti
  have haes : AEStronglyMeasurable
      (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) (volume.restrict (Ici 0)) := by
    have hsum : (fun τ ↦ matCLM (exp ((-τ) • A) * B) (u τ)) =
        fun τ ↦ ∑ j : Fin m, (u τ).ofLp j •
          matCLM (exp ((-τ) • A) * B) (EuclideanSpace.single j 1) := by
      ext τ i; simp [matCLM_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hj := ((continuous_apply j).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
      ).comp_aestronglyMeasurable hu.1.aestronglyMeasurable
    exact hj.smul ((continuous_exp_neg_smul_mul A B).clm_apply
      continuous_const).aestronglyMeasurable
  refine (hu.1.norm.const_mul (K * ‖matCLM B‖)).mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ (hτ : 0 ≤ τ)
  have hexp_le : Real.exp (-α * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc ‖matCLM (exp ((-τ) • A) * B) (u τ)‖
      = ‖matCLM (exp ((-τ) • A)) (matCLM B (u τ))‖ := by rw [matCLM_mul]
    _ ≤ (K * Real.exp (-α * τ)) * (‖matCLM B‖ * ‖u τ‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hdec τ hτ)
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          (mul_nonneg hK.le (Real.exp_pos _).le))
    _ ≤ (K * 1) * (‖matCLM B‖ * ‖u τ‖) := by gcongr
    _ = (K * ‖matCLM B‖) * ‖u τ‖ := by ring

/-- Improper integral identity `∫_0^∞ e^{-τ A} B w(τ) dτ = -x₀` when `-A` is Hurwitz-stable and
`x(t; x₀, w) → 0`. -/
theorem integral_Ici_exp_mul_eq_neg_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin m) ℝ) (hanti : (-A).IsHurwitzStable)
    {x₀ : EuclideanSpace ℝ (Fin n)} {w : ℝ → EuclideanSpace ℝ (Fin m)}
    (hw : IsAdmissibleControlInf w) (hxw : Tendsto (stateTrajectory A B x₀ w) atTop (𝓝 0)) :
    (∫ τ in Ici (0 : ℝ), matCLM (exp ((-τ) • A) * B) (w τ)) = -x₀ := by
  obtain ⟨K, α, hK, hα, hdec⟩ := exists_exp_neg_decay_of_antiHurwitz hanti
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ matCLM (exp ((-τ) • A) * B) (w τ)
  have hf_int : IntegrableOn f (Ici 0) := integrableOn_exp_mul_of_antiHurwitz B hanti hw
  have hf_tend : Tendsto (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, f τ) atTop
      (𝓝 (∫ τ in Ici (0 : ℝ), f τ)) := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (hf_int.congr_set_ae Ioi_ae_eq_Ici) tendsto_id
  have hrem_tend : Tendsto (fun t : ℝ ↦ x₀ + ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hxw.norm.const_mul K)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have heq : x₀ + ∫ τ in (0 : ℝ)..t, f τ =
        matCLM (exp ((-t) • A)) (stateTrajectory A B x₀ w t) := by
      rw [stateTrajectory_def, ← matCLM_exp_add, neg_add_cancel, zero_smul, exp_zero, matCLM_one,
        ContinuousLinearMap.id_apply]
    have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [heq]
    calc ‖matCLM (exp ((-t) • A)) (stateTrajectory A B x₀ w t)‖
        ≤ (K * Real.exp (-α * t)) * ‖stateTrajectory A B x₀ w t‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hdec t ht) (norm_nonneg _))
      _ ≤ (K * 1) * ‖stateTrajectory A B x₀ w t‖ := by gcongr
      _ = K * ‖stateTrajectory A B x₀ w t‖ := by ring
  exact eq_neg_of_add_eq_zero_right (tendsto_nhds_unique (tendsto_const_nhds.add hf_tend) hrem_tend)

/-- Adjoint duality identity `∫_0^∞ ⟪Bᵀ p(τ), w(τ)⟫ dτ = ⟪p₀, -x₀⟫` for `-A` Hurwitz-stable. -/
theorem integral_Ici_inner_adjoint_mul_eq {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin m) ℝ) (hanti : (-A).IsHurwitzStable)
    (p₀ : EuclideanSpace ℝ (Fin n)) {x₀ : EuclideanSpace ℝ (Fin n)}
    {w : ℝ → EuclideanSpace ℝ (Fin m)} (hw : IsAdmissibleControlInf w)
    (hxw : Tendsto (stateTrajectory A B x₀ w) atTop (𝓝 0)) :
    IntegrableOn (fun τ ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ τ)) (w τ)) (Ici 0) ∧
    (∫ τ in Ici (0 : ℝ), inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ τ)) (w τ)) =
      inner ℝ p₀ (-x₀) := by
  have hint := integrableOn_exp_mul_of_antiHurwitz B hanti hw
  have hlin : (fun τ ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ τ)) (w τ)) =
      fun τ ↦ innerSL ℝ p₀ (matCLM (exp ((-τ) • A) * B) (w τ)) := by
    ext τ; exact inner_adjointTrajectory_mul_control A B p₀ τ (w τ)
  rw [hlin]
  refine ⟨(innerSL ℝ p₀).integrable_comp hint, ?_⟩
  rw [(innerSL ℝ p₀).integral_comp_comm hint,
    integral_Ici_exp_mul_eq_neg_of_antiHurwitz B hanti hw hxw]
  rfl

end Helpers

/-! ### Infinite-Horizon Optimality, Attainable Set, and Proposition 4 -/

section PropositionFour

variable {n m : ℕ}

/-- An infinite-horizon admissible control `u` is **optimal** for `(A, B, x₀)` if its trajectory
converges to `0` as `t → ∞` and it attains `optCostInf A B x₀`. -/
@[expose] def IsOptimalInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAdmissibleControlInf u ∧ Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) ∧
    costInf u = optCostInf A B x₀

/-- Definitional unfolding of `IsOptimalInf`. -/
theorem isOptimalInf_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsOptimalInf A B x₀ u =
      (IsAdmissibleControlInf u ∧ Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) ∧
        costInf u = optCostInf A B x₀) :=
  rfl

/-- Characterization of `IsOptimalInf`. -/
@[simp, grind =]
theorem isOptimalInf_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsOptimalInf A B x₀ u ↔
      IsAdmissibleControlInf u ∧ Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) ∧
        costInf u = optCostInf A B x₀ :=
  Iff.rfl

/-- An infinite-horizon optimal control is admissible on `[0, ∞)`. -/
theorem IsOptimalInf.isAdmissibleControlInf {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsOptimalInf A B x₀ u) :
    IsAdmissibleControlInf u := hu.1

/-- An infinite-horizon optimal control steers the state trajectory to `0` as `t → ∞`. -/
theorem IsOptimalInf.tendsto_stateTrajectory_zero {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsOptimalInf A B x₀ u) :
    Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) := hu.2.1

/-- An infinite-horizon optimal control attains `optCostInf A B x₀`. -/
theorem IsOptimalInf.costInf_eq {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsOptimalInf A B x₀ u) :
    costInf u = optCostInf A B x₀ := hu.2.2

/-- The origin belongs to `attainableSetInf A B`. -/
theorem zero_mem_attainableSetInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ attainableSetInf A B :=
  mem_attainableSetInf_iff.mpr ⟨1, zero_lt_one, zero_mem_attainableSet A B 1⟩

/-- `attainableSetInf A B` is symmetric with respect to the origin. -/
theorem neg_mem_attainableSetInf {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx : x₀ ∈ attainableSetInf A B) :
    -x₀ ∈ attainableSetInf A B := by
  obtain ⟨T, hT, hxT⟩ := mem_attainableSetInf_iff.mp hx
  exact mem_attainableSetInf_iff.mpr ⟨T, hT, neg_mem_attainableSet hxT⟩

/-- Convexity of the infinite-horizon controllable set `attainableSetInf A B` (`L1.tex:370`). -/
theorem convex_attainableSetInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Convex ℝ (attainableSetInf A B) := by
  rintro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨T₁, hT₁, hx₁'⟩ := mem_attainableSetInf_iff.mp hx₁
  obtain ⟨T₂, hT₂, hx₂'⟩ := mem_attainableSetInf_iff.mp hx₂
  refine mem_attainableSetInf_iff.mpr ⟨max T₁ T₂, lt_max_of_lt_left hT₁, ?_⟩
  exact convex_attainableSet A B (lt_max_of_lt_left hT₁).le
    (attainableSet_mono A B hT₁.le (le_max_left T₁ T₂) hx₁')
    (attainableSet_mono A B hT₂.le (le_max_right T₁ T₂) hx₂') ha hb hab

/-- Openness of `attainableSetInf A B` under Kalman controllability (`L1.tex:370`). -/
theorem isOpen_attainableSetInf {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) :
    IsOpen (attainableSetInf A B) := by
  have heq : attainableSetInf A B = ⋃ (T : ℝ) (_ : 0 < T), interior (attainableSet A B T) := by
    ext x; simp only [mem_attainableSetInf_iff, mem_iUnion]
    exact ⟨fun ⟨T, hT, hxT⟩ ↦ ⟨T + 1, by linarith,
        attainableSet_subset_interior_add hctrl hT.le zero_lt_one hxT⟩,
      fun ⟨T, hT, hxT⟩ ↦ ⟨T, hT, interior_subset hxT⟩⟩
  rw [heq]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_interior

/-- **Proposition 4 (`L1.tex:376–386`)**: for a controllable pair `(A, B)` and
`x₀ ∈ attainableSetInf A B`, the infinite-horizon optimal cost equals the infimum of
`optCostFinite A B T x₀` over horizons `T > 0` for which `x₀ ∈ attainableSet A B T`. -/
theorem optCostInf_eq_iInf_optCostFinite {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ attainableSetInf A B) :
    optCostInf A B x₀ =
      sInf {optCostFinite A B T x₀ | (T : ℝ) (_ : 0 < T ∧ x₀ ∈ attainableSet A B T)} := by
  let S_fin : Set ℝ :=
    {optCostFinite A B T x₀ | (T : ℝ) (_ : 0 < T ∧ x₀ ∈ attainableSet A B T)}
  let S_inf : Set ℝ := {costInf u | (u : ℝ → EuclideanSpace ℝ (Fin m))
    (_ : IsAdmissibleControlInf u ∧ Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0))}
  obtain ⟨T₀, hT₀, hx₀_T₀⟩ := mem_attainableSetInf_iff.mp hx₀
  have hSfin_ne : S_fin.Nonempty := ⟨optCostFinite A B T₀ x₀, T₀, ⟨hT₀, hx₀_T₀⟩, rfl⟩
  have hSfin_bdd : BddBelow S_fin :=
    ⟨0, by rintro _ ⟨T, hT, rfl⟩; exact optCostFinite_nonneg A B hT.1.le x₀⟩
  have hSinf_ne : S_inf.Nonempty := by
    obtain ⟨u₀, hu₀, hxu₀⟩ := hx₀_T₀
    have hu₀' : IsAdmissibleControl T₀ u₀ := hu₀
    refine ⟨costInf (extendControlByZero T₀ u₀), extendControlByZero T₀ u₀,
      ⟨isAdmissibleControlInf_extendControlByZero hu₀',
        tendsto_atTop_of_eventually_const (i₀ := T₀) fun t ht ↦
          stateTrajectory_extendControlByZero_eq_zero A B x₀ hT₀.le ht hu₀' hxu₀⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSfin_ne ?_
    rintro _ ⟨T, ⟨hT, hxT⟩, rfl⟩
    refine le_csInf (by obtain ⟨u, hu, hx⟩ := hxT; exact ⟨costFinite T u, u, ⟨hu, hx⟩, rfl⟩) ?_
    rintro _ ⟨u, ⟨hu, hx⟩, rfl⟩
    have hu_adm : IsAdmissibleControl T u := hu
    have hu' := isAdmissibleControlInf_extendControlByZero hu_adm
    have hx' : Tendsto (stateTrajectory A B x₀ (extendControlByZero T u)) atTop (𝓝 0) :=
      tendsto_atTop_of_eventually_const (i₀ := T) fun t ht ↦
        stateTrajectory_extendControlByZero_eq_zero A B x₀ hT.le ht hu_adm hx
    exact (optCostInf_le_costInf hu' hx').trans_eq (costInf_extendControlByZero hT.le u)
  · refine le_csInf hSinf_ne ?_
    rintro _ ⟨u, ⟨hu, hx⟩, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0
      (zero_mem_interior_attainableSet hctrl hε)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hx.eventually (Metric.ball_mem_nhds 0 hr))
    set T : ℝ := max M 1 + ε
    have hT_pos : 0 < T := by positivity
    have hTε_nn : 0 ≤ T - ε := by dsimp only [T]; linarith [le_max_right M 1]
    have hmem_ball : stateTrajectory A B x₀ u (T - ε) ∈ attainableSet A B ε :=
      interior_subset (hball (hM (T - ε) (by dsimp only [T]; linarith [le_max_left M 1])))
    obtain ⟨w, hw_adm, hw_steer⟩ := show ∃ w, IsAdmissibleControl ε w ∧
        stateTrajectory A B (stateTrajectory A B x₀ u (T - ε)) w ε = 0 from by
      obtain ⟨w₀, hw₀, hw₀_int⟩ := mem_attainableSet_iff_integral.mp hmem_ball
      refine ⟨fun t ↦ -w₀ t, hw₀.neg, (stateTrajectory_eq_zero_iff _ _ _ _ _).mpr ?_⟩
      simp only [map_neg, intervalIntegral.integral_neg]; rw [← hw₀_int, neg_neg]
    have hw_adm' : IsAdmissibleControl (T - (T - ε)) w := by simpa using hw_adm
    let uε := fun t : ℝ ↦ if t ≤ T - ε then u t else w (t - (T - ε))
    have huε_adm : IsAdmissibleControl T uε :=
      isAdmissibleControl_splice (isAdmissibleControl_of_inf hu) hw_adm'
    have huε_steer : stateTrajectory A B x₀ uε T = 0 :=
      stateTrajectory_splice_eq_zero A B x₀ hTε_nn (by linarith) (isAdmissibleControl_of_inf hu)
        hw_adm' (by simpa using hw_steer)
    have huε_cost : costFinite T uε ≤ costInf u + ε := by
      rw [show costFinite T uε = costFinite (T - ε) u + costFinite (T - (T - ε)) w from
        costFinite_splice hTε_nn (by linarith) (isAdmissibleControl_of_inf hu) hw_adm']
      have h1 := costFinite_le_costInf hTε_nn hu
      have h2 : costFinite (T - (T - ε)) w ≤ ε := by
        simpa using costFinite_le_horizon hε.le hw_adm
      linarith
    exact (csInf_le hSfin_bdd ⟨T, ⟨hT_pos, ⟨uε, huε_adm, huε_steer⟩⟩, rfl⟩).trans
      ((optCostFinite_le_costFinite hT_pos.le huε_adm huε_steer).trans huε_cost)

/-- As `T → ∞`, `optCostFinite A B T x₀ → optCostInf A B x₀` for `x₀ ∈ attainableSetInf A B`. -/
theorem tendsto_optCostFinite_atTop {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ attainableSetInf A B) :
    Tendsto (fun T : ℝ ↦ optCostFinite A B T x₀) atTop (𝓝 (optCostInf A B x₀)) := by
  rw [optCostInf_eq_iInf_optCostFinite hctrl hx₀]
  obtain ⟨T₀, hT₀, hx₀_T₀⟩ := mem_attainableSetInf_iff.mp hx₀
  let S : Set ℝ := {optCostFinite A B T x₀ | (T : ℝ) (_ : 0 < T ∧ x₀ ∈ attainableSet A B T)}
  have hS_ne : S.Nonempty := ⟨optCostFinite A B T₀ x₀, T₀, ⟨hT₀, hx₀_T₀⟩, rfl⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop T₀] with T hT
    have hbdd : BddBelow S :=
      ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact optCostFinite_nonneg A B hr.1.le x₀⟩
    exact ha.trans_le (csInf_le hbdd ⟨T, ⟨lt_of_lt_of_le hT₀ hT,
      attainableSet_mono A B hT₀.le hT hx₀_T₀⟩, rfl⟩)
  · obtain ⟨_, ⟨T₁, ⟨hT₁, hx₁⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne hb
    filter_upwards [eventually_ge_atTop T₁] with T hT
    exact (optCostFinite_antitone_horizon hT₁.le hT hx₁).trans_lt hlt

end PropositionFour

/-! ### Hyperbolic Spectral Decomposition and Block-Diagonal Reduction (`L1.tex:391–402`) -/

section HyperbolicDecomposition

variable {n m : ℕ}

private theorem tendsto_exp_neg_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))

private theorem tendsto_exp_pos_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ Real.exp (α * t)) atBot (𝓝 0) :=
  ((tendsto_exp_neg_atTop hα).comp tendsto_neg_atBot_atTop).congr fun t ↦ by
    dsimp only [Function.comp_def]; ring_nf

/-- The **unstable invariant subspace** `E⁺(A)` of `A`. -/
def unstableSubspace (A : Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | Tendsto (fun t : ℝ ↦ matCLM (exp (t • A)) x) atBot (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change Tendsto _ atBot (𝓝 0) at hx hy ⊢
    simpa only [map_add, add_zero] using hx.add hy
  smul_mem' c {x} hx := by
    change Tendsto _ atBot (𝓝 0) at hx ⊢
    simpa only [map_smul, smul_zero] using hx.const_smul c

@[simp, grind =]
theorem mem_unstableSubspace_iff {A : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unstableSubspace A ↔ Tendsto (fun t : ℝ ↦ matCLM (exp (t • A)) x) atBot (𝓝 0) :=
  Iff.rfl

/-- The **stable invariant subspace** `E⁻(A)` of `A`. -/
def stableSubspace (A : Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | Tendsto (fun t : ℝ ↦ matCLM (exp (t • A)) x) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change Tendsto _ atTop (𝓝 0) at hx hy ⊢
    simpa only [map_add, add_zero] using hx.add hy
  smul_mem' c {x} hx := by
    change Tendsto _ atTop (𝓝 0) at hx ⊢
    simpa only [map_smul, smul_zero] using hx.const_smul c

@[simp, grind =]
theorem mem_stableSubspace_iff {A : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stableSubspace A ↔ Tendsto (fun t : ℝ ↦ matCLM (exp (t • A)) x) atTop (𝓝 0) :=
  Iff.rfl

private theorem dichotomy_characterizes_subspaces {A : Matrix (Fin n) (Fin n) ℝ}
    {P_stab : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hAP : Commute (Matrix.toEuclideanCLM (𝕜 := ℝ) A) P_stab)
    {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v, ‖exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (P_stab v)‖ ≤
      K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v, ‖exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (v - P_stab v)‖ ≤
      K * Real.exp (α * t) * ‖v‖) :
    (∀ x, x ∈ stableSubspace A ↔ P_stab x = x) ∧
      (∀ x, x ∈ unstableSubspace A ↔ P_stab x = 0) := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    .restrictScalars ℚ ℝ _
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hP_exp (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
      P_stab (matCLM (exp (t • A)) v) = matCLM (exp (t • A)) (P_stab v) := by
    rw [matCLM_exp_smul_eq, matCLM_exp_smul_eq]
    have hAPt : Commute (t • L) P_stab := by
      ext w : 1
      change t • L (P_stab w) = P_stab (t • L w)
      rw [map_smul]
      exact congrArg (t • ·) (DFunLike.congr_fun hAP.eq w)
    exact (DFunLike.congr_fun (hAPt.exp_left.eq) v).symm
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun hPx ↦ ?_⟩, fun x ↦ ⟨fun hx ↦ ?_, fun hPx ↦ ?_⟩⟩
  · have h0 : ‖x - P_stab x‖ ≤ 0 := by
      refine ge_of_tendsto (by simpa using hx.norm.const_mul (K : ℝ)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have heq : x - P_stab x =
          exp ((-t) • L) (matCLM (exp (t • A)) x - P_stab (matCLM (exp (t • A)) x)) := by
        rw [hP_exp, ← map_sub, ← matCLM_exp_smul_eq, matCLM_exp_neg_cancel]
      have hexp_le : Real.exp ((α : ℝ) * (-t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg α])
      rw [heq]
      calc ‖exp ((-t) • L) (matCLM (exp (t • A)) x - P_stab (matCLM (exp (t • A)) x))‖
          ≤ (K : ℝ) * Real.exp ((α : ℝ) * (-t)) * ‖matCLM (exp (t • A)) x‖ :=
            hu (-t) (by linarith) _
        _ ≤ (K : ℝ) * 1 * ‖matCLM (exp (t • A)) x‖ := by gcongr
        _ = (K : ℝ) * ‖matCLM (exp (t • A)) x‖ := by ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))).symm
  · rw [mem_stableSubspace_iff]
    refine squeeze_zero_norm' ?_ (by
      simpa [neg_mul] using
        ((tendsto_exp_neg_atTop (NNReal.coe_pos.mpr hα)).const_mul (K : ℝ)).mul_const ‖x‖)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := hs t ht x
    rw [← matCLM_exp_smul_eq, hPx] at h1
    simpa [neg_mul] using h1
  · have h0 : ‖P_stab x‖ ≤ 0 := by
      refine ge_of_tendsto (by simpa using hx.norm.const_mul (K : ℝ)) ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      have heq : P_stab x = exp ((-t) • L) (P_stab (matCLM (exp (t • A)) x)) := by
        rw [hP_exp, ← matCLM_exp_smul_eq, matCLM_exp_neg_cancel]
      have hexp_le : Real.exp (-(α : ℝ) * (-t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg α])
      rw [heq]
      calc ‖exp ((-t) • L) (P_stab (matCLM (exp (t • A)) x))‖
          ≤ (K : ℝ) * Real.exp (-(α : ℝ) * (-t)) * ‖matCLM (exp (t • A)) x‖ :=
            hs (-t) (by linarith) _
        _ ≤ (K : ℝ) * 1 * ‖matCLM (exp (t • A)) x‖ := by gcongr
        _ = (K : ℝ) * ‖matCLM (exp (t • A)) x‖ := by ring
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  · rw [mem_unstableSubspace_iff]
    refine squeeze_zero_norm' ?_ (by
      simpa using ((tendsto_exp_pos_atBot (NNReal.coe_pos.mpr hα)).const_mul (K : ℝ)).mul_const ‖x‖)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have h1 := hu t ht x
    rwa [← matCLM_exp_smul_eq, hPx, sub_zero] at h1

/-- For spectrally hyperbolic `A`, `E⁺(A) ⊕ E⁻(A) = ℝ^n` (`L1.tex:391`). -/
theorem isCompl_unstableSubspace_stableSubspace {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSpectrallyHyperbolic) :
    IsCompl (unstableSubspace A) (stableSubspace A) := by
  obtain ⟨P_stab, hP_idem, hAP, _, α, _, hα, hs, hu⟩ :=
    ((Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff A).mpr hA).exists_dichotomy
  obtain ⟨hS_iff, hU_iff⟩ := dichotomy_characterizes_subspaces hAP hα hs hu
  have hPP (x : EuclideanSpace ℝ (Fin n)) : P_stab (P_stab x) = P_stab x :=
    DFunLike.congr_fun hP_idem.eq x
  refine isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr fun x hxU hxS ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · exact ((hS_iff x).mp hxS).symm.trans ((hU_iff x).mp hxU)
  · rw [← sub_add_cancel x (P_stab x)]
    exact Submodule.add_mem_sup ((hU_iff _).mpr (by rw [map_sub, hPP, sub_self]))
      ((hS_iff _).mpr (hPP x))

/-- Canonical projection `P : ℝ^n → ℝ^n` onto `unstableSubspace A` along `stableSubspace A`. -/
noncomputable def hyperbolicUnstableProj (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : IsCompl (unstableSubspace A) (stableSubspace A) then
    ((unstableSubspace A).projection (stableSubspace A) h).toContinuousLinearMap
  else 0

/-- `hyperbolicUnstableProj A` fixes elements of `unstableSubspace A`. -/
theorem hyperbolicUnstableProj_apply_of_mem_unstable {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSpectrallyHyperbolic) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unstableSubspace A) :
    hyperbolicUnstableProj A x = x := by
  classical
  have hc := isCompl_unstableSubspace_stableSubspace hA
  rw [hyperbolicUnstableProj, dite_eq_left_of_eq_true (eq_true hc)]
  exact Submodule.projection_apply_of_mem_left hc hx

/-- `hyperbolicUnstableProj A` annihilates elements of `stableSubspace A`. -/
theorem hyperbolicUnstableProj_apply_of_mem_stable {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSpectrallyHyperbolic) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ stableSubspace A) :
    hyperbolicUnstableProj A x = 0 := by
  classical
  have hc := isCompl_unstableSubspace_stableSubspace hA
  rw [hyperbolicUnstableProj, dite_eq_left_of_eq_true (eq_true hc)]
  exact Submodule.projection_apply_of_mem_right hc hx

/-- The image of `hyperbolicUnstableProj A` lies in `unstableSubspace A`. -/
theorem hyperbolicUnstableProj_mem_unstable {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSpectrallyHyperbolic) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicUnstableProj A x ∈ unstableSubspace A := by
  classical
  have hc := isCompl_unstableSubspace_stableSubspace hA
  rw [hyperbolicUnstableProj, dite_eq_left_of_eq_true (eq_true hc)]
  exact Submodule.projection_apply_mem hc x

/-- The complementary component `x - hyperbolicUnstableProj A x` lies in `stableSubspace A`. -/
theorem sub_hyperbolicUnstableProj_mem_stable {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSpectrallyHyperbolic) (x : EuclideanSpace ℝ (Fin n)) :
    x - hyperbolicUnstableProj A x ∈ stableSubspace A := by
  classical
  have hc := isCompl_unstableSubspace_stableSubspace hA
  rw [hyperbolicUnstableProj, dite_eq_left_of_eq_true (eq_true hc)]
  refine (Submodule.ker_projection hc).le (LinearMap.mem_ker.mpr ?_)
  change (unstableSubspace A).projection (stableSubspace A) hc
    (x - (unstableSubspace A).projection (stableSubspace A) hc x) = 0
  rw [map_sub, Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc x),
    sub_self]

/-- `hyperbolicUnstableProj A` commutes with the matrix exponential flow `exp(t • A)`. -/
theorem hyperbolicUnstableProj_exp_smul {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSpectrallyHyperbolic) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicUnstableProj A (matCLM (exp (t • A)) x) =
      matCLM (exp (t • A)) (hyperbolicUnstableProj A x) := by
  have hx_eq : x = hyperbolicUnstableProj A x + (x - hyperbolicUnstableProj A x) := by abel
  have hadj_bot : Tendsto (fun s : ℝ ↦ s + t) atBot atBot :=
    tendsto_atBot_atBot.mpr fun b ↦ ⟨b - t, fun s hs ↦ by linarith⟩
  have hadj_top : Tendsto (fun s : ℝ ↦ s + t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b - t, fun s hs ↦ by linarith⟩
  have h1 : matCLM (exp (t • A)) (hyperbolicUnstableProj A x) ∈ unstableSubspace A :=
    ((mem_unstableSubspace_iff.mp (hyperbolicUnstableProj_mem_unstable hA x)).comp hadj_bot).congr
      fun s ↦ by dsimp only [Function.comp_def]; rw [← matCLM_exp_add]
  have h2 : matCLM (exp (t • A)) (x - hyperbolicUnstableProj A x) ∈ stableSubspace A :=
    ((mem_stableSubspace_iff.mp (sub_hyperbolicUnstableProj_mem_stable hA x)).comp hadj_top).congr
      fun s ↦ by dsimp only [Function.comp_def]; rw [← matCLM_exp_add]
  conv_lhs => rw [hx_eq, map_add, map_add]
  rw [hyperbolicUnstableProj_apply_of_mem_unstable hA h1,
    hyperbolicUnstableProj_apply_of_mem_stable hA h2, add_zero]

/-- Exponential dichotomy bounds on `E⁺(A)` and `E⁻(A)` (`L1.tex:395–397`). -/
theorem exists_hyperbolic_exp_bounds {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSpectrallyHyperbolic) :
    ∃ cPlus cMinus α : ℝ, 0 < cPlus ∧ 0 < cMinus ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ unstableSubspace A,
        cPlus * Real.exp (α * t) * ‖x‖ ≤ ‖matCLM (exp (t • A)) x‖) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ stableSubspace A,
        ‖matCLM (exp (t • A)) x‖ ≤ cMinus * Real.exp (-α * t) * ‖x‖) := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    .restrictScalars ℚ ℝ _
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  obtain ⟨P_stab, _, hAP, K, α, hK, hα, hs, hu⟩ :=
    ((Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff A).mpr hA).exists_dichotomy
  obtain ⟨hS_iff, hU_iff⟩ := dichotomy_characterizes_subspaces hAP hα hs hu
  have hK_pos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr hK
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  refine ⟨(K : ℝ)⁻¹, (K : ℝ), (α : ℝ), inv_pos.mpr hK_pos, hK_pos, hα_pos,
    fun t ht x hxU ↦ ?_, fun t ht x hxS ↦ ?_⟩
  · have hPexp : P_stab (matCLM (exp (t • A)) x) = 0 := by
      have hcomm := DFunLike.congr_fun ((hAP.smul_left t).exp_left.eq) x
      rw [matCLM_exp_smul_eq]
      change P_stab ((exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) x) = 0
      change (exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (P_stab x) =
        P_stab ((exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) x) at hcomm
      rw [← hcomm, (hU_iff x).mp hxU, map_zero]
    have hinv : x = exp ((-t) • L) (matCLM (exp (t • A)) x - P_stab (matCLM (exp (t • A)) x)) := by
      rw [hPexp, sub_zero, ← matCLM_exp_smul_eq, matCLM_exp_neg_cancel]
    have hbound := hu (-t) (by linarith) (matCLM (exp (t • A)) x)
    rw [← hinv, mul_neg] at hbound
    calc (K : ℝ)⁻¹ * Real.exp ((α : ℝ) * t) * ‖x‖
        ≤ (K : ℝ)⁻¹ * Real.exp ((α : ℝ) * t) *
            ((K : ℝ) * Real.exp (-((α : ℝ) * t)) * ‖matCLM (exp (t • A)) x‖) := by gcongr
      _ = ((K : ℝ)⁻¹ * (K : ℝ)) *
            (Real.exp ((α : ℝ) * t) * Real.exp (-((α : ℝ) * t))) *
            ‖matCLM (exp (t • A)) x‖ := by ring
      _ = ‖matCLM (exp (t • A)) x‖ := by
          rw [inv_mul_cancel₀ hK_pos.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            one_mul, one_mul]
  · have h1 := hs t ht x
    rwa [← matCLM_exp_smul_eq, (hS_iff x).mp hxS] at h1

/-- Matrix representing a continuous linear map between Euclidean spaces. -/
private noncomputable def clmToMatrix
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (T : _ →ₗ[ℝ] _)

private theorem matCLM_clmToMatrix
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    matCLM (clmToMatrix T) = T := by
  ext x i
  have hrepr := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (T : _ →ₗ[ℝ] _) x
  change ((clmToMatrix T) *ᵥ ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.repr x)) =
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr (T x)) at hrepr
  have hr_eq (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) :
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.repr y = y.ofLp := by ext r; simp
  rw [hr_eq m x, hr_eq n (T x)] at hrepr
  exact congrFun hrepr i

/-- Matrix representing `hyperbolicUnstableProj A`. -/
noncomputable def hyperbolicUnstableProjMat (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  clmToMatrix (hyperbolicUnstableProj A)

/-- Action of `matCLM (hyperbolicUnstableProjMat A)` agrees with `hyperbolicUnstableProj A`. -/
@[simp]
theorem matCLM_hyperbolicUnstableProjMat (A : Matrix (Fin n) (Fin n) ℝ) :
    matCLM (hyperbolicUnstableProjMat A) = hyperbolicUnstableProj A :=
  matCLM_clmToMatrix _

/-- The projected input matrix `B⁺ = P B` for the unstable subsystem (`L1.tex:399–401`). -/
@[expose] noncomputable def unstableInputMatrix (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  hyperbolicUnstableProjMat A * B

/-- Definitional unfolding of `unstableInputMatrix`. -/
theorem unstableInputMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    unstableInputMatrix A B = hyperbolicUnstableProjMat A * B :=
  rfl

/-- Action of `matCLM (unstableInputMatrix A B)` agrees with
`hyperbolicUnstableProj A ∘ matCLM B`. -/
theorem matCLM_unstableInputMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matCLM (unstableInputMatrix A B) v = hyperbolicUnstableProj A (matCLM B v) := by
  change matCLM (hyperbolicUnstableProjMat A * B) v = _
  rw [matCLM_mul, matCLM_hyperbolicUnstableProjMat]

/-- Projecting the trajectory `x(t; x₀, u)` onto `E⁺(A)` gives the trajectory of `(A, B⁺)`. -/
theorem hyperbolicUnstableProj_stateTrajectory {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSpectrallyHyperbolic) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl t u) :
    hyperbolicUnstableProj A (stateTrajectory A B x₀ u t) =
      stateTrajectory A (unstableInputMatrix A B) (hyperbolicUnstableProj A x₀) u t := by
  rw [stateTrajectory_def, stateTrajectory_def, hyperbolicUnstableProj_exp_smul hA, map_add,
    ← (hyperbolicUnstableProj A).intervalIntegral_comp_comm
      (intervalIntegrable_exp_mul_control (A := A) (B := B) ht hu)]
  congr 2
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [matCLM_mul, hyperbolicUnstableProj_exp_smul hA, ← matCLM_unstableInputMatrix, ← matCLM_mul]

/-- When `(-A).IsHurwitzStable`, `E⁺(A) = ℝ^n` and `hyperbolicUnstableProj A = id`. -/
theorem hyperbolicUnstableProj_eq_id_of_antiHurwitz {A : Matrix (Fin n) (Fin n) ℝ}
    (hanti : (-A).IsHurwitzStable) :
    hyperbolicUnstableProj A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨K, α, hK, hα, hdec⟩ := exists_exp_neg_decay_of_antiHurwitz hanti
  have hU_top : unstableSubspace A = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [mem_unstableSubspace_iff]
    refine squeeze_zero_norm' ?_ (by
      simpa using ((tendsto_exp_pos_atBot hα).const_mul K).mul_const ‖x‖)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    calc ‖matCLM (exp (t • A)) x‖
        ≤ ‖matCLM (exp ((-(-t)) • A))‖ * ‖x‖ := by
          simpa [neg_neg] using (matCLM (exp (t • A))).le_opNorm x
      _ ≤ (K * Real.exp (-α * (-t))) * ‖x‖ := by gcongr; exact hdec (-t) (by linarith)
      _ = K * Real.exp (α * t) * ‖x‖ := by ring_nf
  have hS_bot : stableSubspace A = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    have h0 : ‖x‖ ≤ 0 := by
      refine ge_of_tendsto (by simpa using (mem_stableSubspace_iff.mp hx).norm.const_mul K) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ‖x‖ = ‖matCLM (exp ((-t) • A)) (matCLM (exp (t • A)) x)‖ := by
            rw [matCLM_exp_neg_cancel]
        _ ≤ (K * Real.exp (-α * t)) * ‖matCLM (exp (t • A)) x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hdec t ht) (norm_nonneg _))
        _ ≤ (K * 1) * ‖matCLM (exp (t • A)) x‖ := by gcongr
        _ = K * ‖matCLM (exp (t • A)) x‖ := by ring
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg x))
  have hc : IsCompl (unstableSubspace A) (stableSubspace A) := by
    rw [hU_top, hS_bot]; exact isCompl_top_bot
  classical
  ext x i
  have hpx : hyperbolicUnstableProj A x = x := by
    rw [hyperbolicUnstableProj, dite_eq_left_of_eq_true (eq_true hc)]
    exact Submodule.projection_apply_of_mem_left hc (by rw [hU_top]; exact Submodule.mem_top)
  exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hpx

/-- Controllability is invariant under matrix similarity `M = S⁻¹ * A * S`, `N = S⁻¹ * B`. -/
theorem isControllable_conj {A S : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hS : S.det ≠ 0) (hctrl : Matrix.IsControllable A B) :
    Matrix.IsControllable (S⁻¹ * A * S) (S⁻¹ * B) := by
  rw [Matrix.isControllable_real_iff_pbh] at hctrl ⊢
  intro lam v hv hMv hBv
  let SinvC : Matrix (Fin n) (Fin n) ℂ := S⁻¹.map (algebraMap ℝ ℂ)
  let SC : Matrix (Fin n) (Fin n) ℂ := S.map (algebraMap ℝ ℂ)
  let w : Fin n → ℂ := SinvCᵀ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0; apply hv
    have hmul : SCᵀ *ᵥ (SinvCᵀ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      have h1 : SinvC * SC = 1 := by
        dsimp only [SinvC, SC]
        rw [← Matrix.map_mul, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS),
          Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
      rw [h1, Matrix.transpose_one, Matrix.one_mulVec]
    rwa [show SinvCᵀ *ᵥ v = w from rfl, hw0, Matrix.mulVec_zero, eq_comm] at hmul
  have hAw : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = lam • w := by
    have heq : Aᵀ * S⁻¹ᵀ = S⁻¹ᵀ * (S⁻¹ * A * S)ᵀ := by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.mul_assoc (S⁻¹ * A) S S⁻¹,
        Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS), Matrix.mul_one]
    have heqC := congrArg (fun M ↦ M.map (algebraMap ℝ ℂ)) heq
    rw [Matrix.map_mul, Matrix.map_mul] at heqC
    rw [show w = SinvCᵀ *ᵥ v from rfl, Matrix.mulVec_mulVec, ← Matrix.transpose_map, heqC,
      Matrix.transpose_map, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul]
  have hBw : (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by
    have heq : Bᵀ * S⁻¹ᵀ = (S⁻¹ * B)ᵀ := (Matrix.transpose_mul S⁻¹ B).symm
    have heqC := congrArg (fun M ↦ M.map (algebraMap ℝ ℂ)) heq
    rw [Matrix.map_mul] at heqC
    rw [show w = SinvCᵀ *ᵥ v from rfl, Matrix.mulVec_mulVec, ← Matrix.transpose_map, heqC, hBv]
  exact hctrl lam w hw_ne hAw hBw

/-- Block-diagonal reduction of a controllable spectrally hyperbolic linear system `(A, B)`. -/
theorem exists_hyperbolic_block_reduction {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin m) ℝ) (hctrl : Matrix.IsControllable A B)
    (hA : A.IsSpectrallyHyperbolic) :
    ∃ (kMinus kPlus : ℕ)
      (Φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
        EuclideanSpace ℝ (Fin kMinus) × EuclideanSpace ℝ (Fin kPlus))
      (ANeg : Matrix (Fin kMinus) (Fin kMinus) ℝ) (BNeg : Matrix (Fin kMinus) (Fin m) ℝ)
      (APlus : Matrix (Fin kPlus) (Fin kPlus) ℝ) (BPlus : Matrix (Fin kPlus) (Fin m) ℝ),
      ANeg.IsHurwitzStable ∧ (-APlus).IsHurwitzStable ∧ Matrix.IsControllable APlus BPlus ∧
      (∀ x, (Φ (hyperbolicUnstableProj A x)).1 = 0 ∧
        (Φ (hyperbolicUnstableProj A x)).2 = (Φ x).2) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ),
        0 ≤ t → IsAdmissibleControl t u →
          (Φ (stateTrajectory A B x₀ u t)).1 = stateTrajectory ANeg BNeg (Φ x₀).1 u t ∧
          (Φ (stateTrajectory A B x₀ u t)).2 = stateTrajectory APlus BPlus (Φ x₀).2 u t ∧
          (stateTrajectory A (unstableInputMatrix A B) (hyperbolicUnstableProj A x₀) u t = 0 ↔
            stateTrajectory APlus BPlus (Φ x₀).2 u t = 0)) := by
  obtain ⟨kMinus, e, S, ANeg, APlus, _, hS_det, hblock, hANeg, hAPlus⟩ :=
    hA.exists_blockDiagonal_similarity
  let kPlus : ℕ := n - kMinus
  let Btilde : Matrix (Fin n) (Fin m) ℝ := S⁻¹ * B
  let BNeg : Matrix (Fin kMinus) (Fin m) ℝ := Matrix.of fun i j ↦ Btilde (e.symm (Sum.inl i)) j
  let BPlus : Matrix (Fin kPlus) (Fin m) ℝ := Matrix.of fun i j ↦ Btilde (e.symm (Sum.inr i)) j
  let toPair : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin kMinus) × EuclideanSpace ℝ (Fin kPlus) :=
    { toFun := fun x ↦
        (WithLp.toLp 2 fun i ↦ (matCLM S⁻¹ x).ofLp (e.symm (Sum.inl i)),
         WithLp.toLp 2 fun j ↦ (matCLM S⁻¹ x).ofLp (e.symm (Sum.inr j)))
      map_add' := fun x y ↦ Prod.ext (by ext i; simp [map_add]) (by ext j; simp [map_add])
      map_smul' := fun c x ↦ Prod.ext (by ext i; simp [map_smul]) (by ext j; simp [map_smul]) }
  let ofPair : EuclideanSpace ℝ (Fin kMinus) × EuclideanSpace ℝ (Fin kPlus) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toFun := fun p ↦ matCLM S (WithLp.toLp 2 fun i ↦ Sum.elim p.1.ofLp p.2.ofLp (e i))
      map_add' := fun p q ↦ by rw [← map_add]; congr 1; ext i; cases h : e i <;> simp [h]
      map_smul' := fun c p ↦ by rw [← map_smul]; congr 1; ext i; cases h : e i <;> simp [h] }
  have hS_inv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det)
  have hS_inv' : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det)
  have hleft : ∀ x, ofPair (toPair x) = x := fun x ↦ by
    dsimp only [ofPair, toPair, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : (WithLp.toLp 2 fun i ↦ Sum.elim
        (fun i ↦ (matCLM S⁻¹ x).ofLp (e.symm (Sum.inl i)))
        (fun j ↦ (matCLM S⁻¹ x).ofLp (e.symm (Sum.inr j))) (e i)) = matCLM S⁻¹ x := by
      ext i; cases h : e i <;> simp [h, e.symm_apply_eq.mpr h.symm]
    rw [h1, ← matCLM_mul, hS_inv', matCLM_one, ContinuousLinearMap.id_apply]
  have hright : ∀ p, toPair (ofPair p) = p := fun p ↦ by
    have h1 : matCLM S⁻¹ (ofPair p) =
        WithLp.toLp 2 fun i ↦ Sum.elim p.1.ofLp p.2.ofLp (e i) := by
      change matCLM S⁻¹ (matCLM S _) = _
      rw [← matCLM_mul, hS_inv, matCLM_one, ContinuousLinearMap.id_apply]
    refine Prod.ext (WithLp.ofLp_injective _ (funext fun i ↦ ?_))
      (WithLp.ofLp_injective _ (funext fun i ↦ ?_))
    · change ((matCLM S⁻¹) (ofPair p)).ofLp (e.symm (Sum.inl i)) = p.1.ofLp i; simp [h1]
    · change ((matCLM S⁻¹) (ofPair p)).ofLp (e.symm (Sum.inr i)) = p.2.ofLp i; simp [h1]
  let Φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin kMinus) × EuclideanSpace ℝ (Fin kPlus) :=
    { toLinearEquiv := { toPair with invFun := ofPair, left_inv := hleft, right_inv := hright }
      continuous_toFun := toPair.continuous_of_finiteDimensional
      continuous_invFun := ofPair.continuous_of_finiteDimensional }
  have hctrl_conj := isControllable_conj hS_det hctrl
  have hctrl_plus : Matrix.IsControllable APlus BPlus := by
    rw [Matrix.isControllable_real_iff_pbh] at hctrl_conj ⊢
    intro lam v hv hAv hBv
    let w₀ : Fin kMinus ⊕ Fin kPlus → ℂ := Sum.elim 0 v
    let w : Fin n → ℂ := fun i ↦ w₀ (e i)
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| funext fun j ↦ by
      simpa [w, w₀] using congrFun hw0 (e.symm (Sum.inr j))
    have hblockT : (S⁻¹ * A * S)ᵀ =
        (Matrix.fromBlocks ANegᵀ 0 0 APlusᵀ).reindex e.symm e.symm := by
      rw [hblock, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.transpose_zero]
    have hAw : ((S⁻¹ * A * S)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = lam • w := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hblockT, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Pi.smul_apply, smul_eq_mul, w]
      refine (e.sum_comp fun y ↦
        (algebraMap ℝ ℂ) (Matrix.fromBlocks ANegᵀ 0 0 APlusᵀ (e i) y) * w₀ y).trans ?_
      simp only [Fintype.sum_sum_type]
      cases h : e i with
      | inl i1 => simp [w₀]
      | inr i2 => simpa [w₀, Matrix.mulVec, dotProduct, Matrix.map_apply] using congrFun hAv i2
    have hBw : (Btildeᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, Pi.zero_apply,
        w]
      have hre : (∑ i : Fin n, (algebraMap ℝ ℂ) (Btilde i j) * w₀ (e i)) =
          ∑ i : Fin n, (algebraMap ℝ ℂ) (Btilde (e.symm (e i)) j) * w₀ (e i) := by simp
      rw [hre]
      refine (e.sum_comp fun y ↦ (algebraMap ℝ ℂ) (Btilde (e.symm y) j) * w₀ y).trans ?_
      simp only [Fintype.sum_sum_type, w₀, Sum.elim_inl, Sum.elim_inr]
      simpa [BPlus, Matrix.mulVec, dotProduct, Matrix.map_apply] using congrFun hBv j
    exact hctrl_conj lam w hw_ne hAw hBw
  have hexp_conj (t : ℝ) :
      S⁻¹ * exp (t • A) * S =
        (Matrix.fromBlocks (exp (t • ANeg)) 0 0 (exp (t • APlus))).reindex e.symm e.symm := by
    have hsmul : t • (Matrix.fromBlocks ANeg 0 0 APlus).reindex e.symm e.symm =
        (Matrix.fromBlocks (t • ANeg) 0 0 (t • APlus)).reindex e.symm e.symm := by
      ext i j; rcases h1 : e i with i1 | i2 <;> rcases h2 : e j with j1 | j2 <;>
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
    rw [← Matrix.exp_conj' S (t • A) (Matrix.isUnit_iff_isUnit_det _ |>.mpr
        (isUnit_iff_ne_zero.mpr hS_det)),
      mul_smul_comm, smul_mul_assoc, hblock, hsmul, exp_reindex_eq,
      Matrix.exp_fromBlocks_diagonal]
  have hΦ_exp (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      Φ (matCLM (exp (t • A)) x) =
        (matCLM (exp (t • ANeg)) (Φ x).1, matCLM (exp (t • APlus)) (Φ x).2) := by
    have hM : S⁻¹ * exp (t • A) =
        (Matrix.fromBlocks (exp (t • ANeg)) 0 0 (exp (t • APlus))).reindex e.symm e.symm * S⁻¹ := by
      rw [← hexp_conj t, Matrix.mul_assoc, hS_inv', Matrix.mul_one]
    have hvec (p : Fin kMinus ⊕ Fin kPlus) :
        (matCLM S⁻¹ (matCLM (exp (t • A)) x)).ofLp (e.symm p) =
          (Matrix.fromBlocks (exp (t • ANeg)) 0 0 (exp (t • APlus)) *ᵥ
            fun q ↦ (matCLM S⁻¹ x).ofLp (e.symm q)) p := by
      simp only [matCLM_apply, Matrix.mulVec_mulVec, hM, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hre : (∑ y : Fin n, Matrix.fromBlocks (exp (t • ANeg)) 0 0 (exp (t • APlus)) p (e y) *
          (S⁻¹ y j * x.ofLp j)) =
          ∑ y : Fin n, Matrix.fromBlocks (exp (t • ANeg)) 0 0 (exp (t • APlus)) p (e y) *
            (S⁻¹ (e.symm (e y)) j * x.ofLp j) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [e.symm_apply_apply]
      rw [hre]
      exact e.sum_comp fun q ↦
        Matrix.fromBlocks (exp (t • ANeg)) 0 0 (exp (t • APlus)) p q *
          (S⁻¹ (e.symm q) j * x.ofLp j)
    refine Prod.ext (WithLp.ofLp_injective _ (funext fun i ↦ ?_))
      (WithLp.ofLp_injective _ (funext fun i ↦ ?_))
    · change (matCLM S⁻¹ (matCLM (exp (t • A)) x)).ofLp (e.symm (Sum.inl i)) = _
      rw [hvec (Sum.inl i)]; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Φ, toPair]
    · change (matCLM S⁻¹ (matCLM (exp (t • A)) x)).ofLp (e.symm (Sum.inr i)) = _
      rw [hvec (Sum.inr i)]; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Φ, toPair]
  have hΦ_B (u : EuclideanSpace ℝ (Fin m)) :
      Φ (matCLM B u) = (matCLM BNeg u, matCLM BPlus u) :=
    Prod.ext
      (WithLp.ofLp_injective _ (funext fun i ↦ by
        change ((matCLM S⁻¹) (matCLM B u)).ofLp (e.symm (Sum.inl i)) = (matCLM BNeg u).ofLp i
        simp only [matCLM_apply, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
          Btilde, BNeg, Matrix.of_apply, Matrix.mul_apply]))
      (WithLp.ofLp_injective _ (funext fun i ↦ by
        change ((matCLM S⁻¹) (matCLM B u)).ofLp (e.symm (Sum.inr i)) = (matCLM BPlus u).ofLp i
        simp only [matCLM_apply, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
          Btilde, BPlus, Matrix.of_apply, Matrix.mul_apply]))
  have hproj_split (x : EuclideanSpace ℝ (Fin n)) :
      (Φ (hyperbolicUnstableProj A x)).1 = 0 ∧ (Φ (hyperbolicUnstableProj A x)).2 = (Φ x).2 := by
    have hu_mem : Φ.symm (0, (Φ x).2) ∈ unstableSubspace A := by
      rw [mem_unstableSubspace_iff]
      have heq : (fun t : ℝ ↦ matCLM (exp (t • A)) (Φ.symm (0, (Φ x).2))) =
          fun t : ℝ ↦ Φ.symm (0, matCLM (exp (t • APlus)) (Φ x).2) := by
        funext t; refine Φ.injective ?_
        rw [hΦ_exp, Φ.apply_symm_apply, Φ.apply_symm_apply, map_zero]
      rw [heq]
      obtain ⟨K, α, hK, hα, hdec⟩ := exists_exp_neg_decay_of_antiHurwitz hAPlus
      refine squeeze_zero_norm' ?_ (by
        simpa using (((tendsto_exp_pos_atBot hα).const_mul K).mul_const ‖(Φ x).2‖).const_mul
          ‖Φ.symm.toContinuousLinearMap‖)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      calc ‖Φ.symm (0, matCLM (exp (t • APlus)) (Φ x).2)‖
          ≤ ‖Φ.symm.toContinuousLinearMap‖ * ‖((0 : EuclideanSpace ℝ (Fin kMinus)),
              matCLM (exp (t • APlus)) (Φ x).2)‖ :=
            ContinuousLinearMap.le_opNorm Φ.symm.toContinuousLinearMap _
        _ = ‖Φ.symm.toContinuousLinearMap‖ * ‖matCLM (exp (t • APlus)) (Φ x).2‖ := by
            simp [Prod.norm_def]
        _ ≤ ‖Φ.symm.toContinuousLinearMap‖ * ((K * Real.exp (α * t)) * ‖(Φ x).2‖) := by
            gcongr; refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            have hle := hdec (-t) (by linarith); rw [neg_neg] at hle
            exact mul_le_mul_of_nonneg_right (by simpa [mul_neg, neg_mul] using hle)
              (norm_nonneg _)
        _ = ‖Φ.symm.toContinuousLinearMap‖ * (K * Real.exp (α * t) * ‖(Φ x).2‖) := by ring
    have hs_mem : Φ.symm ((Φ x).1, 0) ∈ stableSubspace A := by
      rw [mem_stableSubspace_iff]
      have heq : (fun t : ℝ ↦ matCLM (exp (t • A)) (Φ.symm ((Φ x).1, 0))) =
          fun t : ℝ ↦ Φ.symm (matCLM (exp (t • ANeg)) (Φ x).1, 0) := by
        funext t; refine Φ.injective ?_
        rw [hΦ_exp, Φ.apply_symm_apply, Φ.apply_symm_apply, map_zero]
      rw [heq]
      obtain ⟨K, α, hK, hα, hdec⟩ := exists_exp_decay_of_isHurwitzStable hANeg
      refine squeeze_zero_norm' ?_ (by
        simpa using (((tendsto_exp_neg_atTop hα).const_mul K).mul_const ‖(Φ x).1‖).const_mul
          ‖Φ.symm.toContinuousLinearMap‖)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      calc ‖Φ.symm (matCLM (exp (t • ANeg)) (Φ x).1, 0)‖
          ≤ ‖Φ.symm.toContinuousLinearMap‖ * ‖(matCLM (exp (t • ANeg)) (Φ x).1,
              (0 : EuclideanSpace ℝ (Fin kPlus)))‖ :=
            ContinuousLinearMap.le_opNorm Φ.symm.toContinuousLinearMap _
        _ = ‖Φ.symm.toContinuousLinearMap‖ * ‖matCLM (exp (t • ANeg)) (Φ x).1‖ := by
            simp [Prod.norm_def]
        _ ≤ ‖Φ.symm.toContinuousLinearMap‖ * ((K * Real.exp (-α * t)) * ‖(Φ x).1‖) := by
            gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hdec t ht) (norm_nonneg _))
        _ = ‖Φ.symm.toContinuousLinearMap‖ * (K * Real.exp (-(α * t)) * ‖(Φ x).1‖) := by
            rw [neg_mul]
    have hdecomp : x = Φ.symm (0, (Φ x).2) + Φ.symm ((Φ x).1, 0) := by
      apply Φ.injective; simp [map_add]
    have hP : hyperbolicUnstableProj A x = Φ.symm (0, (Φ x).2) := by
      conv_lhs => rw [hdecomp, map_add, hyperbolicUnstableProj_apply_of_mem_unstable hA hu_mem,
        hyperbolicUnstableProj_apply_of_mem_stable hA hs_mem, add_zero]
    rw [hP, Φ.apply_symm_apply]; exact ⟨rfl, rfl⟩
  refine ⟨kMinus, kPlus, Φ, ANeg, BNeg, APlus, BPlus, hANeg, hAPlus, hctrl_plus, hproj_split,
    fun x₀ u t ht hu ↦ ?_⟩
  have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) ht hu
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin kMinus))
    (EuclideanSpace ℝ (Fin kPlus))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin kMinus))
    (EuclideanSpace ℝ (Fin kPlus))
  have hfst_traj : (Φ (stateTrajectory A B x₀ u t)).1 = stateTrajectory ANeg BNeg (Φ x₀).1 u t := by
    have hcomm : (Φ (∫ τ in (0 : ℝ)..t, matCLM (exp ((-τ) • A) * B) (u τ))).1 =
        ∫ τ in (0 : ℝ)..t, (Φ (matCLM (exp ((-τ) • A) * B) (u τ))).1 :=
      ((fstL.comp Φ.toContinuousLinearMap).intervalIntegral_comp_comm hint).symm
    rw [stateTrajectory_def, map_add, map_add, hΦ_exp, hΦ_exp, Prod.fst_add, hcomm,
      stateTrajectory_def]
    dsimp only; rw [map_add]
    congr 1; congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [matCLM_mul, hΦ_exp, hΦ_B, ← matCLM_mul]
  have hsnd_traj :
      (Φ (stateTrajectory A B x₀ u t)).2 = stateTrajectory APlus BPlus (Φ x₀).2 u t := by
    have hcomm : (Φ (∫ τ in (0 : ℝ)..t, matCLM (exp ((-τ) • A) * B) (u τ))).2 =
        ∫ τ in (0 : ℝ)..t, (Φ (matCLM (exp ((-τ) • A) * B) (u τ))).2 :=
      ((sndL.comp Φ.toContinuousLinearMap).intervalIntegral_comp_comm hint).symm
    rw [stateTrajectory_def, map_add, map_add, hΦ_exp, hΦ_exp, Prod.snd_add, hcomm,
      stateTrajectory_def]
    dsimp only; rw [map_add]
    congr 1; congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [matCLM_mul, hΦ_exp, hΦ_B]; dsimp only; rw [← matCLM_mul]
  refine ⟨hfst_traj, hsnd_traj, ?_⟩
  rw [← hyperbolicUnstableProj_stateTrajectory hA B x₀ ht hu]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ Φ.injective (by
    rw [map_zero]
    exact Prod.ext (hproj_split _).1 ((hproj_split _).2.trans (hsnd_traj.trans h0)))⟩
  rw [← hsnd_traj, ← (hproj_split (stateTrajectory A B x₀ u t)).2, h0, map_zero]; rfl

/-- Forward convergence to `0` for a Hurwitz-stable matrix under any `u ∈ 𝒰_∞`. -/
theorem tendsto_stateTrajectory_zero_of_isHurwitzStable {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : A.IsHurwitzStable) (x₀ : EuclideanSpace ℝ (Fin n))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControlInf u) :
    Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) := by
  obtain ⟨K, α, hK, hα, hdec⟩ := exists_exp_decay_of_isHurwitzStable hA
  let F : ℝ → ℝ → EuclideanSpace ℝ (Fin n) := fun t τ ↦
    if τ ≤ t then matCLM (exp ((t - τ) • A) * B) (u τ) else 0
  have h1 : Tendsto (fun t : ℝ ↦ matCLM (exp (t • A)) x₀) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using ((tendsto_exp_neg_atTop hα).const_mul K).mul_const ‖x₀‖)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by simpa [neg_mul] using hdec t ht) (norm_nonneg _))
  have h2 : Tendsto (fun t : ℝ ↦ ∫ τ in Ici (0 : ℝ), F t τ) atTop (𝓝 0) := by
    rw [show (0 : EuclideanSpace ℝ (Fin n)) = ∫ _ in Ici (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))
      by simp]
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ici 0))
      (fun τ ↦ (K * ‖matCLM B‖) * ‖u τ‖) (l := atTop) ?_ ?_ (hu.1.norm.const_mul _) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      have heq_ind : F t = (Iic t).indicator (fun τ ↦ matCLM (exp ((t - τ) • A) * B) (u τ)) := by
        ext τ i; by_cases h : τ ≤ t <;> simp [F, h, Set.indicator]
      rw [heq_ind, aestronglyMeasurable_indicator_iff measurableSet_Iic]
      have hsum : (fun τ ↦ matCLM (exp ((t - τ) • A) * B) (u τ)) =
          fun τ ↦ ∑ j : Fin m, (u τ).ofLp j •
            matCLM (exp ((t - τ) • A) * B) (EuclideanSpace.single j 1) := by
        ext τ i; simp [matCLM_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hsum]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hj : AEStronglyMeasurable (fun τ ↦ (u τ).ofLp j)
          ((volume.restrict (Ici 0)).restrict (Iic t)) :=
        (((continuous_apply j).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
          ).comp_aestronglyMeasurable hu.1.aestronglyMeasurable).mono_measure
          Measure.restrict_le_self
      have hc : Continuous fun τ : ℝ ↦
          matCLM (exp ((t - τ) • A) * B) (EuclideanSpace.single j 1) := by
        have hcomp :
            (fun τ : ℝ ↦ matCLM (exp ((t - τ) • A) * B) (EuclideanSpace.single j 1)) =
            fun τ : ℝ ↦ matCLM (exp ((-(τ - t)) • A) * B) (EuclideanSpace.single j 1) := by
          funext τ; rw [show t - τ = -(τ - t) by ring]
        rw [hcomp]
        exact ((continuous_exp_neg_smul_mul A B).comp (continuous_sub_right t)).clm_apply
          continuous_const
      exact hj.smul hc.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      filter_upwards with τ
      dsimp only [F]; split_ifs with hτt
      · have hexp_le : Real.exp (-α * (t - τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc ‖matCLM (exp ((t - τ) • A) * B) (u τ)‖
            = ‖matCLM (exp ((t - τ) • A)) (matCLM B (u τ))‖ := by rw [matCLM_mul]
          _ ≤ (K * Real.exp (-α * (t - τ))) * (‖matCLM B‖ * ‖u τ‖) :=
              (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
                (by simpa [neg_mul] using hdec (t - τ) (by linarith))
                (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                (mul_nonneg hK.le (Real.exp_pos _).le))
          _ ≤ (K * 1) * (‖matCLM B‖ * ‖u τ‖) := by gcongr
          _ = (K * ‖matCLM B‖) * ‖u τ‖ := by ring
      · simp [mul_nonneg (mul_nonneg hK.le (norm_nonneg _)) (norm_nonneg _)]
    · filter_upwards with τ
      refine squeeze_zero_norm' (a := fun t ↦ (K * Real.exp (α * τ) * ‖matCLM B‖ * ‖u τ‖) *
          Real.exp (-α * t)) ?_ (by
        simpa using (tendsto_exp_neg_atTop hα).const_mul _)
      filter_upwards [eventually_ge_atTop τ] with t htτ
      have hsub : Real.exp (-α * (t - τ)) = Real.exp (α * τ) * Real.exp (-α * t) := by
        rw [← Real.exp_add]; ring_nf
      dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd htτ h]
      calc ‖matCLM (exp ((t - τ) • A) * B) (u τ)‖
          = ‖matCLM (exp ((t - τ) • A)) (matCLM B (u τ))‖ := by rw [matCLM_mul]
        _ ≤ (K * Real.exp (-α * (t - τ))) * (‖matCLM B‖ * ‖u τ‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
              (by simpa [neg_mul] using hdec (t - τ) (by linarith))
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              (mul_nonneg hK.le (Real.exp_pos _).le))
        _ = (K * Real.exp (α * τ) * ‖matCLM B‖ * ‖u τ‖) * Real.exp (-α * t) := by
            rw [hsub]; ring
  have heq_traj : ∀ᶠ t : ℝ in atTop,
      stateTrajectory A B x₀ u t = matCLM (exp (t • A)) x₀ + ∫ τ in Ici (0 : ℝ), F t τ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) ht
      (isAdmissibleControl_of_inf hu)
    rw [stateTrajectory_def, map_add, ← (matCLM (exp (t • A))).intervalIntegral_comp_comm hint]
    congr 1
    have hcongr : (∫ τ in (0 : ℝ)..t, matCLM (exp (t • A)) (matCLM (exp ((-τ) • A) * B) (u τ))) =
        ∫ τ in (0 : ℝ)..t, matCLM (exp ((t - τ) • A) * B) (u τ) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← matCLM_mul, ← Matrix.mul_assoc]
      congr 2
      have hcomm : Commute (t • A) ((-τ) • A) :=
        ((Commute.refl A).smul_left t).smul_right (-τ)
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, sub_eq_add_neg]
    rw [hcongr, intervalIntegral.integral_of_le ht,
      ← inter_eq_right.mpr (show Ioc (0 : ℝ) t ⊆ Ici 0 from fun _ h ↦ h.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ici ?_
    have hne0 : ∀ᵐ τ : ℝ ∂volume, τ ≠ 0 := by simp [ae_iff]
    filter_upwards [hne0] with τ hτ0 hτ_ici
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_ici hτ0.symm
    by_cases hτt : τ ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hτ_pos, hτt⟩)]; simp [F, hτt]
    · rw [Set.indicator_of_notMem (fun (h : τ ∈ Ioc 0 t) ↦ hτt h.2)]; simp [F, hτt]
  simpa using (h1.add h2).congr' (heq_traj.mono fun _ h ↦ h.symm)

end HyperbolicDecomposition

end Papers.arxiv_2404_07913

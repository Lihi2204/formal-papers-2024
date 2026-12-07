module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.DistanceOracle

import PaperLib.Probability.EmpiricalProcess.Basic
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Distance Oracle Guarantees and Measurable Subspace Decomposition

Formalization of Proposition `prop:L_2_Oracle` (`distance_oracle_bounds`), the
general-threshold oracle upper bound (`distance_oracle_upper_general`), and Lemma
`lem:construction_E_Eperp` (`exists_subspace_decomposition`) from Pedro Abdalla & Shahar
Mendelson, "Covariance estimation with direction dependence accuracy" (`arXiv:2402.08288`,
`main.tex:596-869`).

## Main declarations

* `distance_oracle_upper_general_compl`, `distance_oracle_upper_general`: uniform upper bound
  on `trimmedOracle θ x u` for any variance threshold `M > 0` with `∑ min(λ_i, M) ≤ (1/32) N M`.
* `distance_oracle_lower_general_compl`: uniform lower bound on `trimmedOracle θ x u` for
  directions with `marginalVar μ u ≥ M` via `small_ball_method_compl` and homogeneity.
* `oracleTheta`, `oracleLowerConst`, `oracleSampleConst`, `distance_oracle_bounds`: Proposition
  `prop:L_2_Oracle` Parts (1) and (2).
* `rationalSubspace`, `subspaceEstimatorIdx`, `subspaceEstimator`,
  `measurable_subspaceEstimatorIdx`, `finrank_subspaceEstimator`, `exists_subspace_decomposition`:
  countable dense rational-subspace construction of the data-dependent `r`-dimensional subspace `E`
  (Lemma `lem:construction_E_Eperp`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_08288

/-! ### 1. General-Threshold Upper and Lower Bounds for `trimmedOracle` -/

private lemma marginalVar_smul_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    marginalVar μ (c • u) = c ^ 2 * marginalVar μ u := by
  simp only [marginalVar_def, inner_smul_right, mul_pow, integral_const_mul]

private lemma continuous_integral_ramp {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (A : ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ ∫ y, smallBallRamp A |⟪y, u⟫| ∂μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro u
    exact ((continuous_smallBallRamp A).comp
      (continuous_abs.comp (continuous_id.inner continuous_const))).aestronglyMeasurable
  · intro u
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (smallBallRamp_nonneg A _)]
    exact smallBallRamp_le_one A _
  · exact ae_of_all _ fun y ↦
      (continuous_smallBallRamp A).comp (continuous_abs.comp (continuous_const.inner continuous_id))

/-- Complement-form upper bound on `trimmedOracle` for any threshold `M > 0` satisfying
`∑ i, min (orderedEigenvalue Σ (i + 1)) M ≤ (1 / 32) * N * M`: with failure probability at most
`exp (-θ ^ 2 * N / 2)`, every `u ∈ unitBall d` with `marginalVar μ u ≤ M` satisfies
`trimmedOracle θ x u ≤ (16 / θ ^ 2) * M`. -/
theorem distance_oracle_upper_general_compl {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    {θ M : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM : 0 < M)
    (hsum : ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M ≤
      (1 / 32 : ℝ) * (N : ℝ) * M) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ u ∈ unitBall d, marginalVar μ u ≤ M →
          trimmedOracle θ x u ≤ (16 / θ ^ 2) * M} ≤
      Real.exp (-θ ^ 2 * (N : ℝ) / 2) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set π := Measure.pi (fun _ : Fin N ↦ μ)
  set T : Set (EuclideanSpace ℝ (Fin d)) := unitBall d ∩ {u | marginalVar μ u ≤ M}
  have hT_sub : T ⊆ unitBall d := Set.inter_subset_left
  obtain ⟨T₀, hT₀_sub, hT₀_count, hT₀_dense⟩ := exists_countable_dense_subset T
  set A : ℝ := 2 * Real.sqrt M / θ
  have hA : 0 < A := by positivity
  set φ : ℝ → ℝ := fun s ↦ smallBallRamp A |s|
  set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun u y ↦ φ ⟪y, u⟫
  set 𝒢₀ : Set (EuclideanSpace ℝ (Fin d) → ℝ) := g '' T₀
  have hφ_cont : Continuous φ := (continuous_smallBallRamp A).comp continuous_abs
  have h𝒢₀_count : 𝒢₀.Countable := hT₀_count.image g
  have h𝒢₀_meas : ∀ f ∈ 𝒢₀, Measurable f := by
    rintro _ ⟨u, _, rfl⟩
    exact hφ_cont.measurable.comp (continuous_id.inner continuous_const).measurable
  have hφ_bdd : ∀ s, |φ s| ≤ 1 := fun s ↦ by
    rw [abs_of_nonneg (smallBallRamp_nonneg A _)]
    exact smallBallRamp_le_one A _
  have h𝒢₀_bdd : ∀ f ∈ 𝒢₀, ∀ y, |f y| ≤ 1 := by rintro _ ⟨u, _, rfl⟩ y; exact hφ_bdd _
  have h𝒢₀_osc : ∀ f ∈ 𝒢₀, ∀ a b, |f a - f b| ≤ 1 := by
    rintro _ ⟨u, _, rfl⟩ a b
    dsimp only [g, φ]
    exact abs_sub_le_iff.mpr
      ⟨by linarith [smallBallRamp_le_one A |⟪a, u⟫|, smallBallRamp_nonneg A |⟪b, u⟫|],
       by linarith [smallBallRamp_le_one A |⟪b, u⟫|, smallBallRamp_nonneg A |⟪a, u⟫|]⟩
  have h𝒢₀_int : ∀ f ∈ 𝒢₀, Integrable f μ := fun f hf ↦
    Integrable.of_bound (h𝒢₀_meas f hf).aestronglyMeasurable 1
      (ae_of_all μ fun y ↦ (Real.norm_eq_abs _).trans_le (h𝒢₀_bdd f hf y))
  have hMcD := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin N) μ
    h𝒢₀_count h𝒢₀_meas h𝒢₀_int zero_lt_one h𝒢₀_osc (t := θ / 2) (by positivity)
  have hexp_eq : -2 * (Fintype.card (Fin N) : ℝ) * (θ / 2) ^ 2 / 1 ^ 2 =
      -θ ^ 2 * (N : ℝ) / 2 := by
    rw [Fintype.card_fin]; ring
  rw [hexp_eq] at hMcD
  have hφ_lip : ∀ a b : ℝ, |φ a - φ b| ≤ A⁻¹ * |a - b| := fun a b ↦
    (abs_smallBallRamp_sub_le hA |a| |b|).trans
      (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (inv_nonneg.mpr hA.le))
  have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin N) μ
    h𝒢₀_count h𝒢₀_meas zero_le_one h𝒢₀_bdd
  have hpop := populationRademacher_comp_lip_le hN (hμ2.mono_exponent (by norm_num))
    hT₀_sub hT₀_count hT₀_dense hT_sub (inv_nonneg.mpr hA.le) hφ_cont.measurable hφ_bdd hφ_lip
  have hrad := ellipsoid_rademacher_bound hN hμ2 hmean hM
  have hE_le : ∫ y, empiricalSupExcess μ 𝒢₀ y ∂π ≤ θ / 4 := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrad_le : Real.sqrt (2 / (N : ℝ) *
        ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M) ≤
        Real.sqrt M / 4 := by
      have h1 : 2 / (N : ℝ) *
          ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M ≤ M / 16 := by
        calc 2 / (N : ℝ) *
              ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M
            ≤ 2 / (N : ℝ) * ((1 / 32 : ℝ) * (N : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = M / 16 := by field_simp [hNpos.ne']; ring
      calc Real.sqrt (2 / (N : ℝ) *
              ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M)
          ≤ Real.sqrt (M / 16) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt ((Real.sqrt M / 4) ^ 2) := by
            congr 1; rw [div_pow, Real.sq_sqrt hM.le]; norm_num
        _ = Real.sqrt M / 4 := Real.sqrt_sq (by positivity)
    have h2A : 2 * A⁻¹ * (Real.sqrt M / 4) = θ / 4 := by
      simp only [A]
      have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
      field_simp [hθ0.ne', hsM]
    have h1 : ∫ y, empiricalSupExcess μ 𝒢₀ y ∂π ≤
        2 * A⁻¹ * absPopulationRademacherComplexity (Fin N) μ
          ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, u⟫) '' T) := by linarith
    have h2 : 2 * A⁻¹ * absPopulationRademacherComplexity (Fin N) μ
          ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, u⟫) '' T) ≤
        2 * A⁻¹ * (Real.sqrt M / 4) :=
      mul_le_mul_of_nonneg_left (hrad.trans hrad_le) (by positivity)
    linarith
  -- Pointwise Markov bound `E[φ(⟪X, u⟫)] ≤ θ / 4` for `u ∈ T`.
  have hmarkov_u : ∀ u ∈ T, ∫ y, g u y ∂μ ≤ θ / 4 := by
    intro u hu
    have hlin2 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, u⟫) 2 μ := by
      simpa [real_inner_comm] using (innerSL ℝ u).comp_memLp' hμ2
    have hsq_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, u⟫ ^ 2) μ :=
      hlin2.integrable_sq
    have hgu_int : Integrable (g u) μ :=
      Integrable.of_bound
        (hφ_cont.comp (continuous_id.inner continuous_const)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hφ_bdd _))
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d), g u y ≤ (A ^ 2)⁻¹ * ⟪y, u⟫ ^ 2 := fun y ↦ by
      by_cases hA_le : A ≤ |⟪y, u⟫|
      · have h1 : A ^ 2 ≤ ⟪y, u⟫ ^ 2 := by
          rw [← sq_abs ⟪y, u⟫]
          exact pow_le_pow_left₀ hA.le hA_le 2
        have h2 : 1 ≤ (A ^ 2)⁻¹ * ⟪y, u⟫ ^ 2 := by
          rw [← div_eq_inv_mul, one_le_div (sq_pos_of_pos hA)]
          exact h1
        exact (smallBallRamp_le_one A _).trans h2
      · rw [show g u y = smallBallRamp A |⟪y, u⟫| from rfl,
          smallBallRamp_eq_zero_of_le hA (le_of_not_ge hA_le)]
        positivity
    have hint_le : ∫ y, g u y ∂μ ≤ (A ^ 2)⁻¹ * marginalVar μ u := by
      rw [marginalVar_def, ← integral_const_mul]
      exact integral_mono hgu_int (hsq_int.const_mul _) hpt
    have hA2 : (A ^ 2)⁻¹ * M = θ ^ 2 / 4 := by
      simp only [A, div_pow, mul_pow, Real.sq_sqrt hM.le]
      field_simp [hθ0.ne', hM.ne']
      ring
    have hθsq : θ ^ 2 ≤ θ := by nlinarith
    calc ∫ y, g u y ∂μ ≤ (A ^ 2)⁻¹ * marginalVar μ u := hint_le
      _ ≤ (A ^ 2)⁻¹ * M := mul_le_mul_of_nonneg_left hu.2 (by positivity)
      _ = θ ^ 2 / 4 := hA2
      _ ≤ θ / 4 := by linarith
  refine (measureReal_mono ?_ (measure_ne_top π _)).trans hMcD
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra hlt
  push Not at hlt
  apply hx
  intro u hu_ball hu_var
  have hu : u ∈ T := ⟨hu_ball, hu_var⟩
  have hexcess_u : empiricalExpectation x (g u) - ∫ y, g u y ∂μ ≤ empiricalSupExcess μ 𝒢₀ x := by
    set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
      empiricalExpectation x (g v) - ∫ y, g v y ∂μ
    have hψ_cont : Continuous ψ := by
      refine Continuous.sub ?_ (continuous_integral_ramp A)
      simp_rw [empiricalExpectation_def]
      exact continuous_const.mul (by fun_prop)
    have hψ_bdd : BddAbove (ψ '' T) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      have h1 : |empiricalExpectation x (g v)| ≤ 1 := by
        rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        calc (N : ℝ)⁻¹ * |∑ i : Fin N, g v (x i)|
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |g v (x i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hφ_bdd _) (by positivity)
          _ = 1 := by simp [hNpos.ne']
      have h2 : |∫ y, g v y ∂μ| ≤ 1 := by
        simpa [Real.norm_eq_abs, probReal_univ] using
          norm_integral_le_of_norm_le_const (μ := μ) (C := (1 : ℝ))
            (ae_of_all μ fun y ↦ (Real.norm_eq_abs _).trans_le (hφ_bdd _))
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    have hsup_eq : sSup (ψ '' T) = empiricalSupExcess μ 𝒢₀ x := by
      rw [sSup_image_eq_of_dense hT₀_sub hT₀_dense hψ_cont hψ_bdd, empiricalSupExcess_def]
      congr 1
      ext r
      simp only [𝒢₀, Set.mem_image]
      exact ⟨fun ⟨v, hv, hr⟩ ↦ ⟨g v, ⟨v, hv, rfl⟩, hr⟩,
        fun ⟨_, ⟨v, hv, hf⟩, hr⟩ ↦ ⟨v, hv, by rwa [← hf] at hr⟩⟩
    rw [← hsup_eq]
    exact le_csSup hψ_bdd ⟨u, hu, rfl⟩
  have hemp_le : empiricalExpectation x (g u) ≤ θ := by linarith [hmarkov_u u hu]
  have hcard_le : ((Finset.univ.filter fun j : Fin N ↦ (16 / θ ^ 2) * M ≤ ⟪x j, u⟫ ^ 2).card : ℝ) ≤
      θ * (N : ℝ) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h2A_sq : (2 * A) ^ 2 = (16 / θ ^ 2) * M := by
      simp only [A]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hM.le]
      ring
    have hind_sum :
        ((Finset.univ.filter fun j : Fin N ↦ (16 / θ ^ 2) * M ≤ ⟪x j, u⟫ ^ 2).card : ℝ) ≤
          ∑ j : Fin N, g u (x j) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hiff : (16 / θ ^ 2) * M ≤ ⟪x j, u⟫ ^ 2 ↔ 2 * A ≤ |⟪x j, u⟫| := by
        rw [← h2A_sq, ← sq_abs ⟪x j, u⟫]
        exact ⟨fun h ↦ (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp h,
          fun h ↦ pow_le_pow_left₀ (by positivity) h 2⟩
      simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hiff] using
        indicator_le_smallBallRamp (s := |⟪x j, u⟫|) hA
    rw [empiricalExpectation_def, Fintype.card_fin] at hemp_le
    calc ((Finset.univ.filter fun j : Fin N ↦ (16 / θ ^ 2) * M ≤ ⟪x j, u⟫ ^ 2).card : ℝ)
        ≤ ∑ j : Fin N, g u (x j) := hind_sum
      _ = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ j : Fin N, g u (x j)) := by field_simp [hNpos.ne']
      _ ≤ (N : ℝ) * θ := mul_le_mul_of_nonneg_left hemp_le hNpos.le
      _ = θ * (N : ℝ) := mul_comm _ _
  exact trimmedOracle_le_of_card_le hN hθ1 x u hcard_le

/-- High-probability general-threshold upper bound on `trimmedOracle`. -/
theorem distance_oracle_upper_general {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    {θ M : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM : 0 < M)
    (hsum : ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M ≤
      (1 / 32 : ℝ) * (N : ℝ) * M) :
    1 - Real.exp (-θ ^ 2 * (N : ℝ) / 2) ≤
      (Measure.pi (fun _ : Fin N ↦ μ)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ unitBall d, marginalVar μ u ≤ M →
            trimmedOracle θ x u ≤ (16 / θ ^ 2) * M} :=
  measureReal_compl_le_imp (distance_oracle_upper_general_compl hN hμ2 hmean hθ0 hθ1 hM hsum)

/-- Trimming fraction `θ(κ) = 1 / (16 κ^4)` used in Proposition `prop:L_2_Oracle`. -/
@[expose]
noncomputable def oracleTheta (κ : ℝ) : ℝ :=
  (16 * κ ^ 4)⁻¹

lemma oracleTheta_def (κ : ℝ) : oracleTheta κ = (16 * κ ^ 4)⁻¹ := rfl

lemma oracleTheta_pos {κ : ℝ} (hκ : 0 < κ) : 0 < oracleTheta κ := by
  rw [oracleTheta_def]; positivity

lemma oracleTheta_lt_one {κ : ℝ} (hκ : 1 ≤ κ) : oracleTheta κ < 1 := by
  rw [oracleTheta_def]
  have h16 : (1 : ℝ) < 16 * κ ^ 4 := by
    have : (1 : ℝ) ≤ κ ^ 4 := one_le_pow₀ hκ
    linarith
  exact inv_lt_one_of_one_lt₀ h16

/-- Lower-bound proportionality constant `c_low(θ, κ) = (θ / 2) * κ² * √(θ / 8)` for
Proposition `prop:L_2_Oracle` Part (2). -/
@[expose]
noncomputable def oracleLowerConst (θ κ : ℝ) : ℝ :=
  θ * Real.sqrt (θ / 8) / 2 * κ ^ 2

lemma oracleLowerConst_def (θ κ : ℝ) :
    oracleLowerConst θ κ = θ * Real.sqrt (θ / 8) / 2 * κ ^ 2 := rfl

lemma oracleLowerConst_pos {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) : 0 < oracleLowerConst θ κ := by
  rw [oracleLowerConst_def]; positivity

/-- Sample-size constant `κ̃(κ) = 262144 * √2 * κ^8` ensuring the Rademacher terms in Proposition
`prop:L_2_Oracle` are dominated by `θ / 4`. -/
@[expose]
noncomputable def oracleSampleConst (κ : ℝ) : ℝ :=
  262144 * Real.sqrt 2 * κ ^ 8

lemma oracleSampleConst_def (κ : ℝ) : oracleSampleConst κ = 262144 * Real.sqrt 2 * κ ^ 8 := rfl

/-- Complement-form lower bound on `trimmedOracle` for any threshold `M > 0`: under
`SatisfiesL4L2Equiv μ κ`, `0 < θ ≤ oracleTheta κ`, and
`∑ min(λ_i, M) ≤ (θ ^ 2 * κ ^ 2 * √(θ / 8) / 128) * N * M`, with failure probability at most
`exp (-θ ^ 2 * N / 8)`, every `u ∈ unitBall d` with `M ≤ marginalVar μ u` satisfies
`oracleLowerConst θ κ * marginalVar μ u ≤ trimmedOracle θ x u`. -/
theorem distance_oracle_lower_general_compl {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    {θ M : ℝ} (hθ0 : 0 < θ) (hθ_le : θ ≤ oracleTheta κ) (hM : 0 < M)
    (hsum : ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M ≤
      (θ ^ 2 * (κ ^ 2 * Real.sqrt (θ / 8)) / 128) * (N : ℝ) * M) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ u ∈ unitBall d, M ≤ marginalVar μ u →
          oracleLowerConst θ κ * marginalVar μ u ≤ trimmedOracle θ x u} ≤
      Real.exp (-θ ^ 2 * (N : ℝ) / 8) := by
  have : IsProbabilityMeasure μ := hL4.1
  have hμ2 : MemLp id 2 μ := hL4.memLp_two
  have hmean : ∫ x, x ∂μ = 0 := hL4.2.2.1
  set π := Measure.pi (fun _ : Fin N ↦ μ)
  set T : Set (EuclideanSpace ℝ (Fin d)) := unitBall d ∩ {u | marginalVar μ u = M}
  rcases T.eq_empty_or_nonempty with hTe | ⟨u₀, hu₀⟩
  · -- If no vector in `unitBall d` has `marginalVar = M`, none has `marginalVar ≥ M` either.
    have hnone : ∀ u ∈ unitBall d, ¬ M ≤ marginalVar μ u := by
      intro u hu_ball hge
      have hpos : 0 < marginalVar μ u := lt_of_lt_of_le hM hge
      set c : ℝ := Real.sqrt (M / marginalVar μ u)
      have hc0 : 0 ≤ c := Real.sqrt_nonneg _
      have hc1 : c ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact (div_le_one hpos).mpr hge
      have hcu_ball : c • u ∈ unitBall d := by
        rw [mem_unitBall_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
        calc c * ‖u‖ ≤ 1 * 1 :=
              mul_le_mul hc1 (mem_unitBall_iff.mp hu_ball) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hcu_var : marginalVar μ (c • u) = M := by
        rw [marginalVar_smul_eq, Real.sq_sqrt (div_nonneg hM.le hpos.le),
          div_mul_cancel₀ _ hpos.ne']
      have hmem : c • u ∈ T := ⟨hcu_ball, hcu_var⟩
      rw [hTe] at hmem
      exact hmem
    have hempty : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ u ∈ unitBall d, M ≤ marginalVar μ u →
          oracleLowerConst θ κ * marginalVar μ u ≤ trimmedOracle θ x u} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro u hu hge
      exact absurd hge (hnone u hu)
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have hκ1 : 1 ≤ κ := one_le_of_satisfiesL4L2Equiv hL4 (hu₀.2.symm ▸ hM)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hθ1 : θ < 1 := lt_of_le_of_lt hθ_le (oracleTheta_lt_one hκ1)
  set A₀ : ℝ := κ ^ 2 * Real.sqrt (θ / 8)
  have hA₀_pos : 0 < A₀ := by positivity
  set A' : ℝ := Real.sqrt (A₀ * M)
  have hA'_pos : 0 < A' := Real.sqrt_pos.mpr (mul_pos hA₀_pos hM)
  -- Check `4 * A₀ ≤ 1 / 2`, whence Paley–Zygmund gives `Q_{2A'}(u) ≥ 2 θ` on `T`.
  have h4A₀_le : 4 * A₀ ≤ 1 / 2 := by
    have hθ_div : θ / 8 ≤ (128 * κ ^ 4)⁻¹ := by
      rw [oracleTheta_def] at hθ_le
      calc θ / 8 ≤ (16 * κ ^ 4)⁻¹ / 8 := div_le_div_of_nonneg_right hθ_le (by norm_num)
        _ = (128 * κ ^ 4)⁻¹ := by field_simp [hκ_pos.ne']; ring
    have hsq : Real.sqrt (θ / 8) ≤ (8 * Real.sqrt 2 * κ ^ 2)⁻¹ := by
      have h128 : (128 * κ ^ 4)⁻¹ = ((8 * Real.sqrt 2 * κ ^ 2)⁻¹) ^ 2 := by
        rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [h128] at hθ_div
      exact (Real.sqrt_le_sqrt hθ_div).trans_eq (Real.sqrt_sq (by positivity))
    have hA₀_le : A₀ ≤ (8 * Real.sqrt 2)⁻¹ := by
      calc A₀ = κ ^ 2 * Real.sqrt (θ / 8) := rfl
        _ ≤ κ ^ 2 * (8 * Real.sqrt 2 * κ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (8 * Real.sqrt 2)⁻¹ := by field_simp [hκ_pos.ne']
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc 4 * A₀ ≤ 4 * (8 * Real.sqrt 2)⁻¹ := mul_le_mul_of_nonneg_left hA₀_le (by norm_num)
      _ = (2 * Real.sqrt 2)⁻¹ := by
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; ring
      _ ≤ (2 * 1)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hQ_ge : 2 * θ ≤ sInf ((fun v ↦ μ.real {y | 2 * A' ≤ |⟪y, v⟫|}) '' T) := by
    refine le_csInf (Set.Nonempty.image _ ⟨u₀, hu₀⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv_eq : marginalVar μ v = M := hv.2
    have hv_pos : 0 < marginalVar μ v := hv_eq.symm ▸ hM
    have hpz := paley_zygmund_l4_l2 hL4 hv_pos (by positivity : 0 ≤ 4 * A₀) (by linarith)
    have hset_eq : {y : EuclideanSpace ℝ (Fin d) | 2 * A' ≤ |⟪y, v⟫|} =
        {y : EuclideanSpace ℝ (Fin d) | 4 * A₀ * marginalVar μ v ≤ ⟪y, v⟫ ^ 2} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      rw [hv_eq]
      have hsq : (2 * A') ^ 2 = 4 * A₀ * M := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hA₀_pos.le hM.le)]; ring
      rw [← hsq, ← sq_abs ⟪y, v⟫]
      exact ⟨fun h ↦ pow_le_pow_left₀ (by positivity) h 2,
        fun h ↦ (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp h⟩
    dsimp only
    rw [hset_eq]
    have h14 : (1 / 4 : ℝ) / κ ^ 4 ≤ (1 - 4 * A₀) ^ 2 / κ ^ 4 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    have h2θ : 2 * θ ≤ (1 / 4 : ℝ) / κ ^ 4 := by
      rw [oracleTheta_def] at hθ_le
      calc 2 * θ ≤ 2 * (16 * κ ^ 4)⁻¹ := mul_le_mul_of_nonneg_left hθ_le zero_le_two
        _ = (1 / 8 : ℝ) / κ ^ 4 := by field_simp [hκ_pos.ne']; ring
        _ ≤ (1 / 4 : ℝ) / κ ^ 4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact h2θ.trans (h14.trans hpz)
  -- Rademacher complexity upper bound on `T ⊆ unitBall d ∩ {marginalVar ≤ M}`.
  have hT_sub_ell : T ⊆ unitBall d ∩ {u | marginalVar μ u ≤ M} := fun u hu ↦ ⟨hu.1, hu.2.le⟩
  have hrad_T : 2 * absPopulationRademacherComplexity (Fin N) μ
      ((fun v (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, v⟫) '' T) ≤ θ / 4 * A' := by
    have hmono : absPopulationRademacherComplexity (Fin N) μ
          ((fun v (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, v⟫) '' T) ≤
        absPopulationRademacherComplexity (Fin N) μ
          ((fun v (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, v⟫) ''
            (unitBall d ∩ {u | marginalVar μ u ≤ M})) := by
      have hμ1 : MemLp id 1 μ := hμ2.mono_exponent (by norm_num)
      obtain ⟨T₀, hT₀_sub, hT₀_c, hT₀_d⟩ := exists_countable_dense_subset T
      obtain ⟨E₀, hE₀_sub, hE₀_c, hE₀_d⟩ := exists_countable_dense_subset
        (unitBall d ∩ {u | marginalVar μ u ≤ M})
      have hT_norm : ∀ u ∈ T, ‖u‖ ≤ 1 := fun u hu ↦ mem_unitBall_iff.mp hu.1
      have hE_norm : ∀ u ∈ unitBall d ∩ {u | marginalVar μ u ≤ M}, ‖u‖ ≤ 1 :=
        fun u hu ↦ mem_unitBall_iff.mp hu.1
      have hIntT : Integrable (absEmpiricalRademacherComplexity
          ((fun v (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, v⟫) '' T)) π :=
        (integrable_absEmpiricalRademacher_linear hμ1 hT₀_c zero_le_one
          fun u hu ↦ hT_norm u (hT₀_sub hu)).congr (ae_of_all _ fun x ↦
            (absEmpiricalRademacher_linear_eq_of_dense hT₀_sub hT₀_d hT_norm x).symm)
      have hIntE : Integrable (absEmpiricalRademacherComplexity
          ((fun v (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, v⟫) ''
            (unitBall d ∩ {u | marginalVar μ u ≤ M}))) π :=
        (integrable_absEmpiricalRademacher_linear hμ1 hE₀_c zero_le_one
          fun u hu ↦ hE_norm u (hE₀_sub hu)).congr (ae_of_all _ fun x ↦
            (absEmpiricalRademacher_linear_eq_of_dense hE₀_sub hE₀_d hE_norm x).symm)
      rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def]
      refine integral_mono hIntT hIntE fun x ↦ ?_
      have hEbdd : ∃ C, ∀ f ∈ (fun v (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, v⟫) ''
          (unitBall d ∩ {u | marginalVar μ u ≤ M}), ∀ i : Fin N, |f (x i)| ≤ C := by
        have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
        refine ⟨Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖x i‖, ?_⟩
        rintro _ ⟨u, hu, rfl⟩ i
        calc |⟪x i, u⟫| ≤ ‖x i‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖x i‖ * 1 := mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hu.1) (norm_nonneg _)
          _ = ‖x i‖ := mul_one _
          _ ≤ _ := Finset.le_sup' (fun j : Fin N ↦ ‖x j‖) (Finset.mem_univ i)
      exact absEmpiricalRademacherComplexity_mono (Set.image_mono hT_sub_ell) hEbdd
    have hrad_ell := ellipsoid_rademacher_bound hN hμ2 hmean hM
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq_le : 2 / (N : ℝ) *
        ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M ≤
        (θ / 8 * A') ^ 2 := by
      have hrhs : (θ / 8 * A') ^ 2 = (θ ^ 2 * A₀ / 64) * M := by
        rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hA₀_pos.le hM.le)]; ring
      rw [hrhs]
      calc 2 / (N : ℝ) *
            ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M
          ≤ 2 / (N : ℝ) * ((θ ^ 2 * A₀ / 128) * (N : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (θ ^ 2 * A₀ / 64) * M := by field_simp [hNpos.ne']; ring
    have hsqrt_le : Real.sqrt (2 / (N : ℝ) *
        ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M) ≤ θ / 8 * A' :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    linarith [hmono.trans (hrad_ell.trans hsqrt_le)]
  -- Apply `small_ball_method_compl` with `A = A'` and `t = θ * √N / 4`.
  have hsb := small_ball_method_compl hN (hμ2.mono_exponent (by norm_num))
    (Set.inter_subset_left : T ⊆ unitBall d) hA'_pos
    (by positivity : 0 ≤ θ * Real.sqrt (N : ℝ) / 4)
  have hexp_eq : -2 * (θ * Real.sqrt (N : ℝ) / 4) ^ 2 = -θ ^ 2 * (N : ℝ) / 8 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
  rw [hexp_eq] at hsb
  refine (measureReal_mono ?_ (measure_ne_top π _)).trans hsb
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra hgood
  apply hx
  -- First prove lower bound for every `v ∈ T`.
  have hgood_T : ∀ v ∈ T, oracleLowerConst θ κ * M ≤ trimmedOracle θ x v := by
    intro v hv
    have hv_sb := hgood v hv
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have ht_div : θ * Real.sqrt (N : ℝ) / 4 / Real.sqrt (N : ℝ) = θ / 4 := by
      field_simp [hsqrtN]
    rw [ht_div] at hv_sb
    have hA'_mul : A' * ((N : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : Fin N ↦ A' ≤ |⟪x i, v⟫|).card : ℝ)) ≥
        (3 / 2 : ℝ) * θ * A' := by
      have h1 : A' * (2 * θ) ≤ A' * sInf ((fun w ↦ μ.real {y | 2 * A' ≤ |⟪y, w⟫|}) '' T) :=
        mul_le_mul_of_nonneg_left hQ_ge hA'_pos.le
      linarith
    have hcard_ge : (3 / 2 : ℝ) * θ ≤
        (N : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin N ↦ A₀ * M ≤ ⟪x i, v⟫ ^ 2).card : ℝ) := by
      have hfilt : (Finset.univ.filter fun i : Fin N ↦ A' ≤ |⟪x i, v⟫|) =
          Finset.univ.filter fun i : Fin N ↦ A₀ * M ≤ ⟪x i, v⟫ ^ 2 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Real.sq_sqrt (mul_nonneg hA₀_pos.le hM.le), ← sq_abs ⟪x i, v⟫]
        exact ⟨fun h ↦ pow_le_pow_left₀ hA'_pos.le h 2,
          fun h ↦ (sq_le_sq₀ hA'_pos.le (abs_nonneg _)).mp h⟩
      rw [← hfilt]
      have hle : A' * ((3 / 2 : ℝ) * θ) ≤ A' * ((N : ℝ)⁻¹ *
          ((Finset.univ.filter fun i : Fin N ↦ A' ≤ |⟪x i, v⟫|).card : ℝ)) := by linarith
      exact le_of_mul_le_mul_left hle hA'_pos
    have horacle := trimmedOracle_ge_of_card_ge hN hθ0.le hθ1 x v (mul_nonneg hA₀_pos.le hM.le)
    have hconst : oracleLowerConst θ κ * M = A₀ * M * ((3 / 2 : ℝ) * θ - θ) := by
      rw [oracleLowerConst_def]; simp only [A₀]; ring
    calc oracleLowerConst θ κ * M = A₀ * M * ((3 / 2 : ℝ) * θ - θ) := hconst
      _ ≤ A₀ * M * ((N : ℝ)⁻¹ *
            ((Finset.univ.filter fun i : Fin N ↦ A₀ * M ≤ ⟪x i, v⟫ ^ 2).card : ℝ) - θ) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA₀_pos.le hM.le)
      _ ≤ trimmedOracle θ x v := horacle
  -- Extend from `T` to all `u ∈ unitBall d` with `M ≤ marginalVar μ u` by homogeneity.
  intro u hu_ball hge
  have hpos : 0 < marginalVar μ u := lt_of_lt_of_le hM hge
  set c : ℝ := Real.sqrt (M / marginalVar μ u)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hM hpos)
  have hc1 : c ≤ 1 := by
    rw [Real.sqrt_le_one]; exact (div_le_one hpos).mpr hge
  have hcu_ball : c • u ∈ unitBall d := by
    rw [mem_unitBall_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    calc c * ‖u‖ ≤ 1 * 1 := mul_le_mul hc1 (mem_unitBall_iff.mp hu_ball) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hc2 : c ^ 2 = M / marginalVar μ u := Real.sq_sqrt (div_nonneg hM.le hpos.le)
  have hcu_var : marginalVar μ (c • u) = M := by
    rw [marginalVar_smul_eq, hc2, div_mul_cancel₀ _ hpos.ne']
  have hbd := hgood_T (c • u) ⟨hcu_ball, hcu_var⟩
  rw [trimmedOracle_smul] at hbd
  have hM_eq : M = c ^ 2 * marginalVar μ u := by rw [hc2, div_mul_cancel₀ _ hpos.ne']
  rw [hM_eq, ← mul_assoc, mul_comm (oracleLowerConst θ κ) (c ^ 2), mul_assoc] at hbd
  exact le_of_mul_le_mul_left hbd (sq_pos_of_pos hc_pos)

/-! ### 2. Proposition `prop:L_2_Oracle` (`distance_oracle_bounds`) -/

private lemma sum_min_orderedEigenvalue_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {r₂ : ℕ}
    {M : ℝ} (hM_ge : orderedEigenvalue S r₂ ≤ M) (hlam_pos : 0 < orderedEigenvalue S r₂) :
    ∑ i : Fin d, min (orderedEigenvalue S (i.1 + 1)) M ≤
      ((r₂ : ℝ) + tailEigenSum S r₂ / orderedEigenvalue S r₂) * M := by
  have hM_pos : 0 < M := lt_of_lt_of_le hlam_pos hM_ge
  have hsplit : ∑ i : Fin d, min (orderedEigenvalue S (i.1 + 1)) M =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < r₂),
          min (orderedEigenvalue S (i.1 + 1)) M) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 + 1 < r₂),
          min (orderedEigenvalue S (i.1 + 1)) M) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < r₂),
        min (orderedEigenvalue S (i.1 + 1)) M ≤ (r₂ : ℝ) * M := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < r₂),
            min (orderedEigenvalue S (i.1 + 1)) M
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < r₂), M :=
          Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = ((Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < r₂)).card : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r₂ : ℝ) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
          have hcard : (Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < r₂)).card ≤ r₂ := by
            have hbij : (Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < r₂)).card ≤
                (Finset.range r₂).card := by
              refine Finset.card_le_card_of_injOn (fun i : Fin d ↦ i.1)
                (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp only [Finset.mem_coe, Finset.mem_range]; omega
            simpa using hbij
          exact_mod_cast hcard
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 + 1 < r₂),
        min (orderedEigenvalue S (i.1 + 1)) M ≤ tailEigenSum S r₂ := by
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 + 1 < r₂),
          min (orderedEigenvalue S (i.1 + 1)) M ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r₂ ≤ i.1 + 1),
          orderedEigenvalue S (i.1 + 1) := by
      have hfeq : Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 + 1 < r₂) =
          Finset.univ.filter (fun i : Fin d ↦ r₂ ≤ i.1 + 1) := by ext i; simp [not_lt]
      rw [hfeq]
      exact Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r₂ ≤ i.1 + 1),
          orderedEigenvalue S (i.1 + 1) = tailEigenSum S r₂ := by
      rw [tailEigenSum_def, Finset.sum_filter]
    exact h1.trans_eq h2
  have htail_M : tailEigenSum S r₂ ≤ tailEigenSum S r₂ / orderedEigenvalue S r₂ * M := by
    have ht_nn : 0 ≤ tailEigenSum S r₂ := tailEigenSum_nonneg hS r₂
    calc tailEigenSum S r₂
        = tailEigenSum S r₂ / orderedEigenvalue S r₂ * orderedEigenvalue S r₂ := by
          rw [div_mul_cancel₀ _ hlam_pos.ne']
      _ ≤ tailEigenSum S r₂ / orderedEigenvalue S r₂ * M :=
          mul_le_mul_of_nonneg_left hM_ge (div_nonneg ht_nn hlam_pos.le)
  linarith

private lemma l4l2_cov_facts {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) :
    IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧
      (TauCeti.covMatrix μ).PosSemidef := by
  have : IsProbabilityMeasure μ := hL4.1
  exact ⟨this, hL4.memLp_two, hL4.2.2.1, TauCeti.posSemidef_covMatrix μ hL4.memLp_two⟩

private lemma one_le_kappa_of_orderedEigenvalue_pos {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    {r₂ : ℕ} (hr₂_pos : 1 ≤ r₂) (hr₂_le : r₂ ≤ d)
    (hlam₂_pos : 0 < orderedEigenvalue (TauCeti.covMatrix μ) r₂) : 1 ≤ κ := by
  obtain ⟨_, hμ2, hmean, hS_psd⟩ := l4l2_cov_facts hL4
  set Smat := TauCeti.covMatrix μ
  have hS_herm : Smat.IsHermitian := hS_psd.isHermitian
  have hlam1_pos : 0 < orderedEigenvalue Smat 1 :=
    lt_of_lt_of_le hlam₂_pos (orderedEigenvalue_antitone hS_psd le_rfl (by omega))
  have hd_pos : 0 < d := by omega
  rw [orderedEigenvalue_one_eq_opNorm hd_pos hS_psd, opNorm_eq_sSup_quadForm hd_pos hS_herm]
    at hlam1_pos
  have hne : ((fun u ↦ |quadForm Smat u|) '' unitSphere d).Nonempty :=
    ⟨_, ⟨EuclideanSpace.single ⟨0, hd_pos⟩ 1, by simp [mem_unitSphere_iff], rfl⟩⟩
  obtain ⟨_, ⟨u, _, rfl⟩, hu_pos⟩ := exists_lt_of_lt_csSup hne hlam1_pos
  dsimp only at hu_pos
  have hv_pos : 0 < marginalVar μ u := by
    rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean]
    rwa [abs_of_nonneg (quadForm_nonneg_of_posSemidef hS_psd u)] at hu_pos
  exact one_le_of_satisfiesL4L2Equiv hL4 hv_pos

private lemma oracle_sum_min_upper_bound {d N : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS_psd : S.PosSemidef) {κ : ℝ} (hκ1 : 1 ≤ κ) {r₂ : ℕ}
    {M : ℝ} (hM_ge : orderedEigenvalue S r₂ ≤ M) (hlam₂_pos : 0 < orderedEigenvalue S r₂)
    (hsample : oracleSampleConst κ *
      ((r₂ : ℝ) + tailEigenSum S r₂ / orderedEigenvalue S r₂) ≤ (N : ℝ)) :
    ∑ i : Fin d, min (orderedEigenvalue S (i.1 + 1)) M ≤ (1 / 32 : ℝ) * (N : ℝ) * M := by
  have hs := sum_min_orderedEigenvalue_le hS_psd hM_ge hlam₂_pos
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hκ8 : (1 : ℝ) ≤ κ ^ 8 := one_le_pow₀ hκ1
  have h32 : 32 ≤ oracleSampleConst κ := by rw [oracleSampleConst_def]; nlinarith
  have hr_nn : 0 ≤ (r₂ : ℝ) + tailEigenSum S r₂ / orderedEigenvalue S r₂ :=
    add_nonneg (Nat.cast_nonneg _) (div_nonneg (tailEigenSum_nonneg hS_psd r₂) hlam₂_pos.le)
  have hratio : ((r₂ : ℝ) + tailEigenSum S r₂ / orderedEigenvalue S r₂) ≤
      (1 / 32 : ℝ) * (N : ℝ) := by nlinarith
  exact hs.trans (mul_le_mul_of_nonneg_right hratio (lt_of_lt_of_le hlam₂_pos hM_ge).le)

private lemma oracle_sum_min_lower_bound {d N : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS_psd : S.PosSemidef) {κ : ℝ} (hκ_pos : 0 < κ) {r₂ : ℕ}
    (hlam₂_pos : 0 < orderedEigenvalue S r₂)
    (hsample : oracleSampleConst κ *
      ((r₂ : ℝ) + tailEigenSum S r₂ / orderedEigenvalue S r₂) ≤ (N : ℝ)) :
    ∑ i : Fin d, min (orderedEigenvalue S (i.1 + 1)) (orderedEigenvalue S r₂) ≤
      (oracleTheta κ ^ 2 * (κ ^ 2 * Real.sqrt (oracleTheta κ / 8)) / 128) *
        (N : ℝ) * orderedEigenvalue S r₂ := by
  have hs := sum_min_orderedEigenvalue_le hS_psd le_rfl hlam₂_pos
  have hcoef : oracleTheta κ ^ 2 * (κ ^ 2 * Real.sqrt (oracleTheta κ / 8)) / 128 =
      (oracleSampleConst κ)⁻¹ := by
    have hsq : Real.sqrt (oracleTheta κ / 8) = (8 * Real.sqrt 2 * κ ^ 2)⁻¹ := by
      have heq : oracleTheta κ / 8 = ((8 * Real.sqrt 2 * κ ^ 2)⁻¹) ^ 2 := by
        rw [oracleTheta_def, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [heq, Real.sqrt_sq (by positivity)]
    rw [hsq, oracleSampleConst_def, oracleTheta_def]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hκ_pos.ne', hs2]
    ring
  rw [hcoef]
  have hosc_pos : 0 < oracleSampleConst κ := by rw [oracleSampleConst_def]; positivity
  have hratio : ((r₂ : ℝ) + tailEigenSum S r₂ / orderedEigenvalue S r₂) ≤
      (oracleSampleConst κ)⁻¹ * (N : ℝ) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hosc_pos]; linarith
  exact hs.trans (mul_le_mul_of_nonneg_right hratio hlam₂_pos.le)

/-- Proposition `prop:L_2_Oracle` (`main.tex:634-640`): simultaneous high-probability upper
and lower bounds for `trimmedOracle (oracleTheta κ)` under `SatisfiesL4L2Equiv μ κ` and the
sample-size condition of Remark `remark_N_large`. -/
theorem distance_oracle_bounds {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    {r₁ r₂ : ℕ} (hr₁_pos : 1 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂_le : r₂ ≤ d)
    (hlam₂_pos : 0 < orderedEigenvalue (TauCeti.covMatrix μ) r₂)
    (hsample : oracleSampleConst κ *
      ((r₂ : ℝ) + tailEigenSum (TauCeti.covMatrix μ) r₂ /
        orderedEigenvalue (TauCeti.covMatrix μ) r₂) ≤ (N : ℝ)) :
    1 - 2 * Real.exp (-oracleTheta κ ^ 2 * (N : ℝ) / 16) ≤
      (Measure.pi (fun _ : Fin N ↦ μ)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          (∀ u ∈ unitSphere d,
            marginalVar μ u ≤ orderedEigenvalue (TauCeti.covMatrix μ) r₁ →
            trimmedOracle (oracleTheta κ) x u ≤
              (16 / oracleTheta κ ^ 2) * orderedEigenvalue (TauCeti.covMatrix μ) r₁) ∧
          (∀ u ∈ unitBall d,
            orderedEigenvalue (TauCeti.covMatrix μ) r₂ ≤ marginalVar μ u →
            oracleLowerConst (oracleTheta κ) κ * marginalVar μ u ≤
              trimmedOracle (oracleTheta κ) x u)} := by
  obtain ⟨_, hμ2, hmean, hS_psd⟩ := l4l2_cov_facts hL4
  set Smat := TauCeti.covMatrix μ
  have hκ1 : 1 ≤ κ := one_le_kappa_of_orderedEigenvalue_pos hL4 (by omega) hr₂_le hlam₂_pos
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  set θ := oracleTheta κ
  have hθ0 : 0 < θ := oracleTheta_pos hκ_pos
  have hθ1 : θ < 1 := oracleTheta_lt_one hκ1
  have hlam1_ge : orderedEigenvalue Smat r₂ ≤ orderedEigenvalue Smat r₁ :=
    orderedEigenvalue_antitone hS_psd hr₁_pos hr₁₂
  have hlam1_pos : 0 < orderedEigenvalue Smat r₁ := lt_of_lt_of_le hlam₂_pos hlam1_ge
  have hup := distance_oracle_upper_general_compl hN hμ2 hmean hθ0 hθ1 hlam1_pos
    (oracle_sum_min_upper_bound hS_psd hκ1 hlam1_ge hlam₂_pos hsample)
  have hlo := distance_oracle_lower_general_compl hN hL4 hθ0 le_rfl hlam₂_pos
    (oracle_sum_min_lower_bound hS_psd hκ_pos hlam₂_pos hsample)
  refine measureReal_compl_le_imp ?_
  set π := Measure.pi (fun _ : Fin N ↦ μ)
  have hsub : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        (∀ u ∈ unitSphere d, marginalVar μ u ≤ orderedEigenvalue Smat r₁ →
          trimmedOracle θ x u ≤ (16 / θ ^ 2) * orderedEigenvalue Smat r₁) ∧
        (∀ u ∈ unitBall d, orderedEigenvalue Smat r₂ ≤ marginalVar μ u →
          oracleLowerConst θ κ * marginalVar μ u ≤ trimmedOracle θ x u)}ᶜ ⊆
      {x | ¬ ∀ u ∈ unitBall d, marginalVar μ u ≤ orderedEigenvalue Smat r₁ →
          trimmedOracle θ x u ≤ (16 / θ ^ 2) * orderedEigenvalue Smat r₁} ∪
      {x | ¬ ∀ u ∈ unitBall d, orderedEigenvalue Smat r₂ ≤ marginalVar μ u →
          oracleLowerConst θ κ * marginalVar μ u ≤ trimmedOracle θ x u} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_contra hboth
    push Not at hboth
    exact hx ⟨fun u hu hle ↦ hboth.1 u (mem_unitBall_iff.mpr (mem_unitSphere_iff.mp hu).le) hle,
      hboth.2⟩
  have hexp1 : Real.exp (-θ ^ 2 * (N : ℝ) / 2) ≤ Real.exp (-θ ^ 2 * (N : ℝ) / 16) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ, Nat.cast_nonneg (α := ℝ) N])
  have hexp2 : Real.exp (-θ ^ 2 * (N : ℝ) / 8) ≤ Real.exp (-θ ^ 2 * (N : ℝ) / 16) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ, Nat.cast_nonneg (α := ℝ) N])
  calc π.real _ ≤ π.real (_ ∪ _) := measureReal_mono hsub (measure_ne_top π _)
    _ ≤ π.real _ + π.real _ := measureReal_union_le _ _
    _ ≤ Real.exp (-θ ^ 2 * (N : ℝ) / 2) + Real.exp (-θ ^ 2 * (N : ℝ) / 8) := add_le_add hup hlo
    _ ≤ 2 * Real.exp (-θ ^ 2 * (N : ℝ) / 16) := by linarith

/-! ### 3. Countable Rational-Subspace Construction (`lem:construction_E_Eperp`) -/

/-- Embeds a rational vector `Fin d → ℚ` into `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def ratVecToEucl {d : ℕ} (v : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (v j : ℝ))

lemma ratVecToEucl_def {d : ℕ} (v : Fin d → ℚ) :
    ratVecToEucl v = WithLp.toLp 2 (fun j ↦ (v j : ℝ)) := rfl

/-- Real linear span of a finite tuple of rational vectors in `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def ratTupleSpan {d m : ℕ} (v : Fin m → Fin d → ℚ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range fun i : Fin m ↦ ratVecToEucl (v i))

lemma ratTupleSpan_def {d m : ℕ} (v : Fin m → Fin d → ℚ) :
    ratTupleSpan v = Submodule.span ℝ (Set.range fun i : Fin m ↦ ratVecToEucl (v i)) := rfl

lemma exists_fullRank_ratTuple {d m : ℕ} (hm : m ≤ d) :
    ∃ v : Fin m → Fin d → ℚ, Module.finrank ℝ (ratTupleSpan v) = m := by
  let v₀ : Fin m → Fin d → ℚ := fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  refine ⟨v₀, ?_⟩
  have hli : LinearIndependent ℝ (fun i : Fin m ↦ ratVecToEucl (v₀ i)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp ⟨i.1, by omega⟩) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, ratVecToEucl, v₀] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · simpa using hcoord
    · intro k _ hki
      have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hki (Fin.ext h)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [ratTupleSpan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Countable enumeration of `(d - r)`-dimensional subspaces of `ℝ^d` spanned by rational vectors
(equals `⊥` when `r ≥ d`). -/
@[expose]
noncomputable def rationalSubspace (d r : ℕ) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  have : Nonempty {v : Fin (d - r) → Fin d → ℚ // Module.finrank ℝ (ratTupleSpan v) = d - r} :=
    ⟨⟨Classical.choose (exists_fullRank_ratTuple (Nat.sub_le d r)),
      Classical.choose_spec (exists_fullRank_ratTuple (Nat.sub_le d r))⟩⟩
  ratTupleSpan (Classical.choose
    (exists_surjective_nat
      {v : Fin (d - r) → Fin d → ℚ // Module.finrank ℝ (ratTupleSpan v) = d - r}) k).1

lemma rationalSubspace_def (d r k : ℕ) :
    rationalSubspace d r k =
      have : Nonempty
          {v : Fin (d - r) → Fin d → ℚ // Module.finrank ℝ (ratTupleSpan v) = d - r} :=
        ⟨⟨Classical.choose (exists_fullRank_ratTuple (Nat.sub_le d r)),
          Classical.choose_spec (exists_fullRank_ratTuple (Nat.sub_le d r))⟩⟩
      ratTupleSpan (Classical.choose
        (exists_surjective_nat
          {v : Fin (d - r) → Fin d → ℚ // Module.finrank ℝ (ratTupleSpan v) = d - r}) k).1 := rfl

lemma finrank_rationalSubspace (d r k : ℕ) :
    Module.finrank ℝ (rationalSubspace d r k) = d - r := by
  let _ : Nonempty {v : Fin (d - r) → Fin d → ℚ // Module.finrank ℝ (ratTupleSpan v) = d - r} :=
    ⟨⟨Classical.choose (exists_fullRank_ratTuple (Nat.sub_le d r)),
      Classical.choose_spec (exists_fullRank_ratTuple (Nat.sub_le d r))⟩⟩
  exact (Classical.choose
    (exists_surjective_nat
      {v : Fin (d - r) → Fin d → ℚ // Module.finrank ℝ (ratTupleSpan v) = d - r}) k).2

private lemma exists_rationalSubspace_eq {d r : ℕ}
    (v : Fin (d - r) → Fin d → ℚ) (hfr : Module.finrank ℝ (ratTupleSpan v) = d - r) :
    ∃ k : ℕ, rationalSubspace d r k = ratTupleSpan v := by
  let _ : Nonempty {w : Fin (d - r) → Fin d → ℚ // Module.finrank ℝ (ratTupleSpan w) = d - r} :=
    ⟨⟨v, hfr⟩⟩
  obtain ⟨k, hk⟩ := Classical.choose_spec
    (exists_surjective_nat
      {w : Fin (d - r) → Fin d → ℚ // Module.finrank ℝ (ratTupleSpan w) = d - r}) ⟨v, hfr⟩
  refine ⟨k, ?_⟩
  rw [rationalSubspace_def]
  exact congrArg (fun p ↦ ratTupleSpan p.1) hk

/-- Fixed countable dense subset of `subspaceUnitSphere (rationalSubspace d r k)`. -/
@[expose]
noncomputable def rationalSubspaceSphereDense (d r k : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Subtype.val '' Classical.choose
    (TopologicalSpace.exists_countable_dense (subspaceUnitSphere (rationalSubspace d r k)))

lemma rationalSubspaceSphereDense_def (d r k : ℕ) :
    rationalSubspaceSphereDense d r k =
      Subtype.val '' Classical.choose
        (TopologicalSpace.exists_countable_dense (subspaceUnitSphere (rationalSubspace d r k))) :=
  rfl

lemma rationalSubspaceSphereDense_subset (d r k : ℕ) :
    rationalSubspaceSphereDense d r k ⊆ subspaceUnitSphere (rationalSubspace d r k) := by
  rintro _ ⟨u, _, rfl⟩; exact u.2

lemma rationalSubspaceSphereDense_countable (d r k : ℕ) :
    (rationalSubspaceSphereDense d r k).Countable :=
  (Classical.choose_spec
    (TopologicalSpace.exists_countable_dense (subspaceUnitSphere (rationalSubspace d r k)))).1.image
    _

lemma rationalSubspaceSphereDense_dense (d r k : ℕ) :
    subspaceUnitSphere (rationalSubspace d r k) ⊆ closure (rationalSubspaceSphereDense d r k) := by
  intro u hu
  have hspec := Classical.choose_spec
    (TopologicalSpace.exists_countable_dense (subspaceUnitSphere (rationalSubspace d r k)))
  have hmem : (⟨u, hu⟩ : subspaceUnitSphere (rationalSubspace d r k)) ∈
      closure (Classical.choose
        (TopologicalSpace.exists_countable_dense (subspaceUnitSphere (rationalSubspace d r k)))) :=
    hspec.2 ⟨u, hu⟩
  exact (continuous_subtype_val.closure_preimage_subset (rationalSubspaceSphereDense d r k))
    ((closure_mono (Set.subset_preimage_image Subtype.val _)) hmem)

/-- Supremum of `trimmedOracle θ x` over the unit sphere of `rationalSubspace d r k`. -/
@[expose]
noncomputable def subspaceScore {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  sSup ((trimmedOracle θ x) '' subspaceUnitSphere (rationalSubspace d r k))

lemma subspaceScore_def {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    subspaceScore θ r x k =
      sSup ((trimmedOracle θ x) '' subspaceUnitSphere (rationalSubspace d r k)) := rfl

private lemma isCompact_subspaceUnitSphere {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : IsCompact (subspaceUnitSphere W) := by
  have heq : subspaceUnitSphere W =
      (W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext u; simp [mem_subspaceUnitSphere_iff, and_comm]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).inter_left
    W.isClosed_of_finiteDimensional

lemma subspaceScore_eq_dense {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    subspaceScore θ r x k =
      sSup ((trimmedOracle θ x) '' rationalSubspaceSphereDense d r k) := by
  rw [subspaceScore_def]
  have hbdd : BddAbove ((trimmedOracle θ x) '' subspaceUnitSphere (rationalSubspace d r k)) :=
    ((isCompact_subspaceUnitSphere _).image (continuous_trimmedOracle θ x)).bddAbove
  exact sSup_image_eq_of_dense (rationalSubspaceSphereDense_subset d r k)
    (rationalSubspaceSphereDense_dense d r k) (continuous_trimmedOracle θ x) hbdd

lemma subspaceScore_nonneg {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ subspaceScore θ r x k := by
  rw [subspaceScore_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ trimmedOracle_nonneg θ x _

/-- Infimum of `subspaceScore θ r x` over all rational `(d - r)`-dimensional subspaces. -/
@[expose]
noncomputable def infSubspaceScore {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ j : ℕ, subspaceScore θ r x j

lemma infSubspaceScore_def {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    infSubspaceScore θ r x = ⨅ j : ℕ, subspaceScore θ r x j := rfl

/-- Selection threshold `2 * infSubspaceScore θ r x + infSubspaceScore θ (r - 1) x` guaranteeing
strict positivity whenever `infSubspaceScore θ (r - 1) x > 0` while remaining `O(λ_r)`. -/
@[expose]
noncomputable def subspaceThreshold {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * infSubspaceScore θ r x + infSubspaceScore θ (r - 1) x

lemma subspaceThreshold_def {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    subspaceThreshold θ r x = 2 * infSubspaceScore θ r x + infSubspaceScore θ (r - 1) x := rfl

/-- Measurable index selector picking the first rational `(d - r)`-dimensional subspace whose
oracle score is at most `subspaceThreshold θ r x`. -/
@[expose]
noncomputable def subspaceEstimatorIdx {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ k : ℕ, subspaceScore θ r x k ≤ subspaceThreshold θ r x then
    Nat.find h
  else 0

lemma subspaceEstimatorIdx_def {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    subspaceEstimatorIdx θ r x =
      let _ := Classical.propDecidable
      if h : ∃ k : ℕ, subspaceScore θ r x k ≤ subspaceThreshold θ r x then
        Nat.find h
      else 0 := rfl

/-- Data-dependent `r`-dimensional subspace estimator `E(X₁, …, X_N) := Zᗮ` of Lemma
`lem:construction_E_Eperp`. -/
@[expose]
noncomputable def subspaceEstimator {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (rationalSubspace d r (subspaceEstimatorIdx θ r x))ᗮ

lemma subspaceEstimator_def {d N : ℕ} (θ : ℝ) (r : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    subspaceEstimator θ r x = (rationalSubspace d r (subspaceEstimatorIdx θ r x))ᗮ := rfl

lemma finrank_subspaceEstimator {d N : ℕ} (θ : ℝ) {r : ℕ} (hr : r ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (subspaceEstimator θ r x) = r := by
  rw [subspaceEstimator_def]
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (rationalSubspace d r (subspaceEstimatorIdx θ r x))
  rw [finrank_rationalSubspace, finrank_euclideanSpace_fin] at hsum
  omega

lemma measurable_subspaceScore {d N : ℕ} (θ : ℝ) (r k : ℕ) :
    Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ subspaceScore θ r x k) := by
  have heq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ subspaceScore θ r x k) =
      fun x ↦ sSup ((trimmedOracle θ x) '' rationalSubspaceSphereDense d r k) :=
    funext fun x ↦ subspaceScore_eq_dense θ r x k
  rw [heq]
  exact Measurable.sSup (rationalSubspaceSphereDense_countable d r k) fun u _ ↦
    measurable_trimmedOracle θ u

lemma measurable_subspaceEstimatorIdx {d N : ℕ} (θ : ℝ) (r : ℕ) :
    Measurable (subspaceEstimatorIdx (d := d) (N := N) θ r) := by
  classical
  have hscore : ∀ q k : ℕ, Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      subspaceScore θ q x k) := fun q k ↦ measurable_subspaceScore θ q k
  have hinf : ∀ q : ℕ, Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      infSubspaceScore θ q x) := fun q ↦ by
    have heq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ infSubspaceScore θ q x) =
        fun x ↦ ⨅ j : ℕ, subspaceScore θ q x j := funext fun x ↦ infSubspaceScore_def θ q x
    rw [heq]
    exact Measurable.iInf (hscore q)
  have hthresh : Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      subspaceThreshold θ r x) := by
    have heq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ subspaceThreshold θ r x) =
        fun x ↦ 2 * infSubspaceScore θ r x + infSubspaceScore θ (r - 1) x :=
      funext fun x ↦ subspaceThreshold_def θ r x
    rw [heq]
    exact (measurable_const.mul (hinf r)).add (hinf (r - 1))
  have hA : ∀ k : ℕ, MeasurableSet {x : Fin N → EuclideanSpace ℝ (Fin d) |
      subspaceScore θ r x k ≤ subspaceThreshold θ r x} := fun k ↦
    measurableSet_le (hscore r k) hthresh
  refine measurable_to_countable' fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hset : subspaceEstimatorIdx (d := d) (N := N) θ r ⁻¹' {0} =
        {x | subspaceScore θ r x 0 ≤ subspaceThreshold θ r x} ∪
        (⋂ j : ℕ, {x | subspaceScore θ r x j ≤ subspaceThreshold θ r x}ᶜ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_ofPred_eq, subspaceEstimatorIdx_def]
      split_ifs with h
      · constructor
        · intro h0; left; exact h0 ▸ Nat.find_spec h
        · rintro (h0 | hall)
          · exact Nat.eq_zero_of_le_zero (Nat.find_min' h h0)
          · obtain ⟨j, hj⟩ := h; exact absurd hj (hall j)
      · constructor
        · intro _; right; intro j hj; exact h ⟨j, hj⟩
        · intro _; rfl
    rw [hset]
    exact (hA 0).union (MeasurableSet.iInter fun j ↦ (hA j).compl)
  · have hset : subspaceEstimatorIdx (d := d) (N := N) θ r ⁻¹' {k} =
        {x | subspaceScore θ r x k ≤ subspaceThreshold θ r x} ∩
        ⋂ j ∈ Finset.range k,
          {x | subspaceScore θ r x j ≤ subspaceThreshold θ r x}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq, subspaceEstimatorIdx_def]
      split_ifs with h
      · constructor
        · intro hfind
          refine ⟨hfind ▸ Nat.find_spec h, fun j hj hAj ↦ ?_⟩
          exact Nat.find_min h (hfind.symm ▸ hj) hAj
        · rintro ⟨hk_mem, hprev⟩
          refine le_antisymm (Nat.find_min' h hk_mem) ?_
          by_contra hlt; push Not at hlt
          exact hprev (Nat.find h) hlt (Nat.find_spec h)
      · constructor
        · intro h0; omega
        · rintro ⟨hk_mem, _⟩; exact absurd ⟨k, hk_mem⟩ h
    rw [hset]
    exact (hA k).inter (Finset.measurableSet_biInter (Finset.range k) fun j _ ↦ (hA j).compl)

/-- Existence of a rational `(d - q)`-dimensional subspace on which every unit vector satisfies
`quadForm S u ≤ 2 * orderedEigenvalue S r` (for `q ∈ {r, r - 1}` and `0 < orderedEigenvalue S r`).
-/
private lemma exists_rationalSubspace_quadForm_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS_psd : S.PosSemidef) {r q : ℕ} (hr1 : 1 ≤ r) (hq_ge : r - 1 ≤ q) (hq_lt : q < d)
    (hlam_pos : 0 < orderedEigenvalue S r) :
    ∃ k : ℕ, ∀ u ∈ subspaceUnitSphere (rationalSubspace d q k),
      quadForm S u ≤ 2 * orderedEigenvalue S r := by
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  let e : Fin d ≃ Fin d :=
    (finCongr (Fintype.card_fin d).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  set b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    hS_herm.eigenvectorBasis.reindex e.symm
  set lam : Fin d → ℝ := fun j ↦ orderedEigenvalue S (j.1 + 1)
  have hb_eig : ∀ j : Fin d, S.toEuclideanLin (b j) = lam j • b j := fun j ↦ by
    simp only [b, lam, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    rw [hS_herm.toEuclideanLin_eigenvectorBasis, orderedEigenvalue_of_mem hS_herm (by omega)
      (by omega)]
    have heig : hS_herm.eigenvalues (e j) =
        hS_herm.eigenvalues₀ ⟨j.1 + 1 - 1, by simp [Fintype.card_fin]⟩ := by
      simp only [e, Equiv.trans_apply, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      exact congrArg hS_herm.eigenvalues₀ (Fin.ext (by simp))
    rw [heig]
    rfl
  set m : ℕ := d - q
  have hm_pos : 0 < m := by omega
  set L : ℝ := opNorm S + 1
  have hL_pos : 0 < L := by linarith [opNorm_nonneg S]
  set lam_r : ℝ := orderedEigenvalue S r
  set ε : ℝ := min (1 / 4 : ℝ) (lam_r / (16 * L))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hlam_pos (by positivity))
  have hε_le14 : ε ≤ 1 / 4 := min_le_left _ _
  have hε_leL : ε ≤ lam_r / (16 * L) := min_le_right _ _
  set δ : ℝ := ε / (2 * Real.sqrt (m : ℝ) * Real.sqrt (d : ℝ))
  have hd_pos : 0 < d := by omega
  have hδ_pos : 0 < δ := by positivity
  have hex_rat : ∀ (i : Fin m) (j : Fin d),
      ∃ a : ℚ, |(a : ℝ) - (b ⟨q + i.1, by omega⟩).ofLp j| < δ := fun i j ↦ by
    obtain ⟨a, ha⟩ := exists_rat_btwn (sub_lt_self ((b ⟨q + i.1, by omega⟩).ofLp j) hδ_pos)
    refine ⟨a, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose v hv using hex_rat
  have hdiff_i : ∀ i : Fin m,
      ‖ratVecToEucl (v i) - b ⟨q + i.1, by omega⟩‖ ≤ Real.sqrt (d : ℝ) * δ := fun i ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ j : Fin d, ‖(ratVecToEucl (v i) - b ⟨q + i.1, by omega⟩).ofLp j‖ ^ 2 ≤
        (d : ℝ) * δ ^ 2 := by
      calc ∑ j : Fin d, ‖(ratVecToEucl (v i) - b ⟨q + i.1, by omega⟩).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin d, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hv i j).le 2
        _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc Real.sqrt (∑ j : Fin d, ‖(ratVecToEucl (v i) - b ⟨q + i.1, by omega⟩).ofLp j‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (d : ℝ) * δ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ_pos.le]
  have hpert : ∀ c : Fin m → ℝ,
      ‖(∑ i : Fin m, c i • ratVecToEucl (v i)) -
          (∑ i : Fin m, c i • b ⟨q + i.1, by omega⟩)‖ ≤
        (ε / 2) * Real.sqrt (∑ i : Fin m, c i ^ 2) := fun c ↦ by
    have hsub : (∑ i : Fin m, c i • ratVecToEucl (v i)) -
        (∑ i : Fin m, c i • b ⟨q + i.1, by omega⟩) =
        ∑ i : Fin m, c i • (ratVecToEucl (v i) - b ⟨q + i.1, by omega⟩) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_sub]
    rw [hsub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun i ↦ |c i|) (fun _ ↦ (1 : ℝ))
    have hsum_abs : ∑ i : Fin m, |c i| ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, c i ^ 2) := by
      have h1 : (∑ i : Fin m, |c i|) ^ 2 ≤ (∑ i : Fin m, c i ^ 2) * (m : ℝ) := by
        simpa [sq_abs] using hcs
      calc ∑ i : Fin m, |c i|
          = Real.sqrt ((∑ i : Fin m, |c i|) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
        _ ≤ Real.sqrt ((∑ i : Fin m, c i ^ 2) * (m : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, c i ^ 2) := by
            rw [mul_comm, Real.sqrt_mul (Nat.cast_nonneg m)]
    have hmd : Real.sqrt (m : ℝ) * (Real.sqrt (d : ℝ) * δ) = ε / 2 := by
      simp only [δ]
      have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)).ne'
      have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
      field_simp [hsm, hsd]
    calc ‖∑ i : Fin m, c i • (ratVecToEucl (v i) - b ⟨q + i.1, by omega⟩)‖
        ≤ ∑ i : Fin m, ‖c i • (ratVecToEucl (v i) - b ⟨q + i.1, by omega⟩)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, |c i| * (Real.sqrt (d : ℝ) * δ) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hdiff_i i) (abs_nonneg _)
      _ = (∑ i : Fin m, |c i|) * (Real.sqrt (d : ℝ) * δ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, c i ^ 2)) * (Real.sqrt (d : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hsum_abs (by positivity)
      _ = (Real.sqrt (m : ℝ) * (Real.sqrt (d : ℝ) * δ)) * Real.sqrt (∑ i : Fin m, c i ^ 2) := by
          ring
      _ = (ε / 2) * Real.sqrt (∑ i : Fin m, c i ^ 2) := by rw [hmd]
  have hnorm_b : ∀ c : Fin m → ℝ,
      ‖∑ i : Fin m, c i • b ⟨q + i.1, by omega⟩‖ = Real.sqrt (∑ i : Fin m, c i ^ 2) := fun c ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    congr 1
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 _, one_pow, mul_one]; ring
    · intro j _ hji
      have hne : (⟨q + j.1, by omega⟩ : Fin d) ≠ ⟨q + i.1, by omega⟩ := fun h ↦
        hji (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      rw [b.orthonormal.2 hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hli : LinearIndependent ℝ (fun i : Fin m ↦ ratVecToEucl (v i)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hp := hpert c
    rw [hc, zero_sub, norm_neg, hnorm_b c] at hp
    have hzero : Real.sqrt (∑ i : Fin m, c i ^ 2) = 0 := by
      nlinarith [Real.sqrt_nonneg (∑ i : Fin m, c i ^ 2)]
    have hsum0 : ∑ i : Fin m, c i ^ 2 = 0 := by
      have := congrArg (· ^ 2) hzero
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), zero_pow (by norm_num)] at this
    intro i
    have hi0 : c i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi0
  have hfr : Module.finrank ℝ (ratTupleSpan v) = m := by
    rw [ratTupleSpan, finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨k, hk⟩ := exists_rationalSubspace_eq v hfr
  refine ⟨k, fun u hu ↦ ?_⟩
  rw [mem_subspaceUnitSphere_iff, hk] at hu
  obtain ⟨hu_norm, hu_span⟩ := hu
  rw [ratTupleSpan, Submodule.mem_span_range_iff_exists_fun] at hu_span
  obtain ⟨c, hc⟩ := hu_span
  set u₀ : EuclideanSpace ℝ (Fin d) := ∑ i : Fin m, c i • b ⟨q + i.1, by omega⟩
  have hu₀_norm : ‖u₀‖ = Real.sqrt (∑ i : Fin m, c i ^ 2) := hnorm_b c
  have hdiff : ‖u - u₀‖ ≤ (ε / 2) * ‖u₀‖ := by
    rw [← hc, hu₀_norm]; exact hpert c
  have hu₀_le : ‖u₀‖ ≤ 1 + ε := by
    have htri : ‖u₀‖ - ‖u - u₀‖ ≤ ‖u‖ := by
      have := norm_sub_norm_le u₀ (u₀ - u)
      rw [sub_sub_cancel, norm_sub_rev] at this
      linarith
    rw [hu_norm] at htri
    nlinarith [norm_nonneg u₀]
  have hdiff_le : ‖u - u₀‖ ≤ ε := by nlinarith [norm_nonneg u₀]
  have hq_u₀ : quadForm S u₀ ≤ lam_r * ‖u₀‖ ^ 2 := by
    have hq_eq : quadForm S u₀ = ∑ i : Fin m, lam ⟨q + i.1, by omega⟩ * c i ^ 2 := by
      rw [quadForm_def]
      simp only [u₀, map_sum, map_smul, hb_eig, inner_sum, sum_inner, inner_smul_left,
        inner_smul_right, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 _, one_pow, mul_one]; ring
      · intro j _ hji
        have hne : (⟨q + j.1, by omega⟩ : Fin d) ≠ ⟨q + i.1, by omega⟩ := fun h ↦
          hji (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        rw [b.orthonormal.2 hne, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hq_eq, hu₀_norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hidx : r ≤ (⟨q + i.1, by omega⟩ : Fin d).1 + 1 := by dsimp; omega
    exact orderedEigenvalue_antitone hS_psd hr1 hidx
  have hq_diff : quadForm S u - quadForm S u₀ ≤ opNorm S * ‖u - u₀‖ * (‖u‖ + ‖u₀‖) := by
    have hsym : ⟪u₀, S.toEuclideanLin u⟫ = ⟪u, S.toEuclideanLin u₀⟫ := by
      have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_herm
      rw [real_inner_comm, h u u₀]
    have hid : quadForm S u - quadForm S u₀ = ⟪u - u₀, S.toEuclideanLin (u + u₀)⟫ := by
      simp only [quadForm_def, map_add, inner_sub_left, inner_add_right, hsym]; ring
    rw [hid]
    calc ⟪u - u₀, S.toEuclideanLin (u + u₀)⟫
        ≤ |⟪u - u₀, S.toEuclideanLin (u + u₀)⟫| := le_abs_self _
      _ ≤ opNorm S * ‖u - u₀‖ * ‖u + u₀‖ := abs_inner_toEuclideanLin_le_opNorm S _ _
      _ ≤ opNorm S * ‖u - u₀‖ * (‖u‖ + ‖u₀‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg (opNorm_nonneg S) (norm_nonneg _))
  have h1 : lam_r * ‖u₀‖ ^ 2 ≤ (25 / 16 : ℝ) * lam_r := by
    have hsq : ‖u₀‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    nlinarith
  have h2 : opNorm S * ‖u - u₀‖ * (‖u‖ + ‖u₀‖) ≤ (1 / 4 : ℝ) * lam_r := by
    have hεL : L * ε ≤ lam_r / 16 := by
      calc L * ε ≤ L * (lam_r / (16 * L)) := mul_le_mul_of_nonneg_left hε_leL hL_pos.le
        _ = lam_r / 16 := by field_simp [hL_pos.ne']
    have hop_le : opNorm S ≤ L := by linarith
    have hsum_le : ‖u‖ + ‖u₀‖ ≤ 4 := by rw [hu_norm]; linarith
    have hprod : opNorm S * ‖u - u₀‖ ≤ L * ε :=
      mul_le_mul hop_le hdiff_le (norm_nonneg _) hL_pos.le
    calc opNorm S * ‖u - u₀‖ * (‖u‖ + ‖u₀‖)
        ≤ (L * ε) * 4 :=
          mul_le_mul hprod hsum_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg hL_pos.le hε_pos.le)
      _ ≤ (lam_r / 16) * 4 := by linarith
      _ = (1 / 4 : ℝ) * lam_r := by ring
  linarith

/-- Courant–Fischer lower bound: every `(d - (r - 1))`-dimensional subspace contains a unit vector
with `quadForm S u ≥ orderedEigenvalue S r`. -/
private lemma exists_unit_quadForm_ge_of_finrank {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS_psd : S.PosSemidef) {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d)
    (Z : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hZ : Module.finrank ℝ Z = d - (r - 1)) :
    ∃ u ∈ subspaceUnitSphere Z, orderedEigenvalue S r ≤ quadForm S u := by
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  let e : Fin d ≃ Fin d :=
    (finCongr (Fintype.card_fin d).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  set b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    hS_herm.eigenvectorBasis.reindex e.symm
  set lam : Fin d → ℝ := fun j ↦ orderedEigenvalue S (j.1 + 1)
  have hb_eig : ∀ j : Fin d, S.toEuclideanLin (b j) = lam j • b j := fun j ↦ by
    simp only [b, lam, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    rw [hS_herm.toEuclideanLin_eigenvectorBasis, orderedEigenvalue_of_mem hS_herm (by omega)
      (by omega)]
    have heig : hS_herm.eigenvalues (e j) =
        hS_herm.eigenvalues₀ ⟨j.1 + 1 - 1, by simp [Fintype.card_fin]⟩ := by
      simp only [e, Equiv.trans_apply, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      exact congrArg hS_herm.eigenvalues₀ (Fin.ext (by simp))
    rw [heig]
    rfl
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun i : Fin r ↦ b ⟨i.1, by omega⟩)
  have hV_fr : Module.finrank ℝ V = r := by
    have hli : LinearIndependent ℝ (fun i : Fin r ↦ b ⟨i.1, by omega⟩) :=
      b.toBasis.linearIndependent.comp (fun i : Fin r ↦ (⟨i.1, by omega⟩ : Fin d))
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hinf_pos : 0 < Module.finrank ℝ (Z ⊓ V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Z V
    have hsup_le : Module.finrank ℝ (Z ⊔ V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≤ d := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (Z ⊔ V)
    omega
  have hne : ∃ w : EuclideanSpace ℝ (Fin d), w ∈ (Z ⊓ V) ∧ w ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : Z ⊓ V = ⊥ := eq_bot_iff.mpr fun z hz ↦ by simp [hall z hz]
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨w, hw, hw0⟩ := hne
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  have huZ : u ∈ Z := Z.smul_mem _ hw.1
  have huV : u ∈ V := V.smul_mem _ hw.2
  refine ⟨u, mem_subspaceUnitSphere_iff.mpr ⟨hu_norm, huZ⟩, ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at huV
  obtain ⟨c, hc⟩ := huV
  have hnorm_eq : ∑ i : Fin r, c i ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = ∑ i : Fin r, c i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hc]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 _, one_pow, mul_one]; ring
      · intro j _ hji
        have hne : (⟨j.1, by omega⟩ : Fin d) ≠ ⟨i.1, by omega⟩ := fun h ↦
          hji (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
        rw [b.orthonormal.2 hne, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hu_norm, one_pow] at h1
    exact h1.symm
  have hq_eq : quadForm S u = ∑ i : Fin r, lam ⟨i.1, by omega⟩ * c i ^ 2 := by
    rw [quadForm_def, ← hc]
    simp only [map_sum, map_smul, hb_eig, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 _, one_pow, mul_one]; ring
    · intro j _ hji
      have hne : (⟨j.1, by omega⟩ : Fin d) ≠ ⟨i.1, by omega⟩ := fun h ↦
        hji (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
      rw [b.orthonormal.2 hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hq_eq]
  calc orderedEigenvalue S r = orderedEigenvalue S r * ∑ i : Fin r, c i ^ 2 := by
        rw [hnorm_eq, mul_one]
    _ = ∑ i : Fin r, orderedEigenvalue S r * c i ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin r, lam ⟨i.1, by omega⟩ * c i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hidx : (⟨i.1, by omega⟩ : Fin d).1 + 1 ≤ r := by dsimp; omega
        exact mul_le_mul_of_nonneg_right
          (orderedEigenvalue_antitone hS_psd (by omega) hidx) (sq_nonneg _)

/-- Constant `κ₄(κ) = 96 / (θ(κ)² * c_low(θ(κ), κ))` in Lemma `lem:construction_E_Eperp`. -/
@[expose]
noncomputable def subspaceKappa4 (κ : ℝ) : ℝ :=
  96 / (oracleTheta κ ^ 2 * oracleLowerConst (oracleTheta κ) κ)

lemma subspaceKappa4_def (κ : ℝ) :
    subspaceKappa4 κ = 96 / (oracleTheta κ ^ 2 * oracleLowerConst (oracleTheta κ) κ) := rfl

lemma one_le_subspaceKappa4 {κ : ℝ} (hκ : 1 ≤ κ) : 1 ≤ subspaceKappa4 κ := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  set θ := oracleTheta κ
  have hθ0 : 0 < θ := oracleTheta_pos hκ_pos
  have hθ1 : θ < 1 := oracleTheta_lt_one hκ
  have hclow_le : oracleLowerConst θ κ ≤ 1 := by
    rw [oracleLowerConst_def]
    have hsq : Real.sqrt (θ / 8) = (8 * Real.sqrt 2 * κ ^ 2)⁻¹ := by
      have heq : θ / 8 = ((8 * Real.sqrt 2 * κ ^ 2)⁻¹) ^ 2 := by
        simp only [θ, oracleTheta_def]
        rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [heq, Real.sqrt_sq (by positivity)]
    rw [hsq]
    have heq : θ * (8 * Real.sqrt 2 * κ ^ 2)⁻¹ / 2 * κ ^ 2 = θ / (16 * Real.sqrt 2) := by
      field_simp [hκ_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      ring
    rw [heq]
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_le_one (by positivity)]
    linarith
  rw [subspaceKappa4_def,
    one_le_div (mul_pos (sq_pos_of_pos hθ0) (oracleLowerConst_pos hθ0 hκ_pos))]
  have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
  nlinarith [oracleLowerConst_pos hθ0 hκ_pos]

/-- Lemma `lem:construction_E_Eperp` (`main.tex:842-868`): the measurable `r`-dimensional
subspace `E = subspaceEstimator (oracleTheta κ) r x` satisfies
`∀ u ∈ Eᗮ ∩ S^{d-1}, marginalVar μ u ≤ subspaceKappa4 κ * orderedEigenvalue Σ r` with probability
at least `1 - 2 * exp (-oracleTheta κ ^ 2 * N / 16)`. -/
theorem exists_subspace_decomposition {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    {r r₂ : ℕ} (hr1 : 1 ≤ r) (hr12 : r ≤ r₂) (hr₂_le : r₂ ≤ d)
    (hlam₂_pos : 0 < orderedEigenvalue (TauCeti.covMatrix μ) r₂)
    (hsample : oracleSampleConst κ *
      ((r₂ : ℝ) + tailEigenSum (TauCeti.covMatrix μ) r₂ /
        orderedEigenvalue (TauCeti.covMatrix μ) r₂) ≤ (N : ℝ)) :
    1 - 2 * Real.exp (-oracleTheta κ ^ 2 * (N : ℝ) / 16) ≤
      (Measure.pi (fun _ : Fin N ↦ μ)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ subspaceUnitSphere (subspaceEstimator (oracleTheta κ) r x)ᗮ,
            marginalVar μ u ≤ subspaceKappa4 κ * orderedEigenvalue (TauCeti.covMatrix μ) r} := by
  classical
  obtain ⟨_, hμ2, hmean, hS_psd⟩ := l4l2_cov_facts hL4
  set Smat := TauCeti.covMatrix μ
  rcases eq_or_lt_of_le (hr12.trans hr₂_le) with hreq | hr_lt
  · have huniv : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ∀ u ∈ subspaceUnitSphere (subspaceEstimator (oracleTheta κ) r x)ᗮ,
          marginalVar μ u ≤ subspaceKappa4 κ * orderedEigenvalue Smat r} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro u hu
      have hbot : rationalSubspace d r (subspaceEstimatorIdx (oracleTheta κ) r x) = ⊥ :=
        Submodule.finrank_eq_zero.mp (by rw [finrank_rationalSubspace, hreq, Nat.sub_self])
      rw [subspaceEstimator_def, Submodule.orthogonal_orthogonal, hbot,
        mem_subspaceUnitSphere_iff, Submodule.mem_bot] at hu
      rw [hu.2, norm_zero] at hu
      exact absurd hu.1 zero_ne_one
    rw [huniv, probReal_univ]
    linarith [Real.exp_pos (-oracleTheta κ ^ 2 * (N : ℝ) / 16)]
  have hκ1 : 1 ≤ κ := one_le_kappa_of_orderedEigenvalue_pos hL4 (by omega) hr₂_le hlam₂_pos
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  set θ := oracleTheta κ
  have hθ0 : 0 < θ := oracleTheta_pos hκ_pos
  have hθ1 : θ < 1 := oracleTheta_lt_one hκ1
  set lam_r := orderedEigenvalue Smat r
  have hlam_r_ge : orderedEigenvalue Smat r₂ ≤ lam_r :=
    orderedEigenvalue_antitone hS_psd hr1 hr12
  have hlam_r_pos : 0 < lam_r := lt_of_lt_of_le hlam₂_pos hlam_r_ge
  have hup := distance_oracle_upper_general_compl (M := 2 * lam_r) hN hμ2 hmean hθ0 hθ1
    (by positivity)
    (oracle_sum_min_upper_bound hS_psd hκ1 (by linarith) hlam₂_pos hsample)
  have hlo := distance_oracle_lower_general_compl hN hL4 hθ0 le_rfl hlam₂_pos
    (oracle_sum_min_lower_bound hS_psd hκ_pos hlam₂_pos hsample)
  obtain ⟨k_r, hk_r⟩ := exists_rationalSubspace_quadForm_le hS_psd hr1 (by omega) hr_lt hlam_r_pos
  obtain ⟨k_r1, hk_r1⟩ :=
    exists_rationalSubspace_quadForm_le hS_psd hr1 le_rfl (by omega) hlam_r_pos
  refine measureReal_compl_le_imp ?_
  set π := Measure.pi (fun _ : Fin N ↦ μ)
  have hsub : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ∀ u ∈ subspaceUnitSphere (subspaceEstimator θ r x)ᗮ,
          marginalVar μ u ≤ subspaceKappa4 κ * lam_r}ᶜ ⊆
      {x | ¬ ∀ u ∈ unitBall d, marginalVar μ u ≤ 2 * lam_r →
          trimmedOracle θ x u ≤ (16 / θ ^ 2) * (2 * lam_r)} ∪
      {x | ¬ ∀ u ∈ unitBall d, orderedEigenvalue Smat r₂ ≤ marginalVar μ u →
          oracleLowerConst θ κ * marginalVar μ u ≤ trimmedOracle θ x u} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_contra hgood
    push Not at hgood
    obtain ⟨hgood_up, hgood_lo⟩ := hgood
    have hscore_le : ∀ {q k : ℕ},
        (∀ u ∈ subspaceUnitSphere (rationalSubspace d q k), quadForm Smat u ≤ 2 * lam_r) →
        subspaceScore θ q x k ≤ (32 / θ ^ 2) * lam_r := by
      intro q k hk
      rw [subspaceScore_def]
      rcases (subspaceUnitSphere (rationalSubspace d q k)).eq_empty_or_nonempty with hemp | hne
      · simp only [hemp, Set.image_empty, Real.sSup_empty]; positivity
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_var : marginalVar μ u ≤ 2 * lam_r := by
        rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean]; exact hk u hu
      have hu_ball : u ∈ unitBall d :=
        mem_unitBall_iff.mpr (mem_subspaceUnitSphere_iff.mp hu).1.le
      calc trimmedOracle θ x u ≤ (16 / θ ^ 2) * (2 * lam_r) := hgood_up u hu_ball hu_var
        _ = (32 / θ ^ 2) * lam_r := by ring
    have hinf_r_le : infSubspaceScore θ r x ≤ (32 / θ ^ 2) * lam_r :=
      (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact subspaceScore_nonneg θ r x j⟩ k_r).trans
        (hscore_le hk_r)
    have hinf_r1_le : infSubspaceScore θ (r - 1) x ≤ (32 / θ ^ 2) * lam_r :=
      (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact subspaceScore_nonneg θ (r - 1) x j⟩ k_r1).trans
        (hscore_le hk_r1)
    have hinf_r1_pos : oracleLowerConst θ κ * lam_r ≤ infSubspaceScore θ (r - 1) x := by
      rw [infSubspaceScore_def]
      refine le_ciInf fun j ↦ ?_
      obtain ⟨v, hv_sph, hv_q⟩ := exists_unit_quadForm_ge_of_finrank hS_psd hr1 (by omega)
        (rationalSubspace d (r - 1) j) (finrank_rationalSubspace d (r - 1) j)
      have hv_var : lam_r ≤ marginalVar μ v := by
        rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean]; exact hv_q
      have hv_ball : v ∈ unitBall d :=
        mem_unitBall_iff.mpr (mem_subspaceUnitSphere_iff.mp hv_sph).1.le
      have hlo_v : oracleLowerConst θ κ * lam_r ≤ trimmedOracle θ x v :=
        (mul_le_mul_of_nonneg_left hv_var (oracleLowerConst_pos hθ0 hκ_pos).le).trans
          (hgood_lo v hv_ball (hlam_r_ge.trans hv_var))
      have hbdd : BddAbove
          ((trimmedOracle θ x) '' subspaceUnitSphere (rationalSubspace d (r - 1) j)) :=
        ((isCompact_subspaceUnitSphere _).image (continuous_trimmedOracle θ x)).bddAbove
      rw [subspaceScore_def]
      exact hlo_v.trans (le_csSup hbdd ⟨v, hv_sph, rfl⟩)
    have hinf_r_nn : 0 ≤ infSubspaceScore θ r x :=
      Real.iInf_nonneg fun j ↦ subspaceScore_nonneg θ r x j
    have hlt_thresh : infSubspaceScore θ r x < subspaceThreshold θ r x := by
      rw [subspaceThreshold_def]
      have hpos_r1 : 0 < oracleLowerConst θ κ * lam_r :=
        mul_pos (oracleLowerConst_pos hθ0 hκ_pos) hlam_r_pos
      linarith
    have hex : ∃ k : ℕ, subspaceScore θ r x k ≤ subspaceThreshold θ r x := by
      rw [infSubspaceScore_def] at hlt_thresh
      obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hlt_thresh
      exact ⟨k, hk.le⟩
    have hchosen_le : subspaceScore θ r x (subspaceEstimatorIdx θ r x) ≤ (96 / θ ^ 2) * lam_r := by
      have hthresh_le : subspaceThreshold θ r x ≤ (96 / θ ^ 2) * lam_r := by
        rw [subspaceThreshold_def]
        calc 2 * infSubspaceScore θ r x + infSubspaceScore θ (r - 1) x
            ≤ 2 * ((32 / θ ^ 2) * lam_r) + (32 / θ ^ 2) * lam_r := by linarith
          _ = (96 / θ ^ 2) * lam_r := by ring
      rw [subspaceEstimatorIdx_def]
      simp only [hex, dite_true]
      exact (Nat.find_spec hex).trans hthresh_le
    apply hx
    intro u hu
    rw [subspaceEstimator_def, Submodule.orthogonal_orthogonal] at hu
    have hbdd_chosen : BddAbove ((trimmedOracle θ x) ''
        subspaceUnitSphere (rationalSubspace d r (subspaceEstimatorIdx θ r x))) :=
      ((isCompact_subspaceUnitSphere _).image (continuous_trimmedOracle θ x)).bddAbove
    have horacle_u : trimmedOracle θ x u ≤ (96 / θ ^ 2) * lam_r :=
      (le_csSup hbdd_chosen ⟨u, hu, rfl⟩).trans hchosen_le
    by_cases hge : orderedEigenvalue Smat r₂ ≤ marginalVar μ u
    · have hu_ball : u ∈ unitBall d :=
        mem_unitBall_iff.mpr (mem_subspaceUnitSphere_iff.mp hu).1.le
      have hlo_u := hgood_lo u hu_ball hge
      have hclow_pos : 0 < oracleLowerConst θ κ := oracleLowerConst_pos hθ0 hκ_pos
      have h1 : oracleLowerConst θ κ * marginalVar μ u ≤ (96 / θ ^ 2) * lam_r :=
        hlo_u.trans horacle_u
      rw [subspaceKappa4_def]
      have h2 : marginalVar μ u ≤ ((96 / θ ^ 2) * lam_r) / oracleLowerConst θ κ :=
        (le_div_iff₀' hclow_pos).mpr h1
      calc marginalVar μ u ≤ ((96 / θ ^ 2) * lam_r) / oracleLowerConst θ κ := h2
        _ = 96 / (θ ^ 2 * oracleLowerConst θ κ) * lam_r := by
            field_simp [hθ0.ne', hclow_pos.ne']
    · have hle_r : marginalVar μ u ≤ lam_r := (le_of_not_ge hge).trans hlam_r_ge
      have hk4 : 1 ≤ subspaceKappa4 κ := one_le_subspaceKappa4 hκ1
      calc marginalVar μ u ≤ 1 * lam_r := by linarith
        _ ≤ subspaceKappa4 κ * lam_r := mul_le_mul_of_nonneg_right hk4 hlam_r_pos.le
  have hexp1 : Real.exp (-θ ^ 2 * (N : ℝ) / 2) ≤ Real.exp (-θ ^ 2 * (N : ℝ) / 16) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ, Nat.cast_nonneg (α := ℝ) N])
  have hexp2 : Real.exp (-θ ^ 2 * (N : ℝ) / 8) ≤ Real.exp (-θ ^ 2 * (N : ℝ) / 16) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ, Nat.cast_nonneg (α := ℝ) N])
  calc π.real _ ≤ π.real (_ ∪ _) := measureReal_mono hsub (measure_ne_top π _)
    _ ≤ π.real _ + π.real _ := measureReal_union_le _ _
    _ ≤ Real.exp (-θ ^ 2 * (N : ℝ) / 2) + Real.exp (-θ ^ 2 * (N : ℝ) / 8) := add_le_add hup hlo
    _ ≤ 2 * Real.exp (-θ ^ 2 * (N : ℝ) / 16) := by linarith

end Papers.arxiv_2402_08288

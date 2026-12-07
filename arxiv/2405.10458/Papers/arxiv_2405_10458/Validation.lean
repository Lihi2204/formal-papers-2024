module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan P Williams, Yang Liu, "Decision
   theory via model-free generalized fiducial inference", arXiv:2405.10458v1,
   https://arxiv.org/abs/2405.10458. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10458.Consistency

import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section 4 Squared-Error Risk Minimization, Joint Non-Vacuity, and Threshold Witness

Concrete instantiation of the Dempster–Hill MFGF decision-theoretic framework on the Section 4
numerical illustration setting (`[-3, 3]`, squared-error loss
`\ell(\vartheta, y) = (y - \vartheta)^2`), centered continuous laws, joint non-vacuity verification
of the main consistency theorems (Theorems 3.1 and 3.2), and a compiling counterexample on `[0, 1]`
showing why Theorem 3.2 (`manuscript_mfgf_risk.tex:284-289`) requires the uniform convergence
witness function `g` to be evaluated at `\varepsilon / 3` rather than `\varepsilon`.

## Main declarations

- `sqLoss`, `convexOn_sqLoss`, `trueRisk_sqLoss_eq`, `isMinOn_trueRisk_sqLoss_zero`: squared-error
  loss `\ell(\vartheta, y) = (y - \vartheta)^2` on `[-3, 3]`, convexity in `y`, bias–variance
  decomposition `\risk(\vartheta) = \int y^2 dP(y) + \vartheta^2` for centered laws, and global
  risk minimization at `\vartheta = 0`.
- `uniformIntervalMeasure`, `isProbabilityMeasure_uniformIntervalMeasure`,
  `instNullSingletonClassUniformIntervalMeasure`: continuous uniform probability measure on
  `[a, b]` (`a < b`).
- `section4_pointwise_consistency_witness`, `section4_uniform_convergence_witness`,
  `section4_uniform_consistency_witness`: active non-vacuous instantiations of Theorem 3.1,
  Definition 2 (`HasUniformConvergenceProperty`), and Theorem 3.2 on the Section 4 domain
  `[-3, 3]` with `\ell(\vartheta, y) = (y - \vartheta)^2`.
- `not_uniform_consistency_at_unadjusted_epsilon`: explicit counterexample on `[0, 1]` with an
  atomless continuous probability measure and valid UCP witness `g` demonstrating that the
  unadjusted sample-size threshold `n \ge \max\{g(\varepsilon, \alpha), 3M / \varepsilon - 1\}`
  does not suffice for
  `P\{\sup_\vartheta |\risk_\mu(\vartheta) - \risk(\vartheta)| > \varepsilon\} < \alpha`.

## Source correspondence

- `manuscript_mfgf_risk.tex` (`arXiv:2405.10458v1`):
  - Section 4 (Numerical illustration): `sqLoss`, `convexOn_sqLoss`, `trueRisk_sqLoss_eq`,
    `isMinOn_trueRisk_sqLoss_zero`, `section4_pointwise_consistency_witness`,
    `section4_uniform_convergence_witness`, `section4_uniform_consistency_witness`.
  - Section 3.1 (Theorem 3.2 `thm:consistency_uniform` threshold witness,
    `manuscript_mfgf_risk.tex:284-289`): `not_uniform_consistency_at_unadjusted_epsilon`.
-/

public section

namespace Papers.arxiv_2405_10458

open ProbabilityTheory MeasureTheory Set Finset

section UniformIntervalMeasure

/-- Continuous uniform probability measure on `[a, b]` for `a < b`, constructed as
`ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Icc a b)`. -/
@[expose] noncomputable def uniformIntervalMeasure (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Icc a b)

/-- Definitional unfolding of `uniformIntervalMeasure`. -/
lemma uniformIntervalMeasure_def (a b : ℝ) :
    uniformIntervalMeasure a b = ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Icc a b) := rfl

/-- For `a < b`, `uniformIntervalMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_uniformIntervalMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIntervalMeasure a b) where
  measure_univ := by
    rw [uniformIntervalMeasure_def, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hab.le)),
      inv_mul_cancel₀ (sub_pos.mpr hab).ne', ENNReal.ofReal_one]

/-- Every singleton has measure zero under `uniformIntervalMeasure a b`. -/
instance instNullSingletonClassUniformIntervalMeasure (a b : ℝ) :
    NullSingletonClass (uniformIntervalMeasure a b) where
  measure_singleton x := by
    rw [uniformIntervalMeasure_def, smul_apply, Measure.restrict_apply (MeasurableSet.singleton x),
      measure_mono_null Set.inter_subset_left (measure_singleton x), smul_zero]

/-- `uniformIntervalMeasure a b` is almost surely supported on `Icc a b`. -/
lemma ae_mem_Icc_uniformIntervalMeasure (a b : ℝ) :
    ∀ᵐ z ∂(uniformIntervalMeasure a b), z ∈ Icc a b := by
  rw [ae_iff, uniformIntervalMeasure_def, smul_apply,
    Measure.restrict_apply' measurableSet_Icc]
  have hcompl : {z | z ∉ Icc a b} ∩ Icc a b = ∅ := by
    ext z; simp
  rw [hcompl, measure_empty, smul_zero]

/-- Real measure of a subinterval `Ioc c d ⊆ Icc a b` under `uniformIntervalMeasure a b`
(`a < b`, `c ≤ d`). -/
lemma uniformIntervalMeasure_real_Ioc {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    (hsub : Ioc c d ⊆ Icc a b) :
    (uniformIntervalMeasure a b).real (Ioc c d) = (d - c) / (b - a) := by
  rw [measureReal_def, uniformIntervalMeasure_def, smul_apply,
    Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub, Real.volume_Ioc,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hab.le)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), inv_mul_eq_div]

end UniformIntervalMeasure

section Section4SquaredError

/-- **Squared-error loss (Section 4).** `\ell(\vartheta, y) := (y - \vartheta)^2`. -/
@[expose] def sqLoss (ϑ y : ℝ) : ℝ := (y - ϑ) ^ 2

/-- Definitional unfolding of `sqLoss`. -/
lemma sqLoss_def (ϑ y : ℝ) : sqLoss ϑ y = (y - ϑ) ^ 2 := rfl

/-- Nonnegativity of `sqLoss`. -/
lemma sqLoss_nonneg (ϑ y : ℝ) : 0 ≤ sqLoss ϑ y := sq_nonneg _

/-- Convexity of `y ↦ sqLoss ϑ y` on any interval `[a, b]`. -/
theorem convexOn_sqLoss (a b ϑ : ℝ) : ConvexOn ℝ (Icc a b) (sqLoss ϑ) := by
  refine ⟨convex_Icc a b, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  simp only [sqLoss_def, smul_eq_mul]
  have hsq : 0 ≤ c * d * ((x - ϑ) - (y - ϑ)) ^ 2 :=
    mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
  have h1 : c * x + d * y - ϑ = c * (x - ϑ) + d * (y - ϑ) := by
    linear_combination ϑ * hcd
  rw [h1]
  have h2 : c * (x - ϑ) ^ 2 + d * (y - ϑ) ^ 2 - (c * (x - ϑ) + d * (y - ϑ)) ^ 2 =
      c * d * ((x - ϑ) - (y - ϑ)) ^ 2 +
        (1 - (c + d)) * (c * (x - ϑ) ^ 2 + d * (y - ϑ) ^ 2) := by
    ring
  rw [hcd] at h2
  linarith

/-- Bias–variance identity for `sqLoss`: for any probability measure `P` supported on `[-3, 3]`
with mean zero (`∫ y, y ∂P = 0`), `trueRisk P sqLoss ϑ = (∫ y, y ^ 2 ∂P) + ϑ ^ 2`. -/
theorem trueRisk_sqLoss_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP_supp : ∀ᵐ z ∂P, z ∈ Icc (-3 : ℝ) 3) (hmean : ∫ y, y ∂P = 0) (ϑ : ℝ) :
    trueRisk P sqLoss ϑ = (∫ y, y ^ 2 ∂P) + ϑ ^ 2 := by
  have h_id_int : Integrable (fun y : ℝ ↦ y) P :=
    Integrable.of_mem_Icc (-3) 3 aemeasurable_id hP_supp
  have h_sq_int : Integrable (fun y : ℝ ↦ y ^ 2) P :=
    Integrable.of_mem_Icc 0 9 (measurable_id.pow_const 2).aemeasurable
      (hP_supp.mono fun z hz ↦ ⟨sq_nonneg z, by nlinarith [hz.1, hz.2]⟩)
  have hexp : ∀ y : ℝ, sqLoss ϑ y = y ^ 2 + (-2 * ϑ) * y + ϑ ^ 2 := fun y ↦ by
    rw [sqLoss_def]; ring
  rw [trueRisk_def]
  simp_rw [hexp]
  have h1 : ∀ y : ℝ, y ^ 2 + (-2 * ϑ) * y + ϑ ^ 2 =
      ((fun x : ℝ ↦ x ^ 2) + fun x : ℝ ↦ (-2 * ϑ) * x) y + (fun _ : ℝ ↦ ϑ ^ 2) y :=
    fun _ ↦ rfl
  simp_rw [h1]
  have hstep := integral_add h_sq_int (h_id_int.const_mul (-2 * ϑ))
  rw [integral_add (h_sq_int.add (h_id_int.const_mul (-2 * ϑ))) (integrable_const (ϑ ^ 2))]
  simp only [Pi.add_apply]
  rw [hstep, integral_const_mul, hmean, integral_const, probReal_univ, smul_eq_mul]
  ring

/-- Global risk minimality at `0` for `sqLoss` under any centered probability measure on `[-3, 3]`
(Section 4). -/
theorem isMinOn_trueRisk_sqLoss_zero {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP_supp : ∀ᵐ z ∂P, z ∈ Icc (-3 : ℝ) 3) (hmean : ∫ y, y ∂P = 0) :
    IsMinOn (trueRisk P sqLoss) (Icc (-3 : ℝ) 3) 0 := by
  intro ϑ _
  change trueRisk P sqLoss 0 ≤ trueRisk P sqLoss ϑ
  rw [trueRisk_sqLoss_eq hP_supp hmean 0, trueRisk_sqLoss_eq hP_supp hmean ϑ]
  nlinarith [sq_nonneg ϑ]

/-- **Joint non-vacuity witness on the Section 4 setting (`[-3, 3]`, squared-error loss).**
On `[a, b] = [-3, 3]`, `Θ = Icc (-3 : ℝ) 3`, loss `ℓ(ϑ, y) = (y - ϑ)^2`, and the continuous uniform
distribution `P = uniformIntervalMeasure (-3) 3`, every hypothesis of the pointwise concentration
bound holds simultaneously for `n = 250`, `ε = 1`, and `ϑ = 0` (`3 M / ε - 1 = 215 ≤ 250`). -/
theorem section4_pointwise_consistency_witness :
    let P : Measure ℝ := uniformIntervalMeasure (-3) 3
    have : IsProbabilityMeasure P := isProbabilityMeasure_uniformIntervalMeasure (by norm_num)
    let ℓ : Icc (-3 : ℝ) 3 → ℝ → ℝ := fun ϑ y ↦ sqLoss (ϑ : ℝ) y
    (Measure.pi fun _ : Fin 250 ↦ P).real
        {y : Fin 250 → ℝ |
          (1 : ℝ) < |dhUpperRisk (-3) 3 ℓ y ⟨0, by norm_num⟩ -
            trueRisk P ℓ ⟨0, by norm_num⟩|} ≤
      2 * Real.exp (-2 / 9 * (250 : ℝ) * (1 : ℝ) ^ 2 /
        lossOscillation (-3) 3 ℓ ⟨0, by norm_num⟩ ^ 2) := by
  let P : Measure ℝ := uniformIntervalMeasure (-3) 3
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformIntervalMeasure (by norm_num)
  have : Nonempty (Icc (-3 : ℝ) 3) := ⟨⟨0, by norm_num⟩⟩
  let ℓ : Icc (-3 : ℝ) 3 → ℝ → ℝ := fun ϑ y ↦ sqLoss (ϑ : ℝ) y
  have hbdd_a : BddAbove (Set.range fun ϑ : Icc (-3 : ℝ) 3 ↦ ℓ ϑ (-3)) :=
    ⟨36, by rintro _ ⟨ϑ, rfl⟩; dsimp [ℓ, sqLoss]; nlinarith [ϑ.2.1, ϑ.2.2]⟩
  have hbdd_b : BddAbove (Set.range fun ϑ : Icc (-3 : ℝ) 3 ↦ ℓ ϑ 3) :=
    ⟨36, by rintro _ ⟨ϑ, rfl⟩; dsimp [ℓ, sqLoss]; nlinarith [ϑ.2.1, ϑ.2.2]⟩
  have hM_le : boundarySupConst (-3) 3 ℓ ≤ 72 := by
    rw [boundarySupConst_def]
    have ha : (⨆ ϑ : Icc (-3 : ℝ) 3, ℓ ϑ (-3)) ≤ 36 :=
      ciSup_le fun ϑ ↦ by dsimp [ℓ, sqLoss]; nlinarith [ϑ.2.1, ϑ.2.2]
    have hb : (⨆ ϑ : Icc (-3 : ℝ) 3, ℓ ϑ 3) ≤ 36 :=
      ciSup_le fun ϑ ↦ by dsimp [ℓ, sqLoss]; nlinarith [ϑ.2.1, ϑ.2.2]
    linarith
  exact measureReal_abs_dhUpperRisk_sub_trueRisk_gt_le (ℓ := ℓ)
    (by norm_num : 0 < 250) (by norm_num : (-3 : ℝ) ≤ 3)
    (ae_mem_Icc_uniformIntervalMeasure (-3) 3)
    (fun ϑ ↦ convexOn_sqLoss (-3) 3 (ϑ : ℝ))
    (fun ϑ z _ ↦ sqLoss_nonneg (ϑ : ℝ) z)
    (fun ϑ ↦ (measurable_id.sub measurable_const).pow_const 2)
    hbdd_a hbdd_b ⟨0, by norm_num⟩ (by norm_num : (0 : ℝ) < 1)
    (by norm_num; linarith)

private lemma section4_ucp_bound :
    let P : Measure ℝ := uniformIntervalMeasure (-3) 3
    let ℓ : Icc (-3 : ℝ) 3 → ℝ → ℝ := fun ϑ y ↦ sqLoss (ϑ : ℝ) y
    let g : ℝ → ℝ → ℝ := fun ε' α' ↦ 2592 * Real.log (5 / α') / ε' ^ 2 + 1
    ∀ (m : ℕ) (ε' α' : ℝ), 0 < m → 0 < ε' → 0 < α' → g ε' α' ≤ (m : ℝ) →
      (Measure.pi fun _ : Fin m ↦ P).real
        {y : Fin m → ℝ |
          ε' < ⨆ ϑ : Icc (-3 : ℝ) 3, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} < α' := by
  intro P ℓ g m ε' α' hm hε' hα' hgm
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformIntervalMeasure (by norm_num)
  let Pm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ P
  by_cases hα5 : 5 ≤ α'
  · calc Pm.real {y : Fin m → ℝ |
          ε' < ⨆ ϑ : Icc (-3 : ℝ) 3, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|}
        ≤ Pm.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ < α' := by linarith
  · have hα_lt : α' < 5 := lt_of_not_ge hα5
    have : Nonempty (Icc (-3 : ℝ) 3) := ⟨⟨0, by norm_num⟩⟩
    have hP_supp := ae_mem_Icc_uniformIntervalMeasure (-3) 3
    have h_id_int : Integrable (fun z : ℝ ↦ z) P :=
      Integrable.of_mem_Icc (-3) 3 aemeasurable_id hP_supp
    have h_sq_int : Integrable (fun z : ℝ ↦ z ^ 2) P :=
      Integrable.of_mem_Icc 0 9 (measurable_id.pow_const 2).aemeasurable
        (hP_supp.mono fun z hz ↦ ⟨sq_nonneg z, by nlinarith [hz.1, hz.2]⟩)
    have hdiff_le : ∀ (y : Fin m → ℝ) (ϑ : Icc (-3 : ℝ) 3),
        |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ| ≤
          |empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P| +
            6 * |empiricalExpectation y id - ∫ z, id z ∂P| := by
      intro y ϑ
      have htrue_eq : trueRisk P ℓ ϑ =
          (∫ z, z ^ 2 ∂P) - 2 * (ϑ : ℝ) * (∫ z, z ∂P) + (ϑ : ℝ) ^ 2 := by
        have hexp : ∀ z : ℝ, ℓ ϑ z = z ^ 2 + (-2 * (ϑ : ℝ)) * z + (ϑ : ℝ) ^ 2 := fun z ↦ by
          dsimp [ℓ]; rw [sqLoss_def]; ring
        rw [trueRisk_def]
        simp_rw [hexp]
        have h1 : ∀ z : ℝ, z ^ 2 + (-2 * (ϑ : ℝ)) * z + (ϑ : ℝ) ^ 2 =
            ((fun x : ℝ ↦ x ^ 2) + fun x : ℝ ↦ (-2 * (ϑ : ℝ)) * x) z +
              (fun _ : ℝ ↦ (ϑ : ℝ) ^ 2) z := fun _ ↦ rfl
        simp_rw [h1]
        have hstep := integral_add h_sq_int (h_id_int.const_mul (-2 * (ϑ : ℝ)))
        rw [integral_add (h_sq_int.add (h_id_int.const_mul (-2 * (ϑ : ℝ))))
          (integrable_const ((ϑ : ℝ) ^ 2))]
        simp only [Pi.add_apply]
        rw [hstep, integral_const_mul, integral_const, probReal_univ, smul_eq_mul]
        ring
      have hemp_eq : empiricalRisk ℓ y ϑ =
          empiricalExpectation y (fun z : ℝ ↦ z ^ 2) -
            2 * (ϑ : ℝ) * empiricalExpectation y id + (ϑ : ℝ) ^ 2 := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hexp : ∀ i : Fin m, ℓ ϑ (y i) =
            (y i) ^ 2 - 2 * (ϑ : ℝ) * (y i) + (ϑ : ℝ) ^ 2 := fun i ↦ by
          dsimp [ℓ]; rw [sqLoss_def]; ring
        rw [empiricalRisk_def, empiricalExpectation_def, empiricalExpectation_def,
          Fintype.card_fin]
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [mul_add, mul_sub, mul_left_comm (m : ℝ)⁻¹ (2 * (ϑ : ℝ)),
          ← mul_assoc (m : ℝ)⁻¹ (m : ℝ), inv_mul_cancel₀ hm_ne, one_mul]
        rfl
      have hsplit : empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ =
          (empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P) -
            2 * (ϑ : ℝ) * (empiricalExpectation y id - ∫ z, id z ∂P) := by
        rw [hemp_eq, htrue_eq]
        change empiricalExpectation y (fun z : ℝ ↦ z ^ 2) -
            2 * (ϑ : ℝ) * empiricalExpectation y id + (ϑ : ℝ) ^ 2 -
            ((∫ z, z ^ 2 ∂P) - 2 * (ϑ : ℝ) * (∫ z, z ∂P) + (ϑ : ℝ) ^ 2) =
          (empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P) -
            2 * (ϑ : ℝ) * (empiricalExpectation y id - ∫ z, z ∂P)
        ring
      have hϑ_abs : |(ϑ : ℝ)| ≤ 3 := abs_le.mpr ⟨ϑ.2.1, ϑ.2.2⟩
      have h2ϑ : |2 * (ϑ : ℝ)| ≤ 6 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|
          = |(empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P) -
              2 * (ϑ : ℝ) * (empiricalExpectation y id - ∫ z, id z ∂P)| := by rw [hsplit]
        _ ≤ |empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P| +
              |2 * (ϑ : ℝ) * (empiricalExpectation y id - ∫ z, id z ∂P)| := abs_sub _ _
        _ = |empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P| +
              |2 * (ϑ : ℝ)| * |empiricalExpectation y id - ∫ z, id z ∂P| := by rw [abs_mul]
        _ ≤ |empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P| +
              6 * |empiricalExpectation y id - ∫ z, id z ∂P| := by
            gcongr
    have hsub :
        {y : Fin m → ℝ |
          ε' < ⨆ ϑ : Icc (-3 : ℝ) 3, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} ⊆
          {y : Fin m → ℝ |
            ε' / 2 ≤ |empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P|} ∪
            {y : Fin m → ℝ | ε' / 12 ≤ |empiricalExpectation y id - ∫ z, id z ∂P|} := by
      intro y hy
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hsup :
          (⨆ ϑ : Icc (-3 : ℝ) 3, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|) ≤
            |empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P| +
              6 * |empiricalExpectation y id - ∫ z, id z ∂P| :=
        ciSup_le fun ϑ ↦ hdiff_le y ϑ
      have hgt : ε' < ⨆ ϑ : Icc (-3 : ℝ) 3, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ| := hy
      linarith [hnot.1, hnot.2]
    have hsq_supp : ∀ᵐ z ∂P, (fun x : ℝ ↦ x ^ 2) z ∈ Icc (0 : ℝ) 9 :=
      hP_supp.mono fun z hz ↦ ⟨sq_nonneg z, by nlinarith [hz.1, hz.2]⟩
    have hhoef_sq := measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
      (P := P) hm (measurable_id.pow_const 2) (by norm_num : (0 : ℝ) < 9) hsq_supp
      (by positivity : 0 ≤ ε' / 2)
    have hhoef_id := measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
      (P := P) hm measurable_id (by norm_num : (-3 : ℝ) < 3) hP_supp
      (by positivity : 0 ≤ ε' / 12)
    have hrate_sq : -2 * (m : ℝ) * (ε' / 2) ^ 2 / (9 - 0) ^ 2 ≤ -(m : ℝ) * ε' ^ 2 / 2592 := by
      have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hnonneg : 0 ≤ (m : ℝ) * ε' ^ 2 := by positivity
      linarith
    have hrate_id :
        -2 * (m : ℝ) * (ε' / 12) ^ 2 / (3 - -3) ^ 2 = -(m : ℝ) * ε' ^ 2 / 2592 := by
      ring
    have hg_val : g ε' α' = 2592 * Real.log (5 / α') / ε' ^ 2 + 1 := rfl
    rw [hg_val] at hgm
    have hlog_lt : Real.log (5 / α') < (m : ℝ) * ε' ^ 2 / 2592 := by
      have h1 : 2592 * Real.log (5 / α') / ε' ^ 2 < (m : ℝ) := by linarith
      have hden : 0 < ε' ^ 2 := by positivity
      have h2 : 2592 * Real.log (5 / α') < (m : ℝ) * ε' ^ 2 := (div_lt_iff₀ hden).mp h1
      linarith
    have hexp_lt : 4 * Real.exp (-(m : ℝ) * ε' ^ 2 / 2592) < α' := by
      have hneg_lt : -(m : ℝ) * ε' ^ 2 / 2592 < -Real.log (5 / α') := by linarith
      have hexp1 : Real.exp (-(m : ℝ) * ε' ^ 2 / 2592) < Real.exp (-Real.log (5 / α')) :=
        Real.exp_lt_exp.mpr hneg_lt
      rw [Real.exp_neg, Real.exp_log (by positivity)] at hexp1
      have h5 : (5 / α')⁻¹ = α' / 5 := by field_simp
      rw [h5] at hexp1
      linarith
    calc Pm.real {y : Fin m → ℝ |
            ε' < ⨆ ϑ : Icc (-3 : ℝ) 3, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|}
        ≤ Pm.real ({y : Fin m → ℝ |
              ε' / 2 ≤ |empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P|} ∪
              {y : Fin m → ℝ | ε' / 12 ≤ |empiricalExpectation y id - ∫ z, id z ∂P|}) :=
            measureReal_mono hsub
      _ ≤ Pm.real {y : Fin m → ℝ |
              ε' / 2 ≤ |empiricalExpectation y (fun z : ℝ ↦ z ^ 2) - ∫ z, z ^ 2 ∂P|} +
            Pm.real {y : Fin m → ℝ | ε' / 12 ≤ |empiricalExpectation y id - ∫ z, id z ∂P|} :=
            measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-2 * (m : ℝ) * (ε' / 2) ^ 2 / (9 - 0) ^ 2) +
            2 * Real.exp (-2 * (m : ℝ) * (ε' / 12) ^ 2 / (3 - -3) ^ 2) :=
            add_le_add hhoef_sq hhoef_id
      _ ≤ 2 * Real.exp (-(m : ℝ) * ε' ^ 2 / 2592) +
            2 * Real.exp (-(m : ℝ) * ε' ^ 2 / 2592) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate_sq) (by norm_num)
            · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate_id.le) (by norm_num)
      _ = 4 * Real.exp (-(m : ℝ) * ε' ^ 2 / 2592) := by ring
      _ < α' := hexp_lt

/-- **Joint non-vacuity witness for `HasUniformConvergenceProperty` (Definition 2).**
On `[-3, 3]` with `Θ = Icc (-3 : ℝ) 3`, squared-error loss `\ell(\vartheta, y) = (y - \vartheta)^2`,
and `P = uniformIntervalMeasure (-3) 3`, `HasUniformConvergenceProperty P ℓ` holds
unconditionally. -/
theorem section4_uniform_convergence_witness :
    HasUniformConvergenceProperty (uniformIntervalMeasure (-3) 3)
      (fun (ϑ : Icc (-3 : ℝ) 3) (y : ℝ) ↦ sqLoss (ϑ : ℝ) y) :=
  ⟨fun ε' α' ↦ 2592 * Real.log (5 / α') / ε' ^ 2 + 1, section4_ucp_bound⟩

/-- **Joint non-vacuity witness for Theorem 3.2 (`dhUpperRisk` and `mfgfCredalUpperRisk`).**
On `[a, b] = [-3, 3]`, `Θ = Icc (-3 : ℝ) 3`, loss `\ell(\vartheta, y) = (y - \vartheta)^2`, and
the continuous uniform distribution `P = uniformIntervalMeasure (-3) 3`, all hypotheses of Theorem
3.2 hold simultaneously for `n = 210000`, `\varepsilon = 1`, and `\alpha = 1 / 2`. -/
theorem section4_uniform_consistency_witness :
    let P : Measure ℝ := uniformIntervalMeasure (-3) 3
    have : IsProbabilityMeasure P := isProbabilityMeasure_uniformIntervalMeasure (by norm_num)
    let ℓ : Icc (-3 : ℝ) 3 → ℝ → ℝ := fun ϑ y ↦ sqLoss (ϑ : ℝ) y
    (Measure.pi fun _ : Fin 210000 ↦ P).real
        {y : Fin 210000 → ℝ |
          (1 : ℝ) < ⨆ ϑ : Icc (-3 : ℝ) 3, |dhUpperRisk (-3) 3 ℓ y ϑ - trueRisk P ℓ ϑ|} <
        (1 / 2 : ℝ) ∧
      (Measure.pi fun _ : Fin 210000 ↦ P).real
        {y : Fin 210000 → ℝ | ∃ hy : ∀ i, y i ∈ Icc (-3 : ℝ) 3,
          (1 : ℝ) < ⨆ ϑ : Icc (-3 : ℝ) 3,
            |mfgfCredalUpperRisk (dhNonconformityIcc 210000)
              (fun θ (z : Icc (-3 : ℝ) 3) ↦ ℓ θ (z : ℝ)) (fun i ↦ ⟨y i, hy i⟩) ϑ -
              trueRisk P ℓ ϑ|} < (1 / 2 : ℝ) := by
  let P : Measure ℝ := uniformIntervalMeasure (-3) 3
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformIntervalMeasure (by norm_num)
  have : Nonempty (Icc (-3 : ℝ) 3) := ⟨⟨0, by norm_num⟩⟩
  let ℓ : Icc (-3 : ℝ) 3 → ℝ → ℝ := fun ϑ y ↦ sqLoss (ϑ : ℝ) y
  let g : ℝ → ℝ → ℝ := fun ε' α' ↦ 2592 * Real.log (5 / α') / ε' ^ 2 + 1
  have hbdd_a : BddAbove (Set.range fun ϑ : Icc (-3 : ℝ) 3 ↦ ℓ ϑ (-3)) :=
    ⟨36, by rintro _ ⟨ϑ, rfl⟩; dsimp [ℓ, sqLoss]; nlinarith [ϑ.2.1, ϑ.2.2]⟩
  have hbdd_b : BddAbove (Set.range fun ϑ : Icc (-3 : ℝ) 3 ↦ ℓ ϑ 3) :=
    ⟨36, by rintro _ ⟨ϑ, rfl⟩; dsimp [ℓ, sqLoss]; nlinarith [ϑ.2.1, ϑ.2.2]⟩
  have hM_le : boundarySupConst (-3) 3 ℓ ≤ 72 := by
    rw [boundarySupConst_def]
    have ha : (⨆ ϑ : Icc (-3 : ℝ) 3, ℓ ϑ (-3)) ≤ 36 :=
      ciSup_le fun ϑ ↦ by dsimp [ℓ, sqLoss]; nlinarith [ϑ.2.1, ϑ.2.2]
    have hb : (⨆ ϑ : Icc (-3 : ℝ) 3, ℓ ϑ 3) ≤ 36 :=
      ciSup_le fun ϑ ↦ by dsimp [ℓ, sqLoss]; nlinarith [ϑ.2.1, ϑ.2.2]
    linarith
  have hlog10 : Real.log (5 / (1 / 2 : ℝ)) ≤ 9 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / (1 / 2 : ℝ))
    linarith
  have hn_ge :
      max (g ((1 : ℝ) / 3) (1 / 2 : ℝ)) (3 * boundarySupConst (-3) 3 ℓ / (1 : ℝ) - 1) ≤
        ((210000 : ℕ) : ℝ) := by
    refine max_le ?_ (by norm_num; linarith)
    dsimp [g]
    norm_num at hlog10 ⊢
    linarith
  exact ⟨measureReal_iSup_abs_dhUpperRisk_sub_trueRisk_gt_lt (ℓ := ℓ)
      (by norm_num : 0 < 210000) (by norm_num : (-3 : ℝ) ≤ 3)
      (ae_mem_Icc_uniformIntervalMeasure (-3) 3)
      (fun ϑ ↦ convexOn_sqLoss (-3) 3 (ϑ : ℝ))
      (fun ϑ z _ ↦ sqLoss_nonneg (ϑ : ℝ) z)
      (fun ϑ ↦ (measurable_id.sub measurable_const).pow_const 2)
      hbdd_a hbdd_b section4_ucp_bound (by norm_num) (by norm_num) hn_ge,
    measureReal_iSup_abs_mfgfCredalUpperRisk_sub_trueRisk_gt_lt (ℓ := ℓ)
      (by norm_num : 0 < 210000) (by norm_num : (-3 : ℝ) < 3)
      (ae_mem_Icc_uniformIntervalMeasure (-3) 3)
      (fun ϑ ↦ convexOn_sqLoss (-3) 3 (ϑ : ℝ))
      (fun ϑ z _ ↦ sqLoss_nonneg (ϑ : ℝ) z)
      (fun ϑ ↦ (measurable_id.sub measurable_const).pow_const 2)
      hbdd_a hbdd_b section4_ucp_bound (by norm_num) (by norm_num) hn_ge⟩

end Section4SquaredError

section UniformConsistencyErratumWitness

private lemma integral_id_uniformIntervalMeasure_zero_fifth :
    ∫ y, y ∂(uniformIntervalMeasure 0 (1 / 5)) = 1 / 10 := by
  have h_eq : (∫ y, y ∂(uniformIntervalMeasure 0 (1 / 5))) =
      (1 / 5 - 0)⁻¹ * ∫ y in (0 : ℝ)..(1 / 5), y := by
    rw [uniformIntervalMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rfl
  rw [h_eq, integral_id]
  norm_num

/-- **Counterexample to the unadjusted `g(\varepsilon, \alpha)` threshold in
Theorem 3.2 (`manuscript_mfgf_risk.tex:284-289`).**
On `[a, b] = [0, 1]` with `Θ = Unit`, convex nonnegative loss `\ell((), y) = y`, and the
atomless continuous probability distribution `P₀ = uniformIntervalMeasure 0 (1 / 5)` supported on
`[0, 1]`, there exists a valid uniform convergence witness function `g`
(`n \ge g(\varepsilon', \alpha')` implies
`P\{\sup_\vartheta |\risk_n(\vartheta) - \risk(\vartheta)| > \varepsilon'\} < \alpha'` for
all `n \ge 1, \varepsilon' > 0, \alpha' > 0`) together with `\varepsilon = 1 / 9 > 0`,
`\alpha = (1 / 20)^{26} / 2 > 0`, and
`n = 26 \ge \max\{g(\varepsilon, \alpha), 3M / \varepsilon - 1\}` such that
`P\{\sup_\vartheta |\risk_\mu(\vartheta) - \risk(\vartheta)| > \varepsilon\} \ge \alpha`. -/
theorem not_uniform_consistency_at_unadjusted_epsilon :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : NullSingletonClass P)
      (ℓ : Unit → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (n : ℕ) (ε α : ℝ),
      (∀ᵐ z ∂P, z ∈ Icc (0 : ℝ) 1) ∧
      (∀ ϑ : Unit, ConvexOn ℝ (Icc (0 : ℝ) 1) (ℓ ϑ)) ∧
      (∀ (ϑ : Unit) (z : ℝ), z ∈ Icc (0 : ℝ) 1 → 0 ≤ ℓ ϑ z) ∧
      (∀ ϑ : Unit, Measurable (ℓ ϑ)) ∧
      (∀ (m : ℕ) (ε' α' : ℝ), 0 < m → 0 < ε' → 0 < α' → g ε' α' ≤ (m : ℝ) →
        (Measure.pi fun _ : Fin m ↦ P).real
          {y : Fin m → ℝ | ε' < ⨆ ϑ : Unit, |empiricalRisk ℓ y ϑ - trueRisk P ℓ ϑ|} < α') ∧
      0 < n ∧ 0 < ε ∧ 0 < α ∧
      max (g ε α) (3 * boundarySupConst 0 1 ℓ / ε - 1) ≤ (n : ℝ) ∧
      α ≤ (Measure.pi fun _ : Fin n ↦ P).real
        {y : Fin n → ℝ | ε < ⨆ ϑ : Unit, |dhUpperRisk 0 1 ℓ y ϑ - trueRisk P ℓ ϑ|} := by
  let P₀ : Measure ℝ := uniformIntervalMeasure 0 (1 / 5)
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_uniformIntervalMeasure (by norm_num)
  let ℓ : Unit → ℝ → ℝ := fun _ y ↦ y
  let g : ℝ → ℝ → ℝ := fun ε' α' ↦
    if 1 / 9 ≤ ε' then 1 else (Nat.ceil (Real.log (2 / α') / (2 * ε' ^ 2)) : ℝ) + 1
  let n : ℕ := 26
  let ε : ℝ := 1 / 9
  let α : ℝ := (1 / 20 : ℝ) ^ 26 / 2
  have hP₀_supp : ∀ᵐ z ∂P₀, z ∈ Icc (0 : ℝ) 1 :=
    (ae_mem_Icc_uniformIntervalMeasure 0 (1 / 5)).mono fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  have htrue : trueRisk P₀ ℓ () = 1 / 10 := integral_id_uniformIntervalMeasure_zero_fifth
  have hg : ∀ (m : ℕ) (ε' α' : ℝ), 0 < m → 0 < ε' → 0 < α' → g ε' α' ≤ (m : ℝ) →
      (Measure.pi fun _ : Fin m ↦ P₀).real
        {y : Fin m → ℝ | ε' < ⨆ ϑ : Unit, |empiricalRisk ℓ y ϑ - trueRisk P₀ ℓ ϑ|} < α' := by
    intro m ε' α' hm hε' hα' hgm
    let Pm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ P₀
    have hsup_eq : ∀ y : Fin m → ℝ,
        (⨆ ϑ : Unit, |empiricalRisk ℓ y ϑ - trueRisk P₀ ℓ ϑ|) =
          |empiricalRisk ℓ y () - trueRisk P₀ ℓ ()| := fun y ↦ ciSup_unique
    simp_rw [hsup_eq]
    by_cases hε_big : 1 / 9 ≤ ε'
    · have hae_small : ∀ᵐ y ∂Pm, ∀ i : Fin m, y i ∈ Icc (0 : ℝ) (1 / 5) :=
        ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
          ((measurePreserving_eval (fun _ : Fin m ↦ P₀) i).map_eq.symm ▸
            ae_mem_Icc_uniformIntervalMeasure 0 (1 / 5))
      have hae_not :
          ∀ᵐ y ∂Pm, ¬ (ε' < |empiricalRisk ℓ y () - trueRisk P₀ ℓ ()|) := by
        refine hae_small.mono fun y hy ↦ ?_
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hsum_lo : (0 : ℝ) ≤ ∑ i : Fin m, y i := Finset.sum_nonneg fun i _ ↦ (hy i).1
        have hsum_hi : ∑ i : Fin m, y i ≤ (m : ℝ) * (1 / 5) := by
          calc ∑ i : Fin m, y i ≤ ∑ _i : Fin m, (1 / 5 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hy i).2
            _ = (m : ℝ) * (1 / 5) := by simp
        have hemp_lo : 0 ≤ empiricalRisk ℓ y () := by
          rw [empiricalRisk_def]; exact mul_nonneg (by positivity) hsum_lo
        have hemp_hi : empiricalRisk ℓ y () ≤ 1 / 5 := by
          rw [empiricalRisk_def]
          calc (m : ℝ)⁻¹ * ∑ i : Fin m, y i ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (1 / 5)) :=
                mul_le_mul_of_nonneg_left hsum_hi (inv_nonneg.mpr hm_pos.le)
            _ = 1 / 5 := inv_mul_cancel_left₀ hm_ne _
        simp only [not_lt, htrue]
        rw [abs_le]
        constructor <;> linarith
      have h0 : Pm {y : Fin m → ℝ | ε' < |empiricalRisk ℓ y () - trueRisk P₀ ℓ ()|} = 0 := by
        convert ae_iff.mp hae_not using 2
        ext y
        simp
      rw [measureReal_def, h0, ENNReal.toReal_zero]
      exact hα'
    · have hhoef := measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
        hm measurable_id (by norm_num : (0 : ℝ) < 1 / 5)
        (ae_mem_Icc_uniformIntervalMeasure 0 (1 / 5)) hε'.le
      have hsub :
          {y : Fin m → ℝ | ε' < |empiricalRisk ℓ y () - trueRisk P₀ ℓ ()|} ⊆
            {y : Fin m → ℝ | ε' ≤ |empiricalExpectation y id - ∫ z, id z ∂P₀|} := by
        intro y hy
        simp only [Set.mem_ofPred_eq, empiricalRisk_eq_empiricalExpectation, trueRisk_def] at hy ⊢
        exact hy.le
      have hg_val : g ε' α' = (Nat.ceil (Real.log (2 / α') / (2 * ε' ^ 2)) : ℝ) + 1 := by
        simp only [g, hε_big, ↓reduceIte]
      rw [hg_val] at hgm
      have hlog_lt : Real.log (2 / α') / (2 * ε' ^ 2) < (m : ℝ) := by
        have hceil := Nat.le_ceil (Real.log (2 / α') / (2 * ε' ^ 2))
        linarith
      have hmul_lt : Real.log (2 / α') < 2 * (m : ℝ) * ε' ^ 2 := by
        have hden : 0 < 2 * ε' ^ 2 := by positivity
        have h1 := (div_lt_iff₀ hden).mp hlog_lt
        linarith
      have hexp_lt : 2 * Real.exp (-2 * (m : ℝ) * ε' ^ 2) < α' := by
        have h1 : Real.exp (-2 * (m : ℝ) * ε' ^ 2) < Real.exp (-Real.log (2 / α')) :=
          Real.exp_lt_exp.mpr (by linarith)
        rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
        have h2 : 2 * (2 / α')⁻¹ = α' := by field_simp
        linarith
      have hrate : -2 * (m : ℝ) * ε' ^ 2 / (1 / 5 - 0) ^ 2 ≤ -2 * (m : ℝ) * ε' ^ 2 := by
        have hnum : 0 ≤ 2 * (m : ℝ) * ε' ^ 2 := by positivity
        have hdiv : 2 * (m : ℝ) * ε' ^ 2 ≤ 2 * (m : ℝ) * ε' ^ 2 / (1 / 5 - 0) ^ 2 := by
          rw [le_div_iff₀ (by norm_num)]
          linarith
        have hneg : -2 * (m : ℝ) * ε' ^ 2 / (1 / 5 - 0) ^ 2 =
            -(2 * (m : ℝ) * ε' ^ 2 / (1 / 5 - 0) ^ 2) := by ring
        linarith
      calc Pm.real {y : Fin m → ℝ | ε' < |empiricalRisk ℓ y () - trueRisk P₀ ℓ ()|}
          ≤ Pm.real {y : Fin m → ℝ | ε' ≤ |empiricalExpectation y id - ∫ z, id z ∂P₀|} :=
            measureReal_mono hsub
        _ ≤ 2 * Real.exp (-2 * (m : ℝ) * ε' ^ 2 / (1 / 5 - 0) ^ 2) := hhoef
        _ ≤ 2 * Real.exp (-2 * (m : ℝ) * ε' ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) (by norm_num)
        _ < α' := hexp_lt
  have hM_eq : boundarySupConst 0 1 ℓ = 1 := by
    rw [boundarySupConst_def]
    simp [ℓ]
  have hn_ge : max (g ε α) (3 * boundarySupConst 0 1 ℓ / ε - 1) ≤ (n : ℝ) := by
    rw [hM_eq]
    have hg1 : g ε α = 1 := by simp [g, ε]
    rw [hg1]
    dsimp [ε, n]
    norm_num
  let box : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Ioc (19 / 100 : ℝ) (1 / 5)
  have hbox_sub :
      box ⊆ {y : Fin n → ℝ | ε < ⨆ ϑ : Unit, |dhUpperRisk 0 1 ℓ y ϑ - trueRisk P₀ ℓ ϑ|} := by
    intro y hy
    have hyi : ∀ i : Fin n, y i ∈ Ioc (19 / 100 : ℝ) (1 / 5) := fun i ↦ hy i (Set.mem_univ i)
    have hsup : (⨆ ϑ : Unit, |dhUpperRisk 0 1 ℓ y ϑ - trueRisk P₀ ℓ ϑ|) =
        |dhUpperRisk 0 1 ℓ y () - trueRisk P₀ ℓ ()| := ciSup_unique
    change ε < ⨆ ϑ : Unit, |dhUpperRisk 0 1 ℓ y ϑ - trueRisk P₀ ℓ ϑ|
    rw [hsup]
    have hinf_eq :
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ ℓ () ((Fin.cons (0 : ℝ) (Fin.snoc y (1 : ℝ)) : Fin (n + 2) → ℝ) j)) = 0 := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n + 2)))).trans_eq (by simp [ℓ])
      · refine (Finset.le_inf'_iff _ _).mpr fun j _ ↦ ?_
        refine Fin.cases (by simp [ℓ]) (fun k ↦ ?_) j
        refine Fin.lastCases (by simp [ℓ]) (fun i ↦ ?_) k
        simp only [Fin.cons_succ, Fin.snoc_castSucc, ℓ]
        linarith [(hyi i).1]
    have hsum_gt : (26 : ℝ) * (19 / 100) < ∑ i : Fin n, y i := by
      calc (26 : ℝ) * (19 / 100) = ∑ _i : Fin n, (19 / 100 : ℝ) := by simp [n]
        _ < ∑ i : Fin n, y i :=
            Finset.sum_lt_sum (fun i _ ↦ (hyi i).1.le) ⟨0, Finset.mem_univ 0, (hyi 0).1⟩
    have hrisk_gt : (26 * (19 / 100) + 1) / 27 < dhUpperRisk 0 1 ℓ y () := by
      rw [dhUpperRisk_def, empiricalRisk_def, dhBoundaryExcess_def, hinf_eq]
      simp only [ℓ, n, Nat.cast_ofNat]
      have hcancel : (26 : ℝ) * ((26 : ℝ)⁻¹ * ∑ i : Fin 26, y i) = ∑ i : Fin 26, y i :=
        mul_inv_cancel_left₀ (by norm_num) _
      rw [hcancel]
      linarith
    rw [htrue]
    have hdiff_gt : ε < dhUpperRisk 0 1 ℓ y () - 1 / 10 := by
      dsimp [ε]
      linarith
    exact hdiff_gt.trans_le (le_abs_self _)
  have hbox_meas :
      (Measure.pi fun _ : Fin n ↦ P₀).real box = (1 / 20 : ℝ) ^ 26 := by
    rw [measureReal_def, Measure.pi_pi]
    have hcoord :
        ∀ i : Fin n, P₀ (Ioc (19 / 100 : ℝ) (1 / 5)) = ENNReal.ofReal (1 / 20) := fun _ ↦ by
      have hreal := uniformIntervalMeasure_real_Ioc (by norm_num : (0 : ℝ) < 1 / 5)
        (by norm_num : (19 / 100 : ℝ) ≤ 1 / 5)
        (fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩)
      have hfin : P₀ (Ioc (19 / 100 : ℝ) (1 / 5)) ≠ ⊤ := measure_ne_top P₀ _
      rw [measureReal_def] at hreal
      have hof := congrArg ENNReal.ofReal hreal
      rw [ENNReal.ofReal_toReal hfin] at hof
      refine hof.trans ?_
      norm_num
    rw [Finset.prod_congr rfl fun i _ ↦ hcoord i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  refine ⟨P₀, hP₀_prob, inferInstance, ℓ, g, n, ε, α, hP₀_supp,
    fun _ ↦ convexOn_linear_Icc, fun _ z hz ↦ hz.1, fun _ ↦ measurable_id,
    hg, by norm_num, by norm_num, by dsimp [α]; norm_num, hn_ge, ?_⟩
  · have hα_le : α ≤ (Measure.pi fun _ : Fin n ↦ P₀).real box := by
      rw [hbox_meas]
      dsimp [α]
      norm_num
    exact hα_le.trans (measureReal_mono hbox_sub)
where
  convexOn_linear_Icc : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun y : ℝ ↦ y) :=
    ⟨convex_Icc 0 1, fun x _ y _ c d _ _ _ ↦ by simp [smul_eq_mul]⟩

end UniformConsistencyErratumWitness

end Papers.arxiv_2405_10458

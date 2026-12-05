module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04179.CondMarginal
public import Papers.arxiv_2406_04179.RademacherCLT

/-!
# Optimality of the Multi-Spin Partition Function Zero-Free Region

Formalization of Section 4 of Alexander Barvinok, *On the zeros of partition functions with
multi-spin interactions* (`arXiv:2406.04179`, `main.tex`),
establishing the optimality (up to an absolute constant factor) of the zero-free radius
`1 / (3 * c * √(r - 1))` in both the interaction arity `r` and coordinate multiplicity `c`.

## Main declarations

* **Canonical `{-1, 1}` spin space**: `Papers.arxiv_2406_04179.SpinSign`,
  `Papers.arxiv_2406_04179.card_spinSign`,
  `Papers.arxiv_2406_04179.spinSign_eq_neg_one_or_one`,
  `Papers.arxiv_2406_04179.abs_coe_spinSign`,
  `Papers.arxiv_2406_04179.spinSignMeasure`,
  `Papers.arxiv_2406_04179.spinSignMeasure_def`,
  `Papers.arxiv_2406_04179.spinSignMeasure_eq_uniform`,
  `Papers.arxiv_2406_04179.instIsProbabilityMeasureSpinSignMeasure`,
  `Papers.arxiv_2406_04179.integral_spinSignMeasure`,
  `Papers.arxiv_2406_04179.measurePreserving_coe_spinSignMeasure`,
  `Papers.arxiv_2406_04179.measurePreserving_pi_coe_spinSignMeasure`.
* **Equation `(4.1.5)` potential**: `Papers.arxiv_2406_04179.multiSpinOptPotential`,
  `Papers.arxiv_2406_04179.multiSpinOptPotential_def`,
  `Papers.arxiv_2406_04179.measurable_multiSpinOptPotential`,
  `Papers.arxiv_2406_04179.multiSpinOptPotential_isHammingOneLipschitz`,
  `Papers.arxiv_2406_04179.multiSpinOptPotential_dependsOnCoords`,
  `Papers.arxiv_2406_04179.integral_exp_multiSpinOptPotential_eq`.
* **Section `(4.1)` optimality in `r`**:
  `Papers.arxiv_2406_04179.exists_hamming_oneLipschitz_partition_zero`,
  `Papers.arxiv_2406_04179.exists_hamming_oneLipschitz_partition_zero_sub_one`.
* **Section `(4.2)` cloning & joint optimality in `(r, c)`**:
  `Papers.arxiv_2406_04179.clonePotential`,
  `Papers.arxiv_2406_04179.clonePotential_def`,
  `Papers.arxiv_2406_04179.clonePotential_apply`,
  `Papers.arxiv_2406_04179.sum_clonePotential`,
  `Papers.arxiv_2406_04179.integral_exp_sum_clonePotential`,
  `Papers.arxiv_2406_04179.exists_multiSpin_partition_zero_optimal_rc`,
  `Papers.arxiv_2406_04179.exists_multiSpin_partition_zero_optimal_rc_sub_one`.

## Source correspondence

Corresponds to `main.tex`, lines 368–431:
* **Section `(4.1)` spin space `X = {-1, 1}^n`** (lines 374–378 & 405–408):
  `SpinSign`, `spinSignMeasure`, `spinSignMeasure_eq_uniform`,
  `measurePreserving_coe_spinSignMeasure`, `measurePreserving_pi_coe_spinSignMeasure`.
* **Equation `(4.1.5)`** (lines 405–409): `multiSpinOptPotential`,
  `multiSpinOptPotential_isHammingOneLipschitz`, `integral_exp_multiSpinOptPotential_eq`.
* **Section `(4.1)` optimality in `r`** (lines 374–420):
  `exists_hamming_oneLipschitz_partition_zero`,
  `exists_hamming_oneLipschitz_partition_zero_sub_one`.
* **Section `(4.2)` & Equation `(4.2.1)` cloning and joint optimality in `(r, c)`**
  (lines 422–431): `clonePotential`, `sum_clonePotential`, `integral_exp_sum_clonePotential`,
  `exists_multiSpin_partition_zero_optimal_rc`,
  `exists_multiSpin_partition_zero_optimal_rc_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter MeasureTheory Real
open scoped ENNReal NNReal

/-! ### 1. Canonical Two-Point Spin Space `SpinSign` and Uniform Spin Measure -/

section SpinSign

/-- Canonical two-point spin alphabet representing `{-1, 1} ⊆ ℝ`. -/
abbrev SpinSign : Type := ↥({(-1 : ℝ), 1} : Finset ℝ)

/-- The cardinality of `SpinSign` is `2`. -/
theorem card_spinSign : Fintype.card SpinSign = 2 := by
  rw [Fintype.card_coe, Finset.card_pair (by norm_num)]

/-- Every spin `x : SpinSign` coerces to `-1` or `1` in `ℝ`. -/
theorem spinSign_eq_neg_one_or_one (x : SpinSign) : (x : ℝ) = -1 ∨ (x : ℝ) = 1 := by
  have hx := x.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx

/-- Every spin `x : SpinSign` has real absolute value `1`. -/
theorem abs_coe_spinSign (x : SpinSign) : |(x : ℝ)| = 1 := by
  rcases spinSign_eq_neg_one_or_one x with h | h <;> simp [h]

/-- Uniform probability measure on `SpinSign`, assigning mass `1 / 2` to `-1` and `1`. -/
noncomputable def spinSignMeasure : Measure SpinSign :=
  (1 / 2 : ℝ≥0) • Measure.dirac ⟨-1, by simp⟩ + (1 / 2 : ℝ≥0) • Measure.dirac ⟨1, by simp⟩

/-- Unconditional defining equation for `spinSignMeasure`. -/
theorem spinSignMeasure_def :
    spinSignMeasure =
      (1 / 2 : ℝ≥0) • Measure.dirac (⟨-1, by simp⟩ : SpinSign) +
        (1 / 2 : ℝ≥0) • Measure.dirac (⟨1, by simp⟩ : SpinSign) := by
  rfl

/-- `spinSignMeasure` equals the uniform probability measure
`(Fintype.card SpinSign : ℝ≥0∞)⁻¹ • Measure.count`. -/
theorem spinSignMeasure_eq_uniform :
    spinSignMeasure = (Fintype.card SpinSign : ℝ≥0∞)⁻¹ • Measure.count := by
  rw [Measure.ext_iff_singleton]
  intro x
  have hneg : (⟨-1, by simp⟩ : SpinSign) ≠ (⟨1, by simp⟩ : SpinSign) := by
    intro h
    have hval : (-1 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at hval
  simp only [spinSignMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), Measure.count_singleton, card_spinSign,
    Nat.cast_ofNat, smul_eq_mul, mul_one]
  rcases spinSign_eq_neg_one_or_one x with hx | hx
  · have hx1 : x = ⟨-1, by simp⟩ := Subtype.ext hx
    subst hx1
    simp [hneg.symm, ENNReal.coe_ofNat]
  · have hx2 : x = ⟨1, by simp⟩ := Subtype.ext hx
    subst hx2
    simp [hneg, ENNReal.coe_ofNat]

/-- `spinSignMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSpinSignMeasure : IsProbabilityMeasure spinSignMeasure := by
  refine ⟨?_⟩
  rw [spinSignMeasure_def]
  simp only [add_apply, smul_apply, measure_univ]
  rw [← add_smul, show (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 by norm_num, one_smul]

/-- Integration against `spinSignMeasure` averages the values at `-1` and `1`. -/
theorem integral_spinSignMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : SpinSign → E) :
    ∫ x, f x ∂spinSignMeasure =
      (1 / 2 : ℝ) • f ⟨-1, by simp⟩ + (1 / 2 : ℝ) • f ⟨1, by simp⟩ := by
  have hint1 : Integrable f (((1 / 2 : ℝ≥0) • Measure.dirac (⟨-1, by simp⟩ : SpinSign))) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hint2 : Integrable f (((1 / 2 : ℝ≥0) • Measure.dirac (⟨1, by simp⟩ : SpinSign))) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [spinSignMeasure_def, integral_add_measure hint1 hint2, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]

/-- The coercion `SpinSign → ℝ` preserves `spinSignMeasure` into
`TauCeti.Probability.rademacherMeasure`. -/
theorem measurePreserving_coe_spinSignMeasure :
    MeasurePreserving (fun x : SpinSign ↦ (x : ℝ)) spinSignMeasure
      TauCeti.Probability.rademacherMeasure := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [spinSignMeasure_def, TauCeti.Probability.rademacherMeasure_eq,
    Measure.map_add _ _ measurable_subtype_coe,
    Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    Measure.map_dirac' measurable_subtype_coe,
    Measure.map_dirac' measurable_subtype_coe]

/-- The coordinatewise coercion `(Fin n → SpinSign) → (Fin n → ℝ)` preserves the product
`spinSignMeasure` into the product `TauCeti.Probability.rademacherMeasure`. -/
theorem measurePreserving_pi_coe_spinSignMeasure (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → SpinSign) (i : Fin n) ↦ (x i : ℝ))
      (Measure.pi fun _ : Fin n ↦ spinSignMeasure)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
  measurePreserving_pi (fun _ : Fin n ↦ spinSignMeasure)
    (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
    fun _ ↦ measurePreserving_coe_spinSignMeasure

end SpinSign

/-! ### 2. Equation `(4.1.5)` Scaled Truncated Potential -/

section Potential

/-- Scaled truncated piecewise-linear potential on `Fin n → SpinSign`:
`(√n / (2 * max ‖u‖ ‖v‖)) • radialProjBall L (piecewiseLinearPhase u v ((√n)⁻¹ * ∑ i, x i))`. -/
noncomputable def multiSpinOptPotential (u v : ℂ) (L : ℝ) (n : ℕ)
    (x : Fin n → SpinSign) : ℂ :=
  ((Real.sqrt n / (2 * max ‖u‖ ‖v‖)) : ℝ) •
    radialProjBall L
      (piecewiseLinearPhase u v ((Real.sqrt n)⁻¹ * ∑ i : Fin n, (x i : ℝ)))

/-- Unconditional defining equation for `multiSpinOptPotential`. -/
theorem multiSpinOptPotential_def (u v : ℂ) (L : ℝ) (n : ℕ) (x : Fin n → SpinSign) :
    multiSpinOptPotential u v L n x =
      ((Real.sqrt n / (2 * max ‖u‖ ‖v‖)) : ℝ) •
        radialProjBall L
          (piecewiseLinearPhase u v ((Real.sqrt n)⁻¹ * ∑ i : Fin n, (x i : ℝ))) := by
  rfl

/-- `multiSpinOptPotential u v L n` is measurable for all `u, v, L, n`. -/
theorem measurable_multiSpinOptPotential (u v : ℂ) (L : ℝ) (n : ℕ) :
    Measurable (multiSpinOptPotential u v L n) := by
  have hfun : multiSpinOptPotential u v L n = fun x : Fin n → SpinSign ↦
      ((Real.sqrt n / (2 * max ‖u‖ ‖v‖)) : ℝ) •
        radialProjBall L
          (piecewiseLinearPhase u v ((Real.sqrt n)⁻¹ * ∑ i : Fin n, (x i : ℝ))) :=
    funext (multiSpinOptPotential_def u v L n)
  rw [hfun]
  have hsum : Measurable (fun x : Fin n → SpinSign ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, (x i : ℝ)) :=
    measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ measurable_subtype_coe.comp (measurable_pi_apply i))
  exact ((measurable_radialProjBall L).comp
    ((continuous_piecewiseLinearPhase u v).measurable.comp hsum)).const_smul
    (Real.sqrt n / (2 * max ‖u‖ ‖v‖))

/-- For `0 < max ‖u‖ ‖v‖` and `0 ≤ L`, `multiSpinOptPotential u v L n` is `1`-Lipschitz in the
Hamming metric on `Fin n → SpinSign`. -/
theorem multiSpinOptPotential_isHammingOneLipschitz {u v : ℂ} (hτ : 0 < max ‖u‖ ‖v‖)
    {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    IsHammingOneLipschitz (multiSpinOptPotential u v L n) := by
  rw [isHammingOneLipschitz_iff]
  intro x y j₀ hxy
  let τ : ℝ := max ‖u‖ ‖v‖
  let sx : ℝ := (Real.sqrt n)⁻¹ * ∑ i : Fin n, (x i : ℝ)
  let sy : ℝ := (Real.sqrt n)⁻¹ * ∑ i : Fin n, (y i : ℝ)
  have hscale : 0 ≤ Real.sqrt n / (2 * τ) := by positivity
  have hsum_diff : ∑ i : Fin n, ((x i : ℝ) - (y i : ℝ)) = (x j₀ : ℝ) - (y j₀ : ℝ) := by
    refine Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀) fun i _ hij ↦ ?_
    simp [hxy i hij]
  have hs_diff : |sx - sy| ≤ (Real.sqrt n)⁻¹ * 2 := by
    have hdiff_eq : sx - sy = (Real.sqrt n)⁻¹ * ((x j₀ : ℝ) - (y j₀ : ℝ)) := by
      dsimp [sx, sy]
      rw [← mul_sub, ← Finset.sum_sub_distrib, hsum_diff]
    have htwo : |(x j₀ : ℝ) - (y j₀ : ℝ)| ≤ 2 := by
      calc
        |(x j₀ : ℝ) - (y j₀ : ℝ)| ≤ |(x j₀ : ℝ)| + |(y j₀ : ℝ)| := abs_sub _ _
        _ = 1 + 1 := by rw [abs_coe_spinSign, abs_coe_spinSign]
        _ = 2 := by norm_num
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left htwo (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc
    ‖multiSpinOptPotential u v L n x - multiSpinOptPotential u v L n y‖
        = (Real.sqrt n / (2 * τ)) *
            ‖radialProjBall L (piecewiseLinearPhase u v sx) -
              radialProjBall L (piecewiseLinearPhase u v sy)‖ := by
          rw [multiSpinOptPotential_def, multiSpinOptPotential_def, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hscale]
    _ ≤ (Real.sqrt n / (2 * τ)) *
          ‖piecewiseLinearPhase u v sx - piecewiseLinearPhase u v sy‖ :=
        mul_le_mul_of_nonneg_left (radialProjBall_lip hL _ _) hscale
    _ ≤ (Real.sqrt n / (2 * τ)) * (τ * |sx - sy|) :=
        mul_le_mul_of_nonneg_left (norm_piecewiseLinearPhase_sub_le u v sx sy) hscale
    _ ≤ (Real.sqrt n / (2 * τ)) * (τ * ((Real.sqrt n)⁻¹ * 2)) := by
        gcongr
    _ ≤ 1 := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hsn : Real.sqrt n ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
          have hτne : τ ≠ 0 := hτ.ne'
          field_simp [hsn, hτne]
          norm_num

/-- `multiSpinOptPotential u v L n` depends only on `Finset.univ`. -/
theorem multiSpinOptPotential_dependsOnCoords (u v : ℂ) (L : ℝ) (n : ℕ) :
    DependsOnCoords Finset.univ (multiSpinOptPotential u v L n) :=
  dependsOnCoords_univ _

/-- Bridges the exponential expectation of `multiSpinOptPotential` under the product
`spinSignMeasure` to the Rademacher product expectation from `RademacherCLT`. -/
theorem integral_exp_multiSpinOptPotential_eq (u v : ℂ) (L : ℝ) (n : ℕ) (μ : ℂ) :
    (∫ x : Fin n → SpinSign,
      Complex.exp (μ * multiSpinOptPotential u v L n x)
        ∂(Measure.pi fun _ : Fin n ↦ spinSignMeasure)) =
      ∫ ω : Fin n → ℝ,
        Complex.exp ((μ * ((Real.sqrt n / (2 * max ‖u‖ ‖v‖) : ℝ) : ℂ)) *
          radialProjBall L (piecewiseLinearPhase u v
            ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i)))
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  let g : (Fin n → ℝ) → ℂ := fun ω ↦
    Complex.exp ((μ * ((Real.sqrt n / (2 * max ‖u‖ ‖v‖) : ℝ) : ℂ)) *
      radialProjBall L (piecewiseLinearPhase u v
        ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i)))
  have hg_meas : Measurable g := by
    have hsum : Measurable (fun ω : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_radialProjBall L).comp
        ((continuous_piecewiseLinearPhase u v).measurable.comp hsum)))
  have hmp := measurePreserving_pi_coe_spinSignMeasure n
  rw [← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable
    hg_meas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp [g]
  rw [multiSpinOptPotential_def, Complex.real_smul]
  ring_nf

end Potential

/-! ### 3. Section `(4.1)`: Optimality in `r` -/

section OptimalityInR

/-- Optimality in `r`: there exists an absolute constant `γ > 0` such that for all sufficiently
large `r ≥ 2`, there is a measurable `1`-Lipschitz function `φ : (Fin r → SpinSign) → ℂ` and
`μ : ℂ` with `‖μ‖ < γ / √r` for which the partition function vanishes. -/
theorem exists_hamming_oneLipschitz_partition_zero :
    ∃ γ > 0, ∀ᶠ r : ℕ in Filter.atTop,
      2 ≤ r ∧
        ∃ (φ : (Fin r → SpinSign) → ℂ) (μ : ℂ),
          Measurable φ ∧
          IsHammingOneLipschitz φ ∧
          DependsOnCoords Finset.univ φ ∧
          (Finset.univ : Finset (Fin r)).card ≤ r ∧
          ‖μ‖ < γ / Real.sqrt r ∧
          ∫ x : Fin r → SpinSign, Complex.exp (μ * φ x)
            ∂(Measure.pi fun _ ↦ spinSignMeasure) = 0 := by
  obtain ⟨u, v, L, hτ, hL, hzero⟩ :=
    exists_rademacher_zero_in_ball (by norm_num : (1 : ℝ) < 2)
  refine ⟨4 * max ‖u‖ ‖v‖, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2, hzero] with r hr2 ⟨z, hz_mem, hz_eq⟩
  refine ⟨hr2, multiSpinOptPotential u v L r,
    ((2 * max ‖u‖ ‖v‖ / Real.sqrt r : ℝ) : ℂ) * z, ?_⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hr2)
  have hsn_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsn_ne : Real.sqrt r ≠ 0 := hsn_pos.ne'
  have hτ_ne : max ‖u‖ ‖v‖ ≠ 0 := hτ.ne'
  have hz_norm : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz_mem
  have hscale_pos : 0 < 2 * max ‖u‖ ‖v‖ / Real.sqrt r := by positivity
  refine ⟨measurable_multiSpinOptPotential u v L r,
    multiSpinOptPotential_isHammingOneLipschitz hτ hL.le r,
    multiSpinOptPotential_dependsOnCoords u v L r, by simp, ?_, ?_⟩
  · calc
      ‖((2 * max ‖u‖ ‖v‖ / Real.sqrt r : ℝ) : ℂ) * z‖
          = (2 * max ‖u‖ ‖v‖ / Real.sqrt r) * ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le]
      _ < (2 * max ‖u‖ ‖v‖ / Real.sqrt r) * 2 :=
            mul_lt_mul_of_pos_left hz_norm hscale_pos
      _ = 4 * max ‖u‖ ‖v‖ / Real.sqrt r := by ring
  · rw [integral_exp_multiSpinOptPotential_eq]
    have hcoeff :
        (((2 * max ‖u‖ ‖v‖ / Real.sqrt r : ℝ) : ℂ) * z) *
            ((Real.sqrt r / (2 * max ‖u‖ ‖v‖) : ℝ) : ℂ) = z := by
      rw [mul_right_comm, ← Complex.ofReal_mul]
      have hreal : (2 * max ‖u‖ ‖v‖ / Real.sqrt r) * (Real.sqrt r / (2 * max ‖u‖ ‖v‖)) = 1 := by
        field_simp [hsn_ne, hτ_ne]
      rw [hreal, Complex.ofReal_one, one_mul]
    rw [show (fun ω : Fin r → ℝ ↦
        Complex.exp (((((2 * max ‖u‖ ‖v‖ / Real.sqrt r : ℝ) : ℂ) * z) *
          ((Real.sqrt r / (2 * max ‖u‖ ‖v‖) : ℝ) : ℂ)) *
          radialProjBall L (piecewiseLinearPhase u v
            ((Real.sqrt r)⁻¹ * ∑ i : Fin r, ω i)))) =
        fun ω : Fin r → ℝ ↦
          Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v
            ((Real.sqrt r)⁻¹ * ∑ i : Fin r, ω i))) by
      simp_rw [hcoeff]]
    exact hz_eq

/-- Optimality corollary matching the `√(r - 1)` denominator: for all sufficiently large `r ≥ 2`,
the partition function vanishes at some `μ` with `‖μ‖ ≤ γ / √(r - 1)`. -/
theorem exists_hamming_oneLipschitz_partition_zero_sub_one :
    ∃ γ > 0, ∀ᶠ r : ℕ in Filter.atTop,
      2 ≤ r ∧
        ∃ (φ : (Fin r → SpinSign) → ℂ) (μ : ℂ),
          Measurable φ ∧
          IsHammingOneLipschitz φ ∧
          DependsOnCoords Finset.univ φ ∧
          (Finset.univ : Finset (Fin r)).card ≤ r ∧
          ‖μ‖ ≤ γ / Real.sqrt ((r : ℝ) - 1) ∧
          ∫ x : Fin r → SpinSign, Complex.exp (μ * φ x)
            ∂(Measure.pi fun _ ↦ spinSignMeasure) = 0 := by
  obtain ⟨γ, hγ, h⟩ := exists_hamming_oneLipschitz_partition_zero
  refine ⟨γ, hγ, h.mono fun r ⟨hr2, φ, μ, hm, hlip, hdep, hcard, hμ, hint⟩ ↦ ?_⟩
  have hr_ge : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hsub_pos : 0 < Real.sqrt ((r : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le : Real.sqrt ((r : ℝ) - 1) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
  refine ⟨hr2, φ, μ, hm, hlip, hdep, hcard, hμ.le.trans ?_, hint⟩
  exact div_le_div_of_nonneg_left hγ.le hsub_pos hsqrt_le

end OptimalityInR

/-! ### 4. Section `(4.2)`: Cloning and Joint Optimality in `(r, c)` -/

section OptimalityInRC

/-- Potential cloning operator: repeats a potential `φ : α → ℂ` across `Fin c`. -/
def clonePotential {α : Type*} (c : ℕ) (φ : α → ℂ) : Fin c → α → ℂ :=
  fun _ ↦ φ

/-- Unconditional defining equation for `clonePotential`. -/
theorem clonePotential_def {α : Type*} (c : ℕ) (φ : α → ℂ) :
    clonePotential c φ = fun _ : Fin c ↦ φ := by
  rfl

@[simp, grind =]
theorem clonePotential_apply {α : Type*} (c : ℕ) (φ : α → ℂ) (i : Fin c) (x : α) :
    clonePotential c φ i x = φ x := by
  rfl

/-- Summing `c` cloned copies of `φ` yields `(c : ℂ) * φ x`. -/
theorem sum_clonePotential {α : Type*} (c : ℕ) (φ : α → ℂ) (x : α) :
    (∑ i : Fin c, clonePotential c φ i x) = (c : ℂ) * φ x := by
  simp

/-- Partition-function scaling identity for `c` cloned copies:
`∫ x, exp (μ * ∑ i, clonePotential c φ i x) ∂ν = ∫ x, exp ((c * μ) * φ x) ∂ν`. -/
theorem integral_exp_sum_clonePotential {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (c : ℕ) (φ : α → ℂ) (μ : ℂ) :
    (∫ x : α, Complex.exp (μ * ∑ i : Fin c, clonePotential c φ i x) ∂ν) =
      ∫ x : α, Complex.exp (((c : ℂ) * μ) * φ x) ∂ν := by
  congr 1
  ext x
  rw [sum_clonePotential]
  ring_nf

/-- Joint optimality in `(r, c)`: there exists an absolute constant `γ > 0` such that for all
sufficiently large `r ≥ 2` and every `c ≥ 1`, there exist `c` measurable `1`-Lipschitz potentials
`φ : Fin c → (Fin r → SpinSign) → ℂ` with coordinate supports `J` of size `≤ r`, each coordinate
appearing in `≤ c` supports, and `μ : ℂ` with `‖μ‖ < γ / (c * √r)` at which the partition
function vanishes. -/
theorem exists_multiSpin_partition_zero_optimal_rc :
    ∃ γ > 0, ∀ᶠ r : ℕ in Filter.atTop,
      2 ≤ r ∧
        ∀ (c : ℕ), 1 ≤ c →
          ∃ (φ : Fin c → (Fin r → SpinSign) → ℂ) (J : Fin c → Finset (Fin r)) (μ : ℂ),
            (∀ i, Measurable (φ i)) ∧
            (∀ i, IsHammingOneLipschitz (φ i)) ∧
            (∀ i, DependsOnCoords (J i) (φ i)) ∧
            (∀ i, (J i).card ≤ r) ∧
            (∀ j : Fin r, (Finset.univ.filter fun i : Fin c ↦ j ∈ J i).card ≤ c) ∧
            ‖μ‖ < γ / ((c : ℝ) * Real.sqrt r) ∧
            ∫ x : Fin r → SpinSign, Complex.exp (μ * ∑ i : Fin c, φ i x)
              ∂(Measure.pi fun _ ↦ spinSignMeasure) = 0 := by
  obtain ⟨γ, hγ, h⟩ := exists_hamming_oneLipschitz_partition_zero
  refine ⟨γ, hγ, h.mono fun r ⟨hr2, φ₀, μ₀, hm, hlip, hdep, hcard, hμ₀, hint⟩ ↦ ⟨hr2, ?_⟩⟩
  intro c hc
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hc)
  have hc_c_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  refine ⟨clonePotential c φ₀, fun _ ↦ Finset.univ, μ₀ / (c : ℂ),
    fun _ ↦ hm, fun _ ↦ hlip, fun _ ↦ hdep, fun _ ↦ hcard, fun _ ↦ ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · calc
      ‖μ₀ / (c : ℂ)‖ = ‖μ₀‖ / (c : ℝ) := by
        rw [norm_div, Complex.norm_natCast]
      _ < (γ / Real.sqrt r) / (c : ℝ) := div_lt_div_of_pos_right hμ₀ hc_pos
      _ = γ / ((c : ℝ) * Real.sqrt r) := by rw [div_div, mul_comm]
  · rw [integral_exp_sum_clonePotential, mul_div_cancel₀ _ hc_c_ne]
    exact hint

/-- Joint optimality corollary with the `1 / (c * √(r - 1))` denominator: for all sufficiently
large `r ≥ 2` and every `c ≥ 1`, the cloned partition function vanishes at some `μ` with
`‖μ‖ ≤ γ / (c * √(r - 1))`. -/
theorem exists_multiSpin_partition_zero_optimal_rc_sub_one :
    ∃ γ > 0, ∀ᶠ r : ℕ in Filter.atTop,
      2 ≤ r ∧
        ∀ (c : ℕ), 1 ≤ c →
          ∃ (φ : Fin c → (Fin r → SpinSign) → ℂ) (J : Fin c → Finset (Fin r)) (μ : ℂ),
            (∀ i, Measurable (φ i)) ∧
            (∀ i, IsHammingOneLipschitz (φ i)) ∧
            (∀ i, DependsOnCoords (J i) (φ i)) ∧
            (∀ i, (J i).card ≤ r) ∧
            (∀ j : Fin r, (Finset.univ.filter fun i : Fin c ↦ j ∈ J i).card ≤ c) ∧
            ‖μ‖ ≤ γ / ((c : ℝ) * Real.sqrt ((r : ℝ) - 1)) ∧
            ∫ x : Fin r → SpinSign, Complex.exp (μ * ∑ i : Fin c, φ i x)
              ∂(Measure.pi fun _ ↦ spinSignMeasure) = 0 := by
  obtain ⟨γ, hγ, h⟩ := exists_multiSpin_partition_zero_optimal_rc
  refine ⟨γ, hγ, h.mono fun r ⟨hr2, hrc⟩ ↦ ⟨hr2, fun c hc ↦ ?_⟩⟩
  obtain ⟨φ, J, μ, hm, hlip, hdep, hcardJ, hdeg, hμ, hint⟩ := hrc c hc
  have hr_ge : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hc)
  have hsub_pos : 0 < (c : ℝ) * Real.sqrt ((r : ℝ) - 1) :=
    mul_pos hc_pos (Real.sqrt_pos.mpr (by linarith))
  have hmul_le : (c : ℝ) * Real.sqrt ((r : ℝ) - 1) ≤ (c : ℝ) * Real.sqrt r :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hc_pos.le
  refine ⟨φ, J, μ, hm, hlip, hdep, hcardJ, hdeg, hμ.le.trans ?_, hint⟩
  exact div_le_div_of_nonneg_left hγ.le hsub_pos hmul_le

end OptimalityInRC

end Papers.arxiv_2406_04179

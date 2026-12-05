module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Leconte, "Boolean Logic as an Error
   feedback mechanism", arXiv:2401.16418, https://arxiv.org/abs/2401.16418. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16418.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Logic Error-Feedback Optimizer: Error Bounds (Lemmas 3.1 and 3.2)

Formalization of Lemma 3.1 (`lem:boundederror`, `main.tex:293-326`) and Lemma 3.2
(`lem:boundedht`, `main.tex:331-359`) from Louis Leconte,
*Boolean Logic as an Error feedback mechanism* (`arXiv:2401.16418`), together with the
conditional-expectation inner-product helper and the coordinatewise quantization-variance /
error-feedback trade-off inequality used in Theorem 3.1.

## Main results

- `Papers.arxiv_2401_16418.norm_add_sq_le_young`: Young's inequality for squared norms.
- `Papers.arxiv_2401_16418.error_second_moment_le`: **Lemma 3.1** (`lem:boundederror`,
  `main.tex:295`), proving `∫ ‖e_t‖^2 ∂μ ≤ (2 * δ * (1 + δ) / (1 - δ)^2) * η^2 * σ^2`.
- `Papers.arxiv_2401_16418.integral_inner_eq_of_condExp_eq`: inner-product tower identity
  `∫ ⟪v, X⟫ ∂μ = ∫ ⟪v, Y⟫ ∂μ` when `v` is `m`-strongly measurable and `μ[X | m] =ᵐ[μ] Y`.
- `Papers.arxiv_2401_16418.quantError_second_moment_le`: **Lemma 3.2** (`lem:boundedht`,
  `main.tex:333`), proving `∫ ‖h_t‖^2 ∂μ ≤ η * d * κ`.
- `Papers.arxiv_2401_16418.quantError_add_error_le_dim`: exact trade-off inequality
  `∫ ‖h_t‖^2 ∂μ + (∫ ‖e_{t+1}‖^2 ∂μ) / (η * κ)^2 ≤ d`.
-/

public section

namespace Papers.arxiv_2401_16418

open MeasureTheory
open scoped RealInnerProductSpace

/-- Young's inequality for squared norms (`main.tex:311-314`):
for any `β > 0`, `‖x + y‖^2 ≤ (1 + β) ‖x‖^2 + (1 + 1 / β) ‖y‖^2`. -/
theorem norm_add_sq_le_young {E : Type*} [SeminormedAddCommGroup E] (x y : E) {β : ℝ}
    (hβ : 0 < β) :
    ‖x + y‖ ^ 2 ≤ (1 + β) * ‖x‖ ^ 2 + (1 + 1 / β) * ‖y‖ ^ 2 := by
  have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]
  have hdiff : 0 ≤ (β * ‖x‖ - ‖y‖) ^ 2 / β := div_nonneg (sq_nonneg _) hβ.le
  have hid : (1 + β) * ‖x‖ ^ 2 + (1 + 1 / β) * ‖y‖ ^ 2 - (‖x‖ + ‖y‖) ^ 2 =
      (β * ‖x‖ - ‖y‖) ^ 2 / β := by
    field_simp
    ring
  linarith

/-! ### Lemma 3.1: Residual Error Bound (`lem:boundederror`, `main.tex:293-326`) -/

section Lemma31

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {w e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {η σ δ : ℝ}

/-- Square-integrability of the residual error sequence `e_t` propagated inductively from `e_0 = 0`,
Assumption A.3 (`hg_int`), and Assumption A.4 (`hA4`). -/
theorem integrable_error_norm_sq
    (hδ₀ : 0 ≤ δ)
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate Q₁ η e g w t ω)
    (he_meas : ∀ t, AEStronglyMeasurable (e t) μ)
    (hg_int : ∀ t, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ)
    (hA4 : ∀ t, ∀ᵐ ω ∂μ,
      ‖quantizedUpdate Q₁ η e g w t ω - accumulator η e g t ω‖ ^ 2 ≤
        δ * ‖accumulator η e g t ω‖ ^ 2) :
    ∀ t : ℕ, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) μ := by
  intro t
  induction t with
  | zero =>
    have h0 : (fun ω ↦ ‖e 0 ω‖ ^ 2) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [he₀] with ω hω
      simp [hω]
    exact (integrable_zero Ω ℝ μ).congr h0.symm
  | succ t ih =>
    have hdom : Integrable (fun ω ↦ δ * (2 * ‖e t ω‖ ^ 2 + 2 * η ^ 2 * ‖g t ω‖ ^ 2)) μ :=
      ((ih.const_mul 2).add ((hg_int t).const_mul (2 * η ^ 2))).const_mul δ
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖e (t + 1) ω‖ ^ 2) μ :=
      (he_meas (t + 1)).norm.pow 2
    refine hdom.mono' hmeas ?_
    filter_upwards [he_step t, hA4 t] with ω hstep hcomp
    rw [Real.norm_of_nonneg (sq_nonneg _), hstep, ← norm_neg, neg_sub]
    have hy : ‖accumulator η e g t ω‖ ^ 2 ≤ 2 * ‖e t ω‖ ^ 2 + 2 * η ^ 2 * ‖g t ω‖ ^ 2 := by
      rw [accumulator_eq, add_comm]
      have h1 := norm_add_sq_le_young (e t ω) (η • g t ω) (β := 1) one_pos
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
      linarith
    exact hcomp.trans (mul_le_mul_of_nonneg_left hy hδ₀)

/-- One-step recurrence for the expected squared residual error (`main.tex:317-318`). -/
theorem error_second_moment_step
    (hδ₀ : 0 ≤ δ)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate Q₁ η e g w t ω)
    (hA3_var : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hA4 : ∀ t, ∀ᵐ ω ∂μ,
      ‖quantizedUpdate Q₁ η e g w t ω - accumulator η e g t ω‖ ^ 2 ≤
        δ * ‖accumulator η e g t ω‖ ^ 2)
    (hg_int : ∀ t, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ)
    {t : ℕ} (het_int : Integrable (fun ω ↦ ‖e t ω‖ ^ 2) μ)
    (he_next_int : Integrable (fun ω ↦ ‖e (t + 1) ω‖ ^ 2) μ)
    {β : ℝ} (hβ : 0 < β) :
    ∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ ≤
      δ * (1 + β) * (∫ ω, ‖e t ω‖ ^ 2 ∂μ) + δ * (1 + 1 / β) * η ^ 2 * σ ^ 2 := by
  have hpoint : ∀ᵐ ω ∂μ,
      ‖e (t + 1) ω‖ ^ 2 ≤
        δ * (1 + β) * ‖e t ω‖ ^ 2 + δ * (1 + 1 / β) * η ^ 2 * ‖g t ω‖ ^ 2 := by
    filter_upwards [he_step t, hA4 t] with ω hstep hcomp
    rw [hstep, ← norm_neg, neg_sub]
    have hy : ‖accumulator η e g t ω‖ ^ 2 ≤
        (1 + β) * ‖e t ω‖ ^ 2 + (1 + 1 / β) * η ^ 2 * ‖g t ω‖ ^ 2 := by
      rw [accumulator_eq, add_comm]
      have h1 := norm_add_sq_le_young (e t ω) (η • g t ω) hβ
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hy hδ₀
    linarith
  have hrhs_int : Integrable
      (fun ω ↦ δ * (1 + β) * ‖e t ω‖ ^ 2 + δ * (1 + 1 / β) * η ^ 2 * ‖g t ω‖ ^ 2) μ :=
    (het_int.const_mul _).add ((hg_int t).const_mul _)
  calc
    ∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ
      ≤ ∫ ω, (δ * (1 + β) * ‖e t ω‖ ^ 2 + δ * (1 + 1 / β) * η ^ 2 * ‖g t ω‖ ^ 2) ∂μ :=
        integral_mono_ae he_next_int hrhs_int hpoint
    _ = δ * (1 + β) * (∫ ω, ‖e t ω‖ ^ 2 ∂μ) +
          δ * (1 + 1 / β) * η ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂μ) := by
        rw [integral_add (het_int.const_mul _) ((hg_int t).const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ δ * (1 + β) * (∫ ω, ‖e t ω‖ ^ 2 ∂μ) + δ * (1 + 1 / β) * η ^ 2 * σ ^ 2 := by
        have hcoeff : 0 ≤ δ * (1 + 1 / β) * η ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_left (hA3_var t) hcoeff]

/-- **Lemma 3.1** (`lem:boundederror`, `main.tex:293-326`):
Under Assumption A.3 (bounded stochastic gradient second moment `σ^2`) and Assumption A.4
(compressor contraction factor `δ ∈ [0, 1)` along the iterates), with initialization `e_0 = 0`,
the residual error satisfies
`𝔼[‖e_t‖^2] ≤ (2 * δ * (1 + δ) / (1 - δ)^2) * η^2 * σ^2` for all `t : ℕ`. -/
theorem error_second_moment_le
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate Q₁ η e g w t ω)
    (he_meas : ∀ t, AEStronglyMeasurable (e t) μ)
    (hg_int : ∀ t, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ)
    (hA3_var : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hA4 : ∀ t, ∀ᵐ ω ∂μ,
      ‖quantizedUpdate Q₁ η e g w t ω - accumulator η e g t ω‖ ^ 2 ≤
        δ * ‖accumulator η e g t ω‖ ^ 2)
    (t : ℕ) :
    ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤ (2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2 := by
  have he_int := integrable_error_norm_sq hδ₀ he₀ he_step he_meas hg_int hA4
  rcases hδ₀.eq_or_lt with rfl | hδ_pos
  · cases t with
    | zero =>
      have h0 : (fun ω ↦ ‖e 0 ω‖ ^ 2) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [he₀] with ω hω
        simp [hω]
      rw [integral_congr_ae h0, integral_zero]
      simp
    | succ t =>
      have h0 : (fun ω ↦ ‖e (t + 1) ω‖ ^ 2) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [he_step t, hA4 t] with ω hstep hcomp
        have hle : ‖e (t + 1) ω‖ ^ 2 ≤ 0 := by
          rw [hstep, ← norm_neg, neg_sub]
          simpa using hcomp
        exact le_antisymm hle (sq_nonneg _)
      rw [integral_congr_ae h0, integral_zero]
      simp
  · set C : ℝ := (2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2
    have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ₁
    have hβ : 0 < (1 - δ) / (2 * δ) := div_pos h1mδ (by linarith)
    induction t with
    | zero =>
      have h0 : (fun ω ↦ ‖e 0 ω‖ ^ 2) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [he₀] with ω hω
        simp [hω]
      rw [integral_congr_ae h0, integral_zero]
      dsimp only [C]
      positivity
    | succ t ih =>
      have hstep := error_second_moment_step hδ_pos.le he_step hA3_var hA4 hg_int
        (he_int t) (he_int (t + 1)) hβ
      have hcoeff : 0 ≤ δ * (1 + (1 - δ) / (2 * δ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left ih hcoeff
      have hid : δ * (1 + (1 - δ) / (2 * δ)) * C +
          δ * (1 + 1 / ((1 - δ) / (2 * δ))) * η ^ 2 * σ ^ 2 = C := by
        dsimp only [C]
        have hδne : δ ≠ 0 := hδ_pos.ne'
        have h1ne : 1 - δ ≠ 0 := h1mδ.ne'
        field_simp
        ring
      linarith

end Lemma31

/-! ### Conditional-Expectation Inner-Product Helper -/

/-- If `v` is `m`-strongly measurable and a.e. norm-bounded, and `X, Y` are a.e. strongly
measurable and a.e. norm-bounded with `μ[X | m] =ᵐ[μ] Y`, then
`∫ ⟪v, X⟫ ∂μ = ∫ ⟪v, Y⟫ ∂μ`. -/
theorem integral_inner_eq_of_condExp_eq {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m0)
    {v X Y : Ω → EuclideanSpace ℝ (Fin d)} {Mv MX MY : ℝ}
    (hv_meas : StronglyMeasurable[m] v) (hv_bdd : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ Mv)
    (hX_meas : AEStronglyMeasurable X μ) (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ MX)
    (hY_meas : AEStronglyMeasurable Y μ) (hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ MY)
    (hce : μ[X | m] =ᵐ[μ] Y) :
    ∫ ω, ⟪v ω, X ω⟫ ∂μ = ∫ ω, ⟪v ω, Y ω⟫ ∂μ := by
  have hv_m0 : AEStronglyMeasurable v μ := (hv_meas.mono hm).aestronglyMeasurable
  have hX_int : Integrable X μ := Integrable.of_bound hX_meas MX hX_bdd
  have hcoord_int_X : ∀ i : Fin d, Integrable (fun ω ↦ v ω i * X ω i) μ := fun i ↦ by
    refine Integrable.of_bound
      (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hv_m0).mul
        ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hX_meas))
      (max Mv 0 * max MX 0) ?_
    filter_upwards [hv_bdd, hX_bdd] with ω h1 h2
    rw [Real.norm_eq_abs, abs_mul]
    have hvi : |v ω i| ≤ max Mv 0 :=
      (PiLp.norm_apply_le (v ω) i).trans (h1.trans (le_max_left _ _))
    have hXi : |X ω i| ≤ max MX 0 :=
      (PiLp.norm_apply_le (X ω) i).trans (h2.trans (le_max_left _ _))
    exact mul_le_mul hvi hXi (abs_nonneg _) (le_max_right _ _)
  have hcoord_int_Y : ∀ i : Fin d, Integrable (fun ω ↦ v ω i * Y ω i) μ := fun i ↦ by
    refine Integrable.of_bound
      (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hv_m0).mul
        ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hY_meas))
      (max Mv 0 * max MY 0) ?_
    filter_upwards [hv_bdd, hY_bdd] with ω h1 h2
    rw [Real.norm_eq_abs, abs_mul]
    have hvi : |v ω i| ≤ max Mv 0 :=
      (PiLp.norm_apply_le (v ω) i).trans (h1.trans (le_max_left _ _))
    have hYi : |Y ω i| ≤ max MY 0 :=
      (PiLp.norm_apply_le (Y ω) i).trans (h2.trans (le_max_left _ _))
    exact mul_le_mul hvi hYi (abs_nonneg _) (le_max_right _ _)
  have hinner_X : (fun ω ↦ ⟪v ω, X ω⟫) = fun ω ↦ ∑ i : Fin d, v ω i * X ω i := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hinner_Y : (fun ω ↦ ⟪v ω, Y ω⟫) = fun ω ↦ ∑ i : Fin d, v ω i * Y ω i := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hinner_X, hinner_Y, integral_finsetSum _ (fun i _ ↦ hcoord_int_X i),
    integral_finsetSum _ (fun i _ ↦ hcoord_int_Y i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv_i : StronglyMeasurable[m] (fun ω ↦ v ω i) :=
    (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hv_meas
  have hXi_int : Integrable (fun ω ↦ X ω i) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp hX_int
  have hce_i : μ[fun ω ↦ X ω i | m] =ᵐ[μ] fun ω ↦ Y ω i := by
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).comp_condExp_comm hX_int (m := m)
    filter_upwards [hcomm, hce] with ω hω1 hω2
    have h1 : (μ[X | m] ω) i = μ[fun ω ↦ X ω i | m] ω := hω1
    rw [← h1, hω2]
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ) hv_i (hcoord_int_X i) hXi_int
  calc
    ∫ ω, v ω i * X ω i ∂μ
      = ∫ ω, μ[fun ω ↦ v ω i * X ω i | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, v ω i * μ[fun ω ↦ X ω i | m] ω ∂μ := integral_congr_ae hpull
    _ = ∫ ω, v ω i * Y ω i ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hce_i] with ω hω
        rw [hω]

/-! ### Lemma 3.2: Parameter Quantization Error Bound (`lem:boundedht`, `main.tex:331-359`) -/

section Lemma32

variable {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {𝓖 : ℕ → MeasurableSpace Ω} {w e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {η κ : ℝ}

private lemma norm_le_sqrt_dim_of_isBooleanVec {v : EuclideanSpace ℝ (Fin d)}
    (hv : IsBooleanVec v) : ‖v‖ ≤ Real.sqrt d := by
  have h2 : ‖v‖ ^ 2 = (Real.sqrt d) ^ 2 := by
    rw [hv.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg d)]
  nlinarith [norm_nonneg v, Real.sqrt_nonneg d]

omit [IsProbabilityMeasure μ] in
private lemma preQuantWeight_ae_norm_le {t : ℕ}
    (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hw_bool : ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA5 : ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ) :
    ∀ᵐ ω ∂μ, ‖preQuantWeight boolQuantizer η e g w t ω‖ ≤
      Real.sqrt d + Real.sqrt d * (η * κ) := by
  have hηκ : 0 ≤ η * κ := mul_nonneg hη hκ
  filter_upwards [hw_bool, hA5] with ω hwb hm
  have hw_norm : ‖w t ω‖ ≤ Real.sqrt d := norm_le_sqrt_dim_of_isBooleanVec hwb
  have hq_norm : ‖quantizedUpdate boolQuantizer η e g w t ω‖ ≤ Real.sqrt d * (η * κ) := by
    rw [quantizedUpdate_eq]
    exact (norm_boolQuantizer_le hwb).trans (norm_le_sqrt_dim_mul_of_abs_le hηκ hm)
  rw [preQuantWeight_eq]
  exact (norm_sub_le _ _).trans (add_le_add hw_norm hq_norm)

private lemma integrable_preQuantWeight_norm_sq {t : ℕ}
    (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (h𝓖t : 𝓖 t ≤ m0)
    (hw_meas : StronglyMeasurable[𝓖 t] (w t))
    (he_meas : StronglyMeasurable[𝓖 t] (e t))
    (hg_meas : StronglyMeasurable[𝓖 t] (g t))
    (hw_bool : ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA5 : ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ) :
    Integrable (fun ω ↦ ‖preQuantWeight boolQuantizer η e g w t ω‖ ^ 2) μ := by
  have hu_m0 : AEStronglyMeasurable (preQuantWeight boolQuantizer η e g w t) μ :=
    ((stronglyMeasurable_preQuantWeight_bool hw_meas he_meas hg_meas).mono h𝓖t).aestronglyMeasurable
  have hu_bdd := preQuantWeight_ae_norm_le (μ := μ) hη hκ hw_bool hA5
  refine Integrable.of_bound (hu_m0.norm.pow 2) ((Real.sqrt d + Real.sqrt d * (η * κ)) ^ 2) ?_
  filter_upwards [hu_bdd] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (preQuantWeight boolQuantizer η e g w t ω)]

/-- Exact identity for the expected squared quantization error (`main.tex:339-342`):
`𝔼[‖h_t‖^2] = 𝔼[d - ‖u_t‖^2]` for Boolean weights `w_t` and unbiased `Q₀` (Assumption A.6). -/
theorem quantError_second_moment_eq
    (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (h𝓖 : ∀ t, 𝓖 t ≤ m0)
    (hw_meas : ∀ t, StronglyMeasurable[𝓖 t] (w t))
    (he_meas : ∀ t, StronglyMeasurable[𝓖 t] (e t))
    (hg_meas : ∀ t, StronglyMeasurable[𝓖 t] (g t))
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (hA6 : ∀ t, μ[w (t + 1) | 𝓖 t] =ᵐ[μ] preQuantWeight boolQuantizer η e g w t)
    (t : ℕ) :
    ∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ =
      ∫ ω, ((d : ℝ) - ‖preQuantWeight boolQuantizer η e g w t ω‖ ^ 2) ∂μ := by
  set u := preQuantWeight boolQuantizer η e g w t
  have hu_meas : StronglyMeasurable[𝓖 t] u :=
    stronglyMeasurable_preQuantWeight_bool (hw_meas t) (he_meas t) (hg_meas t)
  have hu_m0 : AEStronglyMeasurable u μ := (hu_meas.mono (h𝓖 t)).aestronglyMeasurable
  have hw_next_m0 : AEStronglyMeasurable (w (t + 1)) μ :=
    ((hw_meas (t + 1)).mono (h𝓖 (t + 1))).aestronglyMeasurable
  have hu_bdd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Real.sqrt d + Real.sqrt d * (η * κ) :=
    preQuantWeight_ae_norm_le hη hκ (hw_bool t) (hA5 t)
  have hw_next_bdd : ∀ᵐ ω ∂μ, ‖w (t + 1) ω‖ ≤ Real.sqrt d := by
    filter_upwards [hw_bool (t + 1)] with ω hwb
    exact norm_le_sqrt_dim_of_isBooleanVec hwb
  have hcross : ∫ ω, ⟪u ω, w (t + 1) ω⟫ ∂μ = ∫ ω, ⟪u ω, u ω⟫ ∂μ :=
    integral_inner_eq_of_condExp_eq (h𝓖 t) hu_meas hu_bdd hw_next_m0 hw_next_bdd hu_m0 hu_bdd
      (hA6 t)
  have hinner_self : ∀ ω, ⟪u ω, u ω⟫ = ‖u ω‖ ^ 2 := fun ω ↦ real_inner_self_eq_norm_sq (u ω)
  have hu_sq_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ :=
    integrable_preQuantWeight_norm_sq hη hκ (h𝓖 t) (hw_meas t) (he_meas t) (hg_meas t)
      (hw_bool t) (hA5 t)
  have hcross_int : Integrable (fun ω ↦ ⟪u ω, w (t + 1) ω⟫) μ := by
    refine Integrable.of_bound (hu_m0.inner hw_next_m0)
      ((Real.sqrt d + Real.sqrt d * (η * κ)) * Real.sqrt d) ?_
    filter_upwards [hu_bdd, hw_next_bdd] with ω h1 h2
    have hcs : |⟪u ω, w (t + 1) ω⟫| ≤ ‖u ω‖ * ‖w (t + 1) ω‖ := abs_real_inner_le_norm _ _
    rw [Real.norm_eq_abs]
    exact hcs.trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hexpand : (fun ω ↦ ‖quantError boolQuantizer η e g w t ω‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ((d : ℝ) + ‖u ω‖ ^ 2) - 2 * ⟪u ω, w (t + 1) ω⟫ := by
    filter_upwards [hw_bool (t + 1)] with ω hwb
    rw [quantError_eq, norm_sub_sq_real, hwb.norm_sq_eq, real_inner_comm]
    ring
  have hadd_int : Integrable (fun ω ↦ (d : ℝ) + ‖u ω‖ ^ 2) μ :=
    (integrable_const (d : ℝ)).add hu_sq_int
  have h2cross_int : Integrable (fun ω ↦ 2 * ⟪u ω, w (t + 1) ω⟫) μ := hcross_int.const_mul 2
  rw [integral_congr_ae hexpand, integral_sub hadd_int h2cross_int,
    integral_add (integrable_const (d : ℝ)) hu_sq_int, integral_const_mul, hcross]
  simp only [hinner_self]
  rw [integral_sub (integrable_const (d : ℝ)) hu_sq_int]
  ring

/-- **Lemma 3.2** (`lem:boundedht`, `main.tex:331-359`):
Under Assumption A.5 (bounded accumulator `|m_{t,i}| ≤ η κ`) and Assumption A.6
(unbiased stochastic flipping rule on Boolean weights `w_t ∈ {-1, +1}^d`) with the Boolean
Logic quantizer `boolQuantizer` (`eq:quantizers`, `main.tex:215`), the parameter quantization
error `h_t = w_{t+1} - (w_t - Q₁(m_t, w_t))` satisfies
`𝔼[‖h_t‖^2] ≤ η * d * κ`. -/
theorem quantError_second_moment_le
    (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (h𝓖 : ∀ t, 𝓖 t ≤ m0)
    (hw_meas : ∀ t, StronglyMeasurable[𝓖 t] (w t))
    (he_meas : ∀ t, StronglyMeasurable[𝓖 t] (e t))
    (hg_meas : ∀ t, StronglyMeasurable[𝓖 t] (g t))
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (hA6 : ∀ t, μ[w (t + 1) | 𝓖 t] =ᵐ[μ] preQuantWeight boolQuantizer η e g w t)
    (t : ℕ) :
    ∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ ≤ η * (d : ℝ) * κ := by
  rw [quantError_second_moment_eq hη hκ h𝓖 hw_meas he_meas hg_meas hw_bool hA5 hA6 t]
  set u := preQuantWeight boolQuantizer η e g w t
  have hu_sq_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ :=
    integrable_preQuantWeight_norm_sq hη hκ (h𝓖 t) (hw_meas t) (he_meas t) (hg_meas t)
      (hw_bool t) (hA5 t)
  have hpoint : ∀ᵐ ω ∂μ, (d : ℝ) - ‖u ω‖ ^ 2 ≤ η * (d : ℝ) * κ := by
    filter_upwards [hw_bool t, hA5 t] with ω hwb hm
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (d : ℝ) - ∑ i : Fin d, ‖u ω i‖ ^ 2 =
        ∑ i : Fin d,
          (1 - (w t ω i - boolQuantizerCoord (accumulator η e g t ω i) (w t ω i)) ^ 2) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Real.norm_eq_abs, sq_abs]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (preQuantWeight boolQuantizer η e g w t ω i) ^ 2 = _
      rw [preQuantWeight_eq, PiLp.sub_apply, quantizedUpdate_eq, boolQuantizer_apply]
    rw [hsum]
    calc
      ∑ i : Fin d, (1 - (w t ω i - boolQuantizerCoord (accumulator η e g t ω i) (w t ω i)) ^ 2)
        ≤ ∑ _i : Fin d, (η * κ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (one_sub_preQuant_sq_le_abs (hwb.coord i)).trans (hm i)
      _ = η * (d : ℝ) * κ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc
    ∫ ω, ((d : ℝ) - ‖u ω‖ ^ 2) ∂μ
      ≤ ∫ _ω, (η * (d : ℝ) * κ) ∂μ :=
        integral_mono_ae ((integrable_const _).sub hu_sq_int) (integrable_const _) hpoint
    _ = η * (d : ℝ) * κ := by simp

/-- Expected quantization-variance / error-feedback trade-off for `boolQuantizer`:
`𝔼[‖h_t‖^2] + 𝔼[‖e_{t+1}‖^2] / (η κ)^2 ≤ d`. -/
theorem quantError_add_error_le_dim
    (hη : 0 < η) (hκ : 0 < κ)
    (h𝓖 : ∀ t, 𝓖 t ≤ m0)
    (hw_meas : ∀ t, StronglyMeasurable[𝓖 t] (w t))
    (he_meas : ∀ t, StronglyMeasurable[𝓖 t] (e t))
    (hg_meas : ∀ t, StronglyMeasurable[𝓖 t] (g t))
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (hA6 : ∀ t, μ[w (t + 1) | 𝓖 t] =ᵐ[μ] preQuantWeight boolQuantizer η e g w t)
    (t : ℕ) :
    ∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ +
      (∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ) / (η * κ) ^ 2 ≤ (d : ℝ) := by
  rw [quantError_second_moment_eq hη.le hκ.le h𝓖 hw_meas he_meas hg_meas hw_bool hA5 hA6 t]
  set u := preQuantWeight boolQuantizer η e g w t
  have hηκ : 0 < η * κ := mul_pos hη hκ
  have hu_sq_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ :=
    integrable_preQuantWeight_norm_sq hη.le hκ.le (h𝓖 t) (hw_meas t) (he_meas t) (hg_meas t)
      (hw_bool t) (hA5 t)
  have he_next_m0 : AEStronglyMeasurable (e (t + 1)) μ :=
    ((he_meas (t + 1)).mono (h𝓖 (t + 1))).aestronglyMeasurable
  have he_next_bdd : ∀ᵐ ω ∂μ, ‖e (t + 1) ω‖ ≤ Real.sqrt d * (η * κ) := by
    filter_upwards [he_step t, hw_bool t, hA5 t] with ω hstep hwb hm
    rw [hstep, quantizedUpdate_eq]
    exact (norm_sub_boolQuantizer_le hwb).trans (norm_le_sqrt_dim_mul_of_abs_le hηκ.le hm)
  have he_next_sq_int : Integrable (fun ω ↦ ‖e (t + 1) ω‖ ^ 2) μ := by
    refine Integrable.of_bound (he_next_m0.norm.pow 2) ((Real.sqrt d * (η * κ)) ^ 2) ?_
    filter_upwards [he_next_bdd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (e (t + 1) ω)]
  have hpoint : ∀ᵐ ω ∂μ,
      ((d : ℝ) - ‖u ω‖ ^ 2) + ‖e (t + 1) ω‖ ^ 2 / (η * κ) ^ 2 ≤ (d : ℝ) := by
    filter_upwards [he_step t, hw_bool t, hA5 t] with ω hstep hwb hm
    rw [hstep, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_div]
    have hsum : (d : ℝ) - ∑ i : Fin d, ‖u ω i‖ ^ 2 +
        ∑ i : Fin d, ‖(accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω) i‖ ^ 2 /
          (η * κ) ^ 2 =
        ∑ i : Fin d,
          ((1 - (w t ω i - boolQuantizerCoord (accumulator η e g t ω i) (w t ω i)) ^ 2) +
            (accumulator η e g t ω i -
              boolQuantizerCoord (accumulator η e g t ω i) (w t ω i)) ^ 2 / (η * κ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Real.norm_eq_abs, sq_abs]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (preQuantWeight boolQuantizer η e g w t ω i) ^ 2 = _
        rw [preQuantWeight_eq, PiLp.sub_apply, quantizedUpdate_eq, boolQuantizer_apply]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.sub_apply, quantizedUpdate_eq, boolQuantizer_apply]
    rw [hsum]
    calc
      ∑ i : Fin d,
          ((1 - (w t ω i - boolQuantizerCoord (accumulator η e g t ω i) (w t ω i)) ^ 2) +
            (accumulator η e g t ω i -
              boolQuantizerCoord (accumulator η e g t ω i) (w t ω i)) ^ 2 / (η * κ) ^ 2)
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact one_sub_preQuant_sq_add_div_sq_le_one (hwb.coord i) hηκ (hm i)
      _ = (d : ℝ) := by simp
  have hsub_int : Integrable (fun ω ↦ (d : ℝ) - ‖u ω‖ ^ 2) μ :=
    (integrable_const (d : ℝ)).sub hu_sq_int
  have hdiv_int : Integrable (fun ω ↦ ‖e (t + 1) ω‖ ^ 2 / (η * κ) ^ 2) μ :=
    he_next_sq_int.div_const ((η * κ) ^ 2)
  calc
    (∫ ω, ((d : ℝ) - ‖u ω‖ ^ 2) ∂μ) + (∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ) / (η * κ) ^ 2
      = ∫ ω, (((d : ℝ) - ‖u ω‖ ^ 2) + ‖e (t + 1) ω‖ ^ 2 / (η * κ) ^ 2) ∂μ := by
          rw [integral_add hsub_int hdiv_int, integral_div]
    _ ≤ ∫ _ω, (d : ℝ) ∂μ :=
        integral_mono_ae (hsub_int.add hdiv_int) (integrable_const _) hpoint
    _ = (d : ℝ) := by simp

end Lemma32

end Papers.arxiv_2401_16418

end

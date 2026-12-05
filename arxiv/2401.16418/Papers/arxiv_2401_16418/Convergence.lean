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

public import Papers.arxiv_2401_16418.ErrorBound
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Logic Error-Feedback Optimizer: Non-Convex Convergence (Theorem 3.1)

Formalization of Theorem 3.1 (`theorem:cvgquant`, `main.tex:267-274`) and its proof
(`main.tex:362-406`) from Louis Leconte, *Boolean Logic as an Error feedback mechanism*
(`arXiv:2401.16418`).

## Main results

- `Papers.arxiv_2401_16418.smooth_descent_le`: standard `L`-smooth descent lemma on
  `EuclideanSpace ℝ (Fin d)`, derived directly from
  `CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv`
  (`image_le_of_lipschitzWith_hasFDerivAt`).
- `Papers.arxiv_2401_16418.virtual_iterate_one_step_descent`: one-step expected descent of
  the virtual sequence `x_t = w_t - e_t` (`main.tex:375-380`).
- `Papers.arxiv_2401_16418.boolean_logic_convergence_sharpened`: simultaneous sharpening of
  Theorem 3.1 (`main.tex:271-273`) and equation (`main.tex:404`), with both the `δ(1+δ)` error
  constant and the exact quantization error floor `L * (d * κ / 2)`.
- `Papers.arxiv_2401_16418.boolean_logic_convergence`: **Theorem 3.1** (`theorem:cvgquant`,
  `main.tex:267-274`) verbatim:
  `(1 / T) * ∑_{t=0}^{T-1} 𝔼[‖∇ f(w_t)‖^2] ≤ A* / (T * η) + B* * η + C* * η^2 + L * r_d`
  with `A* = 2(f(w₀) - f_*)`, `B* = 2 L σ^2`, `C* = 4 L^2 σ^2 δ / (1 - δ)^2`, and
  `r_d = d κ / 2`.
- `Papers.arxiv_2401_16418.boolean_logic_convergence_proof_form`: the `T + 1`-iterate form
  stated at the end of the proof (`main.tex:404`) and in the Conclusion (`main.tex:409`).
-/

public section

namespace Papers.arxiv_2401_16418

open MeasureTheory
open scoped RealInnerProductSpace NNReal

/-- Standard `L`-smooth descent lemma on `EuclideanSpace ℝ (Fin d)` (`main.tex:376`),
obtained directly from
`CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv.image_le_of_lipschitzWith_hasFDerivAt`.
-/
theorem smooth_descent_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hdiff : Differentiable ℝ f) (hA2 : LipschitzWith L (gradient f))
    (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  let f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun z ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f z)
  have hf : ∀ z, HasFDerivAt f (f' z) z := fun z ↦
    hasGradientAt_iff_hasFDerivAt.mp (hdiff z).hasGradientAt
  have hlip : LipschitzWith L f' := by
    have hiso : LipschitzWith 1 (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).isometry.lipschitzWith
    have hcomp : LipschitzWith (1 * L) f' := hiso.comp hA2
    rwa [one_mul] at hcomp
  have h := image_le_of_lipschitzWith_hasFDerivAt hf hlip x y
  simpa only [f', InnerProductSpace.toDual_apply_apply] using h

/-! ### Private boundedness, integrability, and algebraic helpers -/

private lemma norm_le_sqrt_dim_of_bool {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : IsBooleanVec v) : ‖v‖ ≤ Real.sqrt d := by
  have h2 : ‖v‖ ^ 2 = (Real.sqrt d) ^ 2 := by
    rw [hv.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg d)]
  nlinarith [norm_nonneg v, Real.sqrt_nonneg d]

private lemma error_ae_norm_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {η κ : ℝ}
    (hη : 0 < η) (hκ : 0 < κ)
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖e t ω‖ ≤ Real.sqrt d * (η * κ) := by
  have hηκ : 0 ≤ η * κ := (mul_pos hη hκ).le
  cases t with
  | zero =>
    filter_upwards [he₀] with ω h0
    simp only [h0, Pi.zero_apply, norm_zero]
    positivity
  | succ t =>
    filter_upwards [he_step t, hw_bool t, hA5 t] with ω hstep hwb hm
    rw [hstep, quantizedUpdate_eq]
    exact (norm_sub_boolQuantizer_le hwb).trans (norm_le_sqrt_dim_mul_of_abs_le hηκ hm)

private lemma stochGrad_ae_norm_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {η κ : ℝ}
    (hη : 0 < η) (hκ : 0 < κ)
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ 2 * Real.sqrt d * κ := by
  have he_bdd := error_ae_norm_le hη hκ he₀ he_step hw_bool hA5 t
  have hηκ : 0 ≤ η * κ := (mul_pos hη hκ).le
  filter_upwards [he_bdd, hA5 t] with ω he hm
  have hm_norm : ‖accumulator η e g t ω‖ ≤ Real.sqrt d * (η * κ) :=
    norm_le_sqrt_dim_mul_of_abs_le hηκ hm
  have hsmul : η • g t ω = accumulator η e g t ω - e t ω := by
    rw [accumulator_eq]
    abel
  have hηg : η * ‖g t ω‖ ≤ 2 * Real.sqrt d * (η * κ) := by
    have h1 : ‖η • g t ω‖ = η * ‖g t ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη.le]
    rw [← h1, hsmul]
    calc
      ‖accumulator η e g t ω - e t ω‖ ≤ ‖accumulator η e g t ω‖ + ‖e t ω‖ := norm_sub_le _ _
      _ ≤ Real.sqrt d * (η * κ) + Real.sqrt d * (η * κ) := add_le_add hm_norm he
      _ = 2 * Real.sqrt d * (η * κ) := by ring
  nlinarith

private lemma virtualIterate_ae_norm_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {η κ : ℝ}
    (hη : 0 < η) (hκ : 0 < κ)
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖virtualIterate w e t ω‖ ≤ Real.sqrt d * (1 + η * κ) := by
  have he_bdd := error_ae_norm_le hη hκ he₀ he_step hw_bool hA5 t
  filter_upwards [hw_bool t, he_bdd] with ω hwb he
  rw [virtualIterate_eq]
  have hw := norm_le_sqrt_dim_of_bool hwb
  calc
    ‖w t ω - e t ω‖ ≤ ‖w t ω‖ + ‖e t ω‖ := norm_sub_le _ _
    _ ≤ Real.sqrt d + Real.sqrt d * (η * κ) := add_le_add hw he
    _ = Real.sqrt d * (1 + η * κ) := by ring

private lemma grad_norm_le_of_lipschitz {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hA2 : LipschitzWith L (gradient f)) (z : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f z‖ ≤ ‖gradient f 0‖ + (L : ℝ) * ‖z‖ := by
  have hlip : ‖gradient f z - gradient f 0‖ ≤ (L : ℝ) * ‖z‖ := by
    have h := hA2.dist_le_mul z 0
    simpa only [dist_eq_norm, sub_zero] using h
  have htri : ‖gradient f z‖ ≤ ‖gradient f 0‖ + ‖gradient f z - gradient f 0‖ :=
    norm_le_insert' (gradient f z) (gradient f 0)
  linarith

private lemma integrable_obj_virtualIterate {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_star η κ : ℝ} {L : ℝ≥0}
    {𝓕 : ℕ → MeasurableSpace Ω} {w e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hκ : 0 < κ)
    (hA1 : ∀ x, f_star ≤ f x) (hdiff : Differentiable ℝ f)
    (hA2 : LipschitzWith L (gradient f))
    (h𝓕 : ∀ t, 𝓕 t ≤ m0)
    (hw_meas : ∀ t, StronglyMeasurable[𝓕 t] (w t))
    (he_meas : ∀ t, StronglyMeasurable[𝓕 t] (e t))
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (t : ℕ) :
    Integrable (fun ω ↦ f (virtualIterate w e t ω)) μ := by
  have hx_meas : StronglyMeasurable[𝓕 t] (virtualIterate w e t) :=
    stronglyMeasurable_virtualIterate (hw_meas t) (he_meas t)
  have hf_meas : AEStronglyMeasurable (fun ω ↦ f (virtualIterate w e t ω)) μ :=
    (hdiff.continuous.comp_stronglyMeasurable (hx_meas.mono (h𝓕 t))).aestronglyMeasurable
  set R : ℝ := Real.sqrt d * (1 + η * κ)
  set M : ℝ := max |f_star| (|f 0| + ‖gradient f 0‖ * R + ((L : ℝ) / 2) * R ^ 2)
  refine Integrable.of_bound hf_meas M ?_
  have hx_bdd := virtualIterate_ae_norm_le hη hκ he₀ he_step hw_bool hA5 t
  filter_upwards [hx_bdd] with ω hx
  have hlow : f_star ≤ f (virtualIterate w e t ω) := hA1 _
  have hup : f (virtualIterate w e t ω) ≤
      f 0 + ⟪gradient f 0, virtualIterate w e t ω - 0⟫ +
        ((L : ℝ) / 2) * ‖virtualIterate w e t ω - 0‖ ^ 2 :=
    smooth_descent_le hdiff hA2 0 (virtualIterate w e t ω)
  rw [sub_zero] at hup
  have hcs : ⟪gradient f 0, virtualIterate w e t ω⟫ ≤
      ‖gradient f 0‖ * ‖virtualIterate w e t ω‖ :=
    real_inner_le_norm _ _
  have h1 : ‖gradient f 0‖ * ‖virtualIterate w e t ω‖ ≤ ‖gradient f 0‖ * R :=
    mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have h2 : ((L : ℝ) / 2) * ‖virtualIterate w e t ω‖ ^ 2 ≤ ((L : ℝ) / 2) * R ^ 2 := by
    have hsq : ‖virtualIterate w e t ω‖ ^ 2 ≤ R ^ 2 := by
      nlinarith [norm_nonneg (virtualIterate w e t ω)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith [L.coe_nonneg])
  have hupper : f (virtualIterate w e t ω) ≤ M := by
    have hf0 : f 0 ≤ |f 0| := le_abs_self _
    have hle : |f 0| + ‖gradient f 0‖ * R + ((L : ℝ) / 2) * R ^ 2 ≤ M := le_max_right _ _
    linarith
  have hlower : -M ≤ f (virtualIterate w e t ω) := by
    have hfs : -|f_star| ≤ f_star := neg_abs_le _
    have hle : |f_star| ≤ M := le_max_left _ _
    linarith
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma real_sq_le_four_mul {u a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : u ^ 2 ≤ 4 * a * b) : u ≤ a + b := by
  have h1 : u ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  nlinarith [add_nonneg ha hb]

private lemma algebraic_convergence_bound {d : ℕ} {L η σ δ κ A S H E₂ : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hE₂ : 0 ≤ E₂)
    (hSσ : S ≤ σ ^ 2)
    (hηκ : 0 < S → 1 ≤ η * κ)
    (hE₂_le : E₂ ≤ (2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2)
    (htrade : H + E₂ / (η * κ) ^ 2 ≤ (d : ℝ))
    (hdesc : S ≤ A / 2 + (L / 2) * σ ^ 2 * η + (L / (2 * η)) * H +
      L * Real.sqrt E₂ * Real.sqrt S) :
    S ≤ A + 2 * L * σ ^ 2 * η +
      2 * L ^ 2 * σ ^ 2 * (δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 +
      L * ((d : ℝ) * κ / 2) := by
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hC_nonneg : 0 ≤ 2 * L ^ 2 * σ ^ 2 * (δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 := by
    positivity
  rcases hS.eq_or_lt with rfl | hS_pos
  · positivity
  have hηκ_ge : 1 ≤ η * κ := hηκ hS_pos
  by_cases hH_small : H ≤ (1 / 2) * η * (d : ℝ) * κ
  · -- Case 1: H ≤ (1/2) η d κ (standard Young's inequality with ρ = 1 suffices)
    have hy : L * Real.sqrt E₂ * Real.sqrt S ≤ (1 / 2) * S + (1 / 2) * L ^ 2 * E₂ := by
      have hsq : 0 ≤ (L * Real.sqrt E₂ - Real.sqrt S) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt E₂ ^ 2 = E₂ := Real.sq_sqrt hE₂
      have h2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
      nlinarith
    have hH_term : (L / (2 * η)) * H ≤ (1 / 4) * L * (d : ℝ) * κ := by
      have hmul := mul_le_mul_of_nonneg_left hH_small (div_nonneg hL (by linarith : 0 ≤ 2 * η))
      have hid : (L / (2 * η)) * ((1 / 2) * η * (d : ℝ) * κ) = (1 / 4) * L * (d : ℝ) * κ := by
        have hηne : η ≠ 0 := hη.ne'
        field_simp
        ring
      linarith
    have hE_term : L ^ 2 * E₂ ≤ 2 * L ^ 2 * σ ^ 2 * (δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hE₂_le (sq_nonneg L)
      have hid : L ^ 2 * ((2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2) =
          2 * L ^ 2 * σ ^ 2 * (δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 := by ring
      linarith
    have hB_nonneg : 0 ≤ L * σ ^ 2 * η := by positivity
    linarith
  · -- Case 2: (1/2) η d κ < H (use the coordinatewise flip/error trade-off)
    push Not at hH_small
    have hH_le_d : H ≤ (d : ℝ) := by
      have hdiv_nonneg : 0 ≤ E₂ / (η * κ) ^ 2 := div_nonneg hE₂ (sq_nonneg _)
      linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      by_contra hd0
      have hd_eq : (d : ℝ) = 0 := le_antisymm (not_lt.mp hd0) (Nat.cast_nonneg d)
      rw [hd_eq] at hH_small hH_le_d
      linarith
    set t : ℝ := η * κ
    set q : ℝ := H / (d : ℝ)
    have ht_pos : 0 < t := mul_pos hη hκ
    have hq_le_one : q ≤ 1 := (div_le_one hd_pos).mpr hH_le_d
    have ht_half_lt_q : t / 2 < q := by
      rw [lt_div_iff₀ hd_pos]
      dsimp only [t]
      linarith
    have h1mt_pos : 0 < 1 - t / 2 := by linarith
    have hpoly_id : (1 - t / 2) * (3 * (t - q) - t ^ 2 * (1 - q)) =
        (1 - q) * (t / 2) * ((t - 1) ^ 2 + 2) + (q - t / 2) * (3 * (t - 1)) := by ring
    have hpoly_rhs : 0 ≤ (1 - q) * (t / 2) * ((t - 1) ^ 2 + 2) + (q - t / 2) * (3 * (t - 1)) := by
      have h1 : 0 ≤ (1 - q) * (t / 2) * ((t - 1) ^ 2 + 2) := by
        have : 0 ≤ 1 - q := sub_nonneg.mpr hq_le_one
        positivity
      have h2 : 0 ≤ (q - t / 2) * (3 * (t - 1)) := by
        have : 0 ≤ q - t / 2 := sub_nonneg.mpr ht_half_lt_q.le
        have : 0 ≤ t - 1 := sub_nonneg.mpr hηκ_ge
        positivity
      linarith
    have hpoly : t ^ 2 * (1 - q) ≤ 3 * (t - q) := by
      have hprod : 0 ≤ (1 - t / 2) * (3 * (t - q) - t ^ 2 * (1 - q)) := by linarith
      have hnonneg : 0 ≤ 3 * (t - q) - t ^ 2 * (1 - q) :=
        nonneg_of_mul_nonneg_right hprod h1mt_pos
      linarith
    have hE₂_trade : E₂ ≤ t ^ 2 * (d : ℝ) * (1 - q) := by
      have h1 : E₂ / t ^ 2 ≤ (d : ℝ) - H := by dsimp only [t]; linarith
      have h2 : E₂ ≤ t ^ 2 * ((d : ℝ) - H) := (div_le_iff₀ (sq_pos_of_pos ht_pos)).mp h1 |>.trans
        (by rw [mul_comm])
      have h3 : (d : ℝ) - H = (d : ℝ) * (1 - q) := by
        dsimp only [q]
        field_simp
      rw [h3] at h2
      linarith
    have hcross_sq : (L * Real.sqrt E₂ * Real.sqrt S) ^ 2 ≤
        4 * ((3 / 2) * L * σ ^ 2 * η) * ((L / (2 * η)) * (η * (d : ℝ) * κ - H)) := by
      have hlhs : (L * Real.sqrt E₂ * Real.sqrt S) ^ 2 = L ^ 2 * E₂ * S := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hE₂, Real.sq_sqrt hS]
      have hrhs : 4 * ((3 / 2) * L * σ ^ 2 * η) * ((L / (2 * η)) * (η * (d : ℝ) * κ - H)) =
          L ^ 2 * (3 * (t - q) * (d : ℝ)) * σ ^ 2 := by
        dsimp only [t, q]
        have hηne : η ≠ 0 := hη.ne'
        have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp
        ring
      rw [hlhs, hrhs]
      have hstep1 : L ^ 2 * E₂ * S ≤ L ^ 2 * E₂ * σ ^ 2 :=
        mul_le_mul_of_nonneg_left hSσ (by positivity)
      have hstep2 : L ^ 2 * E₂ * σ ^ 2 ≤ L ^ 2 * (t ^ 2 * (d : ℝ) * (1 - q)) * σ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hE₂_trade (sq_nonneg L)
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
      have hstep3 : L ^ 2 * (t ^ 2 * (d : ℝ) * (1 - q)) * σ ^ 2 ≤
          L ^ 2 * (3 * (t - q) * (d : ℝ)) * σ ^ 2 := by
        have h1 : t ^ 2 * (d : ℝ) * (1 - q) ≤ 3 * (t - q) * (d : ℝ) := by
          have := mul_le_mul_of_nonneg_right hpoly hd_pos.le
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg L)) (sq_nonneg σ)
      linarith
    have hX_nonneg : 0 ≤ (3 / 2) * L * σ ^ 2 * η := by positivity
    have hY_nonneg : 0 ≤ (L / (2 * η)) * (η * (d : ℝ) * κ - H) := by
      have h1 : 0 ≤ η * (d : ℝ) * κ - H := by
        have : (d : ℝ) ≤ η * (d : ℝ) * κ := by nlinarith
        linarith
      exact mul_nonneg (div_nonneg hL (by linarith)) h1
    have hcross : L * Real.sqrt E₂ * Real.sqrt S ≤
        (3 / 2) * L * σ ^ 2 * η + (L / (2 * η)) * (η * (d : ℝ) * κ - H) :=
      real_sq_le_four_mul hX_nonneg hY_nonneg hcross_sq
    have hH_cancel : (L / (2 * η)) * H + (L / (2 * η)) * (η * (d : ℝ) * κ - H) =
        L * ((d : ℝ) * κ / 2) := by
      have hηne : η ≠ 0 := hη.ne'
      field_simp
      ring
    linarith

/-! ### Main Convergence Analysis (`main.tex:267-274, 362-406`) -/

section Convergence

variable {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_star η σ δ κ : ℝ} {L : ℝ≥0}
variable {w₀ : EuclideanSpace ℝ (Fin d)}
variable {𝓕 𝓖 : ℕ → MeasurableSpace Ω} {w e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- One-step expected descent of the virtual iterate `x_t = w_t - e_t` (`main.tex:375-380`),
sharpened via conditional orthogonality `𝔼[⟪g_t, h_t⟫] = 0` from Assumption A.6. -/
theorem virtual_iterate_one_step_descent
    (hη : 0 < η) (hκ : 0 < κ)
    (hA1 : ∀ x, f_star ≤ f x)
    (hdiff : Differentiable ℝ f) (hA2 : LipschitzWith L (gradient f))
    (h𝓕 : ∀ t, 𝓕 t ≤ m0) (h𝓖 : ∀ t, 𝓖 t ≤ m0) (h𝓕𝓖 : ∀ t, 𝓕 t ≤ 𝓖 t)
    (hw_meas : ∀ t, StronglyMeasurable[𝓕 t] (w t))
    (he_meas : ∀ t, StronglyMeasurable[𝓕 t] (e t))
    (hg_meas : ∀ t, StronglyMeasurable[𝓖 t] (g t))
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA3_unbiased : ∀ t, μ[g t | 𝓕 t] =ᵐ[μ] fun ω ↦ gradient f (w t ω))
    (hA3_var : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (hA6 : ∀ t, μ[w (t + 1) | 𝓖 t] =ᵐ[μ] preQuantWeight boolQuantizer η e g w t)
    (t : ℕ) :
    (∫ ω, f (virtualIterate w e (t + 1) ω) ∂μ) - (∫ ω, f (virtualIterate w e t ω) ∂μ) ≤
      -η * (∫ ω, ⟪gradient f (virtualIterate w e t ω), gradient f (w t ω)⟫ ∂μ) +
        ((L : ℝ) / 2) * (∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ) +
        ((L : ℝ) / 2) * η ^ 2 * σ ^ 2 := by
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  set x := virtualIterate w e t
  set x' := virtualIterate w e (t + 1)
  set u := preQuantWeight boolQuantizer η e g w t
  set h := quantError boolQuantizer η e g w t
  have hx_meas : StronglyMeasurable[𝓕 t] x :=
    stronglyMeasurable_virtualIterate (hw_meas t) (he_meas t)
  have hgx_meas_F : StronglyMeasurable[𝓕 t] (fun ω ↦ gradient f (x ω)) :=
    hA2.continuous.comp_stronglyMeasurable hx_meas
  have hgx_meas_G : StronglyMeasurable[𝓖 t] (fun ω ↦ gradient f (x ω)) :=
    hgx_meas_F.mono (h𝓕𝓖 t)
  have hgw_meas_F : StronglyMeasurable[𝓕 t] (fun ω ↦ gradient f (w t ω)) :=
    hA2.continuous.comp_stronglyMeasurable (hw_meas t)
  have hgw_m0 : AEStronglyMeasurable (fun ω ↦ gradient f (w t ω)) μ :=
    (hgw_meas_F.mono (h𝓕 t)).aestronglyMeasurable
  have hgx_m0 : AEStronglyMeasurable (fun ω ↦ gradient f (x ω)) μ :=
    (hgx_meas_F.mono (h𝓕 t)).aestronglyMeasurable
  have hg_m0 : AEStronglyMeasurable (g t) μ := ((hg_meas t).mono (h𝓖 t)).aestronglyMeasurable
  have hu_meas : StronglyMeasurable[𝓖 t] u :=
    stronglyMeasurable_preQuantWeight_bool ((hw_meas t).mono (h𝓕𝓖 t))
      ((he_meas t).mono (h𝓕𝓖 t)) (hg_meas t)
  have hu_m0 : AEStronglyMeasurable u μ := (hu_meas.mono (h𝓖 t)).aestronglyMeasurable
  have hw_next_m0 : AEStronglyMeasurable (w (t + 1)) μ :=
    ((hw_meas (t + 1)).mono (h𝓕 (t + 1))).aestronglyMeasurable
  have hh_m0 : AEStronglyMeasurable h μ :=
    (stronglyMeasurable_quantError ((hw_meas (t + 1)).mono (h𝓕 (t + 1)))
      (hu_meas.mono (h𝓖 t))).aestronglyMeasurable
  have hx_bdd := virtualIterate_ae_norm_le hη hκ he₀ he_step hw_bool hA5 t
  have hg_bdd := stochGrad_ae_norm_le hη hκ he₀ he_step hw_bool hA5 t
  have hw_next_bdd : ∀ᵐ ω ∂μ, ‖w (t + 1) ω‖ ≤ Real.sqrt d := by
    filter_upwards [hw_bool (t + 1)] with ω hwb
    exact norm_le_sqrt_dim_of_bool hwb
  have hu_bdd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Real.sqrt d + Real.sqrt d * (η * κ) := by
    filter_upwards [hw_bool t, hA5 t] with ω hwb hm
    dsimp only [u]
    rw [preQuantWeight_eq, quantizedUpdate_eq]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_le_sqrt_dim_of_bool hwb)
        ((norm_boolQuantizer_le hwb).trans (norm_le_sqrt_dim_mul_of_abs_le (mul_pos hη hκ).le hm)))
  have hh_bdd : ∀ᵐ ω ∂μ, ‖h ω‖ ≤ 2 * Real.sqrt d + Real.sqrt d * (η * κ) := by
    filter_upwards [hw_next_bdd, hu_bdd] with ω h1 h2
    dsimp only [h]
    rw [quantError_eq]
    have htri := norm_sub_le (w (t + 1) ω) (u ω)
    linarith
  have hgx_bdd : ∀ᵐ ω ∂μ,
      ‖gradient f (x ω)‖ ≤ ‖gradient f 0‖ + (L : ℝ) * (Real.sqrt d * (1 + η * κ)) := by
    filter_upwards [hx_bdd] with ω hx
    have h1 := grad_norm_le_of_lipschitz hA2 (x ω)
    have h2 := mul_le_mul_of_nonneg_left hx hL
    linarith
  have hgw_bdd : ∀ᵐ ω ∂μ, ‖gradient f (w t ω)‖ ≤ ‖gradient f 0‖ + (L : ℝ) * Real.sqrt d := by
    filter_upwards [hw_bool t] with ω hwb
    have h1 := grad_norm_le_of_lipschitz hA2 (w t ω)
    have h2 := mul_le_mul_of_nonneg_left (norm_le_sqrt_dim_of_bool hwb) hL
    linarith
  -- Step 1: Conditional expectation orthogonality identities
  have h_gx_w : ∫ ω, ⟪gradient f (x ω), w (t + 1) ω⟫ ∂μ = ∫ ω, ⟪gradient f (x ω), u ω⟫ ∂μ :=
    integral_inner_eq_of_condExp_eq (h𝓖 t) hgx_meas_G hgx_bdd hw_next_m0 hw_next_bdd hu_m0 hu_bdd
      (hA6 t)
  have h_gx_g : ∫ ω, ⟪gradient f (x ω), g t ω⟫ ∂μ =
      ∫ ω, ⟪gradient f (x ω), gradient f (w t ω)⟫ ∂μ :=
    integral_inner_eq_of_condExp_eq (h𝓕 t) hgx_meas_F hgx_bdd hg_m0 hg_bdd hgw_m0 hgw_bdd
      (hA3_unbiased t)
  have h_g_w : ∫ ω, ⟪g t ω, w (t + 1) ω⟫ ∂μ = ∫ ω, ⟪g t ω, u ω⟫ ∂μ :=
    integral_inner_eq_of_condExp_eq (h𝓖 t) (hg_meas t) hg_bdd hw_next_m0 hw_next_bdd hu_m0 hu_bdd
      (hA6 t)
  -- Step 2: Integrability of all terms
  have hfx_int : Integrable (fun ω ↦ f (x ω)) μ :=
    integrable_obj_virtualIterate hη hκ hA1 hdiff hA2 h𝓕 hw_meas he_meas he₀ he_step hw_bool
      hA5 t
  have hfx'_int : Integrable (fun ω ↦ f (x' ω)) μ :=
    integrable_obj_virtualIterate hη hκ hA1 hdiff hA2 h𝓕 hw_meas he_meas he₀ he_step hw_bool
      hA5 (t + 1)
  have h_gx_w_int : Integrable (fun ω ↦ ⟪gradient f (x ω), w (t + 1) ω⟫) μ := by
    refine Integrable.of_bound (hgx_m0.inner hw_next_m0)
      ((‖gradient f 0‖ + (L : ℝ) * (Real.sqrt d * (1 + η * κ))) * Real.sqrt d) ?_
    filter_upwards [hgx_bdd, hw_next_bdd] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have h_gx_u_int : Integrable (fun ω ↦ ⟪gradient f (x ω), u ω⟫) μ := by
    refine Integrable.of_bound (hgx_m0.inner hu_m0)
      ((‖gradient f 0‖ + (L : ℝ) * (Real.sqrt d * (1 + η * κ))) *
        (Real.sqrt d + Real.sqrt d * (η * κ))) ?_
    filter_upwards [hgx_bdd, hu_bdd] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have h_gx_g_int : Integrable (fun ω ↦ ⟪gradient f (x ω), g t ω⟫) μ := by
    refine Integrable.of_bound (hgx_m0.inner hg_m0)
      ((‖gradient f 0‖ + (L : ℝ) * (Real.sqrt d * (1 + η * κ))) * (2 * Real.sqrt d * κ)) ?_
    filter_upwards [hgx_bdd, hg_bdd] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have h_g_w_int : Integrable (fun ω ↦ ⟪g t ω, w (t + 1) ω⟫) μ := by
    refine Integrable.of_bound (hg_m0.inner hw_next_m0)
      ((2 * Real.sqrt d * κ) * Real.sqrt d) ?_
    filter_upwards [hg_bdd, hw_next_bdd] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have h_g_u_int : Integrable (fun ω ↦ ⟪g t ω, u ω⟫) μ := by
    refine Integrable.of_bound (hg_m0.inner hu_m0)
      ((2 * Real.sqrt d * κ) * (Real.sqrt d + Real.sqrt d * (η * κ))) ?_
    filter_upwards [hg_bdd, hu_bdd] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hh_sq_int : Integrable (fun ω ↦ ‖h ω‖ ^ 2) μ := by
    refine Integrable.of_bound (hh_m0.norm.pow 2)
      ((2 * Real.sqrt d + Real.sqrt d * (η * κ)) ^ 2) ?_
    filter_upwards [hh_bdd] with ω h1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (h ω)]
  have hg_sq_int : Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ := by
    refine Integrable.of_bound (hg_m0.norm.pow 2) ((2 * Real.sqrt d * κ) ^ 2) ?_
    filter_upwards [hg_bdd] with ω h1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (g t ω)]
  have h_gx_h_eq : (fun ω ↦ ⟪gradient f (x ω), h ω⟫) =
      fun ω ↦ ⟪gradient f (x ω), w (t + 1) ω⟫ - ⟪gradient f (x ω), u ω⟫ := by
    ext ω
    dsimp only [h]
    rw [quantError_eq, inner_sub_right]
  have h_gx_h_int : Integrable (fun ω ↦ ⟪gradient f (x ω), h ω⟫) μ := by
    rw [h_gx_h_eq]
    exact h_gx_w_int.sub h_gx_u_int
  have h_gx_h_zero : ∫ ω, ⟪gradient f (x ω), h ω⟫ ∂μ = 0 := by
    rw [h_gx_h_eq, integral_sub h_gx_w_int h_gx_u_int, h_gx_w, sub_self]
  have h_g_h_eq : (fun ω ↦ ⟪g t ω, h ω⟫) =
      fun ω ↦ ⟪g t ω, w (t + 1) ω⟫ - ⟪g t ω, u ω⟫ := by
    ext ω
    dsimp only [h]
    rw [quantError_eq, inner_sub_right]
  have h_g_h_int : Integrable (fun ω ↦ ⟪g t ω, h ω⟫) μ := by
    rw [h_g_h_eq]
    exact h_g_w_int.sub h_g_u_int
  have h_g_h_zero : ∫ ω, ⟪g t ω, h ω⟫ ∂μ = 0 := by
    rw [h_g_h_eq, integral_sub h_g_w_int h_g_u_int, h_g_w, sub_self]
  -- Step 3: Pointwise L-smooth descent along x_{t+1} - x_t = h_t - η g_t
  have hpoint : ∀ᵐ ω ∂μ, f (x' ω) - f (x ω) ≤
      (⟪gradient f (x ω), h ω⟫ - η * ⟪gradient f (x ω), g t ω⟫) +
        ((L : ℝ) / 2) * (‖h ω‖ ^ 2 - 2 * η * ⟪g t ω, h ω⟫ + η ^ 2 * ‖g t ω‖ ^ 2) := by
    filter_upwards [he_step t] with ω hstep
    have hd := smooth_descent_le hdiff hA2 (x ω) (x' ω)
    have hdiff_x : x' ω - x ω = h ω - η • g t ω := virtualIterate_sub_eq hstep
    rw [hdiff_x, inner_sub_right, inner_smul_right, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm (g t ω) (h ω), norm_smul, Real.norm_of_nonneg hη.le, mul_pow] at hd
    linarith
  have hf_diff_int : Integrable (fun ω ↦ f (x' ω) - f (x ω)) μ := hfx'_int.sub hfx_int
  have hlin_int : Integrable
      (fun ω ↦ ⟪gradient f (x ω), h ω⟫ - η * ⟪gradient f (x ω), g t ω⟫) μ :=
    h_gx_h_int.sub (h_gx_g_int.const_mul η)
  have hquad_sub_int : Integrable (fun ω ↦ ‖h ω‖ ^ 2 - 2 * η * ⟪g t ω, h ω⟫) μ :=
    hh_sq_int.sub (h_g_h_int.const_mul (2 * η))
  have hquad_inner_int : Integrable
      (fun ω ↦ ‖h ω‖ ^ 2 - 2 * η * ⟪g t ω, h ω⟫ + η ^ 2 * ‖g t ω‖ ^ 2) μ :=
    hquad_sub_int.add (hg_sq_int.const_mul (η ^ 2))
  have hquad_int : Integrable
      (fun ω ↦ ((L : ℝ) / 2) * (‖h ω‖ ^ 2 - 2 * η * ⟪g t ω, h ω⟫ + η ^ 2 * ‖g t ω‖ ^ 2)) μ :=
    hquad_inner_int.const_mul ((L : ℝ) / 2)
  have hrhs_int : Integrable
      (fun ω ↦ (⟪gradient f (x ω), h ω⟫ - η * ⟪gradient f (x ω), g t ω⟫) +
        ((L : ℝ) / 2) * (‖h ω‖ ^ 2 - 2 * η * ⟪g t ω, h ω⟫ + η ^ 2 * ‖g t ω‖ ^ 2)) μ :=
    hlin_int.add hquad_int
  have hint := integral_mono_ae hf_diff_int hrhs_int hpoint
  rw [integral_sub hfx'_int hfx_int, integral_add hlin_int hquad_int,
    integral_sub h_gx_h_int (h_gx_g_int.const_mul η), h_gx_h_zero, integral_const_mul, h_gx_g,
    integral_const_mul, integral_add hquad_sub_int (hg_sq_int.const_mul (η ^ 2)),
    integral_sub hh_sq_int (h_g_h_int.const_mul (2 * η)), integral_const_mul, h_g_h_zero,
    integral_const_mul] at hint
  have hvar := mul_le_mul_of_nonneg_left (hA3_var t)
    (show 0 ≤ ((L : ℝ) / 2) * η ^ 2 by positivity)
  linarith

/-- If the averaged expected squared gradient norm is strictly positive, then Assumption A.4
with `boolQuantizer` and Assumption A.5 force the activation threshold `1 ≤ η * κ`. -/
private lemma one_le_step_mul_bound_of_grad_pos
    (hη : 0 < η) (hδ₁ : δ < 1) (hκ : 0 < κ)
    (hA2 : LipschitzWith L (gradient f))
    (h𝓕 : ∀ t, 𝓕 t ≤ m0) (h𝓖 : ∀ t, 𝓖 t ≤ m0)
    (hw_meas : ∀ t, StronglyMeasurable[𝓕 t] (w t))
    (hg_meas : ∀ t, StronglyMeasurable[𝓖 t] (g t))
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA3_unbiased : ∀ t, μ[g t | 𝓕 t] =ᵐ[μ] fun ω ↦ gradient f (w t ω))
    (hA4 : ∀ t, ∀ᵐ ω ∂μ,
      ‖quantizedUpdate boolQuantizer η e g w t ω - accumulator η e g t ω‖ ^ 2 ≤
        δ * ‖accumulator η e g t ω‖ ^ 2)
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    {T : ℕ}
    (hS_pos : 0 < (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ) :
    1 ≤ η * κ := by
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  by_contra hlt
  push Not at hlt
  have hm_zero : ∀ t, accumulator η e g t =ᵐ[μ] fun _ ↦ 0 := fun t ↦ by
    filter_upwards [hw_bool t, hA5 t, hA4 t] with ω hwb hm hcomp
    have hq0 : quantizedUpdate boolQuantizer η e g w t ω = 0 := by
      rw [quantizedUpdate_eq]
      exact boolQuantizer_eq_zero_of_abs_lt_one hwb (fun i ↦ (hm i).trans_lt hlt)
    rw [hq0, zero_sub, norm_neg] at hcomp
    have hsq0 : ‖accumulator η e g t ω‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖accumulator η e g t ω‖]
    have hnorm0 : ‖accumulator η e g t ω‖ = 0 := sq_eq_zero_iff.mp hsq0
    exact norm_eq_zero.mp hnorm0
  have he_zero : ∀ t, e t =ᵐ[μ] fun _ ↦ 0 := fun t ↦ by
    induction t with
    | zero => exact he₀
    | succ t _ =>
      filter_upwards [he_step t, hw_bool t, hA5 t, hm_zero t] with ω hstep hwb hm hm0
      have hq0 : quantizedUpdate boolQuantizer η e g w t ω = 0 := by
        rw [quantizedUpdate_eq]
        exact boolQuantizer_eq_zero_of_abs_lt_one hwb (fun i ↦ (hm i).trans_lt hlt)
      rw [hstep, hm0, hq0, sub_zero]
  have hg_zero : ∀ t, g t =ᵐ[μ] fun _ ↦ 0 := fun t ↦ by
    filter_upwards [hm_zero t, he_zero t] with ω hm0 he0
    have hsmul : η • g t ω = 0 := by
      rw [accumulator_eq, he0, add_zero] at hm0
      exact hm0
    exact (smul_eq_zero.mp hsmul).resolve_left hη.ne'
  have hgrad_zero : ∀ t, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ = 0 := fun t ↦ by
    have hgw_meas : StronglyMeasurable[𝓕 t] (fun ω ↦ gradient f (w t ω)) :=
      hA2.continuous.comp_stronglyMeasurable (hw_meas t)
    have hgw_m0 : AEStronglyMeasurable (fun ω ↦ gradient f (w t ω)) μ :=
      (hgw_meas.mono (h𝓕 t)).aestronglyMeasurable
    have hgw_bdd : ∀ᵐ ω ∂μ, ‖gradient f (w t ω)‖ ≤ ‖gradient f 0‖ + (L : ℝ) * Real.sqrt d := by
      filter_upwards [hw_bool t] with ω hwb
      have h1 := grad_norm_le_of_lipschitz hA2 (w t ω)
      have h2 := mul_le_mul_of_nonneg_left (norm_le_sqrt_dim_of_bool hwb) hL
      linarith
    have hg_m0 : AEStronglyMeasurable (g t) μ := ((hg_meas t).mono (h𝓖 t)).aestronglyMeasurable
    have hg_bdd := stochGrad_ae_norm_le hη hκ he₀ he_step hw_bool hA5 t
    have hinner := integral_inner_eq_of_condExp_eq (h𝓕 t) hgw_meas hgw_bdd hg_m0 hg_bdd
      hgw_m0 hgw_bdd (hA3_unbiased t)
    have hself : (fun ω ↦ ‖gradient f (w t ω)‖ ^ 2) =
        fun ω ↦ ⟪gradient f (w t ω), gradient f (w t ω)⟫ := by
      ext ω
      exact (real_inner_self_eq_norm_sq _).symm
    rw [hself, ← hinner]
    have h0 : (fun ω ↦ ⟪gradient f (w t ω), g t ω⟫) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hg_zero t] with ω hg0
      rw [hg0, inner_zero_right]
    rw [integral_congr_ae h0, integral_zero]
  simp only [hgrad_zero, Finset.sum_const_zero, mul_zero, lt_self_iff_false] at hS_pos

/-- **Sharpened Theorem 3.1**: simultaneously establishes the exact `L * (d * κ / 2)`
quantization error floor of `theorem:cvgquant` (`main.tex:271-273`) and the tighter
`2 * L^2 * σ^2 * δ * (1 + δ) / (1 - δ)^2 * η^2` error-feedback coefficient from the proof
(`main.tex:404`). -/
theorem boolean_logic_convergence_sharpened
    (hη : 0 < η) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hκ : 0 < κ)
    (hA1 : ∀ x, f_star ≤ f x)
    (hdiff : Differentiable ℝ f) (hA2 : LipschitzWith L (gradient f))
    (h𝓕 : ∀ t, 𝓕 t ≤ m0) (h𝓖 : ∀ t, 𝓖 t ≤ m0) (h𝓕𝓖 : ∀ t, 𝓕 t ≤ 𝓖 t)
    (hw_meas : ∀ t, StronglyMeasurable[𝓕 t] (w t))
    (he_meas : ∀ t, StronglyMeasurable[𝓕 t] (e t))
    (hg_meas : ∀ t, StronglyMeasurable[𝓖 t] (g t))
    (hw₀ : w 0 =ᵐ[μ] fun _ ↦ w₀)
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA3_unbiased : ∀ t, μ[g t | 𝓕 t] =ᵐ[μ] fun ω ↦ gradient f (w t ω))
    (hA3_var : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hA4 : ∀ t, ∀ᵐ ω ∂μ,
      ‖quantizedUpdate boolQuantizer η e g w t ω - accumulator η e g t ω‖ ^ 2 ≤
        δ * ‖accumulator η e g t ω‖ ^ 2)
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (hA6 : ∀ t, μ[w (t + 1) | 𝓖 t] =ᵐ[μ] preQuantWeight boolQuantizer η e g w t)
    {T : ℕ} (hT : 0 < T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ ≤
      2 * (f w₀ - f_star) / ((T : ℝ) * η) +
      2 * (L : ℝ) * σ ^ 2 * η +
      2 * (L : ℝ) ^ 2 * σ ^ 2 * (δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 +
      (L : ℝ) * ((d : ℝ) * κ / 2) := by
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTη_pos : 0 < (T : ℝ) * η := mul_pos hT_pos hη
  set S : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ
  set H : ℝ :=
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ
  set E₂ : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ
  set A : ℝ := 2 * (f w₀ - f_star) / ((T : ℝ) * η)
  -- Step 1: Basic nonnegativity and integrability bounds
  have hS_nonneg : 0 ≤ S := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hE₂_nonneg : 0 ≤ E₂ := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hA_nonneg : 0 ≤ A := div_nonneg (by linarith [hA1 w₀]) hTη_pos.le
  have hg_sq_int : ∀ t, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ := fun t ↦ by
    have hg_m0 : AEStronglyMeasurable (g t) μ := ((hg_meas t).mono (h𝓖 t)).aestronglyMeasurable
    have hg_bdd := stochGrad_ae_norm_le hη hκ he₀ he_step hw_bool hA5 t
    refine Integrable.of_bound (hg_m0.norm.pow 2) ((2 * Real.sqrt d * κ) ^ 2) ?_
    filter_upwards [hg_bdd] with ω h1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (g t ω)]
  have he_m0 : ∀ t, AEStronglyMeasurable (e t) μ := fun t ↦
    ((he_meas t).mono (h𝓕 t)).aestronglyMeasurable
  have he_sq_int : ∀ t, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) μ :=
    integrable_error_norm_sq hδ₀ he₀ he_step he_m0 hg_sq_int hA4
  -- Step 2: S ≤ σ^2 from unbiasedness and bounded second moment (Assumption A.3)
  have hgrad_le_var : ∀ t, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ ≤ σ ^ 2 := fun t ↦ by
    have hgw_meas : StronglyMeasurable[𝓕 t] (fun ω ↦ gradient f (w t ω)) :=
      hA2.continuous.comp_stronglyMeasurable (hw_meas t)
    have hgw_m0 : AEStronglyMeasurable (fun ω ↦ gradient f (w t ω)) μ :=
      (hgw_meas.mono (h𝓕 t)).aestronglyMeasurable
    have hgw_bdd : ∀ᵐ ω ∂μ, ‖gradient f (w t ω)‖ ≤ ‖gradient f 0‖ + (L : ℝ) * Real.sqrt d := by
      filter_upwards [hw_bool t] with ω hwb
      have h1 := grad_norm_le_of_lipschitz hA2 (w t ω)
      have h2 := mul_le_mul_of_nonneg_left (norm_le_sqrt_dim_of_bool hwb) hL
      linarith
    have hg_m0 : AEStronglyMeasurable (g t) μ := ((hg_meas t).mono (h𝓖 t)).aestronglyMeasurable
    have hg_bdd := stochGrad_ae_norm_le hη hκ he₀ he_step hw_bool hA5 t
    have hinner := integral_inner_eq_of_condExp_eq (h𝓕 t) hgw_meas hgw_bdd hg_m0 hg_bdd
      hgw_m0 hgw_bdd (hA3_unbiased t)
    have hgw_sq_int : Integrable (fun ω ↦ ‖gradient f (w t ω)‖ ^ 2) μ := by
      refine Integrable.of_bound (hgw_m0.norm.pow 2)
        ((‖gradient f 0‖ + (L : ℝ) * Real.sqrt d) ^ 2) ?_
      filter_upwards [hgw_bdd] with ω h1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (gradient f (w t ω))]
    have hcross_int : Integrable (fun ω ↦ ⟪gradient f (w t ω), g t ω⟫) μ := by
      refine Integrable.of_bound (hgw_m0.inner hg_m0)
        ((‖gradient f 0‖ + (L : ℝ) * Real.sqrt d) * (2 * Real.sqrt d * κ)) ?_
      filter_upwards [hgw_bdd, hg_bdd] with ω h1 h2
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    have hdiff_nonneg : 0 ≤ ∫ ω, ‖g t ω - gradient f (w t ω)‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun ω ↦ ‖g t ω - gradient f (w t ω)‖ ^ 2) =
        fun ω ↦ (‖g t ω‖ ^ 2 + ‖gradient f (w t ω)‖ ^ 2) - 2 * ⟪gradient f (w t ω), g t ω⟫ := by
      ext ω
      rw [norm_sub_sq_real, real_inner_comm]
      ring
    have hsum_int : Integrable (fun ω ↦ ‖g t ω‖ ^ 2 + ‖gradient f (w t ω)‖ ^ 2) μ :=
      (hg_sq_int t).add hgw_sq_int
    have h2cross_int : Integrable (fun ω ↦ 2 * ⟪gradient f (w t ω), g t ω⟫) μ :=
      hcross_int.const_mul 2
    rw [hexpand, integral_sub hsum_int h2cross_int,
      integral_add (hg_sq_int t) hgw_sq_int, integral_const_mul, hinner] at hdiff_nonneg
    have hself : ∫ ω, ⟪gradient f (w t ω), gradient f (w t ω)⟫ ∂μ =
        ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ := by
      congr 1; ext ω; exact real_inner_self_eq_norm_sq _
    rw [hself] at hdiff_nonneg
    linarith [hA3_var t]
  have hSσ : S ≤ σ ^ 2 := by
    dsimp only [S]
    have hsum : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ ≤ (T : ℝ) * σ ^ 2 := by
      calc
        ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ
          ≤ ∑ _t ∈ Finset.range T, σ ^ 2 := Finset.sum_le_sum fun t _ ↦ hgrad_le_var t
        _ = (T : ℝ) * σ ^ 2 := by simp
    have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (T : ℝ) by positivity)
    have hcancel : (1 / (T : ℝ)) * ((T : ℝ) * σ ^ 2) = σ ^ 2 := by
      field_simp
    linarith
  -- Step 3: Average Lemma 3.1 for E₂
  have hE₂_le : E₂ ≤ (2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2 := by
    dsimp only [E₂]
    have hsum : ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * ((2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2) := by
      calc
        ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ
          ≤ ∑ _t ∈ Finset.range T, ((2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2) :=
            Finset.sum_le_sum fun t _ ↦
              error_second_moment_le hδ₀ hδ₁ he₀ he_step he_m0 hg_sq_int hA3_var hA4 t
        _ = (T : ℝ) * ((2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2) := by simp
    have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (T : ℝ) by positivity)
    have hcancel : (1 / (T : ℝ)) *
        ((T : ℝ) * ((2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2)) =
        (2 * δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 * σ ^ 2 := by
      field_simp
    linarith
  -- Step 4: Average the quantization-variance / error-feedback trade-off
  have htrade : H + E₂ / (η * κ) ^ 2 ≤ (d : ℝ) := by
    have he0_int : ∫ ω, ‖e 0 ω‖ ^ 2 ∂μ = 0 := by
      have h0 : (fun ω ↦ ‖e 0 ω‖ ^ 2) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [he₀] with ω hω
        simp [hω]
      rw [integral_congr_ae h0, integral_zero]
    have he_shift : ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤
        ∑ t ∈ Finset.range T, ∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ := by
      have h1 : ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ + ∫ ω, ‖e T ω‖ ^ 2 ∂μ =
          ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖e t ω‖ ^ 2 ∂μ :=
        (Finset.sum_range_succ (fun t ↦ ∫ ω, ‖e t ω‖ ^ 2 ∂μ) T).symm
      have h2 : ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖e t ω‖ ^ 2 ∂μ =
          ∑ t ∈ Finset.range T, ∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ + ∫ ω, ‖e 0 ω‖ ^ 2 ∂μ :=
        Finset.sum_range_succ' (fun t ↦ ∫ ω, ‖e t ω‖ ^ 2 ∂μ) T
      have hT_nonneg : 0 ≤ ∫ ω, ‖e T ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    have hsum_trade : ∑ t ∈ Finset.range T,
        (∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ +
          (∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ) / (η * κ) ^ 2) ≤ (T : ℝ) * (d : ℝ) := by
      calc
        ∑ t ∈ Finset.range T,
            (∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ +
              (∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ) / (η * κ) ^ 2)
          ≤ ∑ _t ∈ Finset.range T, (d : ℝ) := by
            refine Finset.sum_le_sum fun t _ ↦
              quantError_add_error_le_dim hη hκ h𝓖
                (fun s ↦ (hw_meas s).mono (h𝓕𝓖 s))
                (fun s ↦ (he_meas s).mono (h𝓕𝓖 s))
                hg_meas hw_bool he_step hA5 hA6 t
        _ = (T : ℝ) * (d : ℝ) := by simp
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum_trade
    have hdiv_le : (∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ) / (η * κ) ^ 2 ≤
        (∑ t ∈ Finset.range T, ∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ) / (η * κ) ^ 2 :=
      div_le_div_of_nonneg_right he_shift (sq_nonneg _)
    have hcomb : (∑ t ∈ Finset.range T, ∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ) +
        (∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ) / (η * κ) ^ 2 ≤ (T : ℝ) * (d : ℝ) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 1 / (T : ℝ) by positivity)
    have hid : (1 / (T : ℝ)) *
        ((∑ t ∈ Finset.range T, ∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ) +
          (∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ) / (η * κ) ^ 2) =
        H + E₂ / (η * κ) ^ 2 := by
      dsimp only [H, E₂]
      ring
    have hcancel : (1 / (T : ℝ)) * ((T : ℝ) * (d : ℝ)) = (d : ℝ) := by field_simp
    linarith
  -- Step 5: Telescoped averaged descent with free AM-GM parameter α > 0
  have hdesc_param : ∀ α : ℝ, 0 < α →
      S ≤ A / 2 + ((L : ℝ) / 2) * σ ^ 2 * η + ((L : ℝ) / (2 * η)) * H +
        (α / 2) * S + ((L : ℝ) ^ 2 / (2 * α)) * E₂ := fun α hα ↦ by
    have hstep : ∀ t,
        η * (∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ) ≤
          ((∫ ω, f (virtualIterate w e t ω) ∂μ) - (∫ ω, f (virtualIterate w e (t + 1) ω) ∂μ)) +
          ((L : ℝ) / 2) * (∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ) +
          ((L : ℝ) / 2) * η ^ 2 * σ ^ 2 +
          η * (α / 2) * (∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ) +
          η * ((L : ℝ) ^ 2 / (2 * α)) * (∫ ω, ‖e t ω‖ ^ 2 ∂μ) := fun t ↦ by
      have hd := virtual_iterate_one_step_descent hη hκ hA1 hdiff hA2 h𝓕 h𝓖 h𝓕𝓖 hw_meas
        he_meas hg_meas he₀ he_step hw_bool hA3_unbiased hA3_var hA5 hA6 t
      have hx_meas : StronglyMeasurable[𝓕 t] (virtualIterate w e t) :=
        stronglyMeasurable_virtualIterate (hw_meas t) (he_meas t)
      have hgx_m0 : AEStronglyMeasurable (fun ω ↦ gradient f (virtualIterate w e t ω)) μ :=
        (hA2.continuous.comp_stronglyMeasurable (hx_meas.mono (h𝓕 t))).aestronglyMeasurable
      have hgw_m0 : AEStronglyMeasurable (fun ω ↦ gradient f (w t ω)) μ :=
        (hA2.continuous.comp_stronglyMeasurable ((hw_meas t).mono (h𝓕 t))).aestronglyMeasurable
      have hx_bdd := virtualIterate_ae_norm_le hη hκ he₀ he_step hw_bool hA5 t
      have hgx_bdd : ∀ᵐ ω ∂μ, ‖gradient f (virtualIterate w e t ω)‖ ≤
          ‖gradient f 0‖ + (L : ℝ) * (Real.sqrt d * (1 + η * κ)) := by
        filter_upwards [hx_bdd] with ω hx
        have h1 := grad_norm_le_of_lipschitz hA2 (virtualIterate w e t ω)
        have h2 := mul_le_mul_of_nonneg_left hx hL
        linarith
      have hgw_bdd : ∀ᵐ ω ∂μ, ‖gradient f (w t ω)‖ ≤ ‖gradient f 0‖ + (L : ℝ) * Real.sqrt d := by
        filter_upwards [hw_bool t] with ω hwb
        have h1 := grad_norm_le_of_lipschitz hA2 (w t ω)
        have h2 := mul_le_mul_of_nonneg_left (norm_le_sqrt_dim_of_bool hwb) hL
        linarith
      have hgw_sq_int : Integrable (fun ω ↦ ‖gradient f (w t ω)‖ ^ 2) μ := by
        refine Integrable.of_bound (hgw_m0.norm.pow 2)
          ((‖gradient f 0‖ + (L : ℝ) * Real.sqrt d) ^ 2) ?_
        filter_upwards [hgw_bdd] with ω h1
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (gradient f (w t ω))]
      have hinner_int : Integrable
          (fun ω ↦ ⟪gradient f (virtualIterate w e t ω), gradient f (w t ω)⟫) μ := by
        refine Integrable.of_bound (hgx_m0.inner hgw_m0)
          ((‖gradient f 0‖ + (L : ℝ) * (Real.sqrt d * (1 + η * κ))) *
            (‖gradient f 0‖ + (L : ℝ) * Real.sqrt d)) ?_
        filter_upwards [hgx_bdd, hgw_bdd] with ω h1 h2
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      have hpoint_inner : ∀ᵐ ω ∂μ,
          ‖gradient f (w t ω)‖ ^ 2 - ⟪gradient f (virtualIterate w e t ω), gradient f (w t ω)⟫ ≤
            (α / 2) * ‖gradient f (w t ω)‖ ^ 2 + ((L : ℝ) ^ 2 / (2 * α)) * ‖e t ω‖ ^ 2 := by
        filter_upwards with ω
        have hdecomp : ‖gradient f (w t ω)‖ ^ 2 -
            ⟪gradient f (virtualIterate w e t ω), gradient f (w t ω)⟫ =
            ⟪gradient f (w t ω) - gradient f (virtualIterate w e t ω), gradient f (w t ω)⟫ := by
          rw [inner_sub_left, real_inner_self_eq_norm_sq]
        rw [hdecomp]
        have hcs : ⟪gradient f (w t ω) - gradient f (virtualIterate w e t ω),
            gradient f (w t ω)⟫ ≤
            ‖gradient f (w t ω) - gradient f (virtualIterate w e t ω)‖ *
              ‖gradient f (w t ω)‖ := real_inner_le_norm _ _
        have hlip : ‖gradient f (w t ω) - gradient f (virtualIterate w e t ω)‖ ≤
            (L : ℝ) * ‖e t ω‖ := by
          have h1 := hA2.dist_le_mul (w t ω) (virtualIterate w e t ω)
          rw [dist_eq_norm, dist_eq_norm] at h1
          have hsub : w t ω - virtualIterate w e t ω = e t ω := by
            rw [virtualIterate_eq, sub_sub_cancel]
          rwa [hsub] at h1
        have hprod : ‖gradient f (w t ω) - gradient f (virtualIterate w e t ω)‖ *
            ‖gradient f (w t ω)‖ ≤ ((L : ℝ) * ‖e t ω‖) * ‖gradient f (w t ω)‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        have hy : ((L : ℝ) * ‖e t ω‖) * ‖gradient f (w t ω)‖ ≤
            (α / 2) * ‖gradient f (w t ω)‖ ^ 2 + ((L : ℝ) ^ 2 / (2 * α)) * ‖e t ω‖ ^ 2 := by
          have hsq : 0 ≤ (α * ‖gradient f (w t ω)‖ - (L : ℝ) * ‖e t ω‖) ^ 2 / (2 * α) :=
            div_nonneg (sq_nonneg _) (by linarith)
          have hid : (α / 2) * ‖gradient f (w t ω)‖ ^ 2 + ((L : ℝ) ^ 2 / (2 * α)) * ‖e t ω‖ ^ 2 -
              ((L : ℝ) * ‖e t ω‖) * ‖gradient f (w t ω)‖ =
              (α * ‖gradient f (w t ω)‖ - (L : ℝ) * ‖e t ω‖) ^ 2 / (2 * α) := by
            field_simp
            ring
          linarith
        linarith
      have hlhs_int : Integrable
          (fun ω ↦ ‖gradient f (w t ω)‖ ^ 2 -
            ⟪gradient f (virtualIterate w e t ω), gradient f (w t ω)⟫) μ :=
        hgw_sq_int.sub hinner_int
      have hrhs_int : Integrable
          (fun ω ↦ (α / 2) * ‖gradient f (w t ω)‖ ^ 2 +
            ((L : ℝ) ^ 2 / (2 * α)) * ‖e t ω‖ ^ 2) μ :=
        (hgw_sq_int.const_mul (α / 2)).add ((he_sq_int t).const_mul ((L : ℝ) ^ 2 / (2 * α)))
      have hint_inner := integral_mono_ae hlhs_int hrhs_int hpoint_inner
      rw [integral_sub hgw_sq_int hinner_int,
        integral_add (hgw_sq_int.const_mul (α / 2))
          ((he_sq_int t).const_mul ((L : ℝ) ^ 2 / (2 * α))),
        integral_const_mul, integral_const_mul] at hint_inner
      have hmul := mul_le_mul_of_nonneg_left hint_inner hη.le
      linarith
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have htele : ∑ t ∈ Finset.range T,
        ((∫ ω, f (virtualIterate w e t ω) ∂μ) - (∫ ω, f (virtualIterate w e (t + 1) ω) ∂μ)) =
        (∫ ω, f (virtualIterate w e 0 ω) ∂μ) - (∫ ω, f (virtualIterate w e T ω) ∂μ) := by
      have h := Finset.sum_range_sub' (fun t ↦ ∫ ω, f (virtualIterate w e t ω) ∂μ) T
      linarith
    have hfx0 : ∫ ω, f (virtualIterate w e 0 ω) ∂μ = f w₀ := by
      have h0 : (fun ω ↦ f (virtualIterate w e 0 ω)) =ᵐ[μ] fun _ ↦ f w₀ := by
        filter_upwards [hw₀, he₀] with ω h1 h2
        rw [virtualIterate_eq, h1, h2, Pi.zero_apply, sub_zero]
      rw [integral_congr_ae h0]
      simp
    have hfxT_ge : f_star ≤ ∫ ω, f (virtualIterate w e T ω) ∂μ := by
      have hfxT_int := integrable_obj_virtualIterate hη hκ hA1 hdiff hA2 h𝓕 hw_meas he_meas
        he₀ he_step hw_bool hA5 T
      calc
        f_star = ∫ _ω, f_star ∂μ := by simp
        _ ≤ ∫ ω, f (virtualIterate w e T ω) ∂μ :=
          integral_mono (integrable_const f_star) hfxT_int (fun ω ↦ hA1 _)
    have hsum' : η * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ) ≤
        (f w₀ - f_star) +
        ((L : ℝ) / 2) * (∑ t ∈ Finset.range T, ∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ) +
        (T : ℝ) * (((L : ℝ) / 2) * η ^ 2 * σ ^ 2) +
        η * (α / 2) * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ) +
        η * ((L : ℝ) ^ 2 / (2 * α)) * (∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hsum' hTη_pos.le
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hηne : η ≠ 0 := hη.ne'
    have hlhs : η * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ) / ((T : ℝ) * η) =
        S := by
      dsimp only [S]
      field_simp
    have hrhs : ((f w₀ - f_star) +
        ((L : ℝ) / 2) * (∑ t ∈ Finset.range T, ∫ ω, ‖quantError boolQuantizer η e g w t ω‖ ^ 2 ∂μ) +
        (T : ℝ) * (((L : ℝ) / 2) * η ^ 2 * σ ^ 2) +
        η * (α / 2) * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ) +
        η * ((L : ℝ) ^ 2 / (2 * α)) * (∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ)) /
        ((T : ℝ) * η) =
        A / 2 + ((L : ℝ) / 2) * σ ^ 2 * η + ((L : ℝ) / (2 * η)) * H +
          (α / 2) * S + ((L : ℝ) ^ 2 / (2 * α)) * E₂ := by
      dsimp only [A, S, H, E₂]
      field_simp
      ring
    linarith
  -- Step 6: Optimize α > 0 to obtain the square-root descent inequality
  have hdesc : S ≤ A / 2 + ((L : ℝ) / 2) * σ ^ 2 * η + ((L : ℝ) / (2 * η)) * H +
      (L : ℝ) * Real.sqrt E₂ * Real.sqrt S := by
    by_cases hE0 : (L : ℝ) ^ 2 * E₂ = 0
    · have hroot0 : (L : ℝ) * Real.sqrt E₂ * Real.sqrt S = 0 := by
        rcases mul_eq_zero.mp hE0 with hL0 | hE20
        · rw [sq_eq_zero_iff.mp hL0, zero_mul, zero_mul]
        · rw [hE20, Real.sqrt_zero, mul_zero, zero_mul]
      rw [hroot0, add_zero]
      by_contra hgt
      push Not at hgt
      set gap := S - (A / 2 + ((L : ℝ) / 2) * σ ^ 2 * η + ((L : ℝ) / (2 * η)) * H)
      have hgap : 0 < gap := sub_pos.mpr hgt
      have hS_pos : 0 < S := by
        have hH_nonneg : 0 ≤ H := mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        have : 0 ≤ A / 2 + ((L : ℝ) / 2) * σ ^ 2 * η + ((L : ℝ) / (2 * η)) * H := by positivity
        linarith
      have hα_pos : 0 < gap / S := div_pos hgap hS_pos
      have h1 := hdesc_param (gap / S) hα_pos
      have hterm0 : ((L : ℝ) ^ 2 / (2 * (gap / S))) * E₂ = 0 := by
        have : ((L : ℝ) ^ 2 / (2 * (gap / S))) * E₂ = ((L : ℝ) ^ 2 * E₂) / (2 * (gap / S)) := by
          ring
        rw [this, hE0, zero_div]
      have hterm1 : (gap / S / 2) * S = gap / 2 := by
        have hSne : S ≠ 0 := hS_pos.ne'
        field_simp
      have hgap_def : gap = S - (A / 2 + ((L : ℝ) / 2) * σ ^ 2 * η + ((L : ℝ) / (2 * η)) * H) :=
        rfl
      linarith
    · rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
      · rw [← hS0]
        have hH_nonneg : 0 ≤ H := mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        positivity
      · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne hL (fun h ↦ hE0 (by simp [← h]))
        have hE₂_pos : 0 < E₂ := lt_of_le_of_ne hE₂_nonneg (fun h ↦ hE0 (by simp [← h]))
        set α : ℝ := (L : ℝ) * Real.sqrt E₂ / Real.sqrt S
        have hα_pos : 0 < α := div_pos (mul_pos hL_pos (Real.sqrt_pos.mpr hE₂_pos))
          (Real.sqrt_pos.mpr hS_pos)
        have h1 := hdesc_param α hα_pos
        have hid : (α / 2) * S + ((L : ℝ) ^ 2 / (2 * α)) * E₂ =
            (L : ℝ) * Real.sqrt E₂ * Real.sqrt S := by
          dsimp only [α]
          have hSsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_nonneg
          have hEsq : Real.sqrt E₂ ^ 2 = E₂ := Real.sq_sqrt hE₂_nonneg
          have h1ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
          have h2ne : Real.sqrt E₂ ≠ 0 := (Real.sqrt_pos.mpr hE₂_pos).ne'
          have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
          field_simp
          nlinarith
        linarith
  -- Step 7: Apply the activation threshold and pure algebraic bound
  have hηκ : 0 < S → 1 ≤ η * κ := fun hSp ↦
    one_le_step_mul_bound_of_grad_pos hη hδ₁ hκ hA2 h𝓕 h𝓖 hw_meas hg_meas he₀ he_step
      hw_bool hA3_unbiased hA4 hA5 hSp
  exact algebraic_convergence_bound hL hη hδ₀ hδ₁ hκ hA_nonneg hS_nonneg hE₂_nonneg
    hSσ hηκ hE₂_le htrade hdesc

/-- **Theorem 3.1** (`theorem:cvgquant`, `main.tex:267-274`):
Under Assumptions A.1 through A.6 with the Boolean Logic quantizer `boolQuantizer` (`eq:quantizers`,
`main.tex:215`), Boolean weights `w_t ∈ {-1, +1}^d`, and initialization `e_0 = 0`,
for any horizon `T ≥ 1`:
`(1 / T) * ∑_{t=0}^{T-1} 𝔼[‖∇ f(w_t)‖^2] ≤ A* / (T * η) + B* * η + C* * η^2 + L * r_d`
where `A* = 2 * (f(w₀) - f_*)`, `B* = 2 * L * σ^2`, `C* = 4 * L^2 * σ^2 * δ / (1 - δ)^2`,
and `r_d = d * κ / 2`. -/
theorem boolean_logic_convergence
    (hη : 0 < η) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hκ : 0 < κ)
    (hA1 : ∀ x, f_star ≤ f x)
    (hdiff : Differentiable ℝ f) (hA2 : LipschitzWith L (gradient f))
    (h𝓕 : ∀ t, 𝓕 t ≤ m0) (h𝓖 : ∀ t, 𝓖 t ≤ m0) (h𝓕𝓖 : ∀ t, 𝓕 t ≤ 𝓖 t)
    (hw_meas : ∀ t, StronglyMeasurable[𝓕 t] (w t))
    (he_meas : ∀ t, StronglyMeasurable[𝓕 t] (e t))
    (hg_meas : ∀ t, StronglyMeasurable[𝓖 t] (g t))
    (hw₀ : w 0 =ᵐ[μ] fun _ ↦ w₀)
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA3_unbiased : ∀ t, μ[g t | 𝓕 t] =ᵐ[μ] fun ω ↦ gradient f (w t ω))
    (hA3_var : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hA4 : ∀ t, ∀ᵐ ω ∂μ,
      ‖quantizedUpdate boolQuantizer η e g w t ω - accumulator η e g t ω‖ ^ 2 ≤
        δ * ‖accumulator η e g t ω‖ ^ 2)
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (hA6 : ∀ t, μ[w (t + 1) | 𝓖 t] =ᵐ[μ] preQuantWeight boolQuantizer η e g w t)
    {T : ℕ} (hT : 0 < T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ ≤
      2 * (f w₀ - f_star) / ((T : ℝ) * η) +
      2 * (L : ℝ) * σ ^ 2 * η +
      4 * (L : ℝ) ^ 2 * σ ^ 2 * (δ / (1 - δ) ^ 2) * η ^ 2 +
      (L : ℝ) * ((d : ℝ) * κ / 2) := by
  have h := boolean_logic_convergence_sharpened hη hδ₀ hδ₁ hκ hA1 hdiff hA2 h𝓕 h𝓖 h𝓕𝓖
    hw_meas he_meas hg_meas hw₀ he₀ he_step hw_bool hA3_unbiased hA3_var hA4 hA5 hA6 hT
  have hC : 2 * (L : ℝ) ^ 2 * σ ^ 2 * (δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 ≤
      4 * (L : ℝ) ^ 2 * σ ^ 2 * (δ / (1 - δ) ^ 2) * η ^ 2 := by
    have h1 : δ * (1 + δ) ≤ 2 * δ := by nlinarith
    have h2 : δ * (1 + δ) / (1 - δ) ^ 2 ≤ (2 * δ) / (1 - δ) ^ 2 :=
      div_le_div_of_nonneg_right h1 (sq_nonneg _)
    have h3 : 2 * (L : ℝ) ^ 2 * σ ^ 2 * (δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 ≤
        2 * (L : ℝ) ^ 2 * σ ^ 2 * ((2 * δ) / (1 - δ) ^ 2) * η ^ 2 := by
      have hcoeff : 0 ≤ 2 * (L : ℝ) ^ 2 * σ ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hcoeff) (sq_nonneg η)
    have h4 : 2 * (L : ℝ) ^ 2 * σ ^ 2 * ((2 * δ) / (1 - δ) ^ 2) * η ^ 2 =
        4 * (L : ℝ) ^ 2 * σ ^ 2 * (δ / (1 - δ) ^ 2) * η ^ 2 := by ring
    linarith
  linarith

/-- Proof-conclusion form of Theorem 3.1 (`main.tex:404,409`), averaging over `t = 0, ..., T`
with error floor `2 * L * d * κ` and error-feedback term
`2 * L^2 * σ^2 * (δ * (1 + δ) / (1 - δ)^2) * η^2`. -/
theorem boolean_logic_convergence_proof_form
    (hη : 0 < η) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hκ : 0 < κ)
    (hA1 : ∀ x, f_star ≤ f x)
    (hdiff : Differentiable ℝ f) (hA2 : LipschitzWith L (gradient f))
    (h𝓕 : ∀ t, 𝓕 t ≤ m0) (h𝓖 : ∀ t, 𝓖 t ≤ m0) (h𝓕𝓖 : ∀ t, 𝓕 t ≤ 𝓖 t)
    (hw_meas : ∀ t, StronglyMeasurable[𝓕 t] (w t))
    (he_meas : ∀ t, StronglyMeasurable[𝓕 t] (e t))
    (hg_meas : ∀ t, StronglyMeasurable[𝓖 t] (g t))
    (hw₀ : w 0 =ᵐ[μ] fun _ ↦ w₀)
    (he₀ : e 0 =ᵐ[μ] 0)
    (he_step : ∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
      accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω)
    (hw_bool : ∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω))
    (hA3_unbiased : ∀ t, μ[g t | 𝓕 t] =ᵐ[μ] fun ω ↦ gradient f (w t ω))
    (hA3_var : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hA4 : ∀ t, ∀ᵐ ω ∂μ,
      ‖quantizedUpdate boolQuantizer η e g w t ω - accumulator η e g t ω‖ ^ 2 ≤
        δ * ‖accumulator η e g t ω‖ ^ 2)
    (hA5 : ∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ)
    (hA6 : ∀ t, μ[w (t + 1) | 𝓖 t] =ᵐ[μ] preQuantWeight boolQuantizer η e g w t)
    (T : ℕ) :
    (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ ≤
      2 * (f w₀ - f_star) / (η * ((T + 1 : ℕ) : ℝ)) +
      2 * (L : ℝ) * σ ^ 2 * η +
      2 * (L : ℝ) ^ 2 * σ ^ 2 * (δ * (1 + δ) / (1 - δ) ^ 2) * η ^ 2 +
      2 * (L : ℝ) * (d : ℝ) * κ := by
  have h := boolean_logic_convergence_sharpened hη hδ₀ hδ₁ hκ hA1 hdiff hA2 h𝓕 h𝓖 h𝓕𝓖
    hw_meas he_meas hg_meas hw₀ he₀ he_step hw_bool hA3_unbiased hA3_var hA4 hA5 hA6
    (Nat.succ_pos T)
  have hfloor : (L : ℝ) * ((d : ℝ) * κ / 2) ≤ 2 * (L : ℝ) * (d : ℝ) * κ := by
    have : 0 ≤ (L : ℝ) * (d : ℝ) * κ := by positivity
    linarith
  have hmul_comm : ((T + 1 : ℕ) : ℝ) * η = η * ((T + 1 : ℕ) : ℝ) := mul_comm _ _
  rw [hmul_comm] at h
  linarith

end Convergence

end Papers.arxiv_2401_16418

end

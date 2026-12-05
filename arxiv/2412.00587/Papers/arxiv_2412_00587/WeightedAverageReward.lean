module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2412_00587.AverageRewardUE
public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.TotalVariation

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Weighted Total-Variation Contraction and `V`-Norm Ergodicity (Remark 1)

Formalizes Remark 1 (`main.tex` lines 248–256) from Lukasz Stettner, *Stability of long run
functionals with respect to stationary Markov controls* (`arXiv:2412.00587`), proven under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Derivation of `∀ x a, Integrable V (P (x, a))` directly from the Lebesgue `∫⁻` weighted
  Dobrushin contraction (`main.tex` line 250) and single-state anchor bound
  `∃ x₀ M₀, ∀ a, ∫⁻ V dP^a(x₀, ·) ≤ ENNReal.ofReal M₀` (`main.tex` line 252).
* One-step and measure-level `weightedTVDist V` contraction, Foster–Lyapunov drift bounds,
  geometric ergodicity, existence and uniqueness of the invariant probability measure `π^u`,
  total-variation convergence `π^{u_n} → π^u`, and average-reward continuity `J_x(u_n) → J_x(u)`
  under `(m1)`.
* Joint nontrivial non-vacuity witness `weightedStability_nonvacuous_nat` on `E = ℕ` and
  `U = Set.Icc (0 : ℝ) 1` with non-constant weight `V y = y + 1` and contraction factor
  `Δ = 1 / 2`.

## Main declarations

* `Papers.arxiv_2412_00587.integrable_of_weighted_tv`: derives `∀ x a, Integrable V (P (x, a))`
  from the `∫⁻` weighted contraction and anchor hypotheses.
* `Papers.arxiv_2412_00587.abs_integral_sub_integral_le_of_weighted_tv`,
  `Papers.arxiv_2412_00587.weightedTVDist_kernel_le_of_weighted_tv`,
  `Papers.arxiv_2412_00587.weightedTVDist_bind_controlledKernel_le`: one-step and measure-level
  weighted Dobrushin contraction (`main.tex` line 250).
* `Papers.arxiv_2412_00587.integral_controlledKernel_le_of_weighted_tv`,
  `Papers.arxiv_2412_00587.integrable_iter_controlledKernel_of_weighted_tv`,
  `Papers.arxiv_2412_00587.integral_iter_controlledKernel_le_of_weighted_tv`,
  `Papers.arxiv_2412_00587.weightedErgodicityConst`,
  `Papers.arxiv_2412_00587.weightedTVDist_iter_controlledKernel_add_le`,
  `Papers.arxiv_2412_00587.tvDist_iter_controlledKernel_add_le`: Foster–Lyapunov drift bounds
  and geometric Cauchy rates (`main.tex` lines 252–254).
* `Papers.arxiv_2412_00587.weightedInvariantMeasure`,
  `Papers.arxiv_2412_00587.invariant_weightedInvariantMeasure`,
  `Papers.arxiv_2412_00587.unique_weightedInvariantMeasure`,
  `Papers.arxiv_2412_00587.tvDist_iter_controlledKernel_weightedInvariantMeasure_le`,
  `Papers.arxiv_2412_00587.abs_iter_controlledKernel_sub_weightedInvariantMeasure_le`,
  `Papers.arxiv_2412_00587.averageRewardFunctional_eq_integral_weightedInvariantMeasure`,
  `Papers.arxiv_2412_00587.tendsto_weightedInvariantMeasure_tvDist`,
  `Papers.arxiv_2412_00587.tendsto_weightedInvariantMeasure_iSup_abs`,
  `Papers.arxiv_2412_00587.tendsto_averageRewardFunctional_of_weighted_UE`: invariant measure,
  geometric `V`-norm ergodicity, and stability under `(m1)`.
* `Papers.arxiv_2412_00587.weightedStability_nonvacuous_nat`: nontrivial joint witness on `ℕ`.

## Source correspondence

`main.tex` (`arXiv:2412.00587`):
* Section 2, Remark 1 (lines 248–256): all declarations above.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Integrability from Lebesgue Weighted Contraction and Anchor Bound -/

section WeightedErgodicity

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

private lemma one_le_bound_of_weighted_tv
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_one : ∀ y, 1 ≤ V y)
    {x₀ : E} {M₀ : ℝ}
    (hM₀ : ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (a : U) : 1 ≤ M₀ := by
  have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) := by
    calc
      (1 : ℝ≥0∞) = (P (x₀, a)) Set.univ := measure_univ.symm
      _ = ∫⁻ _, (1 : ℝ≥0∞) ∂(P (x₀, a)) := by simp
      _ ≤ ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) :=
          lintegral_mono fun y ↦ by simpa using ENNReal.ofReal_le_ofReal (hV_one y)
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M₀ := h1.trans (hM₀ a)
  have hM0_nonneg : 0 ≤ M₀ := by
    by_contra! hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le] at h2
    exact absurd h2 (by norm_num)
  rw [← ENNReal.ofReal_one] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hM0_nonneg).mp h2

private lemma withDensity_rnDeriv_eq_and_integrable (σ ρ : Measure E) [IsFiniteMeasure σ]
    (hle : ρ ≤ σ) {f : E → ℝ} (hf : Integrable f ρ) :
    Integrable (fun y ↦ (ρ.rnDeriv σ y).toReal * f y) σ ∧
      ∫ y, f y ∂ρ = ∫ y, (ρ.rnDeriv σ y).toReal * f y ∂σ := by
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le σ hle
  have hwd := Measure.withDensity_rnDeriv_eq ρ σ (Measure.absolutelyContinuous_of_le hle)
  have hlt := Measure.rnDeriv_lt_top ρ σ
  refine ⟨((integrable_withDensity_iff (Measure.measurable_rnDeriv ρ σ) hlt).mp
    (by rwa [hwd])).congr (Eventually.of_forall fun _ ↦ mul_comm _ _), ?_⟩
  conv_lhs => rw [← hwd]
  simpa only [smul_eq_mul] using
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ρ σ) hlt f

/-- **Derived `V`-integrability (`main.tex` lines 250–252)**: under the Lebesgue `∫⁻` weighted
contraction hypothesis and the single-state anchor bound `∃ x₀ M₀, ∀ a, ∫⁻ V dP^a(x₀, ·) ≤ M₀`,
`V` is Bochner-integrable against `P (x, a)` for every state `x` and control `a`. -/
theorem integrable_of_weighted_tv
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (x : E) (a : U) :
    Integrable V (P (x, a)) := by
  obtain ⟨x₀, M₀, hM₀_spec⟩ := hM₀
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hV_one y)
  let μ := P (x, a); let ν := P (x₀, a); let σ := μ + ν
  let p := μ.rnDeriv σ; let q := ν.rnDeriv σ
  have hμ_wd : σ.withDensity p = μ := Measure.withDensity_rnDeriv_eq μ σ
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hν_wd : σ.withDensity q = ν := Measure.withDensity_rnDeriv_eq ν σ
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  have hp_lt : ∀ᵐ y ∂σ, p y < ∞ := Measure.rnDeriv_lt_top μ σ
  have hq_lt : ∀ᵐ y ∂σ, q y < ∞ := Measure.rnDeriv_lt_top ν σ
  have hV_enn : Measurable (fun y ↦ ENNReal.ofReal (V y)) :=
    ENNReal.measurable_ofReal.comp hV_meas
  have hμ_eq : ∫⁻ y, ENNReal.ofReal (V y) ∂μ = ∫⁻ y, p y * ENNReal.ofReal (V y) ∂σ := by
    conv_lhs => rw [← hμ_wd]
    exact lintegral_withDensity_eq_lintegral_mul₀
      (Measure.measurable_rnDeriv μ σ).aemeasurable hV_enn.aemeasurable
  have hν_eq : ∫⁻ y, ENNReal.ofReal (V y) ∂ν = ∫⁻ y, q y * ENNReal.ofReal (V y) ∂σ := by
    conv_lhs => rw [← hν_wd]
    exact lintegral_withDensity_eq_lintegral_mul₀
      (Measure.measurable_rnDeriv ν σ).aemeasurable hV_enn.aemeasurable
  have hae_le : (fun y ↦ p y * ENNReal.ofReal (V y)) ≤ᵐ[σ]
      fun y ↦ q y * ENNReal.ofReal (V y) +
        ENNReal.ofReal (V y * |(p y).toReal - (q y).toReal|) := by
    filter_upwards [hp_lt, hq_lt] with y hpy hqy
    have hpt : (p y).toReal ≤ (q y).toReal + |(p y).toReal - (q y).toReal| := by
      linarith [le_abs_self ((p y).toReal - (q y).toReal)]
    have hmul : V y * (p y).toReal ≤
        V y * (q y).toReal + V y * |(p y).toReal - (q y).toReal| :=
      (mul_le_mul_of_nonneg_left hpt (hV0 y)).trans_eq (by ring)
    calc
      p y * ENNReal.ofReal (V y)
        = ENNReal.ofReal (V y * (p y).toReal) := by
            rw [ENNReal.ofReal_mul (hV0 y), ENNReal.ofReal_toReal hpy.ne, mul_comm]
      _ ≤ ENNReal.ofReal (V y * (q y).toReal + V y * |(p y).toReal - (q y).toReal|) :=
            ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal (V y * (q y).toReal) +
            ENNReal.ofReal (V y * |(p y).toReal - (q y).toReal|) :=
            ENNReal.ofReal_add (mul_nonneg (hV0 y) ENNReal.toReal_nonneg)
              (mul_nonneg (hV0 y) (abs_nonneg _))
      _ = q y * ENNReal.ofReal (V y) +
            ENNReal.ofReal (V y * |(p y).toReal - (q y).toReal|) := by
            rw [ENNReal.ofReal_mul (hV0 y), ENNReal.ofReal_toReal hqy.ne, mul_comm (q y)]
  have hM0_nn : 0 ≤ M₀ := zero_le_one.trans (one_le_bound_of_weighted_tv P V hV_one hM₀_spec a)
  have hΔV_nn : 0 ≤ Δ * (V x + V x₀) := mul_nonneg hΔ0 (add_nonneg (hV0 x) (hV0 x₀))
  have hlint_le : ∫⁻ y, ENNReal.ofReal (V y) ∂μ ≤
      ENNReal.ofReal (M₀ + Δ * (V x + V x₀)) := by
    rw [hμ_eq]
    calc
      ∫⁻ y, p y * ENNReal.ofReal (V y) ∂σ
        ≤ ∫⁻ y, (q y * ENNReal.ofReal (V y) +
            ENNReal.ofReal (V y * |(p y).toReal - (q y).toReal|)) ∂σ :=
            lintegral_mono_ae hae_le
      _ = (∫⁻ y, q y * ENNReal.ofReal (V y) ∂σ) +
            ∫⁻ y, ENNReal.ofReal (V y * |(p y).toReal - (q y).toReal|) ∂σ :=
            lintegral_add_left ((Measure.measurable_rnDeriv ν σ).mul hV_enn) _
      _ = (∫⁻ y, ENNReal.ofReal (V y) ∂ν) +
            ∫⁻ y, ENNReal.ofReal (V y * |(p y).toReal - (q y).toReal|) ∂σ := by rw [hν_eq]
      _ ≤ ENNReal.ofReal M₀ + ENNReal.ofReal (Δ * (V x + V x₀)) :=
            add_le_add (hM₀_spec a) (hW_contr x x₀ a a)
      _ = ENNReal.ofReal (M₀ + Δ * (V x + V x₀)) := (ENNReal.ofReal_add hM0_nn hΔV_nn).symm
  have hfin : ∫⁻ y, ‖V y‖ₑ ∂μ < ∞ := by
    have heq : (fun y ↦ ‖V y‖ₑ) = fun y ↦ ENNReal.ofReal (V y) := funext fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hV0 y)]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  exact ⟨hV_meas.aestronglyMeasurable, hfin⟩

private lemma bochner_hM₀_of_lintegral
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_one : ∀ y, 1 ≤ V y)
    (hV_int : ∀ x a, Integrable V (P (x, a))) {x₀ : E} {M₀ : ℝ}
    (hM₀ : ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀) :
    ∀ a, ∫ y, V y ∂(P (x₀, a)) ≤ M₀ := fun a ↦ by
  have h1le : 1 ≤ M₀ := one_le_bound_of_weighted_tv P V hV_one hM₀ a
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hV_one y)
  have hle := hM₀ a
  rw [← ofReal_integral_eq_lintegral_ofReal (hV_int x₀ a) (ae_of_all _ hV0)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans h1le)).mp hle

private lemma integrable_V_mul_abs_rnDeriv_sub {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {V : E → ℝ} (hV_meas : Measurable V) (hV0 : ∀ y, 0 ≤ V y)
    (hVμ : Integrable V μ) (hVν : Integrable V ν) :
    Integrable (fun y ↦ V y * |(μ.rnDeriv (μ + ν) y).toReal - (ν.rnDeriv (μ + ν) y).toReal|)
      (μ + ν) := by
  let σ := μ + ν
  have hV1 := (withDensity_rnDeriv_eq_and_integrable σ μ (Measure.le_add_right le_rfl) hVμ).1
  have hV2 := (withDensity_rnDeriv_eq_and_integrable σ ν (Measure.le_add_left le_rfl) hVν).1
  refine (hV1.add hV2).mono' (hV_meas.mul (continuous_abs.measurable.comp
    ((Measure.measurable_rnDeriv μ σ).ennreal_toReal.sub
      (Measure.measurable_rnDeriv ν σ).ennreal_toReal))).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have hab : |(μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal| ≤
      (μ.rnDeriv σ y).toReal + (ν.rnDeriv σ y).toReal :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 y), abs_abs]
  exact (mul_le_mul_of_nonneg_left hab (hV0 y)).trans_eq (by rw [Pi.add_apply]; ring)

private lemma bochner_hW_contr_of_lintegral
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) (hV_int : ∀ x a, Integrable V (P (x, a)))
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x'))) :
    ∀ x x' a a',
      ∫ y, V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
          ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|
        ∂(P (x, a) + P (x', a')) ≤ Δ * (V x + V x') := by
  intro x x' a a'
  let μ := P (x, a); let ν := P (x', a'); let σ := μ + ν
  have hmaj_int := integrable_V_mul_abs_rnDeriv_sub hV_meas
    (fun y ↦ zero_le_one.trans (hV_one y)) (hV_int x a) (hV_int x' a')
  have hnn : ∀ y, 0 ≤ V y * |(μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal| := fun y ↦
    mul_nonneg (zero_le_one.trans (hV_one y)) (abs_nonneg _)
  have hle := hW_contr x x' a a'
  rw [← ofReal_integral_eq_lintegral_ofReal hmaj_int (ae_of_all _ hnn)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΔ0 (by linarith [hV_one x, hV_one x']))).mp hle

/-! ### Weighted Dobrushin Contraction and Drift Bounds (`main.tex` lines 250–254) -/

/-- **One-step weighted Dobrushin inequality (`main.tex` line 250)**: if `V : E → [1, ∞)` is
measurable and the weighted total-variation integral of `V` against `P^a(x, ·) - P^{a'}(x', ·)` is
bounded by `Δ * (V x + V x')`, then `|∫ V dP^a(x, ·) - ∫ V dP^{a'}(x', ·)| ≤ Δ * (V x + V x')`. -/
theorem abs_integral_sub_integral_le_of_weighted_tv
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (V : E → ℝ) (hV_meas : Measurable V) (hV_one : ∀ y, 1 ≤ V y)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (x x' : E) (a a' : U) :
    |∫ y, V y ∂(P (x, a)) - ∫ y, V y ∂(P (x', a'))| ≤ Δ * (V x + V x') := by
  have hW_int := integrable_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀
  have hW_contr_b := bochner_hW_contr_of_lintegral P V hV_meas hV_one hW_int hΔ0 hW_contr
  let μ := P (x, a); let ν := P (x', a'); let σ := μ + ν
  have h1 := withDensity_rnDeriv_eq_and_integrable σ μ (Measure.le_add_right le_rfl) (hW_int x a)
  have h2 := withDensity_rnDeriv_eq_and_integrable σ ν (Measure.le_add_left le_rfl) (hW_int x' a')
  have hsub_eq : ∫ y, V y ∂μ - ∫ y, V y ∂ν =
      ∫ y, ((μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal) * V y ∂σ := by
    rw [h1.2, h2.2, ← integral_sub h1.1 h2.1]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  have habs_le : |∫ y, V y ∂μ - ∫ y, V y ∂ν| ≤
      ∫ y, V y * |(μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal| ∂σ := by
    rw [hsub_eq]
    calc
      |∫ y, ((μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal) * V y ∂σ|
        ≤ ∫ y, |((μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal) * V y| ∂σ :=
          abs_integral_le_integral_abs
      _ = ∫ y, V y * |(μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal| ∂σ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          have hVy : 0 ≤ V y := zero_le_one.trans (hV_one y)
          dsimp only; rw [abs_mul, abs_of_nonneg hVy, mul_comm]
  exact habs_le.trans (hW_contr_b x x' a a')

/-- **One-step weighted total-variation bound (`main.tex` line 250)**: under the weighted Dobrushin
contraction hypothesis for `V : E → [1, ∞)`,
`weightedTVDist V (P (x, a)) (P (x', a')) ≤ Δ * (V x + V x')`. -/
theorem weightedTVDist_kernel_le_of_weighted_tv
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (x x' : E) (a a' : U) :
    weightedTVDist V (P (x, a)) (P (x', a')) ≤ Δ * (V x + V x') := by
  have hV_int := integrable_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀
  have hW_contr_b := bochner_hW_contr_of_lintegral P V hV_meas hV_one hV_int hΔ0 hW_contr
  have hnn : 0 ≤ Δ * (V x + V x') := mul_nonneg hΔ0 (by linarith [hV_one x, hV_one x'])
  refine (weightedTVDist_le_iff (hV_int x a) (hV_int x' a') hnn).mpr fun h hm hle ↦ ?_
  let μ := P (x, a); let ν := P (x', a'); let σ := μ + ν
  have h1 := withDensity_rnDeriv_eq_and_integrable σ μ (Measure.le_add_right le_rfl)
    ((hV_int x a).mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ by simpa using hle y))
  have h2 := withDensity_rnDeriv_eq_and_integrable σ ν (Measure.le_add_left le_rfl)
    ((hV_int x' a').mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ by simpa using hle y))
  have hmaj_int := integrable_V_mul_abs_rnDeriv_sub hV_meas
    (fun y ↦ zero_le_one.trans (hV_one y)) (hV_int x a) (hV_int x' a')
  rw [show ∫ y, h y ∂μ - ∫ y, h y ∂ν =
      ∫ y, ((μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal) * h y ∂σ from by
    rw [h1.2, h2.2, ← integral_sub h1.1 h2.1]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)]
  calc |∫ y, ((μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal) * h y ∂σ|
      ≤ ∫ y, |((μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal) * h y| ∂σ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, V y * |(μ.rnDeriv σ y).toReal - (ν.rnDeriv σ y).toReal| ∂σ := by
        refine integral_mono ((h1.1.sub h2.1).congr (Eventually.of_forall fun y ↦ by
          rw [Pi.sub_apply]; ring)).norm hmaj_int fun y ↦ ?_
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hle y) (abs_nonneg _)
    _ ≤ Δ * (V x + V x') := hW_contr_b x x' a a'

private lemma integrable_bind_of_drift {κ : Kernel E E} {V : E → ℝ} (hV_meas : Measurable V)
    (hV0 : ∀ y, 0 ≤ V y) {Δ K₀ : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ Δ * V x + K₀)
    {μ : Measure E} [IsFiniteMeasure μ] (hVμ : Integrable V μ) :
    Integrable V (μ.bind κ) := by
  refine (Measure.integrable_bind_iff κ.measurable hV_meas.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x ↦ (hdrift x).1, ((hVμ.const_mul Δ).add (integrable_const K₀)).mono'
      hV_meas.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)⟩
  have hnorm_eq : (∫ y, ‖V y‖ ∂κ x) = ∫ y, V y ∂κ x := integral_congr_ae
    (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hV0 y)])
  rw [Real.norm_eq_abs, hnorm_eq, abs_of_nonneg (integral_nonneg hV0)]
  exact (hdrift x).2

private lemma integrable_iter_comp_of_drift {κ : Kernel E E} [IsMarkovKernel κ]
    {V : E → ℝ} (hV_meas : Measurable V) (hV0 : ∀ y, 0 ≤ V y) {Δ K₀ : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ Δ * V x + K₀)
    {μ : Measure E} [IsFiniteMeasure μ] (hVμ : Integrable V μ) (k : ℕ) :
    Integrable V ((κ ^ k : Kernel E E) ∘ₘ μ) := by
  induction k with
  | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp]; exact hVμ
  | succ k ih =>
    rw [show (κ ^ (k + 1) : Kernel E E) = κ ∘ₖ (κ ^ k) from pow_succ' κ k, ← Measure.comp_assoc]
    exact integrable_bind_of_drift hV_meas hV0 hdrift ih

private lemma controlledKernel_drift_of_point
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (x₀ x : E) :
    Integrable V (controlledKernel P u hu x) ∧
      ∫ y, V y ∂(controlledKernel P u hu x) ≤
        Δ * V x + (∫ y, V y ∂(controlledKernel P u hu x₀) + Δ * V x₀) := by
  have hV_int := integrable_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀
  refine ⟨by simp only [controlledKernel_apply]; exact hV_int x (u x), ?_⟩
  simp only [controlledKernel_apply]
  linarith [(abs_sub_le_iff.mp (abs_integral_sub_integral_le_of_weighted_tv P V hV_meas hV_one
    hΔ0 hW_contr hM₀ x x₀ (u x) (u x₀))).1]

/-- **Measure-level weighted total-variation contraction (`main.tex` line 250)**: for any measurable
control `u` and probability measures `μ₁, μ₂` with finite `V`-moment, pushing forward along
`κ := controlledKernel P u hu` contracts `weightedTVDist V` by at most `Δ`. -/
theorem weightedTVDist_bind_controlledKernel_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u)
    (μ₁ μ₂ : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV₁ : Integrable V μ₁) (hV₂ : Integrable V μ₂) :
    weightedTVDist V (μ₁.bind (controlledKernel P u hu))
        (μ₂.bind (controlledKernel P u hu)) ≤
      Δ * weightedTVDist V μ₁ μ₂ := by
  set κ := controlledKernel P u hu
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hV_one y)
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ₁
  have hdrift := controlledKernel_drift_of_point P V hV_meas hV_one hΔ0 hW_contr hM₀ u hu x₀
  set σ : Measure E := μ₁ ⊓ μ₂; set P' : Measure E := μ₁ - σ; set N' : Measure E := μ₂ - σ
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ₁ inf_le_left
  have : IsFiniteMeasure P' := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have : IsFiniteMeasure N' := isFiniteMeasure_of_le μ₂ Measure.sub_le
  set π : Measure (E × E) := (P' univ)⁻¹ • P'.prod N'
  have hπ : IsCoupling π P' N' := isCoupling_inv_smul_prod (sub_inf_univ_eq (by simp))
  have hV1k := integrable_bind_of_drift hV_meas hV0 hdrift hV₁
  have hV2k := integrable_bind_of_drift hV_meas hV0 hdrift hV₂
  have hVP' : Integrable V P' := hV₁.mono_measure Measure.sub_le
  have hVN' : Integrable V N' := hV₂.mono_measure Measure.sub_le
  refine (weightedTVDist_le_iff hV1k hV2k
    (mul_nonneg hΔ0 (weightedTVDist_nonneg V μ₁ μ₂))).mpr fun h hm hle ↦ ?_
  have hh_mk : ∀ {ν : Measure E}, Integrable V ν → Integrable h ν := fun hVν ↦
    hVν.mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hle y)
  have hhσk := hh_mk
    (integrable_bind_of_drift hV_meas hV0 hdrift (hV₁.mono_measure (inf_le_left : σ ≤ μ₁)))
  have hhP'k := hh_mk (integrable_bind_of_drift hV_meas hV0 hdrift hVP')
  have hhN'k := hh_mk (integrable_bind_of_drift hV_meas hV0 hdrift hVN')
  let g : E → ℝ := fun x ↦ ∫ z, h z ∂κ x
  have hgm : StronglyMeasurable g := hm.stronglyMeasurable.integral_kernel
  have hdiff : ∫ z, h z ∂(μ₁.bind κ) - ∫ z, h z ∂(μ₂.bind κ) =
      ∫ x, g x ∂P' - ∫ y, g y ∂N' := by
    rw [show μ₁ = σ + P' from (Measure.sub_add_cancel_of_le inf_le_left).symm.trans (add_comm P' σ),
      show μ₂ = σ + N' from (Measure.sub_add_cancel_of_le inf_le_right).symm.trans (add_comm N' σ),
      Measure.comp_add, Measure.comp_add,
      integral_add_measure hhσk hhP'k, integral_add_measure hhσk hhN'k,
      Measure.integral_bind κ.aemeasurable hhP'k, Measure.integral_bind κ.aemeasurable hhN'k]
    ring
  have hg1π := hπ.integrable_comp_fst (Measure.integrable_integral_bind κ.measurable hhP'k)
  have hg2π := hπ.integrable_comp_snd (Measure.integrable_integral_bind κ.measurable hhN'k)
  have hV1π := hπ.integrable_comp_fst hVP'; have hV2π := hπ.integrable_comp_snd hVN'
  have hpt_g : ∀ p : E × E, |g p.1 - g p.2| ≤ Δ * (V p.1 + V p.2) := fun p ↦
    (abs_integral_sub_le_weightedTVDist (hdrift p.1).1 (hdrift p.2).1 hm hle).trans <| by
      simp only [controlledKernel_apply]
      exact weightedTVDist_kernel_le_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀
        p.1 p.2 (u p.1) (u p.2)
  rw [hdiff, ← hπ.integral_comp_fst hgm.aestronglyMeasurable,
    ← hπ.integral_comp_snd hgm.aestronglyMeasurable, ← integral_sub hg1π hg2π]
  calc |∫ p, (g p.1 - g p.2) ∂π|
      ≤ ∫ p, |g p.1 - g p.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ p, Δ * (V p.1 + V p.2) ∂π :=
        integral_mono (hg1π.sub hg2π).norm ((hV1π.add hV2π).const_mul Δ) hpt_g
    _ = Δ * (∫ x, V x ∂P' + ∫ y, V y ∂N') := by
        rw [integral_const_mul, integral_add hV1π hV2π,
          hπ.integral_comp_fst hV_meas.aestronglyMeasurable,
          hπ.integral_comp_snd hV_meas.aestronglyMeasurable]
    _ = Δ * weightedTVDist V μ₁ μ₂ := by
        rw [weightedTVDist_eq_integral_sub_inf hV_meas hV0 hV₁ hV₂]

private lemma weightedTVDist_iter_controlledKernel_comp_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (μ₁ μ₂ : Measure E)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV₁ : Integrable V μ₁) (hV₂ : Integrable V μ₂) (k : ℕ) :
    weightedTVDist V ((controlledKernel P u hu ^ k : Kernel E E) ∘ₘ μ₁)
        ((controlledKernel P u hu ^ k : Kernel E E) ∘ₘ μ₂) ≤
      Δ ^ k * weightedTVDist V μ₁ μ₂ := by
  set κ := controlledKernel P u hu
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hV_one y)
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ₁
  have hdrift := controlledKernel_drift_of_point P V hV_meas hV_one hΔ0 hW_contr hM₀ u hu x₀
  induction k with
  | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp, Measure.id_comp, pow_zero, one_mul]
  | succ k ih =>
    have hpow : (κ ^ (k + 1) : Kernel E E) = κ ∘ₖ (κ ^ k) := pow_succ' κ k
    rw [hpow, ← Measure.comp_assoc, ← Measure.comp_assoc, pow_succ']
    exact (weightedTVDist_bind_controlledKernel_le P V hV_meas hV_one hΔ0 hW_contr hM₀ u hu
      _ _ (integrable_iter_comp_of_drift hV_meas hV0 hdrift hV₁ k)
      (integrable_iter_comp_of_drift hV_meas hV0 hdrift hV₂ k)).trans
      ((mul_le_mul_of_nonneg_left ih hΔ0).trans_eq (mul_assoc _ _ _).symm)

/-- **One-step Foster–Lyapunov drift bound (`main.tex` line 252)**: given `x₀` and `M₀` with
`∫⁻ V dP^a(x₀, ·) ≤ ENNReal.ofReal M₀` for all `a`, the controlled kernel satisfies
`∫ V d(P^u(x, ·)) ≤ Δ * V x + (M₀ + Δ * V x₀)`. -/
theorem integral_controlledKernel_le_of_weighted_tv
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    {x₀ : E} {M₀ : ℝ}
    (hM₀ : ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (x : E) :
    ∫ y, V y ∂(controlledKernel P u hu x) ≤ Δ * V x + (M₀ + Δ * V x₀) := by
  have hM₀_ex : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀ :=
    ⟨x₀, M₀, hM₀⟩
  have hV_int := integrable_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀_ex
  have hM₀_b := bochner_hM₀_of_lintegral P V hV_one hV_int hM₀
  have h1 := (controlledKernel_drift_of_point P V hV_meas hV_one hΔ0 hW_contr hM₀_ex u hu x₀ x).2
  have h2 : ∫ y, V y ∂(controlledKernel P u hu x₀) ≤ M₀ := by
    rw [controlledKernel_apply]; exact hM₀_b (u x₀)
  linarith

/-- Iterated controlled kernels preserve `V`-integrability (`main.tex` lines 250–254). -/
theorem integrable_iter_controlledKernel_of_weighted_tv
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (x : E) (k : ℕ) :
    Integrable V ((controlledKernel P u hu ^ k : Kernel E E) x) := by
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hV_one y)
  have hdrift := controlledKernel_drift_of_point P V hV_meas hV_one hΔ0 hW_contr hM₀ u hu x
  have hdir : Integrable V (Measure.dirac x) :=
    integrable_dirac' hV_meas.stronglyMeasurable (by simp)
  rw [← Measure.dirac_bind (controlledKernel P u hu ^ k : Kernel E E).measurable x]
  exact integrable_iter_comp_of_drift hV_meas hV0 hdrift hdir k

/-- **Multi-step Foster–Lyapunov moment bound (`main.tex` line 252)**: for every `x : E` and
`k : ℕ`, `∫ V d((P^u)^k x) ≤ Δ ^ k * V x + (M₀ + Δ * V x₀) / (1 - Δ)`. -/
theorem integral_iter_controlledKernel_le_of_weighted_tv
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    {x₀ : E} {M₀ : ℝ}
    (hM₀ : ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (x : E) (k : ℕ) :
    ∫ y, V y ∂((controlledKernel P u hu ^ k : Kernel E E) x) ≤
      Δ ^ k * V x + (M₀ + Δ * V x₀) / (1 - Δ) := by
  have hM₀_ex : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀ :=
    ⟨x₀, M₀, hM₀⟩
  set κ := controlledKernel P u hu; set K : ℝ := M₀ + Δ * V x₀
  have hK0 : 0 ≤ K := add_nonneg
    (zero_le_one.trans (one_le_bound_of_weighted_tv P V hV_one hM₀ (u x₀)))
    (mul_nonneg hΔ0 (zero_le_one.trans (hV_one x₀)))
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  induction k with
  | zero =>
    rw [show (κ ^ 0 : Kernel E E) x = Measure.dirac x by simp [Kernel.one_def, Kernel.id_apply],
      pow_zero, one_mul, integral_dirac' V x hV_meas.stronglyMeasurable]
    linarith [div_nonneg hK0 h1Δ.le]
  | succ k ih =>
    have hstep : (κ ^ (k + 1) : Kernel E E) x = ((κ ^ k : Kernel E E) x).bind κ := by
      rw [show (κ ^ (k + 1) : Kernel E E) = κ ∘ₖ (κ ^ k) from pow_succ' κ k, Kernel.comp_apply]
    have hk_int := integrable_iter_controlledKernel_of_weighted_tv P V hV_meas hV_one hΔ0
      hW_contr hM₀_ex u hu x k
    have hsucc_int := integrable_iter_controlledKernel_of_weighted_tv P V hV_meas hV_one hΔ0
      hW_contr hM₀_ex u hu x (k + 1)
    rw [hstep] at hsucc_int ⊢; rw [Measure.integral_bind κ.aemeasurable hsucc_int]
    have h1 : ∫ y, ∫ z, V z ∂κ y ∂((κ ^ k : Kernel E E) x) ≤
        ∫ y, (Δ * V y + K) ∂((κ ^ k : Kernel E E) x) :=
      integral_mono (Measure.integrable_integral_bind κ.measurable hsucc_int)
        ((hk_int.const_mul Δ).add (integrable_const K)) fun y ↦
          integral_controlledKernel_le_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀ u hu y
    rw [integral_add (hk_int.const_mul Δ) (integrable_const K), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h1
    have h2 : Δ * (Δ ^ k * V x + K / (1 - Δ)) + K = Δ ^ (k + 1) * V x + K / (1 - Δ) := by
      rw [pow_succ']; field_simp [h1Δ.ne']; ring
    linarith [mul_le_mul_of_nonneg_left ih hΔ0]

/-- Explicit geometric ergodicity constant `R > 0` in Remark 1 (`main.tex` line 254), built from
a witness `(x₀, M₀)` of `∃ x₀ M₀, ∀ a, ∫⁻ ENNReal.ofReal (V y) dP^a(x₀, ·) ≤ ENNReal.ofReal M₀`. -/
def weightedErgodicityConst (P : Kernel (E × U) E) (V : E → ℝ) (Δ : ℝ)
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀) : ℝ :=
  1 + (max hM₀.choose_spec.choose 0 + Δ * V hM₀.choose) / (2 * (1 - Δ))

theorem weightedErgodicityConst_def (P : Kernel (E × U) E) (V : E → ℝ) (Δ : ℝ)
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀) :
    weightedErgodicityConst P V Δ hM₀ =
      1 + (max hM₀.choose_spec.choose 0 + Δ * V hM₀.choose) / (2 * (1 - Δ)) := by rfl

theorem weightedErgodicityConst_pos (P : Kernel (E × U) E) (V : E → ℝ) (hV_one : ∀ y, 1 ≤ V y)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀) :
    0 < weightedErgodicityConst P V Δ hM₀ := by
  rw [weightedErgodicityConst_def]
  have hnum : 0 ≤ max hM₀.choose_spec.choose 0 + Δ * V hM₀.choose :=
    add_nonneg (le_max_right _ _) (mul_nonneg hΔ0 (zero_le_one.trans (hV_one _)))
  linarith [div_nonneg hnum (mul_pos zero_lt_two (sub_pos.mpr hΔ1)).le]

private lemma two_mul_weightedErgodicityConst_eq
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_one : ∀ y, 1 ≤ V y)
    (Δ : ℝ) (hΔ1 : Δ < 1)
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (a : U) :
    2 * weightedErgodicityConst P V Δ hM₀ =
      2 + (hM₀.choose_spec.choose + Δ * V hM₀.choose) / (1 - Δ) := by
  have hmax : max hM₀.choose_spec.choose 0 = hM₀.choose_spec.choose := max_eq_left
    (zero_le_one.trans (one_le_bound_of_weighted_tv P V hV_one
      hM₀.choose_spec.choose_spec a))
  rw [weightedErgodicityConst_def, hmax]
  field_simp [(sub_pos.mpr hΔ1).ne']

private lemma weightedTVDist_iter_dirac_comp_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (x : E) (k : ℕ)
    (μ : Measure E) [IsProbabilityMeasure μ] (hVμ : Integrable V μ)
    (hInt : ∫ y, V y ∂μ ≤ V x + (hM₀.choose_spec.choose + Δ * V hM₀.choose) / (1 - Δ)) :
    weightedTVDist V ((controlledKernel P u hu ^ k : Kernel E E) ∘ₘ Measure.dirac x)
        ((controlledKernel P u hu ^ k : Kernel E E) ∘ₘ μ) ≤
      Δ ^ k * (2 * weightedErgodicityConst P V Δ hM₀) * V x := by
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hV_one y)
  have hVdir : Integrable V (Measure.dirac x) :=
    integrable_dirac' hV_meas.stronglyMeasurable (by simp)
  have hinit : weightedTVDist V (Measure.dirac x) μ ≤
      (2 * weightedErgodicityConst P V Δ hM₀) * V x := by
    have h1 := weightedTVDist_le_add_integral hV0 hVdir hVμ
    rw [integral_dirac' V x hV_meas.stronglyMeasurable] at h1
    have hKdiv0 : 0 ≤ (hM₀.choose_spec.choose + Δ * V hM₀.choose) / (1 - Δ) := div_nonneg
      (add_nonneg (zero_le_one.trans (one_le_bound_of_weighted_tv P V hV_one
        hM₀.choose_spec.choose_spec (u hM₀.choose))) (mul_nonneg hΔ0 (hV0 _)))
      (sub_pos.mpr hΔ1).le
    have hKV := le_mul_of_one_le_right hKdiv0 (hV_one x)
    have h2R := two_mul_weightedErgodicityConst_eq P V hV_one Δ hΔ1 hM₀ (u hM₀.choose)
    have h2RV : (2 * weightedErgodicityConst P V Δ hM₀) * V x =
        2 * V x + ((hM₀.choose_spec.choose + Δ * V hM₀.choose) / (1 - Δ)) * V x := by
      rw [h2R]; ring
    linarith
  exact (weightedTVDist_iter_controlledKernel_comp_le P V hV_meas hV_one hΔ0 hW_contr hM₀ u hu
    (Measure.dirac x) μ hVdir hVμ k).trans
    ((mul_le_mul_of_nonneg_left hinit (pow_nonneg hΔ0 k)).trans_eq (by ring))

/-- **Cauchy rate in `weightedTVDist V`** (`main.tex` line 254): for every `u`, `x`, `k`, `d`,
`weightedTVDist V ((P^u)^k x) ((P^u)^(k + d) x) ≤ Δ ^ k * (2 * R) * V x`. -/
theorem weightedTVDist_iter_controlledKernel_add_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (x : E) (k d : ℕ) :
    weightedTVDist V ((controlledKernel P u hu ^ k : Kernel E E) x)
        ((controlledKernel P u hu ^ (k + d) : Kernel E E) x) ≤
      Δ ^ k * (2 * weightedErgodicityConst P V Δ hM₀) * V x := by
  set κ := controlledKernel P u hu
  have hVd := integrable_iter_controlledKernel_of_weighted_tv P V hV_meas hV_one hΔ0
    hW_contr hM₀ u hu x d
  have h2 := integral_iter_controlledKernel_le_of_weighted_tv P V hV_meas hV_one hΔ0 hΔ1
    hW_contr hM₀.choose_spec.choose_spec u hu x d
  have hΔdV : Δ ^ d * V x ≤ V x := by nlinarith [pow_le_one₀ (n := d) hΔ0 hΔ1.le, hV_one x]
  rw [← Measure.dirac_bind (κ ^ k : Kernel E E).measurable x,
    show (κ ^ (k + d) : Kernel E E) x = (κ ^ k : Kernel E E) ∘ₘ ((κ ^ d : Kernel E E) x) by
      rw [Kernel.pow_add, Kernel.comp_apply]]
  exact weightedTVDist_iter_dirac_comp_le P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu
    x k ((κ ^ d : Kernel E E) x) hVd (by linarith)

/-- **Cauchy rate in total-variation distance** (`main.tex` line 254): for every `u`, `x`, `k`, `d`,
`tvDist ((P^u)^k x) ((P^u)^(k + d) x) / 2 ≤ Δ ^ k * R * V x`. -/
theorem tvDist_iter_controlledKernel_add_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (x : E) (k d : ℕ) :
    tvDist ((controlledKernel P u hu ^ k : Kernel E E) x)
        ((controlledKernel P u hu ^ (k + d) : Kernel E E) x) / 2 ≤
      Δ ^ k * weightedErgodicityConst P V Δ hM₀ * V x := by
  have htv := tvDist_le_weightedTVDist hV_one
    (integrable_iter_controlledKernel_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀ u hu x k)
    (integrable_iter_controlledKernel_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀ u hu x
      (k + d))
  have hw := weightedTVDist_iter_controlledKernel_add_le P V hV_meas hV_one hΔ0 hΔ1
    hW_contr hM₀ u hu x k d
  linarith

/-! ### Invariant Probability Measure, Ergodicity, and Stability under `(m1)` -/

private lemma abs_probReal_sub_le_half_tvDist' (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set E} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ tvDist μ ν / 2 := by
  rw [tvDist_eq_two_mul_iSup_abs_probReal μ ν]
  have hbdd : BddAbove (Set.range fun A : {A : Set E // MeasurableSet A} ↦
      |μ.real A.1 - ν.real A.1|) := ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ abs_sub_le_iff.mpr
    ⟨by linarith [measureReal_le_one (μ := μ) (s := A.1), measureReal_nonneg (μ := ν) (s := A.1)],
     by linarith [measureReal_le_one (μ := ν) (s := A.1), measureReal_nonneg (μ := μ) (s := A.1)]⟩⟩
  linarith [le_ciSup hbdd ⟨B, hB⟩]

private lemma limProb_tendsto (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    (C₀ : ℝ) {Δ : ℝ} (hΔ1 : Δ < 1)
    (hcauchy : ∀ k d : ℕ, tvDist (μ k) (μ (k + d)) / 2 ≤ C₀ * Δ ^ k)
    {B : Set E} (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ (μ n).real B) atTop
      (𝓝 (limUnder atTop (fun n : ℕ ↦ (μ n).real B))) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric Δ C₀ hΔ1 fun n ↦ by
      rw [Real.dist_eq]; exact (abs_probReal_sub_le_half_tvDist' _ _ hB).trans (hcauchy n 1)
  rwa [hl.limUnder_eq]

private lemma ofReal_lim_iUnion_aux (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    (L : Set E → ℝ) (C₀ : ℝ) (hC0 : 0 ≤ C₀) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hL_t : ∀ {A : Set E}, MeasurableSet A → Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (L A)))
    (hcauchy : ∀ k d : ℕ, tvDist (μ k) (μ (k + d)) / 2 ≤ C₀ * Δ ^ k)
    {f : ℕ → Set E} (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Function.onFun Disjoint f)) :
    ENNReal.ofReal (L (⋃ i, f i)) = ∑' i, ENNReal.ofReal (L (f i)) := by
  have hL_nn : ∀ {A : Set E}, MeasurableSet A → 0 ≤ L A := fun hA ↦
    ge_of_tendsto' (hL_t hA) fun _ ↦ measureReal_nonneg
  have hL_unif : ∀ {A : Set E}, MeasurableSet A → ∀ k : ℕ,
      |(μ k).real A - L A| ≤ C₀ * Δ ^ k := fun {A} hA k ↦ by
    have hcomp : Tendsto (fun m ↦ (μ (k + m)).real A) atTop (𝓝 (L A)) := by
      simpa only [Function.comp_def, add_comm] using (hL_t hA).comp (tendsto_add_atTop_nat k)
    exact le_of_tendsto (tendsto_const_nhds.sub hcomp).abs (Eventually.of_forall fun m ↦
      (abs_probReal_sub_le_half_tvDist' _ _ hA).trans (hcauchy k m))
  let A : ℕ → Set E := fun N ↦ ⋃ i ∈ Finset.range N, f i
  let T : ℕ → Set E := fun N ↦ (⋃ i, f i) \ A N
  have hTm : ∀ N, MeasurableSet (T N) := fun N ↦
    (MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion (Finset.range N) fun i _ ↦ hf i)
  have hsplit : ∀ N : ℕ, L (⋃ i, f i) - ∑ i ∈ Finset.range N, L (f i) = L (T N) := fun N ↦ by
    have hterm1 : ∀ n, (μ n).real (⋃ i, f i) = (μ n).real (A N) + (μ n).real (T N) := fun n ↦
      (congrArg (μ n).real (show (⋃ i, f i) = A N ∪ T N from
        (Set.union_sdiff_cancel (iUnion₂_subset fun i _ ↦ subset_iUnion f i)).symm)).trans
        (measureReal_union disjoint_sdiff_self_right (hTm N)
          (measure_ne_top _ _) (measure_ne_top _ _))
    have hterm2 : ∀ n, (μ n).real (A N) = ∑ i ∈ Finset.range N, (μ n).real (f i) := fun n ↦
      measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hf i)
        (fun _ _ ↦ measure_ne_top _ _)
    have hsum_t : ∀ k : ℕ, Tendsto (fun n ↦ ∑ i ∈ Finset.range k, (μ n).real (f i)) atTop
        (𝓝 (∑ i ∈ Finset.range k, L (f i))) := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ihm => simp_rw [Finset.sum_range_succ]; exact ihm.add (hL_t (hf m))
    exact tendsto_nhds_unique
      ((hL_t (MeasurableSet.iUnion hf)).sub (by simpa only [← hterm2] using hsum_t N))
      (by simpa only [hterm1, add_sub_cancel_left] using hL_t (hTm N))
  have hT_zero : Tendsto (fun N ↦ L (T N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0 hΔ1).const_mul C₀)) (ε / 2) (half_pos hε)
    have hCbound : C₀ * Δ ^ n₀ < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hΔ0 n₀))] using hn₀ n₀ le_rfl
    have hT_inter : (⋂ N, T N) = ∅ := by
      ext x; simp only [mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range,
        mem_empty_iff_false, iff_false, T, A]
      intro h; obtain ⟨i, hxi⟩ := (h 0).1; exact (h (i + 1)).2 ⟨i, Nat.lt_succ_self i, hxi⟩
    have hμT : Tendsto (fun N ↦ (μ n₀).real (T N)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop (fun N ↦ (hTm N).nullMeasurableSet)
        (fun a b hab ↦ Set.sdiff_subset_sdiff_right
          (biUnion_subset_biUnion_left (Finset.range_mono hab))) ⟨0, measure_ne_top (μ n₀) _⟩
      rw [hT_inter, measure_empty] at h1
      simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hμT) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL_nn (hTm N))]
    have hμN : (μ n₀).real (T N) < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hN₀ N hN
    have hsub : L (T N) - (μ n₀).real (T N) ≤ C₀ * Δ ^ n₀ :=
      (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hL_unif (hTm N) n₀))
    linarith
  have hhasSum : HasSum (fun i ↦ L (f i)) (L (⋃ i, f i)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hL_nn (hf i)),
      show (fun N ↦ ∑ i ∈ Finset.range N, L (f i)) = fun N ↦ L (⋃ i, f i) - L (T N) from
        funext fun N ↦ by linarith [hsplit N]]
    simpa only [sub_zero] using tendsto_const_nhds.sub hT_zero
  rw [← hhasSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hL_nn (hf i)) hhasSum.summable]

private lemma weightedIter_cauchy
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (k d : ℕ) :
    tvDist ((controlledKernel P u hu ^ k : Kernel E E) hM₀.choose)
        ((controlledKernel P u hu ^ (k + d) : Kernel E E) hM₀.choose) / 2 ≤
      (weightedErgodicityConst P V Δ hM₀ * V hM₀.choose) * Δ ^ k :=
  (tvDist_iter_controlledKernel_add_le P V hV_meas hV_one hΔ0 hΔ1
    hW_contr hM₀ u hu hM₀.choose k d).trans_eq (by ring)

/-- **Unique invariant probability measure `π^u`** constructed under the weighted total-variation
contraction condition (`main.tex` lines 250–255). -/
def weightedInvariantMeasure
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) : Measure E :=
  Measure.ofMeasurable
    (fun B _ ↦ ENNReal.ofReal (limUnder atTop
      (fun n : ℕ ↦ ((controlledKernel P u hu ^ n : Kernel E E) hM₀.choose).real B)))
    (by simp [tendsto_const_nhds.limUnder_eq])
    (fun _ hf hdisj ↦ by
      let C₀ := weightedErgodicityConst P V Δ hM₀ * V hM₀.choose
      have hC0 : 0 ≤ C₀ := mul_nonneg
        (weightedErgodicityConst_pos P V hV_one hΔ0 hΔ1 hM₀).le (zero_le_one.trans (hV_one _))
      have hcauchy := weightedIter_cauchy P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu
      exact ofReal_lim_iUnion_aux
        (fun n ↦ (controlledKernel P u hu ^ n : Kernel E E) hM₀.choose)
        (fun B ↦ limUnder atTop
          (fun n ↦ ((controlledKernel P u hu ^ n : Kernel E E) hM₀.choose).real B))
        C₀ hC0 hΔ0 hΔ1 (fun {B} hB ↦ limProb_tendsto _ C₀ hΔ1 hcauchy hB) hcauchy hf hdisj)

theorem weightedInvariantMeasure_apply
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) {B : Set E} (hB : MeasurableSet B) :
    weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu B =
      ENNReal.ofReal (limUnder atTop
        (fun n : ℕ ↦ ((controlledKernel P u hu ^ n : Kernel E E) hM₀.choose).real B)) := by
  rw [weightedInvariantMeasure, Measure.ofMeasurable_apply B hB]

theorem weightedInvariantMeasure_real
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) {B : Set E} (hB : MeasurableSet B) :
    (weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu).real B =
      limUnder atTop
        (fun n : ℕ ↦ ((controlledKernel P u hu ^ n : Kernel E E) hM₀.choose).real B) := by
  rw [Measure.real, weightedInvariantMeasure_apply P V hV_meas hV_one hΔ0 hΔ1 hW_contr
    hM₀ u hu hB]
  exact ENNReal.toReal_ofReal (ge_of_tendsto'
    (limProb_tendsto (fun n ↦ (controlledKernel P u hu ^ n : Kernel E E) hM₀.choose)
      (weightedErgodicityConst P V Δ hM₀ * V hM₀.choose) hΔ1
      (weightedIter_cauchy P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu) hB)
    fun _ ↦ measureReal_nonneg)

instance isProbabilityMeasure_weightedInvariantMeasure
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) :
    IsProbabilityMeasure
      (weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu) where
  measure_univ := by
    rw [weightedInvariantMeasure_apply P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu
      MeasurableSet.univ]
    simp [tendsto_const_nhds.limUnder_eq]

/-- `weightedInvariantMeasure` is invariant under `controlledKernel P u hu`
(`main.tex` lines 252–255). -/
theorem invariant_weightedInvariantMeasure
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) :
    (controlledKernel P u hu).Invariant
      (weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu) := by
  set κ := controlledKernel P u hu
  set π := weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu
  let x₀ := hM₀.choose; let C₀ := weightedErgodicityConst P V Δ hM₀ * V x₀
  have hcauchy := weightedIter_cauchy P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu
  have hconv0 : Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel E E) x₀) π) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0 hΔ1).const_mul (2 * C₀))
    rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_assoc]; gcongr
    refine ciSup_le fun B ↦ ?_
    rw [weightedInvariantMeasure_real P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu B.2]
    refine le_of_tendsto ((tendsto_const_nhds (x := ((κ ^ n : Kernel E E) x₀).real B.1).sub
      (limProb_tendsto (fun m ↦ (κ ^ m : Kernel E E) x₀) C₀ hΔ1 hcauchy B.2)).abs) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (abs_probReal_sub_le_half_tvDist' _ _ B.2).trans (hcauchy n d)
  have hconv1 : Tendsto (fun _ : ℕ ↦ tvDist (κ ∘ₘ π) π) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_)
      (by simpa using hconv0.add (hconv0.comp (tendsto_add_atTop_nat 1)))
    have htri := tvDist_triangle (κ ∘ₘ π) ((κ ^ (n + 1) : Kernel E E) x₀) π
    have hcontr : tvDist (κ ∘ₘ π) ((κ ^ (n + 1) : Kernel E E) x₀) ≤
        tvDist ((κ ^ n : Kernel E E) x₀) π := by
      rw [show (κ ^ (n + 1) : Kernel E E) x₀ = κ ∘ₘ ((κ ^ n : Kernel E E) x₀) by
          rw [show n + 1 = 1 + n by omega, Kernel.pow_add, pow_one, Kernel.comp_apply],
        tvDist_comm]
      exact tvDist_comp_le κ (by simp)
    linarith
  exact tvDist_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hconv1)

private lemma integrable_weightedInvariant
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u)
    {π' : Measure E} [IsProbabilityMeasure π'] (hπ' : (controlledKernel P u hu).Invariant π') :
    Integrable V π' ∧
      ∫ y, V y ∂π' ≤ (hM₀.choose_spec.choose + Δ * V hM₀.choose) / (1 - Δ) := by
  let x₀ := hM₀.choose; let M₀ := hM₀.choose_spec.choose
  have hM₀_spec : ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀ :=
    hM₀.choose_spec.choose_spec
  have hV_int := integrable_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hV_one y)
  have hK0 : 0 ≤ M₀ + Δ * V x₀ := add_nonneg
    (zero_le_one.trans (one_le_bound_of_weighted_tv P V hV_one hM₀_spec (u x₀)))
    (mul_nonneg hΔ0 (hV0 x₀))
  exact integrable_and_integral_le_of_drift_invariant hV_meas hV0 hΔ1 hK0 (fun z ↦
    ⟨by simpa only [controlledKernel_apply] using hV_int z (u z),
      integral_controlledKernel_le_of_weighted_tv P V hV_meas hV_one hΔ0 hW_contr hM₀_spec
        u hu z⟩) hπ'

/-- **Uniqueness of the invariant probability measure** under the weighted total-variation
contraction condition (`main.tex` lines 252–255). -/
theorem unique_weightedInvariantMeasure
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u)
    {π' : Measure E} [IsProbabilityMeasure π'] (hπ' : (controlledKernel P u hu).Invariant π') :
    π' = weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu := by
  set κ := controlledKernel P u hu
  set π := weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu
  have hinv : κ.Invariant π := invariant_weightedInvariantMeasure P V hV_meas hV_one
    hΔ0 hΔ1 hW_contr hM₀ u hu
  have hVπ' := (integrable_weightedInvariant P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀
    u hu hπ').1
  have hVπ := (integrable_weightedInvariant P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀
    u hu hinv).1
  have hstep : weightedTVDist V (κ ∘ₘ π') (κ ∘ₘ π) ≤ Δ * weightedTVDist V π' π :=
    weightedTVDist_bind_controlledKernel_le P V hV_meas hV_one hΔ0 hW_contr hM₀
      u hu π' π hVπ' hVπ
  rw [hπ'.def, hinv.def] at hstep
  exact (weightedTVDist_eq_zero_iff hV_one hVπ' hVπ).mp
    (le_antisymm (by nlinarith [weightedTVDist_nonneg V π' π]) (weightedTVDist_nonneg V π' π))

/-- Total-variation convergence rate toward `weightedInvariantMeasure` (`main.tex` line 254):
`tvDist ((P^u)^k x) π^u / 2 ≤ Δ ^ k * R * V x`. -/
theorem tvDist_iter_controlledKernel_weightedInvariantMeasure_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (x : E) (k : ℕ) :
    tvDist ((controlledKernel P u hu ^ k : Kernel E E) x)
        (weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu) / 2 ≤
      Δ ^ k * weightedErgodicityConst P V Δ hM₀ * V x := by
  set κ := controlledKernel P u hu
  set π := weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu
  have hinv : κ.Invariant π := invariant_weightedInvariantMeasure P V hV_meas hV_one
    hΔ0 hΔ1 hW_contr hM₀ u hu
  obtain ⟨hVπ, _⟩ := integrable_weightedInvariant P V hV_meas hV_one hΔ0 hΔ1
    hW_contr hM₀ u hu hinv
  have htv_le := tvDist_le_weightedTVDist hV_one (integrable_iter_controlledKernel_of_weighted_tv
    P V hV_meas hV_one hΔ0 hW_contr hM₀ u hu x k) hVπ
  have hw_le : weightedTVDist V ((κ ^ k : Kernel E E) x) π ≤
      Δ ^ k * (2 * weightedErgodicityConst P V Δ hM₀) * V x := by
    rw [← Measure.dirac_bind (κ ^ k : Kernel E E).measurable x, ← hinv.pow_comp k]
    exact weightedTVDist_iter_dirac_comp_le P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu
      x k π hVπ (by linarith [hV_one x])
  linarith

/-- **Remark 1 geometric ergodicity bound (`main.tex` line 254)**: for every control `u`,
`x : E`, `k : ℕ`, and measurable set `B : Set E`,
`|((P^u)^k x).real B - (π^u).real B| ≤ Δ ^ k * R * V x`. -/
theorem abs_iter_controlledKernel_sub_weightedInvariantMeasure_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u : E → U) (hu : Measurable u) (x : E) (k : ℕ) {B : Set E} (hB : MeasurableSet B) :
    |((controlledKernel P u hu ^ k : Kernel E E) x).real B -
        (weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu).real B| ≤
      Δ ^ k * weightedErgodicityConst P V Δ hM₀ * V x :=
  (abs_probReal_sub_le_half_tvDist' ((controlledKernel P u hu ^ k : Kernel E E) x)
    (weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu) hB).trans
    (tvDist_iter_controlledKernel_weightedInvariantMeasure_le P V hV_meas hV_one hΔ0 hΔ1
      hW_contr hM₀ u hu x k)

/-- Ergodic identification `J_x(u) = ∫ c(y, u(y)) π^u(dy)` under the weighted contraction
condition (`main.tex` lines 248–256). -/
theorem averageRewardFunctional_eq_integral_weightedInvariantMeasure
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (c : E → U → ℝ) (hc_meas : Measurable (Function.uncurry c))
    (M_c : ℝ) (hc_bdd : ∀ y a, |c y a| ≤ M_c) (u : E → U) (hu : Measurable u) (x : E) :
    averageRewardFunctional P c u hu x =
      ∫ y, c y (u y) ∂(weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr
        hM₀ u hu) := by
  have : Nonempty E := ⟨hM₀.choose⟩
  refine averageRewardFunctional_eq_integral_of_tvDist_tendsto P c hc_meas M_c hc_bdd u hu _
    (fun z ↦ squeeze_zero (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two)
      (tvDist_iter_controlledKernel_weightedInvariantMeasure_le P V hV_meas hV_one hΔ0
        hΔ1 hW_contr hM₀ u hu z) (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0
        hΔ1).mul_const (weightedErgodicityConst P V Δ hM₀)).mul_const (V z))) x

/-- **Remark 1, part 1 (`main.tex` lines 248–256)**: under the weighted contraction condition
(`main.tex` line 250) and `(m1)`, the invariant measures `π^{u_n}` converge to `π^u` in total
variation. -/
theorem tendsto_weightedInvariantMeasure_tvDist
    [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) :
    Tendsto (fun n ↦ tvDist
        (weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀
          (u_n n) (hu_n n))
        (weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ u hu) / 2)
      atTop (𝓝 0) := by
  have : Nonempty E := ⟨hM₀.choose⟩
  let x₀ := Classical.arbitrary E; let R₀ := weightedErgodicityConst P V Δ hM₀ * V x₀
  refine tendsto_invariantMeasure_tvDist_of_rate P hΔ0 hΔ1
    (mul_nonneg (weightedErgodicityConst_pos P V hV_one hΔ0 hΔ1 hM₀).le
      (zero_le_one.trans (hV_one x₀)))
    (fun v hv ↦ weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ v hv)
    (fun v hv ↦ isProbabilityMeasure_weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1
      hW_contr hM₀ v hv)
    (fun v hv k B hB ↦ by
      have h1 := abs_iter_controlledKernel_sub_weightedInvariantMeasure_le P V hV_meas hV_one
        hΔ0 hΔ1 hW_contr hM₀ v hv x₀ k hB
      linarith [show Δ ^ k * R₀ = Δ ^ k * weightedErgodicityConst P V Δ hM₀ * V x₀ by
        dsimp [R₀]; ring])
    u_n hu_n u hu hconv

private lemma iSup_abs_probReal_eq_half_tvDist (μ₁ μ₂ : Measure E)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (⨆ (B : Set E) (_ : MeasurableSet B), |μ₁.real B - μ₂.real B|) = tvDist μ₁ μ₂ / 2 := by
  rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
  have hpt : ∀ B : Set E, |μ₁.real B - μ₂.real B| ≤ 1 := fun B ↦ abs_sub_le_iff.mpr
    ⟨by linarith [measureReal_le_one (μ := μ₁) (s := B), measureReal_nonneg (μ := μ₂) (s := B)],
     by linarith [measureReal_le_one (μ := μ₂) (s := B), measureReal_nonneg (μ := μ₁) (s := B)]⟩
  have hbdd₁ : BddAbove (Set.range fun A : {A : Set E // MeasurableSet A} ↦
      |μ₁.real A.1 - μ₂.real A.1|) := ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ hpt A.1⟩
  have hbdd₃ : BddAbove (Set.range fun B : Set E ↦
      ⨆ (_ : MeasurableSet B), |μ₁.real B - μ₂.real B|) :=
    ⟨1, fun _ ⟨B, hB⟩ ↦ hB ▸ Real.iSup_le (fun _ ↦ hpt B) zero_le_one⟩
  refine le_antisymm
    (Real.iSup_le (fun B ↦ Real.iSup_le (fun hB ↦ le_ciSup hbdd₁ ⟨B, hB⟩)
      (Real.iSup_nonneg fun _ ↦ abs_nonneg _)) (Real.iSup_nonneg fun _ ↦ abs_nonneg _))
    (ciSup_le fun A ↦ (le_ciSup ⟨1, fun _ ⟨_, h⟩ ↦ h ▸ hpt A.1⟩ A.2).trans (le_ciSup hbdd₃ A.1))

/-- Supremum-over-events form of Remark 1, part 1 (`main.tex` lines 248–256):
`sup_{B ∈ ℰ} |π^{u_n}(B) - π^u(B)| → 0`. -/
theorem tendsto_weightedInvariantMeasure_iSup_abs
    [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) :
    Tendsto
      (fun n ↦ ⨆ (B : Set E) (_ : MeasurableSet B),
        |(weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀
            (u_n n) (hu_n n)).real B -
          (weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀
            u hu).real B|)
      atTop (𝓝 0) := by
  let π := fun v hv ↦
    weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ v hv
  rw [show (fun n ↦ ⨆ (B : Set E) (_ : MeasurableSet B),
      |(π (u_n n) (hu_n n)).real B - (π u hu).real B|) =
      fun n ↦ tvDist (π (u_n n) (hu_n n)) (π u hu) / 2 from
    funext fun n ↦ iSup_abs_probReal_eq_half_tvDist _ _]
  exact tendsto_weightedInvariantMeasure_tvDist P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀
    u_n hu_n u hu hconv

/-- **Remark 1, part 2 (`main.tex` lines 248–256)**: under the weighted contraction condition
(`main.tex` line 250), `(m1)`, and pointwise convergence `u_n(x) → u(x)` for a bounded measurable
cost `c` continuous in the control argument, `J_x(u_n) → J_x(u)` for every `x ∈ E`. -/
theorem tendsto_averageRewardFunctional_of_weighted_UE
    [MeasurableSpace.CountablyGenerated E] [TopologicalSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (V : E → ℝ) (hV_meas : Measurable V)
    (hV_one : ∀ y, 1 ≤ V y) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hW_contr : ∀ x x' a a',
      ∫⁻ y, ENNReal.ofReal (V y * |((P (x, a)).rnDeriv (P (x, a) + P (x', a')) y).toReal -
        ((P (x', a')).rnDeriv (P (x, a) + P (x', a')) y).toReal|) ∂(P (x, a) + P (x', a')) ≤
        ENNReal.ofReal (Δ * (V x + V x')))
    (hM₀ : ∃ x₀ M₀, ∀ a, ∫⁻ y, ENNReal.ofReal (V y) ∂(P (x₀, a)) ≤ ENNReal.ofReal M₀)
    (c : E → U → ℝ) (hc_meas : Measurable (Function.uncurry c))
    (hc_cont : ∀ y, Continuous (fun a ↦ c y a)) (M_c : ℝ) (hc_bdd : ∀ y a, |c y a| ≤ M_c)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu)
    (hu_tendsto : ∀ y, Tendsto (fun n ↦ u_n n y) atTop (𝓝 (u y))) (x : E) :
    Tendsto (fun n ↦ averageRewardFunctional P c (u_n n) (hu_n n) x)
      atTop (𝓝 (averageRewardFunctional P c u hu x)) := by
  let π := fun v hv ↦
    weightedInvariantMeasure P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀ v hv
  have heq_n : (fun n ↦ averageRewardFunctional P c (u_n n) (hu_n n) x) =
      fun n ↦ ∫ y, c y (u_n n y) ∂(π (u_n n) (hu_n n)) := funext fun n ↦
    averageRewardFunctional_eq_integral_weightedInvariantMeasure P V hV_meas hV_one hΔ0
      hΔ1 hW_contr hM₀ c hc_meas M_c hc_bdd (u_n n) (hu_n n) x
  rw [heq_n, averageRewardFunctional_eq_integral_weightedInvariantMeasure P V hV_meas hV_one
    hΔ0 hΔ1 hW_contr hM₀ c hc_meas M_c hc_bdd u hu x]
  exact tendsto_integral_of_tendsto_tvDist (fun n ↦ π (u_n n) (hu_n n)) (π u hu)
    (tendsto_weightedInvariantMeasure_tvDist P V hV_meas hV_one hΔ0 hΔ1 hW_contr hM₀
      u_n hu_n u hu hconv)
    (fun n y ↦ c y (u_n n y)) (fun y ↦ c y (u y)) M_c
    (fun n ↦ hc_meas.comp (measurable_id.prodMk (hu_n n))) (fun n y ↦ hc_bdd y (u_n n y))
    (fun y ↦ (hc_cont y).continuousAt.tendsto.comp (hu_tendsto y))

end WeightedErgodicity

/-! ### Nontrivial Joint Non-Vacuity Witness for Remark 1 -/

section WeightedWitness

/-- Unbounded Lyapunov weight `V(y) = y + 1` on `ℕ`. -/
def weightedNatWeight (y : ℕ) : ℝ := (y : ℝ) + 1

theorem weightedNatWeight_def (y : ℕ) : weightedNatWeight y = (y : ℝ) + 1 := by rfl

theorem weightedNatWeight_measurable : Measurable weightedNatWeight :=
  measurable_of_countable _

theorem weightedNatWeight_one_le (y : ℕ) : 1 ≤ weightedNatWeight y := by
  simp [weightedNatWeight_def]

/-- Controlled Markov kernel on `E = ℕ`, `U = [0, 1]`:
`P^a(x, ·) = (1 - a/2) δ_{⌊x/4⌋} + (a/2) δ_0`. -/
def weightedNatKernel : Kernel (ℕ × Set.Icc (0 : ℝ) 1) ℕ where
  toFun p := ENNReal.ofReal (1 - p.2.1 / 2) • Measure.dirac (p.1 / 4) +
    ENNReal.ofReal (p.2.1 / 2) • Measure.dirac 0
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha : Measurable (fun p : ℕ × Set.Icc (0 : ℝ) 1 ↦ p.2.1 / 2) :=
      ((continuous_subtype_val.comp continuous_snd).div_const 2).measurable
    have hd : Measurable (fun p : ℕ × Set.Icc (0 : ℝ) 1 ↦ Measure.dirac (p.1 / 4) s) := by
      simp_rw [Measure.dirac_apply' _ hs]
      exact (measurable_const.indicator hs).comp
        ((measurable_of_countable (fun n : ℕ ↦ n / 4)).comp measurable_fst)
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub ha)).mul hd).add
      ((ENNReal.measurable_ofReal.comp ha).mul measurable_const)

@[simp]
theorem weightedNatKernel_apply (x : ℕ) (a : Set.Icc (0 : ℝ) 1) :
    weightedNatKernel (x, a) =
      ENNReal.ofReal (1 - a.1 / 2) • Measure.dirac (x / 4) +
        ENNReal.ofReal (a.1 / 2) • Measure.dirac 0 := by rfl

instance instIsMarkovKernelWeightedNatKernel : IsMarkovKernel weightedNatKernel where
  isProbabilityMeasure p := ⟨by
    have ha0 : 0 ≤ p.2.1 := p.2.2.1
    have ha1 : p.2.1 ≤ 1 := p.2.2.2
    rw [weightedNatKernel_apply, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    simp⟩

private lemma weightedNatKernel_lt_four_eq_dirac {x : ℕ} (hx : x < 4) (a : Set.Icc (0 : ℝ) 1) :
    weightedNatKernel (x, a) = Measure.dirac 0 := by
  have ha0 : 0 ≤ a.1 := a.2.1; have ha1 : a.1 ≤ 1 := a.2.2
  rw [weightedNatKernel_apply, Nat.div_eq_of_lt hx, ← add_smul,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  simp

private lemma lintegral_weightedNatWeight_kernel_le (x : ℕ) (a : Set.Icc (0 : ℝ) 1) :
    ∫⁻ y, ENNReal.ofReal (weightedNatWeight y) ∂(weightedNatKernel (x, a)) ≤
      ENNReal.ofReal (((x / 4 : ℕ) : ℝ) + 1) := by
  have ha0 : 0 ≤ a.1 := a.2.1; have ha1 : a.1 ≤ 1 := a.2.2
  rw [weightedNatKernel_apply, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  have h0_le : ENNReal.ofReal (weightedNatWeight 0) ≤
      ENNReal.ofReal (weightedNatWeight (x / 4)) :=
    ENNReal.ofReal_le_ofReal (by simp [weightedNatWeight_def])
  calc
    ENNReal.ofReal (1 - a.1 / 2) * ENNReal.ofReal (weightedNatWeight (x / 4)) +
        ENNReal.ofReal (a.1 / 2) * ENNReal.ofReal (weightedNatWeight 0)
      ≤ ENNReal.ofReal (1 - a.1 / 2) * ENNReal.ofReal (weightedNatWeight (x / 4)) +
          ENNReal.ofReal (a.1 / 2) * ENNReal.ofReal (weightedNatWeight (x / 4)) := by gcongr
    _ = (ENNReal.ofReal (1 - a.1 / 2) + ENNReal.ofReal (a.1 / 2)) *
          ENNReal.ofReal (weightedNatWeight (x / 4)) := (add_mul _ _ _).symm
    _ = ENNReal.ofReal (((x / 4 : ℕ) : ℝ) + 1) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), show 1 - a.1 / 2 + a.1 / 2 = 1 by
            ring, ENNReal.ofReal_one, one_mul, weightedNatWeight_def]

private lemma lintegral_ofReal_mul_abs_rnDeriv_sub_le {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {V : E → ℝ}
    (hV_meas : Measurable V) (hV0 : ∀ y, 0 ≤ V y) :
    ∫⁻ y, ENNReal.ofReal (V y * |((μ.rnDeriv (μ + ν) y).toReal -
        (ν.rnDeriv (μ + ν) y).toReal)|) ∂(μ + ν) ≤
      ∫⁻ y, ENNReal.ofReal (V y) ∂μ + ∫⁻ y, ENNReal.ofReal (V y) ∂ν := by
  let σ := μ + ν; let p := μ.rnDeriv σ; let q := ν.rnDeriv σ
  have hμ_wd : σ.withDensity p = μ := Measure.withDensity_rnDeriv_eq μ σ
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hν_wd : σ.withDensity q = ν := Measure.withDensity_rnDeriv_eq ν σ
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  have hV_enn : Measurable (fun y ↦ ENNReal.ofReal (V y)) := ENNReal.measurable_ofReal.comp hV_meas
  have hμ_eq : ∫⁻ y, ENNReal.ofReal (V y) ∂μ = ∫⁻ y, p y * ENNReal.ofReal (V y) ∂σ := by
    conv_lhs => rw [← hμ_wd]
    exact lintegral_withDensity_eq_lintegral_mul₀
      (Measure.measurable_rnDeriv μ σ).aemeasurable hV_enn.aemeasurable
  have hν_eq : ∫⁻ y, ENNReal.ofReal (V y) ∂ν = ∫⁻ y, q y * ENNReal.ofReal (V y) ∂σ := by
    conv_lhs => rw [← hν_wd]
    exact lintegral_withDensity_eq_lintegral_mul₀
      (Measure.measurable_rnDeriv ν σ).aemeasurable hV_enn.aemeasurable
  have hae_le : (fun y ↦ ENNReal.ofReal (V y * |(p y).toReal - (q y).toReal|)) ≤ᵐ[σ]
      fun y ↦ p y * ENNReal.ofReal (V y) + q y * ENNReal.ofReal (V y) := by
    filter_upwards [Measure.rnDeriv_lt_top μ σ, Measure.rnDeriv_lt_top ν σ] with y hpy hqy
    have habs : |(p y).toReal - (q y).toReal| ≤ (p y).toReal + (q y).toReal :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg])
    have hmul : V y * |(p y).toReal - (q y).toReal| ≤ V y * (p y).toReal + V y * (q y).toReal :=
      (mul_le_mul_of_nonneg_left habs (hV0 y)).trans_eq (by ring)
    calc
      ENNReal.ofReal (V y * |(p y).toReal - (q y).toReal|)
        ≤ ENNReal.ofReal (V y * (p y).toReal + V y * (q y).toReal) := ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal (V y * (p y).toReal) + ENNReal.ofReal (V y * (q y).toReal) :=
            ENNReal.ofReal_add (mul_nonneg (hV0 y) ENNReal.toReal_nonneg)
              (mul_nonneg (hV0 y) ENNReal.toReal_nonneg)
      _ = p y * ENNReal.ofReal (V y) + q y * ENNReal.ofReal (V y) := by
            rw [ENNReal.ofReal_mul (hV0 y), ENNReal.ofReal_mul (hV0 y),
              ENNReal.ofReal_toReal hpy.ne, ENNReal.ofReal_toReal hqy.ne,
              mul_comm (p y), mul_comm (q y)]
  calc
    ∫⁻ y, ENNReal.ofReal (V y * |(p y).toReal - (q y).toReal|) ∂σ
      ≤ ∫⁻ y, (p y * ENNReal.ofReal (V y) + q y * ENNReal.ofReal (V y)) ∂σ :=
          lintegral_mono_ae hae_le
    _ = (∫⁻ y, p y * ENNReal.ofReal (V y) ∂σ) + ∫⁻ y, q y * ENNReal.ofReal (V y) ∂σ :=
          lintegral_add_left ((Measure.measurable_rnDeriv μ σ).mul hV_enn) _
    _ = ∫⁻ y, ENNReal.ofReal (V y) ∂μ + ∫⁻ y, ENNReal.ofReal (V y) ∂ν := by rw [hμ_eq, hν_eq]

/-- Verification of the `∫⁻` weighted contraction hypothesis for `weightedNatKernel` with
`V(y) = y + 1` and `Δ = 1 / 2`. -/
theorem weightedNatKernel_weighted_contraction :
    ∀ x x' : ℕ, ∀ a a' : Set.Icc (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal (weightedNatWeight y *
          |((weightedNatKernel (x, a)).rnDeriv
              (weightedNatKernel (x, a) + weightedNatKernel (x', a')) y).toReal -
            ((weightedNatKernel (x', a')).rnDeriv
              (weightedNatKernel (x, a) + weightedNatKernel (x', a')) y).toReal|)
        ∂(weightedNatKernel (x, a) + weightedNatKernel (x', a')) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (weightedNatWeight x + weightedNatWeight x')) := by
  intro x x' a a'
  by_cases hboth : x < 4 ∧ x' < 4
  · rw [weightedNatKernel_lt_four_eq_dirac hboth.1 a,
      weightedNatKernel_lt_four_eq_dirac hboth.2 a']
    simp
  · have hge : 4 ≤ x + x' := by omega
    have hdiv_real : ∀ n : ℕ, ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := fun n ↦ by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 4
    have hreal_bound : ((x / 4 : ℕ) : ℝ) + 1 + (((x' / 4 : ℕ) : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (weightedNatWeight x + weightedNatWeight x') := by
      have hx4 := hdiv_real x; have hx'4 := hdiv_real x'
      have hsum4 : (4 : ℝ) ≤ (x : ℝ) + (x' : ℝ) := by exact_mod_cast hge
      simp only [weightedNatWeight_def]; linarith
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (weightedNatWeight y) ∂(weightedNatKernel (x, a)) +
            ∫⁻ y, ENNReal.ofReal (weightedNatWeight y) ∂(weightedNatKernel (x', a')) :=
          lintegral_ofReal_mul_abs_rnDeriv_sub_le (weightedNatKernel (x, a))
            (weightedNatKernel (x', a')) weightedNatWeight_measurable
            (fun y ↦ zero_le_one.trans (weightedNatWeight_one_le y))
      _ ≤ ENNReal.ofReal (((x / 4 : ℕ) : ℝ) + 1) +
            ENNReal.ofReal (((x' / 4 : ℕ) : ℝ) + 1) :=
          add_le_add (lintegral_weightedNatWeight_kernel_le x a)
            (lintegral_weightedNatWeight_kernel_le x' a')
      _ = ENNReal.ofReal (((x / 4 : ℕ) : ℝ) + 1 + (((x' / 4 : ℕ) : ℝ) + 1)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (weightedNatWeight x + weightedNatWeight x')) :=
          ENNReal.ofReal_le_ofReal hreal_bound

/-- Verification of the anchor bound at `x₀ = 0, M₀ = 1` for `weightedNatKernel`. -/
theorem weightedNatKernel_anchor_bound :
    ∃ x₀ M₀, ∀ a : Set.Icc (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal (weightedNatWeight y) ∂(weightedNatKernel (x₀, a)) ≤
        ENNReal.ofReal M₀ := by
  refine ⟨0, 1, fun a ↦ ?_⟩
  rw [weightedNatKernel_lt_four_eq_dirac (by norm_num) a, lintegral_dirac]
  simp [weightedNatWeight_def]

/-- Constant-in-state approximating control `u_n(x) = 1 / (n + 2)` in `[0, 1]`. -/
def weightedNatApproxControl (n : ℕ) (_ : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), by positivity, by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩

theorem weightedNatApproxControl_def (n x : ℕ) :
    (weightedNatApproxControl n x : ℝ) = 1 / ((n : ℝ) + 2) := by rfl

theorem weightedNatApproxControl_measurable (n : ℕ) :
    Measurable (weightedNatApproxControl n) := by
  change Measurable fun _ : ℕ ↦ (⟨1 / ((n : ℝ) + 2), _⟩ : Set.Icc (0 : ℝ) 1)
  exact measurable_const

/-- Constant-in-state limit control `u(x) = 0` in `[0, 1]`. -/
def weightedNatLimitControl (_ : ℕ) : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

theorem weightedNatLimitControl_def (x : ℕ) : (weightedNatLimitControl x : ℝ) = 0 := by rfl

theorem weightedNatLimitControl_measurable : Measurable weightedNatLimitControl := by
  change Measurable fun _ : ℕ ↦ (⟨0, _⟩ : Set.Icc (0 : ℝ) 1)
  exact measurable_const

/-- Bounded measurable cost `c(y, a) = 1_{y ≠ 0} + a`, continuous in `a`. -/
def weightedNatCost (y : ℕ) (a : Set.Icc (0 : ℝ) 1) : ℝ :=
  (if y = 0 then 0 else 1) + a.1

theorem weightedNatCost_def (y : ℕ) (a : Set.Icc (0 : ℝ) 1) :
    weightedNatCost y a = (if y = 0 then 0 else 1) + a.1 := by rfl

private lemma weightedNat_controlKernelConverges :
    ControlKernelConverges weightedNatKernel
      weightedNatApproxControl weightedNatApproxControl_measurable
      weightedNatLimitControl weightedNatLimitControl_measurable := by
  rw [controlKernelConverges_iff]
  intro x
  classical
  have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) / 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / (((n + 1 : ℕ) : ℝ) + 1)) / 2) atTop (𝓝 (0 / 2)) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).div_const 2
    rw [zero_div] at h0
    refine h0.congr fun n ↦ ?_
    push_cast; ring
  refine squeeze_zero (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) (fun n ↦ ?_) hlim
  rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
  refine ciSup_le fun B ↦ ?_
  have hr_pos : 0 ≤ (1 / ((n : ℝ) + 2)) / 2 := by positivity
  have hr_le : (1 / ((n : ℝ) + 2)) / 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hm1 : (controlledKernel weightedNatKernel (weightedNatApproxControl n)
      (weightedNatApproxControl_measurable n) x).real B.1 =
      (1 - (1 / ((n : ℝ) + 2)) / 2) * (if x / 4 ∈ B.1 then 1 else 0) +
        ((1 / ((n : ℝ) + 2)) / 2) * (if (0 : ℕ) ∈ B.1 then 1 else 0) := by
    rw [controlledKernel_apply, weightedNatKernel_apply, weightedNatApproxControl_def,
      Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hr_le),
      ENNReal.toReal_ofReal hr_pos, Measure.dirac_apply' _ B.2, Measure.dirac_apply' _ B.2,
      Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp
  have hm2 : (controlledKernel weightedNatKernel weightedNatLimitControl
      weightedNatLimitControl_measurable x).real B.1 = if x / 4 ∈ B.1 then 1 else 0 := by
    rw [controlledKernel_apply, weightedNatKernel_apply, weightedNatLimitControl_def,
      Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [zero_div, sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul,
      add_zero, Measure.dirac_apply' _ B.2, Set.indicator_apply]
    split_ifs <;> simp
  rw [hm1, hm2]
  by_cases h1 : x / 4 ∈ B.1 <;> by_cases h0 : (0 : ℕ) ∈ B.1 <;>
    simp only [h1, h0, ↓reduceIte] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Nontrivial joint non-vacuity witness for Remark 1 (`main.tex` lines 248–256)**:
instantiates `E = ℕ`, `U = [0, 1]` (`Nontrivial U`), non-constant unbounded Lyapunov weight
`V(y) = y + 1` (`V 0 ≠ V 1`), `Δ = 1 / 2`, distinct controls `u_n ≠ u` converging pointwise and
satisfying `(m1)`, and bounded control-continuous cost `c`, yielding both total-variation
convergence of `π^{u_n}` and convergence `J_x(u_n) → J_x(u)`. -/
theorem weightedStability_nonvacuous_nat :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
    weightedNatWeight 0 ≠ weightedNatWeight 1 ∧
    (∀ n x, weightedNatApproxControl n x ≠ weightedNatLimitControl x) ∧
    (∀ y, 1 ≤ weightedNatWeight y) ∧
    (∀ x x' : ℕ, ∀ a a' : Set.Icc (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal (weightedNatWeight y *
          |((weightedNatKernel (x, a)).rnDeriv
              (weightedNatKernel (x, a) + weightedNatKernel (x', a')) y).toReal -
            ((weightedNatKernel (x', a')).rnDeriv
              (weightedNatKernel (x, a) + weightedNatKernel (x', a')) y).toReal|)
        ∂(weightedNatKernel (x, a) + weightedNatKernel (x', a')) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (weightedNatWeight x + weightedNatWeight x'))) ∧
    (∃ x₀ M₀, ∀ a : Set.Icc (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal (weightedNatWeight y) ∂(weightedNatKernel (x₀, a)) ≤
        ENNReal.ofReal M₀) ∧
    ControlKernelConverges weightedNatKernel
      weightedNatApproxControl weightedNatApproxControl_measurable
      weightedNatLimitControl weightedNatLimitControl_measurable ∧
    (∀ y, Tendsto (fun n ↦ weightedNatApproxControl n y) atTop
      (𝓝 (weightedNatLimitControl y))) ∧
    Tendsto
      (fun n ↦ ⨆ (B : Set ℕ) (_ : MeasurableSet B),
        |(weightedInvariantMeasure weightedNatKernel weightedNatWeight
            weightedNatWeight_measurable weightedNatWeight_one_le
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
            weightedNatKernel_weighted_contraction weightedNatKernel_anchor_bound
            (weightedNatApproxControl n) (weightedNatApproxControl_measurable n)).real B -
          (weightedInvariantMeasure weightedNatKernel weightedNatWeight
            weightedNatWeight_measurable weightedNatWeight_one_le
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
            weightedNatKernel_weighted_contraction weightedNatKernel_anchor_bound
            weightedNatLimitControl weightedNatLimitControl_measurable).real B|)
      atTop (𝓝 0) ∧
    ∀ x : ℕ, Tendsto
      (fun n ↦ averageRewardFunctional weightedNatKernel weightedNatCost
        (weightedNatApproxControl n) (weightedNatApproxControl_measurable n) x)
      atTop
      (𝓝 (averageRewardFunctional weightedNatKernel weightedNatCost
        weightedNatLimitControl weightedNatLimitControl_measurable x)) := by
  have hnontriv : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, by simp⟩⟩
  have hVneq : weightedNatWeight 0 ≠ weightedNatWeight 1 := by norm_num [weightedNatWeight_def]
  have huneq : ∀ n x, weightedNatApproxControl n x ≠ weightedNatLimitControl x := fun n x h ↦ by
    have hval := congrArg Subtype.val h
    rw [weightedNatApproxControl_def, weightedNatLimitControl_def] at hval
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hu_tendsto : ∀ y, Tendsto (fun n ↦ weightedNatApproxControl n y) atTop
      (𝓝 (weightedNatLimitControl y)) := fun y ↦ by
    rw [tendsto_subtype_rng]
    simp_rw [weightedNatApproxControl_def, weightedNatLimitControl_def]
    refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
  have hc_meas : Measurable (Function.uncurry weightedNatCost) := by
    have heq : Function.uncurry weightedNatCost = fun p : ℕ × Set.Icc (0 : ℝ) 1 ↦
        (if p.1 = 0 then (0 : ℝ) else 1) + p.2.1 := funext fun ⟨y, a⟩ ↦ weightedNatCost_def y a
    rw [heq]
    exact ((measurable_of_countable (fun y : ℕ ↦ if y = 0 then (0 : ℝ) else 1)).comp
      measurable_fst).add (continuous_subtype_val.measurable.comp measurable_snd)
  have hc_cont : ∀ y, Continuous (fun a ↦ weightedNatCost y a) := fun y ↦ by
    have heq : (fun a ↦ weightedNatCost y a) = fun a : Set.Icc (0 : ℝ) 1 ↦
        (if y = 0 then (0 : ℝ) else 1) + a.1 := funext fun a ↦ weightedNatCost_def y a
    rw [heq]
    exact continuous_const.add continuous_subtype_val
  have hc_bdd : ∀ y a, |weightedNatCost y a| ≤ (2 : ℝ) := fun y a ↦ by
    have ha0 : 0 ≤ a.1 := a.2.1; have ha1 : a.1 ≤ 1 := a.2.2
    rw [weightedNatCost_def, abs_le]
    by_cases hy : y = 0 <;> simp [hy] <;> constructor <;> linarith
  refine ⟨hnontriv, hVneq, huneq, weightedNatWeight_one_le,
    weightedNatKernel_weighted_contraction, weightedNatKernel_anchor_bound,
    weightedNat_controlKernelConverges, hu_tendsto, ?_, fun x ↦ ?_⟩
  · exact tendsto_weightedInvariantMeasure_iSup_abs weightedNatKernel weightedNatWeight
      weightedNatWeight_measurable weightedNatWeight_one_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      weightedNatKernel_weighted_contraction weightedNatKernel_anchor_bound
      weightedNatApproxControl weightedNatApproxControl_measurable
      weightedNatLimitControl weightedNatLimitControl_measurable weightedNat_controlKernelConverges
  · exact tendsto_averageRewardFunctional_of_weighted_UE weightedNatKernel weightedNatWeight
      weightedNatWeight_measurable weightedNatWeight_one_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      weightedNatKernel_weighted_contraction weightedNatKernel_anchor_bound
      weightedNatCost hc_meas hc_cont 2 hc_bdd
      weightedNatApproxControl weightedNatApproxControl_measurable
      weightedNatLimitControl weightedNatLimitControl_measurable
      weightedNat_controlKernelConverges hu_tendsto x

end WeightedWitness

end Papers.arxiv_2412_00587

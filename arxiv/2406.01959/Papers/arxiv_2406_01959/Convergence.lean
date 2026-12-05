module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2406_01959.Basic
public import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Probability.StochasticApproximation.Storm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ada-STORM: Convergence Rate (Theorem 1), Erratum Counterexample, and 2D Witness

Two-stage adaptive clipped step-size absorption, explicit and asymptotic `O(T^{-1/3})` convergence
guarantees (Theorem 1 / `\label{thm:main_0}`), the non-concavity counterexample for
`max (t^{1/2}) (t^{1/(2(1-α))})`, and the nontrivial `EuclideanSpace ℝ (Fin 2)` non-convex
witness for `Papers.arxiv_2406_01959.Basic`.

## Main declarations

* `Papers.arxiv_2406_01959.adaStormAbsorbC0`, `Papers.arxiv_2406_01959.adaStormErrConst`,
  `Papers.arxiv_2406_01959.adaStormExplicitConst`,
  `Papers.arxiv_2406_01959.adaStormAsympConst`: explicit absorption and rate constants.
* `Papers.arxiv_2406_01959.adaStorm_rate_explicit`,
  `Papers.arxiv_2406_01959.adaStorm_rate_nonneg`,
  `Papers.arxiv_2406_01959.adaStorm_rate`: explicit and asymptotic
  `O((Δf^{1/(2(1-α))} + σ^{1/(1-α)} + L^{1/(2α)}) T^{-1/3})` convergence guarantees at a
  uniformly chosen stopping iterate.
* `Papers.arxiv_2406_01959.erratum3_max_rpow_not_concave`,
  `Papers.arxiv_2406_01959.erratum3_max_rpow_jensen_quarter`: counterexamples demonstrating that
  `t ↦ max (t ^ (1 / 2)) (t ^ (1 / (2 * (1 - α))))` is not concave on `[0, ∞)` (both at the
  boundary `α = 1 / 3` and strictly inside `(0, 1 / 3)` at `α = 1 / 4`), strictly violating
  Jensen's inequality on a two-point `Bool` distribution.
* `Papers.arxiv_2406_01959.exists_euclidean_fin2_nonconvex_adaStorm_witness`: non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)` with a non-convex smooth objective and `Bool` oracle
  satisfying every hypothesis of `adaStorm_rate_explicit`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2406.01959v1`):
* Section 3.2 and Appendix A, Theorem `\label{thm:main_0}`: `adaStorm_rate_explicit`,
  `adaStorm_rate_nonneg`, `adaStorm_rate`.

## Formalization Notes

* **Non-concavity of the maximum-power envelope in Appendix A**: After equation `\label{C0}`
  (lines 748–759), the proof passes `𝔼[Γ] ≤ 4 C₀` through
  `t ↦ max (t ^ (1 / 2)) (t ^ (1 / (2 * (1 - α))))` via Jensen's inequality, but this function is
  not concave across `t = 1` (`erratum3_max_rpow_not_concave`, `erratum3_max_rpow_jensen_quarter`).
  Replacing `max` by the sum `Γ ^ (1 / 2) + Γ ^ (1 / (2 * (1 - α)))`
  (`Optimization.sqrt_le_rpow_min_add_rpow_min`) repairs the proof, yielding the explicit constant
  `3 * C₀ ^ (1 / 2) + (4 * C₀) ^ (1 / (2 * (1 - α)))` while preserving the asymptotic rate.

## Implementation notes

* **Initial batch size rounding**: Setting `adaStormB₀ T = Nat.ceil ((T : ℝ) ^ (1 / 3 : ℝ))`
  realizes `B₀ = T^{1/3}` as a positive integer with `1 / B₀ ≤ T ^ (-1 / 3 : ℝ)` for all `T ≥ 1`.
* **Stage-1 constant accounting**: `adaStormErrConst` retains the Stage-1 contribution
  `2 * L ^ 2 * T ^ (1 / 3 : ℝ)` from line 796 alongside the Stage-2 terms in lines 804–818,
  preserving the asymptotic scaling `L ^ (1 / (2 * α))`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

/-! ### 5. Explicit constants, two-stage absorption, and Theorem 1 (`thm:main_0`) -/

section ConvergenceRates

/-- Stage-1/Stage-2 absorption constant `C₀` from the Young-decoupled energy inequality. -/
def adaStormAbsorbC0 (α Δf σ L : ℝ) : ℝ :=
  Optimization.adaptiveClippedAbsorbConst α (2 * Δf + 3 * σ ^ 2) (2 * L ^ 2) L

/-- Definitional unfolding of `adaStormAbsorbC0`. -/
theorem adaStormAbsorbC0_def (α Δf σ L : ℝ) :
    adaStormAbsorbC0 α Δf σ L =
      Optimization.adaptiveClippedAbsorbConst α (2 * Δf + 3 * σ ^ 2) (2 * L ^ 2) L := rfl

/-- Nonnegativity of `adaStormAbsorbC0` for `0 < α < 1 / 3`, `0 ≤ Δf`, and `0 ≤ L`. -/
theorem adaStormAbsorbC0_nonneg {α Δf σ L : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hΔf : 0 ≤ Δf) (hL : 0 ≤ L) :
    0 ≤ adaStormAbsorbC0 α Δf σ L := by
  rw [adaStormAbsorbC0_def]
  exact Optimization.adaptiveClippedAbsorbConst_nonneg hα0 hα1 (by positivity) (by positivity) hL

/-- First Young-decoupling coefficient in Lemma 3's `L`-dependent error bound. -/
def adaStormErrCoeff1 (α : ℝ) : ℝ :=
  2 * α * (1 - 2 * α) ^ ((1 - 2 * α) / (2 * α)) * (2 / (1 - 2 * α)) ^ (1 / (2 * α))

/-- Second Young-decoupling coefficient in Lemma 3's `L`-dependent error bound. -/
def adaStormErrCoeff2 (α : ℝ) : ℝ :=
  (α / (1 - α)) * ((1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α) * (2 / (1 - 2 * α)) ^ ((1 - α) / α)

/-- Explicit squared-error constant multiplying `T ^ (1 / 3)` in Lemma 3. -/
def adaStormErrConst (α Δf σ L : ℝ) : ℝ :=
  3 * σ ^ 2 + 2 * L ^ 2 + 4 * adaStormAbsorbC0 α Δf σ L * L +
    adaStormErrCoeff1 α * L ^ ((1 + 2 * α) / (2 * α)) + adaStormErrCoeff2 α * L ^ (1 / α)

/-- Definitional unfolding of `adaStormErrConst`. -/
theorem adaStormErrConst_def (α Δf σ L : ℝ) :
    adaStormErrConst α Δf σ L =
      3 * σ ^ 2 + 2 * L ^ 2 + 4 * adaStormAbsorbC0 α Δf σ L * L +
        adaStormErrCoeff1 α * L ^ ((1 + 2 * α) / (2 * α)) +
        adaStormErrCoeff2 α * L ^ (1 / α) := rfl

/-- Nonnegativity of `adaStormErrConst` for `0 < α < 1 / 3`, `0 ≤ Δf`, and `0 ≤ L`. -/
theorem adaStormErrConst_nonneg {α Δf σ L : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hΔf : 0 ≤ Δf) (hL : 0 ≤ L) : 0 ≤ adaStormErrConst α Δf σ L := by
  have h12 : 0 < 1 - 2 * α := by linarith
  have h1 : 0 < 1 - α := by linarith
  have hC0 := adaStormAbsorbC0_nonneg hα0 hα1 hΔf hL (σ := σ)
  rw [adaStormErrConst_def, adaStormErrCoeff1, adaStormErrCoeff2]; positivity

/-- Explicit problem-dependent constant multiplying `T ^ (-1 / 3)` in Theorem 1. -/
def adaStormExplicitConst (α Δf σ L : ℝ) : ℝ :=
  3 * (adaStormAbsorbC0 α Δf σ L) ^ (1 / 2 : ℝ) +
    (4 * adaStormAbsorbC0 α Δf σ L) ^ (1 / (2 * (1 - α))) +
    Real.sqrt (adaStormErrConst α Δf σ L)

/-- Definitional unfolding of `adaStormExplicitConst`. -/
theorem adaStormExplicitConst_def (α Δf σ L : ℝ) :
    adaStormExplicitConst α Δf σ L =
      3 * (adaStormAbsorbC0 α Δf σ L) ^ (1 / 2 : ℝ) +
        (4 * adaStormAbsorbC0 α Δf σ L) ^ (1 / (2 * (1 - α))) +
        Real.sqrt (adaStormErrConst α Δf σ L) := rfl

/-- Nonnegativity of `adaStormExplicitConst` for `0 < α < 1 / 3`, `0 ≤ Δf`, and `0 ≤ L`. -/
theorem adaStormExplicitConst_nonneg {α Δf σ L : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hΔf : 0 ≤ Δf) (hL : 0 ≤ L) : 0 ≤ adaStormExplicitConst α Δf σ L := by
  have hC0 := adaStormAbsorbC0_nonneg hα0 hα1 hΔf hL (σ := σ)
  rw [adaStormExplicitConst_def]; positivity

/-- Asymptotic `α`-dependent constant `K(α)` multiplying
`1 + Δf ^ (1 / (2 * (1 - α))) + σ ^ (1 / (1 - α)) + L ^ (1 / (2 * α))` in Theorem 1. -/
def adaStormAsympConst (α : ℝ) : ℝ := adaStormExplicitConst α 1 1 1

/-- Definitional unfolding of `adaStormAsympConst`. -/
theorem adaStormAsympConst_def (α : ℝ) :
    adaStormAsympConst α = adaStormExplicitConst α 1 1 1 := rfl

/-- Nonnegativity of `adaStormAsympConst` for `0 < α < 1 / 3`. -/
theorem adaStormAsympConst_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    0 ≤ adaStormAsympConst α :=
  adaStormExplicitConst_nonneg hα0 hα1 zero_le_one zero_le_one

private lemma measurable_adaptiveClippedCutoff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (M : ℝ) (T : ℕ) {a : ℕ → Ω → ℝ} (ha : ∀ i, Measurable (a i)) :
    Measurable (fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ a i ω) T) := by
  let s : Ω → ℕ := fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ a i ω) T
  let P_lt : ℕ → Ω → Prop := fun k ω ↦ k < T ∧ M < ∑ i ∈ Finset.range (k + 1), a i ω
  have hP : ∀ k, MeasurableSet {ω | P_lt k ω} := fun k ↦ by
    by_cases hk : k < T
    · simp only [P_lt, hk, true_and]
      exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ ha i)
    · simp [P_lt, hk]
  have hs_eq : ∀ n : ℕ, MeasurableSet (s ⁻¹' {n}) := fun n ↦ by
    by_cases hlt : n < T
    · have heq : s ⁻¹' {n} = {ω | P_lt n ω} ∩ ⋂ j ∈ Finset.range n, {ω | P_lt j ω}ᶜ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range]
        dsimp only [s]; rw [Optimization.adaptiveClippedCutoff_def]; split_ifs with h
        · rw [Nat.find_eq_iff h]
        · exact ⟨fun hTn ↦ absurd hTn.symm hlt.ne, fun ⟨hn, _⟩ ↦ absurd ⟨n, hn⟩ h⟩
      rw [heq]
      exact (hP n).inter (MeasurableSet.biInter (Finset.range n).countable_toSet fun j _ ↦
        (hP j).compl)
    · by_cases heqT : n = T
      · have heq : s ⁻¹' {n} = ⋂ j ∈ Finset.range T, {ω | P_lt j ω}ᶜ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
            Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_range, heqT]
          dsimp only [s]; rw [Optimization.adaptiveClippedCutoff_def]; split_ifs with h
          · exact ⟨fun hsT ↦ absurd hsT (Nat.find_spec h).1.ne,
              fun hn ↦ absurd (Nat.find_spec h) (hn (Nat.find h) (Nat.find_spec h).1)⟩
          · exact ⟨fun _ j hj hPj ↦ h ⟨j, hPj⟩, fun _ ↦ rfl⟩
        rw [heq]
        exact MeasurableSet.biInter (Finset.range T).countable_toSet fun j _ ↦ (hP j).compl
      · have hgt : T < n := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heqT)
        have heq : s ⁻¹' {n} = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          exact fun hsn ↦ (Optimization.adaptiveClippedCutoff_le M _ T).not_gt (hsn ▸ hgt)
        rw [heq]; exact MeasurableSet.empty
  intro u _; rw [show u = ⋃ n ∈ u, ({n} : Set ℕ) from by ext; simp, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion u.to_countable fun n _ ↦ hs_eq n

private lemma adaStorm_sum_eta_le_beta_inv {H Ξ Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x₀ : H} {gradEst : H → Ξ → H} {T : ℕ} (hT : 1 ≤ T) {α : ℝ}
    (hα : 0 ≤ α) (ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    ∑ t ∈ Finset.range T, adaStormEta x₀ gradEst T α ξ₀ ξ t ω ≤ (adaStormBeta T)⁻¹ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  calc ∑ t ∈ Finset.range T, adaStormEta x₀ gradEst T α ξ₀ ξ t ω
      ≤ ∑ _t ∈ Finset.range T, (adaStormM T)⁻¹ :=
        Finset.sum_le_sum fun t _ ↦ adaStormEta_le_inv hT hα x₀ gradEst ξ₀ ξ t ω
    _ = (T : ℝ) * (T : ℝ) ^ (-1 / 3 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, adaStormM_def,
          ← Real.rpow_neg hT_pos.le]; congr 2; norm_num
    _ = (T : ℝ) ^ (2 / 3 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    _ = (adaStormBeta T)⁻¹ := by
        rw [adaStormBeta_def, ← Real.rpow_neg hT_pos.le]; congr 1; norm_num

section RateHelpers

variable {H Ξ Ω : Type*} {mΞ : MeasurableSpace Ξ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
  {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ξ : ℕ → Ω → Ξ}
  (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ_meas : ∀ t, Measurable (ξ t))
  (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ) (hξ_map : ∀ t, P.map (ξ t) = μ)
  (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P)

include hT hα0 hα1 hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep in
private lemma adaStorm_absorption :
    let v := adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ
    let M := adaStormM T
    let s : Ω → ℕ := fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ ‖v i ω‖ ^ 2) T
    let S₁ : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (s ω), ‖v i ω‖ ^ 2
    let A : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ i ∈ Finset.Ico (s ω) T, ‖v i ω‖ ^ 2
    let Γ : Ω → ℝ := fun ω ↦ min (A ω) ((A ω) ^ (1 - α))
    Integrable (fun ω ↦ M⁻¹ * S₁ ω) P ∧ Integrable Γ P ∧
      (∀ ω, 0 ≤ M⁻¹ * S₁ ω) ∧ (∀ ω, 0 ≤ Γ ω) ∧
      ∫ ω, M⁻¹ * S₁ ω ∂P ≤ adaStormAbsorbC0 α prob.Δf prob.σ prob.L ∧
      ∫ ω, Γ ω ∂P ≤ 4 * adaStormAbsorbC0 α prob.Δf prob.σ prob.L := by
  intro v M s S₁ A Γ
  let ℱ := adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas
  let η := adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ
  let β := adaStormBeta T
  let C₀ := adaStormAbsorbC0 α prob.Δf prob.σ prob.L
  have hml := adaStorm_measurable_L2 prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hv_meas : ∀ i, Measurable (fun ω ↦ ‖v i ω‖ ^ 2) := fun i ↦
    ((hml i i le_rfl).1.mono (ℱ.le i) le_rfl).norm.pow_const 2
  have hs_meas : Measurable s := measurable_adaptiveClippedCutoff M T hv_meas
  have hS₁_meas : Measurable S₁ := by
    rw [show S₁ = fun ω ↦ ∑ i ∈ Finset.range T, if i < s ω then ‖v i ω‖ ^ 2 else 0 from
      funext fun ω ↦ by
        dsimp only [S₁]; rw [← Finset.sum_filter]; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ ⟨lt_of_lt_of_le h (Optimization.adaptiveClippedCutoff_le M _ T), h⟩,
          fun h ↦ h.2⟩]
    exact Finset.measurable_sum _ fun i _ ↦
      Measurable.ite (measurableSet_lt measurable_const hs_meas) (hv_meas i) measurable_const
  have hA_meas : Measurable A := by
    refine measurable_const.mul ?_
    rw [show (fun ω ↦ ∑ i ∈ Finset.Ico (s ω) T, ‖v i ω‖ ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.range T, if s ω ≤ i then ‖v i ω‖ ^ 2 else 0 from
      funext fun ω ↦ by rw [← Finset.sum_filter]; congr 1; ext i; simp; tauto]
    exact Finset.measurable_sum _ fun i _ ↦
      Measurable.ite (measurableSet_le hs_meas measurable_const) (hv_meas i) measurable_const
  have hΓ_meas : Measurable Γ := hA_meas.min (hA_meas.pow_const (1 - α))
  have hV_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range T, ‖v i ω‖ ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ (hml i i le_rfl).2.2.2.2.1.integrable_norm_pow (by norm_num)
  have hM_pos : 0 < M := adaStormM_pos hT
  have hM1 : 1 ≤ M := one_le_adaStormM hT
  have hS₁_nn : ∀ ω, 0 ≤ M⁻¹ * S₁ ω := fun ω ↦
    mul_nonneg (inv_nonneg.2 hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA_nn : ∀ ω, 0 ≤ A ω := fun ω ↦
    mul_nonneg (inv_nonneg.2 hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hΓ_nn : ∀ ω, 0 ≤ Γ ω := fun ω ↦ le_min (hA_nn ω) (Real.rpow_nonneg (hA_nn ω) _)
  have hS₁_int : Integrable (fun ω ↦ M⁻¹ * S₁ ω) P :=
    (hV_int.const_mul M⁻¹).mono' (measurable_const.mul hS₁_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hS₁_nn ω)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Optimization.adaptiveClippedCutoff_le M _ T))
          (fun _ _ _ ↦ sq_nonneg _)) (inv_nonneg.2 hM_pos.le))
  have hΓ_int : Integrable Γ P :=
    (hV_int.const_mul M⁻¹).mono' hΓ_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hΓ_nn ω)]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun _ _ _ ↦ sq_nonneg _)
        (inv_nonneg.2 hM_pos.le)))
  have h13α : 0 < 1 - 3 * α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hlow : ∀ ω, M⁻¹ * S₁ ω + (1 / 2 : ℝ) * Γ ω ≤ ∑ t ∈ Finset.range T, η t ω * ‖v t ω‖ ^ 2 :=
    fun ω ↦ Optimization.sum_range_adaptiveClippedStep_mul_ge hM_pos hα0 (by linarith)
      (fun _ ↦ sq_nonneg _) T
  have hupp : ∀ ω, (2 * prob.Δf + prob.σ ^ 2) +
      (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 +
      prob.L * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 +
      2 * β * prob.σ ^ 2 * ∑ t ∈ Finset.range T, η t ω ≤ C₀ + (1 / 4 : ℝ) * Γ ω := fun ω ↦ by
    have hk3 := Optimization.sum_range_adaptiveClippedStep_pow_mul_le (k := 3)
      (a := fun i ↦ ‖v i ω‖ ^ 2) (by omega) hM_pos hα0 (by norm_num; linarith)
      (fun _ ↦ sq_nonneg _) T
    have hk2 := Optimization.sum_range_adaptiveClippedStep_pow_mul_le (k := 2)
      (a := fun i ↦ ‖v i ω‖ ^ 2) (by omega) hM_pos hα0 (by norm_num; linarith)
      (fun _ ↦ sq_nonneg _) T
    push_cast at hk3 hk2
    have hk3_sc : (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ≤
        2 * prob.L ^ 2 + (2 * prob.L ^ 2 / (1 - 3 * α)) * (A ω) ^ (1 - 3 * α) := by
      rw [div_eq_mul_inv, adaStormBeta_inv_eq_M_sq hT]
      have hm := mul_le_mul_of_nonneg_left hk3 (by positivity : 0 ≤ 2 * prob.L ^ 2 * M ^ 2)
      have hcan : 2 * prob.L ^ 2 * M ^ 2 * M ^ (1 - (3 : ℝ)) = 2 * prob.L ^ 2 := by
        rw [mul_assoc, ← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; push_cast
        rw [show (2 : ℝ) + (1 - 3) = 0 by norm_num, Real.rpow_zero, mul_one]
      refine hm.trans_eq ?_; rw [show (2 * prob.L ^ 2 * M ^ 2) * (M ^ (1 - (3 : ℝ)) *
          (1 + 1 / (1 - 3 * α) * A ω ^ (1 - 3 * α))) =
        (2 * prob.L ^ 2 * M ^ 2 * M ^ (1 - (3 : ℝ))) * (1 + 1 / (1 - 3 * α) * A ω ^ (1 - 3 * α))
        by ring, hcan]; ring
    have hk2_sc : prob.L * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ≤
        prob.L + (prob.L / (1 - 2 * α)) * (A ω) ^ (1 - 2 * α) := by
      have hM_le : M ^ (1 - (2 : ℝ)) ≤ 1 := by
        rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
        exact inv_le_one_of_one_le₀ hM1
      exact (mul_le_mul_of_nonneg_left hk2 prob.hL_nonneg).trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hM_le (by positivity)).trans_eq (one_mul _))
        prob.hL_nonneg) |>.trans_eq (by ring)
    have hy3 := Optimization.mul_rpow_le_const_add_min hα0 h13α (by linarith : 1 - 3 * α < 1 - α)
      (by norm_num : (0 : ℝ) < 1 / 8)
      (div_nonneg (mul_nonneg zero_le_two (sq_nonneg prob.L)) h13α.le) (hA_nn ω)
    have hy2 := Optimization.mul_rpow_le_const_add_min hα0 h12α (by linarith : 1 - 2 * α < 1 - α)
      (by norm_num : (0 : ℝ) < 1 / 8) (div_nonneg prob.hL_nonneg h12α.le) (hA_nn ω)
    rw [show 1 - (1 - 3 * α) = 3 * α by ring, show 1 - α - (1 - 3 * α) = 2 * α by ring,
      show (1 - 3 * α) / (1 / 8 : ℝ) = 8 * (1 - 3 * α) by ring,
      show (1 - 3 * α) / ((1 - α) * (1 / 8 : ℝ)) = 8 * (1 - 3 * α) / (1 - α) by
        field_simp [h1α.ne']] at hy3
    rw [show 1 - (1 - 2 * α) = 2 * α by ring, show 1 - α - (1 - 2 * α) = α by ring,
      show (1 - 2 * α) / (1 / 8 : ℝ) = 8 * (1 - 2 * α) by ring,
      show (1 - 2 * α) / ((1 - α) * (1 / 8 : ℝ)) = 8 * (1 - 2 * α) / (1 - α) by
        field_simp [h1α.ne']] at hy2
    have hη_sum : 2 * β * prob.σ ^ 2 * ∑ t ∈ Finset.range T, η t ω ≤ 2 * prob.σ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left
        (adaStorm_sum_eta_le_beta_inv (x₀ := prob.x₀) (gradEst := prob.gradEst)
          hT hα0.le ξ₀ ξ ω)
        (mul_nonneg (mul_nonneg zero_le_two (adaStormBeta_pos hT).le) (sq_nonneg prob.σ))
      rwa [show 2 * β * prob.σ ^ 2 * β⁻¹ = 2 * prob.σ ^ 2 by
        dsimp only [β]; field_simp [(adaStormBeta_pos hT).ne']] at hm
    dsimp only [C₀]; rw [adaStormAbsorbC0_def, Optimization.adaptiveClippedAbsorbConst_def]
    linarith
  have hηv_int : ∀ t, Integrable (fun ω ↦ η t ω * ‖v t ω‖ ^ 2) P := fun t ↦ by
    simpa only [pow_one] using adaStorm_eta_pow_norm_v_sq_integrable prob hT hα0.le hξ₀_meas
      hξ_meas hξ₀_map hξ_map hIndep t 1
  have hη_int := adaStorm_eta_integrable prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hη2v_int := fun t ↦
    adaStorm_eta_pow_norm_v_sq_integrable prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep t 2
  have hη3v_int := fun t ↦
    adaStorm_eta_pow_norm_v_sq_integrable prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep t 3
  have hlow_int : Integrable (fun ω ↦ M⁻¹ * S₁ ω + (1 / 2 : ℝ) * Γ ω) P :=
    hS₁_int.add (hΓ_int.const_mul _)
  have hint_low := integral_mono hlow_int (integrable_finsetSum _ fun t _ ↦ hηv_int t) hlow
  rw [integral_add hS₁_int (hΓ_int.const_mul _), integral_const_mul (1 / 2 : ℝ) Γ,
    integral_finsetSum _ fun t _ ↦ hηv_int t] at hint_low
  have hlem2 := adaStorm_lemma2 prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have h_r1 : Integrable (fun ω ↦ (2 * prob.Δf + prob.σ ^ 2) +
      (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 3 * ‖v t ω‖ ^ 2) P :=
    (integrable_const _).add ((integrable_finsetSum _ fun t _ ↦ hη3v_int t).const_mul _)
  have h_r2 : Integrable (fun ω ↦ prob.L * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2) P :=
    (integrable_finsetSum _ fun t _ ↦ hη2v_int t).const_mul _
  have h_r3 : Integrable (fun ω ↦ 2 * β * prob.σ ^ 2 * ∑ t ∈ Finset.range T, η t ω) P :=
    (integrable_finsetSum _ fun t _ ↦ hη_int t).const_mul _
  have h_r12 : Integrable (fun ω ↦ (2 * prob.Δf + prob.σ ^ 2) +
      (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 +
      prob.L * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2) P := h_r1.add h_r2
  have hlhs_int : Integrable (fun ω ↦ (2 * prob.Δf + prob.σ ^ 2) +
      (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 +
      prob.L * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 +
      2 * β * prob.σ ^ 2 * ∑ t ∈ Finset.range T, η t ω) P := h_r12.add h_r3
  have hrhs_int : Integrable (fun ω ↦ C₀ + (1 / 4 : ℝ) * Γ ω) P :=
    (integrable_const C₀).add (hΓ_int.const_mul (1 / 4 : ℝ))
  have hint_upp := integral_mono hlhs_int hrhs_int hupp
  rw [integral_add h_r12 h_r3, integral_add h_r1 h_r2, integral_add (integrable_const _)
      ((integrable_finsetSum _ fun t _ ↦ hη3v_int t).const_mul _),
    integral_add (integrable_const C₀) (hΓ_int.const_mul (1 / 4 : ℝ)),
    integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul,
    integral_const_mul (1 / 4 : ℝ) Γ] at hint_upp
  have hS₁_nn_int : 0 ≤ ∫ ω, M⁻¹ * S₁ ω ∂P := integral_nonneg hS₁_nn
  have hΓ_nn_int : 0 ≤ ∫ ω, Γ ω ∂P := integral_nonneg hΓ_nn
  exact ⟨hS₁_int, hΓ_int, hS₁_nn, hΓ_nn, by linarith, by linarith⟩

include hT hα0 hα1 hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep in
private lemma adaStorm_avg_gradEst_norm_le :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω‖ ∂P ≤
      (3 * (adaStormAbsorbC0 α prob.Δf prob.σ prob.L) ^ (1 / 2 : ℝ) +
        (4 * adaStormAbsorbC0 α prob.Δf prob.σ prob.L) ^ (1 / (2 * (1 - α)))) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let v := adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ
  let M := adaStormM T
  let s : Ω → ℕ := fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ ‖v i ω‖ ^ 2) T
  let S₁ : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (s ω), ‖v i ω‖ ^ 2
  let A : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ i ∈ Finset.Ico (s ω) T, ‖v i ω‖ ^ 2
  let Γ : Ω → ℝ := fun ω ↦ min (A ω) ((A ω) ^ (1 - α))
  obtain ⟨hS₁_int, hΓ_int, hS₁_nn, hΓ_nn, hS₁_bd, hΓ_bd⟩ :=
    adaStorm_absorption prob hT hα0 hα1 hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hml := adaStorm_measurable_L2 prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hv_int : ∀ t, Integrable (fun ω ↦ ‖v t ω‖) P := fun t ↦
    (hml t t le_rfl).2.2.2.2.1.norm.integrable one_le_two
  have hj1 := ProbabilityTheory.integral_rpow_le_rpow_integral (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (Eventually.of_forall hS₁_nn) hS₁_int
  have hj2 := ProbabilityTheory.integral_rpow_le_rpow_integral (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (Eventually.of_forall hΓ_nn) hΓ_int
  have hp_pos : (0 : ℝ) < 1 / (2 * (1 - α)) := by positivity [show 0 < 1 - α by linarith]
  have hp_le : 1 / (2 * (1 - α)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hj3 := ProbabilityTheory.integral_rpow_le_rpow_integral hp_pos hp_le
    (Eventually.of_forall hΓ_nn) hΓ_int
  have hC₀_nn := adaStormAbsorbC0_nonneg hα0 hα1 prob.Δf_nonneg prob.hL_nonneg (σ := prob.σ)
  have hpath : ∀ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖v t ω‖ ≤
      ((M⁻¹ * S₁ ω) ^ (1 / 2 : ℝ) + Γ ω ^ (1 / 2 : ℝ) + Γ ω ^ (1 / (2 * (1 - α)))) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := fun ω ↦ by
    have havg := Optimization.adaptiveClippedStep_avg_sqrt_le hT (adaStormM_def T) hα0.le
      (by linarith) (fun _ ↦ sq_nonneg _) (le_refl (M⁻¹ * S₁ ω))
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow] at havg; exact havg
  have hj12 : Integrable (fun ω ↦ (M⁻¹ * S₁ ω) ^ (1 / 2 : ℝ) + Γ ω ^ (1 / 2 : ℝ)) P :=
    hj1.1.add hj2.1
  have hj123 : Integrable (fun ω ↦ (M⁻¹ * S₁ ω) ^ (1 / 2 : ℝ) + Γ ω ^ (1 / 2 : ℝ) +
      Γ ω ^ (1 / (2 * (1 - α)))) P := hj12.add hj3.1
  have hrhs_int : Integrable (fun ω ↦ ((M⁻¹ * S₁ ω) ^ (1 / 2 : ℝ) + Γ ω ^ (1 / 2 : ℝ) +
      Γ ω ^ (1 / (2 * (1 - α)))) * (T : ℝ) ^ (-1 / 3 : ℝ)) P := hj123.mul_const _
  have hint :=
    integral_mono ((integrable_finsetSum _ fun t _ ↦ hv_int t).const_mul _) hrhs_int hpath
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hv_int t, integral_mul_const,
    integral_add hj12 hj3.1, integral_add hj1.1 hj2.1] at hint
  have h1_bd := hj1.2.trans (Real.rpow_le_rpow (integral_nonneg hS₁_nn) hS₁_bd (by norm_num))
  have h2_bd : ∫ ω, Γ ω ^ (1 / 2 : ℝ) ∂P ≤
      2 * (adaStormAbsorbC0 α prob.Δf prob.σ prob.L) ^ (1 / 2 : ℝ) := by
    have h4 : (4 * adaStormAbsorbC0 α prob.Δf prob.σ prob.L) ^ (1 / 2 : ℝ) =
        2 * (adaStormAbsorbC0 α prob.Δf prob.σ prob.L) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hC₀_nn, show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact hj2.2.trans ((Real.rpow_le_rpow (integral_nonneg hΓ_nn) hΓ_bd (by norm_num)).trans_eq h4)
  have h3_bd := hj3.2.trans (Real.rpow_le_rpow (integral_nonneg hΓ_nn) hΓ_bd hp_pos.le)
  exact hint.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg T) _))

include hT hα0 hα1 hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep in
private lemma adaStorm_error_sum_bound :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ t ω -
          prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ t ω)‖ ∂P ≤
      Real.sqrt (adaStormErrConst α prob.Δf prob.σ prob.L) * (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let v := adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ
  let x := adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ
  let η := adaStormEta prob.x₀ prob.gradEst T α ξ₀ ξ
  let β := adaStormBeta T
  let M := adaStormM T
  let e : ℕ → Ω → H := fun k ω ↦ v k ω - prob.gradf (x k ω)
  let s : Ω → ℕ := fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ ‖v i ω‖ ^ 2) T
  let A : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ i ∈ Finset.Ico (s ω) T, ‖v i ω‖ ^ 2
  let Γ : Ω → ℝ := fun ω ↦ min (A ω) ((A ω) ^ (1 - α))
  obtain ⟨_, hΓ_int, _, hΓ_nn, _, hΓ_bd⟩ :=
    adaStorm_absorption prob hT hα0 hα1 hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hml := adaStorm_measurable_L2 prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have he_L2 : ∀ k, MemLp (e k) 2 P := fun k ↦
    (hml k k le_rfl).2.2.2.2.1.sub (memLp_gradf_of_memLp prob (hml k k le_rfl).2.2.2.2.2.1)
  have hη2v_int := fun k ↦
    adaStorm_eta_pow_norm_v_sq_integrable prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep k 2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hM_pos : 0 < M := adaStormM_pos hT
  have h12α : 0 < 1 - 2 * α := by linarith
  have h1α : 0 < 1 - α := by linarith
  let C_L := 2 * prob.L ^ 2 + adaStormErrCoeff1 α * prob.L ^ ((1 + 2 * α) / (2 * α)) +
    adaStormErrCoeff2 α * prob.L ^ (1 / α)
  have hpath : ∀ ω, (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ≤
      (C_L + prob.L * Γ ω) * (T : ℝ) ^ (1 / 3 : ℝ) := fun ω ↦ by
    have hk2 := Optimization.sum_range_adaptiveClippedStep_pow_mul_le (k := 2)
      (a := fun i ↦ ‖v i ω‖ ^ 2) (by omega) hM_pos hα0 (by norm_num; linarith)
      (fun _ ↦ sq_nonneg _) T
    push_cast at hk2
    have hM_can : 2 * prob.L ^ 2 * M ^ 2 * M ^ (1 - (2 : ℝ)) =
        2 * prob.L ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; push_cast
      rw [show (2 : ℝ) + (1 - 2) = 1 by norm_num, Real.rpow_one]
      dsimp only [M]; rw [adaStormM_def]
    have hA_nn : 0 ≤ A ω :=
      mul_nonneg (inv_nonneg.2 hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hstep1 : (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ≤
        (2 * prob.L ^ 2 + (2 * prob.L ^ 2 / (1 - 2 * α)) * (A ω) ^ (1 - 2 * α)) *
          (T : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_eq_mul_inv, adaStormBeta_inv_eq_M_sq hT]
      have hm := mul_le_mul_of_nonneg_left hk2 (by positivity : 0 ≤ 2 * prob.L ^ 2 * M ^ 2)
      refine hm.trans_eq ?_; rw [show (2 * prob.L ^ 2 * M ^ 2) * (M ^ (1 - (2 : ℝ)) *
          (1 + 1 / (1 - 2 * α) * A ω ^ (1 - 2 * α))) =
        (2 * prob.L ^ 2 * M ^ 2 * M ^ (1 - (2 : ℝ))) * (1 + 1 / (1 - 2 * α) * A ω ^ (1 - 2 * α))
        by ring, hM_can]; ring
    have hyoung_L : (2 * prob.L ^ 2 / (1 - 2 * α)) * (A ω) ^ (1 - 2 * α) ≤
        adaStormErrCoeff1 α * prob.L ^ ((1 + 2 * α) / (2 * α)) +
          adaStormErrCoeff2 α * prob.L ^ (1 / α) + prob.L * Γ ω := by
      rcases prob.hL_nonneg.eq_or_lt with hL0 | hL_pos
      · have hc1 : 0 ≤ adaStormErrCoeff1 α := by rw [adaStormErrCoeff1]; positivity
        have hc2 : 0 ≤ adaStormErrCoeff2 α := by rw [adaStormErrCoeff2]; positivity
        rw [← hL0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
          zero_div]
        positivity
      · have hy := Optimization.mul_rpow_le_const_add_min hα0 h12α
          (by linarith : 1 - 2 * α < 1 - α) hL_pos
          (div_nonneg (mul_nonneg zero_le_two (sq_nonneg prob.L)) h12α.le) hA_nn
        have hc1 : (1 - (1 - 2 * α)) * ((1 - 2 * α) / prob.L) ^ ((1 - 2 * α) / (1 - (1 - 2 * α))) *
            (2 * prob.L ^ 2 / (1 - 2 * α)) ^ (1 / (1 - (1 - 2 * α))) =
            adaStormErrCoeff1 α * prob.L ^ ((1 + 2 * α) / (2 * α)) := by
          rw [show 1 - (1 - 2 * α) = 2 * α by ring, div_eq_mul_inv, Real.mul_rpow h12α.le
              (inv_nonneg.2 hL_pos.le),
            show 2 * prob.L ^ 2 / (1 - 2 * α) = (2 / (1 - 2 * α)) * prob.L ^ 2 by ring,
            Real.mul_rpow (div_nonneg zero_le_two h12α.le) (sq_nonneg prob.L),
            ← Real.rpow_natCast prob.L 2, ← Real.rpow_mul hL_pos.le,
            Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le, adaStormErrCoeff1]
          push_cast
          calc _ = (2 * α * (1 - 2 * α) ^ ((1 - 2 * α) / (2 * α)) *
                  (2 / (1 - 2 * α)) ^ (1 / (2 * α))) *
                  (prob.L ^ (-((1 - 2 * α) / (2 * α))) * prob.L ^ (2 * (1 / (2 * α)))) := by ring
            _ = _ := by rw [← Real.rpow_add hL_pos]; congr 3; field_simp; ring
        have hc2 : ((1 - α - (1 - 2 * α)) / (1 - α)) *
              ((1 - 2 * α) / ((1 - α) * prob.L)) ^ ((1 - 2 * α) / (1 - α - (1 - 2 * α))) *
              (2 * prob.L ^ 2 / (1 - 2 * α)) ^ ((1 - α) / (1 - α - (1 - 2 * α))) =
            adaStormErrCoeff2 α * prob.L ^ (1 / α) := by
          rw [show 1 - α - (1 - 2 * α) = α by ring,
            show (1 - 2 * α) / ((1 - α) * prob.L) = ((1 - 2 * α) / (1 - α)) * prob.L⁻¹ by
              field_simp [h1α.ne', hL_pos.ne'],
            Real.mul_rpow (div_nonneg h12α.le h1α.le) (inv_nonneg.2 hL_pos.le),
            show 2 * prob.L ^ 2 / (1 - 2 * α) = (2 / (1 - 2 * α)) * prob.L ^ 2 by ring,
            Real.mul_rpow (div_nonneg zero_le_two h12α.le) (sq_nonneg prob.L),
            ← Real.rpow_natCast prob.L 2, ← Real.rpow_mul hL_pos.le,
            Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le, adaStormErrCoeff2]
          push_cast
          calc _ = ((α / (1 - α)) * ((1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α) *
                  (2 / (1 - 2 * α)) ^ ((1 - α) / α)) *
                  (prob.L ^ (-((1 - 2 * α) / α)) * prob.L ^ (2 * ((1 - α) / α))) := by ring
            _ = _ := by rw [← Real.rpow_add hL_pos]; congr 3; field_simp; ring
        rw [hc1, hc2] at hy; exact hy
    exact hstep1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_L]; linarith)
      (Real.rpow_nonneg hT_pos.le _))
  have hrhs_int : Integrable (fun ω ↦ (C_L + prob.L * Γ ω) * (T : ℝ) ^ (1 / 3 : ℝ)) P :=
    ((integrable_const C_L).add (hΓ_int.const_mul prob.L)).mul_const _
  have hint_path := integral_mono ((integrable_finsetSum _ fun t _ ↦ hη2v_int t).const_mul _)
    hrhs_int hpath
  rw [integral_mul_const, integral_add (integrable_const C_L) (hΓ_int.const_mul prob.L),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hint_path
  have hlem3 := adaStorm_lemma3 prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hE_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂P ≤
      adaStormErrConst α prob.Δf prob.σ prob.L * (T : ℝ) ^ (1 / 3 : ℝ) := by
    have hΓL := mul_le_mul_of_nonneg_left hΓ_bd prob.hL_nonneg
    have hCL_bd : C_L + prob.L * ∫ ω, Γ ω ∂P ≤
        2 * prob.L ^ 2 + 4 * adaStormAbsorbC0 α prob.Δf prob.σ prob.L * prob.L +
          adaStormErrCoeff1 α * prob.L ^ ((1 + 2 * α) / (2 * α)) +
          adaStormErrCoeff2 α * prob.L ^ (1 / α) := by
      dsimp only [C_L]; linarith
    have hr := mul_le_mul_of_nonneg_right hCL_bd (Real.rpow_nonneg hT_pos.le (1 / 3 : ℝ))
    have h2l : (2 * prob.L ^ 2 / β) * ∫ ω, ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P =
        ∫ ω, (2 * prob.L ^ 2 / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ∂P :=
      (integral_const_mul _ _).symm
    have hLmul : ∫ ω, prob.L * Γ ω ∂P = prob.L * ∫ ω, Γ ω ∂P := integral_const_mul _ _
    rw [hLmul] at hint_path
    rw [adaStormErrConst_def]; linarith
  have hjensen : ∀ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖e t ω‖ ^ 2 ∂P) :=
    fun t _ ↦ by simpa only [Real.sqrt_sq (norm_nonneg _)] using
      (ProbabilityTheory.integrable_and_integral_sqrt_le_sqrt_integral
        (Eventually.of_forall fun ω ↦ sq_nonneg ‖e t ω‖)
        ((he_L2 t).integrable_norm_pow (by norm_num))).2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ))
    (fun t ↦ Real.sqrt (∫ ω, ‖e t ω‖ ^ 2 ∂P))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)] at hcs
  have hsum_le : ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ∂P ≤
      Real.sqrt ((T : ℝ) * (adaStormErrConst α prob.Δf prob.σ prob.L * (T : ℝ) ^ (1 / 3 : ℝ))) :=
    (Finset.sum_le_sum hjensen).trans ((Real.le_sqrt_of_sq_le hcs).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE_sum hT_pos.le)))
  have hT_pow : (T : ℝ)⁻¹ * Real.sqrt ((T : ℝ) *
      (adaStormErrConst α prob.Δf prob.σ prob.L * (T : ℝ) ^ (1 / 3 : ℝ))) =
      Real.sqrt (adaStormErrConst α prob.Δf prob.σ prob.L) * (T : ℝ) ^ (-1 / 3 : ℝ) := by
    rw [show (T : ℝ) * (adaStormErrConst α prob.Δf prob.σ prob.L * (T : ℝ) ^ (1 / 3 : ℝ)) =
        adaStormErrConst α prob.Δf prob.σ prob.L * ((T : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ)) by ring,
      Real.sqrt_mul (adaStormErrConst_nonneg hα0 hα1 prob.Δf_nonneg prob.hL_nonneg)]
    simp_rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rhs; arg 1; lhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos, ← Real.rpow_mul hT_pos.le,
      show ((1 : ℝ) + 1 / 3) * (1 / 2) = 2 / 3 by norm_num, mul_left_comm,
      ← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hT_pos]
    congr 2; norm_num
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hT_pos.le)).trans_eq hT_pow

end RateHelpers

section RatePublic

variable {H Ξ Ω : Type*} {mΞ : MeasurableSpace Ξ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Main Theorem 1 (explicit constant):** expected gradient norm at an independent uniform
random iterate `τ : Ω → Fin T` decays at rate `adaStormExplicitConst α prob.Δf prob.σ prob.L *
(T : ℝ) ^ (-1 / 3 : ℝ)` for `0 < α < 1 / 3` and `1 ≤ T`. -/
theorem adaStorm_rate_explicit (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3) {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ξ : ℕ → Ω → Ξ}
    (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P) {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_unif : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hτ_indep : IndepFun τ (fun ω i ↦ Sum.elim ξ₀ ξ i ω) P) :
    ∫ ω, ‖prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ (τ ω) ω)‖ ∂P ≤
      adaStormExplicitConst α prob.Δf prob.σ prob.L * (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let v := adaStormV prob.x₀ prob.gradEst T α ξ₀ ξ
  let x := adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ
  let ℱ := adaStormFiltration ξ₀ ξ hξ₀_meas hξ_meas
  have hml := adaStorm_measurable_L2 prob hT hα0.le hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have hg_int : ∀ t < T, Integrable (fun ω ↦ ‖prob.gradf (x t ω)‖) P := fun t _ ↦
    (memLp_gradf_of_memLp prob (hml t t le_rfl).2.2.2.2.2.1).norm.integrable one_le_two
  let Θ : Ω → Fin (adaStormB₀ T) ⊕ ℕ → Ξ := fun ω i ↦ Sum.elim ξ₀ ξ i ω
  have hΘ : Measurable[(MeasurableSpace.pi).comap Θ] Θ := Measurable.of_comap_le le_rfl
  have hℱ_le : ∀ k, ℱ k ≤ (MeasurableSpace.pi :
      MeasurableSpace (Fin (adaStormB₀ T) ⊕ ℕ → Ξ)).comap Θ := fun k ↦
    sup_le (iSup_le fun i ↦ ((measurable_pi_apply (Sum.inl i)).comp hΘ).comap_le)
      (iSup₂_le fun s _ ↦ ((measurable_pi_apply (Sum.inr s)).comp hΘ).comap_le)
  have hg_meas : ∀ k : Fin T, Measurable[ℱ k] (fun ω ↦ ‖prob.gradf (x k ω)‖) := fun k ↦ by
    let : MeasurableSpace Ω := ℱ k
    exact (prob.continuous_gradf.measurable.comp (hml k k le_rfl).2.1).norm
  have hind_k : ∀ k : Fin T, IndepFun τ (fun ω ↦ ‖prob.gradf (x k ω)‖) P := fun k ↦
    ProbabilityTheory.indep_of_indep_of_le_right hτ_indep ((hg_meas k).comap_le.trans (hℱ_le k))
  have hstop := ProbabilityTheory.integral_norm_grad_stopping_eq hτ_meas hτ_unif hg_int hind_k
  have hv_int : ∀ t, Integrable (fun ω ↦ ‖v t ω‖) P := fun t ↦
    (hml t t le_rfl).2.2.2.2.1.norm.integrable one_le_two
  have he_int : ∀ t, Integrable (fun ω ↦ ‖v t ω - prob.gradf (x t ω)‖) P := fun t ↦
    ((hml t t le_rfl).2.2.2.2.1.sub (memLp_gradf_of_memLp prob
      (hml t t le_rfl).2.2.2.2.2.1)).norm.integrable one_le_two
  have htri : ∀ t < T, ∫ ω, ‖prob.gradf (x t ω)‖ ∂P ≤
      ∫ ω, ‖v t ω‖ ∂P + ∫ ω, ‖v t ω - prob.gradf (x t ω)‖ ∂P := fun t ht ↦ by
    have hve_int : Integrable (fun ω ↦ ‖v t ω‖ + ‖v t ω - prob.gradf (x t ω)‖) P :=
      (hv_int t).add (he_int t)
    exact (integral_mono (hg_int t ht) hve_int fun ω ↦ by
      simpa only [sub_sub_cancel] using norm_sub_le (v t ω) (v t ω - prob.gradf (x t ω))).trans_eq
      (integral_add (hv_int t) (he_int t))
  have hsum_tri : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖prob.gradf (x t ω)‖ ∂P ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖v t ω‖ ∂P +
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖v t ω - prob.gradf (x t ω)‖ ∂P := by
    have h1 := Finset.sum_le_sum fun t ht ↦ htri t (Finset.mem_range.1 ht)
    rw [Finset.sum_add_distrib] at h1
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg T))).trans_eq (mul_add _ _ _)
  have h1 := adaStorm_avg_gradEst_norm_le prob hT hα0 hα1 hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  have h2 := adaStorm_error_sum_bound prob hT hα0 hα1 hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
  rw [hstop, adaStormExplicitConst_def]; linarith

/-- Nonnegativity of `adaStorm_rate_explicit`'s upper bound. -/
theorem adaStorm_rate_nonneg {α Δf σ L : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hΔf : 0 ≤ Δf) (hL : 0 ≤ L) (T : ℕ) :
    0 ≤ adaStormExplicitConst α Δf σ L * (T : ℝ) ^ (-1 / 3 : ℝ) :=
  mul_nonneg (adaStormExplicitConst_nonneg hα0 hα1 hΔf hL) (Real.rpow_nonneg (Nat.cast_nonneg T) _)

private lemma adaStormExplicitConst_le_asymp {α Δf σ L : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hΔf : 0 ≤ Δf) (hσ : 0 ≤ σ) (hL : 0 ≤ L) :
    adaStormExplicitConst α Δf σ L ≤ adaStormAsympConst α *
      (1 + Δf ^ (1 / (2 * (1 - α))) + σ ^ (1 / (1 - α)) + L ^ (1 / (2 * α))) := by
  let S := 1 + Δf ^ (1 / (2 * (1 - α))) + σ ^ (1 / (1 - α)) + L ^ (1 / (2 * α))
  let q := 2 * (1 - α)
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h13α : 0 < 1 - 3 * α := by linarith
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have h1S : 1 ≤ S := by
    dsimp only [S]
    linarith [Real.rpow_nonneg hΔf (1 / (2 * (1 - α))), Real.rpow_nonneg hσ (1 / (1 - α)),
      Real.rpow_nonneg hL (1 / (2 * α))]
  have hS0 : 0 ≤ S := zero_le_one.trans h1S
  have hΔ_bd : Δf ≤ S ^ q := by
    have h1 : Δf ^ (1 / q) ≤ S := by
      dsimp only [S, q]
      linarith [Real.rpow_nonneg hσ (1 / (1 - α)), Real.rpow_nonneg hL (1 / (2 * α))]
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hΔf _) h1 hq_pos.le
    rwa [← Real.rpow_mul hΔf, one_div_mul_cancel hq_pos.ne', Real.rpow_one] at h2
  have hσ_bd : σ ^ 2 ≤ S ^ q := by
    have h1 : σ ^ (1 / (1 - α)) ≤ S := by
      dsimp only [S]
      linarith [Real.rpow_nonneg hΔf (1 / (2 * (1 - α))), Real.rpow_nonneg hL (1 / (2 * α))]
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hσ _) h1 hq_pos.le
    rw [← Real.rpow_mul hσ, show 1 / (1 - α) * q = 2 by dsimp only [q]; field_simp [h1α.ne'],
      Real.rpow_two] at h2
    exact h2
  have hL_bd : ∀ {r e : ℝ}, 0 ≤ r → r * (2 * α) ≤ e → L ^ r ≤ S ^ e := fun {r e} hr hre ↦ by
    have h1 : L ^ (1 / (2 * α)) ≤ S := by
      dsimp only [S]
      linarith [Real.rpow_nonneg hΔf (1 / (2 * (1 - α))), Real.rpow_nonneg hσ (1 / (1 - α))]
    rw [show L ^ r = (L ^ (1 / (2 * α))) ^ (r * (2 * α)) by
      rw [← Real.rpow_mul hL, show 1 / (2 * α) * (r * (2 * α)) = r by field_simp [hα0.ne']]]
    exact (Real.rpow_le_rpow (Real.rpow_nonneg hL _) h1 (mul_nonneg hr (by linarith))).trans
      (Real.rpow_le_rpow_of_exponent_le h1S hre)
  have hSq1 : 1 ≤ S ^ q := Real.one_le_rpow h1S hq_pos.le
  have hL2_q : L ^ 2 ≤ S ^ q := by
    simpa only [Real.rpow_two] using hL_bd zero_le_two (by dsimp only [q]; linarith)
  have hL1_q : L ≤ S ^ q := by
    simpa only [Real.rpow_one] using hL_bd zero_le_one (by dsimp only [q]; linarith)
  have hL_term : ∀ {c d : ℝ} {k : ℕ} {p : ℝ}, 0 ≤ c → 0 < d → 0 ≤ p →
      (k : ℝ) * p * (2 * α) ≤ q → (c * L ^ k / d) ^ p ≤ (c / d) ^ p * S ^ q := by
    intro c d k p hc hd hp hkp
    rw [show c * L ^ k / d = (c / d) * L ^ k by ring,
      Real.mul_rpow (div_nonneg hc hd.le) (pow_nonneg hL k), ← Real.rpow_natCast L k,
      ← Real.rpow_mul hL]
    exact mul_le_mul_of_nonneg_left (hL_bd (mul_nonneg (Nat.cast_nonneg k) hp) hkp) (by positivity)
  have hL_3α := hL_term (c := 2) (d := 1 - 3 * α) (k := 2) (p := 1 / (3 * α)) zero_le_two h13α
    (by positivity) (by push_cast; rw [show (2 : ℝ) * (1 / (3 * α)) * (2 * α) = 4 / 3 by
      field_simp [hα0.ne']; ring]; dsimp only [q]; linarith)
  have hL_2α1 := hL_term (c := 2) (d := 1 - 3 * α) (k := 2) (p := (1 - α) / (2 * α)) zero_le_two
    h13α (by positivity) (by push_cast; rw [show (2 : ℝ) * ((1 - α) / (2 * α)) * (2 * α) = q by
      dsimp only [q]; field_simp [hα0.ne']])
  have hL_2α := hL_term (c := 1) (d := 1 - 2 * α) (k := 1) (p := 1 / (2 * α)) zero_le_one h12α
    (by positivity) (show ((1 : ℕ) : ℝ) * (1 / (2 * α)) * (2 * α) ≤ q by
      push_cast; rw [one_mul, one_div_mul_cancel (by positivity : 2 * α ≠ 0)]
      dsimp only [q]; linarith)
  have hL_α := hL_term (c := 1) (d := 1 - 2 * α) (k := 1) (p := (1 - α) / α) zero_le_one h12α
    (by positivity) (by push_cast; rw [one_mul, show (1 - α) / α * (2 * α) = q by
      dsimp only [q]; field_simp [hα0.ne']])
  have hC0_bd : adaStormAbsorbC0 α Δf σ L ≤ adaStormAbsorbC0 α 1 1 1 * S ^ q := by
    rw [adaStormAbsorbC0_def, adaStormAbsorbC0_def, Optimization.adaptiveClippedAbsorbConst_def,
      Optimization.adaptiveClippedAbsorbConst_def]
    simp only [one_pow, mul_one, pow_one] at hL_3α hL_2α1 hL_2α hL_α ⊢
    have h1 := mul_le_mul_of_nonneg_left hL_3α (by positivity :
      0 ≤ 3 * α * ((8 * (1 - 3 * α)) ^ ((1 - 3 * α) / (3 * α))))
    have h2 := mul_le_mul_of_nonneg_left hL_2α1 (by positivity :
      0 ≤ ((2 * α) / (1 - α)) * ((8 * (1 - 3 * α) / (1 - α)) ^ ((1 - 3 * α) / (2 * α))))
    have h3 := mul_le_mul_of_nonneg_left hL_2α (by positivity :
      0 ≤ 2 * α * ((8 * (1 - 2 * α)) ^ ((1 - 2 * α) / (2 * α))))
    have h4 := mul_le_mul_of_nonneg_left hL_α (by positivity :
      0 ≤ (α / (1 - α)) * ((8 * (1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α)))
    simp only [one_mul] at h3 h4; linarith
  have hC0_1 := adaStormAbsorbC0_nonneg hα0 hα1 zero_le_one zero_le_one (σ := 1)
  have hC0_nn := adaStormAbsorbC0_nonneg hα0 hα1 hΔf hL (σ := σ)
  have hq2 : q ≤ 2 := by dsimp only [q]; linarith
  have hσ2 : σ ^ 2 ≤ S ^ 2 :=
    (hσ_bd.trans (Real.rpow_le_rpow_of_exponent_le h1S hq2)).trans_eq (Real.rpow_two S)
  have hL2 : L ^ 2 ≤ S ^ 2 :=
    (hL2_q.trans (Real.rpow_le_rpow_of_exponent_le h1S hq2)).trans_eq (Real.rpow_two S)
  have hL1_2α : L ≤ S ^ (2 * α) := by
    simpa only [Real.rpow_one] using hL_bd zero_le_one (by rw [one_mul])
  have hC0L : adaStormAbsorbC0 α Δf σ L * L ≤ adaStormAbsorbC0 α 1 1 1 * S ^ 2 := by
    refine (mul_le_mul hC0_bd hL1_2α hL (mul_nonneg hC0_1 (Real.rpow_nonneg hS0 _))).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le h1S),
      show q + 2 * α = (2 : ℝ) by dsimp only [q]; ring, Real.rpow_two]
  have hL_e1 : L ^ ((1 + 2 * α) / (2 * α)) ≤ S ^ 2 :=
    (hL_bd (r := (1 + 2 * α) / (2 * α)) (e := 2) (by positivity)
      (by rw [show (1 + 2 * α) / (2 * α) * (2 * α) = 1 + 2 * α by field_simp [hα0.ne']]
          linarith)).trans_eq (Real.rpow_two S)
  have hL_e2 : L ^ (1 / α) ≤ S ^ 2 :=
    (hL_bd (r := 1 / α) (e := 2) (by positivity)
      (by rw [show 1 / α * (2 * α) = 2 by field_simp [hα0.ne']])).trans_eq (Real.rpow_two S)
  have hc1_nn : 0 ≤ adaStormErrCoeff1 α := by rw [adaStormErrCoeff1]; positivity
  have hc2_nn : 0 ≤ adaStormErrCoeff2 α := by rw [adaStormErrCoeff2]; positivity
  have hErr_bd : adaStormErrConst α Δf σ L ≤ adaStormErrConst α 1 1 1 * S ^ 2 := by
    rw [adaStormErrConst_def, adaStormErrConst_def]
    simp only [one_pow, mul_one, Real.one_rpow]
    have h1 := mul_le_mul_of_nonneg_left hL_e1 hc1_nn
    have h2 := mul_le_mul_of_nonneg_left hL_e2 hc2_nn
    linarith
  have hp1 : (adaStormAbsorbC0 α Δf σ L) ^ (1 / 2 : ℝ) ≤
      (adaStormAbsorbC0 α 1 1 1) ^ (1 / 2 : ℝ) * S := by
    have h := (Real.rpow_le_rpow hC0_nn hC0_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
      (Real.mul_rpow hC0_1 (Real.rpow_nonneg hS0 q))
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC0_1 _))
    rw [← Real.rpow_mul hS0]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1S
      (by dsimp only [q]; linarith : q * (1 / 2 : ℝ) ≤ 1)
  have hp2 : (4 * adaStormAbsorbC0 α Δf σ L) ^ (1 / q) ≤
      (4 * adaStormAbsorbC0 α 1 1 1) ^ (1 / q) * S := by
    have h4C0 : 0 ≤ 4 * adaStormAbsorbC0 α 1 1 1 := mul_nonneg (by norm_num) hC0_1
    have hmul : 4 * adaStormAbsorbC0 α Δf σ L ≤ (4 * adaStormAbsorbC0 α 1 1 1) * S ^ q := by
      have h1 := mul_le_mul_of_nonneg_left hC0_bd (by norm_num : (0 : ℝ) ≤ 4)
      rwa [← mul_assoc] at h1
    have h := (Real.rpow_le_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC0_nn) hmul
      (div_nonneg zero_le_one hq_pos.le)).trans_eq
      (Real.mul_rpow (z := 1 / q) h4C0 (Real.rpow_nonneg hS0 q))
    rwa [← Real.rpow_mul hS0, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h
  have hp3 : Real.sqrt (adaStormErrConst α Δf σ L) ≤ Real.sqrt (adaStormErrConst α 1 1 1) * S :=
    (Real.sqrt_le_sqrt hErr_bd).trans_eq
      (by rw [Real.sqrt_mul (adaStormErrConst_nonneg hα0 hα1 zero_le_one zero_le_one),
        Real.sqrt_sq hS0])
  rw [adaStormAsympConst_def, adaStormExplicitConst_def, adaStormExplicitConst_def]
  change _ ≤ _ * S; dsimp only [q] at hp2; linarith

/-- **Main Theorem 1 (asymptotic constant form):** for every `AdaStormProblem`, `1 ≤ T`, and
`0 < α < 1 / 3`, expected gradient norm at an independent uniform random iterate `τ : Ω → Fin T`
is bounded by `adaStormAsympConst α * (1 + prob.Δf ^ (1 / (2 * (1 - α))) +
prob.σ ^ (1 / (1 - α)) + prob.L ^ (1 / (2 * α))) * (T : ℝ) ^ (-1 / 3 : ℝ)`. -/
theorem adaStorm_rate (prob : AdaStormProblem H Ξ μ) {T : ℕ} (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ} {ξ : ℕ → Ω → Ξ}
    (hξ₀_meas : ∀ i, Measurable (ξ₀ i)) (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ₀_map : ∀ i, P.map (ξ₀ i) = μ) (hξ_map : ∀ t, P.map (ξ t) = μ)
    (hIndep : iIndepFun (Sum.elim ξ₀ ξ) P) {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_unif : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hτ_indep : IndepFun τ (fun ω i ↦ Sum.elim ξ₀ ξ i ω) P) :
    ∫ ω, ‖prob.gradf (adaStormX prob.x₀ prob.gradEst T α ξ₀ ξ (τ ω) ω)‖ ∂P ≤
      adaStormAsympConst α *
        (1 + prob.Δf ^ (1 / (2 * (1 - α))) + prob.σ ^ (1 / (1 - α)) +
          prob.L ^ (1 / (2 * α))) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
  have hC := adaStormExplicitConst_le_asymp hα0 hα1 prob.Δf_nonneg prob.hσ_nonneg prob.hL_nonneg
  have hrate := adaStorm_rate_explicit prob hT hα0 hα1 hξ₀_meas hξ_meas hξ₀_map hξ_map hIndep
    hτ_meas hτ_unif hτ_indep
  exact hrate.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg T) _))

end RatePublic

end ConvergenceRates

/-! ### 6. Source Erratum 3 counterexample (`max` of concave powers is not concave) -/

section Errata

/-- Fair two-point Rademacher coin measure on `Bool` for counterexample and witness laws. -/
noncomputable def witnessCoinMeasure : Measure Bool :=
  (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])).toMeasure

/-- `witnessCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureWitnessCoinMeasure : IsProbabilityMeasure witnessCoinMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Bochner integral against the fair two-point `Bool` measure `witnessCoinMeasure`. -/
theorem integral_witnessCoinMeasure_vec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂witnessCoinMeasure = (1 / 2 : ℝ) • (g true + g false) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hreal : ∀ b : Bool, witnessCoinMeasure.real {b} = (1 / 2 : ℝ) := fun b ↦ by
    rw [measureReal_def, witnessCoinMeasure,
      PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), PMF.ofFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  simp only [hreal, smul_add]

/-- Counterexample establishing Source Erratum 3: at `α = 1 / 3`,
`t ↦ max (t ^ (1 / 2)) (t ^ (1 / (2 * (1 - α))))` fails concavity on `[0, ∞)` and strictly
violates Jensen's inequality on a fair two-point `Bool` distribution (`4 / 5` vs `6 / 5`). -/
theorem erratum3_max_rpow_not_concave :
    ¬ ConcaveOn ℝ (Set.Ici (0 : ℝ))
        (fun t ↦ max (t ^ (1 / 2 : ℝ)) (t ^ (1 / (2 * (1 - (1 / 3 : ℝ)))))) ∧
      ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Γ : Bool → ℝ), (∀ b, 0 ≤ Γ b) ∧
        max ((∫ b, Γ b ∂P) ^ (1 / 2 : ℝ))
            ((∫ b, Γ b ∂P) ^ (1 / (2 * (1 - (1 / 3 : ℝ))))) <
          ∫ b, max (Γ b ^ (1 / 2 : ℝ)) (Γ b ^ (1 / (2 * (1 - (1 / 3 : ℝ))))) ∂P := by
  obtain ⟨hf1, havg, hnot⟩ := Optimization.not_concaveOn_max_rpow_witness
  let Γ : Bool → ℝ := fun b ↦ if b then 6 / 5 else 4 / 5
  refine ⟨hnot, witnessCoinMeasure, inferInstance, Γ, fun b ↦ by cases b <;> norm_num [Γ], ?_⟩
  have hmean : ∫ b, Γ b ∂witnessCoinMeasure = 1 := by
    rw [integral_witnessCoinMeasure_vec, smul_eq_mul]; norm_num [Γ]
  rw [hmean, integral_witnessCoinMeasure_vec, smul_eq_mul]
  simp only [Γ, ↓reduceIte, Bool.false_eq_true]; linarith [hf1, havg]

/-- Strict-interior counterexample at `α = 1 / 4 ∈ (0, 1 / 3)`: the function
`t ↦ max (t ^ (1 / 2)) (t ^ (1 / (2 * (1 - α))))` fails concavity on `[0, ∞)` and strictly
violates Jensen's inequality on `witnessCoinMeasure` (`Γ = 34 / 25` vs `16 / 25`). -/
theorem erratum3_max_rpow_jensen_quarter :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 3 ∧
      ¬ ConcaveOn ℝ (Set.Ici (0 : ℝ))
          (fun t ↦ max (t ^ (1 / 2 : ℝ)) (t ^ (1 / (2 * (1 - (1 / 4 : ℝ)))))) ∧
      ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Γ : Bool → ℝ), (∀ b, 0 ≤ Γ b) ∧
        max ((∫ b, Γ b ∂P) ^ (1 / 2 : ℝ))
            ((∫ b, Γ b ∂P) ^ (1 / (2 * (1 - (1 / 4 : ℝ))))) <
          ∫ b, max (Γ b ^ (1 / 2 : ℝ)) (Γ b ^ (1 / (2 * (1 - (1 / 4 : ℝ))))) ∂P := by
  have hexp : (1 : ℝ) / (2 * (1 - (1 / 4 : ℝ))) = 2 / 3 := by norm_num
  have hfalse : (4 / 5 : ℝ) ≤ max ((16 / 25 : ℝ) ^ (1 / 2 : ℝ))
      ((16 / 25 : ℝ) ^ (1 / (2 * (1 - (1 / 4 : ℝ))))) := by
    have hsq : (16 / 25 : ℝ) ^ (1 / 2 : ℝ) = 4 / 5 := by
      rw [show (16 / 25 : ℝ) = (4 / 5 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (4 / 5 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact hsq.symm.trans_le (le_max_left _ _)
  have htrue : (6 / 5 : ℝ) < max ((34 / 25 : ℝ) ^ (1 / 2 : ℝ))
      ((34 / 25 : ℝ) ^ (1 / (2 * (1 - (1 / 4 : ℝ))))) := by
    have hlt : (6 / 5 : ℝ) < (34 / 25 : ℝ) ^ (2 / 3 : ℝ) := by
      by_contra! hle
      have hp3 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hle
        (by norm_num : (0 : ℝ) ≤ 3)
      rw [← Real.rpow_mul (by norm_num), show (2 / 3 : ℝ) * 3 = (2 : ℕ) by norm_num,
        Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp3
      norm_num at hp3
    rw [hexp]; exact hlt.trans_le (le_max_right _ _)
  refine ⟨by norm_num, by norm_num, ?_, witnessCoinMeasure, inferInstance,
    (fun b ↦ if b then 34 / 25 else 16 / 25), (fun b ↦ by cases b <;> norm_num), ?_⟩
  · intro hconc
    have hmid := hconc.2 (by norm_num : (34 / 25 : ℝ) ∈ Set.Ici (0 : ℝ))
      (by norm_num : (16 / 25 : ℝ) ∈ Set.Ici (0 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show (1 / 2 : ℝ) * (34 / 25) + 1 / 2 * (16 / 25) = 1 by norm_num, Real.one_rpow,
      Real.one_rpow, max_self] at hmid
    linarith
  · have hmean : ∫ b, (if b then (34 / 25 : ℝ) else 16 / 25) ∂witnessCoinMeasure = 1 := by
      rw [integral_witnessCoinMeasure_vec, smul_eq_mul]; norm_num
    rw [hmean, Real.one_rpow, Real.one_rpow, max_self, integral_witnessCoinMeasure_vec,
      smul_eq_mul]
    simp only [↓reduceIte, Bool.false_eq_true]
    linarith

end Errata

/-! ### 7. Nontrivial 2D Euclidean non-convex Ada-STORM witness -/

section NonVacuityWitness

/-- Smooth non-convex 2D objective `f(x₀, x₁) = cos x₀ + x₁² / 2`. -/
noncomputable def witness2DF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (x 0) + (x 1) ^ 2 / 2

/-- Exact gradient `∇f(x₀, x₁) = (-sin x₀, x₁)` of `witness2DF`. -/
noncomputable def witness2DGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin (x 0), x 1]

/-- Unbiased coin-flip stochastic gradient oracle `∇f(x) ± (1, 0)` for `witness2DF`. -/
noncomputable def witness2DOracle (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  witness2DGrad x + if b then WithLp.toLp 2 ![(1 : ℝ), 0] else WithLp.toLp 2 ![(-1 : ℝ), 0]

/-- Fréchet differentiability of `witness2DF` with gradient `witness2DGrad`. -/
theorem witness2DF_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witness2DF (innerSL ℝ (witness2DGrad x)) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 0))
      ((-Real.sin (x 0)) • p0) x := by
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (p0 y))
      ((-Real.sin (p0 x)) • p0) x
    exact (Real.hasDerivAt_cos (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2 / 2) ((x 1) • p1) x := by
    refine (((p1.hasFDerivAt.pow 2).mul_const (2⁻¹ : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        change y 1 ^ 2 / 2 = y 1 ^ 2 * 2⁻¹; rw [div_eq_mul_inv])).congr_fderiv ?_
    ext v; simp [p1, smul_eq_mul]; ring
  refine (h0.add h1).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, witness2DGrad, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show p0 v = v 0 from rfl, show p1 v = v 1 from rfl]; ring

/-- Global `1`-Lipschitz gradient bound for `witness2DGrad`. -/
theorem witness2DGrad_lipschitz (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖witness2DGrad x - witness2DGrad y‖ ≤ 1 * ‖x - y‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, witness2DGrad, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h0 : (-Real.sin (x 0) - -Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
    rw [show -Real.sin (x 0) - -Real.sin (y 0) = -(Real.sin (x 0) - Real.sin (y 0)) by ring,
      neg_sq, ← sq_abs (Real.sin (x 0) - Real.sin (y 0)), ← sq_abs (x 0 - y 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x 0) (y 0)) 2
  linarith

/-- Non-convex 2D Euclidean `AdaStormProblem` instance at `x₀ = (π/2, 2)`, `L = σ = 1`,
`Δf = 3`. -/
noncomputable def witness2DProblem :
    AdaStormProblem (EuclideanSpace ℝ (Fin 2)) Bool witnessCoinMeasure where
  f := witness2DF
  gradf := witness2DGrad
  gradEst := witness2DOracle
  x₀ := WithLp.toLp 2 ![Real.pi / 2, 2]
  fStar := -1
  Δf := 3
  L := 1
  σ := 1
  hL_nonneg := by norm_num
  hσ_nonneg := by norm_num
  hFDeriv := witness2DF_hasFDerivAt
  hf_lower y := by
    linarith [Real.neg_one_le_cos (y 0), show (0 : ℝ) ≤ (y 1) ^ 2 / 2 by positivity,
      show witness2DF y = Real.cos (y 0) + (y 1) ^ 2 / 2 from rfl]
  hInit_gap := by
    simp only [witness2DF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cos_pi_div_two]
    norm_num
  hEst_cont _ := (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [dist_eq_norm] using witness2DGrad_lipschitz x y).continuous.add continuous_const
  hEst_meas _ := Measurable.stronglyMeasurable (measurable_of_countable _)
  hEst_L2 x := MemLp.of_bound
    (Measurable.stronglyMeasurable (measurable_of_countable _)).aestronglyMeasurable
    (‖witness2DGrad x‖ + 1) (Eventually.of_forall fun b ↦ by
      have h1 : ‖if b then (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
          else WithLp.toLp 2 ![(-1 : ℝ), 0]‖ = 1 := by
        cases b <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      exact (norm_add_le _ _).trans (by rw [h1]))
  hUnbiased x := by
    rw [integral_witnessCoinMeasure_vec]
    ext i; fin_cases i <;> simp [witness2DOracle, witness2DGrad, smul_eq_mul] <;> ring
  hSmooth x y := by
    have heq : ∀ b, ‖witness2DOracle x b - witness2DOracle y b‖ ^ 2 =
        ‖witness2DGrad x - witness2DGrad y‖ ^ 2 := fun b ↦ by
      dsimp only [witness2DOracle]; rw [add_sub_add_right_eq_sub]
    simp_rw [heq, integral_const, probReal_univ, one_smul, one_pow, one_mul]
    have h := witness2DGrad_lipschitz x y; rw [one_mul] at h
    have ha := norm_nonneg (witness2DGrad x - witness2DGrad y)
    have hb := norm_nonneg (x - y)
    exact sq_le_sq' (by linarith) h
  hVar x := by
    have heq : ∀ b, ‖witness2DOracle x b - witness2DGrad x‖ ^ 2 = (1 : ℝ) := fun b ↦ by
      dsimp only [witness2DOracle]; rw [add_sub_cancel_left]
      cases b <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp_rw [heq, integral_const, probReal_univ, one_smul, one_pow]; exact le_rfl

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:** for every horizon `T ≥ 1`, there exists
a non-convex smooth objective `witness2DProblem` on `ℝ²`, a coin-flip stochastic oracle, a product
probability space `(Ω, P)`, i.i.d. oracle draws `(ξ₀, ξ)`, and an independent uniform stopping index
`τ : Ω → Fin T` satisfying every hypothesis and conclusion of `adaStorm_rate_explicit` (with
non-zero initial gradient `prob.gradf prob.x₀ ≠ 0`). -/
theorem exists_euclidean_fin2_nonconvex_adaStorm_witness (T : ℕ) (hT : 1 ≤ T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ₀ : Fin (adaStormB₀ T) → Ω → Bool) (ξ : ℕ → Ω → Bool) (τ : Ω → Fin T),
      ¬ ConvexOn ℝ Set.univ witness2DProblem.f ∧
        witness2DProblem.gradf witness2DProblem.x₀ ≠ 0 ∧
        (∀ i, Measurable (ξ₀ i)) ∧ (∀ t, Measurable (ξ t)) ∧
        (∀ i, P.map (ξ₀ i) = witnessCoinMeasure) ∧
        (∀ t, P.map (ξ t) = witnessCoinMeasure) ∧
        iIndepFun (Sum.elim ξ₀ ξ) P ∧
        Measurable τ ∧
        (∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹) ∧
        IndepFun τ (fun ω i ↦ Sum.elim ξ₀ ξ i ω) P ∧
        ∫ ω, ‖witness2DProblem.gradf
            (adaStormX witness2DProblem.x₀ witness2DProblem.gradEst T (1 / 4 : ℝ) ξ₀ ξ (τ ω) ω)‖
            ∂P ≤
          adaStormExplicitConst (1 / 4 : ℝ) witness2DProblem.Δf witness2DProblem.σ
            witness2DProblem.L * (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let Pπ : Measure (Fin (adaStormB₀ T) ⊕ ℕ → Bool) := Measure.infinitePi fun _ ↦ witnessCoinMeasure
  let Ω := (Fin (adaStormB₀ T) ⊕ ℕ → Bool) × Fin T
  let P : Measure Ω := Pπ.prod (ProbabilityTheory.uniformFinMeasure T hT)
  have hP : IsProbabilityMeasure P := inferInstance
  let ξ₀ : Fin (adaStormB₀ T) → Ω → Bool := fun i ω ↦ ω.1 (Sum.inl i)
  let ξ : ℕ → Ω → Bool := fun t ω ↦ ω.1 (Sum.inr t)
  let τ : Ω → Fin T := Prod.snd
  have hnc : ¬ ConvexOn ℝ Set.univ witness2DProblem.f := by
    intro hconv
    have hineq := hconv.2 (Set.mem_univ (WithLp.toLp 2 ![Real.pi, 0]))
      (Set.mem_univ (WithLp.toLp 2 ![3 * Real.pi, 0])) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • WithLp.toLp 2 ![Real.pi, (0 : ℝ)] +
        (1 / 2 : ℝ) • WithLp.toLp 2 ![3 * Real.pi, (0 : ℝ)] =
        WithLp.toLp 2 ![2 * Real.pi, 0] := by ext i; fin_cases i <;> simp; ring
    rw [hmid] at hineq
    simp only [witness2DProblem, witness2DF, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.cos_pi, Real.cos_two_pi] at hineq
    have hcos3 : Real.cos (3 * Real.pi) = -1 := by
      rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    rw [hcos3] at hineq; norm_num at hineq
  have hgrad0 : witness2DProblem.gradf witness2DProblem.x₀ ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    simp [witness2DProblem, witness2DGrad] at h
  have hξ₀_meas : ∀ i, Measurable (ξ₀ i) := fun i ↦
    (measurable_pi_apply (Sum.inl i)).comp measurable_fst
  have hξ_meas : ∀ t, Measurable (ξ t) := fun t ↦
    (measurable_pi_apply (Sum.inr t)).comp measurable_fst
  have hfst : P.map Prod.fst = Pπ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_k : ∀ k, P.map (fun ω : Ω ↦ ω.1 k) = witnessCoinMeasure := fun k ↦ by
    rw [show (fun ω : Ω ↦ ω.1 k) = (fun x ↦ x k) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply k) measurable_fst, hfst]
    dsimp only [Pπ]; rw [Measure.infinitePi_map_eval]
  have hIndep : iIndepFun (Sum.elim ξ₀ ξ) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hi := (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Fin (adaStormB₀ T) ⊕ ℕ ↦ witnessCoinMeasure)).measure_inter_preimage_eq_mul S hsets
    have hpre : ∀ k, Sum.elim ξ₀ ξ k ⁻¹' sets k =
        Prod.fst ⁻¹' ((fun x : Fin (adaStormB₀ T) ⊕ ℕ → Bool ↦ x k) ⁻¹' sets k) := fun k ↦ by
      ext ω; cases k <;> rfl
    have hinter : (⋂ i ∈ S, Sum.elim ξ₀ ξ i ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, (fun x : Fin (adaStormB₀ T) ⊕ ℕ → Bool ↦ x i) ⁻¹' sets i) := by
      ext ω; simp [hpre]
    have hmeas_S : MeasurableSet
        (⋂ i ∈ S, (fun x : Fin (adaStormB₀ T) ⊕ ℕ → Bool ↦ x i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
    rw [hinter, ← Measure.map_apply measurable_fst hmeas_S, hfst, hi]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hpre i, ← Measure.map_apply measurable_fst ((measurable_pi_apply i) (hsets i hi)), hfst]
  have hτ_unif : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹ := fun k ↦ by
    rw [show {ω : Ω | τ ω = k} = Set.univ ×ˢ ({k} : Set (Fin T)) from by
        rw [Set.univ_prod]; rfl,
      Measure.prod_prod, measure_univ, one_mul, ProbabilityTheory.uniformFinMeasure_apply_singleton,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hT), ENNReal.ofReal_natCast]
  have hτ_indep : IndepFun τ (fun ω i ↦ Sum.elim ξ₀ ξ i ω) P := by
    rw [show (fun (ω : Ω) i ↦ Sum.elim ξ₀ ξ i ω) = fun ω ↦ ω.1 from by ext ω i; cases i <;> rfl]
    exact (ProbabilityTheory.indepFun_prod measurable_id measurable_id).symm
  exact ⟨Ω, inferInstance, P, hP, ξ₀, ξ, τ, hnc, hgrad0, hξ₀_meas, hξ_meas,
    (fun i ↦ hmap_k (Sum.inl i)), (fun t ↦ hmap_k (Sum.inr t)), hIndep, measurable_snd, hτ_unif,
    hτ_indep, adaStorm_rate_explicit witness2DProblem hT (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 3) hξ₀_meas hξ_meas (fun i ↦ hmap_k (Sum.inl i))
      (fun t ↦ hmap_k (Sum.inr t)) hIndep measurable_snd hτ_unif hτ_indep⟩

end NonVacuityWitness


end Papers.arxiv_2406_01959

end

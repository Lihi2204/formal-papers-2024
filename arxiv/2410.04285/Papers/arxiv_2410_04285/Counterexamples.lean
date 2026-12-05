module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Omar Shaikh Omar, Peter
   Richtárik, "MindFlayer SGD: Efficient Parallel SGD in the Presence of Heterogeneous and Random
   Worker Compute Times", arXiv:2410.04285, https://arxiv.org/abs/2410.04285. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04285.MindFlayerSGD
public import Papers.arxiv_2410_04285.VecnaSGD

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Source Discrepancy Witnesses for `arXiv:2410.04285v2`

Concrete machine-checked counterexamples witnessing four statement discrepancies noted in
`paper.tex` (`arXiv:2410.04285v2`) under all standing assumptions:

1. **Effective batch size `B < 1` in `MindFlayer SGD`**: when `0 < B < 1` (`B = 1 / 8` at
   positive threshold `t_0 = 1`), `1 + 1 / B = 9 > 2`, so `E[‖g(x)‖²] ≤ 2 ‖∇f(x)‖² + σ² / B`
   does not hold (`1 / 2 > 1 / 8 + 1 / 32`), and `mindFlayerIterates` with the `B ≥ 1` stepsize
   and iteration count stays above `ε` on `quadObj 1`.
2. **Initial-gap notation `Δ = f(x⁰) - f^{inf}` in `Vecna SGD` variance**: stating the
   second-moment bound in `\label{lemma_heteromindflayer_variance}` with fixed
   `Δ = f(x⁰) - f^{inf}` instead of current suboptimality `f(x) - f^{inf}` fails at non-minimizer
   initial point `x⁰ = e₀` (`Δ = 1 / 2 > 0`) and `x = 2 e₀` (`8 > 5`), whereas `f(x) - f^{inf}`
   holds (`8 ≤ 8`).
3. **Omitted `ζ` in stepsize `γ` and appendix restatement in `Vecna SGD` time complexity**:
   under all hypotheses of `theorem_heteromindflayer_time_complexity` (including optimal batch
   sizes `B = vecnaBatch T τ t`), (a) omitting `ζ` in the third branch `ε / (2 L ζ)` of `γ`
   yields `γ_typo = ε / (2 L) = 1 / 2000` at `ε = 1 / 1000`, keeping `E[‖∇f(x^k)‖²] > ε` along
   `vecnaIterates` for every `k ≤ K` and every iterate within the `288 (Δ L / ε) T` runtime budget,
   and (b) on a `2`-worker heterogeneous `Vecna SGD` instance (`Δ^{inf} = 10000`), every
   `ε`-stationary iterate `k` along `vecnaIterates` has `vecnaTotalTime` almost surely (`≥ 5002`)
   exceeding the Appendix H.2 restated bound (`864`).
4. **Strict `<` vs `≤` indicator in `\label{alg_mind_flayer}`**: combining `I(η_i^j < t_i)` with
   `p_i = P(η_i ≤ t_i)` at positive threshold `t_0 = 1` with an atom at `η_0 = 1` yields `p_0 = 1`
   while `mindFlayerGradStrict` vanishes almost surely (`0 ≠ ∇f(x)`), whereas `mindFlayerGrad`
   (`≤`) is unbiased.

## Main declarations

* `Papers.arxiv_2410_04285.counterexample_mindflayer_small_eff_batch`,
  `Papers.arxiv_2410_04285.not_mindflayer_variance_and_convergence_as_stated`
* `Papers.arxiv_2410_04285.counterexample_vecna_variance_fixed_initial_gap`,
  `Papers.arxiv_2410_04285.not_lemma_heteromindflayer_variance_as_stated`
* `Papers.arxiv_2410_04285.counterexample_vecna_stepsize_and_appendix_bound`,
  `Papers.arxiv_2410_04285.not_vecna_stepsize_and_appendix_bound_as_stated`
* `Papers.arxiv_2410_04285.counterexample_mindflayer_strict_boundary_atom`,
  `Papers.arxiv_2410_04285.not_mindflayer_strict_unbiased_as_stated`

## Source correspondence

From `paper.tex`:

* `\label{lemma_mindflayer_variance}`,
  `\label{lemma_mindflayer_time_complexity}`:
  `counterexample_mindflayer_small_eff_batch`,
  `not_mindflayer_variance_and_convergence_as_stated`.
* `\label{lemma_heteromindflayer_variance}`:
  `counterexample_vecna_variance_fixed_initial_gap`,
  `not_lemma_heteromindflayer_variance_as_stated`.
* `\label{theorem_heteromindflayer_time_complexity}`:
  `counterexample_vecna_stepsize_and_appendix_bound`,
  `not_vecna_stepsize_and_appendix_bound_as_stated`.
* `\label{alg_mind_flayer}`:
  `counterexample_mindflayer_strict_boundary_atom`,
  `not_mindflayer_strict_unbiased_as_stated`.

## Formalization notes

See `Papers/arxiv_2410_04285/README.md` (`## Formalization Notes`) for full discrepancy details.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04285

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

/-! ### Helper measures, smoothness, and coordinate lemmas -/

section ErrataHelpers

private lemma twoPoint_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (a b : α) (p q : ℝ≥0) (hpq : (p : ℝ≥0∞) + (q : ℝ≥0∞) = 1) :
    IsProbabilityMeasure ((p : ℝ≥0∞) • Measure.dirac a + (q : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp [add_apply, smul_apply, hpq]

private lemma twoPoint_real_Iic {a b t : ℝ} (ha : a ≤ t) (hb : ¬ b ≤ t) (p q : ℝ≥0) :
    (((p : ℝ≥0∞) • Measure.dirac a + (q : ℝ≥0∞) • Measure.dirac b)).real
      (Set.Iic t) = (p : ℝ) := by
  rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
  simp [Set.indicator, Set.mem_Iic, ha, hb]

private lemma twoPoint_integral {α F : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : α) (p q : ℝ≥0) (f : α → F) :
    ∫ x, f x ∂((p : ℝ≥0∞) • Measure.dirac a + (q : ℝ≥0∞) • Measure.dirac b) =
      (p : ℝ) • f a + (q : ℝ) • f b := by
  have h0 : Integrable f ((p : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have h1 : Integrable f ((q : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.coe_toReal, ENNReal.coe_toReal]

private lemma singleTrial_integral_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μTime₀ : Measure ℝ) [IsProbabilityMeasure μTime₀]
    (Φ : ((_ : Σ _ : Fin 1, Fin 1) → Unit × ℝ) → F) :
    ∫ ω, Φ ω ∂(Measure.pi fun _ : Σ _ : Fin 1, Fin 1 ↦ (Measure.dirac ()).prod μTime₀) =
      ∫ u, Φ (fun _ ↦ u) ∂((Measure.dirac ()).prod μTime₀) := by
  let e : (Σ _ : Fin 1, Fin 1) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨0, 0⟩
      left_inv := fun ⟨i, j⟩ ↦ by fin_cases i; fin_cases j; rfl
      right_inv := fun () ↦ rfl }
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Unit ↦ Unit × ℝ) e)
      (Measure.pi fun _ : Σ _ : Fin 1, Fin 1 ↦ (Measure.dirac ()).prod μTime₀)
      (Measure.pi fun _ : Unit ↦ (Measure.dirac ()).prod μTime₀) :=
    measurePreserving_piCongrLeft (fun _ : Unit ↦ (Measure.dirac ()).prod μTime₀) e
  have hpi : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Unit ↦ Unit × ℝ))
      (Measure.pi fun _ : Unit ↦ (Measure.dirac ()).prod μTime₀)
      ((Measure.dirac ()).prod μTime₀) :=
    measurePreserving_piUnique _
  rw [← hmp.symm.integral_comp', ← hpi.symm.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  congr 1

private lemma singleTrial_twoPoint_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (p q : ℝ≥0) (hpq : (p : ℝ≥0∞) + (q : ℝ≥0∞) = 1)
    (Φ : ((_ : Σ _ : Fin 1, Fin 1) → Unit × ℝ) → F) :
    ∫ ω, Φ ω ∂(Measure.pi fun _ : Σ _ : Fin 1, Fin 1 ↦
      (Measure.dirac ()).prod
        (((p : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (q : ℝ≥0∞) • Measure.dirac 2))) =
      (p : ℝ) • Φ (fun _ ↦ ((), 1)) + (q : ℝ) • Φ (fun _ ↦ ((), 2)) := by
  have hprob : IsProbabilityMeasure
      (((p : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (q : ℝ≥0∞) • Measure.dirac 2)) :=
    twoPoint_isProbabilityMeasure 1 2 p q hpq
  rw [singleTrial_integral_prod]
  have hprod_eq :
      (Measure.dirac ()).prod
        (((p : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (q : ℝ≥0∞) • Measure.dirac 2)) =
        (p : ℝ≥0∞) • Measure.dirac ((), (1 : ℝ)) + (q : ℝ≥0∞) • Measure.dirac ((), (2 : ℝ)) := by
    refine Measure.prod_eq fun s u hs hu ↦ ?_
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ hu, Measure.dirac_apply' _ (hs.prod hu), Set.indicator, Set.mem_prod]
    by_cases h0 : () ∈ s
    · by_cases h1 : (1 : ℝ) ∈ u
      · by_cases h2 : (2 : ℝ) ∈ u
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
      · by_cases h2 : (2 : ℝ) ∈ u
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
    · simp [h0]
  rw [hprod_eq, twoPoint_integral]

private lemma quadGrad_one_apply (x : EuclideanSpace ℝ (Fin 1)) :
    quadGrad 1 x = EuclideanSpace.single 0 ((1 / 2 : ℝ) * x 0 + 1 / 4) := by
  ext i
  fin_cases i
  simp [quadGrad_def, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, quadMatrix_apply, quadLinVec_apply, EuclideanSpace.single]
  ring

private lemma quadGrad_one_norm_sq (x : EuclideanSpace ℝ (Fin 1)) :
    ‖quadGrad 1 x‖ ^ 2 = ((1 / 2 : ℝ) * x 0 + 1 / 4) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  simp [quadGrad_one_apply, EuclideanSpace.single]

private lemma hasLipschitzGrad_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - c‖ ^ 2 / 2) (fun x : E ↦ x - c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
  have hcomp : HasFDerivAt (fun y : E ↦ (2 : ℝ)⁻¹ • ‖y - c‖ ^ 2)
      ((2 : ℝ)⁻¹ • (2 • innerSL ℝ (x - c))) x :=
    (((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).sub_const c)).const_smul (2 : ℝ)⁻¹
  rw [show (fun y : E ↦ (2 : ℝ)⁻¹ • ‖y - c‖ ^ 2) = fun y : E ↦ ‖y - c‖ ^ 2 / 2 from
      funext fun y ↦ by simp [div_eq_inv_mul]] at hcomp
  exact hcomp.congr_fderiv (by ext v; simp [nsmul_eq_mul])

private lemma one_sub_mul_le_pow {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * c ≤ (1 - c) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_mul_le_pow hc0 hc1 m
    have hmul : (1 - (m : ℝ) * c) * (1 - c) ≤ (1 - c) ^ (m + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (m : ℝ) * c ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg c)
    push_cast
    nlinarith

private lemma ae_vecnaInfinitePi_coord {n : ℕ} {B : Fin n → ℕ}
    (ν : ∀ _ : Fin n, Measure Unit) [∀ i, IsProbabilityMeasure (ν i)]
    (μTime : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)]
    (m : ℕ) (idx : Σ i : Fin n, Fin (B i)) {S : Set ℝ}
    (hμ : ∀ᵐ η ∂(μTime idx.1), η ∈ S) :
    ∀ᵐ ω : ℕ → VecnaSample B (fun _ ↦ Unit)
      ∂(Measure.infinitePi fun _ ↦ vecnaStepMeasure ν μTime B),
      (ω m idx).2 ∈ S := by
  have hmp_step : MeasurePreserving
      (fun ω : ℕ → VecnaSample B (fun _ ↦ Unit) ↦ ω m)
      (Measure.infinitePi fun _ ↦ vecnaStepMeasure ν μTime B)
      (vecnaStepMeasure ν μTime B) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ vecnaStepMeasure ν μTime B) m
  have hmp_idx : MeasurePreserving
      (fun w : VecnaSample B (fun _ ↦ Unit) ↦ w idx)
      (vecnaStepMeasure ν μTime B) ((ν idx.1).prod (μTime idx.1)) := by
    rw [vecnaStepMeasure_def]
    exact measurePreserving_eval (fun p : Σ i : Fin n, Fin (B i) ↦ (ν p.1).prod (μTime p.1)) idx
  have hmp_snd : MeasurePreserving
      (fun u : Unit × ℝ ↦ u.2) ((ν idx.1).prod (μTime idx.1)) (μTime idx.1) :=
    measurePreserving_snd
  have hcomp := (hmp_snd.comp hmp_idx).comp hmp_step
  exact hcomp.quasiMeasurePreserving.ae hμ

end ErrataHelpers

/-! ### Discrepancy 1: `B < 1` breaks `lemma_mindflayer_variance` and convergence -/

section Discrepancy1

/-- Effective batch size `0 < B < 1` (`B = 1 / 8` at positive threshold `t_0 = 1`) yields
`1 + 1 / B = 9 > 2`, so:
1. the `B ≥ 1` bound `E[‖g_MF(x)‖²] ≤ 2 ‖∇f(x)‖² + σ² / B` does not hold (`1 / 2 > 1 / 8 + 1 / 32`),
2. running `mindFlayerIterates` with the `B ≥ 1` stepsize `γ = mindFlayerStepSize L σSq B ε` and
   iteration count `K = max 1 ⌈8 L Δ / ε⌉` keeps every iterate oscillating between `0` and `-e₀`
   with constant squared gradient norm `1 / 16 > 1 / 32 = ε`, violating both the ergodic bound of
   `theorem_mindflayer_convergence` and the iterate bound of `lemma_mindflayer_time_complexity` at
   every `k : ℕ`. -/
theorem counterexample_mindflayer_small_eff_batch :
    let n : ℕ := 1
    let B : Fin n → ℕ := fun _ ↦ 1
    let d : ℕ := 1
    let f := quadObj d
    let fInf := quadObj d (quadMinimizer d)
    let g : EuclideanSpace ℝ (Fin d) → Unit → EuclideanSpace ℝ (Fin d) := fun x _ ↦ quadGrad d x
    let ν : Measure Unit := Measure.dirac ()
    let μTime : Fin n → Measure ℝ := fun _ ↦
      ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 + ((7 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2
    let t : Fin n → ℝ := fun _ ↦ 1
    let σSq : ℝ := 1 / 256
    let ε : ℝ := 1 / 32
    let x₀ : EuclideanSpace ℝ (Fin d) := 0
    let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
    let γ := mindFlayerStepSize 1 σSq pEff ε
    let K := max 1 (Nat.ceil (8 * 1 * initialGap f fInf x₀ / ε))
    TauCeti.HasLipschitzGrad 1 f (quadGrad d) ∧
      (∀ x, fInf ≤ f x) ∧
      IsUnbiasedVarianceBounded (quadGrad d) g ν σSq ∧
      (0 < t 0 ∧ 0 < pEff ∧ pEff < 1) ∧
      (2 * ‖quadGrad d x₀‖ ^ 2 + σSq / pEff <
        ∫ ω, ‖mindFlayerGrad g t B pEff x₀ ω‖ ^ 2
          ∂(mindFlayerStepMeasure ν μTime B)) ∧
      (ε < (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω : ℕ → MindFlayerSample B Unit,
          ‖quadGrad d (mindFlayerIterates (fun _ ↦ x₀) g t B pEff γ
            (fun m ω ↦ ω m) k ω)‖ ^ 2
            ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B)) ∧
      (∀ k : ℕ,
        ε < ∫ ω : ℕ → MindFlayerSample B Unit,
          ‖quadGrad d (mindFlayerIterates (fun _ ↦ x₀) g t B pEff γ
            (fun m ω ↦ ω m) k ω)‖ ^ 2
            ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B)) := by
  intro n B d f fInf g ν μTime t σSq ε x₀ pEff γ K
  have hprob0 : IsProbabilityMeasure (μTime 0) :=
    twoPoint_isProbabilityMeasure (1 : ℝ) 2 (1 / 8) (7 / 8) (by norm_cast; norm_num)
  have hp0 : mindFlayerProb μTime t 0 = 1 / 8 := by
    rw [mindFlayerProb_apply]
    dsimp [μTime, t]
    exact twoPoint_real_Iic le_rfl (by norm_num) (1 / 8) (7 / 8)
  have hpEff_val : pEff = 1 / 8 := by
    dsimp [pEff]
    rw [mindFlayerEffBatch_apply, Fin.sum_univ_one, hp0]
    dsimp [B]
    norm_num
  have hUnb : IsUnbiasedVarianceBounded (quadGrad d) g ν σSq := by
    rw [isUnbiasedVarianceBounded_iff]
    refine ⟨by norm_num [σSq], fun x ↦ memLp_const _, fun x ↦ by simp [g, ν], fun x ↦ ?_⟩
    simp [g, ν, σSq]
  have hgrad0_sq : ‖quadGrad d x₀‖ ^ 2 = 1 / 16 := by
    rw [quadGrad_one_norm_sq]
    dsimp [x₀]
    simp
    norm_num
  have hstep_int : ∀ (Φ : MindFlayerSample B Unit → ℝ),
      ∫ ω, Φ ω ∂(mindFlayerStepMeasure ν μTime B) =
        (1 / 8 : ℝ) * Φ (fun _ ↦ ((), 1)) + (7 / 8 : ℝ) * Φ (fun _ ↦ ((), 2)) := by
    intro Φ
    dsimp [n, B] at Φ ⊢
    rw [mindFlayerStepMeasure_def]
    exact (singleTrial_twoPoint_integral (1 / 8) (7 / 8) (by norm_cast; norm_num) Φ).trans
      (by simp [smul_eq_mul])
  have hmom :
      ∫ ω, ‖mindFlayerGrad g t B pEff x₀ ω‖ ^ 2
        ∂(mindFlayerStepMeasure ν μTime B) = 1 / 2 := by
    rw [hstep_int]
    have h0 : mindFlayerGrad g t B pEff x₀ (fun _ ↦ ((), 1)) = (8 : ℝ) • quadGrad d x₀ := by
      dsimp [n, B, t, g]
      rw [mindFlayerGrad_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one, hpEff_val]
      simp
    have h1 : mindFlayerGrad g t B pEff x₀ (fun _ ↦ ((), 2)) = 0 := by
      dsimp [n, B, t]
      rw [mindFlayerGrad_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one]
      simp
    rw [h0, h1, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hgrad0_sq]
    norm_num
  have hγ : γ = 1 / 2 := by
    dsimp [γ]
    rw [mindFlayerStepSize_apply, hpEff_val]
    norm_num [σSq, ε]
  have hgap : initialGap f fInf x₀ = 1 / 16 := by
    dsimp [f, fInf, x₀, d]
    rw [initialGap_quadObj_zero]
    norm_num
  have hK : K = 16 := by
    have hval : 8 * 1 * initialGap f fInf x₀ / ε = (16 : ℕ) := by
      rw [hgap]
      norm_num [ε]
    simp only [K, hval, Nat.ceil_natCast]
    norm_num
  have hosc : ∀ (k : ℕ) (ω : ℕ → MindFlayerSample B Unit),
      let xk := mindFlayerIterates (fun _ ↦ x₀) g t B pEff γ (fun m ω ↦ ω m) k ω
      xk = 0 ∨ xk = EuclideanSpace.single 0 (-1) := by
    intro k ω
    induction k with
    | zero =>
      dsimp only
      rw [mindFlayerIterates_zero]
      left
      rfl
    | succ k ih =>
      dsimp only
      rw [mindFlayerIterates_succ]
      set xk := mindFlayerIterates (fun _ ↦ x₀) g t B pEff γ (fun m ω ↦ ω m) k ω
      have hstep_eq :
          xk - γ • mindFlayerGrad g t B pEff xk (ω k) =
            if (ω k ⟨0, 0⟩).2 ≤ 1 then xk - (4 : ℝ) • quadGrad 1 xk else xk := by
        dsimp [n, B, t, g, d] at xk ⊢
        rw [mindFlayerGrad_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one,
          hγ, hpEff_val]
        split_ifs
        · module
        · simp
      rw [hstep_eq]
      rcases ih with hxk0 | hxk1
      · split_ifs
        · right
          ext i
          fin_cases i
          simp [hxk0, quadGrad_one_apply, EuclideanSpace.single]
        · left
          exact hxk0
      · split_ifs
        · left
          ext i
          fin_cases i
          simp [hxk1, quadGrad_one_apply, EuclideanSpace.single]
          norm_num
        · right
          exact hxk1
  have hconst_sq : ∀ (k : ℕ) (ω : ℕ → MindFlayerSample B Unit),
      ‖quadGrad d (mindFlayerIterates (fun _ ↦ x₀) g t B pEff γ
        (fun m ω ↦ ω m) k ω)‖ ^ 2 = 1 / 16 := by
    intro k ω
    rcases hosc k ω with h0 | h1
    · rw [h0, hgrad0_sq]
    · rw [h1, quadGrad_one_norm_sq]
      simp [EuclideanSpace.single]
      norm_num
  refine ⟨quadObj_hasLipschitzGrad d, quadMinimizer_isMin d, hUnb,
    ⟨by dsimp [t]; norm_num, by norm_num [hpEff_val], by norm_num [hpEff_val]⟩, ?_, ?_, ?_⟩
  · rw [hmom, hgrad0_sq, hpEff_val]
    norm_num [σSq]
  · simp_rw [hconst_sq, integral_const, probReal_univ, one_smul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hK]
    norm_num [ε]
  · intro k
    simp_rw [hconst_sq k, integral_const, probReal_univ, one_smul]
    norm_num [ε]

/-- Universal refutation on the shared homogeneous MindFlayer carriers: without `1 ≤ B_eff`,
neither the simplified `2 ‖∇f(x)‖² + σ² / B_eff` variance bound nor iterate convergence
`∃ k, E[‖∇f(x^k)‖²] ≤ ε` holds for all `0 < B_eff` under the standing assumptions. -/
theorem not_mindflayer_variance_and_convergence_as_stated :
    ¬ (∀ (n : ℕ) (B : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
        (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1))
        (ν : Measure Unit) [IsProbabilityMeasure ν]
        (μTime : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)]
        (t : Fin n → ℝ) (fInf σSq ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
        TauCeti.HasLipschitzGrad 1 f gradf →
        (∀ x, fInf ≤ f x) →
        IsUnbiasedVarianceBounded gradf g ν σSq →
        0 < ε →
        0 < mindFlayerEffBatch B (mindFlayerProb μTime t) →
        (let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
         ∫ ω, ‖mindFlayerGrad g t B pEff x₀ ω‖ ^ 2 ∂(mindFlayerStepMeasure ν μTime B) ≤
           2 * ‖gradf x₀‖ ^ 2 + σSq / pEff) ∨
        (let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
         let γ := mindFlayerStepSize 1 σSq pEff ε
         ∃ k : ℕ,
           ∫ ω : ℕ → MindFlayerSample B Unit,
             ‖gradf (mindFlayerIterates (fun _ ↦ x₀) g t B pEff γ
               (fun m ω ↦ ω m) k ω)‖ ^ 2
               ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B) ≤ ε)) := by
  intro h
  have hc := counterexample_mindflayer_small_eff_batch
  dsimp only at hc
  let μTime : Fin 1 → Measure ℝ := fun _ ↦
    ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 + ((7 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2
  have hprob : ∀ i : Fin 1, IsProbabilityMeasure (μTime i) := fun _ ↦
    twoPoint_isProbabilityMeasure (1 : ℝ) 2 (1 / 8) (7 / 8) (by norm_cast; norm_num)
  rcases hc with ⟨hlip, hlow, hunb, ⟨_, hp_pos, _⟩, hvar_gt, _, hall_gt⟩
  have hinst := @h 1 (fun _ ↦ 1) (quadObj 1) (quadGrad 1) (fun x _ ↦ quadGrad 1 x)
    (Measure.dirac ()) inferInstance μTime hprob (fun _ ↦ 1)
    (quadObj 1 (quadMinimizer 1)) (1 / 256) (1 / 32) 0 hlip hlow hunb (by norm_num) hp_pos
  rcases hinst with hvar_le | ⟨k, hk_le⟩
  · exact not_lt_of_ge hvar_le hvar_gt
  · exact not_lt_of_ge hk_le (hall_gt k)

end Discrepancy1

/-! ### Discrepancy 2: Fixed `Δ = f(x⁰) - f^{inf}` in `lemma_heteromindflayer_variance` -/

section Discrepancy2

/-- Stating the second-moment bound for `vecnaGrad` with fixed initial gap `Δ = f(x⁰) - f^{inf}`
instead of current suboptimality `f(x) - f^{inf}` fails away from `x⁰` under all standing
heterogeneous assumptions even with `0 < Δ` and `∇f(x⁰) ≠ 0`: for `n = 1`, `f_0(x) = ‖x‖² / 2`
(`L = 1`, `f^{inf} = 0`, `Δ^{inf} = 0`, `σ² = 0`, `t_0 = 1`, `p_0 = 1 / 2`, `B_0 = 1`), starting at
`x⁰ = e_0` gives `Δ = 1 / 2 > 0`, so at `x = 2 e_0` (`‖∇f(x)‖² = 4`) the fixed-`Δ` bound evaluates
to `5`, whereas `E[‖vecnaGrad(x)‖²] = 8 > 5` (and `f(x) - f^{inf} = 2` gives `8 ≤ 8`). -/
theorem counterexample_vecna_variance_fixed_initial_gap :
    let E := EuclideanSpace ℝ (Fin 1)
    let B : Fin 1 → ℕ := fun _ ↦ 1
    let fNode : Fin 1 → E → ℝ := fun _ x ↦ ‖x - 0‖ ^ 2 / 2
    let gradfNode : Fin 1 → E → E := fun _ x ↦ x - 0
    let fNodeInf : Fin 1 → ℝ := fun _ ↦ 0
    let f : E → ℝ := heterogObjective fNode
    let gNode : ∀ _ : Fin 1, E → Unit → E := fun i y _ ↦ gradfNode i y
    let ν : ∀ _ : Fin 1, Measure Unit := fun _ ↦ Measure.dirac ()
    let μTime : Fin 1 → Measure ℝ := fun _ ↦
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2
    let t : Fin 1 → ℝ := fun _ ↦ 1
    let p := vecnaProb μTime t
    let fInf : ℝ := 0
    let ΔInf : ℝ := deltaInf fInf fNodeInf
    let σSq : ℝ := 0
    let x₀ : E := EuclideanSpace.single 0 1
    let x : E := (2 : ℝ) • EuclideanSpace.single 0 1
    let printedBound :=
      2 * vecnaAlpha 1 p B * initialGap f fInf x₀ + ‖gradient f x‖ ^ 2 + vecnaZeta 1 σSq p B ΔInf
    let correctedBound :=
      2 * vecnaAlpha 1 p B * (f x - fInf) + ‖gradient f x‖ ^ 2 + vecnaZeta 1 σSq p B ΔInf
    (∀ i, TauCeti.HasLipschitzGrad 1 (fNode i) (gradfNode i)) ∧
      IsGLB (Set.range f) fInf ∧
      (∀ i y, fNodeInf i ≤ fNode i y) ∧
      (∀ i, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq) ∧
      (∀ i, 0 < t i ∧ 0 < B i ∧ 0 < p i) ∧
      0 < initialGap f fInf x₀ ∧
      gradient f x₀ ≠ 0 ∧
      ∫ ω, vecnaGrad gNode t B p x ω ∂(vecnaStepMeasure ν μTime B) = gradient f x ∧
      printedBound < ∫ ω, ‖vecnaGrad gNode t B p x ω‖ ^ 2 ∂(vecnaStepMeasure ν μTime B) ∧
      ∫ ω, ‖vecnaGrad gNode t B p x ω‖ ^ 2 ∂(vecnaStepMeasure ν μTime B) ≤ correctedBound := by
  intro E B fNode gradfNode fNodeInf f gNode ν μTime t p fInf ΔInf σSq x₀ x
    printedBound correctedBound
  have hprob0 : IsProbabilityMeasure (μTime 0) :=
    twoPoint_isProbabilityMeasure (1 : ℝ) 2 (1 / 2) (1 / 2)
      (by norm_num [ENNReal.inv_two_add_inv_two])
  have hf_lip : ∀ i, TauCeti.HasLipschitzGrad 1 (fNode i) (gradfNode i) := fun _ ↦
    hasLipschitzGrad_half_norm_sq_sub 0
  have hf_eq : ∀ y : E, f y = ‖y‖ ^ 2 / 2 := fun y ↦ by
    simp [f, heterogObjective_apply, fNode]
  have hfInf_glb : IsGLB (Set.range f) fInf :=
    ⟨fun _ ⟨y, hy⟩ ↦ by rw [← hy, hf_eq y]; dsimp [fInf]; positivity,
     fun b hb ↦ (show f 0 = fInf by rw [hf_eq 0]; simp [fInf]) ▸ hb (Set.mem_range_self 0)⟩
  have hlowNode : ∀ i y, fNodeInf i ≤ fNode i y := fun _ y ↦ by
    dsimp [fNodeInf, fNode]
    positivity
  have hUnb : ∀ i, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq := fun i ↦ by
    rw [isUnbiasedVarianceBounded_iff]
    exact ⟨by norm_num [σSq], fun y ↦ memLp_const _, fun y ↦ by simp [gNode, ν],
      fun y ↦ by simp [gNode, ν, σSq]⟩
  have hgradf_eq : ∀ y : E, gradient f y = y := fun y ↦ by
    rw [gradient_heterogObjective_eq (fun i ↦ hasGradientAt_iff_hasFDerivAt.2
      ((TauCeti.hasLipschitzGrad_iff.1 (hf_lip i)).2.1 y)), Fin.sum_univ_one]
    simp [gradfNode]
  have hp0 : p 0 = 1 / 2 := by
    dsimp [p]
    rw [vecnaProb_apply]
    dsimp [μTime, t]
    exact twoPoint_real_Iic le_rfl (by norm_num) (1 / 2) (1 / 2)
  have hx₀_norm : ‖x₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [x₀, EuclideanSpace.single]
  have hx_norm : ‖x‖ ^ 2 = 4 := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hx₀_norm]
    norm_num
  have hfx : f x = 2 := by
    rw [hf_eq x, hx_norm]
    norm_num
  have hfx0 : initialGap f fInf x₀ = 1 / 2 := by
    rw [initialGap_apply, hf_eq x₀, hx₀_norm]
    norm_num [fInf]
  have hgrad_x0_ne : gradient f x₀ ≠ 0 := by
    rw [hgradf_eq x₀]
    intro h0
    have : ‖x₀‖ ^ 2 = 0 := by simp [h0]
    linarith [hx₀_norm]
  have hstep_int : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (Φ : VecnaSample B (fun _ : Fin 1 ↦ Unit) → F),
      ∫ ω, Φ ω ∂(vecnaStepMeasure ν μTime B) =
        (1 / 2 : ℝ) • Φ (fun _ ↦ ((), 1)) + (1 / 2 : ℝ) • Φ (fun _ ↦ ((), 2)) := by
    intro F _ _ _ Φ
    dsimp [B] at Φ ⊢
    rw [vecnaStepMeasure_def]
    exact singleTrial_twoPoint_integral (1 / 2) (1 / 2)
      (by norm_num [ENNReal.inv_two_add_inv_two]) Φ
  have hv1 : vecnaGrad gNode t B p x (fun _ ↦ ((), 1)) = (2 : ℝ) • x := by
    rw [vecnaGrad_apply, Fin.sum_univ_one]
    dsimp [B, t, gNode, gradfNode]
    rw [Fin.sum_univ_one, hp0]
    simp
  have hv2 : vecnaGrad gNode t B p x (fun _ ↦ ((), 2)) = 0 := by
    rw [vecnaGrad_apply, Fin.sum_univ_one]
    dsimp [B, t, gNode, gradfNode]
    rw [Fin.sum_univ_one]
    simp
  have hunb : ∫ ω, vecnaGrad gNode t B p x ω ∂(vecnaStepMeasure ν μTime B) = gradient f x := by
    rw [hstep_int (vecnaGrad gNode t B p x), hv1, hv2, smul_zero, add_zero, smul_smul,
      hgradf_eq x]
    norm_num
  have hsec : ∫ ω, ‖vecnaGrad gNode t B p x ω‖ ^ 2 ∂(vecnaStepMeasure ν μTime B) = 8 := by
    rw [hstep_int (fun ω ↦ ‖vecnaGrad gNode t B p x ω‖ ^ 2), hv1, hv2, norm_smul,
      Real.norm_of_nonneg (by norm_num), mul_pow, hx_norm]
    simp
    norm_num
  have hα : vecnaAlpha 1 p B = 1 := by
    rw [vecnaAlpha_eq_of_pos (by omega : 0 < 1)]
    have hsup : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
        (fun i : Fin 1 ↦ (1 - p i) / (p i * (B i : ℝ))) = (1 - p 0) / (p 0 * (B 0 : ℝ)) := by
      simp
    rw [hsup, hp0]
    dsimp [B]
    norm_num
  have hζ : vecnaZeta 1 σSq p B ΔInf = 0 := by
    rw [vecnaZeta_eq_of_pos (by omega : 0 < 1)]
    simp [σSq, ΔInf, deltaInf_apply, fInf, fNodeInf]
  have hi_pos : ∀ i : Fin 1, 0 < t i ∧ 0 < B i ∧ 0 < p i := fun i ↦ by
    fin_cases i
    refine ⟨?_, ?_, ?_⟩
    · dsimp [t]; norm_num
    · dsimp [B]; omega
    · dsimp; rw [hp0]; norm_num
  refine ⟨hf_lip, hfInf_glb, hlowNode, hUnb, hi_pos, by rw [hfx0]; norm_num, hgrad_x0_ne, hunb,
    ?_, ?_⟩
  · dsimp only [printedBound]
    rw [hα, hζ, hfx0, hgradf_eq x, hx_norm, hsec]
    norm_num
  · dsimp only [correctedBound]
    rw [hα, hζ, hfx, hgradf_eq x, hx_norm, hsec]
    norm_num [fInf]

/-- Universal refutation of `\label{lemma_heteromindflayer_variance}` as literally printed with
fixed initial gap `initialGap f fInf x₀` instead of current suboptimality `f x - fInf`. -/
theorem not_lemma_heteromindflayer_variance_as_stated :
    ¬ (∀ (B : Fin 1 → ℕ)
        (fNode : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
        (gradfNode : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (fNodeInf : Fin 1 → ℝ)
        (gNode : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1))
        (ν : ∀ _ : Fin 1, Measure Unit) [∀ i, IsProbabilityMeasure (ν i)]
        (μTime : Fin 1 → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)]
        (t : Fin 1 → ℝ) (fInf σSq : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 1)),
        (∀ i, TauCeti.HasLipschitzGrad 1 (fNode i) (gradfNode i)) →
        IsGLB (Set.range (heterogObjective fNode)) fInf →
        (∀ i y, fNodeInf i ≤ fNode i y) →
        (∀ i, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq) →
        (∀ i, 0 < t i ∧ 0 < B i ∧ 0 < vecnaProb μTime t i) →
        0 < initialGap (heterogObjective fNode) fInf x₀ →
        (let f := heterogObjective fNode
         let p := vecnaProb μTime t
         ∫ ω, ‖vecnaGrad gNode t B p x ω‖ ^ 2 ∂(vecnaStepMeasure ν μTime B) ≤
           2 * vecnaAlpha 1 p B * initialGap f fInf x₀ + ‖gradient f x‖ ^ 2 +
             vecnaZeta 1 σSq p B (deltaInf fInf fNodeInf))) := by
  intro h
  have hc := counterexample_vecna_variance_fixed_initial_gap
  dsimp only at hc
  let μTime : Fin 1 → Measure ℝ := fun _ ↦
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2
  have hprob : ∀ i : Fin 1, IsProbabilityMeasure (μTime i) := fun _ ↦
    twoPoint_isProbabilityMeasure (1 : ℝ) 2 (1 / 2) (1 / 2)
      (by norm_num [ENNReal.inv_two_add_inv_two])
  have hν : ∀ _ : Fin 1, IsProbabilityMeasure (Measure.dirac ()) := fun _ ↦ inferInstance
  rcases hc with ⟨hlip, hglb, hlow, hunb, hipos, hgap, _, _, hgt, _⟩
  have hle := @h (fun _ ↦ 1) (fun _ y ↦ ‖y - 0‖ ^ 2 / 2) (fun _ y ↦ y - 0) (fun _ ↦ 0)
    (fun _ y _ ↦ y - 0) (fun _ ↦ Measure.dirac ()) hν μTime hprob (fun _ ↦ 1) 0 0
    (EuclideanSpace.single 0 1) ((2 : ℝ) • EuclideanSpace.single 0 1)
    hlip hglb hlow hunb hipos hgap
  exact not_lt_of_ge hle hgt

end Discrepancy2

/-! ### Discrepancy 3: Omitted `ζ` in `γ` and appendix `(1/n)∑` typo in Vecna time complexity -/

section Discrepancy3

/-- Discrepancy witness for `Vecna SGD` time-complexity stepsize and Appendix H.2 restatement,
satisfying all standing assumptions and all hypotheses of `theorem_heteromindflayer_time_complexity`
(including optimal batch sizes `B = vecnaBatch T τ t`):
1. **Omitted `ζ` in `γ = min { 1 / √(L α K), 1 / L, ε / (2 L) }`**: for `n = 1`, `L = 1`,
   `f_0(x) = ‖x‖² / 2`, `σ² = 0`, `τ_0 = t_0 = 1 / 2`, `μTime_0 = δ_{1/2}` (`p_0 = 1`, `T = 1`,
   `B_0 = 1`, `α = 0`, `ζ = 0`), `ε = 1 / 1000`, and `x⁰ = (1 / 20) e_0` (`Δ = 1 / 800`,
   `K = 15`, time budget `288 (Δ L / ε) T = 360`), `γ_typo = 1 / 2000` keeps
   `E[‖∇f(x^k)‖²] > ε` along `vecnaIterates` for every `k ≤ K` and every iterate `k` whose
   trajectory time is within `288 (Δ L / ε) T`.
2. **Appendix H.2 restated bound (`(1/n) ∑_i` and `Δ` instead of `max_i` and `Δ + Δ^{inf}`)**: on a
   `2`-worker heterogeneous `Vecna SGD` instance (`f_{0,1}(x) = ‖x ∓ 100 e_0‖² / 2`,
   `Δ^{inf} = 10000`, `σ² = 0`, `ε = 1`, `x⁰ = 2 e_0`, `τ = t = ![1/2, 1/2]`, `p = ![1/2, 1]`,
   `B = vecnaBatch T τ t = ![5002, 5002]`), every iterate `k : ℕ` achieving
   `E[‖∇f(x^k)‖²] ≤ ε` along `vecnaIterates` has `vecnaTotalTime τ t B k ω > appendixLine2012RHS`
   (`≥ 5002 > 864`) almost surely. -/
theorem counterexample_vecna_stepsize_and_appendix_bound :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.single 0 1
    let L : ℝ := 1
    -- Part 1: 1-worker instance witnessing failure of stepsize omitting `ζ`
    let fNode₁ : Fin 1 → E → ℝ := fun _ x ↦ ‖x - 0‖ ^ 2 / 2
    let gradfNode₁ : Fin 1 → E → E := fun _ x ↦ x - 0
    let fNodeInf₁ : Fin 1 → ℝ := fun _ ↦ 0
    let f₁ : E → ℝ := heterogObjective fNode₁
    let fInf₁ : ℝ := 0
    let gNode₁ : ∀ _ : Fin 1, E → Unit → E := fun i y _ ↦ gradfNode₁ i y
    let ν₁ : ∀ _ : Fin 1, Measure Unit := fun _ ↦ Measure.dirac ()
    let τ₁ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let t₁ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let μTime₁ : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac (1 / 2)
    let p₁ := vecnaProb μTime₁ t₁
    let σSq₁ : ℝ := 0
    let ε₁ : ℝ := 1 / 1000
    let x₀₁ : E := (1 / 20 : ℝ) • e₀
    let Δ₁ := initialGap f₁ fInf₁ x₀₁
    let ΔInf₁ := deltaInf fInf₁ fNodeInf₁
    let T₁ := vecnaTimeBound τ₁ t₁ p₁ L σSq₁ Δ₁ ΔInf₁ ε₁
    let B₁ := vecnaBatch T₁ τ₁ t₁
    let α₁ := vecnaAlpha L p₁ B₁
    let K₁ := Nat.ceil (vecnaIterBound L σSq₁ Δ₁ ΔInf₁ ε₁ p₁ B₁)
    let γTypo₁ : ℝ := Optimization.sgdStepSize L α₁ 1 1 ε₁ K₁
    let P₁ := Measure.infinitePi (fun _ : ℕ ↦ vecnaStepMeasure ν₁ μTime₁ B₁)
    -- Part 2: 2-worker heterogeneous instance witnessing failure of Appendix H.2 line 2012 bound
    let c₂ : E := (100 : ℝ) • e₀
    let fNode₂ : Fin 2 → E → ℝ := ![fun x ↦ ‖x - c₂‖ ^ 2 / 2, fun x ↦ ‖x - (-c₂)‖ ^ 2 / 2]
    let gradfNode₂ : Fin 2 → E → E := ![fun x ↦ x - c₂, fun x ↦ x - (-c₂)]
    let fNodeInf₂ : Fin 2 → ℝ := fun _ ↦ 0
    let f₂ : E → ℝ := heterogObjective fNode₂
    let fInf₂ : ℝ := 5000
    let gNode₂ : ∀ _ : Fin 2, E → Unit → E := fun i y _ ↦ gradfNode₂ i y
    let ν₂ : ∀ _ : Fin 2, Measure Unit := fun _ ↦ Measure.dirac ()
    let τ₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let t₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μTime₂ : Fin 2 → Measure ℝ :=
      ![((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 / 2) +
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2,
        Measure.dirac (1 / 2)]
    let p₂ := vecnaProb μTime₂ t₂
    let σSq₂ : ℝ := 0
    let ε₂ : ℝ := 1
    let x₀₂ : E := (2 : ℝ) • e₀
    let Δ₂ := initialGap f₂ fInf₂ x₀₂
    let ΔInf₂ := deltaInf fInf₂ fNodeInf₂
    let T₂ := vecnaTimeBound τ₂ t₂ p₂ L σSq₂ Δ₂ ΔInf₂ ε₂
    let B₂ := vecnaBatch T₂ τ₂ t₂
    let α₂ := vecnaAlpha L p₂ B₂
    let ζ₂ := vecnaZeta L σSq₂ p₂ B₂ ΔInf₂
    let K₂ := Nat.ceil (vecnaIterBound L σSq₂ Δ₂ ΔInf₂ ε₂ p₂ B₂)
    let γ₂ := Optimization.sgdStepSize L α₂ 1 ζ₂ ε₂ K₂
    let P₂ := Measure.infinitePi (fun _ : ℕ ↦ vecnaStepMeasure ν₂ μTime₂ B₂)
    let appendixLine2012RHS : ℝ := 288 * (Δ₂ * L / ε₂) * (τ₂ 1 + t₂ 1 +
      ((1 / (2 : ℝ)) * ∑ i : Fin 2, (τ₂ i + t₂ i) / p₂ i) * (σSq₂ / ((2 : ℝ) * ε₂)) +
      ((1 / (2 : ℝ)) * ∑ i : Fin 2, ((1 - p₂ i) / p₂ i) * (τ₂ i + t₂ i)) *
        (Δ₂ * L / ((2 : ℝ) * ε₂)))
    -- Part 1 standing assumptions & counterexample conclusion
    ((∀ i, TauCeti.HasLipschitzGrad L (fNode₁ i) (gradfNode₁ i)) ∧
      IsGLB (Set.range f₁) fInf₁ ∧
      (∀ i y, fNodeInf₁ i ≤ fNode₁ i y) ∧
      (∀ i, IsUnbiasedVarianceBounded (gradfNode₁ i) (gNode₁ i) (ν₁ i) σSq₁) ∧
      (∀ i, 0 < τ₁ i ∧ 0 < t₁ i ∧ 0 < p₁ i) ∧
      (∀ k ≤ K₁,
        ε₁ < ∫ ω, ‖gradient f₁
          (vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂P₁) ∧
      ¬ ∃ k : ℕ,
        (∫ ω, ‖gradient f₁
          (vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂P₁ ≤ ε₁) ∧
        (∀ᵐ ω ∂P₁, vecnaTotalTime τ₁ t₁ B₁ k ω ≤ 288 * (Δ₁ * L / ε₁) * T₁)) ∧
    -- Part 2 standing assumptions & counterexample conclusion
    ((∀ i, TauCeti.HasLipschitzGrad L (fNode₂ i) (gradfNode₂ i)) ∧
      IsGLB (Set.range f₂) fInf₂ ∧
      (∀ i y, fNodeInf₂ i ≤ fNode₂ i y) ∧
      (∀ i, IsUnbiasedVarianceBounded (gradfNode₂ i) (gNode₂ i) (ν₂ i) σSq₂) ∧
      (∀ i, 0 < τ₂ i ∧ 0 < t₂ i ∧ 0 < p₂ i) ∧
      Monotone (fun i : Fin 2 ↦ τ₂ i + t₂ i) ∧
      ∀ k : ℕ,
        (∫ ω, ‖gradient f₂
          (vecnaIterates x₀₂ gNode₂ t₂ B₂ p₂ γ₂ (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂P₂ ≤ ε₂) →
        ∀ᵐ ω ∂P₂, appendixLine2012RHS < vecnaTotalTime τ₂ t₂ B₂ k ω) := by
  intro E e₀ L fNode₁ gradfNode₁ fNodeInf₁ f₁ fInf₁ gNode₁ ν₁ τ₁ t₁ μTime₁ p₁ σSq₁ ε₁ x₀₁
    Δ₁ ΔInf₁ T₁ B₁ α₁ K₁ γTypo₁ P₁
    c₂ fNode₂ gradfNode₂ fNodeInf₂ f₂ fInf₂ gNode₂ ν₂ τ₂ t₂ μTime₂ p₂ σSq₂ ε₂ x₀₂
    Δ₂ ΔInf₂ T₂ B₂ α₂ ζ₂ K₂ γ₂ P₂ appendixLine2012RHS
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [e₀, EuclideanSpace.single]
  -- =========================================================================
  -- Part 1 proof
  -- =========================================================================
  have hprob₁ : ∀ i : Fin 1, IsProbabilityMeasure (μTime₁ i) := fun _ ↦ inferInstance
  have hνprob₁ : ∀ i : Fin 1, IsProbabilityMeasure (ν₁ i) := fun _ ↦ inferInstance
  have hf₁_lip : ∀ i, TauCeti.HasLipschitzGrad L (fNode₁ i) (gradfNode₁ i) := fun _ ↦
    hasLipschitzGrad_half_norm_sq_sub 0
  have hf₁_eq : ∀ y : E, f₁ y = ‖y‖ ^ 2 / 2 := fun y ↦ by
    simp [f₁, heterogObjective_apply, fNode₁]
  have hfInf₁_glb : IsGLB (Set.range f₁) fInf₁ :=
    ⟨fun _ ⟨y, hy⟩ ↦ by rw [← hy, hf₁_eq y]; dsimp [fInf₁]; positivity,
     fun b hb ↦ (show f₁ 0 = fInf₁ by rw [hf₁_eq 0]; simp [fInf₁]) ▸ hb (Set.mem_range_self 0)⟩
  have hlowNode₁ : ∀ i y, fNodeInf₁ i ≤ fNode₁ i y := fun _ y ↦ by
    dsimp [fNodeInf₁, fNode₁]; positivity
  have hUnb₁ : ∀ i, IsUnbiasedVarianceBounded (gradfNode₁ i) (gNode₁ i) (ν₁ i) σSq₁ := fun i ↦ by
    rw [isUnbiasedVarianceBounded_iff]
    exact ⟨by norm_num [σSq₁], fun y ↦ memLp_const _, fun y ↦ by simp [gNode₁, ν₁],
      fun y ↦ by simp [gNode₁, ν₁, σSq₁]⟩
  have hgradf₁ : ∀ y : E, gradient f₁ y = y := fun y ↦ by
    rw [gradient_heterogObjective_eq (fun i ↦ hasGradientAt_iff_hasFDerivAt.2
      ((TauCeti.hasLipschitzGrad_iff.1 (hf₁_lip i)).2.1 y)), Fin.sum_univ_one]
    simp [gradfNode₁]
  have hp₁_0 : p₁ 0 = 1 := by
    dsimp [p₁]; rw [vecnaProb_apply]; dsimp [μTime₁, t₁]
    simp [Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
  have hx₀₁_sq : ‖x₀₁‖ ^ 2 = 1 / 400 := by
    dsimp [x₀₁]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, he₀_sq]; norm_num
  have hΔ₁ : Δ₁ = 1 / 800 := by
    dsimp [Δ₁]; rw [initialGap_apply, hf₁_eq x₀₁, hx₀₁_sq]; norm_num [fInf₁]
  have hΔInf₁ : ΔInf₁ = 0 := by simp [ΔInf₁, deltaInf_apply, fInf₁, fNodeInf₁]
  have hT₁ : T₁ = 1 := by
    dsimp [T₁]; rw [vecnaTimeBound_eq_of_pos (by omega : 0 < 1)]
    have hsup1 : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i : Fin 1 ↦ τ₁ i + t₁ i) =
        τ₁ 0 + t₁ 0 := by simp
    have hsup2 : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
        (fun i : Fin 1 ↦ ((1 - p₁ i) / p₁ i) * (τ₁ i + t₁ i)) =
        ((1 - p₁ 0) / p₁ 0) * (τ₁ 0 + t₁ 0) := by simp
    rw [hsup1, hsup2, Fin.sum_univ_one, hp₁_0]; dsimp [τ₁, t₁, σSq₁]; norm_num
  have hB₁_0 : B₁ 0 = 1 := by
    dsimp [B₁]; rw [vecnaBatch_apply, hT₁]; dsimp [τ₁, t₁]; norm_num
  have hB₁_eq : B₁ = fun _ ↦ 1 := funext fun i ↦ by fin_cases i; exact hB₁_0
  have hα₁ : α₁ = 0 := by
    dsimp [α₁]; rw [vecnaAlpha_eq_of_pos (by omega : 0 < 1)]
    have hsup : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
        (fun i : Fin 1 ↦ (1 - p₁ i) / (p₁ i * (B₁ i : ℝ))) = (1 - p₁ 0) / (p₁ 0 * (B₁ 0 : ℝ)) := by
      simp
    rw [hsup, hp₁_0]; norm_num
  have hK₁ : K₁ = 15 := by
    have hv : vecnaIterBound L σSq₁ Δ₁ ΔInf₁ ε₁ p₁ B₁ = (15 : ℕ) := by
      rw [vecnaIterBound_apply, show vecnaAlpha L p₁ B₁ = 0 from hα₁,
        vecnaZeta_eq_of_pos (by omega : 0 < 1), hΔ₁, hΔInf₁]
      norm_num [L, σSq₁, ε₁]
    dsimp [K₁]; rw [hv, Nat.ceil_natCast]
  have hγTypo₁ : γTypo₁ = 1 / 2000 := by
    dsimp [γTypo₁]; rw [Optimization.sgdStepSize_def, hα₁]; norm_num [L, ε₁]
  have hcoord₁_ae : ∀ m : ℕ, ∀ᵐ ω ∂P₁, (ω m ⟨0, ⟨0, by rw [hB₁_0]; omega⟩⟩).2 = 1 / 2 := fun m ↦
    ae_vecnaInfinitePi_coord ν₁ μTime₁ m ⟨0, ⟨0, by rw [hB₁_0]; omega⟩⟩
      (S := {(1 / 2 : ℝ)}) (by simp [μTime₁])
  have htraj₁_ae : ∀ k : ℕ, ∀ᵐ ω ∂P₁,
      vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω = ((1 - γTypo₁) ^ k) • x₀₁ := by
    intro k
    induction k with
    | zero =>
      filter_upwards with ω
      simp [vecnaIterates_zero]
    | succ k ih =>
      filter_upwards [ih, hcoord₁_ae k] with ω hxk hη
      rw [vecnaIterates_succ]
      have hg_eq : vecnaGrad gNode₁ t₁ B₁ p₁
          (vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω) (ω k) =
          vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω := by
        rw [vecnaGrad_apply, Fin.sum_univ_one, hp₁_0]
        have hsum_B :
            (∑ j : Fin (B₁ 0),
              if (ω k ⟨0, j⟩).2 ≤ t₁ 0 then
                gNode₁ 0 (vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω)
                  (ω k ⟨0, j⟩).1
              else 0) =
            vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω := by
          have hj_uniq : ∀ j : Fin (B₁ 0), j = ⟨0, by rw [hB₁_0]; omega⟩ := fun j ↦ by
            ext; omega
          rw [Finset.sum_eq_single ⟨0, by rw [hB₁_0]; omega⟩
            (fun j _ hj ↦ (hj (hj_uniq j)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
          rw [hη]; dsimp [t₁, gNode₁, gradfNode₁]; simp
        rw [hsum_B, hB₁_0]; simp
      rw [hg_eq, hxk, pow_succ]
      module
  have hint_sq₁ : ∀ k : ℕ,
      ∫ ω, ‖gradient f₁ (vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂P₁ =
        (1999 / 2000 : ℝ) ^ (2 * k) * (1 / 400) := by
    intro k
    have hae : ∀ᵐ ω ∂P₁,
        ‖gradient f₁ (vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω)‖ ^ 2 =
          (1999 / 2000 : ℝ) ^ (2 * k) * (1 / 400) := by
      filter_upwards [htraj₁_ae k] with ω hω
      rw [hgradf₁, hω, hγTypo₁, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (by norm_num) k), mul_pow, hx₀₁_sq]
      norm_num [← pow_mul, mul_comm 2 k]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hgt_360 : ∀ k ≤ 360,
      ε₁ < ∫ ω, ‖gradient f₁
        (vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂P₁ := by
    intro k hk
    rw [hint_sq₁ k]
    have hbern := one_sub_mul_le_pow (c := (1 / 2000 : ℝ)) (by norm_num) (by norm_num) (2 * k)
    rw [show (1 - (1 / 2000 : ℝ)) = 1999 / 2000 by norm_num] at hbern
    have hk_real : ((2 * k : ℕ) : ℝ) ≤ 720 := by exact_mod_cast (by omega : 2 * k ≤ 720)
    have hlow_pow : (1280 / 2000 : ℝ) ≤ (1999 / 2000 : ℝ) ^ (2 * k) := by
      linarith [mul_le_mul_of_nonneg_right hk_real (by norm_num : (0 : ℝ) ≤ 1 / 2000)]
    dsimp [ε₁]; linarith
  have htime₁_ae : ∀ k : ℕ, ∀ᵐ ω ∂P₁, vecnaTotalTime τ₁ t₁ B₁ k ω = (k : ℝ) := by
    intro k
    have hall : ∀ᵐ ω ∂P₁, ∀ m ∈ Finset.range k,
        (ω m ⟨0, ⟨0, by rw [hB₁_0]; omega⟩⟩).2 = 1 / 2 :=
      (Finset.eventually_all (Finset.range k)).2 fun m _ ↦ hcoord₁_ae m
    filter_upwards [hall] with ω hω
    rw [vecnaTotalTime_apply]
    have hround : ∀ m ∈ Finset.range k, vecnaRoundTime τ₁ t₁ B₁ (ω m) = 1 := fun m hm ↦ by
      rw [vecnaRoundTime_eq_of_pos (by omega : 0 < 1)]
      have hsup : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
          (fun i : Fin 1 ↦ vecnaClientRoundTime τ₁ t₁ B₁ i (ω m)) =
          vecnaClientRoundTime τ₁ t₁ B₁ 0 (ω m) := by simp
      rw [hsup, vecnaClientRoundTime_apply]
      have hj_uniq : ∀ j : Fin (B₁ 0), j = ⟨0, by rw [hB₁_0]; omega⟩ := fun j ↦ by ext; omega
      rw [Finset.sum_eq_single ⟨0, by rw [hB₁_0]; omega⟩
        (fun j _ hj ↦ (hj (hj_uniq j)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [vecnaTrialTime_apply, hω m hm]; dsimp [τ₁, t₁]; norm_num [workerComputeTimeReal_apply]
    rw [Finset.sum_congr rfl hround, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hno_k₁ : ¬ ∃ k : ℕ,
      (∫ ω, ‖gradient f₁
        (vecnaIterates x₀₁ gNode₁ t₁ B₁ p₁ γTypo₁ (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂P₁ ≤ ε₁) ∧
      (∀ᵐ ω ∂P₁, vecnaTotalTime τ₁ t₁ B₁ k ω ≤ 288 * (Δ₁ * L / ε₁) * T₁) := by
    rintro ⟨k, hconv, htime⟩
    have hbud : 288 * (Δ₁ * L / ε₁) * T₁ = 360 := by rw [hΔ₁, hT₁]; norm_num [L, ε₁]
    obtain ⟨ω, hω_eq, hω_le⟩ := (htime₁_ae k |>.and htime).exists
    have hk360 : k ≤ 360 := by
      have : (k : ℝ) ≤ 360 := by linarith
      exact_mod_cast this
    linarith [hgt_360 k hk360]
  -- =========================================================================
  -- Part 2 proof
  -- =========================================================================
  have hprob₂ : ∀ i : Fin 2, IsProbabilityMeasure (μTime₂ i) := fun i ↦ by
    fin_cases i
    · exact twoPoint_isProbabilityMeasure (1 / 2 : ℝ) 2 (1 / 2) (1 / 2)
        (by norm_num [ENNReal.inv_two_add_inv_two])
    · dsimp [μTime₂]; infer_instance
  have hνprob₂ : ∀ i : Fin 2, IsProbabilityMeasure (ν₂ i) := fun _ ↦ inferInstance
  have hf₂_lip : ∀ i : Fin 2, TauCeti.HasLipschitzGrad L (fNode₂ i) (gradfNode₂ i) := fun i ↦ by
    fin_cases i
    · exact hasLipschitzGrad_half_norm_sq_sub c₂
    · exact hasLipschitzGrad_half_norm_sq_sub (-c₂)
  have hc₂_sq : ‖c₂‖ ^ 2 = 10000 := by
    dsimp [c₂]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, he₀_sq]; norm_num
  have hf₂_eq : ∀ y : E, f₂ y = ‖y‖ ^ 2 / 2 + 5000 := fun y ↦ by
    rw [show f₂ y = heterogObjective fNode₂ y from rfl, heterogObjective_apply, Fin.sum_univ_two]
    have hpar := parallelogram_law_with_norm ℝ y c₂
    dsimp [fNode₂]; rw [sub_neg_eq_add]; linarith
  have hfInf₂_glb : IsGLB (Set.range f₂) fInf₂ :=
    ⟨fun _ ⟨y, hy⟩ ↦ by rw [← hy, hf₂_eq y]; dsimp [fInf₂]; nlinarith [sq_nonneg ‖y‖],
     fun b hb ↦ (show f₂ 0 = fInf₂ by rw [hf₂_eq 0]; norm_num [fInf₂]) ▸ hb (Set.mem_range_self 0)⟩
  have hlowNode₂ : ∀ i y, fNodeInf₂ i ≤ fNode₂ i y := fun i y ↦ by
    fin_cases i <;> (dsimp [fNodeInf₂, fNode₂]; positivity)
  have hUnb₂ : ∀ i, IsUnbiasedVarianceBounded (gradfNode₂ i) (gNode₂ i) (ν₂ i) σSq₂ := fun i ↦ by
    rw [isUnbiasedVarianceBounded_iff]
    exact ⟨by norm_num [σSq₂], fun y ↦ memLp_const _, fun y ↦ by simp [gNode₂, ν₂],
      fun y ↦ by simp [gNode₂, ν₂, σSq₂]⟩
  have hgradf₂ : ∀ y : E, gradient f₂ y = y := fun y ↦ by
    rw [gradient_heterogObjective_eq (fun i ↦ hasGradientAt_iff_hasFDerivAt.2
      ((TauCeti.hasLipschitzGrad_iff.1 (hf₂_lip i)).2.1 y)), Fin.sum_univ_two]
    simp only [gradfNode₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_neg_eq_add]
    module
  have hp₂_0 : p₂ 0 = 1 / 2 := by
    dsimp [p₂]; rw [vecnaProb_apply]; dsimp [μTime₂, t₂]
    exact twoPoint_real_Iic le_rfl (by norm_num) (1 / 2) (1 / 2)
  have hp₂_1 : p₂ 1 = 1 := by
    dsimp [p₂]; rw [vecnaProb_apply]; dsimp [μTime₂, t₂]
    simp [Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
  have hx₀₂_sq : ‖x₀₂‖ ^ 2 = 4 := by
    dsimp [x₀₂]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, he₀_sq]; norm_num
  have hΔ₂ : Δ₂ = 2 := by
    dsimp [Δ₂]; rw [initialGap_apply, hf₂_eq x₀₂, hx₀₂_sq]; norm_num [fInf₂]
  have hΔInf₂ : ΔInf₂ = 10000 := by
    dsimp [ΔInf₂]; rw [deltaInf_apply, Fin.sum_univ_two]; norm_num [fInf₂, fNodeInf₂]
  have hT₂ : T₂ = 5002 := by
    dsimp [T₂]; rw [vecnaTimeBound_eq_of_pos (by omega : 0 < 2)]
    have hsup1 : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i : Fin 2 ↦ τ₂ i + t₂ i) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i <;> (dsimp [τ₂, t₂]; norm_num)
      · exact Finset.le_sup'_of_le (f := fun i : Fin 2 ↦ τ₂ i + t₂ i) (Finset.mem_univ 0)
          (by dsimp [τ₂, t₂]; norm_num)
    have hsup2 : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
        (fun i : Fin 2 ↦ ((1 - p₂ i) / p₂ i) * (τ₂ i + t₂ i)) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i
        · dsimp; rw [hp₂_0]; dsimp [τ₂, t₂]; norm_num
        · dsimp; rw [hp₂_1]; dsimp [τ₂, t₂]; norm_num
      · exact Finset.le_sup'_of_le
          (f := fun i : Fin 2 ↦ ((1 - p₂ i) / p₂ i) * (τ₂ i + t₂ i)) (Finset.mem_univ 0)
          (by rw [hp₂_0]; dsimp [τ₂, t₂]; norm_num)
    rw [hsup1, hsup2, Fin.sum_univ_two, hp₂_0, hp₂_1, hΔ₂, hΔInf₂]
    dsimp [τ₂, t₂, L, σSq₂, ε₂]; norm_num
  have hB₂_1 : B₂ 1 = 5002 := by
    dsimp [B₂]; rw [vecnaBatch_apply, hT₂]; dsimp [τ₂, t₂]
    rw [show (5002 : ℝ) / (1 / 2 + 1 / 2) = (5002 : ℕ) by norm_num, Nat.ceil_natCast]
  have happRHS : appendixLine2012RHS = 864 := by
    dsimp [appendixLine2012RHS]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hp₂_0, hp₂_1, hΔ₂]
    dsimp [τ₂, t₂, L, σSq₂, ε₂]; norm_num
  have hμ₂_nonneg : ∀ i : Fin 2, ∀ᵐ η ∂(μTime₂ i), 0 ≤ η := fun i ↦ by
    fin_cases i
    · rw [ae_iff]; dsimp [μTime₂]
      simp [add_apply, smul_apply, Set.indicator]
    · rw [ae_iff]; dsimp [μTime₂]
      simp [Set.indicator]
  have hpart2_time : ∀ k : ℕ,
      (∫ ω, ‖gradient f₂
        (vecnaIterates x₀₂ gNode₂ t₂ B₂ p₂ γ₂ (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂P₂ ≤ ε₂) →
      ∀ᵐ ω ∂P₂, appendixLine2012RHS < vecnaTotalTime τ₂ t₂ B₂ k ω := by
    intro k hk_conv
    rcases k with _ | k
    · exfalso
      simp only [vecnaIterates_zero, hgradf₂, hx₀₂_sq, integral_const, probReal_univ, one_smul]
        at hk_conv
      norm_num [ε₂] at hk_conv
    · have hround0_c1 : ∀ᵐ ω ∂P₂, ∀ j : Fin (B₂ 1), (ω 0 ⟨1, j⟩).2 = 1 / 2 :=
        Filter.eventually_all.2 fun j ↦
          ae_vecnaInfinitePi_coord ν₂ μTime₂ 0 ⟨1, j⟩ (S := {(1 / 2 : ℝ)}) (by dsimp [μTime₂]; simp)
      have hall_nonneg : ∀ᵐ ω ∂P₂, ∀ m ∈ Finset.range (k + 1),
          ∀ idx : (Σ i : Fin 2, Fin (B₂ i)), 0 ≤ (ω m idx).2 :=
        (Finset.eventually_all (Finset.range (k + 1))).2 fun m _ ↦ Filter.eventually_all.2 fun idx ↦
          ae_vecnaInfinitePi_coord ν₂ μTime₂ m idx (S := Set.Ici 0) (hμ₂_nonneg idx.1)
      filter_upwards [hround0_c1, hall_nonneg] with ω hω0 hω_nn
      have hr0 : (5002 : ℝ) ≤ vecnaRoundTime τ₂ t₂ B₂ (ω 0) := by
        rw [vecnaRoundTime_eq_of_pos (by omega : 0 < 2)]
        have hc1 : vecnaClientRoundTime τ₂ t₂ B₂ 1 (ω 0) = 5002 := by
          rw [vecnaClientRoundTime_apply]
          have htr : ∀ j ∈ (Finset.univ : Finset (Fin (B₂ 1))),
              vecnaTrialTime (τ₂ 1) (t₂ 1) (ω 0 ⟨1, j⟩).2 = 1 := fun j _ ↦ by
            rw [vecnaTrialTime_apply, hω0 j]; dsimp [τ₂, t₂]; norm_num [workerComputeTimeReal_apply]
          rw [Finset.sum_congr rfl htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            hB₂_1, nsmul_eq_mul]; norm_num
        exact hc1 ▸ Finset.le_sup' (fun i : Fin 2 ↦ vecnaClientRoundTime τ₂ t₂ B₂ i (ω 0))
          (Finset.mem_univ 1)
      have htot : vecnaRoundTime τ₂ t₂ B₂ (ω 0) ≤ vecnaTotalTime τ₂ t₂ B₂ (k + 1) ω := by
        rw [vecnaTotalTime_apply]
        exact Finset.single_le_sum
          (fun m hm ↦ vecnaRoundTime_nonneg
            (fun i ↦ by fin_cases i <;> (dsimp [τ₂]; norm_num))
            (fun i ↦ by fin_cases i <;> (dsimp [t₂]; norm_num))
            (fun i j ↦ hω_nn m hm ⟨i, j⟩))
          (Finset.mem_range.2 (Nat.succ_pos k))
      rw [happRHS]
      linarith
  have hipos₁ : ∀ i : Fin 1, 0 < τ₁ i ∧ 0 < t₁ i ∧ 0 < p₁ i := fun i ↦ by
    fin_cases i
    refine ⟨?_, ?_, ?_⟩
    · dsimp [τ₁]; norm_num
    · dsimp [t₁]; norm_num
    · dsimp; rw [hp₁_0]; norm_num
  have hipos₂ : ∀ i : Fin 2, 0 < τ₂ i ∧ 0 < t₂ i ∧ 0 < p₂ i := fun i ↦ by
    fin_cases i
    · refine ⟨?_, ?_, ?_⟩
      · dsimp [τ₂]; norm_num
      · dsimp [t₂]; norm_num
      · dsimp; rw [hp₂_0]; norm_num
    · refine ⟨?_, ?_, ?_⟩
      · dsimp [τ₂]; norm_num
      · dsimp [t₂]; norm_num
      · dsimp; rw [hp₂_1]; norm_num
  have hmono₂ : Monotone (fun i : Fin 2 ↦ τ₂ i + t₂ i) := fun i j _ ↦ by
    fin_cases i
    · fin_cases j
      · dsimp [τ₂, t₂]; norm_num
      · dsimp [τ₂, t₂]; norm_num
    · fin_cases j
      · dsimp [τ₂, t₂]; norm_num
      · dsimp [τ₂, t₂]; norm_num
  exact ⟨⟨hf₁_lip, hfInf₁_glb, hlowNode₁, hUnb₁, hipos₁,
      fun k hk ↦ hgt_360 k (by rw [hK₁] at hk; omega), hno_k₁⟩,
    ⟨hf₂_lip, hfInf₂_glb, hlowNode₂, hUnb₂, hipos₂, hmono₂, hpart2_time⟩⟩

/-- Universal refutation on the shared heterogeneous Vecna carriers of both (1) the stepsize
omitting `ζ` in `\label{theorem_heteromindflayer_time_complexity}` and (2) the Appendix H.2
restated average-delay / `Δ`-only time bound. -/
theorem not_vecna_stepsize_and_appendix_bound_as_stated :
    ¬ ((∀ (fNode : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
          (gradfNode : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (fNodeInf : Fin 1 → ℝ)
          (gNode : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1))
          (ν : ∀ _ : Fin 1, Measure Unit) [∀ i, IsProbabilityMeasure (ν i)]
          (μTime : Fin 1 → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)]
          (τ t : Fin 1 → ℝ) (fInf σSq ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
          (∀ i, TauCeti.HasLipschitzGrad 1 (fNode i) (gradfNode i)) →
          IsGLB (Set.range (heterogObjective fNode)) fInf →
          (∀ i y, fNodeInf i ≤ fNode i y) →
          (∀ i, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq) →
          (∀ i, 0 < τ i ∧ 0 < t i ∧ 0 < vecnaProb μTime t i) →
          0 < ε →
          (let f := heterogObjective fNode
           let p := vecnaProb μTime t
           let Δ := initialGap f fInf x₀
           let ΔInf := deltaInf fInf fNodeInf
           let T := vecnaTimeBound τ t p 1 σSq Δ ΔInf ε
           let B := vecnaBatch T τ t
           let K := Nat.ceil (vecnaIterBound 1 σSq Δ ΔInf ε p B)
           let γTypo := Optimization.sgdStepSize 1 (vecnaAlpha 1 p B) 1 1 ε K
           let P := Measure.infinitePi (fun _ : ℕ ↦ vecnaStepMeasure ν μTime B)
           ∃ k : ℕ,
             (∫ ω, ‖gradient f
               (vecnaIterates x₀ gNode t B p γTypo (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂P ≤ ε) ∧
             (∀ᵐ ω ∂P, vecnaTotalTime τ t B k ω ≤ 288 * (Δ * 1 / ε) * T))) ∨
       (∀ (fNode : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
          (gradfNode : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (fNodeInf : Fin 2 → ℝ)
          (gNode : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1))
          (ν : ∀ _ : Fin 2, Measure Unit) [∀ i, IsProbabilityMeasure (ν i)]
          (μTime : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)]
          (τ t : Fin 2 → ℝ) (fInf σSq ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
          (∀ i, TauCeti.HasLipschitzGrad 1 (fNode i) (gradfNode i)) →
          IsGLB (Set.range (heterogObjective fNode)) fInf →
          (∀ i y, fNodeInf i ≤ fNode i y) →
          (∀ i, IsUnbiasedVarianceBounded (gradfNode i) (gNode i) (ν i) σSq) →
          (∀ i, 0 < τ i ∧ 0 < t i ∧ 0 < vecnaProb μTime t i) →
          Monotone (fun i : Fin 2 ↦ τ i + t i) →
          0 < ε →
          (let f := heterogObjective fNode
           let p := vecnaProb μTime t
           let Δ := initialGap f fInf x₀
           let ΔInf := deltaInf fInf fNodeInf
           let T := vecnaTimeBound τ t p 1 σSq Δ ΔInf ε
           let B := vecnaBatch T τ t
           let α := vecnaAlpha 1 p B
           let ζ := vecnaZeta 1 σSq p B ΔInf
           let K := Nat.ceil (vecnaIterBound 1 σSq Δ ΔInf ε p B)
           let γ := Optimization.sgdStepSize 1 α 1 ζ ε K
           let P := Measure.infinitePi (fun _ : ℕ ↦ vecnaStepMeasure ν μTime B)
           let appendixRHS := 288 * (Δ * 1 / ε) * (τ 1 + t 1 +
             ((1 / (2 : ℝ)) * ∑ i : Fin 2, (τ i + t i) / p i) * (σSq / ((2 : ℝ) * ε)) +
             ((1 / (2 : ℝ)) * ∑ i : Fin 2, ((1 - p i) / p i) * (τ i + t i)) *
               (Δ * 1 / ((2 : ℝ) * ε)))
           ∃ k : ℕ,
             (∫ ω, ‖gradient f
               (vecnaIterates x₀ gNode t B p γ (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂P ≤ ε) ∧
             (∀ᵐ ω ∂P, vecnaTotalTime τ t B k ω ≤ appendixRHS)))) := by
  intro h
  have hc := counterexample_vecna_stepsize_and_appendix_bound
  dsimp only at hc
  rcases hc with ⟨⟨hlip₁, hglb₁, hlow₁, hunb₁, hipos₁, _, hno₁⟩,
    ⟨hlip₂, hglb₂, hlow₂, hunb₂, hipos₂, hmono₂, hgt₂⟩⟩
  rcases h with h1 | h2
  · have hν₁ : ∀ _ : Fin 1, IsProbabilityMeasure (Measure.dirac ()) := fun _ ↦ inferInstance
    have hμ₁ : ∀ _ : Fin 1, IsProbabilityMeasure (Measure.dirac (1 / 2 : ℝ)) :=
      fun _ ↦ inferInstance
    exact hno₁ (@h1 (fun _ y ↦ ‖y - 0‖ ^ 2 / 2) (fun _ y ↦ y - 0) (fun _ ↦ 0)
      (fun _ y _ ↦ y - 0) (fun _ ↦ Measure.dirac ()) hν₁ (fun _ ↦ Measure.dirac (1 / 2)) hμ₁
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 0 (1 / 1000) ((1 / 20 : ℝ) • EuclideanSpace.single 0 1)
      hlip₁ hglb₁ hlow₁ hunb₁ hipos₁ (by norm_num))
  · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let c₂ : EuclideanSpace ℝ (Fin 1) := (100 : ℝ) • e₀
    let μTime₂ : Fin 2 → Measure ℝ :=
      ![((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 / 2) +
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2,
        Measure.dirac (1 / 2)]
    have hν₂ : ∀ _ : Fin 2, IsProbabilityMeasure (Measure.dirac ()) := fun _ ↦ inferInstance
    have hμ₂ : ∀ i : Fin 2, IsProbabilityMeasure (μTime₂ i) := fun i ↦ by
      fin_cases i
      · exact twoPoint_isProbabilityMeasure (1 / 2 : ℝ) 2 (1 / 2) (1 / 2)
          (by norm_num [ENNReal.inv_two_add_inv_two])
      · dsimp [μTime₂]
        infer_instance
    obtain ⟨k, hk_conv, hk_le⟩ := @h2
      ![fun x ↦ ‖x - c₂‖ ^ 2 / 2, fun x ↦ ‖x - (-c₂)‖ ^ 2 / 2]
      ![fun x ↦ x - c₂, fun x ↦ x - (-c₂)]
      (fun _ ↦ 0)
      (fun i y _ ↦ (![fun x ↦ x - c₂, fun x ↦ x - (-c₂)] : Fin 2 → _ → _) i y)
      (fun _ ↦ Measure.dirac ()) hν₂ μTime₂ hμ₂ ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] 5000 0 1
      ((2 : ℝ) • e₀) hlip₂ hglb₂ hlow₂ hunb₂ hipos₂ hmono₂ zero_lt_one
    obtain ⟨ω, hω_lt, hω_le⟩ := ((hgt₂ k hk_conv).and hk_le).exists
    exact not_lt_of_ge hω_le hω_lt

end Discrepancy3

/-! ### Discrepancy 4: Strict `<` vs `≤` indicator at a boundary delay atom -/

section Discrepancy4

/-- Combining the strict-inequality estimator `mindFlayerGradStrict` (`I(η_i^j < t_i)`) with
completion probability `p_i = P(η_i ≤ t_i)` introduces bias whenever `μTime i` has an atom at
`t_i` under all standing homogeneous assumptions: at positive threshold `t_0 = 1` with
`μTime 0 = Measure.dirac 1`, `p_0 = 1` and `B_eff = 1`, yet `mindFlayerGradStrict` vanishes almost
surely (`0 ≠ ∇f(x)`), whereas `mindFlayerGrad` (`≤`) is unbiased (`E[g_MF(x)] = ∇f(x)`). -/
theorem counterexample_mindflayer_strict_boundary_atom :
    let n : ℕ := 1
    let B : Fin n → ℕ := fun _ ↦ 1
    let d : ℕ := 1
    let f := quadObj d
    let fInf := quadObj d (quadMinimizer d)
    let x₀ : EuclideanSpace ℝ (Fin d) := 0
    let g : EuclideanSpace ℝ (Fin d) → Unit → EuclideanSpace ℝ (Fin d) := fun x _ ↦ quadGrad d x
    let ν : Measure Unit := Measure.dirac ()
    let μTime : Fin n → Measure ℝ := fun _ ↦ Measure.dirac 1
    let t : Fin n → ℝ := fun _ ↦ 1
    let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
    TauCeti.HasLipschitzGrad 1 f (quadGrad d) ∧
      (∀ x, fInf ≤ f x) ∧
      IsUnbiasedVarianceBounded (quadGrad d) g ν 0 ∧
      0 < t 0 ∧
      mindFlayerProb μTime t 0 = 1 ∧
      pEff = 1 ∧
      quadGrad d x₀ ≠ 0 ∧
      ∫ ω, mindFlayerGradStrict g t B pEff x₀ ω
        ∂(mindFlayerStepMeasure ν μTime B) = 0 ∧
      ∫ ω, mindFlayerGrad g t B pEff x₀ ω
        ∂(mindFlayerStepMeasure ν μTime B) = quadGrad d x₀ := by
  intro n B d f fInf x₀ g ν μTime t pEff
  have hUnb : IsUnbiasedVarianceBounded (quadGrad d) g ν 0 := by
    rw [isUnbiasedVarianceBounded_iff]
    exact ⟨le_rfl, fun x ↦ memLp_const _, fun x ↦ by simp [g, ν], fun x ↦ by simp [g, ν]⟩
  have hp0 : mindFlayerProb μTime t 0 = 1 := by
    rw [mindFlayerProb_apply]
    dsimp [μTime, t]
    simp [Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
  have hpEff_val : pEff = 1 := by
    dsimp [pEff]
    rw [mindFlayerEffBatch_apply, Fin.sum_univ_one, hp0]
    dsimp [B]
    norm_num
  have hstep_int : ∀ (Φ : MindFlayerSample B Unit → EuclideanSpace ℝ (Fin d)),
      ∫ ω, Φ ω ∂(mindFlayerStepMeasure ν μTime B) = Φ (fun _ ↦ ((), 1)) := by
    intro Φ
    dsimp [n, B] at Φ ⊢
    rw [mindFlayerStepMeasure_def]
    dsimp [ν, μTime]
    rw [singleTrial_integral_prod, Measure.dirac_prod_dirac, integral_dirac]
  refine ⟨quadObj_hasLipschitzGrad d, quadMinimizer_isMin d, hUnb,
    by dsimp [t]; norm_num, hp0, hpEff_val, quadGrad_zero_ne_zero (by omega : 0 < d), ?_, ?_⟩
  · rw [hstep_int]
    dsimp [n, B, t]
    rw [mindFlayerGradStrict_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one]
    simp
  · rw [hstep_int]
    dsimp [n, B, t, g]
    rw [mindFlayerGrad_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one, hpEff_val]
    simp

/-- Universal refutation on the shared homogeneous MindFlayer carriers: the strict-indicator
estimator `mindFlayerGradStrict` (`η_i^j < t_i`) normalized by `B_eff = ∑_i P(η_i ≤ t_i) B_i` is
not unbiased for arbitrary probability measures `μTime` with positive thresholds `0 < t_i`. -/
theorem not_mindflayer_strict_unbiased_as_stated :
    ¬ (∀ (n : ℕ) (B : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
        (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1))
        (ν : Measure Unit) [IsProbabilityMeasure ν]
        (μTime : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)]
        (t : Fin n → ℝ) (fInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
        TauCeti.HasLipschitzGrad 1 f gradf →
        (∀ x, fInf ≤ f x) →
        IsUnbiasedVarianceBounded gradf g ν 0 →
        (∀ i, 0 < t i) →
        0 < mindFlayerEffBatch B (mindFlayerProb μTime t) →
        (let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
         ∫ ω, mindFlayerGradStrict g t B pEff x₀ ω
           ∂(mindFlayerStepMeasure ν μTime B) = gradf x₀)) := by
  intro h
  have hc := counterexample_mindflayer_strict_boundary_atom
  dsimp only at hc
  rcases hc with ⟨hlip, hlow, hunb, ht0, _, hpEff1, hne0, hstrict0, _⟩
  have hμ : ∀ _ : Fin 1, IsProbabilityMeasure (Measure.dirac (1 : ℝ)) := fun _ ↦ inferInstance
  have heq := @h 1 (fun _ ↦ 1) (quadObj 1) (quadGrad 1) (fun x _ ↦ quadGrad 1 x)
    (Measure.dirac ()) inferInstance (fun _ ↦ Measure.dirac 1) hμ (fun _ ↦ 1)
    (quadObj 1 (quadMinimizer 1)) 0 hlip hlow hunb (fun i ↦ by fin_cases i; exact ht0)
    (by rw [hpEff1]; exact zero_lt_one)
  exact hne0 (hstrict0.symm.trans heq).symm

end Discrepancy4

end Papers.arxiv_2410_04285

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06005.Defs
public import Papers.arxiv_2402_06005.Expectation.HHD
public import Papers.arxiv_2402_06005.Expectation.GraphMoments
public import Papers.arxiv_2402_06005.Expectation.Theorem1

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness Counterexamples for Theorem 1 Tail and Fourth-Moment Hypotheses

This module provides two sharpness counterexamples showing that the tail fourth-moment condition
`htail4` in `theorem1_exact_rates_grad_nonzero` and the global fourth-moment scaling condition
`h4_bound` in `theorem1_upper_bounds_grad_zero` cannot be dropped even when `HasTailConcentration`,
`MemLp id 4`, `HasQuadraticCovBound`, and uniform covariance nondegeneracy all hold
(`arXiv:2402.06005v1`, `main.tex:196-248, 1062-1091`).
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

section Helpers

private lemma clamp_neg (t : ℝ) : min 1 (max (-1) (-t)) = -min 1 (max (-1) t) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma clamp_abs_le_one (t : ℝ) : |min 1 (max (-1) t)| ≤ 1 :=
  abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private lemma clamp_eq_self {t : ℝ} (ht : |t| ≤ 1) : min 1 (max (-1) t) = t := by
  have h := abs_le.mp ht
  rw [max_eq_right h.1, min_eq_right h.2]

private lemma single_neg_fin2 (j : Fin 2) (c : ℝ) :
    EuclideanSpace.single j (-c) = -EuclideanSpace.single j c := by
  ext i
  simp only [EuclideanSpace.single, PiLp.neg_apply, PiLp.single_apply]
  split_ifs <;> ring

private lemma norm_single_fin2' (j : Fin 2) (c : ℝ) : ‖EuclideanSpace.single j c‖ = |c| := by
  rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

private lemma inner_one_fin2 (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w - 0, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (w - 0)⟫_ℝ = ‖w‖ ^ 2 := by
  simp only [sub_zero, Matrix.toLpLin_apply, Matrix.one_mulVec, real_inner_self_eq_norm_sq]

private lemma inner_zero_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v⟫_ℝ = 0 := by
  simp

private noncomputable def cross4 (r : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.dirac (EuclideanSpace.single 0 r) +
  Measure.dirac (EuclideanSpace.single 0 (-r)) +
  Measure.dirac (EuclideanSpace.single 1 r) +
  Measure.dirac (EuclideanSpace.single 1 (-r))

private noncomputable def pair0 (s : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.dirac (EuclideanSpace.single 0 s) +
  Measure.dirac (EuclideanSpace.single 0 (-s))

private lemma cross4_univ (r : ℝ) : cross4 r Set.univ = 4 := by
  simp only [cross4, FunLike.coe_add, Pi.add_apply, measure_univ]; norm_num

private lemma pair0_univ (s : ℝ) : pair0 s Set.univ = 2 := by
  simp only [pair0, FunLike.coe_add, Pi.add_apply, measure_univ]; norm_num

private lemma integrable_cross4 {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → E) : Integrable φ (cross4 r) :=
  (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
    (integrable_dirac (by simp))).add_measure (integrable_dirac (by simp))

private lemma integrable_pair0 {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → E) : Integrable φ (pair0 s) :=
  (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

private lemma integral_cross4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (r : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, φ x ∂(cross4 r) =
      φ (EuclideanSpace.single 0 r) + φ (EuclideanSpace.single 0 (-r)) +
      φ (EuclideanSpace.single 1 r) + φ (EuclideanSpace.single 1 (-r)) := by
  have hd : ∀ a, Integrable φ (Measure.dirac a) := fun a ↦ integrable_dirac (by simp)
  rw [cross4,
    integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _),
    integral_add_measure ((hd _).add_measure (hd _)) (hd _),
    integral_add_measure (hd _) (hd _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

private lemma integral_pair0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, φ x ∂(pair0 s) =
      φ (EuclideanSpace.single 0 s) + φ (EuclideanSpace.single 0 (-s)) := by
  have hd : ∀ a, Integrable φ (Measure.dirac a) := fun a ↦ integrable_dirac (by simp)
  rw [pair0, integral_add_measure (hd _) (hd _), integral_dirac, integral_dirac]

private lemma measurableSet_tail (R : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | R < ‖x - 0‖} :=
  measurableSet_lt measurable_const (by fun_prop)

private lemma dirac_tail_eq (a : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Measure.dirac a {x | R < ‖x - 0‖} = if R < ‖a‖ then 1 else 0 := by
  rw [Measure.dirac_apply' a (measurableSet_tail R), Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, sub_zero, Pi.one_apply]

private lemma cross4_tail_zero {r R : ℝ} (h : |r| ≤ R) :
    cross4 r {x | R < ‖x - 0‖} = 0 := by
  simp only [cross4, FunLike.coe_add, Pi.add_apply, dirac_tail_eq, norm_single_fin2', abs_neg,
    not_lt.mpr h, ↓reduceIte, add_zero]

private lemma pair0_tail_zero {s R : ℝ} (h : |s| ≤ R) :
    pair0 s {x | R < ‖x - 0‖} = 0 := by
  simp only [pair0, FunLike.coe_add, Pi.add_apply, dirac_tail_eq, norm_single_fin2', abs_neg,
    not_lt.mpr h, ↓reduceIte, add_zero]

private lemma pair0_tail_two {s R : ℝ} (h : R < |s|) :
    pair0 s {x | R < ‖x - 0‖} = 2 := by
  simp only [pair0, FunLike.coe_add, Pi.add_apply, dirac_tail_eq, norm_single_fin2', abs_neg, h,
    ↓reduceIte]
  norm_num

private lemma dirac0_tail_zero {R : ℝ} (h : 0 ≤ R) :
    Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) {x | R < ‖x - 0‖} = 0 := by
  simp only [dirac_tail_eq, norm_zero, not_lt.mpr h, ↓reduceIte]

private lemma memLp4_of_tail_zero (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ] {M : ℝ} (h0 : μ {x | M < ‖x - 0‖} = 0) : MemLp id 4 μ := by
  refine MemLp.of_bound (by fun_prop) M ?_
  rw [ae_iff]
  convert h0 using 2
  ext x
  simp [not_le]

private lemma decaysFasterThan_rpow_of_lt {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    DecaysFasterThan (fun κ : ℝ ↦ κ ^ a) (fun κ : ℝ ↦ κ ^ b) := by
  rw [decaysFasterThan_def]
  have ht : ∀ r : ℝ, 0 < r → Tendsto (fun κ : ℝ ↦ κ ^ r) (𝓝[>] 0) (𝓝 0) := fun r hr ↦ by
    simpa [Real.zero_rpow hr.ne'] using
      ((Real.continuous_rpow_const hr.le).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨ht b hb, eventually_mem_nhdsWithin.mono fun _ hκ ↦ Real.rpow_pos_of_pos hκ b,
    (ht (a - b) (sub_pos.mpr hab)).congr' (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ ?_)⟩
  dsimp only
  rw [abs_of_pos (Real.rpow_pos_of_pos hκ a), eq_div_iff (Real.rpow_pos_of_pos hκ b).ne',
    ← Real.rpow_add hκ, sub_add_cancel]

private lemma covMatrix_apply_of_zero_mean (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ] (hm2 : MemLp id 2 μ)
    (hzm : ∀ k : Fin 2, ∫ z : EuclideanSpace ℝ (Fin 2), z.ofLp k ∂μ = 0) (i j : Fin 2) :
    TauCeti.covMatrix μ i j = ∫ z : EuclideanSpace ℝ (Fin 2), z.ofLp i * z.ofLp j ∂μ := by
  have hcoord : ∀ k : Fin 2, MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp k) 2 μ :=
    fun k ↦ hm2.norm.mono (by fun_prop)
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k)
  rw [TauCeti.covMatrix_apply]
  change cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i,
    fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp j; μ] = _
  rw [covariance_eq_sub (hcoord i) (hcoord j), hzm i, hzm j, mul_zero, sub_zero]
  rfl

end Helpers

section Counterexamples

/-- Sharpness counterexample for the tail fourth-moment condition `htail4` in
`theorem1_exact_rates_grad_nonzero`: on `EuclideanSpace ℝ (Fin 2)` with `G = ⊤`, `g = (1, 0) ≠ 0`,
`Hxx = 1`, `Hxy = 0`, and `f(x, y) = clamp((x₀ + ‖x‖²/2) - (y₀ + ‖y‖²/2), -1, 1)`, the 6-point
family `π κ` placing mass `1/4 - κ⁵/8` at `(±κ, 0), (0, ±κ)` and mass `κ⁵/4` at `(±κ⁻¹, 0)` (for
`0 < κ < 1`) satisfies every hypothesis of `theorem1_exact_rates_grad_nonzero` except `htail4`,
yet `E[f(X, Y)²] - 2 Var[r₂(X)]` does not decay as `O_<(κ²)` because `Var[r₂(X)]` is of order
`κ` while `E[f(X, Y)²] = O_≤(κ²)`. -/
theorem theorem1_tail4_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ min 1 (max (-1) ((x.ofLp 0 + (1 / 2 : ℝ) * ‖x‖ ^ 2) -
        (y.ofLp 0 + (1 / 2 : ℝ) * ‖y‖ ^ 2)))
    let π : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) := fun κ ↦
      if 0 < κ ∧ κ < 1 then
        ENNReal.ofReal (1 / 4 - (1 / 8 : ℝ) * κ ^ 5) •
          (Measure.dirac (EuclideanSpace.single 0 κ) +
           Measure.dirac (EuclideanSpace.single 0 (-κ)) +
           Measure.dirac (EuclideanSpace.single 1 κ) +
           Measure.dirac (EuclideanSpace.single 1 (-κ))) +
        ENNReal.ofReal ((1 / 4 : ℝ) * κ ^ 5) •
          (Measure.dirac (EuclideanSpace.single 0 κ⁻¹) +
           Measure.dirac (EuclideanSpace.single 0 (-κ⁻¹)))
      else Measure.dirac 0
    let r₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ⟪g, x - 0⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - 0, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (x - 0)⟫_ℝ
    G ≠ ⊥ ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (∃ B, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) ∧
      IsQuadraticallyApproximableAt f 0 g (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧ g ≠ 0 ∧
      HasTailConcentration π 0 ∧ (∀ κ, 0 < κ → MemLp id 4 (π κ)) ∧
      HasQuadraticCovBound π ∧
      (∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v, c * κ ^ 2 * ‖v‖ ^ 2 ≤
        ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ) ∧
      ¬ DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) - 2 * variance r₂ (π κ))
        (fun κ ↦ κ ^ (2 : ℕ)) := by
  intro G g f π r₂
  have hG : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hskew : IsSkewSymmetric f := isSkewSymmetric_iff.mpr fun x y ↦ by
    dsimp only [f]
    rw [show (y.ofLp 0 + (1 / 2 : ℝ) * ‖y‖ ^ 2) - (x.ofLp 0 + (1 / 2 : ℝ) * ‖x‖ ^ 2) =
        -((x.ofLp 0 + (1 / 2 : ℝ) * ‖x‖ ^ 2) - (y.ofLp 0 + (1 / 2 : ℝ) * ‖y‖ ^ 2)) by ring,
      clamp_neg, neg_neg]
  have hmeas : Measurable (Function.uncurry f) := by
    refine (continuous_const.min (continuous_const.max ?_)).measurable
    have hq : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0 + (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.add
        (continuous_const.mul (continuous_norm.pow 2))
    exact (hq.comp continuous_fst).sub (hq.comp continuous_snd)
  have hB1 : ∀ x y, |f x y| ≤ 1 := fun x y ↦ clamp_abs_le_one _
  have hB : ∃ B, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B := ⟨1, zero_le_one, hB1⟩
  have hg_in : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪g, w⟫_ℝ = w.ofLp 0 := fun w ↦ by
    simp [g, PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
  have hquad : IsQuadraticallyApproximableAt f 0 g (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    rw [isQuadraticallyApproximableAt_def]
    refine ⟨Matrix.isSymm_one, by simp, 1 / 3, 0, by norm_num, le_rfl, fun x hx y hy ↦ ?_⟩
    have hx' : ‖x‖ < 1 / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hy' : ‖y‖ < 1 / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hq_bd : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < 1 / 3 →
        |w.ofLp 0 + (1 / 2 : ℝ) * ‖w‖ ^ 2| ≤ 1 / 2 := fun w hw ↦ by
      have hw0 : |w.ofLp 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
      calc |w.ofLp 0 + (1 / 2 : ℝ) * ‖w‖ ^ 2|
          ≤ |w.ofLp 0| + |(1 / 2 : ℝ) * ‖w‖ ^ 2| := abs_add_le _ _
        _ = |w.ofLp 0| + (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
            rw [abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 by positivity)]
        _ ≤ 1 / 2 := by nlinarith [norm_nonneg w]
    have hdiff : |(x.ofLp 0 + (1 / 2 : ℝ) * ‖x‖ ^ 2) - (y.ofLp 0 + (1 / 2 : ℝ) * ‖y‖ ^ 2)| ≤ 1 :=
      (abs_sub _ _).trans (by linarith [hq_bd x hx', hq_bd y hy'])
    have hclip : f x y = (x.ofLp 0 + (1 / 2 : ℝ) * ‖x‖ ^ 2) -
        (y.ofLp 0 + (1 / 2 : ℝ) * ‖y‖ ^ 2) := clamp_eq_self hdiff
    rw [hclip, localQuadraticModel_def, hg_in, PiLp.sub_apply, inner_one_fin2, inner_one_fin2,
      inner_zero_fin2]
    ring_nf; norm_num
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [g, EuclideanSpace.single] at this
  have hπ_eq : ∀ κ, 0 < κ → κ < 1 → π κ =
      ENNReal.ofReal (1 / 4 - (1 / 8 : ℝ) * κ ^ 5) • cross4 κ +
      ENNReal.ofReal ((1 / 4 : ℝ) * κ ^ 5) • pair0 κ⁻¹ := fun κ h0 h1 ↦ by
    simp only [π, h0, h1, and_self, ↓reduceIte, cross4, pair0]
  have hw_nn : ∀ κ, 0 < κ → κ < 1 → 0 ≤ 1 / 4 - (1 / 8 : ℝ) * κ ^ 5 := fun κ h0 h1 ↦ by
    have : κ ^ 5 < 1 := pow_lt_one₀ h0.le h1 (by decide)
    linarith
  have hp_nn : ∀ κ, 0 < κ → 0 ≤ (1 / 4 : ℝ) * κ ^ 5 := fun κ h0 ↦ by positivity
  have hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ) := fun κ h0 ↦ by
    by_cases h1 : κ < 1
    · refine ⟨?_⟩
      rw [hπ_eq κ h0 h1]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        cross4_univ, pair0_univ]
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (hw_nn κ h0 h1), ← ENNReal.ofReal_mul (hp_nn κ h0),
        ← ENNReal.ofReal_add (by positivity [hw_nn κ h0 h1]) (by positivity [hp_nn κ h0])]
      convert ENNReal.ofReal_one; ring
    · have : π κ = Measure.dirac 0 := by simp [π, h1]
      rw [this]; infer_instance
  have hint_pi : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (κ : ℝ), 0 < κ → κ < 1 → ∀ φ : EuclideanSpace ℝ (Fin 2) → E,
      ∫ x, φ x ∂(π κ) =
        (1 / 4 - (1 / 8 : ℝ) * κ ^ 5) • (φ (EuclideanSpace.single 0 κ) +
          φ (EuclideanSpace.single 0 (-κ)) + φ (EuclideanSpace.single 1 κ) +
          φ (EuclideanSpace.single 1 (-κ))) +
        ((1 / 4 : ℝ) * κ ^ 5) • (φ (EuclideanSpace.single 0 κ⁻¹) +
          φ (EuclideanSpace.single 0 (-κ⁻¹))) := fun κ h0 h1 φ ↦ by
    rw [hπ_eq κ h0 h1, integral_add_measure
        ((integrable_cross4 κ φ).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_pair0 κ⁻¹ φ).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (hw_nn κ h0 h1), ENNReal.toReal_ofReal (hp_nn κ h0),
      integral_cross4, integral_pair0]
  have hmem4 : ∀ κ, 0 < κ → MemLp id 4 (π κ) := fun κ h0 ↦ by
    have := hprob κ h0
    by_cases h1 : κ < 1
    · refine memLp4_of_tail_zero (π κ) (M := κ⁻¹) ?_
      have hκ_le : κ ≤ κ⁻¹ := h1.le.trans ((one_le_inv₀ h0).mpr h1.le)
      have hκ_abs : |κ| ≤ κ⁻¹ := by rw [abs_of_pos h0]; exact hκ_le
      have hκi_abs : |κ⁻¹| ≤ κ⁻¹ := by rw [abs_of_pos (inv_pos.mpr h0)]
      rw [hπ_eq κ h0 h1]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        cross4_tail_zero hκ_abs, pair0_tail_zero hκi_abs, mul_zero, add_zero]
    · have : π κ = Measure.dirac 0 := by simp [π, h1]
      rw [this]; exact memLp4_of_tail_zero (Measure.dirac 0) (dirac0_tail_zero le_rfl)
  have hmem2 : ∀ κ, 0 < κ → MemLp id 2 (π κ) := fun κ h0 ↦ by
    have := hprob κ h0
    exact (hmem4 κ h0).mono_exponent (by norm_num)
  have hmean : ∀ κ, 0 < κ → ∫ x, x ∂(π κ) = 0 := fun κ h0 ↦ by
    by_cases h1 : κ < 1
    · change ∫ x, (fun x ↦ x) x ∂(π κ) = 0
      rw [hint_pi κ h0 h1 (fun x ↦ x)]
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    · have : π κ = Measure.dirac 0 := by simp [π, h1]
      rw [this, integral_dirac]
  have htail_val : ∀ κ, 0 < κ → κ < 1 →
      (π κ {x | κ < ‖x - 0‖}).toReal = (1 / 2 : ℝ) * κ ^ 5 := fun κ h0 h1 ↦ by
    have hlt : κ < |κ⁻¹| := by
      rw [abs_of_pos (inv_pos.mpr h0)]
      exact h1.trans ((one_lt_inv₀ h0).mpr h1)
    rw [hπ_eq κ h0 h1]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      cross4_tail_zero (by rw [abs_of_pos h0]), pair0_tail_two hlt, mul_zero, zero_add]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp_nn κ h0), ENNReal.toReal_ofNat]; ring
  have hconc : HasTailConcentration π 0 := by
    rw [hasTailConcentration_def]
    refine ⟨hprob, hmem2, hmean, fun κ ↦ κ, decaysFasterThan_id_rpow_four_fifths, ?_⟩
    have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0)
    rw [decaysAtLeastAs_def] at hp4
    rw [decaysFasterThan_def]
    refine ⟨hp4.1, hp4.2.1, ?_⟩
    have ht1 : Tendsto (fun κ : ℝ ↦ (1 / 2 : ℝ) * κ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (1 / 2 : ℝ)).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
    refine ht1.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with κ (h0 : 0 < κ) h01
    rw [htail_val κ h0 h01.2, abs_of_nonneg (by positivity)]
    field_simp [h0.ne']
  have hcov_entries : ∀ κ, 0 < κ → κ < 1 →
      TauCeti.covMatrix (π κ) 0 0 = (1 / 2 : ℝ) * κ ^ 2 + (1 / 2 : ℝ) * κ ^ 3 -
        (1 / 4 : ℝ) * κ ^ 7 ∧
      TauCeti.covMatrix (π κ) 1 1 = (1 / 2 : ℝ) * κ ^ 2 - (1 / 4 : ℝ) * κ ^ 7 ∧
      TauCeti.covMatrix (π κ) 0 1 = 0 ∧ TauCeti.covMatrix (π κ) 1 0 = 0 := fun κ h0 h1 ↦ by
    have := hprob κ h0
    have hzm : ∀ k : Fin 2, ∫ z : EuclideanSpace ℝ (Fin 2), z.ofLp k ∂(π κ) = 0 := fun k ↦ by
      rw [hint_pi κ h0 h1 (fun z ↦ z.ofLp k)]
      fin_cases k <;> simp [EuclideanSpace.single, smul_eq_mul]
    have hcalc : ∀ i j : Fin 2, TauCeti.covMatrix (π κ) i j =
        ∫ z : EuclideanSpace ℝ (Fin 2), z.ofLp i * z.ofLp j ∂(π κ) :=
      covMatrix_apply_of_zero_mean (π κ) (hmem2 κ h0) hzm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcalc, hint_pi κ h0 h1]; simp [EuclideanSpace.single, smul_eq_mul]
      field_simp [h0.ne']; ring
    · rw [hcalc, hint_pi κ h0 h1]; simp [EuclideanSpace.single, smul_eq_mul]; ring
    · rw [hcalc, hint_pi κ h0 h1]; simp [EuclideanSpace.single, smul_eq_mul]
    · rw [hcalc, hint_pi κ h0 h1]; simp [EuclideanSpace.single, smul_eq_mul]
  have hcov_bd : HasQuadraticCovBound π := by
    rw [hasQuadraticCovBound_def]
    refine decaysAtLeastAs_of_eventually_nonneg_le ?_
      (decaysAtLeastAs_const_mul (c := 2) (decaysAtLeastAs_pow (by decide : (2 : ℕ) ≠ 0)))
    filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with κ (h0 : 0 < κ) h01
    obtain ⟨h00, h11, h01e, h10e⟩ := hcov_entries κ h0 h01.2
    have hκ5 : κ ^ 5 < 1 := pow_lt_one₀ h0.le h01.2 (by decide)
    have hκ7_le : κ ^ 7 ≤ κ ^ 2 := by
      have : κ ^ 7 = κ ^ 5 * κ ^ 2 := by ring
      nlinarith [sq_nonneg κ]
    have hκ3_le : κ ^ 3 ≤ κ ^ 2 := by
      have : κ ^ 3 = κ * κ ^ 2 := by ring
      nlinarith [sq_nonneg κ, h01.2]
    have ha_nn : 0 ≤ TauCeti.covMatrix (π κ) 0 0 := by linarith [sq_nonneg κ, pow_nonneg h0.le 3]
    have ha_le : TauCeti.covMatrix (π κ) 0 0 ≤ κ ^ 2 := by linarith [pow_nonneg h0.le 7]
    have hb_nn : 0 ≤ TauCeti.covMatrix (π κ) 1 1 := by linarith
    have hb_le : TauCeti.covMatrix (π κ) 1 1 ≤ κ ^ 2 := by linarith [pow_nonneg h0.le 7]
    have hsq : ‖TauCeti.covMatrix (π κ)‖ ^ 2 ≤ (2 * κ ^ 2) ^ 2 := by
      rw [frobenius_norm_sq_real]
      simp only [Fin.sum_univ_two, h01e, h10e]
      nlinarith [sq_nonneg (κ ^ 2)]
    exact ⟨norm_nonneg _, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq⟩
  have hcov_lb : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
      c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ := by
    refine ⟨1 / 4, by norm_num, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with κ (h0 : 0 < κ) h01 v
    obtain ⟨h00, h11, h01e, h10e⟩ := hcov_entries κ h0 h01.2
    have hκ7_le : κ ^ 7 ≤ κ ^ 2 := by
      have : κ ^ 7 = κ ^ 5 * κ ^ 2 := by ring
      nlinarith [pow_lt_one₀ h0.le h01.2 (by decide : 5 ≠ 0), sq_nonneg κ]
    have ha_ge : (1 / 4 : ℝ) * κ ^ 2 ≤ TauCeti.covMatrix (π κ) 0 0 := by
      linarith [pow_nonneg h0.le 3]
    have hb_ge : (1 / 4 : ℝ) * κ ^ 2 ≤ TauCeti.covMatrix (π κ) 1 1 := by linarith
    have hin : ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ =
        TauCeti.covMatrix (π κ) 0 0 * v.ofLp 0 ^ 2 +
        TauCeti.covMatrix (π κ) 1 1 * v.ofLp 1 ^ 2 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01e, h10e]
      ring
    have hnv : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    rw [hin, hnv]
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have hnot_fast : ¬ DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) - 2 * variance r₂ (π κ))
      (fun κ ↦ κ ^ (2 : ℕ)) := by
    intro hfast
    have hup := (theorem1_upper_bounds G hskew hmeas hB hquad hconc hcov_bd).2.2.1
    rw [decaysAtLeastAs_def] at hup; rcases hup with ⟨_, _, C, hC, hC_bd⟩
    rw [decaysFasterThan_def] at hfast
    have hlt1 := hfast.2.2.eventually (gt_mem_nhds zero_lt_one)
    have hsmall : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Set.Ioo 0 (min 1 (1 / (16 * (C + 3)))) :=
      Ioo_mem_nhdsGT (lt_min zero_lt_one
        (one_div_pos.mpr (by linarith : (0 : ℝ) < 16 * (C + 3))))
    obtain ⟨κ, ⟨h0, hκ_sm⟩, hEf_le, hdiv_lt⟩ := (hsmall.and (hC_bd.and hlt1)).exists
    have h1 : κ < 1 := hκ_sm.trans_le (min_le_left _ _)
    have hκC : κ < 1 / (16 * (C + 3)) := hκ_sm.trans_le (min_le_right _ _)
    have := hprob κ h0
    have hr₂_eval : ∀ x, r₂ x = x.ofLp 0 + (1 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
      dsimp only [r₂]
      rw [inner_one_fin2, sub_zero, hg_in]
    have hr₂_mem : MemLp r₂ 2 (π κ) :=
      (memLp_inner_sub (hmem2 κ h0) g 0).add (memLp_quadForm_sub (hmem4 κ h0) 0 1)
    have hr₂_mean : ∫ x, r₂ x ∂(π κ) =
        (1 / 2 : ℝ) * κ ^ 2 - (1 / 4 : ℝ) * κ ^ 7 + (1 / 4 : ℝ) * κ ^ 3 := by
      simp_rw [hr₂_eval]
      rw [hint_pi κ h0 h1]
      simp [EuclideanSpace.single, abs_of_pos h0, smul_eq_mul]
      field_simp [h0.ne']; ring
    have hr₂_mean_le : (∫ x, r₂ x ∂(π κ)) ^ 2 ≤ κ ^ 4 := by
      have hκ7 : κ ^ 7 ≤ κ ^ 2 := by
        have : κ ^ 7 = κ ^ 5 * κ ^ 2 := by ring
        nlinarith [pow_lt_one₀ h0.le h1 (by decide : 5 ≠ 0), sq_nonneg κ]
      have hκ3 : κ ^ 3 ≤ κ ^ 2 := by
        have : κ ^ 3 = κ * κ ^ 2 := by ring
        nlinarith [sq_nonneg κ]
      have hm_nn : 0 ≤ ∫ x, r₂ x ∂(π κ) := by rw [hr₂_mean]; linarith [pow_nonneg h0.le 3]
      have hm_le : ∫ x, r₂ x ∂(π κ) ≤ κ ^ 2 := by rw [hr₂_mean]; linarith [pow_nonneg h0.le 7]
      nlinarith
    have hr₂_sq_ge : (1 / 16 : ℝ) * κ ≤ ∫ x, r₂ x ^ 2 ∂(π κ) := by
      simp_rw [hr₂_eval]
      rw [hint_pi κ h0 h1]
      simp only [smul_eq_mul]
      have hterm : (1 / 16 : ℝ) * κ ≤
          (1 / 4 : ℝ) * κ ^ 5 * ((EuclideanSpace.single (0 : Fin 2) κ⁻¹).ofLp 0 +
            (1 / 2 : ℝ) * ‖EuclideanSpace.single (0 : Fin 2) κ⁻¹‖ ^ 2) ^ 2 := by
        simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
          PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0)]
        have hpos_i : 0 < κ⁻¹ := inv_pos.mpr h0
        have hsq_ge : ((1 / 2 : ℝ) * (κ⁻¹) ^ 2) ^ 2 ≤ (κ⁻¹ + (1 / 2 : ℝ) * (κ⁻¹) ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (κ⁻¹)]
        have hmul := mul_le_mul_of_nonneg_left hsq_ge (hp_nn κ h0)
        have heq : (1 / 4 : ℝ) * κ ^ 5 * ((1 / 2 : ℝ) * (κ⁻¹) ^ 2) ^ 2 = (1 / 16 : ℝ) * κ := by
          field_simp [h0.ne']; ring
        linarith
      have hnn1 : 0 ≤ (1 / 4 - (1 / 8 : ℝ) * κ ^ 5) *
          (((EuclideanSpace.single (0 : Fin 2) κ).ofLp 0 +
              (1 / 2 : ℝ) * ‖EuclideanSpace.single (0 : Fin 2) κ‖ ^ 2) ^ 2 +
           ((EuclideanSpace.single (0 : Fin 2) (-κ)).ofLp 0 +
              (1 / 2 : ℝ) * ‖EuclideanSpace.single (0 : Fin 2) (-κ)‖ ^ 2) ^ 2 +
           ((EuclideanSpace.single (1 : Fin 2) κ).ofLp 0 +
              (1 / 2 : ℝ) * ‖EuclideanSpace.single (1 : Fin 2) κ‖ ^ 2) ^ 2 +
           ((EuclideanSpace.single (1 : Fin 2) (-κ)).ofLp 0 +
              (1 / 2 : ℝ) * ‖EuclideanSpace.single (1 : Fin 2) (-κ)‖ ^ 2) ^ 2) :=
        mul_nonneg (hw_nn κ h0 h1) (by positivity)
      have hnn2 : 0 ≤ (1 / 4 : ℝ) * κ ^ 5 *
          ((EuclideanSpace.single (0 : Fin 2) (-κ⁻¹)).ofLp 0 +
            (1 / 2 : ℝ) * ‖EuclideanSpace.single (0 : Fin 2) (-κ⁻¹)‖ ^ 2) ^ 2 :=
        mul_nonneg (hp_nn κ h0) (sq_nonneg _)
      linarith
    have hvar_ge : (1 / 16 : ℝ) * κ - κ ^ 4 ≤ variance r₂ (π κ) := by
      rw [variance_eq_sub hr₂_mem]; simp only [Pi.pow_apply]; linarith
    have hEf_ub : ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ) ≤ C * κ ^ 2 := by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hEf_le
      exact hEf_le
    have hκ4_le : κ ^ 4 ≤ κ ^ 2 := by
      have : κ ^ 4 = κ ^ 2 * κ ^ 2 := by ring
      nlinarith [pow_lt_one₀ h0.le h1 (by decide : 2 ≠ 0), sq_nonneg κ]
    have hdiff_lt : |(∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) - 2 * variance r₂ (π κ)| < κ ^ 2 := by
      have := (div_lt_iff₀ (pow_pos h0 2)).mp hdiv_lt; linarith
    have hgap : (C + 3) * κ < 1 / 8 := by
      have h16 := (lt_div_iff₀ (by linarith : (0 : ℝ) < 16 * (C + 3))).mp hκC
      linarith
    have hmul_gap : (C + 3) * κ ^ 2 < (1 / 8 : ℝ) * κ := by nlinarith
    have habs_ge : 2 * variance r₂ (π κ) - ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ) ≤
        |(∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
          f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) - 2 * variance r₂ (π κ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  exact ⟨hG, hskew, hmeas, hB, hquad, hg_ne, hconc, hmem4, hcov_bd, hcov_lb, hnot_fast⟩

/-- Sharpness counterexample for the global fourth-moment bound `h4_bound` in
`theorem1_upper_bounds_grad_zero`: on `EuclideanSpace ℝ (Fin 2)` with `G = ⊤`, `g = 0`, `Hxx = 1`,
`Hxy = 0`, and `f(x, y) = clamp((‖x‖² - ‖y‖²)/2, -1, 1)`, the 5-point family `π κ` placing mass
`1 - κ^(1/3)` at `0` and mass `(1/4) κ^(1/3)` at `(±κ^(5/6), 0), (0, ±κ^(5/6))` (for `0 < κ < 1`)
satisfies all hypotheses of `theorem1_upper_bounds_grad_zero` except `h4_bound`, together with
`htail4` (with `R(κ) = κ^(5/6)` and identically vanishing tail), `HasQuadraticCovBound`, and
uniform covariance nondegeneracy `Cov(π κ) = (κ²/2) I`, yet `E[f²]`, `E[‖F‖²]`, and `E[‖F_t‖²]`
all scale as `κ^(11/3)` rather than `O_≤(κ⁴)`. -/
theorem theorem1_fourth_moment_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ min 1 (max (-1) ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2))
    let π : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) := fun κ ↦
      if 0 < κ ∧ κ < 1 then
        ENNReal.ofReal (1 - κ ^ ((1 : ℝ) / 3)) • Measure.dirac 0 +
        ENNReal.ofReal ((1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3)) •
          (Measure.dirac (EuclideanSpace.single 0 (κ ^ ((5 : ℝ) / 6))) +
           Measure.dirac (EuclideanSpace.single 0 (-(κ ^ ((5 : ℝ) / 6)))) +
           Measure.dirac (EuclideanSpace.single 1 (κ ^ ((5 : ℝ) / 6))) +
           Measure.dirac (EuclideanSpace.single 1 (-(κ ^ ((5 : ℝ) / 6)))))
      else Measure.dirac 0
    G ≠ ⊥ ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (∃ B, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) ∧
      IsQuadraticallyApproximableAt f 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧
      HasTailConcentration π 0 ∧ (∀ κ, 0 < κ → MemLp id 4 (π κ)) ∧
      (∃ R : ℝ → ℝ, DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) ∧
        DecaysFasterThan (fun κ ↦ (π κ {x | R κ < ‖x - 0‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ)) ∧
        DecaysFasterThan (fun κ ↦ ∫ x in {x | R κ < ‖x - 0‖}, ‖x - 0‖ ^ 4 ∂(π κ))
          (fun κ ↦ κ ^ (4 : ℕ))) ∧
      HasQuadraticCovBound π ∧
      (∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v, c * κ ^ 2 * ‖v‖ ^ 2 ≤
        ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ) ∧
      ¬ DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      ¬ DecaysAtLeastAs (fun κ ↦ ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
        ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      ¬ DecaysAtLeastAs (fun κ ↦ ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
        (fun κ ↦ κ ^ (4 : ℕ)) := by
  intro G f π
  have hG : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hskew : IsSkewSymmetric f := isSkewSymmetric_iff.mpr fun x y ↦ by
    dsimp only [f]
    rw [show (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 =
        -((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2) by ring, clamp_neg, neg_neg]
  have hmeas : Measurable (Function.uncurry f) := by
    refine (continuous_const.min (continuous_const.max ?_)).measurable
    have hq : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 :=
      continuous_const.mul (continuous_norm.pow 2)
    exact (hq.comp continuous_fst).sub (hq.comp continuous_snd)
  have hB1 : ∀ x y, |f x y| ≤ 1 := fun x y ↦ clamp_abs_le_one _
  have hB : ∃ B, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B := ⟨1, zero_le_one, hB1⟩
  have hquad : IsQuadraticallyApproximableAt f 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    rw [isQuadraticallyApproximableAt_def]
    refine ⟨Matrix.isSymm_one, by simp, 1, 0, one_pos, le_rfl, fun x hx y hy ↦ ?_⟩
    have hx1 : ‖x‖ ^ 2 ≤ 1 := by
      have : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      nlinarith [norm_nonneg x]
    have hy1 : ‖y‖ ^ 2 ≤ 1 := by
      have : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      nlinarith [norm_nonneg y]
    have hdiff : |(1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sq_nonneg ‖x‖], by linarith [sq_nonneg ‖y‖]⟩
    have hclip : f x y = (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2 := clamp_eq_self hdiff
    rw [hclip, localQuadraticModel_def, inner_zero_left, zero_add, inner_one_fin2, inner_one_fin2,
      inner_zero_fin2]
    ring_nf; norm_num
  have hπ_eq : ∀ κ : ℝ, 0 < κ → κ < 1 → π κ =
      ENNReal.ofReal (1 - κ ^ ((1 : ℝ) / 3)) • Measure.dirac 0 +
      ENNReal.ofReal ((1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3)) • cross4 (κ ^ ((5 : ℝ) / 6)) :=
    fun κ h0 h1 ↦ by simp only [π, h0, h1, and_self, ↓reduceIte, cross4]
  have hw0_nn : ∀ κ : ℝ, 0 < κ → κ < 1 → 0 ≤ 1 - κ ^ ((1 : ℝ) / 3) := fun κ h0 h1 ↦
    sub_nonneg.mpr (Real.rpow_lt_one h0.le h1 (by norm_num)).le
  have hw4_nn : ∀ κ : ℝ, 0 < κ → 0 ≤ (1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3) := fun κ h0 ↦
    mul_nonneg (by norm_num) (Real.rpow_pos_of_pos h0 _).le
  have hprob : ∀ κ : ℝ, 0 < κ → IsProbabilityMeasure (π κ) := fun κ h0 ↦ by
    by_cases h1 : κ < 1
    · refine ⟨?_⟩
      rw [hπ_eq κ h0 h1]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one, cross4_univ]
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (hw4_nn κ h0),
        ← ENNReal.ofReal_add (hw0_nn κ h0 h1) (by positivity [hw4_nn κ h0])]
      convert ENNReal.ofReal_one; ring
    · have : π κ = Measure.dirac 0 := by simp [π, h1]
      rw [this]; infer_instance
  have hint_pi : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (κ : ℝ), 0 < κ → κ < 1 → ∀ φ : EuclideanSpace ℝ (Fin 2) → E,
      ∫ x, φ x ∂(π κ) =
        (1 - κ ^ ((1 : ℝ) / 3)) • φ 0 +
        ((1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3)) •
          (φ (EuclideanSpace.single 0 (κ ^ ((5 : ℝ) / 6))) +
           φ (EuclideanSpace.single 0 (-(κ ^ ((5 : ℝ) / 6)))) +
           φ (EuclideanSpace.single 1 (κ ^ ((5 : ℝ) / 6))) +
           φ (EuclideanSpace.single 1 (-(κ ^ ((5 : ℝ) / 6))))) := fun κ h0 h1 φ ↦ by
    rw [hπ_eq κ h0 h1, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_cross4 _ φ).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (hw0_nn κ h0 h1), ENNReal.toReal_ofReal (hw4_nn κ h0),
      integral_dirac, integral_cross4]
  have htail0 : ∀ κ : ℝ, 0 < κ → κ < 1 →
      π κ {x | κ ^ ((5 : ℝ) / 6) < ‖x - 0‖} = 0 := fun κ h0 h1 ↦ by
    have hs_pos : 0 < κ ^ ((5 : ℝ) / 6) := Real.rpow_pos_of_pos h0 _
    rw [hπ_eq κ h0 h1]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      dirac0_tail_zero hs_pos.le, cross4_tail_zero (by rw [abs_of_pos hs_pos]), mul_zero, add_zero]
  have hmem4 : ∀ κ : ℝ, 0 < κ → MemLp id 4 (π κ) := fun κ h0 ↦ by
    have := hprob κ h0
    by_cases h1 : κ < 1
    · exact memLp4_of_tail_zero (π κ) (htail0 κ h0 h1)
    · have : π κ = Measure.dirac 0 := by simp [π, h1]
      rw [this]; exact memLp4_of_tail_zero (Measure.dirac 0) (dirac0_tail_zero le_rfl)
  have hmem2 : ∀ κ : ℝ, 0 < κ → MemLp id 2 (π κ) := fun κ h0 ↦ by
    have := hprob κ h0
    exact (hmem4 κ h0).mono_exponent (by norm_num)
  have hmean : ∀ κ : ℝ, 0 < κ → ∫ x, x ∂(π κ) = 0 := fun κ h0 ↦ by
    by_cases h1 : κ < 1
    · change ∫ x, (fun x ↦ x) x ∂(π κ) = 0
      rw [hint_pi κ h0 h1 (fun x ↦ x)]
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    · have : π κ = Measure.dirac 0 := by simp [π, h1]
      rw [this, integral_dirac]
  have hR_fast : DecaysFasterThan (fun κ : ℝ ↦ κ ^ ((5 : ℝ) / 6))
      (fun κ : ℝ ↦ κ ^ ((4 : ℝ) / 5)) := decaysFasterThan_rpow_of_lt (by norm_num) (by norm_num)
  have hp_fast : DecaysFasterThan (fun κ ↦ (π κ {x | κ ^ ((5 : ℝ) / 6) < ‖x - 0‖}).toReal)
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0); rw [decaysAtLeastAs_def] at hp4
    rw [decaysFasterThan_def]
    refine ⟨hp4.1, hp4.2.1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with κ (h0 : 0 < κ) h01
    rw [htail0 κ h0 h01.2]; simp
  have htail4_fast : DecaysFasterThan (fun κ ↦ ∫ x in {x | κ ^ ((5 : ℝ) / 6) < ‖x - 0‖},
      ‖x - 0‖ ^ 4 ∂(π κ)) (fun κ ↦ κ ^ (4 : ℕ)) := by
    have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0); rw [decaysAtLeastAs_def] at hp4
    rw [decaysFasterThan_def]
    refine ⟨hp4.1, hp4.2.1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with κ (h0 : 0 < κ) h01
    rw [Measure.restrict_eq_zero.mpr (htail0 κ h0 h01.2), integral_zero_measure]; simp
  have hconc : HasTailConcentration π 0 :=
    (hasTailConcentration_def π 0).mpr ⟨hprob, hmem2, hmean, fun κ ↦ κ ^ ((5 : ℝ) / 6), hR_fast,
      hp_fast⟩
  have htail4 : ∃ R : ℝ → ℝ, DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) ∧
      DecaysFasterThan (fun κ ↦ (π κ {x | R κ < ‖x - 0‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysFasterThan (fun κ ↦ ∫ x in {x | R κ < ‖x - 0‖}, ‖x - 0‖ ^ 4 ∂(π κ))
        (fun κ ↦ κ ^ (4 : ℕ)) := ⟨fun κ ↦ κ ^ ((5 : ℝ) / 6), hR_fast, hp_fast, htail4_fast⟩
  have hcov_eq : ∀ κ : ℝ, 0 < κ → κ < 1 →
      TauCeti.covMatrix (π κ) = ((1 / 2 : ℝ) * κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun κ h0 h1 ↦ by
    have := hprob κ h0
    have hzm : ∀ k : Fin 2, ∫ z : EuclideanSpace ℝ (Fin 2), z.ofLp k ∂(π κ) = 0 := fun k ↦ by
      rw [hint_pi κ h0 h1 (fun z ↦ z.ofLp k)]
      fin_cases k <;> simp [EuclideanSpace.single, smul_eq_mul]
    have hpow2 : κ ^ ((1 : ℝ) / 3) * (κ ^ ((5 : ℝ) / 6)) ^ 2 = κ ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]; norm_num
    ext i j
    rw [covMatrix_apply_of_zero_mean (π κ) (hmem2 κ h0) hzm i j,
      hint_pi κ h0 h1 (fun z ↦ z.ofLp i * z.ofLp j)]
    fin_cases i <;> fin_cases j <;>
      simp [EuclideanSpace.single, smul_eq_mul, Matrix.smul_apply] <;> linarith [hpow2]
  have hcov_bd : HasQuadraticCovBound π := by
    rw [hasQuadraticCovBound_def]
    refine decaysAtLeastAs_congr (decaysAtLeastAs_const_mul
      (c := (1 / 2 : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖)
      (decaysAtLeastAs_pow (by decide : (2 : ℕ) ≠ 0))) ?_
    filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with κ (h0 : 0 < κ) h01
    rw [hcov_eq κ h0 h01.2, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg κ))]
    ring
  have hcov_lb : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
      c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with κ (h0 : 0 < κ) h01 v
    rw [hcov_eq κ h0 h01.2, map_smul, LinearMap.smul_apply, inner_smul_right,
      Matrix.toLpLin_apply, Matrix.one_mulVec, real_inner_self_eq_norm_sq]
  have hEf_eq : ∀ κ : ℝ, 0 < κ → κ < 1 →
      ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2), f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ) =
        (1 / 2 : ℝ) * (1 - κ ^ ((1 : ℝ) / 3)) * κ ^ ((11 : ℝ) / 3) := fun κ h0 h1 ↦ by
    have := hprob κ h0
    have hm := memLp_uncurry_of_bound (π κ) hmeas 1 hB1
    have hs_pos : 0 < κ ^ ((5 : ℝ) / 6) := Real.rpow_pos_of_pos h0 _
    have hs_lt1 : κ ^ ((5 : ℝ) / 6) < 1 := Real.rpow_lt_one h0.le h1 (by norm_num)
    have hs2_le : (1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2 ≤ 1 := by nlinarith
    have hf0s : ∀ (j : Fin 2) (ε : ℝ), |ε| = κ ^ ((5 : ℝ) / 6) →
        f 0 (EuclideanSpace.single j ε) = -((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2) ∧
        f (EuclideanSpace.single j ε) 0 = (1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2 := fun j ε hε ↦ by
      have hn : ‖EuclideanSpace.single j ε‖ = κ ^ ((5 : ℝ) / 6) := by rw [norm_single_fin2', hε]
      constructor
      · dsimp only [f]; rw [norm_zero, hn]
        exact (clamp_eq_self (by
          rw [show (1 / 2 : ℝ) * 0 ^ 2 - (1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2 =
            -((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
          exact hs2_le)).trans (by ring)
      · dsimp only [f]; rw [norm_zero, hn]
        exact (clamp_eq_self (by
          rw [show (1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2 - (1 / 2 : ℝ) * 0 ^ 2 =
            (1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2 by ring, abs_of_nonneg (by positivity)]
          exact hs2_le)).trans (by ring)
    have hfss : ∀ (j₁ j₂ : Fin 2) (ε₁ ε₂ : ℝ),
        |ε₁| = κ ^ ((5 : ℝ) / 6) → |ε₂| = κ ^ ((5 : ℝ) / 6) →
        f (EuclideanSpace.single j₁ ε₁) (EuclideanSpace.single j₂ ε₂) = 0 :=
          fun j₁ j₂ ε₁ ε₂ h₁ h₂ ↦ by
      dsimp only [f]; rw [norm_single_fin2', norm_single_fin2', h₁, h₂, sub_self]; norm_num
    have hpow11 : κ ^ ((1 : ℝ) / 3) * (κ ^ ((5 : ℝ) / 6)) ^ 4 = κ ^ ((11 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]; norm_num
    rw [integral_finTwo_eq_iter (π κ) (fun x y ↦ f x y ^ 2) hm.integrable_sq]
    simp_rw [hint_pi κ h0 h1 (fun x ↦ ∫ y, f x y ^ 2 ∂(π κ)),
      hint_pi κ h0 h1 (fun y ↦ f _ y ^ 2)]
    simp only [smul_eq_mul, hskew.self_eq_zero,
      (hf0s 0 _ (abs_of_pos hs_pos)).1, (hf0s 0 _ (abs_of_pos hs_pos)).2,
      (hf0s 0 _ (by rw [abs_neg, abs_of_pos hs_pos])).1,
      (hf0s 0 _ (by rw [abs_neg, abs_of_pos hs_pos])).2,
      (hf0s 1 _ (abs_of_pos hs_pos)).1, (hf0s 1 _ (abs_of_pos hs_pos)).2,
      (hf0s 1 _ (by rw [abs_neg, abs_of_pos hs_pos])).1,
      (hf0s 1 _ (by rw [abs_neg, abs_of_pos hs_pos])).2,
      hfss _ _ _ _ (abs_of_pos hs_pos) (abs_of_pos hs_pos),
      hfss _ _ _ _ (abs_of_pos hs_pos) (by rw [abs_neg, abs_of_pos hs_pos]),
      hfss _ _ _ _ (by rw [abs_neg, abs_of_pos hs_pos]) (abs_of_pos hs_pos),
      hfss _ _ _ _ (by rw [abs_neg, abs_of_pos hs_pos]) (by rw [abs_neg, abs_of_pos hs_pos])]
    have halg : (1 - κ ^ ((1 : ℝ) / 3)) * ((1 - κ ^ ((1 : ℝ) / 3)) * 0 ^ 2 +
        (1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3) * ((-((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2)) ^ 2 +
          (-((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2)) ^ 2 +
          (-((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2)) ^ 2 +
          (-((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2)) ^ 2)) +
        (1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3) *
          (((1 - κ ^ ((1 : ℝ) / 3)) * ((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2) ^ 2 +
            (1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3) * (0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2)) +
           ((1 - κ ^ ((1 : ℝ) / 3)) * ((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2) ^ 2 +
            (1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3) * (0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2)) +
           ((1 - κ ^ ((1 : ℝ) / 3)) * ((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2) ^ 2 +
            (1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3) * (0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2)) +
           ((1 - κ ^ ((1 : ℝ) / 3)) * ((1 / 2 : ℝ) * (κ ^ ((5 : ℝ) / 6)) ^ 2) ^ 2 +
            (1 / 4 : ℝ) * κ ^ ((1 : ℝ) / 3) * (0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2))) =
        (1 / 2 : ℝ) * (1 - κ ^ ((1 : ℝ) / 3)) *
          (κ ^ ((1 : ℝ) / 3) * (κ ^ ((5 : ℝ) / 6)) ^ 4) := by ring
    rw [halg, hpow11]
  have hnot_pair : ¬ DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) := by
    intro hle
    rw [decaysAtLeastAs_def] at hle; rcases hle with ⟨_, _, C, hC, hC_bd⟩
    let δ : ℝ := min (1 / 2 : ℝ) (1 / (4 * C + 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr (by linarith))
    have hsm : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Set.Ioo 0 (min 1 (δ ^ 3)) :=
      Ioo_mem_nhdsGT (lt_min zero_lt_one (pow_pos hδ_pos 3))
    obtain ⟨κ, ⟨h0, hκ_sm⟩, hbd⟩ := (hsm.and hC_bd).exists
    have h1 : κ < 1 := hκ_sm.trans_le (min_le_left _ _)
    have hκδ : κ < δ ^ 3 := hκ_sm.trans_le (min_le_right _ _)
    have hp_pos : 0 < κ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0 _
    have hp3 : (κ ^ ((1 : ℝ) / 3)) ^ 3 = κ := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h0.le]; norm_num
    have hp_lt_δ : κ ^ ((1 : ℝ) / 3) < δ := by
      by_contra hge; push Not at hge
      have : δ ^ 3 ≤ (κ ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ hδ_pos.le hge 3
      linarith
    have hp_half : κ ^ ((1 : ℝ) / 3) < 1 / 2 := hp_lt_δ.trans_le (min_le_left _ _)
    have hp_C : C * κ ^ ((1 : ℝ) / 3) < 1 / 4 := by
      have h1' : κ ^ ((1 : ℝ) / 3) < 1 / (4 * C + 2) := hp_lt_δ.trans_le (min_le_right _ _)
      have h2' := (lt_div_iff₀ (by linarith : (0 : ℝ) < 4 * C + 2)).mp h1'
      linarith
    have hκ4_eq : κ ^ (4 : ℕ) = κ ^ ((1 : ℝ) / 3) * κ ^ ((11 : ℝ) / 3) := by
      rw [← Real.rpow_add h0]; norm_num
    have h11_pos : 0 < κ ^ ((11 : ℝ) / 3) := Real.rpow_pos_of_pos h0 _
    rw [hEf_eq κ h0 h1, abs_of_nonneg (by positivity [hw0_nn κ h0 h1]), hκ4_eq] at hbd
    nlinarith
  have hF_eq : ∀ κ, 0 < κ →
      ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2), ‖competitiveEdgeFlow G X f‖ ^ 2
        ∂(Measure.pi fun _ ↦ π κ) =
      2 * ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2), f (p 0) (p 1) ^ 2
        ∂(Measure.pi fun _ ↦ π κ) := fun κ h0 ↦ by
    have := hprob κ h0
    rw [expected_edgeFlow_norm_sq_eq G (π κ) (memLp_uncurry_of_bound (π κ) hmeas 1 hB1)]
    have hcard : Fintype.card G.Dart = 2 := by decide
    rw [hcard]; norm_num
  have hFt_eq : ∀ κ, 0 < κ →
      ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ) =
      2 * ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2), f (p 0) (p 1) ^ 2
        ∂(Measure.pi fun _ ↦ π κ) := fun κ h0 ↦ by
    have := hprob κ h0
    have hm := memLp_uncurry_of_bound (π κ) hmeas 1 hB1
    have hcomp := (expected_edgeFlow_complete_formulas (V := Fin 2) (π κ) hskew hm).2
    have hdecomp := hhd_variance_decomposition hskew hm
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hcomp
    linarith
  have hnot_F : ¬ DecaysAtLeastAs (fun κ ↦ ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) :=
    fun hF ↦ hnot_pair (decaysAtLeastAs_congr (decaysAtLeastAs_const_mul (c := 1 / 2) hF)
      (eventually_mem_nhdsWithin.mono fun κ (h0 : 0 < κ) ↦ by dsimp only; rw [hF_eq κ h0]; ring))
  have hnot_Ft : ¬ DecaysAtLeastAs (fun κ ↦ ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) :=
    fun hFt ↦ hnot_pair (decaysAtLeastAs_congr (decaysAtLeastAs_const_mul (c := 1 / 2) hFt)
      (eventually_mem_nhdsWithin.mono fun κ (h0 : 0 < κ) ↦ by dsimp only; rw [hFt_eq κ h0]; ring))
  exact ⟨hG, hskew, hmeas, hB, hquad, hconc, hmem4, htail4, hcov_bd, hcov_lb, hnot_pair, hnot_F,
    hnot_Ft⟩

end Counterexamples

end Papers.arxiv_2402_06005

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.Defs
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Martingale.Azuma
import PaperLib.Probability.Martingale.MaximalAzuma
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Martingale.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Constructive Linear Online Learning Oracle and Boltzmann Scalar Feedback

Formalizes Algorithm 3 and Lemma 5.3 (projected OGD + Carathéodory sampling oracle for linear
losses on time-varying non-convex optimistic sets) and the Section 6.2 Boltzmann scalar feedback
model from Sridharan and Yoo, *"Online Learning with Unknown Constraints"* (`arXiv:2403.04033v1`),
under standard Lean axioms.

## Main declarations

- `ogdTrajectory`, `ogdStepSize`, `ogdDiamStepSize`, `ogdTrajectory_sum_inner_sub_le`,
  `ogdTrajectory_regret_le_of_stepSize`, `ogdTrajectory_regret_le`,
  `ogdTrajectory_sInf_regret_le`, `ogdTrajectory_diam_regret_le`
- `exists_caratheodory_finset_decomp`, `exists_caratheodory_probMeasure`, `caratheodoryMeasure`,
  `exists_finset_support_caratheodoryMeasure`, `isSupportedProbMeasure_caratheodoryMeasure`,
  `integral_id_caratheodoryMeasure`, `integral_inner_caratheodoryMeasure`
- `linearLoss`, `ogdCaratheodoryDist`, `linearConstructiveOracleDist`,
  `satisfiesOnlineLearningOracle_linearConstructiveOracle_affine`,
  `satisfiesOnlineLearningOracle_linearConstructiveOracle_sharp`,
  `satisfiesOnlineLearningOracle_linearConstructiveOracle`
- `linearConstructiveOracle_sample_deviation_prob_ge`,
  `linearConstructiveOracle_realized_regret_prob_ge`,
  `linearConstructiveOracle_realized_regret_prob_ge_azuma`,
  `linearConstructiveOracle_diam_realized_regret_prob_ge`
- `boltzmannWeight`, `boltzmannProb`, `boltzmannChoicePMF`, `boltzmannLogPartition`,
  `boltzmannNegLogLikelihood`, `convexOn_univ_boltzmannNegLogLikelihood`,
  `hasDerivAt_boltzmannLogPartition_update`, `hasDerivAt_boltzmannNegLogLikelihood_update`,
  `hasDerivAt_boltzmannLogPartition_line`
- `exists_nontrivial_ogd_caratheodory_witness`, `exists_nontrivial_boltzmann_feedback_witness`

## Source correspondence

- `sec_examples.tex` and `sec_appendix.tex`: Algorithm 3 and Lemma 5.3.
- `sec_extensions.tex` (Section 6.2): Boltzmann scalar feedback distribution, negative
  log-likelihood convexity, and log-partition derivatives.
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Convex Hull Norm Bounds and Projected OGD on Time-Varying Action Sets -/

/-- Every point of `convexHull ℝ S` inherits the norm bound of `S`. -/
theorem norm_le_of_mem_convexHull {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {D_a : ℝ} (hS : ∀ a ∈ S, ‖a‖ ≤ D_a) {x : E} (hx : x ∈ convexHull ℝ S) :
    ‖x‖ ≤ D_a := by
  have hsub : convexHull ℝ S ⊆ Metric.closedBall (0 : E) D_a :=
    convexHull_min (fun a ha ↦ by simpa [dist_zero_right] using hS a ha)
      (convex_closedBall (0 : E) D_a)
  simpa [dist_zero_right] using hsub hx

/-- `convexHull ℝ S` inherits the pairwise diameter bound of `S`. -/
theorem norm_sub_le_of_mem_convexHull {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {D_a : ℝ} (hS : ∀ a ∈ S, ∀ a' ∈ S, ‖a - a'‖ ≤ D_a) {x y : E}
    (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ S) : ‖x - y‖ ≤ D_a := by
  have h1 : ∀ b ∈ S, ‖x - b‖ ≤ D_a := fun b hb ↦ by
    have hsub : convexHull ℝ S ⊆ Metric.closedBall b D_a :=
      convexHull_min (fun a ha ↦ by simpa [dist_eq_norm] using hS a ha b hb)
        (convex_closedBall b D_a)
    simpa [dist_eq_norm] using hsub hx
  have h2 : convexHull ℝ S ⊆ Metric.closedBall x D_a :=
    convexHull_min (fun b hb ↦ by simpa [dist_eq_norm, norm_sub_rev] using h1 b hb)
      (convex_closedBall x D_a)
  simpa [dist_eq_norm, norm_sub_rev] using h2 hy

/-- Projected online gradient descent trajectory on time-varying convex hulls (Algorithm 3,
line 4). -/
noncomputable def ogdTrajectory {d : ℕ} (O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => Optimization.metricProj (convexHull ℝ (O_seq 0)) a_init
  | t + 1 =>
      Optimization.metricProj (convexHull ℝ (O_seq (t + 1)))
        (ogdTrajectory O_seq g η a_init t - η • g t)

/-- Initial iterate of `ogdTrajectory`. -/
@[simp]
theorem ogdTrajectory_zero {d : ℕ} (O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d)) :
    ogdTrajectory O_seq g η a_init 0 =
      Optimization.metricProj (convexHull ℝ (O_seq 0)) a_init := by rfl

/-- When `a_init ∈ convexHull ℝ (O_seq 0)`, `ogdTrajectory` starts directly at `a_init`. -/
theorem ogdTrajectory_zero_of_mem {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) {a_init : EuclideanSpace ℝ (Fin d)}
    (ha : a_init ∈ convexHull ℝ (O_seq 0)) :
    ogdTrajectory O_seq g η a_init 0 = a_init := by
  rw [ogdTrajectory_zero, Optimization.metricProj_eq_self ha]

/-- One-step recursion for `ogdTrajectory`. -/
@[simp]
theorem ogdTrajectory_succ {d : ℕ} (O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ogdTrajectory O_seq g η a_init (t + 1) =
      Optimization.metricProj (convexHull ℝ (O_seq (t + 1)))
        (ogdTrajectory O_seq g η a_init t - η • g t) := by rfl

/-- When `O_seq t` is nonempty and compact, `ogdTrajectory O_seq g η a_init t` lies in
`convexHull ℝ (O_seq t)`. -/
theorem ogdTrajectory_mem_convexHull {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (hne : (O_seq t).Nonempty) (hcomp : IsCompact (O_seq t)) :
    ogdTrajectory O_seq g η a_init t ∈ convexHull ℝ (O_seq t) := by
  cases t <;> exact Optimization.metricProj_mem hne.convexHull hcomp.convexHull.isClosed
    (convex_convexHull ℝ _) _

/-- Norm bound on `ogdTrajectory` when `O_seq t` is nonempty, compact, and bounded by `D_a`. -/
theorem ogdTrajectory_norm_le {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    {D_a : ℝ} (hne : (O_seq t).Nonempty) (hcomp : IsCompact (O_seq t))
    (hbdd : ∀ a ∈ O_seq t, ‖a‖ ≤ D_a) :
    ‖ogdTrajectory O_seq g η a_init t‖ ≤ D_a :=
  norm_le_of_mem_convexHull hbdd (ogdTrajectory_mem_convexHull g η a_init hne hcomp)

private lemma ogd_one_step_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x aStar g : H) (η : ℝ) (hη : η ≠ 0) :
    ⟪g, x - aStar⟫ =
      (‖x - aStar‖ ^ 2 - ‖x - η • g - aStar‖ ^ 2) / (2 * η) + (η / 2) * ‖g‖ ^ 2 := by
  have hsq := norm_sub_sq_real (x - aStar) (η • g)
  rw [show x - η • g - aStar = (x - aStar) - η • g by abel, hsq, real_inner_smul_right,
    real_inner_comm (x - aStar) g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hη]; ring

private lemma ogd_partial_telescope {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η)
    (a_init : EuclideanSpace ℝ (Fin d)) {aStar : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    (haStar : ∀ t < k, aStar ∈ O_seq t) :
    let bar_a := ogdTrajectory O_seq g η a_init
    ∑ t ∈ Finset.range k, ⟪g t, bar_a t - aStar⟫ ≤
      (‖bar_a 0 - aStar‖ ^ 2 - ‖bar_a (k - 1) - η • g (k - 1) - aStar‖ ^ 2) / (2 * η) +
        (η / 2) * ∑ t ∈ Finset.range k, ‖g t‖ ^ 2 := by
  intro bar_a
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  induction m with
  | zero =>
      simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton]
      exact (ogd_one_step_identity (bar_a 0) aStar (g 0) η hη.ne').le
  | succ n ih =>
      have hprev := ih (Nat.succ_pos n) (fun t ht ↦ haStar t (Nat.lt_succ_of_lt ht))
      simp only [Nat.add_sub_cancel] at hprev ⊢
      have hak := subset_convexHull ℝ _ (haStar (n + 1) (Nat.lt_succ_self (n + 1)))
      have hlip :=
        (Optimization.lipschitzWith_one_metricProj (convexHull ℝ (O_seq (n + 1)))).dist_le_mul
          (bar_a n - η • g n) aStar
      rw [NNReal.coe_one, one_mul, Optimization.metricProj_eq_self hak, dist_eq_norm,
        dist_eq_norm] at hlip
      have hproj_sq : ‖bar_a (n + 1) - aStar‖ ^ 2 ≤ ‖bar_a n - η • g n - aStar‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have hstep := ogd_one_step_identity (bar_a (n + 1)) aStar (g (n + 1)) η hη.ne'
      have hdiv_le : (‖bar_a 0 - aStar‖ ^ 2 - ‖bar_a n - η • g n - aStar‖ ^ 2) / (2 * η) ≤
          (‖bar_a 0 - aStar‖ ^ 2 - ‖bar_a (n + 1) - aStar‖ ^ 2) / (2 * η) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hcomb :
          (‖bar_a 0 - aStar‖ ^ 2 - ‖bar_a (n + 1) - aStar‖ ^ 2) / (2 * η) +
            (‖bar_a (n + 1) - aStar‖ ^ 2 - ‖bar_a (n + 1) - η • g (n + 1) - aStar‖ ^ 2) /
              (2 * η) =
          (‖bar_a 0 - aStar‖ ^ 2 - ‖bar_a (n + 1) - η • g (n + 1) - aStar‖ ^ 2) / (2 * η) := by
        ring
      rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1), mul_add]
      linarith

/-- General step-size deterministic projected OGD regret bound against any comparator
`aStar ∈ ⋂ t ∈ Finset.range T, O_seq t`. -/
theorem ogdTrajectory_sum_inner_sub_le {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η)
    (a_init : EuclideanSpace ℝ (Fin d)) {T : ℕ} {aStar : EuclideanSpace ℝ (Fin d)}
    (haStar : aStar ∈ ⋂ t ∈ Finset.range T, O_seq t) :
    ∑ t ∈ Finset.range T, ⟪g t, ogdTrajectory O_seq g η a_init t - aStar⟫ ≤
      ‖ogdTrajectory O_seq g η a_init 0 - aStar‖ ^ 2 / (2 * η) +
        (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]; positivity
  · have htele := ogd_partial_telescope g hη a_init hT fun t ht ↦
      Set.mem_iInter₂.mp haStar t (Finset.mem_range.mpr ht)
    have hdrop := div_le_div_of_nonneg_right
      (sub_le_self (‖ogdTrajectory O_seq g η a_init 0 - aStar‖ ^ 2)
        (sq_nonneg ‖ogdTrajectory O_seq g η a_init (T - 1) - η • g (T - 1) - aStar‖))
      (by positivity : 0 ≤ 2 * η)
    linarith

private lemma ogd_tuned_bound_of_init_dist {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    {B D_f : ℝ} (hT : 1 ≤ T) (hB : 0 < B) (hDf : 0 < D_f)
    (hbddG : ∀ t < T, ‖g t‖ ≤ D_f) {aStar : EuclideanSpace ℝ (Fin d)}
    (haStar : aStar ∈ ⋂ t ∈ Finset.range T, O_seq t)
    (hinit : ‖ogdTrajectory O_seq g (B / (D_f * Real.sqrt T)) a_init 0 - aStar‖ ≤ B) :
    ∑ t ∈ Finset.range T, ⟪g t, ogdTrajectory O_seq g (B / (D_f * Real.sqrt T)) a_init t - aStar⟫ ≤
      B * D_f * Real.sqrt T := by
  set η : ℝ := B / (D_f * Real.sqrt T)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hg_sq : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * D_f ^ 2 := by
    calc ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ ∑ _ ∈ Finset.range T, D_f ^ 2 :=
          Finset.sum_le_sum fun t ht ↦
            pow_le_pow_left₀ (norm_nonneg _) (hbddG t (Finset.mem_range.mp ht)) 2
      _ = (T : ℝ) * D_f ^ 2 := by simp
  have hbase := ogdTrajectory_sum_inner_sub_le g (by positivity : 0 < η) a_init haStar
  have h1 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hinit 2)
    (by positivity : 0 ≤ 2 * η)
  have h2 := mul_le_mul_of_nonneg_left hg_sq (by positivity : 0 ≤ η / 2)
  have hcalc : B ^ 2 / (2 * η) + (η / 2) * ((T : ℝ) * D_f ^ 2) = B * D_f * Real.sqrt T := by
    dsimp only [η]
    have hmul : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    calc
      B ^ 2 / (2 * (B / (D_f * Real.sqrt T))) +
          (B / (D_f * Real.sqrt T) / 2) * ((T : ℝ) * D_f ^ 2)
        = (B * D_f * Real.sqrt T) / 2 +
            (B * D_f * (Real.sqrt T * Real.sqrt T) / (2 * Real.sqrt T)) := by
          rw [hmul]; field_simp [hB.ne', hDf.ne', hsqrt_pos.ne']
      _ = B * D_f * Real.sqrt T := by field_simp [hsqrt_pos.ne']; ring
  linarith

/-- Tuned step size `2 * D_a / (D_f * √T)` for projected OGD under norm-radius bound `D_a`,
defaulting to `1` on degenerate parameters. -/
noncomputable def ogdStepSize (D_a D_f : ℝ) (T : ℕ) : ℝ :=
  if 0 < D_a ∧ 0 < D_f ∧ 0 < T then 2 * D_a / (D_f * Real.sqrt T) else 1

/-- On positive parameters, `ogdStepSize` equals `2 * D_a / (D_f * Real.sqrt T)`. -/
theorem ogdStepSize_of_pos {D_a D_f : ℝ} {T : ℕ} (hDa : 0 < D_a) (hDf : 0 < D_f) (hT : 1 ≤ T) :
    ogdStepSize D_a D_f T = 2 * D_a / (D_f * Real.sqrt T) := by
  rw [ogdStepSize, ite_eq_left ⟨hDa, hDf, Nat.pos_of_ne_zero (by omega)⟩]

/-- `ogdStepSize` is strictly positive for all inputs. -/
theorem ogdStepSize_pos (D_a D_f : ℝ) (T : ℕ) : 0 < ogdStepSize D_a D_f T := by
  rw [ogdStepSize]; split_ifs with h
  · obtain ⟨_, _, hT⟩ := h; have : (0 : ℝ) < T := Nat.cast_pos.mpr hT; positivity
  · exact one_pos

/-- Tuned step size `D_a / (D_f * √T)` for projected OGD under pairwise diameter bound `D_a`,
defaulting to `1` on degenerate parameters. -/
noncomputable def ogdDiamStepSize (D_a D_f : ℝ) (T : ℕ) : ℝ :=
  if 0 < D_a ∧ 0 < D_f ∧ 0 < T then D_a / (D_f * Real.sqrt T) else 1

/-- On positive parameters, `ogdDiamStepSize` equals `D_a / (D_f * Real.sqrt T)`. -/
theorem ogdDiamStepSize_of_pos {D_a D_f : ℝ} {T : ℕ} (hDa : 0 < D_a) (hDf : 0 < D_f)
    (hT : 1 ≤ T) : ogdDiamStepSize D_a D_f T = D_a / (D_f * Real.sqrt T) := by
  rw [ogdDiamStepSize, ite_eq_left ⟨hDa, hDf, Nat.pos_of_ne_zero (by omega)⟩]

/-- `ogdDiamStepSize` is strictly positive for all inputs. -/
theorem ogdDiamStepSize_pos (D_a D_f : ℝ) (T : ℕ) : 0 < ogdDiamStepSize D_a D_f T := by
  rw [ogdDiamStepSize]; split_ifs with h
  · obtain ⟨_, _, hT⟩ := h; have : (0 : ℝ) < T := Nat.cast_pos.mpr hT; positivity
  · exact one_pos

/-- **Deterministic OGD bound (`eq:ap:ocoalg2`, explicit step size)** against any comparator in
`⋂ t ∈ Finset.range T, O_seq t`. -/
theorem ogdTrajectory_regret_le_of_stepSize {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    {D_a D_f : ℝ} (hT : 1 ≤ T) (hDa : 0 < D_a) (hDf : 0 < D_f) (hcomp0 : IsCompact (O_seq 0))
    (hbddA : ∀ a ∈ O_seq 0, ‖a‖ ≤ D_a) (hbddG : ∀ t < T, ‖g t‖ ≤ D_f)
    {aStar : EuclideanSpace ℝ (Fin d)} (haStar : aStar ∈ ⋂ t ∈ Finset.range T, O_seq t) :
    let η := 2 * D_a / (D_f * Real.sqrt T)
    ∑ t ∈ Finset.range T, ⟪g t, ogdTrajectory O_seq g η a_init t - aStar⟫ ≤
      2 * D_a * D_f * Real.sqrt T := by
  have ha0 : aStar ∈ O_seq 0 := Set.mem_iInter₂.mp haStar 0 (Finset.mem_range.mpr (by omega))
  refine ogd_tuned_bound_of_init_dist g a_init hT (by positivity) hDf hbddG haStar ?_
  exact (norm_sub_le _ _).trans (by
    linarith [ogdTrajectory_norm_le g (2 * D_a / (D_f * Real.sqrt T)) a_init ⟨aStar, ha0⟩ hcomp0
      hbddA, hbddA aStar ha0])

/-- **Deterministic OGD bound (`eq:ap:ocoalg2`, totalized `ogdStepSize`)** for all `T : ℕ`,
`0 ≤ D_a`, and `0 ≤ D_f`. -/
theorem ogdTrajectory_regret_le {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f) (hcomp : ∀ t < T, IsCompact (O_seq t))
    (hbddA : ∀ t < T, ∀ a ∈ O_seq t, ‖a‖ ≤ D_a) (hbddG : ∀ t < T, ‖g t‖ ≤ D_f)
    {aStar : EuclideanSpace ℝ (Fin d)} (haStar : aStar ∈ ⋂ t ∈ Finset.range T, O_seq t) :
    ∑ t ∈ Finset.range T,
        ⟪g t, ogdTrajectory O_seq g (ogdStepSize D_a D_f T) a_init t - aStar⟫ ≤
      2 * D_a * D_f * Real.sqrt T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT; · simp
  rcases hDa.eq_or_lt with rfl | hDa_pos
  · simp only [mul_zero, zero_mul]
    refine Finset.sum_nonpos fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    have hat : aStar ∈ O_seq t := Set.mem_iInter₂.mp haStar t ht
    have hb0 : ogdTrajectory O_seq g (ogdStepSize 0 D_f T) a_init t = 0 :=
      norm_le_zero_iff.mp (ogdTrajectory_norm_le g _ a_init ⟨aStar, hat⟩ (hcomp t ht')
        (hbddA t ht'))
    have ha0 : aStar = 0 := norm_le_zero_iff.mp (hbddA t ht' aStar hat)
    simp [hb0, ha0]
  rcases hDf.eq_or_lt with rfl | hDf_pos
  · simp only [mul_zero, zero_mul]
    exact Finset.sum_nonpos fun t ht ↦ by
      simp [norm_le_zero_iff.mp (hbddG t (Finset.mem_range.mp ht))]
  rw [ogdStepSize_of_pos hDa_pos hDf_pos hT]
  exact ogdTrajectory_regret_le_of_stepSize g a_init hT hDa_pos hDf_pos (hcomp 0 hT) (hbddA 0 hT)
    hbddG haStar

/-- Infimum comparator form of the deterministic OGD regret bound (`eq:ap:ocoalg2`). -/
theorem ogdTrajectory_sInf_regret_le {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f) (hcomp : ∀ t < T, IsCompact (O_seq t))
    (hbddA : ∀ t < T, ∀ a ∈ O_seq t, ‖a‖ ≤ D_a) (hbddG : ∀ t < T, ‖g t‖ ≤ D_f)
    (hne : (⋂ t ∈ Finset.range T, O_seq t).Nonempty) :
    (∑ t ∈ Finset.range T, ⟪g t, ogdTrajectory O_seq g (ogdStepSize D_a D_f T) a_init t⟫) -
        sInf ((fun a ↦ ∑ t ∈ Finset.range T, ⟪g t, a⟫) '' (⋂ t ∈ Finset.range T, O_seq t)) ≤
      2 * D_a * D_f * Real.sqrt T := by
  let bar_a := ogdTrajectory O_seq g (ogdStepSize D_a D_f T) a_init
  suffices h : (∑ t ∈ Finset.range T, ⟪g t, bar_a t⟫) - 2 * D_a * D_f * Real.sqrt T ≤
      sInf ((fun a ↦ ∑ t ∈ Finset.range T, ⟪g t, a⟫) '' (⋂ t ∈ Finset.range T, O_seq t)) by
    linarith
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨aStar, haStar, rfl⟩
  have hreg := ogdTrajectory_regret_le g a_init hDa hDf hcomp hbddA hbddG haStar
  simp_rw [inner_sub_right, Finset.sum_sub_distrib] at hreg; linarith

/-- **Deterministic OGD bound under pairwise diameter `D_a`**: with `ogdDiamStepSize D_a D_f T`,
hindsight regret is at most `D_a * D_f * Real.sqrt T`. -/
theorem ogdTrajectory_diam_regret_le {d : ℕ} {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f) (hcomp : ∀ t < T, IsCompact (O_seq t))
    (hdiam : ∀ t < T, ∀ a ∈ O_seq t, ∀ a' ∈ O_seq t, ‖a - a'‖ ≤ D_a)
    (hbddG : ∀ t < T, ‖g t‖ ≤ D_f)
    {aStar : EuclideanSpace ℝ (Fin d)} (haStar : aStar ∈ ⋂ t ∈ Finset.range T, O_seq t) :
    ∑ t ∈ Finset.range T,
        ⟪g t, ogdTrajectory O_seq g (ogdDiamStepSize D_a D_f T) a_init t - aStar⟫ ≤
      D_a * D_f * Real.sqrt T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT; · simp
  rcases hDa.eq_or_lt with rfl | hDa_pos
  · simp only [zero_mul]
    refine Finset.sum_nonpos fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    have hat : aStar ∈ O_seq t := Set.mem_iInter₂.mp haStar t ht
    have hd0 : ogdTrajectory O_seq g (ogdDiamStepSize 0 D_f T) a_init t - aStar = 0 :=
      norm_le_zero_iff.mp (norm_sub_le_of_mem_convexHull (hdiam t ht')
        (ogdTrajectory_mem_convexHull g _ a_init ⟨aStar, hat⟩ (hcomp t ht'))
        (subset_convexHull ℝ _ hat))
    rw [hd0, inner_zero_right]
  rcases hDf.eq_or_lt with rfl | hDf_pos
  · simp only [mul_zero, zero_mul]
    exact Finset.sum_nonpos fun t ht ↦ by
      simp [norm_le_zero_iff.mp (hbddG t (Finset.mem_range.mp ht))]
  rw [ogdDiamStepSize_of_pos hDa_pos hDf_pos hT]
  have ha0 : aStar ∈ O_seq 0 := Set.mem_iInter₂.mp haStar 0 (Finset.mem_range.mpr hT)
  refine ogd_tuned_bound_of_init_dist g a_init hT hDa_pos hDf_pos hbddG haStar ?_
  exact norm_sub_le_of_mem_convexHull (hdiam 0 hT)
    (ogdTrajectory_mem_convexHull g _ a_init ⟨aStar, ha0⟩ (hcomp 0 hT))
    (subset_convexHull ℝ _ ha0)

/-! ### Carathéodory Finite-Support Probability Distributions -/

/-- **Carathéodory convex-combination decomposition** on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_caratheodory_finset_decomp {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ S) :
    ∃ (F_supp : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
      (F_supp : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧ F_supp.card ≤ d + 1 ∧
      (∀ v ∈ F_supp, 0 ≤ w v) ∧ ∑ v ∈ F_supp, w v = 1 ∧ ∑ v ∈ F_supp, w v • v = x := by
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, htS, ht_aff, hxt⟩ := hx
  have hcard : t.card ≤ d + 1 := by
    rw [← Fintype.card_coe]
    refine (ht_aff.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)).trans_eq ?_
    rw [finrank_euclideanSpace_fin]
  rw [Finset.convexHull_eq, Set.mem_ofPred_eq] at hxt
  obtain ⟨w, hw_nn, hw_sum, hw_cm⟩ := hxt
  rw [t.centerMass_eq_of_sum_1 id hw_sum] at hw_cm
  exact ⟨t, w, htS, hcard, hw_nn, hw_sum, hw_cm⟩

private lemma finset_dirac_apply {X : Type*} [MeasurableSpace X] (F_supp : Finset X)
    (w : X → ℝ) (A : Set X) :
    (∑ v ∈ F_supp, ENNReal.ofReal (w v) • Measure.dirac v) A =
      ∑ v ∈ F_supp, ENNReal.ofReal (w v) * Measure.dirac v A := by
  classical
  induction F_supp using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu, FunLike.coe_add, Pi.add_apply,
        smul_apply, smul_eq_mul, ih]

private lemma isProbabilityMeasure_finset_dirac {X : Type*} [MeasurableSpace X]
    {F_supp : Finset X} {w : X → ℝ} (hw_nn : ∀ v ∈ F_supp, 0 ≤ w v)
    (hw_sum : ∑ v ∈ F_supp, w v = 1) :
    IsProbabilityMeasure (∑ v ∈ F_supp, ENNReal.ofReal (w v) • Measure.dirac v) := by
  refine ⟨?_⟩
  rw [finset_dirac_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw_nn, hw_sum, ENNReal.ofReal_one]

private lemma finset_dirac_compl_eq_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (F_supp : Finset X) (w : X → ℝ) :
    (∑ v ∈ F_supp, ENNReal.ofReal (w v) • Measure.dirac v) (F_supp : Set X)ᶜ = 0 := by
  have hm : MeasurableSet (F_supp : Set X)ᶜ := F_supp.measurableSet.compl
  rw [finset_dirac_apply]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  rw [Measure.dirac_apply' v hm, Set.indicator_of_notMem (by simp [hv]), mul_zero]

private lemma integrable_finset_dirac {X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] (F_supp : Finset X) (w : X → ℝ)
    (f : X → E) :
    Integrable f (∑ v ∈ F_supp, ENNReal.ofReal (w v) • Measure.dirac v) := by
  classical
  induction F_supp using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
      rw [Finset.sum_insert hu]
      exact Integrable.add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) ih

private lemma integral_finset_dirac {X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F_supp : Finset X) {w : X → ℝ} (hw_nn : ∀ v ∈ F_supp, 0 ≤ w v) (f : X → E) :
    ∫ a, f a ∂(∑ v ∈ F_supp, ENNReal.ofReal (w v) • Measure.dirac v) =
      ∑ v ∈ F_supp, w v • f v := by
  rw [integral_finsetSum_measure
    (fun v _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nn v hv)]

/-- **Existential Carathéodory probability measure**: for any `x ∈ convexHull ℝ S`, produces a
finite support `F_supp ⊆ S` (`card ≤ d + 1`) and probability measure `μ` with Bochner mean `x`. -/
theorem exists_caratheodory_probMeasure {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ S) :
    ∃ (F_supp : Finset (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d))),
      (F_supp : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧ F_supp.card ≤ d + 1 ∧
      IsSupportedProbMeasure μ S ∧ μ (F_supp : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 ∧
      ∫ a, a ∂μ = x := by
  obtain ⟨F_supp, w, hFS, hcard, hw_nn, hw_sum, hw_bary⟩ := exists_caratheodory_finset_decomp hx
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ∑ v ∈ F_supp, ENNReal.ofReal (w v) • Measure.dirac v
  have hcompl := finset_dirac_compl_eq_zero F_supp w
  refine ⟨F_supp, μ, hFS, hcard, isSupportedProbMeasure_iff.mpr
    ⟨isProbabilityMeasure_finset_dirac hw_nn hw_sum,
      measure_mono_null (Set.compl_subset_compl.mpr hFS) hcompl⟩, hcompl, ?_⟩
  rw [integral_finset_dirac F_supp hw_nn (fun a ↦ a), hw_bary]

/-- Canonical Carathéodory probability distribution on `S` representing `x` (`Measure.dirac x`
when `x ∉ convexHull ℝ S`). -/
noncomputable def caratheodoryMeasure {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  @dite (Measure (EuclideanSpace ℝ (Fin d))) (x ∈ convexHull ℝ S) (Classical.propDecidable _)
    (fun hx ↦
      let F_supp := Classical.choose (exists_caratheodory_finset_decomp hx)
      let w := Classical.choose (Classical.choose_spec (exists_caratheodory_finset_decomp hx))
      ∑ v ∈ F_supp, ENNReal.ofReal (w v) • Measure.dirac v)
    (fun _ ↦ Measure.dirac x)

/-- `caratheodoryMeasure S x` is always a probability measure. -/
instance instIsProbabilityMeasureCaratheodoryMeasure {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (caratheodoryMeasure S x) := by
  by_cases hx : x ∈ convexHull ℝ S
  · rw [caratheodoryMeasure, dite_eq_left hx]
    have hspec := Classical.choose_spec (Classical.choose_spec
      (exists_caratheodory_finset_decomp hx))
    exact isProbabilityMeasure_finset_dirac hspec.2.2.1 hspec.2.2.2.1
  · rw [caratheodoryMeasure, dite_eq_right hx]; infer_instance

/-- Finite `(d + 1)`-point support guarantee for `caratheodoryMeasure S x`. -/
theorem exists_finset_support_caratheodoryMeasure {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ S) :
    ∃ F_supp : Finset (EuclideanSpace ℝ (Fin d)),
      (F_supp : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧ F_supp.card ≤ d + 1 ∧
      caratheodoryMeasure S x (F_supp : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_caratheodory_finset_decomp hx))
  refine ⟨Classical.choose (exists_caratheodory_finset_decomp hx), hspec.1, hspec.2.1, ?_⟩
  rw [caratheodoryMeasure, dite_eq_left hx]; exact finset_dirac_compl_eq_zero _ _

/-- When `x ∈ convexHull ℝ S`, `caratheodoryMeasure S x` is supported on `S`. -/
theorem isSupportedProbMeasure_caratheodoryMeasure {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ S) :
    IsSupportedProbMeasure (caratheodoryMeasure S x) S := by
  obtain ⟨F_supp, hFS, _, hcompl⟩ := exists_finset_support_caratheodoryMeasure hx
  exact isSupportedProbMeasure_iff.mpr
    ⟨inferInstance, measure_mono_null (Set.compl_subset_compl.mpr hFS) hcompl⟩

/-- Every function is Bochner integrable under `caratheodoryMeasure S x`. -/
theorem integrable_caratheodoryMeasure {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (S : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → E) :
    Integrable f (caratheodoryMeasure S x) := by
  by_cases hx : x ∈ convexHull ℝ S
  · rw [caratheodoryMeasure, dite_eq_left hx]; exact integrable_finset_dirac _ _ f
  · rw [caratheodoryMeasure, dite_eq_right hx]; exact integrable_dirac (by simp)

/-- Bochner expectation of `id` under `caratheodoryMeasure S x` equals `x`. -/
@[simp]
theorem integral_id_caratheodoryMeasure {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ a, a ∂(caratheodoryMeasure S x) = x := by
  by_cases hx : x ∈ convexHull ℝ S
  · rw [caratheodoryMeasure, dite_eq_left hx]
    have hspec := Classical.choose_spec (Classical.choose_spec
      (exists_caratheodory_finset_decomp hx))
    rw [integral_finset_dirac _ hspec.2.2.1 (fun a ↦ a), hspec.2.2.2.2]
  · rw [caratheodoryMeasure, dite_eq_right hx]; simp

/-- Expected inner product `∫ a, ⟪g, a⟫ ∂(caratheodoryMeasure S x)` equals `⟪g, x⟫`. -/
@[simp]
theorem integral_inner_caratheodoryMeasure {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x g : EuclideanSpace ℝ (Fin d)) :
    ∫ a, ⟪g, a⟫ ∂(caratheodoryMeasure S x) = ⟪g, x⟫ := by
  by_cases hx : x ∈ convexHull ℝ S
  · rw [caratheodoryMeasure, dite_eq_left hx]
    have hspec := Classical.choose_spec (Classical.choose_spec
      (exists_caratheodory_finset_decomp hx))
    rw [integral_finset_dirac _ hspec.2.2.1 (fun a ↦ ⟪g, a⟫)]
    have hsum :
        ∑ v ∈ Classical.choose (exists_caratheodory_finset_decomp hx),
            Classical.choose (Classical.choose_spec (exists_caratheodory_finset_decomp hx)) v •
              ⟪g, v⟫ =
          ⟪g, ∑ v ∈ Classical.choose (exists_caratheodory_finset_decomp hx),
            Classical.choose (Classical.choose_spec (exists_caratheodory_finset_decomp hx)) v •
              v⟫ := by
      rw [inner_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [real_inner_smul_right, smul_eq_mul]
    rw [hsum, hspec.2.2.2.2]
  · rw [caratheodoryMeasure, dite_eq_right hx]; simp

/-- Expected affine functional `∫ a, (⟪g, a⟫ + c) ∂(caratheodoryMeasure S x) = ⟪g, x⟫ + c`. -/
theorem integral_inner_add_const_caratheodoryMeasure {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x g : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ∫ a, (⟪g, a⟫ + c) ∂(caratheodoryMeasure S x) = ⟪g, x⟫ + c := by
  rw [integral_add (integrable_caratheodoryMeasure S x (fun a ↦ ⟪g, a⟫)) (integrable_const c),
    integral_inner_caratheodoryMeasure, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]

/-! ### Algorithm 3 Distribution Sequence and Both Forms of Lemma 5.3 -/

/-- Canonical linear loss `ℓ(a, x, g) = ⟪g, a⟫` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linearLoss (d : ℕ) (X : Type*) :
    EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun a _ g ↦ ⟪g, a⟫

/-- Pointwise evaluation of `linearLoss`. -/
@[simp]
theorem linearLoss_apply {d : ℕ} {X : Type*} (a : EuclideanSpace ℝ (Fin d)) (x : X)
    (g : EuclideanSpace ℝ (Fin d)) :
    linearLoss d X a x g = ⟪g, a⟫ := by rfl

/-- Deterministic Algorithm 3 distribution sequence on `O_seq t`. -/
noncomputable def ogdCaratheodoryDist {d : ℕ} (O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  caratheodoryMeasure (O_seq t) (ogdTrajectory O_seq g η a_init t)

/-- `ogdCaratheodoryDist` is always a probability measure. -/
instance instIsProbabilityMeasureOgdCaratheodoryDist {d : ℕ}
    (O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))) (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    IsProbabilityMeasure (ogdCaratheodoryDist O_seq g η a_init t) := by
  unfold ogdCaratheodoryDist; infer_instance

/-- When `O_seq t` is nonempty and compact, `ogdCaratheodoryDist` is supported on `O_seq t`. -/
theorem isSupportedProbMeasure_ogdCaratheodoryDist {d : ℕ}
    {O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))} (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) {t : ℕ} (hne : (O_seq t).Nonempty)
    (hcomp : IsCompact (O_seq t)) :
    IsSupportedProbMeasure (ogdCaratheodoryDist O_seq g η a_init t) (O_seq t) :=
  isSupportedProbMeasure_caratheodoryMeasure (ogdTrajectory_mem_convexHull g η a_init hne hcomp)

/-- Expected action under `ogdCaratheodoryDist` equals `ogdTrajectory`. -/
@[simp]
theorem integral_id_ogdCaratheodoryDist {d : ℕ} (O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ a, a ∂(ogdCaratheodoryDist O_seq g η a_init t) = ogdTrajectory O_seq g η a_init t :=
  integral_id_caratheodoryMeasure _ _

/-- Expected inner product under `ogdCaratheodoryDist` equals `⟪v, ogdTrajectory ... t⟫`. -/
@[simp]
theorem integral_inner_ogdCaratheodoryDist {d : ℕ} (O_seq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ a, ⟪v, a⟫ ∂(ogdCaratheodoryDist O_seq g η a_init t) =
      ⟪v, ogdTrajectory O_seq g η a_init t⟫ :=
  integral_inner_caratheodoryMeasure _ _ _

/-- Sample-path Algorithm 3 distribution sequence. -/
noncomputable def linearConstructiveOracleDist {Ω : Type*} {d : ℕ}
    (O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ogdCaratheodoryDist (fun s ↦ O_seq s ω) (fun s ↦ g s ω) η a_init t

/-- Definitional expansion of `linearConstructiveOracleDist`. -/
theorem linearConstructiveOracleDist_def {Ω : Type*} {d : ℕ}
    (O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (η : ℝ) (a_init : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    linearConstructiveOracleDist O_seq g η a_init t ω =
      ogdCaratheodoryDist (fun s ↦ O_seq s ω) (fun s ↦ g s ω) η a_init t := by
  unfold linearConstructiveOracleDist; rfl

private lemma three_fifths_lt_log_two : (3 / 5 : ℝ) < Real.log 2 := by
  have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 5 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul; linarith
  have hpow := pow_le_pow_left₀ hexp_pos.le h2 3
  rw [← Real.exp_nat_mul, show (3 : ℕ) * (1 / 5 : ℝ) = 3 / 5 by norm_num] at hpow
  have hlog := Real.log_lt_log (Real.exp_pos (3 / 5 : ℝ))
    (lt_of_le_of_lt hpow (by norm_num : (5 / 4 : ℝ) ^ 3 < 2))
  rwa [Real.log_exp] at hlog

private lemma two_add_sqrt_two_mul_log_le {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    2 + Real.sqrt (2 * Real.log (2 / δ)) ≤ 4 * Real.sqrt (Real.log (2 / δ)) := by
  have h2lt : (2 : ℝ) < 2 / δ := by rw [lt_div_iff₀ hδ.1]; linarith [hδ.2]
  have hlog_gt : (3 / 5 : ℝ) < Real.log (2 / δ) :=
    three_fifths_lt_log_two.trans (Real.log_lt_log two_pos h2lt)
  have hsqrt2_le : Real.sqrt 2 ≤ 17 / 12 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hdiff_ge : (31 / 12 : ℝ) ≤ 4 - Real.sqrt 2 := by linarith
  have hprod_nn : 0 ≤ (4 - Real.sqrt 2) * Real.sqrt (Real.log (2 / δ)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hsq_ge : (2 : ℝ) ^ 2 ≤ ((4 - Real.sqrt 2) * Real.sqrt (Real.log (2 / δ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 31 / 12) hdiff_ge 2]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith [hprod_nn]

private lemma two_le_four_mul_sqrt_log_two_div {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    2 ≤ 4 * Real.sqrt (Real.log (2 / δ)) := by
  linarith [two_add_sqrt_two_mul_log_le hδ, Real.sqrt_nonneg (2 * Real.log (2 / δ))]

/-- **Lemma 5.3 — Form (a), sharp deterministic rate (`2 D_f D_a √T`)** for affine-in-action
losses `ℓ a x' y' = ⟪grad x' y', a⟫ + offset x' y'`. -/
theorem satisfiesOnlineLearningOracle_linearConstructiveOracle_affine {Ω X Y : Type*}
    {mΩ : MeasurableSpace Ω} {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → X → Y → ℝ}
    (grad : X → Y → EuclideanSpace ℝ (Fin d)) (offset : X → Y → ℝ)
    (hℓ : ∀ a x' y', ℓ a x' y' = ⟪grad x' y', a⟫ + offset x' y')
    (T : ℕ) (δ : ℝ) (O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)))
    (x : ℕ → Ω → X) (y : ℕ → Ω → Y) (a_init : EuclideanSpace ℝ (Fin d))
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f)
    (hne_step : ∀ t < T, ∀ ω, (O_seq t ω).Nonempty)
    (hcomp : ∀ t < T, ∀ ω, IsCompact (O_seq t ω))
    (hbddA : ∀ t < T, ∀ ω, ∀ a ∈ O_seq t ω, ‖a‖ ≤ D_a)
    (hbddG : ∀ t < T, ∀ ω, ‖grad (x t ω) (y t ω)‖ ≤ D_f)
    (hinter_prob : 1 - δ ≤ P.real {ω | (⋂ t ∈ Finset.range T, O_seq t ω).Nonempty}) :
    SatisfiesOnlineLearningOracle P ℓ T δ O_seq x y
      (linearConstructiveOracleDist O_seq (fun t ω ↦ grad (x t ω) (y t ω))
        (ogdStepSize D_a D_f T) a_init)
      (2 * D_f * D_a * Real.sqrt T) := by
  let g : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ grad (x t ω) (y t ω)
  let η : ℝ := ogdStepSize D_a D_f T
  rw [satisfiesOnlineLearningOracle_iff]
  refine ⟨fun t ht ω ↦ isSupportedProbMeasure_ogdCaratheodoryDist (fun s ↦ g s ω) η a_init
    (hne_step t ht ω) (hcomp t ht ω), hinter_prob.trans (measureReal_mono fun ω hω_ne ↦ ?_)⟩
  simp only [Set.mem_ofPred_eq] at hω_ne ⊢
  let bar_a := ogdTrajectory (fun s ↦ O_seq s ω) (fun s ↦ g s ω) η a_init
  have hint_eq : ∀ t ∈ Finset.range T,
      ∫ a, ℓ a (x t ω) (y t ω) ∂(linearConstructiveOracleDist O_seq g η a_init t ω) =
        ⟪g t ω, bar_a t⟫ + offset (x t ω) (y t ω) := fun t _ ↦ by
    simp only [hℓ, linearConstructiveOracleDist, ogdCaratheodoryDist,
      integral_inner_add_const_caratheodoryMeasure]
    rfl
  rw [Finset.sum_congr rfl hint_eq]
  suffices h : (∑ t ∈ Finset.range T, (⟪g t ω, bar_a t⟫ + offset (x t ω) (y t ω))) -
      2 * D_f * D_a * Real.sqrt T ≤
      sInf ((fun a ↦ ∑ t ∈ Finset.range T, ℓ a (x t ω) (y t ω)) ''
        (⋂ t ∈ Finset.range T, O_seq t ω)) by linarith
  refine le_csInf (hω_ne.image _) ?_
  rintro _ ⟨aStar, haStar, rfl⟩
  have hreg := ogdTrajectory_regret_le (fun s ↦ g s ω) a_init hDa hDf (fun t ht ↦ hcomp t ht ω)
    (fun t ht ↦ hbddA t ht ω) (fun t ht ↦ hbddG t ht ω) haStar
  have hdiff : (∑ t ∈ Finset.range T, (⟪g t ω, bar_a t⟫ + offset (x t ω) (y t ω))) -
      (∑ t ∈ Finset.range T, ℓ aStar (x t ω) (y t ω)) =
      ∑ t ∈ Finset.range T, ⟪g t ω, bar_a t - aStar⟫ := by
    simp_rw [hℓ, ← Finset.sum_sub_distrib, inner_sub_right]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [show 2 * D_a * D_f * Real.sqrt T = 2 * D_f * D_a * Real.sqrt T by ring]

/-- **Lemma 5.3 — Form (a), sharp linear-loss oracle guarantee (`2 D_f D_a √T`)**. -/
theorem satisfiesOnlineLearningOracle_linearConstructiveOracle_sharp {Ω X : Type*}
    {mΩ : MeasurableSpace Ω} {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)))
    (x : ℕ → Ω → X) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d))
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f)
    (hcomp : ∀ t < T, ∀ ω, IsCompact (O_seq t ω))
    (hbddA : ∀ t < T, ∀ ω, ∀ a ∈ O_seq t ω, ‖a‖ ≤ D_a)
    (hbddG : ∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_f)
    (hne : ∀ ω, (⋂ t ∈ Finset.range T, O_seq t ω).Nonempty) :
    SatisfiesOnlineLearningOracle P (linearLoss d X) T δ O_seq x g
      (linearConstructiveOracleDist O_seq g (ogdStepSize D_a D_f T) a_init)
      (2 * D_f * D_a * Real.sqrt T) := by
  refine satisfiesOnlineLearningOracle_linearConstructiveOracle_affine P (fun _ y ↦ y)
    (fun _ _ ↦ 0) (fun a _ y ↦ by simp) T δ O_seq x g a_init hDa hDf
    (fun t ht ω ↦ let ⟨a, ha⟩ := hne ω; ⟨a, Set.mem_iInter₂.mp ha t (Finset.mem_range.mpr ht)⟩)
    hcomp hbddA hbddG ?_
  have huniv : {ω | (⋂ t ∈ Finset.range T, O_seq t ω).Nonempty} = Set.univ :=
    Set.eq_univ_of_forall hne
  rw [huniv, probReal_univ]; linarith

/-- **Lemma 5.3 — Form (a)**: for `δ ∈ (0, 1)`,
Algorithm 3 satisfies `SatisfiesOnlineLearningOracle` for linear losses with
`regOL = 4 * D_f * D_a * Real.sqrt (T * Real.log (2 / δ))`. -/
theorem satisfiesOnlineLearningOracle_linearConstructiveOracle {Ω X : Type*}
    {mΩ : MeasurableSpace Ω} {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)))
    (x : ℕ → Ω → X) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d))
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f)
    (hne_step : ∀ t < T, ∀ ω, (O_seq t ω).Nonempty)
    (hcomp : ∀ t < T, ∀ ω, IsCompact (O_seq t ω))
    (hbddA : ∀ t < T, ∀ ω, ∀ a ∈ O_seq t ω, ‖a‖ ≤ D_a)
    (hbddG : ∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_f)
    (hinter_prob : 1 - δ ≤ P.real {ω | (⋂ t ∈ Finset.range T, O_seq t ω).Nonempty}) :
    SatisfiesOnlineLearningOracle P (linearLoss d X) T δ O_seq x g
      (linearConstructiveOracleDist O_seq g (ogdStepSize D_a D_f T) a_init)
      (4 * D_f * D_a * Real.sqrt (T * Real.log (2 / δ))) := by
  have hsharp := satisfiesOnlineLearningOracle_linearConstructiveOracle_affine P
    (ℓ := linearLoss d X) (fun _ y ↦ y) (fun _ _ ↦ 0) (fun a _ y ↦ by simp)
    T δ O_seq x g a_init hDa hDf hne_step hcomp hbddA hbddG hinter_prob
  rw [satisfiesOnlineLearningOracle_iff] at hsharp ⊢
  refine ⟨hsharp.1, hsharp.2.trans (measureReal_mono fun ω hω ↦ ?_)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hm := mul_le_mul_of_nonneg_right (two_le_four_mul_sqrt_log_two_div hδ)
    (by positivity : 0 ≤ D_f * D_a * Real.sqrt T)
  rw [Real.sqrt_mul (Nat.cast_nonneg T)]; linarith

/-! ### High-Probability Realized-Sample Regret (`sec_appendix.tex:548-609`) -/

private lemma probReal_ge_one_sub_of_bad_union_null {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Bad Good N : Set Ω} {δ : ℝ}
    (hBad_meas : MeasurableSet Bad) (hBad_le : P.real Bad ≤ δ) (hN_null : P N = 0)
    (hsub : (Bad ∪ N)ᶜ ⊆ Good) : 1 - δ ≤ P.real Good := by
  let N' := toMeasurable P N
  have hN'_real : P.real N' = 0 := by
    rw [measureReal_def, measure_toMeasurable, hN_null, ENNReal.toReal_zero]
  have hunion_le : P.real (Bad ∪ N') ≤ δ := (measureReal_union_le Bad N').trans (by linarith)
  have hcompl_ge : 1 - δ ≤ P.real (Bad ∪ N')ᶜ := by
    rw [probReal_compl_eq_one_sub (hBad_meas.union (measurableSet_toMeasurable P N))]; linarith
  exact hcompl_ge.trans (measureReal_mono
    ((Set.compl_subset_compl.mpr (Set.union_subset_union_right Bad (subset_toMeasurable P N))).trans
      hsub))

private lemma centered_sample_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → ℝ}
    {T : ℕ} (hU_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (U t))
    (hU_int : ∀ t < T, Integrable (U t) P) :
    Martingale
      (fun n ω ↦ ∑ k ∈ Finset.range n, (if k < T then U k ω - P[U k | ℱ k] ω else 0)) ℱ P := by
  let dZ : ℕ → Ω → ℝ := fun k ω ↦ if k < T then U k ω - P[U k | ℱ k] ω else 0
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, dZ k ω
  have hdZ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dZ k) := fun k ↦ by
    by_cases hk : k < T
    · rw [show dZ k = fun ω ↦ U k ω - P[U k | ℱ k] ω by ext ω; simp [dZ, hk]]
      exact (hU_meas k hk).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
    · rw [show dZ k = 0 by ext ω; simp [dZ, hk]]; exact stronglyMeasurable_zero
  have hdZ_int : ∀ k, Integrable (dZ k) P := fun k ↦ by
    by_cases hk : k < T
    · rw [show dZ k = fun ω ↦ U k ω - P[U k | ℱ k] ω by ext ω; simp [dZ, hk]]
      exact (hU_int k hk).sub integrable_condExp
    · rw [show dZ k = 0 by ext ω; simp [dZ, hk]]; exact integrable_zero _ _ _
  have hadp : StronglyAdapted ℱ Z := fun n ↦ by
    rw [show Z n = ∑ k ∈ Finset.range n, dZ k by ext ω; simp [Z]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hdZ_meas k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hint : ∀ n, Integrable (Z n) P := fun n ↦ by
    rw [show Z n = ∑ k ∈ Finset.range n, dZ k by ext ω; simp [Z]]
    exact integrable_finsetSum' _ fun k _ ↦ hdZ_int k
  have hce_zero : ∀ k, P[dZ k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    by_cases hk : k < T
    · rw [show dZ k = fun ω ↦ U k ω - P[U k | ℱ k] ω by ext ω; simp [dZ, hk]]
      have hidem : P[P[U k | ℱ k] | ℱ k] = P[U k | ℱ k] :=
        condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
      filter_upwards [condExp_sub (hU_int k hk) integrable_condExp (ℱ k)] with ω hω
      change P[U k - P[U k | ℱ k] | ℱ k] ω = 0
      rw [hω, Pi.sub_apply, hidem, sub_self]
    · rw [show dZ k = 0 by ext ω; simp [dZ, hk], condExp_zero]
  refine martingale_iff.mpr ⟨supermartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_,
    submartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_⟩
  · rw [show Z k - Z (k + 1) = -dZ k by ext ω; simp [Z, Finset.sum_range_succ]]
    filter_upwards [condExp_neg (dZ k) (ℱ k), hce_zero k] with ω h1 h2
    simp only [Pi.zero_apply, Pi.neg_apply] at h1 h2 ⊢
    change 0 ≤ P[-dZ k | ℱ k] ω; linarith [h1, h2]
  · rw [show Z (k + 1) - Z k = dZ k by ext ω; simp [Z, Finset.sum_range_succ]]
    filter_upwards [hce_zero k] with ω hω
    simp only [Pi.zero_apply] at hω ⊢; linarith

private lemma integrable_of_ae_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → ℝ} {T : ℕ} {M : ℝ}
    (hU_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (U t))
    (hU_bdd : ∀ t < T, ∀ᵐ ω ∂P, |U t ω| ≤ M) :
    ∀ t < T, Integrable (U t) P := fun t ht ↦ by
  refine Integrable.of_bound (((hU_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable) M ?_
  filter_upwards [hU_bdd t ht] with ω hω; simpa [Real.norm_eq_abs] using hω

private lemma probReal_zero_of_ae_zero_pos_thresh {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ᵐ ω ∂P, f ω = 0) :
    P.real {ω | ε < f ω} = 0 := by
  have hnull : P {ω | ε < f ω} = 0 := by
    refine measure_mono_null (fun ω (hω : ε < f ω) ↦ ?_) (ae_iff.mp hf)
    exact fun (h0 : f ω = 0) ↦ by linarith
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Equation (`eq:ap:ocoalg1`, `sec_appendix.tex:577`) — Two-sided and one-sided sample
concentration**: bounds the cumulative difference between realized `⟪g t, aTilde t⟫` and its
conditional expectation under `pTilde t` given `ℱ t` with probability `≥ 1 - δ`. -/
theorem linearConstructiveOracle_sample_deviation_prob_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (T : ℕ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (g aTilde : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (pTilde : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f)
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ⟪g t ω, aTilde t ω⟫))
    (hbddG : ∀ t < T, ∀ᵐ ω ∂P, ‖g t ω‖ ≤ D_f)
    (hbddA : ∀ t < T, ∀ᵐ ω ∂P, ‖aTilde t ω‖ ≤ D_a)
    (hcond : ∀ t < T,
      P[fun ω ↦ ⟪g t ω, aTilde t ω⟫ | ℱ t] =ᵐ[P] fun ω ↦ ∫ a, ⟪g t ω, a⟫ ∂(pTilde t ω)) :
    (1 - δ ≤ P.real {ω |
      |∑ t ∈ Finset.range T, (⟪g t ω, aTilde t ω⟫ - ∫ a, ⟪g t ω, a⟫ ∂(pTilde t ω))| ≤
        D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))}) ∧
    (1 - δ ≤ P.real {ω |
      ∑ t ∈ Finset.range T, (⟪g t ω, aTilde t ω⟫ - ∫ a, ⟪g t ω, a⟫ ∂(pTilde t ω)) ≤
        D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))}) := by
  let U : ℕ → Ω → ℝ := fun t ω ↦ ⟪g t ω, aTilde t ω⟫
  let c : ℝ := D_f * D_a
  have hc_nn : 0 ≤ c := mul_nonneg hDf hDa
  have hU_bdd : ∀ t < T, ∀ᵐ ω ∂P, |U t ω| ≤ c := fun t ht ↦ by
    filter_upwards [hbddG t ht, hbddA t ht] with ω hg ha
    exact (abs_real_inner_le_norm (g t ω) (aTilde t ω)).trans
      (mul_le_mul hg ha (norm_nonneg _) hDf)
  let Z : ℕ → Ω → ℝ := fun n ω ↦
    ∑ k ∈ Finset.range n, (if k < T then U k ω - P[U k | ℱ k] ω else 0)
  have hZ : Martingale Z ℱ P := centered_sample_martingale hmeas
    (integrable_of_ae_abs_le hmeas hU_bdd)
  let a_lo : ℕ → Ω → ℝ := fun k ω ↦ -c - P[U k | ℱ k] ω
  let b_hi : ℕ → Ω → ℝ := fun k ω ↦ c - P[U k | ℱ k] ω
  have ha_meas : ∀ k < T, StronglyMeasurable[ℱ k] (a_lo k) :=
    fun _ _ ↦ stronglyMeasurable_const.sub stronglyMeasurable_condExp
  have hb_meas : ∀ k < T, StronglyMeasurable[ℱ k] (b_hi k) :=
    fun _ _ ↦ stronglyMeasurable_const.sub stronglyMeasurable_condExp
  have hIcc : ∀ k < T, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a_lo k ω) (b_hi k ω) :=
    fun k hk ↦ (hU_bdd k hk).mono fun ω hω ↦ by
      simp only [Z, Finset.sum_range_succ, ite_eq_left hk, add_sub_cancel_left]
      rcases abs_le.mp hω with ⟨h1, h2⟩
      exact ⟨by dsimp [a_lo]; linarith, by dsimp [b_hi]; linarith⟩
  have hwidth : ∀ k < T, ∀ᵐ ω ∂P, b_hi k ω - a_lo k ω ≤ 2 * c :=
    fun _ _ ↦ ae_of_all _ fun _ ↦ by dsimp [a_lo, b_hi]; linarith
  have hae_eq : ∀ᵐ ω ∂P, Z T ω - Z 0 ω =
      ∑ t ∈ Finset.range T, (⟪g t ω, aTilde t ω⟫ - ∫ a, ⟪g t ω, a⟫ ∂(pTilde t ω)) := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun t ht ↦
      hcond t (Finset.mem_range.mp ht)] with ω hω
    simp only [Z, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [ite_eq_left (Finset.mem_range.mp ht), hω t ht]
  have hZdiff_meas : Measurable (fun ω ↦ Z T ω - Z 0 ω) :=
    (((hZ.stronglyMeasurable T).mono (ℱ.le T)).sub
      ((hZ.stronglyMeasurable 0).mono (ℱ.le 0))).measurable
  constructor
  · have htail := hZ.measureReal_abs_sub_gt_lambda_le_of_predictable_Icc T (fun _ ↦ c)
      hδ.1 hδ.2 ha_meas hb_meas hIcc hwidth
    have hV_eq : Real.sqrt (∑ _ ∈ Finset.range T, c ^ 2) = c * Real.sqrt T := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (T : ℝ),
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nn]
    have hlam2_eq : Real.sqrt (2 * Real.log (2 / δ)) * Real.sqrt (∑ _ ∈ Finset.range T, c ^ 2) =
        D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ)) := by
      have hlog_pos : 0 < Real.log (2 / δ) :=
        Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
      rw [hV_eq, show 2 * (T : ℝ) * Real.log (2 / δ) = (2 * Real.log (2 / δ)) * (T : ℝ) by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.log (2 / δ))]
      dsimp only [c]; ring
    have htail' : P.real {ω | D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ)) <
        |Z T ω - Z 0 ω|} ≤ δ := by rwa [← hlam2_eq]
    refine probReal_ge_one_sub_of_bad_union_null
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hZdiff_meas))
      htail' (ae_iff.mp hae_eq) fun ω hω ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt,
      Classical.not_not] at hω ⊢
    rw [← hω.2]; exact hω.1
  · let V : ℝ := (T : ℝ) * c ^ 2
    let lam1 : ℝ := c * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))
    have hlog1_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
    have htail1 : P.real {ω | lam1 < Z T ω - Z 0 ω} ≤ δ := by
      rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg c)) with hV0 | hV_pos
      · rcases mul_eq_zero.mp hV0.symm with hT0 | hc2
        · obtain rfl := Nat.cast_eq_zero.mp hT0
          rw [probReal_zero_of_ae_zero_pos_thresh (by positivity) (ae_of_all _ fun _ ↦ sub_self _)]
          exact hδ.1.le
        · have hc0 : c = 0 := sq_eq_zero_iff.mp hc2
          have hZ0 : ∀ᵐ ω ∂P, Z T ω - Z 0 ω = 0 := by
            have hall0 : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range T, U k ω = 0 ∧ P[U k | ℱ k] ω = 0 := by
              refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ ?_
              have hUk0 : U k =ᵐ[P] 0 := (hU_bdd k (Finset.mem_range.mp hk)).mono fun _ hω ↦
                abs_eq_zero.mp (le_antisymm (hc0 ▸ hω) (abs_nonneg _))
              have hce0 : P[U k | ℱ k] =ᵐ[P] 0 :=
                (condExp_congr_ae hUk0).trans (by rw [condExp_zero])
              filter_upwards [hUk0, hce0] with _ h1 h2; exact ⟨h1, h2⟩
            filter_upwards [hall0] with ω hω
            simp only [Z, Finset.range_zero, Finset.sum_empty, sub_zero]
            exact Finset.sum_eq_zero fun k hk ↦ by
              rw [ite_eq_left (Finset.mem_range.mp hk), (hω k hk).1, (hω k hk).2, sub_self]
          rw [probReal_zero_of_ae_zero_pos_thresh (by positivity) hZ0]; exact hδ.1.le
      · have hex := hZ.measureReal_exists_le_sub_gt_le_of_predictable_Icc_of_measurable T
          ha_meas hb_meas (fun _ _ ↦ stronglyMeasurable_const) hIcc hwidth
          (V := V) (ae_of_all _ fun _ ↦ by simp [V]) (ε := lam1) (by positivity)
        have hsub : {ω | lam1 < Z T ω - Z 0 ω} ⊆ {ω | ∃ k ≤ T, lam1 < Z k ω - Z 0 ω} :=
          fun ω hω ↦ ⟨T, le_rfl, hω⟩
        refine ((measureReal_mono hsub).trans hex).trans_eq ?_
        have hsq_lam1 : lam1 ^ 2 = 2 * V * Real.log (1 / δ) := by
          dsimp only [lam1, V]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hexp_eq : -lam1 ^ 2 / (2 * V) = -Real.log (1 / δ) := by
          rw [hsq_lam1, show -(2 * V * Real.log (1 / δ)) / (2 * V) =
            -((2 * V) / (2 * V)) * Real.log (1 / δ) by ring,
            div_self (by linarith), neg_one_mul]
        rw [hexp_eq, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
    refine probReal_ge_one_sub_of_bad_union_null
      (measurableSet_lt measurable_const hZdiff_meas) htail1 (ae_iff.mp hae_eq) fun ω hω ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt,
      Classical.not_not] at hω ⊢
    rw [← hω.2]; exact hω.1

private lemma two_sqrt_add_sqrt_two_log_le_four {T : ℕ} {D_a D_f δ : ℝ}
    (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f) (hδ : δ ∈ Set.Ioo 0 1) :
    2 * D_f * D_a * Real.sqrt T + D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ≤
      4 * D_f * D_a * Real.sqrt ((T : ℝ) * Real.log (2 / δ)) := by
  have hlog_le : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
    Real.log_le_log (one_div_pos.mpr hδ.1) (div_le_div_of_nonneg_right (by norm_num) hδ.1.le)
  have hm := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * (T : ℝ))))
    (mul_nonneg hDf hDa)
  rw [show 2 * (T : ℝ) * Real.log (2 / δ) = (T : ℝ) * (2 * Real.log (2 / δ)) by ring,
    Real.sqrt_mul (Nat.cast_nonneg T)] at hm
  have hm2 := mul_le_mul_of_nonneg_right (two_add_sqrt_two_mul_log_le hδ)
    (by positivity : 0 ≤ D_f * D_a * Real.sqrt T)
  rw [Real.sqrt_mul (Nat.cast_nonneg T)]; linarith

/-- **Lemma 5.3 — Form (b) (`sec_appendix.tex:607`)**:
under norm-radius bound `‖a‖ ≤ D_a`, realized-sample regret is at most
`2 * D_f * D_a * √T + D_f * D_a * √(2 T log(1 / δ)) ≤ 4 * D_f * D_a * √(T log(2 / δ))` with
probability at least `1 - δ`. -/
theorem linearConstructiveOracle_realized_regret_prob_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (T : ℕ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)))
    (g aTilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d))
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f)
    (hcomp : ∀ t < T, ∀ ω, IsCompact (O_seq t ω))
    (hbddA : ∀ t < T, ∀ ω, ∀ a ∈ O_seq t ω, ‖a‖ ≤ D_a)
    (hbddG : ∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_f)
    (hne : ∀ ω, (⋂ t ∈ Finset.range T, O_seq t ω).Nonempty)
    (haTilde_mem : ∀ t < T, ∀ ω, aTilde t ω ∈ O_seq t ω)
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ⟪g t ω, aTilde t ω⟫))
    (hcond : ∀ t < T,
      P[fun ω ↦ ⟪g t ω, aTilde t ω⟫ | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a, ⟪g t ω, a⟫ ∂(linearConstructiveOracleDist O_seq g (ogdStepSize D_a D_f T)
          a_init t ω)) :
    1 - δ ≤ P.real {ω |
      let reg := (∑ t ∈ Finset.range T, ⟪g t ω, aTilde t ω⟫) -
        sInf ((fun a ↦ ∑ t ∈ Finset.range T, ⟪g t ω, a⟫) '' (⋂ t ∈ Finset.range T, O_seq t ω))
      reg ≤ 2 * D_f * D_a * Real.sqrt T + D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ∧
        reg ≤ 4 * D_f * D_a * Real.sqrt ((T : ℝ) * Real.log (2 / δ))} := by
  let pTilde := linearConstructiveOracleDist O_seq g (ogdStepSize D_a D_f T) a_init
  have hdev := (linearConstructiveOracle_sample_deviation_prob_ge P ℱ T hδ g aTilde pTilde
    hDa hDf hmeas (fun t ht ↦ ae_of_all _ fun ω ↦ hbddG t ht ω)
    (fun t ht ↦ ae_of_all _ fun ω ↦ hbddA t ht ω _ (haTilde_mem t ht ω)) hcond).2
  refine hdev.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let bar_a := ogdTrajectory (fun s ↦ O_seq s ω) (fun s ↦ g s ω) (ogdStepSize D_a D_f T) a_init
  have hsum_sub : ∑ t ∈ Finset.range T, (⟪g t ω, aTilde t ω⟫ - ∫ a, ⟪g t ω, a⟫ ∂(pTilde t ω)) =
      (∑ t ∈ Finset.range T, ⟪g t ω, aTilde t ω⟫) - ∑ t ∈ Finset.range T, ⟪g t ω, bar_a t⟫ := by
    rw [Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by
      simp only [pTilde, linearConstructiveOracleDist, integral_inner_ogdCaratheodoryDist]
      rfl
  have hterm2 := ogdTrajectory_sInf_regret_le (fun s ↦ g s ω) a_init hDa hDf
    (fun t ht ↦ hcomp t ht ω) (fun t ht ↦ hbddA t ht ω) (fun t ht ↦ hbddG t ht ω) (hne ω)
  have hreg1 : (∑ t ∈ Finset.range T, ⟪g t ω, aTilde t ω⟫) -
      sInf ((fun a ↦ ∑ t ∈ Finset.range T, ⟪g t ω, a⟫) '' (⋂ t ∈ Finset.range T, O_seq t ω)) ≤
      2 * D_f * D_a * Real.sqrt T + D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) := by
    linarith [show 2 * D_a * D_f * Real.sqrt T = 2 * D_f * D_a * Real.sqrt T by ring]
  exact ⟨hreg1, hreg1.trans (two_sqrt_add_sqrt_two_log_le_four hDa hDf hδ)⟩

private lemma supermartingale_centered_sum_prob_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {U μ_exp : ℕ → Ω → ℝ}
    (T : ℕ) {p δ : ℝ} (hp : 0 ≤ p) (hδ : δ ∈ Set.Ioo 0 1)
    (hU_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (U t))
    (hU_int : ∀ t < T, Integrable (U t) P)
    (hcond : ∀ t < T, P[U t | ℱ t] =ᵐ[P] μ_exp t)
    (hincr : ∀ t < T, ∀ᵐ ω ∂P, |U t ω - μ_exp t ω| ≤ p) :
    1 - δ ≤ P.real {ω | ∑ t ∈ Finset.range T, (U t ω - μ_exp t ω) ≤
      p * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))} := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦
    ∑ k ∈ Finset.range n, (if k < T then U k ω - P[U k | ℱ k] ω else 0)
  have hZ_mg := centered_sample_martingale hU_meas hU_int
  have hZ_sup : Supermartingale Z ℱ P := (martingale_iff.mp hZ_mg).1
  have hbound : ∀ k < T, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ p := fun k hk ↦ by
    filter_upwards [hcond k hk, hincr k hk] with ω hce hb
    simpa [Z, Finset.sum_range_succ, hk, hce] using hb
  let ε : ℝ := p * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  have htail : P.real {ω | ε < Z T ω - Z 0 ω} ≤ δ := by
    rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg p)) with hVp0 | hVp_pos
    · rcases mul_eq_zero.mp hVp0.symm with hT0 | hp2
      · obtain rfl := Nat.cast_eq_zero.mp hT0
        rw [probReal_zero_of_ae_zero_pos_thresh (by positivity) (ae_of_all _ fun _ ↦ sub_self _)]
        exact hδ.1.le
      · have hp0 : p = 0 := sq_eq_zero_iff.mp hp2
        have hZ0 : ∀ᵐ ω ∂P, Z T ω - Z 0 ω = 0 := by
          filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
            hbound k (Finset.mem_range.mp hk)] with ω hω
          simp only [Z, Finset.range_zero, Finset.sum_empty, sub_zero]
          exact Finset.sum_eq_zero fun k hk ↦ by
            have hk_eq := hω k hk
            simp only [Z, Finset.sum_range_succ, add_sub_cancel_left, hp0] at hk_eq
            exact abs_eq_zero.mp (le_antisymm hk_eq (abs_nonneg _))
        rw [probReal_zero_of_ae_zero_pos_thresh (by positivity) hZ0]; exact hδ.1.le
    · have haz := hZ_sup.measureReal_sub_ge_le_exp_const hp T hbound (by positivity : 0 ≤ ε)
      have hsub : {ω | ε < Z T ω - Z 0 ω} ⊆ {ω | ε ≤ Z T ω - Z 0 ω} :=
        fun ω (hω : ε < Z T ω - Z 0 ω) ↦ hω.le
      refine ((measureReal_mono hsub).trans haz).trans_eq ?_
      have hsq : ε ^ 2 = 2 * (T : ℝ) * p ^ 2 * Real.log (1 / δ) := by
        dsimp only [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hexp_eq : -ε ^ 2 / (2 * (T : ℝ) * p ^ 2) = -Real.log (1 / δ) := by
        rw [hsq, show -(2 * (T : ℝ) * p ^ 2 * Real.log (1 / δ)) / (2 * (T : ℝ) * p ^ 2) =
          -((2 * (T : ℝ) * p ^ 2) / (2 * (T : ℝ) * p ^ 2)) * Real.log (1 / δ) by ring,
          div_self (by linarith), neg_one_mul]
      rw [hexp_eq, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
  have hae_eq : ∀ᵐ ω ∂P, Z T ω - Z 0 ω = ∑ t ∈ Finset.range T, (U t ω - μ_exp t ω) := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun t ht ↦
      hcond t (Finset.mem_range.mp ht)] with ω hω
    simp only [Z, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [ite_eq_left (Finset.mem_range.mp ht), hω t ht]
  have hZdiff_meas : Measurable (fun ω ↦ Z T ω - Z 0 ω) :=
    (((hZ_mg.stronglyMeasurable T).mono (ℱ.le T)).sub
      ((hZ_mg.stronglyMeasurable 0).mono (ℱ.le 0))).measurable
  refine probReal_ge_one_sub_of_bad_union_null
    (measurableSet_lt measurable_const hZdiff_meas) htail (ae_iff.mp hae_eq) fun ω hω ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt,
    Classical.not_not] at hω ⊢
  rw [← hω.2]; exact hω.1

/-- **Supermartingale Azuma–Hoeffding realized-regret bound (norm-radius `D_a`)**: under
`‖a‖ ≤ D_a`, realized regret is `≤ 2 * D_f * D_a * √T + D_f * D_a * √(8 T log(1 / δ))`
(`= (2 + 2 √(2 log(1 / δ))) D_f D_a √T`) with probability at least `1 - δ`. -/
theorem linearConstructiveOracle_realized_regret_prob_ge_azuma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (T : ℕ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)))
    (g aTilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d))
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f)
    (hcomp : ∀ t < T, ∀ ω, IsCompact (O_seq t ω))
    (hbddA : ∀ t < T, ∀ ω, ∀ a ∈ O_seq t ω, ‖a‖ ≤ D_a)
    (hbddG : ∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_f)
    (hne : ∀ ω, (⋂ t ∈ Finset.range T, O_seq t ω).Nonempty)
    (haTilde_mem : ∀ t < T, ∀ ω, aTilde t ω ∈ O_seq t ω)
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ⟪g t ω, aTilde t ω⟫))
    (hcond : ∀ t < T,
      P[fun ω ↦ ⟪g t ω, aTilde t ω⟫ | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a, ⟪g t ω, a⟫ ∂(linearConstructiveOracleDist O_seq g (ogdStepSize D_a D_f T)
          a_init t ω)) :
    1 - δ ≤ P.real {ω |
      let reg := (∑ t ∈ Finset.range T, ⟪g t ω, aTilde t ω⟫) -
        sInf ((fun a ↦ ∑ t ∈ Finset.range T, ⟪g t ω, a⟫) '' (⋂ t ∈ Finset.range T, O_seq t ω))
      reg ≤ 2 * D_f * D_a * Real.sqrt T + D_f * D_a * Real.sqrt (8 * (T : ℝ) * Real.log (1 / δ)) ∧
        reg ≤ (2 + 2 * Real.sqrt (2 * Real.log (1 / δ))) * D_f * D_a * Real.sqrt T} := by
  let bar_a : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    ogdTrajectory (fun s ↦ O_seq s ω) (fun s ↦ g s ω) (ogdStepSize D_a D_f T) a_init t
  have hU_bdd : ∀ t < T, ∀ᵐ ω ∂P, |⟪g t ω, aTilde t ω⟫| ≤ D_f * D_a := fun t ht ↦
    ae_of_all _ fun ω ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hbddG t ht ω) (hbddA t ht ω _ (haTilde_mem t ht ω)) (norm_nonneg _) hDf)
  have hce' : ∀ t < T, P[fun ω ↦ ⟪g t ω, aTilde t ω⟫ | ℱ t] =ᵐ[P]
      fun ω ↦ ⟪g t ω, bar_a t ω⟫ := fun t ht ↦
    (hcond t ht).mono fun ω hω ↦ by simpa [linearConstructiveOracleDist, bar_a] using hω
  have hincr : ∀ t < T, ∀ᵐ ω ∂P, |⟪g t ω, aTilde t ω⟫ - ⟪g t ω, bar_a t ω⟫| ≤ 2 * D_f * D_a :=
    fun t ht ↦ ae_of_all _ fun ω ↦ by
      obtain ⟨a₀, ha₀⟩ := hne ω
      have hbn : ‖bar_a t ω‖ ≤ D_a := ogdTrajectory_norm_le (O_seq := fun s ↦ O_seq s ω)
        (fun s ↦ g s ω) (ogdStepSize D_a D_f T) a_init
        ⟨a₀, Set.mem_iInter₂.mp ha₀ t (Finset.mem_range.mpr ht)⟩ (hcomp t ht ω) (hbddA t ht ω)
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hbddG t ht ω)
        ((norm_sub_le _ _).trans (add_le_add (hbddA t ht ω _ (haTilde_mem t ht ω)) hbn))
        (norm_nonneg _) hDf).trans_eq (by ring))
  have haz := supermartingale_centered_sum_prob_ge T (by positivity : 0 ≤ 2 * D_f * D_a) hδ hmeas
    (integrable_of_ae_abs_le hmeas hU_bdd) hce' hincr
  refine haz.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Finset.sum_sub_distrib] at hω
  have hterm2 := ogdTrajectory_sInf_regret_le (fun s ↦ g s ω) a_init hDa hDf
    (fun t ht ↦ hcomp t ht ω) (fun t ht ↦ hbddA t ht ω) (fun t ht ↦ hbddG t ht ω) (hne ω)
  have h4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h8 : 2 * D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) =
      D_f * D_a * Real.sqrt (8 * (T : ℝ) * Real.log (1 / δ)) := by
    rw [show 8 * (T : ℝ) * Real.log (1 / δ) = 4 * (2 * (T : ℝ) * Real.log (1 / δ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]; ring
  have hfac : 2 * D_f * D_a * Real.sqrt T +
      2 * D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) =
      (2 + 2 * Real.sqrt (2 * Real.log (1 / δ))) * D_f * D_a * Real.sqrt T := by
    rw [show 2 * (T : ℝ) * Real.log (1 / δ) = (T : ℝ) * (2 * Real.log (1 / δ)) by ring,
      Real.sqrt_mul (Nat.cast_nonneg T)]; ring
  constructor <;> linarith [show 2 * D_a * D_f * Real.sqrt T = 2 * D_f * D_a * Real.sqrt T by ring]

/-- **Supermartingale Azuma–Hoeffding realized-regret bound (pairwise diameter `D_a`)**: under
pairwise diameter `‖a - a'‖ ≤ D_a` with `ogdDiamStepSize D_a D_f T`, realized regret is at most
`D_f * D_a * √T + D_f * D_a * √(2 T log(1 / δ)) ≤ 4 * D_f * D_a * √(T log(2 / δ))` with
probability at least `1 - δ`. -/
theorem linearConstructiveOracle_diam_realized_regret_prob_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (T : ℕ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)))
    (g aTilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (a_init : EuclideanSpace ℝ (Fin d))
    {D_a D_f : ℝ} (hDa : 0 ≤ D_a) (hDf : 0 ≤ D_f)
    (hcomp : ∀ t < T, ∀ ω, IsCompact (O_seq t ω))
    (hdiam : ∀ t < T, ∀ ω, ∀ a ∈ O_seq t ω, ∀ a' ∈ O_seq t ω, ‖a - a'‖ ≤ D_a)
    (hbddG : ∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_f)
    (hne : ∀ ω, (⋂ t ∈ Finset.range T, O_seq t ω).Nonempty)
    (haTilde_mem : ∀ t < T, ∀ ω, aTilde t ω ∈ O_seq t ω)
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ⟪g t ω, aTilde t ω⟫))
    (hint : ∀ t < T, Integrable (fun ω ↦ ⟪g t ω, aTilde t ω⟫) P)
    (hcond : ∀ t < T,
      P[fun ω ↦ ⟪g t ω, aTilde t ω⟫ | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a, ⟪g t ω, a⟫ ∂(linearConstructiveOracleDist O_seq g (ogdDiamStepSize D_a D_f T)
          a_init t ω)) :
    1 - δ ≤ P.real {ω |
      let reg := (∑ t ∈ Finset.range T, ⟪g t ω, aTilde t ω⟫) -
        sInf ((fun a ↦ ∑ t ∈ Finset.range T, ⟪g t ω, a⟫) '' (⋂ t ∈ Finset.range T, O_seq t ω))
      reg ≤ D_f * D_a * Real.sqrt T + D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ∧
        reg ≤ 4 * D_f * D_a * Real.sqrt ((T : ℝ) * Real.log (2 / δ))} := by
  let bar_a : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    ogdTrajectory (fun s ↦ O_seq s ω) (fun s ↦ g s ω) (ogdDiamStepSize D_a D_f T) a_init t
  have hce' : ∀ t < T, P[fun ω ↦ ⟪g t ω, aTilde t ω⟫ | ℱ t] =ᵐ[P]
      fun ω ↦ ⟪g t ω, bar_a t ω⟫ := fun t ht ↦
    (hcond t ht).mono fun ω hω ↦ by simpa [linearConstructiveOracleDist, bar_a] using hω
  have hincr : ∀ t < T, ∀ᵐ ω ∂P, |⟪g t ω, aTilde t ω⟫ - ⟪g t ω, bar_a t ω⟫| ≤ D_f * D_a :=
    fun t ht ↦ ae_of_all _ fun ω ↦ by
      obtain ⟨a₀, ha₀⟩ := hne ω
      have hbm : bar_a t ω ∈ convexHull ℝ (O_seq t ω) :=
        ogdTrajectory_mem_convexHull (O_seq := fun s ↦ O_seq s ω) (fun s ↦ g s ω)
          (ogdDiamStepSize D_a D_f T) a_init
          ⟨a₀, Set.mem_iInter₂.mp ha₀ t (Finset.mem_range.mpr ht)⟩ (hcomp t ht ω)
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbddG t ht ω)
        (norm_sub_le_of_mem_convexHull (hdiam t ht ω)
          (subset_convexHull ℝ _ (haTilde_mem t ht ω)) hbm) (norm_nonneg _) hDf)
  have haz := supermartingale_centered_sum_prob_ge T (mul_nonneg hDf hDa) hδ hmeas hint hce' hincr
  refine haz.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Finset.sum_sub_distrib] at hω
  have hterm2 : (∑ t ∈ Finset.range T, ⟪g t ω, bar_a t ω⟫) -
      sInf ((fun a ↦ ∑ t ∈ Finset.range T, ⟪g t ω, a⟫) '' (⋂ t ∈ Finset.range T, O_seq t ω)) ≤
      D_f * D_a * Real.sqrt T := by
    suffices h : (∑ t ∈ Finset.range T, ⟪g t ω, bar_a t ω⟫) - D_f * D_a * Real.sqrt T ≤
        sInf ((fun a ↦ ∑ t ∈ Finset.range T, ⟪g t ω, a⟫) '' (⋂ t ∈ Finset.range T, O_seq t ω)) by
      linarith
    refine le_csInf ((hne ω).image _) ?_
    rintro _ ⟨aStar, haStar, rfl⟩
    have hreg := ogdTrajectory_diam_regret_le (fun s ↦ g s ω) a_init hDa hDf
      (fun t ht ↦ hcomp t ht ω) (fun t ht ↦ hdiam t ht ω) (fun t ht ↦ hbddG t ht ω) haStar
    simp_rw [inner_sub_right, Finset.sum_sub_distrib] at hreg
    linarith [show D_a * D_f * Real.sqrt T = D_f * D_a * Real.sqrt T by ring]
  have hreg1 : (∑ t ∈ Finset.range T, ⟪g t ω, aTilde t ω⟫) -
      sInf ((fun a ↦ ∑ t ∈ Finset.range T, ⟪g t ω, a⟫) '' (⋂ t ∈ Finset.range T, O_seq t ω)) ≤
      D_f * D_a * Real.sqrt T + D_f * D_a * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) := by
    linarith
  have hnn : 0 ≤ D_f * D_a * Real.sqrt T := by positivity
  exact ⟨hreg1, by linarith [two_sqrt_add_sqrt_two_log_le_four (T := T) hDa hDf hδ]⟩

/-! ### Section 6.2 — Boltzmann Scalar Constraint-Choice Feedback Model -/

/-- Unnormalized Boltzmann weight `exp (vals i)` of constraint `i` at values `vals : Fin m → ℝ`. -/
noncomputable def boltzmannWeight {m : ℕ} (vals : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.exp (vals i)

/-- Every Boltzmann weight is strictly positive, and their sum over nonempty `Fin m` is positive. -/
theorem boltzmannWeight_pos {m : ℕ} (vals : Fin m → ℝ) (i : Fin m) :
    0 < boltzmannWeight vals i := Real.exp_pos (vals i)

/-- On nonempty `Fin m`, `∑ j, boltzmannWeight vals j > 0`. -/
theorem sum_boltzmannWeight_pos {m : ℕ} [NeZero m] (vals : Fin m → ℝ) :
    0 < ∑ j : Fin m, boltzmannWeight vals j :=
  Finset.sum_pos (fun j _ ↦ boltzmannWeight_pos vals j) Finset.univ_nonempty

/-- Normalized Boltzmann choice probability `exp (vals i) / ∑ j, exp (vals j)`
(`sec_extensions.tex:21`). -/
noncomputable def boltzmannProb {m : ℕ} (vals : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.exp (vals i) / ∑ j : Fin m, Real.exp (vals j)

/-- `boltzmannProb` is nonnegative. -/
theorem boltzmannProb_nonneg {m : ℕ} (vals : Fin m → ℝ) (i : Fin m) :
    0 ≤ boltzmannProb vals i := Finset.univ.softmax_nonneg vals i

/-- On nonempty `Fin m`, every `boltzmannProb vals i` is strictly positive. -/
theorem boltzmannProb_pos {m : ℕ} [NeZero m] (vals : Fin m → ℝ) (i : Fin m) :
    0 < boltzmannProb vals i := Finset.univ.softmax_pos Finset.univ_nonempty vals i

/-- Every `boltzmannProb vals i` is at most `1`. -/
theorem boltzmannProb_le_one {m : ℕ} (vals : Fin m → ℝ) (i : Fin m) :
    boltzmannProb vals i ≤ 1 := Finset.univ.softmax_le_one vals (Finset.mem_univ i)

/-- On nonempty `Fin m`, `boltzmannProb vals` sums to `1`. -/
@[simp]
theorem sum_boltzmannProb {m : ℕ} [NeZero m] (vals : Fin m → ℝ) :
    ∑ i : Fin m, boltzmannProb vals i = 1 := Finset.sum_softmax Finset.univ_nonempty vals

/-- Monotonicity and strict monotonicity of `boltzmannProb` in constraint violation. -/
theorem boltzmannProb_mono_index {m : ℕ} (vals : Fin m → ℝ) {i j : Fin m}
    (hle : vals j ≤ vals i) : boltzmannProb vals j ≤ boltzmannProb vals i :=
  div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hle)
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Strict monotonicity of `boltzmannProb` in constraint violation (`vals j < vals i`). -/
theorem boltzmannProb_strictMono_index {m : ℕ} (vals : Fin m → ℝ) {i j : Fin m}
    (hlt : vals j < vals i) : boltzmannProb vals j < boltzmannProb vals i := by
  have : NeZero m := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hlt) (sum_boltzmannWeight_pos vals)

/-- Boltzmann scalar feedback probability mass function on `Fin m` (`sec_extensions.tex:21`). -/
noncomputable def boltzmannChoicePMF {m : ℕ} [NeZero m] (vals : Fin m → ℝ) : PMF (Fin m) :=
  ⟨fun i ↦ ENNReal.ofReal (boltzmannProb vals i), by
    have hsum : ∑ i : Fin m, ENNReal.ofReal (boltzmannProb vals i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ boltzmannProb_nonneg vals i),
        sum_boltzmannProb vals, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Evaluation of `boltzmannChoicePMF` at constraint index `i`. -/
@[simp]
theorem boltzmannChoicePMF_apply {m : ℕ} [NeZero m] (vals : Fin m → ℝ) (i : Fin m) :
    boltzmannChoicePMF vals i = ENNReal.ofReal (boltzmannProb vals i) := by rfl

/-- Real-valued evaluation and full-support property of `boltzmannChoicePMF`. -/
theorem toReal_boltzmannChoicePMF_apply {m : ℕ} [NeZero m] (vals : Fin m → ℝ) (i : Fin m) :
    (boltzmannChoicePMF vals i).toReal = boltzmannProb vals i :=
  ENNReal.toReal_ofReal (boltzmannProb_nonneg vals i)

/-- Every constraint in `Fin m` lies in `(boltzmannChoicePMF vals).support`. -/
@[simp]
theorem support_boltzmannChoicePMF {m : ℕ} [NeZero m] (vals : Fin m → ℝ) :
    (boltzmannChoicePMF vals).support = Set.univ := by
  ext i; simp [ENNReal.ofReal_eq_zero, not_le.mpr (boltzmannProb_pos vals i)]

/-- Log-partition (log-sum-exp) function `log (∑ j, exp (vals j))` of the Boltzmann model. -/
noncomputable def boltzmannLogPartition {m : ℕ} (vals : Fin m → ℝ) : ℝ :=
  Real.log (∑ j : Fin m, Real.exp (vals j))

/-- Convexity of `boltzmannLogPartition` on `Fin m → ℝ`. -/
theorem convexOn_univ_boltzmannLogPartition {m : ℕ} [NeZero m] :
    ConvexOn ℝ Set.univ (boltzmannLogPartition (m := m)) :=
  Finset.convexOn_univ_logSumExp Finset.univ_nonempty

/-- Multinomial logistic negative log-likelihood `log (∑ j, exp (vals j)) - vals i` of observing
constraint choice `i : Fin m` under the Boltzmann feedback model (`sec_extensions.tex:21-22`). -/
noncomputable def boltzmannNegLogLikelihood {m : ℕ} (vals : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.log (∑ j : Fin m, Real.exp (vals j)) - vals i

/-- Exact identity `boltzmannNegLogLikelihood vals i = -log (boltzmannProb vals i)`. -/
theorem boltzmannNegLogLikelihood_eq_neg_log_boltzmannProb {m : ℕ} (vals : Fin m → ℝ)
    (i : Fin m) :
    boltzmannNegLogLikelihood vals i = -Real.log (boltzmannProb vals i) := by
  have : NeZero m := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  have hsoft : boltzmannProb vals i = (Finset.univ : Finset (Fin m)).softmax vals i := rfl
  rw [hsoft, Finset.log_softmax Finset.univ_nonempty vals i, boltzmannNegLogLikelihood]
  change _ = -(vals i - boltzmannLogPartition vals)
  rw [boltzmannLogPartition]; ring

/-- Nonnegativity of `boltzmannNegLogLikelihood`. -/
theorem boltzmannNegLogLikelihood_nonneg {m : ℕ} (vals : Fin m → ℝ) (i : Fin m) :
    0 ≤ boltzmannNegLogLikelihood vals i := by
  have : NeZero m := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  rw [boltzmannNegLogLikelihood_eq_neg_log_boltzmannProb, neg_nonneg]
  exact Real.log_nonpos (boltzmannProb_pos vals i).le (boltzmannProb_le_one vals i)

/-- **Convexity of `boltzmannNegLogLikelihood · i`** on `Fin m → ℝ` (`sec_extensions.tex:22`). -/
theorem convexOn_univ_boltzmannNegLogLikelihood {m : ℕ} (i : Fin m) :
    ConvexOn ℝ Set.univ (fun vals : Fin m → ℝ ↦ boltzmannNegLogLikelihood vals i) := by
  have : NeZero m := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  have hlin : ConvexOn ℝ Set.univ (fun vals : Fin m → ℝ ↦ -vals i) :=
    (-(LinearMap.proj (R := ℝ) i)).convexOn convex_univ
  rw [show (fun vals : Fin m → ℝ ↦ boltzmannNegLogLikelihood vals i) =
    fun vals ↦ boltzmannLogPartition vals + (-vals i) by
      ext vals; simp [boltzmannNegLogLikelihood, boltzmannLogPartition, sub_eq_add_neg]]
  exact convexOn_univ_boltzmannLogPartition.add hlin

/-- **Coordinate partial derivative of `boltzmannLogPartition`** (`sec_extensions.tex:21-22`). -/
theorem hasDerivAt_boltzmannLogPartition_update {m : ℕ} (vals : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ boltzmannLogPartition (Function.update vals i t))
      (boltzmannProb vals i) (vals i) := by
  have : NeZero m := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun t : ℝ ↦ Real.exp (Function.update vals i t j))
        (if j = i then Real.exp (vals i) else 0) (vals i) := fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl]
      simpa [Function.update_self] using Real.hasDerivAt_exp (vals j)
    · rw [ite_eq_right hji]
      simpa [Function.update_of_ne hji] using hasDerivAt_const (vals i) (Real.exp (vals j))
  have hsum := HasDerivAt.sum hterm
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  rw [← show (fun t : ℝ ↦ ∑ j : Fin m, Real.exp (Function.update vals i t j)) =
      ∑ j ∈ (Finset.univ : Finset (Fin m)), fun t : ℝ ↦ Real.exp (Function.update vals i t j) by
        ext t; simp] at hsum
  have hlog := hsum.log (by rw [Function.update_eq_self]; exact (sum_boltzmannWeight_pos vals).ne')
  rwa [Function.update_eq_self] at hlog

/-- **Coordinate partial derivative of `boltzmannNegLogLikelihood`** in coordinate `j`. -/
theorem hasDerivAt_boltzmannNegLogLikelihood_update {m : ℕ} (vals : Fin m → ℝ) (i j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ boltzmannNegLogLikelihood (Function.update vals j t) i)
      (boltzmannProb vals j - if j = i then 1 else 0) (vals j) := by
  refine (hasDerivAt_boltzmannLogPartition_update vals j).sub ?_
  by_cases hji : j = i
  · subst hji
    rw [show (fun t : ℝ ↦ Function.update vals j t j) = id by ext t; simp, ite_eq_left rfl]
    exact hasDerivAt_id (vals j)
  · rw [show (fun t : ℝ ↦ Function.update vals j t i) = fun _ ↦ vals i by
      ext t; exact Function.update_of_ne (Ne.symm hji) t vals, ite_eq_right hji]
    exact hasDerivAt_const (vals j) (vals i)

/-- **Directional derivative of `boltzmannLogPartition`** along `v : Fin m → ℝ`. -/
theorem hasDerivAt_boltzmannLogPartition_line {m : ℕ} [NeZero m] (vals v : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ boltzmannLogPartition (vals + t • v))
      (∑ j : Fin m, boltzmannProb vals j * v j) 0 := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun t : ℝ ↦ Real.exp (vals j + t * v j))
        (Real.exp (vals j) * v j) 0 := fun j _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ vals j + t * v j) (v j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (vals j)
    simpa using hlin.exp
  have hsum := HasDerivAt.sum hterm
  have hsum_fn : (fun t : ℝ ↦ ∑ j : Fin m, Real.exp ((vals + t • v) j)) =
      ∑ j ∈ (Finset.univ : Finset (Fin m)), fun t : ℝ ↦ Real.exp (vals j + t * v j) := by
    ext t; simp
  rw [← hsum_fn] at hsum
  have hne : (∑ j : Fin m, Real.exp ((vals + (0 : ℝ) • v) j)) ≠ 0 := by
    simp only [zero_smul, add_zero]; exact (sum_boltzmannWeight_pos vals).ne'
  have hlog := hsum.log hne
  simp only [zero_smul, add_zero] at hlog
  have heq : (fun t : ℝ ↦ Real.log (∑ j : Fin m, Real.exp ((vals + t • v) j))) =
      fun t : ℝ ↦ boltzmannLogPartition (vals + t • v) := rfl
  rw [heq] at hlog
  convert hlog using 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [boltzmannProb, mul_div_right_comm]

/-! ### Non-Vacuity and Sharpness Domain Witnesses (`ℝ²` and `Fin 2`) -/

/-- **Concrete `ℝ²` non-vacuity witness for Algorithm 3 and Lemma 5.3**. -/
theorem exists_nontrivial_ogd_caratheodory_witness :
    ∃ (O₀ : Set (EuclideanSpace ℝ (Fin 2))) (g : ℕ → EuclideanSpace ℝ (Fin 2)),
      O₀.Nonempty ∧ IsCompact O₀ ∧ ¬ Convex ℝ O₀ ∧ (∀ a ∈ O₀, ‖a‖ ≤ (1 : ℝ)) ∧ g 0 ≠ 0 ∧
      IsSupportedProbMeasure
        (ogdCaratheodoryDist (fun _ ↦ O₀) g (ogdStepSize 1 1 2) 0 1) O₀ ∧
      (∑ t ∈ Finset.range 2,
          ∫ a, ⟪g t, a⟫ ∂(ogdCaratheodoryDist (fun _ ↦ O₀) g (ogdStepSize 1 1 2) 0 t)) -
        sInf ((fun a ↦ ∑ t ∈ Finset.range 2, ⟪g t, a⟫) ''
          (⋂ _ ∈ Finset.range 2, O₀)) ≤ 2 * Real.sqrt 2 := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  let ne₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  let O₀ : Set (EuclideanSpace ℝ (Fin 2)) := {e₁, e₂, ne₁}
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then e₁ else e₂
  have he₁_mem : e₁ ∈ O₀ := Or.inl rfl
  have hcomp : IsCompact O₀ := (((Set.finite_singleton ne₁).insert e₂).insert e₁).isCompact
  have hnot_conv : ¬ Convex ℝ O₀ := fun hcv ↦ by
    have hmid := hcv he₁_mem (Or.inr (Or.inr rfl)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • e₁ + (1 / 2 : ℝ) • ne₁ = 0 by
      ext i; fin_cases i <;> norm_num [e₁, ne₁]] at hmid
    rcases hmid with h1 | h2 | h3
    · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1; norm_num [e₁] at this
    · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h2; norm_num [e₂] at this
    · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h3; norm_num [ne₁] at this
  have hnorm_e₁ : ‖e₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₁), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [e₁]
  have hnorm_e₂ : ‖e₂‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₂), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [e₂]
  have hnorm_ne₁ : ‖ne₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg ne₁), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [ne₁]
  have hbddA : ∀ a ∈ O₀, ‖a‖ ≤ (1 : ℝ) := by
    rintro a (rfl | rfl | rfl) <;> simp [hnorm_e₁, hnorm_e₂, hnorm_ne₁]
  have hbddG : ∀ t < 2, ‖g t‖ ≤ (1 : ℝ) := fun t _ ↦ by
    by_cases ht : t = 0 <;> simp [g, ht, hnorm_e₁, hnorm_e₂]
  have hg0_ne : g 0 ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [g, e₁] at this
  have hreg := ogdTrajectory_sInf_regret_le (O_seq := fun _ ↦ O₀) g 0 zero_le_one zero_le_one
    (fun _ _ ↦ hcomp) (fun _ _ ↦ hbddA) hbddG ⟨e₁, Set.mem_iInter₂.mpr fun _ _ ↦ he₁_mem⟩
  simp only [integral_inner_ogdCaratheodoryDist] at hreg ⊢
  exact ⟨O₀, g, ⟨e₁, he₁_mem⟩, hcomp, hnot_conv, hbddA, hg0_ne,
    isSupportedProbMeasure_ogdCaratheodoryDist g (ogdStepSize 1 1 2) 0 ⟨e₁, he₁_mem⟩ hcomp,
    by simpa using hreg⟩

/-- **Concrete `Fin 2` witness for the Boltzmann scalar feedback model**
(`sec_extensions.tex:21`). -/
theorem exists_nontrivial_boltzmann_feedback_witness :
    let vals : Fin 2 → ℝ := ![(1 : ℝ), -1]
    boltzmannProb vals 1 < boltzmannProb vals 0 ∧
      ConvexOn ℝ Set.univ (fun v : Fin 2 → ℝ ↦ boltzmannNegLogLikelihood v 0) ∧
      HasDerivAt (fun t : ℝ ↦ boltzmannNegLogLikelihood (Function.update vals 0 t) 0)
        (boltzmannProb vals 0 - 1) (vals 0) ∧
      boltzmannProb vals 0 - 1 < 0 := by
  intro vals
  have hderiv := hasDerivAt_boltzmannNegLogLikelihood_update vals 0 0
  simp only [↓reduceIte] at hderiv
  have hsum := sum_boltzmannProb vals
  rw [Fin.sum_univ_two] at hsum
  exact ⟨boltzmannProb_strictMono_index vals (by norm_num [vals]),
    convexOn_univ_boltzmannNegLogLikelihood 0, hderiv, by linarith [boltzmannProb_pos vals 1]⟩

end Papers.arxiv_2403_04033

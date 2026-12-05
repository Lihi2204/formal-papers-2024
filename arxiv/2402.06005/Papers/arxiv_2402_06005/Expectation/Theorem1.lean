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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2402_06005.Expectation.GraphMoments

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Theorem 1, Corollary 1.1, and Sharpness Counterexamples

Proves Theorem 1 (upper bounds, exact quadratic/quartic rates for `g ≠ 0` and `g = 0`, and
asymptotic fidelity of `ε` and `E[f^2]` relative to `localQuadraticModel`), Supplementary
Corollary 1.1 (Markov cyclic tail bound), the Gaussian `g = 0` variance lower bound, and
sharpness counterexamples (`arXiv:2402.06005v1`, `main.tex:196-248, 1062-1109`).
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

section UpperBounds

private lemma r2_trunc_memLp {T : ℕ} (π : Measure (EuclideanSpace ℝ (Fin T)))
    [IsProbabilityMeasure π] (z g : EuclideanSpace ℝ (Fin T))
    (Hxx : Matrix (Fin T) (Fin T) ℝ) {R : ℝ} (hR : R ≤ 1) :
    let r₂ : EuclideanSpace ℝ (Fin T) → ℝ :=
      fun x ↦ ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
    let u := (Metric.closedBall z R).indicator r₂
    (∀ x, |u x| ≤ ‖g‖ + (1 / 2 : ℝ) * ‖Hxx‖) ∧ MemLp u 2 π := by
  intro r₂ u
  have hbd : ∀ x, |u x| ≤ ‖g‖ + (1 / 2 : ℝ) * ‖Hxx‖ := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall z R
    · have hnx : ‖x - z‖ ≤ 1 :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx : ‖x - z‖ ≤ R).trans hR
      rw [show u x = r₂ x from Set.indicator_of_mem hx _]
      have h1 := (abs_real_inner_le_norm g (x - z)).trans
        (mul_le_of_le_one_right (norm_nonneg g) hnx)
      have h2 := (abs_inner_toEuclideanLin_le Hxx (x - z) (x - z)).trans
        (mul_le_of_le_one_right (norm_nonneg Hxx) (by nlinarith only [hnx, norm_nonneg (x - z)]))
      exact (abs_add_le _ _).trans
        (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith only [h1, h2])
    · rw [show u x = 0 from Set.indicator_of_notMem hx _, abs_zero]; positivity
  exact ⟨hbd, MemLp.of_bound (Measurable.indicator (by fun_prop)
    measurableSet_closedBall).stronglyMeasurable.aestronglyMeasurable
    (‖g‖ + (1 / 2 : ℝ) * ‖Hxx‖)
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)⟩

private lemma covMatrix_sq_rate {T : ℕ} {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hcov : HasQuadraticCovBound π) :
    DecaysAtLeastAs (fun κ ↦ ‖TauCeti.covMatrix (π κ)‖ ^ 2) (fun κ ↦ κ ^ (4 : ℕ)) := by
  rw [hasQuadraticCovBound_def, decaysAtLeastAs_def] at hcov
  rcases hcov with ⟨_, _, C, hC, hbd⟩
  have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0); rw [decaysAtLeastAs_def] at hp4 ⊢
  refine ⟨hp4.1, hp4.2.1, C ^ 2, sq_pos_of_pos hC, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hbd] with κ (_ : 0 < κ) hle
  rw [abs_of_nonneg (norm_nonneg _)] at hle; rw [abs_of_nonneg (sq_nonneg _)]
  have hm := mul_le_mul hle hle (norm_nonneg _) (mul_nonneg hC.le (sq_nonneg κ))
  nlinarith only [hm]

private lemma upper_pair_and_cyclic_bounds {T : ℕ}
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    {B : ℝ} (hB : ∀ x y, |f x y| ≤ B) {z g : EuclideanSpace ℝ (Fin T)}
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))} (hconc : HasTailConcentration π z)
    (hcov : HasQuadraticCovBound π) :
    DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (2 : ℕ)) := by
  have hcov_r := hcov
  rw [hasTailConcentration_def] at hconc; rcases hconc with ⟨hπ_prob, hπ_mem2, hπ_mean, R, hR, hp⟩
  have hlin := hf_quad.linear_error_bound; rw [isQuadraticallyApproximableAt_def] at hf_quad
  rcases hf_quad with ⟨_, _, r, M, hr_pos, hM_nn, hbound⟩
  rcases hlin with ⟨rL, M', hrL_pos, hM'_nn, hboundL⟩
  have hR_nn : ∀ᶠ κ in 𝓝[>] 0, 0 ≤ R κ :=
    eventually_nonneg_of_tail_prob hπ_prob hp fun x ↦ norm_nonneg (x - z)
  have hR_lt : ∀ᶠ κ in 𝓝[>] 0, R κ < min r (min rL 1) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hR.tendsto_zero).eventually
      (gt_mem_nhds (lt_min hr_pos (lt_min hrL_pos zero_lt_one))) |>.mono fun _ h ↦
      (le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using h)
  let C_tr : ℝ := ‖g‖ + (1 / 2 : ℝ) * ‖Hxx‖
  let r₂ : EuclideanSpace ℝ (Fin T) → ℝ :=
    fun x ↦ ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
  let h_q : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ :=
    fun x y ↦ ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ
  have hcyc : DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    let g_bd : ℝ → ℝ := fun κ ↦ 128 * M ^ 2 * R κ ^ 6 +
      2 * ‖Hxy‖ ^ 2 * ‖TauCeti.covMatrix (π κ)‖ ^ 2 +
      2 * (B + 2 * C_tr) ^ 2 * (π κ {x | R κ < ‖x - z‖}).toReal
    have hg_bd : DecaysAtLeastAs g_bd (fun κ ↦ κ ^ (4 : ℕ)) :=
      decaysAtLeastAs_add (decaysAtLeastAs_add (decaysAtLeastAs_const_mul
        (decaysFasterThan_rpow_four_fifths_pow hR).decaysAtLeastAs)
        (decaysAtLeastAs_const_mul (covMatrix_sq_rate hcov)))
        (decaysAtLeastAs_const_mul hp.decaysAtLeastAs)
    refine decaysAtLeastAs_of_eventually_nonneg_le ?_ hg_bd
    filter_upwards [eventually_mem_nhdsWithin, hR_nn, hR_lt] with κ (hκ : 0 < κ) _ hRlt
    have := hπ_prob κ hκ
    have hR1 : R κ ≤ 1 := (lt_min_iff.mp (lt_min_iff.mp hRlt).2).2.le
    obtain ⟨hu_bd, hu_mem⟩ := r2_trunc_memLp (π κ) z g Hxx hR1
    let u := (Metric.closedBall z (R κ)).indicator r₂
    have hhq_int : Integrable (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
        2 * h_q q.1 q.2 ^ 2) ((π κ).prod (π κ)) := by
      have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 2) (π κ) :=
        ((hπ_mem2 κ hκ).sub (memLp_const z)).norm.integrable_sq
      refine (Integrable.mono' ((hsq.mul_prod hsq).const_mul (‖Hxy‖ ^ 2)) (by fun_prop)
        (Eventually.of_forall fun q ↦ ?_)).const_mul 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact ((pow_le_pow_left₀ (abs_nonneg _) (abs_inner_toEuclideanLin_le Hxy (q.1 - z)
        (q.2 - z)) 2).trans_eq (by ring))
    have hsplit := integral_ball_split_bound (π κ) z (R κ)
      ((memLp_uncurry_of_bound (π κ) hf_meas B hB).sub (memLp_sub_prod (π κ) hu_mem)).integrable_sq
      hhq_int
      (128 * M ^ 2 * R κ ^ 6) ((B + 2 * C_tr) ^ 2) (by positivity) (by positivity)
      (fun x hx y hy ↦ by
        have herr := quad_err_closedBall hM_nn (hRlt.trans_le (min_le_left _ _)) hbound hx hy
        have hsp : f x y - (u x - u y) =
            (f x y - localQuadraticModel z g Hxx Hxy x y) + h_q x y := by
          rw [show u x = r₂ x from Set.indicator_of_mem hx _,
            show u y = r₂ y from Set.indicator_of_mem hy _]
          simp only [r₂, h_q, localQuadraticModel_def, inner_sub_right]; ring
        have hsq_e : (f x y - localQuadraticModel z g Hxx Hxy x y) ^ 2 ≤ 64 * M ^ 2 * R κ ^ 6 :=
          (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) herr 2).trans_eq (by ring))
        simp only [Pi.sub_apply, Function.uncurry_apply_pair]; rw [hsp]
        nlinarith only [hsq_e, sq_nonneg ((f x y - localQuadraticModel z g Hxx Hxy x y) - h_q x y)])
      (fun q _ ↦ by
        have hab : |f q.1 q.2 - (u q.1 - u q.2)| ≤ B + 2 * C_tr := (abs_sub _ _).trans
          (add_le_add (hB q.1 q.2) ((abs_sub _ _).trans
            ((add_le_add (hu_bd q.1) (hu_bd q.2)).trans_eq (two_mul C_tr).symm)))
        have hsq_b : (f q.1 q.2 - (u q.1 - u q.2)) ^ 2 ≤ (B + 2 * C_tr) ^ 2 :=
          (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hab 2)
        change (f q.1 q.2 - (u q.1 - u q.2)) ^ 2 ≤ (B + 2 * C_tr) ^ 2 + 2 * h_q q.1 q.2 ^ 2
        linarith only [hsq_b, sq_nonneg (h_q q.1 q.2)])
    have hhq_eq : ∫ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T), 2 * h_q q.1 q.2 ^ 2
        ∂((π κ).prod (π κ)) ≤ 2 * ‖Hxy‖ ^ 2 * ‖TauCeti.covMatrix (π κ)‖ ^ 2 := by
      rw [integral_const_mul, ← integral_finTwo_eq_prod (π κ) (fun x y ↦ h_q x y ^ 2),
        integral_quad_cyclic_eq_frobenius_inner (hπ_mem2 κ hκ) (hπ_mean κ hκ) Hxy]
      nlinarith only [frob_inner_cov_le_norm Hxy (TauCeti.covMatrix (π κ))]
    have hvar := hhd_variational_le hf_skew (memLp_uncurry_of_bound (π κ) hf_meas B hB) hu_mem
    rw [integral_finTwo_eq_prod (π κ) (fun x y ↦ (f x y - (u x - u y)) ^ 2)] at hvar
    exact ⟨integral_nonneg fun _ ↦ sq_nonneg _,
      hvar.trans (hsplit.trans (by dsimp only [g_bd]; linarith only [hhq_eq]))⟩
  refine ⟨hcyc, ?_⟩
  rw [hasQuadraticCovBound_def] at hcov_r
  let g_bd2 : ℝ → ℝ := fun κ ↦ 32 * M' ^ 2 * R κ ^ 4 +
    4 * ‖g‖ ^ 2 * ‖TauCeti.covMatrix (π κ)‖ + 2 * B ^ 2 * (π κ {x | R κ < ‖x - z‖}).toReal
  refine decaysAtLeastAs_of_eventually_nonneg_le ?_ (decaysAtLeastAs_add (decaysAtLeastAs_add
    (decaysAtLeastAs_const_mul (decaysFasterThan_rpow_four_fifths_pow_four hR).decaysAtLeastAs)
    (decaysAtLeastAs_const_mul hcov_r))
    (decaysAtLeastAs_const_mul (decaysFasterThan_pow_two_of_pow_four hp).decaysAtLeastAs) :
    DecaysAtLeastAs g_bd2 (fun κ ↦ κ ^ (2 : ℕ)))
  filter_upwards [eventually_mem_nhdsWithin, hR_nn, hR_lt] with κ (hκ : 0 < κ) _ hRlt
  have := hπ_prob κ hκ; have h1 := memLp_inner_sub (hπ_mem2 κ hκ) g z
  have hg_mem : MemLp (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
      ⟪g, q.1 - q.2⟫_ℝ) 2 ((π κ).prod (π κ)) := by
    simpa [show ∀ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T),
        ⟪g, q.1 - q.2⟫_ℝ = ⟪g, q.1 - z⟫_ℝ - ⟪g, q.2 - z⟫_ℝ from
      fun q ↦ by rw [← inner_sub_right, sub_sub_sub_cancel_right]] using memLp_sub_prod (π κ) h1
  have hsplit := integral_ball_split_bound (π κ) z (R κ)
    (memLp_uncurry_of_bound (π κ) hf_meas B hB).integrable_sq (hg_mem.integrable_sq.const_mul 2)
    (32 * M' ^ 2 * R κ ^ 4) (B ^ 2) (by positivity) (by positivity)
    (fun x hx y hy ↦ by
      have hx' : ‖x - z‖ ≤ R κ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hy' : ‖y - z‖ ≤ R κ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have hrL_lt : R κ < rL := hRlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have herr := hboundL x (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith only [hx',
        hrL_lt]))
        y (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith only [hy', hrL_lt]))
      rw [localLinearModel_def] at herr
      have h2 := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (by linarith only [hx', hy'] : ‖x - z‖ + ‖y - z‖ ≤ 2 * R κ) 2
      have h1 := (abs_sub_abs_le_abs_sub (f x y) ⟪g, x - y⟫_ℝ).trans
        (herr.trans (mul_le_mul_of_nonneg_left h2 hM'_nn))
      have ha : |f x y| ≤ |⟪g, x - y⟫_ℝ| + 4 * M' * R κ ^ 2 := by linarith only [h1]
      have h2' := pow_le_pow_left₀ (abs_nonneg _) ha 2
      simp only [Function.uncurry_apply_pair]
      nlinarith only [h2', sq_abs (f x y), sq_abs ⟪g, x - y⟫_ℝ,
        sq_nonneg (|⟪g, x - y⟫_ℝ| - 4 * M' * R κ ^ 2)])
    (fun q _ ↦ by
      have hfb : f q.1 q.2 ^ 2 ≤ B ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hB q.1 q.2) 2)
      change f q.1 q.2 ^ 2 ≤ B ^ 2 + 2 * ⟪g, q.1 - q.2⟫_ℝ ^ 2
      linarith only [hfb, sq_nonneg ⟪g, q.1 - q.2⟫_ℝ])
  have hlin_int : ∫ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T), 2 * ⟪g, q.1 -
    q.2⟫_ℝ ^ 2
      ∂((π κ).prod (π κ)) ≤ 4 * ‖g‖ ^ 2 * ‖TauCeti.covMatrix (π κ)‖ := by
    rw [integral_const_mul, show (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
        ⟪g, q.1 - q.2⟫_ℝ ^ 2) = fun q ↦ (⟪g, q.1 - z⟫_ℝ - ⟪g, q.2 - z⟫_ℝ) ^ 2 from funext fun q ↦ by
      rw [← inner_sub_right, sub_sub_sub_cancel_right], integral_diff_sq_eq_two_variance h1,
      variance_of_integral_eq_zero h1.aemeasurable
        (integral_inner_sub_zero (hπ_mem2 κ hκ) (hπ_mean κ hκ) g),
      integral_inner_covMatrix_apply (hπ_mem2 κ hκ) (hπ_mean κ hκ) g]
    nlinarith only
      [(le_abs_self _).trans (abs_inner_toEuclideanLin_le (TauCeti.covMatrix (π κ)) g g)]
  refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
  rw [integral_finTwo_eq_prod (π κ) (fun x y ↦ f x y ^ 2)]
  exact hsplit.trans (by linarith only [hlin_int])

/-- Upper bounds of Theorem 1 (`main.tex:196-225, 1062-1088`): under quadratic approximability,
tail concentration, and quadratic covariance scaling, `E[h^2], E[‖F_c‖^2] = O_≤(κ^4)` and
`E[f^2], E[‖F‖^2], E[‖F_t‖^2] = O_≤(κ^2)`. -/
theorem theorem1_upper_bounds {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) {z g : EuclideanSpace ℝ (Fin T)}
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))} (hconc : HasTailConcentration π z)
    (hcov : HasQuadraticCovBound π) :
    DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (2 : ℕ)) ∧
    DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (2 : ℕ)) ∧
    DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (2 : ℕ)) := by
  rcases hB with ⟨B, _, hB_bd⟩
  have hup := upper_pair_and_cyclic_bounds hf_skew hf_meas hB_bd hf_quad hconc hcov
  have hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ) := by
    rw [hasTailConcentration_def] at hconc; exact hconc.1
  have hFc : DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    refine decaysAtLeastAs_of_eventually_nonneg_le ?_
      (decaysAtLeastAs_const_mul (c := (Fintype.card G.Dart : ℝ)) hup.1)
    filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hprob κ hκ
    exact ⟨integral_nonneg fun _ ↦ sq_nonneg _,
      expected_edgeFlowCyclic_norm_sq_le G (π κ) hf_skew
        (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd)⟩
  have hFFt := decaysAtLeastAs_edgeFlow_of_pair G hf_skew hf_meas hB_bd hprob hup.2
  exact ⟨hup.1, hFc, hup.2, hFFt.1, hFFt.2⟩

/-- Quartic upper bounds of Theorem 1 when the local gradient vanishes (`g = 0`):
`E[f^2], E[‖F‖^2], E[‖F_t‖^2] = O_≤(κ^4)`. -/
theorem theorem1_upper_bounds_grad_zero {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) {z : EuclideanSpace ℝ (Fin T)}
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hf_quad : IsQuadraticallyApproximableAt f z 0 Hxx Hxy)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))} (hconc : HasTailConcentration π z)
    (hπ4 : ∀ κ, 0 < κ → MemLp id 4 (π κ))
    (h4_bound : DecaysAtLeastAs (fun κ ↦ ∫ x, ‖x - z‖ ^ 4 ∂(π κ)) (fun κ ↦ κ ^ (4 : ℕ))) :
    DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
  rcases hB with ⟨B, _, hB_bd⟩
  rw [hasTailConcentration_def] at hconc; rcases hconc with ⟨hπ_prob, _, _, R, hR, hp⟩
  rw [isQuadraticallyApproximableAt_def] at hf_quad; rcases hf_quad with ⟨_, _, r, M, hr_pos, hM_nn,
    hbound⟩
  have hR_lt : ∀ᶠ κ in 𝓝[>] 0, R κ < r :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hR.tendsto_zero).eventually (gt_mem_nhds hr_pos) |>.mono
      fun _ h ↦ (le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using h)
  let Cq : ℝ := (1 / 2 : ℝ) * ‖Hxx‖ + ‖Hxy‖
  let g_bd : ℝ → ℝ := fun κ ↦ 128 * M ^ 2 * R κ ^ 6 +
    8 * Cq ^ 2 * (∫ x, ‖x - z‖ ^ 4 ∂(π κ)) + 2 * B ^ 2 * (π κ {x | R κ < ‖x - z‖}).toReal
  have hf_bd : DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) := by
    refine decaysAtLeastAs_of_eventually_nonneg_le ?_ (decaysAtLeastAs_add (decaysAtLeastAs_add
      (decaysAtLeastAs_const_mul (decaysFasterThan_rpow_four_fifths_pow hR).decaysAtLeastAs)
      (decaysAtLeastAs_const_mul h4_bound)) (decaysAtLeastAs_const_mul hp.decaysAtLeastAs) :
      DecaysAtLeastAs g_bd (fun κ ↦ κ ^ (4 : ℕ)))
    filter_upwards [eventually_mem_nhdsWithin, eventually_nonneg_of_tail_prob hπ_prob hp
      fun x ↦ norm_nonneg (x - z), hR_lt] with κ (hκ : 0 < κ) _ hRlt
    have := hπ_prob κ hκ
    have h4_int : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 4) (π κ) := by
      simpa only [show ∀ x : EuclideanSpace ℝ (Fin T), (‖x - z‖ ^ 2) ^ 2 = ‖x - z‖ ^ 4 from
        fun _ ↦ by ring] using (memLp_sq_norm_sub_of_memLp4 (π κ) (hπ4 κ hκ) z).integrable_sq
    have hsplit := integral_ball_split_bound (π κ) z (R κ)
      (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd).integrable_sq
      (((h4_int.comp_fst (π κ)).add (h4_int.comp_snd (π κ))).const_mul (4 * Cq ^ 2))
      (128 * M ^ 2 * R κ ^ 6) (B ^ 2) (by positivity) (by positivity)
      (fun x hx y hy ↦ by
        have herr := quad_err_closedBall hM_nn hRlt hbound hx hy
        have hq := abs_localQuadraticModel_grad_zero_le z Hxx Hxy x y
        have ha : |f x y| ≤ Cq * (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) + 8 * M * R κ ^ 3 := by
          dsimp only [Cq]; linarith only [(abs_sub_abs_le_abs_sub (f x y) _).trans herr, hq]
        have hsq := (sq_abs (f x y)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ha 2)
        have h4 : (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) ^ 2 ≤ 2 * (‖x - z‖ ^ 4 + ‖y - z‖ ^ 4) := by
          nlinarith only [sq_nonneg (‖x - z‖ ^ 2 - ‖y - z‖ ^ 2)]
        simp only [Function.uncurry_apply_pair, Pi.add_apply]
        nlinarith only [hsq, h4, sq_nonneg (Cq * (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) - 8 * M * R κ ^ 3),
          sq_nonneg Cq])
      (fun q _ ↦ by
        have hfb : f q.1 q.2 ^ 2 ≤ B ^ 2 :=
          (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hB_bd q.1 q.2) 2)
        change f q.1 q.2 ^ 2 ≤ B ^ 2 + 4 * Cq ^ 2 * (‖q.1 - z‖ ^ 4 + ‖q.2 - z‖ ^ 4)
        linarith only [hfb, mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Cq ^ 2)
          (add_nonneg (pow_nonneg (norm_nonneg (q.1 - z)) 4)
            (pow_nonneg (norm_nonneg (q.2 - z)) 4))])
    have hi4 : ∫ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T),
        4 * Cq ^ 2 * (‖q.1 - z‖ ^ 4 + ‖q.2 - z‖ ^ 4) ∂((π κ).prod (π κ)) =
        8 * Cq ^ 2 * ∫ x, ‖x - z‖ ^ 4 ∂(π κ) := by
      rw [integral_const_mul, integral_add (h4_int.comp_fst (π κ)) (h4_int.comp_snd (π κ)),
        integral_prod (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦ ‖q.1 - z‖ ^ 4)
          (h4_int.comp_fst (π κ)),
        integral_prod_symm (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
          ‖q.2 - z‖ ^ 4) (h4_int.comp_snd (π κ))]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
    rw [integral_finTwo_eq_prod (π κ) (fun x y ↦ f x y ^ 2)]
    dsimp only [Pi.add_apply] at hsplit
    have hsplit' : ∫ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T),
        f q.1 q.2 ^ 2 ∂((π κ).prod (π κ)) ≤
        128 * M ^ 2 * R κ ^ 6 +
          ∫ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T),
            4 * Cq ^ 2 * (‖q.1 - z‖ ^ 4 + ‖q.2 - z‖ ^ 4) ∂((π κ).prod (π κ)) +
          2 * B ^ 2 * ((π κ) {x | R κ < ‖x - z‖}).toReal := hsplit
    linarith only [hsplit', hi4]
  have hFFt := decaysAtLeastAs_edgeFlow_of_pair G hf_skew hf_meas hB_bd hπ_prob hf_bd
  exact ⟨hf_bd, hFFt.1, hFFt.2⟩

end UpperBounds

section QuadraticErrorsAndExactRates

private lemma quad_cyclic_and_rating_errors {T : ℕ}
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    {B : ℝ} (hB : ∀ x y, |f x y| ≤ B) {z g : EuclideanSpace ℝ (Fin T)}
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))} {R : ℝ → ℝ}
    (hπ_prob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) (hπ_mem2 : ∀ κ, 0 < κ → MemLp id 2 (π κ))
    (hπ4 : ∀ κ, 0 < κ → MemLp id 4 (π κ)) (hπ_mean : ∀ κ, 0 < κ → ∫ x, x ∂(π κ) = z)
    (hR : DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)))
    (hp : DecaysFasterThan (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ)))
    (htail4 : DecaysFasterThan (fun κ ↦ ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 4 ∂(π κ))
      (fun κ ↦ κ ^ (4 : ℕ))) (hcov : HasQuadraticCovBound π) :
    let h_q : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ :=
      fun x y ↦ ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ
    let r₂ : EuclideanSpace ℝ (Fin T) → ℝ :=
      fun x ↦ ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
    DecaysFasterThan (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      (hhdCyclicResidual (π κ) f (p 0) (p 1) - h_q (p 0) (p 1)) ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
      ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysFasterThan (fun κ ↦ variance (fun x ↦ hhdMarginalRating (π κ) f x - r₂ x) (π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
  intro h_q r₂; rw [isQuadraticallyApproximableAt_def] at hf_quad
  rcases hf_quad with ⟨_, hHxy_skew, r, M, hr_pos, hM_nn, hbound⟩
  have hR_nn : ∀ᶠ κ in 𝓝[>] 0, 0 ≤ R κ :=
    eventually_nonneg_of_tail_prob hπ_prob hp fun x ↦ norm_nonneg (x - z)
  have hR_lt : ∀ᶠ κ in 𝓝[>] 0, R κ < min r 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hR.tendsto_zero).eventually
      (gt_mem_nhds (lt_min hr_pos zero_lt_one)) |>.mono fun _ h ↦
      (le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using h)
  have hcov_one : ∀ᶠ κ in 𝓝[>] 0, ‖TauCeti.covMatrix (π κ)‖ ≤ 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp
      (decaysAtLeastAs_tendsto_zero ((hasQuadraticCovBound_def π).mp hcov))).eventually
      (gt_mem_nhds zero_lt_one) |>.mono fun _ h ↦ by
      rw [Real.norm_eq_abs] at h; exact ((le_abs_self _).trans_lt h).le
  have htail2 : DecaysFasterThan (fun κ ↦ ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 2 ∂(π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    refine decaysFasterThan_of_eventually_nonneg_le ?_ (decaysFasterThan_add hp htail4)
    filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hπ_prob κ hκ
    have h4 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 4)
        {x | R κ < ‖x - z‖} (π κ) := by
      simpa only [show ∀ x : EuclideanSpace ℝ (Fin T), (‖x - z‖ ^ 2) ^ 2 = ‖x - z‖ ^ 4 from
        fun _ ↦ by ring] using
        (memLp_sq_norm_sub_of_memLp4 (π κ) (hπ4 κ hκ) z).integrable_sq.integrableOn
    have h2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 2)
        {x | R κ < ‖x - z‖} (π κ) :=
      ((memLp_sq_norm_sub_of_memLp4 (π κ) (hπ4 κ hκ) z).integrable one_le_two).integrableOn
    have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin T) ↦ (1 : ℝ))
        {x | R κ < ‖x - z‖} (π κ) := (integrable_const (1 : ℝ)).integrableOn
    have hle := setIntegral_mono_on h2 (h1.add h4) (measurableSet_lt measurable_const (by fun_prop))
      fun x _ ↦ by dsimp only [Pi.add_apply]; nlinarith only [sq_nonneg (‖x - z‖ ^ 2 - 1)]
    dsimp only [Pi.add_apply] at hle
    rw [integral_add h1 h4, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hle
    exact ⟨setIntegral_nonneg (measurableSet_lt measurable_const (by fun_prop))
      fun _ _ ↦ sq_nonneg _,
      hle⟩
  let C_tr : ℝ := ‖g‖ + (1 / 2 : ℝ) * ‖Hxx‖
  let u : ℝ → EuclideanSpace ℝ (Fin T) → ℝ := fun κ x ↦ (Metric.closedBall z (R κ)).indicator r₂ x
  let g_err : ℝ → ℝ := fun κ ↦ 64 * M ^ 2 * R κ ^ 6 +
    4 * (B + 2 * C_tr) ^ 2 * (π κ {x | R κ < ‖x - z‖}).toReal +
    4 * ‖Hxy‖ ^ 2 * (∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 2 ∂(π κ)) * (∫ y, ‖y - z‖ ^ 2 ∂(π κ))
  have hg_tail : DecaysFasterThan (fun κ ↦ 4 * ‖Hxy‖ ^ 2 *
      (∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 2 ∂(π κ)) * (∫ y, ‖y - z‖ ^ 2 ∂(π κ)))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    refine decaysFasterThan_of_eventually_nonneg_le ?_
      (decaysFasterThan_const_mul (c := 4 * ‖Hxy‖ ^ 2 * (T : ℝ)) htail2)
    filter_upwards [eventually_mem_nhdsWithin, hcov_one] with κ (hκ : 0 < κ) hc1
    have := hπ_prob κ hκ
    have ht_nn : 0 ≤ ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 2 ∂(π κ) :=
      setIntegral_nonneg (measurableSet_lt measurable_const (by fun_prop)) fun _ _ ↦ sq_nonneg _
    have hy_le : ∫ y, ‖y - z‖ ^ 2 ∂(π κ) ≤ (T : ℝ) :=
      (integral_norm_sub_sq_le_cov (hπ_mem2 κ hκ) (hπ_mean κ hκ)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg T) hc1)
    have hy_nn : 0 ≤ ∫ y, ‖y - z‖ ^ 2 ∂(π κ) := integral_nonneg fun _ ↦ sq_nonneg _
    exact ⟨by positivity, by
      calc (4 * ‖Hxy‖ ^ 2 * ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 2 ∂(π κ)) *
              (∫ y, ‖y - z‖ ^ 2 ∂(π κ))
          ≤ (4 * ‖Hxy‖ ^ 2 * ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 2 ∂(π κ)) * (T : ℝ) :=
            mul_le_mul_of_nonneg_left hy_le (by positivity)
        _ = 4 * ‖Hxy‖ ^ 2 * (T : ℝ) *
              ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 2 ∂(π κ) := by ring⟩
  have hg_err : DecaysFasterThan g_err (fun κ ↦ κ ^ (4 : ℕ)) :=
    decaysFasterThan_add (decaysFasterThan_add (decaysFasterThan_const_mul
      (decaysFasterThan_rpow_four_fifths_pow hR)) (decaysFasterThan_const_mul hp)) hg_tail
  have hhq_eq_qm : h_q = localQuadraticModel z 0 0 Hxy := by
    ext x y; simp only [h_q, localQuadraticModel_def, inner_zero_left, zero_add]
    have h0 : ∀ w, ⟪w - z, (0 : Matrix (Fin T) (Fin T) ℝ).toEuclideanLin (w - z)⟫_ℝ = 0 :=
      fun _ ↦ by simp
    rw [h0 x, h0 y]; ring
  have hhq_skew : IsSkewSymmetric h_q :=
    hhq_eq_qm ▸ localQuadraticModel_isSkewSymmetric z 0 hHxy_skew
  have hkey : ∀ᶠ κ in 𝓝[>] 0, ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      (hhdCyclicResidual (π κ) f (p 0) (p 1) - h_q (p 0) (p 1)) ^ 2 ∂(Measure.pi fun _ ↦ π κ) +
      2 * variance (fun x ↦ hhdMarginalRating (π κ) f x - u κ x) (π κ) ≤ g_err κ := by
    filter_upwards [eventually_mem_nhdsWithin, hR_nn, hR_lt] with κ (hκ : 0 < κ) _ hRlt
    have := hπ_prob κ hκ; let S : Set (EuclideanSpace ℝ (Fin T)) := Metric.closedBall z (R κ)
    have hSc_eq : Sᶜ = {x | R κ < ‖x - z‖} := by
      ext x; simp [S, Metric.mem_closedBall, dist_eq_norm]
    have hSc_meas : MeasurableSet Sᶜ := measurableSet_closedBall.compl
    obtain ⟨hu_bd, hu_mem⟩ := r2_trunc_memLp (π κ) z g Hxx (lt_min_iff.mp hRlt).2.le
    have hf_mem := memLp_uncurry_of_bound (π κ) hf_meas B hB
    have hhq_mem : MemLp (Function.uncurry h_q) 2 ((π κ).prod (π κ)) := by
      rw [hhq_eq_qm]; exact localQuadraticModel_memLp (hπ4 κ hκ) z 0 0 Hxy
    let φ : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ := fun x y ↦ f x y - h_q x y
    have hφ_skew : IsSkewSymmetric φ := isSkewSymmetric_iff.mpr fun x y ↦ by
      simp only [φ, hf_skew.neg_swap x y, hhq_skew.neg_swap x y]; ring
    have hid := hhd_variational_identity hφ_skew (hf_mem.sub hhq_mem) hu_mem
    have hq_quad := lemma1_quadratic_centered (hπ_mem2 κ hκ) (hπ_mean κ hκ) 0
      Matrix.isSymm_zero hHxy_skew
    have hr_φ : ∀ x, hhdMarginalRating (π κ) φ x = hhdMarginalRating (π κ) f x := fun x ↦ by
      have hfx : Integrable (fun y ↦ f x y) (π κ) := Integrable.of_bound
        ((hf_meas.comp measurable_prodMk_left).stronglyMeasurable.aestronglyMeasurable) B
        (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hB x y)
      have hqx : Integrable (fun y ↦ h_q x y) (π κ) :=
        ((innerSL ℝ (x - z)).comp Hxy.toEuclideanLin.toContinuousLinearMap).integrable_comp
          (((hπ_mem2 κ hκ).sub (memLp_const z)).integrable one_le_two)
      have hq0 : ∫ y, h_q x y ∂(π κ) = 0 := by
        have hthis := hq_quad.2.1 x
        simp only [← hhq_eq_qm, hhdMarginalRating_def, inner_zero_left, zero_add] at hthis
        simpa using hthis
      rw [hhdMarginalRating_def, hhdMarginalRating_def]; simp only [φ]
      rw [integral_sub hfx hqx, hq0, sub_zero]
    have hh_φ : ∀ x y, hhdCyclicResidual (π κ) φ x y = hhdCyclicResidual (π κ) f x y - h_q x y :=
      fun x y ↦ by simp only [hhdCyclicResidual_def, hr_φ, φ]; ring
    have hvar_eq : variance (fun x ↦ hhdMarginalRating (π κ) φ x - (u κ x - ∫ y, u κ y ∂(π κ)))
        (π κ) = variance (fun x ↦ hhdMarginalRating (π κ) f x - u κ x) (π κ) := by
      simp_rw [hr_φ]
      rw [show (fun x ↦ hhdMarginalRating (π κ) f x - (u κ x - ∫ y, u κ y ∂(π κ))) =
          fun x ↦ (hhdMarginalRating (π κ) f x - u κ x) - (-∫ y, u κ y ∂(π κ)) from
        funext fun _ ↦ by ring]
      exact variance_sub_const ((hhdMarginalRating_memLp hf_mem).sub hu_mem).aestronglyMeasurable _
    have hG_a : Integrable (Sᶜ.indicator (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 2)) (π κ) :=
      ((memLp_sq_norm_sub_of_memLp4 (π κ) (hπ4 κ hκ) z).integrable one_le_two).indicator hSc_meas
    have hG_b : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 2) (π κ) :=
      (memLp_sq_norm_sub_of_memLp4 (π κ) (hπ4 κ hκ) z).integrable one_le_two
    let G : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) → ℝ := fun q ↦
      2 * ‖Hxy‖ ^ 2 * (Sᶜ.indicator (fun x ↦ ‖x - z‖ ^ 2) q.1 * ‖q.2 - z‖ ^ 2 +
        ‖q.1 - z‖ ^ 2 * Sᶜ.indicator (fun y ↦ ‖y - z‖ ^ 2) q.2)
    have hG_nn : ∀ q, 0 ≤ G q := fun q ↦ mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)))
    have hsplit := integral_ball_split_bound (π κ) z (R κ)
      ((hf_mem.sub hhq_mem).sub (memLp_sub_prod (π κ) hu_mem)).integrable_sq
      (((hG_a.mul_prod hG_b).add (hG_b.mul_prod hG_a)).const_mul _)
      (64 * M ^ 2 * R κ ^ 6) (2 * (B + 2 * C_tr) ^ 2) (by positivity) (by positivity)
      (fun x hx y hy ↦ by
        have herr := quad_err_closedBall hM_nn (hRlt.trans_le (min_le_left _ _)) hbound hx hy
        have hsp : (f x y - h_q x y) - (u κ x - u κ y) =
            f x y - localQuadraticModel z g Hxx Hxy x y := by
          simp only [u, Set.indicator_of_mem hx, Set.indicator_of_mem hy, r₂, h_q,
            localQuadraticModel_def, inner_sub_right]; ring
        have hsq_e : (f x y - localQuadraticModel z g Hxx Hxy x y) ^ 2 ≤ 64 * M ^ 2 * R κ ^ 6 :=
          (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) herr 2).trans_eq (by ring))
        change ((f x y - h_q x y) - (u κ x - u κ y)) ^ 2 ≤ 64 * M ^ 2 * R κ ^ 6 + G (x, y)
        rw [hsp]; linarith only [hsq_e, hG_nn (x, y)])
      (fun q hq ↦ by
        have hab : |(f q.1 q.2 - h_q q.1 q.2) - (u κ q.1 - u κ q.2)| ≤
            B + 2 * C_tr + |h_q q.1 q.2| := by
          have h1 : |f q.1 q.2 - (u κ q.1 - u κ q.2)| ≤ B + 2 * C_tr := (abs_sub _ _).trans
            (add_le_add (hB q.1 q.2) ((abs_sub _ _).trans
              ((add_le_add (hu_bd q.1) (hu_bd q.2)).trans_eq (two_mul C_tr).symm)))
          rw [show (f q.1 q.2 - h_q q.1 q.2) - (u κ q.1 - u κ q.2) =
            (f q.1 q.2 - (u κ q.1 - u κ q.2)) - h_q q.1 q.2 by ring]
          exact (abs_sub _ _).trans (add_le_add h1 le_rfl)
        have hsq_b : ((f q.1 q.2 - h_q q.1 q.2) - (u κ q.1 - u κ q.2)) ^ 2 ≤
            2 * (B + 2 * C_tr) ^ 2 + 2 * h_q q.1 q.2 ^ 2 := by
          rw [← sq_abs]; have h2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          nlinarith only [h2, sq_nonneg ((B + 2 * C_tr) - |h_q q.1 q.2|), sq_abs (h_q q.1 q.2)]
        have hq_le : h_q q.1 q.2 ^ 2 ≤ ‖Hxy‖ ^ 2 * (‖q.1 - z‖ ^ 2 * ‖q.2 - z‖ ^ 2) := by
          rw [← sq_abs]
          exact ((pow_le_pow_left₀ (abs_nonneg _) (abs_inner_toEuclideanLin_le Hxy (q.1 - z)
            (q.2 - z)) 2).trans_eq (by ring))
        have hG_ge : 2 * h_q q.1 q.2 ^ 2 ≤ G q := by
          rw [not_and_or] at hq; rcases hq with h1 | h2
          · have hnn : 0 ≤ ‖q.1 - z‖ ^ 2 * Sᶜ.indicator (fun y ↦ ‖y - z‖ ^ 2) q.2 :=
              mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
            calc 2 * h_q q.1 q.2 ^ 2 ≤ 2 * ‖Hxy‖ ^ 2 * (‖q.1 - z‖ ^ 2 * ‖q.2 - z‖ ^ 2) :=
                  (mul_le_mul_of_nonneg_left hq_le (by norm_num)).trans_eq (by ring)
              _ = 2 * ‖Hxy‖ ^ 2 * (Sᶜ.indicator (fun x ↦ ‖x - z‖ ^ 2) q.1 * ‖q.2 - z‖ ^ 2) := by
                  rw [Set.indicator_of_mem h1]
              _ ≤ G q := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn) (by positivity)
          · have hnn : 0 ≤ Sᶜ.indicator (fun x ↦ ‖x - z‖ ^ 2) q.1 * ‖q.2 - z‖ ^ 2 :=
              mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (sq_nonneg _)
            calc 2 * h_q q.1 q.2 ^ 2 ≤ 2 * ‖Hxy‖ ^ 2 * (‖q.1 - z‖ ^ 2 * ‖q.2 - z‖ ^ 2) :=
                  (mul_le_mul_of_nonneg_left hq_le (by norm_num)).trans_eq (by ring)
              _ = 2 * ‖Hxy‖ ^ 2 * (‖q.1 - z‖ ^ 2 * Sᶜ.indicator (fun y ↦ ‖y - z‖ ^ 2) q.2) := by
                  rw [Set.indicator_of_mem h2]
              _ ≤ G q := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn) (by positivity)
        change ((f q.1 q.2 - h_q q.1 q.2) - (u κ q.1 - u κ q.2)) ^ 2 ≤
          2 * (B + 2 * C_tr) ^ 2 + G q
        linarith only [hsq_b, hG_ge])
    have hG_val : ∫ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T),
      G q ∂((π κ).prod (π κ)) =
        4 * ‖Hxy‖ ^ 2 * (∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 2 ∂(π κ)) *
          (∫ y, ‖y - z‖ ^ 2 ∂(π κ)) := by
      simp only [G]
      rw [integral_const_mul, integral_add (hG_a.mul_prod hG_b) (hG_b.mul_prod hG_a),
        integral_prod_mul (Sᶜ.indicator fun x ↦ ‖x - z‖ ^ 2) (fun y ↦ ‖y - z‖ ^ 2),
        integral_prod_mul (fun x ↦ ‖x - z‖ ^ 2) (Sᶜ.indicator fun y ↦ ‖y - z‖ ^ 2),
        integral_indicator hSc_meas, hSc_eq]; ring
    simp_rw [hh_φ] at hid
    dsimp only [φ, Function.uncurry_apply_pair, Pi.sub_apply, Pi.add_apply] at hid hsplit
    rw [integral_finTwo_eq_prod (π κ) (fun x y ↦ (φ x y - (u κ x - u κ y)) ^ 2)] at hid
    have hsplit' : ∫ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T),
        (φ q.1 q.2 - (u κ q.1 - u κ q.2)) ^ 2 ∂((π κ).prod (π κ)) ≤
        64 * M ^ 2 * R κ ^ 6 + ∫ q, G q ∂((π κ).prod (π κ)) +
          2 * (2 * (B + 2 * C_tr) ^ 2) * ((π κ) {x | R κ < ‖x - z‖}).toReal := hsplit
    dsimp only [g_err]; linarith only [hid, hvar_eq, hsplit', hG_val]
  have hconc1 : DecaysFasterThan (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      (hhdCyclicResidual (π κ) f (p 0) (p 1) - h_q (p 0) (p 1)) ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    refine decaysFasterThan_of_eventually_nonneg_le ?_ hg_err
    filter_upwards [eventually_mem_nhdsWithin, hkey] with κ (hκ : 0 < κ) hk
    have := hπ_prob κ hκ
    exact ⟨integral_nonneg fun _ ↦ sq_nonneg _,
      by linarith only [hk, variance_nonneg (fun x ↦ hhdMarginalRating (π κ) f x - u κ x) (π κ)]⟩
  have hconc2 : DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
      ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ)) := by
    have hhq_rate : DecaysAtLeastAs
      (fun κ ↦ ∫ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T),
        ‖h_q q.1 q.2‖ ^ 2 ∂((π κ).prod (π κ))) (fun κ ↦ κ ^ (4 : ℕ)) := by
      refine decaysAtLeastAs_of_eventually_nonneg_le ?_
        (decaysAtLeastAs_const_mul (c := ‖Hxy‖ ^ 2) (covMatrix_sq_rate hcov))
      filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
      have := hπ_prob κ hκ
      simp_rw [Real.norm_eq_abs, sq_abs, ← integral_finTwo_eq_prod (π κ) (fun x y ↦ h_q x y ^ 2)]
      rw [integral_quad_cyclic_eq_frobenius_inner (hπ_mem2 κ hκ) (hπ_mean κ hκ) Hxy]
      exact ⟨(integral_quad_cyclic_eq_frobenius_inner (hπ_mem2 κ hκ) (hπ_mean κ hκ) Hxy).symm ▸
        integral_nonneg fun _ ↦ sq_nonneg _, frob_inner_cov_le_norm Hxy (TauCeti.covMatrix (π κ))⟩
    have ha_mem : ∀ᶠ κ in 𝓝[>] 0,
      MemLp (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
        hhdCyclicResidual (π κ) f q.1 q.2) 2 ((π κ).prod (π κ)) :=
      eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦
        let _ := hπ_prob κ hκ; hhdCyclicResidual_memLp (memLp_uncurry_of_bound (π κ) hf_meas B hB)
    have hb_mem : ∀ᶠ κ in 𝓝[>] 0,
      MemLp (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
        h_q q.1 q.2) 2 ((π κ).prod (π κ)) :=
      eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
        have := hπ_prob κ hκ; rw [hhq_eq_qm]; exact localQuadraticModel_memLp (hπ4 κ hκ) z 0 0 Hxy
    have hdiff_prod : DecaysFasterThan (fun κ ↦
        ∫ q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T),
          ‖hhdCyclicResidual (π κ) f q.1 q.2 - h_q q.1 q.2‖ ^ 2 ∂((π κ).prod (π κ)))
        (fun κ ↦ κ ^ (4 : ℕ)) :=
      decaysFasterThan_congr hconc1 (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
        have := hπ_prob κ hκ
        simp_rw [Real.norm_eq_abs, sq_abs]
        exact integral_finTwo_eq_prod (π κ) (fun x y ↦ (hhdCyclicResidual (π κ) f x y -
          h_q x y) ^ 2))
    exact decaysFasterThan_congr
      (decaysFasterThan_integral_norm_sq_sub ha_mem hb_mem hhq_rate hdiff_prod)
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
        have := hπ_prob κ hκ; simp_rw [Real.norm_eq_abs, sq_abs]
        rw [← integral_finTwo_eq_prod (π κ) (fun x y ↦ hhdCyclicResidual (π κ) f x y ^ 2),
          ← integral_finTwo_eq_prod (π κ) (fun x y ↦ h_q x y ^ 2),
          integral_quad_cyclic_eq_frobenius_inner (hπ_mem2 κ hκ) (hπ_mean κ hκ) Hxy])
  have hvar_u : DecaysFasterThan (fun κ ↦ variance (fun x ↦ hhdMarginalRating (π κ) f x -
    u κ x) (π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    refine decaysFasterThan_of_eventually_nonneg_le ?_ (decaysFasterThan_const_mul (c :=
      1 / 2) hg_err)
    filter_upwards [eventually_mem_nhdsWithin, hkey] with κ (hκ : 0 < κ) hk
    have := hπ_prob κ hκ
    have hnn : 0 ≤ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
        (hhdCyclicResidual (π κ) f (p 0) (p 1) - h_q (p 0) (p 1)) ^ 2 ∂(Measure.pi fun _ ↦ π κ) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    exact ⟨variance_nonneg _ _, by linarith only [hk, hnn]⟩
  have hvar_tail : DecaysFasterThan (fun κ ↦ ∫ x,
    ((Metric.closedBall z (R κ))ᶜ.indicator r₂ x) ^ 2 ∂(π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    refine decaysFasterThan_of_eventually_nonneg_le ?_ (decaysFasterThan_add
      (decaysFasterThan_const_mul (c := 2 * ‖g‖ ^ 2) htail2)
      (decaysFasterThan_const_mul (c := (1 / 2 : ℝ) * ‖Hxx‖ ^ 2) htail4))
    filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hπ_prob κ hκ; let S : Set (EuclideanSpace ℝ (Fin T)) := Metric.closedBall z (R κ)
    have hSc_eq : Sᶜ = {x | R κ < ‖x - z‖} := by
      ext x; simp [S, Metric.mem_closedBall, dist_eq_norm]
    have hSc_meas : MeasurableSet Sᶜ := measurableSet_closedBall.compl
    have hr2_mem := (memLp_inner_sub (hπ_mem2 κ hκ) g z).add (memLp_quadForm_sub (hπ4 κ hκ) z Hxx)
    have h2_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 2) Sᶜ (π κ) :=
      ((memLp_sq_norm_sub_of_memLp4 (π κ) (hπ4 κ hκ) z).integrable one_le_two).integrableOn
    have h4_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 4) Sᶜ (π κ) := by
      simpa only [show ∀ x : EuclideanSpace ℝ (Fin T), (‖x - z‖ ^ 2) ^ 2 =
        ‖x - z‖ ^ 4 from fun _ ↦ by ring]
        using (memLp_sq_norm_sub_of_memLp4 (π κ) (hπ4 κ hκ) z).integrable_sq.integrableOn
    have hpt : ∀ x, (Sᶜ.indicator r₂ x) ^ 2 ≤ Sᶜ.indicator
        (fun x ↦ 2 * ‖g‖ ^ 2 * ‖x - z‖ ^ 2 + (1 / 2 : ℝ) * ‖Hxx‖ ^ 2 * ‖x - z‖ ^ 4) x := fun x ↦ by
      by_cases hx : x ∈ Sᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        have ha : ⟪g, x - z⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * ‖x - z‖ ^ 2 := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq (by ring)
        have hb : ((1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ) ^ 2 ≤
            (1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * ‖x - z‖ ^ 4 := by
          rw [← sq_abs]
          calc |((1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ)| ^ 2
              ≤ ((1 / 2 : ℝ) * (‖Hxx‖ * ‖x - z‖ ^ 2)) ^ 2 := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                gcongr; simpa [sq] using abs_inner_toEuclideanLin_le Hxx (x - z) (x - z)
            _ = _ := by ring
        dsimp only [r₂]
        nlinarith only [ha, hb, sq_nonneg (⟪g, x - z⟫_ℝ - (1 / 2 : ℝ) * ⟪x -
          z, Hxx.toEuclideanLin (x - z)⟫_ℝ)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, sq, zero_mul]
    have hint_r : Integrable (Sᶜ.indicator (fun x : EuclideanSpace ℝ (Fin T) ↦
        2 * ‖g‖ ^ 2 * ‖x - z‖ ^ 2 + (1 / 2 : ℝ) * ‖Hxx‖ ^ 2 * ‖x - z‖ ^ 4)) (π κ) :=
      IntegrableOn.integrable_indicator ((h2_int.const_mul _).add (h4_int.const_mul _)) hSc_meas
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _,
      (integral_mono (hr2_mem.indicator hSc_meas.nullMeasurableSet).integrable_sq
        hint_r hpt).trans_eq ?_⟩
    rw [integral_indicator hSc_meas, integral_add (h2_int.const_mul _) (h4_int.const_mul _),
      integral_const_mul, integral_const_mul, hSc_eq]
  have hconc3 : DecaysFasterThan (fun κ ↦ variance (fun x ↦ hhdMarginalRating (π κ) f x -
    r₂ x) (π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    refine decaysFasterThan_of_eventually_nonneg_le ?_ (decaysFasterThan_add
      (decaysFasterThan_const_mul (c := 2) hvar_u) (decaysFasterThan_const_mul (c := 2) hvar_tail))
    filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hπ_prob κ hκ; let S : Set (EuclideanSpace ℝ (Fin T)) := Metric.closedBall z (R κ)
    have hr2_mem := (memLp_inner_sub (hπ_mem2 κ hκ) g z).add (memLp_quadForm_sub (hπ4 κ hκ) z Hxx)
    have hS_meas : MeasurableSet S := measurableSet_closedBall
    have hu_mem : MemLp (fun x ↦ u κ x) 2 (π κ) := hr2_mem.indicator hS_meas.nullMeasurableSet
    have hsc_mem : MemLp (Sᶜ.indicator r₂) 2 (π κ) :=
      hr2_mem.indicator hS_meas.compl.nullMeasurableSet
    rw [show (fun x ↦ hhdMarginalRating (π κ) f x - r₂ x) =
        fun x ↦ (hhdMarginalRating (π κ) f x - u κ x) - Sᶜ.indicator r₂ x from
      funext fun x ↦ by by_cases hx : x ∈ S <;> simp [u, S, hx]]
    exact ⟨variance_nonneg _ _, (variance_sub_le ((hhdMarginalRating_memLp
      (memLp_uncurry_of_bound (π κ) hf_meas B hB)).sub hu_mem) hsc_mem).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (variance_le_integral_sq hsc_mem)
        (by norm_num : (0 : ℝ) ≤ 2)))⟩
  exact ⟨hconc1, hconc2, hconc3⟩

/-- Exact convergence rates and asymptotic fidelity of Theorem 1 when `g ≠ 0`
(`main.tex:196-213, 1062-1076`). -/
theorem theorem1_exact_rates_grad_nonzero {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) {z g : EuclideanSpace ℝ (Fin T)}
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy)
    (hg_ne : g ≠ 0) {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hconc : HasTailConcentration π z) (hπ4 : ∀ κ, 0 < κ → MemLp id 4 (π κ))
    (htail4 : ∃ R : ℝ → ℝ, DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) ∧
      DecaysFasterThan (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysFasterThan (fun κ ↦ ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 4 ∂(π κ))
        (fun κ ↦ κ ^ (4 : ℕ)))
    (hcov : HasQuadraticCovBound π)
    (hc_cov : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
      c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ) :
    let r₂ : EuclideanSpace ℝ (Fin T) → ℝ :=
      fun x ↦ ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
    DecaysExactRate (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (2 : ℕ)) ∧
    DecaysExactRate (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (2 : ℕ)) ∧
    DecaysExactRate (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (2 : ℕ)) ∧
    DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ∧
    (G = ⊤ → 3 ≤ Fintype.card V → (DecaysExactRate (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ↔ Hxy ≠ 0)) ∧
    DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
      ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) - 2 * variance r₂ (π κ))
      (fun κ ↦ κ ^ (2 : ℕ)) ∧
    Tendsto (fun κ ↦ (momentRatioEpsilon (π κ) f -
      momentRatioEpsilon (π κ) (localQuadraticModel z g Hxx Hxy)) / κ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  intro r₂; rcases hB with ⟨B, hB_nn, hB_bd⟩
  have hup := theorem1_upper_bounds G hf_skew hf_meas ⟨B, hB_nn, hB_bd⟩ hf_quad hconc hcov
  have hconc' := hconc; rw [hasTailConcentration_def] at hconc'; rcases hconc' with ⟨hπ_prob,
    hπ_mem2, hπ_mean, _⟩
  rcases htail4 with ⟨R, hR, hp, htail4_R⟩
  have hquad_err := quad_cyclic_and_rating_errors hf_skew hf_meas hB_bd hf_quad
    hπ_prob hπ_mem2 hπ4 hπ_mean hR hp htail4_R hcov
  let r₁ : EuclideanSpace ℝ (Fin T) → ℝ := fun x ↦ ⟪g, x - z⟫_ℝ
  let q₂ : EuclideanSpace ℝ (Fin T) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
  rcases hc_cov with ⟨c_cov, hc_cov_pos, hc_cov_ev⟩
  have hcov_bd := hcov; rw [hasQuadraticCovBound_def, decaysAtLeastAs_def] at hcov_bd
  rcases hcov_bd with ⟨_, _, C_cov, hC_cov, hC_cov_bd⟩
  have hr₁_rate : DecaysExactRate (fun κ ↦ variance r₁ (π κ)) (fun κ ↦ κ ^ (2 : ℕ)) := by
    have hp2 := decaysAtLeastAs_pow (by decide : (2 : ℕ) ≠ 0); rw [decaysAtLeastAs_def] at hp2
    rw [decaysExactRate_def]
    refine ⟨hp2.1, hp2.2.1, c_cov * ‖g‖ ^ 2, max (c_cov * ‖g‖ ^ 2) (C_cov * ‖g‖ ^ 2),
      mul_pos hc_cov_pos (sq_pos_of_pos (norm_pos_iff.mpr hg_ne)), le_max_left _ _, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, hc_cov_ev, hC_cov_bd] with κ (hκ : 0 < κ) hlb hub
    have := hπ_prob κ hκ
    have heq : variance r₁ (π κ) = ⟪g, (TauCeti.covMatrix (π κ)).toEuclideanLin g⟫_ℝ := by
      rw [variance_of_integral_eq_zero (memLp_inner_sub (hπ_mem2 κ hκ) g z).aemeasurable
        (integral_inner_sub_zero (hπ_mem2 κ hκ) (hπ_mean κ hκ) g),
        integral_inner_covMatrix_apply (hπ_mem2 κ hκ) (hπ_mean κ hκ) g]
    rw [abs_of_nonneg (variance_nonneg _ _), heq]; rw [abs_of_nonneg (norm_nonneg _)] at hub
    have hub_g : ⟪g, (TauCeti.covMatrix (π κ)).toEuclideanLin g⟫_ℝ ≤ C_cov * κ ^ 2 * ‖g‖ ^ 2 :=
      (le_abs_self _).trans (by
        nlinarith only [abs_inner_toEuclideanLin_le (TauCeti.covMatrix (π κ)) g g,
        mul_le_mul_of_nonneg_right hub (sq_nonneg ‖g‖)])
    exact ⟨by linarith only [hlb g], hub_g.trans (by
      calc C_cov * κ ^ 2 * ‖g‖ ^ 2
          = (C_cov * ‖g‖ ^ 2) * κ ^ 2 := by ring
        _ ≤ max (c_cov * ‖g‖ ^ 2) (C_cov * ‖g‖ ^ 2) * κ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (le_max_right (c_cov * ‖g‖ ^ 2) (C_cov * ‖g‖ ^ 2)) (sq_nonneg κ))⟩
  have hq₂_fast : DecaysFasterThan (fun κ ↦ variance q₂ (π κ)) (fun κ ↦ κ ^ (2 : ℕ)) := by
    refine decaysFasterThan_of_eventually_nonneg_le ?_ (decaysFasterThan_add
      (decaysFasterThan_const_mul (c := (1 / 4 : ℝ) * ‖Hxx‖ ^ 2)
        (decaysFasterThan_rpow_four_fifths_pow_four hR))
      (decaysFasterThan_const_mul (c := (1 / 4 : ℝ) * ‖Hxx‖ ^ 2)
        (decaysFasterThan_pow_two_of_pow_four htail4_R)))
    filter_upwards [eventually_mem_nhdsWithin, eventually_nonneg_of_tail_prob hπ_prob hp
      fun x ↦ norm_nonneg (x - z)] with κ (hκ : 0 < κ) _
    have := hπ_prob κ hκ; let S : Set (EuclideanSpace ℝ (Fin T)) := Metric.closedBall z (R κ)
    have hSc_eq : Sᶜ = {x | R κ < ‖x - z‖} := by
      ext x; simp [S, Metric.mem_closedBall, dist_eq_norm]
    have hSc_meas : MeasurableSet Sᶜ := measurableSet_closedBall.compl
    have h4_int : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 4) (π κ) := by
      simpa only [show ∀ x : EuclideanSpace ℝ (Fin T), (‖x - z‖ ^ 2) ^ 2 = ‖x - z‖ ^ 4 from
        fun _ ↦ by ring] using (memLp_sq_norm_sub_of_memLp4 (π κ) (hπ4 κ hκ) z).integrable_sq
    have hq_le : ∀ x, q₂ x ^ 2 ≤ (1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * ‖x - z‖ ^ 4 := fun x ↦ by
      rw [← sq_abs]
      calc |q₂ x| ^ 2 ≤ ((1 / 2 : ℝ) * (‖Hxx‖ * ‖x - z‖ ^ 2)) ^ 2 := by
            gcongr; simp only [q₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            gcongr; simpa [sq] using abs_inner_toEuclideanLin_le Hxx (x - z) (x - z)
        _ = _ := by ring
    refine ⟨variance_nonneg _ _,
      (variance_le_integral_sq (memLp_quadForm_sub (hπ4 κ hκ) z Hxx)).trans
      ((integral_mono (memLp_quadForm_sub (hπ4 κ hκ) z Hxx).integrable_sq
        ((integrable_const ((1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * R κ ^ 4)).add
          ((h4_int.indicator hSc_meas).const_mul ((1 / 4 : ℝ) * ‖Hxx‖ ^ 2))) fun x ↦ by
          dsimp only [Pi.add_apply]
          change q₂ x ^ 2 ≤ _
          by_cases hx : x ∈ S
          · have hx' : ‖x - z‖ ≤ R κ := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hx
            have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 4)
              (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * ‖Hxx‖ ^ 2)
            have hnn : 0 ≤ (1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * Sᶜ.indicator (fun x ↦ ‖x - z‖ ^ 4) x :=
              mul_nonneg (by positivity)
                (Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) _)
            linarith only [hq_le x, h4, hnn]
          · rw [Set.indicator_of_mem (Set.mem_compl hx)]
            linarith only [hq_le x, show 0 ≤
              (1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * R κ ^ 4 by positivity]).trans_eq ?_)⟩
    change ∫ x, ((1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * R κ ^ 4 +
        (1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * Sᶜ.indicator (fun x ↦ ‖x - z‖ ^ 4) x) ∂(π κ) = _
    rw [integral_add (f := fun _ ↦ (1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * R κ ^ 4)
        (g := fun x ↦ (1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * Sᶜ.indicator (fun x ↦ ‖x - z‖ ^ 4) x)
        (integrable_const _) ((h4_int.indicator hSc_meas).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator hSc_meas,
        hSc_eq]
  have hr₂_rate :=
    decaysExactRate_of_sub_decaysFasterThan hr₁_rate (decaysFasterThan_variance_sub_of_sub
    hπ_prob (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ let _ := hπ_prob κ hκ
      (memLp_inner_sub (hπ_mem2 κ hκ) g z).add (memLp_quadForm_sub (hπ4 κ hκ) z Hxx))
    (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ let _ := hπ_prob κ hκ
      memLp_inner_sub (hπ_mem2 κ hκ) g z) hr₁_rate.decaysAtLeastAs
    (decaysFasterThan_congr hq₂_fast (Eventually.of_forall fun _ ↦ by
      dsimp only; congr 1; funext x; simp only [r₁, q₂, Pi.add_apply]; ring)))
  have hr_sub_r₂ : DecaysFasterThan (fun κ ↦ variance (hhdMarginalRating (π κ) f) (π κ) -
    variance r₂ (π κ))
      (fun κ ↦ κ ^ (2 : ℕ)) :=
    decaysFasterThan_variance_sub_of_sub hπ_prob
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ let _ := hπ_prob κ hκ
        hhdMarginalRating_memLp (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd))
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ let _ := hπ_prob κ hκ
        (memLp_inner_sub (hπ_mem2 κ hκ) g z).add (memLp_quadForm_sub (hπ4 κ hκ) z Hxx))
      hr₂_rate.decaysAtLeastAs (decaysFasterThan_pow_two_of_pow_four hquad_err.2.2)
  have hr_rate := decaysExactRate_of_sub_decaysFasterThan hr₂_rate hr_sub_r₂
  have hmain := exactRates_of_var_rating G hG hf_skew hf_meas hB_bd hπ_prob hr_rate
    hup.2.2.1 hup.2.2.2.1 hup.2.2.2.2
  have hf_diff : DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) - 2 * variance r₂ (π κ)) (fun κ ↦ κ ^ (2 : ℕ)) :=
    decaysFasterThan_congr (decaysFasterThan_add (decaysFasterThan_const_mul (c := 2) hr_sub_r₂)
      (decaysFasterThan_pow_two_of_decaysAtLeastAs_pow_four hup.1))
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
        have := hπ_prob κ hκ; dsimp only
        rw [hhd_variance_decomposition hf_skew
          (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd)]; ring)
  have hquad_d := hf_quad; rw [isQuadraticallyApproximableAt_def] at hquad_d
  have heps : Tendsto (fun κ ↦ (momentRatioEpsilon (π κ) f -
      momentRatioEpsilon (π κ) (localQuadraticModel z g Hxx Hxy)) / κ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (exactRate_epsilon_diff hquad_d.1 hquad_d.2.1 hπ_prob hπ_mem2 hπ4 hπ_mean
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ pow_pos hκ 2)
      hup.1 hquad_err.2.1 hr_rate hr₂_rate hr_sub_r₂).congr'
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
        dsimp only; field_simp [hκ.ne'])
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, hup.2.1, fun htop hV ↦
    exactRate_edgeFlowCyclic_iff_Hxy_ne htop hV hf_skew hf_meas hB_bd hπ_prob hπ_mem2 hπ_mean hcov
      ⟨c_cov, hc_cov_pos, hc_cov_ev⟩ hquad_err.2.1,
    hquad_err.2.1, hf_diff, heps⟩

/-- Exact convergence rates and asymptotic fidelity of Theorem 1 when `g = 0` under quartic rating
variance non-degeneracy `hr2_lb` (which implies `Hxx ≠ 0`, `main.tex:214-224, 1077-1088`). -/
theorem theorem1_exact_rates_grad_zero {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) {z : EuclideanSpace ℝ (Fin T)}
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hf_quad : IsQuadraticallyApproximableAt f z 0 Hxx Hxy)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hconc : HasTailConcentration π z) (hπ4 : ∀ κ, 0 < κ → MemLp id 4 (π κ))
    (h4_bound : DecaysAtLeastAs (fun κ ↦ ∫ x, ‖x - z‖ ^ 4 ∂(π κ)) (fun κ ↦ κ ^ (4 : ℕ)))
    (htail4 : ∃ R : ℝ → ℝ, DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) ∧
      DecaysFasterThan (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysFasterThan (fun κ ↦ ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 4 ∂(π κ))
        (fun κ ↦ κ ^ (4 : ℕ)))
    (hcov : HasQuadraticCovBound π)
    (hc_cov : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
      c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ)
    (hr2_lb : ∃ c_r > 0, ∀ᶠ κ in 𝓝[>] 0, c_r * κ ^ 4 ≤
      variance (fun x ↦ (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ) (π κ)) :
    let r₂ : EuclideanSpace ℝ (Fin T) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
    DecaysExactRate (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysExactRate (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysExactRate (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ∧
    (G = ⊤ → 3 ≤ Fintype.card V → (DecaysExactRate (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ↔ Hxy ≠ 0)) ∧
    DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
      ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ)) ∧
    DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
      (2 * variance r₂ (π κ) + ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ))
      (fun κ ↦ κ ^ (4 : ℕ)) ∧
    Tendsto (fun κ ↦ momentRatioEpsilon (π κ) f -
      momentRatioEpsilon (π κ) (localQuadraticModel z 0 Hxx Hxy)) (𝓝[>] 0) (𝓝 0) := by
  intro r₂; rcases hB with ⟨B, hB_nn, hB_bd⟩
  have hup := theorem1_upper_bounds G hf_skew hf_meas ⟨B, hB_nn, hB_bd⟩ hf_quad hconc hcov
  have hup0 := theorem1_upper_bounds_grad_zero G hf_skew hf_meas ⟨B, hB_nn,
    hB_bd⟩ hf_quad hconc hπ4 h4_bound
  have hconc' := hconc; rw [hasTailConcentration_def] at hconc'; rcases hconc' with ⟨hπ_prob,
    hπ_mem2, hπ_mean, _⟩
  rcases htail4 with ⟨R, hR, hp, htail4_R⟩
  have hquad_err := quad_cyclic_and_rating_errors hf_skew hf_meas hB_bd hf_quad
    hπ_prob hπ_mem2 hπ4 hπ_mean hR hp htail4_R hcov
  have hr₂_eq : (fun x ↦ ⟪(0 : EuclideanSpace ℝ (Fin T)), x - z⟫_ℝ +
      (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ) = r₂ := funext fun _ ↦ by simp [r₂]
  rcases hr2_lb with ⟨c_r, hc_r, hr2_lb_ev⟩
  rw [decaysAtLeastAs_def] at h4_bound; rcases h4_bound with ⟨ht4, hp4, C₄, _, h4_bd⟩
  have hr₂_rate : DecaysExactRate (fun κ ↦ variance r₂ (π κ)) (fun κ ↦ κ ^ (4 : ℕ)) := by
    rw [decaysExactRate_def]
    refine ⟨ht4, hp4, c_r, max c_r ((1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * C₄), hc_r, le_max_left _ _, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, hr2_lb_ev, h4_bd] with κ (hκ : 0 < κ) hlb h4
    have := hπ_prob κ hκ; rw [abs_of_nonneg (variance_nonneg _ _)]
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4)] at h4
    have h4_int : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 4) (π κ) := by
      simpa only [show ∀ x : EuclideanSpace ℝ (Fin T), (‖x - z‖ ^ 2) ^ 2 =
        ‖x - z‖ ^ 4 from fun _ ↦ by ring]
        using (memLp_sq_norm_sub_of_memLp4 (π κ) (hπ4 κ hκ) z).integrable_sq
    have hhub : variance r₂ (π κ) ≤ (1 / 4 : ℝ) * ‖Hxx‖ ^ 2 * (C₄ * κ ^ 4) :=
      (variance_le_integral_sq (memLp_quadForm_sub (hπ4 κ hκ) z Hxx)).trans
        ((integral_mono (memLp_quadForm_sub (hπ4 κ hκ) z Hxx).integrable_sq
          (h4_int.const_mul ((1 / 4 : ℝ) * ‖Hxx‖ ^ 2)) fun x ↦ by
            rw [← sq_abs]
            calc |r₂ x| ^ 2 ≤ ((1 / 2 : ℝ) * (‖Hxx‖ * ‖x - z‖ ^ 2)) ^ 2 := by
                  gcongr; simp only [r₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                  gcongr; simpa [sq] using abs_inner_toEuclideanLin_le Hxx (x - z) (x - z)
              _ = _ := by ring).trans (by
            rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h4 (by positivity)))
    exact ⟨hlb, hhub.trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hκ.le 4))⟩
  have hr_sub_r₂ : DecaysFasterThan (fun κ ↦ variance (hhdMarginalRating (π κ) f) (π κ) -
    variance r₂ (π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) :=
    decaysFasterThan_variance_sub_of_sub hπ_prob
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ let _ := hπ_prob κ hκ
        hhdMarginalRating_memLp (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd))
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ let _ := hπ_prob κ hκ
        memLp_quadForm_sub (hπ4 κ hκ) z Hxx) hr₂_rate.decaysAtLeastAs (hr₂_eq ▸ hquad_err.2.2)
  have hr_rate := decaysExactRate_of_sub_decaysFasterThan hr₂_rate hr_sub_r₂
  have hmain := exactRates_of_var_rating G hG hf_skew hf_meas hB_bd hπ_prob hr_rate
    hup0.1 hup0.2.1 hup0.2.2
  have hf_diff : DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 →
    EuclideanSpace ℝ (Fin T), f (p 0) (p 1) ^ 2
      ∂(Measure.pi fun _ ↦ π κ)) - (2 * variance r₂ (π κ) +
      ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ)) (fun κ ↦ κ ^ (4 : ℕ)) :=
    decaysFasterThan_congr (decaysFasterThan_add (decaysFasterThan_const_mul (c :=
      2) hr_sub_r₂) hquad_err.2.1)
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
        have := hπ_prob κ hκ; dsimp only
        rw [hhd_variance_decomposition hf_skew
          (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd)]; ring)
  have hquad_d := hf_quad; rw [isQuadraticallyApproximableAt_def] at hquad_d
  have heps : Tendsto (fun κ ↦ momentRatioEpsilon (π κ) f -
      momentRatioEpsilon (π κ) (localQuadraticModel z 0 Hxx Hxy)) (𝓝[>] 0) (𝓝 0) :=
    (exactRate_epsilon_diff hquad_d.1 hquad_d.2.1 hπ_prob hπ_mem2 hπ4 hπ_mean
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ pow_pos hκ 4)
      hup.1 hquad_err.2.1 hr_rate (hr₂_eq.symm ▸ hr₂_rate)
      (decaysFasterThan_congr hr_sub_r₂ (Eventually.of_forall fun _ ↦ by
        dsimp only; congr 1; congr 1; funext x; simp only [r₂, inner_zero_left, zero_add]))).congr'
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
        dsimp only; rw [div_self (pow_pos hκ 4).ne', div_one])
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, hup.2.1, fun htop hV ↦
    exactRate_edgeFlowCyclic_iff_Hxy_ne htop hV hf_skew hf_meas hB_bd hπ_prob hπ_mem2 hπ_mean hcov
      hc_cov hquad_err.2.1,
    hquad_err.2.1, hf_diff, heps⟩

end QuadraticErrorsAndExactRates

section GaussianCounterexamplesAndCorollary

/-- For any positive-semidefinite multivariate Gaussian `N(z, S)` with nondegenerate covariance
`(c * κ^2) I ≤ S`, the `g = 0` quartic variance lower bound holds with
`c_r = (1/2) c^2 ‖Hxx‖^2 > 0`. -/
theorem gaussian_grad_zero_var_r2_lower_bound {T : ℕ}
    (z : EuclideanSpace ℝ (Fin T)) {Hxx : Matrix (Fin T) (Fin T) ℝ}
    (hHxx : Hxx.IsSymm) (hHxx_ne : Hxx ≠ 0)
    {S : ℝ → Matrix (Fin T) (Fin T) ℝ} (hS_psd : ∀ᶠ κ in 𝓝[>] 0, (S κ).PosSemidef)
    {c : ℝ} (hc : 0 < c)
    (hc_lb : ∀ᶠ κ in 𝓝[>] 0, ∀ v, c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (S κ).toEuclideanLin v⟫_ℝ) :
    ∃ c_r > 0, ∀ᶠ κ in 𝓝[>] 0, c_r * κ ^ 4 ≤
      variance (fun x ↦ (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ)
        (multivariateGaussian z (S κ)) := by
  refine ⟨(1 / 2 : ℝ) * c ^ 2 * ‖Hxx‖ ^ 2, by positivity [norm_pos_iff.mpr hHxx_ne], ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hS_psd, hc_lb] with κ (hκ : 0 < κ) hS hlb
  let μ := multivariateGaussian z (S κ)
  have hmem4 : MemLp id 4 μ := IsGaussian.memLp_id μ 4 (by simp)
  have hmem2 : MemLp id 2 μ := IsGaussian.memLp_id μ 2 (by simp)
  have hmean : ∫ x, x ∂μ = z := integral_id_multivariateGaussian
  have hcov_eq : TauCeti.covMatrix μ = S κ :=
    TauCeti.Probability.covMatrix_multivariateGaussian z hS
  let Q : EuclideanSpace ℝ (Fin T) → ℝ := fun x ↦ ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
  have hQ_sum : ∀ x, Q x = ∑ i : Fin T, ∑ j : Fin T,
      Hxx i j * ((x.ofLp i - z.ofLp i) * (x.ofLp j - z.ofLp j)) := fun x ↦ by
    simp only [Q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, PiLp.sub_apply]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint4 : ∀ i j k l : Fin T, Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦
      (x.ofLp i - z.ofLp i) * (x.ofLp j - z.ofLp j) *
      (x.ofLp k - z.ofLp k) * (x.ofLp l - z.ofLp l)) μ := fun i j k l ↦ by
    simpa [Fin.prod_univ_four, sub_eq_add_neg] using IsGaussian.integrable_prod_clm μ Finset.univ
      ![EuclideanSpace.proj i, EuclideanSpace.proj j, EuclideanSpace.proj k, EuclideanSpace.proj l]
      ![-z.ofLp i, -z.ofLp j, -z.ofLp k, -z.ofLp l]
  have hQ_mean : ∫ x, Q x ∂μ = (Hxx * S κ).trace := by
    simpa [Q, hmean, hcov_eq, real_inner_comm] using
      TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ hmem2 Hxx
  have hQ_sq : ∫ x, Q x ^ 2 ∂μ = (Hxx * S κ).trace ^ 2 + 2 * ⟪Hxx * S κ, S κ * Hxx⟫_ℝ := by
    have hsq_exp : ∀ x, Q x ^ 2 = ∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
        (Hxx i j * Hxx k l) * ((x.ofLp i - z.ofLp i) * (x.ofLp j - z.ofLp j) *
          (x.ofLp k - z.ofLp k) * (x.ofLp l - z.ofLp l)) := fun x ↦ by
      rw [sq, hQ_sum x]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hsq_exp]
    have hi_k : ∀ i j : Fin T, Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ∑ k : Fin T,
        ∑ l : Fin T, (Hxx i j * Hxx k l) * ((x.ofLp i - z.ofLp i) * (x.ofLp j - z.ofLp j) *
          (x.ofLp k - z.ofLp k) * (x.ofLp l - z.ofLp l))) μ := fun i j ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hint4 i j k l).const_mul _
    rw [integral_finsetSum Finset.univ
      fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hi_k i j]
    have hsum_eval : ∑ i : Fin T, ∫ x : EuclideanSpace ℝ (Fin T), ∑ j : Fin T, ∑ k : Fin T,
        ∑ l : Fin T, (Hxx i j * Hxx k l) * ((x.ofLp i - z.ofLp i) * (x.ofLp j - z.ofLp j) *
          (x.ofLp k - z.ofLp k) * (x.ofLp l - z.ofLp l)) ∂μ =
        ∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T, (Hxx i j * Hxx k l) *
          (S κ i j * S κ k l + S κ i k * S κ j l + S κ i l * S κ j k) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hi_k i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hint4 i j k l).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun l _ ↦ (hint4 i j k l).const_mul _]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul,
        TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian z hS]
    rw [hsum_eval]
    have hSsym : (S κ).IsSymm := hS.isHermitian.isSymm
    have hS_eq : ∀ i j, S κ j i = S κ i j := fun i j ↦ hSsym.apply i j
    have htr_sum : (Hxx * S κ).trace = ∑ i : Fin T, ∑ j : Fin T, Hxx i j * S κ i j := by
      simp [Matrix.trace, Matrix.mul_apply, hS_eq]
    have hswap : (∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
        Hxx i j * Hxx k l * (S κ i l * S κ j k)) = ⟪Hxx * S κ, S κ * Hxx⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hHxx.eq, hSsym.eq,
        Matrix.mul_assoc, Matrix.trace_mul_comm (S κ)]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      trans ∑ l : Fin T, ∑ j : Fin T, ∑ k : Fin T, Hxx i j * Hxx k l * (S κ i l * S κ j k)
      · rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hS_eq i l]; ring
    have hfrob_sum : (∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
        Hxx i j * Hxx k l * (S κ i k * S κ j l)) = ⟪Hxx * S κ, S κ * Hxx⟫_ℝ := by
      rw [← hswap]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hHxx.apply k l]
    have hsplit : (∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin T, ∑ l : Fin T,
        (Hxx i j * Hxx k l) * (S κ i j * S κ k l + S κ i k * S κ j l + S κ i l * S κ j k)) =
        (∑ i, ∑ j, Hxx i j * S κ i j) ^ 2 +
        (∑ i, ∑ j, ∑ k, ∑ l, Hxx i j * Hxx k l * (S κ i k * S κ j l)) +
        (∑ i, ∑ j, ∑ k, ∑ l, Hxx i j * Hxx k l * (S κ i l * S κ j k)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 2
      rw [sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsplit, ← htr_sum, hfrob_sum, hswap]; ring
  have hvar_eq : variance (fun x ↦ (1 / 2 : ℝ) * Q x) μ =
    (1 / 2 : ℝ) * ⟪Hxx * S κ, S κ * Hxx⟫_ℝ := by
    have hmQ : MemLp Q 2 μ := by simpa [Q] using (memLp_quadForm_sub hmem4 z Hxx).const_mul 2
    rw [show (fun x ↦ (1 / 2 : ℝ) * Q x) = (1 / 2 : ℝ) • Q from rfl, variance_smul,
      variance_eq_sub hmQ]
    simp only [Pi.pow_apply]; rw [hQ_sq, hQ_mean]; ring
  have hlb_frob :=
    frobenius_inner_cov_lower_bound hmem2 hmean Hxx hc.le (by simpa [hcov_eq] using hlb)
  rw [hcov_eq] at hlb_frob; rw [hvar_eq]; linarith only [hlb_frob]

private noncomputable def symmTwoDirac (v : EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac v + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v)

private lemma symmTwoDirac_isProbability (v : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (symmTwoDirac v) := ⟨by
  simp only [symmTwoDirac, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [show (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_add, ENNReal.coe_eq_one]
  norm_num⟩

private lemma integral_symmTwoDirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, φ x ∂(symmTwoDirac v) = (1 / 2 : ℝ) • φ v + (1 / 2 : ℝ) • φ (-v) := by
  have hd : ∀ a, Integrable φ (Measure.dirac a) := fun a ↦ integrable_dirac (by simp)
  rw [symmTwoDirac, integral_add_measure ((hd v).smul_measure (by simp))
      ((hd (-v)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private lemma symmTwoDirac_tail_zero (v : EuclideanSpace ℝ (Fin 2)) :
    symmTwoDirac v {x | ‖v‖ < ‖x - 0‖} = 0 := by
  simp [symmTwoDirac, norm_neg]

private lemma symmTwoDirac_memLp4 (v : EuclideanSpace ℝ (Fin 2)) : MemLp id 4 (symmTwoDirac v) := by
  have := symmTwoDirac_isProbability v
  refine MemLp.of_bound (by fun_prop) ‖v‖ ?_
  rw [ae_iff]; convert symmTwoDirac_tail_zero v using 2; ext x; simp [not_le]

private lemma symmTwoDirac_mean (v : EuclideanSpace ℝ (Fin 2)) : ∫ x, x ∂(symmTwoDirac v) = 0 := by
  change ∫ x, id x ∂(symmTwoDirac v) = 0; rw [integral_symmTwoDirac v id]; simp [smul_neg]

private lemma symmTwoDirac_covMatrix (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    TauCeti.covMatrix (symmTwoDirac v) i j = v.ofLp i * v.ofLp j := by
  have := symmTwoDirac_isProbability v
  have hm2 : MemLp id 2 (symmTwoDirac v) := (symmTwoDirac_memLp4 v).mono_exponent (by norm_num)
  have hcoord : ∀ k : Fin 2,
    MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp k) 2 (symmTwoDirac v) :=
    fun k ↦ hm2.norm.mono (by fun_prop)
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k)
  have hzm : ∀ k : Fin 2, ∫ z : EuclideanSpace ℝ (Fin 2), z.ofLp k ∂(symmTwoDirac v) = 0 :=
    fun k ↦ by
    rw [integral_symmTwoDirac]; simp [smul_eq_mul]
  rw [TauCeti.covMatrix_apply]
  change cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i,
    fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp j; symmTwoDirac v] = v.ofLp i * v.ofLp j
  rw [covariance_eq_sub (hcoord i) (hcoord j), hzm i, hzm j, mul_zero, sub_zero,
    integral_symmTwoDirac]
  dsimp only [Pi.mul_apply]; simp only [smul_eq_mul, PiLp.neg_apply]; ring

private lemma norm_single_fin2 (j : Fin 2) (c : ℝ) : ‖EuclideanSpace.single j c‖ = |c| := by
  rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

private lemma edgeFlowTransitive_zero_of_pair_zero (G : SimpleGraph (Fin 2))
    [DecidableRel G.Adj] {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hskew : IsSkewSymmetric f) (hmeas : Measurable (Function.uncurry f)) {B : ℝ}
    (hB : ∀ x y, |f x y| ≤ B) {π : ℝ → Measure (EuclideanSpace ℝ (Fin 2))}
    (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ))
    (hf0 : ∀ κ, 0 < κ → ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2), f (p 0) (p 1) ^ 2
      ∂(Measure.pi fun _ ↦ π κ) = 0)
    (κ : ℝ) (hκ : 0 < κ) :
    ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ) = 0 := by
  have := hprob κ hκ; have hm := memLp_uncurry_of_bound (π κ) hmeas B hB
  have hnn : 0 ≤ ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hle : ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ) ≤
      ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2), ‖competitiveEdgeFlow G X f‖ ^ 2
        ∂(Measure.pi fun _ ↦ π κ) :=
    integral_mono (edgeFlowTransitive_integrable_norm_sq G (π κ) hskew hm)
      (competitiveEdgeFlow_integrable_norm_sq G (π κ) hm)
      fun X ↦ G.norm_sq_edgeFlowTransitive_le (competitiveEdgeFlow_mem_edgeFlowSpace G X hskew)
  rw [expected_edgeFlow_norm_sq_eq G (π κ) hm, hf0 κ hκ, mul_zero] at hle
  linarith only [hnn, hle]

private lemma not_decaysExactRate_of_zero {E h : ℝ → ℝ} (h0 : ∀ κ, 0 < κ → E κ = 0)
    (hpos : ∀ κ, 0 < κ → 0 < h κ) : ¬ DecaysExactRate E h := fun hex ↦ by
  rw [decaysExactRate_def] at hex; rcases hex with ⟨_, _, c, _, hc, _, hb⟩
  obtain ⟨κ, hκ, hlo, _⟩ := (eventually_mem_nhdsWithin.and hb).exists
  rw [h0 κ hκ, abs_zero] at hlo; nlinarith only [hc, hpos κ hκ, hlo]

/-- Sharpness counterexample for `g = 0`: on `Fin 2` with `Hxx = 1 ≠ 0` and uniform 4-point
measure `π κ` on `{(±κ, 0), (0, ±κ)}`, all smoothness, tail concentration, `4`-th moment, and
isotropic covariance assumptions hold, yet `Var[r₂] = 0` and `E[‖F_t‖^2] = 0` identically. -/
theorem theorem1_grad_zero_var_r2_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ (1 / 2 : ℝ) * (min (‖x‖ ^ 2) 1 - min (‖y‖ ^ 2) 1)
    let π : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) := fun κ ↦
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac (EuclideanSpace.single 0 κ) +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac (EuclideanSpace.single 0 (-κ)) +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac (EuclideanSpace.single 1 κ) +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac (EuclideanSpace.single 1 (-κ))
    G ≠ ⊥ ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (∃ B, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) ∧
      IsQuadraticallyApproximableAt f 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 ∧ HasTailConcentration π 0 ∧
      (∀ κ, 0 < κ → MemLp id 4 (π κ)) ∧
      DecaysAtLeastAs (fun κ ↦ ∫ x, ‖x - 0‖ ^ 4 ∂(π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      HasQuadraticCovBound π ∧
      (∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v, c * κ ^ 2 * ‖v‖ ^ 2 ≤
        ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ) ∧
      (∀ κ, 0 < κ → ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ) = 0) ∧
      ¬ DecaysExactRate (fun κ ↦ ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
        (fun κ ↦ κ ^ (4 : ℕ)) := by
  intro G f π
  have hG : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hskew : IsSkewSymmetric f := isSkewSymmetric_iff.mpr fun x y ↦ by simp only [f]; ring
  have hmeas : Measurable (Function.uncurry f) := by fun_prop
  have hB1 : ∀ x y, |f x y| ≤ 1 := fun x y ↦ by
    have hx := le_min (sq_nonneg ‖x‖) zero_le_one; have hy := le_min (sq_nonneg ‖y‖) zero_le_one
    have hx1 := min_le_right (‖x‖ ^ 2) 1; have hy1 := min_le_right (‖y‖ ^ 2) 1
    dsimp only [f]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hdiff : |min (‖x‖ ^ 2) 1 - min (‖y‖ ^ 2) 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hB : ∃ B, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B := ⟨1, zero_le_one, hB1⟩
  have hquad : IsQuadraticallyApproximableAt f 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    rw [isQuadraticallyApproximableAt_def]
    refine ⟨Matrix.isSymm_one, by simp, 1, 0, one_pos, le_rfl, fun x hx y hy ↦ ?_⟩
    have hx1 : ‖x‖ ^ 2 ≤ 1 := by
      have : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      nlinarith only [this, norm_nonneg x]
    have hy1 : ‖y‖ ^ 2 ≤ 1 := by
      have : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      nlinarith only [this, norm_nonneg y]
    have hn : ∀ w : EuclideanSpace ℝ (Fin 2),
        ⟪w - 0, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (w - 0)⟫_ℝ = ‖w‖ ^ 2 := fun w ↦ by
      simp only [sub_zero, Matrix.toLpLin_apply, Matrix.one_mulVec, real_inner_self_eq_norm_sq]
    have hq0 : ∀ u v : EuclideanSpace ℝ (Fin 2),
        ⟪u, (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v⟫_ℝ = 0 := fun _ _ ↦ by simp
    rw [show f x y = (1 / 2 : ℝ) * (min (‖x‖ ^ 2) 1 - min (‖y‖ ^ 2) 1) from rfl,
      localQuadraticModel_def, inner_zero_left, zero_add, hn, hn, hq0,
      min_eq_left hx1, min_eq_left hy1]
    ring_nf; norm_num
  have hsneg : ∀ (j : Fin 2) (c : ℝ),
      EuclideanSpace.single j (-c) = -EuclideanSpace.single j c := fun j c ↦ by
    ext i; simp only [EuclideanSpace.single, PiLp.neg_apply, PiLp.single_apply]
    split_ifs <;> ring
  have hpi_eq : ∀ κ, π κ = (2 : ℝ≥0∞)⁻¹ • symmTwoDirac (EuclideanSpace.single 0 κ) +
      (2 : ℝ≥0∞)⁻¹ • symmTwoDirac (EuclideanSpace.single 1 κ) := fun κ ↦ by
    simp only [symmTwoDirac, smul_add, smul_smul, π, ← hsneg]
    have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]; norm_num
    rw [h4, add_assoc]
  have hprob : ∀ κ, IsProbabilityMeasure (π κ) := fun κ ↦ ⟨by
    simp only [hpi_eq, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      (symmTwoDirac_isProbability _).measure_univ, mul_one]
    rw [show (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_add, ENNReal.coe_eq_one]
    norm_num⟩
  have hint_pi : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (κ : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → E), ∫ x, φ x ∂(π κ) =
      (1 / 4 : ℝ) • φ (EuclideanSpace.single 0 κ) + (1 / 4 : ℝ) • φ (EuclideanSpace.single 0 (-κ)) +
      (1 / 4 : ℝ) • φ (EuclideanSpace.single 1 κ) +
        (1 / 4 : ℝ) • φ (EuclideanSpace.single 1 (-κ)) :=
    fun κ φ ↦ by
    have hi : ∀ v, Integrable φ (symmTwoDirac v) := fun v ↦
      (integrable_dirac (by simp)).smul_measure (by simp) |>.add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
    rw [hpi_eq, integral_add_measure ((hi _).smul_measure (by simp))
      ((hi _).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_symmTwoDirac, integral_symmTwoDirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_add, smul_smul, ← hsneg]
    rw [show (2 : ℝ)⁻¹ * (1 / 2 : ℝ) = (1 / 4 : ℝ) by norm_num]; abel
  have htail0 : ∀ κ, 0 < κ → π κ {x | κ < ‖x - 0‖} = 0 := fun κ hκ ↦ by
    have h0 := symmTwoDirac_tail_zero (EuclideanSpace.single 0 κ)
    have h1 := symmTwoDirac_tail_zero (EuclideanSpace.single 1 κ)
    rw [norm_single_fin2, abs_of_pos hκ] at h0 h1
    simp [hpi_eq, show {x : EuclideanSpace ℝ (Fin 2) | κ < ‖x‖} = {x | κ < ‖x - 0‖} by simp,
      h0, h1]
  have hmem4 : ∀ κ, 0 < κ → MemLp id 4 (π κ) := fun κ hκ ↦ by
    have := hprob κ; refine MemLp.of_bound (by fun_prop) κ ?_
    rw [ae_iff]; convert htail0 κ hκ using 2; ext x; simp [not_le]
  have hmem2 : ∀ κ, 0 < κ → MemLp id 2 (π κ) := fun κ hκ ↦ (hmem4 κ hκ).mono_exponent (by norm_num)
  have hmean : ∀ κ, ∫ x, x ∂(π κ) = 0 := fun κ ↦ by
    change ∫ x, (fun x ↦ x) x ∂(π κ) = 0; rw [hint_pi κ (fun x ↦ x)]
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hconc : HasTailConcentration π 0 := by
    rw [hasTailConcentration_def]
    refine ⟨fun κ _ ↦ hprob κ, hmem2, fun κ _ ↦ hmean κ, fun κ ↦ κ,
      decaysFasterThan_id_rpow_four_fifths, ?_⟩
    have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0); rw [decaysAtLeastAs_def] at hp4
    rw [decaysFasterThan_def]
    exact ⟨hp4.1, hp4.2.1, tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
      fun κ (hκ : 0 < κ) ↦ by dsimp only; rw [htail0 κ hκ]; simp)⟩
  have h4_bd : DecaysAtLeastAs (fun κ ↦ ∫ x, ‖x - 0‖ ^ 4 ∂(π κ)) (fun κ ↦ κ ^ (4 : ℕ)) :=
    decaysAtLeastAs_congr (decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0))
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
        dsimp only; symm; rw [hint_pi κ (fun x ↦ ‖x - 0‖ ^ 4)]
        simp only [sub_zero, hsneg, norm_neg, norm_single_fin2, abs_of_pos hκ, smul_eq_mul]; ring)
  have hcov_eq : ∀ κ, 0 < κ → TauCeti.covMatrix (π κ) = ((1 / 2 : ℝ) * κ ^ 2) • 1 := fun κ hκ ↦ by
    have := hprob κ
    have hcoord : ∀ k : Fin 2, MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp k) 2 (π κ) :=
      fun k ↦ (hmem2 κ hκ).norm.mono (by fun_prop)
        (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k)
    have hzm : ∀ k : Fin 2, ∫ z : EuclideanSpace ℝ (Fin 2), z.ofLp k ∂(π κ) = 0 := fun k ↦ by
      rw [hint_pi κ (fun z ↦ z.ofLp k)]
      fin_cases k <;> simp [EuclideanSpace.single, smul_eq_mul]
    ext i j; rw [TauCeti.covMatrix_apply]
    rw [covariance_eq_sub (hcoord i) (hcoord j), hzm i, hzm j, mul_zero, sub_zero]
    simp only [Pi.mul_apply]; rw [hint_pi κ (fun z ↦ z.ofLp i * z.ofLp j)]
    fin_cases i <;> fin_cases j <;>
      simp [EuclideanSpace.single, smul_eq_mul, Matrix.smul_apply] <;> ring
  have hcov_bd : HasQuadraticCovBound π := by
    rw [hasQuadraticCovBound_def]
    refine decaysAtLeastAs_congr (decaysAtLeastAs_const_mul
      (c := (1 / 2 : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖)
      (decaysAtLeastAs_pow (by decide : (2 : ℕ) ≠ 0)))
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
        dsimp only; rw [hcov_eq κ hκ, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg κ))]; ring)
  have hcov_lb : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
      c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ :=
    ⟨1 / 2, by norm_num, eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) v ↦ by
      rw [hcov_eq κ hκ, map_smul, LinearMap.smul_apply, inner_smul_right,
        Matrix.toLpLin_apply, Matrix.one_mulVec, real_inner_self_eq_norm_sq]⟩
  have hFt0 : ∀ κ, 0 < κ → ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ) = 0 :=
    edgeFlowTransitive_zero_of_pair_zero G hskew hmeas hB1 (fun κ _ ↦ hprob κ) fun κ hκ ↦ by
      have := hprob κ; have hm := memLp_uncurry_of_bound (π κ) hmeas 1 hB1
      rw [integral_finTwo_eq_iter (π κ) (fun x y ↦ f x y ^ 2) hm.integrable_sq]
      simp_rw [hint_pi κ (fun x ↦ ∫ y, f x y ^ 2 ∂(π κ)), hint_pi κ (fun y ↦ f _ y ^ 2)]
      simp [f, abs_of_pos hκ]
  exact ⟨hG, hskew, hmeas, hB, hquad, one_ne_zero, hconc, hmem4, h4_bd, hcov_bd, hcov_lb, hFt0,
    not_decaysExactRate_of_zero hFt0 fun κ hκ ↦ pow_pos hκ 4⟩

/-- Sharpness counterexample for covariance non-degeneracy: on `Fin 2` with `g = (1, 0) ≠ 0`,
`f(x, y) = clamp(x₀ - y₀, -1, 1)` satisfies `IsQuadraticallyApproximableAt f 0 g 0 0` and `π κ`
supported on `(0, ±κ)` satisfies `‖Cov‖ = O_=(κ^2)`, yet `E[‖F_t‖^2] = 0` identically. -/
theorem theorem1_cov_degeneracy_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ min 1 (max (-1) (x.ofLp 0 - y.ofLp 0))
    let π : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) := fun κ ↦
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (EuclideanSpace.single 1 κ) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-EuclideanSpace.single 1 κ)
    G ≠ ⊥ ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (∃ B, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) ∧
      IsQuadraticallyApproximableAt f 0 g 0 0 ∧ g ≠ 0 ∧ HasTailConcentration π 0 ∧
      (∀ κ, 0 < κ → MemLp id 4 (π κ)) ∧ HasQuadraticCovBound π ∧
      DecaysExactRate (fun κ ↦ ‖TauCeti.covMatrix (π κ)‖) (fun κ ↦ κ ^ (2 : ℕ)) ∧
      (∀ κ, 0 < κ → ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ) = 0) ∧
      ¬ DecaysExactRate (fun κ ↦ ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
        (fun κ ↦ κ ^ (2 : ℕ)) := by
  intro G g f π
  have hG : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hskew : IsSkewSymmetric f := isSkewSymmetric_iff.mpr fun x y ↦ by
    dsimp only [f]
    have ht : y.ofLp 0 - x.ofLp 0 = -(x.ofLp 0 - y.ofLp 0) := by ring
    rw [ht]; rcases le_total (x.ofLp 0 - y.ofLp 0) (-1) with h1 | h1 <;>
      rcases le_total (x.ofLp 0 - y.ofLp 0) 1 with h2 | h2
    · rw [max_eq_left h1, min_eq_right (by norm_num), max_eq_right (by linarith),
        min_eq_left (by linarith)]
    · linarith
    · rw [max_eq_right h1, min_eq_right h2, max_eq_right (by linarith),
        min_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), min_eq_left h2, max_eq_left (by linarith),
        min_eq_right (by norm_num)]; ring
  have hmeas : Measurable (Function.uncurry f) := (continuous_const.min (continuous_const.max
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)))).measurable
  have hB1 : ∀ x y, |f x y| ≤ 1 := fun x y ↦
    abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hB : ∃ B, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B := ⟨1, zero_le_one, hB1⟩
  have hquad : IsQuadraticallyApproximableAt f 0 g 0 0 := by
    rw [isQuadraticallyApproximableAt_def]
    refine ⟨Matrix.isSymm_zero, by simp, 1 / 2, 0, by norm_num, le_rfl, fun x hx y hy ↦ ?_⟩
    have coord0 : ∀ w : EuclideanSpace ℝ (Fin 2), |w.ofLp 0| ≤ ‖w‖ := fun w ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    have hx0 := (coord0 x).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    have hy0 := (coord0 y).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    have hdiff := abs_le.mp (show |x.ofLp 0 - y.ofLp 0| ≤ 1 by
      linarith only [abs_sub (x.ofLp 0) (y.ofLp 0), hx0, hy0])
    have hclip : f x y = x.ofLp 0 - y.ofLp 0 := by
      dsimp only [f]; rw [max_eq_right hdiff.1, min_eq_right hdiff.2]
    have hg : ⟪g, x - y⟫_ℝ = x.ofLp 0 - y.ofLp 0 := by
      simp [g, PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
    simp [hclip, localQuadraticModel_def, hg]
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [g, EuclideanSpace.single] at this
  have hpi_s : ∀ κ, π κ = symmTwoDirac (EuclideanSpace.single 1 κ) := fun _ ↦ rfl
  have hconc : HasTailConcentration π 0 := by
    rw [hasTailConcentration_def]
    refine ⟨fun κ _ ↦ symmTwoDirac_isProbability _,
      fun κ _ ↦ let _ := symmTwoDirac_isProbability (EuclideanSpace.single 1 κ)
        (symmTwoDirac_memLp4 _).mono_exponent (by norm_num),
      fun κ _ ↦ symmTwoDirac_mean _, fun κ ↦ κ, decaysFasterThan_id_rpow_four_fifths, ?_⟩
    have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0); rw [decaysAtLeastAs_def] at hp4
    rw [decaysFasterThan_def]
    exact ⟨hp4.1, hp4.2.1, tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
      fun κ (hκ : 0 < κ) ↦ by
      have ht := symmTwoDirac_tail_zero (EuclideanSpace.single 1 κ)
      rw [norm_single_fin2, abs_of_pos hκ] at ht
      dsimp only; rw [hpi_s, ht]; simp)⟩
  have hcov_norm : ∀ κ, 0 < κ → ‖TauCeti.covMatrix (π κ)‖ = κ ^ 2 := fun κ hκ ↦ by
    have hsq : ‖TauCeti.covMatrix (π κ)‖ ^ 2 = (κ ^ 2) ^ 2 := by
      rw [frobenius_norm_sq_real, Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [hpi_s, symmTwoDirac_covMatrix]
      simp [EuclideanSpace.single, PiLp.single_apply]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg κ)).mp hsq
  have hcov_exact : DecaysExactRate (fun κ ↦ ‖TauCeti.covMatrix (π κ)‖) (fun κ ↦ κ ^ (2 : ℕ)) := by
    have hp2 := decaysAtLeastAs_pow (by decide : (2 : ℕ) ≠ 0); rw [decaysAtLeastAs_def] at hp2
    rw [decaysExactRate_def]
    exact ⟨hp2.1, hp2.2.1, 1, 1, one_pos, le_rfl,
      eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
      rw [hcov_norm κ hκ, abs_of_nonneg (sq_nonneg κ), one_mul]; exact ⟨le_rfl, le_rfl⟩⟩
  have hFt0 : ∀ κ, 0 < κ → ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ) = 0 :=
    edgeFlowTransitive_zero_of_pair_zero G hskew hmeas hB1
      (fun κ _ ↦ symmTwoDirac_isProbability _) fun κ _ ↦ by
      have : IsProbabilityMeasure (π κ) := symmTwoDirac_isProbability (EuclideanSpace.single 1 κ)
      have hm := memLp_uncurry_of_bound (π κ) hmeas 1 hB1
      rw [integral_finTwo_eq_iter (π κ) (fun x y ↦ f x y ^ 2) hm.integrable_sq]
      simp_rw [hpi_s, integral_symmTwoDirac]
      simp [f, EuclideanSpace.single, PiLp.neg_apply]
  exact ⟨hG, hskew, hmeas, hB, hquad, hg_ne, hconc, fun κ _ ↦ symmTwoDirac_memLp4 _,
    (hasQuadraticCovBound_def π).mpr hcov_exact.decaysAtLeastAs, hcov_exact, hFt0,
    not_decaysExactRate_of_zero hFt0 fun κ hκ ↦ sq_pos_of_pos hκ⟩

/-- General-graph Markov cyclic tail bound (`main.tex:1093-1109`): under `theorem1_upper_bounds`,
for any `α = O_>(κ^4)`, `Pr{‖F_c‖^2 ≥ α(κ)} → 0` as `κ → 0+`. -/
theorem supp_corollary1_1_of_graph {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) {z g : EuclideanSpace ℝ (Fin T)}
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))} (hconc : HasTailConcentration π z)
    (hcov : HasQuadraticCovBound π) {α : ℝ → ℝ} (hα : DecaysSlowerThan α (fun κ ↦ κ ^ (4 : ℕ))) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ) {X : V → EuclideanSpace ℝ (Fin T) |
        α κ ≤ ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2}).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hFc := (theorem1_upper_bounds G hf_skew hf_meas hB hf_quad hconc hcov).2.1
  rcases hB with ⟨B, _, hB_bd⟩
  have hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ) := by
    rw [hasTailConcentration_def] at hconc; exact hconc.1
  rw [decaysAtLeastAs_def] at hFc; rcases hFc with ⟨_, _, C, _, hC_bd⟩
  rw [decaysSlowerThan_def] at hα; rcases hα with ⟨_, hα_pos, hfast⟩
  rw [decaysFasterThan_def] at hfast
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (by simpa using hfast.2.2.const_mul C)
  filter_upwards [eventually_mem_nhdsWithin, hα_pos, hC_bd] with κ (hκ : 0 < κ) hαp hbd
  have := hprob κ hκ
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (edgeFlowCyclic_integrable_norm_sq G (π κ) hf_skew
      (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd)) (α κ)
  rw [measureReal_def] at hmarkov
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hbd; rw [abs_of_pos hκ]
  calc (Measure.pi (fun _ : V ↦ π κ)
        {X | α κ ≤ ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2}).toReal
      ≤ (∫ X, ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) /
          α κ := (le_div_iff₀' hαp).mpr hmarkov
    _ ≤ (C * κ ^ 4) / α κ := div_le_div_of_nonneg_right hbd hαp.le
    _ = C * (κ ^ 4 / α κ) := by ring

/-- Supplementary Corollary 1.1 (`main.tex:1093-1109`): on a triangle (`⊤ : SimpleGraph (Fin 3)`),
for any threshold `α = O_>(κ^4)`, `Pr{‖F_c‖^2 ≥ α(κ)} → 0` as `κ → 0+`. -/
theorem supp_corollary1_1 {T : ℕ} {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) {z g : EuclideanSpace ℝ (Fin T)}
    {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ} (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))} (hconc : HasTailConcentration π z)
    (hcov : HasQuadraticCovBound π) {α : ℝ → ℝ} (hα : DecaysSlowerThan α (fun κ ↦ κ ^ (4 : ℕ))) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {X : Fin 3 → EuclideanSpace ℝ (Fin T) |
        α κ ≤ ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic (competitiveEdgeFlow ⊤ X f)‖ ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 0) :=
  supp_corollary1_1_of_graph ⊤ hf_skew hf_meas hB hf_quad hconc hcov hα

end GaussianCounterexamplesAndCorollary

end Papers.arxiv_2402_06005

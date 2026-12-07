module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v3),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.ScoreAndCovariance

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Empirical Curvature and $L^1$ Design Lower Bounds

Uniform empirical curvature and $L^1$ design lower bounds for `arXiv:2412.05673v3`:

1. Uniform sparse empirical curvature lower bound (`uniform_sparse_curvature_lower_bound`) over all
   nonempty subsets of size at most `m n` under `m n * log (max n (p n)) = o(n)`.
2. Full-space empirical curvature lower bound (`uniform_curvature_lower_bound`) under
   `AssumptionA1`–`AssumptionA3`.
3. Scaled empirical curvature lower bounds (`uniform_scaled_curvature_lower_bound`,
   `uniform_sparse_scaled_curvature_lower_bound`).
4. Uniform $L^1$ design lower bound (`uniform_l1_design_lower_bound`) across the unit sphere under
   `AssumptionA1`, `AssumptionA2`, and `AssumptionA5`.

## Main declarations

* `Papers.arxiv_2412_05673.uniform_sparse_curvature_lower_bound`
* `Papers.arxiv_2412_05673.uniform_curvature_lower_bound`
* `Papers.arxiv_2412_05673.uniform_scaled_curvature_lower_bound`
* `Papers.arxiv_2412_05673.uniform_sparse_scaled_curvature_lower_bound`
* `Papers.arxiv_2412_05673.uniform_l1_design_lower_bound`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v3`):
  Supplement Section S.3 `\label{qterm}`, `\label{setbound}`
  (lines 1264–1500, 1653–1727, 1793–1807, 1922–1963).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

/-! ### 1. Uniform empirical curvature lower bounds -/

private lemma integral_projTimeCov_curv_eq {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {p : ℕ → ℕ} {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))}
    {ε : ∀ n : ℕ, Fin n → Ω → ℝ} {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {κ₁ κ₂ : ℝ} (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n)
    (s : Finset (Fin (p n))) {w : EuclideanSpace ℝ s} (hw : ‖w‖ = 1) (e : Fin n → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin n), (n : ℝ)⁻¹ * ∑ i : Fin n,
          (1 + (e i) ^ 2 + (κ₁ * ⟪fillVec s w, (Γ n 0).toEuclideanLin (fillVec s w)⟫)⁻¹ *
            (y i) ^ 2) ^ (-(3 / 2 : ℝ)) *
          (⟪fillVec s w, (Γ n 0).toEuclideanLin (fillVec s w)⟫⁻¹ * (y i) ^ 2)
        ∂multivariateGaussian 0 (projTimeCov n (p n) (Γ n) (fillVec s w)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (e i) := by
  rcases (assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2 with ⟨hκ₁, _, _, _, _, _, _, hΓ0_eig, _⟩
  set v := fillVec s w; have hv1 : ‖v‖ = 1 := (norm_fillVec_eq s w).trans hw
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv1; norm_num at hv1
  set σ_sq : ℝ := ⟪v, (Γ n 0).toEuclideanLin v⟫
  have hσ_pos : 0 < σ_sq := by
    have := (hΓ0_eig n hn v hv_ne).1; rw [hv1, one_pow, mul_one] at this; linarith
  have hQ_psd := (hasLaw_and_norm_projTimeCov hA2 hn v).2.1
  set Q := projTimeCov n (p n) (Γ n) v
  set φ : Fin n → ℝ → ℝ := fun i t ↦
    (1 + (e i) ^ 2 + (κ₁ * σ_sq)⁻¹ * t ^ 2) ^ (-(3 / 2 : ℝ)) * (σ_sq⁻¹ * t ^ 2)
  have hφ_bd (i : Fin n) (t : ℝ) : 0 ≤ φ i t ∧ φ i t ≤ κ₁ := by
    have heq : φ i t = (1 + (e i) ^ 2 + κ₁⁻¹ * (t / sqrt σ_sq) ^ 2) ^ (-(3 / 2 : ℝ)) *
        (t / sqrt σ_sq) ^ 2 := by
      dsimp [φ]; rw [div_pow, sq_sqrt hσ_pos.le, mul_inv, div_eq_mul_inv]; congr 1
      · congr 1; ring
      · ring
    rw [heq]; exact curvIntegrand_bounds hκ₁ (e i) (t / sqrt σ_sq)
  have hφ_cont (i : Fin n) : Continuous (φ i) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).mul (by fun_prop)
  have hint_coord (i : Fin n) : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ φ i (y i))
      (multivariateGaussian 0 Q) :=
    Integrable.of_bound ((hφ_cont i).comp ((continuous_apply i).comp
      (PiLp.continuous_ofLp 2 _))).aestronglyMeasurable κ₁ (ae_of_all _ fun y ↦
        (Real.norm_of_nonneg (hφ_bd i (y i)).1).trans_le (hφ_bd i (y i)).2)
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord i]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heval_m : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hmap_eval : (multivariateGaussian 0 Q).map (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) =
      gaussianReal 0 σ_sq.toNNReal := by
    simpa [Q, σ_sq] using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) hQ_psd (i := i)).map_eq
  have hmap_sc : (gaussianReal 0 1).map (fun z : ℝ ↦ sqrt σ_sq * z) =
      gaussianReal 0 σ_sq.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp [sq_sqrt hσ_pos.le, max_eq_left hσ_pos.le]
  have h1 := integral_map heval_m.aemeasurable (hφ_cont i).aestronglyMeasurable
    (μ := multivariateGaussian 0 Q)
  have h2 := integral_map (measurable_const_mul (sqrt σ_sq)).aemeasurable
    (hφ_cont i).aestronglyMeasurable (μ := gaussianReal 0 1)
  rw [hmap_eval] at h1; rw [hmap_sc] at h2
  rw [← h1, h2, sphCurvatureExpectation_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp [φ]; rw [mul_pow, sq_sqrt hσ_pos.le, mul_inv]
  rw [show (κ₁⁻¹ * σ_sq⁻¹) * (σ_sq * z ^ 2) = κ₁⁻¹ * z ^ 2 by field_simp [hσ_pos.ne'],
    inv_mul_cancel_left₀ hσ_pos.ne' (z ^ 2)]

private lemma curvature_herbst_fixed_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n)
    (s : Finset (Fin (p n))) {w : EuclideanSpace ℝ s} (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    P₀.real {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
          (1 + (ε n i ω) ^ 2 + (κ₁ * ⟪fillVec s w, (Γ n 0).toEuclideanLin (fillVec s w)⟫)⁻¹ *
              ⟪subVec s (X n i ω), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            (⟪fillVec s w, (Γ n 0).toEuclideanLin (fillVec s w)⟫⁻¹ *
              ⟪subVec s (X n i ω), w⟫ ^ 2) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω)|} ≤
      2 * exp (-(n : ℝ) * t ^ 2 / (100 * max κ₂ 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2 with
    ⟨hκ₁, _, hX_m, hε_m, hind_all, _, _, hΓ0_eig, _⟩
  set v := fillVec s w; have hv1 : ‖v‖ = 1 := (norm_fillVec_eq s w).trans hw
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv1; norm_num at hv1
  set σ_sq : ℝ := ⟪v, (Γ n 0).toEuclideanLin v⟫
  have hσ_gt : κ₁ < σ_sq := by simpa [hv1] using (hΓ0_eig n hn v hv_ne).1
  have hσ_pos : 0 < σ_sq := hκ₁.trans hσ_gt
  set φ : ℝ → ℝ → ℝ := fun a z ↦
    (1 + a ^ 2 + (κ₁ * σ_sq)⁻¹ * z ^ 2) ^ (-(3 / 2 : ℝ)) * (σ_sq⁻¹ * z ^ 2)
  set F_fn : (Fin n → EuclideanSpace ℝ (Fin (p n))) × (Fin n → ℝ) → ℝ := fun xe ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, φ (xe.2 i) ⟪xe.1 i, v⟫ -
      (n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (xe.2 i)
  have hF_m : Measurable F_fn := Measurable.sub
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ by
      have h1 : Measurable fun xe : (Fin n → EuclideanSpace ℝ (Fin (p n))) × (Fin n → ℝ) ↦
          xe.2 i := (measurable_pi_apply i).comp measurable_snd
      have h2 : Measurable fun xe : (Fin n → EuclideanSpace ℝ (Fin (p n))) × (Fin n → ℝ) ↦
          ⟪xe.1 i, v⟫ := (Continuous.inner ((continuous_apply i).comp continuous_fst)
            continuous_const).measurable
      exact (((measurable_const.add (h1.pow_const 2)).add
        (measurable_const.mul (h2.pow_const 2))).pow_const (-(3 / 2 : ℝ))).mul
        (measurable_const.mul (h2.pow_const 2))))
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_sphCurvatureExpectation hκ₁).comp ((measurable_pi_apply i).comp measurable_snd)))
  have hsub_ev : {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, φ (ε n i ω) ⟪subVec s (X n i ω), w⟫ -
        (n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω)|} ⊆
      {ω | t ≤ |F_fn (fun i ↦ X n i ω, fun i ↦ ε n i ω)|} := fun ω hω ↦ by
    have heq : ∑ i : Fin n, φ (ε n i ω) ⟪subVec s (X n i ω), w⟫ =
        ∑ i : Fin n, φ (ε n i ω) ⟪X n i ω, v⟫ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [inner_subVec_eq_inner_fillVec]
    simpa only [mem_ofPred_eq, F_fn, heq] using hω
  refine (measureReal_mono_fin hsub_ev).trans (measureReal_indepFun_le_of_forall_right
    (measurable_pi_iff.mpr (hX_m n)) (measurable_pi_iff.mpr (hε_m n)) (hind_all n hn)
    (measurableSet_le measurable_const (continuous_abs.measurable.comp hF_m))
    (by positivity) fun e ↦ ?_)
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ (e i) (y i)
  have hφ_lip (a z₁ z₂ : ℝ) : |φ a z₁ - φ a z₂| ≤ 5 * |z₁ - z₂| := by
    have hlip := lipschitzWith_iff_dist_le_mul.mp
      (lipschitzWith_rpow_neg_three_halves_mul_sq (sq_nonneg a)
        (inv_pos.mpr (mul_pos hκ₁ hσ_pos))) z₁ z₂
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq] at hlip
    have hrew (z : ℝ) : φ a z =
        σ_sq⁻¹ * ((1 + a ^ 2 + (κ₁ * σ_sq)⁻¹ * z ^ 2) ^ (-(3 / 2 : ℝ)) * z ^ 2) := by
      dsimp [φ]; ring
    rw [hrew z₁, hrew z₂, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
    refine (mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hσ_pos.le)).trans ?_
    have hc : σ_sq⁻¹ * (5 / sqrt ((κ₁ * σ_sq)⁻¹)) ≤ 5 := by
      rw [sqrt_inv, div_inv_eq_mul, sqrt_mul hκ₁.le, ← mul_assoc,
        show σ_sq⁻¹ * 5 * (sqrt κ₁ * sqrt σ_sq) = 5 * (sqrt κ₁ / sqrt σ_sq) by
          have hs0 : 0 < sqrt σ_sq := sqrt_pos.mpr hσ_pos
          field_simp [hs0.ne', hσ_pos.ne']; rw [sq_sqrt hσ_pos.le]]
      linarith [(div_le_one (sqrt_pos.mpr hσ_pos)).mpr (sqrt_le_sqrt hσ_gt.le)]
    nlinarith [abs_nonneg (z₁ - z₂)]
  have hG_lip : LipschitzWith (5 / sqrt n).toNNReal G :=
    lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ by
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
      dsimp [G]; rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have hsum1 : |∑ i : Fin n, (φ (e i) (y₁ i) - φ (e i) (y₂ i))| ≤
          5 * ∑ i : Fin n, |y₁ i - y₂ i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          hφ_lip (e i) (y₁ i) (y₂ i)).trans_eq (Finset.mul_sum _ _ _).symm)
      have hcs : ∑ i : Fin n, |y₁ i - y₂ i| ≤ sqrt n * ‖y₁ - y₂‖ := by
        rw [← sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ← sqrt_sq (norm_nonneg _),
          ← sqrt_mul (Nat.cast_nonneg n)]
        refine sqrt_le_sqrt ?_
        simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
            (f := fun i ↦ |y₁ i - y₂ i|)
      refine (mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left hcs (by norm_num)))
        (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
      have hsn : 0 < sqrt n := sqrt_pos.mpr hn_pos
      field_simp [hn_pos.ne', hsn.ne']; rw [sq_sqrt hn_pos.le]
  have hG_mean := integral_projTimeCov_curv_eq hA2 hn s hw e
  have hpre : {a : Fin n → EuclideanSpace ℝ (Fin (p n)) | (a, e) ∈ {xe | t ≤ |F_fn xe|}} =
      {x | t ≤ |G (WithLp.toLp 2 fun i ↦ ⟪x i, v⟫) -
        ∫ y', G y' ∂multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)|} := by
    ext x
    simp only [Set.mem_ofPred_eq, F_fn, G]
    rw [hG_mean]
  change (P₀.map fun ω i ↦ X n i ω).real
    {a : Fin n → EuclideanSpace ℝ (Fin (p n)) | (a, e) ∈ {xe | t ≤ |F_fn xe|}} ≤ _
  rw [hpre]
  exact (projTimeCov_herbst_le hA2 hn hv1 (by norm_num) hG_lip ht).trans_eq (by congr 2; ring)

private lemma mean_le_of_mean_sq_le {n : ℕ} (hn : 1 ≤ n) {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    {K d : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d) (hsq : (n : ℝ)⁻¹ * ∑ i : Fin n, f i ^ 2 ≤ 4 * K * d) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, f i ≤ 2 * sqrt K * sqrt d := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n : ℝ)⁻¹ * ∑ i : Fin n, f i) ^ 2 ≤ (2 * sqrt K * sqrt d) ^ 2 := by
    have hch := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := f)
    simp only [Finset.card_univ, Fintype.card_fin] at hch
    rw [mul_pow, inv_pow, mul_pow, mul_pow, sq_sqrt hK, sq_sqrt hd]
    refine (mul_le_mul_of_nonneg_left hch (by positivity)).trans ?_
    rw [show ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ i : Fin n, f i ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f i ^ 2 by field_simp [hn_pos.ne']]
    linarith
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ hf i)
  exact (sqrt_sq hnn).symm.trans_le ((sqrt_le_sqrt h1).trans_eq (sqrt_sq (by positivity)))

private lemma scaled_curv_sum_ge {n : ℕ} (hn : 1 ≤ n) {a_sc b_sc : ℝ}
    (ha : 0 ≤ a_sc) (hb : 0 ≤ b_sc) (e y : Fin n → ℝ) :
    (max (max a_sc b_sc) 1) ^ (-(3 / 2 : ℝ)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + (e i) ^ 2 + (y i) ^ 2) ^ (-(3 / 2 : ℝ)) * (y i) ^ 2) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + a_sc * (e i) ^ 2 + b_sc * (y i) ^ 2) ^ (-(3 / 2 : ℝ)) * (y i) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set M : ℝ := max (max a_sc b_sc) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ 1)
  rw [show M ^ (-(3 / 2 : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + (e i) ^ 2 + (y i) ^ 2) ^ (-(3 / 2 : ℝ)) * (y i) ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, M ^ (-(3 / 2 : ℝ)) *
        ((1 + (e i) ^ 2 + (y i) ^ 2) ^ (-(3 / 2 : ℝ)) * (y i) ^ 2) by rw [← Finset.mul_sum]; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
  have haM : a_sc ≤ M := (le_max_left a_sc b_sc).trans (le_max_left _ 1)
  have hbM : b_sc ≤ M := (le_max_right a_sc b_sc).trans (le_max_left _ 1)
  have hM1 : 1 ≤ M := le_max_right _ 1
  have hbase : 1 + a_sc * (e i) ^ 2 + b_sc * (y i) ^ 2 ≤ M * (1 + (e i) ^ 2 + (y i) ^ 2) := by
    nlinarith [sq_nonneg (e i), sq_nonneg (y i)]
  rw [← mul_assoc]
  have hmr : M ^ (-(3 / 2 : ℝ)) * (1 + (e i) ^ 2 + (y i) ^ 2) ^ (-(3 / 2 : ℝ)) =
      (M * (1 + (e i) ^ 2 + (y i) ^ 2)) ^ (-(3 / 2 : ℝ)) :=
    (mul_rpow hM_pos.le (by positivity) (z := -(3 / 2 : ℝ))).symm
  exact mul_le_mul_of_nonneg_right
    (hmr.trans_le (rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num))) (sq_nonneg _)

private lemma isLittleO_mul_log_max_of_mul_log {p : ℕ → ℕ}
    (hp_o : (fun n : ℕ ↦ (p n : ℝ) * log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ (p n : ℝ) * log (max (n : ℝ) (p n : ℝ))) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hsqrt : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  filter_upwards
    [eventually_ge_atTop 3, hp_o.bound (half_pos hc), hsqrt.eventually (gt_mem_nhds hc)] with
    n hn3 hbd1 hbd2
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hM_ge3 : (3 : ℝ) ≤ max (n : ℝ) (p n : ℝ) := hn_ge3.trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith))),
    Real.norm_of_nonneg hn_pos.le]
  rcases le_or_gt (p n : ℝ) (sqrt n) with hle | hgt
  · rw [max_eq_left (hle.trans (sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩))]
    have hlog : log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      linarith [log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 4)]
    have hpn_rpow : (p n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by rwa [← sqrt_eq_rpow]
    have hprod_eq : (n : ℝ) ^ (1 / 2 : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) =
        4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by
      have hr : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) =
          (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by
        rw [← rpow_add hn_pos, ← rpow_add_one hn_pos.ne']
        congr 1; norm_num
      linarith
    have hmul : (p n : ℝ) * log (n : ℝ) ≤ (4 * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (n : ℝ) :=
      (mul_le_mul hpn_rpow hlog (log_nonneg (by linarith)) (by positivity)).trans_eq hprod_eq
    nlinarith
  · have hp_ge1 : (1 : ℝ) < p n := ((lt_sqrt zero_le_one).mpr (by linarith)).trans hgt
    have hlog_n : log (n : ℝ) ≤ 2 * log (p n : ℝ) := by
      have h1 := log_le_log (sqrt_pos.mpr hn_pos) hgt.le; rw [log_sqrt hn_pos.le] at h1; linarith
    have hlog_max : log (max (n : ℝ) (p n : ℝ)) ≤ 2 * log (p n : ℝ) := by
      rcases le_total (n : ℝ) (p n : ℝ) with hnp | hpn
      · rw [max_eq_right hnp]; linarith [log_pos hp_ge1]
      · rw [max_eq_left hpn]; exact hlog_n
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_pos hp_ge1).le),
      Real.norm_of_nonneg hn_pos.le] at hbd1
    nlinarith [mul_le_mul_of_nonneg_left hlog_max (Nat.cast_nonneg (p n))]

private lemma subVec_curv_diff_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ M₁ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) (hM₁ : 0 < M₁)
    (s : Finset (Fin (p n))) {η : ℝ≥0} (hη : 0 < η)
    (hη_small : 10 * sqrt (max κ₂ 1) * sqrt (s.card : ℝ) * (η : ℝ) ≤ κ₁ * M₁ / 4) :
    P₀.real (({ω | ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
              ⟪subVec s (X n i ω), u⟫ ^ 2 < κ₁ * M₁ / 4} ∩
        {ω | 3 * M₁ / 4 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω)}) \
        {ω | 4 * max κ₂ 1 * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2}) ≤
      (1 + 2 / (η : ℝ)) ^ s.card * 2 * exp (-(n : ℝ) * M₁ ^ 2 / (1600 * max κ₂ 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2 with ⟨hκ₁, _, _, _, _, _, _, hΓ0_eig, _⟩
  set K₂ : ℝ := max κ₂ 1; have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right κ₂ 1)
  rcases TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ s) (η := η) hη.ne' with
    ⟨N, hN_sph, hN_cov, hN_card⟩
  rw [finrank_euclideanSpace, Fintype.card_coe] at hN_card
  set f_curv : Ω → EuclideanSpace ℝ s → ℝ := fun ω u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
    (1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
      ⟪subVec s (X n i ω), u⟫ ^ 2
  set E_w : EuclideanSpace ℝ s → Set Ω := fun w ↦ {ω | M₁ / 4 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
      (1 + (ε n i ω) ^ 2 + (κ₁ * ⟪fillVec s w, (Γ n 0).toEuclideanLin (fillVec s w)⟫)⁻¹ *
          ⟪subVec s (X n i ω), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
        (⟪fillVec s w, (Γ n 0).toEuclideanLin (fillVec s w)⟫⁻¹ * ⟪subVec s (X n i ω), w⟫ ^ 2) -
    (n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω)|}
  have hsub : (({ω | ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧ f_curv ω u < κ₁ * M₁ / 4} ∩
        {ω | 3 * M₁ / 4 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω)}) \
        {ω | 4 * K₂ * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2}) ⊆
      ⋃ w ∈ N, E_w w := by
    rintro ω ⟨⟨⟨u, hu, hfu⟩, hmean_g⟩, hC⟩
    simp only [mem_ofPred_eq, not_lt] at hmean_g hC
    rcases hN_cov.exists_norm_sub_le (by simp [hu] : u ∈ Metric.sphere 0 1) with ⟨w, hwN, huw⟩
    have hw1 : ‖w‖ = 1 := by simpa using hN_sph hwN
    have hlip_uw : |f_curv ω u - f_curv ω w| ≤ κ₁ * M₁ / 4 := by
      dsimp [f_curv]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have hterm (i : Fin n) :
          |(1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
              ⟪subVec s (X n i ω), u⟫ ^ 2 -
            (1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
              ⟪subVec s (X n i ω), w⟫ ^ 2| ≤ 5 * ‖u - w‖ * ‖subVec s (X n i ω)‖ := by
        have hl := lipschitzWith_iff_dist_le_mul.mp
          (lipschitzWith_rpow_neg_three_halves_mul_sq_one (sq_nonneg (ε n i ω)))
          ⟪subVec s (X n i ω), u⟫ ⟪subVec s (X n i ω), w⟫
        simp only [NNReal.coe_ofNat, Real.dist_eq, ← inner_sub_right] at hl
        exact hl.trans (by nlinarith [abs_real_inner_le_norm (subVec s (X n i ω)) (u - w)])
      have hsum1 : (n : ℝ)⁻¹ * |∑ i : Fin n,
          ((1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
              ⟪subVec s (X n i ω), u⟫ ^ 2 -
            (1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
              ⟪subVec s (X n i ω), w⟫ ^ 2)| ≤
          5 * ‖u - w‖ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖) :=
        (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.mul_sum _ _ _).symm))
          (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
      have hnorm_l1 := mean_le_of_mean_sq_le hn (fun i ↦ norm_nonneg (subVec s (X n i ω)))
        hK₂.le (Nat.cast_nonneg _) hC
      exact hsum1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (by simpa using huw) (by norm_num))
        hnorm_l1 (by positivity) (by positivity)).trans (by linarith))
    have hfw_lt : f_curv ω w < κ₁ * M₁ / 2 := by linarith [neg_le_of_abs_le hlip_uw]
    set v := fillVec s w; have hv1 : ‖v‖ = 1 := (norm_fillVec_eq s w).trans hw1
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv1; norm_num at hv1
    set σ_sq : ℝ := ⟪v, (Γ n 0).toEuclideanLin v⟫
    have hσ_gt : κ₁ < σ_sq := by simpa [hv1] using (hΓ0_eig n hn v hv_ne).1
    have hσ_lt : σ_sq < κ₁⁻¹ := by simpa [hv1] using (hΓ0_eig n hn v hv_ne).2
    have hσ_pos : 0 < σ_sq := hκ₁.trans hσ_gt
    have hκσ_inv_ge1 : 1 ≤ (κ₁ * σ_sq)⁻¹ := (one_le_inv₀ (mul_pos hκ₁ hσ_pos)).mpr
      ((mul_lt_mul_of_pos_left hσ_lt hκ₁).le.trans_eq (mul_inv_cancel₀ hκ₁.ne'))
    have hσ_inv_le : σ_sq⁻¹ ≤ κ₁⁻¹ := inv_anti₀ hκ₁ hσ_gt.le
    have hZ_le : (n : ℝ)⁻¹ * ∑ i : Fin n,
          (1 + (ε n i ω) ^ 2 + (κ₁ * σ_sq)⁻¹ * ⟪subVec s (X n i ω), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            (σ_sq⁻¹ * ⟪subVec s (X n i ω), w⟫ ^ 2) ≤ κ₁⁻¹ * f_curv ω w := by
      dsimp [f_curv]
      rw [show κ₁⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            ⟪subVec s (X n i ω), w⟫ ^ 2) = (n : ℝ)⁻¹ * ∑ i : Fin n, κ₁⁻¹ *
          ((1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            ⟪subVec s (X n i ω), w⟫ ^ 2) by rw [← Finset.mul_sum]; ring]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
      set y2 := ⟪subVec s (X n i ω), w⟫ ^ 2; have hy2 : 0 ≤ y2 := sq_nonneg _
      have hbase_le : 1 + (ε n i ω) ^ 2 + y2 ≤ 1 + (ε n i ω) ^ 2 + (κ₁ * σ_sq)⁻¹ * y2 := by
        nlinarith [mul_le_mul_of_nonneg_right hκσ_inv_ge1 hy2]
      have hrpow := rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + (ε n i ω) ^ 2 + y2)
        hbase_le (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      exact (mul_le_mul hrpow (mul_le_mul_of_nonneg_right hσ_inv_le hy2) (by positivity)
        (by positivity)).trans_eq (by ring)
    have hZ_lt : (n : ℝ)⁻¹ * ∑ i : Fin n,
          (1 + (ε n i ω) ^ 2 + (κ₁ * σ_sq)⁻¹ * ⟪subVec s (X n i ω), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            (σ_sq⁻¹ * ⟪subVec s (X n i ω), w⟫ ^ 2) < M₁ / 2 :=
      hZ_le.trans_lt
        ((mul_lt_mul_of_pos_left hfw_lt (inv_pos.mpr hκ₁)).trans_eq (by field_simp [hκ₁.ne']))
    refine mem_iUnion₂.mpr ⟨w, hwN, ?_⟩
    simp only [E_w, mem_ofPred_eq]; dsimp only [v, σ_sq] at hZ_lt
    linarith [neg_le_abs ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + (ε n i ω) ^ 2 + (κ₁ * ⟪fillVec s w, (Γ n 0).toEuclideanLin (fillVec s w)⟫)⁻¹ *
            ⟪subVec s (X n i ω), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
          (⟪fillVec s w, (Γ n 0).toEuclideanLin (fillVec s w)⟫⁻¹ * ⟪subVec s (X n i ω), w⟫ ^ 2) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω))]
  refine (measureReal_mono_fin hsub).trans ((measureReal_biUnion_finset_le N _).trans ?_)
  refine (Finset.sum_le_card_nsmul N _ (2 * exp (-(n : ℝ) * M₁ ^ 2 / (1600 * K₂))) fun w hwN ↦
    (curvature_herbst_fixed_le hA2 hn s (by simpa using hN_sph hwN)
      (by positivity : 0 ≤ M₁ / 4)).trans_eq (by congr 2; dsimp [K₂]; ring)).trans ?_
  rw [nsmul_eq_mul, mul_assoc]; exact mul_le_mul_of_nonneg_right hN_card (by positivity)

/-- Uniform sparse empirical curvature lower bound over all nonempty subsets of size $\le m_n$. -/
theorem uniform_sparse_curvature_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p m : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ K_ε : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) (hA3 : AssumptionA3 P₀ ε κ₁ K_ε)
    (hnd : ErrorUniformNonDegenerate P₀ ε κ₁) (hp : Tendsto p atTop atTop)
    (hm : (fun n : ℕ ↦ (m n : ℝ) * Real.log (max (n : ℝ) (p n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ))) :
    ∃ c_curv > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω | ∃ s : Finset (Fin (p n)),
        s.Nonempty ∧ s.card ≤ m n ∧ ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
              ⟪subVec s (X n i ω), u⟫ ^ 2 < c_curv}) atTop (𝓝 0) := by
  have hκ₁ := ((assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2).1
  rcases (errorUniformNonDegenerate_def P₀ ε κ₁).mp hnd with ⟨M₁, hM₁, hM₁_le⟩
  set K₂ : ℝ := max κ₂ 1; have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right κ₂ 1)
  set c_curv : ℝ := κ₁ * M₁ / 4; have hc_pos : 0 < c_curv := by positivity
  set c₀ : ℝ := M₁ ^ 2 / (1600 * K₂); have hc₀ : 0 < c₀ := by positivity
  have hm_p : (fun n : ℕ ↦ (m n : ℝ) * log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    (Asymptotics.isBigO_iff.mpr ⟨1, by
      filter_upwards [hp.eventually_ge_atTop 1] with n hp1
      have hp_ge1 : (1 : ℝ) ≤ p n := by exact_mod_cast hp1
      have hlog_le : log (p n : ℝ) ≤ log (max (n : ℝ) (p n : ℝ)) :=
        log_le_log (by positivity) (le_max_right _ _)
      have hn1 : 0 ≤ (m n : ℝ) * log (p n : ℝ) := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hp_ge1)
      have hn2 : 0 ≤ (m n : ℝ) * log (max (n : ℝ) (p n : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (log_nonneg (hp_ge1.trans (le_max_right _ _)))
      rw [one_mul, Real.norm_of_nonneg hn1, Real.norm_of_nonneg hn2]
      exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)⟩).trans_isLittleO hm
  set a_row : ℕ → ℝ := fun n ↦ P₀.real {ω | ∃ s : Finset (Fin (p n)), s.Nonempty ∧ s.card ≤ m n ∧
      4 * K₂ * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2}
  set f_b : ℕ → ℝ := fun n ↦
    16 * K_ε / ((n : ℝ) * M₁ ^ 2) + a_row n + 2 * (n : ℝ) * exp (-(c₀ / 2) * (n : ℝ))
  refine ⟨c_curv, hc_pos, squeeze_zero_norm' (a := f_b) ?_ ?_⟩
  · have hthresh : ∀ᶠ n : ℕ in atTop, 10 * sqrt K₂ / sqrt (max (n : ℝ) (p n : ℝ)) ≤ c_curv :=
      ((tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_atTop_mono
        (fun n : ℕ ↦ le_max_left (n : ℝ) (p n : ℝ)) tendsto_natCast_atTop_atTop))).eventually
        (gt_mem_nhds hc_pos)).mono fun _ hlt ↦ hlt.le
    filter_upwards [eventually_ge_atTop 3, hp.eventually_ge_atTop 3,
      hm.bound (show 0 < c₀ / 8 by positivity), hm.bound (by norm_num : (0 : ℝ) < 1), hthresh] with
      n hn3 hp3 hbd1 hbd2 hth
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hn : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hp_pos : (0 : ℝ) < p n := by exact_mod_cast (by omega : 0 < p n)
    set M_np : ℝ := max (n : ℝ) (p n : ℝ)
    have hM_ge3 : 3 ≤ M_np := (by exact_mod_cast hn3 : (3 : ℝ) ≤ n).trans (le_max_left _ _)
    have hM_pos : 0 < M_np := by positivity
    have hlogM_ge1 : 1 ≤ log M_np :=
      (le_log_iff_exp_le hM_pos).mpr (exp_one_lt_three.le.trans hM_ge3)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)),
      Real.norm_of_nonneg hn_pos.le] at hbd1 hbd2
    have hm_le_n : (m n : ℝ) ≤ n := by
      nlinarith [mul_le_mul_of_nonneg_left hlogM_ge1 (Nat.cast_nonneg (m n))]
    set B_bad : Set Ω := {ω | M₁ / 4 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
        sphCurvatureExpectation κ₁ (ε n i ω) -
          ∫ ω', sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω') ∂P₀|}
    set R_bad : Set Ω := {ω | ∃ s : Finset (Fin (p n)), s.Nonempty ∧ s.card ≤ m n ∧
        4 * K₂ * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2}
    set H_s : Finset (Fin (p n)) → Set Ω := fun s ↦
      ({ω | ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
              ⟪subVec s (X n i ω), u⟫ ^ 2 < c_curv} ∩
        {ω | 3 * M₁ / 4 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω)}) \
        {ω | 4 * K₂ * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2}
    have hsplit : {ω | ∃ s : Finset (Fin (p n)), s.Nonempty ∧ s.card ≤ m n ∧
          ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (1 + (ε n i ω) ^ 2 + ⟪subVec s (X n i ω), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
              ⟪subVec s (X n i ω), u⟫ ^ 2 < c_curv} ⊆
        B_bad ∪ R_bad ∪
          ⋃ k ∈ Finset.Icc 1 (m n),
            ⋃ s ∈ (Finset.univ : Finset (Fin (p n))).powersetCard k, H_s s := by
      rintro ω ⟨s, hs_ne, hs_card, u, hu, hcurv⟩
      by_cases hB : ω ∈ B_bad
      · exact Or.inl (Or.inl hB)
      · by_cases hCs : 4 * K₂ * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2
        · exact Or.inl (Or.inr ⟨s, hs_ne, hs_card, hCs⟩)
        · right; simp only [B_bad, mem_ofPred_eq, not_le] at hB
          have hmean_lower : 3 * M₁ / 4 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              sphCurvatureExpectation κ₁ (ε n i ω) := by
            have h1 := (abs_lt.mp hB).1
            have h2 := hM₁_le n hn
            linarith
          exact mem_iUnion₂.mpr ⟨s.card, Finset.mem_Icc.mpr ⟨hs_ne.card_pos, hs_card⟩,
            mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard_univ.mpr rfl,
              ⟨⟨⟨u, hu, hcurv⟩, hmean_lower⟩, hCs⟩⟩⟩
    refine (measureReal_mono_fin hsplit).trans
      ((measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) le_rfl).trans ?_))
    have hB_le : P₀.real B_bad ≤ 16 * K_ε / ((n : ℝ) * M₁ ^ 2) :=
      (measureReal_abs_mean_sphCurvatureExpectation_sub_ge_le hκ₁ hA3 hn
        (by positivity : 0 < M₁ / 4)).trans_eq (by ring)
    let η : ℝ≥0 := (M_np⁻¹).toNNReal
    have hη_pos : 0 < η := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]; positivity
    have hη_coe : (η : ℝ) = M_np⁻¹ := Real.coe_toNNReal _ (by positivity)
    have hU_le : P₀.real (⋃ k ∈ Finset.Icc 1 (m n),
        ⋃ s ∈ (Finset.univ : Finset (Fin (p n))).powersetCard k, H_s s) ≤
        2 * (n : ℝ) * exp (-(c₀ / 2) * (n : ℝ)) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have hk_le (k : ℕ) (hk : k ∈ Finset.Icc 1 (m n)) :
          P₀.real (⋃ s ∈ (Finset.univ : Finset (Fin (p n))).powersetCard k, H_s s) ≤
            2 * exp (-(c₀ / 2) * (n : ℝ)) := by
        have hk_m : k ≤ m n := (Finset.mem_Icc.mp hk).2
        have hk_le_M : (k : ℝ) ≤ M_np :=
          (by exact_mod_cast hk_m : (k : ℝ) ≤ m n).trans (hm_le_n.trans (le_max_left _ _))
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        have hs_le (s : Finset (Fin (p n)))
            (hs : s ∈ (Finset.univ : Finset (Fin (p n))).powersetCard k) :
            P₀.real (H_s s) ≤ 2 * exp (-(c₀ / 2) * (n : ℝ)) / (p n : ℝ) ^ k := by
          have hsc : s.card = k := Finset.mem_powersetCard_univ.mp hs
          have hη_s : 10 * sqrt K₂ * sqrt (s.card : ℝ) * (η : ℝ) ≤ c_curv := by
            rw [hsc, hη_coe, mul_assoc (10 * sqrt K₂)]
            have h1 : sqrt (k : ℝ) * M_np⁻¹ ≤ 1 / sqrt M_np := by
              have hsM : 0 < sqrt M_np := sqrt_pos.mpr hM_pos
              rw [le_div_iff₀ hsM, mul_assoc]
              have hsq : sqrt (k : ℝ) * sqrt M_np ≤ M_np :=
                (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hk_le_M) hsM.le).trans_eq
                  (mul_self_sqrt hM_pos.le)
              calc sqrt (k : ℝ) * (M_np⁻¹ * sqrt M_np) =
                    M_np⁻¹ * (sqrt (k : ℝ) * sqrt M_np) := by ring
                _ ≤ M_np⁻¹ * M_np := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hM_pos.le)
                _ = 1 := inv_mul_cancel₀ hM_pos.ne'
            exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
              ((by ring : 10 * sqrt K₂ * (1 / sqrt M_np) = 10 * sqrt K₂ / sqrt M_np).le.trans hth)
          have hH := (subVec_curv_diff_measureReal_le hA2 hn hM₁ s hη_pos hη_s).trans_eq
            (by rw [hsc, hη_coe, div_inv_eq_mul])
          rw [le_div_iff₀ (pow_pos hp_pos k), mul_comm]
          refine (mul_le_mul_of_nonneg_left hH (pow_nonneg hp_pos.le k)).trans ?_
          have h12M : 1 + 2 * M_np ≤ M_np ^ 2 := by
            have hsq_nn : 0 ≤ (M_np - 2) ^ 2 + 3 * (M_np - 3) := by
              nlinarith [sq_nonneg (M_np - 2)]
            nlinarith [hM_ge3]
          have hbase_le : (p n : ℝ) * (1 + 2 * M_np) ≤ M_np ^ 3 :=
            (mul_le_mul (le_max_right (n : ℝ) (p n : ℝ)) h12M (by positivity) hM_pos.le).trans_eq
              (by ring)
          have hpow3 : ((p n : ℝ) * (1 + 2 * M_np)) ^ k ≤ exp (3 * (k : ℝ) * log M_np) :=
            (pow_le_pow_left₀ (by positivity) hbase_le k).trans_eq (by
              conv_lhs => rw [← pow_mul, ← exp_log hM_pos, ← exp_nat_mul]
              congr 1; push_cast; ring)
          have hk_log : 3 * (k : ℝ) * log M_np ≤ (c₀ / 2) * (n : ℝ) := by
            have hkm : (k : ℝ) ≤ m n := by exact_mod_cast hk_m
            nlinarith [mul_le_mul_of_nonneg_right hkm (by positivity : 0 ≤ log M_np)]
          calc (p n : ℝ) ^ k * ((1 + 2 * M_np) ^ k * 2 * exp (-(n : ℝ) * M₁ ^ 2 / (1600 * K₂)))
              = 2 * (((p n : ℝ) * (1 + 2 * M_np)) ^ k * exp (-c₀ * (n : ℝ))) := by
                rw [mul_pow]; dsimp [c₀]; ring_nf
            _ ≤ 2 * (exp (3 * (k : ℝ) * log M_np) * exp (-c₀ * (n : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3 (exp_nonneg _))
                  zero_le_two
            _ = 2 * exp (3 * (k : ℝ) * log M_np + -c₀ * (n : ℝ)) := by rw [← exp_add]
            _ ≤ 2 * exp (-(c₀ / 2) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) zero_le_two
        refine (Finset.sum_le_card_nsmul _ _ _ hs_le).trans ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hch : (((p n).choose k : ℕ) : ℝ) ≤ (p n : ℝ) ^ k :=
          by exact_mod_cast Nat.choose_le_pow (p n) k
        exact (mul_le_mul_of_nonneg_right hch (by positivity)).trans_eq (by field_simp [hp_pos.ne'])
      refine (Finset.sum_le_card_nsmul _ _ _ hk_le).trans ?_
      rw [Nat.card_Icc, show m n + 1 - 1 = m n by omega, nsmul_eq_mul]
      nlinarith [exp_pos (-(c₀ / 2) * (n : ℝ))]
    exact add_le_add (add_le_add hB_le le_rfl) hU_le
  · have h1 : Tendsto (fun n : ℕ ↦ 16 * K_ε / ((n : ℝ) * M₁ ^ 2)) atTop (𝓝 0) := by
      have hfn : (fun n : ℕ ↦ 16 * K_ε / ((n : ℝ) * M₁ ^ 2)) =
          fun n : ℕ ↦ (16 * K_ε / M₁ ^ 2) / (n : ℝ) := by
        ext n; rw [div_div, mul_comm (M₁ ^ 2)]
      rw [hfn]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := uniform_sparse_sum_norm_sq_tendsto hA2 hp hm_p
    have h3 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * exp (-(c₀ / 2) * (n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, rpow_one, mul_assoc] using tendsto_const_nhds (x := (2 : ℝ)).mul
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c₀ / 2) (half_pos hc₀)).comp
          tendsto_natCast_atTop_atTop)
    simpa [f_b, a_row] using (h1.add h2).add h3

/-- Uniform full-space empirical curvature lower bound (`\eqref{qterm}`). -/
theorem uniform_curvature_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α : ℕ → ℝ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ K_ε : ℝ}
    (hA1 : AssumptionA1 p α) (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂)
    (hA3 : AssumptionA3 P₀ ε κ₁ K_ε) (hnd : ErrorUniformNonDegenerate P₀ ε κ₁) :
    ∃ c_curv > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω | ∃ u : EuclideanSpace ℝ (Fin (p n)),
        ‖u‖ = 1 ∧ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (1 + (ε n i ω) ^ 2 + ⟪X n i ω, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            ⟪X n i ω, u⟫ ^ 2 < c_curv}) atTop (𝓝 0) := by
  rcases (assumptionA1_def p α).mp hA1 with ⟨hp_o, hp, _, _⟩
  rcases uniform_sparse_curvature_lower_bound hA2 hA3 hnd hp
    (isLittleO_mul_log_max_of_mul_log hp_o) with ⟨c_curv, hc_pos, hlim⟩
  refine ⟨c_curv, hc_pos, squeeze_zero_norm' ?_ hlim⟩
  filter_upwards [hp.eventually_ge_atTop 1] with n hp1
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have : Nonempty (Fin (p n)) := ⟨⟨0, hp1⟩⟩
  refine measureReal_mono_fin fun ω ⟨u, hu, hlt⟩ ↦ ⟨Finset.univ, Finset.univ_nonempty, by simp,
    subVec Finset.univ u, (norm_subVec_univ u).trans hu, ?_⟩
  simpa only [inner_subVec_eq_inner_fillVec, fillVec_subVec_univ] using hlt

/-- Scaled full-space empirical curvature lower bound (`\eqref{bfn}`). -/
theorem uniform_scaled_curvature_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α : ℕ → ℝ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ K_ε : ℝ}
    (hA1 : AssumptionA1 p α) (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂)
    (hA3 : AssumptionA3 P₀ ε κ₁ K_ε) (hnd : ErrorUniformNonDegenerate P₀ ε κ₁)
    {a_sc b_sc : ℝ} (ha : 0 ≤ a_sc) (hb : 0 ≤ b_sc) :
    ∃ c_curv > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω | ∃ u : EuclideanSpace ℝ (Fin (p n)),
        ‖u‖ = 1 ∧ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (1 + a_sc * (ε n i ω) ^ 2 + b_sc * ⟪X n i ω, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            ⟪X n i ω, u⟫ ^ 2 < c_curv}) atTop (𝓝 0) := by
  rcases uniform_curvature_lower_bound hA1 hA2 hA3 hnd with ⟨c₀, hc₀, hlim⟩
  have hMr : 0 < (max (max a_sc b_sc) 1) ^ (-(3 / 2 : ℝ)) :=
    rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ 1)) _
  refine ⟨(max (max a_sc b_sc) 1) ^ (-(3 / 2 : ℝ)) * c₀, mul_pos hMr hc₀,
    squeeze_zero_norm' ?_ hlim⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono_fin fun ω ⟨u, hu, hlt⟩ ↦ ⟨u, hu, lt_of_mul_lt_mul_left
    ((scaled_curv_sum_ge hn ha hb (fun i ↦ ε n i ω) (fun i ↦ ⟪X n i ω, u⟫)).trans_lt hlt) hMr.le⟩

/-- Scaled uniform sparse empirical curvature lower bound over all nonempty subsets of size
$\le m_n$. -/
theorem uniform_sparse_scaled_curvature_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p m : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ K_ε : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) (hA3 : AssumptionA3 P₀ ε κ₁ K_ε)
    (hnd : ErrorUniformNonDegenerate P₀ ε κ₁) (hp : Tendsto p atTop atTop)
    (hm : (fun n : ℕ ↦ (m n : ℝ) * Real.log (max (n : ℝ) (p n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ))) {a_sc b_sc : ℝ} (ha : 0 ≤ a_sc) (hb : 0 ≤ b_sc) :
    ∃ c_curv > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω | ∃ s : Finset (Fin (p n)),
        s.Nonempty ∧ s.card ≤ m n ∧ ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (1 + a_sc * (ε n i ω) ^ 2 + b_sc * ⟪subVec s (X n i ω), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
              ⟪subVec s (X n i ω), u⟫ ^ 2 < c_curv}) atTop (𝓝 0) := by
  rcases uniform_sparse_curvature_lower_bound hA2 hA3 hnd hp hm with ⟨c₀, hc₀, hlim⟩
  have hMr : 0 < (max (max a_sc b_sc) 1) ^ (-(3 / 2 : ℝ)) :=
    rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ 1)) _
  refine ⟨(max (max a_sc b_sc) 1) ^ (-(3 / 2 : ℝ)) * c₀, mul_pos hMr hc₀,
    squeeze_zero_norm' ?_ hlim⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono_fin fun ω ⟨s, hs1, hs2, u, hu, hlt⟩ ↦ ⟨s, hs1, hs2, u, hu,
    lt_of_mul_lt_mul_left
      ((scaled_curv_sum_ge hn ha hb (fun i ↦ ε n i ω)
        (fun i ↦ ⟪subVec s (X n i ω), u⟫)).trans_lt hlt)
      hMr.le⟩

/-! ### 2. Uniform $L^1$ design lower bound (`\eqref{infsum}`) -/

private lemma integral_exp_neg_abs_gaussianReal_le {κ₃ : ℝ} (hκ₃ : 0 < κ₃) (a : ℝ) :
    ∫ u : ℝ, exp (-(8 / sqrt κ₃) * |sqrt κ₃ * u + a|) ∂gaussianReal 0 1 ≤ 1 / 2 := by
  have hs3 : 0 < sqrt κ₃ := sqrt_pos.mpr hκ₃
  set r : ℝ := sqrt κ₃ / 4; set s : ℝ := 8 / sqrt κ₃; have hs_pos : 0 < s := by positivity
  set g : ℝ → ℝ := fun u ↦ exp (-s * |sqrt κ₃ * u + a|)
  have hg_le1 (u : ℝ) : g u ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le) (abs_nonneg _))
  have hg_int : Integrable g (gaussianReal 0 1) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by dsimp [g]; fun_prop)) 1
      (ae_of_all _ fun u ↦ (Real.norm_of_nonneg (exp_nonneg _)).trans_le (hg_le1 u))
  set I_a : Set ℝ := Set.Icc ((-r - a) / sqrt κ₃) ((r - a) / sqrt κ₃)
  have hpdf_le (u : ℝ) : gaussianPDFReal 0 1 u ≤ 1 / 2 := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have h2pi : (2 : ℝ) ≤ sqrt (2 * Real.pi) :=
      (le_sqrt zero_le_two (by positivity)).mpr (by linarith [Real.pi_gt_three])
    exact (mul_le_mul (inv_anti₀ zero_lt_two h2pi)
      (exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])) (exp_nonneg _) (by positivity)).trans_eq
      (by norm_num)
  have hmeas_I : (gaussianReal 0 1).real I_a ≤ 1 / 4 := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero I_a,
      ENNReal.toReal_ofReal (integral_nonneg fun u ↦ gaussianPDFReal_nonneg 0 1 u)]
    have : IsFiniteMeasure (volume.restrict I_a) :=
      ⟨by rw [Measure.restrict_apply_univ]; dsimp [I_a]; rw [Real.volume_Icc]
          exact ENNReal.ofReal_lt_top⟩
    refine (integral_mono (integrable_gaussianPDFReal 0 1).restrict (integrable_const (1 / 2 : ℝ))
      hpdf_le).trans ?_
    have hlen : (r - a) / sqrt κ₃ - (-r - a) / sqrt κ₃ = 1 / 2 := by
      dsimp [r]; field_simp [hs3.ne']; ring
    rw [setIntegral_const, smul_eq_mul, Measure.real,
      show I_a = Set.Icc ((-r - a) / sqrt κ₃) ((r - a) / sqrt κ₃) from rfl,
      Real.volume_Icc, hlen, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hg_compl : ∀ u ∈ I_aᶜ, g u ≤ 1 / 4 := fun u hu ↦ by
    have hgt : r < |sqrt κ₃ * u + a| := by
      by_contra hle; apply hu; rw [not_lt, abs_le] at hle
      exact ⟨(div_le_iff₀ hs3).mpr (by linarith), (le_div_iff₀ hs3).mpr (by linarith)⟩
    have hsr : 2 ≤ s * |sqrt κ₃ * u + a| := by
      have : s * r = 2 := by dsimp [s, r]; field_simp [hs3.ne']; norm_num
      nlinarith
    have hexp2 : exp (-2) ≤ 1 / 4 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos 2), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [add_one_le_exp (1 : ℝ), exp_pos 1]
    exact (exp_le_exp.mpr (by linarith)).trans hexp2
  rw [← integral_add_compl (s := I_a) measurableSet_Icc hg_int]
  have hpart1 : ∫ u in I_a, g u ∂gaussianReal 0 1 ≤ 1 / 4 :=
    (integral_mono hg_int.restrict (integrable_const (1 : ℝ)) hg_le1).trans
      (by rw [setIntegral_const, smul_eq_mul, mul_one]; exact hmeas_I)
  have hpart2 : ∫ u in I_aᶜ, g u ∂gaussianReal 0 1 ≤ 1 / 4 := by
    refine (setIntegral_mono_on hg_int.restrict (integrable_const (1 / 4 : ℝ))
      measurableSet_Icc.compl hg_compl).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have hprob1 : (gaussianReal 0 1).real I_aᶜ ≤ 1 :=
      (measureReal_mono_fin (Set.subset_univ I_aᶜ)).trans_eq probReal_univ
    nlinarith [measureReal_nonneg (μ := gaussianReal 0 1) (s := I_aᶜ)]
  linarith

private lemma l1_proj_fixed_tail_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α τ_sq : ℕ → ℝ}
    {β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ κ₃ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) (hA5 : AssumptionA5 P₀ α τ_sq β₀ ε Γ κ₃)
    {n : ℕ} (hn : 1 ≤ n) {v : EuclideanSpace ℝ (Fin (p n))} (hv : ‖v‖ = 1) :
    P₀.real {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X n i ω, v⟫| ≤ log 2 * sqrt κ₃ / 16} ≤
      exp (-(log 2 / 2) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ₃ : 0 < κ₃ := ((assumptionA5_def P₀ α τ_sq β₀ ε Γ κ₃).mp hA5).2.2.1
  have hs3 : 0 < sqrt κ₃ := sqrt_pos.mpr hκ₃
  set s : ℝ := 8 / sqrt κ₃; have hs_pos : 0 < s := by positivity
  set c_l1 : ℝ := log 2 * sqrt κ₃ / 16
  rcases hasLaw_and_norm_projTimeCov hA2 hn v with ⟨hY_law, _, _⟩
  set Q := projTimeCov n (p n) (Γ n) v
  set R_mat := Q - κ₃ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hconv : (multivariateGaussian 0 R_mat) ∗
      (multivariateGaussian 0 (κ₃ • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      multivariateGaussian 0 Q := by
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (posSemidef_projTimeCov_sub_smul_one hA2 hA5 hn hv) (Matrix.PosSemidef.one.smul hκ₃.le),
      add_zero, sub_add_cancel]
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ exp (-s * ∑ i : Fin n, |y i|)
  have hψ_cont : Continuous ψ := by dsimp [ψ]; fun_prop
  have hψ_bd (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ ψ y ∧ ψ y ≤ 1 :=
    ⟨exp_nonneg _, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))⟩
  have hψ_int (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] :
      Integrable ψ μ :=
    Integrable.of_bound hψ_cont.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (hψ_bd y).1).trans_le (hψ_bd y).2)
  let scaleFn : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun z ↦ sqrt κ₃ • WithLp.toLp 2 z
  have hmap_scale : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map scaleFn =
      multivariateGaussian 0 (κ₃ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 (sqrt κ₃)
    simp only [smul_zero, zero_add, sq_sqrt hκ₃.le] at h1
    rw [← h1, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
    simp only [PiLp.zero_apply]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hinner_le (w : EuclideanSpace ℝ (Fin n)) :
      ∫ z, ψ (w + z) ∂multivariateGaussian 0 (κ₃ • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤
        (1 / 2 : ℝ) ^ n := by
    have hint_eq := integral_map
      ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).const_smul (sqrt κ₃)).measurable.aemeasurable
      (f := fun z ↦ ψ (w + z))
      (hψ_cont.comp ((continuous_const (y := w)).add continuous_id)).aestronglyMeasurable
      (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    have hint_eq' :
        ∫ z, ψ (w + z) ∂((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map scaleFn) =
          ∫ z, ψ (w + scaleFn z) ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := hint_eq
    rw [hmap_scale] at hint_eq'; rw [hint_eq']
    have hprod_eq (z : Fin n → ℝ) :
        ψ (w + scaleFn z) = ∏ i : Fin n, exp (-s * |sqrt κ₃ * z i + w i|) := by
      dsimp [ψ, scaleFn]; rw [← exp_sum, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by congr 2; exact add_comm _ _
    simp_rw [hprod_eq]
    rw [integral_fintype_prod_eq_prod
      (f := fun i : Fin n ↦ fun t : ℝ ↦ exp (-s * |sqrt κ₃ * t + w i|))]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ exp_nonneg _)
      fun i _ ↦ integral_exp_neg_abs_gaussianReal_le hκ₃ (w i)).trans_eq (by simp)
  have hmgf_Q : ∫ y, ψ y ∂multivariateGaussian 0 Q ≤ (1 / 2 : ℝ) ^ n := by
    have hconv_int : Integrable ψ ((multivariateGaussian 0 R_mat) ∗
        (multivariateGaussian 0 (κ₃ • 1))) := by rw [hconv]; exact hψ_int _
    have hprod_int := (integrable_map_measure hψ_cont.aestronglyMeasurable
      (measurable_fst.add measurable_snd).aemeasurable).mp hconv_int
    rw [← hconv, integral_conv hconv_int]
    exact (integral_mono hprod_int.integral_prod_left (integrable_const ((1 / 2 : ℝ) ^ n))
      hinner_le).trans_eq (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
  have hY_meas : Measurable fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ ⟪X n i ω, v⟫) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      (Continuous.inner continuous_id continuous_const).measurable.comp
        (((assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2).2.2.1 n i))
  set Z_rv : Ω → ℝ := fun ω ↦ ψ (WithLp.toLp 2 fun i : Fin n ↦ ⟪X n i ω, v⟫)
  have hZ_meas : Measurable Z_rv := hψ_cont.measurable.comp hY_meas
  have hmgf_P : ∫ ω, Z_rv ω ∂P₀ ≤ (1 / 2 : ℝ) ^ n := by
    have heq := integral_map hY_meas.aemeasurable hψ_cont.aestronglyMeasurable (μ := P₀)
    rw [hY_law.map_eq] at heq; exact heq.symm.trans_le hmgf_Q
  set Ev : Set Ω := {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X n i ω, v⟫| ≤ c_l1}
  set S_markov : Set Ω :=
    {ω | ENNReal.ofReal (exp (-s * (n : ℝ) * c_l1)) ≤ ENNReal.ofReal (Z_rv ω)}
  have hEv_sub : Ev ⊆ S_markov := fun ω (hω : _ ≤ c_l1) ↦ by
    have hsum_le := (inv_mul_le_iff₀ hn_pos).mp hω
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith [hs_pos.le]))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P₀) (f := fun ω ↦ ENNReal.ofReal (Z_rv ω))
    (ENNReal.measurable_ofReal.comp hZ_meas).aemeasurable
    (ENNReal.ofReal (exp (-s * (n : ℝ) * c_l1)))
  rw [(ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hZ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (hψ_bd _).1).trans_le (hψ_bd _).2))
    (ae_of_all _ fun ω ↦ (hψ_bd _).1)).symm] at hmarkov
  have hreal_mul : exp (-s * (n : ℝ) * c_l1) * P₀.real S_markov ≤ (1 / 2 : ℝ) ^ n := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (hψ_bd _).1)] at hto
    exact hto.trans hmgf_P
  rw [← le_div_iff₀' (exp_pos _)] at hreal_mul
  refine (measureReal_mono_fin hEv_sub).trans (hreal_mul.trans_eq ?_)
  have hs_c : s * (n : ℝ) * c_l1 = (log 2 / 2) * (n : ℝ) := by
    dsimp [s, c_l1]; field_simp [hs3.ne']; norm_num
  have hpow2 : (1 / 2 : ℝ) ^ n = exp (-(log 2) * (n : ℝ)) := by
    rw [one_div, inv_pow, ← exp_log (by positivity : (0 : ℝ) < 2 ^ n), log_pow, ← exp_neg]
    congr 1; ring
  rw [div_eq_mul_inv, ← exp_neg, hpow2, ← exp_add,
    show -(-s * (n : ℝ) * c_l1) = s * (n : ℝ) * c_l1 by ring, hs_c]
  congr 1; ring

/-- Uniform $L^1$ design lower bound across the unit sphere under `AssumptionA1`, `AssumptionA2`,
and `AssumptionA5` (`\eqref{infsum}`). -/
theorem uniform_l1_design_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α τ_sq : ℕ → ℝ}
    {β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ κ₃ : ℝ}
    (hA1 : AssumptionA1 p α) (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂)
    (hA5 : AssumptionA5 P₀ α τ_sq β₀ ε Γ κ₃) :
    ∃ c_l1 > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω | ∃ v : EuclideanSpace ℝ (Fin (p n)),
        ‖v‖ = 1 ∧ (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X n i ω, v⟫| < c_l1}) atTop (𝓝 0) := by
  rcases (assumptionA1_def p α).mp hA1 with ⟨hp_o, hp, _, _⟩
  have hκ₃ : 0 < κ₃ := ((assumptionA5_def P₀ α τ_sq β₀ ε Γ κ₃).mp hA5).2.2.1
  set K₂ : ℝ := max κ₂ 1; have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right κ₂ 1)
  set c_base : ℝ := log 2 * sqrt κ₃ / 16
  have hc_base : 0 < c_base := by
    have : 0 < log 2 := log_pos one_lt_two; have : 0 < sqrt κ₃ := sqrt_pos.mpr hκ₃
    dsimp [c_base]; positivity
  refine ⟨c_base / 2, half_pos hc_base, squeeze_zero_norm'
    (a := fun n : ℕ ↦ exp (-(n : ℝ) / 8) + exp (-(log 2 / 4) * (n : ℝ))) ?_ ?_⟩
  · have hthresh : ∀ᶠ n : ℕ in atTop, 2 * sqrt K₂ / sqrt (p n : ℝ) < c_base / 2 :=
      (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp hp))).eventually (gt_mem_nhds (half_pos hc_base))
    have hpo := hp_o.bound (show 0 < log 2 / 8 by have := log_pos one_lt_two; positivity)
    filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 3, hthresh, hpo] with
      n hn hp3 hth hbd
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hp_pos : (0 : ℝ) < p n := by exact_mod_cast (by omega : 0 < p n)
    have hp_ge3 : (3 : ℝ) ≤ p n := by exact_mod_cast hp3
    let η : ℝ≥0 := ((p n : ℝ)⁻¹).toNNReal
    have hη_pos : 0 < η := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]; positivity
    have hη_coe : (η : ℝ) = (p n : ℝ)⁻¹ := Real.coe_toNNReal _ (by positivity)
    rcases TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin (p n)))
      (η := η) hη_pos.ne' with ⟨N, hN_sph, hN_cov, hN_card⟩
    rw [finrank_euclideanSpace, Fintype.card_fin, hη_coe, div_inv_eq_mul] at hN_card
    set C_bad : Set Ω := {ω | 4 * K₂ * (p n : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X n i ω‖ ^ 2}
    have hsub : {ω | ∃ v : EuclideanSpace ℝ (Fin (p n)), ‖v‖ = 1 ∧
          (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X n i ω, v⟫| < c_base / 2} ⊆
        C_bad ∪ ⋃ w ∈ N, {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X n i ω, w⟫| ≤ c_base} := by
      rintro ω ⟨u, hu, hlu⟩
      by_cases hC : ω ∈ C_bad
      · exact Or.inl hC
      · right; simp only [C_bad, mem_ofPred_eq, not_lt] at hC
        rcases hN_cov.exists_norm_sub_le (by simp [hu] : u ∈ Metric.sphere 0 1) with ⟨w, hwN, huw⟩
        have hdiff : (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X n i ω, w⟫| -
            (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X n i ω, u⟫| ≤ c_base / 2 := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          have hterm (i : Fin n) : |⟪X n i ω, w⟫| - |⟪X n i ω, u⟫| ≤ ‖X n i ω‖ * ‖u - w‖ :=
            ((by rw [inner_sub_right]; exact abs_sub_abs_le_abs_sub _ _ :
              |⟪X n i ω, w⟫| - |⟪X n i ω, u⟫| ≤ |⟪X n i ω, w - u⟫|)).trans
              ((abs_real_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev]))
          have hsum1 : (n : ℝ)⁻¹ * ∑ i : Fin n, (|⟪X n i ω, w⟫| - |⟪X n i ω, u⟫|) ≤
              ‖u - w‖ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖X n i ω‖) :=
            (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
              (Finset.sum_mul _ _ _).symm) (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
          have hnorm_l1 :=
            mean_le_of_mean_sq_le hn (fun i ↦ norm_nonneg (X n i ω)) hK₂.le hp_pos.le hC
          refine hsum1.trans ((mul_le_mul (by simpa [hη_coe] using huw) hnorm_l1 (by positivity)
            (by positivity)).trans ?_)
          have hsp : 0 < sqrt (p n : ℝ) := sqrt_pos.mpr hp_pos
          rw [show (p n : ℝ)⁻¹ * (2 * sqrt K₂ * sqrt (p n : ℝ)) = 2 * sqrt K₂ / sqrt (p n : ℝ) by
            field_simp [hp_pos.ne', hsp.ne']; rw [sq_sqrt hp_pos.le]]
          exact hth.le
        exact mem_iUnion₂.mpr ⟨w, Finset.mem_coe.mp hwN,
          show (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X n i ω, w⟫| ≤ c_base by linarith⟩
    refine (measureReal_mono_fin hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
    · exact (measureReal_sum_norm_sq_gt_le hA2 hn).trans (exp_le_exp.mpr (by nlinarith))
    · refine (measureReal_biUnion_finset_le N _).trans ?_
      refine (Finset.sum_le_card_nsmul N _ _ fun w hwN ↦
        l1_proj_fixed_tail_le hA2 hA5 hn (by simpa using hN_sph hwN)).trans ?_
      rw [nsmul_eq_mul]
      have hp2 : 1 + 2 * (p n : ℝ) ≤ (p n : ℝ) ^ 2 := by
        have hsq : 0 ≤ ((p n : ℝ) - 3) * (p n : ℝ) + ((p n : ℝ) - 1) := by nlinarith
        nlinarith
      have hpow_le : (1 + 2 * (p n : ℝ)) ^ p n ≤ exp (2 * (p n : ℝ) * log (p n : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) hp2 (p n)).trans_eq (by
          conv_lhs => rw [← pow_mul, ← exp_log hp_pos, ← exp_nat_mul]
          congr 1; push_cast; ring)
      have hlog_pos : 0 < log (p n : ℝ) := log_pos (by linarith)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hn_pos.le] at hbd
      calc (N.card : ℝ) * exp (-(log 2 / 2) * (n : ℝ))
          ≤ exp (2 * (p n : ℝ) * log (p n : ℝ)) * exp (-(log 2 / 2) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (hN_card.trans hpow_le) (exp_nonneg _)
        _ = exp (2 * (p n : ℝ) * log (p n : ℝ) + -(log 2 / 2) * (n : ℝ)) := (exp_add _ _).symm
        _ ≤ exp (-(log 2 / 4) * (n : ℝ)) := exp_le_exp.mpr (by linarith)
  · have h1 : Tendsto (fun n : ℕ ↦ exp (-(n : ℝ) / 8)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_div] using tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ exp (-(log 2 / 4) * (n : ℝ))) atTop (𝓝 0) := by
      have hc : 0 < log 2 / 4 := by have := log_pos one_lt_two; positivity
      simpa [Function.comp_def, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
    simpa using h1.add h2

end Papers.arxiv_2412_05673

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2401_11081.BiasAsymptotics
public import Papers.arxiv_2401_11081.Defs
public import Papers.arxiv_2401_11081.FixedPoints
public import Papers.arxiv_2401_11081.MinimaxAndComparison
public import Papers.arxiv_2401_11081.Regularization
public import Papers.arxiv_2401_11081.VarianceAsymptotics
public import Papers.arxiv_2401_11081.WishartAndBlocks

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2401_11081.DifferentialPrivacyRisk
import Papers.arxiv_2401_11081.LabelPrivacy
import Papers.arxiv_2401_11081.ResolventTraceLimits
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Prediction Risk, Specialization, Comparison, and Joint Non-Vacuity

This module proves the headline asymptotic prediction risk theorems for `arXiv:2401.11081v1` under
standard Lean axioms:

1. **Theorem 2.5 (`\label{thm:main}`, `\label{eq:bias}`, `\label{eq:var}`)**:
   convergence in probability of `conditionalBias`, `conditionalVar`, and `conditionalRisk` of the
   interpolating estimator `interpolatingEstimator` under proportional Gaussian design asymptotics
   ($0 < \rho \le 1$ with $\psi > 1$, or $\rho = 0$ with $\psi > k$), for both general
   uncorrelated zero-mean noise and i.i.d. response noise (`thm_main_bias`,
   `thm_main_bias_unbiased`, `thm_main_var`, `thm_main_risk`, `thm_main`, and `thm_main_iid`).
2. **Corollary 3.1**: exact asymptotic bias, variance, and risk limits for the bag-level estimator
   `bagEstimator` (`corollary_bagEstimator`, $\psi > k$) and the instance-level estimator
   `instanceEstimator` (`corollary_instanceEstimator`, $\psi > 1$).
3. **Lemma 3.2**: singleton-bag exact risk equality (`lemma_comparison_bagSize_one`) and the
   signal-to-noise ratio threshold equivalence `lemma_comparison_asymptoticRisk_iff` together with
   high-probability risk ordering separation (`lemma_comparison_prob_instance_le_bag` and
   `lemma_comparison_prob_bag_lt_instance`).
4. **Joint non-vacuity witness**: an explicit non-degenerate infinite sequence of Gaussian design
   matrices, canonical bag partitions, nonzero parameter vectors, and additive Gaussian noise laws
   jointly satisfying the hypotheses of Theorem 2.5, Corollary 3.1, Lemma 3.2, Lemma 4.2, and
   Theorem 4.3 (`exists_joint_nondegenerate_model`).

## Main declarations

* `Papers.«arxiv-2401.11081».thm_main_bias`
* `Papers.«arxiv-2401.11081».thm_main_bias_unbiased`
* `Papers.«arxiv-2401.11081».thm_main_var`
* `Papers.«arxiv-2401.11081».thm_main_risk`
* `Papers.«arxiv-2401.11081».thm_main`
* `Papers.«arxiv-2401.11081».thm_main_iid`
* `Papers.«arxiv-2401.11081».corollary_bagEstimator`
* `Papers.«arxiv-2401.11081».corollary_instanceEstimator`
* `Papers.«arxiv-2401.11081».lemma_comparison_bagSize_one`
* `Papers.«arxiv-2401.11081».lemma_comparison_asymptoticRisk_iff`
* `Papers.«arxiv-2401.11081».lemma_comparison_prob_instance_le_bag`
* `Papers.«arxiv-2401.11081».lemma_comparison_prob_bag_lt_instance`
* `Papers.«arxiv-2401.11081».exists_joint_nondegenerate_model`

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  Theorem 2.5 (`\label{thm:main}`, `\label{eq:bias}`, `\label{eq:var}`, lines 229–257),
  Corollary 3.1 (lines 264–277), Lemma 3.2 (lines 282–289).
* `main_thm_proof.tex`: lines 35–97.
-/

public section

namespace Papers.arxiv_2401_11081

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal NNReal
open TauCeti.Probability (stdGaussianMatrix)

/-! ### 1. Moment, orthogonality, and shift helpers -/

section Helpers

private lemma memLp_toLp_of_coord {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {f : α → Fin d → ℝ} {p : ℝ≥0∞} (hf : ∀ j : Fin d, MemLp (fun x ↦ f x j) p μ) :
    MemLp (fun x ↦ WithLp.toLp 2 (f x)) p μ := by
  rw [show (fun x ↦ WithLp.toLp 2 (f x)) = fun x ↦ ∑ j : Fin d, f x j •
      EuclideanSpace.single j (1 : ℝ) from funext fun x ↦ by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]]
  exact memLp_finsetSum Finset.univ fun j _ ↦
    (hf j).smul (memLp_top_const (EuclideanSpace.single j (1 : ℝ)))

private lemma memLp_interpolatingEstimator {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ρ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (μw : Measure (Fin n → ℝ)) [IsFiniteMeasure μw]
    (hL2 : ∀ i : Fin n, MemLp (fun w ↦ w i) 2 μw) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    MemLp (fun w ↦ interpolatingEstimator B k ρ X₀ (X₀ *ᵥ θ₀.ofLp + w)) 2 μw := by
  set Best := interpEstimatorMatrix B k ρ X₀
  have hrew : (fun w : Fin n → ℝ ↦ interpolatingEstimator B k ρ X₀ (X₀ *ᵥ θ₀.ofLp + w)) =
      fun w ↦ WithLp.toLp 2 (fun j : Fin d ↦ (Best *ᵥ (X₀ *ᵥ θ₀.ofLp)) j +
        ∑ i : Fin n, Best j i * w i) := by
    ext w j
    rw [interpolatingEstimator_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_add,
      Pi.add_apply]
    rfl
  rw [hrew]
  exact memLp_toLp_of_coord fun j ↦
    (memLp_const _).add (memLp_finsetSum Finset.univ fun i _ ↦ (hL2 i).const_mul _)

private lemma iid_noise_moments {n : ℕ} {σ : ℝ} (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (hL2₀ : MemLp (id : ℝ → ℝ) 2 μ₀) (hMean₀ : ∫ t : ℝ, t ∂μ₀ = 0)
    (hVar₀ : ∫ t : ℝ, t ^ 2 ∂μ₀ = σ ^ 2) :
    let μw : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ₀
    (∀ i : Fin n, MemLp (fun w ↦ w i) 2 μw) ∧
      (∀ i : Fin n, ∫ w, w i ∂μw = 0) ∧
      (Pairwise fun i j : Fin n ↦ ∫ w, w i * w j ∂μw = 0) ∧
      (∀ i : Fin n, ∫ w, (w i) ^ 2 ∂μw = σ ^ 2) := by
  intro μw
  have hL2 : ∀ i : Fin n, MemLp (fun w : Fin n → ℝ ↦ w i) 2 μw := fun i ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).hasLaw).memLp hL2₀
  have hMean : ∀ i : Fin n, ∫ w : Fin n → ℝ, w i ∂μw = 0 := fun i ↦ by
    simpa [Function.comp_def] using
      ((measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).hasLaw).integral_eq.trans hMean₀
  have hUncorr : Pairwise fun i j : Fin n ↦ ∫ w : Fin n → ℝ, w i * w j ∂μw = 0 := by
    intro i j hij
    have hind : IndepFun (fun w : Fin n → ℝ ↦ w i) (fun w : Fin n → ℝ ↦ w j) μw :=
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hij
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable, hMean i, zero_mul]
  have hVar : ∀ i : Fin n, ∫ w : Fin n → ℝ, (w i) ^ 2 ∂μw = σ ^ 2 := fun i ↦ by
    simpa [Function.comp_def] using
      (((measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).hasLaw).integral_comp
        (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)).trans hVar₀
  exact ⟨hL2, hMean, hUncorr, hVar⟩

private lemma norm_toLp_sq_eq_dot {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma interpGainMatrix_mul_right_orth {m n d k : ℕ} (B : Fin m → Finset (Fin n))
    (ρ : ℝ) (M : Matrix (Fin n) (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (hRtR : Rᵀ * R = 1) (hRRt : R * Rᵀ = 1)
    (hDet : IsUnit (Mᵀ * interpWeightMatrix B k ρ * M).det) :
    interpGainMatrix B k ρ (M * R) = Rᵀ * interpGainMatrix B k ρ M := by
  set E := interpWeightMatrix B k ρ
  set A := Mᵀ * E * M
  have hAR : (M * R)ᵀ * E * (M * R) = Rᵀ * A * R := by
    simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
  have hinv : (Rᵀ * A * R)⁻¹ = Rᵀ * A⁻¹ * R := Matrix.inv_eq_right_inv <| by
    calc (Rᵀ * A * R) * (Rᵀ * A⁻¹ * R)
        = Rᵀ * A * (R * Rᵀ) * A⁻¹ * R := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * (A * A⁻¹) * R := by rw [hRRt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hDet, Matrix.mul_one, hRtR]
  rw [interpGainMatrix_def, hAR, hinv, interpGainMatrix_def]
  calc (Rᵀ * A⁻¹ * R) * (M * R)ᵀ
      = Rᵀ * A⁻¹ * (R * Rᵀ) * Mᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Rᵀ * (A⁻¹ * Mᵀ) := by rw [hRRt, Matrix.mul_one, Matrix.mul_assoc]

private lemma norm_sq_transpose_orth_mulVec {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (hRRt : R * Rᵀ = 1) (w : Fin d → ℝ) :
    ‖WithLp.toLp 2 (Rᵀ *ᵥ w)‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [norm_toLp_sq_eq_dot, norm_toLp_sq_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]

private lemma regime_shift {d n : ℕ → ℕ} {k : ℕ} {ψ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀) (R₀ : ℕ) :
    IsProportionalAsymptoticRegime (fun r ↦ d (r + R₀)) (fun r ↦ n (r + R₀)) k ψ
      (fun r ↦ θ₀ (r + R₀)) := by
  rcases (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg with
    ⟨hk, hψ, hd_pos, hn_pos, hd_top, hrat, hθ_lim⟩
  exact (isProportionalAsymptoticRegime_iff _ _ _ _ _).mpr
    ⟨hk, hψ, fun r ↦ hd_pos (r + R₀), fun r ↦ hn_pos (r + R₀),
      hd_top.comp (tendsto_add_atTop_nat R₀), hrat.comp (tendsto_add_atTop_nat R₀),
      hθ_lim.comp (tendsto_add_atTop_nat R₀)⟩

private lemma bag_dim_rat_tendsto {d n m : ℕ → ℕ} {k : ℕ} {ψ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} (hk : 0 < k)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k) :
    Tendsto (fun r ↦ (m r : ℝ) / (d r : ℝ)) atTop (𝓝 (ψ / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact (hrat.div_const (k : ℝ)).congr fun r ↦ by
    rw [(hB r).sample_eq_mul, Nat.cast_mul]
    field_simp [hk_pos.ne']

end Helpers

/-! ### 2. Theorem 2.5 (`\label{thm:main}`, `\label{eq:bias}`, `\label{eq:var}`) -/

section TheoremMain

/-- **Theorem 2.5, positive-regularization bias limit** (`\label{thm:main}`, `\label{eq:bias}`):
in the proportional asymptotic regime with $k > 1$, $0 < \rho \le 1$, and zero-mean response noise,
$\mathsf{Bias}_{X_r}(\hat{\theta}_{\mathrm{int}, r}) \xrightarrow{P}
\mathrm{asymptoticBiasFormula}(\psi, k, \alpha_*)$. -/
theorem thm_main_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hk : 1 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hInt : ∀ r (i : Fin (n r)), Integrable (fun w ↦ w i) (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalBias
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop (fun _ ↦ asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) := by
  classical
  rcases (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg with
    ⟨hk0, hψ, hd_pos, hn_pos, hd_top, hrat, hθ_lim⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hθ_lim.eventually (lt_mem_nhds zero_lt_one))
  refine tendstoInMeasure_shift R₀ ?_
  let d' := fun r ↦ d (r + R₀)
  let n' := fun r ↦ n (r + R₀)
  let m' := fun r ↦ m (r + R₀)
  let θ₀' := fun r ↦ θ₀ (r + R₀)
  let B' := fun r ↦ B (r + R₀)
  let X' := fun r ↦ X (r + R₀)
  let μw' := fun r ↦ μw (r + R₀)
  have hReg' := regime_shift hReg R₀
  have hθ_pos : ∀ r, 0 < ‖θ₀' r‖ := fun r ↦ hR₀ (r + R₀) (Nat.le_add_left R₀ r)
  have hθ_ne : ∀ r, (θ₀' r).ofLp ≠ 0 := fun r h ↦ by
    have h0 : θ₀' r = 0 := WithLp.ofLp_injective 2 h
    have := hθ_pos r
    rw [h0, norm_zero] at this
    exact lt_irrefl 0 this
  have hV := fun r ↦ exists_orthogonal_col0 (hd_pos (r + R₀)) (θ₀' r).ofLp (hθ_ne r)
  let V : ∀ r, Matrix (Fin (d' r)) (Fin (d' r)) ℝ := fun r ↦ (hV r).choose
  have hVtV : ∀ r, (V r)ᵀ * V r = 1 := fun r ↦ (hV r).choose_spec.1
  have hVVt : ∀ r, V r * (V r)ᵀ = 1 := fun r ↦ (hV r).choose_spec.2.1
  have hVθ : ∀ r, (V r)ᵀ *ᵥ (θ₀' r).ofLp =
      Pi.single ⟨0, hd_pos (r + R₀)⟩ ‖θ₀' r‖ := fun r ↦ by
    simpa [WithLp.toLp_ofLp] using (hV r).choose_spec.2.2
  have hV_e0 : ∀ r, ‖θ₀' r‖ • (V r *ᵥ Pi.single ⟨0, hd_pos (r + R₀)⟩ (1 : ℝ)) =
      (θ₀' r).ofLp := fun r ↦ by
    have hsingle : ‖θ₀' r‖ • (Pi.single ⟨0, hd_pos (r + R₀)⟩ (1 : ℝ) : Fin (d' r) → ℝ) =
        Pi.single ⟨0, hd_pos (r + R₀)⟩ ‖θ₀' r‖ := by
      ext j
      by_cases h : j = ⟨0, hd_pos (r + R₀)⟩ <;> simp [h]
    rw [← Matrix.mulVec_smul, hsingle, ← hVθ r, Matrix.mulVec_mulVec, hVVt r, Matrix.one_mulVec]
  let Z : ∀ r, Ω → Matrix (Fin (n' r)) (Fin (d' r)) ℝ := fun r ω ↦ X' r ω * V r
  have hZ : ∀ r, HasLaw (Z r) (TauCeti.Probability.stdGaussianMatrix (n' r) (d' r)) P :=
    fun r ↦ hasLaw_mul_right_orthogonal_stdGaussianMatrix (hX (r + R₀)) (hVtV r)
  have hcol0 := lemma_bias_col0_tendstoInMeasure hReg' hk hρ0 hρ1
    (fun r ↦ hB (r + R₀)) hZ
  have hscaled :
      TendstoInMeasure P
        (fun r ω ↦ ‖θ₀' r‖ ^ 2 *
          ‖WithLp.toLp 2 ((interpGainMatrix (B' r) k ρ (Z r ω) *
            interpLambdaMatrix (B' r) k ρ * Z r ω) *ᵥ
            (Pi.single ⟨0, (isProportionalAsymptoticRegime_iff d' n' k ψ θ₀').mp
              hReg' |>.2.2.1 r⟩ (1 : ℝ)))‖ ^ 2)
        atTop (fun _ ↦ asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) := by
    have hlim := tendstoInMeasure_mul
      (tendstoInMeasure_seq ((hθ_lim.comp (tendsto_add_atTop_nat R₀)).pow 2)) hcol0
    simpa using hlim
  obtain ⟨c₀, G, hc₀, _, hGc, -, hG_on, -⟩ := exists_wishart_quadratic_floor
    (fun r ↦ hd_pos (r + R₀)) (hd_top.comp (tendsto_add_atTop_nat R₀)) hψ
    (hrat.comp (tendsto_add_atTop_nat R₀)) (fun r ↦ hX (r + R₀))
  refine tendstoInMeasure_of_eqOn_goodEvent_ae hGc hscaled fun r ↦ ae_of_all P fun ω hω ↦ ?_
  have hpd := (posDef_quadWeight_of_quadFloor (hB (r + R₀)) hk0 hρ0 hρ1
    (mul_pos hc₀ (Nat.cast_pos.mpr (hd_pos (r + R₀))))
    (fun v ↦ by simpa [mul_assoc] using (hG_on r ω hω).2 v)).1
  have hDet : IsUnit ((X' r ω)ᵀ * interpWeightMatrix (B' r) k ρ * X' r ω).det :=
    isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hpd).ne'
  rw [conditionalBias_interpolatingEstimator_eq_lambda (B' r) k ρ (θ₀' r) (μw' r) (X' r ω)
    (fun i ↦ hInt (r + R₀) i) (fun i ↦ hMean (r + R₀) i) hDet]
  have hgain : interpGainMatrix (B' r) k ρ (Z r ω) =
      (V r)ᵀ * interpGainMatrix (B' r) k ρ (X' r ω) :=
    interpGainMatrix_mul_right_orth (B' r) ρ (X' r ω) (V r) (hVtV r) (hVVt r) hDet
  have hmat :
      (interpGainMatrix (B' r) k ρ (Z r ω) * interpLambdaMatrix (B' r) k ρ * Z r ω) *ᵥ
        (Pi.single ⟨0, (isProportionalAsymptoticRegime_iff d' n' k ψ θ₀').mp hReg' |>.2.2.1 r⟩
          (1 : ℝ)) =
      (V r)ᵀ *ᵥ ((interpGainMatrix (B' r) k ρ (X' r ω) * interpLambdaMatrix (B' r) k ρ * X' r ω) *ᵥ
        (V r *ᵥ Pi.single ⟨0, hd_pos (r + R₀)⟩ (1 : ℝ))) := by
    dsimp only [Z]
    rw [hgain]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hmat, norm_sq_transpose_orth_mulVec (V r) (hVVt r)]
  have hsmul :
      ‖θ₀' r‖ ^ 2 * ‖WithLp.toLp 2
        ((interpGainMatrix (B' r) k ρ (X' r ω) * interpLambdaMatrix (B' r) k ρ * X' r ω) *ᵥ
          (V r *ᵥ Pi.single ⟨0, hd_pos (r + R₀)⟩ (1 : ℝ)))‖ ^ 2 =
      ‖WithLp.toLp 2
        ((interpGainMatrix (B' r) k ρ (X' r ω) * interpLambdaMatrix (B' r) k ρ * X' r ω) *ᵥ
          (θ₀' r).ofLp)‖ ^ 2 := by
    have heq : ‖θ₀' r‖ • WithLp.toLp 2
        ((interpGainMatrix (B' r) k ρ (X' r ω) * interpLambdaMatrix (B' r) k ρ * X' r ω) *ᵥ
          (V r *ᵥ Pi.single ⟨0, hd_pos (r + R₀)⟩ (1 : ℝ))) =
        WithLp.toLp 2
          ((interpGainMatrix (B' r) k ρ (X' r ω) * interpLambdaMatrix (B' r) k ρ * X' r ω) *ᵥ
            (θ₀' r).ofLp) := by
      rw [← hV_e0 r, Matrix.mulVec_smul]
      ext j
      simp
    rw [← heq, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  exact hsmul.symm

/-- **Theorem 2.5, unbiased regimes** (`\label{thm:main}`, `ICLR.tex:242`): when $k = 1$ (with
$0 \le \rho \le 1$, $\psi > 1$) or $\rho = 0$ (with $\psi > k$), the conditional squared bias of
`interpolatingEstimator` converges in probability to $0$. -/
theorem thm_main_bias_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hInt : ∀ r (i : Fin (n r)), Integrable (fun w ↦ w i) (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0)
    (hZero : (k = 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ)) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalBias
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop (fun _ ↦ (0 : ℝ)) := by
  rcases (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg with
    ⟨hk, hψ, hd_pos, hn_pos, hd_top, hrat, _⟩
  rcases hZero with rfl | ⟨rfl, hψk⟩
  · obtain ⟨c₀, G, hc₀, _, hGc, -, hG_on, -⟩ :=
      exists_wishart_quadratic_floor hd_pos hd_top hψ hrat hX
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hGc (tendstoInMeasure_const_fn 0)
      fun r ↦ ae_of_all P fun ω hω ↦ ?_
    have hE1 : interpWeightMatrix (B r) 1 ρ = 1 := by
      rw [interpWeightMatrix_def, transpose_baggingMatrix_mul_eq_one_of_bagSize_one (hB r),
        ← add_smul]
      simp
    have hpd : ((X r ω)ᵀ * interpWeightMatrix (B r) 1 ρ * X r ω).PosDef := by
      simpa [hE1] using (hG_on r ω hω).1
    have hDet : IsUnit ((X r ω)ᵀ * interpWeightMatrix (B r) 1 ρ * X r ω).det :=
      isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hpd).ne'
    exact conditionalBias_eq_zero_of_rho_zero_or_bagSize_one (θ₀ r) (μw r) (X r ω)
      (hInt r) (hMean r) (hB r) hDet (Or.inr rfl)
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let Z : ∀ r, Ω → Matrix (Fin (m r)) (Fin (d r)) ℝ :=
      fun r ω ↦ baggingMatrix (B r) k * X r ω
    have hZ : ∀ r, HasLaw (Z r) (TauCeti.Probability.stdGaussianMatrix (m r) (d r)) P := by
      intro r
      have hQtQ : ((baggingMatrix (B r) k)ᵀ)ᵀ * (baggingMatrix (B r) k)ᵀ = 1 := by
        simpa using baggingMatrix_mul_transpose (hB r) hk
      simpa [Z] using hasLaw_mul_orthogonal_stdGaussianMatrix (hX r) hQtQ
    have hm_rat := bag_dim_rat_tendsto hk hrat hB
    obtain ⟨c₀, G, hc₀, _, hGc, -, hG_on, -⟩ :=
      exists_wishart_quadratic_floor hd_pos hd_top ((one_lt_div hk_pos).mpr hψk) hm_rat hZ
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hGc (tendstoInMeasure_const_fn 0)
      fun r ↦ ae_of_all P fun ω hω ↦ ?_
    have hgram : (X r ω)ᵀ * interpWeightMatrix (B r) k 0 * X r ω = (Z r ω)ᵀ * Z r ω := by
      simp [Z, interpWeightMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
    have hDet : IsUnit ((X r ω)ᵀ * interpWeightMatrix (B r) k 0 * X r ω).det := by
      rw [hgram]
      exact isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos (hG_on r ω hω).1).ne'
    exact conditionalBias_eq_zero_of_rho_zero_or_bagSize_one (θ₀ r) (μw r) (X r ω)
      (hInt r) (hMean r) (hB r) hDet (Or.inl rfl)

/-- **Theorem 2.5, variance limit** (`\label{thm:main}`, `\label{eq:var}`):
in the proportional asymptotic regime (`0 < ρ ≤ 1` with `ψ > 1`, or `ρ = 0` with `ψ > k`),
$\mathsf{Var}_{X_r}(\hat{\theta}_{\mathrm{int}, r}) \xrightarrow{P} \sigma^2 / v_*$. -/
theorem thm_main_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ))
    (hL2 : ∀ r (i : Fin (n r)), MemLp (fun w ↦ w i) 2 (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0)
    (hUncorr : ∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0)
    (hVar : ∀ r (i : Fin (n r)), ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalVar
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (μw r) (X r ω))
      atTop (fun _ ↦ asymptoticVarFormula σ (varFixedPointV ψ k ρ)) := by
  have htr := tendstoInMeasure_const_mul (σ ^ 2)
    (tendstoInMeasure_frobenius_interpEstimatorMatrix hReg hB hX hρ)
  rw [show σ ^ 2 * (varFixedPointV ψ k ρ)⁻¹ = asymptoticVarFormula σ (varFixedPointV ψ k ρ) by
    rw [asymptoticVarFormula_apply, div_eq_mul_inv]] at htr
  refine htr.congr_left fun r ↦ ae_of_all P fun ω ↦ ?_
  exact (conditionalVar_interpolatingEstimator_eq (B r) k ρ σ (θ₀ r) (μw r) (X r ω)
    (hL2 r) (hMean r) (hUncorr r) (hVar r)).symm

/-- **Theorem 2.5, combined prediction risk limit** (`\label{thm:main}`, `\label{eq:risk}`):
in the proportional asymptotic regime, `conditionalRisk` converges in probability to the sum of the
asymptotic squared-bias and asymptotic variance limits. -/
theorem thm_main_risk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ_bag : ρ = 0 → (k : ℝ) < ψ)
    (hL2 : ∀ r (i : Fin (n r)), MemLp (fun w ↦ w i) 2 (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0)
    (hUncorr : ∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0)
    (hVar : ∀ r (i : Fin (n r)), ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop
      (fun _ ↦ (if k = 1 ∨ ρ = 0 then (0 : ℝ) else
          asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) +
        asymptoticVarFormula σ (varFixedPointV ψ k ρ)) := by
  have hk : 0 < k := ((isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg).1
  have hInt : ∀ r (i : Fin (n r)), Integrable (fun w ↦ w i) (μw r) :=
    fun r i ↦ (hL2 r i).integrable one_le_two
  have hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ) := by
    rcases eq_or_lt_of_le hρ0 with rfl | hpos
    · exact Or.inr ⟨rfl, hρ_bag rfl⟩
    · exact Or.inl ⟨hpos, hρ1⟩
  have hvar := thm_main_var hReg hB hX hρ_reg hL2 hMean hUncorr hVar
  have hbias :
      TendstoInMeasure P
        (fun r ω ↦ conditionalBias
          (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
          (θ₀ r) (μw r) (X r ω))
        atTop
        (fun _ ↦ if k = 1 ∨ ρ = 0 then (0 : ℝ) else
          asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) := by
    by_cases hz : k = 1 ∨ ρ = 0
    · rw [ite_eq_left hz]
      have hz' : k = 1 ∨ (ρ = 0 ∧ (k : ℝ) < ψ) :=
        hz.elim Or.inl fun h0 ↦ Or.inr ⟨h0, hρ_bag h0⟩
      exact thm_main_bias_unbiased hReg hρ0 hρ1 hB hX hInt hMean hz'
    · rw [ite_eq_right hz]
      push Not at hz
      have hk1 : 1 < k := by omega
      have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hz.2)
      exact thm_main_bias hReg hk1 hρpos hρ1 hB hX hInt hMean
  refine (tendstoInMeasure_add hbias hvar).congr_left fun r ↦ ae_of_all P fun ω ↦ ?_
  exact (conditionalRisk_eq_add_bias_var
    (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
    (θ₀ r) (μw r) (X r ω)
    (memLp_interpolatingEstimator (B r) k ρ (θ₀ r) (μw r) (hL2 r) (X r ω))).symm

/-- **Theorem 2.5** (`\label{thm:main}`, `ICLR.tex:229-257`): full characterization of the unique
variance fixed-point pair $(v_*, u_*)$ and nonnegative bias fixed point $\alpha_*$, together with
convergence in probability of `conditionalBias`, `conditionalVar`, and `conditionalRisk` for
`interpolatingEstimator`. -/
theorem thm_main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ_bag : ρ = 0 → (k : ℝ) < ψ)
    (hL2 : ∀ r (i : Fin (n r)), MemLp (fun w ↦ w i) 2 (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0)
    (hUncorr : ∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0)
    (hVar : ∀ r (i : Fin (n r)), ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2) :
    (1 < k → 0 < ρ → ∃! α : ℝ, 0 ≤ α ∧ α ≠ 0 ∧ α ≠ 1 ∧
      ρ + ψ / ((k : ℝ) * (1 - α)) - 1 = ψ / ((k : ℝ) * α) * ρ * ((k : ℝ) - 1)) ∧
    (∃! p : ℝ × ℝ, IsVarFixedPoint ψ k ρ p.1 p.2) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalBias
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop
      (fun _ ↦ if k = 1 ∨ ρ = 0 then (0 : ℝ) else
        asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalVar
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (μw r) (X r ω))
      atTop (fun _ ↦ asymptoticVarFormula σ (varFixedPointV ψ k ρ)) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop
      (fun _ ↦ (if k = 1 ∨ ρ = 0 then (0 : ℝ) else
          asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) +
        asymptoticVarFormula σ (varFixedPointV ψ k ρ)) := by
  rcases (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg with ⟨hk, hψ, -⟩
  have hInt : ∀ r (i : Fin (n r)), Integrable (fun w ↦ w i) (μw r) :=
    fun r i ↦ (hL2 r i).integrable one_le_two
  have hρ_v : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ (k : ℝ) < ψ) := by
    rcases eq_or_lt_of_le hρ0 with rfl | hpos
    · exact Or.inr ⟨rfl, hρ_bag rfl⟩
    · exact Or.inl ⟨hpos, hψ⟩
  have hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ) :=
    hρ_v.elim (fun ⟨hpos, _⟩ ↦ Or.inl ⟨hpos, hρ1⟩) Or.inr
  refine ⟨fun hk1 hρpos ↦ existsUnique_nonneg_biasFixedPoint hk1 hρpos hρ1 hψ,
    existsUnique_isVarFixedPoint hk hρ_v, ?_,
    thm_main_var hReg hB hX hρ_reg hL2 hMean hUncorr hVar,
    thm_main_risk hReg hB hX hρ0 hρ1 hρ_bag hL2 hMean hUncorr hVar⟩
  by_cases hz : k = 1 ∨ ρ = 0
  · rw [ite_eq_left hz]
    exact thm_main_bias_unbiased hReg hρ0 hρ1 hB hX hInt hMean
      (hz.elim Or.inl fun h0 ↦ Or.inr ⟨h0, hρ_bag h0⟩)
  · rw [ite_eq_right hz]
    push Not at hz
    exact thm_main_bias hReg (by omega) (lt_of_le_of_ne hρ0 (Ne.symm hz.2)) hρ1 hB hX hInt hMean

/-- Specialization of **Theorem 2.5** (`\label{thm:main}`) to i.i.d. zero-mean, finite-variance
noise `μw r = Measure.pi fun _ : Fin (n r) ↦ μ₀ r` (`ICLR.tex:195`). -/
theorem thm_main_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (μ₀ : ℕ → Measure ℝ) [∀ r, IsProbabilityMeasure (μ₀ r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ_bag : ρ = 0 → (k : ℝ) < ψ)
    (hL2₀ : ∀ r, MemLp (id : ℝ → ℝ) 2 (μ₀ r))
    (hMean₀ : ∀ r, ∫ t : ℝ, t ∂(μ₀ r) = 0)
    (hVar₀ : ∀ r, ∫ t : ℝ, t ^ 2 ∂(μ₀ r) = σ ^ 2) :
    let μw : ∀ r, Measure (Fin (n r) → ℝ) := fun r ↦ Measure.pi fun _ : Fin (n r) ↦ μ₀ r
    TendstoInMeasure P
      (fun r ω ↦ conditionalBias
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop
      (fun _ ↦ if k = 1 ∨ ρ = 0 then (0 : ℝ) else
        asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalVar
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (μw r) (X r ω))
      atTop (fun _ ↦ asymptoticVarFormula σ (varFixedPointV ψ k ρ)) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk
        (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop
      (fun _ ↦ (if k = 1 ∨ ρ = 0 then (0 : ℝ) else
          asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) +
        asymptoticVarFormula σ (varFixedPointV ψ k ρ)) := by
  intro μw
  have hm := fun r ↦ iid_noise_moments (n := n r) (σ := σ) (μ₀ r) (hL2₀ r) (hMean₀ r) (hVar₀ r)
  have hMain := thm_main hReg hB hX hρ0 hρ1 hρ_bag (fun r ↦ (hm r).1) (fun r ↦ (hm r).2.1)
    (fun r ↦ (hm r).2.2.1) (fun r ↦ (hm r).2.2.2)
  exact ⟨hMain.2.2.1, hMain.2.2.2.1, hMain.2.2.2.2⟩

end TheoremMain

/-! ### 3. Corollary 3.1: bag-level and instance-level specializations -/

section Corollary31

/-- **Corollary 3.1, bag-level estimator** (`ICLR.tex:267-271`): for $\psi > k$, `bagEstimator`
is asymptotically unbiased and satisfies $\mathsf{Var}_{X_r}(\hat{\theta}_{\mathrm{bag}, r})
\xrightarrow{P} \frac{\sigma^2}{\psi / k - 1}$. -/
theorem corollary_bagEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ σ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hψk : (k : ℝ) < ψ)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hL2 : ∀ r (i : Fin (n r)), MemLp (fun w ↦ w i) 2 (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0)
    (hUncorr : ∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0)
    (hVar : ∀ r (i : Fin (n r)), ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalBias
        (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop (fun _ ↦ (0 : ℝ)) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalVar
        (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (μw r) (X r ω))
      atTop (fun _ ↦ σ ^ 2 / (ψ / (k : ℝ) - 1)) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk
        (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop (fun _ ↦ σ ^ 2 / (ψ / (k : ℝ) - 1)) := by
  have hk : 0 < k := ((isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg).1
  have hMain := thm_main hReg hB hX le_rfl zero_le_one (fun _ ↦ hψk) hL2 hMean hUncorr hVar
  have hlim : asymptoticVarFormula σ (varFixedPointV ψ k 0) = σ ^ 2 / (ψ / (k : ℝ) - 1) := by
    rw [asymptoticVarFormula_apply, varFixedPointV_rho_zero hk hψk]
  simp only [bagEstimator_def, or_true, ↓reduceIte, hlim, zero_add] at hMain ⊢
  exact ⟨hMain.2.2.1, hMain.2.2.2.1, hMain.2.2.2.2⟩

/-- **Corollary 3.1, instance-level estimator** (`ICLR.tex:272-276`): for $k \ge 1$ and $\psi > 1$,
`instanceEstimator` satisfies $\mathsf{Bias}_{X_r}(\hat{\theta}_{\mathrm{ins}, r}) \xrightarrow{P}
\bigl(1 - \frac{1}{k}\bigr)\bigl(1 + \frac{2 - \psi}{k (\psi - 1)}\bigr)$ and
$\mathsf{Var}_{X_r}(\hat{\theta}_{\mathrm{ins}, r}) \xrightarrow{P}
\frac{\sigma^2}{k (\psi - 1)}$. -/
theorem corollary_instanceEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ σ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hL2 : ∀ r (i : Fin (n r)), MemLp (fun w ↦ w i) 2 (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0)
    (hUncorr : ∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0)
    (hVar : ∀ r (i : Fin (n r)), ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalBias
        (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop (fun _ ↦ (1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalVar
        (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (μw r) (X r ω))
      atTop (fun _ ↦ σ ^ 2 / ((k : ℝ) * (ψ - 1))) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk
        (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
        (θ₀ r) (μw r) (X r ω))
      atTop (fun _ ↦
        (1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1))) +
          σ ^ 2 / ((k : ℝ) * (ψ - 1))) := by
  rcases (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg with ⟨hk, hψ, -⟩
  have hMain := thm_main hReg hB hX zero_le_one le_rfl (fun h0 ↦ absurd h0 one_ne_zero)
    hL2 hMean hUncorr hVar
  have hvar_lim : asymptoticVarFormula σ (varFixedPointV ψ k 1) = σ ^ 2 / ((k : ℝ) * (ψ - 1)) := by
    rw [asymptoticVarFormula_apply, varFixedPointV_rho_one hk hψ]
  have hbias_lim :
      (if k = 1 ∨ (1 : ℝ) = 0 then (0 : ℝ) else asymptoticBiasFormula ψ k (biasFixedPoint ψ k 1)) =
        (1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1))) := by
    by_cases hk1 : k = 1
    · subst hk1
      simp
    · have hk_gt : 1 < k := by omega
      rw [ite_eq_right (by simp [hk1]), biasFixedPoint_rho_one hk_gt hψ,
        asymptoticBiasFormula_rho_one hk_gt hψ]
  simp only [instanceEstimator_def]
  rw [hbias_lim, hvar_lim] at hMain
  exact ⟨hMain.2.2.1, hMain.2.2.2.1, hMain.2.2.2.2⟩

end Corollary31

/-! ### 4. Lemma 3.2: bag-level vs. instance-level comparison and SNR threshold -/

section Lemma32

/-- **Lemma 3.2, $k = 1$ identity** (`ICLR.tex:288`): when bag size $k = 1$, `bagEstimator` and
`instanceEstimator` are identical, and hence have identical conditional bias, variance, and
prediction risk at every design matrix $X_0$. -/
theorem lemma_comparison_bagSize_one {m n d : ℕ}
    {B : Fin m → Finset (Fin n)} (hB : IsBagPartition B 1)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μw : Measure (Fin n → ℝ)) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    conditionalBias (fun X w ↦ instanceEstimator B 1 X (X *ᵥ θ₀.ofLp + w)) θ₀ μw X₀ =
        conditionalBias (fun X w ↦ bagEstimator B 1 X (X *ᵥ θ₀.ofLp + w)) θ₀ μw X₀ ∧
      conditionalVar (fun X w ↦ instanceEstimator B 1 X (X *ᵥ θ₀.ofLp + w)) μw X₀ =
        conditionalVar (fun X w ↦ bagEstimator B 1 X (X *ᵥ θ₀.ofLp + w)) μw X₀ ∧
      conditionalRisk (fun X w ↦ instanceEstimator B 1 X (X *ᵥ θ₀.ofLp + w)) θ₀ μw X₀ =
        conditionalRisk (fun X w ↦ bagEstimator B 1 X (X *ᵥ θ₀.ofLp + w)) θ₀ μw X₀ := by
  have heq : (fun X w ↦ instanceEstimator B 1 X (X *ᵥ θ₀.ofLp + w)) =
      fun X w ↦ bagEstimator B 1 X (X *ᵥ θ₀.ofLp + w) := by
    ext X w j
    exact congrArg (·.ofLp j) (bagEstimator_eq_instanceEstimator_of_bagSize_one hB X _).symm
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

private lemma conditionalRisk_smul_eq {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μw : Measure (Fin n → ℝ)) [IsProbabilityMeasure μw]
    (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (hL2 : ∀ i : Fin n, MemLp (fun w ↦ w i) 2 μw)
    (hMean : ∀ i : Fin n, ∫ w, w i ∂μw = 0) :
    conditionalRisk (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ (c • θ₀).ofLp + w))
        (c • θ₀) μw X₀ =
      c ^ 2 * conditionalBias (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w))
          θ₀ μw X₀ +
        conditionalVar (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w)) μw X₀ := by
  have hInt : ∀ i : Fin n, Integrable (fun w ↦ w i) μw :=
    fun i ↦ (hL2 i).integrable one_le_two
  rw [conditionalRisk_eq_add_bias_var _ (c • θ₀) μw X₀
    (memLp_interpolatingEstimator B k ρ (c • θ₀) μw hL2 X₀),
    conditionalBias_interpolatingEstimator_eq B k ρ (c • θ₀) μw X₀ hInt hMean,
    conditionalBias_interpolatingEstimator_eq B k ρ θ₀ μw X₀ hInt hMean]
  have hbias_sc :
      ‖WithLp.toLp 2 ((interpEstimatorMatrix B k ρ X₀ * X₀ - 1) *ᵥ (c • θ₀).ofLp)‖ ^ 2 =
        c ^ 2 * ‖WithLp.toLp 2 ((interpEstimatorMatrix B k ρ X₀ * X₀ - 1) *ᵥ θ₀.ofLp)‖ ^ 2 := by
    have hvec : WithLp.toLp 2 ((interpEstimatorMatrix B k ρ X₀ * X₀ - 1) *ᵥ (c • θ₀).ofLp) =
        c • WithLp.toLp 2 ((interpEstimatorMatrix B k ρ X₀ * X₀ - 1) *ᵥ θ₀.ofLp) := by
      have hof : (c • θ₀).ofLp = c • θ₀.ofLp := rfl
      rw [hof, Matrix.mulVec_smul]
      rfl
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hvar_eq :
      conditionalVar (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ (c • θ₀).ofLp + w)) μw X₀ =
        conditionalVar (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w)) μw X₀ := by
    simp only [conditionalVar_def, conditionalMean_def]
    have haff : ∀ (θ : EuclideanSpace ℝ (Fin d)) (w : Fin n → ℝ),
        interpolatingEstimator B k ρ X₀ (X₀ *ᵥ θ.ofLp + w) =
          interpolatingEstimator B k ρ X₀ (X₀ *ᵥ θ.ofLp) +
            interpolatingEstimator B k ρ X₀ w := fun θ w ↦ by
      ext j
      simp [interpolatingEstimator_def, Matrix.mulVec_add]
    have hint_w : Integrable (fun w : Fin n → ℝ ↦ interpolatingEstimator B k ρ X₀ w) μw := by
      have h0 := memLp_interpolatingEstimator B k ρ 0 μw hL2 X₀
      simpa [WithLp.ofLp_zero, Matrix.mulVec_zero, zero_add] using h0.integrable one_le_two
    have hmean_aff : ∀ θ : EuclideanSpace ℝ (Fin d),
        (∫ w, interpolatingEstimator B k ρ X₀ (X₀ *ᵥ θ.ofLp + w) ∂μw) =
          interpolatingEstimator B k ρ X₀ (X₀ *ᵥ θ.ofLp) +
            ∫ w, interpolatingEstimator B k ρ X₀ w ∂μw := fun θ ↦ by
      simp_rw [haff θ]
      rw [integral_add (integrable_const _) hint_w, integral_const, probReal_univ, one_smul]
    simp_rw [hmean_aff]
    congr 1
    ext w
    rw [haff (c • θ₀) w, haff θ₀ w]
    abel_nf
  rw [hbias_sc, hvar_eq]

private lemma conditionalRisk_interpolating_measurable {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ σ : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μw : Measure (Fin n → ℝ)) [IsProbabilityMeasure μw]
    (hL2 : ∀ i : Fin n, MemLp (fun w ↦ w i) 2 μw)
    (hMean : ∀ i : Fin n, ∫ w, w i ∂μw = 0)
    (hUncorr : Pairwise fun i j : Fin n ↦ ∫ w, w i * w j ∂μw = 0)
    (hVar : ∀ i : Fin n, ∫ w, (w i) ^ 2 ∂μw = σ ^ 2) :
    Measurable fun X₀ : Matrix (Fin n) (Fin d) ℝ ↦
      conditionalRisk (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w))
        θ₀ μw X₀ := by
  have hInt : ∀ i : Fin n, Integrable (fun w ↦ w i) μw :=
    fun i ↦ (hL2 i).integrable one_le_two
  have hrew : (fun X₀ : Matrix (Fin n) (Fin d) ℝ ↦
      conditionalRisk (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w)) θ₀ μw X₀) =
      fun X₀ ↦ ‖WithLp.toLp 2 ((interpEstimatorMatrix B k ρ X₀ * X₀ - 1) *ᵥ θ₀.ofLp)‖ ^ 2 +
        σ ^ 2 * ((interpEstimatorMatrix B k ρ X₀)ᵀ * interpEstimatorMatrix B k ρ X₀).trace := by
    ext X₀
    rw [conditionalRisk_eq_add_bias_var _ θ₀ μw X₀
        (memLp_interpolatingEstimator B k ρ θ₀ μw hL2 X₀),
      conditionalBias_interpolatingEstimator_eq B k ρ θ₀ μw X₀ hInt hMean,
      conditionalVar_interpolatingEstimator_eq B k ρ σ θ₀ μw X₀ hL2 hMean hUncorr hVar]
  rw [hrew]
  have hmul : ∀ {p q s : ℕ} {A : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin p) (Fin q) ℝ}
      {B : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin q) (Fin s) ℝ},
      Measurable A → Measurable B → Measurable fun X₀ ↦ A X₀ * B X₀ := by
    intro p q s A B hA hB
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      ((Matrix.measurable_apply (i := i) (j := l)).comp hA).mul
        ((Matrix.measurable_apply (i := l) (j := j)).comp hB)
  have hBest : Measurable (interpEstimatorMatrix (d := d) B k ρ) := by
    rw [funext (interpEstimatorMatrix_def B k ρ)]
    have hGain : Measurable (interpGainMatrix (d := d) B k ρ) := by
      rw [funext (interpGainMatrix_def B k ρ)]
      have hXt : Measurable fun X₀ : Matrix (Fin n) (Fin d) ℝ ↦ X₀ᵀ :=
        (Continuous.matrix_transpose continuous_id).measurable
      exact hmul (TauCeti.measurable_matrix_inv.comp
        (hmul (hmul hXt measurable_const) measurable_id)) hXt
    exact hmul (hmul hGain measurable_const) measurable_const
  have hBias : Measurable fun X₀ : Matrix (Fin n) (Fin d) ℝ ↦
      ‖WithLp.toLp 2 ((interpEstimatorMatrix B k ρ X₀ * X₀ - 1) *ᵥ θ₀.ofLp)‖ ^ 2 := by
    have hvec : Measurable fun X₀ : Matrix (Fin n) (Fin d) ℝ ↦
        (interpEstimatorMatrix B k ρ X₀ * X₀ - 1) *ᵥ θ₀.ofLp := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp_rw [Matrix.mulVec, dotProduct, Matrix.sub_apply]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (((Matrix.measurable_apply (i := i) (j := j)).comp
          (hmul hBest measurable_id)).sub measurable_const).mul_const _
    exact (continuous_norm.pow 2).measurable.comp ((WithLp.measurable_toLp 2 _).comp hvec)
  have hVarM : Measurable fun X₀ : Matrix (Fin n) (Fin d) ℝ ↦
      σ ^ 2 * ((interpEstimatorMatrix B k ρ X₀)ᵀ * interpEstimatorMatrix B k ρ X₀).trace := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hBt : Measurable fun X₀ : Matrix (Fin n) (Fin d) ℝ ↦ (interpEstimatorMatrix B k ρ X₀)ᵀ :=
      (Continuous.matrix_transpose continuous_id).measurable.comp hBest
    exact (Matrix.measurable_apply (i := i) (j := i)).comp (hmul hBt hBest)
  exact hBias.add hVarM

/-- **Lemma 3.2, asymptotic risk limit & SNR threshold** (`ICLR.tex:282-289`): for $k > 1$,
$\psi > k$, $\sigma \neq 0$, and arbitrary true-parameter scale $c \in \mathbb{R}$, the limiting
risks of `instanceEstimator` and `bagEstimator` on $\theta_{1,r} = c \cdot \theta_{0,r}$ (with
$\|\theta_{1,r}\| \to |c|$) satisfy $R_{\mathrm{ins}} \le R_{\mathrm{bag}}$ if and only if
the limiting signal-to-noise ratio $c^2 / \sigma^2$ does not exceed `snrThreshold ψ k`. -/
theorem lemma_comparison_asymptoticRisk_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ σ c : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hk : 1 < k) (hψk : (k : ℝ) < ψ) (hσ : σ ≠ 0)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hL2 : ∀ r (i : Fin (n r)), MemLp (fun w ↦ w i) 2 (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0)
    (hUncorr : ∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0)
    (hVar : ∀ r (i : Fin (n r)), ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2) :
    let R_ins := c ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) +
      σ ^ 2 / ((k : ℝ) * (ψ - 1))
    let R_bag := σ ^ 2 / (ψ / (k : ℝ) - 1)
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk
        (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (c • θ₀ r).ofLp + w))
        (c • θ₀ r) (μw r) (X r ω))
      atTop (fun _ ↦ R_ins) ∧
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk
        (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (c • θ₀ r).ofLp + w))
        (c • θ₀ r) (μw r) (X r ω))
      atTop (fun _ ↦ R_bag) ∧
    (R_ins ≤ R_bag ↔ c ^ 2 / σ ^ 2 ≤ snrThreshold ψ k) := by
  intro R_ins R_bag
  have hIns := corollary_instanceEstimator hReg hB hX hL2 hMean hUncorr hVar
  have hBag := corollary_bagEstimator hReg hψk hB hX hL2 hMean hUncorr hVar
  have hIns_risk :
      TendstoInMeasure P
        (fun r ω ↦ conditionalRisk
          (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (c • θ₀ r).ofLp + w))
          (c • θ₀ r) (μw r) (X r ω))
        atTop (fun _ ↦ R_ins) := by
    have hcomb := tendstoInMeasure_add (tendstoInMeasure_const_mul (c ^ 2) hIns.1) hIns.2.1
    refine hcomb.congr_left fun r ↦ ae_of_all P fun ω ↦ ?_
    simp only [instanceEstimator_def]
    exact (conditionalRisk_smul_eq (B r) k 1 c (θ₀ r) (μw r) (X r ω) (hL2 r) (hMean r)).symm
  have hBag_risk :
      TendstoInMeasure P
        (fun r ω ↦ conditionalRisk
          (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (c • θ₀ r).ofLp + w))
          (c • θ₀ r) (μw r) (X r ω))
        atTop (fun _ ↦ R_bag) := by
    have hcomb := tendstoInMeasure_add (tendstoInMeasure_const_mul (c ^ 2) hBag.1) hBag.2.1
    rw [mul_zero, zero_add] at hcomb
    refine hcomb.congr_left fun r ↦ ae_of_all P fun ω ↦ ?_
    simp only [bagEstimator_def]
    exact (conditionalRisk_smul_eq (B r) k 0 c (θ₀ r) (μw r) (X r ω) (hL2 r) (hMean r)).symm
  refine ⟨hIns_risk, hBag_risk, ?_⟩
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ c)
  have hu_norm : ‖u‖ ^ 2 = c ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [u, Real.norm_eq_abs, sq_abs]
  have hcomp := asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le u hk hψk hσ
  simpa [R_ins, R_bag, modelSNR_apply, hu_norm] using hcomp

private lemma prob_le_tendsto_one_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf_m : ∀ r, AEMeasurable (f r) P) (hg_m : ∀ r, AEMeasurable (g r) P)
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) (hab : a < b) :
    Tendsto (fun r ↦ P.real {ω | f r ω ≤ g r ω}) atTop (𝓝 1) := by
  let δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hab)
  let fm := fun r ↦ (hf_m r).mk (f r)
  let gm := fun r ↦ (hg_m r).mk (g r)
  have hf_ae := fun r ↦ (hf_m r).ae_eq_mk
  have hg_ae := fun r ↦ (hg_m r).ae_eq_mk
  have hf_ball := (tendstoInMeasure_iff_measureReal_norm.mp hf) δ hδ
  have hg_ball := (tendstoInMeasure_iff_measureReal_norm.mp hg) δ hδ
  have hfail : Tendsto (fun r ↦ P.real {ω | g r ω < f r ω}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hf_ball.add hg_ball) (fun _ ↦ measureReal_nonneg) fun r ↦ ?_
    have hsub : {ω | g r ω < f r ω} ⊆ {ω | δ ≤ ‖f r ω - a‖} ∪ {ω | δ ≤ ‖g r ω - b‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hnot
      have hfa : f r ω < a + δ := by linarith [(abs_lt.mp hnot.1).2]
      have hgb : b - δ < g r ω := by linarith [(abs_lt.mp hnot.2).1]
      dsimp only [δ] at hfa hgb
      linarith [show g r ω < f r ω from hω]
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hcomp_lim : Tendsto (fun r ↦ P.real {ω | fm r ω ≤ gm r ω}) atTop (𝓝 1) := by
    have heq : ∀ r, P.real {ω | fm r ω ≤ gm r ω} = 1 - P.real {ω | g r ω < f r ω} := by
      intro r
      have hm_set : MeasurableSet {ω | fm r ω ≤ gm r ω} :=
        measurableSet_le (hf_m r).measurable_mk (hg_m r).measurable_mk
      have hcompl : ({ω | fm r ω ≤ gm r ω} : Set Ω)ᶜ = {ω | gm r ω < fm r ω} := by
        ext ω; simp
      have hae_set : ({ω | gm r ω < fm r ω} : Set Ω) =ᵐ[P] {ω | g r ω < f r ω} :=
        ((hf_ae r).and (hg_ae r)).mono fun ω ⟨h1, h2⟩ ↦ by simp [fm, gm, h1, h2]
      rw [← sub_sub_cancel 1 (P.real {ω | fm r ω ≤ gm r ω}), ← probReal_univ (μ := P),
        ← measureReal_compl hm_set, hcompl, measureReal_congr hae_set]
    simp_rw [heq]
    simpa using tendsto_const_nhds.sub hfail
  refine hcomp_lim.congr fun r ↦ measureReal_congr ?_
  exact ((hf_ae r).and (hg_ae r)).mono fun ω ⟨h1, h2⟩ ↦ by simp [fm, gm, h1, h2]

/-- **Lemma 3.2, strict interior SNR advantage for instance-level loss** (`ICLR.tex:283-287`):
when $k > 1$, $\psi > k$, $\sigma \neq 0$, and $c^2 / \sigma^2 < \mathrm{snrThreshold}(\psi, k)$,
the conditional risk of `instanceEstimator` is at most that of `bagEstimator` with probability
tending to $1$. -/
theorem lemma_comparison_prob_instance_le_bag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ σ c : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hk : 1 < k) (hψk : (k : ℝ) < ψ) (hσ : σ ≠ 0)
    (hSNR : c ^ 2 / σ ^ 2 < snrThreshold ψ k)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hL2 : ∀ r (i : Fin (n r)), MemLp (fun w ↦ w i) 2 (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0)
    (hUncorr : ∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0)
    (hVar : ∀ r (i : Fin (n r)), ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2) :
    Tendsto (fun r ↦ P.real {ω |
      conditionalRisk (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (c • θ₀ r).ofLp + w))
          (c • θ₀ r) (μw r) (X r ω) ≤
        conditionalRisk (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (c • θ₀ r).ofLp + w))
          (c • θ₀ r) (μw r) (X r ω)}) atTop (𝓝 1) := by
  have hCmp := lemma_comparison_asymptoticRisk_iff (c := c) hReg hk hψk hσ hB hX hL2 hMean hUncorr
    hVar
  let R_ins := c ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) +
    σ ^ 2 / ((k : ℝ) * (ψ - 1))
  let R_bag := σ ^ 2 / (ψ / (k : ℝ) - 1)
  have hle : R_ins ≤ R_bag := hCmp.2.2.mpr hSNR.le
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hψ1 : 0 < ψ - 1 := by linarith
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hK_pos : 0 < (1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1))) := by
    have h1 : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp
    have h2 : 1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)) =
        (((k : ℝ) - 1) * (ψ - 1) + 1) / ((k : ℝ) * (ψ - 1)) := by
      field_simp
      ring
    rw [h1, h2]
    positivity
  let δ : ℝ := (snrThreshold ψ k - c ^ 2 / σ ^ 2) * σ ^ 2 / 2
  have hδ : 0 < δ := by
    have hsub : 0 < snrThreshold ψ k - c ^ 2 / σ ^ 2 := sub_pos.mpr hSNR
    positivity
  let c' : ℝ := Real.sqrt (c ^ 2 + δ)
  have hc'2 : c' ^ 2 = c ^ 2 + δ := Real.sq_sqrt (by positivity)
  let u' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ c')
  have hu' : ‖u'‖ ^ 2 = c' ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [u', Real.norm_eq_abs, sq_abs]
  have hle' :
      c' ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) +
          σ ^ 2 / ((k : ℝ) * (ψ - 1)) ≤
        R_bag := by
    have hsnr' : modelSNR u' σ ≤ snrThreshold ψ k := by
      rw [modelSNR_apply, hu', hc'2]
      have hdiv : (c ^ 2 + δ) / σ ^ 2 = (c ^ 2 / σ ^ 2 + snrThreshold ψ k) / 2 := by
        dsimp only [δ]
        field_simp [hσ2.ne']
        ring
      rw [hdiv]
      linarith
    have hcmp' := (asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le u' hk hψk hσ).mpr hsnr'
    rwa [hu'] at hcmp'
  have hlt : R_ins < R_bag := by
    have hstep :
        c ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) <
          c' ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) := by
      rw [hc'2]
      exact mul_lt_mul_of_pos_right (lt_add_of_pos_right (c ^ 2) hδ) hK_pos
    dsimp only [R_ins]
    linarith
  exact prob_le_tendsto_one_of_tendstoInMeasure
    (fun r ↦ by
      simp only [instanceEstimator_def]
      exact (conditionalRisk_interpolating_measurable (B r) k 1 σ (c • θ₀ r) (μw r) (hL2 r)
        (hMean r) (hUncorr r) (hVar r)).comp_aemeasurable (hX r).aemeasurable)
    (fun r ↦ by
      simp only [bagEstimator_def]
      exact (conditionalRisk_interpolating_measurable (B r) k 0 σ (c • θ₀ r) (μw r) (hL2 r)
        (hMean r) (hUncorr r) (hVar r)).comp_aemeasurable (hX r).aemeasurable)
    hCmp.1 hCmp.2.1 hlt

private lemma prob_lt_tendsto_one_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf_m : ∀ r, AEMeasurable (f r) P) (hg_m : ∀ r, AEMeasurable (g r) P)
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) (hab : a < b) :
    Tendsto (fun r ↦ P.real {ω | f r ω < g r ω}) atTop (𝓝 1) := by
  let δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hab)
  let fm := fun r ↦ (hf_m r).mk (f r)
  let gm := fun r ↦ (hg_m r).mk (g r)
  have hf_ae := fun r ↦ (hf_m r).ae_eq_mk
  have hg_ae := fun r ↦ (hg_m r).ae_eq_mk
  have hf_ball := (tendstoInMeasure_iff_measureReal_norm.mp hf) δ hδ
  have hg_ball := (tendstoInMeasure_iff_measureReal_norm.mp hg) δ hδ
  have hfail : Tendsto (fun r ↦ P.real {ω | g r ω ≤ f r ω}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hf_ball.add hg_ball) (fun _ ↦ measureReal_nonneg) fun r ↦ ?_
    have hsub : {ω | g r ω ≤ f r ω} ⊆ {ω | δ ≤ ‖f r ω - a‖} ∪ {ω | δ ≤ ‖g r ω - b‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hnot
      have hfa : f r ω < a + δ := by linarith [(abs_lt.mp hnot.1).2]
      have hgb : b - δ < g r ω := by linarith [(abs_lt.mp hnot.2).1]
      dsimp only [δ] at hfa hgb
      linarith [show g r ω ≤ f r ω from hω]
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hcomp_lim : Tendsto (fun r ↦ P.real {ω | fm r ω < gm r ω}) atTop (𝓝 1) := by
    have heq : ∀ r, P.real {ω | fm r ω < gm r ω} = 1 - P.real {ω | g r ω ≤ f r ω} := by
      intro r
      have hm_set : MeasurableSet {ω | fm r ω < gm r ω} :=
        measurableSet_lt (hf_m r).measurable_mk (hg_m r).measurable_mk
      have hcompl : ({ω | fm r ω < gm r ω} : Set Ω)ᶜ = {ω | gm r ω ≤ fm r ω} := by
        ext ω; simp
      have hae_set : ({ω | gm r ω ≤ fm r ω} : Set Ω) =ᵐ[P] {ω | g r ω ≤ f r ω} :=
        ((hf_ae r).and (hg_ae r)).mono fun ω ⟨h1, h2⟩ ↦ by simp [fm, gm, h1, h2]
      rw [← sub_sub_cancel 1 (P.real {ω | fm r ω < gm r ω}), ← probReal_univ (μ := P),
        ← measureReal_compl hm_set, hcompl, measureReal_congr hae_set]
    simp_rw [heq]
    simpa using tendsto_const_nhds.sub hfail
  refine hcomp_lim.congr fun r ↦ measureReal_congr ?_
  exact ((hf_ae r).and (hg_ae r)).mono fun ω ⟨h1, h2⟩ ↦ by simp [fm, gm, h1, h2]

/-- **Lemma 3.2, strict interior SNR advantage for bag-level loss** (`ICLR.tex:283-287`):
when $k > 1$, $\psi > k$, $\sigma \neq 0$, and $\mathrm{snrThreshold}(\psi, k) < c^2 / \sigma^2$,
the conditional risk of `bagEstimator` is strictly less than that of `instanceEstimator` with
probability tending to $1$. -/
theorem lemma_comparison_prob_bag_lt_instance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ σ c : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    {μw : ∀ r, Measure (Fin (n r) → ℝ)} [∀ r, IsProbabilityMeasure (μw r)]
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hk : 1 < k) (hψk : (k : ℝ) < ψ) (hσ : σ ≠ 0)
    (hSNR : snrThreshold ψ k < c ^ 2 / σ ^ 2)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hL2 : ∀ r (i : Fin (n r)), MemLp (fun w ↦ w i) 2 (μw r))
    (hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0)
    (hUncorr : ∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0)
    (hVar : ∀ r (i : Fin (n r)), ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2) :
    Tendsto (fun r ↦ P.real {ω |
      conditionalRisk (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (c • θ₀ r).ofLp + w))
          (c • θ₀ r) (μw r) (X r ω) <
        conditionalRisk (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (c • θ₀ r).ofLp + w))
          (c • θ₀ r) (μw r) (X r ω)}) atTop (𝓝 1) := by
  have hCmp := lemma_comparison_asymptoticRisk_iff (c := c) hReg hk hψk hσ hB hX hL2 hMean hUncorr
    hVar
  have hlt :
      σ ^ 2 / (ψ / (k : ℝ) - 1) <
        c ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) +
          σ ^ 2 / ((k : ℝ) * (ψ - 1)) :=
    lt_of_not_ge fun hle ↦ (not_le_of_gt hSNR) (hCmp.2.2.mp hle)
  exact prob_lt_tendsto_one_of_tendstoInMeasure
    (fun r ↦ by
      simp only [bagEstimator_def]
      exact (conditionalRisk_interpolating_measurable (B r) k 0 σ (c • θ₀ r) (μw r) (hL2 r)
        (hMean r) (hUncorr r) (hVar r)).comp_aemeasurable (hX r).aemeasurable)
    (fun r ↦ by
      simp only [instanceEstimator_def]
      exact (conditionalRisk_interpolating_measurable (B r) k 1 σ (c • θ₀ r) (μw r) (hL2 r)
        (hMean r) (hUncorr r) (hVar r)).comp_aemeasurable (hX r).aemeasurable)
    hCmp.2.1 hCmp.1 hlt

end Lemma32

/-! ### 5. Joint non-vacuity witness across the paper's theorems -/

section JointNonVacuity

/-- **Joint non-vacuity witness**: for any $k > 1$, $0 < \rho \le 1$, $\sigma > 0$,
$C > \sqrt{2(1 + \sigma^2)}$, and $\varepsilon > 0$, there exists an explicit non-degenerate
sequence of Euclidean spaces ($d_r = r + 2 \to \infty$), uniform non-overlapping bag partitions
(`canonicalBagPartition`), nonzero unit-norm parameters $\theta_{0,r}$, and a common
infinite-product probability space carrying independent standard Gaussian design matrices and i.i.d.
$\mathcal{N}(0, \sigma^2)$ noise that jointly satisfies all hypotheses and conclusions of
Theorem 2.5 (`thm_main`), Corollary 3.1 (`corollary_bagEstimator`, `corollary_instanceEstimator`),
Lemma 3.2 (`lemma_comparison_prob_instance_le_bag` and `lemma_comparison_prob_bag_lt_instance`),
Lemma 4.2 (`isLabelDP_calibrated_dpInterpolatingEstimator`, `isLabelDP_dpInterpolatingEstimator`),
and Theorem 4.3 (`thm_DP`, `thm_DP_calibrated`). -/
theorem exists_joint_nondegenerate_model {k : ℕ} {ρ σ C ε : ℝ}
    (hk : 1 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hσ : 0 < σ)
    (hC : 0 < C) (hC2 : 2 * (1 + σ ^ 2) < C ^ 2) (hε : 0 < ε) :
    let d : ℕ → ℕ := fun r ↦ r + 2
    let m : ℕ → ℕ := fun r ↦ (k + 1) * (r + 2)
    let n : ℕ → ℕ := fun r ↦ m r * k
    let ψ : ℝ := ((k : ℝ) + 1) * (k : ℝ)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r)))
      (B : ∀ r : ℕ, Fin (m r) → Finset (Fin (n r)))
      (X : ∀ r : ℕ, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ)
      (μw : ∀ r : ℕ, Measure (Fin (n r) → ℝ)) (_ : ∀ r, IsProbabilityMeasure (μw r)),
      (IsProportionalAsymptoticRegime d n k ψ θ₀ ∧ (k : ℝ) < ψ ∧
        (∀ r, θ₀ r ≠ 0 ∧ ‖θ₀ r‖ = 1) ∧
        (∀ r, IsBagPartition (B r) k) ∧
        (∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) ∧
        (∀ r i, MemLp (fun w ↦ w i) 2 (μw r)) ∧
        (∀ r i, ∫ w, w i ∂(μw r) = 0) ∧
        (∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0) ∧
        (∀ r i, ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2)) ∧
      (TendstoInMeasure P
        (fun r ω ↦ conditionalRisk
          (fun X₀ w ↦ interpolatingEstimator (B r) k ρ X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
          (θ₀ r) (μw r) (X r ω))
        atTop (fun _ ↦ asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ) +
          asymptoticVarFormula σ (varFixedPointV ψ k ρ))) ∧
      (TendstoInMeasure P
        (fun r ω ↦ conditionalRisk
          (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
          (θ₀ r) (μw r) (X r ω))
        atTop (fun _ ↦ σ ^ 2 / (ψ / (k : ℝ) - 1))) ∧
      (TendstoInMeasure P
        (fun r ω ↦ conditionalRisk
          (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (θ₀ r).ofLp + w))
          (θ₀ r) (μw r) (X r ω))
        atTop (fun _ ↦
          (1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1))) +
            σ ^ 2 / ((k : ℝ) * (ψ - 1)))) ∧
      (let cLo : ℝ := σ * Real.sqrt (snrThreshold ψ k / 2)
       cLo ≠ 0 ∧ Tendsto (fun r ↦ P.real {ω |
        conditionalRisk
            (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (cLo • θ₀ r).ofLp + w))
            (cLo • θ₀ r) (μw r) (X r ω) ≤
          conditionalRisk
            (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (cLo • θ₀ r).ofLp + w))
            (cLo • θ₀ r) (μw r) (X r ω)}) atTop (𝓝 1)) ∧
      (let cHi : ℝ := σ * Real.sqrt (snrThreshold ψ k + 1)
       cHi ≠ 0 ∧ Tendsto (fun r ↦ P.real {ω |
        conditionalRisk
            (fun X₀ w ↦ bagEstimator (B r) k X₀ (X₀ *ᵥ (cHi • θ₀ r).ofLp + w))
            (cHi • θ₀ r) (μw r) (X r ω) <
          conditionalRisk
            (fun X₀ w ↦ instanceEstimator (B r) k X₀ (X₀ *ᵥ (cHi • θ₀ r).ofLp + w))
            (cHi • θ₀ r) (μw r) (X r ω)}) atTop (𝓝 1)) ∧
      (∀ r, IsLabelDP (fun D : Fin (n r) → EuclideanSpace ℝ (Fin (d r)) × ℝ ↦
        (calibratedLabelDPMechanism (B r) k C ε D).map
          (dpInterpolatingEstimator (B r) k ρ (Matrix.of fun i j ↦ (D i).1 j))) ε) ∧
      (∀ r, IsLabelDP (fun D : Fin (n r) → EuclideanSpace ℝ (Fin (d r)) × ℝ ↦
        (labelDPMechanism (B r) k C ε D).map
          (dpInterpolatingEstimator (B r) k ρ (Matrix.of fun i j ↦ (D i).1 j))) (2 * ε)) ∧
      (TendstoInMeasure P
        (fun r ω ↦ conditionalRisk (fun X₀ (wz : (Fin (n r) → ℝ) × (Fin (m r) → ℝ)) ↦
              dpInterpolatingEstimator (B r) k ρ X₀
                (clippedBagMean (B r) k C (X₀ *ᵥ (θ₀ r).ofLp + wz.1) + wz.2))
            (θ₀ r)
            ((Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod
              (laplacePiMeasure (0 : Fin (m r) → ℝ) (2 * dpLaplaceScale C (n r) k ε)))
            (X r ω) / Real.log (n r))
        atTop (fun _ ↦ 8 * C ^ 2 / ((k : ℝ) * ε ^ 2 * varFixedPointV ψ k ρ))) ∧
      (TendstoInMeasure P
        (fun r ω ↦ conditionalRisk (fun X₀ (wz : (Fin (n r) → ℝ) × (Fin (m r) → ℝ)) ↦
              dpInterpolatingEstimator (B r) k ρ X₀
                (clippedBagMean (B r) k C (X₀ *ᵥ (θ₀ r).ofLp + wz.1) + wz.2))
            (θ₀ r)
            ((Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod
              (laplacePiMeasure (0 : Fin (m r) → ℝ) (dpLaplaceScale C (n r) k ε)))
            (X r ω) / Real.log (n r))
        atTop (fun _ ↦ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2 * varFixedPointV ψ k ρ))) := by
  intro d m n ψ
  let Ω := ∀ r : ℕ, Matrix (Fin (n r)) (Fin (d r)) ℝ
  let P : Measure Ω := Measure.infinitePi fun r ↦ TauCeti.Probability.stdGaussianMatrix (n r) (d r)
  let θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r)) := fun r ↦
    EuclideanSpace.single ⟨0, by dsimp [d]; omega⟩ (1 : ℝ)
  let B : ∀ r : ℕ, Fin (m r) → Finset (Fin (n r)) := fun r ↦ canonicalBagPartition (m r) k
  let X : ∀ r : ℕ, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ := fun r ω ↦ ω r
  let vσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let μ₀ : Measure ℝ := gaussianReal 0 vσ
  let μw : ∀ r : ℕ, Measure (Fin (n r) → ℝ) := fun r ↦ Measure.pi fun _ : Fin (n r) ↦ μ₀
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hk
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hψk : (k : ℝ) < ψ := by
    dsimp [ψ]
    nlinarith
  have hψ : 1 < ψ := lt_trans hk1 hψk
  have hd_pos : ∀ r, 0 < d r := fun r ↦ by dsimp [d]; omega
  have hm_pos : ∀ r, 0 < m r := fun r ↦ by dsimp [m]; positivity
  have hn_pos : ∀ r, 0 < n r := fun r ↦ Nat.mul_pos (hm_pos r) hk_pos
  have hn1 : ∀ r, 1 < n r := fun r ↦ by
    have : 2 ≤ m r := by dsimp [m]; nlinarith
    have : 2 ≤ k := hk
    dsimp [n]
    nlinarith
  have hd_top : Tendsto d atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun r hr ↦ by dsimp [d]; omega⟩
  have hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ) := by
    refine tendsto_const_nhds.congr fun r ↦ ?_
    have hdr : (d r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_pos r).ne'
    have heq : (n r : ℝ) = ψ * (d r : ℝ) := by
      dsimp [n, m, d, ψ]
      push_cast
      ring
    rw [heq, mul_div_cancel_right₀ _ hdr]
  have hθ_norm : ∀ r, ‖θ₀ r‖ = 1 := fun r ↦ by
    dsimp [θ₀]
    exact (PiLp.norm_single 2 (fun _ : Fin (d r) ↦ ℝ) ⟨0, hd_pos r⟩ (1 : ℝ)).trans norm_one
  have hθ_ne : ∀ r, θ₀ r ≠ 0 := fun r h ↦ by
    have := hθ_norm r
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hReg : IsProportionalAsymptoticRegime d n k ψ θ₀ :=
    (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mpr
      ⟨hk_pos, hψ, hd_pos, hn_pos, hd_top, hrat,
        tendsto_const_nhds.congr fun r ↦ (hθ_norm r).symm⟩
  have hB : ∀ r, IsBagPartition (B r) k := fun r ↦ isBagPartition_canonicalBagPartition (m r) k
  have hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P := fun r ↦
    MeasurePreserving.hasLaw (measurePreserving_eval_infinitePi _ r)
  have hm₀_L2 : MemLp (id : ℝ → ℝ) 2 μ₀ := memLp_id_gaussianReal 2
  have hm₀_mean : ∫ t : ℝ, t ∂μ₀ = 0 := integral_id_gaussianReal
  have hm₀_var : ∫ t : ℝ, t ^ 2 ∂μ₀ = σ ^ 2 := by
    simpa [μ₀, vσ] using TauCeti.Probability.integral_sq_gaussianReal 0 vσ
  have hmoms := fun r ↦ iid_noise_moments (n := n r) (σ := σ) μ₀ hm₀_L2 hm₀_mean hm₀_var
  have hL2 : ∀ r (i : Fin (n r)), MemLp (fun w ↦ w i) 2 (μw r) := fun r ↦ (hmoms r).1
  have hMean : ∀ r (i : Fin (n r)), ∫ w, w i ∂(μw r) = 0 := fun r ↦ (hmoms r).2.1
  have hUncorr : ∀ r, Pairwise fun i j : Fin (n r) ↦ ∫ w, w i * w j ∂(μw r) = 0 :=
    fun r ↦ (hmoms r).2.2.1
  have hVar : ∀ r (i : Fin (n r)), ∫ w, (w i) ^ 2 ∂(μw r) = σ ^ 2 := fun r ↦ (hmoms r).2.2.2
  have hMain := thm_main hReg hB hX hρ0.le hρ1 (fun _ ↦ hψk) hL2 hMean hUncorr hVar
  have hBag := corollary_bagEstimator hReg hψk hB hX hL2 hMean hUncorr hVar
  have hIns := corollary_instanceEstimator hReg hB hX hL2 hMean hUncorr hVar
  have hThr := snrThreshold_pos hk hψk
  let cLo : ℝ := σ * Real.sqrt (snrThreshold ψ k / 2)
  have hcLo_pos : 0 < cLo := mul_pos hσ (Real.sqrt_pos.mpr (half_pos hThr))
  have hcLo_snr : cLo ^ 2 / σ ^ 2 < snrThreshold ψ k := by
    have hsq : cLo ^ 2 = σ ^ 2 * (snrThreshold ψ k / 2) := by
      dsimp only [cLo]
      rw [mul_pow, Real.sq_sqrt (half_pos hThr).le]
    rw [hsq, mul_div_cancel_left₀ _ (sq_pos_of_ne_zero hσ.ne').ne']
    linarith
  let cHi : ℝ := σ * Real.sqrt (snrThreshold ψ k + 1)
  have hcHi_pos : 0 < cHi := mul_pos hσ (Real.sqrt_pos.mpr (by linarith))
  have hcHi_snr : snrThreshold ψ k < cHi ^ 2 / σ ^ 2 := by
    have hsq : cHi ^ 2 = σ ^ 2 * (snrThreshold ψ k + 1) := by
      dsimp only [cHi]
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [hsq, mul_div_cancel_left₀ _ (sq_pos_of_ne_zero hσ.ne').ne']
    linarith
  refine ⟨Ω, inferInstance, P, inferInstance, θ₀, B, X, μw, fun _ ↦ inferInstance, ?_, ?_,
    hBag.2.2, hIns.2.2, ⟨hcLo_pos.ne', lemma_comparison_prob_instance_le_bag hReg hk hψk hσ.ne'
      hcLo_snr hB hX hL2 hMean hUncorr hVar⟩, ⟨hcHi_pos.ne',
      lemma_comparison_prob_bag_lt_instance hReg hk hψk hσ.ne' hcHi_snr hB hX hL2 hMean
      hUncorr hVar⟩, fun r ↦ isLabelDP_calibrated_dpInterpolatingEstimator (hB r) hk_pos (hn1 r)
      hC hε, fun r ↦ isLabelDP_dpInterpolatingEstimator (hB r) hk_pos (hn1 r) hC hε,
    thm_DP_calibrated hReg hB hX (Or.inl ⟨hρ0, hρ1⟩) hC hC2 hε,
    thm_DP hReg hB hX (Or.inl ⟨hρ0, hρ1⟩) hC hC2 hε⟩
  · exact ⟨hReg, hψk, fun r ↦ ⟨hθ_ne r, hθ_norm r⟩, hB, hX, hL2, hMean, hUncorr, hVar⟩
  · have hneq : ¬ (k = 1 ∨ ρ = 0) := by push Not; exact ⟨hk.ne', hρ0.ne'⟩
    simpa [hneq] using hMain.2.2.2.2

end JointNonVacuity

end Papers.arxiv_2401_11081

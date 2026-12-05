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

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2401_11081.Defs
public import Papers.arxiv_2401_11081.FixedPoints
public import Papers.arxiv_2401_11081.LabelPrivacy
public import Papers.arxiv_2401_11081.Regularization
public import Papers.arxiv_2401_11081.VarianceAsymptotics
public import Papers.arxiv_2401_11081.WishartAndBlocks

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# High-Dimensional Risk Analysis of Differentially Private Aggregate Learning

This module proves Theorem 4.3 (`\label{thm:DP}`, `\label{eq:risk-DP}`) of `arXiv:2401.11081v1`
under standard Lean axioms:

1. **Gaussian truncation tail and untruncated risk decomposition**: two-sided Gaussian tail bound
   `measureReal_abs_gt_gaussianReal_le`, union bound `noTruncCompl_measureReal_le` on the bad
   truncation event $\mathcal{E}^c$, and exact finite-sample risk formula
   `conditionalRisk_untruncated_eq` combining Gaussian and Laplace noise.
2. **Theorem 4.3 (`\label{thm:DP}`)**: asymptotic high-dimensional risk convergence
   $\frac{1}{\log n_r} \mathsf{Risk}_{X_r}(\hat{\theta}_{\mathrm{int}}) \xrightarrow{P}
   \frac{2 C^2}{k \varepsilon^2 v_*}$ for `labelDPMechanism` (`thm_DP`) and
   $\frac{8 C^2}{k \varepsilon^2 v_*}$ for `calibratedLabelDPMechanism` (`thm_DP_calibrated`)
   across both $0 < \rho \le 1$ ($\psi > 1$) and $\rho = 0$ ($\psi > k$).

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  Theorem 4.3 (`\label{thm:DP}`, `\label{eq:risk-DP}`, `ICLR.tex:348-362, 456-500`).
-/

public section

namespace Papers.arxiv_2401_11081

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal NNReal

/-! ### 3. Gaussian tails, linear-Gaussian laws, and Laplace noise risk decomposition -/

section GaussianTailsAndNoiseMoments

/-- Two-sided Gaussian tail bound: for $v > 0$ and $t \ge 0$, if $Y \sim \mathcal{N}(0, v)$, then
$\mathbb{P}(|Y| > t) \le \exp(-t^2 / (2 v))$. -/
theorem measureReal_abs_gt_gaussianReal_le {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {y : ℝ | t < |y|} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have hsd_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  let x : ℝ := t / Real.sqrt (v : ℝ)
  have hmap : (gaussianReal 0 v).map (fun y ↦ y / Real.sqrt (v : ℝ)) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]; congr 1; ext; simp [hv_pos.ne']
  have hset : {y : ℝ | t < |y|} =
      (fun y ↦ y / Real.sqrt (v : ℝ)) ⁻¹' (Set.Ioi x ∪ Set.Iio (-x)) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_Ioi,
      Set.mem_Iio, x, lt_div_iff₀ hsd_pos, div_lt_iff₀ hsd_pos, neg_mul,
      div_mul_cancel₀ t hsd_pos.ne']
    exact ⟨fun hy ↦ (lt_abs.mp hy).imp id fun h ↦ by linarith, fun hy ↦ hy.elim
      (fun h ↦ h.trans_le (le_abs_self _)) (fun h ↦ (by linarith : t < -y).trans_le (neg_le_abs _))⟩
  have hIoi : (gaussianReal 0 1).real (Set.Ioi x) = gaussianQ x :=
    (gaussianQ_eq_measureReal_Ioi x).symm
  have hIio : (gaussianReal 0 1).real (Set.Iio (-x)) = gaussianQ x := by
    rw [show Set.Iio (-x) = (fun z : ℝ ↦ -z) ⁻¹' Set.Ioi x from by ext; simp [lt_neg],
      Measure.real_def, ← Measure.map_apply measurable_neg measurableSet_Ioi,
      gaussianReal_map_neg (μ := 0) (v := 1), neg_zero, ← Measure.real_def, hIoi]
  have hpres : (gaussianReal 0 v).real {y : ℝ | t < |y|} =
      (gaussianReal 0 1).real (Set.Ioi x ∪ Set.Iio (-x)) := by
    rw [hset, Measure.real_def, Measure.real_def, ← hmap,
      Measure.map_apply (by fun_prop) (measurableSet_Ioi.union measurableSet_Iio)]
  have hchernoff := gaussianQ_le_half_mul_exp_neg_sq_div_two (div_nonneg ht hsd_pos.le)
  rw [hpres, show -t ^ 2 / (2 * (v : ℝ)) = -x ^ 2 / 2 from by
    dsimp only [x]; rw [div_pow, Real.sq_sqrt hv_pos.le]; ring]
  linarith [measureReal_union_le (μ := gaussianReal 0 1) (Set.Ioi x) (Set.Iio (-x)), hIoi, hIio]

/-- For a standard Gaussian matrix $X \sim \mathrm{stdGaussianMatrix}\,n\,d$, each linear
predictor coordinate $(X \theta_0)_i$ has law $\mathcal{N}(0, \|\theta_0\|_2^2)$. -/
theorem hasLaw_stdGaussianMatrix_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hX : HasLaw X (TauCeti.Probability.stdGaussianMatrix n d) P)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    HasLaw (fun ω ↦ (X ω *ᵥ θ₀.ofLp) i)
      (gaussianReal 0 (NNReal.mk (‖θ₀‖ ^ 2) (sq_nonneg _))) P := by
  by_cases hθ : θ₀ = 0
  · subst hθ; simp_rw [WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply, norm_zero]
    convert hasLaw_dirac_of_ae_eq (ae_of_all P fun _ ↦ (rfl : (0 : ℝ) = 0))
    rw [← gaussianReal_zero_var]; congr 1; ext; norm_num
  · have hnorm_pos : 0 < ‖θ₀‖ := norm_pos_iff.mpr hθ
    let R : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun j _ ↦ ‖θ₀‖⁻¹ * θ₀.ofLp j
    have hRtR : Rᵀ * R = 1 := by
      ext a b; fin_cases a; fin_cases b
      simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
      have hsq : ∑ j : Fin d, (θ₀.ofLp j) ^ 2 = ‖θ₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      calc ∑ j : Fin d, (‖θ₀‖⁻¹ * θ₀.ofLp j) * (‖θ₀‖⁻¹ * θ₀.ofLp j)
          = ‖θ₀‖⁻¹ ^ 2 * ∑ j : Fin d, (θ₀.ofLp j) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 := by rw [hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_pos.ne')]
    have hEntry : HasLaw (fun G : Matrix (Fin n) (Fin 1) ℝ ↦ G i 0) (gaussianReal 0 1)
        (TauCeti.Probability.stdGaussianMatrix n 1) :=
      ((measurePreserving_eval (fun _ : Fin n × Fin 1 ↦ gaussianReal 0 1) (i, 0)).hasLaw).fun_comp
        (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n 1).hasLaw
    rw [show (fun ω ↦ (X ω *ᵥ θ₀.ofLp) i) = fun ω ↦ (X ω * R) i 0 * ‖θ₀‖ from funext fun ω ↦ by
      simp only [R, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hnorm_pos.ne']]
    simpa [mul_zero] using ProbabilityTheory.gaussianReal_mul_const
      (hEntry.fun_comp (hasLaw_mul_right_orthogonal_stdGaussianMatrix hX hRtR)) ‖θ₀‖

/-- On `P.prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ^2) _))`, each response
$y_i = (X \theta_0)_i + w_i$ has law $\mathcal{N}(0, \|\theta_0\|_2^2 + \sigma^2)$. -/
theorem hasLaw_linearResponse_add_gaussianNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hX : HasLaw X (TauCeti.Probability.stdGaussianMatrix n d) P)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i : Fin n) :
    HasLaw (fun p : Ω × (Fin n → ℝ) ↦ (X p.1 *ᵥ θ₀.ofLp) i + p.2 i)
      (gaussianReal 0 (NNReal.mk (‖θ₀‖ ^ 2 + σ ^ 2) (by positivity)))
      (P.prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) := by
  let vσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let μw : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 vσ
  have h1 := hasLaw_stdGaussianMatrix_mulVec hX θ₀ i
  have h2 : HasLaw (fun w : Fin n → ℝ ↦ w i) (gaussianReal 0 vσ) μw :=
    (measurePreserving_eval (fun _ ↦ gaussianReal 0 vσ) i).hasLaw
  refine ⟨(h1.comp (measurePreserving_fst (μ := P) (ν := μw)).hasLaw).aemeasurable.add
    (h2.comp (measurePreserving_snd (μ := P) (ν := μw)).hasLaw).aemeasurable, ?_⟩
  change (P.prod μw).map ((fun p : Ω × (Fin n → ℝ) ↦ (X p.1 *ᵥ θ₀.ofLp) i) + fun p ↦ p.2 i) = _
  rw [gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀ h1.aemeasurable h2.aemeasurable)
    (h1.comp (measurePreserving_fst (μ := P) (ν := μw)).hasLaw)
    (h2.comp (measurePreserving_snd (μ := P) (ν := μw)).hasLaw), zero_add]; congr 1

/-- Union bound on the complement of the no-truncation event $\mathcal{E} = \{\forall i,\, |y_i|
\le L\}$ (`ICLR.tex:461-465`). -/
theorem noTruncCompl_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hX : HasLaw X (TauCeti.Probability.stdGaussianMatrix n d) P)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {σ L : ℝ} (hv : 0 < ‖θ₀‖ ^ 2 + σ ^ 2) (hL : 0 ≤ L) :
    (P.prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))).real
        {p : Ω × (Fin n → ℝ) | ∃ i : Fin n, L < |(X p.1 *ᵥ θ₀.ofLp + p.2) i|} ≤
      (n : ℝ) * Real.exp (-L ^ 2 / (2 * (‖θ₀‖ ^ 2 + σ ^ 2))) := by
  let μw : Measure (Fin n → ℝ) :=
    Measure.pi fun _ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  rw [show {p : Ω × (Fin n → ℝ) | ∃ i : Fin n, L < |(X p.1 *ᵥ θ₀.ofLp + p.2) i|} =
    ⋃ i : Fin n, {p : Ω × (Fin n → ℝ) | L < |(X p.1 *ᵥ θ₀.ofLp + p.2) i|} from by ext; simp]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (g := fun _ : Fin n ↦
    Real.exp (-L ^ 2 / (2 * (‖θ₀‖ ^ 2 + σ ^ 2)))) fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have hmeq : (P.prod μw).real {p : Ω × (Fin n → ℝ) | L < |(X p.1 *ᵥ θ₀.ofLp + p.2) i|} =
      (gaussianReal 0 (NNReal.mk (‖θ₀‖ ^ 2 + σ ^ 2) (by positivity))).real {y : ℝ | L < |y|} := by
    simpa [Pi.add_apply] using (hasLaw_linearResponse_add_gaussianNoise hX θ₀ σ i).measureReal_eq
      (measurableSet_Ioi.preimage continuous_abs.measurable)
  rw [hmeq]; exact measureReal_abs_gt_gaussianReal_le (by exact hv) hL

private noncomputable abbrev dpGaussPi (σ : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))

private noncomputable abbrev dpNoiseProd (σ b : ℝ) (n m : ℕ) :
    Measure ((Fin n → ℝ) × (Fin m → ℝ)) :=
  (dpGaussPi σ n).prod (laplacePiMeasure (0 : Fin m → ℝ) b)

private noncomputable abbrev dpClippedRisk {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ρ σ C b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (X₀ : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  conditionalRisk (fun X' (wz : (Fin n → ℝ) × (Fin m → ℝ)) ↦ dpInterpolatingEstimator B k ρ X'
    (clippedBagMean B k C (X' *ᵥ θ₀.ofLp + wz.1) + wz.2)) θ₀ (dpNoiseProd σ b n m) X₀

private noncomputable abbrev dpUntruncatedRisk {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ρ σ b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (X₀ : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  conditionalRisk (fun X' (wz : (Fin n → ℝ) × (Fin m → ℝ)) ↦ dpInterpolatingEstimator B k ρ X'
    (bagMean B k (X' *ᵥ θ₀.ofLp + wz.1) + wz.2)) θ₀ (dpNoiseProd σ b n m) X₀

private lemma memLp_and_integral_pow_four_linearResponse {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hX : HasLaw X (TauCeti.Probability.stdGaussianMatrix n d) P)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i : Fin n) :
    MemLp (fun p : Ω × (Fin n → ℝ) ↦ (X p.1 *ᵥ θ₀.ofLp) i + p.2 i) 4 (P.prod (dpGaussPi σ n)) ∧
      ∫ p : Ω × (Fin n → ℝ), ((X p.1 *ᵥ θ₀.ofLp) i + p.2 i) ^ 4 ∂(P.prod (dpGaussPi σ n)) =
        3 * (‖θ₀‖ ^ 2 + σ ^ 2) ^ 2 := by
  have hlaw := hasLaw_linearResponse_add_gaussianNoise hX θ₀ σ i
  have hmom := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0
    (NNReal.mk (‖θ₀‖ ^ 2 + σ ^ 2) (by positivity))
  simp only [sub_zero] at hmom; exact ⟨hlaw.memLp (memLp_id_gaussianReal 4), by
    simpa [Function.comp_def] using (hlaw.integral_comp (f := fun y : ℝ ↦ y ^ 4)
      (by fun_prop)).trans hmom⟩

private lemma memLp_and_integral_pow_four_laplace {m : ℕ} {b : ℝ} (hb : 0 < b) (a : Fin m) :
    MemLp (fun z : Fin m → ℝ ↦ z a) 4 (laplacePiMeasure (0 : Fin m → ℝ) b) ∧
      ∫ z : Fin m → ℝ, (z a) ^ 4 ∂(laplacePiMeasure (0 : Fin m → ℝ) b) = 24 * b ^ 4 := by
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin m → ℝ)
  have hlaw : HasLaw (fun z : Fin m → ℝ ↦ z a) (TauCeti.Probability.laplaceMeasure 0 b)
      (laplacePiMeasure (0 : Fin m → ℝ) b) :=
    ⟨(measurable_pi_apply a).aemeasurable, laplacePiMeasure_map_eval hb 0 a⟩
  have hpow4 : ∀ y : ℝ, |y - 0| ^ 4 = y ^ 4 := fun y ↦ by
    rw [sub_zero, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hmem_id : MemLp (id : ℝ → ℝ) 4 (TauCeti.Probability.laplaceMeasure 0 b) := by
    refine (memLp_norm_rpow_iff (p := 4) (q := 4) aestronglyMeasurable_id (by norm_num)
      (by norm_num)).mp ?_
    rw [ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
    simpa [Real.norm_eq_abs, hpow4, show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num] using
      TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure 0 4 (b := b)
  have hmom := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb 0 4
  have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  simp_rw [hpow4] at hmom; exact ⟨hlaw.memLp hmem_id, by
    simpa [Function.comp_def, h4] using (hlaw.integral_comp (f := fun y : ℝ ↦ y ^ 4)
      (by fun_prop)).trans hmom⟩

private lemma memLp_toLp_of_coord {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {f : α → Fin d → ℝ} {p : ℝ≥0∞} (hf : ∀ j : Fin d, MemLp (fun x ↦ f x j) p μ) :
    MemLp (fun x ↦ WithLp.toLp 2 (f x)) p μ := by
  rw [show (fun x ↦ WithLp.toLp 2 (f x)) = fun x ↦ ∑ j : Fin d, f x j •
      EuclideanSpace.single j (1 : ℝ) from funext fun x ↦ by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  exact memLp_finsetSum Finset.univ fun j _ ↦
    (hf j).smul (memLp_top_const (EuclideanSpace.single j (1 : ℝ)))

private lemma memLp_dpEstimator_of_bagFn {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ρ σ b : ℝ) (hb : 0 < b) (X₀ : Matrix (Fin n) (Fin d) ℝ) (g : (Fin n → ℝ) → Fin m → ℝ)
    (hg : ∀ a : Fin m, MemLp (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ g wz.1 a) 2
      (dpNoiseProd σ b n m)) :
    MemLp (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦
        dpInterpolatingEstimator B k ρ X₀ (g wz.1 + wz.2)) 2 (dpNoiseProd σ b n m) := by
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin m → ℝ)
  let A := interpGainMatrix B k ρ X₀ * (baggingMatrix B k)ᵀ
  rw [show (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦
      dpInterpolatingEstimator B k ρ X₀ (g wz.1 + wz.2)) = fun wz ↦ WithLp.toLp 2 (fun j ↦
        ∑ a : Fin m, (A j a * Real.sqrt (k : ℝ)) * (g wz.1 a + wz.2 a)) from funext fun wz ↦ by
      ext j; simp only [ofLp_dpInterpolatingEstimator, Matrix.mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul, Pi.add_apply, A]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact memLp_toLp_of_coord fun j ↦ memLp_finsetSum Finset.univ fun a _ ↦
    ((hg a).add (((memLp_and_integral_pow_four_laplace hb a).1.mono_exponent
      (by norm_num)).comp_measurePreserving measurePreserving_snd)).const_mul _

private lemma memLp_est_dpNoise {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ρ σ C b : ℝ) (hb : 0 < b) (θ₀ : EuclideanSpace ℝ (Fin d)) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    MemLp (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ dpInterpolatingEstimator B k ρ X₀
      (clippedBagMean B k C (X₀ *ᵥ θ₀.ofLp + wz.1) + wz.2)) 2 (dpNoiseProd σ b n m) := by
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin m → ℝ)
  refine memLp_dpEstimator_of_bagFn B k ρ σ b hb X₀
      (fun w ↦ clippedBagMean B k C (X₀ *ᵥ θ₀.ofLp + w)) fun a ↦ ?_
  have hclip_meas : Continuous (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦
      clippedBagMean B k C (X₀ *ᵥ θ₀.ofLp + wz.1) a) := by
    simp only [clippedBagMean_apply, bagMean_apply, clipResponse_apply]
    exact continuous_const.mul (continuous_finsetSum (B a) fun i _ ↦ ((continuous_const.add
      ((continuous_apply i).comp continuous_fst)).min continuous_const).max continuous_const)
  have hclip_le : ∀ u : ℝ, |clipResponse (dpTruncationLevel C n) u| ≤ |dpTruncationLevel C n| :=
    fun u ↦ by
      by_cases hnn : 0 ≤ dpTruncationLevel C n
      · exact (abs_clipResponse_le hnn u).trans (le_abs_self _)
      · rw [clipResponse_apply, max_eq_right ((min_le_right _ _).trans (by linarith)), abs_neg]
  refine MemLp.of_bound hclip_meas.aestronglyMeasurable
    ((k : ℝ)⁻¹ * (B a).card * |dpTruncationLevel C n|) (ae_of_all _ fun wz ↦ ?_)
  rw [clippedBagMean_apply, bagMean_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    fun _ _ ↦ hclip_le _).trans_eq (by simp))) (inv_nonneg.mpr (Nat.cast_nonneg k))

private lemma memLp_estNT_dpNoise {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ρ σ b : ℝ) (hb : 0 < b) (θ₀ : EuclideanSpace ℝ (Fin d)) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    MemLp (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ dpInterpolatingEstimator B k ρ X₀
      (bagMean B k (X₀ *ᵥ θ₀.ofLp + wz.1) + wz.2)) 2 (dpNoiseProd σ b n m) := by
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin m → ℝ)
  refine memLp_dpEstimator_of_bagFn B k ρ σ b hb X₀
      (fun w ↦ bagMean B k (X₀ *ᵥ θ₀.ofLp + w)) fun a ↦ ?_
  simp only [bagMean_apply, Pi.add_apply]
  exact (memLp_finsetSum (B a) fun i _ ↦ (memLp_const _).add ((((measurePreserving_eval
    (fun _ ↦ gaussianReal 0 _) i).hasLaw).comp measurePreserving_fst.hasLaw).memLp
    (memLp_id_gaussianReal 2))).const_mul (k : ℝ)⁻¹

/-- Equivalence between the Laplace-coordinate integration in `conditionalRisk` and integrating
`dpInterpolatingEstimator` directly against `labelDPMechanism`. -/
theorem conditionalRisk_labelDPMechanism_eq {X : Type*} {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ σ C ε : ℝ)
    (hC : 0 < C) (hn : 1 < n) (hk : 0 < k) (hε : 0 < ε)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (feat : Matrix (Fin n) (Fin d) ℝ → Fin n → X) :
    conditionalRisk
        (fun X (wz : (Fin n → ℝ) × (Fin m → ℝ)) ↦
          dpInterpolatingEstimator B k ρ X
            (clippedBagMean B k C (X *ᵥ θ₀.ofLp + wz.1) + wz.2))
        θ₀
        ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod
          (laplacePiMeasure (0 : Fin m → ℝ) (dpLaplaceScale C n k ε)))
        X₀ =
      ∫ w : Fin n → ℝ,
        (∫ yTilde : Fin m → ℝ, ‖dpInterpolatingEstimator B k ρ X₀ yTilde - θ₀‖ ^ 2
          ∂labelDPMechanism B k C ε
            (fun i ↦ (feat X₀ i, (X₀ *ᵥ θ₀.ofLp + w) i)))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  have hb := dpLaplaceScale_pos hC hn hk hε
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin m → ℝ)
  have hint : Integrable (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ ‖dpInterpolatingEstimator B k ρ X₀
      (clippedBagMean B k C (X₀ *ᵥ θ₀.ofLp + wz.1) + wz.2) - θ₀‖ ^ 2)
      (dpNoiseProd σ (dpLaplaceScale C n k ε) n m) := by
    simpa using ((memLp_est_dpNoise B k ρ σ C (dpLaplaceScale C n k ε) hb θ₀ X₀).sub
      (memLp_const θ₀)).integrable_norm_pow (by norm_num)
  rw [conditionalRisk_def, integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  let c := clippedBagMean B k C (X₀ *ᵥ θ₀.ofLp + w)
  have hmech : labelDPMechanism B k C ε (fun i ↦ (feat X₀ i, (X₀ *ᵥ θ₀.ofLp + w) i)) =
      (laplacePiMeasure (0 : Fin m → ℝ) (dpLaplaceScale C n k ε)).map (· + c) := by
    rw [labelDPMechanism_def]; exact ((laplacePiMeasure_map_add_const (0 : Fin m → ℝ) c
      (dpLaplaceScale C n k ε)).trans (by rw [zero_add])).symm
  rw [hmech, integral_map (f := fun yTilde : Fin m → ℝ ↦
      ‖dpInterpolatingEstimator B k ρ X₀ yTilde - θ₀‖ ^ 2)
      (by fun_prop : Continuous fun z : Fin m → ℝ ↦ z + c).measurable.aemeasurable
      (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable.comp
        (measurable_dpInterpolatingEstimator B k ρ X₀)).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [c, add_comm])

private lemma combinedNoise_moments {m n : ℕ} {B : Fin m → Finset (Fin n)} {k : ℕ}
    (σ b : ℝ) (hB : IsBagPartition B k) (hk : 0 < k) (hb : 0 < b) :
    let μξ : Measure (Fin m → ℝ) := (dpNoiseProd σ b n m).map
      (fun wz ↦ baggingMatrix B k *ᵥ wz.1 + Real.sqrt (k : ℝ) • wz.2)
    (∀ a : Fin m, MemLp (fun ξ ↦ ξ a) 2 μξ) ∧ (∀ a : Fin m, ∫ ξ, ξ a ∂μξ = 0) ∧
      (Pairwise fun a a' : Fin m ↦ ∫ ξ, ξ a * ξ a' ∂μξ = 0) ∧
      (∀ a : Fin m, ∫ ξ, (ξ a) ^ 2 ∂μξ = σ ^ 2 + 2 * (k : ℝ) * b ^ 2) := by
  intro μξ; let μw := dpGaussPi σ n; let μz := laplacePiMeasure (0 : Fin m → ℝ) b
  let vσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin m → ℝ)
  let ξMap := fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ baggingMatrix B k *ᵥ wz.1 + Real.sqrt k • wz.2
  have hξ_meas : Measurable ξMap := measurable_pi_iff.mpr fun a ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply a).comp measurable_snd))
  have hw_mem : ∀ i, MemLp (fun w : Fin n → ℝ ↦ w i) 2 μw := fun i ↦
    ((measurePreserving_eval (fun _ ↦ gaussianReal 0 vσ) i).hasLaw).memLp (memLp_id_gaussianReal 2)
  have hw_mean : ∀ i, ∫ w : Fin n → ℝ, w i ∂μw = 0 := fun i ↦ by
    simpa [Function.comp_def] using ((measurePreserving_eval
      (fun _ ↦ gaussianReal 0 vσ) i).hasLaw).integral_eq.trans integral_id_gaussianReal
  have hw_cov : ∀ i j, ∫ w : Fin n → ℝ, w i * w j ∂μw = if i = j then σ ^ 2 else 0 := fun i j ↦ by
    split_ifs with hij
    · subst hij
      simpa [μw, dpGaussPi, Function.comp_def, vσ, sq] using (((measurePreserving_eval
        (fun _ ↦ gaussianReal 0 vσ) i).hasLaw).integral_comp (f := fun x : ℝ ↦ x ^ 2)
        (by fun_prop)).trans (TauCeti.Probability.integral_sq_gaussianReal 0 vσ)
    · rw [IndepFun.integral_fun_mul_eq_mul_integral ((iIndepFun_pi fun _ ↦
        measurable_id.aemeasurable).indepFun hij) (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable, hw_mean i, zero_mul]
  have hz_mem : ∀ a, MemLp (fun z : Fin m → ℝ ↦ z a) 2 μz :=
    fun a ↦ (memLp_and_integral_pow_four_laplace hb a).1.mono_exponent (by norm_num)
  have hz_mean : ∀ a, ∫ z : Fin m → ℝ, z a ∂μz = 0 := fun a ↦ by
    have hlaw : HasLaw (fun z : Fin m → ℝ ↦ z a) (TauCeti.Probability.laplaceMeasure 0 b) μz :=
      ⟨(measurable_pi_apply a).aemeasurable, laplacePiMeasure_map_eval hb 0 a⟩
    simpa [Function.comp_def] using
      hlaw.integral_eq.trans (TauCeti.Probability.integral_id_laplaceMeasure hb 0)
  have hz_cov : ∀ a a', ∫ z : Fin m → ℝ, z a * z a' ∂μz = if a = a' then 2 * b ^ 2 else 0 := by
    intro a a'; split_ifs with haa'
    · subst haa'; simpa [sq] using integral_sq_sub_laplacePiMeasure hb (0 : Fin m → ℝ) a
    · have _ : ∀ j : Fin m,
          IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure ((0 : Fin m → ℝ) j) b) :=
        fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
      rw [IndepFun.integral_fun_mul_eq_mul_integral ((iIndepFun_pi fun _ ↦
        measurable_id.aemeasurable).indepFun haa') (measurable_pi_apply a).aestronglyMeasurable
        (measurable_pi_apply a').aestronglyMeasurable, hz_mean a, zero_mul]
  let f₀ : Fin m → (Fin n → ℝ) → ℝ := fun a w ↦ (baggingMatrix B k *ᵥ w) a
  let g₀ : Fin m → (Fin m → ℝ) → ℝ := fun a z ↦ Real.sqrt (k : ℝ) * z a
  have hf₀_mean : ∀ a, ∫ w, f₀ a w ∂μw = 0 := fun a ↦ by
    simp_rw [f₀, Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ fun i _ ↦ ((hw_mem i).integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul, hw_mean, mul_zero, Finset.sum_const_zero]
  have hF : ∀ a, MemLp (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ f₀ a wz.1) 2 (μw.prod μz) :=
    fun a ↦ (memLp_finsetSum Finset.univ fun i _ ↦
      (hw_mem i).const_mul _).comp_measurePreserving measurePreserving_fst
  have hG : ∀ a, MemLp (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ g₀ a wz.2) 2 (μw.prod μz) :=
    fun a ↦ ((hz_mem a).const_mul _).comp_measurePreserving measurePreserving_snd
  have hξ_mean : ∀ a : Fin m, ∫ ξ, ξ a ∂μξ = 0 := fun a ↦ by
    rw [integral_map hξ_meas.aemeasurable (measurable_pi_apply a).aestronglyMeasurable]
    change ∫ wz, (f₀ a wz.1 + g₀ a wz.2) ∂(μw.prod μz) = 0
    rw [integral_add ((hF a).integrable one_le_two) ((hG a).integrable one_le_two),
      integral_fun_fst, integral_fun_snd, probReal_univ, one_smul, probReal_univ, one_smul,
      hf₀_mean a, show ∫ z, g₀ a z ∂μz = 0 by simp [g₀, integral_const_mul, hz_mean a], zero_add]
  have hξ_cov : ∀ a a' : Fin m,
      ∫ ξ, ξ a * ξ a' ∂μξ = if a = a' then σ ^ 2 + 2 * (k : ℝ) * b ^ 2 else 0 := fun a a' ↦ by
    rw [integral_map (f := fun ξ : Fin m → ℝ ↦ ξ a * ξ a') hξ_meas.aemeasurable
      ((measurable_pi_apply a).mul (measurable_pi_apply a')).aestronglyMeasurable]
    have iff_i : Integrable (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦
        f₀ a wz.1 * f₀ a' wz.1) (μw.prod μz) := (hF a).integrable_mul (hF a')
    have ifg_i : Integrable (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦
        f₀ a wz.1 * g₀ a' wz.2) (μw.prod μz) := (hF a).integrable_mul (hG a')
    have igf_i : Integrable (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦
        g₀ a wz.2 * f₀ a' wz.1) (μw.prod μz) := (hG a).integrable_mul (hF a')
    have igg_i : Integrable (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦
        g₀ a wz.2 * g₀ a' wz.2) (μw.prod μz) := (hG a).integrable_mul (hG a')
    change ∫ wz, ξMap wz a * ξMap wz a' ∂(μw.prod μz) = _
    rw [show (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ ξMap wz a * ξMap wz a') = fun wz ↦
        (f₀ a wz.1 * f₀ a' wz.1) + (f₀ a wz.1 * g₀ a' wz.2 +
          (g₀ a wz.2 * f₀ a' wz.1 + g₀ a wz.2 * g₀ a' wz.2)) from
      funext fun wz ↦ by simp only [ξMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₀, g₀]; ring]
    have i23 : Integrable (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦
        g₀ a wz.2 * f₀ a' wz.1 + g₀ a wz.2 * g₀ a' wz.2) (μw.prod μz) := igf_i.add igg_i
    have i123 : Integrable (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦
        f₀ a wz.1 * g₀ a' wz.2 + (g₀ a wz.2 * f₀ a' wz.1 + g₀ a wz.2 * g₀ a' wz.2))
        (μw.prod μz) := ifg_i.add i23
    rw [integral_add iff_i i123, integral_add ifg_i i23, integral_add igf_i igg_i]
    have hc1 : ∫ wz, f₀ a wz.1 * g₀ a' wz.2 ∂(μw.prod μz) = 0 := by
      rw [integral_prod_mul (f₀ a) (g₀ a'), hf₀_mean a, zero_mul]
    have hc2 : ∫ wz, g₀ a wz.2 * f₀ a' wz.1 ∂(μw.prod μz) = 0 := by
      rw [show (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ g₀ a wz.2 * f₀ a' wz.1) = fun wz ↦
          f₀ a' wz.1 * g₀ a wz.2 from funext fun _ ↦ mul_comm _ _,
        integral_prod_mul (f₀ a') (g₀ a), hf₀_mean a', zero_mul]
    have hff : ∫ wz, f₀ a wz.1 * f₀ a' wz.1 ∂(μw.prod μz) = if a = a' then σ ^ 2 else 0 := by
      rw [integral_fun_fst (fun w ↦ f₀ a w * f₀ a' w), probReal_univ, one_smul]
      have hij : ∀ i j, Integrable (fun w ↦
          (baggingMatrix B k a i * baggingMatrix B k a' j) * (w i * w j)) μw :=
        fun i j ↦ ((hw_mem i).integrable_mul (hw_mem j)).const_mul _
      rw [show (fun w : Fin n → ℝ ↦ f₀ a w * f₀ a' w) = fun w ↦
          ∑ i, ∑ j, (baggingMatrix B k a i * baggingMatrix B k a' j) * (w i * w j) from
        funext fun w ↦ by
          simp only [f₀, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            by ring,
        integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hij i j,
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_finsetSum Finset.univ fun j _ ↦ hij i j, Finset.sum_eq_single i (fun j _
            hji ↦ by rw [integral_const_mul, hw_cov i j, ite_eq_right_iff.mpr (fun h ↦
              absurd h.symm hji), mul_zero]) (fun h ↦ absurd (Finset.mem_univ i) h),
            integral_const_mul, hw_cov i i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)],
        ← Finset.sum_mul]
      have hSSt : ∑ i : Fin n, baggingMatrix B k a i * baggingMatrix B k a' i =
          if a = a' then (1 : ℝ) else 0 := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
          congrFun (congrFun (baggingMatrix_mul_transpose hB hk) a) a'
      rw [hSSt]; split_ifs <;> ring
    have hgg : ∫ wz, g₀ a wz.2 * g₀ a' wz.2 ∂(μw.prod μz) =
        if a = a' then 2 * (k : ℝ) * b ^ 2 else 0 := by
      rw [integral_fun_snd (fun z ↦ g₀ a z * g₀ a' z), probReal_univ, one_smul]
      rw [show (fun z : Fin m → ℝ ↦ g₀ a z * g₀ a' z) = fun z ↦ (k : ℝ) * (z a * z a') from
          funext fun z ↦ by dsimp only [g₀]; rw [show Real.sqrt (k : ℝ) * z a * (Real.sqrt (k : ℝ) *
            z a') = Real.sqrt (k : ℝ) ^ 2 * (z a * z a') by ring, Real.sq_sqrt (Nat.cast_nonneg k)],
        integral_const_mul, hz_cov a a']; split_ifs <;> ring
    rw [hff, hc1, hc2, hgg]; split_ifs <;> ring
  exact ⟨fun a ↦ (memLp_map_measure_iff (measurable_pi_apply a).aestronglyMeasurable
    hξ_meas.aemeasurable).mpr ((hF a).add (hG a)), hξ_mean,
    fun a a' haa' ↦ by simpa [haa'] using hξ_cov a a', fun a ↦ by simpa [sq] using hξ_cov a a⟩

/-- Exact bias-plus-variance decomposition for the untruncated privatized estimator
`dpInterpolatingEstimator` on Gaussian linear responses $y = X_0 \theta_0 + w$ with independent
Laplace noise $z \sim \mathrm{Laplace}(0, b)^m$ (`ICLR.tex:476-481`). -/
theorem conditionalRisk_untruncated_eq {m n d : ℕ} {B : Fin m → Finset (Fin n)} {k : ℕ}
    (ρ σ b : ℝ) (hB : IsBagPartition B k) (hk : 0 < k) (hb : 0 < b)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (hDet : IsUnit (X₀ᵀ * interpWeightMatrix B k ρ * X₀).det) :
    conditionalRisk
        (fun X (wz : (Fin n → ℝ) × (Fin m → ℝ)) ↦
          dpInterpolatingEstimator B k ρ X (bagMean B k (X *ᵥ θ₀.ofLp + wz.1) + wz.2))
        θ₀
        ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod
          (laplacePiMeasure (0 : Fin m → ℝ) b))
        X₀ =
      ‖WithLp.toLp 2 ((interpGainMatrix B k ρ X₀ * interpLambdaMatrix B k ρ * X₀) *ᵥ
          θ₀.ofLp)‖ ^ 2 +
        (σ ^ 2 + 2 * (k : ℝ) * b ^ 2) *
          ((interpGainMatrix B k ρ X₀ * (baggingMatrix B k)ᵀ)ᵀ *
            (interpGainMatrix B k ρ X₀ * (baggingMatrix B k)ᵀ)).trace := by
  let μwz := dpNoiseProd σ b n m; have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin m → ℝ)
  let S := baggingMatrix B k; let M := interpGainMatrix B k ρ X₀
  let Best := interpEstimatorMatrix B k ρ X₀
  let c₀ := Best *ᵥ (X₀ *ᵥ θ₀.ofLp); let A := M * Sᵀ
  let ξMap := fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ S *ᵥ wz.1 + Real.sqrt (k : ℝ) • wz.2
  let μξ := μwz.map ξMap; have _ : IsProbabilityMeasure μξ := inferInstance
  obtain ⟨hL2, hMean, hUncorr, hVar⟩ := combinedNoise_moments σ b hB hk hb
  have hξ_meas : Measurable ξMap := measurable_pi_iff.mpr fun a ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply a).comp measurable_snd))
  have hrew : ∀ wz, dpInterpolatingEstimator B k ρ X₀
      (bagMean B k (X₀ *ᵥ θ₀.ofLp + wz.1) + wz.2) = WithLp.toLp 2 (c₀ + A *ᵥ ξMap wz) := fun wz ↦ by
    have hsm : Real.sqrt (k : ℝ) • bagMean B k (X₀ *ᵥ θ₀.ofLp + wz.1) =
        S *ᵥ (X₀ *ᵥ θ₀.ofLp + wz.1) := by ext a; exact (baggingMatrix_mulVec_eq B hk _ a).symm
    apply WithLp.ofLp_injective 2; rw [ofLp_dpInterpolatingEstimator, smul_add, hsm]
    simp only [c₀, A, Best, M, S, interpEstimatorMatrix_def, ξMap]
    simp_rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel_nf
  have hcont_aff : Continuous (fun ξ : Fin m → ℝ ↦ WithLp.toLp 2 (c₀ + A *ᵥ ξ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun j ↦ continuous_const.add
        (continuous_finsetSum Finset.univ fun a _ ↦ continuous_const.mul (continuous_apply a)))
  have hrisk_eq : conditionalRisk (fun X (wz : (Fin n → ℝ) × (Fin m → ℝ)) ↦
      dpInterpolatingEstimator B k ρ X (bagMean B k (X *ᵥ θ₀.ofLp + wz.1) + wz.2)) θ₀ μwz X₀ =
      conditionalRisk (fun _ ξ ↦ WithLp.toLp 2 (c₀ + A *ᵥ ξ)) θ₀ μξ X₀ := by
    rw [conditionalRisk_def, conditionalRisk_def]; simp_rw [hrew]
    exact (integral_map hξ_meas.aemeasurable
      ((continuous_norm.comp (hcont_aff.sub continuous_const)).pow 2).aestronglyMeasurable).symm
  have hmem_aff : MemLp (fun ξ : Fin m → ℝ ↦ WithLp.toLp 2 (c₀ + A *ᵥ ξ)) 2 μξ :=
    memLp_toLp_of_coord fun j ↦
      (memLp_const _).add (memLp_finsetSum Finset.univ fun a _ ↦ (hL2 a).const_mul _)
  rw [hrisk_eq, conditionalRisk_eq_add_bias_var _ θ₀ μξ X₀ hmem_aff]
  have hmean_aff : conditionalMean (fun _ ξ ↦ WithLp.toLp 2 (c₀ + A *ᵥ ξ)) μξ X₀ =
      WithLp.toLp 2 c₀ := by
    rw [conditionalMean_def]
    simp_rw [show ∀ ξ : Fin m → ℝ, WithLp.toLp 2 (c₀ + A *ᵥ ξ) =
      WithLp.toLp 2 c₀ + WithLp.toLp 2 (A *ᵥ ξ) from fun _ ↦ by ext; simp]
    have hA_int : Integrable (fun ξ : Fin m → ℝ ↦ WithLp.toLp 2 (A *ᵥ ξ)) μξ :=
      (memLp_toLp_of_coord fun j ↦ memLp_finsetSum Finset.univ fun a _ ↦
        (hL2 a).const_mul _).integrable one_le_two
    have hA_zero : ∫ ξ : Fin m → ℝ, WithLp.toLp 2 (A *ᵥ ξ) ∂μξ = 0 := by
      rw [show (fun ξ ↦ WithLp.toLp 2 (A *ᵥ ξ)) = fun ξ ↦
          ∑ a : Fin m, ξ a • WithLp.toLp 2 (fun j ↦ A j a) from by
        ext ξ j; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm],
        integral_finsetSum Finset.univ fun a _ ↦ ((hL2 a).integrable one_le_two).smul_const _]
      exact Finset.sum_eq_zero fun a _ ↦ by rw [integral_smul_const, hMean a, zero_smul]
    rw [integral_add (integrable_const _) hA_int, integral_const, probReal_univ, one_smul,
      hA_zero, add_zero]
  have hbias_eq : conditionalBias (fun _ ξ ↦ WithLp.toLp 2 (c₀ + A *ᵥ ξ)) θ₀ μξ X₀ =
      ‖WithLp.toLp 2 ((M * interpLambdaMatrix B k ρ * X₀) *ᵥ θ₀.ofLp)‖ ^ 2 := by
    rw [conditionalBias_def, hmean_aff, norm_sub_rev]
    have hMEX : M * interpWeightMatrix B k ρ * X₀ = 1 := by
      dsimp only [M]; rw [interpGainMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc X₀ᵀ (interpWeightMatrix B k ρ) X₀, Matrix.nonsing_inv_mul _ hDet]
    have hsub : Best * X₀ - 1 = -(M * interpLambdaMatrix B k ρ * X₀) := by
      rw [show Best = M * Sᵀ * S from interpEstimatorMatrix_def B k ρ X₀, ← hMEX]
      calc M * Sᵀ * S * X₀ - M * interpWeightMatrix B k ρ * X₀
          = M * (Sᵀ * S - interpWeightMatrix B k ρ) * X₀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = -(M * interpLambdaMatrix B k ρ * X₀) := by
            rw [sub_interpWeightMatrix_eq_neg_interpLambdaMatrix, Matrix.mul_neg, Matrix.neg_mul]
    have hvec : WithLp.toLp 2 c₀ - θ₀ =
        -WithLp.toLp 2 ((M * interpLambdaMatrix B k ρ * X₀) *ᵥ θ₀.ofLp) := by
      apply WithLp.ofLp_injective 2; rw [WithLp.ofLp_sub, WithLp.ofLp_neg]; ext j
      change (c₀ - θ₀.ofLp) j = (-((M * interpLambdaMatrix B k ρ * X₀) *ᵥ θ₀.ofLp)) j
      rw [show c₀ - θ₀.ofLp = (Best * X₀ - 1) *ᵥ θ₀.ofLp by
        simp [c₀, Matrix.sub_mulVec, Matrix.mulVec_mulVec], hsub, Matrix.neg_mulVec]
    rw [hvec, norm_neg]
  rw [hbias_eq, conditionalVar_linear_map_eq_frobenius c₀ A (σ ^ 2 + 2 * (k : ℝ) * b ^ 2) μξ X₀
    hL2 hMean hUncorr hVar]

end GaussianTailsAndNoiseMoments

/-! ### 4. High-dimensional risk convergence for Theorem 4.3 (`\label{thm:DP}`) -/

section TheoremDPAsymptotics

private lemma norm_interpGainMatrix_transpose_baggingMatrix_mulVec_sq_le_of_rho_zero
    {m n d k : ℕ} (B : Fin m → Finset (Fin n)) (X : Matrix (Fin n) (Fin d) ℝ) {μ : ℝ}
    (hμ : 0 < μ) (hZ_pos : ((baggingMatrix B k * X)ᵀ * (baggingMatrix B k * X)).PosDef)
    (hZ_floor : ∀ v : Fin d → ℝ,
      μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((baggingMatrix B k * X)ᵀ * (baggingMatrix B k * X)) *ᵥ v)) :
    IsUnit (Xᵀ * interpWeightMatrix B k 0 * X).det ∧ ∀ u : Fin m → ℝ,
      ‖WithLp.toLp 2 ((interpGainMatrix B k 0 X * (baggingMatrix B k)ᵀ) *ᵥ u)‖ ^ 2 ≤
        μ⁻¹ * ‖WithLp.toLp 2 u‖ ^ 2 := by
  set Z := baggingMatrix B k * X
  have hgram : Xᵀ * interpWeightMatrix B k 0 * X = Zᵀ * Z := by
    simp [Z, interpWeightMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
  have hdet : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hZ_pos).ne'
  refine ⟨by rwa [hgram], fun u ↦ ?_⟩
  set z := (interpGainMatrix B k 0 X * (baggingMatrix B k)ᵀ) *ᵥ u
  have hMSt : interpGainMatrix B k 0 X * (baggingMatrix B k)ᵀ = (Zᵀ * Z)⁻¹ * Zᵀ := by
    rw [interpGainMatrix_def, hgram, Matrix.mul_assoc, ← Matrix.transpose_mul]
  have hnormal : (Zᵀ * Z) *ᵥ z = Zᵀ *ᵥ u := by
    simp only [z, hMSt, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul]
  have hadj : ∀ (v : Fin d → ℝ) (w : Fin m → ℝ), (Z *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Zᵀ *ᵥ w) := fun v w ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hZz : (Z *ᵥ z) ⬝ᵥ (Z *ᵥ z) = z ⬝ᵥ ((Zᵀ * Z) *ᵥ z) := by rw [hadj z _, Matrix.mulVec_mulVec]
  have hpyth : (Z *ᵥ z) ⬝ᵥ (Z *ᵥ z) ≤ u ⬝ᵥ u := by
    have hnn : 0 ≤ (u - Z *ᵥ z) ⬝ᵥ (u - Z *ᵥ z) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hdot : (Z *ᵥ z) ⬝ᵥ u = (Z *ᵥ z) ⬝ᵥ (Z *ᵥ z) := by rw [hadj z u, ← hnormal, ← hZz]
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm u (Z *ᵥ z), hdot] at hnn
    linarith
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [Real.norm_eq_abs, sq_abs, pow_two]
  exact (le_inv_mul_iff₀ hμ).mpr ((hZ_floor z).trans (hZz.symm.trans_le hpyth))

private lemma measurable_dp_linearResponse_coord {n d : ℕ}
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦ (p.1 *ᵥ θ₀.ofLp + p.2) i) :=
  (Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).mul_const _).add
    ((measurable_pi_apply i).comp measurable_snd)

private lemma tendstoInMeasure_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f₁ f₂ : ℕ → Ω → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop (fun _ ↦ c₁))
    (h₂ : TendstoInMeasure P f₂ atTop (fun _ ↦ c₂)) :
    TendstoInMeasure P (fun r ω ↦ f₁ r ω + f₂ r ω) atTop (fun _ ↦ c₁ + c₂) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at h₁ h₂ ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε)))
    (fun _ ↦ measureReal_nonneg) fun r ↦ (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_union_le _ _)
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω; by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have htri := abs_add_le (f₁ r ω - c₁) (f₂ r ω - c₂)
  rw [show f₁ r ω - c₁ + (f₂ r ω - c₂) = f₁ r ω + f₂ r ω - (c₁ + c₂) by ring] at htri; linarith

private lemma tendstoInMeasure_mul_const_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a : ℕ → ℝ} {c L : ℝ} {f : ℕ → Ω → ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hf : TendstoInMeasure P f atTop (fun _ ↦ L)) :
    TendstoInMeasure P (fun r ω ↦ a r * f r ω) atTop (fun _ ↦ c * L) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf ⊢; intro ε hε; set M : ℝ := |c| + 1
  have ha_bd : ∀ᶠ r in atTop, |a r| ≤ M := by
    filter_upwards [ha.eventually (Metric.ball_mem_nhds c one_pos)] with r hr
    rw [Real.dist_eq] at hr; linarith [abs_sub_abs_le_abs_sub (a r) c]
  have ha_diff : ∀ᶠ r in atTop, |a r - c| * |L| < ε / 2 :=
    ((by simpa [Real.norm_eq_abs] using (tendsto_sub_nhds_zero_iff.mpr ha).norm :
      Tendsto (fun r ↦ |a r - c|) atTop (𝓝 0)).mul_const |L|).eventually
      (gt_mem_nhds (by simpa using half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hf (ε / (2 * M)) (div_pos hε (by positivity)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [ha_bd, ha_diff] with r hbd hdiff; refine measureReal_mono fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have htri : |a r * f r ω - c * L| ≤ |a r| * |f r ω - L| + |a r - c| * |L| :=
    (show a r * f r ω - c * L = a r * (f r ω - L) + (a r - c) * L by ring) ▸
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have h2 := mul_le_mul_of_nonneg_right hbd (abs_nonneg (f r ω - L))
  exact (div_le_iff₀ (by positivity : 0 < 2 * M)).mpr (by linarith)

private lemma tendstoInMeasure_of_eqOn_goodEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : ℕ → Set Ω} (hG_lim : Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0))
    {f g : ℕ → Ω → ℝ} {L : ℝ} (hEq : ∀ᶠ r in atTop, ∀ ω ∈ G r, f r ω = g r ω)
    (hg : TendstoInMeasure P g atTop (fun _ ↦ L)) : TendstoInMeasure P f atTop (fun _ ↦ L) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hg ⊢; intro ε hε
  have hG_real : Tendsto (fun r ↦ P.real (G r)ᶜ) atTop (𝓝 0) := by
    simpa [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top P _)]
      using hG_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hg ε hε).add hG_real) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hEq] with r hr; refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_union_le _ _); by_cases hmem : ω ∈ G r
  · left; simpa [hr ω hmem] using hω
  · exact Or.inr hmem

private lemma tendsto_natCast_rpow_neg_atTop {n : ℕ → ℕ}
    (hn : Tendsto (fun r ↦ (n r : ℝ)) atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r ↦ (1 + Real.log (n r)) ^ 2 * Real.exp (-c * Real.log (n r))) atTop (𝓝 0) := by
  have ht := (Real.tendsto_log_atTop.comp hn).const_mul_atTop hc
  rw [show (fun r ↦ (1 + Real.log (n r)) ^ 2 * Real.exp (-c * Real.log (n r))) = fun r ↦
      Real.exp (-(c * Real.log (n r))) + (2 / c) * ((c * Real.log (n r)) ^ 1 *
        Real.exp (-(c * Real.log (n r)))) + (1 / c ^ 2) * ((c * Real.log (n r)) ^ 2 *
        Real.exp (-(c * Real.log (n r)))) from
    funext fun r ↦ by rw [neg_mul, pow_one]; field_simp [hc.ne']; ring]
  simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).add
    (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul _)).add
    (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).const_mul _)

private lemma mul_sum_sq_bagMean_le {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) (v : Fin n → ℝ) :
    (k : ℝ) * ∑ a : Fin m, (bagMean B k v a) ^ 2 ≤ ∑ i : Fin n, (v i) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hterm : ∀ a : Fin m, (k : ℝ) * (bagMean B k v a) ^ 2 ≤ ∑ i ∈ B a, (v i) ^ 2 := fun a ↦ by
    rw [bagMean_apply, mul_pow, inv_pow, ← mul_assoc]
    have hcs := sq_sum_le_card_mul_sum_sq (s := B a) (f := v); rw [hB.card_eq a] at hcs
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hk_pos.ne'])
  rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq
    (by rw [← Finset.sum_biUnion (fun _ _ _ _ h ↦ hB.pairwise_disjoint h), hB.biUnion_eq_univ])

private lemma memLp_sq_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g 4 μ) : MemLp (fun x ↦ (g x) ^ 2) 2 μ := by
  have h42 : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv, mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  simpa [Real.norm_eq_abs, Real.rpow_two, sq_abs, h42,
    show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num] using hg.norm_rpow_div 2

private lemma measurePreserving_prod_mk_fst {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν₁ : Measure β) (ν₂ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν₁] [IsProbabilityMeasure ν₂] :
    MeasurePreserving (fun p : α × (β × γ) ↦ (p.1, p.2.1)) (μ.prod (ν₁.prod ν₂)) (μ.prod ν₁) := by
  refine ⟨by fun_prop, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply (by fun_prop) (hs.prod ht),
    show (fun p : α × (β × γ) ↦ (p.1, p.2.1)) ⁻¹' (s ×ˢ t) = s ×ˢ (t ×ˢ Set.univ) from by
      ext; simp, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]

private lemma dp_scaled_sum_sq_bd {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    (c M : ℝ) (f : ι → α → ℝ) (hf : ∀ i, MemLp (f i) 4 μ) (hmom : ∀ i, ∫ x, (f i x) ^ 4 ∂μ = M) :
    MemLp (fun x ↦ c * ∑ i : ι, (f i x) ^ 2) 2 μ ∧
      ∫ x, (c * ∑ i : ι, (f i x) ^ 2) ^ 2 ∂μ ≤ c ^ 2 * (Fintype.card ι : ℝ) ^ 2 * M := by
  have hf_sq : MemLp (fun x ↦ ∑ i : ι, (f i x) ^ 2) 2 μ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ fun i _ ↦
      memLp_sq_of_memLp_four (hf i)
  have hint : ∀ i : ι, Integrable (fun x ↦ (f i x) ^ 4) μ := fun i ↦ by
    simp_rw [show ∀ y : ℝ, y ^ 4 = (y ^ 2) ^ 2 from fun y ↦ by ring]
    exact (memLp_sq_of_memLp_four (hf i)).integrable_sq
  have hsum : ∫ x, (∑ i : ι, (f i x) ^ 2) ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) ^ 2 * M := by
    refine ((integral_mono hf_sq.integrable_sq ((integrable_finsetSum Finset.univ fun i _ ↦
      hint i).const_mul (Fintype.card ι : ℝ)) fun x ↦ ?_).trans_eq
      (by rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint i])).trans_eq ?_
    · simp_rw [show ∀ i, (f i x) ^ 4 = ((f i x) ^ 2) ^ 2 from fun i ↦ by ring]
      exact sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ (f i x) ^ 2)
    · simp_rw [hmom, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine ⟨hf_sq.const_mul c, ?_⟩
  rw [show ∫ x, (c * ∑ i : ι, (f i x) ^ 2) ^ 2 ∂μ = c ^ 2 * ∫ x, (∑ i : ι, (f i x) ^ 2) ^ 2 ∂μ
    from by simp_rw [mul_pow, integral_const_mul]]
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg c)).trans_eq (by ring)

private lemma dp_goodEvent_mk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {θ₀ : ∀ r, EuclideanSpace ℝ (Fin (d r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hRegime : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ)) :
    ∃ (κ : ℝ) (Xm : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ) (G' : ℕ → Set Ω),
      0 < κ ∧ (∀ r, Measurable (Xm r)) ∧
        (∀ r, HasLaw (Xm r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) ∧
        Tendsto (fun r ↦ P (G' r)ᶜ) atTop (𝓝 0) ∧ Tendsto (fun r ↦ (n r : ℝ)) atTop atTop ∧
        ∀ r, ∀ ω ∈ G' r, X r ω = Xm r ω ∧
          IsUnit ((Xm r ω)ᵀ * interpWeightMatrix (B r) k ρ * Xm r ω).det ∧
          (∀ u : Fin (m r) → ℝ, ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (Xm r ω) *
              (baggingMatrix (B r) k)ᵀ) *ᵥ u)‖ ^ 2 ≤ (κ * (d r : ℝ))⁻¹ * ‖WithLp.toLp 2 u‖ ^ 2) ∧
          (∀ c : Fin (n r) → ℝ, ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (Xm r ω) *
              interpLambdaMatrix (B r) k ρ) *ᵥ c)‖ ^ 2 ≤
            (κ * (d r : ℝ))⁻¹ * ‖WithLp.toLp 2 c‖ ^ 2) := by
  obtain ⟨hk, hψ, hd_pos, -, hd_top, hrat, -⟩ :=
    (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hRegime
  have hfloor : ∃ (κ : ℝ) (G : ℕ → Set Ω), 0 < κ ∧ Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0) ∧
      ∀ r, ∀ ω ∈ G r, IsUnit ((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω).det ∧
        (∀ u : Fin (m r) → ℝ, ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (X r ω) *
            (baggingMatrix (B r) k)ᵀ) *ᵥ u)‖ ^ 2 ≤ (κ * (d r : ℝ))⁻¹ * ‖WithLp.toLp 2 u‖ ^ 2) ∧
        (∀ c : Fin (n r) → ℝ, ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (X r ω) *
            interpLambdaMatrix (B r) k ρ) *ᵥ c)‖ ^ 2 ≤
          (κ * (d r : ℝ))⁻¹ * ‖WithLp.toLp 2 c‖ ^ 2) := by
    rcases hρ_reg with ⟨hρ0, hρ1⟩ | ⟨rfl, hψk⟩
    · obtain ⟨c₀, G, hc₀, _, hG_lim, -, hG_on, -⟩ :=
        exists_wishart_quadratic_floor hd_pos hd_top hψ hrat hX
      refine ⟨ρ * c₀, G, mul_pos hρ0 hc₀, hG_lim, fun r ω hω ↦ ?_⟩
      have hc₀d : 0 < c₀ * (d r : ℝ) := mul_pos hc₀ (Nat.cast_pos.mpr (hd_pos r))
      have hfl := (hG_on r ω hω).2
      have hpd := posDef_quadWeight_of_quadFloor (hB r) hk hρ0 hρ1 hc₀d hfl
      refine ⟨isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hpd.1).ne', fun u ↦ ?_, fun c ↦ ?_⟩
      · simpa [mul_assoc] using norm_interpGainMatrix_transpose_baggingMatrix_mulVec_sq_le
          (hB r) hk hρ0 hρ1 hc₀d hfl u
      · have hinv : (c₀ * (d r : ℝ))⁻¹ ≤ ((ρ * c₀) * (d r : ℝ))⁻¹ := by
          rw [mul_assoc]; exact (inv_le_inv₀ hc₀d (mul_pos hρ0 hc₀d)).mpr
            (mul_le_of_le_one_left hc₀d.le hρ1)
        exact (norm_interpGainMatrix_interpLambdaMatrix_mulVec_sq_le
          (hB r) hk hρ0 hρ1 hc₀d hfl c).trans (mul_le_mul_of_nonneg_right hinv (sq_nonneg _))
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hm_rat : Tendsto (fun r ↦ (m r : ℝ) / (d r : ℝ)) atTop (𝓝 (ψ / (k : ℝ))) := by
        rw [show (fun r ↦ (m r : ℝ) / (d r : ℝ)) = fun r ↦ ((n r : ℝ) / (d r : ℝ)) / (k : ℝ)
          from funext fun r ↦ by
            have hnk : (n r : ℝ) = (m r : ℝ) * (k : ℝ) := by exact_mod_cast (hB r).sample_eq_mul
            rw [hnk]; field_simp [hk_pos.ne']]; exact hrat.div_const (k : ℝ)
      let Z : ∀ r, Ω → Matrix (Fin (m r)) (Fin (d r)) ℝ := fun r ω ↦ baggingMatrix (B r) k * X r ω
      have hZ : ∀ r, HasLaw (Z r) (TauCeti.Probability.stdGaussianMatrix (m r) (d r)) P :=
        fun r ↦ by
          have hQtQ : ((baggingMatrix (B r) k)ᵀ)ᵀ * (baggingMatrix (B r) k)ᵀ = 1 := by
            simpa using baggingMatrix_mul_transpose (hB r) hk
          simpa [Z] using hasLaw_mul_orthogonal_stdGaussianMatrix (hX r) hQtQ
      obtain ⟨c₀, G, hc₀, _, hG_lim, -, hG_on, -⟩ :=
        exists_wishart_quadratic_floor hd_pos hd_top ((one_lt_div hk_pos).mpr hψk) hm_rat hZ
      refine ⟨c₀, G, hc₀, hG_lim, fun r ω hω ↦ ?_⟩
      obtain ⟨hdet, hgain⟩ := norm_interpGainMatrix_transpose_baggingMatrix_mulVec_sq_le_of_rho_zero
        (B r) (X r ω) (mul_pos hc₀ (Nat.cast_pos.mpr (hd_pos r)))
        (hG_on r ω hω).1 (hG_on r ω hω).2
      refine ⟨hdet, hgain, fun c ↦ ?_⟩
      rw [interpLambdaMatrix_def, zero_smul, Matrix.mul_zero, Matrix.zero_mulVec]
      change ‖(0 : EuclideanSpace ℝ (Fin (d r)))‖ ^ 2 ≤ _
      rw [norm_zero, zero_pow two_ne_zero]; positivity
  obtain ⟨κ, G, hκ, hG_lim, hG_on⟩ := hfloor
  have hn_top : Tendsto (fun r ↦ (n r : ℝ)) atTop atTop := tendsto_atTop_mono' atTop (by
    filter_upwards [hrat.eventually (le_mem_nhds (a := 1) hψ)] with r hr
    exact (one_le_div (Nat.cast_pos.mpr (hd_pos r))).mp hr)
    (tendsto_natCast_atTop_atTop.comp hd_top)
  let Xm : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ := fun r ↦ (hX r).aemeasurable.mk (X r)
  let N : ∀ r, Set Ω := fun r ↦ toMeasurable P {ω | X r ω ≠ Xm r ω}
  let G' : ∀ r, Set Ω := fun r ↦ G r \ N r
  refine ⟨κ, Xm, G', hκ, fun r ↦ (hX r).aemeasurable.measurable_mk, fun r ↦
    ⟨(hX r).aemeasurable.measurable_mk.aemeasurable,
      (Measure.map_congr (hX r).aemeasurable.ae_eq_mk.symm).trans (hX r).map_eq⟩, ?_, hn_top,
    fun r ω hω ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_lim (fun _ ↦ bot_le)
      fun r ↦ ?_
    have hN0 : P (N r) = 0 :=
      (measure_toMeasurable _).trans (ae_iff.mp (hX r).aemeasurable.ae_eq_mk)
    exact (by simp [G', Set.sdiff_eq] : P (G' r)ᶜ = P ((G r)ᶜ ∪ N r)).trans_le
      ((measure_union_le _ _).trans_eq (by rw [hN0, add_zero]))
  · have hxeq : X r ω = Xm r ω := by_contra fun hne ↦ hω.2 (subset_toMeasurable P _ hne)
    obtain ⟨hdet, hgain, hlam⟩ := hG_on r ω hω.1; rw [hxeq] at hdet hgain hlam
    exact ⟨hxeq, hdet, hgain, hlam⟩

private lemma dp_pointwise_truncation_sum_le {m n d k : ℕ} {B : Fin m → Finset (Fin n)}
    (ρ c_g : ℝ) (hB : IsBagPartition B k) (hk : 0 < k) {C : ℝ} (hC : 0 ≤ C) (hc_g : 0 ≤ c_g)
    (X₀ : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (z : Fin m → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hgain : ∀ u : Fin m → ℝ,
      ‖WithLp.toLp 2 ((interpGainMatrix B k ρ X₀ * (baggingMatrix B k)ᵀ) *ᵥ u)‖ ^ 2 ≤
        c_g * ‖WithLp.toLp 2 u‖ ^ 2) :
    ‖dpInterpolatingEstimator B k ρ X₀ (clippedBagMean B k C y + z) - θ₀‖ ^ 2 +
        ‖dpInterpolatingEstimator B k ρ X₀ (bagMean B k y + z) - θ₀‖ ^ 2 ≤
      4 * ‖θ₀‖ ^ 2 + 4 * c_g * ((n : ℝ) * (dpTruncationLevel C n) ^ 2 +
        ∑ i, (y i) ^ 2 + 2 * (k : ℝ) * ∑ a, (z a) ^ 2) := by
  have hest : ∀ v : Fin m → ℝ, ‖dpInterpolatingEstimator B k ρ X₀ v - θ₀‖ ^ 2 ≤
      2 * ‖θ₀‖ ^ 2 + 2 * c_g * ((k : ℝ) * ∑ a : Fin m, (v a) ^ 2) := fun v ↦ by
    have htr := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (dpInterpolatingEstimator B k ρ X₀ v) θ₀) 2
    have h2 : ‖dpInterpolatingEstimator B k ρ X₀ v‖ ^ 2 ≤
        c_g * ((k : ℝ) * ∑ a : Fin m, (v a) ^ 2) := by
      rw [dpInterpolatingEstimator_def]; refine (hgain (Real.sqrt (k : ℝ) • v)).trans_eq ?_
      rw [PiLp.norm_sq_eq_of_L2]; simp_rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), ← Finset.mul_sum]
    nlinarith [sq_nonneg (‖dpInterpolatingEstimator B k ρ X₀ v‖ - ‖θ₀‖)]
  have hsum2 : ∀ u : Fin m → ℝ,
      ∑ a, (u a + z a) ^ 2 ≤ 2 * (∑ a, (u a) ^ 2 + ∑ a, (z a) ^ 2) := fun u ↦ by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ by nlinarith [sq_nonneg (u a - z a)]
  have hclip : (k : ℝ) * ∑ a, (clippedBagMean B k C y a) ^ 2 ≤
      (n : ℝ) * (dpTruncationLevel C n) ^ 2 := by
    rw [show clippedBagMean B k C y =
        bagMean B k (fun i ↦ clipResponse (dpTruncationLevel C n) (y i)) from
      funext (clippedBagMean_apply B k C y)]
    refine (mul_sum_sq_bagMean_le hB hk _).trans ((Finset.sum_le_sum
      (g := fun _ : Fin n ↦ (dpTruncationLevel C n) ^ 2) fun i _ ↦ ?_).trans_eq (by simp))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_clipResponse_le (dpTruncationLevel_nonneg hC n) (y i)) 2
  have hbag := mul_sum_sq_bagMean_le hB hk y
  have h1 := (hest (clippedBagMean B k C y + z)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hsum2 _) (Nat.cast_nonneg k)) (mul_nonneg zero_le_two hc_g)))
  have h2 := (hest (bagMean B k y + z)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hsum2 _) (Nat.cast_nonneg k)) (mul_nonneg zero_le_two hc_g)))
  nlinarith

private lemma tendstoInMeasure_of_abs_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g f : ℕ → Ω → ℝ} (hbd : ∀ᶠ r in atTop, ∀ ω, |g r ω| ≤ f r ω)
    (hf_int : ∀ᶠ r in atTop, Integrable (f r) P)
    (hf_lim : Tendsto (fun r ↦ ∫ ω, f r ω ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P g atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hf_lim.div_const ε) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hbd, hf_int] with r hr hint
  exact (le_div_iff₀' hε).mpr ((mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦
    (by simpa [sub_zero, Real.norm_eq_abs] using hω : ε ≤ |g r ω|).trans (hr ω)) hε.le).trans
    (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ (abs_nonneg _).trans (hr ω)) hint ε))

private noncomputable def dpTruncU {Ω : Type*} {d : ℕ} (n m k : ℕ) (κ C : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (Xm : Ω → Matrix (Fin n) (Fin d) ℝ)
    (q : Ω × ((Fin n → ℝ) × (Fin m → ℝ))) : ℝ :=
  4 * ‖θ₀‖ ^ 2 + 4 * (κ * (d : ℝ))⁻¹ * ((n : ℝ) * (dpTruncationLevel C n) ^ 2) +
    4 * (κ * (d : ℝ))⁻¹ * ∑ i : Fin n, ((Xm q.1 *ᵥ θ₀.ofLp) i + q.2.1 i) ^ 2 +
    8 * (κ * (d : ℝ))⁻¹ * (k : ℝ) * ∑ a : Fin m, (q.2.2 a) ^ 2

private lemma dp_truncDom_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m k : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d))
    {Xm : Ω → Matrix (Fin n) (Fin d) ℝ} (σ C b κ : ℝ) (hb : 0 < b)
    (hXm_meas : Measurable Xm) (hXm : HasLaw Xm (TauCeti.Probability.stdGaussianMatrix n d) P) :
    MemLp (dpTruncU n m k κ C θ₀ Xm) 2 (P.prod (dpNoiseProd σ b n m)) ∧
      (∀ ω, Integrable (fun wz ↦ dpTruncU n m k κ C θ₀ Xm (ω, wz)) (dpNoiseProd σ b n m)) ∧
      Measurable (dpTruncU n m k κ C θ₀ Xm) ∧
      ∫ q, (dpTruncU n m k κ C θ₀ Xm q) ^ 2 ∂(P.prod (dpNoiseProd σ b n m)) ≤
        3 * ((4 * ‖θ₀‖ ^ 2 + 4 * κ⁻¹ * ((n : ℝ) / (d : ℝ)) * (dpTruncationLevel C n) ^ 2) ^ 2 +
            48 * ((n : ℝ) / (d : ℝ) / κ) ^ 2 * (‖θ₀‖ ^ 2 + σ ^ 2) ^ 2 +
            1536 * ((m : ℝ) * (k : ℝ) / (d : ℝ) / κ) ^ 2 * b ^ 4) := by
  let μ := P.prod (dpNoiseProd σ b n m); let μw := dpGaussPi σ n
  let μz := laplacePiMeasure (0 : Fin m → ℝ) b
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin m → ℝ)
  have mp1 := measurePreserving_prod_mk_fst P μw μz
  have mp2 : MeasurePreserving (fun q : Ω × ((Fin n → ℝ) × (Fin m → ℝ)) ↦ q.2.2) μ μz :=
    measurePreserving_snd.comp measurePreserving_snd
  let c₁ : ℝ := 4 * (κ * (d : ℝ))⁻¹; let c₂ : ℝ := 8 * (κ * (d : ℝ))⁻¹ * (k : ℝ)
  let A₀ : ℝ := 4 * ‖θ₀‖ ^ 2 + c₁ * ((n : ℝ) * (dpTruncationLevel C n) ^ 2)
  let A₁ : Ω × ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ :=
    fun q ↦ c₁ * ∑ i : Fin n, ((Xm q.1 *ᵥ θ₀.ofLp) i + q.2.1 i) ^ 2
  let A₂ : Ω × ((Fin n → ℝ) × (Fin m → ℝ)) → ℝ := fun q ↦ c₂ * ∑ a : Fin m, (q.2.2 a) ^ 2
  obtain ⟨hA1_mem, hA1_bd⟩ := dp_scaled_sum_sq_bd (μ := μ) c₁ (3 * (‖θ₀‖ ^ 2 + σ ^ 2) ^ 2)
    (fun i q ↦ (Xm q.1 *ᵥ θ₀.ofLp) i + q.2.1 i)
    (fun i ↦ (memLp_and_integral_pow_four_linearResponse hXm θ₀ σ i).1.comp_measurePreserving mp1)
    fun i ↦ (mp1.hasLaw.integral_comp (((measurable_dp_linearResponse_coord θ₀ i).comp
      ((hXm_meas.comp measurable_fst).prodMk measurable_snd)).pow_const
        4).aestronglyMeasurable).trans (memLp_and_integral_pow_four_linearResponse hXm θ₀ σ i).2
  obtain ⟨hA2_mem, hA2_bd⟩ := dp_scaled_sum_sq_bd (μ := μ) c₂ (24 * b ^ 4)
    (fun (a : Fin m) (q : Ω × ((Fin n → ℝ) × (Fin m → ℝ))) ↦ q.2.2 a)
    (fun a ↦ (memLp_and_integral_pow_four_laplace hb a).1.comp_measurePreserving mp2)
    fun a ↦ (mp2.hasLaw.integral_comp (f := fun z : Fin m → ℝ ↦ (z a) ^ 4)
      ((continuous_apply a).pow 4).aestronglyMeasurable).trans
      (memLp_and_integral_pow_four_laplace hb a).2
  have hU_eq : dpTruncU n m k κ C θ₀ Xm = fun q ↦ A₀ + A₁ q + A₂ q := rfl
  refine ⟨by rw [hU_eq]; exact ((memLp_const A₀).add hA1_mem).add hA2_mem, fun ω ↦ by
    change Integrable (fun wz : (Fin n → ℝ) × (Fin m → ℝ) ↦ A₀ + c₁ * ∑ i : Fin n,
      ((Xm ω *ᵥ θ₀.ofLp) i + wz.1 i) ^ 2 + c₂ * ∑ a : Fin m, (wz.2 a) ^ 2) (dpNoiseProd σ b n m)
    exact ((integrable_const A₀).add ((integrable_finsetSum Finset.univ fun i _ ↦
      ((memLp_const _).add ((((measurePreserving_eval (fun _ ↦ gaussianReal 0 _) i).hasLaw).comp
        measurePreserving_fst.hasLaw).memLp (memLp_id_gaussianReal 2))).integrable_sq).const_mul
      c₁)).add ((integrable_finsetSum Finset.univ fun a _ ↦ (((memLp_and_integral_pow_four_laplace
        hb a).1.mono_exponent (by norm_num)).comp_measurePreserving
        measurePreserving_snd).integrable_sq).const_mul c₂), by
    change Measurable fun q : Ω × ((Fin n → ℝ) × (Fin m → ℝ)) ↦ A₀ + c₁ * ∑ i : Fin n,
      ((Xm q.1 *ᵥ θ₀.ofLp) i + q.2.1 i) ^ 2 + c₂ * ∑ a : Fin m, (q.2.2 a) ^ 2
    exact (measurable_const.add ((Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_dp_linearResponse_coord θ₀ i).comp ((hXm_meas.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).pow_const 2).const_mul c₁)).add
      ((Finset.measurable_sum Finset.univ fun a _ ↦ ((measurable_pi_apply a).comp
        (measurable_snd.comp measurable_snd)).pow_const 2).const_mul c₂), ?_⟩
  have hint12 : Integrable (fun q ↦ A₀ ^ 2 + (A₁ q) ^ 2) μ :=
    (integrable_const _).add hA1_mem.integrable_sq
  have hU_mono : ∫ q, (dpTruncU n m k κ C θ₀ Xm q) ^ 2 ∂μ ≤
      3 * (A₀ ^ 2 + ∫ q, (A₁ q) ^ 2 ∂μ + ∫ q, (A₂ q) ^ 2 ∂μ) := by
    simp_rw [hU_eq]
    have hadd1 : ∫ q, ((A₀ ^ 2 + (A₁ q) ^ 2) + (A₂ q) ^ 2) ∂μ =
        ∫ q, (A₀ ^ 2 + (A₁ q) ^ 2) ∂μ + ∫ q, (A₂ q) ^ 2 ∂μ :=
      integral_add (f := fun q ↦ A₀ ^ 2 + (A₁ q) ^ 2) (g := fun q ↦ (A₂ q) ^ 2)
        hint12 hA2_mem.integrable_sq
    have hadd2 : ∫ q, (A₀ ^ 2 + (A₁ q) ^ 2) ∂μ = A₀ ^ 2 + ∫ q, (A₁ q) ^ 2 ∂μ := by
      rw [integral_add (f := fun _ ↦ A₀ ^ 2) (g := fun q ↦ (A₁ q) ^ 2) (integrable_const _)
        hA1_mem.integrable_sq, integral_const, probReal_univ, one_smul]
    refine (integral_mono ((memLp_const A₀).add hA1_mem |>.add hA2_mem).integrable_sq
      ((hint12.add hA2_mem.integrable_sq).const_mul 3) fun q ↦ ?_).trans_eq ?_
    · exact show (A₀ + A₁ q + A₂ q) ^ 2 ≤ 3 * (A₀ ^ 2 + (A₁ q) ^ 2 + (A₂ q) ^ 2) by
        nlinarith [sq_nonneg (A₀ - A₁ q), sq_nonneg (A₁ q - A₂ q), sq_nonneg (A₂ q - A₀)]
    · rw [← hadd2, ← hadd1,
        ← integral_const_mul (μ := μ) 3 (fun q ↦ (A₀ ^ 2 + (A₁ q) ^ 2) + (A₂ q) ^ 2)]; rfl
  refine hU_mono.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hA1_eq : c₁ ^ 2 * (Fintype.card (Fin n) : ℝ) ^ 2 * (3 * (‖θ₀‖ ^ 2 + σ ^ 2) ^ 2) =
      48 * ((n : ℝ) / (d : ℝ) / κ) ^ 2 * (‖θ₀‖ ^ 2 + σ ^ 2) ^ 2 := by
    simp only [c₁, Fintype.card_fin, mul_inv, div_eq_mul_inv]; ring
  have hA2_eq : c₂ ^ 2 * (Fintype.card (Fin m) : ℝ) ^ 2 * (24 * b ^ 4) =
      1536 * ((m : ℝ) * (k : ℝ) / (d : ℝ) / κ) ^ 2 * b ^ 4 := by
    simp only [c₂, Fintype.card_fin, mul_inv, div_eq_mul_inv]; ring
  rw [show A₀ = 4 * ‖θ₀‖ ^ 2 + 4 * κ⁻¹ * ((n : ℝ) / (d : ℝ)) * (dpTruncationLevel C n) ^ 2 by
    dsimp only [A₀, c₁]; rw [mul_inv, div_eq_mul_inv]; ring]
  exact add_le_add (add_le_add le_rfl (hA1_bd.trans_eq hA1_eq)) (hA2_bd.trans_eq hA2_eq)

private lemma dp_truncation_step_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m k : ℕ} {B : Fin m → Finset (Fin n)}
    (θ₀ : EuclideanSpace ℝ (Fin d)) {Xm : Ω → Matrix (Fin n) (Fin d) ℝ} {G' : Set Ω}
    {ρ σ C b κ c_exp K_U : ℝ} (hB : IsBagPartition B k) (hk : 0 < k) (hn : 1 < n)
    (hlog1 : 1 ≤ Real.log n) (hC : 0 ≤ C) (hb : 0 < b) (hκ : 0 < κ) (hK_U : 0 ≤ K_U)
    (hc_r : c_exp ≤ C ^ 2 / (2 * (‖θ₀‖ ^ 2 + σ ^ 2)) - 1)
    (hXm_meas : Measurable Xm) (hXm : HasLaw Xm (TauCeti.Probability.stdGaussianMatrix n d) P)
    (hG'_on : ∀ ω ∈ G', ∀ u : Fin m → ℝ,
      ‖WithLp.toLp 2 ((interpGainMatrix B k ρ (Xm ω) * (baggingMatrix B k)ᵀ) *ᵥ u)‖ ^ 2 ≤
        (κ * (d : ℝ))⁻¹ * ‖WithLp.toLp 2 u‖ ^ 2)
    (hU_le : 3 * ((4 * ‖θ₀‖ ^ 2 + 4 * κ⁻¹ * ((n : ℝ) / (d : ℝ)) *
          (dpTruncationLevel C n) ^ 2) ^ 2 +
        48 * ((n : ℝ) / (d : ℝ) / κ) ^ 2 * (‖θ₀‖ ^ 2 + σ ^ 2) ^ 2 +
        1536 * ((m : ℝ) * (k : ℝ) / (d : ℝ) / κ) ^ 2 * b ^ 4) ≤ K_U)
    (hv_pos : 0 < ‖θ₀‖ ^ 2 + σ ^ 2) :
    ∃ f : Ω → ℝ, (∀ ω, |(G'.indicator (fun ω ↦ dpClippedRisk B k ρ σ C b θ₀ (Xm ω) -
        dpUntruncatedRisk B k ρ σ b θ₀ (Xm ω)) ω / Real.log n)| ≤ f ω) ∧
      Integrable f P ∧ (∫ ω, f ω ∂P) ^ 2 ≤ K_U * Real.exp (-c_exp * Real.log n) := by
  let μw := dpGaussPi σ n; let μz := laplacePiMeasure (0 : Fin m → ℝ) b
  let μwz := dpNoiseProd σ b n m; let L := dpTruncationLevel C n
  let E_bad_w : Set (Ω × (Fin n → ℝ)) := {p | ∃ i : Fin n, L < |(Xm p.1 *ᵥ θ₀.ofLp + p.2) i|}
  let E_bad := (fun q : Ω × ((Fin n → ℝ) × (Fin m → ℝ)) ↦ (q.1, q.2.1)) ⁻¹' E_bad_w
  let H := fun q ↦ dpTruncU n m k κ C θ₀ Xm q * E_bad.indicator (fun _ ↦ (1 : ℝ)) q
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin m → ℝ)
  have hlog_pos : 0 < Real.log n := by linarith
  have mp1 := measurePreserving_prod_mk_fst P μw μz
  obtain ⟨hU_mem, hUω_int, hUm, hU_sq_raw⟩ := dp_truncDom_sq_integral_le θ₀ σ C b κ hb hXm_meas hXm
  have hEw_meas : MeasurableSet E_bad_w := by
    rw [show E_bad_w = ⋃ i : Fin n, {p | L < |(Xm p.1 *ᵥ θ₀.ofLp + p.2) i|} from by
      ext; simp [E_bad_w]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_Ioi.preimage (continuous_abs.measurable.comp
      ((measurable_dp_linearResponse_coord θ₀ i).comp ((hXm_meas.comp measurable_fst).prodMk
        measurable_snd)))
  have hE_meas : MeasurableSet E_bad := hEw_meas.preimage mp1.measurable
  have hind_mem : MemLp (E_bad.indicator (fun _ ↦ (1 : ℝ))) 2 (P.prod μwz) :=
    (memLp_const (1 : ℝ)).indicator hE_meas.nullMeasurableSet
  have hH_int : Integrable H (P.prod μwz) := hU_mem.integrable_mul hind_mem
  have hU_nn : ∀ q, 0 ≤ dpTruncU n m k κ C θ₀ Xm q := fun q ↦
    add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hH_nn : ∀ q, 0 ≤ H q := fun q ↦
    mul_nonneg (hU_nn q) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hHω_int : ∀ ω, Integrable (fun wz ↦ H (ω, wz)) μwz := fun ω ↦
    (hUω_int ω).mono' ((hUm.mul (measurable_const.indicator hE_meas)).comp
      measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun wz ↦ by
        rw [Real.norm_of_nonneg (hH_nn (ω, wz))]
        exact mul_le_of_le_one_right (hU_nn (ω, wz))
          (Set.indicator_le_self' (fun _ _ ↦ by norm_num) _))
  let f : Ω → ℝ := fun ω ↦ (∫ wz, H (ω, wz) ∂μwz) / Real.log n
  refine ⟨f, fun ω ↦ ?_, hH_int.integral_prod_left.div_const _, ?_⟩
  · by_cases hmem : ω ∈ G'
    · simp only [Set.indicator_of_mem hmem, f, abs_div, abs_of_pos hlog_pos]
      refine div_le_div_of_nonneg_right ?_ hlog_pos.le
      have hint_c : Integrable (fun wz ↦ ‖dpInterpolatingEstimator B k ρ (Xm ω)
          (clippedBagMean B k C (Xm ω *ᵥ θ₀.ofLp + wz.1) + wz.2) - θ₀‖ ^ 2) μwz := by
        simpa [μwz] using ((memLp_est_dpNoise B k ρ σ C b hb θ₀ (Xm ω)).sub
          (memLp_const θ₀)).integrable_norm_pow (by norm_num)
      have hint_n : Integrable (fun wz ↦ ‖dpInterpolatingEstimator B k ρ (Xm ω)
          (bagMean B k (Xm ω *ᵥ θ₀.ofLp + wz.1) + wz.2) - θ₀‖ ^ 2) μwz := by
        simpa [μwz] using ((memLp_estNT_dpNoise B k ρ σ b hb θ₀ (Xm ω)).sub
          (memLp_const θ₀)).integrable_norm_pow (by norm_num)
      dsimp only [dpClippedRisk, dpUntruncatedRisk]
      rw [conditionalRisk_def, conditionalRisk_def, ← integral_sub hint_c hint_n]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (hint_c.sub hint_n).norm
        (hHω_int ω)
        fun wz ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.sub_apply]
      by_cases hbad : (ω, wz) ∈ E_bad
      · have hsum_bd := (dp_pointwise_truncation_sum_le ρ (κ * (d : ℝ))⁻¹ hB hk hC (by positivity)
          (Xm ω) (Xm ω *ᵥ θ₀.ofLp + wz.1) wz.2 θ₀ (hG'_on ω hmem)).trans_eq
          (by simp [dpTruncU]; ring : _ = dpTruncU n m k κ C θ₀ Xm (ω, wz))
        exact ((abs_sub_le_iff.mpr ⟨by linarith [sq_nonneg (‖dpInterpolatingEstimator B k ρ
          (Xm ω) (bagMean B k (Xm ω *ᵥ θ₀.ofLp + wz.1) + wz.2) - θ₀‖)],
          by linarith [sq_nonneg (‖dpInterpolatingEstimator B k ρ (Xm ω) (clippedBagMean B k C
            (Xm ω *ᵥ θ₀.ofLp + wz.1) + wz.2) - θ₀‖)]⟩).trans hsum_bd).trans_eq
          (by simp [H, Set.indicator_of_mem hbad])
      · have hclip_eq : clippedBagMean B k C (Xm ω *ᵥ θ₀.ofLp + wz.1) =
            bagMean B k (Xm ω *ᵥ θ₀.ofLp + wz.1) := by
          ext a; simp only [clippedBagMean_apply, bagMean_apply]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ clipResponse_eq_self ?_
          by_contra hlt; push Not at hlt; exact hbad ⟨i, hlt⟩
        rw [hclip_eq, sub_self, abs_zero]; exact hH_nn (ω, wz)
    · simp only [Set.indicator_of_notMem hmem, zero_div, abs_zero, f]
      exact div_nonneg (integral_nonneg fun wz ↦ hH_nn (ω, wz)) hlog_pos.le
  · rw [show (∫ ω, f ω ∂P) = (∫ q, H q ∂(P.prod μwz)) / Real.log n by
      simp only [f, integral_div, integral_prod _ hH_int], div_pow]
    refine (div_le_self (sq_nonneg _) (by nlinarith)).trans ?_
    have hbad_meas : (P.prod μwz).real E_bad ≤ Real.exp (-c_exp * Real.log n) := by
      have hm1 : (P.prod μwz).real E_bad = (P.prod μw).real E_bad_w := by
        rw [measureReal_def, measureReal_def]
        exact congrArg ENNReal.toReal (mp1.measure_preimage hEw_meas.nullMeasurableSet)
      refine (hm1.trans_le (noTruncCompl_measureReal_le hXm θ₀ hv_pos
        (dpTruncationLevel_nonneg hC n))).trans ?_
      nth_rw 1 [show (n : ℝ) = Real.exp (Real.log n) from
        (Real.exp_log (by exact_mod_cast (zero_lt_one.trans hn))).symm]
      rw [show L ^ 2 = C ^ 2 * Real.log n by
          dsimp only [L]; rw [dpTruncationLevel_apply, mul_pow, Real.sq_sqrt hlog_pos.le],
        ← Real.exp_add, show Real.log n + -(C ^ 2 * Real.log n) / (2 * (‖θ₀‖ ^ 2 + σ ^ 2)) =
          -((C ^ 2 / (2 * (‖θ₀‖ ^ 2 + σ ^ 2)) - 1) * Real.log n) by ring]
      exact Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right
        hc_r hlog_pos.le))
    have hind_sq : ∫ q, (E_bad.indicator (fun _ ↦ (1 : ℝ)) q) ^ 2 ∂(P.prod μwz) ≤
        Real.exp (-c_exp * Real.log n) := by
      rw [show (fun q ↦ (E_bad.indicator (fun _ ↦ (1 : ℝ)) q) ^ 2) =
          E_bad.indicator (fun _ ↦ (1 : ℝ)) from by ext q; by_cases hq : q ∈ E_bad <;> simp [hq],
        integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]; exact hbad_meas
    exact (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hU_mem hind_mem).trans
      (mul_le_mul (hU_sq_raw.trans hU_le) hind_sq (integral_nonneg fun _ ↦ sq_nonneg _) hK_U)

private lemma tendstoInMeasure_dp_truncation_diff_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ C ε s_b : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {θ₀ : ∀ r, EuclideanSpace ℝ (Fin (d r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hRegime : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ))
    (hC : 0 < C) (hC2 : 2 * (1 + σ ^ 2) < C ^ 2) (hε : 0 < ε) (hs_b : 0 < s_b) :
    TendstoInMeasure P (fun r ω ↦ (dpClippedRisk (B r) k ρ σ C
        (s_b * dpLaplaceScale C (n r) k ε) (θ₀ r) (X r ω) - dpUntruncatedRisk (B r) k ρ σ
        (s_b * dpLaplaceScale C (n r) k ε) (θ₀ r) (X r ω)) / Real.log (n r))
      atTop (fun _ ↦ 0) := by
  obtain ⟨hk, hψ, -, -, -, hrat, hθ_lim⟩ :=
    (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hRegime
  obtain ⟨κ, Xm, G', hκ, hXm_meas, hXm, hG'_lim, hn_top, hG'_on⟩ :=
    dp_goodEvent_mk hRegime hB hX hρ_reg
  let c_exp : ℝ := (C ^ 2 / (2 * (1 + σ ^ 2)) - 1) / 2
  have hc_lt1 : 1 < C ^ 2 / (2 * (1 + σ ^ 2)) := (one_lt_div (by positivity)).mpr hC2
  have hc_exp : 0 < c_exp := by dsimp only [c_exp]; linarith
  have hψ_nn : 0 ≤ ψ + 1 := by linarith
  let K_U : ℝ := 3 * ((16 + 4 * κ⁻¹ * (ψ + 1) * C ^ 2) ^ 2 +
    48 * ((ψ + 1) / κ) ^ 2 * (4 + σ ^ 2) ^ 2 +
    1536 * ((ψ + 1) / κ) ^ 2 * (s_b ^ 4 * C ^ 4 / ((k : ℝ) ^ 4 * ε ^ 4)))
  have hK_U : 0 ≤ K_U := by positivity
  let g_good : ℕ → Ω → ℝ := fun r ω ↦ (G' r).indicator (fun ω ↦
    dpClippedRisk (B r) k ρ σ C (s_b * dpLaplaceScale C (n r) k ε) (θ₀ r) (Xm r ω) -
      dpUntruncatedRisk (B r) k ρ σ (s_b * dpLaplaceScale C (n r) k ε) (θ₀ r) (Xm r ω))
    ω / Real.log (n r)
  have hθ_ball : ∀ᶠ r in atTop, 1 / 2 ≤ ‖θ₀ r‖ ∧ ‖θ₀ r‖ ≤ 2 := by
    filter_upwards
      [hθ_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with r hr
    change dist ‖θ₀ r‖ 1 < 1 / 2 at hr; rw [Real.dist_eq, abs_lt] at hr
    exact ⟨by linarith, by linarith⟩
  have hc_ev : ∀ᶠ r in atTop, c_exp ≤ C ^ 2 / (2 * (‖θ₀ r‖ ^ 2 + σ ^ 2)) - 1 :=
    ((tendsto_const_nhds.div (((hθ_lim.pow 2).add_const _).const_mul 2)
      (by positivity)).sub_const 1).eventually (le_mem_nhds (by dsimp only [c_exp]; linarith))
  have hMain : ∀ᶠ r in atTop, ∃ f : Ω → ℝ, (∀ ω, |g_good r ω| ≤ f ω) ∧ Integrable f P ∧
      (∫ ω, f ω ∂P) ^ 2 ≤ K_U * (1 + Real.log (n r)) ^ 2 * Real.exp (-c_exp * Real.log (n r)) := by
    filter_upwards [hθ_ball, hrat.eventually (ge_mem_nhds (by linarith : ψ < ψ + 1)), hc_ev,
      (Real.tendsto_log_atTop.comp hn_top).eventually (eventually_ge_atTop 1),
      hn_top.eventually (eventually_gt_atTop 1)] with r ⟨hθ_lo, hθ_hi⟩ hrat_r hc_r hlog1 hn1r
    dsimp only [Function.comp_def] at hlog1
    have hn1 : 1 < n r := Nat.one_lt_cast.mp hn1r
    have hb := mul_pos hs_b (dpLaplaceScale_pos hC hn1 hk hε)
    have hlog_pos : 0 < Real.log (n r) := by linarith
    have h1log : 1 ≤ 1 + Real.log (n r) := by linarith
    have hlog_le : Real.log (n r) ≤ 1 + Real.log (n r) := by linarith
    have hθ2 : ‖θ₀ r‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (θ₀ r)]
    have hU_le : 3 * ((4 * ‖θ₀ r‖ ^ 2 + 4 * κ⁻¹ * ((n r : ℝ) / (d r : ℝ)) *
          (dpTruncationLevel C (n r)) ^ 2) ^ 2 +
        48 * ((n r : ℝ) / (d r : ℝ) / κ) ^ 2 * (‖θ₀ r‖ ^ 2 + σ ^ 2) ^ 2 +
        1536 * ((m r : ℝ) * (k : ℝ) / (d r : ℝ) / κ) ^ 2 *
          (s_b * dpLaplaceScale C (n r) k ε) ^ 4) ≤ K_U * (1 + Real.log (n r)) ^ 2 := by
      have h0 : (4 * ‖θ₀ r‖ ^ 2 + 4 * κ⁻¹ * ((n r : ℝ) / (d r : ℝ)) *
            (dpTruncationLevel C (n r)) ^ 2) ^ 2 ≤
          (16 + 4 * κ⁻¹ * (ψ + 1) * C ^ 2) ^ 2 * (1 + Real.log (n r)) ^ 2 := by
        have hlin : 4 * ‖θ₀ r‖ ^ 2 + 4 * κ⁻¹ * ((n r : ℝ) / (d r : ℝ)) *
              (dpTruncationLevel C (n r)) ^ 2 ≤
            (16 + 4 * κ⁻¹ * (ψ + 1) * C ^ 2) * (1 + Real.log (n r)) := by
          rw [dpTruncationLevel_apply, mul_pow, Real.sq_sqrt hlog_pos.le,
            show 4 * κ⁻¹ * ((n r : ℝ) / (d r : ℝ)) * (C ^ 2 * Real.log (n r)) =
              4 * κ⁻¹ * ((n r : ℝ) / (d r : ℝ)) * C ^ 2 * Real.log (n r) by ring, add_mul]
          exact add_le_add (by nlinarith) (by gcongr)
        exact (pow_le_pow_left₀ (by positivity) hlin 2).trans_eq (by ring)
      have h1 : 48 * ((n r : ℝ) / (d r : ℝ) / κ) ^ 2 * (‖θ₀ r‖ ^ 2 + σ ^ 2) ^ 2 ≤
          48 * ((ψ + 1) / κ) ^ 2 * (4 + σ ^ 2) ^ 2 * (1 + Real.log (n r)) ^ 2 :=
        (by rw [one_pow, mul_one]; gcongr :
          48 * ((n r : ℝ) / (d r : ℝ) / κ) ^ 2 * (‖θ₀ r‖ ^ 2 + σ ^ 2) ^ 2 ≤
            48 * ((ψ + 1) / κ) ^ 2 * (4 + σ ^ 2) ^ 2 * 1 ^ 2).trans (by gcongr)
      have h2 : 1536 * ((m r : ℝ) * (k : ℝ) / (d r : ℝ) / κ) ^ 2 *
            (s_b * dpLaplaceScale C (n r) k ε) ^ 4 ≤
          1536 * ((ψ + 1) / κ) ^ 2 * (s_b ^ 4 * C ^ 4 / ((k : ℝ) ^ 4 * ε ^ 4)) *
            (1 + Real.log (n r)) ^ 2 := by
        have hnk : (m r : ℝ) * (k : ℝ) = (n r : ℝ) := by exact_mod_cast (hB r).sample_eq_mul.symm
        have hbsq : (s_b * dpLaplaceScale C (n r) k ε) ^ 4 =
            s_b ^ 4 * C ^ 4 / ((k : ℝ) ^ 4 * ε ^ 4) * (Real.log (n r)) ^ 2 := by
          rw [dpLaplaceScale_apply, dpTruncationLevel_apply, mul_pow, div_pow, mul_pow, mul_pow,
            show Real.sqrt (Real.log (n r)) ^ 4 = (Real.sqrt (Real.log (n r)) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hlog_pos.le]; ring
        rw [hnk, hbsq, ← mul_assoc]; gcongr
      exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0 h1) h2) (by norm_num)).trans_eq
        (by dsimp only [K_U]; ring)
    exact dp_truncation_step_bound (θ₀ r) (hB r) hk hn1 hlog1 hC.le hb hκ
      (mul_nonneg hK_U (sq_nonneg _)) hc_r (hXm_meas r) (hXm r)
      (fun ω hω ↦ (hG'_on r ω hω).2.2.1) hU_le (by positivity)
  classical
  let f_dom : ℕ → Ω → ℝ := fun r ↦
    if hr : ∃ f : Ω → ℝ, (∀ ω, |g_good r ω| ≤ f ω) ∧ Integrable f P ∧
      (∫ ω, f ω ∂P) ^ 2 ≤ K_U * (1 + Real.log (n r)) ^ 2 * Real.exp (-c_exp * Real.log (n r))
    then hr.choose else 0
  have hf_ev : ∀ᶠ r in atTop, (∀ ω, |g_good r ω| ≤ f_dom r ω) ∧ Integrable (f_dom r) P ∧
      (∫ ω, f_dom r ω ∂P) ^ 2 ≤
        K_U * (1 + Real.log (n r)) ^ 2 * Real.exp (-c_exp * Real.log (n r)) :=
    hMain.mono fun r hr ↦ by dsimp only [f_dom]; split_ifs; exact hr.choose_spec
  have hg_lim : TendstoInMeasure P g_good atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_of_abs_le_integral (hf_ev.mono fun _ h ↦ h.1)
      (hf_ev.mono fun _ h ↦ h.2.1) ?_
    have hsq_lim : Tendsto (fun r ↦ (∫ ω, f_dom r ω ∂P) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [mul_assoc] using (tendsto_natCast_rpow_neg_atTop hn_top hc_exp).const_mul K_U)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (hf_ev.mono fun _ h ↦ h.2.2)
    refine (by simpa using hsq_lim.sqrt :
      Tendsto (fun r ↦ Real.sqrt ((∫ ω, f_dom r ω ∂P) ^ 2)) atTop (𝓝 0)).congr' ?_
    filter_upwards [hf_ev] with r ⟨hbd_r, _, _⟩
    exact Real.sqrt_sq (integral_nonneg fun ω ↦ (abs_nonneg (g_good r ω)).trans (hbd_r ω))
  refine tendstoInMeasure_of_eqOn_goodEvent hG'_lim ?_ hg_lim
  filter_upwards with r ω hω; simp only [g_good, Set.indicator_of_mem hω, (hG'_on r ω hω).1]

private lemma tendstoInMeasure_dp_bias_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {θ₀ : ∀ r, EuclideanSpace ℝ (Fin (d r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hRegime : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ)) :
    TendstoInMeasure P
      (fun r ω ↦ ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (X r ω) *
          interpLambdaMatrix (B r) k ρ * X r ω) *ᵥ (θ₀ r).ofLp)‖ ^ 2 / Real.log (n r))
      atTop (fun _ ↦ 0) := by
  obtain ⟨_, -, hd_pos, -, -, hrat, hθ_lim⟩ :=
    (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hRegime
  obtain ⟨κ, Xm, G', hκ, _, hXm, hG'_lim, hn_top, hG'_on⟩ := dp_goodEvent_mk hRegime hB hX hρ_reg
  let g_good : ℕ → Ω → ℝ := fun r ω ↦ (G' r).indicator (fun ω ↦ ‖WithLp.toLp 2
    ((interpGainMatrix (B r) k ρ (Xm r ω) * interpLambdaMatrix (B r) k ρ * Xm r ω) *ᵥ
      (θ₀ r).ofLp)‖ ^ 2) ω / Real.log (n r)
  let f_dom : ℕ → Ω → ℝ := fun r ω ↦
    (κ * (d r : ℝ))⁻¹ * (∑ i : Fin (n r), ((Xm r ω *ᵥ (θ₀ r).ofLp) i) ^ 2) / Real.log (n r)
  have hMain : ∀ᶠ r in atTop, (∀ ω, |g_good r ω| ≤ f_dom r ω) ∧ Integrable (f_dom r) P ∧
      ∫ ω, f_dom r ω ∂P = κ⁻¹ * ((n r : ℝ) / (d r : ℝ)) * ‖θ₀ r‖ ^ 2 / Real.log (n r) := by
    filter_upwards [(Real.tendsto_log_atTop.comp hn_top).eventually (eventually_ge_atTop 1)]
      with r hlog1
    dsimp only [Function.comp_def] at hlog1
    have hlog_pos : 0 < Real.log (n r) := by linarith
    have hd_pos_r : (0 : ℝ) < (d r : ℝ) := by exact_mod_cast hd_pos r
    have hbd : ∀ ω, |g_good r ω| ≤ f_dom r ω := fun ω ↦ by
      by_cases hmem : ω ∈ G' r
      · obtain ⟨-, -, -, hlam⟩ := hG'_on r ω hmem
        simp only [g_good, f_dom, Set.indicator_of_mem hmem, abs_div, abs_of_pos hlog_pos]
        rw [abs_of_nonneg (sq_nonneg ‖WithLp.toLp 2
          ((interpGainMatrix (B r) k ρ (Xm r ω) * interpLambdaMatrix (B r) k ρ * Xm r ω) *ᵥ
            (θ₀ r).ofLp)‖)]
        refine div_le_div_of_nonneg_right ?_ hlog_pos.le
        rw [← Matrix.mulVec_mulVec]; refine (hlam (Xm r ω *ᵥ (θ₀ r).ofLp)).trans_eq ?_
        rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
      · simp only [g_good, f_dom, Set.indicator_of_notMem hmem, zero_div, abs_zero]
        exact div_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hlog_pos.le
    have hmem2 : ∀ i : Fin (n r), MemLp (fun ω ↦ (Xm r ω *ᵥ (θ₀ r).ofLp) i) 2 P := fun i ↦
      (hasLaw_stdGaussianMatrix_mulVec (hXm r) (θ₀ r) i).memLp (memLp_id_gaussianReal 2)
    have hint_eq : ∫ ω, f_dom r ω ∂P =
        κ⁻¹ * ((n r : ℝ) / (d r : ℝ)) * ‖θ₀ r‖ ^ 2 / Real.log (n r) := by
      have hcoord : ∀ i : Fin (n r), ∫ ω, ((Xm r ω *ᵥ (θ₀ r).ofLp) i) ^ 2 ∂P = ‖θ₀ r‖ ^ 2 :=
        fun i ↦ by
          simpa [Function.comp_def, sq] using ((hasLaw_stdGaussianMatrix_mulVec (hXm r) (θ₀ r)
            i).integral_comp (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)).trans
            (TauCeti.Probability.integral_sq_gaussianReal 0 _)
      dsimp only [f_dom]; rw [integral_div, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦ (hmem2 i).integrable_sq]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hκ.ne', hd_pos_r.ne']
    exact ⟨hbd, ((integrable_finsetSum Finset.univ fun i _ ↦
      (hmem2 i).integrable_sq).const_mul _).div_const _, hint_eq⟩
  refine tendstoInMeasure_of_eqOn_goodEvent hG'_lim (Eventually.of_forall fun r ω hω ↦ by
      simp only [g_good, Set.indicator_of_mem hω, (hG'_on r ω hω).1])
    (tendstoInMeasure_of_abs_le_integral (hMain.mono fun _ h ↦ h.1) (hMain.mono fun _ h ↦ h.2.1)
      ((((hrat.const_mul _).mul (hθ_lim.pow 2)).div_atTop
        (Real.tendsto_log_atTop.comp hn_top)).congr' (hMain.mono fun _ h ↦ h.2.2.symm)))

/-- General asymptotic DP risk limit conditional on `tr(B_estᵀ * B_est) → v_*⁻¹`
(`ICLR.tex:456-500`), parameterized by Laplace scale factor `s_b > 0`. -/
theorem tendstoInMeasure_dp_risk_div_log_of_frobenius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ C ε s_b vStar : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {θ₀ : ∀ r, EuclideanSpace ℝ (Fin (d r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hRegime : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ)) (hC : 0 < C)
    (hC2 : 2 * (1 + σ ^ 2) < C ^ 2) (hε : 0 < ε) (hs_b : 0 < s_b) (hvStar : vStar ≠ 0)
    (hTrace : TendstoInMeasure P
      (fun r ω ↦ ((interpEstimatorMatrix (B r) k ρ (X r ω))ᵀ *
        interpEstimatorMatrix (B r) k ρ (X r ω)).trace) atTop (fun _ ↦ vStar⁻¹)) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk (fun X₀ (wz : (Fin (n r) → ℝ) × (Fin (m r) → ℝ)) ↦
            dpInterpolatingEstimator (B r) k ρ X₀
              (clippedBagMean (B r) k C (X₀ *ᵥ (θ₀ r).ofLp + wz.1) + wz.2)) (θ₀ r)
          ((Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod
            (laplacePiMeasure (0 : Fin (m r) → ℝ) (s_b * dpLaplaceScale C (n r) k ε)))
          (X r ω) / Real.log (n r))
      atTop (fun _ ↦ 2 * s_b ^ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2 * vStar)) := by
  obtain ⟨hk, -, -, -, -, -, -⟩ := (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hRegime
  obtain ⟨_, _, G', _, _, _, hG'_lim, hn_top, hG'_on⟩ := dp_goodEvent_mk hRegime hB hX hρ_reg
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let b : ℕ → ℝ := fun r ↦ s_b * dpLaplaceScale C (n r) k ε
  let a_var : ℕ → ℝ := fun r ↦ (σ ^ 2 + 2 * (k : ℝ) * (b r) ^ 2) / Real.log (n r)
  have ha_lim : Tendsto a_var atTop (𝓝 (2 * s_b ^ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2))) := by
    have hq : ∀ᶠ r in atTop,
        a_var r = σ ^ 2 / Real.log (n r) + 2 * s_b ^ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2) := by
      filter_upwards [(Real.tendsto_log_atTop.comp hn_top).eventually (eventually_gt_atTop 0)]
        with r hlog
      dsimp only [Function.comp_def] at hlog
      have hbsq : (b r) ^ 2 = s_b ^ 2 * C ^ 2 * Real.log (n r) / ((k : ℝ) ^ 2 * ε ^ 2) := by
        dsimp only [b]; rw [dpLaplaceScale_apply, dpTruncationLevel_apply, mul_pow, div_pow,
          mul_pow, mul_pow, Real.sq_sqrt hlog.le]; ring
      dsimp only [a_var]; rw [hbsq]; field_simp [hlog.ne', hk_pos.ne', hε.ne']
    simpa using ((tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hn_top)).add_const
      (2 * s_b ^ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2))).congr' (hq.mono fun _ h ↦ h.symm)
  have hNT_good : TendstoInMeasure P
      (fun r ω ↦ ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (X r ω) *
          interpLambdaMatrix (B r) k ρ * X r ω) *ᵥ (θ₀ r).ofLp)‖ ^ 2 / Real.log (n r) +
        a_var r * ((interpEstimatorMatrix (B r) k ρ (X r ω))ᵀ *
          interpEstimatorMatrix (B r) k ρ (X r ω)).trace)
      atTop (fun _ ↦ 2 * s_b ^ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2 * vStar)) := by
    have hlim_eq : 0 + 2 * s_b ^ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2) * vStar⁻¹ =
        2 * s_b ^ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2 * vStar) := by
      field_simp [hk_pos.ne', hε.ne', hvStar]; ring
    simpa [hlim_eq] using tendstoInMeasure_add_const
      (tendstoInMeasure_dp_bias_div_log hRegime hB hX hρ_reg)
      (tendstoInMeasure_mul_const_left ha_lim hTrace)
  have hNT : TendstoInMeasure P (fun r ω ↦
        dpUntruncatedRisk (B r) k ρ σ (b r) (θ₀ r) (X r ω) / Real.log (n r))
      atTop (fun _ ↦ 2 * s_b ^ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2 * vStar)) := by
    refine tendstoInMeasure_of_eqOn_goodEvent hG'_lim ?_ hNT_good
    filter_upwards [hn_top.eventually (eventually_gt_atTop 1)] with r hr ω hω
    have hb : 0 < b r := mul_pos hs_b (dpLaplaceScale_pos hC (Nat.one_lt_cast.mp hr) hk hε)
    obtain ⟨hxeq, hDet, -, -⟩ := hG'_on r ω hω; rw [← hxeq] at hDet
    dsimp only [dpUntruncatedRisk, dpNoiseProd, dpGaussPi]
    rw [conditionalRisk_untruncated_eq ρ σ (b r) (hB r) hk hb (θ₀ r) (X r ω) hDet,
      ← trace_transpose_interpEstimatorMatrix_mul_self ρ (X r ω) (hB r) hk]
    dsimp only [a_var]; ring
  have hDiff := tendstoInMeasure_dp_truncation_diff_div_log hRegime hB hX hρ_reg hC hC2 hε hs_b
  simpa [b, sub_div, sub_add_cancel, zero_add] using tendstoInMeasure_add_const hDiff hNT

/-- **Theorem 4.3 (`\label{thm:DP}`, Algorithm 1 risk limit)**: rescaled conditional risk converges
in probability to $\frac{2 C^2}{k \varepsilon^2 v_*}$ whenever
$\mathrm{tr}(B_{\mathrm{est},r}^\top B_{\mathrm{est},r}) \xrightarrow{P} v_*^{-1}$. -/
theorem thm_DP_of_frobenius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ C ε vStar : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {θ₀ : ∀ r, EuclideanSpace ℝ (Fin (d r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hRegime : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ))
    (hC : 0 < C) (hC2 : 2 * (1 + σ ^ 2) < C ^ 2) (hε : 0 < ε) (hvStar : vStar ≠ 0)
    (hTrace : TendstoInMeasure P
      (fun r ω ↦ ((interpEstimatorMatrix (B r) k ρ (X r ω))ᵀ *
        interpEstimatorMatrix (B r) k ρ (X r ω)).trace) atTop (fun _ ↦ vStar⁻¹)) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk (fun X₀ (wz : (Fin (n r) → ℝ) × (Fin (m r) → ℝ)) ↦
            dpInterpolatingEstimator (B r) k ρ X₀
              (clippedBagMean (B r) k C (X₀ *ᵥ (θ₀ r).ofLp + wz.1) + wz.2)) (θ₀ r)
          ((Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod
            (laplacePiMeasure (0 : Fin (m r) → ℝ) (dpLaplaceScale C (n r) k ε)))
          (X r ω) / Real.log (n r))
      atTop (fun _ ↦ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2 * vStar)) := by
  simpa using tendstoInMeasure_dp_risk_div_log_of_frobenius hRegime hB hX hρ_reg hC hC2 hε
    one_pos hvStar hTrace

/-- **Theorem 4.3 (`\label{thm:DP}`, $\varepsilon$-label DP calibrated counterpart)**: rescaled
conditional risk for `calibratedLabelDPMechanism` converges in probability to
$\frac{8 C^2}{k \varepsilon^2 v_*}$. -/
theorem thm_DP_calibrated_of_frobenius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ C ε vStar : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {θ₀ : ∀ r, EuclideanSpace ℝ (Fin (d r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hRegime : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ))
    (hC : 0 < C) (hC2 : 2 * (1 + σ ^ 2) < C ^ 2) (hε : 0 < ε) (hvStar : vStar ≠ 0)
    (hTrace : TendstoInMeasure P
      (fun r ω ↦ ((interpEstimatorMatrix (B r) k ρ (X r ω))ᵀ *
        interpEstimatorMatrix (B r) k ρ (X r ω)).trace) atTop (fun _ ↦ vStar⁻¹)) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk (fun X₀ (wz : (Fin (n r) → ℝ) × (Fin (m r) → ℝ)) ↦
            dpInterpolatingEstimator (B r) k ρ X₀
              (clippedBagMean (B r) k C (X₀ *ᵥ (θ₀ r).ofLp + wz.1) + wz.2)) (θ₀ r)
          ((Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod
            (laplacePiMeasure (0 : Fin (m r) → ℝ) (2 * dpLaplaceScale C (n r) k ε)))
          (X r ω) / Real.log (n r))
      atTop (fun _ ↦ 8 * C ^ 2 / ((k : ℝ) * ε ^ 2 * vStar)) := by
  simpa [show (2 : ℝ) * 2 ^ 2 = 8 by norm_num] using
    tendstoInMeasure_dp_risk_div_log_of_frobenius hRegime hB hX hρ_reg hC hC2 hε
      two_pos hvStar hTrace

end TheoremDPAsymptotics

/-- **Theorem 4.3 (`\label{thm:DP}`, unconditional risk limit for Algorithm 1)**: in the
proportional asymptotic regime (`0 < ρ ≤ 1` with `ψ > 1`, or `ρ = 0` with `ψ > k`), the rescaled
conditional risk of `dpInterpolatingEstimator` using `labelDPMechanism` converges in probability to
$\frac{2 C^2}{k \varepsilon^2 v_*}$. -/
theorem thm_DP
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ C ε : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {θ₀ : ∀ r, EuclideanSpace ℝ (Fin (d r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hRegime : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ))
    (hC : 0 < C) (hC2 : 2 * (1 + σ ^ 2) < C ^ 2) (hε : 0 < ε) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk (fun X₀ (wz : (Fin (n r) → ℝ) × (Fin (m r) → ℝ)) ↦
            dpInterpolatingEstimator (B r) k ρ X₀
              (clippedBagMean (B r) k C (X₀ *ᵥ (θ₀ r).ofLp + wz.1) + wz.2)) (θ₀ r)
          ((Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod
            (laplacePiMeasure (0 : Fin (m r) → ℝ) (dpLaplaceScale C (n r) k ε)))
          (X r ω) / Real.log (n r))
      atTop (fun _ ↦ 2 * C ^ 2 / ((k : ℝ) * ε ^ 2 * varFixedPointV ψ k ρ)) := by
  obtain ⟨hk, hψ, -⟩ := (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hRegime
  have hρ_v : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ (k : ℝ) < ψ) :=
    hρ_reg.elim (fun ⟨hρ0, _⟩ ↦ Or.inl ⟨hρ0, hψ⟩) Or.inr
  exact thm_DP_of_frobenius hRegime hB hX hρ_reg hC hC2 hε
    (varFixedPointV_pos hk hρ_v).ne'
    (tendstoInMeasure_frobenius_interpEstimatorMatrix hRegime hB hX hρ_reg)

/-- **Theorem 4.3 (`\label{thm:DP}`, unconditional calibrated counterpart)**: in the proportional
asymptotic regime, the rescaled conditional risk using the $\varepsilon$-label DP
`calibratedLabelDPMechanism` converges in probability to
$\frac{8 C^2}{k \varepsilon^2 v_*}$. -/
theorem thm_DP_calibrated
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ σ C ε : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {θ₀ : ∀ r, EuclideanSpace ℝ (Fin (d r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hRegime : IsProportionalAsymptoticRegime d n k ψ θ₀) (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P)
    (hρ_reg : (0 < ρ ∧ ρ ≤ 1) ∨ (ρ = 0 ∧ (k : ℝ) < ψ))
    (hC : 0 < C) (hC2 : 2 * (1 + σ ^ 2) < C ^ 2) (hε : 0 < ε) :
    TendstoInMeasure P
      (fun r ω ↦ conditionalRisk (fun X₀ (wz : (Fin (n r) → ℝ) × (Fin (m r) → ℝ)) ↦
            dpInterpolatingEstimator (B r) k ρ X₀
              (clippedBagMean (B r) k C (X₀ *ᵥ (θ₀ r).ofLp + wz.1) + wz.2)) (θ₀ r)
          ((Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod
            (laplacePiMeasure (0 : Fin (m r) → ℝ) (2 * dpLaplaceScale C (n r) k ε)))
          (X r ω) / Real.log (n r))
      atTop (fun _ ↦ 8 * C ^ 2 / ((k : ℝ) * ε ^ 2 * varFixedPointV ψ k ρ)) := by
  obtain ⟨hk, hψ, -⟩ := (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hRegime
  have hρ_v : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ (k : ℝ) < ψ) :=
    hρ_reg.elim (fun ⟨hρ0, _⟩ ↦ Or.inl ⟨hρ0, hψ⟩) Or.inr
  exact thm_DP_calibrated_of_frobenius hRegime hB hX hρ_reg hC hC2 hε
    (varFixedPointV_pos hk hρ_v).ne'
    (tendstoInMeasure_frobenius_interpEstimatorMatrix hRegime hB hX hρ_reg)

end Papers.arxiv_2401_11081

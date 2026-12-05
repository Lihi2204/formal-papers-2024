module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08468.EmpiricalScoreBounds

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Uniform Convergence of the Corrected Independence Score and Candidate Selection Consistency

Pointwise characteristic-function and covariance-exponential perturbation bounds, operator-norm
uniform convergence engines without sub-Gaussianity, fixed-frequency and Gaussian-averaged uniform
convergence over `opNormUnitBall k`, `metaSelectExact` consistency, and a multi-source Rademacher
noisy ICA witness (`arXiv:2401.08468`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_08468.abs_independenceScore_sub_le`,
  `Papers.arxiv_2401_08468.isBigOInProbability_sup_independenceScore_sub_of_opNorm`,
  `Papers.arxiv_2401_08468.isBigOInProbability_sup_expectedIndependenceScore_sub_of_opNorm`,
  `Papers.arxiv_2401_08468.isBigOInProbability_sup_independenceScore_sub`,
  `Papers.arxiv_2401_08468.sup_expectedIndependenceScore_sub_tail`,
  `Papers.arxiv_2401_08468.isBigOInProbability_sup_expectedIndependenceScore_sub`,
  `Papers.arxiv_2401_08468.tendsto_prob_metaSelectExact_eq_of_gap`,
  `Papers.arxiv_2401_08468.rademacher_uniform_convergence_and_meta_witness`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`): `§A.1.2` lines 1508–1546, `§3.1` lines 426–430, and
  `\label{alg:meta}`.

## Source correspondence notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2401_08468
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology
private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev Samp (n k : ℕ) := Fin n → Fin k → ℝ
private abbrev CoordL2 {k : ℕ} (μ : Measure (Fin k → ℝ)) := ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ
private abbrev CharFn (k : ℕ) := Measure (Fin k → ℝ) → Mat k → (Fin k → ℝ) → ℂ
private noncomputable abbrev empM {k n : ℕ} [Nonempty (Fin n)] (ω : Samp n k) : Measure (Fin k → ℝ)
    := (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ))
private noncomputable abbrev supExpSub {k n : ℕ} [Nonempty (Fin n)] (μ : Measure (Fin k → ℝ)) (ω :
    Samp n k) : ℝ := sSup ((fun F ↦ |expectedIndependenceScore μ F - expectedIndependenceScore (empM
    ω) F|) '' opNormUnitBall k)
/-- On `[0, ∞)`, `x ↦ exp (-x)` is `1`-Lipschitz: `|exp (-a) - exp (-b)| ≤ |a - b|`. -/
theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.exp (-a) - Real.exp
    (-b)| ≤ |a - b| := by
  have hle {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : |Real.exp (-u) - Real.exp (-v)| ≤ v - u := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (Real.exp_le_one_iff.mpr (by linarith))).trans (by linarith [Real.add_one_le_exp (-(v - u))])
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]; exact hle ha hab
  · rw [abs_sub_comm (Real.exp (-a)), abs_of_nonneg (sub_nonneg.mpr hba)]; exact hle hb hba
private lemma abs_quad_conj_le_of_mem_opNormUnitBall {k : ℕ} {F : Mat k} (hF : F ∈ opNormUnitBall k)
    (A : Mat k) (t : Fin k → ℝ) : |t ⬝ᵥ ((F * A * Fᵀ) *ᵥ t)| ≤ ‖WithLp.toLp 2 t‖ ^ 2 * A.l2OpNorm ∧
    |t ⬝ᵥ (Matrix.diagonal (Matrix.diag (F * A * Fᵀ)) *ᵥ t)| ≤ ‖WithLp.toLp 2 t‖ ^ 2 * A.l2OpNorm
    := by
  set M := F * A * Fᵀ; refine ⟨?_, ?_⟩
  · let u : Euc k := WithLp.toLp 2 (Fᵀ *ᵥ t)
    have hu : ‖u‖ ≤ ‖WithLp.toLp 2 t‖ := norm_toLp_transpose_mulVec_le_of_mem_opNormUnitBall hF t
    have heq : t ⬝ᵥ (M *ᵥ t) = inner ℝ u (Matrix.toEuclideanRectCLM A u) := by
      rw [show M = F * (A * Fᵀ) from Matrix.mul_assoc _ _ _, ← Matrix.mulVec_mulVec, ←
        Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [u, PiLp.inner_apply, dotProduct, mul_comm]
    exact (((congrArg abs heq).trans_le ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanRectCLM A).le_opNorm u) (norm_nonneg
      u)))).trans_eq (by rw [← Matrix.l2OpNorm_def]; ring)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg u) hu 2) A.l2OpNorm_nonneg)
  · rw [mem_opNormUnitBall_iff] at hF
    have hnorm : M.l2OpNorm ≤ A.l2OpNorm := ((Matrix.l2OpNorm_mul_le _ _).trans
      (mul_le_of_le_one_right (Matrix.l2OpNorm_nonneg _)
      (by rwa [Matrix.l2OpNorm_transpose]))).trans ((Matrix.l2OpNorm_mul_le _ _).trans
      (mul_le_of_le_one_left A.l2OpNorm_nonneg hF))
    refine (show |t ⬝ᵥ (Matrix.diagonal (Matrix.diag M) *ᵥ t)| ≤ ∑ i, |t i * (M i i * t i)| by
      simpa [dotProduct, Matrix.mulVec_diagonal] using Finset.abs_sum_le_sum_abs (fun i : Fin k ↦ t
        i * (M i i * t i)) Finset.univ).trans
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]))
    rw [show t i * (M i i * t i) = (t i) ^ 2 * M i i by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((show |M i i| ≤ _ by
      simpa [Real.norm_eq_abs] using M.norm_entry_le_l2OpNorm i i).trans hnorm) (sq_nonneg _)
/-- Pointwise four-term perturbation bound for `independenceScore` on `opNormUnitBall k`. -/
theorem abs_independenceScore_sub_le {k : ℕ} {μ ν : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure ν] (hμ : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (hν : ∀ i, MemLp (fun y
    : Fin k → ℝ ↦ y i) 2 ν) {F : Matrix (Fin k) (Fin k) ℝ} (hF : F ∈ opNormUnitBall k) (t : Fin k →
    ℝ) : |independenceScore μ F t - independenceScore ν F t| ≤ ‖icaJointCharFun μ F t -
    icaJointCharFun ν F t‖ + ‖icaProdMarginalCharFun μ F t - icaProdMarginalCharFun ν F t‖ +
    ‖WithLp.toLp 2 t‖ ^ 2 * Matrix.l2OpNorm (icaSecondMoment μ id - icaSecondMoment ν id) := by
  rw [independenceScore_def, independenceScore_def]; dsimp only
  obtain ⟨hd₁, hf₁⟩ := icaSecondMoment_quad_nonneg hμ F t
  obtain ⟨hd₂, hf₂⟩ := icaSecondMoment_quad_nonneg hν F t
  set S₁ := icaSecondMoment μ id; set S₂ := icaSecondMoment ν id
  simp_rw [show ∀ q : ℝ, Complex.exp (-(q : ℂ) / 2) = ↑(Real.exp (-(q / 2))) from fun q ↦ by
    rw [show -(q : ℂ) / 2 = ↑(-(q / 2)) by push_cast; ring, Complex.ofReal_exp]]
  have hterm {z w : ℂ} {u v : ℝ} (hw : ‖w‖ ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) : ‖z * ↑(Real.exp (-u)) -
    w * ↑(Real.exp (-v))‖ ≤ ‖z - w‖ + |u - v| := by
    rw [show z * ↑(Real.exp (-u)) - w * ↑(Real.exp (-v)) =
      (z - w) * ↑(Real.exp (-u)) + w * ↑(Real.exp (-u) - Real.exp (-v)) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (by linarith))) ((mul_le_of_le_one_left (abs_nonneg _) hw).trans (abs_exp_neg_sub_exp_neg_le
      hu hv))
  have h4 (A B C D : ℂ) : |‖A - B‖ - ‖C - D‖| ≤ ‖A - C‖ + ‖B - D‖ :=
    ((abs_norm_sub_norm_le _ _).trans_eq (congrArg norm (by ring :
      (A - B) - (C - D) = (A - C) - (B - D)))).trans (norm_sub_le _ _)
  refine (h4 _ _ _ _).trans ((add_le_add (hterm (norm_icaJointCharFun_le_one ν F t) (by linarith)
    (by linarith)) (hterm (norm_icaProdMarginalCharFun_le_one ν F t) (by linarith)
    (by linarith))).trans ?_)
  obtain ⟨hq_full, hq_diag⟩ := abs_quad_conj_le_of_mem_opNormUnitBall hF (S₁ - S₂) t
  have hq (M₁ M₂ : Mat k) : |(t ⬝ᵥ (M₁ *ᵥ t)) / 2 - (t ⬝ᵥ (M₂ *ᵥ t)) / 2| = |t ⬝ᵥ ((M₁ - M₂) *ᵥ t)|
    / 2 := by
    rw [← sub_div, ← dotProduct_sub, ← Matrix.sub_mulVec, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have hΛ : F * S₁ * Fᵀ - F * S₂ * Fᵀ = F * (S₁ - S₂) * Fᵀ := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  let dg (M : Mat k) := Matrix.diagonal (Matrix.diag M)
  have hd : dg (F * S₁ * Fᵀ) - dg (F * S₂ * Fᵀ) = dg (F * (S₁ - S₂) * Fᵀ) := by
    rw [← hΛ]; ext i j; simp [dg, Matrix.diagonal_apply, Matrix.diag_apply]; split_ifs <;> ring
  rw [hq, hd, hq, hΛ]
  linarith [div_le_div_of_nonneg_right hq_diag zero_le_two, div_le_div_of_nonneg_right hq_full
    zero_le_two]
private lemma trace_icaSecondMoment_nonneg {k : ℕ} (μ : Measure (Fin k → ℝ)) : 0 ≤ (icaSecondMoment
    μ id).trace := Finset.sum_nonneg fun i _ ↦ by
  change 0 ≤ icaSecondMoment μ id i i; rw [icaSecondMoment_apply]
  exact integral_nonneg fun y ↦ mul_self_nonneg (y i)
private noncomputable abbrev ecfSup {k n : ℕ} [Nonempty (Fin n)] (Φ : CharFn k) (μ : Measure (Fin k
    → ℝ)) (ω : Samp n k) (t : Fin k → ℝ) : ℝ := sSup ((fun F ↦ ‖Φ (empM ω) F t - Φ μ F t‖) ''
    opNormUnitBall k)
private lemma ecfSup_nonneg {k n : ℕ} [Nonempty (Fin n)] (Φ : CharFn k) (μ : Measure (Fin k → ℝ)) (ω
    : Samp n k) (t : Fin k → ℝ) : 0 ≤ ecfSup Φ μ ω t := Real.sSup_nonneg <| forall_mem_image.2 fun _
    _ ↦ norm_nonneg _
private lemma abs_independenceScore_emp_sub_le {k n : ℕ} [Nonempty (Fin n)] {μ : Measure (Fin k →
    ℝ)} [IsProbabilityMeasure μ] (hmem : CoordL2 μ) (ω : Samp n k) {F : Mat k} (hF : F ∈
    opNormUnitBall k) (t : Fin k → ℝ) : |independenceScore μ F t - independenceScore (empM ω) F t| ≤
    ecfSup icaJointCharFun μ ω t + ecfSup icaProdMarginalCharFun μ ω t + ‖WithLp.toLp 2 t‖ ^ 2 *
    Matrix.l2OpNorm (icaSecondMoment (empM ω) id - icaSecondMoment μ id) := by
  have h4 := abs_independenceScore_sub_le hmem (memLp_coord_empiricalMeasureOfFintype ω) hF t
  rw [norm_sub_rev (icaJointCharFun μ F t), norm_sub_rev (icaProdMarginalCharFun μ F t), show
    icaSecondMoment μ id - icaSecondMoment (empM ω) id =
      -(icaSecondMoment (empM ω) id - icaSecondMoment μ id) by abel, Matrix.l2OpNorm_neg] at h4
  have hsup (Φ : CharFn k) (hle1 : ∀ (ρ : Measure (Fin k → ℝ)) [IsProbabilityMeasure ρ] G, ‖Φ ρ G t‖
    ≤ 1) : ‖Φ (empM ω) F t - Φ μ F t‖ ≤ ecfSup Φ μ ω t := le_csSup ⟨2, forall_mem_image.2 fun G _
    ↦ by
      linarith [hle1 (empM ω) G, hle1 μ G, norm_sub_le (Φ (empM ω) G t) (Φ μ G t)]⟩ ⟨F, hF, rfl⟩
  linarith [hsup icaJointCharFun fun ρ _ G ↦ norm_icaJointCharFun_le_one ρ G t, hsup
    icaProdMarginalCharFun fun ρ _ G ↦ norm_icaProdMarginalCharFun_le_one ρ G t]
private lemma integrable_and_integral_norm_sq_multivariateGaussian_zero_one (k : ℕ) : Integrable
    (fun w : Euc k ↦ ‖w‖ ^ 2) (multivariateGaussian 0 1) ∧ ∫ w : Euc k, ‖w‖ ^ 2
    ∂(multivariateGaussian 0 1) = (k : ℝ) := by
  let γ : Measure (Euc k) := multivariateGaussian 0 1
  have hcoord (i : Fin k) : Integrable (fun w : Euc k ↦ (w i) ^ 2) γ ∧ ∫ w, (w i) ^ 2 ∂γ = 1 := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : Euc k)) Matrix.PosSemidef.one
      (i := i)
    have hmap : γ.map (fun w : Euc k ↦ w i) = gaussianReal 0 1 := by
      have hm := hmp.map_eq; rwa [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] at hm
    have hmem : MemLp (fun w : Euc k ↦ w i) 2 γ := (memLp_map_measure_iff aestronglyMeasurable_id
      hmp.measurable.aemeasurable).mp (hmap ▸ IsGaussian.memLp_two_id)
    have hvar := variance_eval_multivariateGaussian (μ := (0 : Euc k)) Matrix.PosSemidef.one i
    have hm : ∫ w, w i ∂γ = 0 := by
      have h := integral_map (μ := γ) hmp.measurable.aemeasurable (f := fun s : ℝ ↦ s)
        measurable_id.aestronglyMeasurable
      rw [hmap, integral_id_gaussianReal] at h; exact h.symm
    have hveq := variance_eq_sub hmem; rw [Matrix.one_apply_eq] at hvar
    rw [hvar, hm, zero_pow two_ne_zero, sub_zero] at hveq; exact ⟨hmem.integrable_sq, hveq.symm⟩
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]; simp [(hcoord _).2]
/-- Second-moment identity `∫ w, ‖w‖ ^ 2 ∂(multivariateGaussian 0 1) = k` on `ℝ^k`. -/
theorem integral_norm_sq_multivariateGaussian_zero_one (k : ℕ) : ∫ w : EuclideanSpace ℝ (Fin k), ‖w‖
    ^ 2 ∂(multivariateGaussian 0 1) = (k : ℝ) :=
    (integrable_and_integral_norm_sq_multivariateGaussian_zero_one k).2
private lemma measurable_sSup_opNormUnitBall {α : Type*} [MeasurableSpace α] {k : ℕ} {g : Mat k → α
    → ℝ} {B : ℝ} (hcont : ∀ a, Continuous fun F ↦ g F a) (hmeas : ∀ F, Measurable fun a ↦ g F a)
    (hbdd : ∀ F ∈ opNormUnitBall k, ∀ a, g F a ≤ B) : Measurable (fun a ↦ sSup ((fun F ↦ g F a) ''
    opNormUnitBall k)) := by
  have : SecondCountableTopology (Mat k) := inferInstanceAs (SecondCountableTopology (Fin k → Fin k
    → ℝ))
  have : Nonempty (opNormUnitBall k) := (opNormUnitBall_nonempty k).to_subtype
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (opNormUnitBall k)
  have hsub : Subtype.val '' D ⊆ opNormUnitBall k := by rintro _ ⟨⟨_, hF⟩, _, rfl⟩; exact hF
  suffices (fun a ↦ sSup ((fun F ↦ g F a) '' opNormUnitBall k)) =
      fun a ↦ sSup ((fun F ↦ g F a) '' (Subtype.val '' D)) by
    rw [this]; exact Measurable.sSup (hD_cnt.image Subtype.val) fun F _ ↦ hmeas F
  funext a; have hbd : BddAbove ((fun F ↦ g F a) '' opNormUnitBall k) :=
    ⟨B, forall_mem_image.2 fun F hF ↦ hbdd F hF a⟩
  refine le_antisymm (csSup_le ((opNormUnitBall_nonempty k).image _) <| forall_mem_image.2 fun F hF
    ↦ ?_) (csSup_le_csSup hbd ((hD_dense.nonempty.image _).image _) (Set.image_mono hsub))
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨F, hF⟩)
  exact le_of_tendsto ((hcont a).continuousAt.tendsto.comp
    (continuous_subtype_val.continuousAt.tendsto.comp hu_lim)) (Eventually.of_forall fun m ↦
    le_csSup (hbd.mono (Set.image_mono hsub)) ⟨(u m).1, ⟨u m, hu_mem m, rfl⟩, rfl⟩)
private lemma continuous_integral_exp_uncurry {k : ℕ} (ν : Measure (Fin k → ℝ)) [IsFiniteMeasure ν]
    {L : Mat k × (Fin k → ℝ) → (Fin k → ℝ) → ℝ} (hL : Continuous fun q : (Mat k × (Fin k → ℝ)) ×
    (Fin k → ℝ) ↦ L q.1 q.2) : Continuous fun p : Mat k × (Fin k → ℝ) ↦ ∫ y, Complex.exp (Complex.I
    * ↑(L p y)) ∂ν := by
  have : FirstCountableTopology (Mat k × (Fin k → ℝ)) := inferInstanceAs (FirstCountableTopology
    ((Fin k → Fin k → ℝ) × (Fin k → ℝ)))
  exact continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) (fun p ↦ (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (hL.comp (continuous_const.prodMk
    continuous_id))))).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    (integrable_const 1) (ae_of_all _ fun y ↦ Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (hL.comp (continuous_id.prodMk continuous_const)))))
private lemma continuous_uncurry_charFuns {k : ℕ} (ν : Measure (Fin k → ℝ)) [IsFiniteMeasure ν] :
    Continuous (fun p : Mat k × (Fin k → ℝ) ↦ icaJointCharFun ν p.1 p.2) ∧
    Continuous (fun p : Mat k × (Fin k → ℝ) ↦ icaProdMarginalCharFun ν p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · simp_rw [icaJointCharFun_def]
    exact continuous_integral_exp_uncurry ν (by simp only [Matrix.mulVec, dotProduct]; fun_prop)
  · simp_rw [icaProdMarginalCharFun_def]; exact continuous_finsetProd Finset.univ fun _ _ ↦
      continuous_integral_exp_uncurry ν (by simp only [Matrix.mulVec, dotProduct]; fun_prop)
private lemma continuous_emp_charFuns {k n : ℕ} [Nonempty (Fin n)] (F : Mat k) :
    Continuous (fun p : Samp n k × (Fin k → ℝ) ↦ icaJointCharFun (empM p.1) F p.2) ∧
    Continuous (fun p : Samp n k × (Fin k → ℝ) ↦ icaProdMarginalCharFun (empM p.1) F p.2) := by
  constructor <;> [simp_rw [icaJointCharFun_empiricalMeasureOfFintype];
    simp_rw [icaProdMarginalCharFun_empiricalMeasureOfFintype]] <;>
    simp only [Matrix.mulVec, dotProduct] <;> fun_prop
private lemma continuous_expected_comp {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {k : ℕ} (ν : α → Measure (Fin k → ℝ)) [∀ a, IsProbabilityMeasure (ν a)] (hmem : ∀ a, CoordL2 (ν
    a)) (F : α → Mat k) (hF : Continuous F) (hS : ∀ i j, Continuous fun a ↦ icaSecondMoment (ν a) id
    i j) (hj : ∀ t, Continuous fun a ↦ icaJointCharFun (ν a) (F a) t) (hp : ∀ t, Continuous fun a ↦
    icaProdMarginalCharFun (ν a) (F a) t) : Continuous (fun a ↦ expectedIndependenceScore (ν a) (F
    a)) := by
  simp_rw [expectedIndependenceScore_def]
  refine continuous_of_dominated (bound := fun _ ↦ (2 : ℝ)) (fun a ↦ ((continuous_independenceScore
    (ν a) (F a)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))).aestronglyMeasurable) (fun a ↦
    ae_of_all _ fun w ↦ (Real.norm_of_nonneg (independenceScore_nonneg (ν a) (F a) w.ofLp)).trans_le
    (independenceScore_le_two (hmem a) (F a) w.ofLp)) (integrable_const 2) <| ae_of_all _ fun w ↦ by
      simp_rw [independenceScore_def]; have h_j := hj w.ofLp; have h_p := hp w.ofLp
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
private lemma abs_expectedIndependenceScore_sub_le_four {k : ℕ} {μ ν : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : CoordL2 μ) (hν : CoordL2 ν) (F : Mat k)
    : |expectedIndependenceScore μ F - expectedIndependenceScore ν F| ≤ 4 := by
  linarith [abs_sub (expectedIndependenceScore μ F) (expectedIndependenceScore ν F), abs_of_nonneg
    (expectedIndependenceScore_nonneg μ F), abs_of_nonneg (expectedIndependenceScore_nonneg ν F),
    expectedIndependenceScore_le_two hμ F, expectedIndependenceScore_le_two hν F]
/-- Measurability and `L¹` integrability of the uniform Gaussian-averaged score deviation. -/
theorem measurable_and_integrable_sup_expectedIndependenceScore_sub {k n : ℕ} [Nonempty (Fin n)] {μ
    : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ] (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2
    μ) :
    let D := fun ω : Fin n → Fin k → ℝ ↦ sSup ((fun F ↦ |expectedIndependenceScore μ F -
      expectedIndependenceScore (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k →
      ℝ)) F|) '' opNormUnitBall k)
    Measurable D ∧ Integrable D (Measure.pi fun _ : Fin n ↦ μ) := by
  have : FirstCountableTopology (Mat k) := inferInstanceAs (FirstCountableTopology (Fin k → Fin k →
    ℝ))
  let mE (ω : Samp n k) := memLp_coord_empiricalMeasureOfFintype ω
  have hc_exp (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν] (hν : CoordL2 ν) : Continuous (fun
    F : Mat k ↦ expectedIndependenceScore ν F) := continuous_expected_comp (fun _ ↦ ν) (fun _ ↦ hν)
    id continuous_id (fun _ _ ↦ continuous_const) (fun _ ↦ (continuous_uncurry_charFuns ν).1.comp
    (continuous_id.prodMk continuous_const)) (fun _ ↦ (continuous_uncurry_charFuns ν).2.comp
    (continuous_id.prodMk continuous_const))
  have hc_ω (F : Mat k) : Continuous (fun ω : Samp n k ↦ expectedIndependenceScore (empM ω) F) :=
    continuous_expected_comp empM mE (fun _ ↦ F) continuous_const
      (fun _ _ ↦ by simp_rw [icaSecondMoment_empiricalMeasureOfFintype]; fun_prop)
      (fun _ ↦ (continuous_emp_charFuns (n := n) F).1.comp (continuous_id.prodMk continuous_const))
      (fun _ ↦ (continuous_emp_charFuns (n := n) F).2.comp (continuous_id.prodMk continuous_const))
  exact measurable_and_integrable_sup_opNormUnitBall (B := 4) (fun ω ↦ ((hc_exp μ hmem).sub (hc_exp
    (empM ω) (mE ω))).abs) (fun F ↦ (continuous_const.sub (hc_ω F)).abs.measurable) (fun _ _ ↦
    abs_nonneg _) fun F _ ω ↦ abs_expectedIndependenceScore_sub_le_four hmem (mE ω) F
private lemma gaussian_weighted_log_integral_le {k n : ℕ} (hn : 2 ≤ n) {tr : ℝ} (htr : 0 ≤ tr) {f :
    Euc k → ℝ} (hf_int : Integrable f (multivariateGaussian 0 1)) {α : ℝ} (hα : 0 ≤ α) (hf_le : ∀ w
    : Euc k, f w ≤ α * ‖w‖ * √(Real.log ((n : ℝ) * max 1 (‖w‖ ^ 2 * tr)))) :
    let Ck : ℝ := max 1 ((k : ℝ) * Real.log n * tr)
    ∫ w : Euc k, f w ∂(multivariateGaussian 0 1) ≤ 3 * α * √((k : ℝ) * Real.log ((n : ℝ) * Ck))
      := by
  intro Ck; rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (integral_nonpos fun w ↦ (hf_le w).trans_eq
      (by simp [Subsingleton.elim w (0 : Euc 0)])).trans (by positivity)
  · have hn2 : (2 : ℝ) ≤ n := mod_cast hn; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hCk1 : (1 : ℝ) ≤ Ck := le_max_left _ _
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogn : (1 / 2 : ℝ) ≤ Real.log n := hlog2.trans (Real.log_le_log zero_lt_two hn2)
    let L₀ : ℝ := Real.log ((n : ℝ) * Ck); let c : ℝ := α * √((k : ℝ) * L₀) / 4
    have hL₀_ge : (1 / 2 : ℝ) ≤ L₀ := hlog2.trans (Real.log_le_log zero_lt_two (by nlinarith))
    have hktr : (k : ℝ) * tr ≤ 2 * Ck :=
      (show (k : ℝ) * tr ≤ 2 * ((k : ℝ) * Real.log n * tr) by
        nlinarith [mul_nonneg hk_pos.le htr]).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
    obtain ⟨hn_int, hn_mean⟩ := integrable_and_integral_norm_sq_multivariateGaussian_zero_one k
    have hub_int : Integrable (fun w : Euc k ↦ c * (1 + (8 / (k : ℝ)) * ‖w‖ ^ 2))
      (multivariateGaussian 0 1) := ((integrable_const (1 : ℝ)).add (hn_int.const_mul (8 / (k :
      ℝ)))).const_mul c
    refine (integral_mono hf_int hub_int fun w ↦ ?_).trans ?_
    · let s : ℝ := ‖w‖ ^ 2 / k; have hs : 0 ≤ s := by positivity
      have hks : ‖w‖ ^ 2 = (k : ℝ) * s := by dsimp [s]; field_simp [hk_pos.ne']
      have hmax : max 1 (‖w‖ ^ 2 * tr) ≤ Ck * (1 + 2 * s) := max_le (by nlinarith)
        (by rw [hks]; nlinarith [mul_le_mul_of_nonneg_right hktr hs])
      set W : ℝ := Real.log ((n : ℝ) * max 1 (‖w‖ ^ 2 * tr))
      have hW_nn : 0 ≤ W := Real.log_nonneg (by nlinarith [le_max_left (1 : ℝ) (‖w‖ ^ 2 * tr)])
      have hW_le : W ≤ L₀ * (1 + 4 * s) := by
        have hl1 : W ≤ L₀ + Real.log (1 + 2 * s) := (Real.log_le_log
          (by positivity [le_max_left (1 : ℝ) (‖w‖ ^ 2 * tr)]) ((mul_le_mul_of_nonneg_left hmax
          (by positivity)).trans_eq (by ring))).trans_eq (Real.log_mul (by positivity)
          (by positivity))
        nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * s)]
      have hsq_bd : ‖w‖ * √W ≤ √((k : ℝ) * L₀) * (1 + 8 * s) / 4 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
          rw [mul_pow, Real.sq_sqrt hW_nn, hks, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hW_le (mul_nonneg hk_pos.le hs),
            mul_le_mul_of_nonneg_left (show s + 4 * s ^ 2 ≤ (1 + 8 * s) ^ 2 / 4 ^ 2 by
              linarith [sq_nonneg (1 - 8 * s)]) (mul_nonneg hk_pos.le (by linarith : 0 ≤ L₀))]
      exact (((hf_le w).trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hsq_bd
        hα)).trans_eq (by dsimp [c, s]; ring)
    · rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hn_int.const_mul _),
        integral_const_mul, hn_mean, div_mul_cancel₀ _ hk_pos.ne']
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; dsimp [c]
      nlinarith [mul_nonneg hα (Real.sqrt_nonneg ((k : ℝ) * L₀))]
private noncomputable def avgECFDiscrepancy {k n : ℕ} [Nonempty (Fin n)] (μ : Measure (Fin k → ℝ))
    (ω : Samp n k) : ℝ := ∫ w : Euc k, (ecfSup icaJointCharFun μ ω w.ofLp + ecfSup
    icaProdMarginalCharFun μ ω w.ofLp) ∂(multivariateGaussian 0 1)
private lemma avgECFDiscrepancy_nonneg {k n : ℕ} [Nonempty (Fin n)] (μ : Measure (Fin k → ℝ)) (ω :
    Samp n k) : 0 ≤ avgECFDiscrepancy μ ω := integral_nonneg fun _ ↦ add_nonneg (ecfSup_nonneg _ _ _
    _) (ecfSup_nonneg _ _ _ _)
private lemma measurable_and_le_ecfSup {k n : ℕ} [Nonempty (Fin n)] {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] (Φ : CharFn k) (hΦ : ∀ (ν : Measure (Fin k → ℝ)) [IsFiniteMeasure ν],
    Continuous fun p : Mat k × (Fin k → ℝ) ↦ Φ ν p.1 p.2) (hemp : ∀ F, Continuous fun p : Samp n k ×
    (Fin k → ℝ) ↦ Φ (empM p.1) F p.2) (hle1 : ∀ (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν] F
    t, ‖Φ ν F t‖ ≤ 1) : Measurable (fun p : Samp n k × Euc k ↦ ecfSup Φ μ p.1 p.2.ofLp) ∧ ∀ (ω :
    Samp n k) (w : Euc k), ecfSup Φ μ ω w.ofLp ≤ 2 := by
  have hb (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν] (F : Mat k) (t : Fin k → ℝ) : ‖Φ ν F t
    - Φ μ F t‖ ≤ 2 := by
    linarith [hle1 ν F t, hle1 μ F t, norm_sub_le (Φ ν F t) (Φ μ F t)]
  let toEuc := PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)
  exact ⟨measurable_sSup_opNormUnitBall (B := 2) (fun p ↦ (((hΦ (empM p.1)).comp
    (continuous_id.prodMk continuous_const)).sub ((hΦ μ).comp (continuous_id.prodMk
    continuous_const))).norm) (fun F ↦ (((hemp F).comp (continuous_fst.prodMk (toEuc.comp
    continuous_snd))).sub ((hΦ μ).comp (continuous_const.prodMk (toEuc.comp
    continuous_snd)))).norm.measurable) (fun F _ p ↦ hb (empM p.1) F p.2.ofLp), fun ω w ↦ csSup_le
    ((opNormUnitBall_nonempty k).image _) <| forall_mem_image.2 fun F _ ↦ hb (empM ω) F w.ofLp⟩
private lemma gaussian_avg_ecf_bounds {k n : ℕ} (hn : 2 ≤ n) {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] (hmem : CoordL2 μ) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    let Pn : Measure (Samp n k) := Measure.pi fun _ : Fin n ↦ μ
    let S := icaSecondMoment μ id; let Ck : ℝ := max 1 ((k : ℝ) * Real.log n * S.trace)
    Integrable (avgECFDiscrepancy μ) Pn ∧ (∀ ω : Samp n k, supExpSub μ ω ≤ avgECFDiscrepancy μ ω +
      (k : ℝ) * Matrix.l2OpNorm (icaSecondMoment (empM ω) id - S)) ∧
    ∫ ω, avgECFDiscrepancy μ ω ∂Pn ≤ 576 * √(((k : ℝ) ^ 3) * S.trace * Real.log (n * Ck) / n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega); dsimp only
  let γ : Measure (Euc k) := multivariateGaussian 0 1
  let Pn : Measure (Samp n k) := Measure.pi fun _ : Fin n ↦ μ
  set S := icaSecondMoment μ id; set Ck : ℝ := max 1 ((k : ℝ) * Real.log n * S.trace)
  let EJ (ω : Samp n k) (w : Euc k) := ecfSup icaJointCharFun μ ω w.ofLp
  let EM (ω : Samp n k) (w : Euc k) := ecfSup icaProdMarginalCharFun μ ω w.ofLp
  let cU := @continuous_uncurry_charFuns k; let cE := @continuous_emp_charFuns k n _
  obtain ⟨hmJ, hbJ⟩ := measurable_and_le_ecfSup (n := n) (μ := μ) icaJointCharFun (fun ν _ ↦ (cU
    ν).1) (fun F ↦ (cE F).1) fun ν _ ↦ norm_icaJointCharFun_le_one ν
  obtain ⟨hmM, hbM⟩ := measurable_and_le_ecfSup (n := n) (μ := μ) icaProdMarginalCharFun (fun ν _ ↦
    (cU ν).2) (fun F ↦ (cE F).2) fun ν _ ↦ norm_icaProdMarginalCharFun_le_one ν
  have hbJM (ω : Samp n k) (w : Euc k) : ‖EJ ω w + EM ω w‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (add_nonneg (ecfSup_nonneg _ _ _ _) (ecfSup_nonneg _ _ _ _))]
    linarith [hbJ ω w, hbM ω w]
  obtain ⟨hn_int, hn_mean⟩ := integrable_and_integral_norm_sq_multivariateGaussian_zero_one k
  have hJM : Integrable (fun p : Samp n k × Euc k ↦ EJ p.1 p.2 + EM p.1 p.2) (Pn.prod γ) :=
    (integrable_const (4 : ℝ)).mono' (hmJ.add hmM).aestronglyMeasurable (ae_of_all _ fun p ↦ hbJM
    p.1 p.2)
  refine ⟨hJM.integral_prod_left, fun ω ↦ csSup_le ((opNormUnitBall_nonempty k).image _)
    (forall_mem_image.2 fun F hF ↦ ?_), ?_⟩
  · have hH_int : Integrable (fun w ↦ EJ ω w + EM ω w) γ := (integrable_const (4 : ℝ)).mono'
      ((hmJ.add hmM).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _
      (hbJM ω))
    have hc_int := hn_int.mul_const (Matrix.l2OpNorm (icaSecondMoment (empM ω) id - S))
    have hμ_i := integrable_independenceScore_multivariateGaussian hmem F
    have he_i := integrable_independenceScore_multivariateGaussian
      (memLp_coord_empiricalMeasureOfFintype ω) F
    rw [expectedIndependenceScore_def, expectedIndependenceScore_def, ← integral_sub hμ_i he_i]
    refine ((Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans_eq
      (by simp_rw [Real.norm_eq_abs]; rfl))).trans ((integral_mono (hμ_i.sub he_i).abs (hH_int.add
      hc_int) fun w ↦ ?_).trans_eq (by
        dsimp only [Pi.add_apply]; rw [integral_add hH_int hc_int, integral_mul_const, hn_mean]
        rfl))
    simpa only [Pi.add_apply, Pi.sub_apply, EJ, EM, WithLp.toLp_ofLp] using
      abs_independenceScore_emp_sub_le hmem ω hF w.ofLp
  · change (∫ ω, ∫ w, (EJ ω w + EM ω w) ∂γ ∂Pn) ≤ _
    rw [integral_integral_swap (f := fun ω w ↦ EJ ω w + EM ω w) hJM]
    have htr_nn : 0 ≤ S.trace := trace_icaSecondMoment_nonneg μ
    let q : ℝ := ((k : ℝ) ^ 2) * S.trace
    refine (gaussian_weighted_log_integral_le hn htr_nn hJM.swap.integral_prod_left (α := 192 * √(q
      / n)) (by positivity) fun w ↦ ?_).trans_eq ?_
    · obtain ⟨hj_i, hj⟩ := integral_sup_icaJointCharFun_sub_le hn hmem w.ofLp
      obtain ⟨hm_i, hm⟩ := integral_sup_icaProdMarginalCharFun_sub_le hn hmem w.ofLp
      rw [WithLp.toLp_ofLp] at hj hm; set Wt : ℝ := (n : ℝ) * max 1 (‖w‖ ^ 2 * S.trace)
      have hlog_nn : 0 ≤ Real.log Wt := Real.log_nonneg
        (by have hn2 : (2 : ℝ) ≤ n := mod_cast hn; nlinarith [le_max_left 1 (‖w‖ ^ 2 * S.trace)])
      have hj' : √((k : ℝ) * S.trace * Real.log Wt / n) ≤ √(q * Real.log Wt / n) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast k.le_mul_self.trans_eq (sq k).symm) htr_nn)
        hlog_nn) (Nat.cast_nonneg n))
      refine (by
          dsimp only [EJ, EM, ecfSup, Function.comp_def, Prod.swap, q]; rw [integral_add hj_i hm_i]
          linarith [hj.trans (mul_le_mul_of_nonneg_left hj' (by positivity))] :
        _ ≤ 192 * ‖w‖ * √(q * Real.log Wt / n)).trans_eq ?_
      rw [show 192 * √(q / n) * ‖w‖ * √(Real.log Wt) = 192 * ‖w‖ * (√(q / n) * √(Real.log Wt)) by
        ring, ← Real.sqrt_mul (by positivity)]; congr 2; ring
    · rw [show 3 * (192 * √(q / n)) * √((k : ℝ) * Real.log ((n : ℝ) * Ck)) =
        576 * (√(q / n) * √((k : ℝ) * Real.log ((n : ℝ) * Ck))) by ring,
        ← Real.sqrt_mul (by positivity)]; congr 2; dsimp [q]; ring
private lemma isBigOInProbability_of_nonneg_le {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω
    i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {X Y : ∀ i, Ω i → ℝ} {r : ι → ℝ} (h0 :
    ∀ i ω, 0 ≤ X i ω) (hle : ∀ i ω, X i ω ≤ Y i ω) (hY : IsBigOInProbability P Y r) :
    IsBigOInProbability P X r := fun ε hε ↦
  let ⟨M, hM, htail⟩ := hY ε hε; ⟨M, hM, fun i ↦ (measureReal_mono fun ω hω ↦ lt_of_lt_of_le (show M
    * |r i| < |X i ω| from hω) ((abs_of_nonneg (h0 i ω)).trans_le ((hle i ω).trans (le_abs_self
    _)))).trans (htail i)⟩
private lemma mono_sqrt_div {Ω : {n : ℕ // 2 ≤ n} → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n,
    Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c₁ c₂ C : ℝ} {A B : {n : ℕ // 2
    ≤ n} → ℝ} (hX : IsBigOInProbability P X fun n ↦ c₁ * √(A n / n.1)) (hC : 0 ≤ C) (hc₂ : 0 ≤ c₂)
    (hle : ∀ n, c₁ ^ 2 * A n ≤ (C * c₂) ^ 2 * B n) : IsBigOInProbability P X fun n ↦ c₂ * √(B n /
    n.1) := hX.mono (C := C) fun n ↦ by
  have hn : (0 : ℝ) ≤ n.1 := Nat.cast_nonneg n.1
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg hc₂ (Real.sqrt_nonneg
    _)), ← mul_assoc]
  rcases lt_or_ge (A n) 0 with hAn | hAn
  · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hAn.le hn), mul_zero]
    exact mul_nonneg (mul_nonneg hC hc₂) (Real.sqrt_nonneg _)
  · rw [← Real.sqrt_sq_eq_abs c₁, ← Real.sqrt_mul (sq_nonneg c₁), ← Real.sqrt_sq (mul_nonneg hC
      hc₂), ← Real.sqrt_mul (sq_nonneg (C * c₂))]
    exact Real.sqrt_le_sqrt (((mul_div_assoc _ _ _).symm.trans_le (div_le_div_of_nonneg_right (hle
      n) hn)).trans_eq (mul_div_assoc _ _ _))
/-- Fixed-frequency uniform score convergence over `opNormUnitBall k` from covariance `O_P`. -/
theorem isBigOInProbability_sup_independenceScore_sub_of_opNorm {k : ℕ} {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) {α : ℝ} (hcov :
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ) (fun n (ω : Fin
    n.1 → Fin k → ℝ) ↦ Matrix.l2OpNorm (icaSecondMoment
    (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) id - icaSecondMoment μ
    id)) (fun n ↦ α * √((k : ℝ) * Real.log n.1 / n.1))) (t : Fin k → ℝ) :
    let S := icaSecondMoment μ id; let Ct : ℝ := max 1 (‖WithLp.toLp 2 t‖ ^ 2 * S.trace)
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ) (fun n (ω : Fin
      n.1 → Fin k → ℝ) ↦ sSup ((fun F ↦ |independenceScore μ F t - independenceScore
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F t|) ''
      opNormUnitBall k)) (fun n ↦ ‖WithLp.toLp 2 t‖ * √((k : ℝ) * max ((k : ℝ) * S.l2OpNorm) (α ^ 2)
      * Real.log (n.1 * Ct) / n.1)) := by
  dsimp only; set S := icaSecondMoment μ id; set Ct : ℝ := max 1 (‖WithLp.toLp 2 t‖ ^ 2 * S.trace)
  rcases eq_or_ne t 0 with rfl | ht_ne
  · refine isBigOInProbability_of_le_const (C := 0) fun _ _ ↦ ?_
    simp_rw [independenceScore_zero, sub_self, abs_zero, (opNormUnitBall_nonempty k).image_const,
      csSup_singleton, abs_zero, zero_mul]; exact le_rfl
  · set R : ℝ := ‖WithLp.toLp 2 t‖; set M := max ((k : ℝ) * S.l2OpNorm) (α ^ 2)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hM_nn : 0 ≤ M := le_max_of_le_right (sq_nonneg α)
    have hR_pos : 0 < R := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr ht_ne)
    let B (n : {n : ℕ // 2 ≤ n}) : ℝ := (k : ℝ) * M * Real.log (n.1 * Ct)
    have hlog_le (n : {n : ℕ // 2 ≤ n}) : 0 ≤ Real.log n.1 ∧ Real.log n.1 ≤ Real.log (n.1 * Ct) :=
      ⟨Real.log_nonneg (mod_cast (by omega : 1 ≤ n.1)), Real.log_le_log (Nat.cast_pos.mpr
      (by omega)) (le_mul_of_one_le_right (Nat.cast_nonneg n.1) (le_max_left _ _))⟩
    have hj := mono_sqrt_div (isBigOInProbability_sup_icaJointCharFun_sub hmem t) zero_le_one
      hR_pos.le (B := B) fun n ↦ by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((trace_le_card_mul_l2OpNorm S).trans (le_max_left _ (α ^ 2)))
          hk0) ((hlog_le n).1.trans (hlog_le n).2)) (sq_nonneg R)
    have hp := mono_sqrt_div (isBigOInProbability_sup_icaProdMarginalCharFun_sub hmem t) zero_le_one
      hR_pos.le (B := B) fun n ↦ by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul
          ((by ring : ((k : ℝ) ^ 2) * S.l2OpNorm = (k : ℝ) * ((k : ℝ) * S.l2OpNorm)).trans_le
          (mul_le_mul_of_nonneg_left (le_max_left _ (α ^ 2)) hk0)) (hlog_le n).2 (hlog_le n).1
          (mul_nonneg hk0 hM_nn)) (sq_nonneg R)
    have hc := mono_sqrt_div (hcov.smul (R ^ 2)) (inv_nonneg.mpr hR_pos.le) hR_pos.le (B := B) fun n
      ↦ by
        rw [inv_mul_cancel₀ hR_pos.ne', one_pow, one_mul]
        exact (by ring : α ^ 2 * ((k : ℝ) * Real.log n.1) = ((k : ℝ) * α ^ 2) * Real.log n.1
          ).trans_le (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hk0)
          (hlog_le n).2 (hlog_le n).1 (mul_nonneg hk0 hM_nn))
    exact isBigOInProbability_of_nonneg_le (fun _ _ ↦ Real.sSup_nonneg <| forall_mem_image.2 fun _ _
      ↦ abs_nonneg _) (fun _ ω ↦ csSup_le ((opNormUnitBall_nonempty k).image _) <|
      forall_mem_image.2 fun _ hF ↦ abs_independenceScore_emp_sub_le hmem ω hF t) ((hj.add hp).add
      hc)
/-- Gaussian-averaged uniform score convergence over `opNormUnitBall k` from covariance `O_P`. -/
theorem isBigOInProbability_sup_expectedIndependenceScore_sub_of_opNorm {k : ℕ} {μ : Measure (Fin k
    → ℝ)} [IsProbabilityMeasure μ] (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) {α : ℝ} (hcov :
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ) (fun n (ω : Fin
    n.1 → Fin k → ℝ) ↦ Matrix.l2OpNorm (icaSecondMoment
    (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) id - icaSecondMoment μ
    id)) (fun n ↦ α * √((k : ℝ) * Real.log n.1 / n.1))) :
    let S := icaSecondMoment μ id
    let Ck := fun n : {n : ℕ // 2 ≤ n} ↦ max (1 : ℝ) ((k : ℝ) * Real.log n.1 * S.trace)
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ) (fun n (ω : Fin
      n.1 → Fin k → ℝ) ↦ sSup ((fun F ↦ |expectedIndependenceScore μ F - expectedIndependenceScore
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F|) '' opNormUnitBall
      k)) (fun n ↦ √(((k : ℝ) ^ 2) * max ((k : ℝ) * S.l2OpNorm) (α ^ 2) * (Real.log (n.1 * Ck n)) ^
      2 / n.1)) := by
  dsimp only; set S := icaSecondMoment μ id; set M := max ((k : ℝ) * S.l2OpNorm) (α ^ 2)
  set Ck := fun n : {n : ℕ // 2 ≤ n} ↦ max (1 : ℝ) ((k : ℝ) * Real.log n.1 * S.trace)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine isBigOInProbability_of_le_const (C := 0) fun _ _ ↦ ?_
    simp_rw [expectedIndependenceScore_def, independenceScore_of_subsingleton, integral_zero,
      sub_self, abs_zero, (opNormUnitBall_nonempty 0).image_const, csSup_singleton, abs_zero,
      zero_mul]; exact le_rfl
  · let L (n : {n : ℕ // 2 ≤ n}) : ℝ := Real.log (n.1 * Ck n)
    let B (n : {n : ℕ // 2 ≤ n}) : ℝ := ((k : ℝ) ^ 2) * M * (L n) ^ 2
    let X (n : {n : ℕ // 2 ≤ n}) (ω : Samp n.1 k) := avgECFDiscrepancy μ ω
    let gb (n : {n : ℕ // 2 ≤ n}) := gaussian_avg_ecf_bounds n.2 hmem
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hM_nn : 0 ≤ M := le_max_of_le_right (sq_nonneg α)
    have hL_bd (n : {n : ℕ // 2 ≤ n}) : Real.log 2 ≤ L n ∧ Real.log n.1 ≤ L n := by
      have hn2 : (2 : ℝ) ≤ n.1 := mod_cast n.2; exact ⟨Real.log_le_log zero_lt_two (by
        nlinarith [le_max_left (1 : ℝ) ((k : ℝ) * Real.log n.1 * S.trace)]),
        Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) (le_max_left _ _))⟩
    have hE_op := mono_sqrt_div (isBigOInProbability_of_integral_abs_le (C := 576) (X := X) (r :=
      fun n : {n : ℕ // 2 ≤ n} ↦ 1 * √(((k : ℝ) ^ 3) * S.trace * L n / n.1)) (fun n ↦ (gb n).1.abs)
      fun n ↦ by
        simp_rw [X, one_mul, abs_of_nonneg (avgECFDiscrepancy_nonneg μ _), abs_of_nonneg
          (Real.sqrt_nonneg _)]; exact (gb n).2.2)
      (C := √((k : ℝ) / Real.log 2)) (by positivity) zero_le_one (B := B) fun n ↦ by
        rw [one_pow, one_mul, mul_one, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀
          hlog2]
        have hL_nn : 0 ≤ L n := hlog2.le.trans (hL_bd n).1
        have h1 : S.trace * (L n * Real.log 2) ≤ M * (L n) ^ 2 := by
          rw [sq (L n)]
          exact mul_le_mul ((trace_le_card_mul_l2OpNorm S).trans (le_max_left _ (α ^ 2)))
            (mul_le_mul_of_nonneg_left (hL_bd n).1 hL_nn) (mul_nonneg hL_nn hlog2.le) hM_nn
        dsimp [B]; nlinarith [mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg k) 3)]
    have hcov_op := mono_sqrt_div (hcov.smul (k : ℝ)) (C := 1 / √(Real.log 2)) (by positivity)
      zero_le_one (B := B) fun n ↦ by
        obtain ⟨hL_ge, hn_le⟩ := hL_bd n
        have hlog_nn : 0 ≤ Real.log n.1 := Real.log_nonneg (mod_cast (by omega : 1 ≤ n.1))
        rw [mul_one, div_pow, one_pow, Real.sq_sqrt hlog2.le, one_div_mul_eq_div, le_div_iff₀ hlog2]
        have h1 : α ^ 2 * (Real.log 2 * Real.log n.1) ≤ M * (L n) ^ 2 := by
          rw [sq (L n)]; exact mul_le_mul (le_max_right ((k : ℝ) * S.l2OpNorm) (α ^ 2)) (mul_le_mul
            hL_ge hn_le hlog_nn (hlog2.le.trans hL_ge)) (mul_nonneg hlog2.le hlog_nn) hM_nn
        have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast k.le_mul_self.trans_eq (sq k).symm
        dsimp [B]; nlinarith [mul_le_mul hk_sq h1 (mul_nonneg (sq_nonneg α) (mul_nonneg hlog2.le
          hlog_nn)) (sq_nonneg (k : ℝ))]
    simpa only [one_mul] using isBigOInProbability_of_nonneg_le (fun _ _ ↦ Real.sSup_nonneg <|
      forall_mem_image.2 fun _ _ ↦ abs_nonneg _) (fun n ω ↦ (gb n).2.1 ω) (hE_op.add hcov_op)
private lemma max_opNorm_eq {k : ℕ} (S : Mat k) (σ : ℝ≥0) : max ((k : ℝ) * S.l2OpNorm) (((σ : ℝ) ^ 2
    * S.l2OpNorm) ^ 2) = S.l2OpNorm * max (k : ℝ) ((σ : ℝ) ^ 4 * S.l2OpNorm) := by
  rw [show ((σ : ℝ) ^ 2 * S.l2OpNorm) ^ 2 = S.l2OpNorm * ((σ : ℝ) ^ 4 * S.l2OpNorm) by ring,
    mul_comm (k : ℝ), ← mul_max_of_nonneg _ _ S.l2OpNorm_nonneg]
/-- Fixed-frequency uniform `O_P` bound for `independenceScore` under `IsSubgaussianCovObs`. -/
theorem isBigOInProbability_sup_independenceScore_sub {k : ℕ} {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] {σ : ℝ≥0} (hsub : IsSubgaussianCovObs μ id σ) (t : Fin k → ℝ) :
    let S := icaSecondMoment μ id; let Ct : ℝ := max 1 (‖WithLp.toLp 2 t‖ ^ 2 * S.trace)
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ) (fun n (ω : Fin
      n.1 → Fin k → ℝ) ↦ sSup ((fun F ↦ |independenceScore μ F t - independenceScore
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F t|) ''
      opNormUnitBall k)) (fun n ↦ ‖WithLp.toLp 2 t‖ * √((k : ℝ) * S.l2OpNorm * max (k : ℝ) ((σ : ℝ)
      ^ 4 * S.l2OpNorm) * Real.log (n.1 * Ct) / n.1)) := by
  dsimp only; refine (isBigOInProbability_sup_independenceScore_sub_of_opNorm hsub.memLp_coord
    (isBigOInProbability_l2OpNorm_sampleSecondMoment_sub_log hsub) t).mono (C := 1) fun n ↦ ?_
  rw [one_mul]; refine le_of_eq (congrArg abs ?_); congr 2; rw [max_opNorm_eq]; ring
/-- Finite-sample high-probability tail bound for the uniform `expectedIndependenceScore` error. -/
theorem sup_expectedIndependenceScore_sub_tail {k n : ℕ} (hn : 2 ≤ n) {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] {σ : ℝ≥0} (hsub : IsSubgaussianCovObs μ id σ) {δ : ℝ} (hδ : 0 < δ) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    let S := icaSecondMoment μ id; let Ck : ℝ := max 1 ((k : ℝ) * Real.log n * S.trace)
    let x : ℝ := 2 * (k : ℝ) * Real.log 9 + max 1 (Real.log (4 / δ))
    (Measure.pi fun _ : Fin n ↦ μ).real {ω : Fin n → Fin k → ℝ | (1152 / δ) * √(((k : ℝ) ^ 3) *
      S.trace * Real.log (n * Ck) / n) + 360 * (k : ℝ) * (σ : ℝ) ^ 2 * S.l2OpNorm * (√(x / n) + x /
      n) < sSup ((fun F ↦ |expectedIndependenceScore μ F - expectedIndependenceScore
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F|) '' opNormUnitBall
      k)} ≤ δ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega); dsimp only
  set S := icaSecondMoment μ id; set Ck : ℝ := max 1 ((k : ℝ) * Real.log n * S.trace)
  set t₀ : ℝ := max 1 (Real.log (4 / δ)); set x : ℝ := 2 * (k : ℝ) * Real.log 9 + t₀
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set Pn : Measure (Fin n → Fin k → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  obtain ⟨hE_int, hE_pt, hE_mean⟩ := gaussian_avg_ecf_bounds hn hsub.memLp_coord
  set B : ℝ := 576 * √(((k : ℝ) ^ 3) * S.trace * Real.log (n * Ck) / n)
  set τ₁ : ℝ := (1152 / δ) * √(((k : ℝ) ^ 3) * S.trace * Real.log (n * Ck) / n)
  have hτ₁_eq : τ₁ = (2 / δ) * B := by dsimp [τ₁, B]; ring
  have hmarkov : Pn.real {ω | τ₁ < avgECFDiscrepancy μ ω} ≤ δ / 2 := by
    rcases eq_or_lt_of_le (by positivity : 0 ≤ B) with hB0 | hB_pos
    · have hae0 := (integral_eq_zero_iff_of_nonneg (avgECFDiscrepancy_nonneg μ) hE_int).mp
        (le_antisymm (hE_mean.trans_eq hB0.symm) (integral_nonneg (avgECFDiscrepancy_nonneg μ)))
      have h0 : Pn {ω | τ₁ < avgECFDiscrepancy μ ω} = 0 := measure_mono_null (fun ω (hω : τ₁ <
        avgECFDiscrepancy μ ω) ↦ ne_of_gt (by simpa [hτ₁_eq, ← hB0] using hω)) (ae_iff.mp hae0)
      simp only [Measure.real, h0, ENNReal.toReal_zero]; positivity
    · have hτ₁_pos : 0 < τ₁ := by rw [hτ₁_eq]; positivity
      exact le_of_mul_le_mul_left (((mul_le_mul_of_nonneg_left (measureReal_mono fun _ hω ↦ le_of_lt
        (show τ₁ < _ from hω)) hτ₁_pos.le).trans ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _
        (avgECFDiscrepancy_nonneg μ)) hE_int τ₁).trans hE_mean)).trans_eq
        (by rw [hτ₁_eq]; field_simp [hδ.ne'])) hτ₁_pos
  set τ₂ : ℝ := 360 * (k : ℝ) * (σ : ℝ) ^ 2 * S.l2OpNorm * (√(x / n) + x / n)
  let D (ω : Fin n → Fin k → ℝ) := Matrix.l2OpNorm (icaSecondMoment (empM ω) id - S)
  have hcov_tail : Pn.real {ω | τ₂ < (k : ℝ) * D ω} ≤ δ / 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show {ω : Fin n → Fin 0 → ℝ | τ₂ < ((0 : ℕ) : ℝ) * D ω} = ∅ by ext; simp [τ₂],
        measureReal_empty]; positivity
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have htail := l2OpNorm_sampleSecondMoment_sub_tail (k := k) (n := n) (by omega) hsub ht₀_pos
      rw [show {ω | τ₂ < (k : ℝ) * D ω} =
        {ω | 360 * (σ : ℝ) ^ 2 * S.l2OpNorm * (√(x / n) + x / n) < D ω} by
        ext ω; simp only [Set.mem_ofPred_eq, show τ₂ = (k : ℝ) *
          (360 * (σ : ℝ) ^ 2 * S.l2OpNorm * (√(x / n) + x / n)) by dsimp [τ₂]; ring,
          mul_lt_mul_iff_right₀ hk_pos]]
      exact htail.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _
        _))) zero_le_two).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ)]; field_simp [hδ.ne']; ring))
  exact (measureReal_mono fun ω hω ↦ by
      by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      linarith [hE_pt ω, show τ₁ + τ₂ < _ from hω]).trans
    ((measureReal_union_le _ _).trans ((add_le_add hmarkov hcov_tail).trans_eq (add_halves δ)))
/-- Uniform `O_P` bound for `expectedIndependenceScore` over `opNormUnitBall k`. -/
theorem isBigOInProbability_sup_expectedIndependenceScore_sub {k : ℕ} {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] {σ : ℝ≥0} (hsub : IsSubgaussianCovObs μ id σ) :
    let S := icaSecondMoment μ id
    let Ck := fun n : {n : ℕ // 2 ≤ n} ↦ max (1 : ℝ) ((k : ℝ) * Real.log n.1 * S.trace)
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ) (fun n (ω : Fin
      n.1 → Fin k → ℝ) ↦ sSup ((fun F ↦ |expectedIndependenceScore μ F - expectedIndependenceScore
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k → ℝ)) F|) '' opNormUnitBall
      k)) (fun n ↦ √(((k : ℝ) ^ 2) * S.l2OpNorm * max (k : ℝ) ((σ : ℝ) ^ 4 * S.l2OpNorm) * (Real.log
      (n.1 * Ck n)) ^ 2 / n.1)) := by
  dsimp only; refine (isBigOInProbability_sup_expectedIndependenceScore_sub_of_opNorm
    hsub.memLp_coord (isBigOInProbability_l2OpNorm_sampleSecondMoment_sub_log hsub)).mono (C := 1)
    fun n ↦ ?_
  rw [one_mul]; refine le_of_eq (congrArg abs ?_); congr 1; rw [max_opNorm_eq]; ring
/-- Uniform `expectedIndependenceScore` `O_P` bound for `IsNoisyICAModel` with sub-Gaussian `z`. -/
theorem IsNoisyICAModel.isBigOInProbability_sup_expectedIndependenceScore_sub {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k →
    ℝ} {V : Matrix (Fin k) (Fin k) ℝ} (h : IsNoisyICAModel P B z g x V) {c : Fin k → ℝ≥0} (hz : ∀ i,
    HasSubgaussianMGF (fun ω ↦ z ω i) (c i) P) :
    let S := icaSecondMoment P x; let σ : ℝ≥0 := NNReal.sqrt (max 1
      (Finset.univ.sup fun i : Fin k ↦ c i / (icaSourceVar P z i).toNNReal))
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ P.map x) (fun n (ω
      : Fin n.1 → Fin k → ℝ) ↦ sSup ((fun F ↦ |expectedIndependenceScore (P.map x) F -
      expectedIndependenceScore (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin k →
      ℝ)) F|) '' opNormUnitBall k)) (fun n ↦ √(((k : ℝ) ^ 2) * S.l2OpNorm * max (k : ℝ) ((σ : ℝ) ^ 4
      * S.l2OpNorm) * (Real.log (n.1 * max (1 : ℝ) ((k : ℝ) * Real.log n.1 * S.trace))) ^ 2 / n.1))
      := by
  obtain ⟨_, -⟩ := isNoisyICAModel_iff.mp h
  have hx : AEMeasurable x P := h.measurable_obs.aemeasurable
  have : IsProbabilityMeasure (P.map x) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hx MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  simpa [icaSecondMoment_map_id hx] using
    Papers.arxiv_2401_08468.isBigOInProbability_sup_expectedIndependenceScore_sub
    ((h.isSubgaussianCovObs hz).map_id hx)
private lemma tendsto_log_sq_div_subtype_atTop {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Tendsto (fun n
    : {n : ℕ // 2 ≤ n} ↦ √(a * (Real.log (n.1 * max 1 (b * Real.log n.1))) ^ 2 / n.1)) atTop (𝓝 0)
    := by
  have hval : Tendsto (fun n : {n : ℕ // 2 ≤ n} ↦ (n.1 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp <| Filter.tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨⟨max
    2 N, le_max_left _ _⟩, fun n hn ↦ (le_max_right 2 N).trans hn⟩
  have hlim : Tendsto (fun n : {n : ℕ // 2 ≤ n} ↦ √((9 * a) * ((Real.log n.1) ^ 2 / n.1))) atTop (𝓝
    0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hval).const_mul (9 * a))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Filter.eventually_atTop.mpr ⟨⟨max 2 (Nat.ceil (1 + b)), le_max_left _ _⟩, fun n hn ↦
    Real.sqrt_le_sqrt ?_⟩) hlim
  set m : ℝ := max 1 (b * Real.log n.1); have hn1 : (1 : ℝ) ≤ n.1 := mod_cast (by omega : 1 ≤ n.1)
  have hb_le : 1 + b ≤ n.1 := (Nat.le_ceil _).trans (mod_cast (le_max_right 2 _).trans hn)
  have hmax : m ≤ (n.1 : ℝ) ^ 2 := max_le (by nlinarith) (by
    nlinarith [mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by linarith)).trans
      (by linarith) : Real.log n.1 ≤ n.1) hb, mul_le_mul_of_nonneg_right hb_le
      (by linarith : (0 : ℝ) ≤ n.1)])
  have hlog_le : Real.log ((n.1 : ℝ) * m) ≤ 3 * Real.log n.1 := (Real.log_le_log
    (by positivity [le_max_left 1 (b * Real.log n.1)])
      (by nlinarith [mul_le_mul_of_nonneg_left hmax (by linarith : (0 : ℝ) ≤ n.1)] :
        (n.1 : ℝ) * m ≤ (n.1 : ℝ) ^ (3 : ℕ))).trans_eq (by rw [Real.log_pow]; norm_cast)
  have hsq : (Real.log ((n.1 : ℝ) * m)) ^ 2 ≤ 9 * (Real.log n.1) ^ 2 := (pow_le_pow_left₀
    (Real.log_nonneg (by nlinarith [le_max_left 1 (b * Real.log n.1)])) hlog_le 2).trans_eq
    (by ring)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq ha) (by linarith)).trans_eq
    (by ring)
/-- Asymptotic excess-score consistency of `metaSelectExact` under `IsSubgaussianCovObs`. -/
theorem tendsto_prob_metaSelectExact_lt {k m : ℕ} (hm : 1 ≤ m) {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] {σ : ℝ≥0} (hsub : IsSubgaussianCovObs μ id σ) (candB : Fin m → Matrix
    (Fin k) (Fin k) ℝ) (hcand : ∀ j : Fin m, (candB j)⁻¹ ∈ opNormUnitBall k) (i₀ : Fin m) {γ : ℝ}
    (hγ : 0 < γ) : Tendsto (fun n : {n : ℕ // 2 ≤ n} ↦ (Measure.pi fun _ : Fin n.1 ↦ μ).real {ω :
    Fin n.1 → Fin k → ℝ | expectedIndependenceScore μ (metaSelectExact hm candB ω)⁻¹ <
    expectedIndependenceScore μ (candB i₀)⁻¹ + γ}) atTop (𝓝 1) := by
  set S := icaSecondMoment μ id; have hS_nn : 0 ≤ S.l2OpNorm := S.l2OpNorm_nonneg
  set Ck := fun n : {n : ℕ // 2 ≤ n} ↦ max (1 : ℝ) ((k : ℝ) * Real.log n.1 * S.trace)
  let a : ℝ := ((k : ℝ) ^ 2) * S.l2OpNorm * max (k : ℝ) ((σ : ℝ) ^ 4 * S.l2OpNorm)
  set r : {n : ℕ // 2 ≤ n} → ℝ := fun n ↦ √(a * (Real.log (n.1 * Ck n)) ^ 2 / n.1)
  have hr_zero : Tendsto r atTop (𝓝 0) := (tendsto_log_sq_div_subtype_atTop (a := a) (b := (k : ℝ) *
    S.trace) (by positivity) (mul_nonneg (Nat.cast_nonneg k) (trace_icaSecondMoment_nonneg
    μ))).congr fun n ↦ by
      dsimp only [r, Ck]
      rw [show (k : ℝ) * Real.log n.1 * S.trace = (k : ℝ) * S.trace * Real.log n.1 by ring]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, _, hM_tail⟩ := isBigOInProbability_sup_expectedIndependenceScore_sub hsub (ε / 2)
    (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <|
    (show Tendsto (fun n ↦ M * |r n|) atTop (𝓝 0) by simpa using hr_zero.abs.const_mul M).eventually
      (gt_mem_nhds (by positivity : 0 < γ / 2))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let Pn : Measure (Samp n.1 k) := Measure.pi fun _ : Fin n.1 ↦ μ
  let good : Set (Samp n.1 k) := {ω | expectedIndependenceScore μ (metaSelectExact hm candB ω)⁻¹ <
    expectedIndependenceScore μ (candB i₀)⁻¹ + γ}
  let bad : Set (Samp n.1 k) := {ω | M * |r n| < |supExpSub μ ω|}
  have huniv : Set.univ ⊆ good ∪ bad := fun ω _ ↦ or_iff_not_imp_right.mpr fun hB ↦ by
    simp only [bad, Set.mem_ofPred_eq, not_lt, abs_of_nonneg (Real.sSup_nonneg <| forall_mem_image.2
      fun _ _ ↦ abs_nonneg _)] at hB
    have hmeta := expectedIndependenceScore_metaSelectExact_le hm μ candB ω (fun j ↦ (le_csSup ⟨4,
      forall_mem_image.2 fun G _ ↦ abs_expectedIndependenceScore_sub_le_four hsub.memLp_coord
      (memLp_coord_empiricalMeasureOfFintype ω) G⟩ ⟨(candB j)⁻¹, hcand j, rfl⟩).trans hB) i₀
    change expectedIndependenceScore μ (metaSelectExact hm candB ω)⁻¹ < _; linarith [hN₀ n hn]
  have hsum := (probReal_univ (μ := Pn)).symm.le.trans ((measureReal_mono huniv).trans
    (measureReal_union_le good bad))
  have hle1 : Pn.real good ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hM_tail n, half_lt_self hε]
/-- Exact argmin selection consistency of `metaSelectExact` under a strict score gap `γ > 0`. -/
theorem tendsto_prob_metaSelectExact_eq_of_gap {k m : ℕ} (hm : 1 ≤ m) {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] {σ : ℝ≥0} (hsub : IsSubgaussianCovObs μ id σ) (candB : Fin m → Matrix
    (Fin k) (Fin k) ℝ) (hcand : ∀ j : Fin m, (candB j)⁻¹ ∈ opNormUnitBall k) (i₀ : Fin m) {γ : ℝ}
    (hγ : 0 < γ) (hgap : ∀ j : Fin m, j ≠ i₀ → expectedIndependenceScore μ (candB i₀)⁻¹ + γ ≤
    expectedIndependenceScore μ (candB j)⁻¹) : Tendsto (fun n : {n : ℕ // 2 ≤ n} ↦ (Measure.pi fun _
    : Fin n.1 ↦ μ).real {ω : Fin n.1 → Fin k → ℝ | metaSelectExact hm candB ω = candB i₀}) atTop (𝓝
    1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_prob_metaSelectExact_lt hm hsub candB
    hcand i₀ hγ) tendsto_const_nhds (fun _ ↦ measureReal_mono fun ω hω ↦ ?_) fun _ ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  let hmin := Finset.exists_min_image Finset.univ
    (fun j ↦ expectedIndependenceScore (empM ω) (candB j)⁻¹) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmeta : metaSelectExact hm candB ω = candB hmin.choose := metaSelectExact_def hm candB ω
  by_cases hj : hmin.choose = i₀
  · simp only [Set.mem_ofPred_eq]; rw [hmeta, hj]
  · exfalso; have hg := hgap hmin.choose hj; simp only [Set.mem_ofPred_eq, hmeta] at hω; linarith
/-- Multi-source (`k = 2`) Rademacher noisy ICA witness (`V = 1`) for uniform convergence. -/
theorem rademacher_uniform_convergence_and_meta_witness :
    let P := noisyICAMeasure (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) 1
    let x := noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ); let μ := P.map x
    let S := icaSecondMoment μ id
    let Pn := fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ
    let emp {n : ℕ} [Nonempty (Fin n)] (ω : Fin n → Fin 2 → ℝ) : Measure (Fin 2 → ℝ) :=
      TauCeti.Probability.empiricalMeasureOfFintype ω
    let F₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 5 : ℝ), 4 / 5], ![4 / 5, -3 / 5]]
    let candB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ if j = 0 then 1 else F₁
    IsNoisyICAModel P 1 noisyICASource noisyICANoise x 1 ∧ IsSubgaussianCovObs μ id 1 ∧
    0 < S.l2OpNorm ∧ F₁ ∈ opNormUnitBall 2 ∧ 0 < expectedIndependenceScore μ F₁ ∧
    (∃ t₀ : Fin 2 → ℝ, independenceScore μ F₁ t₀ ≠ 0 ∧
      let Ct₀ : ℝ := max 1 (‖WithLp.toLp 2 t₀‖ ^ 2 * S.trace)
      IsBigOInProbability Pn (fun n ω ↦ sSup ((fun F ↦ |independenceScore μ F t₀ - independenceScore
        (emp ω) F t₀|) '' opNormUnitBall 2)) (fun n ↦ ‖WithLp.toLp 2 t₀‖ * √((2 : ℝ) * S.l2OpNorm *
        max (2 : ℝ) S.l2OpNorm * Real.log (n.1 * Ct₀) / n.1))) ∧
    IsBigOInProbability Pn (fun n ω ↦ sSup ((fun F ↦ |expectedIndependenceScore μ F -
      expectedIndependenceScore (emp ω) F|) '' opNormUnitBall 2)) (fun n ↦ √(((2 : ℝ) ^ 2) *
      S.l2OpNorm * max (2 : ℝ) S.l2OpNorm * (Real.log (n.1 * max 1 ((2 : ℝ) * Real.log n.1 *
      S.trace))) ^ 2 / n.1)) ∧
    Tendsto (fun n : {n : ℕ // 2 ≤ n} ↦ (Pn n).real {ω : Fin n.1 → Fin 2 → ℝ | metaSelectExact
      (by decide : 1 ≤ 2) candB ω = 1}) atTop (𝓝 1) := by
  intro P x μ S Pn emp F₁ candB
  have hmodel := isNoisyICAModel_rademacher (k := 2) isUnit_one Matrix.PosSemidef.one
  have hsub := isSubgaussianCovObs_map_noisyICAObs_rademacher (k := 2) isUnit_one
    Matrix.PosSemidef.one
  have hx : AEMeasurable x P := hmodel.measurable_obs.aemeasurable
  have : IsProbabilityMeasure P := (isNoisyICAModel_iff.mp hmodel).1
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply_of_aemeasurable hx MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hS_pos : 0 < S.l2OpNorm := (show 0 < S 0 0 by
      rw [show S = icaSecondMoment P x from icaSecondMoment_map_id hx, hmodel.secondMoment_eq]
      simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.add_apply,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; linarith [hmodel.sourceVar_pos 0]).trans_le
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using S.norm_entry_le_l2OpNorm 0 0))
  have hF₁_sq : F₁ * F₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hF₁_inv : F₁⁻¹ = F₁ := Matrix.inv_eq_right_inv hF₁_sq
  have hone_inv : (1 : Mat 2)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hF₁_unit : IsUnit F₁ := ⟨⟨F₁, F₁, hF₁_sq, hF₁_sq⟩, rfl⟩
  have hF₁_ball : F₁ ∈ opNormUnitBall 2 := by
    rw [mem_opNormUnitBall_iff, Matrix.l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_; rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_eq ?_)
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, F₁, Matrix.mulVec, dotProduct]; ring
  have hF₁_np : ¬ ∃ D : Mat 2, IsPermutedDiag D ∧ F₁ = D * (1 : Mat 2)⁻¹ := by
    rintro ⟨_, hD, hFD⟩; obtain ⟨e, _, rfl⟩ := isPermutedDiag_iff.mp hD
    rcases eq_or_ne (0 : Fin 2) (e 0) with h | h
    · simpa [F₁, hone_inv, show (1 : Fin 2) ≠ e 0 by omega] using congr_fun (congr_fun hFD 0) 1
    · simpa [F₁, hone_inv, h] using congr_fun (congr_fun hFD 0) 0
  have hexp_pos : 0 < expectedIndependenceScore μ F₁ := lt_of_le_of_ne
    (expectedIndependenceScore_nonneg μ F₁) (Ne.symm (mt
    (hmodel.expectedIndependenceScore_eq_zero_iff hF₁_unit).mp hF₁_np))
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin 2 → ℝ, independenceScore μ F₁ t₀ ≠ 0 := by
    by_contra! hall; exact hF₁_np ((hmodel.independenceScore_eq_zero_iff hF₁_unit).mp hall)
  have hcand_ball (j : Fin 2) : (candB j)⁻¹ ∈ opNormUnitBall 2 := by
    fin_cases j <;> [simp [candB, hone_inv]; simpa [candB, hF₁_inv] using hF₁_ball]
  refine ⟨hmodel, hsub, hS_pos, hF₁_ball, hexp_pos, ⟨t₀, ht₀, ?_⟩, ?_, ?_⟩
  · simpa [NNReal.coe_one, emp] using isBigOInProbability_sup_independenceScore_sub hsub t₀
  · simpa [NNReal.coe_one, emp] using isBigOInProbability_sup_expectedIndependenceScore_sub hsub
  · exact tendsto_prob_metaSelectExact_eq_of_gap (by decide : 1 ≤ 2) hsub candB hcand_ball 0
      hexp_pos fun j hj ↦ by
        fin_cases j; · contradiction
        dsimp [candB]; rw [hone_inv, hF₁_inv, (hmodel.expectedIndependenceScore_eq_zero_iff
          isUnit_one).mpr ⟨1, isPermutedDiag_iff.mpr ⟨Equiv.refl _, 1, by
            ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
          by rw [hone_inv, Matrix.mul_one]⟩, zero_add]
end Papers.arxiv_2401_08468

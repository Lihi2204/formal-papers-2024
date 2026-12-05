module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v1),
   https://arxiv.org/abs/2407.12225v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Papers.arxiv_2407_12225.Defs
public import Papers.arxiv_2407_12225.Separation
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
/-!
# Sub-Gaussian Norm Concentration and Averaged Moment Generating Function (`arXiv:2407.12225v1`)

Section V and Appendices A–D of Jafarpour, Liu, and Chen (`arXiv:2407.12225v1`), covering
`\label{def: subG}`, and
`amgfRadialProfile`. -/
public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2407_12225
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1
private lemma nontrivial_euc (n : ℕ) [NeZero n] : Nontrivial (Euc n) := ⟨0,
  EuclideanSpace.single 0 1, fun h ↦ zero_ne_one (congrArg (fun x : Euc n ↦ x.ofLp 0) h)⟩
private lemma mk_unit_sphere {n : ℕ} {u : Euc n} (hu : u ≠ 0) : ‖u‖⁻¹ • u ∈ Sph n :=
  by have hp := norm_pos_iff.mpr hu; rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
    Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
private lemma hasSubgaussianMGF_zero_inner {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (Y : Ω → Euc n) (σ : ℝ) :
    HasSubgaussianMGF (fun ω ↦ ⟪(0 : Euc n), Y ω⟫_ℝ)
      (‖(0 : Euc n)‖₊ ^ 2 * ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  rw [show (fun ω ↦ ⟪(0 : Euc n), Y ω⟫_ℝ) = 0 from funext fun _ ↦ by simp,
    show (‖(0 : Euc n)‖₊ ^ 2 * ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = 0 from
      NNReal.eq (by change ‖(0 : Euc n)‖ ^ 2 * σ ^ 2 = 0; simp)]
  exact HasSubgaussianMGF.fun_zero
/-- Equivalence between `IsSubgaussianVec` and zero mean plus unit-sphere MGF upper bounds. -/
theorem isSubgaussianVec_iff_mean_zero_and_sphere_mgf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    IsSubgaussianVec X ⟨σ ^ 2, sq_nonneg σ⟩ P ↔ (∫ ω, X ω ∂P = 0) ∧
      (∀ lam : ℝ, ∀ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Integrable (fun ω ↦ Real.exp (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), X ω⟫_ℝ)) P ∧
          ∫ ω, Real.exp (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), X ω⟫_ℝ) ∂P ≤
            Real.exp (lam ^ 2 * σ ^ 2 / 2)) := by
  refine ⟨fun hX ↦ ?_, fun ⟨_, hmgf⟩ u ↦ ?_⟩
  · have hcoord := hX.hasSubgaussianMGF_coord_euclideanSpace
    have hX_int : Integrable X P := by
      rw [show X = fun ω ↦ ∑ i : Fin n, (X ω).ofLp i • EuclideanSpace.single i (1 : ℝ) from by
        ext ω j; simp [EuclideanSpace.single, Pi.single_apply]]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).integrable.smul_const _
    refine ⟨?_, fun lam ℓ ↦ ?_⟩
    · ext i; let proj : Euc n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
      change proj (∫ ω, X ω ∂P) = (0 : Euc n).ofLp i
      rw [← proj.integral_comp_comm hX_int]; exact (hcoord i).integral_eq_zero
    · have hℓ := hX.hasSubgaussianMGF_inner_of_norm_le_one (mem_sphere_zero_iff_norm.mp ℓ.2).le
      have hmgf := hℓ.mgf_le lam; dsimp only [mgf] at hmgf
      exact ⟨hℓ.integrable_exp_mul lam,
        hmgf.trans_eq (by congr 1; change (σ ^ 2 : ℝ) * lam ^ 2 / 2 = _; ring)⟩
  · by_cases hu : u = 0
    · subst hu; exact hasSubgaussianMGF_zero_inner X σ
    · let ℓ : Sph n := ⟨‖u‖⁻¹ • u, mk_unit_sphere hu⟩
      have hu_eq : ∀ t ω, t * ⟪u, X ω⟫_ℝ = (t * ‖u‖) * ⟪(ℓ : Euc n), X ω⟫_ℝ := fun t ω ↦ by
        simp only [ℓ, real_inner_smul_left]; field_simp [(norm_pos_iff.mpr hu).ne']
      refine ⟨fun t ↦ by simpa only [hu_eq t] using (hmgf (t * ‖u‖) ℓ).1, fun t ↦ ?_⟩
      dsimp only [mgf]; simp_rw [hu_eq t]; exact (hmgf (t * ‖u‖) ℓ).2.trans_eq (by
        congr 1; change (t * ‖u‖) ^ 2 * σ ^ 2 / 2 = (‖u‖ ^ 2 * σ ^ 2) * t ^ 2 / 2; ring)
/-- Sub-Gaussian Euclidean norm concentration. -/
theorem lemma_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} {σ δ ε : ℝ} (hσ : 0 ≤ σ)
    (hX : IsSubgaussianVec X ⟨σ ^ 2, sq_nonneg σ⟩ P) (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    P.real {ω | ‖X ω‖ ≤ σ * Real.sqrt (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ))} ≥ 1 - δ := by
  let r : ℝ := σ * Real.sqrt (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ))
  change 1 - δ ≤ P.real {ω | ‖X ω‖ ≤ r}
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [show (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 from
      NNReal.eq (by change (0 : ℝ) ^ 2 = 0; ring)] at hX
    have hnull : P {ω | r < ‖X ω‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_all_iff.mpr fun i : Fin n ↦
        (hX.hasSubgaussianMGF_coord_euclideanSpace i).ae_eq_zero_of_hasSubgaussianMGF_zero]
        with ω hω; simp [show X ω = 0 from by ext i; exact hω i, r]
    rw [show {ω | ‖X ω‖ ≤ r} = {ω | r < ‖X ω‖}ᶜ by ext ω; simp [not_lt],
      probReal_compl_eq_one_sub₀ (NullMeasurableSet.of_null hnull)]
    simp only [Measure.real, hnull, ENNReal.toReal_zero, sub_zero]; linarith [hδ.1]
  · rw [show {ω | ‖X ω‖ ≤ r} = {ω | r < ‖X ω‖}ᶜ by ext ω; simp [not_lt],
      probReal_compl_eq_one_sub₀ (show NullMeasurableSet {ω | r < ‖X ω‖} P from
        hX.integrable_norm_euclideanSpace.aestronglyMeasurable.aemeasurable.nullMeasurable
          measurableSet_Ioi)]
    let ε₀ : ℝ≥0 := ⟨ε, hε.1.le⟩
    obtain ⟨N, hNne, hNsub, hcover, hcard⟩ := exists_finset_isCover_closedBall_card_le n
      (ε := ε₀) (fun h ↦ hε.1.ne' (congrArg NNReal.toReal h))
    have hrad_nn : 0 ≤ eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ) := add_nonneg
      (mul_nonneg (eps1_pos hε).le n.cast_nonneg)
      (mul_nonneg (eps2_pos hε).le (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
    have htail : P.real {ω | r ≤ ‖X ω‖} ≤
        (N.card : ℝ) * Real.exp (-((1 - ε) * r) ^ 2 / (2 * σ ^ 2)) :=
      hX.measure_norm_ge_le_of_isCover_sphere hNne hNsub (by exact_mod_cast hε.2)
        (hcover.anti Metric.sphere_subset_closedBall) (sq_pos_of_pos hσ_pos)
        (mul_nonneg hσ (Real.sqrt_nonneg _))
    have hb : 0 < 1 + 2 / ε := by have := hε.1; positivity
    have hbp : 0 < (1 + 2 / ε) ^ n := pow_pos hb n
    have hexp_val : Real.exp (-((1 - ε) * r) ^ 2 / (2 * σ ^ 2)) = ((1 + 2 / ε) ^ n)⁻¹ * δ := by
      have hexp_arg : -((1 - ε) * r) ^ 2 / (2 * σ ^ 2) =
          -((n : ℝ) * Real.log (1 + 2 / ε) + Real.log (1 / δ)) := by
        rw [mul_pow, show r ^ 2 = σ ^ 2 * (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ)) by
          dsimp only [r]; rw [mul_pow, Real.sq_sqrt hrad_nn], eps1_def, eps2_def]
        field_simp [hσ_pos.ne', sub_ne_zero.mpr hε.2.ne']
      rw [hexp_arg, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hb, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
    have h1 : P.real {ω | r < ‖X ω‖} ≤ P.real {ω | r ≤ ‖X ω‖} :=
      measureReal_mono (fun _ (hω : r < _) ↦ hω.le) (measure_ne_top P _)
    have hcard_mul : (N.card : ℝ) * (((1 + 2 / ε) ^ n)⁻¹ * δ) ≤ δ :=
      (mul_le_mul_of_nonneg_right (by change _ ≤ (1 + 2 / ε) ^ n at hcard; exact hcard)
        (mul_nonneg (inv_nonneg.mpr hbp.le) hδ.1.le)).trans_eq (by field_simp [hbp.ne'])
    rw [hexp_val] at htail; linarith [h1.trans (htail.trans hcard_mul)]
/-- Explicit `ε = 1 / 2` sub-Gaussian norm concentration bound (`4 √n + 2 √(2 log(1 / δ))`). -/
theorem lemma_concentration_four_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} {σ δ : ℝ}
    (hσ : 0 ≤ σ) (hX : IsSubgaussianVec X ⟨σ ^ 2, sq_nonneg σ⟩ P) (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | ‖X ω‖ ≤ σ * (4 * Real.sqrt (n : ℝ) + 2 * Real.sqrt (2 * Real.log (1 / δ)))} ≥
      1 - δ := by
  have hconc := lemma_concentration hσ hX hδ (ε := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hlog5 : Real.log 5 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
    have h1 := Real.exp_one_gt_d9; have h2 : (5 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (1 : ℝ) = 2 by norm_num] at h2
  have heps1 : eps1 (1 / 2) < 16 := by
    rw [eps1_def, show (1 + 2 / (1 / 2 : ℝ)) = 5 by norm_num,
      show (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
  have heps2 : eps2 (1 / 2) = 8 := by rw [eps2_def]; norm_num
  have hlogd : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le
  have hsqrt_le : Real.sqrt (eps1 (1 / 2) * (n : ℝ) + eps2 (1 / 2) * Real.log (1 / δ)) ≤
      4 * Real.sqrt (n : ℝ) + 2 * Real.sqrt (2 * Real.log (1 / δ)) :=
    (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans <|
      (Real.sqrt_add_le_add_sqrt (16 * (n : ℝ)) (8 * Real.log (1 / δ))).trans_eq <| by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 4), Real.sqrt_sq (by
            norm_num), show 8 * Real.log (1 / δ) = 2 ^ 2 * (2 * Real.log (1 / δ)) by ring,
          Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  exact hconc.trans (measureReal_mono (fun _ (hω : ‖_‖ ≤ _) ↦
    hω.trans (mul_le_mul_of_nonneg_left hsqrt_le hσ)) (measure_ne_top P _))
/-- Strict improvement `2 * log 2 < eps1 ε` (`main.tex:433`) for every `ε ∈ (0, 1)`. -/
theorem two_mul_log_two_lt_eps1 {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : 2 * Real.log 2 < eps1 ε := by
  rw [eps1_def]
  have hden_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (sub_pos.mpr hε.2)
  have hden_lt : (1 - ε) ^ 2 < 1 := by nlinarith [hε.1, hε.2]
  have harg : (2 : ℝ) < 1 + 2 / ε := by
    have : 2 < 2 / ε := (lt_div_iff₀ hε.1).mpr (by linarith [hε.2])
    linarith
  have hlog : Real.log 2 < Real.log (1 + 2 / ε) := Real.log_lt_log (by norm_num) harg
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc 2 * Real.log 2 < 2 * Real.log (1 + 2 / ε) := by linarith
    _ < 2 * Real.log (1 + 2 / ε) / (1 - ε) ^ 2 :=
        (lt_div_iff₀ hden_pos).mpr (by nlinarith)
/-- Strict improvement `2 < eps2 ε` (`main.tex:433`) for every `ε ∈ (0, 1)`. -/
theorem two_lt_eps2 {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : 2 < eps2 ε := by
  rw [eps2_def]
  have hden_pos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (sub_pos.mpr hε.2)
  have hden_lt : (1 - ε) ^ 2 < 1 := by nlinarith [hε.1, hε.2]
  exact (lt_div_iff₀ hden_pos).mpr (by linarith)
/-- Dimension-1 Hoeffding refinement (`main.tex:433`): for `n = 1`, `lemma_concentration` holds
with `ε₁ = 2 log 2` and `ε₂ = 2` (strictly tighter than `eps1 ε`, `eps2 ε`). -/
theorem lemma_concentration_dim_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin 1)} {σ δ : ℝ}
    (hσ : 0 ≤ σ) (hX : IsSubgaussianVec X ⟨σ ^ 2, sq_nonneg σ⟩ P) (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | ‖X ω‖ ≤ σ * Real.sqrt (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ))} ≥ 1 - δ := by
  let r : ℝ := σ * Real.sqrt (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ))
  change 1 - δ ≤ P.real {ω | ‖X ω‖ ≤ r}
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [show (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 from
      NNReal.eq (by change (0 : ℝ) ^ 2 = 0; ring)] at hX
    have hnull : P {ω | r < ‖X ω‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards
        [(hX.hasSubgaussianMGF_coord_euclideanSpace 0).ae_eq_zero_of_hasSubgaussianMGF_zero]
        with ω hω; simp [show X ω = 0 from by ext i; fin_cases i; exact hω, r]
    rw [show {ω | ‖X ω‖ ≤ r} = {ω | r < ‖X ω‖}ᶜ by ext ω; simp [not_lt],
      probReal_compl_eq_one_sub₀ (NullMeasurableSet.of_null hnull)]
    simp only [Measure.real, hnull, ENNReal.toReal_zero, sub_zero]; linarith [hδ.1]
  · rw [show {ω | ‖X ω‖ ≤ r} = {ω | r < ‖X ω‖}ᶜ by ext ω; simp [not_lt],
      probReal_compl_eq_one_sub₀ (show NullMeasurableSet {ω | r < ‖X ω‖} P from
        hX.integrable_norm_euclideanSpace.aestronglyMeasurable.aemeasurable.nullMeasurable
          measurableSet_Ioi)]
    have hr_nn : 0 ≤ r := mul_nonneg hσ (Real.sqrt_nonneg _)
    have hrad_nn : 0 ≤ 2 * Real.log 2 * 1 + 2 * Real.log (1 / δ) := add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))) zero_le_one)
      (mul_nonneg zero_le_two (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
    have hnorm_eq : ∀ ω, ‖X ω‖ = |(X ω).ofLp 0| := fun ω ↦ by
      rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
    have hYpos := hX.hasSubgaussianMGF_coord_euclideanSpace 0
    have hexp : Real.exp (-r ^ 2 / (2 * σ ^ 2)) = δ / 2 := by
      have harg : -r ^ 2 / (2 * σ ^ 2) = -(Real.log 2 + Real.log (1 / δ)) := by
        have hr2 : r ^ 2 = σ ^ 2 * (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ)) := by
          dsimp only [r]; rw [mul_pow, Real.sq_sqrt hrad_nn]
        rw [hr2]; field_simp [hσ_pos.ne']
      rw [harg, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by norm_num),
        Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]; ring
    have htail : P.real {ω | r ≤ |(X ω).ofLp 0|} ≤ δ := by
      have hle := hYpos.measure_abs_ge_le (Subtype.mk_lt_mk.mpr (sq_pos_of_pos hσ_pos)) hr_nn
      have hle' : P.real {ω | r ≤ |(X ω).ofLp 0|} ≤ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := hle
      rw [hexp] at hle'; linarith
    have hsub : {ω | r < ‖X ω‖} ⊆ {ω | r ≤ |(X ω).ofLp 0|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, hnorm_eq] at hω; exact hω.le
    have h1 : P.real {ω | r < ‖X ω‖} ≤ δ :=
      (measureReal_mono hsub (measure_ne_top P _)).trans htail
    linarith
/-- Averaged Moment Generating Function `\Phi_{n,\lambda}(x)`. -/
def amgf (n : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ℓ : Sph n, Real.exp (lam * ⟪(ℓ : Euc n), x⟫_ℝ) ∂uniformSphereMeasure (Euc n)
/-- Definitional unfolding of `amgf`. -/
theorem amgf_def (n : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    amgf n lam x = ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.exp (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by rfl
/-- Integrability of `ℓ ↦ exp (lam * ⟪(ℓ : E), x⟫_ℝ)` under `uniformSphereMeasure`. -/
theorem integrable_exp_mul_inner_uniformSphereMeasure {n : ℕ} (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  convert integrable_exp_inner_uniformSphereMeasure (lam • x) using 3 with ℓ
  rw [real_inner_smul_left, real_inner_comm]
/-- At `x = 0`, `amgf n lam 0 = 1` in positive dimension. -/
@[simp, grind =] theorem amgf_zero {n : ℕ} [NeZero n] (lam : ℝ) : amgf n lam 0 = 1 :=
  by have := nontrivial_euc n; simp [amgf_def]
/-- At `lam = 0`, `amgf n 0 x = 1` in positive dimension. -/
@[simp, grind =] theorem amgf_zero_lam {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) : amgf n 0 x = 1 := by have := nontrivial_euc n; simp [amgf_def]
/-- Orthogonal invariance of `amgf`: `amgf n lam (Q x) = amgf n lam x`. -/
theorem amgf_linearIsometryEquiv {n : ℕ} (lam : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : amgf n lam (Q x) = amgf n lam x := by
  have hg : ∀ ℓ ∈ Metric.sphere (0 : Euc n) 1, Q.symm ℓ ∈ Metric.sphere (0 : Euc n) 1 :=
    fun ℓ hℓ ↦ by simpa using hℓ
  let g := Subtype.map Q.symm hg
  have hcont : Continuous (fun ℓ : Sph n ↦ Real.exp (lam * ⟪(ℓ : Euc n), x⟫_ℝ)) := by fun_prop
  have hint := integral_map (μ := uniformSphereMeasure (Euc n)) (φ := g)
    (Q.symm.continuous.measurable.subtype_map hg).aemeasurable hcont.aestronglyMeasurable
  rw [Q.symm.map_uniformSphereMeasure] at hint; rw [amgf_def, amgf_def, hint]
  exact integral_congr_ae (.of_forall fun ℓ ↦ by
    have hℓ : (ℓ : Euc n) = Q (g ℓ : Euc n) := by simp [g]
    dsimp only; rw [show ⟪(ℓ : Euc n), Q x⟫_ℝ = ⟪(g ℓ : Euc n), x⟫_ℝ from by
      rw [hℓ, Q.inner_map_map]])
/-- Spatial negation symmetry: `amgf n lam (-x) = amgf n lam x`. -/
theorem amgf_neg (n : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : amgf n lam (-x) =
    amgf n lam x := amgf_linearIsometryEquiv lam (.neg ℝ) x
/-- Parameter negation symmetry: `amgf n (-lam) x = amgf n lam x`. -/
theorem amgf_neg_lam (n : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    amgf n (-lam) x = amgf n lam x :=
  by rw [show amgf n (-lam) x = amgf n lam (-x) by simp [amgf_def, inner_neg_right], amgf_neg]
private lemma integrable_cosh_mul_inner {n : ℕ} (lam : ℝ) (x : Euc n) :
    Integrable (fun ℓ : Sph n ↦ Real.cosh (lam * ⟪(ℓ : Euc n), x⟫_ℝ))
      (uniformSphereMeasure (Euc n)) := by
  simp_rw [Real.cosh_eq, ← neg_mul]; exact ((integrable_exp_mul_inner_uniformSphereMeasure lam
    x).add (integrable_exp_mul_inner_uniformSphereMeasure (-lam) x)).div_const 2
/-- Symmetrized hyperbolic-cosine representation of `amgf`. -/
theorem amgf_eq_integral_cosh (n : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    amgf n lam x = ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.cosh (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  simp_rw [Real.cosh_eq, ← neg_mul]; rw [integral_div, integral_add
      (integrable_exp_mul_inner_uniformSphereMeasure lam x)
      (integrable_exp_mul_inner_uniformSphereMeasure (-lam) x), ← amgf_def n lam x,
    ← amgf_def n (-lam) x, amgf_neg_lam]; ring
/-- Rotation invariance of `amgf`: `amgf n lam x = amgf n lam (‖x‖ • η)` for `η ∈ S^{n-1}`. -/
theorem amgf_eq_norm_smul {n : ℕ} [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    amgf n lam x = amgf n lam (‖x‖ • (η : EuclideanSpace ℝ (Fin n))) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hu_norm : ‖(‖x‖⁻¹ • x : Euc n)‖ = ‖(η : Euc n)‖ := by
      rw [mem_sphere_zero_iff_norm.mp (mk_unit_sphere hx), mem_sphere_zero_iff_norm.mp η.2]
    let Q := (Submodule.span ℝ {(‖x‖⁻¹ • x : Euc n) - (η : Euc n)})ᗮ.reflection
    rw [← show Q x = ‖x‖ • (η : Euc n) from by
        conv_lhs => rw [show x = ‖x‖ • (‖x‖⁻¹ • x) by
          rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne', one_smul],
          map_smul, Submodule.reflection_sub hu_norm],
      amgf_linearIsometryEquiv]
/-- Lower bound `1 ≤ amgf n lam x` in positive dimension. -/
theorem one_le_amgf {n : ℕ} [NeZero n] (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ amgf n lam x := by
  have := nontrivial_euc n; rw [amgf_eq_integral_cosh]
  simpa using integral_mono (integrable_const (1 : ℝ)) (integrable_cosh_mul_inner lam x)
    (fun _ ↦ Real.one_le_cosh _)
/-- Radial monotonicity of `amgf`: if `‖x‖ ≤ ‖y‖`, then `amgf n lam x ≤ amgf n lam y`. -/
theorem amgf_mono_norm {n : ℕ} [NeZero n] (lam : ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : ‖x‖ ≤ ‖y‖) : amgf n lam x ≤ amgf n lam y := by
  let η : Sph n := ⟨EuclideanSpace.single 0 1, by simp⟩
  rw [amgf_eq_norm_smul lam x η, amgf_eq_norm_smul lam y η, amgf_eq_integral_cosh,
    amgf_eq_integral_cosh]
  refine integral_mono (integrable_cosh_mul_inner lam _) (integrable_cosh_mul_inner lam _) fun ℓ ↦
    Real.cosh_le_cosh.mpr ?_
  simp only [real_inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)) (abs_nonneg _)
/-- Combined properties of `amgf`. -/
theorem lemma_amgf_properties {n : ℕ} [NeZero n] (lam : ℝ) :
    (∀ (x : EuclideanSpace ℝ (Fin n)) (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      amgf n lam x = amgf n lam (‖x‖ • (η : EuclideanSpace ℝ (Fin n)))) ∧
    (∀ {x y : EuclideanSpace ℝ (Fin n)}, ‖x‖ ≤ ‖y‖ →
      1 ≤ amgf n lam x ∧ amgf n lam x ≤ amgf n lam y) :=
  ⟨fun x η ↦ amgf_eq_norm_smul lam x η, fun hxy ↦ ⟨one_le_amgf lam _, amgf_mono_norm lam hxy⟩⟩
private noncomputable def seriesFun (a : ℕ → ℝ) (w : ℝ) : ℝ := ∑' k : ℕ, a k * w ^ k
private lemma abs_derivCoeff_le {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ k : ℕ, |a k| ≤ M / (Nat.factorial k : ℝ)) (k : ℕ) :
    |(k + 1 : ℝ) * a (k + 1)| ≤ M / (Nat.factorial k : ℝ) := by
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  rw [abs_mul, abs_of_pos hk1]; refine (mul_le_mul_of_nonneg_left (ha (k + 1)) hk1.le).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hk1.ne']
private lemma hasDerivAt_seriesFun {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ k : ℕ, |a k| ≤ M / (Nat.factorial k : ℝ)) (w : ℝ) :
    HasDerivAt (seriesFun a) (seriesFun (fun k ↦ (k + 1 : ℝ) * a (k + 1)) w) w := by
  let R : ℝ := |w| + 1; have hM : 0 ≤ M := (abs_nonneg (a 0)).trans (by simpa using ha 0)
  let g' : ℕ → ℝ → ℝ := fun k z ↦ a k * ((k : ℝ) * z ^ (k - 1))
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else M * (R ^ (k - 1) / (Nat.factorial (k - 1) : ℝ))
  have hu : Summable u := (summable_nat_add_iff 1).mp (by
    simpa [u] using (Real.summable_pow_div_factorial R).mul_left M)
  have hg' : ∀ k z, z ∈ Metric.ball (0 : ℝ) R → ‖g' k z‖ ≤ u k := fun k z hz ↦ by
    cases k with
    | zero => simp [g', u]
    | succ m =>
      have hzR : |z| ≤ R := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hz).le
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      simp only [g', u, Real.norm_eq_abs, abs_mul, abs_pow, Nat.succ_sub_succ_eq_sub,
        tsub_zero, Nat.cast_add, Nat.cast_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, abs_of_pos hm1]
      refine (mul_le_mul (ha (m + 1)) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg z) hzR m) hm1.le) (by positivity) (by positivity)).trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hm1.ne']
  have hw : w ∈ Metric.ball (0 : ℝ) R := by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  have hsum0 : Summable (fun k : ℕ ↦ a k * (0 : ℝ) ^ k) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial 0).mul_left M) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_zero]
      exact (mul_le_mul_of_nonneg_right (ha k) (pow_nonneg le_rfl k)).trans_eq (by ring)
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun k z _ ↦ by simpa only [g'] using (hasDerivAt_pow k z).const_mul (a k))
    hg' (Metric.mem_ball_self (by positivity : 0 < R)) hsum0 hw
  rw [(Summable.of_norm_bounded hu fun k ↦ hg' k w hw).tsum_eq_zero_add] at hd
  refine hd.congr_deriv ?_; simp only [g', Nat.cast_zero, zero_mul, mul_zero, zero_add,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, seriesFun]; congr 1; ext k; ring
private lemma contDiff_nat_seriesFun : ∀ (m : ℕ) {a : ℕ → ℝ} {M : ℝ},
    (∀ k : ℕ, |a k| ≤ M / (Nat.factorial k : ℝ)) → ContDiff ℝ (m : WithTop ℕ∞) (seriesFun a)
  | 0, _, _, ha => by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_seriesFun ha w).continuousAt
  | m + 1, a, _, ha => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun w ↦ (hasDerivAt_seriesFun ha w).differentiableAt,
      fun hm ↦ False.elim (WithTop.coe_ne_top hm), ?_⟩
    rw [show deriv (seriesFun a) = seriesFun (fun k ↦ (k + 1 : ℝ) * a (k + 1)) from
      funext fun w ↦ (hasDerivAt_seriesFun ha w).deriv]
    exact contDiff_nat_seriesFun m (abs_derivCoeff_le ha)
/-- Power series `w ↦ ∑' k, w^k / (2k)!`, satisfying `evenExpSeries (z^2) = Real.cosh z`. -/
def evenExpSeries (w : ℝ) : ℝ := ∑' k : ℕ, w ^ k / (Nat.factorial (2 * k) : ℝ)
/-- Definitional unfolding of `evenExpSeries`. -/
theorem evenExpSeries_def (w : ℝ) : evenExpSeries w = ∑' k : ℕ,
    w ^ k / (Nat.factorial (2 * k) : ℝ) := by rfl
private lemma evenExpSeries_eq_seriesFun :
    evenExpSeries = seriesFun (fun k ↦ ((Nat.factorial (2 * k) : ℝ))⁻¹) :=
  funext fun _ ↦ by simp [evenExpSeries_def, seriesFun, div_eq_inv_mul]
private lemma abs_evenExpCoeff_le (k : ℕ) :
    |((Nat.factorial (2 * k) : ℝ))⁻¹| ≤ (1 : ℝ) / (Nat.factorial k : ℝ) := by
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), one_div]
  exact inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))
    (by exact_mod_cast Nat.factorial_le (by omega : k ≤ 2 * k))
private lemma contDiff_iteratedDeriv_evenExpSeries :
    ∀ (k m : ℕ), ContDiff ℝ (m : WithTop ℕ∞) (iteratedDeriv k evenExpSeries)
  | 0, m => by simpa [evenExpSeries_eq_seriesFun] using contDiff_nat_seriesFun m abs_evenExpCoeff_le
  | k + 1, m => by
    rw [iteratedDeriv_succ]; exact ((contDiff_succ_iff_deriv (n := (m : WithTop ℕ∞))).mp
      (contDiff_iteratedDeriv_evenExpSeries k (m + 1))).2.2
/-- Relation `evenExpSeries (z ^ 2) = Real.cosh z` for all `z : ℝ`. -/
theorem evenExpSeries_sq (z : ℝ) : evenExpSeries (z ^ 2) = Real.cosh z :=
  by rw [evenExpSeries_def, Real.cosh_eq_tsum]; exact tsum_congr fun k ↦ by rw [← pow_mul]
/-- Smoothness (`ContDiff ℝ 2`) of `evenExpSeries` on `ℝ`. -/
theorem contDiff_evenExpSeries : ContDiff ℝ 2 evenExpSeries :=
  by simpa using contDiff_iteratedDeriv_evenExpSeries 0 2
/-- Nonnegativity of `deriv evenExpSeries w` for `w ≥ 0`. -/
theorem deriv_evenExpSeries_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ deriv evenExpSeries w := by
  rw [evenExpSeries_eq_seriesFun, (hasDerivAt_seriesFun abs_evenExpCoeff_le w).deriv]
  exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (pow_nonneg hw k)
/-- Nonnegativity of `deriv (deriv evenExpSeries) w` for `w ≥ 0`. -/
theorem deriv2_evenExpSeries_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ deriv (deriv evenExpSeries) w := by
  rw [show deriv evenExpSeries =
      seriesFun (fun k ↦ (k + 1 : ℝ) * ((Nat.factorial (2 * (k + 1)) : ℝ))⁻¹) from
        funext fun z ↦ by rw [evenExpSeries_eq_seriesFun]; exact (hasDerivAt_seriesFun
          abs_evenExpCoeff_le z).deriv,
    (hasDerivAt_seriesFun (abs_derivCoeff_le abs_evenExpCoeff_le) w).deriv]
  exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (pow_nonneg hw k)
/-- Smooth `C²` radial profile `u ↦ \Phi_{n,\lambda}(\sqrt{u}\eta)` extended to `u : ℝ`. -/
def amgfRadialProfile (n : ℕ) (lam : ℝ) (u : ℝ) : ℝ :=
  if h : 0 < n then ∫ ℓ : Sph n,
    evenExpSeries (lam ^ 2 * ((ℓ : Euc n).ofLp ⟨0, h⟩) ^ 2 * u) ∂uniformSphereMeasure (Euc n)
  else 0
/-- Definitional unfolding of `amgfRadialProfile`. -/
theorem amgfRadialProfile_def (n : ℕ) (lam u : ℝ) : amgfRadialProfile n lam u = if h : 0 < n then
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        evenExpSeries (lam ^ 2 * ((ℓ : EuclideanSpace ℝ (Fin n)).ofLp ⟨0, h⟩) ^ 2 * u)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) else 0 := by rfl
/-- Integral representation of `amgfRadialProfile` in positive dimension `[NeZero n]`. -/
theorem amgfRadialProfile_eq_integral {n : ℕ} [NeZero n] (lam u : ℝ) :
    amgfRadialProfile n lam u = ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      evenExpSeries (lam ^ 2 * ((ℓ : EuclideanSpace ℝ (Fin n)).ofLp 0) ^ 2 * u)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  by simp only [amgfRadialProfile_def, Nat.pos_of_ne_zero (NeZero.ne n), ↓reduceDIte]; rfl
/-- Exact radial representation `amgf n lam x = amgfRadialProfile n lam (‖x‖ ^ 2)`. -/
theorem amgf_eq_radialProfile_norm_sq {n : ℕ} [NeZero n] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : amgf n lam x = amgfRadialProfile n lam (‖x‖ ^ 2) := by
  let η : Sph n := ⟨EuclideanSpace.single 0 1, by simp⟩
  rw [amgf_eq_norm_smul lam x η, amgf_eq_integral_cosh, amgfRadialProfile_eq_integral]
  refine integral_congr_ae (.of_forall fun ℓ ↦ ?_); dsimp only
  rw [show ⟪(ℓ : Euc n), ‖x‖ • (η : Euc n)⟫_ℝ = ‖x‖ * (ℓ : Euc n).ofLp 0 by
    rw [real_inner_smul_right, real_inner_comm]; simp [η, EuclideanSpace.inner_single_left],
    ← evenExpSeries_sq]; congr 1; ring
private lemma amgfRadialProfile_zero_dim (lam : ℝ) : amgfRadialProfile 0 lam = fun _ ↦ 0 :=
  funext fun _ ↦ by simp [amgfRadialProfile_def]
private lemma abs_le_of_mem_ball_one {r r₀ : ℝ} (h : r ∈ Metric.ball r₀ 1) : |r| ≤ |r₀| + 1 :=
  by linarith [show |r - r₀| < 1 by simpa [Real.dist_eq] using h, abs_sub_abs_le_abs_sub r r₀]
private noncomputable def coordSqW {n : ℕ} [NeZero n] (lam : ℝ) (ℓ : Sph n) : ℝ :=
  lam ^ 2 * (ℓ : Euc n).ofLp 0 ^ 2
private lemma coordSqW_nonneg {n : ℕ} [NeZero n] (lam : ℝ) (ℓ : Sph n) : 0 ≤ coordSqW lam ℓ :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)
private lemma continuous_coordSqW {n : ℕ} [NeZero n] (lam : ℝ) :
    Continuous (coordSqW (n := n) lam) :=
  continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp
    continuous_subtype_val |>.pow 2)
private lemma abs_coordSqW_le {n : ℕ} [NeZero n] (lam : ℝ) (ℓ : Sph n) :
    |coordSqW lam ℓ| ≤ lam ^ 2 := by
  have h0 : |(ℓ : Euc n).ofLp 0| ≤ 1 := by simpa [mem_sphere_zero_iff_norm.mp ℓ.2,
    Real.norm_eq_abs] using PiLp.norm_apply_le (ℓ : Euc n) 0
  rw [abs_of_nonneg (coordSqW_nonneg lam ℓ), coordSqW]
  exact mul_le_of_le_one_right (sq_nonneg lam) (by
    nlinarith [sq_abs ((ℓ : Euc n).ofLp 0), abs_nonneg ((ℓ : Euc n).ofLp 0)])
private lemma hasDerivAt_integral_sphere {n : ℕ} (F F' : Sph n → ℝ → ℝ) (r₀ B₀ B₁ : ℝ)
    (hF_cont : ∀ r : ℝ, Continuous (fun ℓ ↦ F ℓ r)) (hF'_cont : Continuous (fun ℓ ↦ F' ℓ r₀))
    (hB₀ : ∀ ℓ, ‖F ℓ r₀‖ ≤ B₀) (hB₁ : ∀ r ∈ Metric.ball r₀ 1, ∀ ℓ, ‖F' ℓ r‖ ≤ B₁)
    (hdiff : ∀ ℓ, ∀ r ∈ Metric.ball r₀ 1, HasDerivAt (F ℓ) (F' ℓ r) r) :
    HasDerivAt (fun r ↦ ∫ ℓ, F ℓ r ∂uniformSphereMeasure (Euc n))
      (∫ ℓ, F' ℓ r₀ ∂uniformSphereMeasure (Euc n)) r₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r₀ zero_lt_one)
    (.of_forall fun r ↦ (hF_cont r).aestronglyMeasurable) (Integrable.of_bound
      (hF_cont r₀).aestronglyMeasurable B₀ (.of_forall hB₀)) hF'_cont.aestronglyMeasurable
    (.of_forall fun ℓ r hr ↦ hB₁ r hr ℓ) (integrable_const _) (.of_forall hdiff)).2
private noncomputable def amgfRadialDeriv {n : ℕ} [NeZero n] (lam : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ∫ ℓ : Sph n, coordSqW lam ℓ ^ k * iteratedDeriv k evenExpSeries (coordSqW lam ℓ * u)
    ∂uniformSphereMeasure (Euc n)
private lemma hasDerivAt_amgfRadialDeriv {n : ℕ} [NeZero n] (lam : ℝ) (k : ℕ) (u₀ : ℝ) :
    HasDerivAt (amgfRadialDeriv (n := n) lam k) (amgfRadialDeriv (n := n) lam (k + 1) u₀) u₀ := by
  have hk2 := contDiff_iteratedDeriv_evenExpSeries k 2
  have hk1 := contDiff_iteratedDeriv_evenExpSeries (k + 1) 1
  let R : ℝ := lam ^ 2 * (|u₀| + 1)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) hk2.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) hk1.continuous.continuousOn
  have hmem : ∀ u ∈ Metric.ball u₀ 1, ∀ ℓ : Sph n, coordSqW lam ℓ * u ∈ Set.Icc (-R) R :=
    fun u hu ℓ ↦ abs_le.mp <| by
      rw [abs_mul]; exact mul_le_mul (abs_coordSqW_le lam ℓ) (abs_le_of_mem_ball_one hu)
        (abs_nonneg u) (sq_nonneg lam)
  have hc := continuous_coordSqW (n := n) lam
  exact hasDerivAt_integral_sphere
    (fun ℓ r ↦ coordSqW lam ℓ ^ k * iteratedDeriv k evenExpSeries (coordSqW lam ℓ * r))
    (fun ℓ r ↦ coordSqW lam ℓ ^ (k + 1) * iteratedDeriv (k + 1) evenExpSeries (coordSqW lam ℓ * r))
    u₀ ((lam ^ 2) ^ k * max B₀ 0) ((lam ^ 2) ^ (k + 1) * max B₁ 0)
    (fun r ↦ (hc.pow k).mul (hk2.continuous.comp (hc.mul continuous_const)))
    ((hc.pow (k + 1)).mul (hk1.continuous.comp (hc.mul continuous_const)))
    (fun ℓ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_coordSqW_le lam ℓ) k)
        ((hB₀ _ (hmem u₀ (Metric.mem_ball_self zero_lt_one) ℓ)).trans (le_max_left B₀ 0))
        (abs_nonneg _) (pow_nonneg (sq_nonneg lam) k))
    (fun r hr ℓ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_coordSqW_le lam ℓ) (k + 1))
        ((hB₁ _ (hmem r hr ℓ)).trans (le_max_left B₁ 0)) (abs_nonneg _)
        (pow_nonneg (sq_nonneg lam) (k + 1)))
    (fun ℓ r _ ↦ ((((hk2.differentiable (by norm_num)) (coordSqW lam ℓ * r)).hasDerivAt.comp r
      (by simpa using (hasDerivAt_id r).const_mul (coordSqW lam ℓ))).const_mul
      (coordSqW lam ℓ ^ k)).congr_deriv (by rw [← iteratedDeriv_succ, pow_succ]; ring))
private lemma contDiff_amgfRadialDeriv {n : ℕ} [NeZero n] (lam : ℝ) :
    ∀ (m k : ℕ), ContDiff ℝ (m : WithTop ℕ∞) (amgfRadialDeriv (n := n) lam k)
  | 0, k => by rw [Nat.cast_zero, contDiff_zero]; exact continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_amgfRadialDeriv lam k u).continuousAt
  | m + 1, k => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_amgfRadialDeriv lam k u).differentiableAt,
      fun hm ↦ False.elim (WithTop.coe_ne_top hm), ?_⟩
    rw [show deriv (amgfRadialDeriv (n := n) lam k) = amgfRadialDeriv (n := n) lam (k + 1) from
      funext fun u ↦ (hasDerivAt_amgfRadialDeriv lam k u).deriv]
    exact contDiff_amgfRadialDeriv lam m (k + 1)
private lemma amgfRadialProfile_eq_deriv0 {n : ℕ} [NeZero n] (lam : ℝ) :
    amgfRadialProfile n lam = amgfRadialDeriv (n := n) lam 0 :=
  funext fun _ ↦ by simp [amgfRadialProfile_eq_integral, amgfRadialDeriv, coordSqW]
/-- Smoothness (`ContDiff ℝ 2`) of `amgfRadialProfile n lam` on `ℝ`. -/
theorem contDiff_amgfRadialProfile (n : ℕ) (lam : ℝ) : ContDiff ℝ 2 (amgfRadialProfile n lam) := by
  by_cases hn : n = 0
  · subst hn; rw [amgfRadialProfile_zero_dim]; exact contDiff_const
  · have : NeZero n := ⟨hn⟩
    rw [amgfRadialProfile_eq_deriv0]; exact contDiff_amgfRadialDeriv lam 2 0
/-- Nonnegativity of `deriv (amgfRadialProfile n lam) u` for `u ≥ 0`. -/
theorem deriv_amgfRadialProfile_nonneg (n : ℕ) (lam : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ deriv (amgfRadialProfile n lam) u := by
  by_cases hn : n = 0
  · subst hn; simp [amgfRadialProfile_zero_dim]
  · have : NeZero n := ⟨hn⟩
    rw [amgfRadialProfile_eq_deriv0, (hasDerivAt_amgfRadialDeriv lam 0 u).deriv]
    exact integral_nonneg fun ℓ ↦ mul_nonneg (pow_nonneg (coordSqW_nonneg lam ℓ) 1) <| by
      rw [iteratedDeriv_one]
      exact deriv_evenExpSeries_nonneg (mul_nonneg (coordSqW_nonneg lam ℓ) hu)
/-- Nonnegativity of `deriv (deriv (amgfRadialProfile n lam)) u` for `u ≥ 0`. -/
theorem deriv2_amgfRadialProfile_nonneg (n : ℕ) (lam : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ deriv (deriv (amgfRadialProfile n lam)) u := by
  by_cases hn : n = 0
  · subst hn; simp [amgfRadialProfile_zero_dim]
  · have : NeZero n := ⟨hn⟩
    rw [amgfRadialProfile_eq_deriv0,
      show deriv (amgfRadialDeriv (n := n) lam 0) = amgfRadialDeriv (n := n) lam 1 from
        funext fun r ↦ (hasDerivAt_amgfRadialDeriv lam 0 r).deriv,
      (hasDerivAt_amgfRadialDeriv lam 1 u).deriv]
    exact integral_nonneg fun ℓ ↦ mul_nonneg (sq_nonneg _) <| by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact deriv2_evenExpSeries_nonneg (mul_nonneg (coordSqW_nonneg lam ℓ) hu)
private lemma abs_mul_inner_sphere_le {n : ℕ} (lam : ℝ) (w : Euc n) (ℓ : Sph n) :
    |lam * ⟪(ℓ : Euc n), w⟫_ℝ| ≤ |lam| * ‖w‖ := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left
    (by simpa [mem_sphere_zero_iff_norm.mp ℓ.2] using abs_real_inner_le_norm (ℓ : Euc n) w)
    (abs_nonneg _)
private lemma hasDerivAt_integral_sphere_mul_exp_add {n : ℕ} (lam : ℝ) (v w : Euc n)
    {q : Sph n → ℝ} (hq_cont : Continuous q) {Q : ℝ} (hQ : 0 ≤ Q) (hq_le : ∀ ℓ, |q ℓ| ≤ Q)
    (r₀ : ℝ) :
    HasDerivAt (fun r ↦ ∫ ℓ : Sph n, q ℓ * Real.exp (lam * ⟪(ℓ : Euc n), v + r • w⟫_ℝ)
        ∂uniformSphereMeasure (Euc n))
      (∫ ℓ : Sph n, q ℓ * (lam * ⟪(ℓ : Euc n), w⟫_ℝ) * Real.exp (lam * ⟪(ℓ : Euc n), v + r₀ • w⟫_ℝ)
        ∂uniformSphereMeasure (Euc n)) r₀ := by
  let M : ℝ := |lam| * (‖v‖ + (|r₀| + 1) * ‖w‖)
  have harg : ∀ r : ℝ, |r| ≤ |r₀| + 1 → ∀ ℓ : Sph n, lam * ⟪(ℓ : Euc n), v + r • w⟫_ℝ ≤ M :=
    fun r hr ℓ ↦ (le_abs_self _).trans ((abs_mul_inner_sphere_le lam (v + r • w) ℓ).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le v _).trans (by
        have h2 : ‖r • w‖ ≤ (|r₀| + 1) * ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hr (norm_nonneg w)
        linarith)) (abs_nonneg _)))
  refine hasDerivAt_integral_sphere
    (fun ℓ r ↦ q ℓ * Real.exp (lam * ⟪(ℓ : Euc n), v + r • w⟫_ℝ))
    (fun ℓ r ↦ q ℓ * (lam * ⟪(ℓ : Euc n), w⟫_ℝ) * Real.exp (lam * ⟪(ℓ : Euc n), v + r • w⟫_ℝ))
    r₀ (Q * Real.exp M) (Q * (|lam| * ‖w‖) * Real.exp M) (fun r ↦ by fun_prop) (by fun_prop)
    (fun ℓ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hq_le ℓ) (Real.exp_le_exp.mpr (harg r₀ (by linarith) ℓ))
        (Real.exp_pos _).le hQ)
    (fun r hr ℓ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul (hq_le ℓ) (abs_mul_inner_sphere_le lam w ℓ) (abs_nonneg _) hQ)
        (Real.exp_le_exp.mpr (harg r (abs_le_of_mem_ball_one hr) ℓ)) (Real.exp_pos _).le
        (mul_nonneg hQ (by positivity)))
    (fun ℓ r _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ lam * ⟪(ℓ : Euc n), v + s • w⟫_ℝ)
          (lam * ⟪(ℓ : Euc n), w⟫_ℝ) r := by
        rw [show (fun s : ℝ ↦ lam * ⟪(ℓ : Euc n), v + s • w⟫_ℝ) = fun s ↦ lam * ⟪(ℓ : Euc n), v⟫_ℝ
            + (lam * ⟪(ℓ : Euc n), w⟫_ℝ) * s from funext fun s ↦ by
          rw [inner_add_right, real_inner_smul_right]; ring]
        exact (hasDerivAt_id r |>.const_mul _ |>.const_add _).congr_deriv (by simp)
      exact (h1.exp.const_mul (q ℓ)).congr_deriv (by ring))
private lemma hasDerivAt_amgf_add {n : ℕ} [NeZero n] (lam : ℝ) (v w : Euc n) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ amgfRadialProfile n lam (‖v + s • w‖ ^ 2))
      (∫ ℓ : Sph n, (lam * ⟪(ℓ : Euc n), w⟫_ℝ) * Real.exp (lam * ⟪(ℓ : Euc n), v + r • w⟫_ℝ)
        ∂uniformSphereMeasure (Euc n)) r := by
  have hd := hasDerivAt_integral_sphere_mul_exp_add lam v w (q := fun _ ↦ (1 : ℝ))
    continuous_const zero_le_one (fun _ ↦ by norm_num) r
  rw [show (fun s : ℝ ↦ ∫ ℓ : Sph n, (1 : ℝ) * Real.exp (lam * ⟪(ℓ : Euc n), v + s • w⟫_ℝ)
      ∂uniformSphereMeasure (Euc n)) = fun s ↦ amgfRadialProfile n lam (‖v + s • w‖ ^ 2) from
    funext fun s ↦ by simp [← amgf_eq_radialProfile_norm_sq, amgf_def]] at hd
  simpa only [one_mul] using hd
private lemma hasDerivAt_comp_norm_add_smul_sq {n : ℕ} {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (v w : Euc n) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (‖v + s • w‖ ^ 2))
      (deriv g (‖v + r • w‖ ^ 2) * (2 * ⟪v, w⟫_ℝ + 2 * ‖w‖ ^ 2 * r)) r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ ‖v + s • w‖ ^ 2) (2 * ⟪v, w⟫_ℝ + 2 * ‖w‖ ^ 2 * r) r := by
    rw [show (fun s : ℝ ↦ ‖v + s • w‖ ^ 2) = fun s ↦ ‖v‖ ^ 2 + (2 * ⟪v, w⟫_ℝ) * s +
        ‖w‖ ^ 2 * s ^ 2 from funext fun s ↦ by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring]
    exact (((hasDerivAt_const r (‖v‖ ^ 2)).fun_add ((hasDerivAt_id r).const_mul
      (2 * ⟪v, w⟫_ℝ))).fun_add ((hasDerivAt_pow 2 r).const_mul (‖w‖ ^ 2))).congr_deriv (by ring)
  exact (((hg (‖v + r • w‖ ^ 2)).hasDerivAt).comp r hsq : _)
/-- First directional derivative identity for the radial AMGF profile. -/
theorem two_mul_deriv_amgfRadialProfile_mul_inner {n : ℕ} [NeZero n] (lam : ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    2 * deriv (amgfRadialProfile n lam) (‖v‖ ^ 2) * ⟪v, w⟫_ℝ =
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), v⟫_ℝ) *
          (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), w⟫_ℝ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hd_rad : HasDerivAt (fun r : ℝ ↦ amgfRadialProfile n lam (‖v + r • w‖ ^ 2))
      (2 * deriv (amgfRadialProfile n lam) (‖v‖ ^ 2) * ⟪v, w⟫_ℝ) 0 :=
    (hasDerivAt_comp_norm_add_smul_sq ((contDiff_amgfRadialProfile n lam).differentiable
      (by norm_num)) v w 0).congr_deriv (by simp only [zero_smul, add_zero, mul_zero]; ring)
  exact (hd_rad.unique (hasDerivAt_amgf_add lam v w 0)).trans (integral_congr_ae
    (.of_forall fun ℓ ↦ by simp only [zero_smul, add_zero]; ring))
/-- Second directional derivative identity for the radial AMGF profile. -/
theorem second_deriv_amgfRadialProfile_identity {n : ℕ} [NeZero n] (lam : ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    2 * deriv (amgfRadialProfile n lam) (‖v‖ ^ 2) * ‖w‖ ^ 2 +
        4 * deriv (deriv (amgfRadialProfile n lam)) (‖v‖ ^ 2) * ⟪v, w⟫_ℝ ^ 2 =
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        lam ^ 2 * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), w⟫_ℝ ^ 2 *
          Real.exp (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), v⟫_ℝ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let g := amgfRadialProfile n lam; have hc2 := contDiff_amgfRadialProfile n lam
  have hdiff1 : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hc2).2.2.differentiable (by norm_num)
  let φ : ℝ → ℝ := fun r ↦ g (‖v + r • w‖ ^ 2)
  have hd2_rad : HasDerivAt (deriv φ)
      (2 * deriv g (‖v‖ ^ 2) * ‖w‖ ^ 2 + 4 * deriv (deriv g) (‖v‖ ^ 2) * ⟪v, w⟫_ℝ ^ 2) 0 := by
    rw [show deriv φ = fun r : ℝ ↦ deriv g (‖v + r • w‖ ^ 2) * (2 * ⟪v, w⟫_ℝ + 2 * ‖w‖ ^ 2 * r)
      from funext fun r ↦ (hasDerivAt_comp_norm_add_smul_sq (hc2.differentiable (by norm_num))
        v w r).deriv]
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * ⟪v, w⟫_ℝ + 2 * ‖w‖ ^ 2 * r) (2 * ‖w‖ ^ 2) 0 :=
      (hasDerivAt_id (0 : ℝ) |>.const_mul _ |>.const_add _).congr_deriv (by simp)
    exact ((hasDerivAt_comp_norm_add_smul_sq hdiff1 v w 0).fun_mul hlin).congr_deriv
      (by simp only [zero_smul, add_zero, mul_zero]; ring)
  let q : Sph n → ℝ := fun ℓ ↦ lam * ⟪(ℓ : Euc n), w⟫_ℝ
  have hd2_int := hasDerivAt_integral_sphere_mul_exp_add lam v w (q := q) (by fun_prop)
    (by positivity) (abs_mul_inner_sphere_le lam w) 0
  rw [show (fun r : ℝ ↦ ∫ ℓ : Sph n, q ℓ * Real.exp (lam * ⟪(ℓ : Euc n), v + r • w⟫_ℝ)
      ∂uniformSphereMeasure (Euc n)) = deriv φ from
    funext fun r ↦ (hasDerivAt_amgf_add lam v w r).deriv.symm] at hd2_int
  exact (hd2_rad.unique hd2_int).trans (integral_congr_ae
    (.of_forall fun ℓ ↦ by dsimp only [q]; simp only [zero_smul, add_zero]; ring))
/-- Contractive AMGF drift inequality. -/
theorem lemma_exp_inner_drift_nonpos {n p : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {t : ℝ≥0}
    (hf : ∀ x, ∀ u ∈ 𝒰, DifferentiableAt ℝ (fun z ↦ f z u t) x)
    (hmu : ∀ x, ∀ u ∈ 𝒰, matrixMeasure (jacobianMatrix (fun z ↦ f z u t) x) ≤ 0)
    (x y : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin p)} (hu : u ∈ 𝒰) (lam : ℝ) :
    ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.exp (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), x - y⟫_ℝ) *
        (lam * ⟪(ℓ : EuclideanSpace ℝ (Fin n)), f x u t - f y u t⟫_ℝ)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤ 0 := by
  rw [← two_mul_deriv_amgfRadialProfile_mul_inner lam (x - y) (f x u t - f y u t)]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (deriv_amgfRadialProfile_nonneg n lam
    (sq_nonneg _))) (by simpa using (lemma_matrix_measure hf).mp hmu x y u hu)
/-- Antitonicity of `t ↦ amgf n lam (x₁ t - x₂ t)` along contracting deterministic trajectories. -/
theorem antitone_amgf_sub_isDetTrajectory {n p : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c : ℝ≥0 → ℝ}
    (hf_diff : ∀ x, ∀ v ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z v t) x)
    (hmu : ∀ t : ℝ≥0, ∀ v ∈ 𝒰, ∀ x, matrixMeasure (jacobianMatrix (fun z ↦ f z v t) x) ≤ c t)
    (hc_nonpos : ∀ t : ℝ≥0, c t ≤ 0) {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)} {x₁ x₂ : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx₁ : IsDetTrajectory f u x₁₀ x₁) (hx₂ : IsDetTrajectory f u x₂₀ x₂) (lam : ℝ) :
    Antitone (fun t : ℝ≥0 ↦ amgf n lam (x₁ t - x₂ t)) := by
  intro t₁ t₂ ht
  obtain ⟨h1_ac, h1_d⟩ := hx₁.absolutelyContinuousOnInterval_and_ae_hasDerivAt t₂
  obtain ⟨h2_ac, h2_d⟩ := hx₂.absolutelyContinuousOnInterval_and_ae_hasDerivAt t₂
  let Δ : ℝ → Euc n := fun r ↦ x₁ r.toNNReal - x₂ r.toNNReal
  have hΔ_sq_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ ‖Δ r‖ ^ 2) (t₁ : ℝ) (t₂ : ℝ) := by
    have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (h1_ac.sub h2_ac)
    refine ((hn.mul hn).congr fun r _ ↦ (sq ‖Δ r‖).symm).mono ?_
    rw [uIcc_of_le (show (t₁ : ℝ) ≤ (t₂ : ℝ) from ht), uIcc_of_le t₂.coe_nonneg]
    exact Set.Icc_subset_Icc_left t₁.coe_nonneg
  have hd_np : ∀ᵐ r ∂volume.restrict (Set.Icc (t₁ : ℝ) (t₂ : ℝ)),
      deriv (fun s : ℝ ↦ ‖Δ s‖ ^ 2) r ≤ 0 := by
    have hsub := Set.Icc_subset_Icc_left (b := (t₂ : ℝ)) t₁.coe_nonneg
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) h1_d,
      ae_mono (Measure.restrict_mono hsub le_rfl) h2_d] with r hr1 hr2
    have hinner := (lemma_matrix_measure (fun z v hv ↦ hf_diff z v hv r.toNNReal)).mp
      (fun z v hv ↦ hmu r.toNNReal v hv z) (x₁ r.toNNReal) (x₂ r.toNNReal)
      (u r.toNNReal) (hu_mem r.toNNReal)
    rw [(hr1.fun_sub hr2).norm_sq.deriv]
    linarith [hinner.trans (mul_nonpos_of_nonpos_of_nonneg (hc_nonpos r.toNNReal) (sq_nonneg _))]
  have hsub_le : ‖Δ (t₂ : ℝ)‖ ^ 2 - ‖Δ (t₁ : ℝ)‖ ^ 2 ≤ 0 := by
    rw [← hΔ_sq_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := (t₁ : ℝ))]
    exact intervalIntegral.integral_mono_ae_restrict ht hΔ_sq_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_np
  exact amgf_mono_norm lam (by
    have hsq : ‖x₁ t₂ - x₂ t₂‖ ^ 2 ≤ ‖x₁ t₁ - x₂ t₁‖ ^ 2 := by simpa [Δ] using sub_nonpos.mp hsub_le
    nlinarith [norm_nonneg (x₁ t₂ - x₂ t₂), norm_nonneg (x₁ t₁ - x₂ t₁)])
private lemma amgf_to_subgaussianVec_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Ω → Euc n}
    (hX_meas : AEMeasurable X P) {σ : ℝ}
    (h_int : ∀ lam : ℝ, Integrable (fun ω ↦ amgf n lam (X ω)) P)
    (h_mgf : ∀ lam : ℝ, ∫ ω, amgf n lam (X ω) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2)) :
    IsSubgaussianVec (fun p : Ω × Sph n ↦ ‖X p.1‖ • (p.2 : Euc n))
      ⟨σ ^ 2, sq_nonneg σ⟩ (P.prod (uniformSphereMeasure (Euc n))) := by
  have := nontrivial_euc n; let μS : Measure (Sph n) := uniformSphereMeasure (Euc n)
  let Q : Measure (Ω × Sph n) := P.prod μS
  let Xtilde : Ω × Sph n → Euc n := fun p ↦ ‖X p.1‖ • (p.2 : Euc n)
  have hXtilde_meas : AEMeasurable Xtilde Q :=
    ((continuous_norm.measurable.comp_aemeasurable hX_meas).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).smul (continuous_subtype_val.measurable.comp
        measurable_snd).aemeasurable
  intro u
  by_cases hu : u = 0
  · subst hu; exact hasSubgaussianMGF_zero_inner Xtilde σ
  · let η : Sph n := ⟨‖u‖⁻¹ • u, mk_unit_sphere hu⟩
    have hslice_fun : ∀ (t : ℝ) (ω : Ω), (fun ℓ : Sph n ↦ Real.exp (t * ⟪u, Xtilde (ω, ℓ)⟫_ℝ)) =
        fun ℓ : Sph n ↦ Real.exp ((t * ‖u‖) * ⟪(ℓ : Euc n), ‖X ω‖ • (η : Euc n)⟫_ℝ) :=
      fun t ω ↦ funext fun ℓ ↦ by
        dsimp only [Xtilde]; conv_lhs => rw [show u = ‖u‖ • (η : Euc n) by
          simp [η, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hu).ne']]
        simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm (η : Euc n)]
        ring_nf
    have hF_slice : ∀ (t : ℝ) (ω : Ω),
        (∫ ℓ : Sph n, Real.exp (t * ⟪u, Xtilde (ω, ℓ)⟫_ℝ) ∂μS) = amgf n (t * ‖u‖) (X ω) :=
      fun t ω ↦ by rw [hslice_fun t ω, ← amgf_def, ← amgf_eq_norm_smul]
    have h_in_meas : AEMeasurable (fun p : Ω × Sph n ↦ ⟪u, Xtilde p⟫_ℝ) Q :=
      (continuous_const.inner continuous_id).measurable.comp_aemeasurable hXtilde_meas
    have hF_int : ∀ t : ℝ, Integrable (fun p : Ω × Sph n ↦ Real.exp (t * ⟪u, Xtilde p⟫_ℝ)) Q :=
      fun t ↦ by
        have hF_meas : AEStronglyMeasurable
            (fun p : Ω × Sph n ↦ Real.exp (t * ⟪u, Xtilde p⟫_ℝ)) Q :=
          (Real.continuous_exp.measurable.comp_aemeasurable
            ((aemeasurable_const (b := t)).mul h_in_meas)).aestronglyMeasurable
        refine (integrable_prod_iff hF_meas).mpr ⟨.of_forall fun ω ↦ ?_, ?_⟩
        · rw [hslice_fun t ω]
          exact integrable_exp_mul_inner_uniformSphereMeasure (t * ‖u‖) (‖X ω‖ • (η : Euc n))
        · simpa only [Real.norm_of_nonneg (Real.exp_pos _).le, hF_slice t] using h_int (t * ‖u‖)
    refine ⟨hF_int, fun t ↦ ?_⟩; dsimp only [mgf]
    refine ((integral_prod _ (hF_int t)).trans (integral_congr_ae (.of_forall fun ω ↦
      hF_slice t ω))).trans_le ((h_mgf (t * ‖u‖)).trans_eq (by
        congr 1; change (t * ‖u‖) ^ 2 * σ ^ 2 / 2 = (‖u‖ ^ 2 * σ ^ 2) * t ^ 2 / 2; ring))
/-- AMGF-to-sub-Gaussian norm concentration. -/
theorem lemma_amgf_to_subgaussian_conc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : AEMeasurable X P) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_int : ∀ lam : ℝ, Integrable (fun ω ↦ amgf n lam (X ω)) P)
    (h_mgf : ∀ lam : ℝ, ∫ ω, amgf n lam (X ω) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    P.real {ω | ‖X ω‖ ≤ σ * Real.sqrt (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ))} ≥ 1 - δ := by
  have := nontrivial_euc n; let μS : Measure (Sph n) := uniformSphereMeasure (Euc n)
  let Q : Measure (Ω × Sph n) := P.prod μS; let Xtilde : Ω × Sph n → Euc n := fun p ↦ ‖X p.1‖ • p.2
  have hXtilde_subG := amgf_to_subgaussianVec_prod hX_meas h_int h_mgf
  let r : ℝ := σ * Real.sqrt (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ))
  have hprod_eq : {p : Ω × Sph n | ‖Xtilde p‖ ≤ r} = {ω | ‖X ω‖ ≤ r} ×ˢ Set.univ :=
    Set.ext fun ⟨_, _⟩ ↦ by simp [Xtilde, norm_smul]
  change 1 - δ ≤ P.real {ω | ‖X ω‖ ≤ r}
  rw [show P.real {ω | ‖X ω‖ ≤ r} = Q.real {p | ‖Xtilde p‖ ≤ r} by
    simp only [Measure.real, hprod_eq, Q]; rw [Measure.prod_prod, measure_univ, mul_one]]
  exact lemma_concentration hσ hXtilde_subG hδ hε
/-- Dimension-1 AMGF-to-sub-Gaussian Hoeffding refinement (`main.tex:433`). -/
theorem lemma_amgf_to_subgaussian_conc_dim_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin 1)}
    (hX_meas : AEMeasurable X P) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_int : ∀ lam : ℝ, Integrable (fun ω ↦ amgf 1 lam (X ω)) P)
    (h_mgf : ∀ lam : ℝ, ∫ ω, amgf 1 lam (X ω) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | ‖X ω‖ ≤ σ * Real.sqrt (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ))} ≥ 1 - δ := by
  have := nontrivial_euc 1; let μS : Measure (Sph 1) := uniformSphereMeasure (Euc 1)
  let Q : Measure (Ω × Sph 1) := P.prod μS; let Xtilde : Ω × Sph 1 → Euc 1 := fun p ↦ ‖X p.1‖ • p.2
  have hXtilde_subG := amgf_to_subgaussianVec_prod hX_meas h_int h_mgf
  let r : ℝ := σ * Real.sqrt (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ))
  have hprod_eq : {p : Ω × Sph 1 | ‖Xtilde p‖ ≤ r} = {ω | ‖X ω‖ ≤ r} ×ˢ Set.univ :=
    Set.ext fun ⟨_, _⟩ ↦ by simp [Xtilde, norm_smul]
  change 1 - δ ≤ P.real {ω | ‖X ω‖ ≤ r}
  rw [show P.real {ω | ‖X ω‖ ≤ r} = Q.real {p | ‖Xtilde p‖ ≤ r} by
    simp only [Measure.real, hprod_eq, Q]; rw [Measure.prod_prod, measure_univ, mul_one]]
  exact lemma_concentration_dim_one hσ hXtilde_subG hδ
end Papers.arxiv_2407_12225
end

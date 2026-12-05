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

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Papers.arxiv_2401_08468.IndependenceScore

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP

/-!
# Sub-Gaussian Observations, Discretization Preliminaries, and Sample Covariance Concentration

Sub-Gaussian covariance-normalized observation assumptions, empirical-process discretization and
Rademacher complexity preliminaries, and non-asymptotic and stochastic-boundedness (`O_P`) operator
norm concentration bounds for the sample second-moment matrix in noisy Independent Component
Analysis (`arXiv:2401.08468`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_08468.opNormUnitBall`,
  `Papers.arxiv_2401_08468.trace_le_card_mul_l2OpNorm`,
  `Papers.arxiv_2401_08468.IsSubgaussianCovObs`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.isSubgaussianCovObs`,
  `Papers.arxiv_2401_08468.isSubgaussianCovObs_rademacher`,
  `Papers.arxiv_2401_08468.isSubgaussianCovObs_map_noisyICAObs_rademacher`.
- `Papers.arxiv_2401_08468.integral_sSup_le_integral_sSup_sub`,
  `Papers.arxiv_2401_08468.integral_sup'_le_integral_sup'_sub`,
  `Papers.arxiv_2401_08468.one_step_discretization_subgaussian_process_sharp`,
  `Papers.arxiv_2401_08468.one_step_discretization_subgaussian_process_of_nonempty`,
  `Papers.arxiv_2401_08468.one_step_discretization_subgaussian_process`,
  `Papers.arxiv_2401_08468.rademacher_complexity_bound`.
- `Papers.arxiv_2401_08468.l2OpNorm_sampleSecondMoment_sub_tail`,
  `Papers.arxiv_2401_08468.isBigOInProbability_l2OpNorm_sampleSecondMoment_sub`,
  `Papers.arxiv_2401_08468.isBigOInProbability_l2OpNorm_sampleSecondMoment_sub_log`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`):
  - `§3.1` (lines 412, 419): `opNormUnitBall`, `IsSubgaussianCovObs`,
    `IsNoisyICAModel.isSubgaussianCovObs`, `isSubgaussianCovObs_rademacher`.
  - `§A.1.1` `\label{proposition:one_step_discretization}` (line 1441):
    `one_step_discretization_subgaussian_process_sharp`,
    `one_step_discretization_subgaussian_process_of_nonempty`,
    `one_step_discretization_subgaussian_process`.
  - `§A.1.1` `\label{remark:subgaussian_suprema}` (line 1447):
    `integral_sSup_le_integral_sSup_sub`, `integral_sup'_le_integral_sup'_sub`.
  - `§A.1.1` `\label{proposition:rademacher_complexity_bound}` (line 1452):
    `rademacher_complexity_bound`.
  - `§A.1.1` (lines 1525, 1539): `l2OpNorm_sampleSecondMoment_sub_tail`,
    `isBigOInProbability_l2OpNorm_sampleSecondMoment_sub`,
    `isBigOInProbability_l2OpNorm_sampleSecondMoment_sub_log`.

## Source correspondence notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

/-- Nonemptiness of `Fin n.1` for sample sizes `n : {n : ℕ // 2 ≤ n}`. -/
scoped instance instNonemptyFinSampleSize {n : {n : ℕ // 2 ≤ n}} : Nonempty (Fin n.1) :=
  Fin.pos_iff_nonempty.mp (by omega)

/-! ### 1. Operator-Norm Unit Ball and Sub-Gaussian Covariance-Normalized Observations -/

section SubgaussianCarriers

/-- Closed Euclidean operator-norm unit ball `{F ∈ ℝ^{k × k} : ‖F‖_2 ≤ 1}`. -/
def opNormUnitBall (k : ℕ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {F : Matrix (Fin k) (Fin k) ℝ | Matrix.l2OpNorm F ≤ 1}

theorem opNormUnitBall_def (k : ℕ) :
    opNormUnitBall k = {F : Matrix (Fin k) (Fin k) ℝ | Matrix.l2OpNorm F ≤ 1} := rfl

@[simp, grind =] theorem mem_opNormUnitBall_iff {k : ℕ} {F : Matrix (Fin k) (Fin k) ℝ} :
    F ∈ opNormUnitBall k ↔ Matrix.l2OpNorm F ≤ 1 := Iff.rfl

/-- The identity matrix lies in `opNormUnitBall k`. -/
theorem one_mem_opNormUnitBall (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ opNormUnitBall k :=
  Matrix.l2OpNorm_one_le

/-- `opNormUnitBall k` is nonempty for every dimension `k`. -/
theorem opNormUnitBall_nonempty (k : ℕ) : (opNormUnitBall k).Nonempty :=
  ⟨1, one_mem_opNormUnitBall k⟩

/-- For `F ∈ opNormUnitBall k` and any `v : Fin k → ℝ`, `‖F *ᵥ v‖₂ ≤ ‖v‖₂`. -/
theorem norm_toLp_mulVec_le_of_mem_opNormUnitBall {k : ℕ} {F : Matrix (Fin k) (Fin k) ℝ}
    (hF : F ∈ opNormUnitBall k) (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 (F *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [mem_opNormUnitBall_iff, Matrix.l2OpNorm_def] at hF
  exact ((Matrix.toEuclideanRectCLM F).le_opNorm (WithLp.toLp 2 v)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hF)

/-- For `F ∈ opNormUnitBall k` and any `t : Fin k → ℝ`, `‖Fᵀ *ᵥ t‖₂ ≤ ‖t‖₂`. -/
theorem norm_toLp_transpose_mulVec_le_of_mem_opNormUnitBall {k : ℕ} {F : Matrix (Fin k) (Fin k) ℝ}
    (hF : F ∈ opNormUnitBall k) (t : Fin k → ℝ) :
    ‖WithLp.toLp 2 (Fᵀ *ᵥ t)‖ ≤ ‖WithLp.toLp 2 t‖ :=
  norm_toLp_mulVec_le_of_mem_opNormUnitBall
    (by rw [mem_opNormUnitBall_iff, Matrix.l2OpNorm_transpose]; exact hF) t

/-- The trace of any `k × k` real matrix is at most `k * Matrix.l2OpNorm A`. -/
theorem trace_le_card_mul_l2OpNorm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    A.trace ≤ (k : ℝ) * Matrix.l2OpNorm A := by
  calc A.trace = ∑ i : Fin k, A i i := rfl
    _ ≤ ∑ _ : Fin k, Matrix.l2OpNorm A := Finset.sum_le_sum fun i _ ↦
        (le_abs_self (A i i)).trans (by simpa [Real.norm_eq_abs] using A.norm_entry_le_l2OpNorm i i)
    _ = (k : ℝ) * Matrix.l2OpNorm A := by simp

/-- Covariance-normalized sub-Gaussian observation condition requiring every linear projection
`v ⬝ᵥ x` to satisfy `HasSubgaussianMGF` with variance proxy `σ² * (v ⬝ᵥ (S *ᵥ v))`, where
`S = icaSecondMoment P x`. -/
def IsSubgaussianCovObs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) (σ : ℝ≥0) : Prop :=
  ∀ v : Fin k → ℝ,
    HasSubgaussianMGF (fun ω ↦ v ⬝ᵥ x ω)
      ((σ : ℝ) ^ 2 * (v ⬝ᵥ (icaSecondMoment P x *ᵥ v))).toNNReal P

theorem isSubgaussianCovObs_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) (σ : ℝ≥0) :
    IsSubgaussianCovObs P x σ = (∀ v : Fin k → ℝ, HasSubgaussianMGF (fun ω ↦ v ⬝ᵥ x ω)
      ((σ : ℝ) ^ 2 * (v ⬝ᵥ (icaSecondMoment P x *ᵥ v))).toNNReal P) := rfl

@[simp, grind =] theorem isSubgaussianCovObs_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {x : Ω → Fin k → ℝ} {σ : ℝ≥0} :
    IsSubgaussianCovObs P x σ ↔ ∀ v : Fin k → ℝ, HasSubgaussianMGF (fun ω ↦ v ⬝ᵥ x ω)
      ((σ : ℝ) ^ 2 * (v ⬝ᵥ (icaSecondMoment P x *ᵥ v))).toNNReal P := Iff.rfl

/-- Under `IsSubgaussianCovObs P x σ`, `x` is a sub-Gaussian Euclidean random vector with variance
proxy `σ² * ‖S‖_2`. -/
theorem IsSubgaussianCovObs.isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {x : Ω → Fin k → ℝ} {σ : ℝ≥0} (h : IsSubgaussianCovObs P x σ) :
    IsSubgaussianVec (fun ω ↦ WithLp.toLp 2 (x ω))
      (σ ^ 2 * (Matrix.l2OpNorm (icaSecondMoment P x)).toNNReal) P := by
  intro u; set S := icaSecondMoment P x
  have hproj : HasSubgaussianMGF (fun ω ↦ inner ℝ u (WithLp.toLp 2 (x ω)))
      (((σ : ℝ) ^ 2 * (u.ofLp ⬝ᵥ (S *ᵥ u.ofLp))).toNNReal) P :=
    (h u.ofLp).congr (ae_of_all _ fun ω ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm])
  refine hproj.mono ?_
  have hquad : u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) ≤ Matrix.l2OpNorm S * ‖u‖ ^ 2 := by
    have hi : u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) = inner ℝ u (Matrix.toEuclideanRectCLM S u) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hi, Matrix.l2OpNorm_def]
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((Matrix.toEuclideanRectCLM S).le_opNorm u) (norm_nonneg u)).trans_eq (by ring))
  refine Real.toNNReal_le_iff_le_coe.mpr ?_
  push_cast
  rw [Real.coe_toNNReal _ (Matrix.l2OpNorm_nonneg S)]
  exact (mul_le_mul_of_nonneg_left hquad (sq_nonneg (σ : ℝ))).trans_eq (by ring)

/-- Under `IsSubgaussianCovObs`, every coordinate `x_i` belongs to `L²(P)`. -/
theorem IsSubgaussianCovObs.memLp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {x : Ω → Fin k → ℝ} {σ : ℝ≥0} (h : IsSubgaussianCovObs P x σ) (i : Fin k) :
    MemLp (fun ω ↦ x ω i) 2 P := by
  simpa using (h.isSubgaussianVec.hasSubgaussianMGF_coord_euclideanSpace i).memLp 2

/-- Pushforward preservation of `IsSubgaussianCovObs` along an a.e.-measurable map `x`. -/
theorem IsSubgaussianCovObs.map_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {x : Ω → Fin k → ℝ} {σ : ℝ≥0} (hx : AEMeasurable x P) (h : IsSubgaussianCovObs P x σ) :
    IsSubgaussianCovObs (P.map x) id σ := by
  intro v; rw [icaSecondMoment_map_id hx]
  have hv : Measurable (fun y : Fin k → ℝ ↦ v ⬝ᵥ y) := by simp only [dotProduct]; fun_prop
  change HasSubgaussianMGF (fun y : Fin k → ℝ ↦ v ⬝ᵥ y) _ (P.map x)
  rw [← HasSubgaussianMGF.id_map_iff hv.aemeasurable, AEMeasurable.map_map_of_aemeasurable
    hv.aemeasurable hx, HasSubgaussianMGF.id_map_iff (hv.comp_aemeasurable hx)]
  exact h v

/-- Every noisy ICA model `x = B z + g` whose independent latent sources satisfy
`HasSubgaussianMGF (fun ω ↦ z ω i) (c i) P` satisfies `IsSubgaussianCovObs P x σ` with explicit
parameter `σ = √(max 1 (sup_i c_i / a_i))`, where `a_i = icaSourceVar P z i > 0`. -/
theorem IsNoisyICAModel.isSubgaussianCovObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (h : IsNoisyICAModel P B z g x V) {c : Fin k → ℝ≥0}
    (hz : ∀ i, HasSubgaussianMGF (fun ω ↦ z ω i) (c i) P) :
    IsSubgaussianCovObs P x (NNReal.sqrt
      (max 1 (Finset.univ.sup fun i : Fin k ↦ c i / (icaSourceVar P z i).toNNReal))) := by
  let M : ℝ≥0 := max 1 (Finset.univ.sup fun i : Fin k ↦ c i / (icaSourceVar P z i).toNNReal)
  intro v
  have hdot_g := h.map_dotProduct_noise v
  have hS_eq := h.secondMoment_eq
  have ha_pos : ∀ i : Fin k, 0 < icaSourceVar P z i := h.sourceVar_pos
  obtain ⟨hP, -, hmz, hmg, hind_z, -, -, -, hV, -, hind_zg, hx⟩ := isNoisyICAModel_iff.mp h
  let u : Fin k → ℝ := Bᵀ *ᵥ v
  have hobs : (fun ω ↦ v ⬝ᵥ x ω) = fun ω ↦ (∑ i : Fin k, u i * z ω i) + v ⬝ᵥ g ω := by
    ext ω; rw [hx ω, dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl
  have hind_uz : iIndepFun (fun i ω ↦ u i * z ω i) P :=
    hind_z.comp (fun i s ↦ u i * s) fun i ↦ measurable_const.mul measurable_id
  have hsub_z : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin k, u i * z ω i)
      (∑ i : Fin k, ⟨(u i) ^ 2, sq_nonneg _⟩ * c i) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hind_uz fun i _ ↦ (hz i).const_mul (u i)
  have hmg_v : Measurable (fun y : Fin k → ℝ ↦ v ⬝ᵥ y) := by simp only [dotProduct]; fun_prop
  have hsub_g : HasSubgaussianMGF (fun ω ↦ v ⬝ᵥ g ω) (v ⬝ᵥ (V *ᵥ v)).toNNReal P :=
    hasSubgaussianMGF_of_hasLaw_gaussianReal_zero ⟨(hmg_v.comp hmg).aemeasurable, hdot_g⟩
  have hind_sum_g : IndepFun (fun ω ↦ ∑ i : Fin k, u i * z ω i) (fun ω ↦ v ⬝ᵥ g ω) P :=
    hind_zg.comp (by fun_prop : Measurable fun y : Fin k → ℝ ↦ ∑ i : Fin k, u i * y i) hmg_v
  rw [hobs]
  refine (hsub_z.add_of_indepFun hsub_g hind_sum_g).mono ?_
  have hV_nn : 0 ≤ v ⬝ᵥ (V *ᵥ v) := by simpa using hV.dotProduct_mulVec_nonneg v
  have hquad_S : v ⬝ᵥ (icaSecondMoment P x *ᵥ v) =
      (∑ i : Fin k, (u i) ^ 2 * icaSourceVar P z i) + v ⬝ᵥ (V *ᵥ v) := by
    rw [hS_eq, Matrix.add_mulVec, dotProduct_add]; congr 1
    calc v ⬝ᵥ ((B * Matrix.diagonal (icaSourceVar P z) * Bᵀ) *ᵥ v)
      _ = v ⬝ᵥ (B *ᵥ (Matrix.diagonal (icaSourceVar P z) *ᵥ u)) := by
        simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ (Matrix.diagonal (icaSourceVar P z) *ᵥ u) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : Fin k, (u i) ^ 2 * icaSourceVar P z i := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hS_nn : 0 ≤ v ⬝ᵥ (icaSecondMoment P x *ᵥ v) := by
    rw [hquad_S]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (ha_pos i).le) hV_nn
  have hM_sq : ((NNReal.sqrt M : ℝ) ^ 2) = (M : ℝ) := by
    exact_mod_cast NNReal.sq_sqrt M
  rw [← NNReal.coe_le_coe]
  rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hS_nn), hM_sq, hquad_S]
  push_cast
  rw [Real.coe_toNNReal _ hV_nn]
  have h1_le_M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
  have hci_le : ∀ i : Fin k, (c i : ℝ) ≤ (M : ℝ) * icaSourceVar P z i := fun i ↦ by
    set ai : ℝ≥0 := (icaSourceVar P z i).toNNReal
    have hai_coe : (ai : ℝ) = icaSourceVar P z i := Real.coe_toNNReal _ (ha_pos i).le
    have hai_ne : ai ≠ 0 := (Real.toNNReal_pos.mpr (ha_pos i)).ne'
    have hdiv : c i / ai ≤ M :=
      (Finset.le_sup (f := fun j : Fin k ↦ c j / (icaSourceVar P z j).toNNReal)
        (Finset.mem_univ i)).trans (le_max_right _ _)
    have hmul : c i ≤ M * ai := by
      calc c i = (c i / ai) * ai := (div_mul_cancel₀ (c i) hai_ne).symm
        _ ≤ M * ai := mul_le_mul_of_nonneg_right hdiv zero_le
    rw [← hai_coe]; exact_mod_cast hmul
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
    (by nlinarith : v ⬝ᵥ (V *ᵥ v) ≤ (M : ℝ) * (v ⬝ᵥ (V *ᵥ v)))
  exact (mul_le_mul_of_nonneg_left (hci_le i) (sq_nonneg (u i))).trans_eq (by ring)

/-- Concrete instantiation of `IsSubgaussianCovObs` with `σ = 1` on the canonical Rademacher noisy
ICA model for any invertible mixing matrix `B` and positive semidefinite noise covariance `V`. -/
theorem isSubgaussianCovObs_rademacher {k : ℕ} {B V : Matrix (Fin k) (Fin k) ℝ}
    (hB : IsUnit B) (hV : V.PosSemidef) :
    IsSubgaussianCovObs
      (noisyICAMeasure (fun _ : Fin k ↦ TauCeti.Probability.rademacherMeasure) V)
      (noisyICAObs B) 1 := by
  set P := noisyICAMeasure (fun _ : Fin k ↦ TauCeti.Probability.rademacherMeasure) V
  have hmodel : IsNoisyICAModel P B noisyICASource noisyICANoise (noisyICAObs B) V :=
    isNoisyICAModel_rademacher hB hV
  have hrad_sub : HasSubgaussianMGF (id : ℝ → ℝ) 1 TauCeti.Probability.rademacherMeasure := by
    refine hasSubgaussianMGF_of_abs_le_one_of_integral_eq_zero aemeasurable_id ?_
      TauCeti.Probability.integral_id_rademacherMeasure
    rw [TauCeti.Probability.rademacherMeasure_eq, ae_add_measure_iff]
    simp
  have hz_sub : ∀ i : Fin k, HasSubgaussianMGF (fun ω ↦ noisyICASource ω i) 1 P := fun i ↦ by
    have hzi : AEMeasurable (fun ω ↦ noisyICASource ω i) P :=
      ((measurable_pi_apply i).comp measurable_fst).aemeasurable
    exact (HasSubgaussianMGF.id_map_iff hzi).mp
      (by rw [map_noisyICASource_eval]; exact hrad_sub)
  have hvar : ∀ i : Fin k, icaSourceVar P noisyICASource i = 1 := fun i ↦ by
    rw [icaSourceVar_apply]
    have hzi : AEMeasurable (fun ω ↦ noisyICASource ω i) P :=
      ((measurable_pi_apply i).comp measurable_fst).aemeasurable
    have hint := integral_map hzi (f := fun s : ℝ ↦ s ^ 2)
      (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2).aestronglyMeasurable
    rw [map_noisyICASource_eval] at hint
    rw [← hint]; simp
  have hσ : NNReal.sqrt (max 1 (Finset.univ.sup
      fun i : Fin k ↦ (1 : ℝ≥0) / (icaSourceVar P noisyICASource i).toNNReal)) = 1 := by
    have hsup : (Finset.univ.sup
        fun i : Fin k ↦ (1 : ℝ≥0) / (icaSourceVar P noisyICASource i).toNNReal) ≤ 1 :=
      Finset.sup_le fun i _ ↦ by rw [hvar i, Real.toNNReal_one, div_one]
    rw [max_eq_left hsup, NNReal.sqrt_one]
  have hres := hmodel.isSubgaussianCovObs hz_sub
  rwa [hσ] at hres

/-- Pushforward Rademacher noisy ICA observation law satisfies `IsSubgaussianCovObs · id 1`. -/
theorem isSubgaussianCovObs_map_noisyICAObs_rademacher {k : ℕ} {B V : Matrix (Fin k) (Fin k) ℝ}
    (hB : IsUnit B) (hV : V.PosSemidef) :
    IsSubgaussianCovObs
      ((noisyICAMeasure (fun _ : Fin k ↦ TauCeti.Probability.rademacherMeasure) V).map
        (noisyICAObs B)) id 1 :=
  (isSubgaussianCovObs_rademacher hB hV).map_id
    (isNoisyICAModel_rademacher hB hV).measurable_obs.aemeasurable

end SubgaussianCarriers

/-! ### 2. Empirical-Process Discretization and Rademacher Complexity Preliminaries -/

section Preliminaries

/-- For a zero-mean integrable random process indexed by an arbitrary nonempty set `S : Set ι`, the
expected supremum is bounded above by the expected pairwise oscillation over `S ×ˢ S`. -/
theorem integral_sSup_le_integral_sSup_sub {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set ι} (hS : S.Nonempty) {X : ι → Ω → ℝ}
    (hint : ∀ t ∈ S, Integrable (X t) P) (hzero : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hbdd_osc : ∀ ω, BddAbove ((fun p : ι × ι ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S)))
    (hint_sup : Integrable (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) P)
    (hint_osc : Integrable (fun ω ↦ sSup ((fun p : ι × ι ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S))) P) :
    ∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂P ≤
      ∫ ω, sSup ((fun p : ι × ι ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S)) ∂P := by
  obtain ⟨t₀, ht₀⟩ := hS
  have hle : ∫ ω, (sSup ((fun t ↦ X t ω) '' S) - X t₀ ω) ∂P ≤
      ∫ ω, sSup ((fun p : ι × ι ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S)) ∂P :=
    integral_mono (hint_sup.sub (hint t₀ ht₀)) hint_osc fun ω ↦ by
      rw [sub_le_iff_le_add]
      refine csSup_le (Set.Nonempty.image (fun t ↦ X t ω) ⟨t₀, ht₀⟩) fun _ ⟨t, ht, h⟩ ↦
        h ▸ sub_le_iff_le_add.mp ?_
      exact le_csSup (hbdd_osc ω) ⟨(t, t₀), Set.mk_mem_prod ht ht₀, rfl⟩
  rwa [integral_sub hint_sup (hint t₀ ht₀), hzero t₀ ht₀, sub_zero] at hle

/-- Specialization of `integral_sSup_le_integral_sSup_sub` to a nonempty finite set `S`. -/
theorem integral_sup'_le_integral_sup'_sub {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Finset ι} (hS : S.Nonempty) {X : ι → Ω → ℝ}
    (hint : ∀ t ∈ S, Integrable (X t) P) (hzero : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hint_sup : Integrable (fun ω ↦ S.sup' hS (fun t ↦ X t ω)) P)
    (hint_osc : Integrable (fun ω ↦ (S ×ˢ S).sup' (hS.product hS)
      (fun p ↦ X p.1 ω - X p.2 ω)) P) :
    ∫ ω, S.sup' hS (fun t ↦ X t ω) ∂P ≤
      ∫ ω, (S ×ˢ S).sup' (hS.product hS) (fun p ↦ X p.1 ω - X p.2 ω) ∂P := by
  have hsup_eq : ∀ ω, S.sup' hS (fun t ↦ X t ω) = sSup ((fun t ↦ X t ω) '' (S : Set ι)) :=
    fun ω ↦ Finset.sup'_eq_csSup_image S hS _
  have hosc_eq : ∀ ω, (S ×ˢ S).sup' (hS.product hS) (fun p ↦ X p.1 ω - X p.2 ω) =
      sSup ((fun p : ι × ι ↦ X p.1 ω - X p.2 ω) '' ((S : Set ι) ×ˢ (S : Set ι))) := fun ω ↦ by
    rw [← Finset.coe_product]; exact Finset.sup'_eq_csSup_image (S ×ˢ S) (hS.product hS) _
  simp_rw [hsup_eq] at hint_sup ⊢; simp_rw [hosc_eq] at hint_osc ⊢
  exact integral_sSup_le_integral_sSup_sub (Finset.coe_nonempty.mpr hS)
    (fun t ht ↦ hint t (Finset.mem_coe.mp ht)) (fun t ht ↦ hzero t (Finset.mem_coe.mp ht))
    (fun ω ↦ ((S.finite_toSet.prod S.finite_toSet).image _).bddAbove) hint_sup hint_osc

/-- One-step discretization bound for a sub-Gaussian increment process on an arbitrary nonempty
pseudo-metric set `S` of diameter at most `D` covered by a finite `δ`-net `N ⊆ S`. Proves the
sharp constant `2 * σ * D * √(log N.card)` (which implies `4 * σ * D * √(log N.card)`). -/
theorem one_step_discretization_subgaussian_process_sharp {Ω T : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace T] {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ P) {S : Set T} (hS : S.Nonempty) {N : Finset T}
    (hNne : N.Nonempty) (hNsub : (N : Set T) ⊆ S) {D δ : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D) (hcover : ∀ s ∈ S, ∃ c ∈ N, dist s c ≤ δ)
    (hbdd_loc : ∀ ω, BddAbove ((fun p : T × T ↦ X p.1 ω - X p.2 ω) ''
      {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ}))
    (hint_osc : Integrable (fun ω ↦
      sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S))) P)
    (hint_loc : Integrable (fun ω ↦
      sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) ''
        {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ})) P) :
    ∫ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S)) ∂P ≤
      2 * ∫ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) ''
          {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ}) ∂P +
        2 * (σ : ℝ) * D * √(Real.log N.card) := by
  classical
  let locSet : Set (T × T) := {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ}
  have hNN : (N ×ˢ N).Nonempty := hNne.product hNne
  obtain ⟨c₀, hc₀⟩ := hNne
  have hex : ∀ s : T, ∃ c : T, s ∈ S → c ∈ N ∧ dist s c ≤ δ := fun s ↦
    if hs : s ∈ S then let ⟨c, hcN, hd⟩ := hcover s hs; ⟨c, fun _ ↦ ⟨hcN, hd⟩⟩
    else ⟨c₀, fun h ↦ (hs h).elim⟩
  choose proj hproj using hex
  have hsubG_N : ∀ p ∈ N ×ˢ N, HasSubgaussianMGF (fun ω ↦ X p.1 ω - X p.2 ω)
      ((σ * D.toNNReal) ^ 2) P := fun p hp ↦ (hX.hasSubgaussianMGF_sub p.1 p.2).mono <|
    pow_le_pow_left' (mul_le_mul_of_nonneg_left (by
      rw [← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal D hD]
      exact hdiam p.1 (hNsub (Finset.mem_coe.mpr (Finset.mem_product.mp hp).1))
        p.2 (hNsub (Finset.mem_coe.mpr (Finset.mem_product.mp hp).2))) zero_le) 2
  have hpt : ∀ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S)) ≤
      2 * sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' locSet) +
        (N ×ˢ N).sup' hNN (fun p ↦ X p.1 ω - X p.2 ω) := fun ω ↦
    csSup_le ((hS.prod hS).image _) fun _ ⟨p, hp, h⟩ ↦ h ▸ by
      obtain ⟨h1, h2⟩ := Set.mem_prod.mp hp
      obtain ⟨hp1, hd1⟩ := hproj p.1 h1; obtain ⟨hp2, hd2⟩ := hproj p.2 h2
      have h1' := le_csSup (hbdd_loc ω)
        ⟨(p.1, proj p.1), ⟨h1, hNsub (Finset.mem_coe.mpr hp1), hd1⟩, rfl⟩
      have h2' := le_csSup (hbdd_loc ω)
        ⟨(proj p.2, p.2), ⟨hNsub (Finset.mem_coe.mpr hp2), h2, by rwa [dist_comm]⟩, rfl⟩
      have hN' := Finset.le_sup' (s := N ×ˢ N) (f := fun q : T × T ↦ X q.1 ω - X q.2 ω)
        (Finset.mk_mem_product hp1 hp2)
      linarith
  have hint_N := integrable_sup'_of_hasSubgaussianMGF hNN hsubG_N
  have hint_le : ∫ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S)) ∂P ≤
      2 * ∫ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' locSet) ∂P +
        ∫ ω, (N ×ˢ N).sup' hNN (fun p ↦ X p.1 ω - X p.2 ω) ∂P := by
    calc ∫ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S)) ∂P
      _ ≤ ∫ ω, (2 * sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' locSet) +
            (N ×ˢ N).sup' hNN (fun p ↦ X p.1 ω - X p.2 ω)) ∂P :=
          integral_mono hint_osc ((hint_loc.const_mul 2).add hint_N) hpt
      _ = _ := by rw [integral_add (hint_loc.const_mul 2) hint_N, integral_const_mul]
  have hmaxN := integral_sup'_le_sqrt_of_hasSubgaussianMGF hNN hsubG_N
  have hboundN : √(2 * (((σ * D.toNNReal) ^ 2 : ℝ≥0) : ℝ) * Real.log (N ×ˢ N).card) =
      2 * (σ : ℝ) * D * √(Real.log N.card) := by
    rw [Finset.card_product, Nat.cast_mul, ← sq, Real.log_pow,
      show 2 * (((σ * D.toNNReal) ^ 2 : ℝ≥0) : ℝ) * ((2 : ℕ) * Real.log N.card) =
        (2 * (σ : ℝ) * D) ^ 2 * Real.log N.card by
          push_cast; rw [Real.coe_toNNReal D hD]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  linarith

/-- One-step discretization bound for a sub-Gaussian increment process on an arbitrary nonempty
pseudo-metric set `S` of diameter at most `D` covered by a finite `δ`-net `N ⊆ S`. -/
theorem one_step_discretization_subgaussian_process_of_nonempty {Ω T : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace T] {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ P) {S : Set T} (hS : S.Nonempty) {N : Finset T}
    (hNne : N.Nonempty) (hNsub : (N : Set T) ⊆ S) {D δ : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D) (hcover : ∀ s ∈ S, ∃ c ∈ N, dist s c ≤ δ)
    (hbdd_loc : ∀ ω, BddAbove ((fun p : T × T ↦ X p.1 ω - X p.2 ω) ''
      {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ}))
    (hint_osc : Integrable (fun ω ↦
      sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S))) P)
    (hint_loc : Integrable (fun ω ↦
      sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) ''
        {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ})) P) :
    ∫ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' (S ×ˢ S)) ∂P ≤
      2 * ∫ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) ''
          {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ}) ∂P +
        4 * (σ : ℝ) * D * √(Real.log N.card) := by
  have hsharp := one_step_discretization_subgaussian_process_sharp hX hS hNne hNsub hD hdiam
    hcover hbdd_loc hint_osc hint_loc
  have hnn : 0 ≤ (σ : ℝ) * D * √(Real.log N.card) := by positivity
  linarith

/-- Specialization of `one_step_discretization_subgaussian_process_of_nonempty` to a nonempty
finite pseudo-metric set `S` covered by a `δ`-net `N ⊆ S` with `10 ≤ N.card`. -/
theorem one_step_discretization_subgaussian_process {Ω T : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace T] {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ P) {S N : Finset T} (hS : S.Nonempty)
    (hNsub : N ⊆ S) (hN10 : 10 ≤ N.card) {D δ : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D) (hcover : ∀ s ∈ S, ∃ c ∈ N, dist s c ≤ δ) :
    ∫ ω, (S ×ˢ S).sup' (hS.product hS) (fun p ↦ X p.1 ω - X p.2 ω) ∂P ≤
      2 * ∫ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) ''
          {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ}) ∂P +
        4 * (σ : ℝ) * D * √(Real.log N.card) := by
  classical
  let pairs := (S ×ˢ S).filter (fun p : T × T ↦ dist p.1 p.2 ≤ δ)
  have hpairs : pairs.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hS
    exact ⟨(s₀, s₀), Finset.mem_filter.mpr ⟨Finset.mk_mem_product hs₀ hs₀, by
      obtain ⟨c, -, hc⟩ := hcover s₀ hs₀; simpa using dist_nonneg.trans hc⟩⟩
  have hpairs_coe :
      (pairs : Set (T × T)) = {p : T × T | p.1 ∈ (S : Set T) ∧ p.2 ∈ (S : Set T) ∧
        dist p.1 p.2 ≤ δ} := by
    ext p; simp [pairs, and_assoc]
  have hosc_eq : ∀ ω, (S ×ˢ S).sup' (hS.product hS) (fun p ↦ X p.1 ω - X p.2 ω) =
      sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' ((S : Set T) ×ˢ (S : Set T))) := fun ω ↦ by
    rw [← Finset.coe_product]; exact Finset.sup'_eq_csSup_image (S ×ˢ S) (hS.product hS) _
  have hloc_eq : ∀ ω, sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) ''
      {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ}) =
      pairs.sup' hpairs (fun p ↦ X p.1 ω - X p.2 ω) := fun ω ↦ by
    rw [show {p : T × T | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ δ} = (pairs : Set (T × T)) from
      hpairs_coe.symm, ← Finset.sup'_eq_csSup_image pairs hpairs]
  have hsubG : ∀ p ∈ S ×ˢ S, HasSubgaussianMGF (fun ω ↦ X p.1 ω - X p.2 ω)
      ((σ * D.toNNReal) ^ 2) P := fun p hp ↦ (hX.hasSubgaussianMGF_sub p.1 p.2).mono <|
    pow_le_pow_left' (mul_le_mul_of_nonneg_left (by
      rw [← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal D hD]
      exact hdiam p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2) zero_le) 2
  have hint_osc : Integrable (fun ω ↦
      sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) '' ((S : Set T) ×ˢ (S : Set T)))) P := by
    simp_rw [← hosc_eq]; exact integrable_sup'_of_hasSubgaussianMGF (hS.product hS) hsubG
  have hint_loc : Integrable (fun ω ↦ sSup ((fun p : T × T ↦ X p.1 ω - X p.2 ω) ''
      {p : T × T | p.1 ∈ (S : Set T) ∧ p.2 ∈ (S : Set T) ∧ dist p.1 p.2 ≤ δ})) P := by
    simp_rw [← hpairs_coe, ← Finset.sup'_eq_csSup_image pairs hpairs]
    exact integrable_sup'_of_hasSubgaussianMGF hpairs fun p hp ↦
      hsubG p (Finset.filter_subset _ (S ×ˢ S) hp)
  simp_rw [hosc_eq]
  exact one_step_discretization_subgaussian_process_of_nonempty hX (Finset.coe_nonempty.mpr hS)
    (Finset.card_pos.mp (by omega)) (Finset.coe_subset.mpr hNsub) hD
    (fun s hs t ht ↦ hdiam s (Finset.mem_coe.mp hs) t (Finset.mem_coe.mp ht))
    (fun s hs ↦ hcover s (Finset.mem_coe.mp hs))
    (fun ω ↦ by rw [← hpairs_coe]; exact (pairs.finite_toSet.image _).bddAbove)
    hint_osc hint_loc

/-- High-probability uniform empirical deviation bound via Rademacher complexity for a pointwise
separable `b`-bounded measurable function class `𝒞`. -/
theorem rademacher_complexity_bound {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {𝒞 : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒞) (hmeas : ∀ f ∈ 𝒞, Measurable f) {b : ℝ} (hb : 0 < b)
    (hbdd : ∀ f ∈ 𝒞, ∀ z, |f z| ≤ b) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - Real.exp (-(n : ℝ) * δ ^ 2 / (2 * b ^ 2)) ≤
      (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | empiricalSupDiscrepancy P 𝒞 x ≤
            2 * absPopulationRademacherComplexity (Fin n) P 𝒞 + δ} := by
  have htail := measureReal_empiricalSupDiscrepancy_ge_two_mul_absRad_add_le P hn hsep hmeas hb
    hbdd hδ
  have h1 : (1 : ℝ) ≤
      (Measure.pi fun _ : Fin n ↦ P).real {x | empiricalSupDiscrepancy P 𝒞 x ≤
        2 * absPopulationRademacherComplexity (Fin n) P 𝒞 + δ} +
      (Measure.pi fun _ : Fin n ↦ P).real {x |
        2 * absPopulationRademacherComplexity (Fin n) P 𝒞 + δ ≤
          empiricalSupDiscrepancy P 𝒞 x} :=
    (probReal_univ (μ := Measure.pi fun _ : Fin n ↦ P)).symm.le.trans <|
      (measureReal_mono fun x _ ↦
        (le_total (empiricalSupDiscrepancy P 𝒞 x) _).elim Or.inl Or.inr).trans
        (measureReal_union_le _ _)
  linarith

end Preliminaries

/-! ### 3. Sample Second-Moment Operator-Norm Concentration -/

section SampleCovarianceConcentration

private lemma eLuxemburgNorm_psi2_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≤ ENNReal.ofReal (√(6 * (c : ℝ))) := by
  rcases eq_zero_or_pos c with rfl | hc
  · rw [MeasureTheory.eLuxemburgNorm_congr_ae hX.ae_eq_zero_of_hasSubgaussianMGF_zero,
      MeasureTheory.eLuxemburgNorm_zero_of_map_zero (expPowerYoung_zero (by norm_num))]
    exact zero_le
  · have hc_pos : (0 : ℝ) < c := mod_cast hc
    have hbd := eLuxemburgNorm_expPowerYoung_two_le_of_tail hX.aestronglyMeasurable
      zero_lt_two (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * c)) fun t ht ↦ by
        have hpow : -((t / √(2 * (c : ℝ))) ^ 2) = -t ^ 2 / (2 * (c : ℝ)) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hpow, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal (by
          simpa [Measure.real, Real.norm_eq_abs] using hX.measure_abs_ge_le hc ht)
    refine hbd.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 + 2)]; congr 1; ring

private lemma eLuxemburgNorm_psi1_prod_centered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U V : Ω → ℝ} {c : ℝ≥0}
    (hU : HasSubgaussianMGF U c μ) (hV : HasSubgaussianMGF V c μ) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (fun ω ↦ U ω * V ω - ∫ ω', U ω' * V ω' ∂μ) μ ≤ ENNReal.ofReal (15 * (c : ℝ)) := by
  have hY1 := isYoungFunction_expPowerYoung (p := 1) le_rfl
  have hUV : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ U ω * V ω) μ ≤
      ENNReal.ofReal (6 * (c : ℝ)) :=
    (eLuxemburgNorm_expPowerYoung_one_mul_le hU.aestronglyMeasurable hV.aestronglyMeasurable).trans
      ((mul_le_mul' (eLuxemburgNorm_psi2_le hU) (eLuxemburgNorm_psi2_le hV)).trans_eq (by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by positivity)]))
  have hU2 : MemLp U 2 μ := by simpa using hU.memLp 2
  have hV2 : MemLp V 2 μ := by simpa using hV.memLp 2
  have hmean : |∫ ω', U ω' * V ω' ∂μ| ≤ (c : ℝ) := by
    have hle : ∫ ω, |U ω * V ω| ∂μ ≤ ∫ ω, (U ω ^ 2 + V ω ^ 2) / 2 ∂μ :=
      integral_mono (hU2.integrable_mul hV2).abs
        ((hU2.integrable_sq.add hV2.integrable_sq).div_const 2) fun ω ↦ by
          rw [abs_mul]; nlinarith [sq_nonneg (|U ω| - |V ω|), sq_abs (U ω), sq_abs (V ω)]
    rw [integral_div, integral_add hU2.integrable_sq hV2.integrable_sq] at hle
    have hnorm : |∫ ω', U ω' * V ω' ∂μ| ≤ ∫ ω', |U ω' * V ω'| ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun ω' ↦ U ω' * V ω')
    linarith [hU.integral_sq_le, hV.integral_sq_le]
  have hconst : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
      (fun _ : Ω ↦ -(∫ ω', U ω' * V ω' ∂μ)) μ ≤ ENNReal.ofReal (9 * (c : ℝ)) := by
    refine (eLuxemburgNorm_expPowerYoung_one_const _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos zero_lt_two; norm_num at this; exact this
    have hdiv : |∫ ω', U ω' * V ω' ∂μ| / Real.log 2 ≤ (c : ℝ) / (1 / 2) :=
      (div_le_div_of_nonneg_right hmean (by linarith)).trans
        (div_le_div_of_nonneg_left c.coe_nonneg (by norm_num) hlog2)
    linarith [c.coe_nonneg]
  rw [show (fun ω ↦ U ω * V ω - ∫ ω', U ω' * V ω' ∂μ) =
    (fun ω ↦ U ω * V ω) + fun _ ↦ -(∫ ω', U ω' * V ω' ∂μ) from funext fun _ ↦ sub_eq_add_neg _ _]
  exact (MeasureTheory.eLuxemburgNorm_add_le hY1
    (hU.aestronglyMeasurable.mul hV.aestronglyMeasurable) aestronglyMeasurable_const).trans
    ((add_le_add hUV hconst).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))

private lemma quad_sampleSecondMoment_sub {k n : ℕ} [Nonempty (Fin n)] {μ : Measure (Fin k → ℝ)}
    (hmem : ∀ i, MemLp (fun y : Fin k → ℝ ↦ y i) 2 μ) (ω : Fin n → Fin k → ℝ)
    (u v : EuclideanSpace ℝ (Fin k)) :
    u.ofLp ⬝ᵥ ((icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
        Measure (Fin k → ℝ)) id - icaSecondMoment μ id) *ᵥ v.ofLp) =
      (n : ℝ)⁻¹ * ∑ r : Fin n,
        ((u.ofLp ⬝ᵥ ω r) * (v.ofLp ⬝ᵥ ω r) - ∫ y, (u.ofLp ⬝ᵥ y) * (v.ofLp ⬝ᵥ y) ∂μ) := by
  have hint : ∀ a b : Fin k, Integrable (fun y : Fin k → ℝ ↦ y a * y b) μ :=
    fun a b ↦ (hmem a).integrable_mul (hmem b)
  have hpop : u.ofLp ⬝ᵥ (icaSecondMoment μ id *ᵥ v.ofLp) =
      ∫ y, (u.ofLp ⬝ᵥ y) * (v.ofLp ⬝ᵥ y) ∂μ := by
    rw [show (fun y : Fin k → ℝ ↦ (u.ofLp ⬝ᵥ y) * (v.ofLp ⬝ᵥ y)) =
        fun y ↦ ∑ a : Fin k, ∑ b : Fin k, (u.ofLp a * v.ofLp b) * (y a * y b) by
      ext y; simp only [dotProduct]; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring,
      integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hint a b).const_mul _]
    simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, integral_finsetSum Finset.univ fun b _ ↦ (hint a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, icaSecondMoment_apply]; simp only [id_eq]; ring
  have hemp : u.ofLp ⬝ᵥ (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
      Measure (Fin k → ℝ)) id *ᵥ v.ofLp) =
      (n : ℝ)⁻¹ * ∑ r : Fin n, (u.ofLp ⬝ᵥ ω r) * (v.ofLp ⬝ᵥ ω r) := by
    simp only [dotProduct, Matrix.mulVec, icaSecondMoment_empiricalMeasureOfFintype,
      Fintype.card_fin]
    calc ∑ a : Fin k, u.ofLp a * ∑ b : Fin k,
          ((n : ℝ)⁻¹ * ∑ r : Fin n, ω r a * ω r b) * v.ofLp b
      _ = ∑ a : Fin k, ∑ r : Fin n,
            (n : ℝ)⁻¹ * ((u.ofLp a * ω r a) * ∑ b : Fin k, v.ofLp b * ω r b) :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.mul_sum]
            have h1 : ∀ b : Fin k,
                u.ofLp a * (((n : ℝ)⁻¹ * ∑ r : Fin n, ω r a * ω r b) * v.ofLp b) =
                  ∑ r : Fin n, (n : ℝ)⁻¹ * ((u.ofLp a * ω r a) * (v.ofLp b * ω r b)) := fun b ↦ by
              calc u.ofLp a * (((n : ℝ)⁻¹ * ∑ r : Fin n, ω r a * ω r b) * v.ofLp b)
                _ = (u.ofLp a * v.ofLp b * (n : ℝ)⁻¹) * ∑ r : Fin n, ω r a * ω r b := by ring
                _ = ∑ r : Fin n, (u.ofLp a * v.ofLp b * (n : ℝ)⁻¹) * (ω r a * ω r b) :=
                  Finset.mul_sum _ _ _
                _ = ∑ r : Fin n, (n : ℝ)⁻¹ * ((u.ofLp a * ω r a) * (v.ofLp b * ω r b)) :=
                  Finset.sum_congr rfl fun _ _ ↦ by ring
            simp_rw [h1]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ r : Fin n, (n : ℝ)⁻¹ *
            ((∑ a : Fin k, u.ofLp a * ω r a) * (∑ b : Fin k, v.ofLp b * ω r b)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, Finset.sum_mul]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fintype.card_fin n ▸ Fintype.card_pos (α := Fin n)
    exact Nat.cast_ne_zero.mpr this.ne'
  rw [Matrix.sub_mulVec, dotProduct_sub, hemp, hpop, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_ne]

/-- Non-asymptotic sample second-moment operator-norm concentration tail bound for `n ≥ 1`
independent draws under `IsSubgaussianCovObs μ id σ`. -/
theorem l2OpNorm_sampleSecondMoment_sub_tail {k n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ] {σ : ℝ≥0}
    (hsub : IsSubgaussianCovObs μ id σ) {t : ℝ} (ht : 0 < t) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let S := icaSecondMoment μ id
    let x := 2 * (k : ℝ) * Real.log 9 + t
    (Measure.pi fun _ : Fin n ↦ μ).real
        {ω : Fin n → Fin k → ℝ |
          360 * (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * (√(x / n) + x / n) <
            Matrix.l2OpNorm
              (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
                Measure (Fin k → ℝ)) id - S)} ≤ 2 * Real.exp (-t) := by
  have hne_n : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  dsimp only; set S := icaSecondMoment μ id; set x : ℝ := 2 * (k : ℝ) * Real.log 9 + t
  set Pn : Measure (Fin n → Fin k → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  set c : ℝ≥0 := σ ^ 2 * (Matrix.l2OpNorm S).toNNReal
  have hc_val : (c : ℝ) = (σ : ℝ) ^ 2 * Matrix.l2OpNorm S := by
    simp only [c, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (Matrix.l2OpNorm_nonneg S)]
  have hvec : IsSubgaussianVec (fun y : Fin k → ℝ ↦ WithLp.toLp 2 y) c μ := hsub.isSubgaussianVec
  rcases eq_zero_or_pos c with hc0 | hc_pos
  · have hae_zero : ∀ᵐ y ∂μ, y = 0 := (ae_all_iff.mpr fun i ↦ by
      have h0 := hc0 ▸ hvec.hasSubgaussianMGF_coord_euclideanSpace i
      exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero).mono fun y hy ↦ funext hy
    have hS0 : S = 0 := Matrix.ext fun i j ↦ by
      change icaSecondMoment μ id i j = 0; rw [icaSecondMoment_apply]; simp only [id_eq]
      rw [integral_congr_ae (hae_zero.mono fun y hy ↦
        show y i * y j = (0 : ℝ) by simp [hy]), integral_zero]
    have hae_pi : ∀ᵐ ω ∂Pn, ∀ r : Fin n, ω r = 0 := ae_all_iff.mpr fun r ↦
      ae_of_ae_map (measurable_pi_apply r).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ μ) r).map_eq.symm ▸ hae_zero)
    have hnull : Pn {ω | 360 * (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * (√(x / n) + x / n) <
        Matrix.l2OpNorm (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (Fin k → ℝ)) id - S)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hae_pi] with ω hω
      simp only [not_lt]
      have hShat0 : icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (Fin k → ℝ)) id = 0 :=
        Matrix.ext fun i j ↦ by rw [icaSecondMoment_empiricalMeasureOfFintype]; simp [hω]
      rw [hShat0, hS0, sub_self, Matrix.l2OpNorm_zero]; simp
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
  · have hK_pos : 0 < 15 * (c : ℝ) := by positivity
    have hx_pos : 0 < x := by
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * (k : ℝ))
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9))]
    obtain ⟨N, hNsub, hNcov, hNcard⟩ :=
      exists_finset_isCover_sphere_euclideanSpace k (η := (1 / 4 : ℝ≥0)) (by norm_num)
    have hNcard9 : (N.card : ℝ) ≤ 9 ^ k := by
      rwa [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hNcard
    rcases N.eq_empty_or_nonempty with rfl | hNne
    · have hk0 : k = 0 := by
        by_contra hk
        let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hk⟩ 1
        have hne := hNcov.nonempty ⟨e, by simp [e]⟩; simp at hne
      subst hk0
      have hemp : {ω : Fin n → Fin 0 → ℝ |
          360 * (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * (√(x / n) + x / n) <
            Matrix.l2OpNorm (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
              Measure (Fin 0 → ℝ)) id - S)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [Subsingleton.elim (_ - S) 0, Subsingleton.elim S 0, Matrix.l2OpNorm_zero]; simp
      rw [hemp, measureReal_empty]; positivity
    · have hNball : (N : Set (EuclideanSpace ℝ (Fin k))) ⊆ Metric.closedBall 0 1 :=
        hNsub.trans Metric.sphere_subset_closedBall
      have hsub_ev : {ω : Fin n → Fin k → ℝ |
          360 * (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * (√(x / n) + x / n) <
            Matrix.l2OpNorm (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
              Measure (Fin k → ℝ)) id - S)} ⊆
          ⋃ p ∈ N ×ˢ N, {ω : Fin n → Fin k → ℝ |
            12 * (15 * (c : ℝ)) * (√(x / n) + x / n) <
              |(n : ℝ)⁻¹ * ∑ r : Fin n, ((p.1.ofLp ⬝ᵥ ω r) * (p.2.ofLp ⬝ᵥ ω r) -
                ∫ y, (p.1.ofLp ⬝ᵥ y) * (p.2.ofLp ⬝ᵥ y) ∂μ)|} := by
        intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
        by_contra hall; push Not at hall
        have hspec := spectralNorm_le_of_isCover_sphere
          (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (Fin k → ℝ)) id - S)
          (η := (1 / 4 : ℝ≥0)) (by norm_num) (M := 12 * (15 * (c : ℝ)) * (√(x / n) + x / n))
          (by positivity) hNball hNcov hNcov fun u hu v hv ↦ by
            rw [quad_sampleSecondMoment_sub hsub.memLp_coord ω u v]
            exact hall (u, v) (Finset.mk_mem_product hu hv)
        change Matrix.l2OpNorm _ ≤ _ at hspec
        have hfac : (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ * (12 * (15 * (c : ℝ)) * (√(x / n) + x / n)) =
            360 * (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * (√(x / n) + x / n) := by
          rw [hc_val]; norm_num; ring
        linarith
      have hpair : ∀ p ∈ N ×ˢ N, Pn.real {ω : Fin n → Fin k → ℝ |
            12 * (15 * (c : ℝ)) * (√(x / n) + x / n) <
              |(n : ℝ)⁻¹ * ∑ r : Fin n, ((p.1.ofLp ⬝ᵥ ω r) * (p.2.ofLp ⬝ᵥ ω r) -
                ∫ y, (p.1.ofLp ⬝ᵥ y) * (p.2.ofLp ⬝ᵥ y) ∂μ)|} ≤ 2 * Real.exp (-x) := by
        intro p hp
        let f : (Fin k → ℝ) → ℝ := fun y ↦
          (p.1.ofLp ⬝ᵥ y) * (p.2.ofLp ⬝ᵥ y) - ∫ y', (p.1.ofLp ⬝ᵥ y') * (p.2.ofLp ⬝ᵥ y') ∂μ
        have hf_m : Measurable f := by simp only [f, dotProduct]; fun_prop
        have hp1_le : ‖p.1‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hNball (Finset.mem_product.mp hp).1
        have hp2_le : ‖p.2‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hNball (Finset.mem_product.mp hp).2
        have hU : HasSubgaussianMGF (fun y : Fin k → ℝ ↦ p.1.ofLp ⬝ᵥ y) c μ :=
          (hvec.hasSubgaussianMGF_inner_of_norm_le_one hp1_le).congr
            (ae_of_all _ fun y ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm])
        have hV : HasSubgaussianMGF (fun y : Fin k → ℝ ↦ p.2.ofLp ⬝ᵥ y) c μ :=
          (hvec.hasSubgaussianMGF_inner_of_norm_le_one hp2_le).congr
            (ae_of_all _ fun y ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm])
        have hU2 : MemLp (fun y : Fin k → ℝ ↦ p.1.ofLp ⬝ᵥ y) 2 μ := by simpa using hU.memLp 2
        have hV2 : MemLp (fun y : Fin k → ℝ ↦ p.2.ofLp ⬝ᵥ y) 2 μ := by simpa using hV.memLp 2
        have hUV_int : Integrable (fun y : Fin k → ℝ ↦ (p.1.ofLp ⬝ᵥ y) * (p.2.ofLp ⬝ᵥ y)) μ :=
          hU2.integrable_mul hV2
        have hmean_f : ∫ y, f y ∂μ = 0 := by
          dsimp only [f]
          rw [integral_sub hUV_int (integrable_const _), integral_const,
            probReal_univ, smul_eq_mul, one_mul, sub_self]
        have horl_f : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) f μ ≤
            ENNReal.ofReal (15 * (c : ℝ)) := eLuxemburgNorm_psi1_prod_centered hU hV
        refine bernstein_orliczPsi1_tail hn hK_pos hx_pos
          ((iIndepFun_pi (μ := fun _ : Fin n ↦ μ) fun _ ↦ aemeasurable_id).comp
            (fun _ ↦ f) fun _ ↦ hf_m)
          (fun r ↦ (hf_m.comp (measurable_pi_apply r)).aestronglyMeasurable)
          (fun r ↦ by
            change ∫ ω, f (ω r) ∂Pn = 0
            rw [← integral_map (measurable_pi_apply r).aemeasurable hf_m.aestronglyMeasurable,
              (measurePreserving_eval (fun _ : Fin n ↦ μ) r).map_eq, hmean_f])
          (fun r ↦ ?_)
        have hY1 := isYoungFunction_expPowerYoung (p := 1) le_rfl
        set Kn : ℝ≥0 := (15 * (c : ℝ)).toNNReal
        have hKc : (Kn : ℝ) = 15 * (c : ℝ) := Real.coe_toNNReal _ hK_pos.le
        have hKp : 0 < Kn := Real.toNNReal_pos.mpr hK_pos
        change MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
          (f ∘ fun ω : Fin n → Fin k → ℝ ↦ ω r) Pn ≤ _
        rw [← hKc, ENNReal.ofReal_coe_nnreal] at horl_f ⊢
        rw [MeasureTheory.eLuxemburgNorm_le_coe_iff hY1
          (hf_m.comp (measurable_pi_apply r)).aestronglyMeasurable hKp]
        rw [MeasureTheory.eLuxemburgNorm_le_coe_iff hY1 hf_m.aestronglyMeasurable hKp] at horl_f
        have hlint : ∫⁻ ω, expPowerYoung 1 (‖(f ∘ fun ω : Fin n → Fin k → ℝ ↦ ω r) ω‖₊ / Kn) ∂Pn =
            ∫⁻ y, expPowerYoung 1 (‖f y‖₊ / Kn) ∂μ := by
          have hm1 : Measurable (fun y : Fin k → ℝ ↦ expPowerYoung 1 (‖f y‖₊ / Kn)) :=
            hY1.measurable.comp (hf_m.nnNorm.div_const Kn)
          rw [← (measurePreserving_eval (fun _ : Fin n ↦ μ) r).map_eq,
            lintegral_map hm1 (measurable_pi_apply r)]; rfl
        rwa [hlint]
      calc Pn.real _
        _ ≤ ∑ p ∈ N ×ˢ N, Pn.real _ :=
          (measureReal_mono hsub_ev (measure_ne_top Pn _)).trans
            (measureReal_biUnion_finset_le (N ×ˢ N) _)
        _ ≤ ((N ×ˢ N).card : ℝ) * (2 * Real.exp (-x)) :=
          (Finset.sum_le_sum hpair).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (9 ^ k) ^ 2 * (2 * Real.exp (-x)) := by
          rw [Finset.card_product, Nat.cast_mul, ← sq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hNcard9 2)
            (by positivity)
        _ = 2 * Real.exp (-t) := by
          have h9 : ((9 : ℝ) ^ k) ^ 2 = Real.exp (2 * (k : ℝ) * Real.log 9) := by
            rw [← pow_mul, mul_comm k 2,
              show 2 * (k : ℝ) * Real.log 9 = ((2 * k : ℕ) : ℝ) * Real.log 9 by push_cast; ring,
              ← Real.log_pow, Real.exp_log (by positivity)]
          rw [h9]; dsimp only [x]
          calc Real.exp (2 * (k : ℝ) * Real.log 9) *
                (2 * Real.exp (-(2 * (k : ℝ) * Real.log 9 + t)))
            _ = 2 * (Real.exp (2 * (k : ℝ) * Real.log 9) *
                  Real.exp (-(2 * (k : ℝ) * Real.log 9 + t))) := by ring
            _ = 2 * Real.exp (-t) := by rw [← Real.exp_add]; congr 2; ring

/-- Stochastic boundedness (`O_P`) of the sample second-moment operator-norm error across
`n : {n : ℕ // 2 ≤ n}`: under `IsSubgaussianCovObs μ id σ`,
`‖Ŝ - S‖_2 = O_P(σ² * ‖S‖_2 * √(k / n))`. -/
theorem isBigOInProbability_l2OpNorm_sampleSecondMoment_sub {k : ℕ}
    {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ] {σ : ℝ≥0}
    (hsub : IsSubgaussianCovObs μ id σ) :
    let S := icaSecondMoment μ id
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ)
      (fun n (ω : Fin n.1 → Fin k → ℝ) ↦ Matrix.l2OpNorm
        (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (Fin k → ℝ)) id - S))
      (fun n ↦ (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * √((k : ℝ) / n.1)) := by
  dsimp only; set S := icaSecondMoment μ id
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine isBigOInProbability_of_le_const (C := 0) fun _ ω ↦ ?_
    rw [zero_mul, Subsingleton.elim
      (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
        Measure (Fin 0 → ℝ)) id - S) 0, Matrix.l2OpNorm_zero, abs_zero]
  · intro ε hε
    set t : ℝ := max 1 (Real.log (2 / ε))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set A : ℝ := 2 * Real.log 9 + t
    have hA_pos : 0 < A := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 9)]
    have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨360 * (√A + A * √k), by positivity, fun n ↦ ?_⟩
    have hn1 : 1 ≤ n.1 := by omega
    have hn_pos : (0 : ℝ) < n.1 := Nat.cast_pos.mpr (by omega)
    have htail := l2OpNorm_sampleSecondMoment_sub_tail (k := k) hn1 hsub ht_pos
    set x : ℝ := 2 * (k : ℝ) * Real.log 9 + t
    have hx_le : x ≤ A * k := by dsimp only [x, A]; nlinarith [ht_pos]
    have hsqrt_le : √(x / n.1) ≤ √A * √((k : ℝ) / n.1) := by
      rw [← Real.sqrt_mul hA_pos.le, ← mul_div_assoc]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx_le hn_pos.le)
    have hlin_le : x / n.1 ≤ A * √k * √((k : ℝ) / n.1) := by
      have hsn_le : √(n.1 : ℝ) ≤ n.1 := by
        have hn1' : (1 : ℝ) ≤ n.1 := by exact_mod_cast hn1
        nlinarith [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg (n.1 : ℝ)]
      have h1 : (k : ℝ) / n.1 ≤ √k * √((k : ℝ) / n.1) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg k), ← mul_div_assoc, ← sq,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k)]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (Real.sqrt_pos.mpr hn_pos) hsn_le
      exact ((div_le_div_of_nonneg_right hx_le hn_pos.le).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left h1 hA_pos.le).trans_eq (by ring))
    have hrate_nn : 0 ≤ (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * √((k : ℝ) / n.1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Matrix.l2OpNorm_nonneg S)) (Real.sqrt_nonneg _)
    have hthresh : 360 * (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * (√(x / n.1) + x / n.1) ≤
        360 * (√A + A * √k) * |(σ : ℝ) ^ 2 * Matrix.l2OpNorm S * √((k : ℝ) / n.1)| := by
      rw [abs_of_nonneg hrate_nn]
      exact (mul_le_mul_of_nonneg_left (add_le_add hsqrt_le hlin_le)
        (mul_nonneg (by positivity) (Matrix.l2OpNorm_nonneg S))).trans_eq (by ring)
    have hsub_ev : {ω : Fin n.1 → Fin k → ℝ |
        360 * (√A + A * √k) * |(σ : ℝ) ^ 2 * Matrix.l2OpNorm S * √((k : ℝ) / n.1)| <
          |Matrix.l2OpNorm (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (Fin k → ℝ)) id - S)|} ⊆
        {ω | 360 * (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * (√(x / n.1) + x / n.1) <
          Matrix.l2OpNorm (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (Fin k → ℝ)) id - S)} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, abs_of_nonneg (Matrix.l2OpNorm_nonneg _)] at hω ⊢
      exact hthresh.trans_lt hω
    have hexp_le : 2 * Real.exp (-t) ≤ ε :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _)))
        zero_le_two).trans_eq
          (by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hε)]; field_simp [hε.ne'])
    exact ((measureReal_mono hsub_ev).trans htail).trans hexp_le

/-- Logarithmic-factor `O_P` sample second-moment operator-norm concentration across
`n : {n : ℕ // 2 ≤ n}`: under `IsSubgaussianCovObs μ id σ`,
`‖Ŝ - S‖_2 = O_P(σ² * ‖S‖_2 * √(k * log n / n))`. -/
theorem isBigOInProbability_l2OpNorm_sampleSecondMoment_sub_log {k : ℕ}
    {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ] {σ : ℝ≥0}
    (hsub : IsSubgaussianCovObs μ id σ) :
    let S := icaSecondMoment μ id
    IsBigOInProbability (fun n : {n : ℕ // 2 ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ μ)
      (fun n (ω : Fin n.1 → Fin k → ℝ) ↦ Matrix.l2OpNorm
        (icaSecondMoment (TauCeti.Probability.empiricalMeasureOfFintype ω :
          Measure (Fin k → ℝ)) id - S))
      (fun n ↦ (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * √((k : ℝ) * Real.log n.1 / n.1)) := by
  dsimp only; set S := icaSecondMoment μ id
  refine (isBigOInProbability_l2OpNorm_sampleSecondMoment_sub hsub).mono
    (C := 1 / √(Real.log 2)) fun n ↦ ?_
  have hn2 : (2 : ℝ) ≤ n.1 := by exact_mod_cast n.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn : Real.log 2 ≤ Real.log n.1 := Real.log_le_log zero_lt_two hn2
  have hnn1 : 0 ≤ (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * √((k : ℝ) / n.1) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Matrix.l2OpNorm_nonneg S)) (Real.sqrt_nonneg _)
  have hnn2 : 0 ≤ (σ : ℝ) ^ 2 * Matrix.l2OpNorm S * √((k : ℝ) * Real.log n.1 / n.1) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Matrix.l2OpNorm_nonneg S)) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
  have hsq : √((k : ℝ) / n.1) ≤ (1 / √(Real.log 2)) * √((k : ℝ) * Real.log n.1 / n.1) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hlog2),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt
      ((mul_le_mul_of_nonneg_left hlogn (by positivity)).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (sq_nonneg _) (Matrix.l2OpNorm_nonneg S))).trans_eq (by ring)

end SampleCovarianceConcentration

end Papers.arxiv_2401_08468

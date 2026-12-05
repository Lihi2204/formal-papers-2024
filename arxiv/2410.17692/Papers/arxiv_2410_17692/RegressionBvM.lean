module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edwin Fong, Andrew Yiu, "Asymptotics for
   parametric martingale posteriors", arXiv:2410.17692, https://arxiv.org/abs/2410.17692, DOI:
   https://doi.org/10.1093/biomet/asag007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17692.Regression

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Fixed-Design Regression Bernstein–von Mises Moment & Contraction Preliminaries (`Appendix G.3`)

This module defines `DoubleIndexedRegressionArray.rowThetaLimit` and establishes the uniform `L²`
posterior contraction and `L¹` inverse-Fisher quadratic form convergence needed for `Theorem 6`
(`\ref{th:bvm_as_reg}`) from Appendix G.3 of Edwin Fong and Andrew Yiu, *"Asymptotics for
parametric martingale posteriors"* (`arXiv:2410.17692`).
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17692

section RegressionBvMPrelims

/-- Limiting martingale posterior draw `θ_{n, ∞}` (`Theorem 6`, `\ref{th:bvm_as_reg}`) for row
`n = k + m` of a double-indexed fixed-design regression predictive resampling array. -/
noncomputable def DoubleIndexedRegressionArray.rowThetaLimit {p q : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    (arr : DoubleIndexedRegressionArray M m) (k : ℕ) (ω : arr.Ω (k + m)) :
    EuclideanSpace ℝ (Fin p) :=
  (arr.row (k + m) (Nat.le_add_left m k)).toMultivariateProcess.thetaLimit ω

/-- Increment `θ_N - θ_{N-1}` of a fixed-design regression predictive resampling process. -/
noncomputable def regDiffSeq {p q : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {M : RegressionParametricModel p q 𝒴}
    (proc : RegressionResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  proc.θ N ω - proc.θ (N - 1) ω

lemma regDiffSeq_def {p q : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {M : RegressionParametricModel p q 𝒴}
    (proc : RegressionResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    regDiffSeq proc N ω = proc.θ N ω - proc.θ (N - 1) ω := rfl

lemma measurable_regRowThetaLimit {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    (arr : DoubleIndexedRegressionArray M m) (k : ℕ) :
    Measurable (arr.rowThetaLimit k) := by
  let proc_mv := (arr.row (k + m) (Nat.le_add_left m k)).toMultivariateProcess
  have hcoord : Measurable (fun ω (j : Fin p) ↦
      (tailShiftFiltration proc_mv.ℱ proc_mv.n).limitProcess
        (fun l ω' ↦ ∑ i ∈ Finset.range l,
          (proc_mv.diffSeq (proc_mv.n + 1 + i) ω').ofLp j)
        proc_mv.P ω) :=
    measurable_pi_iff.mpr fun _ ↦
      Filtration.stronglyMeasurable_limitProcess.measurable.mono
        (iSup_le fun l ↦ (tailShiftFiltration proc_mv.ℱ proc_mv.n).le l) le_rfl
  exact measurable_const.add ((WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hcoord)

lemma reg_fourthMoment_toMultivariate {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {n : ℕ} (hn : 1 ≤ n)
    (hZ4 : SatisfiesFourthMomentPolyBoundReg M n) :
    SatisfiesFourthMomentPolyBoundMv (M.toMultivariateModel n hn) := by
  obtain ⟨B, C, hB, hC, hBC⟩ := hZ4
  refine ⟨B, C, hB, hC, fun θ hθ ↦ ?_⟩
  have hlin_cont : Continuous (Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹) := by
    have heq : (Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹) =
        (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (M.estFisherInfo n θ)⁻¹).toLinearMap :=
      (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _).symm
    rw [heq]
    exact (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (M.estFisherInfo n θ)⁻¹).continuous
  have hmeas : Measurable (fun yx : 𝒴 × EuclideanSpace ℝ (Fin q) ↦
      ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ yx) :=
    ((continuous_norm.measurable.comp
      (hlin_cont.measurable.comp
        ((M.toMultivariateModel n hn).measurable_score θ))).pow_const 4).mul
      ((M.toMultivariateModel n hn).measurable_density θ)
  have hint_i : ∀ i ∈ Finset.range n,
      Integrable (fun y ↦ ‖(M.toMultivariateModel n hn).naturalGrad θ (y, M.X_seq i)‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ (y, M.X_seq i)) M.μ := by
    intro i hi
    have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
    have hd : ∀ y, (M.toMultivariateModel n hn).density θ (y, M.X_seq i) =
        M.density θ (M.X_seq i) y := fun _ ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot
    have hg : ∀ y, (M.toMultivariateModel n hn).naturalGrad θ (y, M.X_seq i) =
        M.naturalGrad n θ y (M.X_seq i) := fun y ↦ by
      change Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹
          ((M.toMultivariateModel n hn).score θ (y, M.X_seq i)) =
        Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹ (M.score θ (M.X_seq i) y)
      have hs : (M.toMultivariateModel n hn).score θ (y, M.X_seq i) =
          M.score θ (M.X_seq i) y := ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot
      rw [hs]
    simpa only [hd, hg] using (hBC θ hθ).1 i hi
  have hint_map : ∀ i ∈ Finset.range n,
      Integrable (fun yx : 𝒴 × EuclideanSpace ℝ (Fin q) ↦
        ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
          (M.toMultivariateModel n hn).density θ yx) (M.μ.map (fun y ↦ (y, M.X_seq i))) :=
    fun i hi ↦ (integrable_map_measure hmeas.aestronglyMeasurable
      (measurable_id.prodMk measurable_const).aemeasurable).mpr (hint_i i hi)
  have hint_joint : Integrable (fun yx : 𝒴 × EuclideanSpace ℝ (Fin q) ↦
      ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ yx) (M.toMultivariateModel n hn).μ := by
    change Integrable _ (regJointMeasure M n)
    exact (integrable_finsetSum_measure.mpr hint_map).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint_joint, ?_⟩
  change ∫ yx, ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
      (M.toMultivariateModel n hn).density θ yx ∂(regJointMeasure M n) ≤ B + C * ‖θ‖ ^ 4
  simp only [regJointMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)), smul_eq_mul]
  rw [integral_finsetSum_measure hint_map]
  have hsum : ∑ i ∈ Finset.range n,
      ∫ yx, ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ yx ∂(M.μ.map (fun y ↦ (y, M.X_seq i))) =
      ∑ i ∈ Finset.range n,
        ∫ y, ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y ∂M.μ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have himap : ∫ yx, ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ yx ∂(M.μ.map (fun y ↦ (y, M.X_seq i))) =
        ∫ y, ‖(M.toMultivariateModel n hn).naturalGrad θ (y, M.X_seq i)‖ ^ 4 *
          (M.toMultivariateModel n hn).density θ (y, M.X_seq i) ∂M.μ :=
      integral_map (measurable_id.prodMk measurable_const).aemeasurable hmeas.aestronglyMeasurable
    rw [himap]
    have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
    have hd : ∀ y, (M.toMultivariateModel n hn).density θ (y, M.X_seq i) =
        M.density θ (M.X_seq i) y := fun _ ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot
    have hg : ∀ y, (M.toMultivariateModel n hn).naturalGrad θ (y, M.X_seq i) =
        M.naturalGrad n θ y (M.X_seq i) := fun y ↦ by
      change Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹
          ((M.toMultivariateModel n hn).score θ (y, M.X_seq i)) =
        Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹ (M.score θ (M.X_seq i) y)
      have hs : (M.toMultivariateModel n hn).score θ (y, M.X_seq i) =
          M.score θ (M.X_seq i) y := ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot
      rw [hs]
    simp only [hd, hg]
  rw [hsum]
  exact (hBC θ hθ).2

lemma regRow_limitProcess_inner_ae_eq {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    (hEx : ∀ n ≥ m, SatisfiesExistenceReg M n)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : ∀ n ≥ m, ∀ θ ∈ M.Θ,
      (∀ i ∈ Finset.range n,
        Integrable (fun y ↦ ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y)
          M.μ) ∧
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∫ y, ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y ∂M.μ ≤
          B + C * ‖θ‖ ^ 4)
    (arr : DoubleIndexedRegressionArray M m) (t : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let n := k + m
    let hn : m ≤ n := Nat.le_add_left m k
    let proc_mv := (arr.row n hn).toMultivariateProcess
    (fun ω ↦
      (tailShiftFiltration proc_mv.ℱ proc_mv.n).limitProcess
        (fun l ω' ↦ ∑ j ∈ Finset.range l, proc_mv.projDiffSeq t j ω')
        proc_mv.P ω -
      ∑ j ∈ Finset.range 0, proc_mv.projDiffSeq t j ω) =ᵐ[proc_mv.P]
    fun ω ↦ ⟪t, arr.rowThetaLimit k ω - arr.θ_init n⟫ := by
  intro n hn proc_mv
  have hn_ge : m ≤ (arr.row n hn).n := by rw [arr.row_sample_size n hn]; exact hn
  have hEx_mv := (hEx _ hn_ge).toMultivariate (arr.row n hn).hn_pos
  have hZ4_mv : SatisfiesFourthMomentPolyBoundMv
      (M.toMultivariateModel (arr.row n hn).n (arr.row n hn).hn_pos) :=
    reg_fourthMoment_toMultivariate (arr.row n hn).hn_pos
      ⟨B, C, hB, hC, by rw [arr.row_sample_size n hn]; exact hBC n hn⟩
  have hmds := lem_L2_mv_proj_tailSumMartingaleDiffSeq hEx_mv
    (prop_Z4_mv_satisfiesUI hEx_mv hZ4_mv proc_mv) t
  have ht_lim := hmds.tendsto_tail_limitProcess 0
  have hcoord_lim (r : Fin p) : ∀ᵐ ω ∂proc_mv.P, Tendsto
      (fun l : ℕ ↦ ∑ j ∈ Finset.range l, (proc_mv.diffSeq (j + 1) ω).ofLp r) atTop
      (𝓝 ((arr.rowThetaLimit k ω - arr.θ_init n).ofLp r)) := by
    let e : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single r (1 : ℝ))
    have he := ((lem_L2_mv_proj_tailSumMartingaleDiffSeq hEx_mv
      (prop_Z4_mv_satisfiesUI hEx_mv hZ4_mv proc_mv) e).tendsto_tail_limitProcess 0).1
    filter_upwards [he] with ω hω
    have h1 : (fun l : ℕ ↦ ∑ j ∈ Finset.range l, proc_mv.projDiffSeq e (0 + j) ω) =
        fun l ↦ ∑ j ∈ Finset.range l, (proc_mv.diffSeq (j + 1) ω).ofLp r := by
      ext l; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : proc_mv.n + 1 + (0 + j) = j + 1 := by
        simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def,
          arr.row_N0_eq_zero n hn]; omega
      rw [MultivariateResamplingProcess.projDiffSeq_def, hidx]
      simp [e, EuclideanSpace.inner_single_left]
    rw [h1] at hω
    have hlim_eq :
        (tailShiftFiltration proc_mv.ℱ proc_mv.n).limitProcess
          (fun l ω' ↦ ∑ j ∈ Finset.range l, proc_mv.projDiffSeq e j ω') proc_mv.P ω -
        ∑ j ∈ Finset.range 0, proc_mv.projDiffSeq e j ω =
        (arr.rowThetaLimit k ω - arr.θ_init n).ofLp r := by
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      dsimp only [DoubleIndexedRegressionArray.rowThetaLimit]
      rw [MultivariateResamplingProcess.thetaLimit_def]
      have hinit : proc_mv.θ_init = arr.θ_init n := by
        simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def]
        exact arr.row_init_eq n hn
      rw [hinit, add_sub_cancel_left]
      congr 1
      ext l ω'
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : proc_mv.n + 1 + j = j + 1 := by
        simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def,
          arr.row_N0_eq_zero n hn]; omega
      rw [MultivariateResamplingProcess.projDiffSeq_def, hidx]
      simp [e, EuclideanSpace.inner_single_left, proc_mv, n]
    rwa [hlim_eq] at hω
  filter_upwards [ht_lim.1, ae_all_iff.mpr hcoord_lim] with ω h1 h2
  have hsum_eq (l : ℕ) :
      ∑ j ∈ Finset.range l, proc_mv.projDiffSeq t (0 + j) ω =
        ∑ r : Fin p, t.ofLp r *
          ∑ j ∈ Finset.range l, (proc_mv.diffSeq (j + 1) ω).ofLp r := by
    have hterm (j : ℕ) : proc_mv.projDiffSeq t (0 + j) ω =
        ∑ r : Fin p, t.ofLp r * (proc_mv.diffSeq (j + 1) ω).ofLp r := by
      have hidx : proc_mv.n + 1 + (0 + j) = j + 1 := by
        simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def,
          arr.row_N0_eq_zero n hn]; omega
      rw [MultivariateResamplingProcess.projDiffSeq_def, hidx,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hlim2 : Tendsto (fun l : ℕ ↦ ∑ j ∈ Finset.range l, proc_mv.projDiffSeq t (0 + j) ω)
      atTop (𝓝 ⟪t, arr.rowThetaLimit k ω - arr.θ_init n⟫) := by
    simp_rw [hsum_eq]
    have hinner : ⟪t, arr.rowThetaLimit k ω - arr.θ_init n⟫ =
        ∑ r : Fin p, t.ofLp r * (arr.rowThetaLimit k ω - arr.θ_init n).ofLp r := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
    rw [hinner]
    classical
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul (h2 a)).add ih
  exact tendsto_nhds_unique h1 hlim2

/-- Empirical inverse-Fisher quadratic form `u^T \widehat{ℐ}_n(θ)⁻¹ u`. -/
noncomputable def regQuadForm {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) (u : EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  u.ofLp ⬝ᵥ ((M.estFisherInfo n θ)⁻¹).mulVec u.ofLp

lemma regQuadForm_def {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) (u : EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) :
    regQuadForm M n u θ = u.ofLp ⬝ᵥ ((M.estFisherInfo n θ)⁻¹).mulVec u.ofLp := rfl

/-- Limiting inverse-Fisher quadratic form `u^T ℐ(θ)⁻¹ u`. -/
noncomputable def limQuadForm {p : ℕ}
    (fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  u.ofLp ⬝ᵥ ((fisherInfoLim θ)⁻¹).mulVec u.ofLp

lemma limQuadForm_def {p : ℕ}
    (fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) :
    limQuadForm fisherInfoLim u θ = u.ofLp ⬝ᵥ ((fisherInfoLim θ)⁻¹).mulVec u.ofLp := rfl

lemma measurable_regQuadForm {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {n : ℕ}
    (hF_meas : Measurable (M.estFisherInfo n)) (u : EuclideanSpace ℝ (Fin p)) :
    Measurable (regQuadForm M n u) := by
  change Measurable (fun θ ↦ ∑ a : Fin p, u.ofLp a *
    ∑ b : Fin p, (M.estFisherInfo n θ)⁻¹ a b * u.ofLp b)
  refine Finset.measurable_sum _ fun a _ ↦ measurable_const.mul
    (Finset.measurable_sum _ fun b _ ↦ Measurable.mul ?_ measurable_const)
  exact ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
    (TauCeti.measurable_matrix_inv.comp hF_meas)))

lemma reg_tsum_weighted_abs_le {w d : ℕ → ℝ} {c : ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w) (hd_le : ∀ j, |d j| ≤ c) :
    |∑' j, w j * d j| ≤ (∑' j, w j) * c := by
  have hc_nn : 0 ≤ c := (abs_nonneg (d 0)).trans (hd_le 0)
  have hsum_abs : Summable (fun j ↦ w j * |d j|) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nn j) (abs_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_left (hd_le j) (hw_nn j)) (hw_sum.mul_right c)
  have hsum_norm : Summable (fun j ↦ |w j * d j|) :=
    hsum_abs.congr fun j ↦ by rw [abs_mul, abs_of_nonneg (hw_nn j)]
  have hsum_d : Summable (fun j ↦ w j * d j) := hsum_norm.of_abs
  have habs_le : |∑' j, w j * d j| ≤ ∑' j, |w j * d j| :=
    abs_le.mpr ⟨by
      simpa only [tsum_neg] using
        Summable.tsum_le_tsum (fun j ↦ neg_abs_le _) hsum_norm.neg hsum_d,
      Summable.tsum_le_tsum (fun j ↦ le_abs_self _) hsum_d hsum_norm⟩
  calc |∑' j, w j * d j|
      ≤ ∑' j, |w j * d j| := habs_le
    _ = ∑' j, w j * |d j| :=
        tsum_congr fun j ↦ by rw [abs_mul, abs_of_nonneg (hw_nn j)]
    _ ≤ ∑' j, w j * c :=
        hsum_abs.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hd_le j) (hw_nn j))
          (hw_sum.mul_right c)
    _ = (∑' j, w j) * c := tsum_mul_right

lemma reg_weighted_tsum_abs_diff_le {w a b : ℕ → ℝ} {c η_tol : ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (hsum1 : Summable fun j ↦ w j * |a j - c|)
    (ha_sum : Summable fun j ↦ w j * a j)
    (hb_sum : Summable fun j ↦ w j * b j)
    (hb_close : ∀ j, |b j - c| ≤ η_tol) :
    |(∑' j, w j * a j) - (∑' j, w j * b j)| ≤
      (∑' j, w j * |a j - c|) + (∑' j, w j) * η_tol := by
  have hsub : (∑' j, w j * a j) - (∑' j, w j * b j) = ∑' j, w j * (a j - b j) := by
    rw [← ha_sum.tsum_sub hb_sum]
    exact tsum_congr fun j ↦ by ring
  have hterm (j : ℕ) : |w j * (a j - b j)| ≤ w j * |a j - c| + w j * η_tol := by
    rw [abs_mul, abs_of_nonneg (hw_nn j)]
    have htri : |a j - b j| ≤ |a j - c| + |b j - c| := by
      have := abs_sub_le (a j) c (b j)
      rwa [abs_sub_comm c] at this
    nlinarith [hw_nn j, hb_close j]
  have habs_sum : Summable fun j ↦ |w j * (a j - b j)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm (hsum1.add (hw_sum.mul_right η_tol))
  have hdiff_sum : Summable fun j ↦ w j * (a j - b j) := habs_sum.of_abs
  have habs_le : |∑' j, w j * (a j - b j)| ≤ ∑' j, |w j * (a j - b j)| :=
    abs_le.mpr ⟨by
      simpa only [tsum_neg] using
        Summable.tsum_le_tsum (fun j ↦ neg_abs_le _) habs_sum.neg hdiff_sum,
      Summable.tsum_le_tsum (fun j ↦ le_abs_self _) hdiff_sum habs_sum⟩
  rw [hsub]
  calc |∑' j, w j * (a j - b j)|
      ≤ ∑' j, |w j * (a j - b j)| := habs_le
    _ ≤ ∑' j, (w j * |a j - c| + w j * η_tol) :=
        Summable.tsum_le_tsum hterm habs_sum (hsum1.add (hw_sum.mul_right η_tol))
    _ = (∑' j, w j * |a j - c|) + (∑' j, w j) * η_tol := by
        rw [hsum1.tsum_add (hw_sum.mul_right η_tol), tsum_mul_right]

lemma reg_bvm_L2_contraction {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    (hEx : ∀ n ≥ m, SatisfiesExistenceReg M n)
    {M₄ : ℝ} (hM₄_nn : 0 ≤ M₄)
    {θ_star : EuclideanSpace ℝ (Fin p)}
    (arr : DoubleIndexedRegressionArray M m)
    (hM₄ : ∀ (k i : ℕ),
      let n := k + m
      let hn : m ≤ n := Nat.le_add_left m k
      Integrable (fun ω ↦ ‖(arr.row n hn).naturalGradSeq (i + 1) ω‖ ^ 4) (arr.row n hn).P ∧
      ∫ ω, ‖(arr.row n hn).naturalGradSeq (i + 1) ω‖ ^ 4 ∂(arr.row n hn).P ≤ M₄)
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i : ℕ,
      ((arr.row (k + m) (Nat.le_add_left m k)).P).real
        {ω | ε ≤ ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖} < ε := by
  classical
  let M₂ : ℝ := (1 + M₄) / 2
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hθ_int2 (k i : ℕ) :
      let n := k + m
      let hn : m ≤ n := Nat.le_add_left m k
      Integrable (fun ω ↦ ‖(arr.row n hn).θ i ω - θ_star‖ ^ 2) (arr.row n hn).P ∧
      ∫ ω, ‖(arr.row n hn).θ i ω - θ_star‖ ^ 2 ∂(arr.row n hn).P ≤
        ‖arr.θ_init n - θ_star‖ ^ 2 + M₂ * tailInvSqSum n := by
    intro n hn
    let proc_mv := (arr.row n hn).toMultivariateProcess
    have hn_ge : m ≤ (arr.row n hn).n := by rw [arr.row_sample_size n hn]; exact hn
    have hEx_mv : SatisfiesExistenceMv
        (M.toMultivariateModel (arr.row n hn).n (arr.row n hn).hn_pos) :=
      (hEx _ hn_ge).toMultivariate (arr.row n hn).hn_pos
    have hZ2 (j : ℕ) :
        Integrable (fun ω ↦ ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 2) (arr.row n hn).P ∧
        ∫ ω, ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 2 ∂(arr.row n hn).P ≤ M₂ := by
      obtain ⟨h4_int, h4_le⟩ := hM₄ k j
      have hmeas_z : AEStronglyMeasurable
          (fun ω ↦ ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 2) (arr.row n hn).P := by
        have hgt : (arr.row n hn).N₀ < j + 1 := by rw [arr.row_N0_eq_zero n hn]; omega
        have hmem := (arr.row n hn).X_mem_support (j + 1) hgt
        have h1 := (proc_mv.measurable_naturalGradSeq (j + 1)).norm.pow_const 2
        have heq : (fun ω ↦ ‖proc_mv.naturalGradSeq (j + 1) ω‖ ^ 2) =
            fun ω ↦ ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 2 := by
          ext ω
          rw [MultivariateResamplingProcess.naturalGradSeq_def]
          simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def, Nat.add_sub_cancel]
          rw [toMultivariateModel_naturalGrad_of_mem M (arr.row n hn).n (arr.row n hn).hn_pos
            _ _ (hmem ω)]
          rfl
        rw [← heq]; exact h1.aemeasurable.aestronglyMeasurable
      have hdom : Integrable
          (fun ω ↦ (1 + ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4) / 2) (arr.row n hn).P :=
        ((integrable_const (1 : ℝ)).add h4_int).div_const 2
      have hpt (ω) : ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 2 ≤
          (1 + ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4) / 2 := by
        have hsq : 0 ≤ (‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 2 - 1) ^ 2 := sq_nonneg _
        nlinarith
      have hint2 : Integrable
          (fun ω ↦ ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 2) (arr.row n hn).P :=
        hdom.mono' hmeas_z (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
      refine ⟨hint2, ?_⟩
      calc ∫ ω, ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 2 ∂(arr.row n hn).P
          ≤ ∫ ω, (1 + ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4) / 2 ∂(arr.row n hn).P :=
            integral_mono hint2 hdom hpt
        _ = (1 + ∫ ω, ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4 ∂(arr.row n hn).P) / 2 := by
            rw [integral_div, integral_add (integrable_const _) h4_int, integral_const,
              probReal_univ, smul_eq_mul, one_mul]
        _ ≤ M₂ := by dsimp only [M₂]; linarith
    have hrec : ∀ j_ind : ℕ,
        Integrable (fun ω ↦ ‖(arr.row n hn).θ j_ind ω - θ_star‖ ^ 2) (arr.row n hn).P ∧
        ∫ ω, ‖(arr.row n hn).θ j_ind ω - θ_star‖ ^ 2 ∂(arr.row n hn).P ≤
          ‖arr.θ_init n - θ_star‖ ^ 2 +
            M₂ * ∑ j ∈ Finset.range j_ind, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 := by
      intro j_ind; induction j_ind with
      | zero =>
          have h0 : (fun ω ↦ ‖(arr.row n hn).θ 0 ω - θ_star‖ ^ 2) =
              fun _ ↦ ‖arr.θ_init n - θ_star‖ ^ 2 := by
            ext ω
            rw [(arr.row n hn).θ_eq_init 0 (by rw [arr.row_N0_eq_zero n hn]) ω,
              arr.row_init_eq n hn]
          rw [h0, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
          exact ⟨integrable_const _, by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]⟩
      | succ j_ind ih =>
          obtain ⟨hint_i, hbd_i⟩ := ih
          obtain ⟨hint_z2, hbd_z2⟩ := hZ2 j_ind
          let a : ℝ := ((n + 1 + j_ind : ℕ) : ℝ)⁻¹
          have ha_nn : 0 ≤ a := by positivity
          have hstep_eq (ω) :
              ‖(arr.row n hn).θ (j_ind + 1) ω - θ_star‖ ^ 2 =
                ‖(arr.row n hn).θ j_ind ω - θ_star‖ ^ 2 +
                  2 * a * ⟪(arr.row n hn).θ j_ind ω - θ_star,
                    (arr.row n hn).naturalGradSeq (j_ind + 1) ω⟫ +
                  a ^ 2 * ‖(arr.row n hn).naturalGradSeq (j_ind + 1) ω‖ ^ 2 := by
            have hgt : (arr.row n hn).N₀ < j_ind + 1 := by rw [arr.row_N0_eq_zero n hn]; omega
            have hupd := (arr.row n hn).update_eq (j_ind + 1) hgt ω
            rw [Nat.add_sub_cancel] at hupd
            have hsub : (arr.row n hn).θ (j_ind + 1) ω - θ_star =
                ((arr.row n hn).θ j_ind ω - θ_star) +
                  a • (arr.row n hn).naturalGradSeq (j_ind + 1) ω := by
              rw [hupd, arr.row_step_eq n hn (j_ind + 1)]
              have hidx : n + (j_ind + 1) = n + 1 + j_ind := by omega
              rw [RegressionResamplingProcess.naturalGradSeq_def]
              dsimp only [a]
              rw [Nat.add_sub_cancel, hidx]; abel
            rw [hsub, norm_add_sq_real, real_inner_smul_right, norm_smul,
              Real.norm_of_nonneg ha_nn]
            ring
          have hcross_eq :
              (fun ω ↦ ⟪(arr.row n hn).θ j_ind ω - θ_star,
                (arr.row n hn).naturalGradSeq (j_ind + 1) ω⟫) =
              fun ω ↦ ⟪proc_mv.θ j_ind ω - θ_star, proc_mv.naturalGradSeq (j_ind + 1) ω⟫ := by
            ext ω
            have hgt : (arr.row n hn).N₀ < j_ind + 1 := by rw [arr.row_N0_eq_zero n hn]; omega
            have hmem := (arr.row n hn).X_mem_support (j_ind + 1) hgt ω
            rw [MultivariateResamplingProcess.naturalGradSeq_def]
            simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def, Nat.add_sub_cancel]
            rw [toMultivariateModel_naturalGrad_of_mem M (arr.row n hn).n (arr.row n hn).hn_pos
              _ _ hmem]
            rfl
          have hle0 : proc_mv.n ≤ j_ind := by
            simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def,
              arr.row_N0_eq_zero n hn]; exact Nat.zero_le _
          have hint_c : Integrable
              (fun ω ↦ ⟪(arr.row n hn).θ j_ind ω - θ_star,
                (arr.row n hn).naturalGradSeq (j_ind + 1) ω⟫) (arr.row n hn).P := by
            have hmeas_c : AEStronglyMeasurable
                (fun ω ↦ ⟪(arr.row n hn).θ j_ind ω - θ_star,
                  (arr.row n hn).naturalGradSeq (j_ind + 1) ω⟫) (arr.row n hn).P := by
              rw [hcross_eq]
              exact ((((proc_mv.stronglyMeasurable_θ j_ind).mono (proc_mv.ℱ.le j_ind)).sub
                stronglyMeasurable_const).inner
                (proc_mv.measurable_naturalGradSeq
                  (j_ind + 1)).stronglyMeasurable).aestronglyMeasurable
            have hdom_c : Integrable (fun ω ↦
                (‖(arr.row n hn).θ j_ind ω - θ_star‖ ^ 2 +
                  ‖(arr.row n hn).naturalGradSeq (j_ind + 1) ω‖ ^ 2) / 2) (arr.row n hn).P :=
              (hint_i.add hint_z2).div_const 2
            refine hdom_c.mono' hmeas_c (.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs]
            have hcs := abs_real_inner_le_norm ((arr.row n hn).θ j_ind ω - θ_star)
              ((arr.row n hn).naturalGradSeq (j_ind + 1) ω)
            have hsq : 0 ≤ (‖(arr.row n hn).θ j_ind ω - θ_star‖ -
                ‖(arr.row n hn).naturalGradSeq (j_ind + 1) ω‖) ^ 2 := sq_nonneg _
            nlinarith
          have hint_c_zero :
              ∫ ω, ⟪(arr.row n hn).θ j_ind ω - θ_star,
                (arr.row n hn).naturalGradSeq (j_ind + 1) ω⟫ ∂(arr.row n hn).P = 0 := by
            rw [hcross_eq]
            have hsm_r (r : Fin p) : StronglyMeasurable[proc_mv.ℱ j_ind]
                (fun ω ↦ (proc_mv.θ j_ind ω - θ_star).ofLp r) :=
              ((measurable_pi_apply r).comp ((WithLp.measurable_ofLp 2 (Fin p → ℝ)).comp
                ((proc_mv.stronglyMeasurable_θ j_ind).sub
                  stronglyMeasurable_const).measurable)).stronglyMeasurable
            have hint_prod (r : Fin p) : Integrable
                (fun ω ↦ (proc_mv.θ j_ind ω - θ_star).ofLp r *
                  ⟪WithLp.toLp 2 (Pi.single r (1 : ℝ)),
                    proc_mv.naturalGradSeq (j_ind + 1) ω⟫) proc_mv.P := by
              let e_r : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single r (1 : ℝ))
              obtain ⟨hint_e, _⟩ :=
                proc_mv.integrable_and_condExp_inner_naturalGrad_eq_zero hEx_mv hle0 e_r
              have hmeas_p : AEStronglyMeasurable
                  (fun ω ↦ (proc_mv.θ j_ind ω - θ_star).ofLp r *
                    ⟪e_r, proc_mv.naturalGradSeq (j_ind + 1) ω⟫) proc_mv.P :=
                ((hsm_r r).mono (proc_mv.ℱ.le j_ind)).aestronglyMeasurable.mul
                  hint_e.aestronglyMeasurable
              have hdom_p : Integrable (fun ω ↦
                  (‖(arr.row n hn).θ j_ind ω - θ_star‖ ^ 2 +
                    ‖(arr.row n hn).naturalGradSeq (j_ind + 1) ω‖ ^ 2) / 2) proc_mv.P :=
                (hint_i.add hint_z2).div_const 2
              refine hdom_p.mono' hmeas_p (.of_forall fun ω ↦ ?_)
              rw [Real.norm_eq_abs, abs_mul]
              have h1 : |(proc_mv.θ j_ind ω - θ_star).ofLp r| ≤
                  ‖(arr.row n hn).θ j_ind ω - θ_star‖ :=
                PiLp.norm_apply_le (proc_mv.θ j_ind ω - θ_star) r
              have h2 : |⟪e_r, proc_mv.naturalGradSeq (j_ind + 1) ω⟫| ≤
                  ‖(arr.row n hn).naturalGradSeq (j_ind + 1) ω‖ := by
                have hcs := abs_real_inner_le_norm e_r (proc_mv.naturalGradSeq (j_ind + 1) ω)
                have he_norm : ‖e_r‖ = 1 := by
                  rw [EuclideanSpace.norm_eq]
                  simp [e_r, Pi.single_apply]
                have hgt' : (arr.row n hn).N₀ < j_ind + 1 := by
                  rw [arr.row_N0_eq_zero n hn]; omega
                have hmem' := (arr.row n hn).X_mem_support (j_ind + 1) hgt' ω
                have hzr : ‖proc_mv.naturalGradSeq (j_ind + 1) ω‖ =
                    ‖(arr.row n hn).naturalGradSeq (j_ind + 1) ω‖ := by
                  rw [MultivariateResamplingProcess.naturalGradSeq_def]
                  simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def, Nat.add_sub_cancel]
                  rw [toMultivariateModel_naturalGrad_of_mem M (arr.row n hn).n
                    (arr.row n hn).hn_pos _ _ hmem']
                  rfl
                rw [he_norm, one_mul, hzr] at hcs
                exact hcs
              have hsq : 0 ≤ (‖(arr.row n hn).θ j_ind ω - θ_star‖ -
                  ‖(arr.row n hn).naturalGradSeq (j_ind + 1) ω‖) ^ 2 := sq_nonneg _
              nlinarith [abs_nonneg ((proc_mv.θ j_ind ω - θ_star).ofLp r),
                abs_nonneg ⟪e_r, proc_mv.naturalGradSeq (j_ind + 1) ω⟫]
            have hsum_exp : (fun ω ↦ ⟪proc_mv.θ j_ind ω - θ_star,
                proc_mv.naturalGradSeq (j_ind + 1) ω⟫) =
                fun ω ↦ ∑ r : Fin p, (proc_mv.θ j_ind ω - θ_star).ofLp r *
                  ⟪WithLp.toLp 2 (Pi.single r (1 : ℝ)), proc_mv.naturalGradSeq (j_ind + 1) ω⟫ := by
              ext ω
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp [EuclideanSpace.inner_single_left, mul_comm]
            rw [hsum_exp]
            have hint_s : ∀ s' : Finset (Fin p), Integrable (fun ω ↦ ∑ r' ∈ s',
                (proc_mv.θ j_ind ω - θ_star).ofLp r' *
                  ⟪WithLp.toLp 2 (Pi.single r' (1 : ℝ)),
                    proc_mv.naturalGradSeq (j_ind + 1) ω⟫) proc_mv.P := by
              intro s'
              induction s' using Finset.induction_on with
              | empty => simp
              | insert r2 s2 hr2 ih2 =>
                  have heq2 : (fun ω ↦ ∑ r' ∈ insert r2 s2,
                      (proc_mv.θ j_ind ω - θ_star).ofLp r' *
                        ⟪WithLp.toLp 2 (Pi.single r' (1 : ℝ)),
                          proc_mv.naturalGradSeq (j_ind + 1) ω⟫) =
                      fun ω ↦ (proc_mv.θ j_ind ω - θ_star).ofLp r2 *
                        ⟪WithLp.toLp 2 (Pi.single r2 (1 : ℝ)),
                          proc_mv.naturalGradSeq (j_ind + 1) ω⟫ +
                        ∑ r' ∈ s2, (proc_mv.θ j_ind ω - θ_star).ofLp r' *
                          ⟪WithLp.toLp 2 (Pi.single r' (1 : ℝ)),
                            proc_mv.naturalGradSeq (j_ind + 1) ω⟫ := by
                    ext ω; rw [Finset.sum_insert hr2]
                  rw [heq2]; exact (hint_prod r2).add ih2
            suffices hsum_zero : ∀ s : Finset (Fin p),
                ∫ ω, ∑ r ∈ s, (proc_mv.θ j_ind ω - θ_star).ofLp r *
                  ⟪WithLp.toLp 2 (Pi.single r (1 : ℝ)), proc_mv.naturalGradSeq (j_ind + 1) ω⟫
                  ∂proc_mv.P = 0 from hsum_zero Finset.univ
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert r s hr ih =>
                have hadd : (fun ω ↦ ∑ r' ∈ insert r s, (proc_mv.θ j_ind ω - θ_star).ofLp r' *
                    ⟪WithLp.toLp 2 (Pi.single r' (1 : ℝ)),
                      proc_mv.naturalGradSeq (j_ind + 1) ω⟫) =
                    fun ω ↦ (proc_mv.θ j_ind ω - θ_star).ofLp r *
                      ⟪WithLp.toLp 2 (Pi.single r (1 : ℝ)),
                        proc_mv.naturalGradSeq (j_ind + 1) ω⟫ +
                      ∑ r' ∈ s, (proc_mv.θ j_ind ω - θ_star).ofLp r' *
                        ⟪WithLp.toLp 2 (Pi.single r' (1 : ℝ)),
                          proc_mv.naturalGradSeq (j_ind + 1) ω⟫ := by
                  ext ω; rw [Finset.sum_insert hr]
                rw [hadd, integral_add (hint_prod r) (hint_s s), ih, add_zero]
                let e_r : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single r (1 : ℝ))
                obtain ⟨hint_e, hce_e⟩ :=
                  proc_mv.integrable_and_condExp_inner_naturalGrad_eq_zero hEx_mv hle0 e_r
                rw [← integral_condExp (proc_mv.ℱ.le j_ind)]
                have hce_prod :=
                  condExp_mul_of_stronglyMeasurable_left (hsm_r r) (hint_prod r) hint_e
                have h_eq : (fun a ↦ (proc_mv.θ j_ind a - θ_star).ofLp r *
                    ⟪WithLp.toLp 2 (Pi.single r (1 : ℝ)),
                      proc_mv.naturalGradSeq (j_ind + 1) a⟫) =
                    (fun ω ↦ (proc_mv.θ j_ind ω - θ_star).ofLp r) *
                      fun ω ↦ ⟪WithLp.toLp 2 (Pi.single r (1 : ℝ)),
                        proc_mv.naturalGradSeq (j_ind + 1) ω⟫ := rfl
                rw [h_eq]
                refine integral_eq_zero_of_ae ?_
                filter_upwards [hce_prod, hce_e] with ω hω1 hω2
                dsimp only [Pi.zero_apply, Pi.mul_apply, e_r] at hω1 hω2 ⊢
                rw [hω1, hω2, mul_zero]
          have hint_succ :
              Integrable (fun ω ↦ ‖(arr.row n hn).θ (j_ind + 1) ω - θ_star‖ ^ 2)
                (arr.row n hn).P := by
            have hsum_int :=
              (hint_i.add (hint_c.const_mul (2 * a))).add (hint_z2.const_mul (a ^ 2))
            refine hsum_int.congr (.of_forall fun ω ↦ (hstep_eq ω).symm)
          refine ⟨hint_succ, ?_⟩
          have heq_int :
              ∫ ω, ‖(arr.row n hn).θ (j_ind + 1) ω - θ_star‖ ^ 2 ∂(arr.row n hn).P =
                ∫ ω, ‖(arr.row n hn).θ j_ind ω - θ_star‖ ^ 2 ∂(arr.row n hn).P +
                  a ^ 2 * ∫ ω, ‖(arr.row n hn).naturalGradSeq (j_ind + 1) ω‖ ^ 2
                    ∂(arr.row n hn).P := by
            have h1 := integral_add (hint_i.add (hint_c.const_mul (2 * a)))
              (hint_z2.const_mul (a ^ 2))
            have h2 := integral_add hint_i (hint_c.const_mul (2 * a))
            simp only [Pi.add_apply, integral_const_mul, hint_c_zero, mul_zero, add_zero] at h1 h2
            rw [integral_congr_ae (.of_forall hstep_eq), h1, h2]
          rw [heq_int, Finset.sum_range_succ, mul_add, ← add_assoc]
          have hz_term :
              a ^ 2 * ∫ ω, ‖(arr.row n hn).naturalGradSeq (j_ind + 1) ω‖ ^ 2 ∂(arr.row n hn).P ≤
                M₂ * a ^ 2 := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hbd_z2 (sq_nonneg a)
          linarith
    obtain ⟨hint_i, hbd_i⟩ := hrec i
    refine ⟨hint_i, hbd_i.trans ?_⟩
    have hsum_le : ∑ j ∈ Finset.range i, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 ≤ tailInvSqSum n :=
      (summable_tailInvSqSum n).sum_le_tsum (Finset.range i) fun _ _ ↦ sq_nonneg _
    nlinarith
  intro ε hε
  have hε3 : 0 < ε ^ 3 := pow_pos hε 3
  have hinit_lim : Tendsto (fun k : ℕ ↦ ‖arr.θ_init (k + m) - θ_star‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖arr.θ_init n - θ_star‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hconv).pow 2)
    exact h1.comp (tendsto_add_atTop_nat m)
  have htail_lim : Tendsto (fun k : ℕ ↦ M₂ * tailInvSqSum (k + m)) atTop (𝓝 0) := by
    have hinv_lim : Tendsto (fun k : ℕ ↦ tailInvSqSum (k + m)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m)))
        (.of_forall fun k ↦ (tailInvSqSum_pos (k + m)).le) ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact tailInvSqSum_le_inv (by omega : 1 ≤ k + m)
    simpa using tendsto_const_nhds.mul hinv_lim
  have htot_lim := hinit_lim.add htail_lim
  rw [add_zero] at htot_lim
  filter_upwards [Metric.tendsto_nhds.mp htot_lim (ε ^ 3) hε3] with k hk i
  have hbd_i : ∫ ω, ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖ ^ 2
      ∂(arr.row (k + m) (Nat.le_add_left m k)).P < ε ^ 3 := by
    have h1 := (hθ_int2 k i).2
    have h2 : ‖arr.θ_init (k + m) - θ_star‖ ^ 2 + M₂ * tailInvSqSum (k + m) < ε ^ 3 := by
      have hnn : 0 ≤ ‖arr.θ_init (k + m) - θ_star‖ ^ 2 + M₂ * tailInvSqSum (k + m) :=
        add_nonneg (sq_nonneg _) (mul_nonneg hM₂_nn (tailInvSqSum_pos _).le)
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hk
    exact h1.trans_lt h2
  have hsub : {ω | ε ≤ ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖} ⊆
      {ω | ε ^ 2 ≤ ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖ ^ 2} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    exact pow_le_pow_left₀ hε.le hω 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    (hθ_int2 k i).1 (ε ^ 2)
  have hmono : ((arr.row (k + m) (Nat.le_add_left m k)).P
      {ω | ε ≤ ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖}).toReal ≤
      ((arr.row (k + m) (Nat.le_add_left m k)).P
      {ω | ε ^ 2 ≤ ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖ ^ 2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  calc ((arr.row (k + m) (Nat.le_add_left m k)).P).real
        {ω | ε ≤ ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖}
      = ((arr.row (k + m) (Nat.le_add_left m k)).P
          {ω | ε ≤ ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖}).toReal := rfl
    _ ≤ ((arr.row (k + m) (Nat.le_add_left m k)).P
          {ω | ε ^ 2 ≤ ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖ ^ 2}).toReal :=
        hmono
    _ ≤ (ε ^ 2)⁻¹ * ∫ ω, ‖(arr.row (k + m) (Nat.le_add_left m k)).θ i ω - θ_star‖ ^ 2
          ∂(arr.row (k + m) (Nat.le_add_left m k)).P := by
        rw [inv_mul_eq_div, le_div_iff₀' hε2]; exact hmarkov
    _ < (ε ^ 2)⁻¹ * ε ^ 3 := mul_lt_mul_of_pos_left hbd_i (inv_pos.mpr hε2)
    _ = ε := by field_simp [hε.ne']

lemma reg_bvm_quadForm_L1_tendsto {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    {θ_star : EuclideanSpace ℝ (Fin p)}
    {fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ}
    (arr : DoubleIndexedRegressionArray M m)
    (hBvM1 : SatisfiesBvMReg1 M m arr.θ_init fisherInfoLim θ_star)
    (hBvM2 : SatisfiesBvMReg2 M m θ_star fisherInfoLim)
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star))
    {t : EuclideanSpace ℝ (Fin p)} (ht : t ≠ 0) :
    (∃ K_reg : ℝ, 0 ≤ K_reg ∧ ∀ (k j : ℕ),
      let n := k + m
      let hn : m ≤ n := Nat.le_add_left m k
      Integrable (fun ω ↦ regQuadForm M n t ((arr.row n hn).θ j ω)) (arr.row n hn).P ∧
      ∫ ω, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P ≤ K_reg) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ j : ℕ,
      ∫ ω, |regQuadForm M (k + m) t
        ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
        limQuadForm fisherInfoLim t θ_star|
        ∂(arr.row (k + m) (Nat.le_add_left m k)).P < ε) := by
  obtain ⟨hEx, _, _⟩ := hBvM1
  obtain ⟨⟨r, hr_pos, hball_sub, hF_pd_ball, hF_inv_c1, hrho_unif⟩, ⟨B, C, hB, hC, hBC⟩⟩ := hBvM2
  obtain ⟨⟨M₄, hM₄_nn, hrow_bd⟩, _⟩ := prop_Z4_reg hEx hB hC hBC arr hconv
  have hprob_small := reg_bvm_L2_contraction hEx hM₄_nn arr hrow_bd hconv
  have hquad_ce (k j : ℕ) :
      let n := k + m
      let hn : m ≤ n := Nat.le_add_left m k
      Integrable (fun ω ↦ regQuadForm M n t ((arr.row n hn).θ j ω)) (arr.row n hn).P ∧
      Integrable (fun ω ↦ ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) (arr.row n hn).P ∧
      (arr.row n hn).P[fun ω' ↦ ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω'⟫ ^ 2 |
          (arr.row n hn).ℱ j] =ᵐ[(arr.row n hn).P]
        fun ω ↦ regQuadForm M n t ((arr.row n hn).θ j ω) := by
    intro n hn
    let proc_mv := (arr.row n hn).toMultivariateProcess
    have hn_ge : m ≤ (arr.row n hn).n := by rw [arr.row_sample_size n hn]; exact hn
    have hEx_mv := (hEx _ hn_ge).toMultivariate (arr.row n hn).hn_pos
    have hle0 : proc_mv.n ≤ j := by
      simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def,
        arr.row_N0_eq_zero n hn]; exact Nat.zero_le _
    obtain ⟨hZ2_int, hce⟩ := proc_mv.integrable_and_condExp_inner_naturalGrad_sq hEx_mv hle0 t
    have heq_z : (fun ω ↦ ⟪t, proc_mv.naturalGradSeq (j + 1) ω⟫ ^ 2) =
        fun ω ↦ ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2 := by
      ext ω
      have hgt : (arr.row n hn).N₀ < j + 1 := by rw [arr.row_N0_eq_zero n hn]; omega
      have hmem := (arr.row n hn).X_mem_support (j + 1) hgt ω
      rw [MultivariateResamplingProcess.naturalGradSeq_def]
      simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def, Nat.add_sub_cancel]
      rw [toMultivariateModel_naturalGrad_of_mem M (arr.row n hn).n (arr.row n hn).hn_pos
        _ _ hmem]
      rfl
    have heq_q : (fun ω ↦ t.ofLp ⬝ᵥ
        ((M.toMultivariateModel (arr.row n hn).n (arr.row n hn).hn_pos).fisherInfo
          (proc_mv.θ j ω))⁻¹.mulVec t.ofLp) =
        fun ω ↦ regQuadForm M n t ((arr.row n hn).θ j ω) := by
      ext ω
      have hn_eq : (arr.row n hn).n = n := arr.row_sample_size n hn
      dsimp only [regQuadForm]
      simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def, M.toMultivariateModel_def,
        hn_eq]
    rw [heq_z] at hZ2_int hce
    rw [heq_q] at hce
    have hint_q : Integrable (fun ω ↦ regQuadForm M n t ((arr.row n hn).θ j ω)) (arr.row n hn).P :=
      integrable_condExp.congr hce
    exact ⟨hint_q, hZ2_int, hce⟩
  have hquad_nn (k j : ℕ) (ω : arr.Ω (k + m)) :
      0 ≤ regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) := by
    dsimp only [regQuadForm]
    simpa only [star_trivial] using
      ((hEx (k + m) (Nat.le_add_left m k)).estFisherInfo_posDef _
        ((arr.row (k + m) (Nat.le_add_left m k)).θ_mem j ω)).inv.posSemidef.dotProduct_mulVec_nonneg
        t.ofLp
  let K_t : ℝ := ‖t‖ ^ 4 * M₄
  have hK_t_nn : 0 ≤ K_t := by positivity
  have hZ4_t (k j : ℕ) :
      ∫ ω, (⟪t, (arr.row (k + m) (Nat.le_add_left m k)).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2
        ∂(arr.row (k + m) (Nat.le_add_left m k)).P ≤ K_t := by
    let n := k + m
    let hn : m ≤ n := Nat.le_add_left m k
    have hpt (ω) :
        (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 ≤
          ‖t‖ ^ 4 * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4 := by
      have h1 : |⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫| ≤
          ‖t‖ * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ := abs_real_inner_le_norm _ _
      have h2 : ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2 ≤
          (‖t‖ * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2
          ≤ ((‖t‖ * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ = ‖t‖ ^ 4 * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4 := by ring
    have hint4 : Integrable
        (fun ω ↦ (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2) (arr.row n hn).P := by
      refine ((hrow_bd k j).1.const_mul (‖t‖ ^ 4)).mono' ?_ (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
      exact ((hquad_ce k j).2.1.aestronglyMeasurable.pow 2)
    calc ∫ ω, (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 ∂(arr.row n hn).P
        ≤ ∫ ω, ‖t‖ ^ 4 * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4 ∂(arr.row n hn).P :=
          integral_mono hint4 ((hrow_bd k j).1.const_mul _) hpt
      _ = ‖t‖ ^ 4 * ∫ ω, ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4 ∂(arr.row n hn).P :=
          integral_const_mul _ _
      _ ≤ K_t := mul_le_mul_of_nonneg_left (hrow_bd k j).2 (by positivity)
  have hset_quad_bd (k j : ℕ) {E : Set (arr.Ω (k + m))}
      (hE : MeasurableSet[(arr.row (k + m) (Nat.le_add_left m k)).ℱ j] E)
      {R : ℝ} (hR : 0 < R) :
      ∫ ω in E, regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω)
        ∂(arr.row (k + m) (Nat.le_add_left m k)).P ≤
        ((arr.row (k + m) (Nat.le_add_left m k)).P).real E * R + K_t / R := by
    let n := k + m
    let hn : m ≤ n := Nat.le_add_left m k
    obtain ⟨hint_q, hint_z2, hce⟩ := hquad_ce k j
    have hE_top : MeasurableSet E := (arr.row n hn).ℱ.le j E hE
    have h1 : ∫ ω in E, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P =
        ∫ ω in E, ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2 ∂(arr.row n hn).P := by
      rw [← setIntegral_condExp ((arr.row n hn).ℱ.le j) hint_z2 hE]
      exact setIntegral_congr_ae hE_top (hce.mono fun ω hω _ ↦ hω.symm)
    rw [h1]
    have hpt (ω) : ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2 ≤
        R + (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 / R := by
      have hsq : 0 ≤ (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2 - R) ^ 2 := sq_nonneg _
      have hmul : ((⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 / R) * R =
          (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 := div_mul_cancel₀ _ hR.ne'
      have h2 : ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2 * R ≤
          (R + (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 / R) * R := by nlinarith
      have h3 := (le_div_iff₀ hR).mpr h2
      rwa [mul_div_cancel_right₀ _ hR.ne'] at h3
    have hint4 : Integrable
        (fun ω ↦ (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2) (arr.row n hn).P := by
      have hpt4 (ω) : (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 ≤
          ‖t‖ ^ 4 * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4 := by
        have h1' : |⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫| ≤
            ‖t‖ * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ := abs_real_inner_le_norm _ _
        have h2' : ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2 ≤
            (‖t‖ * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
        calc (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2
            ≤ ((‖t‖ * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) h2' 2
          _ = ‖t‖ ^ 4 * ‖(arr.row n hn).naturalGradSeq (j + 1) ω‖ ^ 4 := by ring
      refine ((hrow_bd k j).1.const_mul (‖t‖ ^ 4)).mono' ?_ (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt4 ω)
      exact hint_z2.aestronglyMeasurable.pow 2
    have hnn_div : 0 ≤ᵐ[(arr.row n hn).P]
        fun ω ↦ (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 / R :=
      Eventually.of_forall fun ω ↦ div_nonneg (sq_nonneg _) hR.le
    have hset_le :
        ∫ ω in E, (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 / R ∂(arr.row n hn).P ≤
          ∫ ω, (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 / R ∂(arr.row n hn).P :=
      setIntegral_le_integral (hint4.div_const R) hnn_div
    calc ∫ ω in E, ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2 ∂(arr.row n hn).P
        ≤ ∫ ω in E, (R + (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 / R)
            ∂(arr.row n hn).P :=
          setIntegral_mono_on hint_z2.integrableOn
            ((integrable_const R).add (hint4.div_const R)).integrableOn hE_top
            fun ω _ ↦ hpt ω
      _ = ∫ _ in E, R ∂(arr.row n hn).P +
            ∫ ω in E, (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 / R
              ∂(arr.row n hn).P :=
          integral_add (integrable_const R).integrableOn (hint4.div_const R).integrableOn
      _ ≤ ((arr.row n hn).P).real E * R +
            ∫ ω, (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2 / R ∂(arr.row n hn).P := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
          linarith
      _ = ((arr.row n hn).P).real E * R +
            (∫ ω, (⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2) ^ 2
              ∂(arr.row n hn).P) / R := by
          rw [integral_div]
      _ ≤ ((arr.row n hn).P).real E * R + K_t / R := by
          gcongr
          exact hZ4_t k j
  refine ⟨⟨1 + K_t, by positivity, fun k j ↦ ?_⟩, ?_⟩
  · refine ⟨(hquad_ce k j).1, ?_⟩
    rw [← setIntegral_univ]
    have hb := hset_quad_bd k j MeasurableSet.univ zero_lt_one
    simpa [probReal_univ] using hb
  · have hg_c1 : ContDiffOn ℝ 1 (limQuadForm fisherInfoLim t) (Metric.ball θ_star r) := by
      change ContDiffOn ℝ 1 (fun θ ↦ ∑ a : Fin p, t.ofLp a *
        ∑ b : Fin p, (fisherInfoLim θ)⁻¹ a b * t.ofLp b) (Metric.ball θ_star r)
      refine ContDiffOn.sum fun a _ ↦ ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun b _ ↦ ?_)
      exact (hF_inv_c1 a b).mul contDiffOn_const
    have hcb_sub : Metric.closedBall θ_star (r / 2) ⊆ Metric.ball θ_star r :=
      Metric.closedBall_subset_ball (half_lt_self hr_pos)
    obtain ⟨K_lip, hK_lip⟩ :=
      (hg_c1.mono hcb_sub).exists_lipschitzOnWith one_ne_zero
        (convex_closedBall θ_star (r / 2)) (isCompact_closedBall θ_star (r / 2))
    intro ε hε
    have ht_norm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
    let ε_spec : ℝ := ε / (6 * ‖t‖ ^ 2)
    have hε_spec_pos : 0 < ε_spec := by positivity
    let δ₁ : ℝ := min (r / 2) (ε / (6 * (↑K_lip + 1)))
    have hδ₁_pos : 0 < δ₁ := by positivity
    let R : ℝ := (6 * K_t + 1) / ε
    have hR_pos : 0 < R := by positivity
    let M_b : ℝ := R + |limQuadForm fisherInfoLim t θ_star|
    have hM_b_pos : 0 < M_b := by positivity
    let δ₂ : ℝ := min δ₁ (ε / (6 * M_b))
    have hδ₂_pos : 0 < δ₂ := by positivity
    have hspec_ev : ∀ᶠ k in atTop, ∀ θ ∈ Metric.ball θ_star r,
        spectralRadius ℝ (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
          ((M.estFisherInfo (k + m) θ)⁻¹ - (fisherInfoLim θ)⁻¹)) < ENNReal.ofReal ε_spec :=
      (tendsto_add_atTop_nat m).eventually (hrho_unif ε_spec hε_spec_pos)
    filter_upwards [hprob_small δ₂ hδ₂_pos, hspec_ev] with k hk_prob hk_spec j
    let A : Set (arr.Ω (k + m)) :=
      {ω | ‖(arr.row (k + m) (Nat.le_add_left m k)).θ j ω - θ_star‖ < δ₂}
    have hθ_meas_Fj :
        Measurable[(arr.row (k + m) (Nat.le_add_left m k)).ℱ j]
          ((arr.row (k + m) (Nat.le_add_left m k)).θ j) :=
      ((arr.row (k + m) (Nat.le_add_left m k)).stronglyMeasurable_θ j).measurable
    have hA_meas_Fj : MeasurableSet[(arr.row (k + m) (Nat.le_add_left m k)).ℱ j] A :=
      ((continuous_norm.comp (continuous_sub_right θ_star)).measurable.comp
        hθ_meas_Fj) measurableSet_Iio
    have hA_meas : MeasurableSet A :=
      (arr.row (k + m) (Nat.le_add_left m k)).ℱ.le j A hA_meas_Fj
    have hdiff_int : Integrable
        (fun ω ↦ |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
          limQuadForm fisherInfoLim t θ_star|) (arr.row (k + m) (Nat.le_add_left m k)).P :=
      ((hquad_ce k j).1.sub (integrable_const _)).norm
    rw [← integral_add_compl hA_meas hdiff_int]
    have h_on_A : ∫ ω in A,
        |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
          limQuadForm fisherInfoLim t θ_star|
        ∂(arr.row (k + m) (Nat.le_add_left m k)).P ≤ ε / 3 := by
      have hpt : ∀ ω ∈ A,
          |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
            limQuadForm fisherInfoLim t θ_star| ≤ ε / 3 := by
        intro ω hω
        have hdist : dist ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) θ_star ≤ r / 2 := by
          rw [dist_eq_norm]
          exact le_trans (le_of_lt hω) (le_trans (min_le_left _ _) (min_le_left _ _))
        have hmem_ball : (arr.row (k + m) (Nat.le_add_left m k)).θ j ω ∈ Metric.ball θ_star r :=
          hcb_sub (Metric.mem_closedBall.mpr hdist)
        have hmem_Θ : (arr.row (k + m) (Nat.le_add_left m k)).θ j ω ∈ M.Θ := hball_sub hmem_ball
        have h1 : |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
            limQuadForm fisherInfoLim t
              ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω)| ≤ ε / 6 := by
          let A_diff :=
            (M.estFisherInfo (k + m) ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω))⁻¹ -
            (fisherInfoLim ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω))⁻¹
          have hA_herm : A_diff.IsHermitian :=
            ((hEx (k + m) (Nat.le_add_left m k)).estFisherInfo_posDef _ hmem_Θ).inv.isHermitian.sub
              (hF_pd_ball _ hmem_ball).inv.isHermitian
          have hsub_eq : regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
              limQuadForm fisherInfoLim t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) =
              t.ofLp ⬝ᵥ A_diff.mulVec t.ofLp := by
            dsimp only [regQuadForm, limQuadForm, A_diff]
            rw [Matrix.sub_mulVec, dotProduct_sub]
          rw [hsub_eq]
          calc |t.ofLp ⬝ᵥ A_diff.mulVec t.ofLp|
              ≤ ε_spec * ‖t‖ ^ 2 :=
                rayleigh_abs_inner_le_of_spectralRadius_lt hA_herm hε_spec_pos
                  (hk_spec _ hmem_ball) t
            _ = ε / 6 := by dsimp only [ε_spec]; field_simp [ht_norm_pos.ne']
        have h2 : |limQuadForm fisherInfoLim t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
            limQuadForm fisherInfoLim t θ_star| ≤ ε / 6 := by
          have hlip := hK_lip.dist_le_mul ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω)
            (Metric.mem_closedBall.mpr hdist) θ_star (Metric.mem_closedBall_self (by positivity))
          rw [Real.dist_eq] at hlip
          have hlt1 : ‖(arr.row (k + m) (Nat.le_add_left m k)).θ j ω - θ_star‖ ≤
              ε / (6 * (↑K_lip + 1)) :=
            le_trans (le_of_lt hω) (le_trans (min_le_left _ _) (min_le_right _ _))
          calc |limQuadForm fisherInfoLim t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
                limQuadForm fisherInfoLim t θ_star|
              ≤ ↑K_lip * ‖(arr.row (k + m) (Nat.le_add_left m k)).θ j ω - θ_star‖ := hlip
            _ ≤ ↑K_lip * (ε / (6 * (↑K_lip + 1))) :=
                mul_le_mul_of_nonneg_left hlt1 K_lip.coe_nonneg
            _ ≤ (↑K_lip + 1) * (ε / (6 * (↑K_lip + 1))) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = ε / 6 := by field_simp [(by positivity : (↑K_lip : ℝ) + 1 ≠ 0)]
        have htri := abs_sub_le (regQuadForm M (k + m) t
            ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω))
          (limQuadForm fisherInfoLim t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω))
          (limQuadForm fisherInfoLim t θ_star)
        linarith
      have hA_le_one : ((arr.row (k + m) (Nat.le_add_left m k)).P).real A ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      calc ∫ ω in A,
            |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
              limQuadForm fisherInfoLim t θ_star| ∂(arr.row (k + m) (Nat.le_add_left m k)).P
          ≤ ∫ _ in A, (ε / 3) ∂(arr.row (k + m) (Nat.le_add_left m k)).P :=
            setIntegral_mono_on hdiff_int.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _)) hA_meas hpt
        _ = ((arr.row (k + m) (Nat.le_add_left m k)).P).real A * (ε / 3) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right hA_le_one (by positivity)
        _ = ε / 3 := one_mul _
    have h_on_Ac : ∫ ω in Aᶜ,
        |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
          limQuadForm fisherInfoLim t θ_star|
        ∂(arr.row (k + m) (Nat.le_add_left m k)).P < 2 * ε / 3 := by
      have hAc_sub :
          Aᶜ ⊆ {ω | δ₂ ≤ ‖(arr.row (k + m) (Nat.le_add_left m k)).θ j ω - θ_star‖} := by
        intro ω hω; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢; exact hω
      have hAc_meas : ((arr.row (k + m) (Nat.le_add_left m k)).P).real Aᶜ < ε / (6 * M_b) :=
        lt_of_le_of_lt (measureReal_mono hAc_sub)
          (lt_of_lt_of_le (hk_prob j) (min_le_right _ _))
      have hpt_Ac : ∀ ω ∈ Aᶜ,
          |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
            limQuadForm fisherInfoLim t θ_star| ≤
            regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) +
              |limQuadForm fisherInfoLim t θ_star| := by
        intro ω _
        calc |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
              limQuadForm fisherInfoLim t θ_star|
            ≤ |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω)| +
                |limQuadForm fisherInfoLim t θ_star| := abs_sub _ _
          _ = regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) +
                |limQuadForm fisherInfoLim t θ_star| := by
              rw [abs_of_nonneg (hquad_nn k j ω)]
      have hK_div_R : K_t / R ≤ ε / 6 := by
        dsimp only [R]
        rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hK_t_nn, hε]
      have hset_Ac := hset_quad_bd k j (E := Aᶜ) hA_meas_Fj.compl hR_pos
      calc ∫ ω in Aᶜ,
            |regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) -
              limQuadForm fisherInfoLim t θ_star| ∂(arr.row (k + m) (Nat.le_add_left m k)).P
          ≤ ∫ ω in Aᶜ, (regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) +
              |limQuadForm fisherInfoLim t θ_star|) ∂(arr.row (k + m) (Nat.le_add_left m k)).P :=
            setIntegral_mono_on hdiff_int.integrableOn
              ((hquad_ce k j).1.add (integrable_const _)).integrableOn hA_meas.compl hpt_Ac
        _ = ∫ ω in Aᶜ, regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω)
              ∂(arr.row (k + m) (Nat.le_add_left m k)).P +
              ∫ _ in Aᶜ, |limQuadForm fisherInfoLim t θ_star|
                ∂(arr.row (k + m) (Nat.le_add_left m k)).P :=
            integral_add (hquad_ce k j).1.integrableOn (integrable_const _).integrableOn
        _ ≤ (((arr.row (k + m) (Nat.le_add_left m k)).P).real Aᶜ * R + K_t / R) +
              ((arr.row (k + m) (Nat.le_add_left m k)).P).real Aᶜ *
                |limQuadForm fisherInfoLim t θ_star| := by
            rw [setIntegral_const, smul_eq_mul]
            linarith
        _ = ((arr.row (k + m) (Nat.le_add_left m k)).P).real Aᶜ * M_b + K_t / R := by
            dsimp only [M_b]; ring
        _ < (ε / (6 * M_b)) * M_b + ε / 6 :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hAc_meas hM_b_pos) hK_div_R
        _ = ε / 3 := by
            have h1 : (ε / (6 * M_b)) * M_b = ε / 6 := by field_simp [hM_b_pos.ne']
            linarith
        _ < 2 * ε / 3 := by linarith
    linarith

end RegressionBvMPrelims

end Papers.arxiv_2410_17692

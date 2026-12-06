module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2406_05121.Defs
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Papers.arxiv_2406_05121.EnergyDecomposition
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.ParsevalFrame
import Papers.arxiv_2406_05121.ScatteringStability
import Papers.arxiv_2406_05121.SlowPropagation
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Dilations, Asymptotic Energy Floors, and Slow Propagation Criteria

Asymptotic orthogonality of matrix-dilated signals (Lemma 2.4), verification of the slow
propagation hypotheses for expansive matrix-dilation sequences (Lemma 2.5), arbitrarily slow energy
decay and residual density under positive asymptotic energy floors (Corollary 2.6), and sufficient
dilation-invariance criteria for arbitrarily slow propagation (Theorem 2.7, Corollary 2.8) for
`arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.tendsto_inner_dilateL2_zero`: asymptotic vanishing of
  $|\langle f, D_{A_m}^2 f\rangle|$ when $\sigma_{\min}(A_m) \to \infty$ (Lemma 2.4).
* `Papers.arxiv_2406_05121.matrix_dilations_satisfy_slowPropagation`: verification of
  boundedness and tolerance-separation conditions for $(D_{A_m}^2 f)$ (Lemma 2.5).
* `Papers.arxiv_2406_05121.arbitrarily_slow_of_asympDilationFloor_pos`: arbitrarily slow decay
  and nowhere-dense-union genericity when $\delta > 0$ (Corollary 2.6).
* `Papers.arxiv_2406_05121.slow_propagation_of_dilation_sub`: Parseval-frame limit,
  $\lim_{m \to \infty} W_k[\Psi](D_{A_m}^2 f) = \|f\|_2^2$, and $\delta = 1$ criterion under
  nested inverse-dilated filter banks (Theorem 2.7).
* `Papers.arxiv_2406_05121.slow_propagation_single_expansive`: specialization to powers
  $(A^m)_{m \ge 1}$ of a single expansive matrix $\sigma_{\min}(A) > 1$ (Corollary 2.8).

## Source correspondence

* Lemma 2.4 (`\label{lem: ip of f and dilation of f converges to zero}`,
  `ACHA_FuGe25.tex`, lines 853–890).
* Lemma 2.5 (`\label{lem: Matrix dilations satisfy assumptions for approx add}`,
  `ACHA_FuGe25.tex`, lines 894–992).
* Corollary 2.6 (`\label{cor: arbitrarily slow decay if delta is positive}`,
  `ACHA_FuGe25.tex`, lines 996–1018).
* Theorem 2.7 (`\label{thm: slow propagation if filters are dilation invariant}`,
  `ACHA_FuGe25.tex`, lines 1022–1059).
* Corollary 2.8 (`\label{cor: slow propagation in case of a single expansive matrix}`,
  `ACHA_FuGe25.tex`, lines 1064–1070).

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Matrix.Norms.L2Operator

/-! ### Euclidean Singular Value, Measure, and Dilation Helpers -/

private lemma exists_unit_l2Signal {d : ℕ} : ∃ u : L2Signal d, ‖u‖ = 1 := by
  let B : Set (Eucl d) := Metric.ball 0 1
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume 0 zero_lt_one
  have hB_lt : volume B < ⊤ := measure_ball_lt_top
  let v : L2Signal d := indicatorConstLp 2 measurableSet_ball hB_lt.ne (1 : ℂ)
  have hv_norm : ‖v‖ = Real.sqrt (volume.real B) := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp [B, Real.sqrt_eq_rpow]
  have hv_pos : 0 < ‖v‖ := by
    rw [hv_norm]
    exact Real.sqrt_pos.mpr (ENNReal.toReal_pos hB_pos.ne' hB_lt.ne)
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
    inv_mul_cancel₀ hv_pos.ne']

private lemma nontrivial_eucl {d : ℕ} [NeZero d] : Nontrivial (Eucl d) := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : Eucl d ↦ v i₀) h
  simp at h0

private lemma volume_singleton_eucl_zero {d : ℕ} [NeZero d] (x₀ : Eucl d) :
    (volume : Measure (Eucl d)) {x₀} = 0 := by
  have : Nontrivial (Eucl d) := nontrivial_eucl
  exact measure_singleton x₀

private lemma gl_coe_inv {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    ((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      (A : Matrix (Fin d) (Fin d) ℝ)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])).symm

private lemma gl_isUnit {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    IsUnit (A : Matrix (Fin d) (Fin d) ℝ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ A.det_ne_zero)

private lemma minSingularValue_eq_inv_opNorm_inv {d : ℕ} [NeZero d]
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (A : Matrix (Fin d) (Fin d) ℝ).minSingularValue =
      ‖((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖⁻¹ := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin, gl_coe_inv,
    Matrix.l2_opNorm_inv_eq_inv_singularValues_pred (gl_isUnit A), inv_inv]

private lemma minSingularValue_pos_of_gl {d : ℕ} [NeZero d]
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    0 < (A : Matrix (Fin d) (Fin d) ℝ).minSingularValue := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  exact Matrix.singularValues_pred_pos_of_isUnit (gl_isUnit A)

private lemma minSingularValue_mul_norm_le_transpose {d : ℕ} [NeZero d]
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (ξ : Eucl d) :
    (A : Matrix (Fin d) (Fin d) ℝ).minSingularValue * ‖ξ‖ ≤
      ‖(transposeGL A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ‖ := by
  let C : Matrix (Fin d) (Fin d) ℝ := (A : Matrix (Fin d) (Fin d) ℝ)
  let B : Matrix (Fin d) (Fin d) ℝ :=
    ((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ
  have hmul : B * (transposeGL A : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    dsimp only [B]; rw [coe_transposeGL, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.transpose_one]
  have hrec : B.toEuclideanLin ((transposeGL A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ) =
      ξ := by
    rw [← toEuclideanLin_mul_apply, hmul]
    simp
  have hbound := Matrix.l2_opNorm_mulVec B
    ((transposeGL A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)
  change ‖B.toEuclideanLin ((transposeGL A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)‖ ≤
    ‖B‖ * ‖(transposeGL A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ‖ at hbound
  rw [hrec] at hbound
  have hBnorm : ‖B‖ = C.minSingularValue⁻¹ := by
    dsimp only [B, C]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
      minSingularValue_eq_inv_opNorm_inv A, inv_inv]
  rw [hBnorm] at hbound
  have hspos : 0 < C.minSingularValue := minSingularValue_pos_of_gl A
  calc C.minSingularValue * ‖ξ‖
      ≤ C.minSingularValue * (C.minSingularValue⁻¹ *
          ‖(transposeGL A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ‖) :=
        mul_le_mul_of_nonneg_left hbound hspos.le
    _ = ‖(transposeGL A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ‖ := by
        rw [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]

private lemma gl_opNorm_pos {d : ℕ} [NeZero d]
    (B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    0 < ‖(B : Matrix (Fin d) (Fin d) ℝ)‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have hBne : (B : Matrix (Fin d) (Fin d) ℝ) ≠ 0 := by
    intro h0
    have hdet := B.det_ne_zero
    rw [h0, Matrix.det_zero] at hdet
    exact hdet rfl
  exact norm_pos_iff.mpr hBne

private lemma minSingularValue_mul_inv_ge {d : ℕ} [NeZero d]
    (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (A : Matrix (Fin d) (Fin d) ℝ).minSingularValue / ‖(B : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      ((A * B⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).minSingularValue := by
  have hinv_eq : (((A * B⁻¹)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ) =
      (B : Matrix (Fin d) (Fin d) ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
    rw [mul_inv_rev, inv_inv, Units.val_mul]
  have hmul_le : ‖(((A * B⁻¹)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ)‖ ≤
      ‖(B : Matrix (Fin d) (Fin d) ℝ)‖ *
        ‖((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ := by
    rw [hinv_eq]
    exact Matrix.l2_opNorm_mul _ _
  have hinv_pos : 0 < ‖(((A * B⁻¹)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ)‖ := by
    rw [← inv_inv ‖(((A * B⁻¹)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ)‖, ← minSingularValue_eq_inv_opNorm_inv (A * B⁻¹)]
    exact inv_pos.mpr (minSingularValue_pos_of_gl (A * B⁻¹))
  rw [minSingularValue_eq_inv_opNorm_inv (A * B⁻¹), minSingularValue_eq_inv_opNorm_inv A,
    div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ hinv_pos (hmul_le.trans_eq (mul_comm _ _))

private lemma ball_indicator_memLp {d : ℕ} (f : L2Signal d) (r : ℝ) :
    MemLp ((Metric.ball (0 : Eucl d) r).indicator (⇑f)) 2 volume :=
  (Lp.memLp f).indicator measurableSet_ball.nullMeasurableSet

private lemma norm_sq_sub_ball_indicator {d : ℕ} (f : L2Signal d) (r : ℝ) :
    ‖f - (ball_indicator_memLp f r).toLp ((Metric.ball (0 : Eucl d) r).indicator (⇑f))‖ ^ 2 =
      ∫ x : Eucl d, if ‖x‖ < r then 0 else ‖f x‖ ^ 2 := by
  let fR := (ball_indicator_memLp f r).toLp ((Metric.ball (0 : Eucl d) r).indicator (⇑f))
  rw [norm_sq_l2Signal]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f fR, (ball_indicator_memLp f r).coeFn_toLp] with x hsub hR
  rw [hsub, Pi.sub_apply, hR]
  by_cases hx : ‖x‖ < r <;> simp [hx]

private lemma norm_sq_ball_indicator {d : ℕ} (f : L2Signal d) (r : ℝ) :
    ‖(ball_indicator_memLp f r).toLp ((Metric.ball (0 : Eucl d) r).indicator (⇑f))‖ ^ 2 =
      ∫ x : Eucl d, if ‖x‖ < r then ‖f x‖ ^ 2 else 0 := by
  rw [norm_sq_l2Signal]
  refine integral_congr_ae ?_
  filter_upwards [(ball_indicator_memLp f r).coeFn_toLp] with x hR
  rw [hR]
  by_cases hx : ‖x‖ < r <;> simp [hx]

private lemma norm_ball_indicator_le {d : ℕ} (f : L2Signal d) (r : ℝ) :
    ‖(ball_indicator_memLp f r).toLp ((Metric.ball (0 : Eucl d) r).indicator (⇑f))‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  rw [norm_sq_ball_indicator, norm_sq_l2Signal]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun x ↦ by dsimp only; split_ifs <;> positivity)
    (integrable_norm_sq_l2Signal f) (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

private lemma integrable_if_lt_norm_sq {d : ℕ} (f : L2Signal d) (r : ℝ) :
    Integrable (fun x : Eucl d ↦ if ‖x‖ < r then ‖f x‖ ^ 2 else 0) volume :=
  ((integrable_norm_sq_l2Signal f).indicator
    (measurableSet_ball (x := (0 : Eucl d)) (ε := r))).congr
    (Eventually.of_forall fun x ↦ by by_cases hx : ‖x‖ < r <;> simp [Metric.mem_ball, hx])

private lemma tendsto_integral_tail_ball_zero {d : ℕ} (f : L2Signal d) :
    Tendsto (fun R : ℕ ↦ ∫ x : Eucl d, if ‖x‖ < (R : ℝ) then 0 else ‖f x‖ ^ 2)
      atTop (𝓝 0) := by
  suffices Tendsto (fun R : ℕ ↦ ∫ x : Eucl d, if ‖x‖ < (R : ℝ) then 0 else ‖f x‖ ^ 2)
      atTop (𝓝 (∫ _ : Eucl d, (0 : ℝ))) by
    simpa only [integral_zero] using this
  refine tendsto_integral_of_dominated_convergence (fun x : Eucl d ↦ ‖f x‖ ^ 2) (fun R ↦ ?_)
    (integrable_norm_sq_l2Signal f) (fun R ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ ?_)
  · exact ((integrable_norm_sq_l2Signal f).aestronglyMeasurable.indicator
      (measurableSet_ball (x := (0 : Eucl d)) (ε := (R : ℝ))).compl).congr
      (Eventually.of_forall fun x ↦ by
        by_cases hx : ‖x‖ < (R : ℝ) <;> simp [Metric.mem_ball, hx])
  · rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  · obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
    exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K, fun R hR ↦ by
      have hlt : ‖x‖ < (R : ℝ) := hK.trans_le (Nat.cast_le.mpr hR)
      simp [hlt]⟩)

private lemma tendsto_integral_small_ball_zero {d : ℕ} [NeZero d] (f : L2Signal d)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ ∫ x : Eucl d, if ‖x‖ < ρ m then ‖f x‖ ^ 2 else 0) atTop (𝓝 0) := by
  suffices Tendsto (fun m : ℕ ↦ ∫ x : Eucl d, if ‖x‖ < ρ m then ‖f x‖ ^ 2 else 0)
      atTop (𝓝 (∫ _ : Eucl d, (0 : ℝ))) by
    simpa only [integral_zero] using this
  refine tendsto_integral_of_dominated_convergence (fun x : Eucl d ↦ ‖f x‖ ^ 2) (fun m ↦ ?_)
    (integrable_norm_sq_l2Signal f) (fun m ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · exact (integrable_if_lt_norm_sq f (ρ m)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  · have hae_ne : ∀ᵐ x : Eucl d ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp only [not_ne_iff, Set.ofPred_eq_eq_singleton]
      exact volume_singleton_eucl_zero (0 : Eucl d)
    filter_upwards [hae_ne] with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact tendsto_const_nhds.congr' ((hρ.eventually (eventually_le_nhds hxpos)).mono fun m hm ↦ by
      simp [not_lt.mpr hm])

/-! ### Asymptotic Orthogonality and Separation for Matrix Dilations (Lemmas 2.4–2.5) -/

/-- Asymptotic orthogonality of $f$ and $D_{A_m}^2 f$ when $\sigma_{\min}(A_m) \to \infty$
(Lemma 2.4). -/
theorem tendsto_inner_dilateL2_zero {d : ℕ} [NeZero d]
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hA : Tendsto (fun m ↦ (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop)
    (f : L2Signal d) :
    Tendsto (fun m : ℕ ↦ ‖⟪f, dilateL2 (A m) f⟫_ℂ‖) atTop (𝓝 0) := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη_pos : 0 < (ε / (2 * ‖f‖)) ^ 2 := sq_pos_of_pos (div_pos hε (mul_pos zero_lt_two hf_pos))
  obtain ⟨R, hR_int⟩ := Filter.eventually_atTop.mp
    ((tendsto_integral_tail_ball_zero f).eventually (eventually_lt_nhds hη_pos))
  let R₀ := max R 1
  have hR₀_int :
      ∫ x : Eucl d, (if ‖x‖ < (R₀ : ℝ) then 0 else ‖f x‖ ^ 2) < (ε / (2 * ‖f‖)) ^ 2 :=
    (integral_mono
      (integrable_norm_sq_l2Signal f |>.sub (integrable_if_lt_norm_sq f R₀) |>.congr
        (Eventually.of_forall fun x ↦ by by_cases hx : ‖x‖ < (R₀ : ℝ) <;> simp [hx]))
      (integrable_norm_sq_l2Signal f |>.sub (integrable_if_lt_norm_sq f R) |>.congr
        (Eventually.of_forall fun x ↦ by by_cases hx : ‖x‖ < (R : ℝ) <;> simp [hx]))
      fun x ↦ by
        have hRR₀ : (R : ℝ) ≤ R₀ := Nat.cast_le.mpr (le_max_left R 1)
        split_ifs with h1 h2
        · exact le_rfl
        · exact sq_nonneg _
        · linarith
        · exact le_rfl).trans_lt (hR_int R le_rfl)
  let fR : L2Signal d :=
    (ball_indicator_memLp f R₀).toLp ((Metric.ball (0 : Eucl d) R₀).indicator (⇑f))
  have hf_sub_norm : ‖f - fR‖ ≤ ε / (2 * ‖f‖) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_sub_ball_indicator f R₀]
    exact hR₀_int.le
  let ρ : ℕ → ℝ := fun m ↦ (R₀ : ℝ) / (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue
  have hρ_tend : Tendsto ρ atTop (𝓝 0) := tendsto_const_nhds.div_atTop hA
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_integral_small_ball_zero f hρ_tend).eventually (eventually_lt_nhds hη_pos))
  refine ⟨M₀, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hsplit : dilateL2 (A m) f = dilateL2 (A m) fR + dilateL2 (A m) (f - fR) := by
    rw [← map_add, add_sub_cancel]
  have hterm2 : ‖⟪f, dilateL2 (A m) (f - fR)⟫_ℂ‖ ≤ ε / 2 := by
    calc ‖⟪f, dilateL2 (A m) (f - fR)⟫_ℂ‖
        ≤ ‖f‖ * ‖dilateL2 (A m) (f - fR)‖ := norm_inner_le_norm _ _
      _ = ‖f‖ * ‖f - fR‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖f‖ * (ε / (2 * ‖f‖)) := mul_le_mul_of_nonneg_left hf_sub_norm hf_pos.le
      _ = ε / 2 := by field_simp
  have hterm1 : ‖⟪f, dilateL2 (A m) fR⟫_ℂ‖ < ε / 2 := by
    have hsm_pos : 0 < (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue :=
      minSingularValue_pos_of_gl (A m)
    let ind : Eucl d → ℝ := fun x ↦ if ‖x‖ < ρ m then ‖f x‖ else 0
    have hind_meas : AEStronglyMeasurable ind volume :=
      ((Lp.memLp f).norm.aestronglyMeasurable.indicator
        (measurableSet_ball (x := (0 : Eucl d)) (ε := ρ m))).congr
        (Eventually.of_forall fun x ↦ by
          by_cases hx : ‖x‖ < ρ m <;> simp [ind, Metric.mem_ball, hx])
    have hind_memLp : MemLp ind 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hind_meas]
      exact (integrable_if_lt_norm_sq f (ρ m)).congr (Eventually.of_forall fun x ↦ by
        dsimp only [ind]; split_ifs <;> simp)
    have hg_memLp : MemLp (fun x : Eucl d ↦ ‖(dilateL2 (A m) fR) x‖) 2 volume :=
      (Lp.memLp (dilateL2 (A m) fR)).norm
    have hpt_ae : ∀ᵐ x : Eucl d ∂volume,
        ‖⟪f x, (dilateL2 (A m) fR) x⟫_ℂ‖ ≤ ind x * ‖(dilateL2 (A m) fR) x‖ := by
      filter_upwards [coeFn_dilateL2 (A m) fR,
        ae_comp_glEquiv (A m) (ball_indicator_memLp f R₀).coeFn_toLp] with x hdil hindR
      by_cases hx : ‖x‖ < ρ m
      · simp only [ind, hx, ↓reduceIte]; exact norm_inner_le_norm _ _
      · have hAx_ge : (R₀ : ℝ) ≤ ‖(A m : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x‖ := by
          have hco := (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue_mul_norm_le x
          have hle : ρ m ≤ ‖x‖ := not_lt.mp hx
          have h1 := mul_le_mul_of_nonneg_left hle hsm_pos.le
          dsimp only [ρ] at h1
          rw [mul_div_cancel₀ _ hsm_pos.ne'] at h1
          exact h1.trans hco
        have hnot_ball : (A m : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x ∉
            Metric.ball (0 : Eucl d) R₀ := by
          simpa [Metric.mem_ball] using hAx_ge
        have hfR0 : fR ((A m : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x) = 0 := by
          rw [hindR, Set.indicator_of_notMem hnot_ball]
        have hd0 : (dilateL2 (A m) fR) x = 0 := by rw [hdil, hfR0, mul_zero]
        simp [hd0, ind, hx]
    have hnorm_le_int : ‖⟪f, dilateL2 (A m) fR⟫_ℂ‖ ≤
        ∫ x : Eucl d, ind x * ‖(dilateL2 (A m) fR) x‖ := by
      rw [L2.inner_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact integral_mono_ae (L2.integrable_inner f (dilateL2 (A m) fR)).norm
        ((hind_memLp.integrable_mul hg_memLp).congr (Eventually.of_forall fun _ ↦ rfl)) hpt_ae
    have hind_nonneg : ∀ᵐ x : Eucl d ∂volume, 0 ≤ ind x :=
      Eventually.of_forall fun x ↦ by dsimp only [ind]; split_ifs <;> positivity
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      hind_nonneg (Eventually.of_forall fun x ↦ norm_nonneg _)
      (by simpa using hind_memLp) (by simpa using hg_memLp)
    have hnorm_ind : (∫ x : Eucl d, ind x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) < ε / (2 * ‖f‖) := by
      have hsq_eq : (∫ x : Eucl d, ind x ^ (2 : ℝ)) =
          ∫ x : Eucl d, if ‖x‖ < ρ m then ‖f x‖ ^ 2 else 0 := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [ind]; split_ifs <;> simp
      rw [hsq_eq, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_lt' (div_pos hε (mul_pos zero_lt_two hf_pos)) |>.mpr (hM₀ m hm)
    have hnorm_dil : (∫ x : Eucl d, ‖(dilateL2 (A m) fR) x‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
        ‖f‖ := by
      have hsq_eq : (∫ x : Eucl d, ‖(dilateL2 (A m) fR) x‖ ^ (2 : ℝ)) = ‖fR‖ ^ 2 := by
        rw [← LinearIsometryEquiv.norm_map (dilateL2 (A m)) fR, norm_sq_l2Signal]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
      rw [hsq_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      exact norm_ball_indicator_le f R₀
    have hprod_lt : (∫ x : Eucl d, ind x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
        (∫ x : Eucl d, ‖(dilateL2 (A m) fR) x‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) < ε / 2 := by
      have h1 := mul_lt_mul_of_pos_right hnorm_ind hf_pos
      have h2 := mul_le_mul_of_nonneg_left hnorm_dil (by positivity :
        0 ≤ (∫ x : Eucl d, ind x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2))
      calc _ ≤ _ := h2
        _ < (ε / (2 * ‖f‖)) * ‖f‖ := h1
        _ = ε / 2 := by field_simp
    exact hnorm_le_int.trans_lt (hcs.trans_lt (by simpa [one_div] using hprod_lt))
  rw [hsplit, inner_add_right]
  calc ‖⟪f, dilateL2 (A m) fR⟫_ℂ + ⟪f, dilateL2 (A m) (f - fR)⟫_ℂ‖
      ≤ ‖⟪f, dilateL2 (A m) fR⟫_ℂ‖ + ‖⟪f, dilateL2 (A m) (f - fR)⟫_ℂ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hterm1 hterm2
    _ = ε := add_halves ε

private lemma convL2_dilateL2_aux {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (f : L2Signal d) (g : FilterFun d) :
    convL2 (dilateL2 A f) g = dilateL2 A (convL2 f (dilateFilter1 A⁻¹ g)) := by
  apply (Lp.fourierTransformₗᵢ (Eucl d) ℂ).injective
  change 𝓕 (convL2 (dilateL2 A f) g) = 𝓕 (dilateL2 A (convL2 f (dilateFilter1 A⁻¹ g)))
  rw [fourier_dilateL2, Lp.ext_iff]
  have hmat : (transposeGL A⁻¹⁻¹ : Matrix (Fin d) (Fin d) ℝ) *
      (transposeGL A⁻¹ : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [inv_inv, coe_transposeGL, coe_transposeGL, ← Matrix.transpose_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.transpose_one]
  filter_upwards [fourier_convL2 (dilateL2 A f) g,
    (fourier_dilateL2 A f) ▸ coeFn_dilateL2 (transposeGL A⁻¹) (𝓕 f),
    coeFn_dilateL2 (transposeGL A⁻¹) (𝓕 (convL2 f (dilateFilter1 A⁻¹ g))),
    ae_comp_glEquiv (transposeGL A⁻¹) (fourier_convL2 f (dilateFilter1 A⁻¹ g))] with ξ h1 h2 h3 h4
  have h1ξ : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ = ξ := by
    rw [← Matrix.toEuclideanCLM_apply]; simp
  rw [h1, h2, h3, h4, fourier_dilateFilter1, ← toEuclideanLin_mul_apply, hmat, h1ξ, mul_assoc]

private lemma tsum_compl_finset_lt_of_summable {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (g : L2Signal d) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Ψ, ∀ S : Finset (FilterFun d),
      (∀ ψ ∈ S, ψ ∈ Ψ ∧ ∀ φ ∈ s, φ.1 ≠ ψ) →
      ∑' ψ : ↥(S : Set (FilterFun d)), ‖convL2 g ψ.1‖ ^ 2 ≤ ε := by
  classical
  have hsumm := (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) g).summable
  obtain ⟨s, hs⟩ := hsumm.tsum_vanishing (Metric.ball_mem_nhds 0 hε)
  refine ⟨s, fun S hS ↦ ?_⟩
  let t : Set Ψ := {ψ : Ψ | ψ.1 ∈ S}
  have hdisj : Disjoint t s := Set.disjoint_left.mpr fun ψ hψt hψs ↦
    (hS ψ.1 hψt).2 ψ hψs rfl
  have ht_lt : ∑' ψ : t, ‖convL2 g ψ.1.1‖ ^ 2 < ε := by
    have hb := hs t hdisj
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hb
    exact hb
  let e : ↥(S : Set (FilterFun d)) ≃ t :=
    ⟨fun ψ ↦ ⟨⟨ψ.1, (hS ψ.1 ψ.2).1⟩, ψ.2⟩, fun ψ ↦ ⟨ψ.1.1, ψ.2⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [← e.tsum_eq fun ψ : t ↦ ‖convL2 g ψ.1.1‖ ^ 2] at ht_lt
  exact ht_lt.le

private lemma matrix_dilation_sep_step {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hA : Tendsto (fun m ↦ (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop)
    (f : L2Signal d) (f0 : L2Signal d) (hf0 : f0 = 0 ∨ f0 = f)
    {k : ℕ} (prev_m : ℕ) (prev_idx : ℕ → ℕ)
    (usedΨ : Finset (FilterFun d)) (hused : ∀ ψ ∈ usedΨ, ψ ∈ Ψ) {tol : ℝ} (htol : 0 < tol) :
    let F : ℕ → L2Signal d := fun m ↦ if m = 0 then f0 else dilateL2 (A m) f
    ∃ (m_k : ℕ) (S_k : Finset (FilterFun d)),
      prev_m < m_k ∧
      (∀ ψ ∈ S_k, ψ ∈ Ψ ∧ ψ ∉ usedΨ) ∧
      (∀ j < k, ‖⟪F m_k, F (prev_idx j)⟫_ℂ‖ ≤ tol) ∧
      (∑' ψ : ↥(Ψ \ (S_k : Set (FilterFun d))), ‖convL2 (F m_k) ψ.1‖ ^ 2 ≤ tol) ∧
      ∀ j < k, ∑' ψ : ↥(S_k : Set (FilterFun d)), ‖convL2 (F (prev_idx j)) ψ.1‖ ^ 2 ≤ tol := by
  classical
  dsimp only
  let F : ℕ → L2Signal d := fun m ↦ if m = 0 then f0 else dilateL2 (A m) f
  let A' : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ := fun m ↦ if m = 0 then 1 else A m
  have hF_cases : ∀ m : ℕ, F m = 0 ∨ F m = dilateL2 (A' m) f := fun m ↦ by
    by_cases hm : m = 0
    · subst hm
      rcases hf0 with rfl | rfl
      · left; simp [F]
      · right; simp [F, A', dilateL2_one]
    · right; simp [F, A', hm]
  have hs_j : ∀ j : Fin k, ∃ s : Finset Ψ, ∀ S : Finset (FilterFun d),
      (∀ ψ ∈ S, ψ ∈ Ψ ∧ ∀ φ ∈ s, φ.1 ≠ ψ) →
      ∑' ψ : ↥(S : Set (FilterFun d)), ‖convL2 (F (prev_idx j.1)) ψ.1‖ ^ 2 ≤ tol :=
    fun j ↦ tsum_compl_finset_lt_of_summable χ Ψ (F (prev_idx j.1)) htol
  let Ψtilde : Finset (FilterFun d) :=
    usedΨ ∪ Finset.univ.biUnion fun j : Fin k ↦ (hs_j j).choose.image Subtype.val
  have hΨtilde_sub : ∀ ψ ∈ Ψtilde, ψ ∈ Ψ := fun ψ hψ ↦ by
    rcases Finset.mem_union.mp hψ with hu | hb
    · exact hused ψ hu
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hj
      exact φ.2
  let ε₁ : ℝ := tol / (3 * (‖f‖ ^ 2 + 1))
  have hε₁_pos : 0 < ε₁ := div_pos htol (by positivity)
  have htend_fourier :
      Tendsto (fun ξ : Eucl d ↦ ‖𝓕 (⇑χ.1) ξ‖ ^ 2 + ∑ ψ ∈ Ψtilde, ‖𝓕 (⇑ψ.1) ξ‖ ^ 2)
        (cocompact (Eucl d)) (𝓝 0) := by
    have hχ := ((continuous_norm.pow 2).tendsto' (0 : ℂ) 0 (by simp)).comp
      (tendsto_fourier_filter_cocompact χ)
    have hΨ := tendsto_finsetSum Ψtilde (a := fun _ ↦ (0 : ℝ)) fun ψ _ ↦
      ((continuous_norm.pow 2).tendsto' (0 : ℂ) 0 (by simp)).comp
        (tendsto_fourier_filter_cocompact ψ)
    rw [Finset.sum_const_zero] at hΨ
    simpa using hχ.add hΨ
  obtain ⟨K, hK_comp, hK_lt⟩ := mem_cocompact.mp
    (htend_fourier.eventually (Iio_mem_nhds hε₁_pos))
  obtain ⟨T', hT'⟩ := hK_comp.isBounded.subset_closedBall (0 : Eucl d)
  let T : ℝ := max T' 0 + 1
  have hT_lt : ∀ ξ : Eucl d, T ≤ ‖ξ‖ →
      ‖𝓕 (⇑χ.1) ξ‖ ^ 2 + ∑ ψ ∈ Ψtilde, ‖𝓕 (⇑ψ.1) ξ‖ ^ 2 < ε₁ := fun ξ hξ ↦
    hK_lt fun hmem ↦ by
      have hle : ‖ξ‖ ≤ T' := by simpa [Metric.mem_closedBall] using hT' hmem
      linarith [le_max_left T' 0]
  have hinv_tend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / m) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨N_r, hN_r⟩ := Filter.eventually_atTop.mp
    ((tendsto_integral_small_ball_zero (𝓕 f) hinv_tend).eventually (eventually_lt_nhds hε₁_pos))
  let r : ℝ := 1 / ((N_r : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hr_int : ∫ z : Eucl d, (if ‖z‖ < r then ‖(𝓕 f : L2Signal d) z‖ ^ 2 else 0) < ε₁ := by
    simpa [r, Nat.cast_add, Nat.cast_one] using hN_r (N_r + 1) (Nat.le_succ N_r)
  have hM_orth : ∀ j : Fin k, ∃ M_j : ℕ, ∀ m ≥ M_j,
      ‖⟪dilateL2 (A m) f, F (prev_idx j.1)⟫_ℂ‖ ≤ tol := fun j ↦ by
    rcases hF_cases (prev_idx j.1) with h0 | hB
    · refine ⟨0, fun m _ ↦ ?_⟩; rw [h0, inner_zero_right, norm_zero]; exact htol.le
    · let B := A' (prev_idx j.1)
      have hAB_tend : Tendsto (fun m : ℕ ↦
          ((A m * B⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop :=
        tendsto_atTop_mono (fun m ↦ minSingularValue_mul_inv_ge (A m) B)
          (hA.atTop_div_const (gl_opNorm_pos B))
      obtain ⟨M_j, hM_j⟩ := Filter.eventually_atTop.mp
        ((tendsto_inner_dilateL2_zero (fun m ↦ A m * B⁻¹) hAB_tend f).eventually
          (eventually_lt_nhds htol))
      refine ⟨M_j, fun m hm ↦ ?_⟩
      have heq : ‖⟪dilateL2 (A m) f, dilateL2 B f⟫_ℂ‖ =
          ‖⟪f, dilateL2 (A m * B⁻¹) f⟫_ℂ‖ := by
        rw [norm_inner_symm, LinearIsometryEquiv.inner_map_eq_flip, dilateL2_symm, ← dilateL2_mul]
      rw [hB, heq]
      exact (hM_j m hm).le
  obtain ⟨M_dil, hM_dil⟩ := Filter.eventually_atTop.mp (hA.eventually_ge_atTop (T / r))
  let sup_orth : ℕ := Finset.univ.sup fun j : Fin k ↦ (hM_orth j).choose
  let m_k : ℕ := max (max (prev_m + 1) M_dil) sup_orth
  have hm_prev : prev_m < m_k := lt_of_lt_of_le (Nat.lt_succ_self prev_m)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm_pos : 1 ≤ m_k := by omega
  have hm_dil : T / r ≤ (A m_k : Matrix (Fin d) (Fin d) ℝ).minSingularValue :=
    hM_dil m_k (le_trans (le_max_right _ _) (le_max_left _ _))
  have hm_orth : ∀ j < k, ‖⟪F m_k, F (prev_idx j)⟫_ℂ‖ ≤ tol := fun j hj ↦ by
    have hm_j : (hM_orth ⟨j, hj⟩).choose ≤ m_k :=
      le_trans (Finset.le_sup (f := fun j : Fin k ↦ (hM_orth j).choose)
        (Finset.mem_univ (⟨j, hj⟩ : Fin k))) (le_max_right _ _)
    simpa [F, Nat.ne_of_gt hm_pos] using (hM_orth ⟨j, hj⟩).choose_spec m_k hm_j
  let g : L2Signal d := F m_k
  have hg_eq : g = dilateL2 (A m_k) f := by simp [g, F, Nat.ne_of_gt hm_pos]
  have hlow_bound :
      ‖convL2 g χ‖ ^ 2 + ∑ ψ ∈ Ψtilde, ‖convL2 g ψ‖ ^ 2 < (2 / 3 : ℝ) * tol := by
    let Φ : Eucl d → ℝ := fun ξ ↦ ‖𝓕 (⇑χ.1) ξ‖ ^ 2 + ∑ ψ ∈ Ψtilde, ‖𝓕 (⇑ψ.1) ξ‖ ^ 2
    have hΦ_ae_le_one : ∀ᵐ ξ : Eucl d ∂volume, Φ ξ ≤ 1 := by
      filter_upwards [littlewoodPaley_ae χ Ψ] with ξ hlp
      let emb : Ψtilde ↪ Ψ := ⟨fun ψ ↦ ⟨ψ.1, hΨtilde_sub ψ.1 ψ.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Ψ → FilterFun d) h)⟩
      have hsum_eq : ∑ ψ ∈ Ψtilde, ‖𝓕 (⇑ψ.1) ξ‖ ^ 2 =
          ∑ ψ ∈ Ψtilde.attach.map emb, ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach Ψtilde fun ψ ↦ ‖𝓕 (⇑ψ.1) ξ‖ ^ 2).symm
      have hsub := sum_le_hasSum (Ψtilde.attach.map emb) (fun _ _ ↦ sq_nonneg _) hlp
      rw [← hsum_eq] at hsub
      dsimp only [Φ]; linarith
    have hint_lhs :
        ‖convL2 g χ‖ ^ 2 + ∑ ψ ∈ Ψtilde, ‖convL2 g ψ‖ ^ 2 =
          ∫ ξ : Eucl d, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * Φ ξ := by
      rw [norm_convL2_sq g χ]
      have hsum_int : (∑ ψ ∈ Ψtilde, ‖convL2 g ψ‖ ^ 2) =
          ∫ ξ : Eucl d, ∑ ψ ∈ Ψtilde, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1) ξ‖ ^ 2 := by
        simp_rw [norm_convL2_sq g]
        exact (integral_finsetSum Ψtilde fun ψ _ ↦ integrable_fourier_sq_mul_filter_sq g ψ).symm
      rw [hsum_int, ← integral_add (integrable_fourier_sq_mul_filter_sq g χ)
        (integrable_finsetSum Ψtilde fun ψ _ ↦ integrable_fourier_sq_mul_filter_sq g ψ)]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [Φ, mul_add, Finset.mul_sum]
    let B := transposeGL (A m_k)⁻¹
    let u : L2Signal d :=
      (ball_indicator_memLp (𝓕 f) r).toLp
        ((Metric.ball (0 : Eucl d) r).indicator (⇑(𝓕 f : L2Signal d)))
    have hball_bound : (∫ ξ : Eucl d, if ‖ξ‖ < T then ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 else 0) < ε₁ := by
      have hFg : 𝓕 g = dilateL2 B (𝓕 f) := by rw [hg_eq, fourier_dilateL2]
      have hpt : ∀ᵐ ξ : Eucl d ∂volume,
          (if ‖ξ‖ < T then ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 else 0) ≤
            ‖(dilateL2 B u) ξ‖ ^ 2 := by
        rw [hFg]
        filter_upwards [coeFn_dilateL2 B (𝓕 f), coeFn_dilateL2 B u,
          ae_comp_glEquiv B (ball_indicator_memLp (𝓕 f) r).coeFn_toLp] with ξ h1 h2 h3
        by_cases hξ : ‖ξ‖ < T
        · have hz_lt : ‖(B : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ‖ < r := by
            have hT_eq : (transposeGL (A m_k) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
                ((B : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ) = ξ := by
              rw [← toEuclideanLin_mul_apply]
              have hmul : (transposeGL (A m_k) : Matrix (Fin d) (Fin d) ℝ) *
                  (B : Matrix (Fin d) (Fin d) ℝ) = 1 := by
                dsimp only [B]; rw [coe_transposeGL, coe_transposeGL, ← Matrix.transpose_mul,
                  ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]
              rw [hmul]; simp
            have hco := minSingularValue_mul_norm_le_transpose (A m_k)
              ((B : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)
            rw [hT_eq] at hco
            have hs_pos : 0 < (A m_k : Matrix (Fin d) (Fin d) ℝ).minSingularValue :=
              minSingularValue_pos_of_gl (A m_k)
            have h1' : T ≤ (A m_k : Matrix (Fin d) (Fin d) ℝ).minSingularValue * r :=
              (div_le_iff₀ hr_pos).mp hm_dil
            have h2' : (A m_k : Matrix (Fin d) (Fin d) ℝ).minSingularValue *
                ‖(B : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ‖ <
                (A m_k : Matrix (Fin d) (Fin d) ℝ).minSingularValue * r := by linarith
            exact lt_of_mul_lt_mul_left h2' hs_pos.le
          have hmem : (B : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ ∈
              Metric.ball (0 : Eucl d) r := by simpa [Metric.mem_ball] using hz_lt
          simp only [hξ, ↓reduceIte]
          rw [h1, h2, h3, Set.indicator_of_mem hmem]
        · simp only [hξ, ↓reduceIte]; exact sq_nonneg _
      calc (∫ ξ : Eucl d, if ‖ξ‖ < T then ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 else 0)
          ≤ ∫ ξ : Eucl d, ‖(dilateL2 B u) ξ‖ ^ 2 :=
            integral_mono_ae (integrable_if_lt_norm_sq (𝓕 g) T)
              (integrable_norm_sq_l2Signal (dilateL2 B u)) hpt
        _ = ‖dilateL2 B u‖ ^ 2 := (norm_sq_l2Signal (dilateL2 B u)).symm
        _ = ‖u‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
        _ < ε₁ := by rw [norm_sq_ball_indicator (𝓕 f) r]; exact hr_int
    have hsplit_int :
        ∫ ξ : Eucl d, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * Φ ξ ≤
          (∫ ξ : Eucl d, if ‖ξ‖ < T then ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 else 0) +
            ε₁ * ‖g‖ ^ 2 := by
      have hint1 : Integrable (fun ξ : Eucl d ↦ ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * Φ ξ) volume := by
        have hsum := integrable_fourier_sq_mul_filter_sq g χ |>.add
          (integrable_finsetSum Ψtilde fun ψ _ ↦ integrable_fourier_sq_mul_filter_sq g ψ)
        refine hsum.congr (Eventually.of_forall fun ξ ↦ ?_)
        simp only [Pi.add_apply, Φ, mul_add, Finset.mul_sum]
      have hint2 : Integrable (fun ξ : Eucl d ↦
          (if ‖ξ‖ < T then ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 else 0) +
            ε₁ * ‖(𝓕 g : L2Signal d) ξ‖ ^ 2) volume :=
        (integrable_if_lt_norm_sq (𝓕 g) T).add ((integrable_norm_sq_l2Signal (𝓕 g)).const_mul ε₁)
      have hpt : ∀ᵐ ξ : Eucl d ∂volume,
          ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * Φ ξ ≤
            (if ‖ξ‖ < T then ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 else 0) +
              ε₁ * ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 := by
        filter_upwards [hΦ_ae_le_one] with ξ hΦ1
        by_cases hξ : ‖ξ‖ < T
        · have h1 := mul_le_mul_of_nonneg_left hΦ1 (sq_nonneg ‖(𝓕 g : L2Signal d) ξ‖)
          have h2 : 0 ≤ ε₁ * ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 := mul_nonneg hε₁_pos.le (sq_nonneg _)
          simp only [hξ, ↓reduceIte]; linarith
        · have hΦlt := (hT_lt ξ (not_lt.mp hξ)).le
          have h1 := mul_le_mul_of_nonneg_left hΦlt (sq_nonneg ‖(𝓕 g : L2Signal d) ξ‖)
          simp only [hξ, ↓reduceIte, zero_add, mul_comm ε₁]; exact h1
      calc ∫ ξ : Eucl d, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * Φ ξ
          ≤ ∫ ξ : Eucl d, (if ‖ξ‖ < T then ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 else 0) +
              ε₁ * ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 := integral_mono_ae hint1 hint2 hpt
        _ = (∫ ξ : Eucl d, if ‖ξ‖ < T then ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 else 0) +
              ε₁ * ‖g‖ ^ 2 := by
            rw [integral_add (integrable_if_lt_norm_sq (𝓕 g) T)
              ((integrable_norm_sq_l2Signal (𝓕 g)).const_mul ε₁), integral_const_mul,
              ← norm_sq_l2Signal, Lp.norm_fourier_eq]
    have hg_norm : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by rw [hg_eq, LinearIsometryEquiv.norm_map]
    have hε₁_calc : ε₁ + ε₁ * ‖f‖ ^ 2 ≤ (1 / 3 : ℝ) * tol := by
      dsimp only [ε₁]
      have hne : ‖f‖ ^ 2 + 1 ≠ 0 := by positivity
      calc tol / (3 * (‖f‖ ^ 2 + 1)) + tol / (3 * (‖f‖ ^ 2 + 1)) * ‖f‖ ^ 2
          = tol / (3 * (‖f‖ ^ 2 + 1)) * (‖f‖ ^ 2 + 1) := by ring
        _ ≤ (1 / 3 : ℝ) * tol := le_of_eq (by field_simp [hne])
    rw [hint_lhs]
    calc ∫ ξ : Eucl d, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * Φ ξ
        ≤ (∫ ξ : Eucl d, if ‖ξ‖ < T then ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 else 0) +
            ε₁ * ‖g‖ ^ 2 := hsplit_int
      _ < ε₁ + ε₁ * ‖f‖ ^ 2 := by rw [hg_norm]; linarith
      _ ≤ (1 / 3 : ℝ) * tol := hε₁_calc
      _ < (2 / 3 : ℝ) * tol := by linarith
  have hsumm_g := (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) g).summable
  obtain ⟨s_g, hs_g⟩ := hsumm_g.tsum_vanishing
    (Metric.ball_mem_nhds 0 (show 0 < tol / 3 by positivity))
  let S_k : Finset (FilterFun d) := s_g.image Subtype.val \ Ψtilde
  have hS_sub : ∀ ψ ∈ S_k, ψ ∈ Ψ ∧ ψ ∉ usedΨ := fun ψ hψ ↦ by
    rw [Finset.mem_sdiff, Finset.mem_image] at hψ
    obtain ⟨⟨φ, _, rfl⟩, hnot⟩ := hψ
    exact ⟨φ.2, fun hu ↦ hnot (Finset.mem_union_left _ hu)⟩
  have hiv_bound : ∑' ψ : ↥(Ψ \ (S_k : Set (FilterFun d))), ‖convL2 g ψ.1‖ ^ 2 ≤ tol := by
    let t_g : Set Ψ := {ψ : Ψ | ψ.1 ∉ s_g.image Subtype.val}
    have hdisj_tg : Disjoint t_g s_g := Set.disjoint_left.mpr fun ψ hψt hψs ↦
      hψt (Finset.mem_image.mpr ⟨ψ, hψs, rfl⟩)
    have htg_lt : ∑' ψ : t_g, ‖convL2 g ψ.1.1‖ ^ 2 < tol / 3 := by
      have hb := hs_g t_g hdisj_tg
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hb
      exact hb
    have hsumm_tg : Summable fun ψ : t_g ↦ ‖convL2 g ψ.1.1‖ ^ 2 :=
      hsumm_g.comp_injective Subtype.coe_injective
    refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun Ffin ↦ ?_
    let F₁ := Ffin.filter fun ψ : ↥(Ψ \ (S_k : Set (FilterFun d))) ↦ ψ.1 ∈ Ψtilde
    let F₂ := Ffin.filter fun ψ : ↥(Ψ \ (S_k : Set (FilterFun d))) ↦ ψ.1 ∉ Ψtilde
    have hpart : ∑ ψ ∈ Ffin, ‖convL2 g ψ.1‖ ^ 2 =
        ∑ ψ ∈ F₁, ‖convL2 g ψ.1‖ ^ 2 + ∑ ψ ∈ F₂, ‖convL2 g ψ.1‖ ^ 2 := by
      simpa [F₁, F₂] using (Finset.sum_filter_add_sum_filter_not Ffin
        (fun ψ : ↥(Ψ \ (S_k : Set (FilterFun d))) ↦ ψ.1 ∈ Ψtilde)
        (fun ψ ↦ ‖convL2 g ψ.1‖ ^ 2)).symm
    have hF₁_le : ∑ ψ ∈ F₁, ‖convL2 g ψ.1‖ ^ 2 ≤ ∑ ψ ∈ Ψtilde, ‖convL2 g ψ‖ ^ 2 := by
      let emb₁ : F₁ ↪ FilterFun d := ⟨fun ψ ↦ ψ.1.1,
        fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
      have heq : ∑ ψ ∈ F₁, ‖convL2 g ψ.1‖ ^ 2 = ∑ ψ ∈ F₁.attach.map emb₁, ‖convL2 g ψ‖ ^ 2 := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach F₁ fun ψ ↦ ‖convL2 g ψ.1‖ ^ 2).symm
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ψ hψ ↦ ?_) fun _ _ _ ↦ sq_nonneg _
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hψ
      exact (Finset.mem_filter.mp a.2).2
    have hF₂_le : ∑ ψ ∈ F₂, ‖convL2 g ψ.1‖ ^ 2 ≤ ∑' ψ : t_g, ‖convL2 g ψ.1.1‖ ^ 2 := by
      have hmem_tg : ∀ ψ ∈ F₂, (⟨ψ.1, ψ.2.1⟩ : Ψ) ∈ t_g := fun ψ hψ ↦ by
        obtain ⟨_, hnot_tilde⟩ := Finset.mem_filter.mp hψ
        intro him
        exact ψ.2.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨him, hnot_tilde⟩))
      let emb₂ : F₂ ↪ t_g := ⟨fun ψ ↦ ⟨⟨ψ.1.1, ψ.1.2.1⟩, hmem_tg ψ.1 ψ.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : t_g ↦ x.1.1) h))⟩
      have heq : ∑ ψ ∈ F₂, ‖convL2 g ψ.1‖ ^ 2 =
          ∑ ψ ∈ F₂.attach.map emb₂, ‖convL2 g ψ.1.1‖ ^ 2 := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach F₂ fun ψ ↦ ‖convL2 g ψ.1‖ ^ 2).symm
      rw [heq]
      exact hsumm_tg.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hchi_nn : 0 ≤ ‖convL2 g χ‖ ^ 2 := sq_nonneg _
    linarith
  have hv_bound : ∀ j < k,
      ∑' ψ : ↥(S_k : Set (FilterFun d)), ‖convL2 (F (prev_idx j)) ψ.1‖ ^ 2 ≤ tol := fun j hj ↦ by
    refine (hs_j ⟨j, hj⟩).choose_spec S_k fun ψ hψ ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_image] at hψ
    obtain ⟨⟨φ, _, rfl⟩, hnot⟩ := hψ
    refine ⟨φ.2, fun φ' hφ' hφ'eq ↦ hnot (Finset.mem_union_right _ ?_)⟩
    exact Finset.mem_biUnion.mpr
      ⟨⟨j, hj⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨φ', hφ', hφ'eq⟩⟩
  exact ⟨m_k, S_k, hm_prev, hS_sub, hm_orth, hiv_bound, hv_bound⟩

private lemma tsum_set_congr {α : Type*} {S T : Set α} (h : S = T) (f : α → ℝ) :
    (∑' x : S, f x.1) = ∑' x : T, f x.1 := by
  subst h; rfl

/-- Verification of boundedness and tolerance-separation conditions (i)–(v) of Theorem 2.2
for $L^2$-normalized matrix dilations $(D_{A_m}^2 f)$ with $\sigma_{\min}(A_m) \to \infty$
(Lemma 2.5). -/
theorem matrix_dilations_satisfy_slowPropagation {d : ℕ} [NeZero d]
    (χ : FilterFun d) (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hA : Tendsto (fun m ↦ (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop)
    (f f0 : L2Signal d) (hf0 : f0 = 0 ∨ f0 = f) :
    let F : ℕ → L2Signal d := fun m ↦ if m = 0 then f0 else dilateL2 (A m) f
    BddAbove (Set.range fun m : ℕ ↦ ‖F m‖ ^ 2) ∧
      ∀ η : ℕ → ℝ, (∀ k, 0 < η k) →
        ∃ (Ψsub : ℕ → Set (FilterFun d)) (m : ℕ → ℕ),
          m 0 = 0 ∧ StrictMono m ∧
          (∀ j k, j < k → ‖⟪F (m k), F (m j)⟫_ℂ‖ ≤ η k) ∧
          (∀ k, (Ψsub k).Finite ∧ Ψsub k ⊆ Ψ) ∧
          Pairwise (fun j k ↦ Disjoint (Ψsub j) (Ψsub k)) ∧
          (∀ k, ∑' ψ : ↥(Ψ \ Ψsub k), ‖convL2 (F (m k)) ψ.1‖ ^ 2 ≤ η k) ∧
          (∀ k j, j < k → ∑' ψ : ↥(Ψsub k), ‖convL2 (F (m j)) ψ.1‖ ^ 2 ≤ η k) := by
  classical
  dsimp only
  let F : ℕ → L2Signal d := fun m ↦ if m = 0 then f0 else dilateL2 (A m) f
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ ‖F m‖ ^ 2) := by
    refine ⟨‖f‖ ^ 2, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : m = 0
    · rcases hf0 with rfl | rfl <;> simp [F, hm]
    · simp [F, hm]
  refine ⟨hbdd, fun η hη_pos ↦ ?_⟩
  by_cases hf : f = 0
  · subst hf
    have hF0 : ∀ m : ℕ, F m = 0 := fun m ↦ by
      rcases hf0 with rfl | rfl <;> by_cases hm : m = 0 <;> simp [F, hm]
    refine ⟨fun _ ↦ ∅, id, rfl, strictMono_id, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k _; change ‖⟪F k, F j⟫_ℂ‖ ≤ η k; rw [hF0 k, hF0 j]; simp [(hη_pos k).le]
    · intro k; exact ⟨Set.finite_empty, Set.empty_subset Ψ⟩
    · intro j k _; simp
    · intro k; change ∑' ψ : ↥(Ψ \ ∅), ‖convL2 (F k) ψ.1‖ ^ 2 ≤ η k
      rw [hF0 k]; simp [(hη_pos k).le]
    · intro k j _; change ∑' ψ : ↥(∅ : Set (FilterFun d)), ‖convL2 (F j) ψ.1‖ ^ 2 ≤ η k
      rw [hF0 j]; simp [(hη_pos k).le]
  · let P : ℕ → ((ℕ → ℕ) × (ℕ → Finset (FilterFun d))) → Prop := fun k p ↦
      p.1 0 = 0 ∧
      (∀ i < k, p.1 i < p.1 (i + 1)) ∧
      (∀ i ≤ k, ∀ ψ ∈ p.2 i, ψ ∈ Ψ) ∧
      (∀ i ≤ k, ∀ j ≤ k, i ≠ j → Disjoint (p.2 i) (p.2 j)) ∧
      (∀ j ≤ k, ∀ i ≤ k, j < i → ‖⟪F (p.1 i), F (p.1 j)⟫_ℂ‖ ≤ η i) ∧
      (∀ i ≤ k, ∑' ψ : ↥(Ψ \ (p.2 i : Set (FilterFun d))), ‖convL2 (F (p.1 i)) ψ.1‖ ^ 2 ≤ η i) ∧
      (∀ i ≤ k, ∀ j ≤ k, j < i →
        ∑' ψ : ↥(p.2 i : Set (FilterFun d)), ‖convL2 (F (p.1 j)) ψ.1‖ ^ 2 ≤ η i)
    have h0 : ∃ p, P 0 p := by
      have hsumm0 := (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) (F 0)).summable
      obtain ⟨s0, hs0⟩ := hsumm0.tsum_vanishing (Metric.ball_mem_nhds 0 (hη_pos 0))
      let S0 : Finset (FilterFun d) := s0.image Subtype.val
      have hS0_sub : ∀ ψ ∈ S0, ψ ∈ Ψ := fun ψ hψ ↦ by
        obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hψ
        exact φ.2
      have hiv0 : ∑' ψ : ↥(Ψ \ (S0 : Set (FilterFun d))), ‖convL2 (F 0) ψ.1‖ ^ 2 ≤ η 0 := by
        let t0 : Set Ψ := {ψ : Ψ | ψ.1 ∉ S0}
        have hdisj : Disjoint t0 s0 := Set.disjoint_left.mpr fun ψ hψt hψs ↦
          hψt (Finset.mem_image.mpr ⟨ψ, hψs, rfl⟩)
        have ht0_lt := hs0 t0 hdisj
        rw [mem_ball_zero_iff, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at ht0_lt
        let e : ↥(Ψ \ (S0 : Set (FilterFun d))) ≃ t0 :=
          ⟨fun ψ ↦ ⟨⟨ψ.1, ψ.2.1⟩, fun hmem ↦ ψ.2.2 hmem⟩,
           fun ψ ↦ ⟨ψ.1.1, ψ.1.2, fun hmem ↦ ψ.2 hmem⟩,
           fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
        rw [← e.tsum_eq fun ψ : t0 ↦ ‖convL2 (F 0) ψ.1.1‖ ^ 2] at ht0_lt
        exact ht0_lt.le
      refine ⟨(fun _ ↦ 0, fun _ ↦ S0), rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
        fun _ _ ψ hψ ↦ hS0_sub ψ hψ, fun i hi j hj hne ↦ by omega,
        fun j hj i hi hji ↦ by omega, fun i hi ↦ ?_, fun i hi j hj hji ↦ by omega⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact hiv0
    let step (k : ℕ) (pk : { p : (ℕ → ℕ) × (ℕ → Finset (FilterFun d)) // P k p }) :
        { q : (ℕ → ℕ) × (ℕ → Finset (FilterFun d)) //
          P (k + 1) q ∧ ∀ i ≤ k, q.1 i = pk.1.1 i ∧ q.2 i = pk.1.2 i } := by
      rcases pk with ⟨p, hp0, hp_mono, hp_sub, hp_disj, hp_orth, hp_iv, hp_v⟩
      let usedΨ : Finset (FilterFun d) := (Finset.range (k + 1)).biUnion p.2
      have hused : ∀ ψ ∈ usedΨ, ψ ∈ Ψ := fun ψ hψ ↦ by
        obtain ⟨i, hi, hψi⟩ := Finset.mem_biUnion.mp hψ
        exact hp_sub i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) ψ hψi
      have hsep := matrix_dilation_sep_step χ Ψ A hA f f0 hf0 (k := k + 1) (p.1 k) p.1 usedΨ
        hused (hη_pos (k + 1))
      let m_next := hsep.choose
      let S_next := hsep.choose_spec.choose
      obtain ⟨hm_prev, hS_sub, hm_orth, hiv_next, hv_next⟩ := hsep.choose_spec.choose_spec
      let q : (ℕ → ℕ) × (ℕ → Finset (FilterFun d)) :=
        (fun i ↦ if i ≤ k then p.1 i else m_next, fun i ↦ if i ≤ k then p.2 i else S_next)
      refine ⟨q, ⟨by simp [q, hp0], ?_, ?_, ?_, ?_, ?_, ?_⟩,
        fun i hi ↦ ⟨by simp [q, hi], by simp [q, hi]⟩⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hieq
        · simp [q, hlt.le, Nat.succ_le_of_lt hlt, hp_mono i hlt]
        · rw [hieq]
          have hnk : ¬ k + 1 ≤ k := by omega
          simp only [q, le_refl, ↓reduceIte, hnk]
          exact hm_prev
      · intro i _ ψ hψ
        by_cases hik : i ≤ k
        · simp only [q, hik, ↓reduceIte] at hψ; exact hp_sub i hik ψ hψ
        · simp only [q, hik, ↓reduceIte] at hψ; exact (hS_sub ψ hψ).1
      · intro i hi j hj hne
        have hS_disj : ∀ l ≤ k, Disjoint S_next (p.2 l) := fun l hl ↦
          Finset.disjoint_left.mpr fun ψ hψS hψl ↦ (hS_sub ψ hψS).2
            (Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr (Nat.lt_succ_of_le hl), hψl⟩)
        by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
        · simp only [q, hik, hjk, ↓reduceIte]; exact hp_disj i hik j hjk hne
        · simp only [q, hik, hjk, ↓reduceIte]; exact (hS_disj i hik).symm
        · simp only [q, hik, hjk, ↓reduceIte]; exact hS_disj j hjk
        · omega
      · intro j hj i hi hji
        by_cases hik : i ≤ k
        · have hjk : j ≤ k := (hji.trans_le hik).le
          have hFq1 : F (q.1 i) = F (p.1 i) := congrArg F (by simp [q, hik])
          have hFq2 : F (q.1 j) = F (p.1 j) := congrArg F (by simp [q, hjk])
          rw [hFq1, hFq2]
          exact hp_orth j hjk i hik hji
        · have hieq : i = k + 1 := by omega
          have hjk : j ≤ k := by omega
          have hFq1 : F (q.1 i) = F m_next := congrArg F (by simp [q, hik])
          have hFq2 : F (q.1 j) = F (p.1 j) := congrArg F (by simp [q, hjk])
          rw [hFq1, hFq2, hieq]
          exact hm_orth j (Nat.lt_succ_of_le hjk)
      · intro i hi
        by_cases hik : i ≤ k
        · have hFq : F (q.1 i) = F (p.1 i) := congrArg F (by simp [q, hik])
          have hset : Ψ \ (q.2 i : Set (FilterFun d)) = Ψ \ (p.2 i : Set (FilterFun d)) := by
            simp [q, hik]
          rw [tsum_set_congr hset (fun ψ ↦ ‖convL2 (F (q.1 i)) ψ‖ ^ 2), hFq]
          exact hp_iv i hik
        · have hieq : i = k + 1 := by omega
          have hFq : F (q.1 i) = F m_next := congrArg F (by simp [q, hik])
          have hset : Ψ \ (q.2 i : Set (FilterFun d)) = Ψ \ (S_next : Set (FilterFun d)) := by
            simp [q, hik]
          rw [tsum_set_congr hset (fun ψ ↦ ‖convL2 (F (q.1 i)) ψ‖ ^ 2), hFq, hieq]
          exact hiv_next
      · intro i hi j hj hji
        by_cases hik : i ≤ k
        · have hjk : j ≤ k := (hji.trans_le hik).le
          have hFq : F (q.1 j) = F (p.1 j) := congrArg F (by simp [q, hjk])
          have hset : (q.2 i : Set (FilterFun d)) = (p.2 i : Set (FilterFun d)) := by
            simp [q, hik]
          rw [tsum_set_congr hset (fun ψ ↦ ‖convL2 (F (q.1 j)) ψ‖ ^ 2), hFq]
          exact hp_v i hik j hjk hji
        · have hieq : i = k + 1 := by omega
          have hjk : j ≤ k := by omega
          have hFq : F (q.1 j) = F (p.1 j) := congrArg F (by simp [q, hjk])
          have hset : (q.2 i : Set (FilterFun d)) = (S_next : Set (FilterFun d)) := by
            simp [q, hik]
          rw [tsum_set_congr hset (fun ψ ↦ ‖convL2 (F (q.1 j)) ψ‖ ^ 2), hFq, hieq]
          exact hv_next j (Nat.lt_succ_of_le hjk)
    let build : (k : ℕ) → { p : (ℕ → ℕ) × (ℕ → Finset (FilterFun d)) // P k p } :=
      Nat.rec ⟨h0.choose, h0.choose_spec⟩ fun k pk ↦ ⟨(step k pk).1, (step k pk).2.1⟩
    have hagree : ∀ k i : ℕ, i ≤ k →
        (build k).1.1 i = (build i).1.1 i ∧ (build k).1.2 i = (build i).1.2 i := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨rfl, rfl⟩
      | succ k ih =>
        intro i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact ⟨rfl, rfl⟩
        · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
          have hstep := (step k (build k)).2.2 i hik
          have hrew : (build (k + 1)).1 = (step k (build k)).1 := rfl
          rw [hrew, hstep.1, hstep.2]
          exact ih i hik
    let m : ℕ → ℕ := fun k ↦ (build k).1.1 k
    let Ψsub : ℕ → Set (FilterFun d) := fun k ↦ ((build k).1.2 k : Set (FilterFun d))
    refine ⟨Ψsub, m, (build 0).2.1, strictMono_nat_of_lt_succ fun k ↦ ?_,
      fun j k hjk ↦ ?_, fun k ↦ ⟨((build k).1.2 k).finite_toSet, ?_⟩,
      fun j k hne ↦ ?_, fun k ↦ ?_, fun k j hjk ↦ ?_⟩
    · dsimp only [m]
      rw [← (hagree (k + 1) k (Nat.le_succ k)).1]
      exact (build (k + 1)).2.2.1 k (Nat.lt_succ_self k)
    · have hFmj : F (m j) = F ((build k).1.1 j) := congrArg F (hagree k j hjk.le).1.symm
      change ‖⟪F ((build k).1.1 k), F (m j)⟫_ℂ‖ ≤ η k
      rw [hFmj]
      exact (build k).2.2.2.2.2.1 j hjk.le k le_rfl hjk
    · exact fun ψ hψ ↦ (build k).2.2.2.1 k le_rfl ψ hψ
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · have heq : Ψsub j = ((build k).1.2 j : Set (FilterFun d)) := by
          dsimp only [Ψsub]; rw [(hagree k j hjk.le).2]
        rw [heq]
        exact Finset.disjoint_coe.mpr ((build k).2.2.2.2.1 j hjk.le k le_rfl hne)
      · exact (hne rfl).elim
      · have heq : Ψsub k = ((build j).1.2 k : Set (FilterFun d)) := by
          dsimp only [Ψsub]; rw [(hagree j k hkj.le).2]
        rw [heq]
        exact Finset.disjoint_coe.mpr ((build j).2.2.2.2.1 j le_rfl k hkj.le hne)
    · exact (build k).2.2.2.2.2.2.1 k le_rfl
    · have hFmj : F (m j) = F ((build k).1.1 j) := congrArg F (hagree k j hjk.le).1.symm
      change ∑' ψ : ↥(((build k).1.2 k : Finset (FilterFun d)) : Set (FilterFun d)),
        ‖convL2 (F (m j)) ψ.1‖ ^ 2 ≤ η k
      rw [hFmj]
      exact (build k).2.2.2.2.2.2.2 k le_rfl j hjk.le hjk

/-! ### Positive Asymptotic Energy Floors (Corollary 2.6) -/

private lemma norm_pathPropagator_smul {d : ℕ} (c : ℂ) (p : ScatPath d) (f : L2Signal d) :
    ‖pathPropagator p (c • f)‖ = ‖c‖ * ‖pathPropagator p f‖ := by
  rcases p with _ | ⟨ψ, p⟩
  · simp [norm_smul]
  · have hstep : stepPropagator ψ (c • f) = ((‖c‖ : ℝ) : ℂ) • stepPropagator ψ f := by
      rw [stepPropagator_apply, stepPropagator_apply, convL2_smul, Lp.ext_iff]
      filter_upwards [coeFn_modulusL2 (c • convL2 f ψ), Lp.coeFn_smul c (convL2 f ψ),
        Lp.coeFn_smul ((‖c‖ : ℝ) : ℂ) (modulusL2 (convL2 f ψ)),
        coeFn_modulusL2 (convL2 f ψ)] with x hm1 hs1 hs2 hm2
      rw [hm1, hs1, Pi.smul_apply, smul_eq_mul, norm_mul, hs2, Pi.smul_apply, hm2, smul_eq_mul,
        ← Complex.ofReal_mul]
    have hnn : ∀ (r : ℝ) (_ : 0 ≤ r) (q : ScatPath d) (h : L2Signal d),
        pathPropagator q (((r : ℝ) : ℂ) • h) = ((r : ℝ) : ℂ) • pathPropagator q h := by
      intro r hr q
      induction q with
      | nil => intro h; simp
      | cons φ q ih =>
        intro h
        have hmod : stepPropagator φ (((r : ℝ) : ℂ) • h) =
            ((r : ℝ) : ℂ) • stepPropagator φ h := by
          rw [stepPropagator_apply, stepPropagator_apply, convL2_smul, Lp.ext_iff]
          filter_upwards [coeFn_modulusL2 (((r : ℝ) : ℂ) • convL2 h φ),
            Lp.coeFn_smul ((r : ℝ) : ℂ) (convL2 h φ),
            Lp.coeFn_smul ((r : ℝ) : ℂ) (modulusL2 (convL2 h φ)),
            coeFn_modulusL2 (convL2 h φ)] with x hm1 hs1 hs2 hm2
          rw [hm1, hs1, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr, hs2, Pi.smul_apply, hm2, smul_eq_mul, ← Complex.ofReal_mul]
        simp only [pathPropagator_cons, hmod, ih]
    rw [pathPropagator_cons, pathPropagator_cons, hstep, hnn ‖c‖ (norm_nonneg c) p,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c)]

private lemma energyRemainder_smul {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ) (c : ℂ)
    (f : L2Signal d) :
    energyRemainder Φ N (c • f) = ‖c‖ ^ 2 * energyRemainder Φ N f := by
  simp_rw [energyRemainder_def, norm_pathPropagator_smul, mul_pow, tsum_mul_left]

private lemma exists_subseq_gt_half_floor {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hδ : 0 < asympDilationFloor Ψ A) (u : L2Signal d) (hu : ‖u‖ = 1) :
    ∃ n : ℕ → ℕ, n 0 = 0 ∧ StrictMono n ∧
      ∀ k ≥ 1, asympDilationFloor Ψ A / 2 < energyRemainder Ψ k (dilateL2 (A (n k)) u) := by
  let S : Set ℝ := {x : ℝ | ∃ f : L2Signal d, ‖f‖ = 1 ∧ ∃ k : ℕ, 1 ≤ k ∧
    x = limsup (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) f)) atTop}
  have hbdd_below : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hf1, k, _, rfl⟩
    have hu_bdd : atTop.IsBoundedUnder (· ≤ ·)
        (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) f)) :=
      ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun m : ℕ ↦
        (energyRemainder_le_norm_sq χ Ψ (Set.subset_insert χ Ψ) k (dilateL2 (A m) f)).trans_eq
          (by rw [(dilateL2 (A m)).norm_map f, hf1, one_pow]))⟩
    exact le_limsup_of_frequently_le
      (Eventually.of_forall fun m ↦ energyRemainder_nonneg Ψ k _).frequently hu_bdd
  have hfreq : ∀ k ≥ 1, ∀ N : ℕ, ∃ m ≥ N,
      asympDilationFloor Ψ A / 2 < energyRemainder Ψ k (dilateL2 (A m) u) := by
    intro k hk N
    have hδ_le : asympDilationFloor Ψ A ≤
        limsup (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) u)) atTop := by
      rw [asympDilationFloor_def]
      exact csInf_le hbdd_below ⟨u, hu, k, hk, rfl⟩
    have hcob : atTop.IsCoboundedUnder (· ≤ ·)
        (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) u)) :=
      isCoboundedUnder_le_of_le atTop fun m ↦ energyRemainder_nonneg Ψ k _
    have hlt : asympDilationFloor Ψ A / 2 <
        limsup (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) u)) atTop := by linarith
    have hf := Filter.frequently_lt_of_lt_limsup hcob hlt
    exact Filter.frequently_atTop.mp hf N
  let stepN : ℕ → ℕ → ℕ := fun k prev ↦ (hfreq (k + 1) (Nat.le_add_left 1 k) (prev + 1)).choose
  let n : ℕ → ℕ := Nat.rec 0 stepN
  have hstep_mono : ∀ k, n k < n (k + 1) := fun k ↦
    (hfreq (k + 1) (Nat.le_add_left 1 k) (n k + 1)).choose_spec.1
  have hstep_gt : ∀ k ≥ 1,
      asympDilationFloor Ψ A / 2 < energyRemainder Ψ k (dilateL2 (A (n k)) u) := fun k hk ↦ by
    cases k with
    | zero => omega
    | succ k => exact (hfreq (k + 1) (Nat.le_add_left 1 k) (n k + 1)).choose_spec.2
  exact ⟨n, rfl, strictMono_nat_of_lt_succ hstep_mono, hstep_gt⟩

private lemma slow_approx_of_unit_and_init {d : ℕ} [NeZero d]
    (χ : FilterFun d) (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hA : Tendsto (fun m ↦ (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop)
    (hδ : 0 < asympDilationFloor Ψ A)
    (u₀ f0 : L2Signal d) (hf0 : f0 = 0 ∨ f0 = u₀) (hu₀ : u₀ ≠ 0) :
    ∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
      ∃ f : L2Signal d,
        ‖f‖ ^ 2 ≤ (2 * ‖u₀‖ ^ 2) * (1 + E 1) ∧
        ‖f - f0‖ ^ 2 ≤ (2 * ‖u₀‖ ^ 2) * E 1 ∧
        ∀ N ≥ 1, (‖u₀‖ ^ 2 / 8 * asympDilationFloor Ψ A) * E N ≤ energyRemainder Ψ N f := by
  have hu_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  let u : L2Signal d := ((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  obtain ⟨n, _, hn_strict, hn_gt⟩ := exists_subseq_gt_half_floor χ Ψ A hδ u hu_norm
  have hAn_tend :
      Tendsto (fun m ↦ (A (n m) : Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop :=
    hA.comp hn_strict.tendsto_atTop
  obtain ⟨hbdd, hsep⟩ := matrix_dilations_satisfy_slowPropagation χ Ψ (fun m ↦ A (n m))
    hAn_tend u₀ f0 hf0
  let F : ℕ → L2Signal d := fun m ↦ if m = 0 then f0 else dilateL2 (A (n m)) u₀
  have hCF_eq : sSup (Set.range fun m : ℕ ↦ ‖F m‖ ^ 2) = ‖u₀‖ ^ 2 := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_csSup hbdd ⟨1, by simp [F]⟩)
    rintro _ ⟨m, rfl⟩
    by_cases hm : m = 0
    · rcases hf0 with rfl | rfl <;> simp [F, hm]
    · simp [F, hm]
  let δ' : ℝ := ‖u₀‖ ^ 2 / 8 * asympDilationFloor Ψ A
  have hδ' : 0 < δ' := by positivity
  have hsep_full : ∀ η : ℕ → ℝ, (∀ k, 0 < η k) →
      ∃ (Ψsub : ℕ → Set (FilterFun d)) (m : ℕ → ℕ),
        m 0 = 0 ∧ StrictMono m ∧
        (∀ j k, j < k → ‖⟪F (m k), F (m j)⟫_ℂ‖ ≤ η k) ∧
        (∀ k, (Ψsub k).Finite ∧ Ψsub k ⊆ Ψ) ∧
        Pairwise (fun j k ↦ Disjoint (Ψsub j) (Ψsub k)) ∧
        (∀ k, ∑' ψ : ↥(Ψ \ Ψsub k), ‖convL2 (F (m k)) ψ.1‖ ^ 2 ≤ η k) ∧
        (∀ k j, j < k → ∑' ψ : ↥(Ψsub k), ‖convL2 (F (m j)) ψ.1‖ ^ 2 ≤ η k) ∧
        ∀ k ≥ 1, 4 * δ' ≤ energyRemainder Ψ k (F (m k)) := fun η hη ↦ by
    obtain ⟨Ψsub, m, hm0, hm_strict, h1, h2, h3, h4, h5⟩ := hsep η hη
    refine ⟨Ψsub, m, hm0, hm_strict, h1, h2, h3, h4, h5, fun k hk ↦ ?_⟩
    have hm_ge_k : k ≤ m k := hm_strict.id_le k
    have hm_ne : m k ≠ 0 := by omega
    have hu_eq : dilateL2 (A (n (m k))) u = ((‖u₀‖⁻¹ : ℝ) : ℂ) • dilateL2 (A (n (m k))) u₀ :=
      map_smul (dilateL2 (A (n (m k)))) _ _
    have hW_u := (hn_gt (m k) (hk.trans hm_ge_k)).le.trans
      (antitone_energyRemainder χ Ψ (dilateL2 (A (n (m k))) u) hm_ge_k)
    dsimp only at hW_u
    rw [hu_eq, energyRemainder_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_pow] at hW_u
    have hW_u₀ : ‖u₀‖ ^ 2 * (asympDilationFloor Ψ A / 2) ≤
        energyRemainder Ψ k (dilateL2 (A (n (m k))) u₀) := by
      have hmul := mul_le_mul_of_nonneg_left hW_u (sq_nonneg ‖u₀‖)
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hu_pos.ne'), one_mul] at hmul
    have h4eq : 4 * δ' = ‖u₀‖ ^ 2 * (asympDilationFloor Ψ A / 2) := by dsimp only [δ']; ring
    simpa [F, hm_ne, h4eq] using hW_u₀
  intro E hE
  obtain ⟨f, hf1, hf2, hf3⟩ := arbitrarily_slow_energyRemainder χ Ψ F hbdd δ' hδ' hsep_full E hE
  rw [hCF_eq] at hf1 hf2
  exact ⟨f, hf1, by simpa [F] using hf2, hf3⟩

/-- Arbitrarily slow energy propagation and residual genericity whenever the asymptotic dilation
energy floor $\delta = \inf_{\|f\|_2=1} \inf_{k \ge 1} \limsup_{m \to \infty} W_k(D_{A_m}^2 f)$
is positive (Corollary 2.6). -/
theorem arbitrarily_slow_of_asympDilationFloor_pos {d : ℕ} [NeZero d]
    (χ : FilterFun d) (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hA : Tendsto (fun m ↦ (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop)
    (hδ : 0 < asympDilationFloor Ψ A) :
    (∀ g : L2Signal d, ∃ Cg > 0, ∃ δg > 0,
      (g ≠ 0 → δg = ‖g‖ ^ 2 / 8 * asympDilationFloor Ψ A) ∧
      ∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
        ∃ f : L2Signal d,
          ‖f‖ ^ 2 ≤ Cg * (1 + E 1) ∧
          ‖f - g‖ ^ 2 ≤ Cg * E 1 ∧
          ∀ N ≥ 1, δg * E N ≤ energyRemainder Ψ N f) ∧
    (∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
      (∃ M : ℕ → Set (L2Signal d),
        (∀ p : ℕ, IsClosed (M p) ∧ IsNowhereDense (M p)) ∧
        decayRateSet Ψ E = ⋃ p : ℕ, M p) ∧
      Dense ((decayRateSet Ψ E)ᶜ)) := by
  have hlocal : ∀ g : L2Signal d, ∃ Cg > 0, ∃ δg > 0,
      (g ≠ 0 → δg = ‖g‖ ^ 2 / 8 * asympDilationFloor Ψ A) ∧
      ∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
        ∃ f : L2Signal d,
          ‖f‖ ^ 2 ≤ Cg * (1 + E 1) ∧
          ‖f - g‖ ^ 2 ≤ Cg * E 1 ∧
          ∀ N ≥ 1, δg * E N ≤ energyRemainder Ψ N f := by
    intro g
    by_cases hg : g = 0
    · subst hg
      obtain ⟨h, hh⟩ := exists_unit_l2Signal (d := d)
      have hh_ne : h ≠ 0 := by intro h0; rw [h0, norm_zero] at hh; linarith
      refine ⟨2, zero_lt_two, asympDilationFloor Ψ A / 8, by positivity,
        fun hne ↦ (hne rfl).elim, fun E hE ↦ ?_⟩
      obtain ⟨f, hf1, hf2, hf3⟩ := slow_approx_of_unit_and_init χ Ψ A hA hδ h 0
        (Or.inl rfl) hh_ne E hE
      rw [hh, one_pow] at hf1 hf2 hf3
      rw [mul_one] at hf1 hf2
      exact ⟨f, hf1, hf2, fun N hN ↦ by have := hf3 N hN; linarith⟩
    · refine ⟨2 * ‖g‖ ^ 2, by positivity, ‖g‖ ^ 2 / 8 * asympDilationFloor Ψ A,
        by positivity, fun _ ↦ rfl,
        slow_approx_of_unit_and_init χ Ψ A hA hδ g g (Or.inr rfl) hg⟩
  refine ⟨hlocal, fun E hE ↦ dense_not_mem_decayRateSet χ Ψ E hE fun g ↦ ?_⟩
  obtain ⟨Cg, hCg, δg, hδg, _, hgen⟩ := hlocal g
  refine ⟨Cg, hCg, δg, hδg, fun E' hE' _ ↦ ?_⟩
  obtain ⟨f, _, hf_dist, hf_rem⟩ := hgen E' hE'
  exact ⟨f, hf_dist, hf_rem⟩

/-! ### Sufficient Dilation-Invariance Criteria (Theorem 2.7, Corollary 2.8) -/

private lemma hasSum_pathPropagator_of_parsevalFrame {d : ℕ} (Φ : Set (FilterFun d))
    (hΦ : IsSemiDiscreteParsevalFrame Φ) (k : ℕ) (f : L2Signal d) :
    HasSum (fun p : pathSet Φ k ↦ ‖pathPropagator p.1 f‖ ^ 2) (‖f‖ ^ 2) := by
  induction k generalizing f with
  | zero =>
    have hsub : Subsingleton (pathSet Φ 0) := ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ Subtype.ext <| by
      rw [pathSet_zero, mem_singleton_iff] at hp hq; exact hp.trans hq.symm⟩
    have hsingle := hasSum_single (⟨[], by simp⟩ : pathSet Φ 0)
      (f := fun p : pathSet Φ 0 ↦ ‖pathPropagator p.1 f‖ ^ 2)
      fun x hx ↦ False.elim (hx (hsub.elim x _))
    simpa using hsingle
  | succ k ih =>
    have hframe := (isSemiDiscreteParsevalFrame_iff.mp hΦ).2 f
    have hinner_has : ∀ ψ : Φ, HasSum
        (fun q : pathSet Φ k ↦ ‖pathPropagator ((pathSetSuccEquiv Φ k).symm (ψ, q)).1 f‖ ^ 2)
        (‖convL2 f ψ.1‖ ^ 2) := fun ψ ↦ by
      have heq : (fun q : pathSet Φ k ↦
          ‖pathPropagator ((pathSetSuccEquiv Φ k).symm (ψ, q)).1 f‖ ^ 2) =
          fun q : pathSet Φ k ↦ ‖pathPropagator q.1 (stepPropagator ψ.1 f)‖ ^ 2 := by
        ext q; rw [pathSetSuccEquiv_symm_val, pathPropagator_cons]
      rw [heq, ← norm_modulusL2 (convL2 f ψ.1), ← stepPropagator_apply]
      exact ih (stepPropagator ψ.1 f)
    have houter : Summable (fun ψ : Φ ↦ ∑' q : pathSet Φ k,
        ‖pathPropagator ((pathSetSuccEquiv Φ k).symm (ψ, q)).1 f‖ ^ 2) :=
      hframe.summable.congr fun ψ ↦ (hinner_has ψ).tsum_eq.symm
    have hhas := hasSum_equiv_prod_nonneg (pathSetSuccEquiv Φ k).symm
      (g := fun p : pathSet Φ (k + 1) ↦ ‖pathPropagator p.1 f‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (fun ψ ↦ (hinner_has ψ).summable) houter
    have hts : ∀ ψ : Φ, (∑' q : pathSet Φ k,
        ‖pathPropagator ((pathSetSuccEquiv Φ k).symm (ψ, q)).1 f‖ ^ 2) =
        ‖convL2 f ψ.1‖ ^ 2 := fun ψ ↦ (hinner_has ψ).tsum_eq
    have hsum_eq : (∑' ψ : Φ, ∑' q : pathSet Φ k,
        ‖pathPropagator ((pathSetSuccEquiv Φ k).symm (ψ, q)).1 f‖ ^ 2) = ‖f‖ ^ 2 := by
      simp_rw [hts]
      exact hframe.tsum_eq
    rwa [hsum_eq] at hhas

private lemma tendsto_convL2_dilateL2_window_zero {d : ℕ} [NeZero d]
    (χ : FilterFun d) (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hA : Tendsto (fun m ↦ (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop)
    (f : L2Signal d) :
    Tendsto (fun m : ℕ ↦ ‖convL2 (dilateL2 (A m) f) χ‖ ^ 2) atTop (𝓝 0) := by
  have hrewrite : ∀ m : ℕ, ‖convL2 (dilateL2 (A m) f) χ‖ ^ 2 =
      ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
        ‖𝓕 (⇑(dilateFilter1 (A m)⁻¹ χ).1) ξ‖ ^ 2 := fun m ↦ by
    rw [convL2_dilateL2_aux, LinearIsometryEquiv.norm_map, norm_convL2_sq]
  simp_rw [hrewrite]
  rw [← integral_zero (μ := (volume : Measure (Eucl d))) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2)
    (fun m ↦ (integrable_fourier_sq_mul_filter_sq f _).aestronglyMeasurable)
    (integrable_norm_sq_l2Signal (𝓕 f)) (fun m ↦ Eventually.of_forall fun ξ ↦ ?_) ?_
  · have h1 : ‖𝓕 (⇑(dilateFilter1 (A m)⁻¹ χ).1) ξ‖ ^ 2 ≤ 1 := by
      rw [fourier_dilateFilter1]
      have hle := norm_fourier_window_le_one χ Ψ
        ((transposeGL (A m)⁻¹⁻¹ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)
      simpa using pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) h1
  · have hae_ne : ∀ᵐ ξ : Eucl d ∂volume, ξ ≠ 0 := by
      rw [ae_iff]
      simp only [not_ne_iff, Set.ofPred_eq_eq_singleton]
      exact volume_singleton_eucl_zero (0 : Eucl d)
    filter_upwards [hae_ne] with ξ hξ
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hnorm_tend : Tendsto (fun m : ℕ ↦
        dist ((transposeGL (A m) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ) 0)
        atTop atTop := by
      simp_rw [dist_zero_right]
      exact tendsto_atTop_mono (fun m ↦ minSingularValue_mul_norm_le_transpose (A m) ξ)
        (hA.atTop_mul_const hξ_pos)
    have hcocomp := tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : Eucl d) hnorm_tend
    have hf_tend := ((continuous_norm.pow 2).tendsto' (0 : ℂ) 0 (by simp)).comp
      ((tendsto_fourier_filter_cocompact χ).comp hcocomp)
    have hcongr : (fun m : ℕ ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
        ‖𝓕 (⇑(dilateFilter1 (A m)⁻¹ χ).1) ξ‖ ^ 2) =
        fun m : ℕ ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
          ‖𝓕 (⇑χ.1) ((transposeGL (A m) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ)‖ ^ 2 := by
      ext m; rw [fourier_dilateFilter1, inv_inv]
    rw [hcongr]
    simpa using hf_tend.const_mul (‖(𝓕 f : L2Signal d) ξ‖ ^ 2)

private lemma dilation_sub_le {d : ℕ} (Ψ : Set (FilterFun d))
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hΨ_mono : ∀ m ≥ 1, dilateFilter1 (A m)⁻¹ '' Ψ ⊆ dilateFilter1 (A (m + 1))⁻¹ '' Ψ)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm12 : m₁ ≤ m₂) :
    dilateFilter1 (A m₁)⁻¹ '' Ψ ⊆ dilateFilter1 (A m₂)⁻¹ '' Ψ := by
  induction hm12 with
  | refl => exact Subset.rfl
  | @step k hk ih => exact ih.trans (hΨ_mono k (hm₁.trans hk))

private lemma hasSum_dilateFilter1_image {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d) :
    HasSum (fun ψ : (dilateFilter1 A⁻¹ '' Ψ : Set (FilterFun d)) ↦ ‖convL2 f ψ.1‖ ^ 2)
      (‖f‖ ^ 2 - ‖convL2 (dilateL2 A f) χ‖ ^ 2) := by
  let Ψm : Set (FilterFun d) := dilateFilter1 A⁻¹ '' Ψ
  let e : Ψ ≃ Ψm :=
    ⟨fun ψ ↦ ⟨dilateFilter1 A⁻¹ ψ.1, mem_image_of_mem _ ψ.2⟩,
     fun φ ↦ ⟨dilateFilter1 A φ.1, by
       obtain ⟨ψ, hψ, hφ⟩ := φ.2
       rw [← hφ, ← dilateFilter1_mul, inv_mul_cancel, dilateFilter1_one]; exact hψ⟩,
     fun ψ ↦ Subtype.ext (by simp [← dilateFilter1_mul]),
     fun φ ↦ Subtype.ext (by simp [← dilateFilter1_mul])⟩
  have hbank := IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) (dilateL2 A f)
  rw [LinearIsometryEquiv.norm_map] at hbank
  have hcongr : (fun ψ : Ψ ↦ ‖convL2 (dilateL2 A f) ψ.1‖ ^ 2) =
      fun ψ : Ψ ↦ ‖convL2 f (e ψ).1‖ ^ 2 := by
    refine funext fun ψ ↦ ?_
    change ‖convL2 (dilateL2 A f) ψ.1‖ ^ 2 = ‖convL2 f (dilateFilter1 A⁻¹ ψ.1)‖ ^ 2
    rw [convL2_dilateL2_aux, LinearIsometryEquiv.norm_map]
  rw [hcongr] at hbank
  exact (e.hasSum_iff (f := fun φ : Ψm ↦ ‖convL2 f φ.1‖ ^ 2)).mp hbank

private lemma isSemiDiscreteParsevalFrame_dilation_iUnion {d : ℕ} [NeZero d]
    (χ : FilterFun d) (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hA : Tendsto (fun m ↦ (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop)
    (hΨ_mono : ∀ m ≥ 1, dilateFilter1 (A m)⁻¹ '' Ψ ⊆ dilateFilter1 (A (m + 1))⁻¹ '' Ψ) :
    IsSemiDiscreteParsevalFrame (⋃ m ∈ Set.Ici 1, dilateFilter1 (A m)⁻¹ '' Ψ) := by
  classical
  let Ψm : ℕ → Set (FilterFun d) := fun m ↦ dilateFilter1 (A m)⁻¹ '' Ψ
  let Ψinf : Set (FilterFun d) := ⋃ m ∈ Set.Ici 1, Ψm m
  have hΨm_sub : ∀ m ≥ 1, Ψm m ⊆ Ψinf := fun m hm ↦ Set.subset_biUnion_of_mem (x := m) hm
  have hΨinf_cnt : Ψinf.Countable :=
    (Set.to_countable (Set.Ici (1 : ℕ))).biUnion fun m _ ↦
      (IsScatteringFilterBank.countable_filters (χ := χ)).image _
  refine isSemiDiscreteParsevalFrame_iff.mpr ⟨hΨinf_cnt, fun f ↦ ?_⟩
  have hfin_le : ∀ s : Finset Ψinf, ∑ ψ ∈ s, ‖convL2 f ψ.1‖ ^ 2 ≤ ‖f‖ ^ 2 := fun s ↦ by
    let pick : Ψinf → ℕ := fun ψ ↦ (Set.mem_iUnion₂.mp ψ.2).choose
    have hpick_ge : ∀ ψ : Ψinf, 1 ≤ pick ψ := fun ψ ↦ (Set.mem_iUnion₂.mp ψ.2).choose_spec.1
    have hpick_mem : ∀ ψ : Ψinf, ψ.1 ∈ Ψm (pick ψ) :=
      fun ψ ↦ (Set.mem_iUnion₂.mp ψ.2).choose_spec.2
    let M := max 1 (s.sup pick)
    have hs_sub : ∀ ψ ∈ s, ψ.1 ∈ Ψm M := fun ψ hψ ↦
      dilation_sub_le Ψ A hΨ_mono (hpick_ge ψ)
        ((Finset.le_sup hψ).trans (le_max_right 1 _)) (hpick_mem ψ)
    let emb : s ↪ Ψm M := ⟨fun ψ ↦ ⟨ψ.1.1, hs_sub ψ.1 ψ.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Ψm M → FilterFun d) h))⟩
    have heq : ∑ ψ ∈ s, ‖convL2 f ψ.1‖ ^ 2 = ∑ ψ ∈ s.attach.map emb, ‖convL2 f ψ.1‖ ^ 2 := by
      rw [Finset.sum_map]
      exact (Finset.sum_attach s fun ψ ↦ ‖convL2 f ψ.1‖ ^ 2).symm
    rw [heq]
    have hsumM := hasSum_dilateFilter1_image χ Ψ (A M) f
    calc ∑ ψ ∈ s.attach.map emb, ‖convL2 f ψ.1‖ ^ 2
        ≤ ∑' ψ : Ψm M, ‖convL2 f ψ.1‖ ^ 2 := hsumM.summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ = ‖f‖ ^ 2 - ‖convL2 (dilateL2 (A M) f) χ‖ ^ 2 := hsumM.tsum_eq
      _ ≤ ‖f‖ ^ 2 := by linarith [sq_nonneg ‖convL2 (dilateL2 (A M) f) χ‖]
  have hsumm : Summable (fun ψ : Ψinf ↦ ‖convL2 f ψ.1‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  have hts_le : (∑' ψ : Ψinf, ‖convL2 f ψ.1‖ ^ 2) ≤ ‖f‖ ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  have hts_ge : ‖f‖ ^ 2 ≤ ∑' ψ : Ψinf, ‖convL2 f ψ.1‖ ^ 2 := by
    have hm_le : ∀ m ≥ 1,
        ‖f‖ ^ 2 - ‖convL2 (dilateL2 (A m) f) χ‖ ^ 2 ≤ ∑' ψ : Ψinf, ‖convL2 f ψ.1‖ ^ 2 :=
      fun m hm ↦ by
        rw [← (hasSum_dilateFilter1_image χ Ψ (A m) f).tsum_eq]
        exact (hasSum_dilateFilter1_image χ Ψ (A m) f).summable.tsum_le_tsum_of_inj
          (Set.inclusion (hΨm_sub m hm)) (Set.inclusion_injective (hΨm_sub m hm))
          (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hsumm
    have htend : Tendsto (fun m : ℕ ↦ ‖f‖ ^ 2 - ‖convL2 (dilateL2 (A m) f) χ‖ ^ 2)
        atTop (𝓝 (‖f‖ ^ 2)) := by
      simpa using (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub
        (tendsto_convL2_dilateL2_window_zero χ Ψ A hA f)
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hm_le⟩)
  rw [← le_antisymm hts_le hts_ge]
  exact hsumm.hasSum

private lemma tendsto_energyRemainder_dilation_sub {d : ℕ}
    (Ψ : Set (FilterFun d)) (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hΨ_mono : ∀ m ≥ 1, dilateFilter1 (A m)⁻¹ '' Ψ ⊆ dilateFilter1 (A (m + 1))⁻¹ '' Ψ)
    (hframe : IsSemiDiscreteParsevalFrame (⋃ m ∈ Set.Ici 1, dilateFilter1 (A m)⁻¹ '' Ψ))
    (f : L2Signal d) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) f)) atTop (𝓝 (‖f‖ ^ 2)) := by
  classical
  let Ψm : ℕ → Set (FilterFun d) := fun m ↦ dilateFilter1 (A m)⁻¹ '' Ψ
  let Ψinf : Set (FilterFun d) := ⋃ m ∈ Set.Ici 1, Ψm m
  have hΨm_sub : ∀ m ≥ 1, Ψm m ⊆ Ψinf := fun m hm ↦ Set.subset_biUnion_of_mem (x := m) hm
  have hfull := hasSum_pathPropagator_of_parsevalFrame Ψinf hframe k f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P₀, hP₀⟩ := (hfull.eventually (Ioi_mem_nhds (sub_lt_self (‖f‖ ^ 2) hε))).exists
  let F₀ : Finset (FilterFun d) := P₀.biUnion fun p ↦ p.1.toFinset
  have hF₀_mem : ∀ ψ ∈ F₀, ψ ∈ Ψinf := fun ψ hψ ↦ by
    obtain ⟨p, _, hpψ⟩ := Finset.mem_biUnion.mp hψ
    exact (mem_pathSet_iff.mp p.2).2 ψ (List.mem_toFinset.mp hpψ)
  let pick : FilterFun d → ℕ := fun ψ ↦
    if h : ψ ∈ Ψinf then (Set.mem_iUnion₂.mp h).choose else 1
  let M := max 1 (F₀.sup pick)
  have hM_ge : 1 ≤ M := le_max_left 1 _
  refine ⟨M, fun m hm ↦ ?_⟩
  have hm_ge : 1 ≤ m := hM_ge.trans hm
  have hP₀_sub : ∀ p ∈ P₀, p.1 ∈ pathSet (Ψm m) k := fun p hp ↦ by
    refine mem_pathSet_iff.mpr ⟨(mem_pathSet_iff.mp p.2).1, fun ψ hψ ↦ ?_⟩
    have hψF : ψ ∈ F₀ := Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hψ⟩
    have hψ_inf := hF₀_mem ψ hψF
    have hpick_mem : ψ ∈ Ψm (pick ψ) := by
      simpa [pick, hψ_inf] using (Set.mem_iUnion₂.mp hψ_inf).choose_spec.2
    have hpick_ge : 1 ≤ pick ψ := by
      simpa [pick, hψ_inf] using (Set.mem_iUnion₂.mp hψ_inf).choose_spec.1
    have hpick_le : pick ψ ≤ m := (Finset.le_sup hψF).trans ((le_max_right 1 _).trans hm)
    exact dilation_sub_le Ψ A hΨ_mono hpick_ge hpick_le hpick_mem
  have hsub_path : pathSet (Ψm m) k ⊆ pathSet Ψinf k := fun p hp ↦
    mem_pathSet_iff.mpr ⟨(mem_pathSet_iff.mp hp).1,
      fun ψ hψ ↦ hΨm_sub m hm_ge ((mem_pathSet_iff.mp hp).2 ψ hψ)⟩
  have hinj_inf : Function.Injective (Set.inclusion hsub_path) :=
    Set.inclusion_injective hsub_path
  have hsumm_m : Summable (fun p : pathSet (Ψm m) k ↦ ‖pathPropagator p.1 f‖ ^ 2) :=
    (hfull.summable.comp_injective hinj_inf).congr fun _ ↦ rfl
  have hle_top : energyRemainder (Ψm m) k f ≤ ‖f‖ ^ 2 := by
    rw [energyRemainder_def, ← hfull.tsum_eq]
    exact hsumm_m.tsum_le_tsum_of_inj (Set.inclusion hsub_path) hinj_inf
      (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hfull.summable
  let emb : P₀ ↪ pathSet (Ψm m) k := ⟨fun p ↦ ⟨p.1.1, hP₀_sub p.1 p.2⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : pathSet (Ψm m) k → ScatPath d) h))⟩
  have heq_sum : ∑ p ∈ P₀, ‖pathPropagator p.1 f‖ ^ 2 =
      ∑ p ∈ P₀.attach.map emb, ‖pathPropagator p.1 f‖ ^ 2 := by
    rw [Finset.sum_map]
    exact (Finset.sum_attach P₀ fun p ↦ ‖pathPropagator p.1 f‖ ^ 2).symm
  have hge_low : ‖f‖ ^ 2 - ε < energyRemainder (Ψm m) k f := by
    rw [energyRemainder_def]
    calc ‖f‖ ^ 2 - ε
        < ∑ p ∈ P₀, ‖pathPropagator p.1 f‖ ^ 2 := hP₀
      _ = ∑ p ∈ P₀.attach.map emb, ‖pathPropagator p.1 f‖ ^ 2 := heq_sum
      _ ≤ ∑' p : pathSet (Ψm m) k, ‖pathPropagator p.1 f‖ ^ 2 :=
          hsumm_m.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hrem_eq : energyRemainder Ψ k (dilateL2 (A m) f) = energyRemainder (Ψm m) k f :=
    energyRemainder_dilateL2 Ψ k (A m) f
  rw [hrem_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Sufficient dilation-invariance criterion for arbitrarily slow energy propagation: if
$\sigma_{\min}(A_m) \to \infty$ and $\Psi_m := D_{A_m^{-1}}^1 \Psi$ is nondecreasing for $m \ge 1$,
then $\Psi_\infty := \bigcup_{m \ge 1} \Psi_m$ is a semi-discrete Parseval frame,
$\lim_{m \to \infty} W_k[\Psi](D_{A_m}^2 f) = \|f\|_2^2$ for all $f$ and $k$,
$\delta = 1$, and Corollary 2.6 applies with $\delta = 1$ (Theorem 2.7). -/
theorem slow_propagation_of_dilation_sub {d : ℕ} [NeZero d]
    (χ : FilterFun d) (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hA : Tendsto (fun m ↦ (A m : Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop)
    (hΨ_mono : ∀ m ≥ 1, dilateFilter1 (A m)⁻¹ '' Ψ ⊆ dilateFilter1 (A (m + 1))⁻¹ '' Ψ) :
    let Ψm : ℕ → Set (FilterFun d) := fun m ↦ dilateFilter1 (A m)⁻¹ '' Ψ
    let Ψinf : Set (FilterFun d) := ⋃ m ∈ Set.Ici 1, Ψm m
    IsSemiDiscreteParsevalFrame Ψinf ∧
      (∀ (f : L2Signal d) (k : ℕ),
        Tendsto (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) f)) atTop (𝓝 (‖f‖ ^ 2))) ∧
      asympDilationFloor Ψ A = 1 ∧
      (∀ g : L2Signal d, ∃ Cg > 0, ∃ δg > 0,
        (g ≠ 0 → δg = ‖g‖ ^ 2 / 8) ∧
        ∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
          ∃ f : L2Signal d,
            ‖f‖ ^ 2 ≤ Cg * (1 + E 1) ∧
            ‖f - g‖ ^ 2 ≤ Cg * E 1 ∧
            ∀ N ≥ 1, δg * E N ≤ energyRemainder Ψ N f) ∧
      (∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
        (∃ M : ℕ → Set (L2Signal d),
          (∀ p : ℕ, IsClosed (M p) ∧ IsNowhereDense (M p)) ∧
          decayRateSet Ψ E = ⋃ p : ℕ, M p) ∧
        Dense ((decayRateSet Ψ E)ᶜ)) := by
  dsimp only
  have hframe := isSemiDiscreteParsevalFrame_dilation_iUnion χ Ψ A hA hΨ_mono
  have htend_rem : ∀ (f : L2Signal d) (k : ℕ),
      Tendsto (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) f)) atTop (𝓝 (‖f‖ ^ 2)) :=
    fun f k ↦ tendsto_energyRemainder_dilation_sub Ψ A hΨ_mono hframe f k
  have hfloor : asympDilationFloor Ψ A = 1 := by
    let S : Set ℝ := {x : ℝ | ∃ f : L2Signal d, ‖f‖ = 1 ∧ ∃ k : ℕ, 1 ≤ k ∧
      x = limsup (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) f)) atTop}
    have hS_eq : S = {1} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨f, hf1, k, _, rfl⟩
        rw [(htend_rem f k).limsup_eq, hf1, one_pow]
      · rintro rfl
        obtain ⟨u, hu⟩ := exists_unit_l2Signal (d := d)
        exact ⟨u, hu, 1, le_rfl, by rw [(htend_rem u 1).limsup_eq, hu, one_pow]⟩
    rw [asympDilationFloor_def]
    change sInf S = 1
    rw [hS_eq, csInf_singleton]
  have hδ_pos : 0 < asympDilationFloor Ψ A := by rw [hfloor]; norm_num
  obtain ⟨hcor1, hcor2⟩ := arbitrarily_slow_of_asympDilationFloor_pos χ Ψ A hA hδ_pos
  refine ⟨hframe, htend_rem, hfloor, fun g ↦ ?_, hcor2⟩
  obtain ⟨Cg, hCg, δg, hδg, hδg_eq, hgen⟩ := hcor1 g
  exact ⟨Cg, hCg, δg, hδg, fun hg ↦ by simpa [hfloor] using hδg_eq hg, hgen⟩

/-- Specialization of Theorem 2.7 to matrix powers $(A^m)_{m \ge 1}$ of a single expansive
invertible matrix $A \in \mathrm{GL}_d(\mathbb{R})$ with $\sigma_{\min}(A) > 1$
(Corollary 2.8). -/
theorem slow_propagation_single_expansive {d : ℕ} [NeZero d]
    (χ : FilterFun d) (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hA : 1 < (A : Matrix (Fin d) (Fin d) ℝ).minSingularValue)
    (hΨ_mono : ∀ m ≥ 1,
      dilateFilter1 (A ^ m)⁻¹ '' Ψ ⊆ dilateFilter1 (A ^ (m + 1))⁻¹ '' Ψ) :
    let Ψm : ℕ → Set (FilterFun d) := fun m ↦ dilateFilter1 (A ^ m)⁻¹ '' Ψ
    let Ψinf : Set (FilterFun d) := ⋃ m ∈ Set.Ici 1, Ψm m
    IsSemiDiscreteParsevalFrame Ψinf ∧
      (∀ (f : L2Signal d) (k : ℕ),
        Tendsto (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A ^ m) f)) atTop (𝓝 (‖f‖ ^ 2))) ∧
      asympDilationFloor Ψ (fun m ↦ A ^ m) = 1 ∧
      (∀ g : L2Signal d, ∃ Cg > 0, ∃ δg > 0,
        (g ≠ 0 → δg = ‖g‖ ^ 2 / 8) ∧
        ∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
          ∃ f : L2Signal d,
            ‖f‖ ^ 2 ≤ Cg * (1 + E 1) ∧
            ‖f - g‖ ^ 2 ≤ Cg * E 1 ∧
            ∀ N ≥ 1, δg * E N ≤ energyRemainder Ψ N f) ∧
      (∀ E : ℕ → ℝ, IsPosAntitoneNullSeq E →
        (∃ M : ℕ → Set (L2Signal d),
          (∀ p : ℕ, IsClosed (M p) ∧ IsNowhereDense (M p)) ∧
          decayRateSet Ψ E = ⋃ p : ℕ, M p) ∧
        Dense ((decayRateSet Ψ E)ᶜ)) := by
  have hpow_ge : ∀ m : ℕ, 1 ≤ m →
      (A : Matrix (Fin d) (Fin d) ℝ).minSingularValue ^ m ≤
        ((A ^ m : Matrix.GeneralLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).minSingularValue := by
    intro m hm
    have hnorm_pow : ∀ k : ℕ, 1 ≤ k →
        ‖((A⁻¹ ^ k : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ ≤
          ‖((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [pow_succ, Units.val_mul, pow_succ]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hinv_gp : (A ^ m)⁻¹ = A⁻¹ ^ m := (inv_pow A m).symm
    have hinv_real :
        ‖((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖⁻¹ ^ m =
          (‖((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ)‖ ^ m)⁻¹ :=
      inv_pow _ m
    rw [minSingularValue_eq_inv_opNorm_inv (A ^ m), minSingularValue_eq_inv_opNorm_inv A,
      hinv_gp, hinv_real]
    exact inv_anti₀ (gl_opNorm_pos (A⁻¹ ^ m)) (hnorm_pow m hm)
  have hAm_tend : Tendsto (fun m : ℕ ↦ ((A ^ m : Matrix.GeneralLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ).minSingularValue) atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, hpow_ge⟩)
      (tendsto_pow_atTop_atTop_of_one_lt hA)
  exact slow_propagation_of_dilation_sub χ Ψ (fun m ↦ A ^ m) hAm_tend hΨ_mono

end Papers.arxiv_2406_05121

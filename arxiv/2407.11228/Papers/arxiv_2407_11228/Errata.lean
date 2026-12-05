module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v2, https://arxiv.org/abs/2407.11228v2,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11228.EntropyEstimates
public import Papers.arxiv_2407_11228.FixedPoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unit-Interval Counterexamples for Compiled Statement Discrepancies

Formalizes genuine-carrier counterexamples on `unitIntervalOpens = (0, 1) ⊂ ℝ` (a nonempty, open,
bounded, connected Lipschitz domain satisfying all standing assumptions of Crossley, Pietschmann,
and Schmidtchen, `arXiv:2407.11228`) for the three discrepancies documented in
`README.md#formalization-notes`.

## Main declarations
* Domain: `unitIntervalOpens`, `coe_unitIntervalOpens`, `isBounded_unitIntervalOpens`,
  `isFiniteMeasure_unitIntervalOpens`, `isLipschitzDomain_unitIntervalOpens`.
* Discontinuity of $S_2$ in $L^\infty(0, 1)$: `errataS2Seq`, `errataS2Seq_apply_ae`,
  `tendsto_errataS2Seq`, `memLp_top_operatorS2_zero`, `sigmoid_one_sub_half_pos`,
  `eLpNorm_top_operatorS2_errataS2Seq_ge`, `not_tendsto_eLpNorm_top_operatorS2_errataS2Seq`,
  `operatorS2Top`, `not_continuousAt_operatorS2Top_zero`.
* Initial clamping: `errataInitU`, `errataInitM`, `inAdmissibleBox_errataInit`,
  `not_inAdmissibleBox_unclamped_u_regularizeInitialM`.
* Conditional $\nabla m$ exponent: `errataGradM0`, `errataGradU0`, `errataGradU0_apply_ae`,
  `inAdmissibleBox_errataGradInit`, `errataGradM0_bounds_ae`,
  `exists_implicitEulerSeq_errataGradInit`, `gradient_uSeq_one_ne_zero_of_errataGradInit`,
  `norm_gradient_mSeq_one_sq_ge_of_errataGradInit`,
  `not_conditional_grad_m_tau_sq_of_errataGradInit`,
  `exists_counterexample_conditional_grad_m_tau_sq`.

## Source correspondence
* `arxiv-update.tex` (`arXiv:2407.11228`):
  * `\label{lem:s2}` (`arxiv-update.tex:224, 282-283`): `errataS2Seq`, `tendsto_errataS2Seq`,
    `eLpNorm_top_operatorS2_errataS2Seq_ge`, `not_tendsto_eLpNorm_top_operatorS2_errataS2Seq`,
    `operatorS2Top`, `not_continuousAt_operatorS2Top_zero`.
  * Initial clamping (`arxiv-update.tex:203-206`, `\label{thm:fixed-point}`): `errataInitU`,
    `errataInitM`, `inAdmissibleBox_errataInit`,
    `not_inAdmissibleBox_unclamped_u_regularizeInitialM`.
  * `\label{lem:conditional-grad-m}`, `\label{eq:normm_nl}` (`arxiv-update.tex:508-520`):
    `errataGradM0`, `errataGradU0`, `exists_implicitEulerSeq_errataGradInit`,
    `gradient_uSeq_one_ne_zero_of_errataGradInit`, `norm_gradient_mSeq_one_sq_ge_of_errataGradInit`,
    `not_conditional_grad_m_tau_sq_of_errataGradInit`,
    `exists_counterexample_conditional_grad_m_tau_sq`.

## Formalization notes
Collects the unit-interval counterexamples accompanying the repaired statements in `Defs.lean`,
`NonlinearStep.lean`, `FixedPoint.lean`, and `EntropyEstimates.lean` (see
`README.md#formalization-notes`).
-/

public section
noncomputable section
open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

/-! ### 0. Unit-Interval Lipschitz Domain Verification -/
/-- The open unit interval `(0, 1) ⊂ ℝ` viewed as an open domain `Opens ℝ`. -/
def unitIntervalOpens : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
@[simp] theorem coe_unitIntervalOpens : (unitIntervalOpens : Set ℝ) = Set.Ioo 0 1 := by rfl
/-- The open unit interval `unitIntervalOpens` is metrically bounded in `ℝ`. -/
theorem isBounded_unitIntervalOpens : Bornology.IsBounded (unitIntervalOpens : Set ℝ) :=
  Metric.isBounded_Ioo 0 1
/-- Lebesgue measure restricted to `unitIntervalOpens` is a finite measure. -/
theorem isFiniteMeasure_unitIntervalOpens :
    IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set ℝ)) := by
  have : Fact (volume (unitIntervalOpens : Set ℝ) < ∞) :=
    ⟨by rw [coe_unitIntervalOpens]; exact measure_Ioo_lt_top⟩
  infer_instance
attribute [local instance] isFiniteMeasure_unitIntervalOpens
private lemma exists_of_ae_unitIntervalOpens {P : ℝ → Prop}
    (h : ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ), P x) : ∃ x, P x := by
  have : NeBot (ae (volume.restrict (unitIntervalOpens : Set ℝ))) := by
    rw [ae_neBot]; intro hzero
    have h1 : (volume.restrict (unitIntervalOpens : Set ℝ)) Set.univ = 1 := by
      rw [Measure.restrict_apply_univ, coe_unitIntervalOpens, Real.volume_Ioo]; norm_num
    rw [hzero] at h1; simp at h1
  exact h.exists
private def realToWithLpZero : ℝ ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0)) where
  toFun x := WithLp.toLp 2 (x, 0)
  map_add' _ _ := by apply WithLp.ofLp_injective; exact Prod.ext rfl (Subsingleton.elim _ _)
  map_smul' _ _ := by apply WithLp.ofLp_injective; exact Prod.ext rfl (Subsingleton.elim _ _)
  invFun z := (WithLp.ofLp z).1
  left_inv _ := rfl
  right_inv _ := by apply WithLp.ofLp_injective; exact Prod.ext rfl (Subsingleton.elim _ _)
  norm_map' x := by
    change ‖WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin 0)))‖ = ‖x‖
    rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
      WithLp.toLp_fst, WithLp.toLp_snd, Real.rpow_two, Real.rpow_two, norm_zero,
      zero_pow two_ne_zero, add_zero, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg x)]
/-- `unitIntervalOpens` is a Lipschitz domain modeled on `EuclideanSpace ℝ (Fin 0)`. -/
theorem isLipschitzDomain_unitIntervalOpens :
    (unitIntervalOpens : Set ℝ).IsLipschitzDomain (EuclideanSpace ℝ (Fin 0)) := by
  let g := realToWithLpZero.toAffineIsometryEquiv
  have himg : g '' (unitIntervalOpens : Set ℝ) = Metric.ball (g (1 / 2)) (1 / 2) := by
    ext z; simp only [Set.mem_image, coe_unitIntervalOpens, Set.mem_Ioo, Metric.mem_ball]
    refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hxz⟩ ↦ ?_, fun hz ↦ ⟨g.symm z, ?_, g.apply_symm_apply z⟩⟩
    · subst hxz; rw [g.isometry.dist_eq, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    · have hd : dist (g.symm z) (1 / 2) < 1 / 2 := by
        rwa [← g.isometry.dist_eq, g.apply_symm_apply]
      rw [Real.dist_eq, abs_lt] at hd; exact ⟨by linarith, by linarith⟩
  have hball := TauCeti.isLipschitzDomainWith_ball (g (1 / 2)) (r := 1 / 2) (by norm_num) one_pos
  exact (Set.isLipschitzDomain_image_iff g).mp (himg ▸ hball.isLipschitzDomain)

/-! ### 1. Discontinuity of $S_2$ into $(L^\infty(\Omega))^2$ -/

/-- Sequence of indicator functions `1_{(0, 1 / (n + 2))}` in `L²((0, 1))`. -/
def errataS2Seq (n : ℕ) : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  indicatorConstLp 2 measurableSet_Ioo (measure_ne_top _ (Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ)))) 1
/-- Almost-everywhere evaluation formula for `errataS2Seq n`. -/
theorem errataS2Seq_apply_ae (n : ℕ) : ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ),
    errataS2Seq n x = (Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ))).indicator (fun _ ↦ (1 : ℝ)) x :=
  indicatorConstLp_coeFn
private lemma restrict_measure_Ioo_inv (n : ℕ) :
    (volume.restrict (unitIntervalOpens : Set ℝ)) (Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ))) =
      ENNReal.ofReal (1 / (n + 2 : ℝ)) := by
  have hsub : Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ)) ⊆ (unitIntervalOpens : Set ℝ) := fun x hx ↦
    coe_unitIntervalOpens ▸ ⟨hx.1, hx.2.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))⟩
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo,
    sub_zero]

/-- The indicator sequence `errataS2Seq` converges to `0` in `L²((0, 1))` as `n → ∞`. -/
theorem tendsto_errataS2Seq : Tendsto errataS2Seq atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n : ℕ, ‖errataS2Seq n - 0‖ = Real.sqrt (1 / (n + 2 : ℝ)) := fun n ↦ by
    rw [sub_zero, errataS2Seq, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one,
      one_mul, ENNReal.toReal_ofNat, measureReal_def, restrict_measure_Ioo_inv,
      ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow]
  simp_rw [hnorm]
  have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_def]; push_cast; ring
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
private lemma zero_bounds_ae : ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ),
    0 ≤ (0 : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))) x ∧
      (0 : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))) x ≤ 1 :=
  (Lp.coeFn_zero ℝ 2 _).mono fun x hx ↦ by rw [hx, Pi.zero_apply]; exact ⟨le_rfl, zero_le_one⟩
private lemma operatorS2U_zero_mPrev_ae {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (w : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))) :
    ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ),
      (operatorS2 τ lam 0 w).1 x = sigmoid (w x) := by
  filter_upwards [operatorS2U_apply_ae hτ.le hlam.le zero_bounds_ae w,
    operatorS2M_apply_ae hτ.le hlam.le zero_bounds_ae w,
    Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))] with x hu hm hz
  rw [operatorS2_fst, hu, hm, hz, Pi.zero_apply, ecmFromEntropy_def, solveECMPointwise_def]; simp

/-- Both components of `operatorS2 τ lam 0 w` belong to `L^∞((0, 1))` for `0 < τ` and `0 < lam`. -/
theorem memLp_top_operatorS2_zero {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (w : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))) :
    MemLp ((operatorS2 τ lam 0 w).1) ⊤ (volume.restrict (unitIntervalOpens : Set ℝ)) ∧
      MemLp ((operatorS2 τ lam 0 w).2) ⊤ (volume.restrict (unitIntervalOpens : Set ℝ)) := by
  have hbox := operatorS2_mem_box hτ hlam zero_bounds_ae w
  refine ⟨MemLp.of_bound (Lp.aestronglyMeasurable _) 1 (hbox.mono fun _ hx ↦ ?_),
    MemLp.of_bound (Lp.aestronglyMeasurable _) 1 (hbox.mono fun _ hx ↦ ?_)⟩
  · rw [Real.norm_of_nonneg hx.1]; linarith [hx.2.1, hx.2.2]
  · rw [Real.norm_of_nonneg hx.2.1]; linarith [hx.1, hx.2.2]
/-- Strict positivity `0 < sigmoid 1 - 1 / 2`. -/
theorem sigmoid_one_sub_half_pos : 0 < sigmoid 1 - 1 / 2 := by
  rw [sigmoid_def, sub_pos, div_lt_div_iff₀ two_pos (by positivity)]
  linarith [Real.one_lt_exp_iff.mpr one_pos]

/-- Essential supremum lower bound on the cell-density difference along `errataS2Seq`. -/
theorem eLpNorm_top_operatorS2_errataS2Seq_ge {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (n : ℕ) :
    ENNReal.ofReal (sigmoid 1 - 1 / 2) ≤ eLpNorm (fun x ↦ (operatorS2 τ lam 0 (errataS2Seq n)).1 x -
      (operatorS2 τ lam (0 : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))) 0).1 x) ⊤
      (volume.restrict (unitIntervalOpens : Set ℝ)) := by
  set μ := volume.restrict (unitIntervalOpens : Set ℝ)
  set diff : ℝ → ℝ := fun x ↦
    (operatorS2 τ lam 0 (errataS2Seq n)).1 x - (operatorS2 τ lam (0 : Lp ℝ 2 μ) 0).1 x
  set S := Set.Ioo (0 : ℝ) (1 / (n + 2 : ℝ))
  by_contra! hlt
  have hess : ∀ᵐ x ∂μ, ‖diff x‖ₑ ≤ eLpNorm diff ⊤ μ := by
    rw [eLpNorm_exponent_top]
    · exact ae_le_eLpNormEssSup
    · exact (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
  have hnot_mem : ∀ᵐ x ∂μ, x ∉ S := by
    filter_upwards [hess, operatorS2U_zero_mPrev_ae hτ hlam (errataS2Seq n),
      operatorS2U_zero_mPrev_ae hτ hlam 0, errataS2Seq_apply_ae n,
      Lp.coeFn_zero ℝ 2 μ] with x hle hu_n hu_0 hseq hz hxS
    have hsig0 : sigmoid 0 = 1 / 2 := by rw [sigmoid_def, Real.exp_zero]; norm_num
    have hv : diff x = sigmoid 1 - 1 / 2 := by
      dsimp only [diff]; rw [hu_n, hu_0, hseq, Set.indicator_of_mem hxS, hz, Pi.zero_apply, hsig0]
    have heq : ‖diff x‖ₑ = ENNReal.ofReal (sigmoid 1 - 1 / 2) := by
      rw [hv, Real.eNorm_eq_ofReal sigmoid_one_sub_half_pos.le]
    exact (heq ▸ hle).not_gt hlt
  have hμS_zero : μ S = 0 := by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnot_mem
  have hμS_pos : 0 < μ S := by rw [restrict_measure_Ioo_inv, ENNReal.ofReal_pos]; positivity
  exact hμS_pos.ne' hμS_zero
/-- The `L^∞((0, 1))` distance between the first components of `operatorS2 τ lam 0 (errataS2Seq n)`
and `operatorS2 τ lam 0 0` does not tend to `0` as `n → ∞`. -/
theorem not_tendsto_eLpNorm_top_operatorS2_errataS2Seq {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    ¬ Tendsto (fun n ↦ eLpNorm (fun x ↦ (operatorS2 τ lam 0 (errataS2Seq n)).1 x -
        (operatorS2 τ lam (0 : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))) 0).1 x) ⊤
        (volume.restrict (unitIntervalOpens : Set ℝ))) atTop (𝓝 0) := fun htend ↦ by
  obtain ⟨N, hN⟩ := (htend.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr sigmoid_one_sub_half_pos))).exists
  exact (eLpNorm_top_operatorS2_errataS2Seq_ge hτ hlam N).not_gt hN
/-- Canonical lift of `operatorS2 τ lam 0` from `L²((0, 1))` into `L^∞((0, 1)) × L^∞((0, 1))`. -/
def operatorS2Top {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (w : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))) :
    Lp ℝ ⊤ (volume.restrict (unitIntervalOpens : Set ℝ)) ×
      Lp ℝ ⊤ (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  ((memLp_top_operatorS2_zero hτ hlam w).1.toLp _, (memLp_top_operatorS2_zero hτ hlam w).2.toLp _)
/-- `operatorS2Top` is not continuous at `0 ∈ L²((0, 1))` into `L^∞((0, 1)) × L^∞((0, 1))`. -/
theorem not_continuousAt_operatorS2Top_zero {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    ¬ ContinuousAt (operatorS2Top hτ hlam) 0 := fun hcont ↦ by
  set μ := volume.restrict (unitIntervalOpens : Set ℝ)
  have hfst := tendsto_iff_norm_sub_tendsto_zero.mp
    (((continuous_fst.tendsto _).comp hcont.tendsto).comp tendsto_errataS2Seq)
  obtain ⟨N, hN⟩ := (hfst.eventually (Iio_mem_nhds sigmoid_one_sub_half_pos)).exists
  let f_N := (operatorS2Top hτ hlam (errataS2Seq N)).1; let f_0 := (operatorS2Top hτ hlam 0).1
  have hae : (fun x ↦ (f_N - f_0) x) =ᵐ[μ] fun x ↦ (operatorS2 τ lam 0 (errataS2Seq N)).1 x -
      (operatorS2 τ lam (0 : Lp ℝ 2 μ) 0).1 x := by
    filter_upwards [Lp.coeFn_sub f_N f_0,
      (memLp_top_operatorS2_zero hτ hlam (errataS2Seq N)).1.coeFn_toLp,
      (memLp_top_operatorS2_zero hτ hlam 0).1.coeFn_toLp] with x hsub hn h0
    rw [hsub, Pi.sub_apply]; dsimp only [f_N, f_0, operatorS2Top]; rw [hn, h0]
  have heLp : ENNReal.ofReal (sigmoid 1 - 1 / 2) ≤ eLpNorm (f_N - f_0) ⊤ μ := by
    rw [eLpNorm_congr_ae hae]; exact eLpNorm_top_operatorS2_errataS2Seq_ge hτ hlam N
  exact ((Lp.norm_def (f_N - f_0) ▸
    (ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top _)).mp heLp)).not_gt hN

/-! ### 2. Unclamped $u_0 = u_{\mathrm{in}}$ Violates the Admissible Box -/
/-- Constant initial cell density `u_in ≡ 1` on `unitIntervalOpens`. -/
def errataInitU : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  Lp.const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) 1
/-- Constant initial ECM density `m_in ≡ 0` in `H¹((0, 1))`. -/
def errataInitM : W1p volume unitIntervalOpens 2 := 0
/-- The initial pair `(errataInitU, W1p.value errataInitM) = (1, 0)` lies in `InAdmissibleBox`. -/
theorem inAdmissibleBox_errataInit :
    InAdmissibleBox unitIntervalOpens errataInitU (W1p.value errataInitM) := by
  rw [inAdmissibleBox_def]
  have hm0 : W1p.value errataInitM = 0 := by rw [errataInitM, ← W1p.valueL_apply, map_zero]
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) (1 : ℝ),
    hm0 ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ))] with x hu hm
  rw [errataInitU, hu, Function.const_apply, hm, Pi.zero_apply]
  exact ⟨zero_le_one, le_rfl, by norm_num⟩
/-- For every `0 < τ ≤ 1 / 2`, keeping `u₀ = errataInitU` unclamped alongside
`m₀ = regularizeInitialM unitIntervalOpens hτ_le errataInitM` violates `InAdmissibleBox`. -/
theorem not_inAdmissibleBox_unclamped_u_regularizeInitialM {τ : ℝ} (hτ : 0 < τ)
    (hτ_le : τ ≤ 1 / 2) : ¬ InAdmissibleBox unitIntervalOpens errataInitU
      (W1p.value (regularizeInitialM unitIntervalOpens hτ_le errataInitM)) := fun hadm ↦
  (exists_of_ae_unitIntervalOpens (by
    filter_upwards [(inAdmissibleBox_def _ _ _).mp hadm,
      Lp.coeFn_const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) (1 : ℝ),
      regularizeInitialM_bounds_ae unitIntervalOpens hτ_le errataInitM] with x hbox hu hm
    rw [errataInitU, hu, Function.const_apply] at hbox
    linarith [hbox.2.2, hm.1] : ∀ᵐ _ ∂volume.restrict (unitIntervalOpens : Set ℝ), False)).elim
    fun _ hx ↦ hx

/-! ### 3. Refutation of the $\tau^2$ Conditional ECM Gradient Estimate -/
/-- Constant regularized initial ECM density `m₀ ≡ 1 / 2` in `H¹((0, 1))`. -/
def errataGradM0 : W1p volume unitIntervalOpens 2 := W1p.const (1 / 2)
private lemma value_errataGradM0_ae :
    ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ), W1p.value errataGradM0 x = 1 / 2 := by
  have heq : W1p.value errataGradM0 =
      Lp.const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) (1 / 2 : ℝ) := W1p.value_const _
  exact (heq ▸ Lp.coeFn_const 2 _ (1 / 2 : ℝ)).mono fun _ hx ↦ hx
private lemma memLp_errataGradU0 :
    MemLp (fun x : ℝ ↦ x / 2) 2 (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  MemLp.of_bound (continuous_id.div_const 2).aestronglyMeasurable 1
    ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun _ hx ↦ by
      rw [Real.norm_of_nonneg (by linarith [hx.1])]; linarith [hx.2])

/-- Affine initial cell density `u₀(x) = x / 2` in `L²((0, 1))`. -/
def errataGradU0 : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  memLp_errataGradU0.toLp (fun x : ℝ ↦ x / 2)
/-- Almost-everywhere evaluation formula `errataGradU0 x = x / 2` on `(0, 1)`. -/
theorem errataGradU0_apply_ae : ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ),
    errataGradU0 x = x / 2 := memLp_errataGradU0.coeFn_toLp
/-- The initial pair `(errataGradU0, W1p.value errataGradM0)` lies in `InAdmissibleBox`. -/
theorem inAdmissibleBox_errataGradInit :
    InAdmissibleBox unitIntervalOpens errataGradU0 (W1p.value errataGradM0) := by
  rw [inAdmissibleBox_def]
  filter_upwards [errataGradU0_apply_ae, value_errataGradM0_ae,
    ae_restrict_mem isOpen_Ioo.measurableSet] with x hu hm hx
  rw [hu, hm]; exact ⟨by linarith [hx.1], by norm_num, by linarith [hx.2]⟩
/-- `errataGradM0 ≡ 1 / 2` satisfies `1 / 16 ≤ m₀ ≤ 1 - 1 / 16` almost everywhere on `(0, 1)`. -/
theorem errataGradM0_bounds_ae : ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ),
    1 / 16 ≤ W1p.value errataGradM0 x ∧ W1p.value errataGradM0 x ≤ 1 - 1 / 16 :=
  value_errataGradM0_ae.mono fun _ hm ↦ by rw [hm]; constructor <;> norm_num
/-- An implicit Euler sequence exists on `unitIntervalOpens` for `τ = 1 / 16`, `lam = 1`, and
initial data `(errataGradU0, errataGradM0)`. -/
theorem exists_implicitEulerSeq_errataGradInit :
    ∃ uSeq mSeq wSeq : ℕ → W1p volume unitIntervalOpens 2,
      IsImplicitEulerSeq unitIntervalOpens (1 / 16) 1 errataGradU0 errataGradM0 uSeq mSeq wSeq :=
  ⟨_, _, _, eulerStep_isImplicitEulerSeq unitIntervalOpens isLipschitzDomain_unitIntervalOpens
    isBounded_unitIntervalOpens (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    errataGradU0 errataGradM0 inAdmissibleBox_errataGradInit errataGradM0_bounds_ae⟩

private lemma step0_of_errataGradInit {uSeq mSeq wSeq : ℕ → W1p volume unitIntervalOpens 2}
    (hSeq : IsImplicitEulerSeq unitIntervalOpens (1 / 16) 1 errataGradU0 errataGradM0
      uSeq mSeq wSeq) : IsDiscreteEulerStep unitIntervalOpens (1 / 16) 1 errataGradU0
      (W1p.value errataGradM0) (uSeq 1) (mSeq 1) (wSeq 1) := by
  rcases (isImplicitEulerSeq_iff _ _ _ _ _ _ _ _).mp hSeq with ⟨_, hm0_eq, hsteps⟩
  simpa only [uValSeq_zero, hm0_eq] using hsteps 0
private lemma integral_unitInterval_linear_mul_sub_half (A B : ℝ) :
    (∫ x in (unitIntervalOpens : Set ℝ), (A + B * x) * (x - 1 / 2)) = B / 12 := by
  rw [coe_unitIntervalOpens, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ A * ((t - 1 / 2) ^ 2 / 2) + B * (t ^ 3 / 3 - t ^ 2 / 4))
        ((A + B * x) * (x - 1 / 2)) x := fun x _ ↦
    ((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 2 |>.div_const 2).const_mul A |>.add
      (((((hasDerivAt_id' x).pow 3).div_const 3).sub
        (((hasDerivAt_id' x).pow 2).div_const 4)).const_mul B)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ (A + B * x) * (x - 1 / 2)) volume 0 1 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).mul
      (continuous_id.sub continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- For every implicit Euler sequence starting from `(errataGradU0, errataGradM0)` with
`τ = 1 / 16` and `lam = 1`, the first spatial cell-density gradient `∇(uSeq 1)` is nonzero. -/
theorem gradient_uSeq_one_ne_zero_of_errataGradInit
    {uSeq mSeq wSeq : ℕ → W1p volume unitIntervalOpens 2}
    (hSeq : IsImplicitEulerSeq unitIntervalOpens (1 / 16) 1 errataGradU0 errataGradM0
      uSeq mSeq wSeq) : W1p.gradient (uSeq 1) ≠ 0 := fun hgrad_u ↦ by
  set μ := volume.restrict (unitIntervalOpens : Set ℝ)
  have hstep0 := step0_of_errataGradInit hSeq
  obtain ⟨c_u, hcu⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (coe_unitIntervalOpens ▸ isPreconnected_Ioo) hgrad_u
  obtain ⟨_, hx_pos, hx_eq⟩ := exists_of_ae_unitIntervalOpens
    (((inStrictAdmissibleBox_def _ _ _).mp hstep0.inStrictAdmissibleBox).and hcu)
  have hden_pos : 0 < 1 + (1 / 16 : ℝ) * c_u := by linarith [hx_pos.1]
  rcases (isDiscreteEulerStep_iff _ _ _ _ _ _ _ _).mp hstep0 with ⟨_, hw_var, hpde, hm_ode⟩
  set c_m : ℝ := (1 / 2) / (1 + (1 / 16 : ℝ) * c_u)
  have hcm : ∀ᵐ x ∂μ, W1p.value (mSeq 1) x = c_m := by
    filter_upwards [hm_ode, hcu, value_errataGradM0_ae] with x hode hux hm0x
    have hdiff := (div_eq_iff (by norm_num : (1 / 16 : ℝ) ≠ 0)).mp hode
    rw [hm0x, hux] at hdiff; dsimp only [c_m]; rw [eq_div_iff hden_pos.ne']; linarith
  set c_w : ℝ := entropyVar c_u c_m
  have hcw : ∀ᵐ x ∂μ, W1p.value (wSeq 1) x = c_w := by
    filter_upwards [hw_var, hcu, hcm] with x hwx hux hmx; rw [hwx, hux, hmx]
  have hw_const : wSeq 1 = W1p.const c_w := W1p.ext_value (Lp.ext (by
    have hc : W1p.value (W1p.const c_w : W1p volume unitIntervalOpens 2) = Lp.const 2 μ c_w :=
      W1p.value_const c_w
    filter_upwards [hcw, hc ▸ Lp.coeFn_const 2 μ c_w] with x hwx hcx
    rw [hwx, hcx, Function.const_apply]))
  have hgrad_w : W1p.gradient (wSeq 1) = 0 := by rw [hw_const, W1p.gradient_const]
  obtain ⟨v_id, hv_id_val, _⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) isBounded_unitIntervalOpens (ContinuousLinearMap.id ℝ ℝ)
  let φ_test : W1p volume unitIntervalOpens 2 := v_id - errataGradM0
  have hφ_val : ∀ᵐ x ∂μ, W1p.value φ_test x = x - 1 / 2 := by
    filter_upwards [W1p.value_sub_ae v_id errataGradM0, hv_id_val, value_errataGradM0_ae]
      with x hsub hid hc
    change W1p.value (v_id - errataGradM0) x = _
    rw [hsub, Pi.sub_apply, hid, ContinuousLinearMap.id_apply, hc]
  have hpde_test := hpde φ_test
  set K : ℝ := c_u * (1 - (c_u + c_m)) - 16 * c_u
  have h_ae1 : ∀ᵐ x ∂μ, ((1 / 16 : ℝ) + W1p.value (uSeq 1) x *
      (1 - (W1p.value (uSeq 1) x + W1p.value (mSeq 1) x))) *
      ⟪W1p.gradient (wSeq 1) x, W1p.gradient φ_test x⟫_ℝ +
      (1 / 16 : ℝ) * W1p.value (wSeq 1) x * W1p.value φ_test x =
      ((1 / 16 : ℝ) * c_w + 0 * x) * (x - 1 / 2) := by
    filter_upwards [hgrad_w ▸ Lp.coeFn_zero ℝ 2 μ, hcw, hφ_val] with x hgw hwx hφx
    rw [hgw, Pi.zero_apply, inner_zero_left, mul_zero, zero_add, hwx, hφx]; ring
  have h_ae2 : ∀ᵐ x ∂μ, (W1p.value (uSeq 1) x *
      (1 - (W1p.value (uSeq 1) x + W1p.value (mSeq 1) x)) -
      (W1p.value (uSeq 1) x - errataGradU0 x) / (1 / 16 : ℝ)) * W1p.value φ_test x =
      (K + 8 * x) * (x - 1 / 2) := by
    filter_upwards [hcu, hcm, errataGradU0_apply_ae, hφ_val] with x hux hmx hu0x hφx
    rw [hux, hmx, hu0x, hφx]; dsimp only [K]; ring
  rw [integral_congr_ae h_ae1, integral_unitInterval_linear_mul_sub_half,
    integral_congr_ae h_ae2, integral_unitInterval_linear_mul_sub_half] at hpde_test
  norm_num at hpde_test

/-- Quantitative lower bound on `‖∇(mSeq 1)‖²` in terms of `‖∇(uSeq 1)‖²` for any implicit Euler
sequence starting from `(errataGradU0, errataGradM0)` with `τ = 1 / 16` and `lam = 1`. -/
theorem norm_gradient_mSeq_one_sq_ge_of_errataGradInit
    {uSeq mSeq wSeq : ℕ → W1p volume unitIntervalOpens 2}
    (hSeq : IsImplicitEulerSeq unitIntervalOpens (1 / 16) 1 errataGradU0 errataGradM0
      uSeq mSeq wSeq) : ((1 / 16 : ℝ) ^ 2 / (4 * (1 + 1 / 16) ^ 4)) *
      ‖W1p.gradient (uSeq 1)‖ ^ 2 ≤ ‖W1p.gradient (mSeq 1)‖ ^ 2 := by
  set μ := volume.restrict (unitIntervalOpens : Set ℝ)
  have hstep0 := step0_of_errataGradInit hSeq
  have hu1_box := (inStrictAdmissibleBox_def _ _ _).mp hstep0.inStrictAdmissibleBox
  have hm_ode := ((isDiscreteEulerStep_iff _ _ _ _ _ _ _ _).mp hstep0).2.2.2
  let q : W1p volume unitIntervalOpens 2 := (1 / 16 : ℝ) • uSeq 1 + W1p.const 1
  have hq_val : ∀ᵐ x ∂μ, W1p.value q x = 1 + (1 / 16 : ℝ) * W1p.value (uSeq 1) x := by
    filter_upwards [W1p.value_add_const_ae ((1 / 16 : ℝ) • uSeq 1) 1,
      W1p.value_smul_ae (1 / 16 : ℝ) (uSeq 1)] with x hadd hsmul
    change W1p.value ((1 / 16 : ℝ) • uSeq 1 + W1p.const 1) x = _
    rw [hadd, hsmul, Pi.smul_apply, smul_eq_mul]; ring
  have hq_bounds : ∀ᵐ x ∂μ, 1 ≤ W1p.value q x ∧ W1p.value q x ≤ 17 / 16 := by
    filter_upwards [hq_val, hu1_box] with x hqx hbx
    rw [hqx]; exact ⟨by linarith [hbx.1], by linarith [hbx.2.1, hbx.2.2]⟩
  have hq_grad : ∀ᵐ x ∂μ, W1p.gradient q x = (1 / 16 : ℝ) • W1p.gradient (uSeq 1) x := by
    have hgrad_eq : W1p.gradient q = (1 / 16 : ℝ) • W1p.gradient (uSeq 1) := by
      dsimp only [q]
      rw [W1p.gradient_add_const, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    exact hgrad_eq ▸ Lp.coeFn_smul (1 / 16 : ℝ) (W1p.gradient (uSeq 1))
  obtain ⟨rInv, hr_val, hr_grad⟩ := W1p.exists_value_gradient_ae_eq_rpow (p := 2)
    ENNReal.ofNat_ne_top one_pos (r := -1) (by norm_num) (hq_bounds.mono fun _ hx ↦ hx.1)
  have hm1_eq : mSeq 1 = (1 / 2 : ℝ) • rInv := W1p.ext_value (Lp.ext (by
    filter_upwards [hm_ode, hq_val, hq_bounds, hr_val, W1p.value_smul_ae (1 / 2 : ℝ) rInv,
      value_errataGradM0_ae] with x hode hqx hqb hrx hsmul hm0x
    have hq_pos : 0 < W1p.value q x := zero_lt_one.trans_le hqb.1
    have hdiff := (div_eq_iff (by norm_num : (1 / 16 : ℝ) ≠ 0)).mp hode
    have hm_val : W1p.value (mSeq 1) x = (1 / 2 : ℝ) * (W1p.value q x)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hq_pos.ne', hqx]; linarith [hm0x ▸ hdiff]
    rw [hm_val, hsmul, Pi.smul_apply, smul_eq_mul, hrx, Real.rpow_neg_one]))
  have hm1_grad : ∀ᵐ x ∂μ, W1p.gradient (mSeq 1) x = (1 / 2 : ℝ) • W1p.gradient rInv x := by
    have hgrad_eq : W1p.gradient (mSeq 1) = (1 / 2 : ℝ) • W1p.gradient rInv := by
      rw [hm1_eq, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    exact hgrad_eq ▸ Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient rInv)
  set c : ℝ := (1 / 16 : ℝ) ^ 2 / (4 * (1 + 1 / 16) ^ 4)
  have hae_sq : ∀ᵐ x ∂μ, c * ‖W1p.gradient (uSeq 1) x‖ ^ 2 ≤ ‖W1p.gradient (mSeq 1) x‖ ^ 2 := by
    filter_upwards [hm1_grad, hr_grad, hq_grad, hq_bounds] with x hmg hrg hqg hqb
    have hq_pos : 0 < W1p.value q x := zero_lt_one.trans_le hqb.1
    have hrpow_ge : (16 / 17 : ℝ) ^ 2 ≤ (W1p.value q x) ^ ((-1 : ℝ) - 1) := by
      rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by ring, Real.rpow_neg hq_pos.le, Real.rpow_two]
      exact (inv_anti₀ (sq_pos_of_pos hq_pos) (by nlinarith [hqb.1, hqb.2] :
        (W1p.value q x) ^ 2 ≤ (17 / 16 : ℝ) ^ 2)).trans_eq' (by norm_num)
    have hnorm_eq : ‖W1p.gradient (mSeq 1) x‖ =
        ((1 / 32 : ℝ) * (W1p.value q x) ^ ((-1 : ℝ) - 1)) * ‖W1p.gradient (uSeq 1) x‖ := by
      rw [hmg, hrg, hqg, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs]
      have hrnn : 0 ≤ (W1p.value q x) ^ ((-1 : ℝ) - 1) := Real.rpow_nonneg hq_pos.le _
      rw [show (1 / 2 : ℝ) * ((-1 : ℝ) * (W1p.value q x) ^ ((-1 : ℝ) - 1)) * (1 / 16 : ℝ) =
        -((1 / 32 : ℝ) * (W1p.value q x) ^ ((-1 : ℝ) - 1)) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    have hnorm_ge : (8 / 289 : ℝ) * ‖W1p.gradient (uSeq 1) x‖ ≤ ‖W1p.gradient (mSeq 1) x‖ :=
      hnorm_eq ▸ mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hc_eq : c = (8 / 289 : ℝ) ^ 2 := by dsimp only [c]; norm_num
    simpa only [mul_pow, ← hc_eq] using pow_le_pow_left₀ (by positivity) hnorm_ge 2
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (uSeq 1),
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (mSeq 1), ← integral_const_mul]
  exact integral_mono_ae ((Lp.memLp (W1p.gradient (uSeq 1))).norm.integrable_sq.const_mul c)
    (Lp.memLp (W1p.gradient (mSeq 1))).norm.integrable_sq hae_sq
/-- Every implicit Euler sequence starting from `(errataGradU0, errataGradM0)` on
`unitIntervalOpens` with `τ = 1 / 16` and `lam = 1` violates the `τ²`-weighted conditional ECM
gradient inequality at `n = 1` and `l = 1`. -/
theorem not_conditional_grad_m_tau_sq_of_errataGradInit
    {uSeq mSeq wSeq : ℕ → W1p volume unitIntervalOpens 2}
    (hSeq : IsImplicitEulerSeq unitIntervalOpens (1 / 16) 1 errataGradU0 errataGradM0
      uSeq mSeq wSeq) :
    ¬ (‖W1p.gradient (mSeq (1 * 1))‖ ^ 2 ≤ (2 : ℝ) ^ 1 * ‖W1p.gradient errataGradM0‖ ^ 2 +
        (1 / 16 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) * ∑ k ∈ Finset.range 1,
          (2 : ℝ) ^ (1 - k) * macroBlockGradUSq unitIntervalOpens (1 / 16) uSeq 1 k) :=
  fun hbad ↦ by
  have hgu_pos : 0 < ‖W1p.gradient (uSeq 1)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (gradient_uSeq_one_ne_zero_of_errataGradInit hSeq))
  have hm_ge := norm_gradient_mSeq_one_sq_ge_of_errataGradInit hSeq
  have hm0_grad : ‖W1p.gradient errataGradM0‖ = 0 := by
    rw [errataGradM0, W1p.gradient_const, norm_zero]
  have hrhs_eq : (2 : ℝ) ^ 1 * ‖W1p.gradient errataGradM0‖ ^ 2 + (1 / 16 : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
      (1 : ℝ) * ∑ k ∈ Finset.range 1,
        (2 : ℝ) ^ (1 - k) * macroBlockGradUSq unitIntervalOpens (1 / 16) uSeq 1 k =
      2 * (1 / 16 : ℝ) ^ 3 * ‖W1p.gradient (uSeq 1)‖ ^ 2 := by
    rw [hm0_grad, Finset.sum_range_one, Nat.sub_zero, macroBlockGradUSq_def, Finset.sum_range_one]
    simp only [Nat.mul_one, Nat.zero_add]; ring
  rw [Nat.mul_one, hrhs_eq] at hbad
  have hcoef_lt : 2 * (1 / 16 : ℝ) ^ 3 < (1 / 16 : ℝ) ^ 2 / (4 * (1 + 1 / 16) ^ 4) := by norm_num
  linarith [mul_lt_mul_of_pos_right hcoef_lt hgu_pos]
/-- Combined existence and refutation witness on `unitIntervalOpens`: there exists an implicit
Euler sequence for `τ = 1 / 16`, `lam = 1`, `u₀(x) = x / 2`, and `m₀ ≡ 1 / 2` that violates the
`τ²`-weighted conditional ECM gradient bound at `n = 1`, `l = 1`. -/
theorem exists_counterexample_conditional_grad_m_tau_sq :
    ∃ uSeq mSeq wSeq : ℕ → W1p volume unitIntervalOpens 2,
      IsImplicitEulerSeq unitIntervalOpens (1 / 16) 1 errataGradU0 errataGradM0 uSeq mSeq wSeq ∧
      ¬ (‖W1p.gradient (mSeq (1 * 1))‖ ^ 2 ≤ (2 : ℝ) ^ 1 * ‖W1p.gradient errataGradM0‖ ^ 2 +
          (1 / 16 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) * ∑ k ∈ Finset.range 1,
            (2 : ℝ) ^ (1 - k) * macroBlockGradUSq unitIntervalOpens (1 / 16) uSeq 1 k) := by
  obtain ⟨uSeq, mSeq, wSeq, hSeq⟩ := exists_implicitEulerSeq_errataGradInit
  exact ⟨uSeq, mSeq, wSeq, hSeq, not_conditional_grad_m_tau_sq_of_errataGradInit hSeq⟩
end Papers.arxiv_2407_11228
end

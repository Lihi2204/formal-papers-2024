module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09356.CorrugationStep
public import Papers.arxiv_2403_09356.Defs
public import Papers.arxiv_2403_09356.EllipticSolvers
public import Papers.arxiv_2403_09356.MatrixDecomp
public import Papers.arxiv_2403_09356.Mollification
public import Papers.arxiv_2403_09356.Params

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Section 4 Cut-off Helpers and Stage-Zero Step Bounds

Shared indicator-mollification, level-set cutoff, zero-amplitude Fréchet preservation, higher-order
product/composition derivative bounds, and amplitude/step bounds for the stage-zero approximation.

## Main declarations

* `Papers.«arxiv-2403.09356».exists_bumpCm_bound`, `locallyIntegrable_indicator_open_of_bounded`,
  `mollifyScalar_indicator_eventuallyEq`, `mollifyVec_indicator_eventuallyEq`,
  `isClosed_inter_preimage_Ici`, `levelSetCutoff_eq_zero_eventually_of_lt`,
  `levelSetCutoff_eq_one_eventually_of_gt`, `fderiv_eq_zero_of_nonneg_eq_zero`,
  `fderiv_eq_zero_of_le_one_eq_one`, `corrugationStepPair_eq_and_fderiv_of_amp_zero`,
  `norm_iteratedFDeriv_matFun_le`, `norm_iteratedFDeriv_mul_le_of_contDiffAt`,
  `norm_iteratedFDeriv_homog_comp_le`, `norm_iteratedFDeriv_sqrt_comp_le`,
  `norm_iteratedFDeriv_mul_three_bounds`, `norm_iteratedFDeriv_mul_rpow_le`,
  `norm_iteratedFDeriv_inv_comp_le`, `cutoffStageZero_amp_props`, `cutoff_corrugation_iter_bounds`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`), Section 4, Steps 1–3
(`lines 909–1428`, `\label{z0001}`–`\label{prop2}`).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2403_09356

open InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

section SharedHelpers
/-- Uniform upper bound `Cm ≥ 1` on `mollifierDerivConst` for `normalizedRadialBump` (`k ≤ 3`). -/
theorem exists_bumpCm_bound (n : ℕ) : ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ k ≤ 3, MeasureTheory.mollifierDerivConst
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) k ≤ Cm := by
  let c := fun k ↦ MeasureTheory.mollifierDerivConst
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) k
  refine ⟨max 1 (max (c 0) (max (c 1) (max (c 2) (c 3)))), le_max_left _ _, fun k hk ↦ ?_⟩
  interval_cases k <;> simp [c]

/-- Local integrability of `Ω.indicator f` when `Ω` is open and `f` is continuous and bounded. -/
theorem locallyIntegrable_indicator_open_of_bounded {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [SecondCountableTopology V] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → V} (hΩ_open : IsOpen Ω) (hf_cont : ContinuousOn f Ω)
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Ω, ‖f x‖ ≤ M) : LocallyIntegrable (Ω.indicator f) volume := by
  obtain ⟨M, hM⟩ := hf_bdd; refine locallyIntegrable_iff.mpr fun K hK ↦ IntegrableOn.of_bound
    hK.measure_lt_top (((aestronglyMeasurable_indicator_iff (μ := volume)
      hΩ_open.measurableSet).mpr (hf_cont.aestronglyMeasurable hΩ_open.measurableSet)).mono_measure
        Measure.restrict_le_self) (max 0 M) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x _
  by_cases hx : x ∈ Ω; · rw [Set.indicator_of_mem hx]; exact (hM x hx).trans (le_max_right 0 M)
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact le_max_left 0 M

/-- On `𝓝 x` whenever `closedBall x l ⊆ Ω`, mollifying `Ω.indicator f` agrees with `f`. -/
theorem mollifyScalar_indicator_eventuallyEq {n : ℕ} {l : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hl : 0 < l)
    (hΩ_open : IsOpen Ω) (hball : Metric.closedBall x l ⊆ Ω) :
    mollifyScalar l (Ω.indicator f) =ᶠ[𝓝 x] mollifyScalar l f := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall x l).exists_thickening_subset_open hΩ_open hball
  refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    fun z hz ↦ ?_
  rw [mollifyScalar_apply, mollifyScalar_apply, MeasureTheory.radialMollification_apply,
    MeasureTheory.radialMollification_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  by_cases hy : l ≤ ‖y‖
  · rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hl
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy, mul_zero, mul_zero]
  · push Not at hy; rw [Set.indicator_of_mem (hthick (Metric.mem_thickening_iff.mpr ⟨x - y,
      by simpa [Metric.mem_closedBall, dist_eq_norm] using hy.le,
      by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using Metric.mem_ball.mp hz⟩))]

/-- Closedness of `{x ∈ Ω | c ≤ ψ x}` when `ψ` is continuous on `closure Ω` and `ψ = 0` on `∂Ω`. -/
theorem isClosed_inter_preimage_Ici {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (hΩ_open : IsOpen Ω)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hbdry : ∀ z ∈ frontier Ω, ψ z = 0) (hc : 0 < c) :
    IsClosed {x ∈ Ω | c ≤ ψ x} := by
  rw [show {x ∈ Ω | c ≤ ψ x} = closure Ω ∩ ψ ⁻¹' Ici c from Set.ext fun x ↦ ⟨fun h ↦
    ⟨subset_closure h.1, h.2⟩, fun h ↦ ⟨by by_contra hxnot; linarith [hbdry x ⟨h.1, by
      rwa [hΩ_open.interior_eq]⟩, show c ≤ ψ x from h.2], h.2⟩⟩]
  exact hψ_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici

/-- `levelSetCutoff` vanishes on `𝓝 x` whenever `x ∉ Ω` or `ψ x < a`. -/
theorem levelSetCutoff_eq_zero_eventually_of_lt {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {a b Mψ : ℝ} (hΩ_open : IsOpen Ω)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 1 ψ Ω)
    (hbdry : ∀ z ∈ frontier Ω, ψ z = 0) (hMψ : 0 < Mψ) (hψ_bnd : ∀ z ∈ Ω, ‖fderiv ℝ ψ z‖ ≤ Mψ)
    (ha : 0 < a) (hab : a < b) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Ω ∨ ψ x < a) :
    levelSetCutoff Ω ψ a b Mψ =ᶠ[𝓝 x] 0 := by
  refine Filter.eventually_of_mem ((isClosed_inter_preimage_Ici hΩ_open hψ_cont hbdry
    ha).isOpen_compl.mem_nhds (fun hmem ↦ hx.elim (fun h ↦ h hmem.1) (fun h ↦ h.not_ge hmem.2)))
    fun y hy ↦ levelSetCutoff_eq_zero_of_le hΩ_open hψ_cont hψ_cd hbdry hMψ hψ_bnd ha hab ?_
  by_cases hyΩ : y ∈ Ω; · exact Or.inr (by by_contra! hgt; exact hy ⟨hyΩ, hgt.le⟩)
  · exact Or.inl hyΩ

/-- If `η ≥ 0` everywhere and `η x = 0`, then `fderiv ℝ η x = 0`. -/
theorem fderiv_eq_zero_of_nonneg_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} {x : E} (hη0 : ∀ y, 0 ≤ η y) (hx : η x = 0) : fderiv ℝ η x = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun y ↦ hx ▸ hη0 y)

/-- If `η ≤ 1` everywhere and `η x = 1`, then `fderiv ℝ η x = 0`. -/
theorem fderiv_eq_zero_of_le_one_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} {x : E} (hη1 : ∀ y, η y ≤ 1) (hx : η x = 1) : fderiv ℝ η x = 0 :=
  IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun y ↦ hx ▸ hη1 y)

/-- Where `a x = 0` and `fderiv ℝ a x = 0`, `corrugationStepPair` preserves `(v₀, w₀)` and `D^1`. -/
theorem corrugationStepPair_eq_and_fderiv_of_amp_zero {n N : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (ξ : Fin N → EuclideanSpace ℝ (Fin n))
    (μ : Fin N → ℝ) (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (ha_cd : ∀ i : Fin N, ContDiffAt ℝ 2 (a i) x) (hv₀ : ContDiffAt ℝ 2 v₀ x)
    (hw₀ : ContDiffAt ℝ 1 w₀ x) (ha0 : ∀ i : Fin N, a i x = 0)
    (hda0 : ∀ i : Fin N, fderiv ℝ (a i) x = 0) (k : Fin (N + 1)) :
    (corrugationStepPair a ξ μ v₀ w₀ k).1 x = v₀ x ∧
    (corrugationStepPair a ξ μ v₀ w₀ k).2 x = w₀ x ∧
    fderiv ℝ (corrugationStepPair a ξ μ v₀ w₀ k).1 x = fderiv ℝ v₀ x ∧
    fderiv ℝ (corrugationStepPair a ξ μ v₀ w₀ k).2 x = fderiv ℝ w₀ x := by
  induction k using Fin.induction with | zero => simp | succ i ih =>
    have hreg := contDiffAt_corrugationStepPair_two_one ξ μ ha_cd hv₀ hw₀ i.castSucc
    set v := (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).1
    set w := (corrugationStepPair a ξ μ v₀ w₀ i.castSucc).2
    have hph : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ μ i * ⟪y, ξ i⟫_ℝ) x := by
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ μ i * ⟪y, ξ i⟫_ℝ) = ⇑(μ i • innerSL ℝ (ξ i))
        from by ext y; simp [real_inner_comm]]; exact ContinuousLinearMap.differentiableAt _
    have ha_d := (ha_cd i).differentiableAt two_ne_zero
    have hg1 : HasFDerivAt (fun y ↦ gamma1 (a i y) (μ i * ⟪y, ξ i⟫_ℝ))
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      have hm := ha_d.hasFDerivAt.mul' ((((contDiff_phi1 (m := 1)).contDiffAt
        (x := μ i * ⟪x, ξ i⟫_ℝ)).differentiableAt one_ne_zero).comp x hph).hasFDerivAt
      rw [ha0 i, hda0 i, zero_smul, smul_zero, add_zero] at hm
      exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ gamma1_eq_mul_phi1 _ _)
    have hg2 : HasFDerivAt (fun y ↦ gamma2 (a i y) (μ i * ⟪y, ξ i⟫_ℝ))
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      have hm := (ha_d.hasFDerivAt.pow 2).mul' ((((contDiff_phi2 (m := 1)).contDiffAt
        (x := μ i * ⟪x, ξ i⟫_ℝ)).differentiableAt one_ne_zero).comp x hph).hasFDerivAt
      rw [ha0 i, hda0 i, zero_pow two_ne_zero, zero_smul, smul_zero, smul_zero, add_zero] at hm
      exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ gamma2_eq_mul_phi2 _ _)
    have hV_fd : HasFDerivAt (corrugationV (a i) (ξ i) (μ i) v) (fderiv ℝ v x) x := by
      rw [corrugationV_def]; convert (hreg.1.differentiableAt two_ne_zero).hasFDerivAt.add
        (hg1.const_smul (μ i)⁻¹) using 1; simp
    have hW_fd : HasFDerivAt (corrugationW (a i) (ξ i) (μ i) v w) (fderiv ℝ w x) x := by
      rw [corrugationW_def]; have hv2 := (hreg.1.fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero
      have hg_d : DifferentiableAt ℝ
          (fun y ↦ WithLp.toLp 2 fun j ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) x :=
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.differentiableAt.comp x
          (differentiableAt_pi.mpr fun j ↦ hv2.clm_apply (differentiableAt_const _))
      convert ((hreg.2.differentiableAt one_ne_zero).hasFDerivAt.sub
        ((hg1.const_smul (μ i)⁻¹).smul hg_d.hasFDerivAt)).add
        ((hg2.const_smul (μ i)⁻¹).smul (hasFDerivAt_const (ξ i) x)) using 1; simp [ha0 i]
    rw [corrugationStepPair_succ]; exact ⟨(corrugationV_eq_of_amp_zero _ _ _ (ha0 i)).trans ih.1,
      (corrugationW_eq_of_amp_zero _ _ _ _ (ha0 i)).trans ih.2.1,
      hV_fd.fderiv.trans ih.2.2.1, hW_fd.fderiv.trans ih.2.2.2⟩

/-- On `𝓝 x` whenever `closedBall x l ⊆ Ω`, mollifying `Ω.indicator w` agrees with `w`. -/
theorem mollifyVec_indicator_eventuallyEq {n : ℕ} {l : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hl : 0 < l) (hΩ_open : IsOpen Ω) (hball : Metric.closedBall x l ⊆ Ω) :
    mollifyVec l (Ω.indicator w) =ᶠ[𝓝 x] mollifyVec l w := by
  have hall : ∀ i : Fin n,
      (fun z ↦ mollifyVec l (Ω.indicator w) z i) =ᶠ[𝓝 x] (fun z ↦ mollifyVec l w z i) := fun i ↦
    (mollifyScalar_indicator_eventuallyEq (fun y ↦ w y i) hl hΩ_open hball).mono fun z hz ↦ by
      dsimp only; rw [mollifyVec_apply, mollifyVec_apply]; convert hz using 2
      ext y; by_cases hy : y ∈ Ω <;> simp [hy]
  filter_upwards [Filter.eventually_all.mpr hall] with z hz; ext i; exact hz i

/-- `levelSetCutoff` equals `1` on `𝓝 x` (`x ∈ Ω`) whenever `b < ψ x`. -/
theorem levelSetCutoff_eq_one_eventually_of_gt {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {a b Mψ : ℝ} (hΩ_open : IsOpen Ω)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 1 ψ Ω)
    (hbdry : ∀ z ∈ frontier Ω, ψ z = 0) (hMψ : 0 < Mψ) (hψ_bnd : ∀ z ∈ Ω, ‖fderiv ℝ ψ z‖ ≤ Mψ)
    (ha : 0 < a) (hab : a < b) {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hxb : b < ψ x) :
    levelSetCutoff Ω ψ a b Mψ =ᶠ[𝓝 x] 1 :=
  Filter.eventually_of_mem ((hψ_cd.continuousOn.isOpen_inter_preimage hΩ_open isOpen_Ioi).mem_nhds
    ⟨hxΩ, hxb⟩) fun _ hy ↦
      levelSetCutoff_eq_one_of_ge hΩ_open hψ_cont hψ_cd hbdry hMψ hψ_bnd ha hab hy.1 hy.2.le

/-- Entrywise bound on `iteratedFDeriv ℝ m F x` for `F : E → Fin n → Fin n → ℝ`. -/
theorem norm_iteratedFDeriv_matFun_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {F : E → Fin n → Fin n → ℝ} {x : E} {B : ℝ} (hB : 0 ≤ B)
    (hcd : ∀ i j, ContDiffAt ℝ m (fun y ↦ F y i j) x)
    (hbnd : ∀ i j, ‖iteratedFDeriv ℝ m (fun y ↦ F y i j) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m F x‖ ≤ B := by
  refine (iteratedFDeriv ℝ m F x).opNorm_le_bound hB fun v ↦ ?_
  have hpr : 0 ≤ B * ∏ k : Fin m, ‖v k‖ :=
    mul_nonneg hB (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hpr]; intro i; rw [pi_norm_le_iff_of_nonneg hpr]; intro j
  let L : (Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℝ) i)
  have hL : (iteratedFDeriv ℝ m F x v) i j = iteratedFDeriv ℝ m (fun y ↦ F y i j) x v :=
    (DFunLike.congr_fun (L.iteratedFDeriv_comp_left (contDiffAt_pi.mpr fun i' ↦ contDiffAt_pi.mpr
      fun j' ↦ hcd i' j') le_rfl) v).symm
  rw [hL, Real.norm_eq_abs]; exact (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hbnd i j) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
end SharedHelpers

section HigherOrderBounds
/-- Pointwise Leibniz bound for `iteratedFDeriv ℝ k (f * g)` at `x` from `ContDiffAt`. -/
theorem norm_iteratedFDeriv_mul_le_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {x : E} {k : ℕ} (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g x) : ‖iteratedFDeriv ℝ k (fun y ↦ f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨s, hsuv, hs, hxs⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hu hv)
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hxs] using
    norm_iteratedFDerivWithin_mul_le (hfu.mono fun _ hy ↦ (hsuv hy).1)
      (hgv.mono fun _ hy ↦ (hsuv hy).2) hs.uniqueDiffOn hxs le_rfl

/-- Homogeneous Faà di Bruno composition bound up to order `3` on `{y | 0 < f y}`. -/
theorem norm_iteratedFDeriv_homog_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g scale : ℝ → ℝ) (hg : ContDiffOn ℝ 3 g (Set.Ioi (0 : ℝ)))
    (hscale_nn : ∀ t, 0 < t → 0 ≤ scale t)
    (hhomog : ∀ {a b : ℝ}, 0 < a → 0 < b → g b = scale a * g (a⁻¹ * b)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : E → ℝ} {x : E}, ContDiffAt ℝ 3 f x → 0 < f x →
      ∀ {D : ℝ}, (∀ i, 1 ≤ i → i ≤ 3 → (f x)⁻¹ * ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) →
      ∀ k, k ≤ 3 → ‖iteratedFDeriv ℝ k (fun y ↦ g (f y)) x‖ ≤ C * scale (f x) * D ^ k := by
  let Cg := max ‖iteratedFDerivWithin ℝ 0 g (Ioi 0) 1‖ (max ‖iteratedFDerivWithin ℝ 1 g (Ioi 0) 1‖
    (max ‖iteratedFDerivWithin ℝ 2 g (Ioi 0) 1‖ ‖iteratedFDerivWithin ℝ 3 g (Ioi 0) 1‖))
  refine ⟨max 1 (6 * Cg), le_max_left _ _, fun {f x} hf hfx {D} hD k hk ↦ ?_⟩
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
  have hpos_nhds : {y : E | 0 < f y} ∈ 𝓝 x :=
    hf.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfx)
  obtain ⟨W, hW_sub, hW_open, hxW⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hU_nhds hpos_nhds)
  let h : E → ℝ := fun y ↦ (f x)⁻¹ * f y; have hh_cd : ContDiffOn ℝ (3 : ℕ) h W :=
    contDiffOn_const.mul (hU_cd.mono fun _ hy ↦ (hW_sub hy).1)
  have hCg : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i g (Ioi 0) (h x)‖ ≤ Cg := fun i hik ↦ by
    rw [show h x = 1 from inv_mul_cancel₀ hfx.ne']; have hi3 := hik.trans hk
    interval_cases i <;> simp only [Cg, le_max_iff, le_rfl, true_or, or_true]
  have hDh : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i h W x‖ ≤ D ^ i := fun i hi1 hik ↦ by
    rw [iteratedFDerivWithin_of_isOpen _ hW_open hxW, show h = fun y ↦ (f x)⁻¹ • f y from rfl,
      iteratedFDeriv_const_smul_apply' (hf.of_le (Nat.cast_le.mpr (hik.trans hk))),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfx)]; exact hD i hi1 (hik.trans hk)
  have hcomp := norm_iteratedFDerivWithin_comp_le hg hh_cd (by exact_mod_cast hk)
    isOpen_Ioi.uniqueDiffOn hW_open.uniqueDiffOn
    (fun y hy ↦ mul_pos (inv_pos.mpr hfx) (hW_sub hy).2) hxW hCg hDh
  rw [iteratedFDerivWithin_of_isOpen _ hW_open hxW] at hcomp
  have hev : (fun y ↦ g (f y)) =ᶠ[𝓝 x] (fun y ↦ scale (f x) • g ((f x)⁻¹ * f y)) :=
    Filter.eventually_of_mem hpos_nhds fun y hy ↦ hhomog hfx hy
  have hcd_g := ((hg.contDiffAt (isOpen_Ioi.mem_nhds (by dsimp [h]; positivity : 0 < h x))).of_le
    (Nat.cast_le.mpr hk)).comp x ((hh_cd.contDiffAt (hW_open.mem_nhds hxW)).of_le
      (Nat.cast_le.mpr hk))
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  change ‖iteratedFDeriv ℝ k (fun y ↦ scale (f x) • (g ∘ h) y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hcd_g, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (hscale_nn (f x) hfx)]
  have hD_nn : 0 ≤ D ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0; · simp
    exact le_trans (by positivity) (hD k hk0 hk)
  have h1 : ‖iteratedFDeriv ℝ k (g ∘ h) x‖ ≤ (6 * Cg) * D ^ k :=
    hcomp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.factorial_le hk : (Nat.factorial k : ℝ) ≤ 6)
      ((norm_nonneg _).trans (le_max_left _ _))) hD_nn)
  exact (((mul_le_mul_of_nonneg_left h1 (hscale_nn (f x) hfx)).trans_eq
    (by ring : scale (f x) * ((6 * Cg) * D ^ k) = (6 * Cg) * scale (f x) * D ^ k)).trans
    (by gcongr; exacts [hscale_nn (f x) hfx, le_max_right _ _]))

/-- Derivative bound for `fun y ↦ Real.sqrt (f y)` up to order `3` at `x` where `0 < f x`. -/
theorem norm_iteratedFDeriv_sqrt_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : E → ℝ} {x : E}, ContDiffAt ℝ 3 f x → 0 < f x →
      ∀ {D : ℝ}, (∀ i, 1 ≤ i → i ≤ 3 → (f x)⁻¹ * ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) →
      ∀ k, k ≤ 3 → ‖iteratedFDeriv ℝ k (fun y ↦ Real.sqrt (f y)) x‖ ≤
        C * Real.sqrt (f x) * D ^ k :=
  norm_iteratedFDeriv_homog_comp_le Real.sqrt Real.sqrt
    (fun _ (hy : 0 < _) ↦ (contDiffAt_id.sqrt hy.ne').contDiffWithinAt)
    (fun _ _ ↦ Real.sqrt_nonneg _) fun {a b} ha _ ↦ by
      rw [Real.sqrt_mul (inv_nonneg.mpr ha.le), ← mul_assoc, ← Real.sqrt_mul ha.le,
        mul_inv_cancel₀ ha.ne', Real.sqrt_one, one_mul]

/-- Product derivative bounds of orders `1`, `2`, `3` from `B_k` and `C_k` bounds. -/
theorem norm_iteratedFDeriv_mul_three_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} {B₀ B₁ B₂ B₃ C₀ C₁ C₂ C₃ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hf_cd : ContDiffAt ℝ 3 f x) (hg_cd : ContDiffAt ℝ 3 g x) (hf0 : |f x| ≤ B₀)
    (hf1 : ‖fderiv ℝ f x‖ ≤ B₁) (hf2 : ‖iteratedFDeriv ℝ 2 f x‖ ≤ B₂)
    (hf3 : ‖iteratedFDeriv ℝ 3 f x‖ ≤ B₃) (hg0 : |g x| ≤ C₀) (hg1 : ‖fderiv ℝ g x‖ ≤ C₁)
    (hg2 : ‖iteratedFDeriv ℝ 2 g x‖ ≤ C₂) (hg3 : ‖iteratedFDeriv ℝ 3 g x‖ ≤ C₃) :
    ‖fderiv ℝ (fun y ↦ f y * g y) x‖ ≤ B₀ * C₁ + B₁ * C₀ ∧
    ‖iteratedFDeriv ℝ 2 (fun y ↦ f y * g y) x‖ ≤ B₀ * C₂ + 2 * B₁ * C₁ + B₂ * C₀ ∧
    ‖iteratedFDeriv ℝ 3 (fun y ↦ f y * g y) x‖ ≤
      B₀ * C₃ + 3 * B₁ * C₂ + 3 * B₂ * C₁ + B₃ * C₀ := by
  have h1 := norm_iteratedFDeriv_mul_le_of_contDiffAt (k := 1)
    (hf_cd.of_le (show (1 : ℕ∞ω) ≤ 3 by decide)) (hg_cd.of_le (show (1 : ℕ∞ω) ≤ 3 by decide))
  have h2 := norm_iteratedFDeriv_mul_le_of_contDiffAt (k := 2)
    (hf_cd.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)) (hg_cd.of_le (show (2 : ℕ∞ω) ≤ 3 by decide))
  have h3 := norm_iteratedFDeriv_mul_le_of_contDiffAt (k := 3) hf_cd hg_cd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_self, show (2 : ℕ).choose 1 = 2 from rfl,
    show (3 : ℕ).choose 1 = 3 from rfl, show (3 : ℕ).choose 2 = 3 from rfl, Nat.cast_one,
    Nat.cast_ofNat, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
    norm_iteratedFDeriv_one, mul_assoc] at h1 h2 h3
  exact ⟨h1.trans (add_le_add (mul_le_mul hf0 hg1 (norm_nonneg _) hB₀)
      (mul_le_mul hf1 hg0 (abs_nonneg _) hB₁)),
    h2.trans ((add_le_add (add_le_add (mul_le_mul hf0 hg2 (norm_nonneg _) hB₀)
      (mul_le_mul_of_nonneg_left (mul_le_mul hf1 hg1 (norm_nonneg _) hB₁) zero_le_two))
      (mul_le_mul hf2 hg0 (abs_nonneg _) hB₂)).trans_eq (by ring)),
    h3.trans ((add_le_add (add_le_add (add_le_add (mul_le_mul hf0 hg3 (norm_nonneg _) hB₀)
      (mul_le_mul_of_nonneg_left (mul_le_mul hf1 hg2 (norm_nonneg _) hB₁) (by positivity)))
      (mul_le_mul_of_nonneg_left (mul_le_mul hf2 hg1 (norm_nonneg _) hB₂) (by positivity)))
      (mul_le_mul hf3 hg0 (abs_nonneg _) ((norm_nonneg _).trans hf3))).trans_eq (by ring))⟩

/-- Product derivative bounds of orders `2` and `3` from `C₁ * R ^ m` and `C₂ * R ^ m` bounds. -/
theorem norm_iteratedFDeriv_mul_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} {C₁ C₂ R : ℝ} (hC₁ : 0 ≤ C₁) (hR : 0 ≤ R)
    (hf_cd : ContDiffAt ℝ 3 f x) (hg_cd : ContDiffAt ℝ 3 g x)
    (hf : ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ C₁ * R ^ m)
    (hg : ∀ m ≤ 3, ‖iteratedFDeriv ℝ m g x‖ ≤ C₂ * R ^ m) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ f y * g y) x‖ ≤ 4 * C₁ * C₂ * R ^ 2 ∧
    ‖iteratedFDeriv ℝ 3 (fun y ↦ f y * g y) x‖ ≤ 8 * C₁ * C₂ * R ^ 3 := by
  have h := norm_iteratedFDeriv_mul_three_bounds hC₁ (mul_nonneg hC₁ hR) (by positivity)
    hf_cd hg_cd (by simpa [norm_iteratedFDeriv_zero] using hf 0 (by decide))
    (by simpa [norm_iteratedFDeriv_one] using hf 1 (by decide)) (hf 2 (by decide))
    (hf 3 (by decide)) (by simpa [norm_iteratedFDeriv_zero] using hg 0 (by decide))
    (by simpa [norm_iteratedFDeriv_one] using hg 1 (by decide)) (hg 2 (by decide))
    (hg 3 (by decide))
  exact ⟨h.2.1.trans_eq (by ring), h.2.2.trans_eq (by ring)⟩

/-- Derivative bound for `fun y ↦ (f y)⁻¹` up to order `3` at `x` where `0 < f x`. -/
theorem norm_iteratedFDeriv_inv_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : E → ℝ} {x : E}, ContDiffAt ℝ 3 f x → 0 < f x →
      ∀ {D : ℝ}, (∀ i, 1 ≤ i → i ≤ 3 → (f x)⁻¹ * ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) →
      ∀ k, k ≤ 3 → ‖iteratedFDeriv ℝ k (fun y ↦ (f y)⁻¹) x‖ ≤ C * (f x)⁻¹ * D ^ k :=
  norm_iteratedFDeriv_homog_comp_le Inv.inv Inv.inv
    (fun _ (hy : 0 < _) ↦ (contDiffAt_id.inv hy.ne').contDiffWithinAt)
    (fun _ ht ↦ inv_nonneg.mpr ht.le) fun {a b} ha _ ↦ by field_simp
end HigherOrderBounds

section CutoffStageZero
/-- Smoothness, support, and `C^0`–`C^3` bounds for the base stage-zero amplitude `a₀`. -/
theorem cutoffStageZero_amp_props {n : ℕ} {Mψ : ℝ} (hMψ : 1 ≤ Mψ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ},
      IsOpen Ω → ContinuousOn ψ (closure Ω) → ContDiffOn ℝ 1 ψ Ω →
      (∀ z ∈ frontier Ω, ψ z = 0) → (∀ x ∈ Ω, |ψ x| ≤ Mψ ∧ ‖fderiv ℝ ψ x‖ ≤ Mψ) →
      ∀ {σ δ₁ : ℝ}, 0 < σ → σ ≤ 1 / 6 → 0 < δ₁ → δ₁ ≤ σ →
      let l₀ := σ * δ₁ / (8 * Mψ); let tildeψ := mollifyScalar l₀ (Ω.indicator ψ)
      let η₁ := levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ
      let a₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ η₁ x * Real.sqrt (max 0 (tildeψ x - δ₁))
      ContDiff ℝ ∞ a₀ ∧ (∃ K_supp ⊆ Ω, IsClosed K_supp ∧ ∀ x ∈ closure Ω \ K_supp, a₀ x = 0) ∧
      (∀ x ∈ Ω, ψ x ≤ (5 / 4 : ℝ) * δ₁ → a₀ =ᶠ[𝓝 x] 0) ∧
      (∀ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₁ → a₀ x = 0 ∧ fderiv ℝ a₀ x = 0) ∧
      (∀ x ∈ Ω, (5 / 4 : ℝ) * δ₁ < ψ x →
        Metric.closedBall x l₀ ⊆ Ω ∧ (11 / 48 : ℝ) * δ₁ ≤ tildeψ x - δ₁ ∧
        |ψ x - tildeψ x| ≤ σ * δ₁ / 8 ∧ |a₀ x| ≤ A ∧
        ‖fderiv ℝ a₀ x‖ ≤ A * δ₁ ^ (-(1 / 2 : ℝ)) ∧ |a₀ x| * ‖fderiv ℝ a₀ x‖ ≤ A ∧
        ‖iteratedFDeriv ℝ 2 a₀ x‖ ≤ A * (σ * δ₁)⁻¹ ^ 2 ∧
        ‖iteratedFDeriv ℝ 3 a₀ x‖ ≤ A * (σ * δ₁)⁻¹ ^ 3) := by
  classical
  obtain ⟨Cm, _, hCm⟩ := exists_bumpCm_bound n
  obtain ⟨C_sqrt, _, hsqrt_bnd⟩ := norm_iteratedFDeriv_sqrt_comp_le (E := EuclideanSpace ℝ (Fin n))
  let C_D := 320 * Cm; let C₁ := Cm * (8 * Mψ) ^ 3
  let C₂ := max (Real.sqrt Mψ) (max (2 * Cm * Mψ) (C_sqrt * Real.sqrt Mψ * (C_D * Mψ) ^ 3))
  let A := max 1 (max C₂ (max (8 * Cm * Real.sqrt 2 * Mψ + 2 * Cm * Mψ)
    (max ((16 * Cm + Cm) * Mψ) (8 * C₁ * C₂))))
  refine ⟨A, le_max_left _ _,
    fun {Ω ψ} hΩ_open hψ_cont hψ_cd hbdry hψ_bnd {σ δ₁} hσ0 hσ hδ₁ _ ↦ ?_⟩
  intro l₀ tildeψ η₁ a₀; have hMψ_pos : 0 < Mψ := zero_lt_one.trans_le hMψ
  have hl₀_pos : 0 < l₀ := by positivity
  have ha_cut : 0 < (3 / 2 : ℝ) * δ₁ := by positivity
  have hab_cut : (3 / 2 : ℝ) * δ₁ < 2 * δ₁ := by linarith
  have hba_cut : 2 * δ₁ - (3 / 2 : ℝ) * δ₁ ≤ 2 * ((3 / 2 : ℝ) * δ₁) := by linarith
  have hη₁_cd := contDiff_levelSetCutoff hΩ_open hψ_cd hMψ_pos ha_cut hab_cut
  have htψ_cd := contDiff_mollifyScalar hl₀_pos (locallyIntegrable_indicator_open_of_bounded
    hΩ_open hψ_cd.continuousOn ⟨Mψ, fun x hx ↦ by simpa [Real.norm_eq_abs] using (hψ_bnd x hx).1⟩)
  have hball_of : ∀ {x}, x ∈ Ω → (5 / 4 : ℝ) * δ₁ < ψ x → Metric.closedBall x l₀ ⊆ Ω ∧
      (11 / 48 : ℝ) * δ₁ ≤ tildeψ x - δ₁ ∧ |ψ x - tildeψ x| ≤ σ * δ₁ / 8 := fun {x} hxΩ hxψ ↦ by
    have hsub := ball_subset_of_pos_on_and_zero_frontier hΩ_open hψ_cont hψ_cd hbdry hMψ_pos
      (fun z hz ↦ (hψ_bnd z hz).2) hxΩ (by positivity : 0 < (5 / 4 : ℝ) * δ₁) hxψ.le
    have hball : Metric.closedBall x l₀ ⊆ Ω := fun y hy ↦ hsub.1 (Metric.closedBall_subset_ball
      (by dsimp only [l₀]; rw [div_lt_div_iff₀ (by positivity) hMψ_pos]
          nlinarith [mul_pos hδ₁ hMψ_pos]) hy)
    have herr : |ψ x - tildeψ x| ≤ σ * δ₁ / 8 := by
      dsimp only [tildeψ]; rw [(mollifyScalar_indicator_eventuallyEq ψ hl₀_pos hΩ_open
        hball).self_of_nhds, abs_sub_comm]
      have hMl : Mψ * l₀ = σ * δ₁ / 8 := by dsimp only [l₀]; field_simp [hMψ_pos.ne']
      linarith [abs_mollifyScalar_sub_le_of_fderiv hl₀_pos hΩ_open hball hψ_cd
        (fun z hz ↦ (hψ_bnd z (hball hz)).2)]
    exact ⟨hball, by have : σ * δ₁ / 8 ≤ δ₁ / 48 := by nlinarith
                     linarith [(abs_le.mp herr).2], herr⟩
  have hU_open : IsOpen {y ∈ Ω | (5 / 4 : ℝ) * δ₁ < ψ y} :=
    hψ_cd.continuousOn.isOpen_inter_preimage hΩ_open isOpen_Ioi
  have hzero_lt : ∀ x ∈ Ω, ψ x ≤ (5 / 4 : ℝ) * δ₁ → a₀ =ᶠ[𝓝 x] 0 := fun x _ hx ↦ by
    filter_upwards [levelSetCutoff_eq_zero_eventually_of_lt hΩ_open hψ_cont hψ_cd hbdry
      hMψ_pos (fun z hz ↦ (hψ_bnd z hz).2) ha_cut hab_cut (Or.inr (by linarith))] with y hy
    dsimp only [a₀, η₁]; rw [hy, Pi.zero_apply, zero_mul]
  have hsmooth : ContDiff ℝ ∞ a₀ :=
    contDiff_iff_contDiffAt.mpr fun x ↦ by
      by_cases hx : x ∈ Ω ∧ (5 / 4 : ℝ) * δ₁ < ψ x
      · exact (hη₁_cd.contDiffAt.mul ((htψ_cd.contDiffAt.sub (contDiffAt_const (c := δ₁))).sqrt
          (by linarith [(hball_of hx.1 hx.2).2.1]))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy ↦ by
            simp only [a₀, η₁, tildeψ,
              max_eq_right (by linarith [(hball_of hy.1 hy.2).2.1] : 0 ≤ tildeψ y - δ₁)])
      · have hx_lt : x ∉ Ω ∨ ψ x < (3 / 2 : ℝ) * δ₁ :=
          if hxΩ : x ∈ Ω then Or.inr (by push Not at hx; linarith [hx hxΩ]) else Or.inl hxΩ
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          ((levelSetCutoff_eq_zero_eventually_of_lt hΩ_open hψ_cont hψ_cd hbdry hMψ_pos
            (fun z hz ↦ (hψ_bnd z hz).2) ha_cut hab_cut hx_lt).mono
            fun y hy ↦ by dsimp only [a₀, η₁]; rw [hy, Pi.zero_apply, zero_mul])
  have hsupp : ∃ K_supp ⊆ Ω, IsClosed K_supp ∧ ∀ x ∈ closure Ω \ K_supp, a₀ x = 0 :=
    ⟨{x ∈ Ω | (3 / 2 : ℝ) * δ₁ ≤ ψ x}, fun _ hx ↦ hx.1,
      isClosed_inter_preimage_Ici hΩ_open hψ_cont hbdry ha_cut, fun x hx ↦ by
        have hx_le : x ∉ Ω ∨ ψ x ≤ (3 / 2 : ℝ) * δ₁ :=
          if hxΩ : x ∈ Ω then Or.inr (le_of_not_ge fun hge ↦ hx.2 ⟨hxΩ, hge⟩) else Or.inl hxΩ
        dsimp only [a₀, η₁]; rw [levelSetCutoff_eq_zero_of_le hΩ_open hψ_cont hψ_cd hbdry hMψ_pos
          (fun z hz ↦ (hψ_bnd z hz).2) ha_cut hab_cut hx_le, zero_mul]⟩
  have hzero_le : ∀ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₁ → a₀ x = 0 ∧ fderiv ℝ a₀ x = 0 :=
    fun x hxΩ hxle ↦ by
    have hη0 := levelSetCutoff_eq_zero_of_le hΩ_open hψ_cont hψ_cd hbdry hMψ_pos
      (fun z hz ↦ (hψ_bnd z hz).2) ha_cut hab_cut (Or.inr hxle)
    refine ⟨by dsimp only [a₀, η₁]; rw [hη0, zero_mul], ?_⟩
    by_cases hlt : ψ x ≤ (5 / 4 : ℝ) * δ₁; · rw [(hzero_lt x hxΩ hlt).fderiv_eq]; simp
    push Not at hlt; have hs_low := (hball_of hxΩ hlt).2.1
    have hev : a₀ =ᶠ[𝓝 x] fun y ↦ η₁ y * Real.sqrt (tildeψ y - δ₁) :=
      Filter.eventually_of_mem (hU_open.mem_nhds ⟨hxΩ, hlt⟩) fun y hy ↦ by
        simp only [a₀, max_eq_right (by linarith [(hball_of hy.1 hy.2).2.1] : 0 ≤ tildeψ y - δ₁)]
    rw [hev.fderiv_eq]
    exact (((hη₁_cd.differentiable (by simp)) x).hasFDerivAt.mul'
      ((((htψ_cd.contDiffAt (x := x)).sub contDiffAt_const).sqrt
        (ne_of_gt (by linarith only [hs_low, hδ₁] : 0 < tildeψ x - δ₁))).differentiableAt
          (by simp)).hasFDerivAt).fderiv.trans
      (by rw [hη0, fderiv_eq_zero_of_nonneg_eq_zero
        (levelSetCutoff_nonneg Ω ψ hMψ_pos ha_cut hab_cut) hη0, zero_smul, smul_zero, add_zero])
  refine ⟨hsmooth, hsupp, hzero_lt, hzero_le, fun x hxΩ hxgt ↦ ?_⟩
  obtain ⟨hball, hs_low, herr⟩ := hball_of hxΩ hxgt; refine ⟨hball, hs_low, herr, ?_⟩
  let s := fun y ↦ tildeψ y - δ₁; have hs_pos : 0 < s x := by dsimp only [s]; linarith
  have hmoll_eq := mollifyScalar_indicator_eventuallyEq ψ hl₀_pos hΩ_open hball
  have hs_le : s x ≤ Mψ := by
    have hle : |tildeψ x| ≤ Mψ := by
      dsimp only [tildeψ]; rw [hmoll_eq.self_of_nhds]
      exact abs_mollifyScalar_le hl₀_pos fun y hy ↦ (hψ_bnd y (hball hy)).1
    dsimp only [s]; linarith [(abs_le.mp hle).2]
  have hev_a : a₀ =ᶠ[𝓝 x] fun y ↦ η₁ y * Real.sqrt (s y) :=
    Filter.eventually_of_mem (hU_open.mem_nhds ⟨hxΩ, hxgt⟩) fun y hy ↦ by
      simp only [a₀, s, max_eq_right (by linarith [(hball_of hy.1 hy.2).2.1] : 0 ≤ tildeψ y - δ₁)]
  have hs_cd : ContDiffAt ℝ 3 s x := (htψ_cd.contDiffAt.sub contDiffAt_const).of_le (by simp)
  have hsqrt_s_cd := hs_cd.sqrt hs_pos.ne'; have hη_cd : ContDiffAt ℝ 3 η₁ x :=
    hη₁_cd.contDiffAt.of_le (by simp)
  have hη_abs : |η₁ x| ≤ 1 := abs_le.mpr
    ⟨by linarith [levelSetCutoff_nonneg Ω ψ hMψ_pos ha_cut hab_cut x],
     levelSetCutoff_le_one Ω ψ hMψ_pos ha_cut hab_cut x⟩
  have hσ_le1 : σ ≤ 1 := hσ.trans (by norm_num); have hσδ_pos : 0 < σ * δ₁ := mul_pos hσ0 hδ₁
  let R₀ := (σ * δ₁)⁻¹; have hR₀_pos : 0 < R₀ := inv_pos.mpr hσδ_pos
  have hδ_R₀ : δ₁⁻¹ ≤ R₀ := inv_anti₀ hσδ_pos (mul_le_of_le_one_left hδ₁.le hσ_le1)
  have hη_der : ∀ m ≤ 3, ‖iteratedFDeriv ℝ m η₁ x‖ ≤ Cm * (8 * Mψ / δ₁) ^ m := fun m hm3 ↦ by
    have h := norm_iteratedFDeriv_levelSetCutoff_le hΩ_open hψ_cd hMψ_pos ha_cut hab_cut hba_cut m x
    have hpow : ((2 * δ₁ - (3 / 2 : ℝ) * δ₁) / (4 * Mψ)) ^ (-(m : ℝ)) = (8 * Mψ / δ₁) ^ m := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
      congr 1; field_simp [hMψ_pos.ne', hδ₁.ne']; ring
    exact (hpow ▸ h).trans (mul_le_mul_of_nonneg_right (hCm m hm3) (by positivity))
  have hη_C₁ : ∀ m ≤ 3, ‖iteratedFDeriv ℝ m η₁ x‖ ≤ C₁ * R₀ ^ m := fun m hm ↦ by
    have h8 : (8 * Mψ) ^ m ≤ (8 * Mψ) ^ 3 := pow_le_pow_right₀ (by linarith) hm
    exact (by simpa [div_eq_mul_inv, mul_pow, mul_assoc] using hη_der m hm :
      ‖iteratedFDeriv ℝ m η₁ x‖ ≤ Cm * (8 * Mψ) ^ m * δ₁⁻¹ ^ m).trans (by dsimp only [C₁]; gcongr)
  have hev_s : s =ᶠ[𝓝 x] fun y ↦ mollifyScalar l₀ ψ y - δ₁ :=
    hmoll_eq.mono fun y hy ↦ by dsimp only [s, tildeψ]; rw [hy]
  have hmoll_cd : ContDiffAt ℝ 3 (mollifyScalar l₀ ψ) x :=
    (htψ_cd.contDiffAt.congr_of_eventuallyEq hmoll_eq.symm).of_le (by simp)
  have hs_d : ∀ m ≤ 2, ‖iteratedFDeriv ℝ (m + 1) s x‖ ≤ Cm * Mψ * (8 * Mψ * R₀) ^ m :=
    fun m hm2 ↦ by
    have hm13 : (1 + m : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show 1 + m ≤ 3 by omega)
    rw [Nat.add_comm m 1, (hev_s.iteratedFDeriv ℝ (1 + m)).eq_of_nhds,
      show (fun y ↦ mollifyScalar l₀ ψ y - δ₁) = mollifyScalar l₀ ψ + fun _ ↦ -δ₁ from
        funext fun _ ↦ sub_eq_add_neg _ _,
      iteratedFDeriv_add_apply (hmoll_cd.of_le hm13) contDiffAt_const,
      iteratedFDeriv_const_of_ne (n := 1 + m) (by omega), Pi.zero_apply, add_zero]
    have hm1 := norm_iteratedFDeriv_mollifyScalar_add_le 1 m hl₀_pos hΩ_open hball hψ_cd
      fun y hy ↦ by rw [norm_iteratedFDeriv_one]; exact (hψ_bnd y (hball hy)).2
    have hpow : l₀ ^ (-(m : ℝ)) = (8 * Mψ * R₀) ^ m := by
      rw [Real.rpow_neg hl₀_pos.le, Real.rpow_natCast, ← inv_pow]; congr 1
      dsimp only [l₀, R₀]; field_simp
    exact (hpow ▸ hm1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCm m (by omega)) hMψ_pos.le) (by positivity))
  have hs_d1 : ‖fderiv ℝ s x‖ ≤ Cm * Mψ := by
    simpa [norm_iteratedFDeriv_one] using hs_d 0 (by decide)
  have hD_cond : ∀ i, 1 ≤ i → i ≤ 3 → (s x)⁻¹ * ‖iteratedFDeriv ℝ i s x‖ ≤ (C_D * Mψ * R₀) ^ i :=
    fun i hi1 hi3 ↦ by
      have hsi := hs_d (i - 1) (by omega); rw [Nat.sub_add_cancel hi1] at hsi
      have hC1 : 1 ≤ C_D := by dsimp only [C_D]; linarith
      have hs_inv : (s x)⁻¹ ≤ 5 * R₀ := (inv_anti₀ (by positivity) hs_low).trans
        ((by rw [mul_inv]; ring : ((11 / 48 : ℝ) * δ₁)⁻¹ = (48 / 11 : ℝ) * δ₁⁻¹).le.trans
          (mul_le_mul (by norm_num) hδ_R₀ (by positivity) (by norm_num)))
      have hcoeff : 5 * Cm * 8 ^ (i - 1) ≤ C_D ^ i := by
        interval_cases i
        · simp [C_D]; linarith
        · exact (show 5 * Cm * 8 ^ (2 - 1) ≤ C_D by dsimp [C_D]; norm_num; linarith).trans
            (le_self_pow₀ hC1 (n := 2) (by decide))
        · exact (show 5 * Cm * 8 ^ (3 - 1) ≤ C_D by dsimp [C_D]; norm_num; linarith).trans
            (le_self_pow₀ hC1 (n := 3) (by decide))
      have halg : (5 * R₀) * (Cm * Mψ * (8 * Mψ * R₀) ^ (i - 1)) =
          (5 * Cm * 8 ^ (i - 1)) * Mψ ^ i * R₀ ^ i := by
        rw [mul_pow, mul_pow, show (5 * R₀) * (Cm * Mψ * (8 ^ (i - 1) * Mψ ^ (i - 1) *
          R₀ ^ (i - 1))) = (5 * Cm * 8 ^ (i - 1)) * (Mψ * Mψ ^ (i - 1)) * (R₀ * R₀ ^ (i - 1))
          by ring, ← pow_succ' Mψ, ← pow_succ' R₀, Nat.sub_add_cancel hi1]
      have hpow_le : (5 * Cm * 8 ^ (i - 1)) * Mψ ^ i * R₀ ^ i ≤ (C_D * Mψ * R₀) ^ i := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hMψ_pos.le i)) (pow_nonneg hR₀_pos.le i)
      exact ((mul_le_mul hs_inv hsi (norm_nonneg _) (by positivity)).trans_eq halg).trans hpow_le
  have hsqrt_s_d1_eq := ((hs_cd.differentiableAt (by decide)).hasFDerivAt.sqrt hs_pos.ne').fderiv
  have hsqrt_s_d1 : ‖fderiv ℝ (fun y ↦ Real.sqrt (s y)) x‖ ≤ 2 * Cm * Mψ * δ₁ ^ (-(1 / 2 : ℝ)) := by
    rw [show fderiv ℝ (fun y ↦ Real.sqrt (s y)) x = (1 / (2 * Real.sqrt (s x))) • fderiv ℝ s x from
      hsqrt_s_d1_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h11 : (1 / 4 : ℝ) * δ₁ ^ (1 / 2 : ℝ) ≤ Real.sqrt ((11 / 48 : ℝ) * δ₁) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hden : 1 / (2 * Real.sqrt (s x)) ≤ 2 * δ₁ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hδ₁.le, ← one_div]
      exact (one_div_le_one_div_of_le (by positivity : 0 < 2 * ((1 / 4 : ℝ) * δ₁ ^ (1 / 2 : ℝ)))
        (by linarith [Real.sqrt_le_sqrt hs_low])).trans_eq (by ring)
    exact (mul_le_mul hden hs_d1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsqrt_C₂ : ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (fun y ↦ Real.sqrt (s y)) x‖ ≤ C₂ * R₀ ^ m :=
    fun m hm3 ↦ by
    have hpow : (C_D * Mψ) ^ m ≤ (C_D * Mψ) ^ 3 :=
      pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by dsimp [C_D]; linarith) hMψ) hm3
    exact (hsqrt_bnd hs_cd hs_pos hD_cond m hm3).trans ((by rw [mul_pow, ← mul_assoc]; gcongr :
      C_sqrt * Real.sqrt (s x) * (C_D * Mψ * R₀) ^ m ≤
        C_sqrt * Real.sqrt Mψ * (C_D * Mψ) ^ 3 * R₀ ^ m).trans
      (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)))
  have ha0_bnd : |a₀ x| ≤ A := by
    dsimp only [a₀]; rw [max_eq_right hs_pos.le, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hη_abs (Real.sqrt_le_sqrt hs_le) (Real.sqrt_nonneg _) zero_le_one).trans
      ((by rw [one_mul]; exact le_max_left _ _ : 1 * Real.sqrt Mψ ≤ C₂).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
  have hprod_d1 : ‖fderiv ℝ a₀ x‖ ≤
      |η₁ x| * ‖fderiv ℝ (fun y ↦ Real.sqrt (s y)) x‖ + ‖fderiv ℝ η₁ x‖ * Real.sqrt (s x) := by
    rw [hev_a.fderiv_eq]; exact (norm_iteratedFDeriv_mul_three_bounds (abs_nonneg _)
      (norm_nonneg _) (norm_nonneg _) hη_cd hsqrt_s_cd le_rfl le_rfl le_rfl le_rfl
      (abs_of_nonneg (Real.sqrt_nonneg _)).le le_rfl le_rfl le_rfl).1
  have hη_s_prod : ‖fderiv ℝ η₁ x‖ * s x ≤ 16 * Cm * Mψ ∧
      ‖fderiv ℝ η₁ x‖ * Real.sqrt (s x) ≤ 8 * Cm * Real.sqrt 2 * Mψ * δ₁ ^ (-(1 / 2 : ℝ)) := by
    by_cases h2 : 2 * δ₁ < ψ x
    · rw [fderiv_eq_zero_of_le_one_eq_one (levelSetCutoff_le_one Ω ψ hMψ_pos ha_cut hab_cut)
        (levelSetCutoff_eq_one_of_ge hΩ_open hψ_cont hψ_cd hbdry hMψ_pos
          (fun z hz ↦ (hψ_bnd z hz).2) ha_cut hab_cut hxΩ h2.le), norm_zero, zero_mul, zero_mul]
      exact ⟨by positivity, by positivity⟩
    · push Not at h2; have hσd : σ * δ₁ / 8 ≤ δ₁ := by nlinarith
      have hs_le2 : s x ≤ 2 * δ₁ := by dsimp only [s]; linarith [(abs_le.mp herr).1]
      have hη_d1 : ‖fderiv ℝ η₁ x‖ ≤ Cm * (8 * Mψ / δ₁) := by
        simpa [norm_iteratedFDeriv_one] using hη_der 1 (by decide)
      have hsq : Real.sqrt (s x) ≤ Real.sqrt 2 * δ₁ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hs_le2
      have hrp : δ₁⁻¹ * δ₁ ^ (1 / 2 : ℝ) = δ₁ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hδ₁]; congr 1; norm_num
      exact ⟨(mul_le_mul hη_d1 hs_le2 hs_pos.le (by positivity)).trans_eq
        (by field_simp [hδ₁.ne']; ring),
        (mul_le_mul (by simpa [div_eq_mul_inv] using hη_d1) hsq (Real.sqrt_nonneg _)
          (by positivity)).trans_eq (by rw [← hrp]; ring)⟩
  have ha1_bnd : ‖fderiv ℝ a₀ x‖ ≤ A * δ₁ ^ (-(1 / 2 : ℝ)) :=
    (hprod_d1.trans (add_le_add (mul_le_mul hη_abs hsqrt_s_d1 (norm_nonneg _) zero_le_one)
      hη_s_prod.2)).trans ((by ring : 1 * (2 * Cm * Mψ * δ₁ ^ (-(1 / 2 : ℝ))) +
        8 * Cm * Real.sqrt 2 * Mψ * δ₁ ^ (-(1 / 2 : ℝ)) =
        (8 * Cm * Real.sqrt 2 * Mψ + 2 * Cm * Mψ) * δ₁ ^ (-(1 / 2 : ℝ))) ▸
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _))) (by positivity))
  have ha01_bnd : |a₀ x| * ‖fderiv ℝ a₀ x‖ ≤ A := by
    have h2 : Real.sqrt (s x) * ‖fderiv ℝ (fun y ↦ Real.sqrt (s y)) x‖ ≤ Cm * Mψ := by
      rw [show fderiv ℝ (fun y ↦ Real.sqrt (s y)) x = (1 / (2 * Real.sqrt (s x))) • fderiv ℝ s x
        from hsqrt_s_d1_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact ((by field_simp [(Real.sqrt_pos.mpr hs_pos).ne'] :
        Real.sqrt (s x) * (1 / (2 * Real.sqrt (s x)) * ‖fderiv ℝ s x‖) =
          (1 / 2 : ℝ) * ‖fderiv ℝ s x‖).le).trans (by nlinarith [hs_d1, norm_nonneg (fderiv ℝ s x)])
    rw [show |a₀ x| = |η₁ x| * Real.sqrt (s x) by
      dsimp only [a₀]; rw [max_eq_right hs_pos.le, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]]
    have hm := mul_le_mul_of_nonneg_left hprod_d1 (by positivity : 0 ≤ |η₁ x| * Real.sqrt (s x))
    have halg : |η₁ x| * Real.sqrt (s x) *
        (|η₁ x| * ‖fderiv ℝ (fun y ↦ Real.sqrt (s y)) x‖ + ‖fderiv ℝ η₁ x‖ * Real.sqrt (s x)) =
        |η₁ x| * (‖fderiv ℝ η₁ x‖ * s x) +
        |η₁ x| ^ 2 * (Real.sqrt (s x) * ‖fderiv ℝ (fun y ↦ Real.sqrt (s y)) x‖) := by
      calc |η₁ x| * Real.sqrt (s x) *
            (|η₁ x| * ‖fderiv ℝ (fun y ↦ Real.sqrt (s y)) x‖ + ‖fderiv ℝ η₁ x‖ * Real.sqrt (s x))
          = |η₁ x| * (‖fderiv ℝ η₁ x‖ * (Real.sqrt (s x) * Real.sqrt (s x))) +
            |η₁ x| ^ 2 * (Real.sqrt (s x) * ‖fderiv ℝ (fun y ↦ Real.sqrt (s y)) x‖) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hs_pos.le]
    exact (hm.trans_eq halg).trans ((add_le_add
      (mul_le_mul hη_abs hη_s_prod.1 (by positivity) zero_le_one)
      (mul_le_mul (pow_le_one₀ (abs_nonneg _) hη_abs (n := 2)) h2
        (by positivity) zero_le_one)).trans
      ((by ring : 1 * (16 * Cm * Mψ) + 1 * (Cm * Mψ) = (16 * Cm + Cm) * Mψ).le.trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _))))))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  obtain ⟨hm2, hm3⟩ :=
    norm_iteratedFDeriv_mul_rpow_le hC₁_nn hR₀_pos.le hη_cd hsqrt_s_cd hη_C₁ hsqrt_C₂
  have hA8 : 8 * C₁ * C₂ ≤ A := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h48 : 4 * C₁ * C₂ ≤ 8 * C₁ * C₂ := by have := mul_nonneg hC₁_nn hC₂_nn; linarith
  exact ⟨ha0_bnd, ha1_bnd, ha01_bnd, (hev_a.iteratedFDeriv ℝ 2).eq_of_nhds ▸
    hm2.trans (mul_le_mul_of_nonneg_right (h48.trans hA8) (sq_nonneg R₀)),
    (hev_a.iteratedFDeriv ℝ 3).eq_of_nhds ▸
    hm3.trans (mul_le_mul_of_nonneg_right hA8 (pow_nonneg hR₀_pos.le 3))⟩
end CutoffStageZero

section CorrugationIterBounds
/-- Unified step-by-step corrugation bounds for both the stage-zero and inductive cut-off stages. -/
theorem cutoff_corrugation_iter_bounds {n N : ℕ} {a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin n)} {μ : Fin N → ℝ} {μ_step : Fin (N + 1) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ} {w₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {α₀ R q Mv1 Mv2 Mv3_lin Mw2 : ℝ}
    (hα : 0 ≤ α₀) (hR : 0 < R) (hq1 : q ≤ 1) (hMv1 : 0 ≤ Mv1) (hMv2 : 0 ≤ Mv2) (hMv3 : 0 ≤ Mv3_lin)
    (hMw2 : 0 ≤ Mw2) (hξ : ∀ i, ‖ξ i‖ ≤ 1) (hμ1 : ∀ i, 1 ≤ μ i) (hμ_inv : ∀ i, (μ i)⁻¹ ≤ q * R⁻¹)
    (hR_le_μ : ∀ i, R ≤ μ i) (hμ_step0 : 0 ≤ μ_step 0) (hμ_succ : ∀ i : Fin N, μ_step i.succ = μ i)
    (hμ_cast : ∀ i : Fin N, μ_step i.castSucc ≤ μ i) (ha_cd : ∀ i, ContDiffAt ℝ 3 (a i) x)
    (hv₀_cd : ContDiffAt ℝ 3 v₀ x) (hw₀_cd : ContDiffAt ℝ 2 w₀ x) (hv₀1 : ‖fderiv ℝ v₀ x‖ ≤ Mv1)
    (hv₀2 : ‖iteratedFDeriv ℝ 2 v₀ x‖ ≤ Mv2 * μ_step 0)
    (hv₀3 : ∀ i : Fin N, ‖iteratedFDeriv ℝ 3 v₀ x‖ ≤ Mv3_lin * μ i)
    (hw₀2 : ‖iteratedFDeriv ℝ 2 w₀ x‖ ≤ Mw2 * μ_step 0) (ha0 : ∀ i, |a i x| ≤ α₀)
    (ha1 : ∀ i, ‖fderiv ℝ (a i) x‖ ≤ α₀ * R) (ha2 : ∀ i, ‖iteratedFDeriv ℝ 2 (a i) x‖ ≤ α₀ * R ^ 2)
    (ha3 : ∀ i, ‖iteratedFDeriv ℝ 3 (a i) x‖ ≤ α₀ * R ^ 3) (k : Fin (N + 1)) :
    let B1 := Mv1 + 4 * (N : ℝ) * α₀; let B2 := Mv2 + 48 * (N : ℝ) * α₀
    let Bw0 := α₀ * B1 + α₀ ^ 2; let Bw1 := 2 * (2 * α₀ * B1 + α₀ * B2 + 2 * α₀ ^ 2)
    let Bw2 := 16 * (3 * α₀ * B1 + 2 * α₀ * B2 + α₀ * ((N : ℝ) * (512 * α₀) + Mv3_lin) + 4 * α₀ ^ 2)
    ContDiffAt ℝ 3 (corrugationStepPair a ξ μ v₀ w₀ k).1 x ∧
    ContDiffAt ℝ 2 (corrugationStepPair a ξ μ v₀ w₀ k).2 x ∧
    |(corrugationStepPair a ξ μ v₀ w₀ k).1 x - v₀ x| ≤ (k.1 : ℝ) * α₀ * q * R⁻¹ ∧
    ‖fderiv ℝ (fun y ↦ (corrugationStepPair a ξ μ v₀ w₀ k).1 y - v₀ y) x‖ ≤ (k.1 : ℝ) * (4 * α₀) ∧
    ‖iteratedFDeriv ℝ 2 (corrugationStepPair a ξ μ v₀ w₀ k).1 x‖ ≤
      (Mv2 + (k.1 : ℝ) * (48 * α₀)) * μ_step k ∧
    ‖iteratedFDeriv ℝ 3 (fun y ↦ (corrugationStepPair a ξ μ v₀ w₀ k).1 y - v₀ y) x‖ ≤
      (k.1 : ℝ) * (512 * α₀) * μ_step k ^ 2 ∧
    ‖(corrugationStepPair a ξ μ v₀ w₀ k).2 x - w₀ x‖ ≤ (k.1 : ℝ) * Bw0 * q * R⁻¹ ∧
    ‖fderiv ℝ (fun y ↦ (corrugationStepPair a ξ μ v₀ w₀ k).2 y - w₀ y) x‖ ≤ (k.1 : ℝ) * Bw1 ∧
    ‖iteratedFDeriv ℝ 2 (corrugationStepPair a ξ μ v₀ w₀ k).2 x‖ ≤
      (Mw2 + (k.1 : ℝ) * Bw2) * μ_step k := by
  intro B1 B2 Bw0 Bw1 Bw2; have hst_nn : ∀ j : Fin (N + 1), 0 ≤ μ_step j := fun j ↦ by
    cases j using Fin.cases with | zero => exact hμ_step0 | succ i =>
      rw [hμ_succ i]; exact zero_le_one.trans (hμ1 i)
  obtain ⟨U, hU_nhds, hU_v⟩ := hv₀_cd.contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
  obtain ⟨Uw, hUw_nhds, hUw_w⟩ := hw₀_cd.contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
  choose V hV_nhds hV_cd using fun i ↦ (ha_cd i).contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
  obtain ⟨W, hW_sub, hW_open, hxW⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hU_nhds hUw_nhds) (Filter.iInter_mem.mpr hV_nhds))
  have hreg_step : ∀ j : Fin (N + 1), ContDiffAt ℝ 3 (corrugationStepPair a ξ μ v₀ w₀ j).1 x ∧
      ContDiffAt ℝ 2 (corrugationStepPair a ξ μ v₀ w₀ j).2 x := fun j ↦ by
    have hreg := contDiffOn_corrugationStepPair_three_two hW_open ξ μ
      (fun i ↦ (hV_cd i).mono fun _ hy ↦ (mem_iInter.mp (hW_sub hy).2 i))
      (hU_v.mono fun _ hy ↦ (hW_sub hy).1.1) (hUw_w.mono fun _ hy ↦ (hW_sub hy).1.2) j
    exact ⟨hreg.1.contDiffAt (hW_open.mem_nhds hxW), hreg.2.contDiffAt (hW_open.mem_nhds hxW)⟩
  induction k using Fin.induction with
  | zero => exact ⟨(hreg_step 0).1, (hreg_step 0).2, by simp, by simp, by simpa using hv₀2,
      by simp, by simp, by simp, by simpa using hw₀2⟩
  | succ i ih =>
    rcases ih with ⟨hv_cd, hw_cd, ih0, ih1, ih2, ih3, ihw0, ihw1, ihw2⟩
    simp only [Fin.val_castSucc] at ih0 ih1 ih2 ih3 ihw0 ihw1 ihw2
    set step := corrugationStepPair a ξ μ v₀ w₀; set v := (step i.castSucc).1
    set w := (step i.castSucc).2; set v' := (step i.succ).1; set w' := (step i.succ).2
    have hμ0 : 0 < μ i := zero_lt_one.trans_le (hμ1 i); have hq0 : 0 ≤ q :=
      nonneg_of_mul_nonneg_left ((inv_nonneg.mpr hμ0.le).trans (hμ_inv i)) (inv_pos.mpr hR)
    have hi_leN : (i.1 : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    have hv1_B : ‖fderiv ℝ v x‖ ≤ B1 := by
      rw [show v = v₀ + fun y ↦ v y - v₀ y from funext fun _ ↦ by dsimp; ring,
        fderiv_add (hv₀_cd.differentiableAt (by decide))
          ((hv_cd.sub hv₀_cd).differentiableAt (by decide))]
      exact (norm_add_le _ _).trans ((add_le_add hv₀1 ih1).trans (by dsimp [B1]; nlinarith))
    have hv2_B : ‖iteratedFDeriv ℝ 2 v x‖ ≤ B2 * μ i := ih2.trans (mul_le_mul
      (by dsimp [B2]; nlinarith) (hμ_cast i) (hst_nn i.castSucc) (by dsimp [B2]; positivity))
    have hda1_inv : (μ i)⁻¹ * ‖fderiv ℝ (a i) x‖ ≤ α₀ :=
      (mul_le_mul (hμ_inv i) (ha1 i) (norm_nonneg _) (by positivity)).trans
        ((by field_simp [hR.ne']; exact le_rfl : (q * R⁻¹) * (α₀ * R) ≤ q * α₀).trans
          (mul_le_of_le_one_left hα hq1))
    have hda1_μ : ‖fderiv ℝ (a i) x‖ ≤ α₀ * μ i :=
      (ha1 i).trans (mul_le_mul_of_nonneg_left (hR_le_μ i) hα)
    have hda2_μ : (μ i)⁻¹ * ‖iteratedFDeriv ℝ 2 (a i) x‖ ≤ α₀ * μ i :=
      (mul_le_mul (hμ_inv i) (ha2 i) (norm_nonneg _) (by positivity)).trans
        ((by field_simp [hR.ne']; exact le_rfl : (q * R⁻¹) * (α₀ * R ^ 2) ≤ (q * α₀) * R).trans
          (mul_le_mul (mul_le_of_le_one_left hα hq1) (hR_le_μ i) hR.le hα))
    have hda2_μ2 : ‖iteratedFDeriv ℝ 2 (a i) x‖ ≤ α₀ * μ i ^ 2 :=
      (ha2 i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (hR_le_μ i) 2) hα)
    have hda3_μ2 : (μ i)⁻¹ * ‖iteratedFDeriv ℝ 3 (a i) x‖ ≤ α₀ * μ i ^ 2 :=
      (mul_le_mul (hμ_inv i) (ha3 i) (norm_nonneg _) (by positivity)).trans
        ((by field_simp [hR.ne']; exact le_rfl : (q * R⁻¹) * (α₀ * R ^ 3) ≤ (q * α₀) * R ^ 2).trans
          (mul_le_mul (mul_le_of_le_one_left hα hq1) (pow_le_pow_left₀ hR.le (hR_le_μ i) 2)
            (by positivity) hα))
    have hda1_sq_μ : (μ i)⁻¹ * ‖fderiv ℝ (a i) x‖ ^ 2 ≤ α₀ ^ 2 * μ i :=
      (mul_le_mul (hμ_inv i) (pow_le_pow_left₀ (norm_nonneg _) (ha1 i) 2) (sq_nonneg _)
        (by positivity)).trans (((by rw [mul_pow]; field_simp [hR.ne']; exact le_rfl :
          (q * R⁻¹) * (α₀ * R) ^ 2 ≤ (q * α₀ ^ 2) * R)).trans
          (mul_le_mul (mul_le_of_le_one_left (sq_nonneg _) hq1) (hR_le_μ i) hR.le (sq_nonneg _)))
    have hst_sq := pow_le_pow_left₀ (hst_nn i.castSucc) (hμ_cast i) 2
    have hv3_μ : (μ i)⁻¹ * ‖iteratedFDeriv ℝ 3 v x‖ ≤ ((N : ℝ) * (512 * α₀) + Mv3_lin) * μ i := by
      have hv3_tot : ‖iteratedFDeriv ℝ 3 v x‖ ≤ (N : ℝ) * (512 * α₀) * μ i ^ 2 + Mv3_lin * μ i := by
        rw [show v = (fun y ↦ v y - v₀ y) + v₀ from funext fun _ ↦ by dsimp; ring,
          iteratedFDeriv_add_apply (hv_cd.sub hv₀_cd) hv₀_cd]
        exact (norm_add_le _ _).trans (add_le_add (ih3.trans (mul_le_mul
          (mul_le_mul_of_nonneg_right hi_leN (by positivity)) hst_sq (by positivity)
          (by positivity))) (hv₀3 i))
      exact (mul_le_mul_of_nonneg_left hv3_tot (by positivity)).trans
        ((by field_simp; exact le_rfl : (μ i)⁻¹ * ((N : ℝ) * (512 * α₀) * μ i ^ 2 + Mv3_lin * μ i) ≤
          (N : ℝ) * (512 * α₀) * μ i + Mv3_lin).trans
          (by rw [add_mul]; gcongr; exact le_mul_of_one_le_right hMv3 (hμ1 i)))
    obtain ⟨hv'_cd, hw'_cd⟩ := hreg_step i.succ
    have hsucc := corrugationStepPair_succ a ξ μ v₀ w₀ i
    have hv_eq : v' = corrugationV (a i) (ξ i) (μ i) v := congrArg Prod.fst hsucc
    have hw_eq : w' = corrugationW (a i) (ξ i) (μ i) v w := congrArg Prod.snd hsucc
    let dv := fun y ↦ v' y - v y; let dw := fun y ↦ w' y - w y
    have hdv_cd := hv'_cd.sub hv_cd; have hdw_cd := hw'_cd.sub hw_cd
    have hi_cast : ((i.succ : Fin (N + 1)).1 : ℝ) = (i.1 : ℝ) + 1 := by
      push_cast [Fin.val_succ]; rfl
    refine ⟨hv'_cd, hw'_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hsub : |dv x| ≤ α₀ * q * R⁻¹ := (hv_eq ▸ abs_corrugationV_sub_le (a i) (ξ i) v x
        hμ0).trans ((mul_le_mul (hμ_inv i) (ha0 i) (abs_nonneg _) (by positivity)).trans_eq
          (by ring))
      rw [show v' x - v₀ x = dv x + (v x - v₀ x) by dsimp [dv]; ring]
      exact (abs_add_le _ _).trans ((add_le_add hsub ih0).trans_eq (by rw [hi_cast]; ring))
    · have hfd := (hv_eq ▸ norm_fderiv_corrugationV_sub_le v ((ha_cd i).of_le (by decide)) (hξ i)
        hμ0).trans (by linarith [ha0 i, hda1_inv] : _ ≤ 4 * α₀)
      rw [show (fun y ↦ v' y - v₀ y) = (fun y ↦ v y - v₀ y) + dv from
          funext fun _ ↦ by dsimp [dv]; ring,
        fderiv_add ((hv_cd.sub hv₀_cd).differentiableAt (by decide))
          (hdv_cd.differentiableAt (by decide))]
      exact (norm_add_le _ _).trans ((add_le_add ih1 hfd).trans_eq (by rw [hi_cast]; ring))
    · have hd2 : ‖iteratedFDeriv ℝ 2 dv x‖ ≤ 48 * α₀ * μ i :=
        (hv_eq ▸ norm_iteratedFDeriv_two_corrugationV_sub_le v ((ha_cd i).of_le (by decide))
          (hξ i) hμ0).trans (by
          have t0 := (mul_le_mul_of_nonneg_left (ha0 i) hμ0.le).trans_eq (mul_comm (μ i) α₀)
          linarith [t0, hda1_μ, hda2_μ])
      rw [show v' = v + dv from funext fun _ ↦ by dsimp [dv]; ring,
        iteratedFDeriv_add_apply (hv_cd.of_le (by decide)) (hdv_cd.of_le (by decide)), hμ_succ i]
      exact (norm_add_le _ _).trans ((add_le_add (ih2.trans
        (mul_le_mul_of_nonneg_left (hμ_cast i) (by positivity))) hd2).trans_eq
          (by rw [hi_cast]; ring))
    · have hd3 : ‖iteratedFDeriv ℝ 3 dv x‖ ≤ 512 * α₀ * μ i ^ 2 :=
        (hv_eq ▸ norm_iteratedFDeriv_three_corrugationV_sub_le v (ha_cd i) (hξ i) hμ0).trans (by
          have t1 := (mul_le_mul_of_nonneg_left (ha0 i) (sq_nonneg (μ i))).trans_eq
            (mul_comm (μ i ^ 2) α₀)
          have t2 : μ i * ‖fderiv ℝ (a i) x‖ ≤ α₀ * μ i ^ 2 :=
            (mul_le_mul_of_nonneg_left hda1_μ hμ0.le).trans_eq (by ring)
          linarith [t1, t2, hda2_μ2, hda3_μ2])
      rw [show (fun y ↦ v' y - v₀ y) = (fun y ↦ v y - v₀ y) + dv from
          funext fun _ ↦ by dsimp [dv]; ring,
        iteratedFDeriv_add_apply (hv_cd.sub hv₀_cd) hdv_cd, hμ_succ i]
      exact (norm_add_le _ _).trans ((add_le_add (ih3.trans
        (mul_le_mul_of_nonneg_left hst_sq (by positivity))) hd3).trans_eq (by rw [hi_cast]; ring))
    · have h1 : |a i x| * ‖fderiv ℝ v x‖ + |a i x| ^ 2 ≤ Bw0 := by
        have := mul_le_mul (ha0 i) hv1_B (norm_nonneg _) hα
        have := pow_le_pow_left₀ (abs_nonneg _) (ha0 i) 2; dsimp only [Bw0]; linarith
      have hsub : ‖dw x‖ ≤ Bw0 * q * R⁻¹ := (hw_eq ▸ norm_corrugationW_sub_le (a i) v w x (hξ i)
        hμ0).trans ((mul_le_mul (hμ_inv i) h1 (by positivity) (by positivity)).trans_eq (by ring))
      rw [show w' x - w₀ x = (w x - w₀ x) + dw x by dsimp [dw]; abel]
      exact (norm_add_le _ _).trans ((add_le_add ihw0 hsub).trans_eq (by rw [hi_cast]; ring))
    · have hfd : ‖fderiv ℝ dw x‖ ≤ Bw1 :=
        (hw_eq ▸ norm_fderiv_corrugationW_sub_le w ((ha_cd i).of_le (by decide))
          (hv_cd.of_le (by decide)) (hξ i) hμ0).trans (by
          have h1 := mul_le_mul (ha0 i) hv1_B (norm_nonneg _) hα
          have h2 := mul_le_mul hda1_inv hv1_B (norm_nonneg _) hα
          have h3 : (μ i)⁻¹ * |a i x| * ‖iteratedFDeriv ℝ 2 v x‖ ≤ α₀ * B2 :=
            (by gcongr; exact ha0 i : (μ i)⁻¹ * |a i x| * ‖iteratedFDeriv ℝ 2 v x‖ ≤
              (μ i)⁻¹ * α₀ * (B2 * μ i)).trans_eq (by field_simp)
          have h4 := pow_le_pow_left₀ (abs_nonneg _) (ha0 i) 2
          have h5 := mul_le_mul (ha0 i) hda1_inv (by positivity) hα; dsimp only [Bw1]; linarith)
      rw [show (fun y ↦ w' y - w₀ y) = (fun y ↦ w y - w₀ y) + dw from funext fun _ ↦ by
        dsimp [dw]; abel, fderiv_add ((hw_cd.sub hw₀_cd).differentiableAt (by decide))
          (hdw_cd.differentiableAt (by decide))]
      exact (norm_add_le _ _).trans ((add_le_add ihw1 hfd).trans_eq (by rw [hi_cast]; ring))
    · have hd2 : ‖iteratedFDeriv ℝ 2 dw x‖ ≤ Bw2 * μ i :=
        (hw_eq ▸ norm_iteratedFDeriv_two_corrugationW_sub_le w ((ha_cd i).of_le (by decide))
          hv_cd (hξ i) hμ0).trans (by
          have t1 := mul_le_mul (mul_le_mul_of_nonneg_left (ha0 i) hμ0.le) hv1_B (norm_nonneg _)
            (by positivity)
          have t2 := mul_le_mul hda1_μ hv1_B (norm_nonneg _) (by positivity)
          have t3 := mul_le_mul (ha0 i) hv2_B (norm_nonneg _) hα
          have t4 := mul_le_mul hda2_μ hv1_B (norm_nonneg _) (by positivity)
          have t5 := mul_le_mul hda1_inv hv2_B (norm_nonneg _) hα
          have t6 := mul_le_mul (ha0 i) hv3_μ (by positivity) hα
          have t7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (ha0 i) 2) hμ0.le
          have t8 := mul_le_mul (ha0 i) hda1_μ (norm_nonneg _) hα
          have t10 := mul_le_mul (ha0 i) hda2_μ (by positivity) hα
          dsimp only [Bw2]; linarith [hda1_sq_μ])
      have hBw2_nn : 0 ≤ Mw2 + (i.1 : ℝ) * Bw2 := by dsimp only [Bw2, B1, B2]; positivity
      rw [show w' = w + dw from funext fun _ ↦ by dsimp [dw]; abel,
        iteratedFDeriv_add_apply hw_cd hdw_cd, hμ_succ i]
      exact (norm_add_le _ _).trans ((add_le_add (ihw2.trans
        (mul_le_mul_of_nonneg_left (hμ_cast i) hBw2_nn)) hd2).trans_eq (by rw [hi_cast]; ring))
end CorrugationIterBounds
end Papers.arxiv_2403_09356
end
end

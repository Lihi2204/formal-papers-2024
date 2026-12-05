module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.HolderMollifier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.Holder.Iterated

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCutoffs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Smooth Initial Data Mollification and Boundary-Compatible Cutoffs

Provides the smooth approximation infrastructure for initial data used in Sections 3–6 of
Jeffres & Solanilla (`arXiv:2401.02768`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. Radial smooth mollification `mollifiedInit f δ` against `MeasureTheory.normalizedRadialBump`:
   `C^∞` smoothness, derivative commutation `deriv` / `deriv ∘ deriv`, uniform `C^0`, `C^1`, `C^2`,
   and `C^{2+α}` Hölder preservation for `f : TauCeti.CkHolderSpace 2 α ℝ ℝ`, `O(δ)` uniform
   approximation error, and outside-support constant preservation.
2. Smooth boundary-compatible cutoff `flatIntervalCutoff R` and cutoff initial datum
   `compactCompatInit f₀ c_bdry R`, with `R`-independent `C^2` and `α`-Hölder second-derivative
   bounds via `TauCeti.PDE.smoothTransition_deriv_bounds`.

## Source correspondence

* Sections 3–6 (`main.tex` L190, L338–366): smooth approximation and cutoff regularization of
  `C^{2+α}` initial data on `[-R, R]`.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

/-! ### 1. Mollification of Regular and `C^{2,α}` Initial Data -/

/-- Smooth radial mollification `f^δ` against `MeasureTheory.normalizedRadialBump`. -/
def mollifiedInit (f : ℝ → ℝ) (δ : ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ f x

theorem mollifiedInit_def (f : ℝ → ℝ) (δ : ℝ) :
    mollifiedInit f δ =
      MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ f := by
  rfl

@[simp]
theorem mollifiedInit_apply (f : ℝ → ℝ) (δ x : ℝ) :
    mollifiedInit f δ x =
      MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ f x := by
  rfl

/-- `mollifiedInit f δ` is `C^∞` for any `δ > 0` and continuous `f : ℝ → ℝ`. -/
theorem contDiff_mollifiedInit {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf : Continuous f) :
    ContDiff ℝ ∞ (mollifiedInit f δ) := by
  rw [mollifiedInit_def]
  exact MeasureTheory.contDiff_radialMollification (n := (⊤ : ℕ∞)) hδ
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    (MeasureTheory.contDiff_normalizedRadialBump (n := (⊤ : ℕ∞))) hf.locallyIntegrable

private lemma hasDerivAt_mollifiedInit {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiff ℝ 1 f) (x₀ : ℝ) :
    HasDerivAt (mollifiedInit f δ) (mollifiedInit (deriv f) δ x₀) x₀ := by
  let ψ : ℝ → ℝ :=
    MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  let F : ℝ → ℝ → ℝ := fun x y ↦ f (x - y) * ψ y
  let F' : ℝ → ℝ → ℝ := fun x y ↦ deriv f (x - y) * ψ y
  have hφ_cont : Continuous (MeasureTheory.normalizedRadialBump : ℝ → ℝ) :=
    (MeasureTheory.contDiff_normalizedRadialBump (n := (0 : ℕ∞))).continuous
  have hψ_cont : Continuous ψ :=
    (MeasureTheory.contDiff_rescaledMollifier δ
      (MeasureTheory.contDiff_normalizedRadialBump (n := (0 : ℕ∞)))).continuous
  have hψ_int : MeasureTheory.Integrable (fun y ↦ |ψ y|) MeasureTheory.volume :=
    (MeasureTheory.integrable_rescaledMollifier hδ
      MeasureTheory.integrable_normalizedRadialBump).norm
  have hψ_supp : ∀ y : ℝ, δ ≤ |y| → ψ y = 0 := fun y hy ↦
    MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      (by simpa [Real.norm_eq_abs] using hy)
  have hf_cont : Continuous f := hf.continuous
  have hfd_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (1 + δ)).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      MeasureTheory.AEStronglyMeasurable (F x) MeasureTheory.volume :=
    Eventually.of_forall fun x ↦
      ((hf_cont.comp (continuous_const.sub continuous_id)).mul hψ_cont).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F x₀) MeasureTheory.volume :=
    MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
      hφ_cont (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      hf_cont.locallyIntegrable x₀
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' x₀) MeasureTheory.volume :=
    ((hfd_cont.comp (continuous_const.sub continuous_id)).mul hψ_cont).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂MeasureTheory.volume, ∀ x ∈ Metric.ball x₀ 1,
      ‖F' x y‖ ≤ C * |ψ y| := by
    refine Eventually.of_forall fun y x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : |y| < δ
    · have hmem : x - y ∈ Metric.closedBall x₀ (1 + δ) := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        have hx1 : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        have htri : |x - y - x₀| ≤ |x - x₀| + |y| := by
          rw [sub_right_comm, sub_eq_add_neg]
          exact (abs_add_le (x - x₀) (-y)).trans_eq (by rw [abs_neg])
        linarith
      have hb := hC (x - y) hmem
      rw [Real.norm_eq_abs] at hb
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    · push Not at hy
      rw [hψ_supp y hy, abs_zero, mul_zero, mul_zero]
  have h_diff : ∀ᵐ y ∂MeasureTheory.volume, ∀ x ∈ Metric.ball x₀ 1,
      HasDerivAt (fun z ↦ F z y) (F' x y) x := by
    refine Eventually.of_forall fun y x _ ↦ ?_
    have h1 : HasDerivAt (fun z ↦ z - y) 1 x := (hasDerivAt_id x).sub_const y
    have h2 : HasDerivAt f (deriv f (x - y)) (x - y) :=
      (hf.differentiable (by norm_num) (x - y)).hasDerivAt
    simpa [F, F'] using (h2.comp x h1).mul_const (ψ y)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (hψ_int.const_mul C) h_diff
  simpa [mollifiedInit_def, MeasureTheory.radialMollification_def, F, F', ψ] using hres.2

/-- Spatial derivative commutes with `mollifiedInit` for `C^1` data. -/
theorem deriv_mollifiedInit_eq {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiff ℝ 1 f) (x : ℝ) :
    deriv (mollifiedInit f δ) x = mollifiedInit (deriv f) δ x :=
  (hasDerivAt_mollifiedInit hδ hf x).deriv

/-- Second spatial derivative commutes with `mollifiedInit` for `C^2` data. -/
theorem deriv_deriv_mollifiedInit_eq {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (mollifiedInit f δ)) x = mollifiedInit (deriv (deriv f)) δ x := by
  have h1 : deriv (mollifiedInit f δ) = mollifiedInit (deriv f) δ :=
    funext (deriv_mollifiedInit_eq hδ (hf.of_le one_le_two))
  have hdf : ContDiff ℝ 1 (deriv f) := by
    simpa using (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (1 + 1) f)).2.2
  rw [h1, deriv_mollifiedInit_eq hδ hdf x]

/-- Uniform `C^0` bounds `m ≤ f ≤ M` are preserved by `mollifiedInit f δ` for all `δ > 0`. -/
theorem mollifiedInit_mem_Icc {f : ℝ → ℝ} {δ m M : ℝ} (hδ : 0 < δ)
    (hf_cont : Continuous f) (hf_bd : ∀ x, m ≤ f x ∧ f x ≤ M) (x : ℝ) :
    m ≤ mollifiedInit f δ x ∧ mollifiedInit f δ x ≤ M := by
  have hφ_supp : ∀ w : ℝ, 1 ≤ ‖w‖ → MeasureTheory.normalizedRadialBump w = 0 := fun _ ↦
    MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm
  have hφ_cont : Continuous (MeasureTheory.normalizedRadialBump : ℝ → ℝ) :=
    (MeasureTheory.contDiff_normalizedRadialBump (n := (0 : ℕ∞))).continuous
  have hf_int := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont
    hφ_supp hf_cont.locallyIntegrable x
  have hm_int := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont
    hφ_supp (continuous_const (y := m)).locallyIntegrable x
  have hM_int := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont
    hφ_supp (continuous_const (y := M)).locallyIntegrable x
  have hlo : mollifiedInit (fun _ ↦ m) δ x ≤ mollifiedInit f δ x :=
    MeasureTheory.radialMollification_mono_on_closedBall hδ
      MeasureTheory.normalizedRadialBump_nonneg hφ_supp hm_int hf_int
      fun z _ ↦ (hf_bd z).1
  have hhi : mollifiedInit f δ x ≤ mollifiedInit (fun _ ↦ M) δ x :=
    MeasureTheory.radialMollification_mono_on_closedBall hδ
      MeasureTheory.normalizedRadialBump_nonneg hφ_supp hf_int hM_int
      fun z _ ↦ (hf_bd z).2
  simp only [mollifiedInit_def,
    MeasureTheory.radialMollification_const_of_integral_eq_one hδ
      MeasureTheory.integral_normalizedRadialBump] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Uniform gradient bounds `m_grad ≤ deriv f ≤ M_grad` are preserved by `mollifiedInit f δ`
for all `δ > 0` when `ContDiff ℝ 1 f`. -/
theorem deriv_mollifiedInit_mem_Icc {f : ℝ → ℝ} {δ m_grad M_grad : ℝ} (hδ : 0 < δ)
    (hf : ContDiff ℝ 1 f) (hf_grad : ∀ x, m_grad ≤ deriv f x ∧ deriv f x ≤ M_grad) (x : ℝ) :
    m_grad ≤ deriv (mollifiedInit f δ) x ∧ deriv (mollifiedInit f δ) x ≤ M_grad := by
  rw [deriv_mollifiedInit_eq hδ hf x]
  exact mollifiedInit_mem_Icc hδ (hf.continuous_deriv le_rfl) hf_grad x

private lemma deriv_deriv_eq_iteratedFDeriv_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv f) x = _root_.iteratedFDeriv ℝ 2 f x ![1, 1] := by
  have h1 : deriv f = fun y ↦ fderiv ℝ f y 1 := by
    ext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.hasDerivAt).deriv.symm
  have h2 : HasDerivAt (fun y ↦ fderiv ℝ f y 1) (fderiv ℝ (fderiv ℝ f) x 1 1) x := by
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.contDiffAt.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by norm_num)
    simpa using (hdf.hasFDerivAt.hasDerivAt).clm_apply (hasDerivAt_const x (1 : ℝ))
  have hcur := congrArg (fun g ↦ g 1 1)
    (TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) f x)
  rw [TauCeti.continuousMultilinearCurryFin2_apply] at hcur
  rw [h1, h2.deriv, ← hcur]

/-- Uniform `C^2` bound `|deriv (deriv (mollifiedInit f δ)) x| ≤ ‖f.iteratedFDeriv 2‖` for
`f : TauCeti.CkHolderSpace 2 α ℝ ℝ`, independent of `δ > 0`. -/
theorem abs_deriv_deriv_mollifiedInit_le {α : ℝ≥0} (f : TauCeti.CkHolderSpace 2 α ℝ ℝ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |deriv (deriv (mollifiedInit f δ)) x| ≤ ‖f.iteratedFDeriv 2‖ := by
  have hf_cd : ContDiff ℝ 2 (f : ℝ → ℝ) := f.contDiff
  have hdf_cd : ContDiff ℝ 1 (deriv (f : ℝ → ℝ)) := by
    simpa using (contDiff_succ_iff_deriv.mp (hf_cd : ContDiff ℝ (1 + 1) f)).2.2
  have hd2_bd : ∀ y : ℝ, -‖f.iteratedFDeriv 2‖ ≤ deriv (deriv (f : ℝ → ℝ)) y ∧
      deriv (deriv (f : ℝ → ℝ)) y ≤ ‖f.iteratedFDeriv 2‖ := by
    intro y
    rw [deriv_deriv_eq_iteratedFDeriv_two hf_cd y]
    have h_op : |_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) y ![1, 1]| ≤
        ‖_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) y‖ := by
      have hle := (_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) y).le_opNorm ![1, 1]
      simpa [Real.norm_eq_abs, Fin.prod_univ_two] using hle
    have h_norm : ‖_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) y‖ ≤ ‖f.iteratedFDeriv 2‖ := by
      have hfeq : _root_.iteratedFDeriv ℝ (2 : ℕ) (f : ℝ → ℝ) y = f.iteratedFDeriv 2 y :=
        f.iteratedFDeriv_eq (2 : Fin 3) y
      rw [hfeq]
      exact (f.iteratedFDeriv 2).norm_coe_le_norm y
    exact abs_le.mp (h_op.trans h_norm)
  rw [deriv_deriv_mollifiedInit_eq hδ hf_cd x]
  exact abs_le.mpr (mollifiedInit_mem_Icc hδ (hdf_cd.continuous_deriv le_rfl) hd2_bd x)

private lemma holderWith_mollifiedInit {g : ℝ → ℝ} {κ α : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hg_cont : Continuous g) (hg_hold : HolderWith κ α g) :
    HolderWith κ α (mollifiedInit g δ) := by
  let ψ : ℝ → ℝ := MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ
  have hφ_supp : ∀ w : ℝ, 1 ≤ ‖w‖ → MeasureTheory.normalizedRadialBump w = 0 := fun _ ↦
    MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm
  have hφ_cont : Continuous (MeasureTheory.normalizedRadialBump : ℝ → ℝ) :=
    (MeasureTheory.contDiff_normalizedRadialBump (n := (0 : ℕ∞))).continuous
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦
    MeasureTheory.rescaledMollifier_nonneg hδ.le MeasureTheory.normalizedRadialBump_nonneg y
  have hψ_int : MeasureTheory.Integrable ψ MeasureTheory.volume :=
    MeasureTheory.integrable_rescaledMollifier hδ MeasureTheory.integrable_normalizedRadialBump
  have hψ_mass : ∫ y, ψ y = 1 :=
    (MeasureTheory.integral_rescaledMollifier hδ).trans MeasureTheory.integral_normalizedRadialBump
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x₁ _ x₂ _ ↦ ?_)
  rw [Real.dist_eq, mollifiedInit_apply, mollifiedInit_apply,
    MeasureTheory.radialMollification_apply, MeasureTheory.radialMollification_apply]
  have hi1 := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont
    hφ_supp hg_cont.locallyIntegrable x₁
  have hi2 := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont
    hφ_supp hg_cont.locallyIntegrable x₂
  rw [← MeasureTheory.integral_sub hi1 hi2]
  have h_congr : (fun y ↦ g (x₁ - y) * ψ y - g (x₂ - y) * ψ y) =
      fun y ↦ (g (x₁ - y) - g (x₂ - y)) * ψ y := by
    ext y; ring
  rw [h_congr]
  let B : ℝ := (κ : ℝ) * dist x₁ x₂ ^ (α : ℝ)
  have h_le : ∀ y : ℝ, ‖(g (x₁ - y) - g (x₂ - y)) * ψ y‖ ≤ B * ψ y := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn y)]
    have hd := hg_hold.dist_le (x₁ - y) (x₂ - y)
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] at hd
    exact mul_le_mul_of_nonneg_right hd (hψ_nn y)
  have h_norm := MeasureTheory.norm_integral_le_of_norm_le (hψ_int.const_mul B)
    (Eventually.of_forall h_le)
  rw [MeasureTheory.integral_const_mul, hψ_mass, mul_one, Real.norm_eq_abs] at h_norm
  exact h_norm

/-- `mollifiedInit f δ` preserves the `α`-Hölder seminorm of `D² f` for
`f : TauCeti.CkHolderSpace 2 α ℝ ℝ`, independent of `δ > 0`. -/
theorem holderWith_deriv_deriv_mollifiedInit {α : ℝ≥0} (f : TauCeti.CkHolderSpace 2 α ℝ ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    HolderWith (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 f)) α
      (deriv (deriv (mollifiedInit f δ))) := by
  have hf_cd : ContDiff ℝ 2 (f : ℝ → ℝ) := f.contDiff
  have hdf_cd : ContDiff ℝ 1 (deriv (f : ℝ → ℝ)) := by
    simpa using (contDiff_succ_iff_deriv.mp (hf_cd : ContDiff ℝ (1 + 1) f)).2.2
  have hfun : deriv (deriv (mollifiedInit f δ)) = mollifiedInit (deriv (deriv (f : ℝ → ℝ))) δ :=
    funext (deriv_deriv_mollifiedInit_eq hδ hf_cd)
  rw [hfun]
  have hf_hold := f.memHolder_iteratedFDeriv.holderWith
  have hd2_hold : HolderWith (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 f)) α
      (deriv (deriv (f : ℝ → ℝ))) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x₁ _ x₂ _ ↦ ?_)
    rw [Real.dist_eq, deriv_deriv_eq_iteratedFDeriv_two hf_cd x₁,
      deriv_deriv_eq_iteratedFDeriv_two hf_cd x₂]
    change |(_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) x₁ -
        _root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) x₂) ![1, 1]| ≤ _
    have h_op : |(_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) x₁ -
        _root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) x₂) ![1, 1]| ≤
        ‖_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) x₁ - _root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) x₂‖ := by
      have hle := (_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) x₁ -
        _root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) x₂).le_opNorm ![1, 1]
      simpa [Real.norm_eq_abs, Fin.prod_univ_two] using hle
    exact h_op.trans (by simpa [dist_eq_norm] using hf_hold.dist_le x₁ x₂)
  exact holderWith_mollifiedInit hδ (hdf_cd.continuous_deriv le_rfl) hd2_hold

/-- Uniform `O(δ)` `C^0` approximation error `|mollifiedInit f δ x - f x| ≤ ‖f‖ * δ`
for `f : TauCeti.CkHolderSpace 2 α ℝ ℝ` and `δ > 0`. -/
theorem abs_mollifiedInit_sub_le {α : ℝ≥0} (f : TauCeti.CkHolderSpace 2 α ℝ ℝ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |mollifiedInit f δ x - f x| ≤ ‖f‖ * δ := by
  have hdiff : Differentiable ℝ (f : ℝ → ℝ) := f.contDiff.differentiable (by norm_num)
  have hlip : LipschitzWith ‖f‖₊ (f : ℝ → ℝ) := by
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun y ↦ ?_
    have hfd : fderiv ℝ (f : ℝ → ℝ) y =
        (deriv (f : ℝ → ℝ) y) • (ContinuousLinearMap.id ℝ ℝ) := by
      ext; simp
    have h1 : ‖deriv (f : ℝ → ℝ) y‖ = ‖_root_.iteratedFDeriv ℝ 1 (f : ℝ → ℝ) y‖ := by
      rw [norm_iteratedFDeriv_one, hfd, norm_smul, ContinuousLinearMap.norm_id,
        mul_one]
    rw [← NNReal.coe_le_coe, coe_nnNorm, h1]
    exact f.norm_iteratedFDeriv_apply_le (by norm_num) y
  rw [mollifiedInit_apply]
  exact (MeasureTheory.abs_radialMollification_sub_le_of_lipschitzWith hδ
    MeasureTheory.normalizedRadialBump_nonneg
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.integral_normalizedRadialBump hlip).trans_eq (by simp)

/-- `mollifiedInit f δ` preserves constant values outside `[-(R₀ + 1), R₀ + 1]`
for `δ ∈ (0, 1]`. -/
theorem mollifiedInit_eq_const_of_outside {f : ℝ → ℝ} {δ R₀ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hf : ∀ y, R₀ < |y| → f y = c) {x : ℝ} (hx : R₀ + 1 < |x|) :
    mollifiedInit f δ x = c := by
  have h_eq : ∀ y : ℝ,
      f (x - y) * MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y =
      c * MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ y := by
    intro y
    by_cases hy : δ ≤ |y|
    · rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ0
        (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
        (by simpa [Real.norm_eq_abs] using hy), mul_zero, mul_zero]
    · push Not at hy
      have hxy : R₀ < |x - y| := by
        have htri : |x| ≤ |x - y| + |y| := by
          simpa [sub_add_cancel] using abs_add_le (x - y) y
        linarith
      rw [hf (x - y) hxy]
  rw [mollifiedInit_apply, MeasureTheory.radialMollification_apply,
    MeasureTheory.integral_congr_ae (Eventually.of_forall h_eq)]
  simpa [MeasureTheory.radialMollification_apply] using
    MeasureTheory.radialMollification_const_of_integral_eq_one (E := ℝ) hδ0
      MeasureTheory.integral_normalizedRadialBump c x

/-! ### 2. Smooth Boundary-Compatible Cutoff Initial Data -/

/-- Smooth cutoff equal to `1` on `[-(R - 1/2), R - 1/2]` and `0` outside
`[-(R - 1/4), R - 1/4]`. -/
def flatIntervalCutoff (R x : ℝ) : ℝ :=
  Real.smoothTransition (4 * (x + R - 1 / 4)) * Real.smoothTransition (4 * (R - 1 / 4 - x))

theorem flatIntervalCutoff_def (R : ℝ) :
    flatIntervalCutoff R = fun x ↦
      Real.smoothTransition (4 * (x + R - 1 / 4)) *
        Real.smoothTransition (4 * (R - 1 / 4 - x)) := by
  rfl

@[simp]
theorem flatIntervalCutoff_apply (R x : ℝ) :
    flatIntervalCutoff R x =
      Real.smoothTransition (4 * (x + R - 1 / 4)) *
        Real.smoothTransition (4 * (R - 1 / 4 - x)) := by
  rfl

/-- `flatIntervalCutoff R` is `C^∞` for every `R : ℝ`. -/
theorem contDiff_flatIntervalCutoff (R : ℝ) : ContDiff ℝ ∞ (flatIntervalCutoff R) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ 4 * (x + R - 1 / 4)) :=
    contDiff_const.mul ((contDiff_id.add contDiff_const).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ 4 * (R - 1 / 4 - x)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  have htr : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  exact (htr.comp h1).mul (htr.comp h2)

/-- `flatIntervalCutoff R x ∈ [0, 1]` everywhere. -/
theorem flatIntervalCutoff_mem_Icc (R x : ℝ) : flatIntervalCutoff R x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [flatIntervalCutoff_apply]
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans (by simpa using Real.smoothTransition.le_one _)

/-- `flatIntervalCutoff R x = 1` for `|x| ≤ R - 1 / 2`. -/
theorem flatIntervalCutoff_eq_one {R x : ℝ} (hx : |x| ≤ R - 1 / 2) :
    flatIntervalCutoff R x = 1 := by
  have hx' := abs_le.mp hx
  have h1 : 1 ≤ 4 * (x + R - 1 / 4) := by linarith
  have h2 : 1 ≤ 4 * (R - 1 / 4 - x) := by linarith
  rw [flatIntervalCutoff_apply, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2, mul_one]

/-- `flatIntervalCutoff R x = 0` whenever `R - 1 / 4 ≤ |x|`. -/
theorem flatIntervalCutoff_eq_zero {R x : ℝ} (hx : R - 1 / 4 ≤ |x|) :
    flatIntervalCutoff R x = 0 := by
  rw [flatIntervalCutoff_apply]
  rcases le_or_gt 0 x with hxp | hxn
  · have h2 : 4 * (R - 1 / 4 - x) ≤ 0 := by linarith [abs_of_nonneg hxp]
    rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]
  · have h1 : 4 * (x + R - 1 / 4) ≤ 0 := by linarith [abs_of_neg hxn]
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma hasDerivAt_comp_affine {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (a b x : ℝ) :
    HasDerivAt (fun y ↦ φ (a * y + b)) (a * deriv φ (a * x + b)) x := by
  have hlin : HasDerivAt (fun y ↦ a * y + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hc := ((hφ.differentiable (by norm_num) (a * x + b)).hasDerivAt).comp x hlin
  change HasDerivAt (fun y ↦ φ (a * y + b)) (deriv φ (a * x + b) * a) x at hc
  simpa [mul_comm] using hc

private lemma abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_add_four_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le (a + b + c) d).trans (add_le_add (abs_add_three_le a b c) le_rfl)

private lemma flatIntervalCutoff_factors_eq (R : ℝ) :
    flatIntervalCutoff R = fun x ↦
      Real.smoothTransition (4 * x + (4 * R - 1)) *
        Real.smoothTransition ((-4) * x + (4 * R - 1)) := by
  ext x; rw [flatIntervalCutoff_apply]; congr 2 <;> ring

private lemma flatIntervalCutoff_deriv_formulas (R x : ℝ) :
    let φ := Real.smoothTransition
    let a₁ : ℝ → ℝ := fun y ↦ φ (4 * y + (4 * R - 1))
    let a₂ : ℝ → ℝ := fun y ↦ φ ((-4) * y + (4 * R - 1))
    deriv (flatIntervalCutoff R) x =
      4 * deriv φ (4 * x + (4 * R - 1)) * a₂ x +
        a₁ x * (-4 * deriv φ ((-4) * x + (4 * R - 1))) ∧
    deriv (deriv (flatIntervalCutoff R)) x =
      16 * deriv (deriv φ) (4 * x + (4 * R - 1)) * a₂ x +
        2 * (4 * deriv φ (4 * x + (4 * R - 1))) * (-4 * deriv φ ((-4) * x + (4 * R - 1))) +
        a₁ x * (16 * deriv (deriv φ) ((-4) * x + (4 * R - 1))) ∧
    deriv (deriv (deriv (flatIntervalCutoff R))) x =
      64 * deriv (deriv (deriv φ)) (4 * x + (4 * R - 1)) * a₂ x +
        3 * (16 * deriv (deriv φ) (4 * x + (4 * R - 1))) *
          (-4 * deriv φ ((-4) * x + (4 * R - 1))) +
        3 * (4 * deriv φ (4 * x + (4 * R - 1))) *
          (16 * deriv (deriv φ) ((-4) * x + (4 * R - 1))) +
        a₁ x * (-64 * deriv (deriv (deriv φ)) ((-4) * x + (4 * R - 1))) := by
  intro φ a₁ a₂
  have hφ_cd : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hdφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ_cd).2
  have hdφ2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hdφ1).2
  have ha₁' : ∀ y, HasDerivAt a₁ (4 * deriv φ (4 * y + (4 * R - 1))) y := fun y ↦
    hasDerivAt_comp_affine (hφ_cd.of_le (by simp)) 4 (4 * R - 1) y
  have ha₂' : ∀ y, HasDerivAt a₂ (-4 * deriv φ ((-4) * y + (4 * R - 1))) y := fun y ↦
    hasDerivAt_comp_affine (hφ_cd.of_le (by simp)) (-4) (4 * R - 1) y
  have ha₁'' : ∀ y, HasDerivAt (fun z ↦ 4 * deriv φ (4 * z + (4 * R - 1)))
      (16 * deriv (deriv φ) (4 * y + (4 * R - 1))) y := fun y ↦ by
    convert (hasDerivAt_comp_affine (hdφ1.of_le (by simp)) 4 (4 * R - 1) y).const_mul 4 using 1
    ring
  have ha₂'' : ∀ y, HasDerivAt (fun z ↦ -4 * deriv φ ((-4) * z + (4 * R - 1)))
      (16 * deriv (deriv φ) ((-4) * y + (4 * R - 1))) y := fun y ↦ by
    convert (hasDerivAt_comp_affine (hdφ1.of_le (by simp)) (-4) (4 * R - 1) y).const_mul (-4)
      using 1
    ring
  have ha₁''' : ∀ y, HasDerivAt (fun z ↦ 16 * deriv (deriv φ) (4 * z + (4 * R - 1)))
      (64 * deriv (deriv (deriv φ)) (4 * y + (4 * R - 1))) y := fun y ↦ by
    convert (hasDerivAt_comp_affine (hdφ2.of_le (by simp)) 4 (4 * R - 1) y).const_mul 16 using 1
    ring
  have ha₂''' : ∀ y, HasDerivAt (fun z ↦ 16 * deriv (deriv φ) ((-4) * z + (4 * R - 1)))
      (-64 * deriv (deriv (deriv φ)) ((-4) * y + (4 * R - 1))) y := fun y ↦ by
    convert (hasDerivAt_comp_affine (hdφ2.of_le (by simp)) (-4) (4 * R - 1) y).const_mul 16
      using 1
    ring
  have h_d1 : ∀ y, deriv (flatIntervalCutoff R) y =
      4 * deriv φ (4 * y + (4 * R - 1)) * a₂ y +
        a₁ y * (-4 * deriv φ ((-4) * y + (4 * R - 1))) := fun y ↦ by
    rw [flatIntervalCutoff_factors_eq]; exact ((ha₁' y).mul (ha₂' y)).deriv
  have h_d2 : ∀ y, deriv (deriv (flatIntervalCutoff R)) y =
      16 * deriv (deriv φ) (4 * y + (4 * R - 1)) * a₂ y +
        2 * (4 * deriv φ (4 * y + (4 * R - 1))) * (-4 * deriv φ ((-4) * y + (4 * R - 1))) +
        a₁ y * (16 * deriv (deriv φ) ((-4) * y + (4 * R - 1))) := fun y ↦ by
    rw [show deriv (flatIntervalCutoff R) = _ from funext h_d1]
    convert (((ha₁'' y).mul (ha₂' y)).add ((ha₁' y).mul (ha₂'' y))).deriv using 1; ring
  have h_d3 : deriv (deriv (deriv (flatIntervalCutoff R))) x =
      64 * deriv (deriv (deriv φ)) (4 * x + (4 * R - 1)) * a₂ x +
        3 * (16 * deriv (deriv φ) (4 * x + (4 * R - 1))) *
          (-4 * deriv φ ((-4) * x + (4 * R - 1))) +
        3 * (4 * deriv φ (4 * x + (4 * R - 1))) *
          (16 * deriv (deriv φ) ((-4) * x + (4 * R - 1))) +
        a₁ x * (-64 * deriv (deriv (deriv φ)) ((-4) * x + (4 * R - 1))) := by
    rw [show deriv (deriv (flatIntervalCutoff R)) = _ from funext h_d2]
    have hd1 := (ha₁''' x).fun_mul (ha₂' x)
    have hd2 := ((ha₁'' x).const_mul 2).fun_mul (ha₂' x)
    have hd3 := ((ha₁' x).const_mul 2).fun_mul (ha₂'' x)
    have hd4 := (ha₁' x).fun_mul (ha₂''' x)
    have hsum : HasDerivAt
        (fun y ↦ 16 * deriv (deriv φ) (4 * y + (4 * R - 1)) * a₂ y +
          2 * (4 * deriv φ (4 * y + (4 * R - 1))) * (-4 * deriv φ ((-4) * y + (4 * R - 1))) +
          a₁ y * (16 * deriv (deriv φ) ((-4) * y + (4 * R - 1))))
        (64 * deriv (deriv (deriv φ)) (4 * x + (4 * R - 1)) * a₂ x +
          3 * (16 * deriv (deriv φ) (4 * x + (4 * R - 1))) *
            (-4 * deriv φ ((-4) * x + (4 * R - 1))) +
          3 * (4 * deriv φ (4 * x + (4 * R - 1))) *
            (16 * deriv (deriv φ) ((-4) * x + (4 * R - 1))) +
          a₁ x * (-64 * deriv (deriv (deriv φ)) ((-4) * x + (4 * R - 1)))) x := by
      have hm1 : HasDerivAt
          (fun y ↦ 2 * (4 * deriv φ (4 * y + (4 * R - 1))) *
            (-4 * deriv φ ((-4) * y + (4 * R - 1))))
          (2 * (16 * deriv (deriv φ) (4 * x + (4 * R - 1))) *
              (-4 * deriv φ ((-4) * x + (4 * R - 1))) +
            2 * (4 * deriv φ (4 * x + (4 * R - 1))) *
              (16 * deriv (deriv φ) ((-4) * x + (4 * R - 1)))) x := by
        simpa [mul_assoc] using (((ha₁'' x).const_mul 2).fun_mul (ha₂'' x))
      have hm1' := (((ha₁' x).const_mul 2).mul_const (4 : ℝ))
      have _ := hd2
      have _ := hd3
      have hm_mid : HasDerivAt
          (fun y ↦ 2 * (4 * deriv φ (4 * y + (4 * R - 1))) *
            (-4 * deriv φ ((-4) * y + (4 * R - 1))))
          (2 * (16 * deriv (deriv φ) (4 * x + (4 * R - 1))) *
              (-4 * deriv φ ((-4) * x + (4 * R - 1))) +
            2 * (4 * deriv φ (4 * x + (4 * R - 1))) *
              (16 * deriv (deriv φ) ((-4) * x + (4 * R - 1)))) x := hm1
      have htot := (hd1.fun_add hm_mid).fun_add hd4
      refine htot.congr_deriv ?_
      ring
    exact hsum.deriv
  exact ⟨h_d1 x, h_d2 x, h_d3⟩

/-- `R`-independent `C^3` derivative bounds for `flatIntervalCutoff R`. -/
theorem flatIntervalCutoff_deriv_bounds :
    ∃ K₁ K₂ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧ ∀ R x,
      |deriv (flatIntervalCutoff R) x| ≤ K₁ ∧
      |deriv (deriv (flatIntervalCutoff R)) x| ≤ K₂ ∧
      |deriv (deriv (deriv (flatIntervalCutoff R))) x| ≤ K₃ := by
  obtain ⟨M₁, M₂, M₃, hM₁, hM₂, hM₃, h1, h2, h3⟩ := TauCeti.PDE.smoothTransition_deriv_bounds
  refine ⟨8 * M₁, 32 * M₂ + 32 * M₁ ^ 2, 128 * M₃ + 384 * M₁ * M₂,
    by positivity, by positivity, by positivity, fun R x ↦ ?_⟩
  obtain ⟨hd1, hd2, hd3⟩ := flatIntervalCutoff_deriv_formulas R x
  let u := 4 * x + (4 * R - 1)
  let v := (-4) * x + (4 * R - 1)
  have ha₁ : |Real.smoothTransition u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg u], Real.smoothTransition.le_one _⟩
  have ha₂ : |Real.smoothTransition v| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg v], Real.smoothTransition.le_one _⟩
  have h1u := h1 u; have h1v := h1 v
  have h2u := h2 u; have h2v := h2 v
  have h3u := h3 u; have h3v := h3 v
  refine ⟨?_, ?_, ?_⟩
  · rw [hd1]
    calc |4 * deriv Real.smoothTransition u * Real.smoothTransition v +
          Real.smoothTransition u * (-4 * deriv Real.smoothTransition v)|
        ≤ |4 * deriv Real.smoothTransition u * Real.smoothTransition v| +
          |Real.smoothTransition u * (-4 * deriv Real.smoothTransition v)| := abs_add_le _ _
      _ = 4 * |deriv Real.smoothTransition u| * |Real.smoothTransition v| +
          |Real.smoothTransition u| * (4 * |deriv Real.smoothTransition v|) := by
          simp [abs_mul, abs_neg]
      _ ≤ 4 * M₁ * 1 + 1 * (4 * M₁) := by gcongr
      _ = 8 * M₁ := by ring
  · rw [hd2]
    calc |16 * deriv (deriv Real.smoothTransition) u * Real.smoothTransition v +
          2 * (4 * deriv Real.smoothTransition u) * (-4 * deriv Real.smoothTransition v) +
          Real.smoothTransition u * (16 * deriv (deriv Real.smoothTransition) v)|
        ≤ |16 * deriv (deriv Real.smoothTransition) u * Real.smoothTransition v| +
          |2 * (4 * deriv Real.smoothTransition u) * (-4 * deriv Real.smoothTransition v)| +
          |Real.smoothTransition u * (16 * deriv (deriv Real.smoothTransition) v)| :=
          abs_add_three_le _ _ _
      _ = 16 * |deriv (deriv Real.smoothTransition) u| * |Real.smoothTransition v| +
          2 * (4 * |deriv Real.smoothTransition u|) * (4 * |deriv Real.smoothTransition v|) +
          |Real.smoothTransition u| * (16 * |deriv (deriv Real.smoothTransition) v|) := by
          simp [abs_mul, abs_neg]
      _ ≤ 16 * M₂ * 1 + 2 * (4 * M₁) * (4 * M₁) + 1 * (16 * M₂) := by gcongr
      _ = 32 * M₂ + 32 * M₁ ^ 2 := by ring
  · rw [hd3]
    calc |64 * deriv (deriv (deriv Real.smoothTransition)) u * Real.smoothTransition v +
          3 * (16 * deriv (deriv Real.smoothTransition) u) * (-4 * deriv Real.smoothTransition v) +
          3 * (4 * deriv Real.smoothTransition u) * (16 * deriv (deriv Real.smoothTransition) v) +
          Real.smoothTransition u * (-64 * deriv (deriv (deriv Real.smoothTransition)) v)|
        ≤ |64 * deriv (deriv (deriv Real.smoothTransition)) u * Real.smoothTransition v| +
          |3 * (16 * deriv (deriv Real.smoothTransition) u) *
            (-4 * deriv Real.smoothTransition v)| +
          |3 * (4 * deriv Real.smoothTransition u) * (16 * deriv (deriv Real.smoothTransition) v)| +
          |Real.smoothTransition u * (-64 * deriv (deriv (deriv Real.smoothTransition)) v)| :=
          abs_add_four_le _ _ _ _
      _ = 64 * |deriv (deriv (deriv Real.smoothTransition)) u| * |Real.smoothTransition v| +
          3 * (16 * |deriv (deriv Real.smoothTransition) u|) *
            (4 * |deriv Real.smoothTransition v|) +
          3 * (4 * |deriv Real.smoothTransition u|) *
            (16 * |deriv (deriv Real.smoothTransition) v|) +
          |Real.smoothTransition u| * (64 * |deriv (deriv (deriv Real.smoothTransition)) v|) := by
          simp [abs_mul, abs_neg]
      _ ≤ 64 * M₃ * 1 + 3 * (16 * M₂) * (4 * M₁) + 3 * (4 * M₁) * (16 * M₂) + 1 * (64 * M₃) := by
          gcongr
      _ = 128 * M₃ + 384 * M₁ * M₂ := by ring

private lemma holderWith_of_deriv_le_and_abs_le {g : ℝ → ℝ} {L M : ℝ} {α : ℝ≥0}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hg : Differentiable ℝ g) (hd : ∀ x, |deriv g x| ≤ L)
    (hb : ∀ x, |g x| ≤ M) (hα : α ≤ 1) :
    HolderWith (⟨L, hL⟩ + 2 * ⟨M, hM⟩) α g := by
  let K : ℝ≥0 := ⟨L, hL⟩
  let M' : ℝ≥0 := ⟨M, hM⟩
  change HolderWith (K + 2 * M') α g
  have hK_eq : (K : ℝ) = L := rfl
  have hM'_eq : (M' : ℝ) = M := rfl
  have hlip : LipschitzWith K g :=
    lipschitzWith_of_nnNorm_deriv_le hg fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, hK_eq]
      exact hd x
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq]
  rcases le_or_gt (dist x y) 1 with hd1 | hd1
  · have h1 : |g x - g y| ≤ L * dist x y := by
      simpa [Real.dist_eq, hK_eq] using hlip.dist_le_mul x y
    have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdp
      · rw [← hd0]; exact Real.rpow_nonneg le_rfl _
      · calc dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ dist x y ^ (α : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hdp hd1 (by exact_mod_cast hα)
    calc |g x - g y| ≤ L * dist x y := h1
      _ ≤ L * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow hL
      _ ≤ ((K + 2 * M' : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, hK_eq, hM'_eq]
          linarith
  · have hpow : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hd1.le α.coe_nonneg
    have h2 : |g x - g y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hb x, hb y])
    calc |g x - g y| ≤ 2 * M := h2
      _ ≤ 2 * M * dist x y ^ (α : ℝ) := by nlinarith
      _ ≤ ((K + 2 * M' : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, hK_eq, hM'_eq]
          linarith

/-- `R`-independent `α`-Hölder bound on `deriv (deriv (flatIntervalCutoff R))` for `α ≤ 1`. -/
theorem flatIntervalCutoff_secondDeriv_holderWith {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ H : ℝ≥0, ∀ R : ℝ, HolderWith H α (deriv (deriv (flatIntervalCutoff R))) := by
  obtain ⟨_, K₂, K₃, _, hK₂, hK₃, hbd⟩ := flatIntervalCutoff_deriv_bounds
  refine ⟨⟨K₃, hK₃⟩ + 2 * ⟨K₂, hK₂⟩, fun R ↦ ?_⟩
  have hcd : ContDiff ℝ ∞ (flatIntervalCutoff R) := contDiff_flatIntervalCutoff R
  have hd1 : ContDiff ℝ ∞ (deriv (flatIntervalCutoff R)) :=
    (contDiff_infty_iff_deriv.mp hcd).2
  have hd2 : ContDiff ℝ ∞ (deriv (deriv (flatIntervalCutoff R))) :=
    (contDiff_infty_iff_deriv.mp hd1).2
  exact holderWith_of_deriv_le_and_abs_le hK₃ hK₂ (hd2.differentiable (by simp))
    (fun x ↦ (hbd R x).2.2) (fun x ↦ (hbd R x).2.1) hα

/-- Smooth boundary-compatible initial datum `c_bdry + flatIntervalCutoff R x * (f₀ x - c_bdry)`. -/
def compactCompatInit (f₀ : ℝ → ℝ) (c_bdry R x : ℝ) : ℝ :=
  c_bdry + flatIntervalCutoff R x * (f₀ x - c_bdry)

theorem compactCompatInit_def (f₀ : ℝ → ℝ) (c_bdry R : ℝ) :
    compactCompatInit f₀ c_bdry R =
      fun x ↦ c_bdry + flatIntervalCutoff R x * (f₀ x - c_bdry) := by
  rfl

@[simp]
theorem compactCompatInit_apply (f₀ : ℝ → ℝ) (c_bdry R x : ℝ) :
    compactCompatInit f₀ c_bdry R x = c_bdry + flatIntervalCutoff R x * (f₀ x - c_bdry) := by
  rfl

/-- `compactCompatInit f₀ c_bdry R` inherits `ContDiff ℝ n` smoothness from `f₀` for `n ≤ ∞`. -/
theorem contDiff_compactCompatInit {n : WithTop ℕ∞} (hn : n ≤ ∞) {f₀ : ℝ → ℝ} (c_bdry R : ℝ)
    (hf₀ : ContDiff ℝ n f₀) :
    ContDiff ℝ n (compactCompatInit f₀ c_bdry R) := by
  rw [compactCompatInit_def]
  exact contDiff_const.add (((contDiff_flatIntervalCutoff R).of_le hn).mul (hf₀.sub contDiff_const))

/-- On `|x| ≤ R - 1 / 2`, `compactCompatInit f₀ c_bdry R x = f₀ x`. -/
theorem compactCompatInit_eq_left {f₀ : ℝ → ℝ} {c_bdry R x : ℝ} (hx : |x| ≤ R - 1 / 2) :
    compactCompatInit f₀ c_bdry R x = f₀ x := by
  rw [compactCompatInit_apply, flatIntervalCutoff_eq_one hx]
  ring

/-- Outside `|x| < R - 1 / 4`, `compactCompatInit f₀ c_bdry R x = c_bdry`. -/
theorem compactCompatInit_eq_bdry {f₀ : ℝ → ℝ} {c_bdry R x : ℝ} (hx : R - 1 / 4 ≤ |x|) :
    compactCompatInit f₀ c_bdry R x = c_bdry := by
  rw [compactCompatInit_apply, flatIntervalCutoff_eq_zero hx]
  ring

/-- `compactCompatInit` preserves `[m, M]` bounds when `f₀ x ∈ [m, M]` and `c_bdry ∈ [m, M]`. -/
theorem compactCompatInit_mem_Icc {f₀ : ℝ → ℝ} {c_bdry R m M x : ℝ}
    (hf₀ : m ≤ f₀ x ∧ f₀ x ≤ M) (hcm : m ≤ c_bdry) (hcM : c_bdry ≤ M) :
    m ≤ compactCompatInit f₀ c_bdry R x ∧ compactCompatInit f₀ c_bdry R x ≤ M := by
  rw [compactCompatInit_apply]
  obtain ⟨h0, h1⟩ := flatIntervalCutoff_mem_Icc R x
  have h1' : 0 ≤ 1 - flatIntervalCutoff R x := sub_nonneg.mpr h1
  have hid : c_bdry + flatIntervalCutoff R x * (f₀ x - c_bdry) =
      (1 - flatIntervalCutoff R x) * c_bdry + flatIntervalCutoff R x * f₀ x := by ring
  rw [hid]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma compactCompatInit_deriv_formulas {f₀ : ℝ → ℝ} (c_bdry R : ℝ)
    (hf₀ : ContDiff ℝ 2 f₀) (x : ℝ) :
    deriv (compactCompatInit f₀ c_bdry R) x =
      deriv (flatIntervalCutoff R) x * (f₀ x - c_bdry) +
        flatIntervalCutoff R x * deriv f₀ x ∧
    deriv (deriv (compactCompatInit f₀ c_bdry R)) x =
      deriv (deriv (flatIntervalCutoff R)) x * (f₀ x - c_bdry) +
        2 * deriv (flatIntervalCutoff R) x * deriv f₀ x +
        flatIntervalCutoff R x * deriv (deriv f₀) x := by
  have hcut : ContDiff ℝ ∞ (flatIntervalCutoff R) := contDiff_flatIntervalCutoff R
  have hf₁ : ContDiff ℝ 1 f₀ := hf₀.of_le one_le_two
  have hdf₀ : ContDiff ℝ 1 (deriv f₀) := by
    simpa using (contDiff_succ_iff_deriv.mp (hf₀ : ContDiff ℝ (1 + 1) f₀)).2.2
  have hd_cut1 : ∀ y, HasDerivAt (flatIntervalCutoff R)
      (deriv (flatIntervalCutoff R) y) y := fun y ↦
    (hcut.differentiable (by simp) y).hasDerivAt
  have hd_cut2 : ∀ y, HasDerivAt (deriv (flatIntervalCutoff R))
      (deriv (deriv (flatIntervalCutoff R)) y) y := fun y ↦
    ((contDiff_infty_iff_deriv.mp hcut).2.differentiable (by simp) y).hasDerivAt
  have hd_f1 : ∀ y, HasDerivAt (fun z ↦ f₀ z - c_bdry) (deriv f₀ y) y := fun y ↦
    ((hf₁.differentiable (by norm_num) y).hasDerivAt).sub_const c_bdry
  have hd_f2 : ∀ y, HasDerivAt (deriv f₀) (deriv (deriv f₀) y) y := fun y ↦
    (hdf₀.differentiable (by norm_num) y).hasDerivAt
  have h_d1 : ∀ y, deriv (compactCompatInit f₀ c_bdry R) y =
      deriv (flatIntervalCutoff R) y * (f₀ y - c_bdry) +
        flatIntervalCutoff R y * deriv f₀ y := fun y ↦ by
    rw [compactCompatInit_def]
    exact (((hd_cut1 y).mul (hd_f1 y)).const_add c_bdry).deriv
  have h_d2 : deriv (deriv (compactCompatInit f₀ c_bdry R)) x =
      deriv (deriv (flatIntervalCutoff R)) x * (f₀ x - c_bdry) +
        2 * deriv (flatIntervalCutoff R) x * deriv f₀ x +
        flatIntervalCutoff R x * deriv (deriv f₀) x := by
    rw [show deriv (compactCompatInit f₀ c_bdry R) = _ from funext h_d1]
    have hd := ((hd_cut2 x).mul (hd_f1 x)).add ((hd_cut1 x).mul (hd_f2 x))
    convert hd.deriv using 1; ring
  exact ⟨h_d1 x, h_d2⟩

/-- `R`-independent `C^1` and `C^2` bounds for `compactCompatInit f₀ c_bdry R`. -/
theorem compactCompatInit_c2_bounds {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {f₀ : ℝ → ℝ} (c_bdry R : ℝ),
      ContDiff ℝ 2 f₀ → (∀ x, |f₀ x - c_bdry| ≤ B₀) → (∀ x, |deriv f₀ x| ≤ B₁) →
      (∀ x, |deriv (deriv f₀) x| ≤ B₂) → ∀ x,
        |deriv (compactCompatInit f₀ c_bdry R) x| ≤ C₁ ∧
        |deriv (deriv (compactCompatInit f₀ c_bdry R)) x| ≤ C₂ := by
  obtain ⟨K₁, K₂, _, hK₁, hK₂, _, hbd⟩ := flatIntervalCutoff_deriv_bounds
  refine ⟨K₁ * B₀ + B₁, K₂ * B₀ + 2 * K₁ * B₁ + B₂, by positivity, by positivity, ?_⟩
  intro f₀ c_bdry R hf₀ hf₀_bd hf₁_bd hf₂_bd x
  obtain ⟨hd1, hd2⟩ := compactCompatInit_deriv_formulas c_bdry R hf₀ x
  have hc_abs : |flatIntervalCutoff R x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(flatIntervalCutoff_mem_Icc R x).1],
      (flatIntervalCutoff_mem_Icc R x).2⟩
  have hcut1 := (hbd R x).1; have hcut2 := (hbd R x).2.1
  have hf0x := hf₀_bd x; have hf1x := hf₁_bd x; have hf2x := hf₂_bd x
  refine ⟨?_, ?_⟩
  · rw [hd1]
    calc |deriv (flatIntervalCutoff R) x * (f₀ x - c_bdry) + flatIntervalCutoff R x * deriv f₀ x|
        ≤ |deriv (flatIntervalCutoff R) x| * |f₀ x - c_bdry| +
            |flatIntervalCutoff R x| * |deriv f₀ x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ K₁ * B₀ + 1 * B₁ := by gcongr
      _ = K₁ * B₀ + B₁ := by ring
  · rw [hd2]
    calc |deriv (deriv (flatIntervalCutoff R)) x * (f₀ x - c_bdry) +
          2 * deriv (flatIntervalCutoff R) x * deriv f₀ x +
          flatIntervalCutoff R x * deriv (deriv f₀) x|
        ≤ |deriv (deriv (flatIntervalCutoff R)) x * (f₀ x - c_bdry)| +
          |2 * deriv (flatIntervalCutoff R) x * deriv f₀ x| +
          |flatIntervalCutoff R x * deriv (deriv f₀) x| := abs_add_three_le _ _ _
      _ = |deriv (deriv (flatIntervalCutoff R)) x| * |f₀ x - c_bdry| +
          2 * |deriv (flatIntervalCutoff R) x| * |deriv f₀ x| +
          |flatIntervalCutoff R x| * |deriv (deriv f₀) x| := by
          simp [abs_mul]
      _ ≤ K₂ * B₀ + 2 * K₁ * B₁ + 1 * B₂ := by gcongr
      _ = K₂ * B₀ + 2 * K₁ * B₁ + B₂ := by ring

private lemma holderWith_mul_of_bounds {a b : ℝ → ℝ} {Ha Hb Ma Mb : ℝ≥0} {α : ℝ≥0}
    (ha_h : HolderWith Ha α a) (hb_h : HolderWith Hb α b)
    (ha_b : ∀ x, |a x| ≤ Ma) (hb_b : ∀ x, |b x| ≤ Mb) :
    HolderWith (Ma * Hb + Mb * Ha) α (fun x ↦ a x * b x) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq, show a x * b x - a y * b y = a x * (b x - b y) + (a x - a y) * b y by ring]
  have h1 := hb_h.dist_le x y; have h2 := ha_h.dist_le x y
  rw [Real.dist_eq] at h1 h2
  have hax := ha_b x
  have hby := hb_b y
  calc |a x * (b x - b y) + (a x - a y) * b y|
      ≤ |a x| * |b x - b y| + |a x - a y| * |b y| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ (Ma : ℝ) * ((Hb : ℝ) * dist x y ^ (α : ℝ)) +
          ((Ha : ℝ) * dist x y ^ (α : ℝ)) * (Mb : ℝ) := by gcongr
    _ = ↑(Ma * Hb + Mb * Ha) * dist x y ^ (α : ℝ) := by push_cast; ring

private lemma holderWith_const_mul {a : ℝ → ℝ} {H c : ℝ≥0} {α : ℝ≥0} (ha : HolderWith H α a) :
    HolderWith (c * H) α (fun x ↦ (c : ℝ) * a x) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  have hd := ha.dist_le x y
  rw [Real.dist_eq] at hd ⊢
  rw [show (c : ℝ) * a x - c * a y = c * (a x - a y) by ring, abs_mul,
    abs_of_nonneg c.coe_nonneg]
  calc (c : ℝ) * |a x - a y| ≤ c * (H * dist x y ^ (α : ℝ)) := by gcongr
    _ = ↑(c * H) * dist x y ^ (α : ℝ) := by push_cast; ring

/-- `R`-independent `α`-Hölder bound on `deriv (deriv (compactCompatInit f₀ c_bdry R))`
for `α ≤ 1`. -/
theorem compactCompatInit_secondDeriv_holderWith {α H₂ : ℝ≥0} (hα : α ≤ 1)
    {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ H : ℝ≥0, ∀ {f₀ : ℝ → ℝ} (c_bdry R : ℝ),
      ContDiff ℝ 2 f₀ → (∀ x, |f₀ x - c_bdry| ≤ B₀) → (∀ x, |deriv f₀ x| ≤ B₁) →
      (∀ x, |deriv (deriv f₀) x| ≤ B₂) → HolderWith H₂ α (deriv (deriv f₀)) →
      HolderWith H α (deriv (deriv (compactCompatInit f₀ c_bdry R))) := by
  obtain ⟨K₁, K₂, _, hK₁, hK₂, _, hbd⟩ := flatIntervalCutoff_deriv_bounds
  obtain ⟨H_cut, hH_cut⟩ := flatIntervalCutoff_secondDeriv_holderWith hα
  let m0 : ℝ≥0 := ⟨B₀, hB₀⟩; let m1 : ℝ≥0 := ⟨B₁, hB₁⟩; let m2 : ℝ≥0 := ⟨B₂, hB₂⟩
  let k1 : ℝ≥0 := ⟨K₁, hK₁⟩; let k2 : ℝ≥0 := ⟨K₂, hK₂⟩
  let H_f0 : ℝ≥0 := m1 + 2 * m0; let H_f1 : ℝ≥0 := m2 + 2 * m1
  let H_c0 : ℝ≥0 := k1 + 2 * 1; let H_c1 : ℝ≥0 := k2 + 2 * k1
  let H : ℝ≥0 := (k2 * H_f0 + m0 * H_cut) + (2 * k1 * H_f1 + m1 * (2 * H_c1)) +
    (1 * H₂ + m2 * H_c0)
  refine ⟨H, fun {f₀} c_bdry R hf₀ hf₀_bd hf₁_bd hf₂_bd hf₂_hold ↦ ?_⟩
  have hcut : ContDiff ℝ ∞ (flatIntervalCutoff R) := contDiff_flatIntervalCutoff R
  have hdcut : ContDiff ℝ ∞ (deriv (flatIntervalCutoff R)) := (contDiff_infty_iff_deriv.mp hcut).2
  have hdf₀ : ContDiff ℝ 1 (deriv f₀) := by
    simpa using (contDiff_succ_iff_deriv.mp (hf₀ : ContDiff ℝ (1 + 1) f₀)).2.2
  have hc_abs : ∀ x, |flatIntervalCutoff R x| ≤ ((1 : ℝ≥0) : ℝ) := fun x ↦ by
    rw [NNReal.coe_one]
    exact abs_le.mpr ⟨by linarith [(flatIntervalCutoff_mem_Icc R x).1],
      (flatIntervalCutoff_mem_Icc R x).2⟩
  have hc0_hold : HolderWith H_c0 α (flatIntervalCutoff R) :=
    holderWith_of_deriv_le_and_abs_le hK₁ zero_le_one (hcut.differentiable (by simp))
      (fun x ↦ (hbd R x).1) (fun x ↦ by simpa using hc_abs x) hα
  have hc1_hold : HolderWith H_c1 α (deriv (flatIntervalCutoff R)) :=
    holderWith_of_deriv_le_and_abs_le hK₂ hK₁ (hdcut.differentiable (by simp))
      (fun x ↦ (hbd R x).2.1) (fun x ↦ (hbd R x).1) hα
  have hf0_hold : HolderWith H_f0 α (fun x ↦ f₀ x - c_bdry) :=
    holderWith_of_deriv_le_and_abs_le hB₁ hB₀
      ((hf₀.of_le one_le_two).differentiable (by norm_num) |>.sub_const c_bdry)
      (fun x ↦ by simpa [deriv_sub_const] using hf₁_bd x) hf₀_bd hα
  have hf1_hold : HolderWith H_f1 α (deriv f₀) :=
    holderWith_of_deriv_le_and_abs_le hB₂ hB₁ (hdf₀.differentiable (by norm_num))
      hf₂_bd hf₁_bd hα
  have hp1 := holderWith_mul_of_bounds (Ma := k2) (Mb := m0) (hH_cut R) hf0_hold
    (fun x ↦ (hbd R x).2.1) hf₀_bd
  have hp2 := holderWith_mul_of_bounds (Ma := 2 * k1) (Mb := m1)
    (holderWith_const_mul (c := 2) hc1_hold) hf1_hold
    (fun x ↦ by
      rw [show ((2 * k1 : ℝ≥0) : ℝ) = 2 * K₁ by push_cast; rfl]
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (hbd R x).1 zero_le_two)
    hf₁_bd
  have hp3 := holderWith_mul_of_bounds (Ma := 1) (Mb := m2) hc0_hold hf₂_hold hc_abs hf₂_bd
  have heq :
      ((fun x ↦ deriv (deriv (flatIntervalCutoff R)) x * (f₀ x - c_bdry)) +
        (fun x ↦ ((2 : ℝ≥0) : ℝ) * deriv (flatIntervalCutoff R) x * deriv f₀ x) +
        (fun x ↦ flatIntervalCutoff R x * deriv (deriv f₀) x)) =
      deriv (deriv (compactCompatInit f₀ c_bdry R)) := funext fun x ↦ by
    simp only [Pi.add_apply, NNReal.coe_ofNat]
    simpa [mul_assoc] using (compactCompatInit_deriv_formulas c_bdry R hf₀ x).2.symm
  rw [← heq]
  exact (hp1.add hp2).add hp3

/-- When `f₀ = c_bdry` outside `|x| ≤ R₀ + 1` and `R ≥ R₀ + 2`, `compactCompatInit` is `f₀`. -/
theorem compactCompatInit_eq_of_outside {f₀ : ℝ → ℝ} {c_bdry R₀ R : ℝ}
    (hf₀ : ∀ x, R₀ + 1 < |x| → f₀ x = c_bdry) (hR : R₀ + 2 ≤ R) :
    compactCompatInit f₀ c_bdry R = f₀ := by
  ext x
  by_cases hx : |x| ≤ R - 1 / 2
  · rw [compactCompatInit_apply, flatIntervalCutoff_eq_one hx]
    ring
  · push Not at hx
    have hfx : f₀ x = c_bdry := hf₀ x (by linarith)
    rw [compactCompatInit_apply, hfx, sub_self, mul_zero, add_zero]

end

end Papers.arxiv_2401_02768

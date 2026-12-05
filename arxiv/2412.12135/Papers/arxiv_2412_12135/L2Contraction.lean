module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleena Thomas, Abhijith Ajayakumar, Raju K.
   George, "Controllability of a Class of Nonlinear Networked Systems", arXiv:2412.12135v1 (2024),
   https://arxiv.org/abs/2412.12135v1 (published in Mathematics of Control, Signals, and Systems,
   2026, DOI: https://doi.org/10.1007/s00498-026-00463-x). Original e-print copyright (c) 2024
   Aleena Thomas, Abhijith Ajayakumar, Raju K. George, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2412_12135.SolutionOperator

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# $\mathcal{L}^2[t_0, t_1]$ Solution Operator and Contraction (`arXiv:2412.12135v1`)

Formalization of the $\mathcal{L}^2[t_0, t_1]$ solution map
$\mathcal{K} : \mathcal{L}^2([t_0, t_1], \mathbb{R}^d) \to \mathcal{L}^2([t_0, t_1],
\mathbb{R}^d)$ from Eq. (3) (`main.tex:69`), proving its well-definedness, sharp
Cauchy--Schwarz $L^2$-contraction estimate with constants $1/\sqrt{3}$ and $1/\sqrt{2}$ bounded
by `repairedContractionFactor`, and extraction of a continuous classical steering trajectory from
its unique $\mathcal{L}^2$ fixed point.

## Main declarations

* `intervalIntegrable_nonlinearity_of_lp`: every $\mathcal{L}^2([t_0, t_1])$ curve produces an
  interval-integrable nonlinear forcing $\tau \mapsto F(\tau, x(\tau))$ when $\rho = 1$ or
  $\alpha = 0$.
* `solutionMapLp`, `coeFn_solutionMapLp`: the $\mathcal{L}^2[t_0, t_1]$ solution operator
  (Eq. (3)) on `MeasureTheory.Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))`.
* `dist_solutionMapLp_le_sharp`, `dist_solutionMapLp_le`: sharp $L^2$ contraction estimate with
  $(1/\sqrt{3}, 1/\sqrt{2})$ weights and its bound by `repairedContractionFactor`.
* `exists_isCompactClassicalSolution_of_lp_repaired_boydWong`: existence of a continuous
  classical steering solution $(X, U)$ of Eq. (2) from the unique $\mathcal{L}^2$ fixed
  point of `solutionMapLp`.

## Source correspondence

* `main.tex` (`arXiv:2412.12135v1`):
  - Section 2, Eq. (3) ($\mathcal{K} : \mathcal{L}^2[t_0, t_1] \to
    \mathcal{L}^2[t_0, t_1]$): `solutionMapLp`, `coeFn_solutionMapLp`.
  - Section 2, Theorem 2.1: `dist_solutionMapLp_le_sharp`,
    `dist_solutionMapLp_le`, `exists_isCompactClassicalSolution_of_lp_repaired_boydWong`.
-/

public section

namespace Papers.arxiv_2412_12135

open Filter MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. $\mathcal{L}^2$ well-definedness and measurability of the nonlinearity -/

section L2WellDefinedness

private lemma memLp_two_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hg : ContinuousOn g (Icc t₀ t₁)) :
    MemLp g 2 (volume.restrict (Icc t₀ t₁)) := by
  let g_ext : ℝ → E := Set.IccExtend ht₀₁ fun τ ↦ g τ.1
  have hg_ext_cont : Continuous g_ext :=
    Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.mp hg)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc t₀ t₁)) := by
    refine hg_ext_cont.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact Set.IccExtend_of_mem (h := ht₀₁) (fun r : Icc t₀ t₁ ↦ g r.1) hτ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (memLp_const (max C 0) (p := 2) (μ := volume.restrict (Icc t₀ t₁))).mono' hg_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  simpa only [Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)] using
    (hC τ hτ).trans (le_max_left C 0)

private lemma aestronglyMeasurable_nonlinearity_of_lp {d : Type*} [Fintype d]
    {F : ℝ → (d → ℝ) → (d → ℝ)} {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (X : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))) :
    AEStronglyMeasurable (fun τ ↦ WithLp.toLp 2 (F τ (X τ).ofLp))
      (volume.restrict (Icc t₀ t₁)) := by
  have hF_joint : ContinuousOn (Function.uncurry F) (Icc t₀ t₁ ×ˢ univ) :=
    continuousOn_nonlinearity_of_holder hα hFt hF_holder (hcase.imp (fun h ↦ by linarith) id)
  let domCont : C(↥(Icc t₀ t₁ ×ˢ (univ : Set (d → ℝ))), d → ℝ) :=
    ⟨Set.domRestrict (Icc t₀ t₁ ×ˢ univ) (Function.uncurry F),
      continuousOn_iff_continuous_domRestrict.mp hF_joint⟩
  let F_ext : ℝ × EuclideanSpace ℝ d → EuclideanSpace ℝ d := fun p ↦
    WithLp.toLp 2 (domCont ⟨((Set.projIcc t₀ t₁ ht₀₁ p.1).1, p.2.ofLp),
      ⟨(Set.projIcc t₀ t₁ ht₀₁ p.1).2, trivial⟩⟩)
  have hF_ext_cont : Continuous F_ext := by
    refine (EuclideanSpace.equiv d ℝ).symm.continuous.comp (domCont.continuous.comp ?_)
    exact Continuous.subtype_mk
      (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
        ((EuclideanSpace.equiv d ℝ).continuous.comp continuous_snd)) _
  have hmeas_pair : AEStronglyMeasurable (fun τ : ℝ ↦ (τ, X τ)) (volume.restrict (Icc t₀ t₁)) :=
    aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable X)
  refine (hF_ext_cont.comp_aestronglyMeasurable hmeas_pair).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hp : Set.projIcc t₀ t₁ ht₀₁ τ = ⟨τ, hτ⟩ := Set.projIcc_of_mem ht₀₁ hτ
  dsimp only [F_ext, domCont]
  rw [hp]
  rfl

private lemma memLp_nonlinearity_of_lp {d : Type*} [Fintype d]
    {F : ℝ → (d → ℝ) → (d → ℝ)} {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (X : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))) :
    MemLp (fun τ ↦ WithLp.toLp 2 (F τ (X τ).ofLp)) 2 (volume.restrict (Icc t₀ t₁)) := by
  let μ := volume.restrict (Icc t₀ t₁)
  have hmeas := aestronglyMeasurable_nonlinearity_of_lp ht₀₁ hα hFt hF_holder hcase X
  have h0_cont : ContinuousOn (fun τ ↦ WithLp.toLp 2 (F τ 0)) (Icc t₀ t₁) :=
    (EuclideanSpace.equiv d ℝ).symm.continuous.comp_continuousOn (hFt 0)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn h0_cont
  let bound : ℝ → ℝ := fun τ ↦ max C₀ 0 + α * ‖X τ‖
  have hbound_mem : MemLp bound 2 μ :=
    (memLp_const (max C₀ 0)).add ((Lp.memLp X).norm.const_mul α)
  refine hbound_mem.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have htri : ‖WithLp.toLp 2 (F τ (X τ).ofLp)‖ ≤
      ‖WithLp.toLp 2 (F τ (X τ).ofLp - F τ 0)‖ + ‖WithLp.toLp 2 (F τ 0)‖ := by
    have heq : WithLp.toLp 2 (F τ (X τ).ofLp) =
        WithLp.toLp 2 (F τ (X τ).ofLp - F τ 0) + WithLp.toLp 2 (F τ 0) := by ext i; simp
    rw [heq]
    exact norm_add_le _ _
  have hhold : ‖WithLp.toLp 2 (F τ (X τ).ofLp - F τ 0)‖ ≤ α * ‖X τ‖ := by
    have h1 := hF_holder τ hτ (X τ).ofLp 0
    have hnorm : ‖WithLp.toLp 2 ((X τ).ofLp - 0)‖ = ‖X τ‖ := by rw [sub_zero, WithLp.toLp_ofLp]
    rw [hnorm] at h1
    rcases hcase with rfl | rfl
    · simpa only [Real.rpow_one] using h1
    · simpa only [zero_mul] using h1
  have h0_le : ‖WithLp.toLp 2 (F τ 0)‖ ≤ max C₀ 0 := (hC₀ τ hτ).trans (le_max_left C₀ 0)
  have hle : ‖WithLp.toLp 2 (F τ (X τ).ofLp)‖ ≤ bound τ := by dsimp [bound]; linarith
  have hbound_nn : 0 ≤ bound τ := add_nonneg (le_max_right C₀ 0) (mul_nonneg hα (norm_nonneg _))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hbound_nn] using hle

/-- Every $\mathcal{L}^2([t_0, t_1], \mathbb{R}^d)$ trajectory induces an interval-integrable
nonlinear forcing $\tau \mapsto F(\tau, X(\tau))$ on $[t_0, t_1]$ when $\rho = 1$ or $\alpha = 0$.
-/
theorem intervalIntegrable_nonlinearity_of_lp {d : Type*} [Fintype d]
    {F : ℝ → (d → ℝ) → (d → ℝ)} {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (X : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))) :
    IntervalIntegrable (fun τ ↦ F τ (X τ).ofLp) volume t₀ t₁ := by
  have hmem2 := memLp_nonlinearity_of_lp ht₀₁ hα hFt hF_holder hcase X
  have hint_lp : IntegrableOn (fun τ ↦ WithLp.toLp 2 (F τ (X τ).ofLp)) (Icc t₀ t₁) volume :=
    memLp_one_iff_integrable.mp (hmem2.mono_exponent (by norm_num))
  have hint_Icc : IntegrableOn (fun τ ↦ F τ (X τ).ofLp) (Icc t₀ t₁) volume :=
    (EuclideanSpace.equiv d ℝ).toContinuousLinearMap.integrable_comp hint_lp
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀₁).mpr
    (hint_Icc.mono_set Ioc_subset_Icc_self)

private lemma memLp_solutionMap_of_lp {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))) :
    MemLp (fun τ ↦ WithLp.toLp 2 (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (fun s ↦ (X s).ofLp) τ))
      2 (volume.restrict (Icc t₀ t₁)) :=
  memLp_two_of_continuousOn_Icc ht₀₁ ((EuclideanSpace.equiv d ℝ).symm.continuous.comp_continuousOn
    (continuousOn_solutionMap 𝒜 ℬ F ht₀₁ x₀ x₁
      (intervalIntegrable_nonlinearity_of_lp ht₀₁ hα hFt hF_holder hcase X)))

/-- Solution operator $\mathcal{K}$ viewed on $\mathcal{L}^2([t_0, t_1], \mathbb{R}^d_{\ell^2})$.
-/
noncomputable def solutionMapLp {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))) :
    Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁)) :=
  (memLp_solutionMap_of_lp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X).toLp
    (fun τ ↦ WithLp.toLp 2 (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (fun s ↦ (X s).ofLp) τ))

/-- Almost-everywhere evaluation of `solutionMapLp` on $[t_0, t_1]$. -/
theorem coeFn_solutionMapLp {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))) :
    ⇑(solutionMapLp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X)
      =ᵐ[volume.restrict (Icc t₀ t₁)]
      fun τ ↦ WithLp.toLp 2 (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (fun s ↦ (X s).ofLp) τ) :=
  MemLp.coeFn_toLp (memLp_solutionMap_of_lp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X)

end L2WellDefinedness

/-! ### 2. Sharp $\mathcal{L}^2$ Cauchy--Schwarz contraction and classical fixed-point theorem -/

section L2ContractionTheorem

private lemma norm_toLp_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ :=
  Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)

private lemma norm_sq_eq_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure ℝ} (Z : Lp E 2 μ) :
    ‖Z‖ ^ 2 = ∫ τ, ‖Z τ‖ ^ 2 ∂μ := by
  have h1 : ‖Z‖ ^ 2 = @inner ℝ (Lp E 2 μ) _ Z Z := (real_inner_self_eq_norm_sq Z).symm
  rw [h1, MeasureTheory.L2.inner_def Z Z]
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ real_inner_self_eq_norm_sq (Z τ))

private lemma intervalIntegral_norm_sub_le_sqrt_mul_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t₀ t₁ t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (X Y : Lp E 2 (volume.restrict (Icc t₀ t₁))) :
    ∫ τ in t₀..t, ‖X τ - Y τ‖ ≤ Real.sqrt (t - t₀) * dist X Y := by
  let μ := volume.restrict (Icc t₀ t₁)
  let μ_t := volume.restrict (Icc t₀ t)
  have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
  let dxy : ℝ → ℝ := fun τ ↦ ‖X τ - Y τ‖
  have hdxy_mem : MemLp dxy (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact ((Lp.memLp X).sub (Lp.memLp Y)).norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (memLp_const (1 : ℝ) (p := ENNReal.ofReal 2) (μ := μ_t))
    (hdxy_mem.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hlhs : ∫ τ in t₀..t, ‖X τ - Y τ‖ = ∫ τ, (1 : ℝ) * dxy τ ∂μ_t := by
    rw [intervalIntegral.integral_of_le ht.1]
    simp only [one_mul, dxy]
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  have hone_int : ∫ τ, (1 : ℝ) ^ (2 : ℝ) ∂μ_t = t - t₀ := by
    simp only [Real.one_rpow, integral_const, smul_eq_mul, mul_one, μ_t,
      Measure.restrict_apply_univ, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
  have hsq_eq : (fun τ ↦ dxy τ ^ (2 : ℝ)) = fun τ ↦ dxy τ ^ 2 :=
    funext fun τ ↦ Real.rpow_two (dxy τ)
  have hdxy_sq_le : ∫ τ, dxy τ ^ (2 : ℝ) ∂μ_t ≤ dist X Y ^ 2 := by
    rw [hsq_eq]
    have hint_full : IntegrableOn (fun τ ↦ dxy τ ^ 2) (Icc t₀ t₁) volume :=
      ((Lp.memLp X).sub (Lp.memLp Y)).norm.integrable_sq
    have hmono := setIntegral_mono_set hint_full
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    have hfull_eq : ∫ τ, dxy τ ^ 2 ∂μ = dist X Y ^ 2 := by
      rw [dist_eq_norm, norm_sq_eq_integral_norm_sq (X - Y)]
      refine integral_congr_ae ((Lp.coeFn_sub X Y).mono fun τ hτ ↦ ?_)
      dsimp only [dxy]
      rw [hτ, Pi.sub_apply]
    exact hmono.trans_eq hfull_eq
  have hrhs_le : (∫ τ, dxy τ ^ (2 : ℝ) ∂μ_t) ^ (1 / 2 : ℝ) ≤ dist X Y := by
    have h1 : (∫ τ, dxy τ ^ (2 : ℝ) ∂μ_t) ^ (1 / 2 : ℝ) ≤ (dist X Y ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow
        (integral_nonneg fun τ ↦ Real.rpow_nonneg (norm_nonneg (X τ - Y τ)) (2 : ℝ))
        hdxy_sq_le (by norm_num)
    have hsq : (dist X Y ^ 2) ^ (1 / 2 : ℝ) = dist X Y := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq dist_nonneg]
    exact h1.trans_eq hsq
  rw [hlhs]
  refine hcs.trans ?_
  rw [hone_int, ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left hrhs_le (Real.sqrt_nonneg _)

private lemma norm_toLp_real_eq_sqrt_integral {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Icc t₀ t₁))) :
    ‖hg.toLp g‖ = Real.sqrt (∫ τ in t₀..t₁, g τ ^ 2) := by
  have hsq : ‖hg.toLp g‖ ^ 2 = ∫ τ in t₀..t₁, g τ ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq (hg.toLp g), intervalIntegral.integral_of_le ht₀₁,
      setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ((MemLp.coeFn_toLp hg).mono fun τ hτ ↦ ?_)
    dsimp only
    rw [hτ, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg (hg.toLp g)), hsq]

private lemma norm_toLp_tSub_eq {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hg : MemLp (fun τ ↦ τ - t₀) 2 (volume.restrict (Icc t₀ t₁))) :
    ‖hg.toLp (fun τ ↦ τ - t₀)‖ = Real.sqrt ((t₁ - t₀) ^ 3 / 3) := by
  rw [norm_toLp_real_eq_sqrt_integral ht₀₁ hg]
  have hd : ∀ τ ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun r : ℝ ↦ (r - t₀) ^ 3 / 3) ((τ - t₀) ^ 2) τ := by
    intro τ _
    have h1 := HasDerivAt.div_const
      ((hasDerivAt_pow 3 (τ - t₀)).scomp τ ((hasDerivAt_id τ).sub_const t₀)) 3
    refine h1.congr_deriv ?_
    push_cast
    rw [one_smul]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable t₀ t₁)
  simpa [sub_self] using congrArg Real.sqrt hftc

private lemma norm_toLp_sqrt_tSub_eq {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hg : MemLp (fun τ ↦ Real.sqrt (τ - t₀)) 2 (volume.restrict (Icc t₀ t₁))) :
    ‖hg.toLp (fun τ ↦ Real.sqrt (τ - t₀))‖ = Real.sqrt ((t₁ - t₀) ^ 2 / 2) := by
  rw [norm_toLp_real_eq_sqrt_integral ht₀₁ hg]
  have hint_eq : ∫ τ in t₀..t₁, Real.sqrt (τ - t₀) ^ 2 = ∫ τ in t₀..t₁, (τ - t₀) := by
    rw [intervalIntegral.integral_of_le ht₀₁, intervalIntegral.integral_of_le ht₀₁]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ Real.sq_sqrt (sub_nonneg.mpr hτ.1.le)
  have hd : ∀ τ ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun r : ℝ ↦ (r - t₀) ^ 2 / 2) (τ - t₀) τ := by
    intro τ _
    have h1 := HasDerivAt.div_const
      ((hasDerivAt_pow 2 (τ - t₀)).scomp τ ((hasDerivAt_id τ).sub_const t₀)) 2
    refine h1.congr_deriv ?_
    push_cast
    rw [one_smul]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable t₀ t₁)
  rw [hint_eq]
  simpa [sub_self] using congrArg Real.sqrt hftc

private lemma integral_diffF_le_of_lp {d : Type*} [Fintype d]
    {F : ℝ → (d → ℝ) → (d → ℝ)} {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (X Y : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁)))
    {b : ℝ} (hb : b ∈ Icc t₀ t₁) :
    ∫ τ in t₀..b, ‖WithLp.toLp 2 (F τ (X τ).ofLp - F τ (Y τ).ofLp)‖ ≤
      α * Real.sqrt (b - t₀) * dist X Y := by
  let diffF : ℝ → d → ℝ := fun τ ↦ F τ (X τ).ofLp - F τ (Y τ).ofLp
  let eL : (d → ℝ) →L[ℝ] EuclideanSpace ℝ d :=
    (EuclideanSpace.equiv d ℝ).symm.toContinuousLinearMap
  have hdiffF_int := (intervalIntegrable_nonlinearity_of_lp ht₀₁ hα hFt hF_holder hcase X).sub
    (intervalIntegrable_nonlinearity_of_lp ht₀₁ hα hFt hF_holder hcase Y)
  have hdiff_bound : ∀ s ∈ Icc t₀ t₁, ‖WithLp.toLp 2 (diffF s)‖ ≤ α * ‖X s - Y s‖ := by
    intro s hs
    have h1 := hF_holder s hs (X s).ofLp (Y s).ofLp
    have hnorm : ‖WithLp.toLp 2 ((X s).ofLp - (Y s).ofLp)‖ = ‖X s - Y s‖ := rfl
    rw [hnorm] at h1
    rcases hcase with rfl | rfl
    · simpa only [Real.rpow_one] using h1
    · simpa only [zero_mul] using h1
  have h1 : ∫ τ in t₀..b, ‖WithLp.toLp 2 (diffF τ)‖ ≤ ∫ τ in t₀..b, α * ‖X τ - Y τ‖ := by
    refine intervalIntegral.integral_mono_on hb.1 ?_ ?_ fun τ hτ ↦ ?_
    · have hd := hdiffF_int.mono_set
        (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le ht₀₁]))
      exact IntervalIntegrable.norm ⟨eL.integrable_comp hd.1, eL.integrable_comp hd.2⟩
    · have hmem1 : MemLp (fun τ ↦ ‖X τ - Y τ‖) 1 (volume.restrict (Icc t₀ t₁)) :=
        ((Lp.memLp X).sub (Lp.memLp Y)).norm.mono_exponent (by norm_num)
      have hint1 : IntegrableOn (fun τ ↦ ‖X τ - Y τ‖) (Icc t₀ t₁) volume :=
        memLp_one_iff_integrable.mp hmem1
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).mpr
        (hint1.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hb.2)))).const_mul α
    · exact hdiff_bound τ ⟨hτ.1, hτ.2.trans hb.2⟩
  have h2 : (∫ τ in t₀..b, α * ‖X τ - Y τ‖) = α * ∫ τ in t₀..b, ‖X τ - Y τ‖ :=
    intervalIntegral.integral_const_mul α _
  calc
    ∫ τ in t₀..b, ‖WithLp.toLp 2 (diffF τ)‖ ≤ α * ∫ τ in t₀..b, ‖X τ - Y τ‖ := h1.trans_eq h2
    _ ≤ α * (Real.sqrt (b - t₀) * dist X Y) :=
      mul_le_mul_of_nonneg_left (intervalIntegral_norm_sub_le_sqrt_mul_dist hb X Y) hα
    _ = α * Real.sqrt (b - t₀) * dist X Y := by ring

private lemma norm_toLp_steeringMultiplier_sub_le {d q : Type*} [Fintype d] [DecidableEq d]
    [Fintype q] {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ} {F : ℝ → (d → ℝ) → (d → ℝ)}
    {t₀ t₁ α α₀ δ ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α) (hα₀ : 0 ≤ α₀) (hδ : 0 ≤ δ)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X Y : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))) :
    ‖WithLp.toLp 2
        (steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ (fun s ↦ (X s).ofLp) -
          steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ (fun s ↦ (Y s).ofLp))‖ ≤
      δ * (α₀ * (α * Real.sqrt (t₁ - t₀) * dist X Y)) := by
  let xFun : ℝ → d → ℝ := fun s ↦ (X s).ofLp
  let yFun : ℝ → d → ℝ := fun s ↦ (Y s).ofLp
  let diffF : ℝ → d → ℝ := fun τ ↦ F τ (xFun τ) - F τ (yFun τ)
  let Φ₁ := fun τ ↦ stateTransitionMatrix 𝒜 t₁ τ *ᵥ diffF τ
  let eL : (d → ℝ) →L[ℝ] EuclideanSpace ℝ d :=
    (EuclideanSpace.equiv d ℝ).symm.toContinuousLinearMap
  have hFx := intervalIntegrable_nonlinearity_of_lp ht₀₁ hα hFt hF_holder hcase X
  have hFy := intervalIntegrable_nonlinearity_of_lp ht₀₁ hα hFt hF_holder hcase Y
  have hdiffF_int : IntervalIntegrable diffF volume t₀ t₁ := hFx.sub hFy
  have hΦ₁_int : IntervalIntegrable Φ₁ volume t₀ t₁ :=
    intervalIntegrable_continuous_matrix_mulVec (continuous_stateTransitionMatrix_right 𝒜 t₁)
      hdiffF_int
  have hΦ₁_norm :
      ‖WithLp.toLp 2 (∫ τ in t₀..t₁, Φ₁ τ)‖ ≤ α₀ * (α * Real.sqrt (t₁ - t₀) * dist X Y) := by
    have h1 := norm_toLp_intervalIntegral_le ht₀₁ hΦ₁_int
    have h2 : ∫ τ in t₀..t₁, ‖WithLp.toLp 2 (Φ₁ τ)‖ ≤
        ∫ τ in t₀..t₁, α₀ * ‖WithLp.toLp 2 (diffF τ)‖ := by
      refine intervalIntegral.integral_mono_on ht₀₁ ?_ ?_ fun τ hτ ↦ ?_
      · exact (IntervalIntegrable.norm
          ⟨eL.integrable_comp hΦ₁_int.1, eL.integrable_comp hΦ₁_int.2⟩).mono_set (by rfl)
      · exact (IntervalIntegrable.norm
          ⟨eL.integrable_comp hdiffF_int.1, eL.integrable_comp hdiffF_int.2⟩).const_mul α₀
      · exact (norm_toLp_mulVec_le (stateTransitionMatrix 𝒜 t₁ τ) (diffF τ)).trans
          (mul_le_mul_of_nonneg_right (hΦ_unif t₁ τ hτ.1 hτ.2 le_rfl) (norm_nonneg _))
    have h3 : (∫ τ in t₀..t₁, α₀ * ‖WithLp.toLp 2 (diffF τ)‖) =
        α₀ * ∫ τ in t₀..t₁, ‖WithLp.toLp 2 (diffF τ)‖ :=
      intervalIntegral.integral_const_mul α₀ _
    exact h1.trans (h2.trans (h3.trans_le (mul_le_mul_of_nonneg_left
      (integral_diffF_le_of_lp ht₀₁ hα hFt hF_holder hcase X Y (right_mem_Icc.mpr ht₀₁)) hα₀)))
  have hη_eq : steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun -
        steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ yFun =
      (continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹ *ᵥ (-∫ τ in t₀..t₁, Φ₁ τ) := by
    simp only [steeringMultiplier_def, ← Matrix.mulVec_sub]
    congr 1
    have h1 := intervalIntegrable_continuous_matrix_mulVec
      (continuous_stateTransitionMatrix_right 𝒜 t₁) hFx
    have h2 := intervalIntegrable_continuous_matrix_mulVec
      (continuous_stateTransitionMatrix_right 𝒜 t₁) hFy
    have hsub : (∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (xFun τ)) -
        (∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (yFun τ)) =
        ∫ τ in t₀..t₁, Φ₁ τ := by
      rw [← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp [Φ₁, diffF, xFun, yFun, Matrix.mulVec_sub]
    have hlin : (x₁ - stateTransitionMatrix 𝒜 t₁ t₀ *ᵥ x₀ -
          ∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (xFun τ)) -
        (x₁ - stateTransitionMatrix 𝒜 t₁ t₀ *ᵥ x₀ -
          ∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (yFun τ)) =
        -((∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (xFun τ)) -
          (∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (yFun τ))) := by abel
    rw [hlin, hsub]
  rw [hη_eq]
  have h1 := norm_toLp_mulVec_le (continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹ (-∫ τ in t₀..t₁, Φ₁ τ)
  have hneg : WithLp.toLp 2 (-∫ τ in t₀..t₁, Φ₁ τ) = -WithLp.toLp 2 (∫ τ in t₀..t₁, Φ₁ τ) := rfl
  rw [hneg, norm_neg] at h1
  exact h1.trans (mul_le_mul hW hΦ₁_norm (norm_nonneg _) hδ)

private lemma pointwise_solutionMapLp_bound {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ} {F : ℝ → (d → ℝ) → (d → ℝ)}
    {t₀ t₁ α α₀ β γ δ ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α) (hα₀ : 0 ≤ α₀) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hℬ : ‖ℬ * ℬᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X Y : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁)))
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖WithLp.toLp 2 (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (fun s ↦ (X s).ofLp) t -
        solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (fun s ↦ (Y s).ofLp) t)‖ ≤
      (α * α₀ ^ 2 * β * γ * δ * Real.sqrt (t₁ - t₀) * dist X Y) * (t - t₀) +
        (α * α₀ * dist X Y) * Real.sqrt (t - t₀) := by
  let xFun : ℝ → d → ℝ := fun s ↦ (X s).ofLp
  let yFun : ℝ → d → ℝ := fun s ↦ (Y s).ofLp
  let diffF : ℝ → d → ℝ := fun τ ↦ F τ (xFun τ) - F τ (yFun τ)
  let eL : (d → ℝ) →L[ℝ] EuclideanSpace ℝ d :=
    (EuclideanSpace.equiv d ℝ).symm.toContinuousLinearMap
  have hFx := intervalIntegrable_nonlinearity_of_lp ht₀₁ hα hFt hF_holder hcase X
  have hFy := intervalIntegrable_nonlinearity_of_lp ht₀₁ hα hFt hF_holder hcase Y
  have hdiffF_int : IntervalIntegrable diffF volume t₀ t₁ := hFx.sub hFy
  have hη_norm := norm_toLp_steeringMultiplier_sub_le ht₀₁ hα hα₀ hδ hΦ_unif hW hFt hF_holder
    hcase x₀ x₁ X Y
  let η_diff : d → ℝ :=
    steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun - steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ yFun
  let ux := steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun
  let uy := steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ yFun
  have hsub_eq : solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun t - solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ yFun t =
      ∫ τ in t₀..t, stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ (ux τ - uy τ) + diffF τ) := by
    have hux_int : IntervalIntegrable (fun τ ↦ ℬ *ᵥ ux τ) volume t₀ t :=
      (ℬ.mulVecLin.toContinuousLinearMap.continuous.comp
        (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun)).intervalIntegrable t₀ t
    have huy_int : IntervalIntegrable (fun τ ↦ ℬ *ᵥ uy τ) volume t₀ t :=
      (ℬ.mulVecLin.toContinuousLinearMap.continuous.comp
        (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ yFun)).intervalIntegrable t₀ t
    have h1 := intervalIntegrable_continuous_matrix_mulVec
      (continuous_stateTransitionMatrix_right 𝒜 t) (hux_int.add
        (hFx.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le ht₀₁]))))
    have h2 := intervalIntegrable_continuous_matrix_mulVec
      (continuous_stateTransitionMatrix_right 𝒜 t) (huy_int.add
        (hFy.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le ht₀₁]))))
    simp only [solutionMap_def, add_sub_add_left_eq_sub]
    change (∫ τ in t₀..t, stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ ux τ + F τ (xFun τ))) -
      (∫ τ in t₀..t, stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ uy τ + F τ (yFun τ))) = _
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [diffF]
    rw [← Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_sub]
    abel
  have hsub_int : IntervalIntegrable
      (fun τ ↦ stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ (ux τ - uy τ) + diffF τ)) volume t₀ t := by
    have hu : IntervalIntegrable (fun τ ↦ ℬ *ᵥ (ux τ - uy τ)) volume t₀ t :=
      (ℬ.mulVecLin.toContinuousLinearMap.continuous.comp
        ((continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun).sub
          (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ yFun))).intervalIntegrable t₀ t
    have hd := hdiffF_int.mono_set
      (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le ht₀₁]))
    exact intervalIntegrable_continuous_matrix_mulVec
      (continuous_stateTransitionMatrix_right 𝒜 t) (hu.add hd)
  rw [hsub_eq]
  refine (norm_toLp_intervalIntegral_le ht.1 hsub_int).trans ?_
  let C₁ : ℝ := α * α₀ ^ 2 * β * γ * δ * Real.sqrt (t₁ - t₀) * dist X Y
  have hd_t : IntervalIntegrable (fun τ ↦ α₀ * ‖WithLp.toLp 2 (diffF τ)‖) volume t₀ t := by
    have hd := hdiffF_int.mono_set
      (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le ht₀₁]))
    exact (IntervalIntegrable.norm ⟨eL.integrable_comp hd.1, eL.integrable_comp hd.2⟩).const_mul α₀
  have hpt : (∫ τ in t₀..t,
      ‖WithLp.toLp 2 (stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ (ux τ - uy τ) + diffF τ))‖) ≤
      ∫ τ in t₀..t, (C₁ + α₀ * ‖WithLp.toLp 2 (diffF τ)‖) := by
    refine intervalIntegral.integral_mono_on ht.1 ?_
      (intervalIntegrable_const.add hd_t) fun τ hτ ↦ ?_
    · exact (IntervalIntegrable.norm
        ⟨eL.integrable_comp hsub_int.1, eL.integrable_comp hsub_int.2⟩).mono_set (by rfl)
    · have hτ₁ : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
      have hu_eq : ℬ *ᵥ (ux τ - uy τ) =
          (ℬ * ℬᵀ) *ᵥ ((stateTransitionMatrix 𝒜 t₁ τ)ᵀ *ᵥ η_diff) := by
        simp only [ux, uy, η_diff, steeringControl_def, ← Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hBnorm : ‖WithLp.toLp 2 (ℬ *ᵥ (ux τ - uy τ))‖ ≤
          β * (γ * (δ * (α₀ * (α * Real.sqrt (t₁ - t₀) * dist X Y)))) := by
        rw [hu_eq]
        refine (norm_toLp_mulVec_le (ℬ * ℬᵀ) ((stateTransitionMatrix 𝒜 t₁ τ)ᵀ *ᵥ η_diff)).trans ?_
        refine mul_le_mul hℬ ?_ (norm_nonneg _) hβ
        exact (norm_toLp_mulVec_le (stateTransitionMatrix 𝒜 t₁ τ)ᵀ η_diff).trans
          (mul_le_mul (hΦ_tr τ hτ₁) hη_norm (norm_nonneg _) hγ)
      have htri : ‖WithLp.toLp 2 (ℬ *ᵥ (ux τ - uy τ) + diffF τ)‖ ≤
          ‖WithLp.toLp 2 (ℬ *ᵥ (ux τ - uy τ))‖ + ‖WithLp.toLp 2 (diffF τ)‖ :=
        norm_add_le (WithLp.toLp 2 (ℬ *ᵥ (ux τ - uy τ))) (WithLp.toLp 2 (diffF τ))
      refine (norm_toLp_mulVec_le (stateTransitionMatrix 𝒜 t τ)
        (ℬ *ᵥ (ux τ - uy τ) + diffF τ)).trans ?_
      refine (mul_le_mul (hΦ_unif t τ hτ.1 hτ.2 ht.2)
        (htri.trans (add_le_add hBnorm le_rfl)) (norm_nonneg _) hα₀).trans_eq ?_
      dsimp only [C₁]
      ring
  have hsplit : (∫ τ in t₀..t, (C₁ + α₀ * ‖WithLp.toLp 2 (diffF τ)‖)) =
      C₁ * (t - t₀) + α₀ * ∫ τ in t₀..t, ‖WithLp.toLp 2 (diffF τ)‖ := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hd_t,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀) C₁,
      intervalIntegral.integral_const_mul]
  refine hpt.trans (hsplit.trans_le ?_)
  have h2 := mul_le_mul_of_nonneg_left
    (integral_diffF_le_of_lp ht₀₁ hα hFt hF_holder hcase X Y ht) hα₀
  have h2' : α₀ * (α * Real.sqrt (t - t₀) * dist X Y) =
      (α * α₀ * dist X Y) * Real.sqrt (t - t₀) := by ring
  linarith [h2, h2']

/-- Sharp $\mathcal{L}^2[t_0, t_1]$ contraction estimate for `solutionMapLp`, exhibiting the
Cauchy--Schwarz weights $1/\sqrt{3}$ and $1/\sqrt{2}$ on the horizon terms. -/
theorem dist_solutionMapLp_le_sharp {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ} {F : ℝ → (d → ℝ) → (d → ℝ)}
    {t₀ t₁ α α₀ β γ δ ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α) (hα₀ : 0 ≤ α₀) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hℬ : ‖ℬ * ℬᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X Y : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))) :
    dist (solutionMapLp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X)
        (solutionMapLp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ Y) ≤
      (1 / Real.sqrt 3 * (α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) ^ 2) +
        1 / Real.sqrt 2 * (α * α₀ * (t₁ - t₀))) * dist X Y := by
  let μ := volume.restrict (Icc t₀ t₁)
  let KX := solutionMapLp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X
  let KY := solutionMapLp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ Y
  have hf1_mem : MemLp (fun τ ↦ τ - t₀) 2 μ :=
    memLp_two_of_continuousOn_Icc ht₀₁ (continuous_id.sub continuous_const).continuousOn
  have hf2_mem : MemLp (fun τ ↦ Real.sqrt (τ - t₀)) 2 μ :=
    memLp_two_of_continuousOn_Icc ht₀₁ (continuous_id.sub continuous_const).sqrt.continuousOn
  let f₁ := hf1_mem.toLp (fun τ ↦ τ - t₀)
  let f₂ := hf2_mem.toLp (fun τ ↦ Real.sqrt (τ - t₀))
  let c₁ : ℝ := α * α₀ ^ 2 * β * γ * δ * Real.sqrt (t₁ - t₀) * dist X Y
  let c₂ : ℝ := α * α₀ * dist X Y
  have hpt : ∀ᵐ τ ∂μ, ‖(KX - KY) τ‖ ≤ ‖(c₁ • f₁ + c₂ • f₂) τ‖ := by
    have hK_ae := Lp.coeFn_sub KX KY
    have hKX_ae := coeFn_solutionMapLp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X
    have hKY_ae := coeFn_solutionMapLp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ Y
    have hf_ae := Lp.coeFn_add (c₁ • f₁) (c₂ • f₂)
    have hf1_ae : ⇑(c₁ • f₁) =ᵐ[μ] fun τ ↦ c₁ * (τ - t₀) :=
      (Lp.coeFn_smul c₁ f₁).trans ((MemLp.coeFn_toLp hf1_mem).mono fun τ hτ ↦ by
        change c₁ * ⇑f₁ τ = c₁ * (τ - t₀)
        rw [hτ])
    have hf2_ae : ⇑(c₂ • f₂) =ᵐ[μ] fun τ ↦ c₂ * Real.sqrt (τ - t₀) :=
      (Lp.coeFn_smul c₂ f₂).trans ((MemLp.coeFn_toLp hf2_mem).mono fun τ hτ ↦ by
        change c₂ * ⇑f₂ τ = c₂ * Real.sqrt (τ - t₀)
        rw [hτ])
    filter_upwards [ae_restrict_mem measurableSet_Icc, hK_ae, hKX_ae, hKY_ae, hf_ae,
      hf1_ae, hf2_ae] with τ hτ hK hKX hKY hf hf1 hf2
    have hL : ‖(KX - KY) τ‖ =
        ‖WithLp.toLp 2 (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (fun s ↦ (X s).ofLp) τ -
          solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (fun s ↦ (Y s).ofLp) τ)‖ := by
      rw [hK, Pi.sub_apply, hKX, hKY]; rfl
    have hR : ‖(c₁ • f₁ + c₂ • f₂) τ‖ = c₁ * (τ - t₀) + c₂ * Real.sqrt (τ - t₀) := by
      rw [hf, Pi.add_apply, hf1, hf2]
      have hnn : 0 ≤ c₁ * (τ - t₀) + c₂ * Real.sqrt (τ - t₀) := by
        have hτ0 : 0 ≤ τ - t₀ := sub_nonneg.mpr hτ.1
        have hc₁ : 0 ≤ c₁ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg hα (by positivity)) hβ) hγ) hδ) (Real.sqrt_nonneg _)) dist_nonneg
        have hc₂ : 0 ≤ c₂ := mul_nonneg (mul_nonneg hα hα₀) dist_nonneg
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hL, hR]
    exact pointwise_solutionMapLp_bound ht₀₁ hα hα₀ hβ hγ hδ hΦ_unif hℬ hΦ_tr hW hFt
      hF_holder hcase x₀ x₁ X Y hτ
  have hnorm_le : ‖KX - KY‖ ≤ ‖c₁ • f₁ + c₂ • f₂‖ := Lp.norm_le_norm_of_ae_le hpt
  have htri : ‖c₁ • f₁ + c₂ • f₂‖ ≤ c₁ * ‖f₁‖ + c₂ * ‖f₂‖ := by
    refine (norm_add_le _ _).trans ?_
    have hc₁ : 0 ≤ c₁ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hα (by positivity)) hβ) hγ) hδ) (Real.sqrt_nonneg _)) dist_nonneg
    have hc₂ : 0 ≤ c₂ := mul_nonneg (mul_nonneg hα hα₀) dist_nonneg
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
  have hlen_nn : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht₀₁
  have hterm1 : Real.sqrt (t₁ - t₀) * Real.sqrt ((t₁ - t₀) ^ 3 / 3) =
      1 / Real.sqrt 3 * (t₁ - t₀) ^ 2 := by
    rw [← Real.sqrt_mul hlen_nn,
      show (t₁ - t₀) * ((t₁ - t₀) ^ 3 / 3) = ((t₁ - t₀) ^ 2) ^ 2 / 3 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), one_div, div_eq_mul_inv,
      mul_comm]
  have hterm2 : Real.sqrt ((t₁ - t₀) ^ 2 / 2) = 1 / Real.sqrt 2 * (t₁ - t₀) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hlen_nn, one_div, div_eq_mul_inv, mul_comm]
  rw [dist_eq_norm]
  refine hnorm_le.trans (htri.trans_eq ?_)
  rw [norm_toLp_tSub_eq ht₀₁ hf1_mem, norm_toLp_sqrt_tSub_eq ht₀₁ hf2_mem]
  calc
    c₁ * Real.sqrt ((t₁ - t₀) ^ 3 / 3) + c₂ * Real.sqrt ((t₁ - t₀) ^ 2 / 2) =
        α * α₀ ^ 2 * β * γ * δ * dist X Y *
          (Real.sqrt (t₁ - t₀) * Real.sqrt ((t₁ - t₀) ^ 3 / 3)) +
        α * α₀ * dist X Y * Real.sqrt ((t₁ - t₀) ^ 2 / 2) := by dsimp only [c₁, c₂]; ring
    _ = (1 / Real.sqrt 3 * (α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) ^ 2) +
          1 / Real.sqrt 2 * (α * α₀ * (t₁ - t₀))) * dist X Y := by rw [hterm1, hterm2]; ring

/-- $\mathcal{L}^2[t_0, t_1]$ contraction estimate for `solutionMapLp` with the repaired
contraction factor `repairedContractionFactor α α₀ β γ δ t₀ t₁`. -/
theorem dist_solutionMapLp_le {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ} {F : ℝ → (d → ℝ) → (d → ℝ)}
    {t₀ t₁ α α₀ β γ δ ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α) (hα₀ : 0 ≤ α₀) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hℬ : ‖ℬ * ℬᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : ρ = 1 ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X Y : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))) :
    dist (solutionMapLp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X)
        (solutionMapLp 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ Y) ≤
      repairedContractionFactor α α₀ β γ δ t₀ t₁ * (dist X Y) ^ ρ := by
  have hsharp := dist_solutionMapLp_le_sharp ht₀₁ hα hα₀ hβ hγ hδ hΦ_unif hℬ hΦ_tr hW hFt
    hF_holder hcase x₀ x₁ X Y
  rcases hcase with rfl | rfl
  · rw [Real.rpow_one]
    have hsqrt3 : 1 / Real.sqrt 3 ≤ 1 :=
      div_le_one_of_le₀ (Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num))
        (Real.sqrt_nonneg _)
    have hsqrt2 : 1 / Real.sqrt 2 ≤ 1 :=
      div_le_one_of_le₀ (Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num))
        (Real.sqrt_nonneg _)
    have hcoef : 1 / Real.sqrt 3 * (α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) ^ 2) +
        1 / Real.sqrt 2 * (α * α₀ * (t₁ - t₀)) ≤
        repairedContractionFactor α α₀ β γ δ t₀ t₁ := by
      have hlen : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht₀₁
      have ha1 : 0 ≤ α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) ^ 2 := by positivity
      have ha2 : 0 ≤ α * α₀ * (t₁ - t₀) := by positivity
      rw [repairedContractionFactor_def]
      nlinarith [mul_le_mul_of_nonneg_right hsqrt3 ha1, mul_le_mul_of_nonneg_right hsqrt2 ha2]
    exact hsharp.trans (mul_le_mul_of_nonneg_right hcoef dist_nonneg)
  · simp only [zero_mul, mul_zero, add_zero] at hsharp
    simp only [repairedContractionFactor_def, zero_mul, add_zero]
    exact hsharp

/-- Existence of a classical steering solution via the Boyd--Wong fixed point of `solutionMapLp`
on $\mathcal{L}^2([t_0, t_1], \mathbb{R}^d_{\ell^2})$: the continuous representative
`X := solutionMap ... xStar` of the unique $\mathcal{L}^2$ fixed point solves
$\dot{X} = \mathcal{A} X + \mathcal{B} U + F(t, X)$ classically on $(t_0, t_1)$, steers $x_0$
to $x_1$, and satisfies $\mathcal{K} X = X$ everywhere on $[t_0, t_1]$. -/
theorem exists_isCompactClassicalSolution_of_lp_repaired_boydWong {d q : Type*} [Fintype d]
    [DecidableEq d] [Fintype q] {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ}
    {F : ℝ → (d → ℝ) → (d → ℝ)} {t₀ t₁ α α₀ β γ δ ρ : ℝ} (ht : t₀ < t₁)
    (hctrl : Matrix.IsControllable 𝒜 ℬ)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hℬ : ‖ℬ * ℬᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hM : ∀ t : ℝ, 0 < t → repairedContractionFactor α α₀ β γ δ t₀ t₁ * t ^ ρ < t)
    (x₀ x₁ : d → ℝ) :
    ∃ (X : ℝ → d → ℝ) (U : ℝ → q → ℝ),
      IsCompactClassicalSolution 𝒜 ℬ F t₀ t₁ X U ∧ X t₀ = x₀ ∧ X t₁ = x₁ ∧
        ∀ t ∈ Icc t₀ t₁, solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ X t = X t := by
  by_cases hd : IsEmpty d
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _,
      fun t _ ↦ Subsingleton.elim _ _⟩
    rw [isCompactClassicalSolution_iff]
    refine ⟨ht.le, continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩
    have hzero : ((𝒜 *ᵥ fun _ ↦ (0 : ℝ)) + ℬ *ᵥ fun _ ↦ (0 : ℝ)) + F t (fun _ ↦ 0) = 0 :=
      Subsingleton.elim _ _
    rw [hzero]
    exact hasDerivAt_const t (0 : d → ℝ)
  · have hnd : Nonempty d := not_isEmpty_iff.mp hd
    obtain ⟨hα, hα₀, hβ, hγ, hδ⟩ := nonneg_params_of_bounds ht.le hΦ_unif hℬ hΦ_tr hW hF_holder
    have hα₀_ge_one : 1 ≤ α₀ := by
      have h1 := hΦ_unif t₀ t₀ le_rfl le_rfl ht.le
      rw [stateTransitionMatrix_self] at h1
      exact one_le_l2_opNorm_one.trans h1
    have hcase : ρ = 1 ∨ α = 0 := by
      rcases eq_or_lt_of_le (repairedContractionFactor_nonneg hα hα₀ hβ hγ hδ ht.le) with h0 | hpos
      · right
        have hterm1 : 0 ≤ α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) ^ 2 := by
          have : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht.le; positivity
        have hterm2 : 0 ≤ α * α₀ * (t₁ - t₀) :=
          mul_nonneg (mul_nonneg hα hα₀) (sub_nonneg.mpr ht.le)
        have hdef := h0.symm
        rw [repairedContractionFactor_def] at hdef
        rcases mul_eq_zero.mp (by linarith : α * α₀ * (t₁ - t₀) = 0) with hαα₀ | hlen
        · exact (mul_eq_zero.mp hαα₀).resolve_right (by linarith)
        · linarith [sub_pos.mpr ht]
      · exact Or.inl (eq_one_and_lt_one_of_forall_mul_rpow_lt hpos hM).1
    have hφ := isBoydWongGauge_mul_rpow (repairedContractionFactor α α₀ β γ δ t₀ t₁) ρ hM
    have hW_unit := isUnit_continuousTimeGramian_of_isControllable hctrl ht
    let K := solutionMapLp 𝒜 ℬ F ht.le hα hFt hF_holder hcase x₀ x₁
    have hcontr : ∀ X Y : Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁)),
        dist (K X) (K Y) ≤ repairedContractionFactor α α₀ β γ δ t₀ t₁ * (dist X Y) ^ ρ :=
      fun X Y ↦ dist_solutionMapLp_le ht.le hα hα₀ hβ hγ hδ hΦ_unif hℬ hΦ_tr hW hFt
        hF_holder hcase x₀ x₁ X Y
    let xStar := boydWongFixedPoint K hφ hcontr
    have hxStar_fp : K xStar = xStar := boydWongFixedPoint_isFixedPt K hφ hcontr
    let xFun : ℝ → d → ℝ := fun τ ↦ (xStar τ).ofLp
    let X : ℝ → d → ℝ := solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun
    have hX_cont : ContinuousOn X (Icc t₀ t₁) := continuousOn_solutionMap 𝒜 ℬ F ht.le x₀ x₁
      (intervalIntegrable_nonlinearity_of_lp ht.le hα hFt hF_holder hcase xStar)
    have hFX_cont : ContinuousOn (fun τ ↦ F τ (X τ)) (Icc t₀ t₁) :=
      continuousOn_nonlinearity_comp hα hFt hF_holder (hcase.imp (fun h ↦ by linarith) id) hX_cont
    have hX_ae : ∀ᵐ τ ∂(volume.restrict (Icc t₀ t₁)), X τ = xFun τ := by
      have hK_ae := coeFn_solutionMapLp 𝒜 ℬ F ht.le hα hFt hF_holder hcase x₀ x₁ xStar
      change ⇑(K xStar) =ᵐ[volume.restrict (Icc t₀ t₁)] _ at hK_ae
      rw [hxStar_fp] at hK_ae
      filter_upwards [hK_ae] with τ hτ
      simpa only [X, xFun, WithLp.ofLp_toLp] using congrArg WithLp.ofLp hτ.symm
    have hF_ae : ∀ᵐ τ ∂(volume.restrict (Icc t₀ t₁)), F τ (X τ) = F τ (xFun τ) :=
      hX_ae.mono fun τ hτ ↦ by rw [hτ]
    have hfp : ∀ t ∈ Icc t₀ t₁, solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ X t = X t := by
      intro t ht_mem
      have hη_eq : steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ X =
          steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun := by
        simp only [steeringMultiplier_def]
        congr 2
        refine intervalIntegral.integral_congr_ae_restrict ?_
        have hsub_ae := hF_ae.filter_mono (ae_mono
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
        rw [Set.uIoc_of_le ht.le]
        exact hsub_ae.mono fun τ hτ ↦ by dsimp only; rw [hτ]
      have hu_eq : ∀ τ : ℝ, steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ X τ =
          steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun τ := fun τ ↦ by
        simp only [steeringControl_def, hη_eq]
      change solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ X t = solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ xFun t
      rw [solutionMap_def, solutionMap_def]
      congr 1
      refine intervalIntegral.integral_congr_ae_restrict ?_
      have hsub_ae := hF_ae.filter_mono (ae_mono (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)) le_rfl))
      rw [Set.uIoc_of_le ht_mem.1]
      exact hsub_ae.mono fun τ hτ ↦ by dsimp only; rw [hu_eq τ, hτ]
    refine ⟨X, steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ X,
      isCompactClassicalSolution_of_solutionMap_eq 𝒜 ℬ F ht.le x₀ x₁ hFX_cont hfp, ?_, ?_, hfp⟩
    · rw [← hfp t₀ (left_mem_Icc.mpr ht.le), solutionMap_apply_left]
    · rw [← hfp t₁ (right_mem_Icc.mpr ht.le),
        solutionMap_apply_right 𝒜 ℬ F hW_unit x₀ x₁ (hFX_cont.intervalIntegrable_of_Icc ht.le)]

end L2ContractionTheorem

end Papers.arxiv_2412_12135

end

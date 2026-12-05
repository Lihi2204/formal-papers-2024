module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07913.Defs
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Optimization.Control.Controllability.Basic

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pontryagin Maximum Principle, Abnormal Extremals, and Uniqueness Criteria

Formalization of the finite-horizon Pontryagin Maximum Principle and uniqueness theory for linear
control systems with $L^1$-norm control cost $\dot{x}(t) = A x(t) + B u(t)$, $\|u(t)\| \le 1$,
following Section 2 (`\section{Finite Horizon}`, lines 121–251) of Andrei Agrachev and Bettina
Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07913».normalHamiltonian_max_iff`,
  `Papers.«arxiv-2404.07913».abnormalHamiltonian_max_iff`: pointwise characterization of normal
  and abnormal Pontryagin Hamiltonian maximization on the closed Euclidean unit ball.
- `Papers.«arxiv-2404.07913».analyticOnNhd_adjointTrajectory_mul`,
  `Papers.«arxiv-2404.07913».finite_zeros_adjointTrajectory_mul_Icc`,
  `Papers.«arxiv-2404.07913».analytic_adjoint_mul_ne_zero_ae`: real-analyticity and isolated
  zeros of $t \mapsto B^{\mathsf{T}} e^{-t A^{\mathsf{T}}} p_0$ under Kalman controllability.
- `Papers.«arxiv-2404.07913».costFinite_le_of_isNormalExtremal`,
  `Papers.«arxiv-2404.07913».ae_eq_of_isAbnormalExtremal`,
  `Papers.«arxiv-2404.07913».exists_extremal_of_optimalFinite`,
  `Papers.«arxiv-2404.07913».optimalFinite_iff_normal_or_abnormal`: sufficiency and necessity of
  the Pontryagin Maximum Principle (`L1.tex:143`).
- `Papers.«arxiv-2404.07913».isAbnormalExtremal_iff_not_mem_attainableSet_lt`,
  `Papers.«arxiv-2404.07913».IsAbnormalExtremal.norm_ae_eq_one`,
  `Papers.«arxiv-2404.07913».IsAbnormalExtremal.piecewise_analytic_sign_jump`: Theorem 1
  (`L1.tex:147–153`), characterizing abnormal extremals via minimal-time reachability, steering
  uniqueness, unit-norm saturation, and sign jumps across odd-order zeros.

## Source correspondence

Formalizes lines 121–194 of `L1.tex` (PMP and Theorem 1).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_07913

/-! ### Shared Analytic, Measure-Theoretic, and Separation Helpers -/

section Helpers

/-- Continuous linear evaluation `M ↦ matCLM M v` on `n × n` real matrices. -/
@[expose] noncomputable def evalMatCLM {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun M ↦ matCLM M v
    map_add' := fun M₁ M₂ ↦ by ext i; simp [matCLM_apply, Matrix.add_mulVec]
    map_smul' := fun c M ↦ by ext i; simp [matCLM_apply, Matrix.smul_mulVec]
    cont := continuous_matCLM.clm_apply continuous_const }

/-- Evaluation of `evalMatCLM v` on a matrix `M`. -/
@[simp]
theorem evalMatCLM_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    evalMatCLM v M = matCLM M v :=
  rfl

/-- Matrix exponential action on `EuclideanSpace ℝ (Fin n)` agrees with the continuous linear
map exponential `exp (t • Matrix.toEuclideanCLM A)`. -/
theorem matCLM_exp_smul_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    matCLM (exp (t • A)) v = exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) v := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ matCLM (exp (s • A)) v
  have hy_sol : ODE.IsLinearSol L 0 y := ODE.isLinearSol_iff.mpr fun s ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ evalMatCLM v (exp (u • A)))
        (evalMatCLM v (exp (s • A) * A)) s := by
      simpa [Function.comp_def] using
        (evalMatCLM v).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const A s)
    refine hd.congr_deriv ?_
    ext i
    rw [evalMatCLM_apply, ← ((Commute.refl A).smul_right s).exp_right.eq]
    dsimp only [y]
    simp [L, Matrix.toEuclideanCLM_apply, matCLM_apply, Matrix.mulVec_mulVec]
  simpa [y, L] using ODE.eq_exp_smul_of_isLinearSol_zero hy_sol t 0

/-- Entire real-analyticity of `t ↦ NormedSpace.exp (t • M)` in any complete normed algebra. -/
theorem analyticOnNhd_exp_smul {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    [CompleteSpace 𝒜] (M : 𝒜) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ NormedSpace.exp (t • M)) univ := by
  let +nondep : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℝ _
  let S : ℝ →ₗ[ℝ] 𝒜 :=
    { toFun := fun t ↦ t • M
      map_add' := fun t₁ t₂ ↦ add_smul t₁ t₂ M
      map_smul' := fun c t ↦ by simp [smul_smul] }
  have hexp : AnalyticOnNhd ℝ (NormedSpace.exp : 𝒜 → 𝒜) univ := fun x _ ↦
    NormedSpace.analyticAt_exp_of_mem_ball x (Metric.mem_eball.mpr (by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _))
  exact hexp.comp (S.toContinuousLinearMap.analyticOnNhd univ) (mapsTo_univ _ _)

/-- A real-analytic map on `ℝ` not identically zero has only isolated zeros. -/
private theorem analyticOnNhd_eventually_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} (hg : AnalyticOnNhd ℝ g univ)
    (hne : ∃ t₀ : ℝ, g t₀ ≠ 0) (t₁ : ℝ) :
    ∀ᶠ t in 𝓝[≠] t₁, g t ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := hne
  by_contra hnot; rw [Filter.not_eventually] at hnot
  exact ht₀ (hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ t₁)
    (by simpa [not_not] using hnot) (mem_univ t₀))

/-- A real-analytic map on `ℝ` not identically zero has finitely many zeros in `[a, b]`. -/
private theorem analyticOnNhd_finite_zeros_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} (hg : AnalyticOnNhd ℝ g univ)
    (hne : ∃ t₀ : ℝ, g t₀ ≠ 0) (a b : ℝ) :
    {t ∈ Icc a b | g t = 0}.Finite := by
  by_contra hinf
  obtain ⟨t₁, _, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc fun _ ht ↦ ht.1
  rw [accPt_iff_frequently] at hacc
  obtain ⟨t, hne_t, _, heq_t⟩ :=
    ((analyticOnNhd_eventually_ne_zero hg hne t₁).and_frequently
      (frequently_nhdsWithin_iff.mpr (hacc.mono fun y hy ↦ ⟨hy.2, hy.1⟩))).exists
  exact hne_t heq_t

/-- A real-analytic map on `ℝ` not identically zero is nonzero Lebesgue-a.e. -/
theorem analyticOnNhd_ne_zero_ae {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} (hg : AnalyticOnNhd ℝ g univ)
    (hne : ∃ t₀ : ℝ, g t₀ ≠ 0) :
    ∀ᵐ t ∂volume, g t ≠ 0 := by
  have hunion : {t : ℝ | g t = 0} ⊆ ⋃ k : ℤ, {t ∈ Icc (k : ℝ) (k + 1 : ℝ) | g t = 0} :=
    fun t ht ↦ mem_iUnion.mpr ⟨⌊t⌋, ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩, ht⟩
  have hcount : ({t : ℝ | g t = 0}).Countable :=
    Set.Countable.mono hunion
      (Set.countable_iUnion fun k ↦ (analyticOnNhd_finite_zeros_Icc hg hne k (k + 1)).countable)
  have hcompl : {t : ℝ | ¬ (g t ≠ 0)} = {t : ℝ | g t = 0} := by ext t; simp
  rw [ae_iff, hcompl]; exact hcount.measure_zero volume

/-- If `g ≤ f` a.e. on `[0, T]` and `∫_0^T f ≤ ∫_0^T g`, then `f = g` a.e. on `[0, T]`. -/
theorem ae_eq_of_le_ae_of_integral_ge {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hle : g ≤ᵐ[volume.restrict (Icc 0 T)] f)
    (hint : (∫ t in (0 : ℝ)..T, f t) ≤ ∫ t in (0 : ℝ)..T, g t) :
    f =ᵐ[volume.restrict (Icc 0 T)] g := by
  have hnonneg_union :
      (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 T ∪ Ioc T 0)] fun t ↦ f t - g t := by
    rw [← Set.uIoc_eq_union, Set.uIoc_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hle.mono fun t ht ↦ sub_nonneg.mpr ht
  have hnonneg_int : 0 ≤ ∫ t in (0 : ℝ)..T, (f t - g t) := by
    have h0 := intervalIntegral.integral_mono_ae_restrict hT intervalIntegrable_const (hf.sub hg)
      (hle.mono fun t ht ↦ sub_nonneg.mpr ht)
    simpa using h0
  have hsub_le : (∫ t in (0 : ℝ)..T, (f t - g t)) ≤ 0 := by
    rw [intervalIntegral.integral_sub hf hg]
    exact sub_nonpos.mpr hint
  have hint0 : (∫ t in (0 : ℝ)..T, (f t - g t)) = 0 := le_antisymm hsub_le hnonneg_int
  have hae_uIoc :=
    (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnonneg_union (hf.sub hg)).mp hint0
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Set.uIoc_of_le hT, Set.uIoc_eq_union]
  exact hae_uIoc.mono fun t ht ↦ sub_eq_zero.mp ht

/-- Continuous linear functionals strictly bounding `interior S` below `f zStar` bound all of `S`
weakly below `f zStar`. -/
private theorem le_of_mem_convex_of_lt_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) (hne : (interior S).Nonempty)
    {f : E →L[ℝ] ℝ} {zStar : E} (hsep : ∀ y ∈ interior S, f y < f zStar)
    {z : E} (hz : z ∈ S) :
    f z ≤ f zStar := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hlim : Tendsto (fun s : ℝ ↦ (1 - s) • z + s • z₀) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous fun s : ℝ ↦ (1 - s) • z + s • z₀ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : (1 - (0 : ℝ)) • z + (0 : ℝ) • z₀ = z := by simp
    have hlim0 : Tendsto (fun s : ℝ ↦ (1 - s) • z + s • z₀) (𝓝[>] 0)
        (𝓝 ((1 - (0 : ℝ)) • z + (0 : ℝ) • z₀)) :=
      hc.continuousWithinAt.tendsto
    rwa [h0] at hlim0
  refine le_of_tendsto ((f.continuous.tendsto z).comp hlim) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact (hsep _ (hS.openSegment_interior_self_subset_interior hz₀ hz
    ⟨s, 1 - s, hs.1, sub_pos.mpr hs.2, add_sub_cancel s 1, add_comm _ _⟩)).le

end Helpers

/-! ### Section 1: Pointwise Hamiltonian Maximization and Analyticity of `Bᵀ p(t)` -/

section PointwiseMaxAndAnalyticity

variable {n m : ℕ}

/-- Transpose duality between `matCLM B` and `matCLM Bᵀ`. -/
private theorem inner_matCLM_eq (B : Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ p (matCLM B v) = inner ℝ (matCLM Bᵀ p) v := by
  simp only [matCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Splitting of `normalHamiltonian` into state and control contributions. -/
theorem normalHamiltonian_eq_add (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    normalHamiltonian A B p x v =
      inner ℝ p (matCLM A x) + (inner ℝ (matCLM Bᵀ p) v - ‖v‖) := by
  rw [normalHamiltonian_def, inner_add_right, inner_matCLM_eq B]; ring

/-- Splitting of `abnormalHamiltonian` into state and control contributions. -/
private theorem abnormalHamiltonian_eq_add (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    abnormalHamiltonian A B p x v =
      inner ℝ p (matCLM A x) + inner ℝ (matCLM Bᵀ p) v := by
  rw [abnormalHamiltonian_def, inner_add_right, inner_matCLM_eq B]

/-- Pointwise inner-product minus norm maximization on the closed Euclidean unit ball. -/
private theorem inner_sub_norm_max_iff (q : EuclideanSpace ℝ (Fin m))
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≤ 1) :
    (∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 → inner ℝ q v - ‖v‖ ≤ inner ℝ q u - ‖u‖) ↔
      (1 < ‖q‖ → u = ‖q‖⁻¹ • q) ∧
      (‖q‖ < 1 → u = 0) ∧
      (‖q‖ = 1 → ∃ s ∈ Icc (0 : ℝ) 1, u = s • q) := by
  have hub (v : EuclideanSpace ℝ (Fin m)) (hv : ‖v‖ ≤ 1) :
      inner ℝ q v - ‖v‖ ≤ max (‖q‖ - 1) 0 := by
    have hcs : inner ℝ q v ≤ ‖q‖ * ‖v‖ := real_inner_le_norm q v
    by_cases hq : 1 ≤ ‖q‖
    · have h1 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hq)
      calc inner ℝ q v - ‖v‖ ≤ (‖q‖ - 1) * ‖v‖ := by linarith
        _ ≤ max (‖q‖ - 1) 0 := by linarith [le_max_left (‖q‖ - 1) 0]
    · push Not at hq
      have h1 := mul_nonpos_of_nonpos_of_nonneg (by linarith : ‖q‖ - 1 ≤ 0) (norm_nonneg v)
      calc inner ℝ q v - ‖v‖ ≤ (‖q‖ - 1) * ‖v‖ := by linarith
        _ ≤ max (‖q‖ - 1) 0 := h1.trans (le_max_right _ _)
  have hatt : ∃ v₀ : EuclideanSpace ℝ (Fin m), ‖v₀‖ ≤ 1 ∧
      inner ℝ q v₀ - ‖v₀‖ = max (‖q‖ - 1) 0 := by
    by_cases hq : 1 ≤ ‖q‖
    · have hq0 : ‖q‖ ≠ 0 := by linarith
      refine ⟨‖q‖⁻¹ • q, ?_, ?_⟩
      · simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q)), inv_mul_cancel₀ hq0]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q)), inv_mul_cancel₀ hq0,
          max_eq_left (sub_nonneg.mpr hq)]; field_simp
    · push Not at hq; exact ⟨0, by simp, by simp [max_eq_right (by linarith : ‖q‖ - 1 ≤ 0)]⟩
  constructor
  · intro hmax
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := hatt
    have hu_eq : inner ℝ q u - ‖u‖ = max (‖q‖ - 1) 0 :=
      le_antisymm (hub u hu) (hv₀_eq ▸ hmax v₀ hv₀)
    refine ⟨fun hq1 ↦ ?_, fun hq1 ↦ ?_, fun hq1 ↦ ?_⟩
    · rw [max_eq_left (by linarith)] at hu_eq
      have hcs : inner ℝ q u ≤ ‖q‖ * ‖u‖ := real_inner_le_norm q u
      have hu_norm : ‖u‖ = 1 := le_antisymm hu (by nlinarith)
      rw [hu_norm, mul_one] at hcs
      have hinner_eq : inner ℝ q u = ‖q‖ * ‖u‖ := by rw [hu_norm, mul_one]; linarith
      have hcol := inner_eq_norm_mul_iff_real.mp hinner_eq
      rw [hu_norm, one_smul] at hcol
      have hq0 : ‖q‖ ≠ 0 := by linarith
      calc u = (‖q‖⁻¹ * ‖q‖) • u := by rw [inv_mul_cancel₀ hq0, one_smul]
        _ = ‖q‖⁻¹ • (‖q‖ • u) := mul_smul _ _ _
        _ = ‖q‖⁻¹ • q := by rw [← hcol]
    · rw [max_eq_right (by linarith)] at hu_eq
      have hcs : inner ℝ q u ≤ ‖q‖ * ‖u‖ := real_inner_le_norm q u
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg u] : ‖u‖ = 0)
    · rw [hq1, sub_self, max_self] at hu_eq
      have hcs : inner ℝ q u ≤ ‖q‖ * ‖u‖ := real_inner_le_norm q u
      rw [hq1, one_mul] at hcs
      have hinner_eq : inner ℝ q u = ‖q‖ * ‖u‖ := by rw [hq1, one_mul]; linarith
      have hcol := inner_eq_norm_mul_iff_real.mp hinner_eq
      rw [hq1, one_smul] at hcol
      exact ⟨‖u‖, ⟨norm_nonneg u, hu⟩, hcol.symm⟩
  · rintro ⟨hgt, hlt, heq⟩ v hv
    refine (hub v hv).trans (le_of_eq ?_)
    rcases lt_trichotomy ‖q‖ 1 with hq | hq | hq
    · rw [hlt hq, inner_zero_right, norm_zero, sub_zero, max_eq_right (by linarith)]
    · obtain ⟨s, hs, rfl⟩ := heq hq
      rw [hq, sub_self, max_self, inner_smul_right, real_inner_self_eq_norm_sq, hq,
        norm_smul, Real.norm_of_nonneg hs.1, hq]; ring
    · rw [hgt hq, max_eq_left (by linarith)]
      have hq0 : ‖q‖ ≠ 0 := by linarith
      rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q)), inv_mul_cancel₀ hq0]; field_simp

/-- Pointwise characterization of normal Hamiltonian maximization (`L1.tex:183–188`). -/
theorem normalHamiltonian_max_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p x : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≤ 1) :
    (∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
      normalHamiltonian A B p x v ≤ normalHamiltonian A B p x u) ↔
    (1 < ‖matCLM Bᵀ p‖ → u = ‖matCLM Bᵀ p‖⁻¹ • matCLM Bᵀ p) ∧
    (‖matCLM Bᵀ p‖ < 1 → u = 0) ∧
    (‖matCLM Bᵀ p‖ = 1 → ∃ s ∈ Icc (0 : ℝ) 1, u = s • matCLM Bᵀ p) := by
  simp only [normalHamiltonian_eq_add, add_le_add_iff_left]
  exact inner_sub_norm_max_iff (matCLM Bᵀ p) hu

/-- Pointwise inner-product maximization on the closed Euclidean unit ball. -/
private theorem inner_max_iff (q : EuclideanSpace ℝ (Fin m))
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≤ 1) :
    (∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 → inner ℝ q v ≤ inner ℝ q u) ↔
      (q ≠ 0 → u = ‖q‖⁻¹ • q) := by
  constructor
  · intro hmax hq
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    let v₀ : EuclideanSpace ℝ (Fin m) := ‖q‖⁻¹ • q
    have hv₀ : ‖v₀‖ ≤ 1 := by
      simp [v₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le),
        inv_mul_cancel₀ hq_pos.ne']
    have hv₀_eq : inner ℝ q v₀ = ‖q‖ := by
      simp only [v₀, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hq_pos.ne']
    have hcs : inner ℝ q u ≤ ‖q‖ * ‖u‖ := real_inner_le_norm q u
    have hle : ‖q‖ ≤ inner ℝ q u := hv₀_eq ▸ hmax v₀ hv₀
    have hu_norm : ‖u‖ = 1 := le_antisymm hu (by nlinarith)
    rw [hu_norm, mul_one] at hcs
    have hinner_eq : inner ℝ q u = ‖q‖ * ‖u‖ := by rw [hu_norm, mul_one]; linarith
    have hcol := inner_eq_norm_mul_iff_real.mp hinner_eq
    rw [hu_norm, one_smul] at hcol
    calc u = (‖q‖⁻¹ * ‖q‖) • u := by rw [inv_mul_cancel₀ hq_pos.ne', one_smul]
      _ = ‖q‖⁻¹ • (‖q‖ • u) := mul_smul _ _ _
      _ = ‖q‖⁻¹ • q := by rw [← hcol]
  · intro h v hv
    by_cases hq : q = 0
    · simp [hq]
    · rw [h hq, inner_smul_right, real_inner_self_eq_norm_sq]
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hrhs : ‖q‖⁻¹ * ‖q‖ ^ 2 = ‖q‖ := by field_simp [hq_pos.ne']
      rw [hrhs]
      exact (real_inner_le_norm q v).trans
        ((mul_le_mul_of_nonneg_left hv hq_pos.le).trans_eq (mul_one _))

/-- Pointwise characterization of abnormal Hamiltonian maximization (`L1.tex:156`). -/
theorem abnormalHamiltonian_max_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p x : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≤ 1) :
    (∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 →
      abnormalHamiltonian A B p x v ≤ abnormalHamiltonian A B p x u) ↔
    (matCLM Bᵀ p ≠ 0 → u = ‖matCLM Bᵀ p‖⁻¹ • matCLM Bᵀ p) := by
  simp only [abnormalHamiltonian_eq_add, add_le_add_iff_left]
  exact inner_max_iff (matCLM Bᵀ p) hu

/-- Real-analyticity of `t ↦ Bᵀ e^{-t Aᵀ} p₀` on `ℝ`. -/
theorem analyticOnNhd_adjointTrajectory_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ matCLM Bᵀ (adjointTrajectory A p₀ t)) univ := by
  have hcongr : (fun t : ℝ ↦ matCLM Bᵀ (adjointTrajectory A p₀ t)) =
      fun t : ℝ ↦ (matCLM Bᵀ).comp (evalMatCLM p₀) (NormedSpace.exp (t • (-Aᵀ))) := by
    ext t; simp [adjointTrajectory_def, neg_smul]
  rw [hcongr]
  exact (((matCLM Bᵀ).comp (evalMatCLM p₀)).analyticOnNhd univ).comp
    (analyticOnNhd_exp_smul (-Aᵀ)) (mapsTo_univ _ _)

/-- Continuity of `t ↦ Bᵀ e^{-t Aᵀ} p₀` on `ℝ`. -/
theorem continuous_adjointTrajectory_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun t : ℝ ↦ matCLM Bᵀ (adjointTrajectory A p₀ t)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (analyticOnNhd_adjointTrajectory_mul A B p₀ t (mem_univ t)).continuousAt

/-- Under Kalman controllability, `Bᵀ e^{-t Aᵀ} p₀` vanishes identically on `ℝ` only if `p₀ = 0`. -/
theorem eq_zero_of_forall_adjointTrajectory_mul_eq_zero
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {p₀ : EuclideanSpace ℝ (Fin n)}
    (hzero : ∀ t : ℝ, matCLM Bᵀ (adjointTrajectory A p₀ t) = 0) :
    p₀ = 0 := by
  have hW := Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl zero_lt_one
    (S := fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_le_one)
    ⟨1 / 2, by norm_num, zero_lt_one⟩
  by_contra hp₀
  have hpos := hW.dotProduct_mulVec_pos (fun h ↦ hp₀ (WithLp.ofLp_injective _ h))
  rw [star_trivial, Matrix.dotProduct_weightedControllabilityGramian_mulVec A B zero_le_one
    continuousOn_const] at hpos
  have hint0 : ∫ s in (0 : ℝ)..1, (1 : ℝ) *
      ((Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ p₀.ofLp)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ p₀.ofLp))) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ : ℝ ↦ (0 : ℝ)) fun s _ ↦ ?_).trans
      intervalIntegral.integral_zero
    have hs : Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ p₀.ofLp) = 0 := by
      simpa [adjointTrajectory_def, matCLM_apply, Matrix.mulVec_mulVec] using
        congrArg WithLp.ofLp (hzero s)
    have hs' : (Bᵀ * NormedSpace.exp (-(s • Aᵀ))) *ᵥ p₀.ofLp = 0 := by
      rw [← neg_smul, ← Matrix.mulVec_mulVec, hs]
    simp [hs']
  linarith

private theorem exists_adjointTrajectory_mul_ne_zero
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0) :
    ∃ t₀ : ℝ, matCLM Bᵀ (adjointTrajectory A p₀ t₀) ≠ 0 := by
  by_contra hall; push Not at hall
  exact hp₀ (eq_zero_of_forall_adjointTrajectory_mul_eq_zero hctrl hall)

/-- Under Kalman controllability and `p₀ ≠ 0`, `Bᵀ e^{-t Aᵀ} p₀` has only finitely many zeros in
any compact interval `[a, b]`. -/
theorem finite_zeros_adjointTrajectory_mul_Icc
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0)
    (a b : ℝ) :
    {t ∈ Icc a b | matCLM Bᵀ (adjointTrajectory A p₀ t) = 0}.Finite :=
  analyticOnNhd_finite_zeros_Icc (analyticOnNhd_adjointTrajectory_mul A B p₀)
    (exists_adjointTrajectory_mul_ne_zero hctrl hp₀) a b

/-- Under Kalman controllability and `p₀ ≠ 0`, `Bᵀ e^{-t Aᵀ} p₀ ≠ 0` almost everywhere on `ℝ`. -/
theorem analytic_adjoint_mul_ne_zero_ae
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0) :
    ∀ᵐ t ∂volume, matCLM Bᵀ (adjointTrajectory A p₀ t) ≠ 0 :=
  analyticOnNhd_ne_zero_ae (analyticOnNhd_adjointTrajectory_mul A B p₀)
    (exists_adjointTrajectory_mul_ne_zero hctrl hp₀)

end PointwiseMaxAndAnalyticity

/-! ### Section 2: Pontryagin Maximum Principle (`L1.tex:143`) -/

section MaximumPrinciple

variable {n m : ℕ}

/-- Pointwise transpose-exponential inner product identity. -/
theorem inner_adjointTrajectory_mul_control
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) w =
      inner ℝ p₀ (matCLM (exp ((-t) • A) * B) w) := by
  rw [← inner_matCLM_eq B, adjointTrajectory_def,
    ← Matrix.transpose_transpose (exp ((-t) • Aᵀ)),
    ← inner_matCLM_eq (exp ((-t) • Aᵀ))ᵀ p₀ (matCLM B w),
    ← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_transpose, matCLM_mul]

/-- Interval integrability of `t ↦ ⟨Bᵀ p(t), w(t)⟩` for admissible `w`. -/
theorem intervalIntegrable_inner_adjoint_mul_control
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → EuclideanSpace ℝ (Fin m)} (hw : IsAdmissibleControl T w) :
    IntervalIntegrable
      (fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (w t)) volume 0 T := by
  simp_rw [inner_adjointTrajectory_mul_control]
  have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hT hw
  exact ⟨(innerSL ℝ p₀).integrable_comp hint.1, (innerSL ℝ p₀).integrable_comp hint.2⟩

/-- Fundamental duality identity relating the integrated control term `⟨Bᵀ p(t), v(t)⟩` to the
terminal state displacement. -/
theorem integral_inner_adjoint_mul_control
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    {v : ℝ → EuclideanSpace ℝ (Fin m)} (hv : IsAdmissibleControl T v) :
    (∫ t in (0 : ℝ)..T,
      inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (v t)) =
    inner ℝ p₀ (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (v t)) := by
  simp_rw [inner_adjointTrajectory_mul_control]
  exact (innerSL ℝ p₀).intervalIntegral_comp_comm
    (intervalIntegrable_exp_mul_control (A := A) (B := B) hT hv)

/-- **Sufficiency of normal extremals (`L1.tex:123, 143`)**: any normal extremal control on `[0, T]`
minimizes `costFinite T` among all admissible steering controls. -/
theorem costFinite_le_of_isNormalExtremal
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hnorm : IsNormalExtremal A B T x₀ u)
    (hv : IsAdmissibleControl T v) (hxv : stateTrajectory A B x₀ v T = 0) :
    costFinite T u ≤ costFinite T v := by
  obtain ⟨hu, hxu, p₀, hp₀⟩ := hnorm
  have hae : (fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (v t) - ‖v t‖) ≤ᵐ[
      volume.restrict (Icc 0 T)]
      fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (u t) - ‖u t‖ := by
    filter_upwards [hp₀, ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hv.2 t ht]
      with t ht_max hvt
    have h1 := ht_max (v t) hvt
    rw [normalHamiltonian_eq_add, normalHamiltonian_eq_add] at h1; linarith
  have hint_le := intervalIntegral.integral_mono_ae_restrict hT
    ((intervalIntegrable_inner_adjoint_mul_control A B p₀ hT hv).sub
      (hv.intervalIntegrable hT).norm)
    ((intervalIntegrable_inner_adjoint_mul_control A B p₀ hT hu).sub
      (hu.intervalIntegrable hT).norm) hae
  rw [intervalIntegral.integral_sub (intervalIntegrable_inner_adjoint_mul_control A B p₀ hT hv)
      (hv.intervalIntegrable hT).norm,
    intervalIntegral.integral_sub (intervalIntegrable_inner_adjoint_mul_control A B p₀ hT hu)
      (hu.intervalIntegrable hT).norm,
    integral_inner_adjoint_mul_control A B p₀ hT hv,
    integral_inner_adjoint_mul_control A B p₀ hT hu,
    ← neg_neg (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (v t)),
    ← neg_neg (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (u t)),
    ← (stateTrajectory_eq_zero_iff A B x₀ v T).mp hxv,
    ← (stateTrajectory_eq_zero_iff A B x₀ u T).mp hxu] at hint_le
  rw [costFinite_def, costFinite_def]
  linarith

/-- **Uniqueness of steering control for abnormal extremals (`L1.tex:149`)**: under Kalman
controllability and `0 < T`, an abnormal extremal is a.e. the unique admissible control steering
`x₀` to `0` in time `T`. -/
theorem ae_eq_of_isAbnormalExtremal
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (habn : IsAbnormalExtremal A B T x₀ u)
    (hv : IsAdmissibleControl T v) (hxv : stateTrajectory A B x₀ v T = 0) :
    u =ᵐ[volume.restrict (Icc 0 T)] v := by
  obtain ⟨hu, hxu, p₀, hp₀, hmax⟩ := habn
  have hle : (fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (v t)) ≤ᵐ[
      volume.restrict (Icc 0 T)]
      fun t ↦ inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (u t) := by
    filter_upwards [hmax, ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hv.2 t ht]
      with t ht_max hvt
    have h1 := ht_max (v t) hvt
    rw [abnormalHamiltonian_eq_add, abnormalHamiltonian_eq_add] at h1; linarith
  have hint :
      (∫ t in (0 : ℝ)..T, inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (u t)) ≤
      ∫ t in (0 : ℝ)..T, inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (v t) := by
    rw [integral_inner_adjoint_mul_control A B p₀ hT.le hu,
      integral_inner_adjoint_mul_control A B p₀ hT.le hv,
      ← neg_neg (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (u t)),
      ← neg_neg (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (v t)),
      ← (stateTrajectory_eq_zero_iff A B x₀ u T).mp hxu,
      ← (stateTrajectory_eq_zero_iff A B x₀ v T).mp hxv]
  have hae_Icc := ae_eq_of_le_ae_of_integral_ge hT.le
    (intervalIntegrable_inner_adjoint_mul_control A B p₀ hT.le hu)
    (intervalIntegrable_inner_adjoint_mul_control A B p₀ hT.le hv) hle hint
  filter_upwards [hmax, ae_restrict_of_ae (analytic_adjoint_mul_ne_zero_ae hctrl hp₀), hae_Icc,
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.2 t ht,
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hv.2 t ht]
    with t ht_max hqt heq hut hvt
  have hv_max : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≤ 1 →
      abnormalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) w ≤
        abnormalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) (v t) := by
    intro w hw; have h1 := ht_max w hw
    rw [abnormalHamiltonian_eq_add, abnormalHamiltonian_eq_add, heq] at h1
    rw [abnormalHamiltonian_eq_add, abnormalHamiltonian_eq_add]; exact h1
  exact (((abnormalHamiltonian_max_iff A B _ _ hut).mp ht_max) hqt).trans
    (((abnormalHamiltonian_max_iff A B _ _ hvt).mp hv_max) hqt).symm

/-- Measurability of the explicit pointwise normal-Hamiltonian maximizer. -/
private theorem aestronglyMeasurable_normalMaximizer
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ if 1 < ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ then
        ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖⁻¹ •
          matCLM Bᵀ (adjointTrajectory A p₀ t) else 0)
      (volume.restrict (Icc 0 T)) := by
  classical
  have hq := continuous_adjointTrajectory_mul A B p₀
  have hset : MeasurableSet {t : ℝ | 1 < ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖} :=
    (isOpen_lt continuous_const hq.norm).measurableSet
  have hfun : Continuous fun t : ℝ ↦
      (max ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ 1)⁻¹ •
        matCLM Bᵀ (adjointTrajectory A p₀ t) :=
    ((hq.norm.max continuous_const).inv₀ fun t ↦
      (zero_lt_one.trans_le (le_max_right _ _)).ne').smul hq
  have hcongr : (fun t : ℝ ↦ if 1 < ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ then
        ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖⁻¹ •
          matCLM Bᵀ (adjointTrajectory A p₀ t) else 0) =
      {t : ℝ | 1 < ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖}.indicator
        (fun t : ℝ ↦ (max ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ 1)⁻¹ •
          matCLM Bᵀ (adjointTrajectory A p₀ t)) := by
    ext t; simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs with hgt
    · rw [max_eq_left hgt.le]
    · rfl
  rw [hcongr, aestronglyMeasurable_indicator_iff hset]
  exact hfun.aestronglyMeasurable

/-- Measurability of the explicit pointwise abnormal-Hamiltonian maximizer via regularized
continuous approximations. -/
private theorem aestronglyMeasurable_abnormalMaximizer
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ if matCLM Bᵀ (adjointTrajectory A p₀ t) = 0 then 0 else
        ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖⁻¹ •
          matCLM Bᵀ (adjointTrajectory A p₀ t))
      (volume.restrict (Icc 0 T)) := by
  classical
  have hq := continuous_adjointTrajectory_mul A B p₀
  let f : ℕ → ℝ → EuclideanSpace ℝ (Fin m) := fun k t ↦
    (‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ + 1 / ((k : ℝ) + 1))⁻¹ •
      matCLM Bᵀ (adjointTrajectory A p₀ t)
  have hf_cont (k : ℕ) : Continuous (f k) :=
    ((hq.norm.add continuous_const).inv₀ fun t ↦ by
      dsimp only [Pi.add_apply]
      have h1 : 0 ≤ ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ := norm_nonneg _
      have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith).smul hq
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (hf_cont k).aestronglyMeasurable) (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [f]; split_ifs with hq0
  · simp [hq0]
  · have hlim_den : Tendsto
        (fun k : ℕ ↦ ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ + 1 / ((k : ℝ) + 1))
        atTop (𝓝 (‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim_den
    exact (hlim_den.inv₀ (norm_ne_zero_iff.mpr hq0)).smul tendsto_const_nhds

/-- Upgrading integral maximality against a nonzero costate `p₀ ≠ 0` to `IsAbnormalExtremal`. -/
private theorem isAbnormalExtremal_of_integral_max
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControl T u) (hxu : stateTrajectory A B x₀ u T = 0)
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0)
    (hint_max : ∀ v : ℝ → EuclideanSpace ℝ (Fin m), IsAdmissibleControl T v →
      (∫ t in (0 : ℝ)..T, inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (v t)) ≤
      ∫ t in (0 : ℝ)..T, inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (u t)) :
    IsAbnormalExtremal A B T x₀ u := by
  refine ⟨hu, hxu, p₀, hp₀, ?_⟩
  let uStar : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    if matCLM Bᵀ (adjointTrajectory A p₀ t) = 0 then 0 else
      ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖⁻¹ •
        matCLM Bᵀ (adjointTrajectory A p₀ t)
  have huStar_adm : IsAdmissibleControl T uStar := by
    refine ⟨aestronglyMeasurable_abnormalMaximizer A B p₀ T, fun t _ ↦ ?_⟩
    dsimp only [uStar]; split_ifs with hq
    · simp
    · have hq_pos : 0 < ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ := norm_pos_iff.mpr hq
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']
  have hpt_le (t : ℝ) (ht : t ∈ Icc 0 T) :
      inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (u t) ≤
        inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (uStar t) :=
    ((inner_max_iff (matCLM Bᵀ (adjointTrajectory A p₀ t)) (huStar_adm.2 t ht)).mpr fun hq ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hq) (u t) (hu.2 t ht)
  have hae_Icc := ae_eq_of_le_ae_of_integral_ge hT.le
    (intervalIntegrable_inner_adjoint_mul_control A B p₀ hT.le huStar_adm)
    (intervalIntegrable_inner_adjoint_mul_control A B p₀ hT.le hu)
    (ae_restrict_of_forall_mem measurableSet_Icc hpt_le) (hint_max uStar huStar_adm)
  filter_upwards [hae_Icc,
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ huStar_adm.2 t ht]
    with t heq huStar_t w hw
  rw [abnormalHamiltonian_eq_add, abnormalHamiltonian_eq_add, ← heq]
  exact add_le_add_right (((inner_max_iff (matCLM Bᵀ (adjointTrajectory A p₀ t)) huStar_t).mpr
    fun hq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hq) w hw) _

/-- Under Kalman controllability on `[0, T]` (`0 < T`), the attainable set contains an explicit
open ball around `0` via the controllability Gramian. -/
private theorem exists_ball_subset_attainableSet
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {T : ℝ} (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ attainableSet A B T := by
  let W := Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 T
  have hW_pos := Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl hT
    (S := fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_le_one)
    ⟨T / 2, ⟨half_pos hT, by linarith⟩, zero_lt_one⟩
  have hW_det : W.det ≠ 0 := hW_pos.det_pos.ne'
  let K_op : ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun t ↦ matCLM (Bᵀ * exp ((-t) • Aᵀ) * W⁻¹)
  have hexp_T : Continuous fun t : ℝ ↦ exp ((-t) • Aᵀ) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_exp_smul_const Aᵀ (-t)).continuousAt.comp continuous_neg.continuousAt
  have hK_cont : Continuous K_op := by
    refine continuous_matCLM.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simp only [Matrix.mul_apply]; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image
    (continuous_norm.comp hK_cont)).bddAbove
  let C₀ : ℝ := max C 0 + 1
  have hC₀ : 0 < C₀ := by have : 0 ≤ max C 0 := le_max_right _ _; linarith
  refine ⟨1 / C₀, one_div_pos.mpr hC₀, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hy
  let w : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ K_op t y
  have hw_adm : IsAdmissibleControl T w := by
    refine ⟨(hK_cont.clm_apply continuous_const).aestronglyMeasurable, fun t ht ↦ ?_⟩
    calc ‖w t‖ ≤ ‖K_op t‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max C 0 * (1 / C₀) :=
          mul_le_mul ((hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)) hy.le (norm_nonneg y)
            (le_max_right C 0)
      _ ≤ C₀ * (1 / C₀) := by gcongr; linarith [le_max_right C 0]
      _ = 1 := mul_one_div_cancel hC₀.ne'
  refine mem_attainableSet_iff_integral.mpr ⟨w, hw_adm, ?_⟩
  have hpt (t : ℝ) : matCLM (exp ((-t) • A) * B) (w t) =
      evalMatCLM (matCLM W⁻¹ y) (exp ((-t) • A) * B * Bᵀ * exp ((-t) • Aᵀ)) := by
    change matCLM (exp ((-t) • A) * B) (matCLM (Bᵀ * exp ((-t) • Aᵀ) * W⁻¹) y) =
      matCLM (exp ((-t) • A) * B * Bᵀ * exp ((-t) • Aᵀ)) (matCLM W⁻¹ y)
    rw [← matCLM_mul, ← matCLM_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hint_mat : IntervalIntegrable
      (fun t : ℝ ↦ exp ((-t) • A) * B * Bᵀ * exp ((-t) • Aᵀ)) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    have hexp_A : Continuous fun t : ℝ ↦ exp ((-t) • A) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_exp_smul_const A (-t)).continuousAt.comp continuous_neg.continuousAt
    fun_prop
  have hint_eq : (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (w t)) =
      ∫ t in (0 : ℝ)..T, evalMatCLM (matCLM W⁻¹ y) (exp ((-t) • A) * B * Bᵀ * exp ((-t) • Aᵀ)) :=
    intervalIntegral.integral_congr fun t _ ↦ hpt t
  have hcomm := (evalMatCLM (matCLM W⁻¹ y)).intervalIntegral_comp_comm hint_mat
  rw [hint_eq, hcomm]
  have hgram : (∫ t in (0 : ℝ)..T, exp ((-t) • A) * B * Bᵀ * exp ((-t) • Aᵀ)) = W := by
    change (∫ t in (0 : ℝ)..T, exp ((-t) • A) * B * Bᵀ * exp ((-t) • Aᵀ)) =
      Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 T
    rw [Matrix.weightedControllabilityGramian_def]
    simp
  symm
  change matCLM (∫ t in (0 : ℝ)..T, exp ((-t) • A) * B * Bᵀ * exp ((-t) • Aᵀ))
    (matCLM W⁻¹ y) = y
  rw [hgram, ← matCLM_mul, Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW_det),
    matCLM_one, ContinuousLinearMap.id_apply]

/-- **Necessity of the Pontryagin Maximum Principle (`L1.tex:143`)**: every optimal admissible
control on `[0, T]` (`0 < T`) for a controllable pair `(A, B)` is either a normal or an abnormal
extremal control. -/
theorem exists_extremal_of_optimalFinite
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControl T u) (hxu : stateTrajectory A B x₀ u T = 0)
    (hopt : ∀ v : ℝ → EuclideanSpace ℝ (Fin m),
      IsAdmissibleControl T v → stateTrajectory A B x₀ v T = 0 →
      costFinite T u ≤ costFinite T v) :
    IsNormalExtremal A B T x₀ u ∨ IsAbnormalExtremal A B T x₀ u := by
  let Φ : (ℝ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ ∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (v t)
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {z | ∃ (v : ℝ → EuclideanSpace ℝ (Fin m)) (r : ℝ),
      IsAdmissibleControl T v ∧ 0 ≤ r ∧ z = (Φ v, costFinite T v + r)}
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨v₁, r₁, hv₁, hr₁, rfl⟩ _ ⟨v₂, r₂, hv₂, hr₂, rfl⟩ a b ha hb hab
    let v : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ a • v₁ t + b • v₂ t
    have hv : IsAdmissibleControl T v := hv₁.convex_comb ha hb hab hv₂
    have hΦ : Φ v = a • Φ v₁ + b • Φ v₂ := by
      have h1 := (intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hv₁).smul a
      have h2 := (intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hv₂).smul b
      dsimp only [Φ]
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_add
          (f := fun t ↦ a • matCLM (exp ((-t) • A) * B) (v₁ t))
          (g := fun t ↦ b • matCLM (exp ((-t) • A) * B) (v₂ t)) h1 h2]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [v, map_add, map_smul]
    have hcost_le : costFinite T v ≤ a * costFinite T v₁ + b * costFinite T v₂ := by
      have h1 := (hv₁.intervalIntegrable hT.le).norm.const_mul a
      have h2 := (hv₂.intervalIntegrable hT.le).norm.const_mul b
      calc costFinite T v
          ≤ ∫ t in (0 : ℝ)..T, (a * ‖v₁ t‖ + b * ‖v₂ t‖) := by
            refine intervalIntegral.integral_mono_on hT.le (hv.intervalIntegrable hT.le).norm
              (h1.add h2) fun t _ ↦ ?_
            calc ‖a • v₁ t + b • v₂ t‖ ≤ ‖a • v₁ t‖ + ‖b • v₂ t‖ := norm_add_le _ _
              _ = a * ‖v₁ t‖ + b * ‖v₂ t‖ := by
                  simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ = a * costFinite T v₁ + b * costFinite T v₂ := by
            rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul, costFinite_def, costFinite_def]
    refine ⟨v, (a * costFinite T v₁ + b * costFinite T v₂ - costFinite T v) + (a * r₁ + b * r₂),
      hv, by nlinarith, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, hΦ]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  obtain ⟨δ, hδ, hball⟩ := exists_ball_subset_attainableSet hctrl hT
  have hU_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ×ˢ Ioi T ⊆ K := by
    rintro ⟨y, c⟩ ⟨hy, hc⟩
    obtain ⟨v, hv, hy_eq⟩ := mem_attainableSet_iff_integral.mp (hball hy)
    refine ⟨v, c - costFinite T v, hv, ?_, Prod.ext hy_eq (by simp)⟩
    linarith [costFinite_le_horizon hT.le hv, (mem_Ioi.mp hc : T < c)]
  have hint_ne : (interior K).Nonempty := ⟨(0, T + 1), interior_mono hU_sub
    (by
      rw [(Metric.isOpen_ball.prod isOpen_Ioi).interior_eq]
      exact ⟨Metric.mem_ball_self hδ, by simp⟩)⟩
  let zStar : EuclideanSpace ℝ (Fin n) × ℝ := (-x₀, costFinite T u)
  have hzStar_not_int : zStar ∉ interior K := by
    intro hz
    obtain ⟨ε, hε, hball_z⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hpt_K : (-x₀, costFinite T u - ε / 2) ∈ K := by
      refine hball_z ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [zStar] using hε, ?_⟩
      dsimp only [zStar]; rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    obtain ⟨v, r, hv, hr, heq⟩ := hpt_K
    dsimp only [Φ] at heq
    have hxv : stateTrajectory A B x₀ v T = 0 :=
      (stateTrajectory_eq_zero_iff A B x₀ v T).mpr (by rw [← (Prod.mk.inj heq).1, neg_neg])
    have hc_eq : costFinite T u - ε / 2 = costFinite T v + r := (Prod.mk.inj heq).2
    linarith [hopt v hv hxv]
  obtain ⟨f, hf_sep⟩ :=
    geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hzStar_not_int
  have hf_le_K : ∀ z ∈ K, f z ≤ f zStar :=
    fun z hz ↦ le_of_mem_convex_of_lt_interior hK_conv hint_ne hf_sep hz
  let p₀ : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (f.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  let lam₀ : ℝ := f (0, 1)
  have hf_eq (y : EuclideanSpace ℝ (Fin n)) (c : ℝ) : f (y, c) = inner ℝ p₀ y + lam₀ * c := by
    have hdecomp : (y, c) = ContinuousLinearMap.inl ℝ _ ℝ y +
        c • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm lam₀ c]
    congr 1
    exact (InnerProductSpace.toDual_symm_apply
      (y := f.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (x := y)).symm
  have hΦu : Φ u = -x₀ := by
    have hx := (stateTrajectory_eq_zero_iff A B x₀ u T).mp hxu
    dsimp only [Φ]; rw [hx, neg_neg]
  have hlam_nonpos : lam₀ ≤ 0 := by
    have h1 := hf_le_K (Φ u, costFinite T u + 1) ⟨u, 1, hu, zero_le_one, rfl⟩
    rw [hΦu, hf_eq, hf_eq] at h1; linarith
  have hnot_both_zero : p₀ ≠ 0 ∨ lam₀ ≠ 0 := by
    by_contra hboth; push Not at hboth
    obtain ⟨z₀, hz₀⟩ := hint_ne
    have hlt := hf_sep z₀ hz₀
    rw [← Prod.mk.eta (p := z₀), hf_eq, hf_eq, hboth.1, hboth.2] at hlt; simp at hlt
  have hint_max : ∀ v : ℝ → EuclideanSpace ℝ (Fin m), IsAdmissibleControl T v →
      (∫ t in (0 : ℝ)..T,
        (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (v t) + lam₀ * ‖v t‖)) ≤
      ∫ t in (0 : ℝ)..T,
        (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (u t) + lam₀ * ‖u t‖) := by
    intro v hv
    have h1 := hf_le_K (Φ v, costFinite T v) ⟨v, 0, hv, le_rfl, by simp⟩
    rw [hf_eq, hf_eq, ← hΦu] at h1
    have hconv (w : ℝ → EuclideanSpace ℝ (Fin m)) (hw : IsAdmissibleControl T w) :
        inner ℝ p₀ (Φ w) + lam₀ * costFinite T w =
          ∫ t in (0 : ℝ)..T,
            (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (w t) + lam₀ * ‖w t‖) := by
      rw [intervalIntegral.integral_add
          (intervalIntegrable_inner_adjoint_mul_control A B p₀ hT.le hw)
          ((hw.intervalIntegrable hT.le).norm.const_mul lam₀),
        integral_inner_adjoint_mul_control A B p₀ hT.le hw,
        intervalIntegral.integral_const_mul, costFinite_def]
    rw [← hconv v hv, ← hconv u hu]; exact h1
  by_cases hlam0 : lam₀ = 0
  · right
    refine isAbnormalExtremal_of_integral_max hT hu hxu
      (hnot_both_zero.resolve_right (not_not.mpr hlam0)) fun v hv ↦ ?_
    simpa [hlam0] using hint_max v hv
  · left
    have hlam_neg : lam₀ < 0 := lt_of_le_of_ne hlam_nonpos hlam0
    let c : ℝ := (-lam₀)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (neg_pos.mpr hlam_neg)
    let p₁ : EuclideanSpace ℝ (Fin n) := c • p₀
    refine ⟨hu, hxu, p₁, ?_⟩
    let uStar : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
      if 1 < ‖matCLM Bᵀ (adjointTrajectory A p₁ t)‖ then
        ‖matCLM Bᵀ (adjointTrajectory A p₁ t)‖⁻¹ •
          matCLM Bᵀ (adjointTrajectory A p₁ t) else 0
    have huStar_adm : IsAdmissibleControl T uStar := by
      refine ⟨aestronglyMeasurable_normalMaximizer A B p₁ T, fun t _ ↦ ?_⟩
      dsimp only [uStar]; split_ifs with hq
      · have hq_pos : 0 < ‖matCLM Bᵀ (adjointTrajectory A p₁ t)‖ := by linarith
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']
      · simp
    have huStar_max (t : ℝ) (ht : t ∈ Icc 0 T) :
        ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≤ 1 →
          inner ℝ (matCLM Bᵀ (adjointTrajectory A p₁ t)) w - ‖w‖ ≤
            inner ℝ (matCLM Bᵀ (adjointTrajectory A p₁ t)) (uStar t) - ‖uStar t‖ :=
      (inner_sub_norm_max_iff (matCLM Bᵀ (adjointTrajectory A p₁ t))
        (huStar_adm.2 t ht)).mpr ⟨fun hgt ↦ ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
          fun hlt ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le),
          fun heq ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by
            rw [zero_smul]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr heq.le)⟩⟩
    have hscale (w : ℝ → EuclideanSpace ℝ (Fin m)) :
        (∫ t in (0 : ℝ)..T,
          (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₁ t)) (w t) - ‖w t‖)) =
        c * ∫ t in (0 : ℝ)..T,
          (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (w t) + lam₀ * ‖w t‖) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hadj_smul : matCLM Bᵀ (adjointTrajectory A p₁ t) =
          c • matCLM Bᵀ (adjointTrajectory A p₀ t) := by
        simp only [p₁, adjointTrajectory_def, map_smul]
      rw [hadj_smul, inner_smul_left, starRingEnd_apply, star_trivial]
      have hclam : c * lam₀ = -1 := by dsimp only [c]; field_simp [hlam0]
      calc c * inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (w t) - ‖w t‖
          = c * inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (w t) + (-1) * ‖w t‖ := by ring
        _ = c * (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₀ t)) (w t) + lam₀ * ‖w t‖) := by
            rw [← hclam]; ring
    have hint_ge' :
        (∫ t in (0 : ℝ)..T,
          (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₁ t)) (uStar t) - ‖uStar t‖)) ≤
        ∫ t in (0 : ℝ)..T,
          (inner ℝ (matCLM Bᵀ (adjointTrajectory A p₁ t)) (u t) - ‖u t‖) := by
      rw [hscale uStar, hscale u]
      exact mul_le_mul_of_nonneg_left (hint_max uStar huStar_adm) hc_pos.le
    have hae_Icc := ae_eq_of_le_ae_of_integral_ge hT.le
      ((intervalIntegrable_inner_adjoint_mul_control A B p₁ hT.le huStar_adm).sub
        (huStar_adm.intervalIntegrable hT.le).norm)
      ((intervalIntegrable_inner_adjoint_mul_control A B p₁ hT.le hu).sub
        (hu.intervalIntegrable hT.le).norm)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
        huStar_max t ht (u t) (hu.2 t ht)) hint_ge'
    filter_upwards [hae_Icc,
      ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ huStar_max t ht]
      with t heq hmax_t w hw
    rw [normalHamiltonian_eq_add, normalHamiltonian_eq_add, ← heq]
    exact add_le_add_right (hmax_t w hw) _

/-- **Pontryagin Maximum Principle equivalence (`L1.tex:143`)**: for a controllable pair `(A, B)`
and `0 < T`, an admissible control `u` is optimal for `(T, x₀)` if and only if `u` is a normal or
abnormal extremal control. -/
theorem optimalFinite_iff_normal_or_abnormal
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    (IsAdmissibleControl T u ∧ stateTrajectory A B x₀ u T = 0 ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin m),
        IsAdmissibleControl T v → stateTrajectory A B x₀ v T = 0 →
        costFinite T u ≤ costFinite T v) ↔
    IsNormalExtremal A B T x₀ u ∨ IsAbnormalExtremal A B T x₀ u := by
  constructor
  · rintro ⟨hu, hxu, hopt⟩; exact exists_extremal_of_optimalFinite hctrl hT hu hxu hopt
  · rintro (hnorm | habn)
    · exact ⟨hnorm.1, hnorm.2.1,
        fun v hv hxv ↦ costFinite_le_of_isNormalExtremal hT.le hnorm hv hxv⟩
    · refine ⟨habn.1, habn.2.1, fun v hv hxv ↦ ?_⟩
      have hae := ae_eq_of_isAbnormalExtremal hctrl hT habn hv hxv
      have hae_uIoc : ∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), ‖u t‖ = ‖v t‖ := by
        rw [Set.uIoc_of_le hT.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact hae.mono fun t ht ↦ congrArg norm ht
      rw [ae_restrict_iff' measurableSet_uIoc] at hae_uIoc
      rw [costFinite_def, costFinite_def, intervalIntegral.integral_congr_ae hae_uIoc]

end MaximumPrinciple

/-! ### Section 3: Theorem 1 — Structure of Abnormal Extremals (`L1.tex:147–153`) -/

section TheoremOne

variable {n m : ℕ}

/-- **Theorem 1, part 3 (`L1.tex:151`)**: every abnormal extremal control under Kalman
controllability satisfies `‖u(t)‖ = 1` almost everywhere on `[0, T]`. -/
theorem IsAbnormalExtremal.norm_ae_eq_one
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (habn : IsAbnormalExtremal A B T x₀ u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖u t‖ = 1 := by
  obtain ⟨hu, _, p₀, hp₀, hmax⟩ := habn
  filter_upwards [hmax, ae_restrict_of_ae (analytic_adjoint_mul_ne_zero_ae hctrl hp₀),
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.2 t ht] with t ht_max hqt hut
  have hu_eq := ((abnormalHamiltonian_max_iff A B _ _ hut).mp ht_max) hqt
  have hq_pos : 0 < ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ := norm_pos_iff.mpr hqt
  rw [hu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']

/-- Iterated divided-difference slope at `t₀`. -/
private noncomputable def iterDSlope (q : ℝ → EuclideanSpace ℝ (Fin m)) (t₀ : ℝ) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin m)
  | 0 => q
  | k + 1 => dslope (iterDSlope q t₀ k) t₀

private theorem analyticAt_iterDSlope {q : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ : ℝ}
    (hq : AnalyticAt ℝ q t₀) (k : ℕ) :
    AnalyticAt ℝ (iterDSlope q t₀ k) t₀ := by
  induction k with | zero => exact hq | succ k ih => exact ih.dslope t₀

private theorem eq_pow_smul_iterDSlope {q : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ : ℝ}
    (k : ℕ) (hzero : ∀ j < k, iterDSlope q t₀ j t₀ = 0) (t : ℝ) :
    q t = (t - t₀) ^ k • iterDSlope q t₀ k t := by
  induction k with
  | zero => simp [iterDSlope]
  | succ k ih =>
    have hsl := sub_smul_dslope (iterDSlope q t₀ k) t₀ t
    rw [hzero k (Nat.lt_succ_self k), sub_zero] at hsl
    rw [ih fun j hj ↦ hzero j (Nat.lt_succ_of_lt hj), ← hsl, ← mul_smul, pow_succ',
      mul_comm ((t - t₀) ^ k) (t - t₀)]
    rfl

private theorem hasFPowerSeriesAt_iterDSlope {q : ℝ → EuclideanSpace ℝ (Fin m)}
    {P : FormalMultilinearSeries ℝ ℝ (EuclideanSpace ℝ (Fin m))} {t₀ : ℝ}
    (hP : HasFPowerSeriesAt q P t₀) (k : ℕ) :
    HasFPowerSeriesAt (iterDSlope q t₀ k) (FormalMultilinearSeries.fslope^[k] P) t₀ := by
  induction k with
  | zero => exact hP
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.dslope_fslope

private theorem exists_iterDSlope_ne_zero {q : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ : ℝ}
    (hq : AnalyticAt ℝ q t₀) (hne : ∀ᶠ t in 𝓝[≠] t₀, q t ≠ 0) :
    ∃ k : ℕ, iterDSlope q t₀ k t₀ ≠ 0 := by
  by_contra hall; push Not at hall
  obtain ⟨P, hP⟩ := hq
  have hP_zero : P = 0 := by
    funext k
    refine ContinuousMultilinearMap.ext fun v ↦ ?_
    have hcoeff : (FormalMultilinearSeries.fslope^[k] P) 0 0 = 0 := by
      rw [(hasFPowerSeriesAt_iterDSlope hP k).coeff_zero 0]; exact hall k
    have hiter_eval : ∀ (d : ℕ) (Q : FormalMultilinearSeries ℝ ℝ (EuclideanSpace ℝ (Fin m)))
        (w : Fin 0 → ℝ), (FormalMultilinearSeries.fslope^[d] Q) 0 w = Q d (fun _ ↦ 1) := by
      intro d
      induction d with
      | zero => intro Q w; congr 1; funext j; exact Fin.elim0 j
      | succ d ih =>
        intro Q w
        rw [Function.iterate_succ_apply, ih Q.fslope w]
        dsimp only [FormalMultilinearSeries.fslope]
        refine congrArg (Q (d + 1)) ?_
        funext j; exact Fin.cases rfl (fun _ ↦ rfl) j
    have hP1 : P k (fun _ ↦ 1) = 0 := by
      rw [← hiter_eval k P 0, hcoeff]
    have hv_eq : v = fun j ↦ v j • (1 : ℝ) := by funext j; simp
    rw [hv_eq, (P k).map_smul_univ, hP1, smul_zero]; simp
  rw [hP_zero] at hP
  obtain ⟨_, h0, hne0⟩ := ((hP.eventually_eq_zero.filter_mono nhdsWithin_le_nhds).and hne).exists
  exact hne0 h0

/-- Real-analyticity of `t ↦ ‖q(t)‖⁻¹ • q(t)` away from zeros of `q`. -/
private theorem analyticAt_unitDirection {q : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hq : AnalyticAt ℝ q t) (hqt : q t ≠ 0) :
    AnalyticAt ℝ (fun s : ℝ ↦ ‖q s‖⁻¹ • q s) t := by
  have hcd : ContDiffAt ℝ ω q t := hq.contDiffAt
  have hinner_ne : inner ℝ (q t) (q t) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hqt)
  have hnorm_cd : ContDiffAt ℝ ω (fun s : ℝ ↦ ‖q s‖) t := by
    refine ((hcd.inner ℝ hcd).sqrt hinner_ne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg (q s))]
  exact ((hnorm_cd.inv (norm_ne_zero_iff.mpr hqt)).analyticAt).smul hq

/-- **Theorem 1, parts 2 & 3 (`L1.tex:150–152, 160–167`)**: for an abnormal extremal under Kalman
controllability, `Bᵀ p(t)` has finitely many zeros on `[0, T]`, the normalized control
`‖Bᵀ p(t)‖⁻¹ • Bᵀ p(t)` is real-analytic away from those zeros, and at any zero `t₀` of vanishing
order `k ≥ 1`, its right and left limits exist and equal `w` and `(-1)^k w` (so across every jump
discontinuity, `u(t₀ + 0) = -u(t₀ - 0)`). -/
theorem IsAbnormalExtremal.piecewise_analytic_sign_jump
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (habn : IsAbnormalExtremal A B T x₀ u) :
    ∃ p₀ : EuclideanSpace ℝ (Fin n), p₀ ≠ 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        u t = ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖⁻¹ •
          matCLM Bᵀ (adjointTrajectory A p₀ t)) ∧
      {t ∈ Icc 0 T | matCLM Bᵀ (adjointTrajectory A p₀ t) = 0}.Finite ∧
      (∀ t : ℝ, matCLM Bᵀ (adjointTrajectory A p₀ t) ≠ 0 →
        AnalyticAt ℝ (fun s : ℝ ↦ ‖matCLM Bᵀ (adjointTrajectory A p₀ s)‖⁻¹ •
          matCLM Bᵀ (adjointTrajectory A p₀ s)) t) ∧
      (∀ t₀ : ℝ, matCLM Bᵀ (adjointTrajectory A p₀ t₀) = 0 →
        ∃ (k : ℕ) (w : EuclideanSpace ℝ (Fin m)),
          1 ≤ k ∧ ‖w‖ = 1 ∧
          Tendsto (fun s : ℝ ↦ ‖matCLM Bᵀ (adjointTrajectory A p₀ s)‖⁻¹ •
            matCLM Bᵀ (adjointTrajectory A p₀ s)) (𝓝[>] t₀) (𝓝 w) ∧
          (Even k →
            Tendsto (fun s : ℝ ↦ ‖matCLM Bᵀ (adjointTrajectory A p₀ s)‖⁻¹ •
              matCLM Bᵀ (adjointTrajectory A p₀ s)) (𝓝[<] t₀) (𝓝 w)) ∧
          (Odd k →
            Tendsto (fun s : ℝ ↦ ‖matCLM Bᵀ (adjointTrajectory A p₀ s)‖⁻¹ •
              matCLM Bᵀ (adjointTrajectory A p₀ s)) (𝓝[<] t₀) (𝓝 (-w)))) := by
  obtain ⟨hu, _, p₀, hp₀, hmax⟩ := habn
  let q : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ matCLM Bᵀ (adjointTrajectory A p₀ t)
  have hq_an : AnalyticOnNhd ℝ q univ := analyticOnNhd_adjointTrajectory_mul A B p₀
  refine ⟨p₀, hp₀, ?_, finite_zeros_adjointTrajectory_mul_Icc hctrl hp₀ 0 T,
    fun t hqt ↦ analyticAt_unitDirection (hq_an t (mem_univ t)) hqt, fun t₀ ht₀ ↦ ?_⟩
  · filter_upwards [hmax, ae_restrict_of_ae (analytic_adjoint_mul_ne_zero_ae hctrl hp₀),
      ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.2 t ht] with t ht_max hqt hut
    exact ((abnormalHamiltonian_max_iff A B _ _ hut).mp ht_max) hqt
  · have hex := exists_iterDSlope_ne_zero (hq_an t₀ (mem_univ t₀))
      (analyticOnNhd_eventually_ne_zero hq_an (exists_adjointTrajectory_mul_ne_zero hctrl hp₀) t₀)
    classical
    let k : ℕ := Nat.find hex
    have hk_ne : iterDSlope q t₀ k t₀ ≠ 0 := Nat.find_spec hex
    have hk_min : ∀ j < k, iterDSlope q t₀ j t₀ = 0 := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
    have hk_pos : 1 ≤ k := by
      by_contra hlt; have hk0 : k = 0 := by omega
      apply hk_ne; rw [hk0]; exact ht₀
    let g : ℝ → EuclideanSpace ℝ (Fin m) := iterDSlope q t₀ k
    let w : EuclideanSpace ℝ (Fin m) := ‖g t₀‖⁻¹ • g t₀
    have he_pos : 0 < ‖g t₀‖ := norm_pos_iff.mpr hk_ne
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le), inv_mul_cancel₀ he_pos.ne']
    have hg_cont : ContinuousAt g t₀ :=
      (analyticAt_iterDSlope (hq_an t₀ (mem_univ t₀)) k).continuousAt
    have hg_unit_tendsto : Tendsto (fun s : ℝ ↦ ‖g s‖⁻¹ • g s) (𝓝 t₀) (𝓝 w) :=
      ((hg_cont.norm.inv₀ he_pos.ne').smul hg_cont)
    refine ⟨k, w, hk_pos, hw_norm, ?_, fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · refine (hg_unit_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t₀ < s)
      have hpow_pos : 0 < (s - t₀) ^ k := pow_pos (sub_pos.mpr hs) k
      have hfac : matCLM Bᵀ (adjointTrajectory A p₀ s) = (s - t₀) ^ k • g s :=
        eq_pow_smul_iterDSlope k hk_min s
      rw [hfac, norm_smul, Real.norm_of_nonneg hpow_pos.le, mul_inv, ← mul_smul]
      congr 1; field_simp [hpow_pos.ne']
    · refine (hg_unit_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t₀)
      have hpow_pos : 0 < (s - t₀) ^ k :=
        lt_of_le_of_ne (heven.pow_nonneg (s - t₀))
          (pow_ne_zero k (sub_ne_zero.mpr hs.ne)).symm
      have hfac : matCLM Bᵀ (adjointTrajectory A p₀ s) = (s - t₀) ^ k • g s :=
        eq_pow_smul_iterDSlope k hk_min s
      rw [hfac, norm_smul, Real.norm_of_nonneg hpow_pos.le, mul_inv, ← mul_smul]
      congr 1; field_simp [hpow_pos.ne']
    · refine (hg_unit_tendsto.neg.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t₀)
      have hpow_neg : (s - t₀) ^ k < 0 := hodd.pow_neg (sub_neg.mpr hs)
      have hfac : matCLM Bᵀ (adjointTrajectory A p₀ s) = (s - t₀) ^ k • g s :=
        eq_pow_smul_iterDSlope k hk_min s
      rw [hfac, norm_smul, Real.norm_of_nonpos hpow_neg.le, mul_inv, ← mul_smul, ← neg_smul]
      congr 1; field_simp [hpow_neg.ne]

/-- **Theorem 1, part 1 (`L1.tex:147`)**: under Kalman controllability and `0 < T`, an admissible
steering control `u` is an abnormal extremal if and only if `x₀ ∉ 𝒜_t` for all `0 ≤ t < T`. -/
theorem isAbnormalExtremal_iff_not_mem_attainableSet_lt
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : IsAdmissibleControl T u) (hxu : stateTrajectory A B x₀ u T = 0) :
    IsAbnormalExtremal A B T x₀ u ↔
      ∀ t : ℝ, 0 ≤ t → t < T → x₀ ∉ attainableSet A B t := by
  constructor
  · intro habn t₁ ht₁ ht₁T hx₀
    obtain ⟨v₁, hv₁, hxv₁⟩ := hx₀
    let v : ℝ → EuclideanSpace ℝ (Fin m) := extendControlByZero t₁ v₁
    have hv : IsAdmissibleControl T v := hv₁.extendControlByZero
    have hxv : stateTrajectory A B x₀ v T = 0 := by
      rw [stateTrajectory_eq_zero_iff] at hxv₁ ⊢
      have hint := intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hv
      have hint1 := hint.mono_set (by
        rw [Set.uIcc_of_le ht₁, Set.uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht₁T.le)
      have hint2 := hint.mono_set (by
        rw [Set.uIcc_of_le ht₁T.le, Set.uIcc_of_le hT.le]; exact Icc_subset_Icc_left ht₁)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hleft : (∫ τ in (0 : ℝ)..t₁, matCLM (exp ((-τ) • A) * B) (v τ)) =
          ∫ τ in (0 : ℝ)..t₁, matCLM (exp ((-τ) • A) * B) (v₁ τ) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [Set.uIcc_of_le ht₁] at hτ; simp [v, extendControlByZero_of_le hτ.2]
      have hright : (∫ τ in t₁..T, matCLM (exp ((-τ) • A) * B) (v τ)) = 0 := by
        rw [intervalIntegral.integral_of_le ht₁T.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
          simp [v, extendControlByZero_of_gt hτ.1]
      rw [hleft, hright, add_zero, hxv₁]
    have hsub : volume.restrict (Ioo t₁ T) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (s := Ioo t₁ T) (s' := Icc 0 T)
        (fun s (hs : s ∈ Ioo t₁ T) ↦ mem_Icc.mpr ⟨by linarith [hs.1], hs.2.le⟩) le_rfl
    have hae_Ioo : ∀ᵐ t ∂volume.restrict (Ioo t₁ T), u t = v t ∧ ‖u t‖ = 1 :=
      Filter.Eventually.and
        (ae_mono hsub (ae_eq_of_isAbnormalExtremal hctrl hT habn hv hxv))
        (ae_mono hsub (habn.norm_ae_eq_one hctrl))
    have hpos_vol : volume (Ioo t₁ T) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht₁T)).ne'
    have hcompl := ae_iff.mp hae_Ioo
    rw [Measure.restrict_apply' measurableSet_Ioo] at hcompl
    have hne_inter : (Ioo t₁ T ∩ {s | u s = v s ∧ ‖u s‖ = 1}).Nonempty := by
      refine Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hpos_vol ?_
      have hunion : Ioo t₁ T ⊆
          (Ioo t₁ T ∩ {s | u s = v s ∧ ‖u s‖ = 1}) ∪
            ({s | ¬ (u s = v s ∧ ‖u s‖ = 1)} ∩ Ioo t₁ T) := by
        intro s hs; by_cases hp : u s = v s ∧ ‖u s‖ = 1
        · exact Or.inl ⟨hs, hp⟩
        · exact Or.inr ⟨hp, hs⟩
      exact measure_mono_null hunion (measure_union_null (by simp [hemp]) hcompl)
    obtain ⟨t, htIoo, hteq, htnorm⟩ := hne_inter
    dsimp only [v] at hteq
    rw [hteq, extendControlByZero_of_gt htIoo.1 v₁, norm_zero] at htnorm
    exact zero_ne_one htnorm
  · intro hnot_att
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋃ (t : ℝ) (_ : 0 < t ∧ t < T), attainableSet A B t
    have hS_conv : Convex ℝ S := by
      rintro y₁ hy₁ y₂ hy₂ a b ha hb hab
      simp only [S, mem_iUnion] at hy₁ hy₂ ⊢
      obtain ⟨t₁, ⟨ht₁_pos, ht₁T⟩, hy₁_mem⟩ := hy₁
      obtain ⟨t₂, ⟨ht₂_pos, ht₂T⟩, hy₂_mem⟩ := hy₂
      refine ⟨max t₁ t₂, ⟨lt_max_of_lt_left ht₁_pos, max_lt ht₁T ht₂T⟩,
        convex_attainableSet A B (lt_max_of_lt_left ht₁_pos).le
          (attainableSet_mono A B ht₁_pos.le (le_max_left t₁ t₂) hy₁_mem)
          (attainableSet_mono A B ht₂_pos.le (le_max_right t₁ t₂) hy₂_mem) ha hb hab⟩
    obtain ⟨δ, hδ, hball⟩ := exists_ball_subset_attainableSet hctrl (half_pos hT)
    have hball_S : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ S := fun y hy ↦
      mem_iUnion.mpr ⟨T / 2, mem_iUnion.mpr ⟨⟨half_pos hT, by linarith⟩, hball hy⟩⟩
    have hint_ne : (interior S).Nonempty := ⟨0, interior_mono hball_S
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hδ)⟩
    have hneg_not_S : -x₀ ∉ S := by
      intro hmem; simp only [S, mem_iUnion] at hmem
      obtain ⟨t, ⟨ht_pos, htT⟩, hx_mem⟩ := hmem
      exact hnot_att t ht_pos.le htT (by simpa using neg_mem_attainableSet hx_mem)
    obtain ⟨f, hf_sep⟩ := geometric_hahn_banach_open_point hS_conv.interior isOpen_interior
      (fun h ↦ hneg_not_S (interior_subset h))
    let p₀ : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
    have hf_inner (y : EuclideanSpace ℝ (Fin n)) : f y = inner ℝ p₀ y := by
      dsimp only [p₀]; exact InnerProductSpace.toDual_symm_apply.symm
    have hp₀ : p₀ ≠ 0 := by
      intro hp0; obtain ⟨y₀, hy₀⟩ := hint_ne
      have hlt := hf_sep y₀ hy₀; rw [hf_inner, hf_inner, hp0] at hlt; simp at hlt
    have hf_le_S : ∀ y ∈ S, inner ℝ p₀ y ≤ inner ℝ p₀ (-x₀) := by
      intro y hy; rw [← hf_inner, ← hf_inner]
      exact le_of_mem_convex_of_lt_interior hS_conv hint_ne hf_sep hy
    refine isAbnormalExtremal_of_integral_max hT hu hxu hp₀ fun v hv ↦ ?_
    rw [integral_inner_adjoint_mul_control A B p₀ hT.le hv,
      integral_inner_adjoint_mul_control A B p₀ hT.le hu,
      ← neg_neg (∫ t in (0 : ℝ)..T, matCLM (exp ((-t) • A) * B) (u t)),
      ← (stateTrajectory_eq_zero_iff A B x₀ u T).mp hxu]
    let seq : ℕ → ℝ := fun k ↦ T * (1 - 1 / ((k : ℝ) + 2))
    have hseq_pos (k : ℕ) : 0 < seq k :=
      mul_pos hT (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))
    have hseq_lt (k : ℕ) : seq k < T := by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      nlinarith
    have hseq_tendsto : Tendsto seq atTop (𝓝 T) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have hcomp :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun k ↦ ?_
        dsimp only [Function.comp_def]
        push_cast
        ring
      have h2 : Tendsto (fun k : ℕ ↦ T * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (T * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
      rw [sub_zero, mul_one] at h2
      exact h2
    let prim : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ ∫ τ in (0 : ℝ)..t, matCLM (exp ((-τ) • A) * B) (v τ)
    have hint_uIcc : IntegrableOn
        (fun τ ↦ matCLM (exp ((-τ) • A) * B) (v τ)) (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT.le]
      exact (intervalIntegrable_exp_mul_control (A := A) (B := B) hT.le hv).1.congr_set_ae
        Ioc_ae_eq_Icc.symm
    have hprim_cont : ContinuousOn prim (Icc 0 T) := by
      have hc := intervalIntegral.continuousOn_primitive_interval hint_uIcc
      rwa [Set.uIcc_of_le hT.le] at hc
    have hprim_lim : Tendsto (fun k : ℕ ↦ inner ℝ p₀ (prim (seq k))) atTop
        (𝓝 (inner ℝ p₀ (prim T))) :=
      ((innerSL ℝ p₀).continuous.tendsto (prim T)).comp
        ((hprim_cont.continuousWithinAt ⟨hT.le, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, Filter.Eventually.of_forall fun k ↦
            ⟨(hseq_pos k).le, (hseq_lt k).le⟩⟩))
    exact le_of_tendsto hprim_lim (Filter.Eventually.of_forall fun k ↦
      hf_le_S (prim (seq k)) (mem_iUnion.mpr ⟨seq k, mem_iUnion.mpr
        ⟨⟨hseq_pos k, hseq_lt k⟩, mem_attainableSet_iff_integral.mpr
          ⟨v, hv.mono_horizon (hseq_lt k).le, rfl⟩⟩⟩))

end TheoremOne

end Papers.arxiv_2404_07913

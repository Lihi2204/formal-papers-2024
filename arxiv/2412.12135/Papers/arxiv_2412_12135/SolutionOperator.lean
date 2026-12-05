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

public import PaperLib.Analysis.FixedPoint.BoydWong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2412_12135.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Solution Operator Analysis and Contraction Estimates (`arXiv:2412.12135v1`)

Analytic and operator-norm foundations for the solution map $\mathcal{K}$ (Eq. (3)) in
Thomas--Ajayakumar--George (`arXiv:2412.12135v1`):

1. **Boyd--Wong power-gauge criterion and exponent rigidity**: `t ↦ M t^ρ` satisfies
   `IsBoydWongGauge` whenever `M t^ρ < t` for all `t > 0`, and `M > 0` forces `ρ = 1` and `M < 1`.
2. **Steering verification and ODE equivalence**: continuity of `steeringControl` and
   `solutionMap`, initial/terminal steering `solutionMap ... x t₀ = x₀` and
   `solutionMap ... x t₁ = x₁` via invertibility of `continuousTimeGramian`, and classical
   differentiability (`IsCompactClassicalSolution`) of any fixed point of `solutionMap`.
3. **Pointwise and uniform contraction estimates**: using Euclidean `L²` vector norms
   (`EuclideanSpace ℝ d`) and `Matrix.Norms.L2Operator`, `solutionMap` satisfies the pointwise
   difference bound of `main.tex:95` and contracts on `(Icc t₀ t₁) →ᵇ EuclideanSpace ℝ d` with
   `repairedContractionFactor α α₀ β γ δ t₀ t₁ * (dist X Y) ^ ρ`.

## Main declarations

* `isBoydWongGauge_mul_rpow`, `eq_one_and_lt_one_of_forall_mul_rpow_lt`: Boyd--Wong gauge
  criterion and parameter rigidity for power gauges.
* `continuous_steeringControl`, `continuousOn_solutionMap`, `solutionMap_apply_left`,
  `solutionMap_apply_right`, `isCompactClassicalSolution_of_solutionMap_eq`: steering and
  differentiability of fixed points of `solutionMap`.
* `norm_toLp_solutionMap_sub_le`, `solutionMapBCF`, `solutionMapBCF_apply`,
  `dist_solutionMapBCF_le`: pointwise and sup-norm contraction bounds on bounded continuous
  Euclidean-valued curves.

## Source correspondence

* `main.tex` (`arXiv:2412.12135v1`):
  - Section 2, Eq. (3) and lines 72--81: `continuous_steeringControl`,
    `continuousOn_solutionMap`, `solutionMap_apply_left`, `solutionMap_apply_right`,
    `isCompactClassicalSolution_of_solutionMap_eq`.
  - Section 2, lines 90--109: `isBoydWongGauge_mul_rpow`,
    `norm_toLp_solutionMap_sub_le`, `solutionMapBCF`, `dist_solutionMapBCF_le`.
-/

public section

namespace Papers.arxiv_2412_12135

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Boyd--Wong comparison gauges and power-gauge rigidity -/

section BoydWongPowerGauge

/-- A power comparison function $t \mapsto M t^\rho$ satisfying $M t^\rho < t$ for every $t > 0$
is continuous on $(0, \infty)$ and therefore satisfies `IsBoydWongGauge`. -/
theorem isBoydWongGauge_mul_rpow (M ρ : ℝ) (hlt : ∀ t : ℝ, 0 < t → M * t ^ ρ < t) :
    IsBoydWongGauge (fun t : ℝ ↦ M * t ^ ρ) := by
  refine IsBoydWongGauge.of_continuousOn ?_ hlt
  intro t ht
  exact ((Real.continuousAt_rpow_const t ρ (Or.inl (ne_of_gt ht))).const_mul M)
    |>.continuousWithinAt

/-- If $M > 0$ and $M t^\rho < t$ holds for every $t > 0$, then necessarily $\rho = 1$ and
$M < 1$. -/
theorem eq_one_and_lt_one_of_forall_mul_rpow_lt {M ρ : ℝ} (hM : 0 < M)
    (hlt : ∀ t : ℝ, 0 < t → M * t ^ ρ < t) : ρ = 1 ∧ M < 1 := by
  have hM1 : M < 1 := by
    have h1 := hlt 1 zero_lt_one
    simpa using h1
  refine ⟨?_, hM1⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt1 | hgt1
  · have hsub : 0 < 1 - ρ := sub_pos.mpr hlt1
    let t : ℝ := (M / 2) ^ ((1 - ρ)⁻¹)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (half_pos hM) _
    have hpow : t ^ (1 - ρ) = M / 2 := by
      dsimp [t]
      rw [← Real.rpow_mul (half_pos hM).le, inv_mul_cancel₀ hsub.ne', Real.rpow_one]
    have hlt_t := hlt t ht_pos
    have hmul : t = t ^ (1 - ρ) * t ^ ρ := by
      rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
    rw [hpow] at hmul
    have ht_pos_rpow : 0 < t ^ ρ := Real.rpow_pos_of_pos ht_pos _
    linarith [mul_lt_mul_of_pos_right (by linarith : M / 2 < M) ht_pos_rpow]
  · have hsub : 0 < ρ - 1 := sub_pos.mpr hgt1
    let t : ℝ := (2 / M) ^ ((ρ - 1)⁻¹)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos two_pos hM) _
    have hpow : t ^ (ρ - 1) = 2 / M := by
      dsimp [t]
      rw [← Real.rpow_mul (div_pos two_pos hM).le, inv_mul_cancel₀ hsub.ne', Real.rpow_one]
    have hlt_t := hlt t ht_pos
    have hmul : t ^ ρ = t ^ (ρ - 1) * t := by
      conv_lhs => rw [show ρ = (ρ - 1) + 1 by ring]
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    rw [hpow] at hmul
    have hM_mul : M * t ^ ρ = 2 * t := by
      rw [hmul, ← mul_assoc, mul_div_cancel₀ _ hM.ne']
    linarith

/-- Any $\rho$-Hölder bound on $[t_0, t_1]$ ($t_0 \le t_1$) over a nonempty finite-dimensional
state space forces the multiplicative constant $\alpha$ to be nonnegative. -/
lemma nonneg_alpha_of_holder {d : Type*} [Fintype d] [Nonempty d]
    {F : ℝ → (d → ℝ) → (d → ℝ)} {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ) :
    0 ≤ α := by
  classical
  let i₀ := Classical.arbitrary d
  let x₀ : d → ℝ := (EuclideanSpace.single i₀ (1 : ℝ)).ofLp
  have hunit : ‖WithLp.toLp 2 (x₀ - (0 : d → ℝ))‖ = 1 := by simp [x₀]
  have h0 := hF_holder t₀ (left_mem_Icc.mpr ht₀₁) x₀ 0
  rw [hunit, Real.one_rpow, mul_one] at h0
  exact (norm_nonneg _).trans h0

/-- Nonnegativity of the five contraction constants $(\alpha, \alpha_0, \beta, \gamma, \delta)$
deduced from a $\rho$-Hölder bound on $[t_0, t_1]$ ($t_0 \le t_1$) over a nonempty
finite-dimensional state space together with the operator-norm bounds at $t_0$. -/
lemma nonneg_params_of_bounds {d q : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype q]
    {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ} {F : ℝ → (d → ℝ) → (d → ℝ)}
    {t₀ t₁ α α₀ β γ δ ρ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hℬ : ‖ℬ * ℬᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ) :
    0 ≤ α ∧ 0 ≤ α₀ ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ :=
  ⟨nonneg_alpha_of_holder ht₀₁ hF_holder,
    (norm_nonneg _).trans (hΦ_unif t₀ t₀ le_rfl le_rfl ht₀₁),
    (norm_nonneg _).trans hℬ,
    (norm_nonneg _).trans (hΦ_tr t₀ (left_mem_Icc.mpr ht₀₁)),
    (norm_nonneg _).trans hW⟩

end BoydWongPowerGauge

/-! ### 2. Continuity, integrability, endpoint steering, and ODE fixed points -/

section ContinuityAndODE

private lemma continuous_exp_smul_mat {d : Type*} [Fintype d] [DecidableEq d]
    (𝒜 : Matrix d d ℝ) : Continuous fun s : ℝ ↦ NormedSpace.exp (s • 𝒜) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const 𝒜 t).continuousAt

/-- Continuity of $t \mapsto \Phi(t, \tau)$ in the left time variable. -/
lemma continuous_stateTransitionMatrix_left {d : Type*} [Fintype d] [DecidableEq d]
    (𝒜 : Matrix d d ℝ) (τ : ℝ) : Continuous fun t : ℝ ↦ stateTransitionMatrix 𝒜 t τ := by
  have heq : (fun t : ℝ ↦ stateTransitionMatrix 𝒜 t τ) =
      fun t : ℝ ↦ NormedSpace.exp ((t - τ) • 𝒜) := funext fun t ↦ stateTransitionMatrix_def 𝒜 t τ
  rw [heq]
  exact (continuous_exp_smul_mat 𝒜).comp (continuous_id.sub continuous_const)

/-- Continuity of $\tau \mapsto \Phi(t, \tau)$ in the right time variable. -/
lemma continuous_stateTransitionMatrix_right {d : Type*} [Fintype d] [DecidableEq d]
    (𝒜 : Matrix d d ℝ) (t : ℝ) : Continuous fun τ : ℝ ↦ stateTransitionMatrix 𝒜 t τ := by
  have heq : (fun τ : ℝ ↦ stateTransitionMatrix 𝒜 t τ) =
      fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • 𝒜) := funext fun τ ↦ stateTransitionMatrix_def 𝒜 t τ
  rw [heq]
  exact (continuous_exp_smul_mat 𝒜).comp (continuous_const.sub continuous_id)

private lemma continuous_mulVec_const_right {m n : Type*} [Fintype n] (v : n → ℝ) :
    Continuous fun M : Matrix m n ℝ ↦ M *ᵥ v := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun M : Matrix m n ℝ ↦ ∑ j : n, M i j * v j
  fun_prop

private lemma continuous_matrix_mulVec_continuous {m n : Type*} [Fintype n]
    {M : ℝ → Matrix m n ℝ} {v : ℝ → n → ℝ} (hM : Continuous M) (hv : Continuous v) :
    Continuous fun τ : ℝ ↦ M τ *ᵥ v τ := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun τ : ℝ ↦ ∑ j : n, M τ i j * v τ j
  fun_prop

/-- Continuous matrix multiplication preserves interval integrability of vector-valued maps. -/
lemma intervalIntegrable_continuous_matrix_mulVec {d : Type*} [Fintype d]
    {M : ℝ → Matrix d d ℝ} {g : ℝ → d → ℝ} {a b : ℝ}
    (hM : Continuous M) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ M s *ᵥ g s) volume a b := by
  classical
  have heq : (fun s ↦ M s *ᵥ g s) =
      ∑ i : d, ∑ j : d, fun s ↦ M s i j • Pi.single i (g s j) := by
    ext s i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun s ↦ M s i j) (Set.uIcc a b) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hM)).continuousOn
  let L : (d → ℝ) →L[ℝ] (d → ℝ) :=
    (LinearMap.single ℝ (fun _ : d ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  have hgij : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : d ↦ ℝ) i (g s j)) volume a b :=
    ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩
  exact hgij.continuousOn_smul hMij

private lemma norm_toLp_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ :=
  Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)

/-- Triangle inequality for the Euclidean $\ell^2$ norm of an interval integral. -/
lemma norm_toLp_intervalIntegral_le {d : Type*} [Fintype d]
    {g : ℝ → d → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) :
    ‖WithLp.toLp 2 (∫ τ in a..b, g τ)‖ ≤ ∫ τ in a..b, ‖WithLp.toLp 2 (g τ)‖ := by
  let e : (d → ℝ) →L[ℝ] EuclideanSpace ℝ d := (EuclideanSpace.equiv d ℝ).symm.toContinuousLinearMap
  have hcomm : ∫ τ in a..b, e (g τ) = e (∫ τ in a..b, g τ) := e.intervalIntegral_comp_comm hg
  change ‖e (∫ τ in a..b, g τ)‖ ≤ ∫ τ in a..b, ‖e (g τ)‖
  rw [← hcomm]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- Lower bound $1 \le \|I_d\|_2$ when the index type $d$ is nonempty. -/
lemma one_le_l2_opNorm_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    (1 : ℝ) ≤ ‖(1 : Matrix d d ℝ)‖ := by
  let i₀ : d := Classical.arbitrary d
  let v : EuclideanSpace ℝ d := EuclideanSpace.single i₀ (1 : ℝ)
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, PiLp.single_apply]
    nlinarith [norm_nonneg v]
  have hmul : (1 : Matrix d d ℝ) *ᵥ v.ofLp = v.ofLp := Matrix.one_mulVec v.ofLp
  have hle := Matrix.l2_opNorm_mulVec (1 : Matrix d d ℝ) v
  change ‖WithLp.toLp 2 ((1 : Matrix d d ℝ) *ᵥ v.ofLp)‖ ≤ ‖(1 : Matrix d d ℝ)‖ * ‖v‖ at hle
  rw [hmul, WithLp.toLp_ofLp, hv, mul_one] at hle
  exact hle

/-- Joint continuity of $F$ on $[t_0, t_1] \times \mathbb{R}^d$ under partial continuity in $t$
and a uniform Hölder condition with $\rho > 0$ or $\alpha = 0$. -/
lemma continuousOn_nonlinearity_of_holder {d : Type*} [Fintype d]
    {F : ℝ → (d → ℝ) → (d → ℝ)} {t₀ t₁ α ρ : ℝ} (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : 0 < ρ ∨ α = 0) :
    ContinuousOn (Function.uncurry F) (Icc t₀ t₁ ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht_mem, _⟩
  let e : (d → ℝ) ≃L[ℝ] EuclideanSpace ℝ d := (EuclideanSpace.equiv d ℝ).symm
  have he : ∀ v : d → ℝ, e v = WithLp.toLp 2 v := fun _ ↦ rfl
  suffices h : ContinuousWithinAt (fun p : ℝ × (d → ℝ) ↦ WithLp.toLp 2 (F p.1 p.2))
      (Icc t₀ t₁ ×ˢ univ) (t, x) from
    e.symm.continuous.continuousAt.comp_continuousWithinAt h
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases hcase with hρ_pos | rfl
  · have ht_cont : ContinuousWithinAt (fun s ↦ WithLp.toLp 2 (F s x)) (Icc t₀ t₁) t :=
      e.continuous.continuousAt.comp_continuousWithinAt (hFt x t ht_mem)
    obtain ⟨δ₁, hδ₁, hF_t⟩ := Metric.continuousWithinAt_iff.mp ht_cont (ε / 2) (half_pos hε)
    have hrpow_cont : ContinuousAt (fun y : d → ℝ ↦ α * ‖WithLp.toLp 2 (y - x)‖ ^ ρ) x := by
      refine Continuous.continuousAt ?_
      refine continuous_const.mul ((Real.continuous_rpow_const hρ_pos.le).comp ?_)
      exact (e.continuous.comp (continuous_id.sub continuous_const)).norm
    have hx0 : α * ‖WithLp.toLp 2 (x - x)‖ ^ ρ = 0 := by
      simp [Real.zero_rpow hρ_pos.ne']
    have hx_ev := Metric.continuousAt_iff.mp hrpow_cont (ε / 2) (half_pos hε)
    rw [hx0] at hx_ev
    obtain ⟨δ₂, hδ₂, hF_x⟩ := hx_ev
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro ⟨s, y⟩ ⟨hs_mem, _⟩ hdist
    have hds : dist s t < δ₁ :=
      (le_max_left (dist s t) (dist y x)).trans_lt (hdist.trans_le (min_le_left _ _))
    have hdx : dist y x < δ₂ :=
      (le_max_right (dist s t) (dist y x)).trans_lt (hdist.trans_le (min_le_right _ _))
    have h1 : dist (WithLp.toLp 2 (F s x)) (WithLp.toLp 2 (F t x)) < ε / 2 := hF_t hs_mem hds
    have h2' : dist (α * ‖WithLp.toLp 2 (y - x)‖ ^ ρ) 0 < ε / 2 := hF_x hdx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hα (Real.rpow_nonneg (norm_nonneg _) _))]
      at h2'
    have hhold : dist (WithLp.toLp 2 (F s y)) (WithLp.toLp 2 (F s x)) ≤
        α * ‖WithLp.toLp 2 (y - x)‖ ^ ρ := by
      simpa only [dist_eq_norm, ← he, ← map_sub] using hF_holder s hs_mem y x
    exact (dist_triangle _ (WithLp.toLp 2 (F s x)) _).trans_lt (by linarith)
  · have ht_cont : ContinuousWithinAt (fun s ↦ WithLp.toLp 2 (F s x)) (Icc t₀ t₁) t :=
      e.continuous.continuousAt.comp_continuousWithinAt (hFt x t ht_mem)
    obtain ⟨δ₁, hδ₁, hF_t⟩ := Metric.continuousWithinAt_iff.mp ht_cont ε hε
    refine ⟨δ₁, hδ₁, ?_⟩
    rintro ⟨s, y⟩ ⟨hs_mem, _⟩ hdist
    have hds : dist s t < δ₁ := (le_max_left (dist s t) (dist y x)).trans_lt hdist
    have heq_y : WithLp.toLp 2 (F s y) = WithLp.toLp 2 (F s x) := by
      have h0 : ‖e (F s y - F s x)‖ ≤ 0 := by
        simpa only [he, zero_mul] using hF_holder s hs_mem y x
      rw [map_sub] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    rw [heq_y]
    exact hF_t hs_mem hds

/-- Continuity of the Gramian feedback steering control `steeringControl` on all of $\mathbb{R}$. -/
theorem continuous_steeringControl {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    (t₀ t₁ : ℝ) (x₀ x₁ : d → ℝ) (x : ℝ → d → ℝ) :
    Continuous (steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x) := by
  have heq : steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x = fun t ↦
      ℬᵀ *ᵥ ((stateTransitionMatrix 𝒜 t₁ t)ᵀ *ᵥ steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ x) :=
    funext (steeringControl_def 𝒜 ℬ F t₀ t₁ x₀ x₁ x)
  rw [heq]
  have htr : Continuous fun t : ℝ ↦ (stateTransitionMatrix 𝒜 t₁ t)ᵀ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp ((continuous_apply j).comp
        (continuous_stateTransitionMatrix_right 𝒜 t₁))
  have hmul : Continuous fun t : ℝ ↦
      (stateTransitionMatrix 𝒜 t₁ t)ᵀ *ᵥ steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ x :=
    (continuous_mulVec_const_right _).comp htr
  exact ℬᵀ.mulVecLin.toContinuousLinearMap.continuous.comp hmul

/-- Continuity of `solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x` on $[t_0, t_1]$ whenever $t_0 \le t_1$ and
`τ ↦ F τ (x τ)` is interval integrable on $t_0..t_1$. -/
theorem continuousOn_solutionMap {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (x₀ x₁ : d → ℝ) {x : ℝ → d → ℝ}
    (hF : IntervalIntegrable (fun τ ↦ F τ (x τ)) volume t₀ t₁) :
    ContinuousOn (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x) (Icc t₀ t₁) := by
  have heq : solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x = Matrix.linearVariationOfConstants 𝒜
      (fun τ ↦ ℬ *ᵥ steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x τ + F τ (x τ)) t₀ x₀ :=
    funext (solutionMap_eq_linearVariationOfConstants 𝒜 ℬ F t₀ t₁ x₀ x₁ x)
  rw [heq]
  have hu : IntervalIntegrable (fun τ ↦ ℬ *ᵥ steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x τ) volume t₀ t₁ :=
    (ℬ.mulVecLin.toContinuousLinearMap.continuous.comp
      (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x)).intervalIntegrable t₀ t₁
  exact Matrix.continuousOn_linearVariationOfConstants 𝒜 x₀ ht₀₁ (hu.add hF)

/-- At the initial time $t_0$, `solutionMap` equals the initial state $x_0$. -/
@[simp]
lemma solutionMap_apply_left {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    (t₀ t₁ : ℝ) (x₀ x₁ : d → ℝ) (x : ℝ → d → ℝ) :
    solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x t₀ = x₀ := by
  rw [solutionMap_eq_linearVariationOfConstants, Matrix.linearVariationOfConstants_self]

/-- When `continuousTimeGramian 𝒜 ℬ t₀ t₁` is invertible and `τ ↦ F τ (x τ)` is interval
integrable on $t_0..t_1$, `solutionMap` hits the terminal state $x_1$ at $t = t_1$. -/
theorem solutionMap_apply_right {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    {t₀ t₁ : ℝ} (hW : IsUnit (continuousTimeGramian 𝒜 ℬ t₀ t₁)) (x₀ x₁ : d → ℝ)
    {x : ℝ → d → ℝ} (hF : IntervalIntegrable (fun τ ↦ F τ (x τ)) volume t₀ t₁) :
    solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x t₁ = x₁ := by
  let u := steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x
  let η := steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ x
  have hu_int : IntervalIntegrable
      (fun τ ↦ stateTransitionMatrix 𝒜 t₁ τ *ᵥ (ℬ *ᵥ u τ)) volume t₀ t₁ :=
    (continuous_matrix_mulVec_continuous (continuous_stateTransitionMatrix_right 𝒜 t₁)
      (ℬ.mulVecLin.toContinuousLinearMap.continuous.comp
        (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x))).intervalIntegrable t₀ t₁
  have hF_int : IntervalIntegrable
      (fun τ ↦ stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (x τ)) volume t₀ t₁ :=
    intervalIntegrable_continuous_matrix_mulVec (continuous_stateTransitionMatrix_right 𝒜 t₁) hF
  have hsplit : (∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ (ℬ *ᵥ u τ + F τ (x τ))) =
      (∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ (ℬ *ᵥ u τ)) +
        ∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (x τ) := by
    simp_rw [Matrix.mulVec_add]
    exact intervalIntegral.integral_add hu_int hF_int
  have hu_eq : (∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ (ℬ *ᵥ u τ)) =
      continuousTimeGramian 𝒜 ℬ t₀ t₁ *ᵥ η := by
    let L : Matrix d d ℝ →L[ℝ] (d → ℝ) :=
      (LinearMap.mk₂ ℝ (fun (M : Matrix d d ℝ) (v : d → ℝ) ↦ M *ᵥ v)
        (fun _ _ _ ↦ Matrix.add_mulVec _ _ _) (fun _ _ _ ↦ Matrix.smul_mulVec _ _ _)
        (fun _ _ _ ↦ Matrix.mulVec_add _ _ _) (fun _ _ _ ↦ Matrix.mulVec_smul _ _ _)).flip η
        |>.toContinuousLinearMap
    have hM_cont : Continuous fun τ ↦
        stateTransitionMatrix 𝒜 t₁ τ * ℬ * ℬᵀ * (stateTransitionMatrix 𝒜 t₁ τ)ᵀ := by
      have hst : Continuous fun τ ↦ stateTransitionMatrix 𝒜 t₁ τ :=
        continuous_stateTransitionMatrix_right 𝒜 t₁
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun τ ↦
        ∑ a : d, (∑ b : q, (∑ c : d, stateTransitionMatrix 𝒜 t₁ τ i c * ℬ c b) * ℬᵀ b a) *
          stateTransitionMatrix 𝒜 t₁ τ j a
      fun_prop
    have hcomm := L.intervalIntegral_comp_comm (hM_cont.intervalIntegrable (μ := volume) t₀ t₁)
    change _ = L (continuousTimeGramian 𝒜 ℬ t₀ t₁)
    rw [continuousTimeGramian_def, ← hcomm]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change stateTransitionMatrix 𝒜 t₁ τ *ᵥ (ℬ *ᵥ u τ) =
      (stateTransitionMatrix 𝒜 t₁ τ * ℬ * ℬᵀ * (stateTransitionMatrix 𝒜 t₁ τ)ᵀ) *ᵥ η
    simp only [u, η, steeringControl_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hW_inv : continuousTimeGramian 𝒜 ℬ t₀ t₁ *ᵥ η =
      x₁ - stateTransitionMatrix 𝒜 t₁ t₀ *ᵥ x₀ -
        ∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (x τ) := by
    dsimp only [η]
    rw [steeringMultiplier_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW), Matrix.one_mulVec]
  rw [solutionMap_def, hsplit, hu_eq, hW_inv]
  abel

/-- Any trajectory $x$ satisfying $\mathcal{K} x = x$ on $[t_0, t_1]$ with continuous nonlinearity
$t \mapsto F(t, x(t))$ on $[t_0, t_1]$ is a classical solution of the compact nonlinear ODE under
`steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x`. -/
theorem isCompactClassicalSolution_of_solutionMap_eq {d q : Type*} [Fintype d] [DecidableEq d]
    [Fintype q] (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (x₀ x₁ : d → ℝ) {x : ℝ → d → ℝ}
    (hF_cont : ContinuousOn (fun τ ↦ F τ (x τ)) (Icc t₀ t₁))
    (hfp : ∀ t ∈ Icc t₀ t₁, solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x t = x t) :
    IsCompactClassicalSolution 𝒜 ℬ F t₀ t₁ x (steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x) := by
  let u := steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x
  let y := solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x
  have hF_int : IntervalIntegrable (fun τ ↦ F τ (x τ)) volume t₀ t₁ :=
    hF_cont.intervalIntegrable_of_Icc ht₀₁
  have hy_cont : ContinuousOn y (Icc t₀ t₁) :=
    continuousOn_solutionMap 𝒜 ℬ F ht₀₁ x₀ x₁ hF_int
  have hx_cont : ContinuousOn x (Icc t₀ t₁) :=
    hy_cont.congr fun t ht ↦ (hfp t ht).symm
  have hu_cont : ContinuousOn u (Icc t₀ t₁) :=
    (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x).continuousOn
  let g : ℝ → d → ℝ := fun τ ↦ 𝒜 *ᵥ y τ + (ℬ *ᵥ u τ + F τ (x τ))
  have hg_cont : ContinuousOn g (Icc t₀ t₁) := by
    have hAy : ContinuousOn (fun τ ↦ 𝒜 *ᵥ y τ) (Icc t₀ t₁) :=
      𝒜.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hy_cont
    have hBu : ContinuousOn (fun τ ↦ ℬ *ᵥ u τ) (Icc t₀ t₁) :=
      ℬ.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hu_cont
    exact hAy.add (hBu.add hF_cont)
  let g_ext : ℝ → d → ℝ := Set.IccExtend ht₀₁ fun τ ↦ g τ.1
  have hg_ext_cont : Continuous g_ext :=
    Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.mp hg_cont)
  have hint_eq : ∀ t ∈ Icc t₀ t₁, y t = x₀ + ∫ s in t₀..t, g_ext s := by
    intro t ht
    have hBu_int : IntervalIntegrable (fun τ ↦ ℬ *ᵥ u τ) volume t₀ t₁ :=
      (ℬ.mulVecLin.toContinuousLinearMap.continuous.comp
        (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x)).intervalIntegrable t₀ t₁
    have hvoc := Matrix.integralEq_linearVariationOfConstants 𝒜 x₀ ht₀₁ (hBu_int.add hF_int) t ht
    have hy_eq : y t = x₀ + ∫ s in t₀..t, g s := by
      simpa only [y, g, solutionMap_eq_linearVariationOfConstants, ← add_assoc] using hvoc
    rw [hy_eq]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc t₀ t₁ := by
      rw [Set.uIcc_of_le ht.1] at hs
      exact ⟨hs.1, hs.2.trans ht.2⟩
    simpa [g_ext] using
      (Set.IccExtend_of_mem (h := ht₀₁) (fun τ : Icc t₀ t₁ ↦ g τ.1) hs_mem).symm
  rw [isCompactClassicalSolution_iff]
  refine ⟨ht₀₁, hx_cont, hu_cont, fun t ht ↦ ?_⟩
  have hderiv_ext : HasDerivAt (fun r ↦ x₀ + ∫ s in t₀..r, g_ext s) (g_ext t) t :=
    (hg_ext_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add x₀
  have hderiv_y : HasDerivAt y (g t) t := by
    have hev : (fun r ↦ x₀ + ∫ s in t₀..r, g_ext s) =ᶠ[𝓝 t] y :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ (hint_eq r hr).symm
    have hg_eq : g_ext t = g t :=
      Set.IccExtend_of_mem (h := ht₀₁) (fun τ : Icc t₀ t₁ ↦ g τ.1) (Ioo_subset_Icc_self ht)
    rw [hg_eq] at hderiv_ext
    exact hderiv_ext.congr_of_eventuallyEq hev.symm
  have hderiv_x : HasDerivAt x (g t) t := by
    have hev : y =ᶠ[𝓝 t] x :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ hfp r hr
    exact hderiv_y.congr_of_eventuallyEq hev.symm
  have hxt : y t = x t := hfp t (Ioo_subset_Icc_self ht)
  simpa only [g, hxt, add_assoc] using hderiv_x

end ContinuityAndODE

/-! ### 3. Pointwise and uniform contraction estimates -/

section UniformContraction

/-- Pointwise Euclidean difference bound for `solutionMap` on $[t_0, t_1]$, explicitly preserving
the $(t - t_0)$ factor. -/
theorem norm_toLp_solutionMap_sub_le {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ} {F : ℝ → (d → ℝ) → (d → ℝ)}
    {t₀ t₁ α₀ β γ δ K : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα₀ : 0 ≤ α₀) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hℬ : ‖ℬ * ℬᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (x₀ x₁ : d → ℝ) {x y : ℝ → d → ℝ}
    (hFx : IntervalIntegrable (fun τ ↦ F τ (x τ)) volume t₀ t₁)
    (hFy : IntervalIntegrable (fun τ ↦ F τ (y τ)) volume t₀ t₁)
    (hF_diff : ∀ τ ∈ Icc t₀ t₁, ‖WithLp.toLp 2 (F τ (x τ) - F τ (y τ))‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖WithLp.toLp 2
        (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x t - solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ y t)‖ ≤
      (α₀ ^ 2 * β * γ * δ * (t₁ - t₀) * (t - t₀) + α₀ * (t - t₀)) * K := by
  let diffF : ℝ → d → ℝ := fun τ ↦ F τ (x τ) - F τ (y τ)
  let Φ₁ := fun τ ↦ stateTransitionMatrix 𝒜 t₁ τ *ᵥ diffF τ
  let eL : (d → ℝ) →L[ℝ] EuclideanSpace ℝ d :=
    (EuclideanSpace.equiv d ℝ).symm.toContinuousLinearMap
  have hΦ₁_int : IntervalIntegrable Φ₁ volume t₀ t₁ :=
    intervalIntegrable_continuous_matrix_mulVec (continuous_stateTransitionMatrix_right 𝒜 t₁)
      (hFx.sub hFy)
  have hΦ₁_norm : ‖WithLp.toLp 2 (∫ τ in t₀..t₁, Φ₁ τ)‖ ≤ α₀ * K * (t₁ - t₀) := by
    have h1 := norm_toLp_intervalIntegral_le ht₀₁ hΦ₁_int
    have h2 : ∫ τ in t₀..t₁, ‖WithLp.toLp 2 (Φ₁ τ)‖ ≤ ∫ _ in t₀..t₁, α₀ * K := by
      refine intervalIntegral.integral_mono_on ht₀₁ ?_ intervalIntegrable_const fun τ hτ ↦ ?_
      · exact (IntervalIntegrable.norm
          ⟨eL.integrable_comp hΦ₁_int.1, eL.integrable_comp hΦ₁_int.2⟩).mono_set (by rfl)
      · have hmul := norm_toLp_mulVec_le (stateTransitionMatrix 𝒜 t₁ τ) (diffF τ)
        have hΦ : ‖stateTransitionMatrix 𝒜 t₁ τ‖ ≤ α₀ := hΦ_unif t₁ τ hτ.1 hτ.2 le_rfl
        have hF : ‖WithLp.toLp 2 (diffF τ)‖ ≤ K := hF_diff τ hτ
        exact hmul.trans (mul_le_mul hΦ hF (norm_nonneg _) hα₀)
    have h3 : (∫ _ in t₀..t₁, α₀ * K) = α₀ * K * (t₁ - t₀) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    exact h1.trans (h2.trans_eq h3)
  let η_diff : d → ℝ :=
    steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ x - steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ y
  have hη_eq : η_diff = (continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹ *ᵥ (-∫ τ in t₀..t₁, Φ₁ τ) := by
    dsimp only [η_diff]
    simp only [steeringMultiplier_def, ← Matrix.mulVec_sub]
    congr 1
    have h1 : IntervalIntegrable (fun τ ↦ stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (x τ)) volume t₀ t₁ :=
      intervalIntegrable_continuous_matrix_mulVec (continuous_stateTransitionMatrix_right 𝒜 t₁) hFx
    have h2 : IntervalIntegrable (fun τ ↦ stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (y τ)) volume t₀ t₁ :=
      intervalIntegrable_continuous_matrix_mulVec (continuous_stateTransitionMatrix_right 𝒜 t₁) hFy
    have hsub : (∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (x τ)) -
        (∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (y τ)) =
        ∫ τ in t₀..t₁, Φ₁ τ := by
      rw [← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp [Φ₁, diffF, Matrix.mulVec_sub]
    have hlin : (x₁ - stateTransitionMatrix 𝒜 t₁ t₀ *ᵥ x₀ -
          ∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (x τ)) -
        (x₁ - stateTransitionMatrix 𝒜 t₁ t₀ *ᵥ x₀ -
          ∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (y τ)) =
        -((∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (x τ)) -
          (∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (y τ))) := by abel
    rw [hlin, hsub]
  have hη_norm : ‖WithLp.toLp 2 η_diff‖ ≤ δ * (α₀ * K * (t₁ - t₀)) := by
    rw [hη_eq]
    have h1 := norm_toLp_mulVec_le (continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹ (-∫ τ in t₀..t₁, Φ₁ τ)
    have hneg : WithLp.toLp 2 (-∫ τ in t₀..t₁, Φ₁ τ) = -WithLp.toLp 2 (∫ τ in t₀..t₁, Φ₁ τ) := rfl
    rw [hneg, norm_neg] at h1
    exact h1.trans (mul_le_mul hW hΦ₁_norm (norm_nonneg _) hδ)
  let ux := steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x
  let uy := steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ y
  have hsub_eq : solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x t - solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ y t =
      ∫ τ in t₀..t, stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ (ux τ - uy τ) + diffF τ) := by
    have h1 : IntervalIntegrable
        (fun τ ↦ stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ ux τ + F τ (x τ))) volume t₀ t := by
      have hu : IntervalIntegrable (fun τ ↦ ℬ *ᵥ ux τ) volume t₀ t :=
        (ℬ.mulVecLin.toContinuousLinearMap.continuous.comp
          (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x)).intervalIntegrable t₀ t
      have hFx_t : IntervalIntegrable (fun τ ↦ F τ (x τ)) volume t₀ t :=
        hFx.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le ht₀₁]))
      exact intervalIntegrable_continuous_matrix_mulVec
        (continuous_stateTransitionMatrix_right 𝒜 t) (hu.add hFx_t)
    have h2 : IntervalIntegrable
        (fun τ ↦ stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ uy τ + F τ (y τ))) volume t₀ t := by
      have hu : IntervalIntegrable (fun τ ↦ ℬ *ᵥ uy τ) volume t₀ t :=
        (ℬ.mulVecLin.toContinuousLinearMap.continuous.comp
          (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ y)).intervalIntegrable t₀ t
      have hFy_t : IntervalIntegrable (fun τ ↦ F τ (y τ)) volume t₀ t :=
        hFy.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le ht₀₁]))
      exact intervalIntegrable_continuous_matrix_mulVec
        (continuous_stateTransitionMatrix_right 𝒜 t) (hu.add hFy_t)
    simp only [solutionMap_def, add_sub_add_left_eq_sub]
    change (∫ τ in t₀..t, stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ ux τ + F τ (x τ))) -
      (∫ τ in t₀..t, stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ uy τ + F τ (y τ))) = _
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
        ((continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x).sub
          (continuous_steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ y))).intervalIntegrable t₀ t
    have hd : IntervalIntegrable diffF volume t₀ t :=
      (hFx.sub hFy).mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le ht₀₁]))
    exact intervalIntegrable_continuous_matrix_mulVec
      (continuous_stateTransitionMatrix_right 𝒜 t) (hu.add hd)
  rw [hsub_eq]
  refine (norm_toLp_intervalIntegral_le ht.1 hsub_int).trans ?_
  have hpt : (∫ τ in t₀..t,
      ‖WithLp.toLp 2 (stateTransitionMatrix 𝒜 t τ *ᵥ (ℬ *ᵥ (ux τ - uy τ) + diffF τ))‖) ≤
      ∫ _ in t₀..t, (α₀ ^ 2 * β * γ * δ * (t₁ - t₀) + α₀) * K := by
    refine intervalIntegral.integral_mono_on ht.1 ?_ intervalIntegrable_const fun τ hτ ↦ ?_
    · exact (IntervalIntegrable.norm
        ⟨eL.integrable_comp hsub_int.1, eL.integrable_comp hsub_int.2⟩).mono_set (by rfl)
    · have hτ₁ : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
      have hu_eq : ℬ *ᵥ (ux τ - uy τ) =
          (ℬ * ℬᵀ) *ᵥ ((stateTransitionMatrix 𝒜 t₁ τ)ᵀ *ᵥ η_diff) := by
        simp only [ux, uy, η_diff, steeringControl_def, ← Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hBnorm : ‖WithLp.toLp 2 (ℬ *ᵥ (ux τ - uy τ))‖ ≤
          β * (γ * (δ * (α₀ * K * (t₁ - t₀)))) := by
        rw [hu_eq]
        refine (norm_toLp_mulVec_le (ℬ * ℬᵀ) _).trans ?_
        refine mul_le_mul hℬ ?_ (norm_nonneg _) hβ
        refine (norm_toLp_mulVec_le (stateTransitionMatrix 𝒜 t₁ τ)ᵀ η_diff).trans ?_
        exact mul_le_mul (hΦ_tr τ hτ₁) hη_norm (norm_nonneg _) hγ
      have hadd : ‖WithLp.toLp 2 (ℬ *ᵥ (ux τ - uy τ) + diffF τ)‖ ≤
          β * (γ * (δ * (α₀ * K * (t₁ - t₀)))) + K := by
        have htri : ‖WithLp.toLp 2 (ℬ *ᵥ (ux τ - uy τ) + diffF τ)‖ ≤
            ‖WithLp.toLp 2 (ℬ *ᵥ (ux τ - uy τ))‖ + ‖WithLp.toLp 2 (diffF τ)‖ :=
          norm_add_le (WithLp.toLp 2 (ℬ *ᵥ (ux τ - uy τ))) (WithLp.toLp 2 (diffF τ))
        exact htri.trans (add_le_add hBnorm (hF_diff τ hτ₁))
      have hΦt : ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀ := hΦ_unif t τ hτ.1 hτ.2 ht.2
      refine (norm_toLp_mulVec_le (stateTransitionMatrix 𝒜 t τ) _).trans ?_
      refine (mul_le_mul hΦt hadd (norm_nonneg _) hα₀).trans_eq ?_
      ring
  have hconst : (∫ _ in t₀..t, (α₀ ^ 2 * β * γ * δ * (t₁ - t₀) + α₀) * K) =
      (α₀ ^ 2 * β * γ * δ * (t₁ - t₀) * (t - t₀) + α₀ * (t - t₀)) * K := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact hpt.trans_eq hconst

private lemma norm_toLp_solutionMap_sub_le_repaired {d q : Type*} [Fintype d] [DecidableEq d]
    [Fintype q] {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ} {F : ℝ → (d → ℝ) → (d → ℝ)}
    {t₀ t₁ α α₀ β γ δ D ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α) (hα₀ : 0 ≤ α₀) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hℬ : ‖ℬ * ℬᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (x₀ x₁ : d → ℝ) {x y : ℝ → d → ℝ}
    (hFx : IntervalIntegrable (fun τ ↦ F τ (x τ)) volume t₀ t₁)
    (hFy : IntervalIntegrable (fun τ ↦ F τ (y τ)) volume t₀ t₁)
    (hF_diff : ∀ τ ∈ Icc t₀ t₁, ‖WithLp.toLp 2 (F τ (x τ) - F τ (y τ))‖ ≤ α * D ^ ρ)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖WithLp.toLp 2
        (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x t - solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ y t)‖ ≤
      repairedContractionFactor α α₀ β γ δ t₀ t₁ * D ^ ρ := by
  have hK : 0 ≤ α * D ^ ρ := mul_nonneg hα (Real.rpow_nonneg hD ρ)
  have hpt := norm_toLp_solutionMap_sub_le ht₀₁ hα₀ hβ hγ hδ hΦ_unif hℬ hΦ_tr hW
    x₀ x₁ hFx hFy hF_diff ht
  have hlen : t - t₀ ≤ t₁ - t₀ := sub_le_sub_right ht.2 t₀
  have hcoef : α₀ ^ 2 * β * γ * δ * (t₁ - t₀) * (t - t₀) + α₀ * (t - t₀) ≤
      α₀ ^ 2 * β * γ * δ * (t₁ - t₀) * (t₁ - t₀) + α₀ * (t₁ - t₀) := by
    have h1 : α₀ ^ 2 * β * γ * δ * (t₁ - t₀) * (t - t₀) ≤
        α₀ ^ 2 * β * γ * δ * (t₁ - t₀) * (t₁ - t₀) :=
      mul_le_mul_of_nonneg_left hlen (mul_nonneg (by positivity) (sub_nonneg.mpr ht₀₁))
    have h2 : α₀ * (t - t₀) ≤ α₀ * (t₁ - t₀) := mul_le_mul_of_nonneg_left hlen hα₀
    linarith
  refine hpt.trans ?_
  calc
    (α₀ ^ 2 * β * γ * δ * (t₁ - t₀) * (t - t₀) + α₀ * (t - t₀)) * (α * D ^ ρ)
        ≤ (α₀ ^ 2 * β * γ * δ * (t₁ - t₀) * (t₁ - t₀) + α₀ * (t₁ - t₀)) * (α * D ^ ρ) :=
      mul_le_mul_of_nonneg_right hcoef hK
    _ = repairedContractionFactor α α₀ β γ δ t₀ t₁ * D ^ ρ := by
      rw [repairedContractionFactor_def]
      ring

/-- Continuity of $t \mapsto F(t, x(t))$ on $[t_0, t_1]$ when $x$ is continuous on $[t_0, t_1]$
and $F$ satisfies the Hölder condition with $\rho > 0$ or $\alpha = 0$. -/
lemma continuousOn_nonlinearity_comp {d : Type*} [Fintype d]
    {F : ℝ → (d → ℝ) → (d → ℝ)} {t₀ t₁ α ρ : ℝ} (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : 0 < ρ ∨ α = 0) {x : ℝ → d → ℝ} (hx : ContinuousOn x (Icc t₀ t₁)) :
    ContinuousOn (fun t ↦ F t (x t)) (Icc t₀ t₁) :=
  (continuousOn_nonlinearity_of_holder hα hFt hF_holder hcase).comp (continuousOn_id.prodMk hx)
    fun _ ht ↦ ⟨ht, trivial⟩

private lemma continuous_solutionMapBCF_fun {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : 0 < ρ ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X : (Icc t₀ t₁) →ᵇ EuclideanSpace ℝ d) :
    Continuous fun τ : Icc t₀ t₁ ↦ WithLp.toLp 2
      (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (Set.IccExtend ht₀₁ fun s ↦ (X s).ofLp) τ.1) := by
  let X_ext : ℝ → d → ℝ := Set.IccExtend ht₀₁ fun s ↦ (X s).ofLp
  have hX_ext : Continuous X_ext :=
    Continuous.Icc_extend' ((EuclideanSpace.equiv d ℝ).continuous.comp X.continuous)
  have hF_cont := continuousOn_nonlinearity_comp hα hFt hF_holder hcase hX_ext.continuousOn
  have hsol_cont := continuousOn_solutionMap 𝒜 ℬ F ht₀₁ x₀ x₁
    (hF_cont.intervalIntegrable_of_Icc ht₀₁)
  exact (EuclideanSpace.equiv d ℝ).symm.continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp hsol_cont)

/-- Induced solution map $\mathcal{K}$ acting on bounded continuous curves
$C([t_0, t_1], \mathbb{R}^d_{\ell^2})$ (`(Icc t₀ t₁) →ᵇ EuclideanSpace ℝ d`). -/
noncomputable def solutionMapBCF {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : 0 < ρ ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X : (Icc t₀ t₁) →ᵇ EuclideanSpace ℝ d) : (Icc t₀ t₁) →ᵇ EuclideanSpace ℝ d :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun τ : Icc t₀ t₁ ↦ WithLp.toLp 2
      (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (Set.IccExtend ht₀₁ fun s ↦ (X s).ofLp) τ.1),
      continuous_solutionMapBCF_fun 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X⟩

/-- Pointwise evaluation of `solutionMapBCF`. -/
@[simp]
lemma solutionMapBCF_apply {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    {t₀ t₁ α ρ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hα : 0 ≤ α)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hcase : 0 < ρ ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X : (Icc t₀ t₁) →ᵇ EuclideanSpace ℝ d) (τ : Icc t₀ t₁) :
    solutionMapBCF 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X τ =
      WithLp.toLp 2
        (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ (Set.IccExtend ht₀₁ fun s ↦ (X s).ofLp) τ.1) := by
  rfl

/-- Uniform contraction inequality for `solutionMapBCF` on $C([t_0, t_1], \mathbb{R}^d_{\ell^2})$
with repaired factor `repairedContractionFactor α α₀ β γ δ t₀ t₁`. -/
theorem dist_solutionMapBCF_le {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]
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
    (hcase : 0 < ρ ∨ α = 0) (x₀ x₁ : d → ℝ)
    (X Y : (Icc t₀ t₁) →ᵇ EuclideanSpace ℝ d) :
    dist (solutionMapBCF 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ X)
        (solutionMapBCF 𝒜 ℬ F ht₀₁ hα hFt hF_holder hcase x₀ x₁ Y) ≤
      repairedContractionFactor α α₀ β γ δ t₀ t₁ * (dist X Y) ^ ρ := by
  have hM_nn : 0 ≤ repairedContractionFactor α α₀ β γ δ t₀ t₁ :=
    repairedContractionFactor_nonneg hα hα₀ hβ hγ hδ ht₀₁
  refine (BoundedContinuousFunction.dist_le
    (mul_nonneg hM_nn (Real.rpow_nonneg dist_nonneg _))).mpr fun τ ↦ ?_
  let X_ext : ℝ → d → ℝ := Set.IccExtend ht₀₁ fun s ↦ (X s).ofLp
  let Y_ext : ℝ → d → ℝ := Set.IccExtend ht₀₁ fun s ↦ (Y s).ofLp
  have hX_cont : Continuous X_ext :=
    Continuous.Icc_extend' ((EuclideanSpace.equiv d ℝ).continuous.comp X.continuous)
  have hY_cont : Continuous Y_ext :=
    Continuous.Icc_extend' ((EuclideanSpace.equiv d ℝ).continuous.comp Y.continuous)
  have hFx : IntervalIntegrable (fun s ↦ F s (X_ext s)) volume t₀ t₁ :=
    (continuousOn_nonlinearity_comp hα hFt hF_holder hcase
      hX_cont.continuousOn).intervalIntegrable_of_Icc ht₀₁
  have hFy : IntervalIntegrable (fun s ↦ F s (Y_ext s)) volume t₀ t₁ :=
    (continuousOn_nonlinearity_comp hα hFt hF_holder hcase
      hY_cont.continuousOn).intervalIntegrable_of_Icc ht₀₁
  have hF_diff : ∀ s ∈ Icc t₀ t₁, ‖WithLp.toLp 2 (F s (X_ext s) - F s (Y_ext s))‖ ≤
      α * (dist X Y) ^ ρ := by
    intro s hs
    have hhold := hF_holder s hs (X_ext s) (Y_ext s)
    rcases hcase with hρ_pos | rfl
    · refine hhold.trans (mul_le_mul_of_nonneg_left ?_ hα)
      have hX_s : X_ext s = (X ⟨s, hs⟩).ofLp :=
        Set.IccExtend_of_mem (h := ht₀₁) (fun r : Icc t₀ t₁ ↦ (X r).ofLp) hs
      have hY_s : Y_ext s = (Y ⟨s, hs⟩).ofLp :=
        Set.IccExtend_of_mem (h := ht₀₁) (fun r : Icc t₀ t₁ ↦ (Y r).ofLp) hs
      have hnorm : ‖WithLp.toLp 2 (X_ext s - Y_ext s)‖ = dist (X ⟨s, hs⟩) (Y ⟨s, hs⟩) := by
        rw [hX_s, hY_s, dist_eq_norm]
        rfl
      rw [hnorm]
      have hle : dist (X ⟨s, hs⟩) (Y ⟨s, hs⟩) ≤ dist X Y :=
        BoundedContinuousFunction.dist_coe_le_dist (f := X) (g := Y) ⟨s, hs⟩
      exact Real.rpow_le_rpow dist_nonneg hle hρ_pos.le
    · simpa using hhold
  have hrep := norm_toLp_solutionMap_sub_le_repaired ht₀₁ hα hα₀ hβ hγ hδ dist_nonneg hΦ_unif hℬ
    hΦ_tr hW x₀ x₁ hFx hFy hF_diff τ.2
  rw [solutionMapBCF_apply, solutionMapBCF_apply, dist_eq_norm]
  change ‖WithLp.toLp 2
      (solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ X_ext τ.1 - solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ Y_ext τ.1)‖ ≤ _
  exact hrep

end UniformContraction

end Papers.arxiv_2412_12135

end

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

public import Papers.arxiv_2412_12135.SolutionOperator

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Main Controllability Theorems (`arXiv:2412.12135v1`)

Theorem 2.1 and its specializations for the nonlinearly perturbed heterogeneous
networked control system Eq. (2) / Eq. (1) in Thomas--Ajayakumar--George
(`arXiv:2412.12135v1`):

1. **Repaired compact Theorem 2.1 (`isCompactControllable_of_repaired_boydWong`)**: under
   Kalman controllability of $(\mathcal{A}, \mathcal{B})$ on $[t_0, t_1]$ ($t_0 < t_1$),
   partial continuity in $t$ and Euclidean $\rho$-Hölder continuity of $F(t, x)$ in $x$,
   uniform operator-norm bounds $\alpha_0, \beta, \gamma, \delta$, and the Boyd--Wong condition
   `repairedContractionFactor α α₀ β γ δ t₀ t₁ * t^ρ < t` for all $t > 0$, Eq. (2)
   is controllable on $[t_0, t_1]$.
2. **Short-horizon specialization (`isCompactControllable_of_boydWong_le_one`)**: when
   $t_1 - t_0 \le 1$, the paper's `paperContractionFactor` suffices.
3. **Node-wise transfers and Lipschitz corollary**: `isNodewiseControllable_of_repaired_boydWong`,
   `isNodewiseControllable_of_boydWong_le_one`, and `isNodewiseControllable_of_nodewise_lipschitz`.

## Main declarations

* `isCompactControllable_of_repaired_boydWong`, `isCompactControllable_of_boydWong_le_one`:
  compact networked controllability theorems.
* `isNodewiseControllable_of_repaired_boydWong`, `isNodewiseControllable_of_boydWong_le_one`,
  `isNodewiseControllable_of_nodewise_lipschitz`: node-wise controllability theorems.

## Source correspondence

* `main.tex` (`arXiv:2412.12135v1`):
  - Section 2, Theorem 2.1 (lines 83--110): `isCompactControllable_of_repaired_boydWong`,
    `isCompactControllable_of_boydWong_le_one`, `isNodewiseControllable_of_repaired_boydWong`,
    `isNodewiseControllable_of_boydWong_le_one`, `isNodewiseControllable_of_nodewise_lipschitz`.
-/

public section

namespace Papers.arxiv_2412_12135

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction Matrix Matrix.Norms.L2Operator

/-! ### Main controllability theorems -/

section TheoremOne

/-- Controllability of the compact nonlinear system $\dot{X} = \mathcal{A} X + \mathcal{B} U +
F(t, X)$ on $[t_0, t_1]$ ($t_0 < t_1$) under Kalman controllability of $(\mathcal{A}, \mathcal{B})$,
partial continuity in $t$ and Euclidean $\rho$-Hölder continuity of $F(t, x)$ in $x$, uniform
operator-norm bounds $\alpha_0, \beta, \gamma, \delta$, and the Boyd--Wong condition
$M_{\mathrm{rep}} t^\rho < t$ for all $t > 0$. -/
theorem isCompactControllable_of_repaired_boydWong {d q : Type*} [Fintype d] [DecidableEq d]
    [Fintype q] {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ} {F : ℝ → (d → ℝ) → (d → ℝ)}
    {t₀ t₁ α α₀ β γ δ ρ : ℝ} (ht : t₀ < t₁) (hctrl : Matrix.IsControllable 𝒜 ℬ)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hℬ : ‖ℬ * ℬᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hM : ∀ t : ℝ, 0 < t → repairedContractionFactor α α₀ β γ δ t₀ t₁ * t ^ ρ < t) :
    IsCompactControllable 𝒜 ℬ F t₀ t₁ := by
  rw [isCompactControllable_iff]
  by_cases hd : IsEmpty d
  · intro x₀ x₁
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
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
    have hM_nn : 0 ≤ repairedContractionFactor α α₀ β γ δ t₀ t₁ :=
      repairedContractionFactor_nonneg hα hα₀ hβ hγ hδ ht.le
    have hcase : 0 < ρ ∨ α = 0 := by
      rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
      · right
        have hterm1 : 0 ≤ α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) ^ 2 := by
          have : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht.le
          positivity
        have hterm2 : 0 ≤ α * α₀ * (t₁ - t₀) :=
          mul_nonneg (mul_nonneg hα hα₀) (sub_nonneg.mpr ht.le)
        have hdef := hM0.symm
        rw [repairedContractionFactor_def] at hdef
        have hzero : α * α₀ * (t₁ - t₀) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with hαα₀ | hlen
        · rcases mul_eq_zero.mp hαα₀ with rfl | rfl
          · rfl
          · linarith
        · linarith [sub_pos.mpr ht]
      · left
        have hrig := eq_one_and_lt_one_of_forall_mul_rpow_lt hMpos hM
        rw [hrig.1]
        exact zero_lt_one
    have hφ : IsBoydWongGauge (fun t : ℝ ↦ repairedContractionFactor α α₀ β γ δ t₀ t₁ * t ^ ρ) :=
      isBoydWongGauge_mul_rpow _ ρ hM
    have hW_unit : IsUnit (continuousTimeGramian 𝒜 ℬ t₀ t₁) :=
      isUnit_continuousTimeGramian_of_isControllable hctrl ht
    intro x₀ x₁
    let K := solutionMapBCF 𝒜 ℬ F ht.le hα hFt hF_holder hcase x₀ x₁
    have hcontr : ∀ X Y : (Icc t₀ t₁) →ᵇ EuclideanSpace ℝ d,
        dist (K X) (K Y) ≤ repairedContractionFactor α α₀ β γ δ t₀ t₁ * (dist X Y) ^ ρ :=
      fun X Y ↦ dist_solutionMapBCF_le ht.le hα hα₀ hβ hγ hδ hΦ_unif hℬ hΦ_tr hW hFt
        hF_holder hcase x₀ x₁ X Y
    let X_bcf := boydWongFixedPoint K hφ hcontr
    have hX_bcf_fp : K X_bcf = X_bcf := boydWongFixedPoint_isFixedPt K hφ hcontr
    let X : ℝ → d → ℝ := Set.IccExtend ht.le fun s ↦ (X_bcf s).ofLp
    have hX_cont : Continuous X :=
      Continuous.Icc_extend' ((EuclideanSpace.equiv d ℝ).continuous.comp X_bcf.continuous)
    have hF_cont : ContinuousOn (fun τ ↦ F τ (X τ)) (Icc t₀ t₁) :=
      continuousOn_nonlinearity_comp hα hFt hF_holder hcase hX_cont.continuousOn
    have hF_int : IntervalIntegrable (fun τ ↦ F τ (X τ)) volume t₀ t₁ :=
      hF_cont.intervalIntegrable_of_Icc ht.le
    have hfp : ∀ t ∈ Icc t₀ t₁, solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ X t = X t := by
      intro t ht_mem
      have hev := congrFun (congrArg DFunLike.coe hX_bcf_fp) ⟨t, ht_mem⟩
      have hX_t : X t = (X_bcf ⟨t, ht_mem⟩).ofLp :=
        Set.IccExtend_of_mem (h := ht.le) (fun s : Icc t₀ t₁ ↦ (X_bcf s).ofLp) ht_mem
      have hev' := congrArg WithLp.ofLp hev
      simpa only [K, solutionMapBCF_apply, WithLp.ofLp_toLp, ← hX_t] using hev'
    refine ⟨X, steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ X,
      isCompactClassicalSolution_of_solutionMap_eq 𝒜 ℬ F ht.le x₀ x₁ hF_cont hfp, ?_, ?_⟩
    · rw [← hfp t₀ (left_mem_Icc.mpr ht.le), solutionMap_apply_left]
    · rw [← hfp t₁ (right_mem_Icc.mpr ht.le), solutionMap_apply_right 𝒜 ℬ F hW_unit x₀ x₁ hF_int]

/-- When $t_1 - t_0 \le 1$, the horizon-corrected contraction constant is bounded by
`paperContractionFactor`, so $M t^\rho < t$ for all $t > 0$ suffices for compact
controllability. -/
theorem isCompactControllable_of_boydWong_le_one {d q : Type*} [Fintype d] [DecidableEq d]
    [Fintype q] {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ} {F : ℝ → (d → ℝ) → (d → ℝ)}
    {t₀ t₁ α α₀ β γ δ ρ : ℝ} (ht : t₀ < t₁) (ht1 : t₁ - t₀ ≤ 1)
    (hctrl : Matrix.IsControllable 𝒜 ℬ)
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀)
    (hℬ : ‖ℬ * ℬᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹‖ ≤ δ)
    (hFt : ∀ x : d → ℝ, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ x y : d → ℝ,
      ‖WithLp.toLp 2 (F t x - F t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖ ^ ρ)
    (hM : ∀ t : ℝ, 0 < t → paperContractionFactor α α₀ β γ δ t₀ t₁ * t ^ ρ < t) :
    IsCompactControllable 𝒜 ℬ F t₀ t₁ := by
  by_cases hd : IsEmpty d
  · rw [isCompactControllable_iff]
    intro x₀ x₁
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [isCompactClassicalSolution_iff]
    refine ⟨ht.le, continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩
    have hzero : ((𝒜 *ᵥ fun _ ↦ (0 : ℝ)) + ℬ *ᵥ fun _ ↦ (0 : ℝ)) + F t (fun _ ↦ 0) = 0 :=
      Subsingleton.elim _ _
    rw [hzero]
    exact hasDerivAt_const t (0 : d → ℝ)
  · have hnd : Nonempty d := not_isEmpty_iff.mp hd
    obtain ⟨hα, hα₀, hβ, hγ, hδ⟩ := nonneg_params_of_bounds ht.le hΦ_unif hℬ hΦ_tr hW hF_holder
    refine isCompactControllable_of_repaired_boydWong ht hctrl hΦ_unif hℬ hΦ_tr hW
      hFt hF_holder fun t ht_pos ↦ ?_
    have hle := repairedContractionFactor_le_paperContractionFactor hα hα₀ hβ hγ hδ ht.le ht1
    have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht_pos.le ρ)
    exact hmul.trans_lt (hM t ht_pos)

/-- Controllability of the coupled node-wise heterogeneous nonlinear networked system on
$[t_0, t_1]$ ($t_0 < t_1$) under Kalman controllability of the aggregated pair, partial
continuity in $t$, Euclidean $\rho$-Hölder continuity of the aggregated nonlinearity, uniform
operator bounds, and $M_{\mathrm{rep}} t^\rho < t$ for all $t > 0$. -/
theorem isNodewiseControllable_of_repaired_boydWong {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {p : ι → Type*} [∀ i, Fintype (p i)] {m : Type*} [Fintype m]
    {A : ∀ i, Matrix (n i) (n i) ℝ} {B : ∀ i, Matrix (n i) (p i) ℝ}
    {C : ∀ i, Matrix m (n i) ℝ} {H : ∀ i, Matrix (n i) m ℝ} {β_net : ι → ι → ℝ}
    {δ_ctrl : ι → ℝ} {f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)}
    {t₀ t₁ α α₀ β γ δ ρ : ℝ} (ht : t₀ < t₁)
    (hctrl : Matrix.IsControllable (aggregatedStateMatrix A C H β_net)
      (aggregatedInputMatrix B δ_ctrl))
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ →
      ‖stateTransitionMatrix (aggregatedStateMatrix A C H β_net) t τ‖ ≤ α₀)
    (hℬ : ‖aggregatedInputMatrix B δ_ctrl * (aggregatedInputMatrix B δ_ctrl)ᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁,
      ‖(stateTransitionMatrix (aggregatedStateMatrix A C H β_net) t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian (aggregatedStateMatrix A C H β_net)
      (aggregatedInputMatrix B δ_ctrl) t₀ t₁)⁻¹‖ ≤ δ)
    (hft : ∀ i (x : n i → ℝ), ContinuousOn (fun t ↦ f i t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ X Y : (Σ i, n i) → ℝ,
      ‖WithLp.toLp 2 (aggregatedNonlinearity f t X - aggregatedNonlinearity f t Y)‖ ≤
        α * ‖WithLp.toLp 2 (X - Y)‖ ^ ρ)
    (hM : ∀ t : ℝ, 0 < t → repairedContractionFactor α α₀ β γ δ t₀ t₁ * t ^ ρ < t) :
    IsNodewiseControllable A B C H β_net δ_ctrl f t₀ t₁ := by
  rw [isNodewiseControllable_iff_isCompactControllable]
  have hFt : ∀ X : (Σ i, n i) → ℝ,
      ContinuousOn (fun t ↦ aggregatedNonlinearity f t X) (Icc t₀ t₁) := by
    intro X
    rw [continuousOn_pi]
    rintro ⟨i, a⟩
    have heq : (fun t ↦ aggregatedNonlinearity f t X ⟨i, a⟩) =
        fun t ↦ f i t (nodeSlice X i) a := by
      ext t
      simp [aggregatedNonlinearity_def]
    rw [heq]
    exact (continuous_apply a).comp_continuousOn (hft i (nodeSlice X i))
  exact isCompactControllable_of_repaired_boydWong ht hctrl hΦ_unif hℬ hΦ_tr hW
    hFt hF_holder hM

/-- Short-horizon ($t_1 - t_0 \le 1$) node-wise nonlinear networked controllability under the
un-repaired contraction factor `paperContractionFactor`. -/
theorem isNodewiseControllable_of_boydWong_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {p : ι → Type*} [∀ i, Fintype (p i)] {m : Type*} [Fintype m]
    {A : ∀ i, Matrix (n i) (n i) ℝ} {B : ∀ i, Matrix (n i) (p i) ℝ}
    {C : ∀ i, Matrix m (n i) ℝ} {H : ∀ i, Matrix (n i) m ℝ} {β_net : ι → ι → ℝ}
    {δ_ctrl : ι → ℝ} {f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)}
    {t₀ t₁ α α₀ β γ δ ρ : ℝ} (ht : t₀ < t₁) (ht1 : t₁ - t₀ ≤ 1)
    (hctrl : Matrix.IsControllable (aggregatedStateMatrix A C H β_net)
      (aggregatedInputMatrix B δ_ctrl))
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ →
      ‖stateTransitionMatrix (aggregatedStateMatrix A C H β_net) t τ‖ ≤ α₀)
    (hℬ : ‖aggregatedInputMatrix B δ_ctrl * (aggregatedInputMatrix B δ_ctrl)ᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁,
      ‖(stateTransitionMatrix (aggregatedStateMatrix A C H β_net) t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian (aggregatedStateMatrix A C H β_net)
      (aggregatedInputMatrix B δ_ctrl) t₀ t₁)⁻¹‖ ≤ δ)
    (hft : ∀ i (x : n i → ℝ), ContinuousOn (fun t ↦ f i t x) (Icc t₀ t₁))
    (hF_holder : ∀ t ∈ Icc t₀ t₁, ∀ X Y : (Σ i, n i) → ℝ,
      ‖WithLp.toLp 2 (aggregatedNonlinearity f t X - aggregatedNonlinearity f t Y)‖ ≤
        α * ‖WithLp.toLp 2 (X - Y)‖ ^ ρ)
    (hM : ∀ t : ℝ, 0 < t → paperContractionFactor α α₀ β γ δ t₀ t₁ * t ^ ρ < t) :
    IsNodewiseControllable A B C H β_net δ_ctrl f t₀ t₁ := by
  by_cases hd : IsEmpty (Σ i, n i)
  · rw [isNodewiseControllable_iff_isCompactControllable, isCompactControllable_iff]
    intro x₀ x₁
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [isCompactClassicalSolution_iff]
    refine ⟨ht.le, continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩
    have hzero : ((aggregatedStateMatrix A C H β_net *ᵥ fun _ ↦ (0 : ℝ)) +
        aggregatedInputMatrix B δ_ctrl *ᵥ fun _ ↦ (0 : ℝ)) +
        aggregatedNonlinearity f t (fun _ ↦ 0) = 0 := Subsingleton.elim _ _
    rw [hzero]
    exact hasDerivAt_const t (0 : (Σ i, n i) → ℝ)
  · have hnd : Nonempty (Σ i, n i) := not_isEmpty_iff.mp hd
    obtain ⟨hα, hα₀, hβ, hγ, hδ⟩ := nonneg_params_of_bounds ht.le hΦ_unif hℬ hΦ_tr hW hF_holder
    refine isNodewiseControllable_of_repaired_boydWong ht hctrl hΦ_unif hℬ hΦ_tr hW
      hft hF_holder fun t ht_pos ↦ ?_
    have hle := repairedContractionFactor_le_paperContractionFactor hα hα₀ hβ hγ hδ ht.le ht1
    have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht_pos.le ρ)
    exact hmul.trans_lt (hM t ht_pos)

/-- Node-wise Euclidean Lipschitz corollary ($\rho = 1$): if each node perturbation $f_i(t, \cdot)$
is $\alpha$-Lipschitz in the node Euclidean norm and $M_{\mathrm{rep}} < 1$, then the coupled
node-wise networked system is controllable on $[t_0, t_1]$. -/
theorem isNodewiseControllable_of_nodewise_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {p : ι → Type*} [∀ i, Fintype (p i)] {m : Type*} [Fintype m]
    {A : ∀ i, Matrix (n i) (n i) ℝ} {B : ∀ i, Matrix (n i) (p i) ℝ}
    {C : ∀ i, Matrix m (n i) ℝ} {H : ∀ i, Matrix (n i) m ℝ} {β_net : ι → ι → ℝ}
    {δ_ctrl : ι → ℝ} {f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)}
    {t₀ t₁ α α₀ β γ δ : ℝ} (ht : t₀ < t₁)
    (hctrl : Matrix.IsControllable (aggregatedStateMatrix A C H β_net)
      (aggregatedInputMatrix B δ_ctrl))
    (hΦ_unif : ∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ →
      ‖stateTransitionMatrix (aggregatedStateMatrix A C H β_net) t τ‖ ≤ α₀)
    (hℬ : ‖aggregatedInputMatrix B δ_ctrl * (aggregatedInputMatrix B δ_ctrl)ᵀ‖ ≤ β)
    (hΦ_tr : ∀ τ ∈ Icc t₀ t₁,
      ‖(stateTransitionMatrix (aggregatedStateMatrix A C H β_net) t₁ τ)ᵀ‖ ≤ γ)
    (hW : ‖(continuousTimeGramian (aggregatedStateMatrix A C H β_net)
      (aggregatedInputMatrix B δ_ctrl) t₀ t₁)⁻¹‖ ≤ δ)
    (hft : ∀ i (x : n i → ℝ), ContinuousOn (fun t ↦ f i t x) (Icc t₀ t₁))
    (hf_lip : ∀ i, ∀ t ∈ Icc t₀ t₁, ∀ x y : n i → ℝ,
      ‖WithLp.toLp 2 (f i t x - f i t y)‖ ≤ α * ‖WithLp.toLp 2 (x - y)‖)
    (hM : repairedContractionFactor α α₀ β γ δ t₀ t₁ < 1) :
    IsNodewiseControllable A B C H β_net δ_ctrl f t₀ t₁ := by
  by_cases hd : IsEmpty (Σ i, n i)
  · rw [isNodewiseControllable_iff_isCompactControllable, isCompactControllable_iff]
    intro x₀ x₁
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [isCompactClassicalSolution_iff]
    refine ⟨ht.le, continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩
    have hzero : ((aggregatedStateMatrix A C H β_net *ᵥ fun _ ↦ (0 : ℝ)) +
        aggregatedInputMatrix B δ_ctrl *ᵥ fun _ ↦ (0 : ℝ)) +
        aggregatedNonlinearity f t (fun _ ↦ 0) = 0 := Subsingleton.elim _ _
    rw [hzero]
    exact hasDerivAt_const t (0 : (Σ i, n i) → ℝ)
  · have hnd : Nonempty (Σ i, n i) := not_isEmpty_iff.mp hd
    obtain ⟨⟨i₀, a₀⟩⟩ := hnd
    have hα : 0 ≤ α := by
      let x₀ : n i₀ → ℝ := (EuclideanSpace.single a₀ (1 : ℝ)).ofLp
      have hunit : ‖WithLp.toLp 2 (x₀ - (0 : n i₀ → ℝ))‖ = 1 := by simp [x₀]
      have h0 := hf_lip i₀ t₀ (left_mem_Icc.mpr ht.le) x₀ 0
      rw [hunit, mul_one] at h0
      exact (norm_nonneg _).trans h0
    refine isNodewiseControllable_of_repaired_boydWong (α := α) (ρ := 1) ht hctrl
      hΦ_unif hℬ hΦ_tr hW hft ?_ fun t ht_pos ↦ ?_
    · intro t ht_mem X Y
      rw [Real.rpow_one]
      have hsq : ‖WithLp.toLp 2 (aggregatedNonlinearity f t X - aggregatedNonlinearity f t Y)‖ ^ 2 ≤
          (α * ‖WithLp.toLp 2 (X - Y)‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
        have hL : (∑ p : Σ i, n i,
            (WithLp.toLp 2 (aggregatedNonlinearity f t X - aggregatedNonlinearity f t Y) p) ^ 2) =
            ∑ i : ι, ‖WithLp.toLp 2 (f i t (nodeSlice X i) - f i t (nodeSlice Y i))‖ ^ 2 := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [aggregatedNonlinearity_def]
        have hR : α ^ 2 * ∑ p : Σ i, n i, (WithLp.toLp 2 (X - Y) p) ^ 2 =
            ∑ i : ι, (α * ‖WithLp.toLp 2 (nodeSlice X i - nodeSlice Y i)‖) ^ 2 := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_pow, EuclideanSpace.real_norm_sq_eq]
          refine congrArg (α ^ 2 * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
          simp
        rw [hL, hR]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := hf_lip i t ht_mem (nodeSlice X i) (nodeSlice Y i)
        exact sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2
          (f i t (nodeSlice X i) - f i t (nodeSlice Y i)))]) hi
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hα (norm_nonneg _))).2
    · rw [Real.rpow_one]
      exact mul_lt_of_lt_one_left ht_pos hM

end TheoremOne

end Papers.arxiv_2412_12135

end

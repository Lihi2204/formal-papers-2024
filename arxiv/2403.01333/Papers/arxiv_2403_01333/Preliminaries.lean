module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishav Das, Eliot Nychka, Raktim
   Bhattacharya, "Quantifying Maximum Actuator Degradation for a Given $H_2/H_{\infty}$
   Performance with Full-State Feedback Control", arXiv:2403.01333 (v1),
   https://arxiv.org/abs/2403.01333. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01333.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Preliminaries: Faulty Actuator Filter and Closed-Loop State-Space Dynamics

This module formalizes the structural properties and proofs from Section II (`preliminaries.tex`)
and the normalized state-space realization in Section III (`technical_results.tex`) of
`arXiv:2403.01333v1`, building on the core definitions in `Papers.«arxiv-2403.01333».Defs`:

1. **Faulty actuator filter transfer properties and total-fault invariance**: DC gain
   $F(0) = \gamma_u$, pole-gain form, $-3\text{ dB}$ cutoff modulus $|F(i\omega_c)|^2 = \gamma_u^2 /
   2$,
   diagonal multi-input state-space transfer matrix (`multiInputFilterTransfer_eq_diagonal`), and
   constant filter state under $\omega_{c,i} = 0$ (`filterVectorField_eq_zero_of_cutoff_zero`,
   `isFilterTrajectory_const_of_cutoff_zero`).
2. **Gain recovery and time-domain ODE equivalence**: two-sided inversion between
   $\boldsymbol{V} = \mathrm{diag}(\boldsymbol{\omega}_c)\boldsymbol{K}$ and
   $\boldsymbol{K} = \mathrm{diag}(\boldsymbol{\omega}_c)^{-1}\boldsymbol{V}$
   (`recoverGainMatrix_auxGainMatrix`, `auxGainMatrix_recoverGainMatrix`) and equivalence between
   coupled plant-filter ODEs and the augmented closed-loop state-space realization
   (`isClosedLoopTrajectory_iff`).
3. **Normalized transfer matrix, structured Lyapunov properties, and Remark 2 necessity**:
   normalized exogenous signal substitution (`isClosedLoopTrajectory_weighted_iff`), factorization
   of `weightedClosedLoopB` and `closedLoopTransferMatrix`, positive (semi)definiteness and
   inversion of `structuredLyapunov`, the linearization identity
   $\boldsymbol{M}_{11}^{\mathrm{T}}\boldsymbol{X} + \boldsymbol{X}\boldsymbol{M}_{11}
   = \boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}}$, and structural necessity of open-loop Lyapunov
   and Hurwitz stability (`openLoop_lyapunov_negSemidef_of_linearizedLyapunovProd`,
   `openLoop_isHurwitzStable_of_posDef_linearizedLyapunovProd`,
   `not_posDef_neg_linearizedLyapunovProd_of_not_isHurwitzStable`).

## Main declarations

- `Papers.«arxiv-2403.01333».scalarFaultFilterTransfer_zero`
- `Papers.«arxiv-2403.01333».scalarFaultFilterTransfer_eq_mul_div`
- `Papers.«arxiv-2403.01333».normSq_scalarFaultFilterTransfer_cutoff`
- `Papers.«arxiv-2403.01333».multiInputFilterTransfer_eq_diagonal`
- `Papers.«arxiv-2403.01333».filterVectorField_eq_zero_of_cutoff_zero`
- `Papers.«arxiv-2403.01333».isFilterTrajectory_const_of_cutoff_zero`
- `Papers.«arxiv-2403.01333».recoverGainMatrix_auxGainMatrix`
- `Papers.«arxiv-2403.01333».auxGainMatrix_recoverGainMatrix`
- `Papers.«arxiv-2403.01333».isClosedLoopTrajectory_iff`
- `Papers.«arxiv-2403.01333».isClosedLoopTrajectory_weighted_iff`
- `Papers.«arxiv-2403.01333».weightedClosedLoopB_eq_mul_fromBlocks`
- `Papers.«arxiv-2403.01333».closedLoopTransferMatrix_eq`
- `Papers.«arxiv-2403.01333».closedLoopTransferMatrix_eq_unweighted_mul`
- `Papers.«arxiv-2403.01333».isSymm_structuredLyapunov`
- `Papers.«arxiv-2403.01333».posSemidef_structuredLyapunov_iff`
- `Papers.«arxiv-2403.01333».posDef_structuredLyapunov_iff`
- `Papers.«arxiv-2403.01333».inv_structuredLyapunov_of_isUnit`
- `Papers.«arxiv-2403.01333».structuredLyapunov_mul_closedLoopA`
- `Papers.«arxiv-2403.01333».closedLoopA_transpose_mul_structuredLyapunov_add`
- `Papers.«arxiv-2403.01333».linearizedLyapunovProd_add_transpose`
- `Papers.«arxiv-2403.01333».structuredLyapunov_mul_weightedClosedLoopB`
- `Papers.«arxiv-2403.01333».openLoop_lyapunov_negSemidef_of_linearizedLyapunovProd`
- `Papers.«arxiv-2403.01333».openLoop_isHurwitzStable_of_posDef_linearizedLyapunovProd`
- `Papers.«arxiv-2403.01333».not_posDef_neg_linearizedLyapunovProd_of_not_isHurwitzStable`

## Source correspondence

- `preliminaries.tex`, Fig. `\label{fig:faultModel}` and Eq. `\label{eqn:filter_dynamics}`:
  `scalarFaultFilterTransfer_zero`, `scalarFaultFilterTransfer_eq_mul_div`,
  `normSq_scalarFaultFilterTransfer_cutoff`, `multiInputFilterTransfer_eq_diagonal`,
  `filterVectorField_eq_zero_of_cutoff_zero`, `isFilterTrajectory_const_of_cutoff_zero`.
- `preliminaries.tex`, Fig. `\label{fig:faultyCLP}`, Eq. `\label{eqn:system_dynamics}`, and
  Remark 2: `inv_diagonal_of_ne_zero`, `recoverGainMatrix_apply`,
  `recoverGainMatrix_auxGainMatrix`, `auxGainMatrix_recoverGainMatrix`,
  `closedLoopC_mulVec_sumElim`, `closedLoop_mulVec_sumElim`, `isClosedLoopTrajectory_iff`,
  `openLoop_lyapunov_negSemidef_of_linearizedLyapunovProd`,
  `openLoop_isHurwitzStable_of_posDef_linearizedLyapunovProd`,
  `not_posDef_neg_linearizedLyapunovProd_of_not_isHurwitzStable`.
- `technical_results.tex`, Eqs. `\label{eqn:tf}` and `\label{eqn:Xdef}`:
  `isClosedLoopTrajectory_weighted_iff`, `weightedClosedLoopB_eq_mul_fromBlocks`,
  `closedLoopTransferMatrix_eq`, `closedLoopTransferMatrix_eq_unweighted_mul`,
  `isSymm_structuredLyapunov`, `posSemidef_structuredLyapunov_iff`,
  `posDef_structuredLyapunov_iff`, `inv_structuredLyapunov_of_isUnit`,
  `structuredLyapunov_mul_closedLoopA`, `closedLoopA_transpose_mul_structuredLyapunov_add`,
  `linearizedLyapunovProd_add_transpose`, `structuredLyapunov_mul_weightedClosedLoopB`.
-/

public section

namespace Papers.arxiv_2403_01333

open Matrix
open scoped MatrixOrder

/-! ### 1. Faulty Actuator Filter Transfer Properties -/

section FaultFilter

/-- For nonzero cutoff frequency $\omega_c \neq 0$ and $s + \omega_c \neq 0$, the fault filter
transfer function can be written in pole-gain form $F(s) = \frac{\gamma_u \omega_c}{s +
\omega_c}$. -/
theorem scalarFaultFilterTransfer_eq_mul_div (γ_u : ℝ) {ω_c : ℝ} (hω : ω_c ≠ 0) (s : ℂ)
    (hs : s + (ω_c : ℂ) ≠ 0) :
    scalarFaultFilterTransfer γ_u ω_c s = ((γ_u : ℂ) * (ω_c : ℂ)) / (s + (ω_c : ℂ)) := by
  have hωC : (ω_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [scalarFaultFilterTransfer_def, eq_div_iff hs, div_add_one hωC, div_div_eq_mul_div,
    div_mul_cancel₀ _ hs]

/-- At $s = 0$, the fault filter transfer function with $\omega_c \neq 0$ evaluates to its DC gain
$\gamma_u$. -/
@[simp, grind =]
theorem scalarFaultFilterTransfer_zero (γ_u : ℝ) {ω_c : ℝ} (hω : ω_c ≠ 0) :
    scalarFaultFilterTransfer γ_u ω_c 0 = (γ_u : ℂ) := by
  have hωC : (ω_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [scalarFaultFilterTransfer_eq_mul_div γ_u hω 0 (by simpa using hωC), zero_add,
    mul_div_cancel_right₀ _ hωC]

/-- At the imaginary cutoff frequency $s = i \omega_c$ with $\omega_c \neq 0$, the squared complex
modulus $|F(i\omega_c)|^2$ equals half the squared DC gain, $\gamma_u^2 / 2$ (the $-3\text{ dB}$
half-power cutoff property). -/
theorem normSq_scalarFaultFilterTransfer_cutoff (γ_u : ℝ) {ω_c : ℝ} (hω : ω_c ≠ 0) :
    Complex.normSq (scalarFaultFilterTransfer γ_u ω_c (Complex.I * (ω_c : ℂ))) =
      γ_u ^ 2 / 2 := by
  have hωC : (ω_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hdiv : Complex.I * (ω_c : ℂ) / (ω_c : ℂ) = Complex.I := mul_div_cancel_right₀ _ hωC
  have hnorm : Complex.normSq (Complex.I + 1) = 2 := by
    have hI : Complex.I + 1 = (1 : ℝ) + (1 : ℝ) * Complex.I := by
      push_cast
      ring
    rw [hI, Complex.normSq_add_mul_I]
    norm_num
  rw [scalarFaultFilterTransfer_def, hdiv, map_div₀, Complex.normSq_ofReal, hnorm, sq]

variable {n_u : Type*} [Fintype n_u] [DecidableEq n_u]

/-- The multi-input state-space transfer matrix `Matrix.transferMatrix (-diagonal ω_c)
(diagonal ω_c) 1 0 s` of Eq. (1) (`\label{eqn:filter_dynamics}`) from $\boldsymbol{u}$ to
$\boldsymbol{x}_F$ is diagonal with entries $F_i(s) = \frac{1}{s / \omega_{c,i} + 1}$. -/
theorem multiInputFilterTransfer_eq_diagonal (ω_c : n_u → ℝ) {s : ℂ}
    (hω : ∀ i, ω_c i ≠ 0) (hs : ∀ i, s + (ω_c i : ℂ) ≠ 0) :
    Matrix.transferMatrix (-diagonal ω_c) (diagonal ω_c) 1 0 s =
      diagonal (fun i ↦ scalarFaultFilterTransfer 1 (ω_c i) s) := by
  rw [Matrix.transferMatrix_def]
  have h1 : (1 : Matrix n_u n_u ℝ).map (algebraMap ℝ ℂ) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have h0 : (0 : Matrix n_u n_u ℝ).map (algebraMap ℝ ℂ) = 0 := by ext i j; simp
  have hdiag : (diagonal ω_c).map (algebraMap ℝ ℂ) = diagonal (fun i ↦ (ω_c i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hneg : (-diagonal ω_c).map (algebraMap ℝ ℂ) = -diagonal (fun i ↦ (ω_c i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hres :
      s • (1 : Matrix n_u n_u ℂ) - (-diagonal (fun i ↦ (ω_c i : ℂ))) =
        diagonal (fun i ↦ s + (ω_c i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hinv :
      (diagonal (fun i ↦ s + (ω_c i : ℂ)))⁻¹ = diagonal (fun i ↦ (s + (ω_c i : ℂ))⁻¹) := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hs i)]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  rw [h1, h0, hdiag, hneg, hres, hinv, Matrix.one_mul, add_zero, diagonal_mul_diagonal]
  congr 1
  ext i
  rw [scalarFaultFilterTransfer_eq_mul_div 1 (hω i) s (hs i)]
  push_cast
  ring

/-- When the $i$-th cutoff frequency vanishes ($\omega_{c,i} = 0$), the $i$-th actuator filter
component has zero rate ($\dot{x}_{F,i} = 0$), representing a total stuck or floating actuator
fault (`preliminaries.tex`, Section II). -/
theorem filterVectorField_eq_zero_of_cutoff_zero
    (ω_c x_F u : n_u → ℝ) {i : n_u} (hω : ω_c i = 0) :
    filterVectorField ω_c x_F u i = 0 := by
  simp [filterVectorField_apply, hω]

/-- On any convex time interval $S \subseteq \mathbb{R}$, if an actuator channel has zero cutoff
frequency ($\omega_{c,i} = 0$), then the corresponding filter state component $x_{F,i}(t)$ is
constant along every filter trajectory (total stuck/floating actuator fault). -/
theorem isFilterTrajectory_const_of_cutoff_zero
    {ω_c : n_u → ℝ} {x_F u w_a u_hat : ℝ → n_u → ℝ} {S : Set ℝ}
    (htraj : IsFilterTrajectory ω_c x_F u w_a u_hat S) (hS : Convex ℝ S)
    {i : n_u} (hω : ω_c i = 0) :
    ∀ s ∈ S, ∀ t ∈ S, x_F s i = x_F t i := by
  have hderiv : ∀ t ∈ S, HasDerivWithinAt (fun τ ↦ x_F τ i) 0 S t := by
    intro t ht
    have h := (htraj t ht).1 i
    rw [filterVectorField_eq_zero_of_cutoff_zero ω_c (x_F t) (u t) hω] at h
    exact h.hasDerivWithinAt
  intro s hs t ht
  have hle := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    hderiv (fun _ _ ↦ by simp) ht hs
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

end FaultFilter

/-! ### 2. Gain Recovery and Closed-Loop Trajectory Equivalence -/

section ClosedLoop

variable {n_x n_u n_d n_z : Type*}

/-- When all cutoff frequencies are nonzero ($\forall i, \omega_{c,i} \neq 0$), the inverse of
$\mathrm{diag}(\boldsymbol{\omega}_c)$ is $\mathrm{diag}(\omega_{c,i}^{-1})$. -/
theorem inv_diagonal_of_ne_zero [Fintype n_u] [DecidableEq n_u]
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) :
    (diagonal ω_c)⁻¹ = diagonal (fun i ↦ (ω_c i)⁻¹) := by
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (hω i)]
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

/-- Entrywise evaluation of `recoverGainMatrix` when all cutoff frequencies are nonzero:
$K_{i,j} = \omega_{c,i}^{-1} V_{i,j}$. -/
@[simp, grind =]
theorem recoverGainMatrix_apply [Fintype n_u] [DecidableEq n_u]
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) (V : Matrix n_u n_x ℝ) (i : n_u) (j : n_x) :
    recoverGainMatrix ω_c V i j = (ω_c i)⁻¹ * V i j := by
  rw [recoverGainMatrix_def, inv_diagonal_of_ne_zero hω, diagonal_mul]

/-- When all cutoff frequencies are nonzero ($\forall i, \omega_{c,i} \neq 0$),
`recoverGainMatrix` is a left inverse to `auxGainMatrix`. -/
@[simp, grind =]
theorem recoverGainMatrix_auxGainMatrix [Fintype n_u] [DecidableEq n_u]
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) (K : Matrix n_u n_x ℝ) :
    recoverGainMatrix ω_c (auxGainMatrix ω_c K) = K := by
  ext i j
  rw [recoverGainMatrix_apply hω, auxGainMatrix_apply, inv_mul_cancel_left₀ (hω i)]

/-- When all cutoff frequencies are nonzero ($\forall i, \omega_{c,i} \neq 0$),
`auxGainMatrix` is a right inverse to `recoverGainMatrix`. -/
@[simp, grind =]
theorem auxGainMatrix_recoverGainMatrix [Fintype n_u] [DecidableEq n_u]
    {ω_c : n_u → ℝ} (hω : ∀ i, ω_c i ≠ 0) (V : Matrix n_u n_x ℝ) :
    auxGainMatrix ω_c (recoverGainMatrix ω_c V) = V := by
  ext i j
  rw [auxGainMatrix_apply, recoverGainMatrix_apply hω, mul_inv_cancel_left₀ (hω i)]

/-- Evaluating `closedLoopC sys *ᵥ Sum.elim x x_F` recovers `sys.C_z *ᵥ x`. -/
@[simp, grind =]
theorem closedLoopC_mulVec_sumElim [Fintype n_x] [Fintype n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (x : n_x → ℝ) (x_F : n_u → ℝ) :
    closedLoopC sys *ᵥ Sum.elim x x_F = sys.C_z *ᵥ x := by
  ext k
  simp [closedLoopC_def, mulVec, dotProduct, fromCols]

/-- Evaluating `closedLoopA` and `closedLoopB` on block vectors `Sum.elim x x_F` and
`Sum.elim d w_a` with $V = \mathrm{diag}(\omega_c) K$ matches the coupled plant and actuator filter
vector fields. -/
theorem closedLoop_mulVec_sumElim [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (x : n_x → ℝ) (x_F : n_u → ℝ) (d : n_d → ℝ) (w_a : n_u → ℝ) :
    closedLoopA sys ω_c (auxGainMatrix ω_c K) *ᵥ Sum.elim x x_F +
        closedLoopB sys *ᵥ Sum.elim d w_a =
      Sum.elim (openLoopVectorField sys x (faultyControl x_F w_a) d)
        (filterVectorField ω_c x_F (stateFeedbackControl K x)) := by
  ext (i | j)
  · simp only [closedLoopA_def, closedLoopB_def, Pi.add_apply, fromBlocks_mulVec, Sum.elim_inl,
      Sum.elim_comp_inl, Sum.elim_comp_inr, openLoopVectorField_apply, faultyControl_def,
        mulVec_add]
    ring
  · simp only [closedLoopA_def, closedLoopB_def, Pi.add_apply, fromBlocks_mulVec, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, filterVectorField_apply, stateFeedbackControl_def,
      auxGainMatrix_def, ← mulVec_mulVec, neg_mulVec, Pi.neg_apply, mulVec_diagonal, zero_mulVec,
      Pi.zero_apply, add_zero]
    ring

/-- Equivalence between the interconnected plant-filter-controller ODEs (Fig. 2, Eqs. (1)–(2) with
$\boldsymbol{u}(t) = \boldsymbol{K}\boldsymbol{x}(t)$ and
$\hat{\boldsymbol{u}}(t) = \boldsymbol{x}_F(t) + \boldsymbol{w}_a(t)$) and the augmented
closed-loop state-space realization (Eq. (3)) with
$\boldsymbol{V} = \mathrm{diag}(\boldsymbol{\omega}_c)\boldsymbol{K}$. -/
theorem isClosedLoopTrajectory_iff [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ)
    (x : ℝ → n_x → ℝ) (x_F : ℝ → n_u → ℝ) (d : ℝ → n_d → ℝ) (w_a : ℝ → n_u → ℝ)
    (z : ℝ → n_z → ℝ) (S : Set ℝ) :
    IsClosedLoopTrajectory sys ω_c (auxGainMatrix ω_c K)
        (fun t ↦ Sum.elim (x t) (x_F t)) (fun t ↦ Sum.elim (d t) (w_a t)) z S ↔
      IsOpenLoopTrajectory sys x (fun t ↦ faultyControl (x_F t) (w_a t)) d z S ∧
        IsFilterTrajectory ω_c x_F (fun t ↦ stateFeedbackControl K (x t)) w_a
          (fun t ↦ faultyControl (x_F t) (w_a t)) S := by
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨hderiv, hz⟩ := h t ht
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := hderiv (Sum.inl i)
        rw [closedLoop_mulVec_sumElim] at hi
        simpa using hi
      · rw [hz, closedLoopC_mulVec_sumElim, controlledOutput_def]
    · obtain ⟨hderiv, _⟩ := h t ht
      refine ⟨fun j ↦ ?_, rfl⟩
      have hj := hderiv (Sum.inr j)
      rw [closedLoop_mulVec_sumElim] at hj
      simpa using hj
  · rintro ⟨holp, hflt⟩ t ht
    obtain ⟨hx, hz⟩ := holp t ht
    obtain ⟨hxF, _⟩ := hflt t ht
    refine ⟨fun idx ↦ ?_, ?_⟩
    · rw [closedLoop_mulVec_sumElim]
      rcases idx with i | j
      · simpa using hx i
      · simpa using hxF j
    · rw [closedLoopC_mulVec_sumElim, ← controlledOutput_def, hz]

end ClosedLoop

/-! ### 3. Normalized Realization, Structured Lyapunov Properties, and Remark 2 Necessity -/

section NormalizedRealization

variable {n_x n_u n_d n_z : Type*}

/-- Factorization of `weightedClosedLoopB`:
$\boldsymbol{M}_{12} = \boldsymbol{B}_{\mathrm{clp}}
  \begin{bmatrix} \boldsymbol{W}_d & \boldsymbol{0} \\
  \boldsymbol{0} & \boldsymbol{W}_a \end{bmatrix}$. -/
theorem weightedClosedLoopB_eq_mul_fromBlocks [Fintype n_u] [Fintype n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) :
    weightedClosedLoopB sys W_d W_a = closedLoopB sys * fromBlocks W_d 0 0 W_a := by
  simp [weightedClosedLoopB_def, closedLoopB_def, fromBlocks_multiply]

/-- Normalized exogenous signal substitution $\boldsymbol{w}_a(t) = \boldsymbol{W}_a
\bar{\boldsymbol{w}}_a(t)$, $\boldsymbol{d}(t) = \boldsymbol{W}_d \bar{\boldsymbol{d}}(t)$
in the closed-loop time-domain ODE (`technical_results.tex`, Eq. `\label{eqn:tf}`). -/
theorem isClosedLoopTrajectory_weighted_iff
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ)
    (ξ : ℝ → (n_x ⊕ n_u) → ℝ) (d_bar : ℝ → n_d → ℝ) (w_a_bar : ℝ → n_u → ℝ)
    (z : ℝ → n_z → ℝ) (S : Set ℝ) :
    IsClosedLoopTrajectory sys ω_c V ξ
        (fun t ↦ Sum.elim (W_d *ᵥ d_bar t) (W_a *ᵥ w_a_bar t)) z S ↔
      ∀ t ∈ S,
        (∀ idx : n_x ⊕ n_u, HasDerivAt (fun τ ↦ ξ τ idx)
          ((closedLoopA sys ω_c V *ᵥ ξ t +
            weightedClosedLoopB sys W_d W_a *ᵥ Sum.elim (d_bar t) (w_a_bar t)) idx) t) ∧
          z t = closedLoopC sys *ᵥ ξ t := by
  have hB : ∀ t, closedLoopB sys *ᵥ Sum.elim (W_d *ᵥ d_bar t) (W_a *ᵥ w_a_bar t) =
      weightedClosedLoopB sys W_d W_a *ᵥ Sum.elim (d_bar t) (w_a_bar t) := by
    intro t
    rw [weightedClosedLoopB_eq_mul_fromBlocks, ← mulVec_mulVec]
    congr 1
    ext (i | j) <;> simp [fromBlocks_mulVec]
  simp only [isClosedLoopTrajectory_iff_def, hB]

/-- Explicit resolvent expansion of `closedLoopTransferMatrix`:
$\boldsymbol{G}(s) = \boldsymbol{M}_{21}(s\boldsymbol{I} - \boldsymbol{M}_{11})^{-1}
\boldsymbol{M}_{12}$. -/
theorem closedLoopTransferMatrix_eq
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) (s : ℂ) :
    closedLoopTransferMatrix sys ω_c V W_d W_a s =
      (closedLoopC sys).map (algebraMap ℝ ℂ) *
        (s • (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℂ) -
          (closedLoopA sys ω_c V).map (algebraMap ℝ ℂ))⁻¹ *
        (weightedClosedLoopB sys W_d W_a).map (algebraMap ℝ ℂ) := by
  simp [closedLoopTransferMatrix_def, Matrix.transferMatrix_def]

/-- Factorization of `closedLoopTransferMatrix` into the unweighted transfer matrix
($\boldsymbol{W}_d = \boldsymbol{I}$, $\boldsymbol{W}_a = \boldsymbol{I}$) multiplied on the right
by $\mathrm{blkdiag}(\boldsymbol{W}_d, \boldsymbol{W}_a)$ embedded into $\mathbb{C}$. -/
theorem closedLoopTransferMatrix_eq_unweighted_mul
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_x] [DecidableEq n_u] [DecidableEq n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) (s : ℂ) :
    closedLoopTransferMatrix sys ω_c V W_d W_a s =
      closedLoopTransferMatrix sys ω_c V 1 1 s * (fromBlocks W_d 0 0 W_a).map (algebraMap ℝ ℂ) := by
  have hunw : weightedClosedLoopB sys 1 1 = closedLoopB sys := by
    simp [weightedClosedLoopB_def, closedLoopB_def]
  rw [closedLoopTransferMatrix_eq, closedLoopTransferMatrix_eq,
    weightedClosedLoopB_eq_mul_fromBlocks, ← hunw, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

/-- `structuredLyapunov Y` is symmetric whenever `Y` is symmetric. -/
theorem isSymm_structuredLyapunov [DecidableEq n_u] {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm) :
    (structuredLyapunov (n_u := n_u) Y).IsSymm := by
  rw [structuredLyapunov_def, IsSymm, fromBlocks_transpose, hY.eq, transpose_zero, transpose_zero,
    transpose_one]

/-- `structuredLyapunov Y` is positive semidefinite if and only if `Y` is positive semidefinite. -/
theorem posSemidef_structuredLyapunov_iff [DecidableEq n_u] {Y : Matrix n_x n_x ℝ} :
    (structuredLyapunov (n_u := n_u) Y).PosSemidef ↔ Y.PosSemidef := by
  classical
  constructor
  · intro h
    have hsub := h.submatrix (Sum.inl : n_x → n_x ⊕ n_u)
    have heq : (structuredLyapunov (n_u := n_u) Y).submatrix Sum.inl Sum.inl = Y := by
      ext i j; rfl
    rwa [heq] at hsub
  · intro hY
    refine ⟨isHermitian_iff_isSymm.mpr (isSymm_structuredLyapunov hY.isHermitian), fun x ↦ ?_⟩
    let x₁ : n_x →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
    let x₂ : n_u →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
    have h1 : 0 ≤ x₁.sum fun i a ↦ x₁.sum fun j b ↦ star a * Y i j * b := hY.2 x₁
    have h2 : 0 ≤ x₂.sum fun i a ↦ x₂.sum fun j b ↦ star a * (1 : Matrix n_u n_u ℝ) i j * b :=
      PosSemidef.one.2 x₂
    have hsplit :
        (x.sum fun i a ↦ x.sum fun j b ↦ star a * structuredLyapunov (n_u := n_u) Y i j * b) =
          (x₁.sum fun i a ↦ x₁.sum fun j b ↦ star a * Y i j * b) +
            (x₂.sum fun i a ↦ x₂.sum fun j b ↦ star a * (1 : Matrix n_u n_u ℝ) i j * b) := by
      let s₁ : Finset n_x := x₁.support
      let s₂ : Finset n_u := x₂.support
      have hx_supp : x.support = s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          s₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (i | j) <;> simp [s₁, s₂, x₁, x₂]
      have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
          (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨j, _, h⟩
        exact Sum.inl_ne_inr h.symm
      simp only [Finsupp.sum, hx_supp, Finset.sum_union hdisj, Finset.sum_map,
        Function.Embedding.coeFn_mk]
      have hcross1 :
          ∑ i ∈ s₁, ∑ j ∈ s₂,
            star (x (Sum.inl i)) * structuredLyapunov Y (Sum.inl i) (Sum.inr j) * x (Sum.inr j) =
              0 := by
        simp [structuredLyapunov_def]
      have hcross2 :
          ∑ i ∈ s₂, ∑ j ∈ s₁,
            star (x (Sum.inr i)) * structuredLyapunov Y (Sum.inr i) (Sum.inl j) * x (Sum.inl j) =
              0 := by
        simp [structuredLyapunov_def]
      simp only [Finset.sum_add_distrib, hcross1, hcross2, add_zero, zero_add]
      rfl
    rw [hsplit]
    exact add_nonneg h1 h2

/-- `structuredLyapunov Y` is positive definite if and only if `Y` is positive definite. -/
theorem posDef_structuredLyapunov_iff [Finite n_x] [Finite n_u] [DecidableEq n_u]
    {Y : Matrix n_x n_x ℝ} :
    (structuredLyapunov (n_u := n_u) Y).PosDef ↔ Y.PosDef := by
  classical
  cases nonempty_fintype n_x
  cases nonempty_fintype n_u
  rw [posDef_iff_posSemidef_and_mulVec_injective, posDef_iff_posSemidef_and_mulVec_injective,
    posSemidef_structuredLyapunov_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [mulVec_injective_iff_isUnit, mulVec_injective_iff_isUnit,
    isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, structuredLyapunov_def,
    det_fromBlocks_zero₁₂, det_one, mul_one]

/-- When `Y` is invertible, the inverse of `structuredLyapunov Y` is `fromBlocks Y⁻¹ 0 0 1`. -/
theorem inv_structuredLyapunov_of_isUnit [Fintype n_x] [Fintype n_u]
    [DecidableEq n_x] [DecidableEq n_u] {Y : Matrix n_x n_x ℝ} (hY : IsUnit Y) :
    (structuredLyapunov (n_u := n_u) Y)⁻¹ = fromBlocks Y⁻¹ 0 0 1 := by
  have hdet : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY
  refine inv_eq_left_inv ?_
  rw [structuredLyapunov_def, fromBlocks_multiply]
  simp [nonsing_inv_mul _ hdet, fromBlocks_one]

/-- Multiplying the structured Lyapunov matrix $\boldsymbol{X} = \mathrm{blkdiag}(\boldsymbol{Y},
\boldsymbol{I})$ by the closed-loop state matrix $\boldsymbol{M}_{11}$ yields the linearized matrix
$\boldsymbol{P}$. -/
@[simp, grind =]
theorem structuredLyapunov_mul_closedLoopA [Fintype n_x] [Fintype n_u] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) :
    structuredLyapunov Y * closedLoopA sys ω_c V = linearizedLyapunovProd sys Y ω_c V := by
  simp [structuredLyapunov_def, closedLoopA_def, linearizedLyapunovProd_def, fromBlocks_multiply]

/-- When $\boldsymbol{Y}$ is symmetric ($\boldsymbol{Y}^{\mathrm{T}} = \boldsymbol{Y}$), the
symmetric Lyapunov derivative term $\boldsymbol{M}_{11}^{\mathrm{T}}\boldsymbol{X} +
\boldsymbol{X}\boldsymbol{M}_{11}$ equals $\boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}}$. -/
theorem closedLoopA_transpose_mul_structuredLyapunov_add
    [Fintype n_x] [Fintype n_u] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) :
    (closedLoopA sys ω_c V)ᵀ * structuredLyapunov Y +
        structuredLyapunov Y * closedLoopA sys ω_c V =
      linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ := by
  have hX : (structuredLyapunov (n_u := n_u) Y)ᵀ = structuredLyapunov Y :=
    isSymm_structuredLyapunov hY
  rw [← hX, ← transpose_mul, hX, structuredLyapunov_mul_closedLoopA, add_comm]

/-- Explicit block decomposition of $\boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}}$ when
$\boldsymbol{Y}$ is symmetric:
$$\boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}} =
\begin{bmatrix} \boldsymbol{Y}\boldsymbol{A} + \boldsymbol{A}^{\mathrm{T}}\boldsymbol{Y} &
\boldsymbol{Y}\boldsymbol{B}_u + \boldsymbol{V}^{\mathrm{T}} \\
\boldsymbol{B}_u^{\mathrm{T}}\boldsymbol{Y} + \boldsymbol{V} &
-2\,\mathrm{diag}(\boldsymbol{\omega}_c) \end{bmatrix}.$$ -/
theorem linearizedLyapunovProd_add_transpose [Fintype n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) :
    linearizedLyapunovProd sys Y ω_c V + (linearizedLyapunovProd sys Y ω_c V)ᵀ =
      fromBlocks (Y * sys.A + sys.Aᵀ * Y) (Y * sys.B_u + Vᵀ)
        (sys.B_uᵀ * Y + V) (-((2 : ℝ) • diagonal ω_c)) := by
  rw [linearizedLyapunovProd_def, fromBlocks_transpose, fromBlocks_add, transpose_mul,
    transpose_mul, hY.eq, transpose_neg, diagonal_transpose, two_smul, neg_add,
    add_comm V (sys.B_uᵀ * Y)]

/-- Multiplying the structured Lyapunov matrix $\boldsymbol{X}$ by the weighted input matrix
$\boldsymbol{M}_{12}$ yields the factorized expression from the proof of Theorem 1:
$$\boldsymbol{X}\boldsymbol{M}_{12} =
\begin{bmatrix} \boldsymbol{Y}\boldsymbol{B}_d & \boldsymbol{Y}\boldsymbol{B}_u \\
\boldsymbol{0} & \boldsymbol{0} \end{bmatrix}
\begin{bmatrix} \boldsymbol{W}_d & \boldsymbol{0} \\
\boldsymbol{0} & \boldsymbol{W}_a \end{bmatrix}.$$ -/
theorem structuredLyapunov_mul_weightedClosedLoopB
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (Y : Matrix n_x n_x ℝ) (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) :
    structuredLyapunov Y * weightedClosedLoopB sys W_d W_a =
      fromBlocks (Y * sys.B_d) (Y * sys.B_u) 0 0 * fromBlocks W_d 0 0 W_a := by
  simp [structuredLyapunov_def, weightedClosedLoopB_def, fromBlocks_multiply, Matrix.mul_assoc]

/-- **Structural Necessity of Open-Loop Lyapunov Stability (Remark 2)**:
Because the structured Lyapunov matrix $\boldsymbol{X} = \mathrm{blkdiag}(\boldsymbol{Y},
\boldsymbol{I})$ decouples the plant and filter Lyapunov blocks, the top-left $n_x \times n_x$
principal block of $\boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}}$ is
$\boldsymbol{Y}\boldsymbol{A} + \boldsymbol{A}^{\mathrm{T}}\boldsymbol{Y}$, which is independent of
$\boldsymbol{V}$ and $\boldsymbol{K}$. Consequently, whenever
$-(\boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}})$ is positive semidefinite, the open-loop state
matrix $\boldsymbol{A}$ must satisfy $-(\boldsymbol{Y}\boldsymbol{A} +
\boldsymbol{A}^{\mathrm{T}}\boldsymbol{Y}) \ge 0$ and the cutoff frequencies must satisfy
$\omega_{c,i} \ge 0$. -/
theorem openLoop_lyapunov_negSemidef_of_linearizedLyapunovProd
    [Fintype n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.IsSymm) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (hP : (-(linearizedLyapunovProd sys Y ω_c V +
      (linearizedLyapunovProd sys Y ω_c V)ᵀ)).PosSemidef) :
    (-(Y * sys.A + sys.Aᵀ * Y)).PosSemidef ∧ ∀ i : n_u, 0 ≤ ω_c i := by
  rw [linearizedLyapunovProd_add_transpose sys hY, fromBlocks_neg, neg_neg] at hP
  refine ⟨?_, fun i ↦ ?_⟩
  · have h11 := hP.submatrix (Sum.inl : n_x → n_x ⊕ n_u)
    have heq :
        (fromBlocks (-(Y * sys.A + sys.Aᵀ * Y)) (-(Y * sys.B_u + Vᵀ))
          (-(sys.B_uᵀ * Y + V)) ((2 : ℝ) • diagonal ω_c)).submatrix Sum.inl Sum.inl =
          -(Y * sys.A + sys.Aᵀ * Y) := by
      ext a b; rfl
    rwa [heq] at h11
  · have h22 := hP.submatrix (Sum.inr : n_u → n_x ⊕ n_u)
    have heq :
        (fromBlocks (-(Y * sys.A + sys.Aᵀ * Y)) (-(Y * sys.B_u + Vᵀ))
          (-(sys.B_uᵀ * Y + V)) ((2 : ℝ) • diagonal ω_c)).submatrix Sum.inr Sum.inr =
          (2 : ℝ) • diagonal ω_c := by
      ext a b; rfl
    rw [heq] at h22
    have hdiag : 0 ≤ (2 : ℝ) * ω_c i := by
      simpa [diagonal_apply_eq] using h22.diag_nonneg (i := i)
    linarith

/-- **Strict Structural Necessity of Open-Loop Hurwitz Stability (Remark 2)**:
When $\boldsymbol{Y} > 0$ and $-(\boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}}) > 0$, the top-left
principal block $-(\boldsymbol{Y}\boldsymbol{A} + \boldsymbol{A}^{\mathrm{T}}\boldsymbol{Y})$ is
strictly positive definite, every cutoff frequency satisfies $\omega_{c,i} > 0$, and the open-loop
plant state matrix $\boldsymbol{A}$ is strictly Hurwitz stable (`sys.A.IsHurwitzStable`). -/
theorem openLoop_isHurwitzStable_of_posDef_linearizedLyapunovProd
    [Fintype n_x] [DecidableEq n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    {Y : Matrix n_x n_x ℝ} (hY : Y.PosDef) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (hP : (-(linearizedLyapunovProd sys Y ω_c V +
      (linearizedLyapunovProd sys Y ω_c V)ᵀ)).PosDef) :
    (-(Y * sys.A + sys.Aᵀ * Y)).PosDef ∧ (∀ i : n_u, 0 < ω_c i) ∧ sys.A.IsHurwitzStable := by
  have hY_symm : Y.IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hY.isHermitian.eq]
  rw [linearizedLyapunovProd_add_transpose sys hY_symm, fromBlocks_neg, neg_neg] at hP
  have h11 : (-(Y * sys.A + sys.Aᵀ * Y)).PosDef := by
    have hsub := hP.submatrix Sum.inl_injective
    have heq :
        (fromBlocks (-(Y * sys.A + sys.Aᵀ * Y)) (-(Y * sys.B_u + Vᵀ))
          (-(sys.B_uᵀ * Y + V)) ((2 : ℝ) • diagonal ω_c)).submatrix Sum.inl Sum.inl =
          -(Y * sys.A + sys.Aᵀ * Y) := by
      ext a b; rfl
    rwa [heq] at hsub
  have hω : ∀ i : n_u, 0 < ω_c i := by
    have hsub := hP.submatrix Sum.inr_injective
    have heq :
        (fromBlocks (-(Y * sys.A + sys.Aᵀ * Y)) (-(Y * sys.B_u + Vᵀ))
          (-(sys.B_uᵀ * Y + V)) ((2 : ℝ) • diagonal ω_c)).submatrix Sum.inr Sum.inr =
          (2 : ℝ) • diagonal ω_c := by
      ext a b; rfl
    rw [heq] at hsub
    intro i
    have hdiag : 0 < (2 : ℝ) * ω_c i := by
      simpa [diagonal_apply_eq] using hsub.diag_pos (i := i)
    linarith
  exact ⟨h11, hω, Matrix.isHurwitzStable_of_posDef_of_neg_transpose_lyapunov_posDef hY h11⟩

/-- **Infeasibility for Open-Loop Unstable Plants (Remark 2)**:
If the open-loop plant state matrix $\boldsymbol{A}$ is not strictly Hurwitz stable, then for
every $\boldsymbol{Y} > 0$, $\boldsymbol{\omega}_c$, and $\boldsymbol{V}$, the matrix
$-(\boldsymbol{P} + \boldsymbol{P}^{\mathrm{T}})$ cannot be positive definite (`preliminaries.tex`,
Remark 2). -/
theorem not_posDef_neg_linearizedLyapunovProd_of_not_isHurwitzStable
    [Fintype n_x] [DecidableEq n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (hA : ¬ sys.A.IsHurwitzStable)
    {Y : Matrix n_x n_x ℝ} (hY : Y.PosDef) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) :
    ¬ (-(linearizedLyapunovProd sys Y ω_c V +
      (linearizedLyapunovProd sys Y ω_c V)ᵀ)).PosDef :=
  fun hP ↦ hA (openLoop_isHurwitzStable_of_posDef_linearizedLyapunovProd sys hY ω_c V hP).2.2

end NormalizedRealization

end Papers.arxiv_2403_01333

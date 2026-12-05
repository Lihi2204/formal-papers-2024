module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Delplancke, Kris Thielemans,
   Matthias J. Ehrhardt, "Accelerated Convergent Motion Compensated Image Reconstruction",
   arXiv:2410.10503 (v1), https://arxiv.org/abs/2410.10503. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10503.Algorithm
public import Papers.arxiv_2410_10503.RateComparison

/-!
# Primal Optimality, Optimal Step Sizes, and One-Step SPDHG Lyapunov Contraction

Formalizes the primal optimality of saddle points, shared primal/dual proximal step identities,
well-chosen strongly convex SPDHG step sizes $(\sigma_i), \tau, \theta$ matching
Chambolle–Ehrhardt–Richtárik–Schönlieb (2018, Example 3), and one-step discrete expectation
contraction of the SPDHG Lyapunov energy functional (`arXiv:2410.10503v1`, Section 2.2,
`summary.tex:395-408`).

## Main declarations

- Primal optimality: `mcirObjective_sub_eq`, `IsMCIRSaddlePoint.isMinOn_mcirObjective`.
- Proximal step identities: `primal_step_identity`, `dual_coord_step_identity`.
- Well-chosen step sizes: `spdhgEffCondNumber`, `spdhgEffEpochRate`, `spdhgOptimalTheta`,
  `spdhgOptimalTau`, `spdhgOptimalSigma`, `spdhgOptimalTheta_pow_eq_spdhgEffEpochRate`,
  `spdhgOptimalStepSize_props`.
- One-step Lyapunov contraction: `randomSpdhgDualDiff`, `randomSpdhgIter_zBar_sub_z`,
  `randomSpdhgDualDiff_sparse`, `spdhgLyapunovEnergy`,
  `oneStep_spdhgLyapunovEnergy_expectation_le`, `spdhgLyapunovEnergy_nonneg_and_dual_le`,
  `primal_sq_le_spdhgLyapunovEnergy_add`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_10503

/-! ### 1. Primal Global Optimality of Saddle Points -/

section PrimalOptimality

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Exact quadratic expansion of `mcirObjective α A D d x - mcirObjective α A D d xStar`
around any reference point `xStar : X` when `0 < N`. -/
theorem mcirObjective_sub_eq (α : ℝ) {N : ℕ} (hN : 0 < N) (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (x xStar : X) :
    mcirObjective α A D d x - mcirObjective α A D d xStar =
      α * ‖x - xStar‖ ^ 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gateOp A D i (x - xStar)‖ ^ 2 +
        ⟪(2 * α) • xStar + ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
          (((2 : ℝ) / (N : ℝ)) • (gateOp A D i xStar - d i)), x - xStar⟫ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
  simp only [mcirObjective_def, tikhonovReg_apply, gateDataFidelity_apply]
  have hx_split : x = xStar + (x - xStar) := by abel
  have hnorm_x : ‖x‖ ^ 2 - ‖xStar‖ ^ 2 = ‖x - xStar‖ ^ 2 + 2 * ⟪xStar, x - xStar⟫ := by
    conv_lhs => rw [hx_split, norm_add_sq_real]
    ring
  have hsum_gates :
      ∑ i : Fin N, (N : ℝ)⁻¹ * ‖gateOp A D i x - d i‖ ^ 2 -
        ∑ i : Fin N, (N : ℝ)⁻¹ * ‖gateOp A D i xStar - d i‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gateOp A D i (x - xStar)‖ ^ 2 +
        ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
          (((2 : ℝ) / (N : ℝ)) • (gateOp A D i xStar - d i)), x - xStar⟫ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgate_split : gateOp A D i x - d i =
        (gateOp A D i xStar - d i) + gateOp A D i (x - xStar) := by
      rw [map_sub]; abel
    rw [hgate_split, norm_add_sq_real, ContinuousLinearMap.adjoint_inner_left,
      real_inner_smul_left]
    field_simp [hN_ne]
    ring
  calc α * ‖x‖ ^ 2 + ∑ i : Fin N, (N : ℝ)⁻¹ * ‖gateOp A D i x - d i‖ ^ 2 -
        (α * ‖xStar‖ ^ 2 + ∑ i : Fin N, (N : ℝ)⁻¹ * ‖gateOp A D i xStar - d i‖ ^ 2)
      = α * (‖x‖ ^ 2 - ‖xStar‖ ^ 2) +
          (∑ i : Fin N, (N : ℝ)⁻¹ * ‖gateOp A D i x - d i‖ ^ 2 -
            ∑ i : Fin N, (N : ℝ)⁻¹ * ‖gateOp A D i xStar - d i‖ ^ 2) := by ring
    _ = α * (‖x - xStar‖ ^ 2 + 2 * ⟪xStar, x - xStar⟫) +
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖gateOp A D i (x - xStar)‖ ^ 2 +
            ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
              (((2 : ℝ) / (N : ℝ)) • (gateOp A D i xStar - d i)), x - xStar⟫) := by
        rw [hnorm_x, hsum_gates]
    _ = α * ‖x - xStar‖ ^ 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gateOp A D i (x - xStar)‖ ^ 2 +
          ⟪(2 * α) • xStar + ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
            (((2 : ℝ) / (N : ℝ)) • (gateOp A D i xStar - d i)), x - xStar⟫ := by
        rw [inner_add_left, real_inner_smul_left]
        ring

/-- Every primal–dual saddle point `(xStar, yStar)` yields a global minimizer `xStar` of
`mcirObjective α A D d` whenever `0 ≤ α` and `0 < N`. -/
theorem IsMCIRSaddlePoint.isMinOn_mcirObjective {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 0 < N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} {d : Fin N → Y}
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar) :
    IsMinOn (mcirObjective α A D d) univ xStar := by
  rw [isMCIRSaddlePoint_iff hα] at hs
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hy_eq : ∀ i : Fin N,
      ((2 : ℝ) / (N : ℝ)) • (gateOp A D i xStar - d i) = yStar.ofLp i := by
    intro i
    rw [hs.2 i, add_sub_cancel_left, smul_smul]
    have hmul : ((2 : ℝ) / (N : ℝ)) * ((N : ℝ) / 2) = 1 := by field_simp [hN_ne]
    rw [hmul, one_smul]
  have hgrad_zero :
      (2 * α) • xStar + ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        (((2 : ℝ) / (N : ℝ)) • (gateOp A D i xStar - d i)) = 0 := by
    simp only [hy_eq]
    rw [add_comm]
    exact hs.1
  rw [isMinOn_univ_iff]
  intro x
  have hdiff := mcirObjective_sub_eq α hN A D d x xStar
  rw [hgrad_zero, inner_zero_left, add_zero] at hdiff
  have hnonneg : 0 ≤ α * ‖x - xStar‖ ^ 2 +
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gateOp A D i (x - xStar)‖ ^ 2 := by
    refine add_nonneg (mul_nonneg hα (sq_nonneg _)) ?_
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

end PrimalOptimality

/-! ### 2. Shared Primal and Dual Proximal Step Identities -/

section StepIdentities

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal proximal-step firm nonexpansiveness identity around a saddle point `(xStar, yStar)`. -/
theorem primal_step_identity {α : ℝ} (hα : 0 < α) {N : ℕ}
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} {d : Fin N → Y}
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar)
    {τ : ℝ≥0} (hτ : 0 < τ) (s : SPDHGState X Y N) :
    let x' := TauCeti.proximalMap (tikhonovRegEReal α) τ (s.x - (τ : ℝ) • s.zBar)
    let zStar := ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (yStar.ofLp i)
    (1 / (2 * (τ : ℝ)) + 2 * α) * ‖x' - xStar‖ ^ 2 +
        (1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 =
      (1 / (2 * (τ : ℝ))) * ‖s.x - xStar‖ ^ 2 - ⟪s.zBar - zStar, x' - xStar⟫ := by
  intro x' zStar
  rw [isMCIRSaddlePoint_iff hα.le] at hs
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hden_pos : 0 < 1 + 2 * (τ : ℝ) * α := by positivity
  have hx'_eq : x' = (1 + 2 * (τ : ℝ) * α)⁻¹ • (s.x - (τ : ℝ) • s.zBar) :=
    proximalMap_tikhonovRegEReal hα.le hτ _
  have hzStar_eq : zStar = -((2 * α) • xStar) := eq_neg_of_add_eq_zero_left hs.1
  have hdiff_id : (s.x - x') - (τ : ℝ) • (s.zBar - zStar) =
      ((τ : ℝ) * (2 * α)) • (x' - xStar) := by
    have h1 : (1 + 2 * (τ : ℝ) * α) • x' = s.x - (τ : ℝ) • s.zBar := by
      rw [hx'_eq, smul_smul, mul_inv_cancel₀ hden_pos.ne', one_smul]
    calc (s.x - x') - (τ : ℝ) • (s.zBar - zStar)
        = (s.x - (τ : ℝ) • s.zBar) - x' + (τ : ℝ) • zStar := by module
      _ = (1 + 2 * (τ : ℝ) * α) • x' - x' + (τ : ℝ) • (-((2 * α) • xStar)) := by
          rw [h1, hzStar_eq]
      _ = ((τ : ℝ) * (2 * α)) • (x' - xStar) := by module
  have hnorm_rel : ‖s.x - xStar‖ ^ 2 =
      ‖x' - xStar‖ ^ 2 + ‖x' - s.x‖ ^ 2 + 2 * ⟪s.x - x', x' - xStar⟫ := by
    have hsplit : s.x - xStar = (x' - xStar) + (s.x - x') := by abel
    have hrev : ‖s.x - x'‖ ^ 2 = ‖x' - s.x‖ ^ 2 := by rw [norm_sub_rev]
    calc ‖s.x - xStar‖ ^ 2
        = ‖(x' - xStar) + (s.x - x')‖ ^ 2 := by rw [hsplit]
      _ = ‖x' - xStar‖ ^ 2 + 2 * ⟪x' - xStar, s.x - x'⟫ + ‖s.x - x'‖ ^ 2 :=
          norm_add_sq_real _ _
      _ = ‖x' - xStar‖ ^ 2 + ‖x' - s.x‖ ^ 2 + 2 * ⟪s.x - x', x' - xStar⟫ := by
          rw [hrev, real_inner_comm]; ring
  have hinner_id : ⟪s.x - x', x' - xStar⟫ =
      (τ : ℝ) * ((2 * α) * ‖x' - xStar‖ ^ 2 + ⟪s.zBar - zStar, x' - xStar⟫) := by
    have hsx : s.x - x' = ((τ : ℝ) * (2 * α)) • (x' - xStar) + (τ : ℝ) • (s.zBar - zStar) := by
      rw [← hdiff_id]; abel
    rw [hsx, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  rw [hnorm_rel, hinner_id]
  field_simp [hτ_pos.ne']
  ring

/-- Dual coordinate proximal-step firm nonexpansiveness identity around `(xStar, yStar)`. -/
theorem dual_coord_step_identity {α : ℝ} (hα : 0 < α) {N : ℕ}
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} {d : Fin N → Y}
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar)
    {σ : ℝ≥0} (hσ : 0 < σ) (i : Fin N) (x' : X) (yi : Y) :
    let yi' := TauCeti.proximalMap (gateDataFidelityConjEReal N d i) σ
      (yi + (σ : ℝ) • gateOp A D i x')
    (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖yi' - yStar.ofLp i‖ ^ 2 +
        (1 / (2 * (σ : ℝ))) * ‖yi' - yi‖ ^ 2 =
      (1 / (2 * (σ : ℝ))) * ‖yi - yStar.ofLp i‖ ^ 2 +
        ⟪gateOp A D i (x' - xStar), yi' - yStar.ofLp i⟫ := by
  intro yi'
  rw [isMCIRSaddlePoint_iff hα.le] at hs
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  have hden_pos : 0 < 1 + (σ : ℝ) * (N : ℝ) / 2 := by positivity
  have hyi'_eq : yi' = (1 + (σ : ℝ) * (N : ℝ) / 2)⁻¹ •
      (yi + (σ : ℝ) • gateOp A D i x' - (σ : ℝ) • d i) :=
    proximalMap_gateDataFidelityConjEReal N d i hσ _
  have hdiff_id : (yi - yi') + (σ : ℝ) • gateOp A D i (x' - xStar) =
      ((σ : ℝ) * ((N : ℝ) / 2)) • (yi' - yStar.ofLp i) := by
    have h1 : (1 + (σ : ℝ) * (N : ℝ) / 2) • yi' =
        yi + (σ : ℝ) • gateOp A D i x' - (σ : ℝ) • d i := by
      rw [hyi'_eq, smul_smul, mul_inv_cancel₀ hden_pos.ne', one_smul]
    calc (yi - yi') + (σ : ℝ) • gateOp A D i (x' - xStar)
        = (yi + (σ : ℝ) • gateOp A D i x' - (σ : ℝ) • d i) - yi' -
            (σ : ℝ) • (gateOp A D i xStar - d i) := by
          rw [map_sub]; module
      _ = (1 + (σ : ℝ) * (N : ℝ) / 2) • yi' - yi' -
            (σ : ℝ) • (((N : ℝ) / 2) • yStar.ofLp i) := by
          rw [h1, hs.2 i, add_sub_cancel_left]
      _ = ((σ : ℝ) * ((N : ℝ) / 2)) • (yi' - yStar.ofLp i) := by module
  have hnorm_rel : ‖yi - yStar.ofLp i‖ ^ 2 =
      ‖yi' - yStar.ofLp i‖ ^ 2 + ‖yi' - yi‖ ^ 2 + 2 * ⟪yi - yi', yi' - yStar.ofLp i⟫ := by
    have hsplit : yi - yStar.ofLp i = (yi' - yStar.ofLp i) + (yi - yi') := by abel
    have hrev : ‖yi - yi'‖ ^ 2 = ‖yi' - yi‖ ^ 2 := by rw [norm_sub_rev]
    calc ‖yi - yStar.ofLp i‖ ^ 2
        = ‖(yi' - yStar.ofLp i) + (yi - yi')‖ ^ 2 := by rw [hsplit]
      _ = ‖yi' - yStar.ofLp i‖ ^ 2 + 2 * ⟪yi' - yStar.ofLp i, yi - yi'⟫ + ‖yi - yi'‖ ^ 2 :=
          norm_add_sq_real _ _
      _ = ‖yi' - yStar.ofLp i‖ ^ 2 + ‖yi' - yi‖ ^ 2 + 2 * ⟪yi - yi', yi' - yStar.ofLp i⟫ := by
          rw [hrev, real_inner_comm]; ring
  have hinner_id : ⟪yi - yi', yi' - yStar.ofLp i⟫ =
      (σ : ℝ) * (((N : ℝ) / 2) * ‖yi' - yStar.ofLp i‖ ^ 2 -
        ⟪gateOp A D i (x' - xStar), yi' - yStar.ofLp i⟫) := by
    have hyi : yi - yi' = ((σ : ℝ) * ((N : ℝ) / 2)) • (yi' - yStar.ofLp i) -
        (σ : ℝ) • gateOp A D i (x' - xStar) := by
      rw [← hdiff_id]; abel
    rw [hyi, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  rw [hnorm_rel, hinner_id]
  field_simp [hσ_pos.ne']
  ring

end StepIdentities

/-! ### 3. Well-Chosen Step Sizes for SPDHG (`summary.tex:402-408`) -/

section OptimalStepSizes

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Effective uniform-sampling SPDHG condition number
$\tilde{\kappa}^{\mathrm{SPDHG}}_N = N \kappa^{\mathrm{SPDHG}}_N = \max_i \|A_i\|^2 / \alpha$
accounting for the uniform sampling probability $p_i = 1/N$ against $\mu_{f_i^*} = N/2$
in Chambolle–Ehrhardt–Richtárik–Schönlieb (2018, Example 3). -/
@[expose] noncomputable def spdhgEffCondNumber (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ :=
  (N : ℝ) * spdhgCondNumber α hN A D

/-- Evaluates `spdhgEffCondNumber`. -/
@[simp]
theorem spdhgEffCondNumber_apply (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    spdhgEffCondNumber α hN A D = (N : ℝ) * spdhgCondNumber α hN A D := rfl

/-- Effective per-epoch SPDHG contraction factor
$\tilde{r}^{\mathrm{SPDHG}}_N = l(\tilde{\kappa}^{\mathrm{SPDHG}}_N, N)$. -/
@[expose] noncomputable def spdhgEffEpochRate (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ :=
  rateFactor (spdhgEffCondNumber α hN A D) N

/-- Evaluates `spdhgEffEpochRate`. -/
@[simp]
theorem spdhgEffEpochRate_apply (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    spdhgEffEpochRate α hN A D = rateFactor (spdhgEffCondNumber α hN A D) N := rfl

/-- Well-chosen extrapolation parameter $\theta = 1 - \frac{2}{N(1 + \sqrt{1 +
\tilde{\kappa}^{\mathrm{SPDHG}}_N})}$ for strongly convex SPDHG (`summary.tex:402-408`). -/
@[expose] noncomputable def spdhgOptimalTheta (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ :=
  1 - 2 / ((N : ℝ) * (1 + Real.sqrt (1 + spdhgEffCondNumber α hN A D)))

/-- Well-chosen primal step size $\tau = \frac{1}{2\alpha (N(1 + \sqrt{1 +
\tilde{\kappa}^{\mathrm{SPDHG}}_N}) - 2)}$ for strongly convex SPDHG (`summary.tex:402-408`). -/
@[expose] noncomputable def spdhgOptimalTau (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ≥0 :=
  Real.toNNReal (1 / ((2 * α) *
    ((N : ℝ) * (1 + Real.sqrt (1 + spdhgEffCondNumber α hN A D)) - 2)))

/-- Definitional formula for `spdhgOptimalTau`. -/
theorem spdhgOptimalTau_def (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    spdhgOptimalTau α hN A D =
      Real.toNNReal (1 / ((2 * α) *
        ((N : ℝ) * (1 + Real.sqrt (1 + spdhgEffCondNumber α hN A D)) - 2))) := rfl

/-- Well-chosen dual step size $\sigma = \frac{2}{N(\sqrt{1 + \tilde{\kappa}^{\mathrm{SPDHG}}_N}
- 1)}$ (or $1$ when $\tilde{\kappa}^{\mathrm{SPDHG}}_N = 0$) for strongly convex SPDHG
(`summary.tex:402-408`). -/
@[expose] noncomputable def spdhgOptimalSigma (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ≥0 :=
  if spdhgEffCondNumber α hN A D = 0 then
    1
  else
    Real.toNNReal (2 / ((N : ℝ) *
      (Real.sqrt (1 + spdhgEffCondNumber α hN A D) - 1)))

/-- Definitional formula for `spdhgOptimalSigma`. -/
theorem spdhgOptimalSigma_def (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    spdhgOptimalSigma α hN A D =
      if spdhgEffCondNumber α hN A D = 0 then
        1
      else
        Real.toNNReal (2 / ((N : ℝ) *
          (Real.sqrt (1 + spdhgEffCondNumber α hN A D) - 1))) := rfl

/-- Raising `spdhgOptimalTheta` to the epoch length $N$ yields `spdhgEffEpochRate`:
$\theta^N = l(\tilde{\kappa}^{\mathrm{SPDHG}}_N, N) = \tilde{r}^{\mathrm{SPDHG}}_N$. -/
theorem spdhgOptimalTheta_pow_eq_spdhgEffEpochRate (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    (spdhgOptimalTheta α hN A D) ^ N = spdhgEffEpochRate α hN A D := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [spdhgOptimalTheta, spdhgEffEpochRate_apply, rateFactor_apply]
  congr 1
  field_simp [hN_ne]

/-- Step-size admissibility properties for `spdhgOptimalTheta`, `spdhgOptimalTau`, and
`spdhgOptimalSigma` when $\alpha > 0$, $N \ge 2$, and $\|(A_1, \dots, A_N)\| > 0$. -/
theorem spdhgOptimalStepSize_props {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} (hL : 0 < ‖stackedGateOp A D‖) :
    let hNpos : 0 < N := by omega
    let θ := spdhgOptimalTheta α hNpos A D
    let τ := spdhgOptimalTau α hNpos A D
    let σ := spdhgOptimalSigma α hNpos A D
    0 < θ ∧ θ < 1 ∧ 0 < τ ∧ 0 < σ ∧
    1 / (1 + 2 * (τ : ℝ) * (2 * α)) = θ ∧
    1 - 1 / ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2)))) ≤ θ ∧
    (∀ i : Fin N, (N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖gateOp A D i‖ ^ 2 ≤ θ) ∧
    (∀ i : Fin N, (N : ℝ) ^ 2 * (σ : ℝ) * ‖gateOp A D i‖ ^ 2 ≤
      2 * (N : ℝ) * (1 / (2 * (τ : ℝ)) + 2 * α)) := by
  intro hNpos θ τ σ
  set κ := spdhgEffCondNumber α hNpos A D
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hκ_pos : 0 < κ := by
    have hsup_pos : 0 < Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
        (fun j ↦ ‖gateOp A D j‖ ^ 2) := by
      have hsum_pos : 0 < ∑ i : Fin N, ‖gateOp A D i‖ ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_pos hL) (norm_stackedGateOp_sq_le_sum A D)
      have hsum_le : ∑ i : Fin N, ‖gateOp A D i‖ ^ 2 ≤
          (N : ℝ) * Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
            (fun j ↦ ‖gateOp A D j‖ ^ 2) := by
        calc ∑ i : Fin N, ‖gateOp A D i‖ ^ 2
            ≤ ∑ _i : Fin N, Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
                (fun j ↦ ‖gateOp A D j‖ ^ 2) :=
              Finset.sum_le_sum fun i _ ↦
                Finset.le_sup' (fun j ↦ ‖gateOp A D j‖ ^ 2) (Finset.mem_univ i)
          _ = (N : ℝ) * Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
                (fun j ↦ ‖gateOp A D j‖ ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    dsimp only [κ]
    rw [spdhgEffCondNumber_apply, spdhgCondNumber_apply]
    positivity
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  set r := Real.sqrt (1 + κ)
  have hr_gt1 : 1 < r := by
    have : Real.sqrt 1 < Real.sqrt (1 + κ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    simpa [r] using this
  have hr_sub1_pos : 0 < r - 1 := by linarith
  have hr_sq : r ^ 2 = 1 + κ := Real.sq_sqrt (by linarith)
  set S := (N : ℝ) * (1 + r)
  have hS_ge4 : 4 ≤ S := by nlinarith
  have hS_pos : 0 < S := by linarith
  have hS_sub2_pos : 0 < S - 2 := by linarith
  have hθ_eq : θ = (S - 2) / S := by
    dsimp only [θ, spdhgOptimalTheta, S, r, κ]
    field_simp [hS_pos.ne']
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hθ_lt1 : θ < 1 := by
    rw [hθ_eq, div_lt_one hS_pos]; linarith
  have hτ_val : (τ : ℝ) = 1 / ((2 * α) * (S - 2)) := by
    dsimp only [τ, spdhgOptimalTau, S, r, κ]
    exact Real.coe_toNNReal _ (by positivity)
  have hτ_pos : 0 < τ := by
    rw [← NNReal.coe_pos, hτ_val]; positivity
  have hfour_bound : 2 * (N : ℝ) * (1 / (2 * (τ : ℝ)) + 2 * α) = 2 * (N : ℝ) * α * S := by
    rw [hτ_val]
    field_simp [hα.ne', hS_sub2_pos.ne']
    ring
  have hprimal_ratio : 1 / (1 + 2 * (τ : ℝ) * (2 * α)) = θ := by
    rw [hτ_val, hθ_eq]
    field_simp [hα.ne', hS_sub2_pos.ne', hS_pos.ne']
    ring
  have hσ_val : (σ : ℝ) = 2 / ((N : ℝ) * (r - 1)) := by
    dsimp only [σ, spdhgOptimalSigma, r, κ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hκ_ne]
    exact Real.coe_toNNReal _ (by positivity)
  have hσ_pos : 0 < σ := by rw [← NNReal.coe_pos, hσ_val]; positivity
  have hdual_ratio : 1 - 1 / ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2)))) ≤ θ := by
    have heq : 1 - 1 / ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2)))) = θ := by
      rw [hσ_val, hθ_eq]
      have hr1_ne : r + 1 ≠ 0 := by linarith
      have hS_eq : S = (N : ℝ) * (r + 1) := by dsimp only [S]; ring
      rw [hS_eq]
      field_simp [hN_pos.ne', hr_sub1_pos.ne', hr1_ne]
      ring
    exact heq.le
  have hsup_le : ∀ i : Fin N, ‖gateOp A D i‖ ^ 2 ≤ α * κ := by
    intro i
    have hle := Finset.le_sup' (fun j ↦ ‖gateOp A D j‖ ^ 2) (Finset.mem_univ i)
    have hκ_def : α * κ =
        Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ (fun j ↦ ‖gateOp A D j‖ ^ 2) := by
      dsimp only [κ]
      rw [spdhgEffCondNumber_apply, spdhgCondNumber_apply]
      field_simp [hα.ne', hN_pos.ne']
    linarith
  have hκ_fac : κ = (r - 1) * (r + 1) := by linarith [hr_sq]
  refine ⟨hθ_pos, hθ_lt1, hτ_pos, hσ_pos, hprimal_ratio, hdual_ratio, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hcoeff_nonneg : 0 ≤ (N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) * (σ : ℝ) := by positivity
    calc (N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖gateOp A D i‖ ^ 2
        ≤ (N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) * (σ : ℝ) * (α * κ) :=
          mul_le_mul_of_nonneg_left (hsup_le i) hcoeff_nonneg
      _ = θ := by
          rw [hθ_eq, hτ_val, hσ_val, hκ_fac]
          have hr1_ne : r + 1 ≠ 0 := by linarith
          have hS_eq : S = (N : ℝ) * (r + 1) := by dsimp only [S]; ring
          rw [hS_eq]
          field_simp [hα.ne', hN_pos.ne', hr_sub1_pos.ne', hr1_ne, hS_sub2_pos.ne']
  · rw [hfour_bound]
    have hcoeff_nonneg : 0 ≤ (N : ℝ) ^ 2 * (σ : ℝ) := by positivity
    calc (N : ℝ) ^ 2 * (σ : ℝ) * ‖gateOp A D i‖ ^ 2
        ≤ (N : ℝ) ^ 2 * (σ : ℝ) * (α * κ) :=
          mul_le_mul_of_nonneg_left (hsup_le i) hcoeff_nonneg
      _ = 2 * α * S := by
          rw [hσ_val, hκ_fac]
          have hS_eq : S = (N : ℝ) * (r + 1) := by dsimp only [S]; ring
          rw [hS_eq]
          field_simp [hN_pos.ne', hr_sub1_pos.ne']
      _ ≤ 2 * (N : ℝ) * α * S := by
          have hNN : 2 * α * S ≤ (N : ℝ) * (2 * α * S) :=
            le_mul_of_one_le_left (by positivity) (by linarith)
          linarith [show (N : ℝ) * (2 * α * S) = 2 * (N : ℝ) * α * S by ring]

end OptimalStepSizes

/-! ### 4. One-Step SPDHG Lyapunov Contraction -/

section SPDHGConvergence

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Dual increment vector $\delta y^k = y^k - y^{k-1}$ along a sample path of single-gate
SPDHG, initialized at $\delta y^0 = 0$. -/
@[expose] noncomputable def randomSpdhgDualDiff {Ω : Type*} (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) :
    ℕ → Ω → PiLp 2 (fun _ : Fin N ↦ Y)
  | 0, _ => 0
  | k + 1, ω =>
      (randomSpdhgIter α A D d σ τ θ ξ (k + 1) ω).y -
        (randomSpdhgIter α A D d σ τ θ ξ k ω).y

/-- Initial value $\delta y^0 = 0$ of `randomSpdhgDualDiff`. -/
@[simp] theorem randomSpdhgDualDiff_zero {Ω : Type*} (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) (ω : Ω) :
    randomSpdhgDualDiff α A D d σ τ θ ξ 0 ω = 0 := rfl

/-- Step formula $\delta y^{k+1}(\omega) = y^{k+1}(\omega) - y^k(\omega)$ of
`randomSpdhgDualDiff`. -/
@[simp] theorem randomSpdhgDualDiff_succ {Ω : Type*} (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    randomSpdhgDualDiff α A D d σ τ θ ξ (k + 1) ω =
      (randomSpdhgIter α A D d σ τ θ ξ (k + 1) ω).y -
        (randomSpdhgIter α A D d σ τ θ ξ k ω).y := rfl

/-- Extrapolation invariant along single-gate SPDHG sample paths:
$\bar{z}^k(\omega) - z^k(\omega) = (\theta N) \sum_{i=1}^N A_i^* (\delta y^k(\omega)_i)$. -/
theorem randomSpdhgIter_zBar_sub_z {Ω : Type*} (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    (randomSpdhgIter α A D d σ τ θ ξ k ω).zBar -
      (randomSpdhgIter α A D d σ τ θ ξ k ω).z =
      (θ * (N : ℝ)) • ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        ((randomSpdhgDualDiff α A D d σ τ θ ξ k ω).ofLp i) := by
  induction k with
  | zero => simp [randomSpdhgIter_zero, randomSpdhgDualDiff]
  | succ k _ =>
      have hstep : randomSpdhgIter α A D d σ τ θ ξ (k + 1) ω =
          spdhgSingleGateStep α A D d σ τ θ (ξ k ω)
            (randomSpdhgIter α A D d σ τ θ ξ k ω) := rfl
      rw [hstep, spdhgSingleGateStep_zBar, add_sub_cancel_left]
      have hsum_single :
          ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
            ((randomSpdhgDualDiff α A D d σ τ θ ξ (k + 1) ω).ofLp i) =
          ContinuousLinearMap.adjoint (gateOp A D (ξ k ω))
            ((spdhgSingleGateStep α A D d σ τ θ (ξ k ω)
              (randomSpdhgIter α A D d σ τ θ ξ k ω)).y.ofLp (ξ k ω) -
              (randomSpdhgIter α A D d σ τ θ ξ k ω).y.ofLp (ξ k ω)) := by
        refine Finset.sum_eq_single (ξ k ω)
          (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        simp [randomSpdhgDualDiff, spdhgSingleGateStep_y_ofLp_of_ne, hij]
      rw [hsum_single]

/-- Single-coordinate support of `randomSpdhgDualDiff` at every step $k \ge 0$. -/
theorem randomSpdhgDualDiff_sparse {Ω : Type*} (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    ∃ j₀ : Fin N, ∀ i : Fin N, i ≠ j₀ →
      (randomSpdhgDualDiff α A D d σ τ θ ξ k ω).ofLp i = 0 := by
  cases k with
  | zero => exact ⟨⟨0, hN⟩, fun _ _ ↦ rfl⟩
  | succ k =>
      refine ⟨ξ k ω, fun i hij ↦ ?_⟩
      simp [randomSpdhgDualDiff, spdhgSingleGateStep_y_ofLp_of_ne, hij]

/-- Lyapunov energy functional for single-gate SPDHG around saddle point `(xStar, yStar)`:
$\mathcal{E}(s, \delta y) = \bigl(\frac{1}{2\tau} + 2\alpha\bigr)\|s.x - x^*\|^2 +
N\bigl(\frac{1}{2\sigma} + \frac{N}{2}\bigr)\|s.y - y^*\|^2 -
N\langle \sum_{i=1}^N A_i^* (\delta y_i), s.x - x^* \rangle + \frac{N}{2\sigma}\|\delta y\|^2$. -/
@[expose] noncomputable def spdhgLyapunovEnergy (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (σ τ : ℝ≥0)
    (xStar : X) (yStar : PiLp 2 (fun _ : Fin N ↦ Y))
    (s : SPDHGState X Y N) (δy : PiLp 2 (fun _ : Fin N ↦ Y)) : ℝ :=
  (1 / (2 * (τ : ℝ)) + 2 * α) * ‖s.x - xStar‖ ^ 2 +
    (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s.y - yStar‖ ^ 2 -
    (N : ℝ) * ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i),
      s.x - xStar⟫ +
    ((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2

/-- **One-Step Discrete Expectation Contraction for Single-Gate SPDHG**:
under well-chosen step sizes $(\sigma, \tau, \theta)$ and the dual-adjoint invariants
$z = \sum_{i=1}^N A_i^* y_i$ and $\bar{z} - z = (\theta N) \sum_{i=1}^N A_i^* (\delta y_i)$,
the uniform average of `spdhgLyapunovEnergy` after one single-gate SPDHG step contracts by
factor $\theta = 1 - \frac{2}{N(1 + \sqrt{1 + \tilde{\kappa}^{\mathrm{SPDHG}}_N})}$. -/
theorem oneStep_spdhgLyapunovEnergy_expectation_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} {d : Fin N → Y}
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar) (hL : 0 < ‖stackedGateOp A D‖)
    (s : SPDHGState X Y N) (δy : PiLp 2 (fun _ : Fin N ↦ Y))
    (hz : s.z = ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (s.y.ofLp i))
    (hzBar : s.zBar - s.z = (spdhgOptimalTheta α (by omega) A D * (N : ℝ)) •
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i))
    (hsparse : ∃ j₀ : Fin N, ∀ i : Fin N, i ≠ j₀ → δy.ofLp i = 0) :
    let hNpos : 0 < N := by omega
    let θ := spdhgOptimalTheta α hNpos A D
    let τ := spdhgOptimalTau α hNpos A D
    let σ := spdhgOptimalSigma α hNpos A D
    (N : ℝ)⁻¹ * ∑ j : Fin N,
        spdhgLyapunovEnergy α A D σ τ xStar yStar
          (spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s)
          ((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y) ≤
      θ * spdhgLyapunovEnergy α A D σ τ xStar yStar s δy := by
  intro hNpos θ τ σ
  obtain ⟨hθ_pos, hθ_lt1, hτ_pos, hσ_pos, hprimal_ratio, hdual_ratio, hcoupl, _⟩ :=
    spdhgOptimalStepSize_props hα hN hL
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  set x' := TauCeti.proximalMap (tikhonovRegEReal α) τ (s.x - (τ : ℝ) • s.zBar)
  set yTilde : Fin N → Y := fun i ↦
    TauCeti.proximalMap (gateDataFidelityConjEReal N d i) σ
      (s.y.ofLp i + (σ : ℝ) • gateOp A D i x')
  set zStar : X := ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (yStar.ofLp i)
  set Δ_prev : X := ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i)
  have hprim := primal_step_identity hα hs hτ_pos s
  change (1 / (2 * (τ : ℝ)) + 2 * α) * ‖x' - xStar‖ ^ 2 +
      (1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 =
    (1 / (2 * (τ : ℝ))) * ‖s.x - xStar‖ ^ 2 - ⟪s.zBar - zStar, x' - xStar⟫ at hprim
  have hzBar_split : ⟪s.zBar - zStar, x' - xStar⟫ =
      ⟪s.z - zStar, x' - xStar⟫ + (θ * (N : ℝ)) * ⟪Δ_prev, s.x - xStar⟫ -
        (θ * (N : ℝ)) * ⟪Δ_prev, s.x - x'⟫ := by
    have hsb : s.zBar - zStar = (s.z - zStar) + (s.zBar - s.z) := by abel
    have hxx : x' - xStar = (s.x - xStar) - (s.x - x') := by abel
    rw [hsb, inner_add_left, hzBar, real_inner_smul_left]
    conv_lhs => rhs; rw [hxx, inner_sub_right]
    ring
  have hdual_sum :
      (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ∑ i : Fin N, ‖yTilde i - yStar.ofLp i‖ ^ 2 +
        (1 / (2 * (σ : ℝ))) * ∑ i : Fin N, ‖yTilde i - s.y.ofLp i‖ ^ 2 =
      (1 / (2 * (σ : ℝ))) * ‖s.y - yStar‖ ^ 2 +
        ⟪s.z - zStar, x' - xStar⟫ +
        ∑ i : Fin N, ⟪gateOp A D i (x' - xStar), yTilde i - s.y.ofLp i⟫ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin N,
        (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖yTilde i - yStar.ofLp i‖ ^ 2 +
          (1 / (2 * (σ : ℝ))) * ‖yTilde i - s.y.ofLp i‖ ^ 2 =
        (1 / (2 * (σ : ℝ))) * ‖s.y.ofLp i - yStar.ofLp i‖ ^ 2 +
          ⟪ContinuousLinearMap.adjoint (gateOp A D i) (s.y.ofLp i - yStar.ofLp i),
            x' - xStar⟫ +
          ⟪gateOp A D i (x' - xStar), yTilde i - s.y.ofLp i⟫ := by
      intro i
      have hi := dual_coord_step_identity hα hs hσ_pos i x' (s.y.ofLp i)
      dsimp only [yTilde] at hi ⊢
      change (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) *
            ‖TauCeti.proximalMap (gateDataFidelityConjEReal N d i) σ
                (s.y.ofLp i + (σ : ℝ) • gateOp A D i x') - yStar.ofLp i‖ ^ 2 +
          (1 / (2 * (σ : ℝ))) *
            ‖TauCeti.proximalMap (gateDataFidelityConjEReal N d i) σ
                (s.y.ofLp i + (σ : ℝ) • gateOp A D i x') - s.y.ofLp i‖ ^ 2 =
        (1 / (2 * (σ : ℝ))) * ‖s.y.ofLp i - yStar.ofLp i‖ ^ 2 +
          ⟪gateOp A D i (x' - xStar),
            TauCeti.proximalMap (gateDataFidelityConjEReal N d i) σ
                (s.y.ofLp i + (σ : ℝ) • gateOp A D i x') - yStar.ofLp i⟫ at hi
      have hysplit : TauCeti.proximalMap (gateDataFidelityConjEReal N d i) σ
            (s.y.ofLp i + (σ : ℝ) • gateOp A D i x') - yStar.ofLp i =
          (s.y.ofLp i - yStar.ofLp i) +
            (TauCeti.proximalMap (gateDataFidelityConjEReal N d i) σ
              (s.y.ofLp i + (σ : ℝ) • gateOp A D i x') - s.y.ofLp i) := by abel
      rw [hi, hysplit, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm (gateOp A D i (x' - xStar)) (s.y.ofLp i - yStar.ofLp i)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner]
    have hnorm_y : ∑ i : Fin N, ‖s.y.ofLp i - yStar.ofLp i‖ ^ 2 = ‖s.y - yStar‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    have hz_diff : ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        (s.y.ofLp i - yStar.ofLp i) = s.z - zStar := by
      rw [hz]; simp only [zStar, map_sub, Finset.sum_sub_distrib]
    rw [hnorm_y, hz_diff]
  have havg_y : (N : ℝ)⁻¹ * ∑ j : Fin N,
      ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - yStar‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖yTilde i - yStar.ofLp i‖ ^ 2 +
        ((N : ℝ) - 1) / (N : ℝ) * ‖s.y - yStar‖ ^ 2 := by
    have hj_norm : ∀ j : Fin N,
        ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - yStar‖ ^ 2 =
        ‖s.y - yStar‖ ^ 2 + ‖yTilde j - yStar.ofLp j‖ ^ 2 -
          ‖s.y.ofLp j - yStar.ofLp j‖ ^ 2 := by
      intro j
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hsplit_j := Finset.add_sum_erase Finset.univ
        (fun i : Fin N ↦ ‖((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - yStar).ofLp i‖ ^ 2)
        (Finset.mem_univ j)
      have hsplit_s := Finset.add_sum_erase Finset.univ
        (fun i : Fin N ↦ ‖(s.y - yStar).ofLp i‖ ^ 2) (Finset.mem_univ j)
      have herase_eq : ∑ i ∈ Finset.univ.erase j,
          ‖((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - yStar).ofLp i‖ ^ 2 =
          ∑ i ∈ Finset.univ.erase j, ‖(s.y - yStar).ofLp i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [PiLp.sub_apply, spdhgSingleGateStep_y_ofLp_of_ne, hij]
      have hj_coord :
          ((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - yStar).ofLp j =
          yTilde j - yStar.ofLp j := by
        simp [PiLp.sub_apply, spdhgSingleGateStep_y_ofLp_self, yTilde, x']
      rw [← hsplit_j, ← hsplit_s, herase_eq, hj_coord]
      simp only [PiLp.sub_apply]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hj_norm j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnorm_y : ∑ i : Fin N, ‖s.y.ofLp i - yStar.ofLp i‖ ^ 2 = ‖s.y - yStar‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    rw [hnorm_y]
    field_simp [hN_ne]
    ring
  have havg_cross : (N : ℝ)⁻¹ * ∑ j : Fin N, (N : ℝ) *
      ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        (((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y).ofLp i),
        x' - xStar⟫ =
      ∑ i : Fin N, ⟪gateOp A D i (x' - xStar), yTilde i - s.y.ofLp i⟫ := by
    rw [← Finset.mul_sum]
    have hterm : ∀ j : Fin N,
        ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
          (((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y).ofLp i),
          x' - xStar⟫ =
        ⟪gateOp A D j (x' - xStar), yTilde j - s.y.ofLp j⟫ := by
      intro j
      have hsum_j : ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
          (((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y).ofLp i) =
          ContinuousLinearMap.adjoint (gateOp A D j) (yTilde j - s.y.ofLp j) := by
        rw [Finset.sum_eq_single j]
        · simp [PiLp.sub_apply, spdhgSingleGateStep_y_ofLp_self, yTilde, x']
        · intro i _ hij
          simp [PiLp.sub_apply, spdhgSingleGateStep_y_ofLp_of_ne, hij]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum_j, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm (yTilde j - s.y.ofLp j)]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    field_simp [hN_ne]
  have havg_dy : (N : ℝ)⁻¹ * ∑ j : Fin N,
      ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖yTilde i - s.y.ofLp i‖ ^ 2 := by
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single j]
    · simp [PiLp.sub_apply, spdhgSingleGateStep_y_ofLp_self, yTilde, x']
    · intro i _ hij
      simp [PiLp.sub_apply, spdhgSingleGateStep_y_ofLp_of_ne, hij]
    · intro h
      exact absurd (Finset.mem_univ _) h
  obtain ⟨j₀, hj₀⟩ := hsparse
  have hΔ_prev_eq : Δ_prev = ContinuousLinearMap.adjoint (gateOp A D j₀) (δy.ofLp j₀) := by
    refine Finset.sum_eq_single j₀ (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    simp [hj₀ i hij]
  have hδy_norm_eq : ‖δy.ofLp j₀‖ ^ 2 = ‖δy‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; symm
    refine Finset.sum_eq_single j₀ (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    simp [hj₀ i hij]
  have hcs_prev : (θ * (N : ℝ)) * ⟪Δ_prev, s.x - x'⟫ ≤
      (1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 +
        θ * (((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) := by
    have hτ_r : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ_pos
    have hσ_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ_pos
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    have hnorm_adj : ‖ContinuousLinearMap.adjoint (gateOp A D j₀)‖ = ‖gateOp A D j₀‖ :=
      LinearIsometryEquiv.norm_map _ _
    have hbound1 : ⟪Δ_prev, s.x - x'⟫ ≤
        ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖x' - s.x‖ := by
      rw [hΔ_prev_eq]
      calc ⟪ContinuousLinearMap.adjoint (gateOp A D j₀) (δy.ofLp j₀), s.x - x'⟫
          ≤ ‖ContinuousLinearMap.adjoint (gateOp A D j₀) (δy.ofLp j₀)‖ * ‖s.x - x'‖ :=
            real_inner_le_norm _ _
        _ ≤ (‖ContinuousLinearMap.adjoint (gateOp A D j₀)‖ * ‖δy.ofLp j₀‖) * ‖s.x - x'‖ :=
            mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint (gateOp A D j₀)).le_opNorm _)
              (norm_nonneg _)
        _ = ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖x' - s.x‖ := by
            rw [hnorm_adj, norm_sub_rev]
    have hyoung : 0 ≤ ((1 / Real.sqrt (τ : ℝ)) * ‖x' - s.x‖ -
        Real.sqrt (τ : ℝ) * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖)) ^ 2 :=
      sq_nonneg _
    have hsq_τ : Real.sqrt (τ : ℝ) ^ 2 = (τ : ℝ) := Real.sq_sqrt hτ_r.le
    have hinv_τ : (1 / Real.sqrt (τ : ℝ)) ^ 2 = 1 / (τ : ℝ) := by
      rw [one_div, inv_pow, hsq_τ, one_div]
    have hcross_cancel : 2 * ((1 / Real.sqrt (τ : ℝ)) * ‖x' - s.x‖) *
        (Real.sqrt (τ : ℝ) * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖)) =
        2 * (θ * (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖x' - s.x‖)) := by
      have hsr_ne : Real.sqrt (τ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hτ_r).ne'
      field_simp [hsr_ne]
    have hmul :
        (Real.sqrt (τ : ℝ) * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖)) ^ 2 =
        ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ)) * ‖gateOp A D j₀‖ ^ 2 * ‖δy.ofLp j₀‖ ^ 2 := by
      calc (Real.sqrt (τ : ℝ) * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖)) ^ 2
          = Real.sqrt (τ : ℝ) ^ 2 * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) ^ 2 := by
              ring
        _ = (τ : ℝ) * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) ^ 2 := by rw [hsq_τ]
        _ = ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ)) * ‖gateOp A D j₀‖ ^ 2 * ‖δy.ofLp j₀‖ ^ 2 := by
              ring
    have hyoung_exp : 0 ≤ (1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 +
        ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) / 2) * ‖gateOp A D j₀‖ ^ 2 * ‖δy.ofLp j₀‖ ^ 2 -
        (θ * (N : ℝ)) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖x' - s.x‖) := by
      have hexp : ((1 / Real.sqrt (τ : ℝ)) * ‖x' - s.x‖ -
          Real.sqrt (τ : ℝ) * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖)) ^ 2 =
        2 * ((1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 +
          ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) / 2) * ‖gateOp A D j₀‖ ^ 2 * ‖δy.ofLp j₀‖ ^ 2 -
          (θ * (N : ℝ)) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖x' - s.x‖)) := by
        calc ((1 / Real.sqrt (τ : ℝ)) * ‖x' - s.x‖ -
              Real.sqrt (τ : ℝ) * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖)) ^ 2
            = (1 / Real.sqrt (τ : ℝ)) ^ 2 * ‖x' - s.x‖ ^ 2 -
                2 * ((1 / Real.sqrt (τ : ℝ)) * ‖x' - s.x‖) *
                  (Real.sqrt (τ : ℝ) * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖)) +
                (Real.sqrt (τ : ℝ) * (θ * (N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖)) ^ 2 := by
                ring
          _ = (1 / (τ : ℝ)) * ‖x' - s.x‖ ^ 2 -
                2 * (θ * (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖x' - s.x‖)) +
                ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ)) * ‖gateOp A D j₀‖ ^ 2 * ‖δy.ofLp j₀‖ ^ 2 := by
                rw [hinv_τ, hcross_cancel, hmul]
          _ = 2 * ((1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 +
                ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) / 2) * ‖gateOp A D j₀‖ ^ 2 * ‖δy.ofLp j₀‖ ^ 2 -
                (θ * (N : ℝ)) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖x' - s.x‖)) := by
                ring
      linarith
    have hquad : (θ * (N : ℝ)) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖x' - s.x‖) ≤
        (1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 +
          ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) / 2) * ‖gateOp A D j₀‖ ^ 2 * ‖δy.ofLp j₀‖ ^ 2 := by
      linarith
    have hcoupl_j₀ := hcoupl j₀
    have hdy_bound : ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) / 2) * ‖gateOp A D j₀‖ ^ 2 * ‖δy‖ ^ 2 ≤
        θ * (((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) := by
      have hdiv : ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖gateOp A D j₀‖ ^ 2) /
          (2 * (σ : ℝ)) ≤ θ * ((N : ℝ) / (2 * (σ : ℝ))) := by
        calc ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖gateOp A D j₀‖ ^ 2) / (2 * (σ : ℝ))
            ≤ θ / (2 * (σ : ℝ)) := div_le_div_of_nonneg_right hcoupl_j₀ (by positivity)
          _ = θ * (1 / (2 * (σ : ℝ))) := by ring
          _ ≤ θ * ((N : ℝ) / (2 * (σ : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hN_ge1 (by positivity)) hθ_pos.le
      have heq1 : ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) / 2) * ‖gateOp A D j₀‖ ^ 2 =
          ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) * (σ : ℝ) * ‖gateOp A D j₀‖ ^ 2) / (2 * (σ : ℝ)) := by
        field_simp [hσ_r.ne']
      rw [heq1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    calc (θ * (N : ℝ)) * ⟪Δ_prev, s.x - x'⟫
        ≤ (θ * (N : ℝ)) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖x' - s.x‖) :=
          mul_le_mul_of_nonneg_left hbound1 (by positivity)
      _ ≤ (1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 +
            ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) / 2) * ‖gateOp A D j₀‖ ^ 2 * ‖δy.ofLp j₀‖ ^ 2 :=
          hquad
      _ = (1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 +
            ((N : ℝ) ^ 2 * θ ^ 2 * (τ : ℝ) / 2) * ‖gateOp A D j₀‖ ^ 2 * ‖δy‖ ^ 2 := by
          rw [hδy_norm_eq]
      _ ≤ (1 / (2 * (τ : ℝ))) * ‖x' - s.x‖ ^ 2 +
            θ * (((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) :=
          add_le_add_right hdy_bound _
  have hprimal_coeff : 1 / (2 * (τ : ℝ)) = θ * (1 / (2 * (τ : ℝ)) + 2 * α) := by
    have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hτ_pos).ne'
    have hden_ne : 1 + 2 * (τ : ℝ) * (2 * α) ≠ 0 := by positivity
    have heq : 1 = θ * (1 + 2 * (τ : ℝ) * (2 * α)) := (div_eq_iff hden_ne).mp hprimal_ratio
    have hscale : (2 * (τ : ℝ)) * (1 / (2 * (τ : ℝ))) = 1 := by field_simp [hτ_ne]
    have hscale2 : (2 * (τ : ℝ)) * (θ * (1 / (2 * (τ : ℝ)) + 2 * α)) =
        θ * (1 + 2 * (τ : ℝ) * (2 * α)) := by field_simp [hτ_ne]
    have h2τ : (2 * (τ : ℝ)) * (1 / (2 * (τ : ℝ))) =
        (2 * (τ : ℝ)) * (θ * (1 / (2 * (τ : ℝ)) + 2 * α)) := by linarith
    exact mul_left_cancel₀ (by positivity : (2 * (τ : ℝ)) ≠ 0) h2τ
  have hdual_coeff : (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * (((N : ℝ) - 1) / (N : ℝ)) +
      (1 / (2 * (σ : ℝ))) ≤ θ * ((N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2)) := by
    have hσ_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ_pos
    have hden_pos : 0 < (N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2))) := by positivity
    have hdiv_le : 1 - θ ≤ 1 / ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2)))) := by
      linarith [hdual_ratio]
    have heq1 : (1 - θ) * ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2)))) ≤ 1 :=
      (le_div_iff₀ hden_pos).mp hdiv_le
    have heq : (N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2))) - 1 ≤
        θ * ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2)))) := by linarith
    have h1 : (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) =
        ((N : ℝ) / 2) * ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2)))) := by
      field_simp [hσ_r.ne', hN_ne]; ring
    have h2 : (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * (((N : ℝ) - 1) / (N : ℝ)) +
        (1 / (2 * (σ : ℝ))) =
        ((N : ℝ) / 2) * ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2))) - 1) := by
      field_simp [hσ_r.ne', hN_ne]; ring
    have hN2_nn : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
    rw [h2, h1]
    calc ((N : ℝ) / 2) * ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2))) - 1)
        ≤ ((N : ℝ) / 2) * (θ * ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2))))) :=
          mul_le_mul_of_nonneg_left heq hN2_nn
      _ = θ * (((N : ℝ) / 2) * ((N : ℝ) * (1 + 1 / (2 * (σ : ℝ) * ((N : ℝ) / 2))))) := by ring
  have hlhs_expand :
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        spdhgLyapunovEnergy α A D σ τ xStar yStar
          (spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s)
          ((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y) =
      (1 / (2 * (τ : ℝ)) + 2 * α) * ‖x' - xStar‖ ^ 2 +
        (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ∑ i : Fin N, ‖yTilde i - yStar.ofLp i‖ ^ 2 +
        (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * (((N : ℝ) - 1) / (N : ℝ)) *
          ‖s.y - yStar‖ ^ 2 -
        ∑ i : Fin N, ⟪gateOp A D i (x' - xStar), yTilde i - s.y.ofLp i⟫ +
        (1 / (2 * (σ : ℝ))) * ∑ i : Fin N, ‖yTilde i - s.y.ofLp i‖ ^ 2 := by
    have h2 : (N : ℝ)⁻¹ * ((N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) *
        ∑ j : Fin N, ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - yStar‖ ^ 2) =
        (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ∑ i : Fin N, ‖yTilde i - yStar.ofLp i‖ ^ 2 +
          (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * (((N : ℝ) - 1) / (N : ℝ)) *
            ‖s.y - yStar‖ ^ 2 := by
      have havg_y' := congrArg (fun u : ℝ ↦ (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * u) havg_y
      dsimp only at havg_y'
      calc (N : ℝ)⁻¹ * ((N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) *
              ∑ j : Fin N, ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - yStar‖ ^ 2)
          = (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) *
              ((N : ℝ)⁻¹ * ∑ j : Fin N,
                ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - yStar‖ ^ 2) := by ring
        _ = (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖yTilde i - yStar.ofLp i‖ ^ 2 +
                ((N : ℝ) - 1) / (N : ℝ) * ‖s.y - yStar‖ ^ 2) := havg_y'
        _ = (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ∑ i : Fin N, ‖yTilde i - yStar.ofLp i‖ ^ 2 +
              (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * (((N : ℝ) - 1) / (N : ℝ)) *
                ‖s.y - yStar‖ ^ 2 := by
            field_simp [hN_ne]
    have h4 : (N : ℝ)⁻¹ * (((N : ℝ) / (2 * (σ : ℝ))) *
        ∑ j : Fin N, ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y‖ ^ 2) =
        (1 / (2 * (σ : ℝ))) * ∑ i : Fin N, ‖yTilde i - s.y.ofLp i‖ ^ 2 := by
      have havg_dy' := congrArg (fun u : ℝ ↦ ((N : ℝ) / (2 * (σ : ℝ))) * u) havg_dy
      dsimp only at havg_dy'
      calc (N : ℝ)⁻¹ * (((N : ℝ) / (2 * (σ : ℝ))) *
              ∑ j : Fin N, ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y‖ ^ 2)
          = ((N : ℝ) / (2 * (σ : ℝ))) *
              ((N : ℝ)⁻¹ * ∑ j : Fin N,
                ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y‖ ^ 2) := by ring
        _ = ((N : ℝ) / (2 * (σ : ℝ))) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖yTilde i - s.y.ofLp i‖ ^ 2) := havg_dy'
        _ = (1 / (2 * (σ : ℝ))) * ∑ i : Fin N, ‖yTilde i - s.y.ofLp i‖ ^ 2 := by
            field_simp [hN_ne]
    have h1 : (N : ℝ)⁻¹ * ((N : ℝ) * ((1 / (2 * (τ : ℝ)) + 2 * α) * ‖x' - xStar‖ ^ 2)) =
        (1 / (2 * (τ : ℝ)) + 2 * α) * ‖x' - xStar‖ ^ 2 := by
      field_simp [hN_ne]
    have hsum_split :
        ∑ j : Fin N,
          spdhgLyapunovEnergy α A D σ τ xStar yStar
            (spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s)
            ((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y) =
        (N : ℝ) * ((1 / (2 * (τ : ℝ)) + 2 * α) * ‖x' - xStar‖ ^ 2) +
          (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) *
            ∑ j : Fin N, ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - yStar‖ ^ 2 -
          ∑ j : Fin N, (N : ℝ) *
            ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
              (((spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y).ofLp i),
              x' - xStar⟫ +
          ((N : ℝ) / (2 * (σ : ℝ))) *
            ∑ j : Fin N, ‖(spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j s).y - s.y‖ ^ 2 := by
      simp only [spdhgLyapunovEnergy, spdhgSingleGateStep_x, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [hsum_split, mul_add, mul_sub, mul_add, h1, h2, havg_cross, h4]
    ring
  rw [hlhs_expand]
  dsimp only [spdhgLyapunovEnergy, zStar, Δ_prev] at *
  have hθ_dist :
      θ * ((1 / (2 * (τ : ℝ)) + 2 * α) * ‖s.x - xStar‖ ^ 2 +
        (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s.y - yStar‖ ^ 2 -
        (N : ℝ) * ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i),
          s.x - xStar⟫ +
        ((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) =
      (θ * (1 / (2 * (τ : ℝ)) + 2 * α)) * ‖s.x - xStar‖ ^ 2 +
        (θ * ((N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2))) * ‖s.y - yStar‖ ^ 2 -
        (θ * (N : ℝ)) * ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i),
          s.x - xStar⟫ +
        θ * (((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2) := by ring
  have hdual_coeff_y :
      ((N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * (((N : ℝ) - 1) / (N : ℝ)) +
        (1 / (2 * (σ : ℝ)))) * ‖s.y - yStar‖ ^ 2 ≤
      (θ * ((N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2))) * ‖s.y - yStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hdual_coeff (sq_nonneg _)
  rw [hθ_dist, ← hprimal_coeff]
  linarith

/-- Nonnegativity and dual-error coercivity of `spdhgLyapunovEnergy`:
$(N : ℝ)\bigl(\frac{1}{2\sigma} + \frac{N}{2}\bigr)\|s.y - y^*\|^2 \le \mathcal{E}(s, \delta y)$. -/
theorem spdhgLyapunovEnergy_nonneg_and_dual_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} (hL : 0 < ‖stackedGateOp A D‖)
    (xStar : X) (yStar : PiLp 2 (fun _ : Fin N ↦ Y))
    (s : SPDHGState X Y N) (δy : PiLp 2 (fun _ : Fin N ↦ Y))
    (hsparse : ∃ j₀ : Fin N, ∀ i : Fin N, i ≠ j₀ → δy.ofLp i = 0) :
    let hNpos : 0 < N := by omega
    let τ := spdhgOptimalTau α hNpos A D
    let σ := spdhgOptimalSigma α hNpos A D
    0 ≤ spdhgLyapunovEnergy α A D σ τ xStar yStar s δy ∧
      (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s.y - yStar‖ ^ 2 ≤
        spdhgLyapunovEnergy α A D σ τ xStar yStar s δy := by
  intro hNpos τ σ
  obtain ⟨_, _, hτ_pos, hσ_pos, _, _, _, hfour⟩ := spdhgOptimalStepSize_props hα hN hL
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hσ_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ_pos
  set w : ℝ := 1 / (2 * (τ : ℝ)) + 2 * α
  have hw_pos : 0 < w := by positivity
  obtain ⟨j₀, hj₀⟩ := hsparse
  have hΔ_eq : ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i) =
      ContinuousLinearMap.adjoint (gateOp A D j₀) (δy.ofLp j₀) := by
    refine Finset.sum_eq_single j₀ (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    simp [hj₀ i hij]
  have hδy_norm : ‖δy.ofLp j₀‖ ^ 2 = ‖δy‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; symm
    refine Finset.sum_eq_single j₀ (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    simp [hj₀ i hij]
  have hnorm_adj : ‖ContinuousLinearMap.adjoint (gateOp A D j₀)‖ = ‖gateOp A D j₀‖ :=
    LinearIsometryEquiv.norm_map _ _
  have hcs : (N : ℝ) * ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i),
      s.x - xStar⟫ ≤ w * ‖s.x - xStar‖ ^ 2 + ((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2 := by
    have hbound1 : ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i),
        s.x - xStar⟫ ≤ ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖ := by
      rw [hΔ_eq]
      calc ⟪ContinuousLinearMap.adjoint (gateOp A D j₀) (δy.ofLp j₀), s.x - xStar⟫
          ≤ ‖ContinuousLinearMap.adjoint (gateOp A D j₀) (δy.ofLp j₀)‖ * ‖s.x - xStar‖ :=
            real_inner_le_norm _ _
        _ ≤ (‖ContinuousLinearMap.adjoint (gateOp A D j₀)‖ * ‖δy.ofLp j₀‖) * ‖s.x - xStar‖ :=
            mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint (gateOp A D j₀)).le_opNorm _)
              (norm_nonneg _)
        _ = ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖ := by rw [hnorm_adj]
    have hyoung : 0 ≤ (Real.sqrt w * ‖s.x - xStar‖ -
        ((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2 := sq_nonneg _
    have hsq_w : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw_pos.le
    have hsw_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    have hcross_cancel : 2 * (Real.sqrt w * ‖s.x - xStar‖) *
        (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) =
        (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) := by
      field_simp [hsw_ne]
    have hfour_j₀ : (N : ℝ) ^ 2 * (σ : ℝ) * ‖gateOp A D j₀‖ ^ 2 ≤ 2 * (N : ℝ) * w := hfour j₀
    have hdy_le : (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2 ≤
        ((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2 := by
      have hsq_rhs : (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2 =
          ((N : ℝ) ^ 2 * ‖gateOp A D j₀‖ ^ 2 / (4 * w)) * ‖δy‖ ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hw_pos.le, ← hδy_norm]
        ring
      have hdiv_le : (N : ℝ) ^ 2 * ‖gateOp A D j₀‖ ^ 2 / (4 * w) ≤ (N : ℝ) / (2 * (σ : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (N : ℝ) ^ 2 * ‖gateOp A D j₀‖ ^ 2 * (2 * (σ : ℝ)) =
          2 * ((N : ℝ) ^ 2 * (σ : ℝ) * ‖gateOp A D j₀‖ ^ 2) by ring,
          show (N : ℝ) * (4 * w) = 2 * (2 * (N : ℝ) * w) by ring]
      rw [hsq_rhs]
      exact mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
    have hyoung_exp : 0 ≤ w * ‖s.x - xStar‖ ^ 2 +
        (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2 -
        (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) := by
      have hexp : (Real.sqrt w * ‖s.x - xStar‖ -
          ((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2 =
        w * ‖s.x - xStar‖ ^ 2 +
          (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2 -
          (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) := by
        calc (Real.sqrt w * ‖s.x - xStar‖ -
              ((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2
            = Real.sqrt w ^ 2 * ‖s.x - xStar‖ ^ 2 -
                2 * (Real.sqrt w * ‖s.x - xStar‖) *
                  (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) +
                (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2 := by ring
          _ = w * ‖s.x - xStar‖ ^ 2 +
                (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2 -
                (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) := by
              rw [hsq_w, hcross_cancel]; ring
      linarith
    calc (N : ℝ) * ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i),
          s.x - xStar⟫
        ≤ (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) :=
          mul_le_mul_of_nonneg_left hbound1 (by positivity)
      _ ≤ w * ‖s.x - xStar‖ ^ 2 +
            (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w)) ^ 2 := by
          linarith
      _ ≤ w * ‖s.x - xStar‖ ^ 2 + ((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2 :=
          add_le_add_right hdy_le _
  have hdual_nn : 0 ≤ (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s.y - yStar‖ ^ 2 := by
    positivity
  dsimp only [spdhgLyapunovEnergy]
  exact ⟨by linarith, by linarith⟩

/-- Primal-error bound in terms of `spdhgLyapunovEnergy` and `‖δy‖ ^ 2`. -/
theorem primal_sq_le_spdhgLyapunovEnergy_add {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} (hL : 0 < ‖stackedGateOp A D‖)
    (xStar : X) (yStar : PiLp 2 (fun _ : Fin N ↦ Y))
    (s : SPDHGState X Y N) (δy : PiLp 2 (fun _ : Fin N ↦ Y))
    (hsparse : ∃ j₀ : Fin N, ∀ i : Fin N, i ≠ j₀ → δy.ofLp i = 0) :
    let hNpos : 0 < N := by omega
    let τ := spdhgOptimalTau α hNpos A D
    let σ := spdhgOptimalSigma α hNpos A D
    α * ‖s.x - xStar‖ ^ 2 ≤
      spdhgLyapunovEnergy α A D σ τ xStar yStar s δy +
        ((N : ℝ) ^ 2 * (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
          fun i ↦ ‖gateOp A D i‖ ^ 2) / (4 * (1 / (2 * (τ : ℝ)) + α))) * ‖δy‖ ^ 2 := by
  intro hNpos τ σ
  obtain ⟨_, _, hτ_pos, hσ_pos, _, _, _, _⟩ := spdhgOptimalStepSize_props hα hN hL
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hσ_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ_pos
  set w₁ : ℝ := 1 / (2 * (τ : ℝ)) + α
  have hw₁_pos : 0 < w₁ := by positivity
  obtain ⟨j₀, hj₀⟩ := hsparse
  have hΔ_eq : ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i) =
      ContinuousLinearMap.adjoint (gateOp A D j₀) (δy.ofLp j₀) := by
    refine Finset.sum_eq_single j₀ (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    simp [hj₀ i hij]
  have hδy_norm : ‖δy.ofLp j₀‖ ^ 2 = ‖δy‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; symm
    refine Finset.sum_eq_single j₀ (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    simp [hj₀ i hij]
  have hnorm_adj : ‖ContinuousLinearMap.adjoint (gateOp A D j₀)‖ = ‖gateOp A D j₀‖ :=
    LinearIsometryEquiv.norm_map _ _
  have hbound1 : ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i),
      s.x - xStar⟫ ≤ ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖ := by
    rw [hΔ_eq]
    calc ⟪ContinuousLinearMap.adjoint (gateOp A D j₀) (δy.ofLp j₀), s.x - xStar⟫
        ≤ ‖ContinuousLinearMap.adjoint (gateOp A D j₀) (δy.ofLp j₀)‖ * ‖s.x - xStar‖ :=
          real_inner_le_norm _ _
      _ ≤ (‖ContinuousLinearMap.adjoint (gateOp A D j₀)‖ * ‖δy.ofLp j₀‖) * ‖s.x - xStar‖ :=
          mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint (gateOp A D j₀)).le_opNorm _)
            (norm_nonneg _)
      _ = ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖ := by rw [hnorm_adj]
  have hyoung : 0 ≤ (Real.sqrt w₁ * ‖s.x - xStar‖ -
      ((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2 := sq_nonneg _
  have hsq_w₁ : Real.sqrt w₁ ^ 2 = w₁ := Real.sq_sqrt hw₁_pos.le
  have hsw₁_ne : Real.sqrt w₁ ≠ 0 := (Real.sqrt_pos.mpr hw₁_pos).ne'
  have hcross_cancel : 2 * (Real.sqrt w₁ * ‖s.x - xStar‖) *
      (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) =
      (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) := by
    field_simp [hsw₁_ne]
  have hsup_le : ‖gateOp A D j₀‖ ^ 2 ≤
      Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ (fun i ↦ ‖gateOp A D i‖ ^ 2) :=
    Finset.le_sup' (fun i ↦ ‖gateOp A D i‖ ^ 2) (Finset.mem_univ j₀)
  have hdy_le : (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2 ≤
      ((N : ℝ) ^ 2 * (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
        fun i ↦ ‖gateOp A D i‖ ^ 2) / (4 * w₁)) * ‖δy‖ ^ 2 := by
    have hsq_rhs : (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2 =
        ((N : ℝ) ^ 2 * ‖gateOp A D j₀‖ ^ 2 / (4 * w₁)) * ‖δy‖ ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hw₁_pos.le, ← hδy_norm]
      ring
    rw [hsq_rhs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_le (sq_nonneg _))
      (by positivity)
  have hyoung_exp : 0 ≤ w₁ * ‖s.x - xStar‖ ^ 2 +
      (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2 -
      (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) := by
    have hexp : (Real.sqrt w₁ * ‖s.x - xStar‖ -
        ((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2 =
      w₁ * ‖s.x - xStar‖ ^ 2 +
        (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2 -
        (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) := by
      calc (Real.sqrt w₁ * ‖s.x - xStar‖ -
            ((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2
          = Real.sqrt w₁ ^ 2 * ‖s.x - xStar‖ ^ 2 -
              2 * (Real.sqrt w₁ * ‖s.x - xStar‖) *
                (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) +
              (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2 := by ring
        _ = w₁ * ‖s.x - xStar‖ ^ 2 +
              (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2 -
              (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) := by
            rw [hsq_w₁, hcross_cancel]; ring
    linarith
  have hcs : (N : ℝ) * ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i),
      s.x - xStar⟫ ≤ w₁ * ‖s.x - xStar‖ ^ 2 +
        ((N : ℝ) ^ 2 * (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
          fun i ↦ ‖gateOp A D i‖ ^ 2) / (4 * w₁)) * ‖δy‖ ^ 2 := by
    calc (N : ℝ) * ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (δy.ofLp i),
          s.x - xStar⟫
        ≤ (N : ℝ) * (‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖ * ‖s.x - xStar‖) :=
          mul_le_mul_of_nonneg_left hbound1 (by positivity)
      _ ≤ w₁ * ‖s.x - xStar‖ ^ 2 +
            (((N : ℝ) * ‖gateOp A D j₀‖ * ‖δy.ofLp j₀‖) / (2 * Real.sqrt w₁)) ^ 2 := by
          linarith
      _ ≤ w₁ * ‖s.x - xStar‖ ^ 2 +
            ((N : ℝ) ^ 2 * (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
              fun i ↦ ‖gateOp A D i‖ ^ 2) / (4 * w₁)) * ‖δy‖ ^ 2 :=
          add_le_add_right hdy_le _
  have hdual_nn : 0 ≤ (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2) * ‖s.y - yStar‖ ^ 2 := by
    positivity
  have hdy_nn : 0 ≤ ((N : ℝ) / (2 * (σ : ℝ))) * ‖δy‖ ^ 2 := by positivity
  dsimp only [spdhgLyapunovEnergy]
  linarith

end SPDHGConvergence

end Papers.arxiv_2410_10503

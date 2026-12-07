module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15941.PredictorCorrector
public import Papers.arxiv_2401_15941.TVBLimiters

/-!
# General $\mathcal{Q}^{\mathbf{k}}$ and $\mathcal{Q}^0$ Conservation and $\mathcal{Q}^1$ Limiters

Formalization under standard Lean axioms of:
- discrete stage and cumulative multi-stage total-energy conservation in both $\mathcal{Q}^0$
  matrix form and general $\mathcal{Q}^{\mathbf{k}}$ ($k_1, k_2 \in \{0, 1, 2\}$) variational LDG
  form;
- $\mathcal{Q}^0$ multi-stage Algorithm 1 (`IsAlgorithmQ0Step`) and exact total-energy
  conservation;
- $L^2$ modal projection of the 2D positivity-preserving (`ppLimiter2D`) and generalized TVB minmod
  (`tvbLimiter2D`) limiters onto $\mathcal{Q}^1$ (including exact cell-mean conservation on
  $\mathcal{Q}^1$ and $\mathcal{Q}^2$ non-conservation corresponding to Example 4.3); and
- concrete 2D intended-domain non-vacuity witnesses (Theorem 1 and non-equilibrium $\mathcal{Q}^0$
  trajectory)
from Sections 3.3–3.6 of Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- **$\mathcal{Q}^0$ discrete total-energy conservation**:
  `sum_discreteCorrectorRhsQ_eq_zero`, `discreteCorrectorQ_conservation`,
  `discreteHighOrderCorrector_conservation`, `sum_fluxVec_periodic2D_eq_zero`,
  `sum_fluxVec_neumann2D_eq_zero`.
- **$\mathcal{Q}^0$ Algorithm 1**:
  `algStageSigma`, `IsAlgorithmQ0Step`, `isAlgorithmQ0Step_total_energy_conserved`.
- **Intended-domain non-vacuity witnesses**:
  `witness_theorem1_neumann2D_two_two`,
  `witness_algorithmQ0Step_nonEquilibrium_periodic2D`.
- **General $\mathcal{Q}^{\mathbf{k}}$ discrete total-energy conservation**:
  `variationalCorrectorRhsQQk_const_one_eq_zero`, `variationalCorrectorStageQk_conservation`,
  `variationalHighOrderCorrectorQk_conservation`,
  `variationalHighOrderCorrectorPeriodic2DQk_conservation`,
  `variationalHighOrderCorrectorNeumann2DQk_conservation`,
  `variationalFirstOrderCorrectorPeriodic2DQk_conservation`,
  `variationalFirstOrderCorrectorNeumann2DQk_conservation`.
- **Modal projection and $\mathcal{Q}^1$ PP/TVB limiters**:
  `projectLocalToQk`, `projectLocalToQk_mean`, `evalLocalQk_q1`, `applyPPLimiter2DQ1`,
  `applyPPLimiter2DQ1_conserves_mean`, `applyTVBLimiter2DPeriodicQ1`,
  `applyTVBLimiter2DPeriodicQ1_conserves_mean`, `applyQ2Limiter_nonconservative_example`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Eq. (3.2)–(3.3) (lines 489–556), Eq. (3.5) (lines 575–598), Eq. (3.8) (lines 631–638):
    $\mathcal{Q}^0$ and $\mathcal{Q}^{\mathbf{k}}$ total-energy conservation theorems.
  - Section 3.5 (lines 719–809) & Example 4.3 (line 1069):
    `projectLocalToQk`, `applyPPLimiter2DQ1`, `applyTVBLimiter2DPeriodicQ1`,
    `applyQ2Limiter_nonconservative_example`.
  - Theorem 1 (lines 714–716): `witness_theorem1_neumann2D_two_two`.
  - Algorithm 1 (lines 812–837): `IsAlgorithmQ0Step`,
    `witness_algorithmQ0Step_nonEquilibrium_periodic2D` (for general $\mathcal{Q}^{\mathbf{k}}$
    with limiters, see `AlgorithmQk.lean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15941

open scoped BigOperators Matrix

/-! ### Discrete Total-Energy Conservation -/

section DiscreteTotalEnergyConservation

private lemma sum_mulVec_eq_zero_of_sum_col {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hcol : ∀ c', ∑ c : ι, M c c' = 0) (v : ι → ℝ) :
    ∑ c : ι, (M *ᵥ v) c = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c' _ ↦ ?_
  simp only [← Finset.sum_mul, hcol c', zero_mul]

private lemma sum_stiffness_mulVec_eq_zero_of_neg_sum_col {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hcol : ∀ c', ∑ c : ι, (-S) c c' = 0) (v : ι → ℝ) :
    ∑ c : ι, (S *ᵥ v) c = 0 := by
  have hneg := sum_mulVec_eq_zero_of_sum_col hcol v
  have hpt : ∀ c : ι, ((-S) *ᵥ v) c = -(S *ᵥ v) c := fun c ↦ by
    rw [Matrix.neg_mulVec, Pi.neg_apply]
  simp_rw [hpt, Finset.sum_neg_distrib, neg_eq_zero] at hneg
  exact hneg

private lemma sum_massMatrixQ0_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol : ℝ) (v : ι → ℝ) :
    ∑ c : ι, (massMatrixQ0 ι vol *ᵥ v) c = vol * ∑ c : ι, v c := by
  rw [massMatrixQ0_def, Matrix.smul_mulVec, Matrix.one_mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- When the discrete LDG flux vector `fluxVec j` and stiffness operator `-S` have zero total sum
across all cells, the stage-history right-hand side `discreteCorrectorRhsQ` sums to zero. -/
theorem sum_discreteCorrectorRhsQ_eq_zero {ι : Type*} [Fintype ι] {s : ℕ}
    (tab : IMEXButcherTableau s) (γ₀ : ℝ) {S : Matrix ι ι ℝ}
    (hcol : ∀ c', ∑ c : ι, (-S) c c' = 0)
    {fluxVec QStage : Fin s → ι → ℝ} (hflux : ∀ j : Fin s, ∑ c : ι, fluxVec j c = 0)
    (i : Fin s) :
    ∑ c : ι, discreteCorrectorRhsQ tab γ₀ S fluxVec QStage i c = 0 := by
  rw [discreteCorrectorRhsQ_def]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hSj : ∑ c : ι, (S *ᵥ QStage j) c = 0 :=
    sum_stiffness_mulVec_eq_zero_of_neg_sum_col hcol (QStage j)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hflux j, hSj]
  ring

/-- Whenever a corrector stage `Q` satisfies
`correctorQMatrixQ0 vol dt aii γ₀ S *ᵥ Q = (1 / dt) • (massMatrixQ0 ι vol *ᵥ Qn) + rhsQ` with
`dt ≠ 0`, `∑ c, rhsQ c = 0`, and zero column sums of `-S`, the discrete total energy
`∑ c, vol * Q c` equals `∑ c, vol * Qn c`. -/
theorem discreteCorrectorQ_conservation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vol dt aii γ₀ : ℝ} (hdt : dt ≠ 0) {S : Matrix ι ι ℝ}
    (hcol : ∀ c', ∑ c : ι, (-S) c c' = 0) {Qn rhsQ Q : ι → ℝ}
    (hrhs : ∑ c : ι, rhsQ c = 0)
    (hstep : correctorQMatrixQ0 vol dt aii γ₀ S *ᵥ Q =
      (1 / dt) • (massMatrixQ0 ι vol *ᵥ Qn) + rhsQ) :
    ∑ c : ι, vol * Q c = ∑ c : ι, vol * Qn c := by
  have hsum := congrArg (fun f : ι → ℝ ↦ ∑ c : ι, f c) hstep
  simp only [correctorQMatrixQ0_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_massMatrixQ0_mulVec,
    sum_stiffness_mulVec_eq_zero_of_neg_sum_col hcol Q, hrhs, mul_zero, sub_zero, add_zero] at hsum
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_left_cancel₀ (one_div_ne_zero hdt) hsum

/-- Discrete multi-stage total-energy conservation for `IsDiscreteHighOrderCorrectorQ0`: whenever
`dt ≠ 0`, `-S` has zero column sums, and each stage total-energy flux vector sums to zero,
`∑ c, vol * (Enext c + Tnext c) = ∑ c, vol * Qn c`. -/
theorem discreteHighOrderCorrector_conservation {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (tab : IMEXButcherTableau s) {vol dt α₀ γ₀ : ℝ} (hdt : dt ≠ 0) {S : Matrix ι ι ℝ}
    (hcol : ∀ c', ∑ c : ι, (-S) c c' = 0)
    {fluxVecG fluxVecQ σStage EStage QStage TStage : Fin s → ι → ℝ}
    (hflux : ∀ j : Fin s, ∑ c : ι, fluxVecQ j c = 0)
    {En Qn Enext Qnext Tnext : ι → ℝ}
    (hcor : IsDiscreteHighOrderCorrectorQ0 tab vol dt α₀ γ₀ S fluxVecG fluxVecQ σStage
      EStage QStage TStage En Qn Enext Qnext Tnext) :
    ∑ c : ι, vol * (Enext c + Tnext c) = ∑ c : ι, vol * Qn c := by
  rw [isDiscreteHighOrderCorrectorQ0_iff] at hcor
  rcases hcor with ⟨_, heq, hT⟩
  have hsum := congrArg (fun f : ι → ℝ ↦ ∑ c : ι, f c) heq
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_massMatrixQ0_mulVec, Finset.sum_apply, Pi.add_apply, Pi.sub_apply] at hsum
  rw [Finset.sum_comm] at hsum
  have hrhs0 : ∑ j : Fin s, ∑ c : ι, (tab.explicit.weights j * (fluxVecQ j c -
      γ₀ * (S *ᵥ QStage j) c) + tab.implicit.weights j * (γ₀ * (S *ᵥ QStage j) c)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hflux j, sum_stiffness_mulVec_eq_zero_of_neg_sum_col hcol (QStage j),
      mul_zero, sub_self, add_zero]
  rw [hrhs0] at hsum
  have hQeq : ∑ c : ι, vol * Qnext c = ∑ c : ι, vol * Qn c := by
    have hmul0 : (1 / dt) * (vol * ∑ c : ι, (Qnext c - Qn c)) = 0 := hsum
    have hmul : ∑ c : ι, vol * (Qnext c - Qn c) = 0 := by
      rw [← Finset.mul_sum]
      exact (mul_eq_zero.mp hmul0).resolve_left (one_div_ne_zero hdt)
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hmul
    linarith
  have hET : ∀ c, Enext c + Tnext c = Qnext c := fun c ↦ by rw [hT c]; ring
  simp_rw [hET]
  exact hQeq

private lemma sum_ldgFluxDivPeriodic2D_single {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (Fx Fy : ZMod Nx × ZMod Ny → ℝ) :
    ∑ c : ZMod Nx × ZMod Ny, ldgFluxDivPeriodic2D hx hy Fx Fy (Pi.single c 1) =
      ldgFluxDivPeriodic2D hx hy Fx Fy (fun _ ↦ 1) := by
  simp_rw [ldgFluxDivPeriodic2D_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private lemma sum_ldgFluxDivNeumann2D_single {Nx Ny : ℕ} (hx hy : ℝ)
    (Fx Fy : Fin Nx × Fin Ny → ℝ) :
    ∑ c : Fin Nx × Fin Ny, ldgFluxDivNeumann2D hx hy Fx Fy (Pi.single c 1) =
      ldgFluxDivNeumann2D hx hy Fx Fy (fun _ ↦ 1) := by
  simp_rw [ldgFluxDivNeumann2D_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- Assembling `fluxVec c` on a 2D periodic $\mathcal{Q}^0$ grid from unit-indicator projections of
`ldgFPeriodic2D` and `ldgCPeriodic2D` yields zero total flux residual `∑ c, fluxVec c = 0`. -/
theorem sum_fluxVec_periodic2D_eq_zero (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy κ : ℝ)
    (Dr T : ZMod Nx × ZMod Ny → ℝ) (p_vec r_vec : ZMod Nx × ZMod Ny → ℝ × ℝ)
    (fluxVec : ZMod Nx × ZMod Ny → ℝ)
    (hflux : ∀ c, fluxVec c =
      ldgFPeriodic2D hx hy κ T r_vec (Pi.single c 1) +
        ldgCPeriodic2D hx hy Dr p_vec (Pi.single c 1)) :
    ∑ c : ZMod Nx × ZMod Ny, fluxVec c = 0 := by
  simp_rw [hflux, Finset.sum_add_distrib]
  have hF : ∑ c : ZMod Nx × ZMod Ny,
      ldgFPeriodic2D hx hy κ T r_vec (Pi.single c 1) =
      ldgFPeriodic2D hx hy κ T r_vec (fun _ ↦ 1) := by
    simp_rw [ldgFPeriodic2D_def]
    exact sum_ldgFluxDivPeriodic2D_single hx hy _ _
  have hC : ∑ c : ZMod Nx × ZMod Ny, ldgCPeriodic2D hx hy Dr p_vec (Pi.single c 1) =
      ldgCPeriodic2D hx hy Dr p_vec (fun _ ↦ 1) := by
    simp_rw [ldgCPeriodic2D_def]
    exact sum_ldgFluxDivPeriodic2D_single hx hy _ _
  rw [hF, hC, ldgFPeriodic2D_const_one, ldgCPeriodic2D_const_one, add_zero]

/-- Assembling `fluxVec c` on a 2D homogeneous Neumann $\mathcal{Q}^0$ grid from unit-indicator
projections of `ldgFNeumann2D` and `ldgCNeumann2D` yields zero total flux residual
`∑ c, fluxVec c = 0`. -/
theorem sum_fluxVec_neumann2D_eq_zero (Nx Ny : ℕ) (hx hy κ : ℝ)
    (Dr T : Fin Nx × Fin Ny → ℝ) (p_vec r_vec : Fin Nx × Fin Ny → ℝ × ℝ)
    (fluxVec : Fin Nx × Fin Ny → ℝ)
    (hflux : ∀ c, fluxVec c =
      ldgFNeumann2D hx hy κ T r_vec (Pi.single c 1) +
        ldgCNeumann2D hx hy Dr p_vec (Pi.single c 1)) :
    ∑ c : Fin Nx × Fin Ny, fluxVec c = 0 := by
  simp_rw [hflux, Finset.sum_add_distrib]
  have hF : ∑ c : Fin Nx × Fin Ny,
      ldgFNeumann2D hx hy κ T r_vec (Pi.single c 1) =
      ldgFNeumann2D hx hy κ T r_vec (fun _ ↦ 1) := by
    simp_rw [ldgFNeumann2D_def]
    exact sum_ldgFluxDivNeumann2D_single hx hy _ _
  have hC : ∑ c : Fin Nx × Fin Ny, ldgCNeumann2D hx hy Dr p_vec (Pi.single c 1) =
      ldgCNeumann2D hx hy Dr p_vec (fun _ ↦ 1) := by
    simp_rw [ldgCNeumann2D_def]
    exact sum_ldgFluxDivNeumann2D_single hx hy _ _
  rw [hF, hC, ldgFNeumann2D_const_one, ldgCNeumann2D_const_one, add_zero]

end DiscreteTotalEnergyConservation

/-! ### Multi-Stage Predictor-Corrector Updating Trajectory and Energy Conservation -/

section AlgorithmStep

/-- Stage absorption cross-section history across `m + 1` IMEX stages on $\mathcal{Q}^0$ finite
elements, evaluating at initial temperature `TStage 0` for stage `0` and at predicted temperature
`Ttilde j` for stages `j ≠ 0`. -/
noncomputable def algStageSigma {ι : Type*} {m : ℕ} (z : ι → ℝ)
    (TStage Ttilde : Fin (m + 1) → ι → ℝ) (j : Fin (m + 1)) (c : ι) : ℝ :=
  absorptionCrossSection (z c) (if j = 0 then TStage 0 c else Ttilde j c)

/-- Definitional unfolding of `algStageSigma`. -/
theorem algStageSigma_def {ι : Type*} {m : ℕ} (z : ι → ℝ)
    (TStage Ttilde : Fin (m + 1) → ι → ℝ) :
    algStageSigma z TStage Ttilde = fun j c ↦
      absorptionCrossSection (z c) (if j = 0 then TStage 0 c else Ttilde j c) := by
  rfl

@[simp, grind =]
theorem algStageSigma_apply {ι : Type*} {m : ℕ} (z : ι → ℝ)
    (TStage Ttilde : Fin (m + 1) → ι → ℝ) (j : Fin (m + 1)) (c : ι) :
    algStageSigma z TStage Ttilde j c =
      absorptionCrossSection (z c) (if j = 0 then TStage 0 c else Ttilde j c) := by
  rfl

/-- Full `(m + 1)`-stage $\mathcal{Q}^0$ IMEX-LDG predictor-corrector step updating `(En, Tn)` to
`(Enext, Tnext)` with assembled stage histories `discretePredictorFE`, `discretePredictorFB`, and
`discreteCorrectorRhsQ`:
1. Initialize stage `0` to `(En, (Tn)⁴, Tn, En + Tn)`.
2. For each stage `i` with `0 < i.1`, solve `IsDiscretePredictorStageQ0` for
   `(Etilde i, Btilde i, Ttilde i)`, then solve `IsDiscreteCorrectorStageQ0` using the predicted
   cross-section `σ(z, Ttilde i)` for `(EStage i, QStage i, TStage i)` and set
   `BStage i = (TStage i)⁴`.
3. Read out `(Enext, Tnext) = (EStage (Fin.last m), TStage (Fin.last m))`. -/
def IsAlgorithmQ0Step {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (tab : IMEXButcherTableau (m + 1)) (vol dt α₀ β₀ γ₀ : ℝ)
    (S : Matrix ι ι ℝ) (z cB : ι → ℝ)
    (fluxVecG fluxVecH fluxVecQ : Fin (m + 1) → ι → ℝ)
    (En Tn Enext Tnext : ι → ℝ)
    (EStage BStage TStage QStage Etilde Btilde Ttilde : Fin (m + 1) → ι → ℝ) : Prop :=
  EStage 0 = En ∧
  BStage 0 = (fun c ↦ (Tn c) ^ 4) ∧
  TStage 0 = Tn ∧
  QStage 0 = (fun c ↦ En c + Tn c) ∧
  (∀ i : Fin (m + 1), 0 < i.1 →
    IsDiscretePredictorStageQ0 vol dt (tab.implicit.matrix i i) α₀ β₀ S z cB
      (discretePredictorFE tab vol dt α₀ S En fluxVecG
        (algStageSigma z TStage Ttilde) EStage BStage i)
      (discretePredictorFB tab vol dt β₀ S (BStage 0) fluxVecH cB EStage BStage i)
      (Etilde i) (Btilde i) (Ttilde i) ∧
    IsDiscreteCorrectorStageQ0 vol dt (tab.implicit.matrix i i) α₀ γ₀ S
      (fun c ↦ absorptionCrossSection (z c) (Ttilde i c))
      (discretePredictorFE tab vol dt α₀ S En fluxVecG
        (algStageSigma z TStage Ttilde) EStage BStage i)
      (QStage 0) (discreteCorrectorRhsQ tab γ₀ S fluxVecQ QStage i)
      (EStage i) (QStage i) (TStage i) ∧
    (∀ c, BStage i c = (TStage i c) ^ 4)) ∧
  Enext = EStage (Fin.last m) ∧
  Tnext = TStage (Fin.last m)

/-- Definitional unfolding of `IsAlgorithmQ0Step`. -/
theorem isAlgorithmQ0Step_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (tab : IMEXButcherTableau (m + 1)) (vol dt α₀ β₀ γ₀ : ℝ)
    (S : Matrix ι ι ℝ) (z cB : ι → ℝ)
    (fluxVecG fluxVecH fluxVecQ : Fin (m + 1) → ι → ℝ)
    (En Tn Enext Tnext : ι → ℝ)
    (EStage BStage TStage QStage Etilde Btilde Ttilde : Fin (m + 1) → ι → ℝ) :
    IsAlgorithmQ0Step tab vol dt α₀ β₀ γ₀ S z cB fluxVecG fluxVecH fluxVecQ
        En Tn Enext Tnext EStage BStage TStage QStage Etilde Btilde Ttilde ↔
      (EStage 0 = En ∧
      BStage 0 = (fun c ↦ (Tn c) ^ 4) ∧
      TStage 0 = Tn ∧
      QStage 0 = (fun c ↦ En c + Tn c) ∧
      (∀ i : Fin (m + 1), 0 < i.1 →
        IsDiscretePredictorStageQ0 vol dt (tab.implicit.matrix i i) α₀ β₀ S z cB
          (discretePredictorFE tab vol dt α₀ S En fluxVecG
            (algStageSigma z TStage Ttilde) EStage BStage i)
          (discretePredictorFB tab vol dt β₀ S (BStage 0) fluxVecH cB EStage BStage i)
          (Etilde i) (Btilde i) (Ttilde i) ∧
        IsDiscreteCorrectorStageQ0 vol dt (tab.implicit.matrix i i) α₀ γ₀ S
          (fun c ↦ absorptionCrossSection (z c) (Ttilde i c))
          (discretePredictorFE tab vol dt α₀ S En fluxVecG
            (algStageSigma z TStage Ttilde) EStage BStage i)
          (QStage 0) (discreteCorrectorRhsQ tab γ₀ S fluxVecQ QStage i)
          (EStage i) (QStage i) (TStage i) ∧
        (∀ c, BStage i c = (TStage i c) ^ 4)) ∧
      Enext = EStage (Fin.last m) ∧
      Tnext = TStage (Fin.last m)) := by
  rfl

/-- Exact discrete total-energy conservation of `IsAlgorithmQ0Step`: for any `(m + 1)`-stage
IMEX-RK scheme with `0 < m`, nonzero step `dt ≠ 0`, zero column sums of `-S`, and conservative
total-energy stage flux residuals `∑ c, fluxVecQ j c = 0`, total discrete energy satisfies
`∑ c, vol * (Enext c + Tnext c) = ∑ c, vol * (En c + Tn c)`. -/
theorem isAlgorithmQ0Step_total_energy_conserved {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : 0 < m) (tab : IMEXButcherTableau (m + 1)) {vol dt α₀ β₀ γ₀ : ℝ} (hdt : dt ≠ 0)
    {S : Matrix ι ι ℝ} (hcol : ∀ c', ∑ c : ι, (-S) c c' = 0)
    {z cB : ι → ℝ} {fluxVecG fluxVecH fluxVecQ : Fin (m + 1) → ι → ℝ}
    (hflux : ∀ j, ∑ c : ι, fluxVecQ j c = 0)
    {En Tn Enext Tnext : ι → ℝ}
    {EStage BStage TStage QStage Etilde Btilde Ttilde : Fin (m + 1) → ι → ℝ}
    (halg : IsAlgorithmQ0Step tab vol dt α₀ β₀ γ₀ S z cB fluxVecG fluxVecH fluxVecQ
      En Tn Enext Tnext EStage BStage TStage QStage Etilde Btilde Ttilde) :
    ∑ c : ι, vol * (Enext c + Tnext c) = ∑ c : ι, vol * (En c + Tn c) := by
  rcases halg with ⟨_, _, _, hQ0, hstages, hEout, hTout⟩
  have hlast_pos : 0 < (Fin.last m).1 := by simpa using hm
  have hcor := (hstages (Fin.last m) hlast_pos).2.1
  rw [isDiscreteCorrectorStageQ0_iff] at hcor
  rcases hcor with ⟨_, hQeq, hTeq⟩
  have hcons := discreteCorrectorQ_conservation hdt hcol
    (sum_discreteCorrectorRhsQ_eq_zero tab γ₀ hcol hflux (Fin.last m)) hQeq
  have hlhs : ∀ c, vol * (Enext c + Tnext c) = vol * QStage (Fin.last m) c := fun c ↦ by
    rw [hEout, hTout, hTeq c]
    ring
  have hrhs : ∀ c, vol * QStage 0 c = vol * (En c + Tn c) := fun c ↦ by
    rw [hQ0]
  simp_rw [hlhs]
  rw [hcons]
  exact Finset.sum_congr rfl fun c _ ↦ hrhs c

end AlgorithmStep

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete 2D homogeneous Neumann $\mathcal{Q}^0$ witness on `Fin 2 × Fin 2` with `hx = 1`,
`hy = 2`, `vol = 2`, `Δt = 1 / 2`, and `a_ii = 1 / 2` (stage `1` of `imexOrder2Tableau`),
verifying predictor M-matrix monotonicity, corrector `Q`-matrix monotonicity, and discrete
total-energy conservation. -/
theorem witness_theorem1_neumann2D_two_two :
    let z : Fin 2 × Fin 2 → ℝ := fun c ↦ if c = (0, 0) then 3 else 1
    let Ttilde : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let aii := imexOrder2Tableau.implicit.matrix 1 1
    let S := stiffnessQ0Neumann2D 2 2 1 2
    let A := predictorMatrixQ0OfTemp 2 (1 / 2) aii 1 1 S z Ttilde (fun c ↦ 4 * (z c) ^ 3)
    let KQ := correctorQMatrixQ0 2 (1 / 2) aii 1 S
    A.IsNonsingularMMatrix ∧ A.IsMonotone ∧ 0 < A.det ∧
      KQ.IsNonsingularMMatrix ∧ KQ.IsMonotone ∧
      ∀ Qn Q : Fin 2 × Fin 2 → ℝ, KQ *ᵥ Q = (1 / (1 / 2 : ℝ)) • (massMatrixQ0 _ 2 *ᵥ Qn) →
        ∑ c : Fin 2 × Fin 2, (2 : ℝ) * Q c = ∑ c : Fin 2 × Fin 2, (2 : ℝ) * Qn c := by
  intro z Ttilde aii S A KQ
  have haii : 0 ≤ aii := imexOrder2Tableau_implicit_diag_nonneg 1
  have hz : ∀ c, 0 ≤ z c := fun c ↦ by dsimp [z]; split_ifs <;> norm_num
  have hT : ∀ c, 0 < Ttilde c := fun _ ↦ one_pos
  have h2d := predictorMatrixQ0Neumann2D_isNonsingularMMatrix 2 2 (hx := (1 : ℝ)) (hy := (2 : ℝ))
    (dt := (1 / 2 : ℝ)) (aii := aii) one_pos two_pos (by norm_num) haii one_pos.le one_pos.le hz hT
  have hKQ := correctorQMatrixQ0_isNonsingularMMatrix (vol := 2) (dt := 1 / 2) (aii := aii)
    (γ₀ := 1) two_pos (by norm_num) haii one_pos.le
    (isZMatrix_neg_stiffnessQ0Neumann2D 2 2 one_pos two_pos)
    (neg_stiffnessQ0Neumann2D_diag_nonneg 2 2 one_pos two_pos)
    (isRowDiagDominant_neg_stiffnessQ0Neumann2D 2 2 one_pos two_pos)
  refine ⟨by simpa [A, S] using h2d.1, by simpa [A, S] using h2d.2.1,
    by simpa [A, S] using h2d.1.det_pos, hKQ.1, hKQ.2, fun Qn Q hstep ↦ ?_⟩
  refine discreteCorrectorQ_conservation (dt := (1 / 2 : ℝ)) (aii := aii) (γ₀ := 1) (rhsQ := 0)
    (by norm_num) (sum_col_neg_stiffnessQ0Neumann2D 2 2 1 2) (by simp)
    (by simpa [KQ, S, add_zero] using hstep)

private lemma mulVec_const_eq_zero_of_neg_sum_row {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hrow : ∀ c, ∑ c' : ι, (-S) c c' = 0) (k : ℝ) :
    S *ᵥ (fun _ ↦ k) = 0 := by
  ext c
  have hsum : ∑ c' : ι, S c c' = 0 := by
    have h := hrow c
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, neg_eq_zero] at h
    exact h
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_mul, hsum, zero_mul]

private lemma massMatrixQ0_mulVec_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vol k : ℝ) :
    massMatrixQ0 ι vol *ᵥ (fun _ ↦ k) = fun _ ↦ vol * k := by
  rw [massMatrixQ0_def, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

private lemma diagonal_const_mulVec_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d k : ℝ) :
    Matrix.diagonal (fun _ : ι ↦ d) *ᵥ (fun _ ↦ k) = fun _ ↦ d * k := by
  ext c
  rw [Matrix.mulVec_diagonal]

private lemma sixteen_rpow_quarter : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma ldgFluxes_zero_grad_periodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (hx hy κ : ℝ) (Dr T μ : ZMod Nx × ZMod Ny → ℝ) :
    ldgCPeriodic2D hx hy Dr 0 μ = 0 ∧
      ldgFPeriodic2D hx hy κ T 0 μ = 0 ∧
      ldgDPeriodic2D hx hy κ T 0 μ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ldgCPeriodic2D_def, ldgFluxDivPeriodic2D_def]; simp
  · rw [ldgFPeriodic2D_def, ldgFluxDivPeriodic2D_def]; simp
  · rw [ldgDPeriodic2D_def, ldgFluxDivPeriodic2D_def]; simp

/-- Exact rational non-equilibrium 2D periodic $\mathcal{Q}^0$ witness for `IsAlgorithmQ0Step` on
`ZMod 2 × ZMod 2` with `imexOrder1Tableau`, `hx = 1, hy = 2, vol = 2`, `dt = 8 / 349`,
`α₀ = β₀ = γ₀ = κ = 1`, `z = 1`, `cB = 4`, genuine assembled LDG fluxes from zero discrete
gradients of spatially uniform non-equilibrium positive initial data `En = 2881 / 16` and
`Tn = 1`, verifying jointly:
1. Full predictor-corrector satisfaction of `IsAlgorithmQ0Step` with `Etilde 1 = 5747 / 32`,
   `Btilde 1 = 16`, `Ttilde 1 = 2`, `EStage 1 = 2873 / 16`, `QStage 1 = 2897 / 16`,
   `TStage 1 = 3 / 2`, and `BStage 1 = 81 / 16`.
2. Strict thermal non-equilibrium `En (0, 0) ≠ (Tn (0, 0)) ^ 4`.
3. Non-conservation of total energy in the predictor step
   `Etilde 1 (0, 0) + Ttilde 1 (0, 0) ≠ En (0, 0) + Tn (0, 0)`.
4. Exact conservation of total discrete energy in the corrector output
   `∑ c, 2 * (2873 / 16 + 3 / 2) = ∑ c, 2 * (En c + Tn c)`. -/
theorem witness_algorithmQ0Step_nonEquilibrium_periodic2D :
    let S := stiffnessQ0Periodic2D 2 2 1 2
    let z : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ 1
    let cB : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ 4
    let En : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ 2881 / 16
    let Tn : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ 1
    let Dr : ZMod 2 × ZMod 2 → ℝ := fun c ↦
      fluxLimitedDiffusion (absorptionCrossSection (z c) (Tn c)) (En c) 0
    let fluxVecG : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun _ c ↦
      ldgCPeriodic2D 1 2 Dr 0 (Pi.single c 1)
    let fluxVecH : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun _ c ↦
      ldgDPeriodic2D 1 2 1 Tn 0 (Pi.single c 1)
    let fluxVecQ : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun _ c ↦
      ldgFPeriodic2D 1 2 1 Tn 0 (Pi.single c 1) + ldgCPeriodic2D 1 2 Dr 0 (Pi.single c 1)
    let EStage : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun i _ ↦ if i = 0 then 2881 / 16 else 2873 / 16
    let BStage : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 81 / 16
    let TStage : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 3 / 2
    let QStage : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun _ _ ↦ 2897 / 16
    let Etilde : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun i _ ↦ if i = 0 then 2881 / 16 else 5747 / 32
    let Btilde : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 16
    let Ttilde : Fin 2 → ZMod 2 × ZMod 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 2
    IsAlgorithmQ0Step imexOrder1Tableau 2 (8 / 349) 1 1 1 S z cB
        fluxVecG fluxVecH fluxVecQ En Tn (fun _ ↦ 2873 / 16) (fun _ ↦ 3 / 2)
        EStage BStage TStage QStage Etilde Btilde Ttilde ∧
      En (0, 0) ≠ (Tn (0, 0)) ^ 4 ∧
      Etilde 1 (0, 0) + Ttilde 1 (0, 0) ≠ En (0, 0) + Tn (0, 0) ∧
      ∑ _ : ZMod 2 × ZMod 2, (2 : ℝ) * ((2873 / 16 : ℝ) + 3 / 2) =
        ∑ c : ZMod 2 × ZMod 2, (2 : ℝ) * (En c + Tn c) := by
  intro S z cB En Tn Dr fluxVecG fluxVecH fluxVecQ EStage BStage TStage QStage Etilde Btilde Ttilde
  have hSconst : ∀ k : ℝ, S *ᵥ (fun _ ↦ k) = 0 :=
    mulVec_const_eq_zero_of_neg_sum_row (sum_row_neg_stiffnessQ0Periodic2D 2 2 1 2)
  have hfluxG0 : ∀ j : Fin 2, fluxVecG j = 0 := fun _ ↦
    funext fun c ↦ (ldgFluxes_zero_grad_periodic2D 1 2 1 Dr Tn (Pi.single c 1)).1
  have hfluxH0 : ∀ j : Fin 2, fluxVecH j = 0 := fun _ ↦
    funext fun c ↦ (ldgFluxes_zero_grad_periodic2D 1 2 1 Dr Tn (Pi.single c 1)).2.2
  have hfluxQ0 : ∀ j : Fin 2, fluxVecQ j = 0 := fun _ ↦ funext fun c ↦ by
    have hf := ldgFluxes_zero_grad_periodic2D 1 2 1 Dr Tn (Pi.single c 1)
    dsimp [fluxVecQ]
    rw [hf.2.1, hf.1, add_zero]
  have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {(0 : Fin 2)} := by
    ext j; fin_cases j <;> simp
  have hE0 : EStage 0 = En := rfl
  have hB0 : BStage 0 = fun _ ↦ 1 := rfl
  have hFE1 : discretePredictorFE imexOrder1Tableau 2 (8 / 349) 1 S En fluxVecG
      (algStageSigma z TStage Ttilde) EStage BStage 1 = fun _ ↦ 1005469 / 64 := by
    rw [discretePredictorFE_def, discretePredictorRhsE_def, hfilt, Finset.sum_singleton,
      imexOrder1Tableau_def, ars111Tableau_explicit_matrix_one_zero,
      ars111Tableau_implicit_matrix_one_zero, zero_smul, add_zero, one_smul,
      hfluxG0 0, hE0, show En = fun _ ↦ (2881 / 16 : ℝ) from rfl, hSconst,
      massMatrixQ0_mulVec_const]
    ext c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    norm_num
  have hFB1 : discretePredictorFB imexOrder1Tableau 2 (8 / 349) 1 S (BStage 0) fluxVecH cB
      EStage BStage 1 = fun _ ↦ 349 / 4 := by
    rw [discretePredictorFB_def, discretePredictorRhsB_def, hfilt, Finset.sum_singleton,
      imexOrder1Tableau_def, ars111Tableau_explicit_matrix_one_zero,
      ars111Tableau_implicit_matrix_one_zero, zero_smul, add_zero, one_smul,
      hfluxH0 0, hB0, hSconst, massMatrixQ0_mulVec_const]
    ext c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    norm_num
  have hrhsQ1 : discreteCorrectorRhsQ imexOrder1Tableau 1 S fluxVecQ QStage 1 = 0 := by
    rw [discreteCorrectorRhsQ_def, hfilt, Finset.sum_singleton, imexOrder1Tableau_def,
      ars111Tableau_explicit_matrix_one_zero, ars111Tableau_implicit_matrix_one_zero,
      zero_smul, add_zero, one_smul, hfluxQ0 0, show QStage 0 = fun _ ↦ (2897 / 16 : ℝ) from rfl,
      hSconst, smul_zero, sub_zero]
  have haii : imexOrder1Tableau.implicit.matrix 1 1 = 1 := by
    rw [imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_one]
  have hσ1 : (fun c : ZMod 2 × ZMod 2 ↦ absorptionCrossSection (z c) (Ttilde 1 c)) =
      fun _ ↦ (1 / 8 : ℝ) := by
    ext c
    change absorptionCrossSection 1 2 = 1 / 8
    rw [absorptionCrossSection_def]
    norm_num
  have halg : IsAlgorithmQ0Step imexOrder1Tableau 2 (8 / 349) 1 1 1 S z cB
      fluxVecG fluxVecH fluxVecQ En Tn (fun _ ↦ 2873 / 16) (fun _ ↦ 3 / 2)
      EStage BStage TStage QStage Etilde Btilde Ttilde := by
    rw [isAlgorithmQ0Step_iff]
    refine ⟨rfl, by ext c; dsimp [BStage, Tn]; norm_num, rfl,
      by ext c; dsimp [QStage, En, Tn]; norm_num, ?_, rfl, rfl⟩
    intro i hi
    have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    rw [haii, hFE1, hFB1, hrhsQ1, isDiscretePredictorStageQ0_iff_blocks,
      isDiscreteCorrectorStageQ0_iff, hσ1]
    have hEt1 : Etilde 1 = fun _ ↦ (5747 / 32 : ℝ) := rfl
    have hBt1 : Btilde 1 = fun _ ↦ (16 : ℝ) := rfl
    have hTt1 : Ttilde 1 = fun _ ↦ (2 : ℝ) := rfl
    have hE1 : EStage 1 = fun _ ↦ (2873 / 16 : ℝ) := rfl
    have hQ1 : QStage 1 = fun _ ↦ (2897 / 16 : ℝ) := rfl
    have hT1 : TStage 1 = fun _ ↦ (3 / 2 : ℝ) := rfl
    have hcB : (fun c : ZMod 2 × ZMod 2 ↦ (2 : ℝ) * cB c) = fun _ ↦ (8 : ℝ) := by
      ext c; dsimp [cB]; norm_num
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hEt1, hBt1, predictorBlock11_def, predictorBlock12_def, absorptionMatrixQ0_def]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        massMatrixQ0_mulVec_const, hSconst, smul_zero, sub_zero, diagonal_const_mulVec_const]
      ext c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num
    · rw [hEt1, hBt1, predictorBlock21_def, predictorBlock22_def, hcB]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        massMatrixQ0_mulVec_const, hSconst, smul_zero, sub_zero, diagonal_const_mulVec_const]
      ext c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num
    · intro c; rw [hTt1, hBt1]; exact sixteen_rpow_quarter.symm
    · rw [hE1, hT1, correctorEMatrixQ0_def, predictorBlock11_def, predictorBlock12_def,
        absorptionMatrixQ0_def]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        massMatrixQ0_mulVec_const, hSconst, smul_zero, sub_zero, diagonal_const_mulVec_const]
      ext c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num
    · rw [hQ1, correctorQMatrixQ0_def]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, massMatrixQ0_mulVec_const,
        hSconst, smul_zero, sub_zero, add_zero]
    · intro c; rw [hT1, hQ1, hE1]; norm_num
    · intro c; change (81 / 16 : ℝ) = (3 / 2 : ℝ) ^ 4; norm_num
  have hcons := isAlgorithmQ0Step_total_energy_conserved Nat.one_pos imexOrder1Tableau
    (by norm_num : (8 / 349 : ℝ) ≠ 0) (sum_col_neg_stiffnessQ0Periodic2D 2 2 1 2)
    (fun j ↦ by rw [hfluxQ0 j]; simp) halg
  refine ⟨halg, ?_, ?_, hcons⟩
  · dsimp [En, Tn]; norm_num
  · change (5747 / 32 : ℝ) + 2 ≠ 2881 / 16 + 1; norm_num

end NonVacuityWitnesses

/-! ### General $\mathcal{Q}^{\mathbf{k}}$ Discrete Total-Energy Conservation -/

section GeneralQkConservation

/-- When the explicit total-energy flux functional `opE j` and the LDG divergence operator `ldgL`
vanish against the constant function `1`, `variationalCorrectorRhsQQk` vanishes against `1`. -/
theorem variationalCorrectorRhsQQk_const_one_eq_zero {ι : Type*} {k₁ k₂ : Fin 3} {s : ℕ}
    (tab : IMEXButcherTableau s) (γ₀ : ℝ)
    (ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (hL : ∀ w, ldgL w (fun _ ↦ constQkCellCoeff 1) = 0)
    (opE : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ)
    (hopE : ∀ j, opE j (fun _ ↦ constQkCellCoeff 1) = 0)
    (wStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) (i : Fin s) :
    variationalCorrectorRhsQQk tab ldgL γ₀ opE wStage i (fun _ ↦ constQkCellCoeff 1) = 0 := by
  rw [variationalCorrectorRhsQQk_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hopE j, hL (wStage j), mul_zero, sub_zero, mul_zero, mul_zero, add_zero]

/-- Stage total-energy conservation for `IsVariationalCorrectorStageQk` over any degree
`(k₁, k₂) : Fin 3 × Fin 3`: when `0 < hx`, `0 < hy`, `dt ≠ 0`, `ldgL w 1 = 0`, and `rhsQ 1 = 0`,
total energy `∑ c, (hx * hy) * (E c (0, 0) + T c (0, 0))` equals `∑ c, (hx * hy) * Qn c (0, 0)`. -/
theorem variationalCorrectorStageQk_conservation {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    {hx hy dt aii α₀ γ₀ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hdt : dt ≠ 0)
    {ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ}
    {ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ}
    {σPred : ι → ℝ × ℝ → ℝ} {rhsE rhsQ : (ι → QkCellCoeff k₁ k₂) → ℝ}
    {En Qn E Q T : ι → QkCellCoeff k₁ k₂} {p w : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    (hL : ldgL w (fun _ ↦ constQkCellCoeff 1) = 0)
    (hrhsQ : rhsQ (fun _ ↦ constQkCellCoeff 1) = 0)
    (hstage : IsVariationalCorrectorStageQk hx hy ldgK ldgL dt aii α₀ γ₀ σPred
      rhsE rhsQ En Qn E Q T p w) :
    ∑ c : ι, (hx * hy) * (E c (0, 0) + T c (0, 0)) = ∑ c : ι, (hx * hy) * Qn c (0, 0) := by
  rw [isVariationalCorrectorStageQk_def] at hstage
  rcases hstage with ⟨_, hQ, hT, _, _⟩
  have h1 := hQ (fun _ ↦ constQkCellCoeff 1)
  rw [hL, mul_zero, mul_zero, hrhsQ, add_zero, l2InnerQk_const_one hhx hhy] at h1
  have hdiff : ∑ c : ι, (hx * hy) * (Q c (0, 0) - Qn c (0, 0)) = 0 :=
    (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero hdt)
  have hQeq : ∑ c : ι, (hx * hy) * Q c (0, 0) = ∑ c : ι, (hx * hy) * Qn c (0, 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
    linarith
  have hET : ∀ c, (hx * hy) * (E c (0, 0) + T c (0, 0)) = (hx * hy) * Q c (0, 0) := fun c ↦ by
    rw [hT]; ring
  simp_rw [hET]
  exact hQeq

/-- Multi-stage total-energy conservation for `IsVariationalHighOrderCorrectorQk` over any degree
`(k₁, k₂) : Fin 3 × Fin 3`: when `0 < hx`, `0 < hy`, `dt ≠ 0`, `opE j 1 = 0`, and `ldgL _ 1 = 0`,
`∑ c, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) = ∑ c, (hx * hy) * Qn c (0, 0)`. -/
theorem variationalHighOrderCorrectorQk_conservation {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    {s : ℕ} (tab : IMEXButcherTableau s) {hx hy dt α₀ γ₀ : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hdt : dt ≠ 0)
    {ldgK : (ι → QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → ℝ}
    {ldgL : (ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) → (ι → QkCellCoeff k₁ k₂) → ℝ}
    (hL : ∀ w, ldgL w (fun _ ↦ constQkCellCoeff 1) = 0)
    {opG opE : Fin s → (ι → QkCellCoeff k₁ k₂) → ℝ}
    (hopE : ∀ j, opE j (fun _ ↦ constQkCellCoeff 1) = 0)
    {σStage : Fin s → ι → ℝ × ℝ → ℝ}
    {EStage TStage : Fin s → ι → QkCellCoeff k₁ k₂}
    {pStage wStage : Fin s → ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    {En Qn Enext Qnext Tnext : ι → QkCellCoeff k₁ k₂}
    {pnext wnext : ι → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    (hcor : IsVariationalHighOrderCorrectorQk tab hx hy ldgK ldgL dt α₀ γ₀ opG opE σStage
      EStage TStage pStage wStage En Qn Enext Qnext Tnext pnext wnext) :
    ∑ c : ι, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) = ∑ c : ι, (hx * hy) * Qn c (0, 0) := by
  rw [isVariationalHighOrderCorrectorQk_def] at hcor
  rcases hcor with ⟨_, hQ, hT, _, _⟩
  have h1 := hQ (fun _ ↦ constQkCellCoeff 1)
  rw [l2InnerQk_const_one hhx hhy] at h1
  have hrhs0 : ∑ j : Fin s, (tab.explicit.weights j * (opE j (fun _ ↦ constQkCellCoeff 1) -
      γ₀ * ldgL (wStage j) (fun _ ↦ constQkCellCoeff 1)) +
      tab.implicit.weights j * (γ₀ * ldgL (wStage j) (fun _ ↦ constQkCellCoeff 1))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hopE j, hL (wStage j), mul_zero, sub_zero, mul_zero, mul_zero, add_zero]
  rw [hrhs0] at h1
  have hdiff : ∑ c : ι, (hx * hy) * (Qnext c (0, 0) - Qn c (0, 0)) = 0 :=
    (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero hdt)
  have hQeq : ∑ c : ι, (hx * hy) * Qnext c (0, 0) = ∑ c : ι, (hx * hy) * Qn c (0, 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
    linarith
  have hET : ∀ c, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) = (hx * hy) * Qnext c (0, 0) :=
    fun c ↦ by rw [hT]; ring
  simp_rw [hET]
  exact hQeq

/-- Multi-stage $\mathcal{Q}^{\mathbf{k}}$ total-energy conservation on a 2D periodic grid with
assembled `periodic2DQkOpE` and `ldgLPeriodic2DQk`. -/
theorem variationalHighOrderCorrectorPeriodic2DQk_conservation {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} {s : ℕ} (tab : IMEXButcherTableau s) {hx hy dt α₀ γ₀ κ : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hdt : dt ≠ 0)
    (Dr : Fin s → ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (TFlux : Fin s → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (rFlux pFlux : Fin s → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    {opG : Fin s → (ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) → ℝ}
    {σStage : Fin s → ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ}
    {EStage TStage : Fin s → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂}
    {pStage wStage : Fin s → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    {En Qn Enext Qnext Tnext : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂}
    {pnext wnext : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    (hcor : IsVariationalHighOrderCorrectorQk tab hx hy
      (ldgKPeriodic2DQk hx hy) (ldgLPeriodic2DQk hx hy) dt α₀ γ₀ opG
      (fun j ↦ periodic2DQkOpE hx hy κ (Dr j) (TFlux j) (rFlux j) (pFlux j)) σStage
      EStage TStage pStage wStage En Qn Enext Qnext Tnext pnext wnext) :
    ∑ c : ZMod Nx × ZMod Ny, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) =
      ∑ c : ZMod Nx × ZMod Ny, (hx * hy) * Qn c (0, 0) :=
  variationalHighOrderCorrectorQk_conservation tab hhx hhy hdt
    (fun w ↦ ldgLPeriodic2DQk_const_one hx hy w)
    (fun j ↦ periodic2DQkOpE_const_one hx hy κ (Dr j) (TFlux j) (rFlux j) (pFlux j)) hcor

/-- Multi-stage $\mathcal{Q}^{\mathbf{k}}$ total-energy conservation on a 2D homogeneous Neumann
grid with assembled `neumann2DQkOpE` and `ldgLNeumann2DQk`. -/
theorem variationalHighOrderCorrectorNeumann2DQk_conservation {Nx Ny : ℕ}
    {k₁ k₂ : Fin 3} {s : ℕ} (tab : IMEXButcherTableau s) {hx hy dt α₀ γ₀ κ : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hdt : dt ≠ 0)
    (Dr : Fin s → Fin Nx × Fin Ny → ℝ × ℝ → ℝ)
    (TFlux : Fin s → Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (rFlux pFlux : Fin s → Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    {opG : Fin s → (Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) → ℝ}
    {σStage : Fin s → Fin Nx × Fin Ny → ℝ × ℝ → ℝ}
    {EStage TStage : Fin s → Fin Nx × Fin Ny → QkCellCoeff k₁ k₂}
    {pStage wStage : Fin s → Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    {En Qn Enext Qnext Tnext : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂}
    {pnext wnext : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    (hcor : IsVariationalHighOrderCorrectorQk tab hx hy
      (ldgKNeumann2DQk hx hy) (ldgLNeumann2DQk hx hy) dt α₀ γ₀ opG
      (fun j ↦ neumann2DQkOpE hx hy κ (Dr j) (TFlux j) (rFlux j) (pFlux j)) σStage
      EStage TStage pStage wStage En Qn Enext Qnext Tnext pnext wnext) :
    ∑ c : Fin Nx × Fin Ny, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) =
      ∑ c : Fin Nx × Fin Ny, (hx * hy) * Qn c (0, 0) :=
  variationalHighOrderCorrectorQk_conservation tab hhx hhy hdt
    (fun w ↦ ldgLNeumann2DQk_const_one hx hy w)
    (fun j ↦ neumann2DQkOpE_const_one hx hy κ (Dr j) (TFlux j) (rFlux j) (pFlux j)) hcor

/-- First-order $\mathcal{Q}^{\mathbf{k}}$ total-energy conservation on a 2D periodic grid. -/
theorem variationalFirstOrderCorrectorPeriodic2DQk_conservation {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} {hx hy dt α₀ γ₀ κ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hdt : dt ≠ 0)
    (Dr : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ) (TFlux : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (rFlux pFlux : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    {σPred : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ}
    {opG : (ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) → ℝ}
    {En Qn : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂}
    {pn wn : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    {Enext Qnext Tnext : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂}
    {pnext wnext : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    (hcor : IsVariationalFirstOrderCorrectorQk hx hy
      (ldgKPeriodic2DQk hx hy) (ldgLPeriodic2DQk hx hy) dt α₀ γ₀ σPred opG
      (periodic2DQkOpE hx hy κ Dr TFlux rFlux pFlux) En Qn pn wn Enext Qnext Tnext pnext wnext) :
    ∑ c : ZMod Nx × ZMod Ny, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) =
      ∑ c : ZMod Nx × ZMod Ny, (hx * hy) * Qn c (0, 0) := by
  have hst := (isVariationalFirstOrderCorrectorQk_iff_stage hx hy
    (ldgKPeriodic2DQk hx hy) (ldgLPeriodic2DQk hx hy) dt α₀ γ₀ σPred opG
    (periodic2DQkOpE hx hy κ Dr TFlux rFlux pFlux) En Qn pn wn
    Enext Qnext Tnext pnext wnext).mp hcor
  refine variationalCorrectorStageQk_conservation hhx hhy hdt
    (ldgLPeriodic2DQk_const_one hx hy wnext) ?_ hst
  exact variationalCorrectorRhsQQk_const_one_eq_zero imexOrder1Tableau γ₀
    (ldgLPeriodic2DQk hx hy) (fun w ↦ ldgLPeriodic2DQk_const_one hx hy w) _
    (fun _ ↦ periodic2DQkOpE_const_one hx hy κ Dr TFlux rFlux pFlux) _ 1

/-- First-order $\mathcal{Q}^{\mathbf{k}}$ total-energy conservation on a 2D homogeneous Neumann
grid. -/
theorem variationalFirstOrderCorrectorNeumann2DQk_conservation {Nx Ny : ℕ}
    {k₁ k₂ : Fin 3} {hx hy dt α₀ γ₀ κ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hdt : dt ≠ 0)
    (Dr : Fin Nx × Fin Ny → ℝ × ℝ → ℝ) (TFlux : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (rFlux pFlux : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    {σPred : Fin Nx × Fin Ny → ℝ × ℝ → ℝ}
    {opG : (Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) → ℝ}
    {En Qn : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂}
    {pn wn : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    {Enext Qnext Tnext : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂}
    {pnext wnext : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    (hcor : IsVariationalFirstOrderCorrectorQk hx hy
      (ldgKNeumann2DQk hx hy) (ldgLNeumann2DQk hx hy) dt α₀ γ₀ σPred opG
      (neumann2DQkOpE hx hy κ Dr TFlux rFlux pFlux) En Qn pn wn Enext Qnext Tnext pnext wnext) :
    ∑ c : Fin Nx × Fin Ny, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) =
      ∑ c : Fin Nx × Fin Ny, (hx * hy) * Qn c (0, 0) := by
  have hst := (isVariationalFirstOrderCorrectorQk_iff_stage hx hy
    (ldgKNeumann2DQk hx hy) (ldgLNeumann2DQk hx hy) dt α₀ γ₀ σPred opG
    (neumann2DQkOpE hx hy κ Dr TFlux rFlux pFlux) En Qn pn wn
    Enext Qnext Tnext pnext wnext).mp hcor
  refine variationalCorrectorStageQk_conservation hhx hhy hdt
    (ldgLNeumann2DQk_const_one hx hy wnext) ?_ hst
  exact variationalCorrectorRhsQQk_const_one_eq_zero imexOrder1Tableau γ₀
    (ldgLNeumann2DQk hx hy) (fun w ↦ ldgLNeumann2DQk_const_one hx hy w) _
    (fun _ ↦ neumann2DQkOpE_const_one hx hy κ Dr TFlux rFlux pFlux) _ 1

end GeneralQkConservation

/-! ### Modal Projection and $\mathcal{Q}^1$ PP / TVB Limiter Integration -/

section QkLimiterOperators

/-- Orthogonal $L^2$ projection of a local cell function `f : ℝ → ℝ → ℝ` on
`(-hx / 2, hx / 2) × (-hy / 2, hy / 2)` onto modal $\mathcal{Q}^{\mathbf{k}}$ coefficients
`QkCellCoeff k₁ k₂`. -/
noncomputable def projectLocalToQk {k₁ k₂ : Fin 3} (hx hy : ℝ) (f : ℝ → ℝ → ℝ) :
    QkCellCoeff k₁ k₂ :=
  fun mn ↦
    (1 / (cellNormSq1D hx ⟨mn.1.1, by omega⟩ * cellNormSq1D hy ⟨mn.2.1, by omega⟩)) *
      ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        f ξ η * cellBasis2D 0 0 hx hy ⟨mn.1.1, by omega⟩ ⟨mn.2.1, by omega⟩ (ξ, η)

/-- Definitional unfolding of `projectLocalToQk`. -/
theorem projectLocalToQk_def {k₁ k₂ : Fin 3} (hx hy : ℝ) (f : ℝ → ℝ → ℝ) :
    projectLocalToQk (k₁ := k₁) (k₂ := k₂) hx hy f =
      fun mn ↦
        (1 / (cellNormSq1D hx ⟨mn.1.1, by omega⟩ * cellNormSq1D hy ⟨mn.2.1, by omega⟩)) *
          ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
            f ξ η * cellBasis2D 0 0 hx hy ⟨mn.1.1, by omega⟩ ⟨mn.2.1, by omega⟩ (ξ, η) := by
  rfl

/-- The `(0, 0)` modal coefficient of `projectLocalToQk hx hy f` equals the exact cell average
`(1 / (hx * hy)) * ∫∫ f`. -/
theorem projectLocalToQk_mean {k₁ k₂ : Fin 3} (hx hy : ℝ) (f : ℝ → ℝ → ℝ) :
    (projectLocalToQk (k₁ := k₁) (k₂ := k₂) hx hy f) (0, 0) =
      (1 / (hx * hy)) * ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2), f ξ η := by
  rw [projectLocalToQk]
  have hx0 : cellNormSq1D hx ⟨(0 : Fin (k₁.1 + 1)).1, by omega⟩ = hx := cellNormSq1D_zero hx
  have hy0 : cellNormSq1D hy ⟨(0 : Fin (k₂.1 + 1)).1, by omega⟩ = hy := cellNormSq1D_zero hy
  have h0x : (⟨(0 : Fin (k₁.1 + 1)).1, by omega⟩ : Fin 3) = 0 := rfl
  have h0y : (⟨(0 : Fin (k₂.1 + 1)).1, by omega⟩ : Fin 3) = 0 := rfl
  have hb0 : ∀ q : ℝ × ℝ,
      cellBasis2D 0 0 hx hy ⟨(0 : Fin (k₁.1 + 1)).1, by omega⟩
        ⟨(0 : Fin (k₂.1 + 1)).1, by omega⟩ q = 1 := fun q ↦ by
    rw [h0x, h0y, cellBasis2D_apply, cellBasis1D_zero, cellBasis1D_zero, mul_one]
  simp only [hb0, mul_one]
  rw [hx0, hy0]

/-- Explicit bilinear expansion of `evalLocalQk hx hy u (ξ, η)` for `u : QkCellCoeff 1 1`. -/
theorem evalLocalQk_q1 (hx hy : ℝ) (u : QkCellCoeff 1 1) (ξ η : ℝ) :
    evalLocalQk hx hy u (ξ, η) =
      u (0, 0) + u (1, 0) * (ξ / hx) + u (0, 1) * (η / hy) +
        u (1, 1) * (ξ / hx) * (η / hy) := by
  rw [evalLocalQk_def, Fintype.sum_prod_type]
  change ∑ m : Fin 2, ∑ n : Fin 2,
    u (m, n) * cellBasis2D 0 0 hx hy ⟨m.1, by omega⟩ ⟨n.1, by omega⟩ (ξ, η) = _
  have h0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 3) = 1 := rfl
  simp only [Fin.sum_univ_two, h0, h1, cellBasis2D_apply, cellBasis1D_zero, cellBasis1D_one,
    sub_zero]
  ring

private lemma intervalIntegral_symmetric_linear (h : ℝ) :
    (∫ x in (-h / 2)..(h / 2), x / h) = 0 := by
  have hxint : (∫ x in (-h / 2)..(h / 2), x) = 0 := by rw [integral_id]; ring
  calc
    (∫ x in (-h / 2)..(h / 2), x / h) = (∫ x in (-h / 2)..(h / 2), x) / h :=
      intervalIntegral.integral_div h (fun x ↦ x)
    _ = 0 / h := by rw [hxint]
    _ = 0 := zero_div h

private lemma evalLocalQk_q1_integral {hx hy : ℝ} (u : QkCellCoeff 1 1) :
    (∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
      evalLocalQk hx hy u (ξ, η)) = hx * hy * u (0, 0) := by
  simp_rw [evalLocalQk_q1]
  have hinner : ∀ ξ : ℝ, (∫ η in (-hy / 2)..(hy / 2),
      (u (0, 0) + u (1, 0) * (ξ / hx) + u (0, 1) * (η / hy) +
        u (1, 1) * (ξ / hx) * (η / hy))) =
      hy * (u (0, 0) + u (1, 0) * (ξ / hx)) := fun ξ ↦ by
    let a : ℝ := u (0, 0) + u (1, 0) * (ξ / hx)
    let b : ℝ := u (0, 1) + u (1, 1) * (ξ / hx)
    have hsplit : (fun η ↦ u (0, 0) + u (1, 0) * (ξ / hx) + u (0, 1) * (η / hy) +
        u (1, 1) * (ξ / hx) * (η / hy)) = fun η ↦ a + b * (η / hy) := funext fun η ↦ by
      dsimp [a, b]; ring
    rw [hsplit]
    have hadd := intervalIntegral.integral_add (a := -hy / 2) (b := hy / 2)
      (μ := MeasureTheory.volume) (f := fun _ ↦ a) (g := fun η ↦ b * (η / hy))
      intervalIntegrable_const (((continuous_id'.div_const hy).const_mul b).intervalIntegrable _ _)
    rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral_symmetric_linear hy, mul_zero,
      add_zero, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [a]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have haddx := intervalIntegral.integral_add (a := -hx / 2) (b := hx / 2)
    (μ := MeasureTheory.volume) (f := fun _ ↦ u (0, 0)) (g := fun ξ ↦ u (1, 0) * (ξ / hx))
    intervalIntegrable_const
    (((continuous_id'.div_const hx).const_mul (u (1, 0))).intervalIntegrable _ _)
  rw [haddx, intervalIntegral.integral_const_mul, intervalIntegral_symmetric_linear hx, mul_zero,
    add_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- 2D positivity-preserving limiter `ppLimiter2D` projected onto modal $\mathcal{Q}^1$
coefficients `QkCellCoeff 1 1`. -/
noncomputable def applyPPLimiter2DQ1 {ι : Type*} (hx hy : ℝ) (pts : Finset (ℝ × ℝ))
    (uCold : ℝ) (u : ι → QkCellCoeff 1 1) (c : ι) : QkCellCoeff 1 1 :=
  projectLocalToQk hx hy
    (ppLimiter2D 0 0 hx hy (u c (0, 0)) (u c (1, 0)) (u c (0, 1)) uCold pts
      (fun ξ η ↦ evalLocalQk hx hy (u c) (ξ, η)))

/-- Definitional unfolding of `applyPPLimiter2DQ1`. -/
theorem applyPPLimiter2DQ1_def {ι : Type*} (hx hy : ℝ) (pts : Finset (ℝ × ℝ))
    (uCold : ℝ) (u : ι → QkCellCoeff 1 1) (c : ι) :
    applyPPLimiter2DQ1 hx hy pts uCold u c =
      projectLocalToQk hx hy
        (ppLimiter2D 0 0 hx hy (u c (0, 0)) (u c (1, 0)) (u c (0, 1)) uCold pts
          (fun ξ η ↦ evalLocalQk hx hy (u c) (ξ, η))) := by
  rfl

/-- Whenever `uCold ≤ u c (0, 0)` and `0 < hx, 0 < hy`, `applyPPLimiter2DQ1` exactly conserves
the cell average `(0, 0)` modal coefficient. -/
theorem applyPPLimiter2DQ1_conserves_mean {ι : Type*} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (pts : Finset (ℝ × ℝ)) {uCold : ℝ} {u : ι → QkCellCoeff 1 1} {c : ι}
    (havg : uCold ≤ u c (0, 0)) :
    applyPPLimiter2DQ1 hx hy pts uCold u c (0, 0) = u c (0, 0) := by
  rw [applyPPLimiter2DQ1, projectLocalToQk_mean hx hy]
  have h02 : 0 - hx / 2 = -hx / 2 := by ring
  have h03 : 0 + hx / 2 = hx / 2 := by ring
  have h04 : 0 - hy / 2 = -hy / 2 := by ring
  have h05 : 0 + hy / 2 = hy / 2 := by ring
  have hint := ppLimiter2D_conserves_mean_of_ge (x_c := 0) (y_c := 0) (α₁ := u c (1, 0))
    (α₂ := u c (0, 1)) (uCold := uCold) pts hhx hhy havg
    (by simpa [h02, h03, h04, h05] using evalLocalQk_q1_integral (u c))
  rw [h02, h03, h04, h05] at hint
  rw [hint, one_div, inv_mul_cancel_left₀ (mul_ne_zero hhx.ne' hhy.ne')]

/-- 2D periodic generalized TVB minmod limiter `tvbLimiter2D` projected onto modal
$\mathcal{Q}^1$ coefficients `QkCellCoeff 1 1`. -/
noncomputable def applyTVBLimiter2DPeriodicQ1 {Nx Ny : ℕ}
    (M θ hTvb hx hy : ℝ) (u : ZMod Nx × ZMod Ny → QkCellCoeff 1 1)
    (c : ZMod Nx × ZMod Ny) : QkCellCoeff 1 1 :=
  projectLocalToQk hx hy
    (tvbLimiter2D M θ hTvb 0 0 hx hy
      (u c (0, 0)) (u (c.1 - 1, c.2) (0, 0)) (u (c.1 + 1, c.2) (0, 0))
      (u (c.1, c.2 - 1) (0, 0)) (u (c.1, c.2 + 1) (0, 0))
      (fun ξ η ↦ evalLocalQk hx hy (u c) (ξ, η)))

/-- Definitional unfolding of `applyTVBLimiter2DPeriodicQ1`. -/
theorem applyTVBLimiter2DPeriodicQ1_def {Nx Ny : ℕ}
    (M θ hTvb hx hy : ℝ) (u : ZMod Nx × ZMod Ny → QkCellCoeff 1 1)
    (c : ZMod Nx × ZMod Ny) :
    applyTVBLimiter2DPeriodicQ1 M θ hTvb hx hy u c =
      projectLocalToQk hx hy
        (tvbLimiter2D M θ hTvb 0 0 hx hy
          (u c (0, 0)) (u (c.1 - 1, c.2) (0, 0)) (u (c.1 + 1, c.2) (0, 0))
          (u (c.1, c.2 - 1) (0, 0)) (u (c.1, c.2 + 1) (0, 0))
          (fun ξ η ↦ evalLocalQk hx hy (u c) (ξ, η))) := by
  rfl

/-- For any `0 < hx, 0 < hy`, `applyTVBLimiter2DPeriodicQ1` unconditionally preserves the cell
average `(0, 0)` modal coefficient on $\mathcal{Q}^1$ polynomials. -/
theorem applyTVBLimiter2DPeriodicQ1_conserves_mean {Nx Ny : ℕ}
    (M θ hTvb : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (u : ZMod Nx × ZMod Ny → QkCellCoeff 1 1) (c : ZMod Nx × ZMod Ny) :
    applyTVBLimiter2DPeriodicQ1 M θ hTvb hx hy u c (0, 0) = u c (0, 0) := by
  rw [applyTVBLimiter2DPeriodicQ1, projectLocalToQk_mean hx hy]
  have hfn : (fun ξ η ↦ evalLocalQk hx hy (u c) (ξ, η)) =
      fun x y ↦ u c (0, 0) + u c (1, 0) * ((x - 0) / hx) + u c (0, 1) * ((y - 0) / hy) +
        u c (1, 1) * ((x - 0) / hx) * ((y - 0) / hy) := funext fun x ↦ funext fun y ↦ by
    rw [evalLocalQk_q1]; ring
  rw [hfn]
  have hint := tvbLimiter2D_q1_conserves_mean (M := M) (θ := θ) (hTvb := hTvb)
    (x_c := 0) (y_c := 0) (uBar := u c (0, 0)) (uBarW := u (c.1 - 1, c.2) (0, 0))
    (uBarE := u (c.1 + 1, c.2) (0, 0)) (uBarS := u (c.1, c.2 - 1) (0, 0))
    (uBarN := u (c.1, c.2 + 1) (0, 0)) (α₁ := u c (1, 0)) (α₂ := u c (0, 1))
    (α₁₂ := u c (1, 1)) hhx hhy
  have hx_neg : (0 : ℝ) - hx / 2 = -hx / 2 := by ring
  have hx_pos : (0 : ℝ) + hx / 2 = hx / 2 := by ring
  have hy_neg : (0 : ℝ) - hy / 2 = -hy / 2 := by ring
  have hy_pos : (0 : ℝ) + hy / 2 = hy / 2 := by ring
  rw [hx_neg, hx_pos, hy_neg, hy_pos] at hint
  rw [hint, one_div, inv_mul_cancel_left₀ (mul_ne_zero hhx.ne' hhy.ne')]

/-- Non-conservation of the naive 2D TVB limiter on $\mathcal{Q}^2$ (Example 4.3,
`main.tex:1069`): `tvbLimiter2D_q2_nonconservative_witness` shifted to `projectLocalToQk` (`k = 2`)
alters the cell mean from `0` to `-1 / 12`. -/
theorem applyQ2Limiter_nonconservative_example :
    (projectLocalToQk (k₁ := 2) (k₂ := 2) 1 1
      (fun _ y ↦ y ^ 2 - 1 / 12)) (0, 0) = 0 ∧
      (projectLocalToQk (k₁ := 2) (k₂ := 2) 1 1
        (tvbLimiter2D (1 / 10) (3 / 2) 1 0 0 1 1 0 0 0 0 0
          (fun _ y ↦ y ^ 2 - 1 / 12))) (0, 0) = -1 / 12 := by
  have hw := tvbLimiter2D_q2_nonconservative_witness
  simp only [projectLocalToQk_mean 1 1, one_mul, div_one]
  refine ⟨?_, ?_⟩
  · simpa using hw.1
  · simpa using hw.2

end QkLimiterOperators

end Papers.arxiv_2401_15941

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

/-!
# Discrete Total-Energy Conservation, Algorithm 1, and Non-Equilibrium 2D Witnesses

Formalization under standard Lean axioms of discrete stage and cumulative multi-stage total-energy
conservation, conservative LDG flux
assembly bridges on 2D periodic and homogeneous Neumann grids, the full multi-stage $\mathcal{Q}^0$
IMEX-LDG updating procedure in Algorithm 1, and concrete 2D intended-domain
non-vacuity witnesses (including an exact rational non-equilibrium 2D periodic predictor-corrector
trajectory separating non-conservative predictor states from exact corrector energy conservation)
from Sections 3.3–3.4 and 3.6 of Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- **Discrete total-energy conservation**:
  `sum_discreteCorrectorRhsQ_eq_zero`, `discreteCorrectorQ_conservation`,
  `discreteHighOrderCorrector_conservation`, `sum_fluxVec_periodic2D_eq_zero`,
  `sum_fluxVec_neumann2D_eq_zero`.
- **Algorithm 1**:
  `algStageSigma`, `IsAlgorithmQ0Step`,
  `isAlgorithmQ0Step_total_energy_conserved`.
- **Intended-domain non-vacuity witnesses**:
  `witness_theorem1_neumann2D_two_two`,
  `witness_algorithmQ0Step_nonEquilibrium_periodic2D`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  -  (lines 545–556),  (lines 631–638):
    `sum_discreteCorrectorRhsQ_eq_zero`, `discreteCorrectorQ_conservation`,
    `discreteHighOrderCorrector_conservation`, `sum_fluxVec_periodic2D_eq_zero`,
    `sum_fluxVec_neumann2D_eq_zero`.
  - Theorem 1  (lines 714–716): `witness_theorem1_neumann2D_two_two`.
  - Algorithm 1  (lines 812–837): `algStageSigma`,
    `IsAlgorithmQ0Step`, `isAlgorithmQ0Step_total_energy_conserved`,
    `witness_algorithmQ0Step_nonEquilibrium_periodic2D`.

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

end Papers.arxiv_2401_15941

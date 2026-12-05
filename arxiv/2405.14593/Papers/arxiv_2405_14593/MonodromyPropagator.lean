module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.MonodromySetup
public import Papers.arxiv_2405_14593.PeriodicAsymptotics
public import Papers.arxiv_2405_14593.CircularCritical
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rescaled Variational Propagator and 4D Monodromy Factorization

Dimensionless time-rescaled variational equations (Lemma `\ref{lem:scaled_eigenvalues}`) and 4D
monodromy characteristic polynomial factorization `(μ_CP, μ_CP⁻¹, 1, 1)` for `arXiv:2405.14593v1`
(compiled `Averaged.tex`, Section 3.2 and Section 5.2.2).

## Main declarations

* `sigma0OfInit`, `hatX0`, `hatX0Deriv`, `normalVarMat`, `psiNormal`, `monodromyNormal`,
  `fullVarMat`, `monodromy4D`, `hatVarMat`, `hatPsi`, `hatBFull`: variational matrices, 4D
  monodromy factorization (`monodromy4D_eq_blockDiag`), unit determinants, and `charpoly`
  factorization (`monodromy4D_charpoly_eq`).
* `lem_scaled_eigenvalues`: rescaled variational equation approximation (`O(\delta^2)`) and
  `O(\delta)` mean-value bound for `\widehat{B}`.
* `div_mem_Icc_49`, `hatE_of_mem`, `hatC_bounds`, `norm_hatBFull_le`, `continuous_hatBFull`,
  `hatBFull_integral_bound`, `continuous_hatVarMat`, `norm_hatX0Deriv_le`: shared bounds and
  regularity lemmas used by downstream trace analysis.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 3.2
  (`\eqref{def:monodromy_matrix}`, `\eqref{def:muCP}`) and Section 5.2.2
  (`\ref{lem:scaled_eigenvalues}`, `\eqref{final_variational_delta}`,
  `\eqref{expression_variational_periodic}`).

## Formalization notes

- In Lemma `\ref{lem:scaled_eigenvalues}` (`\eqref{final_variational_delta}`), the `O(\delta)`
  time-periodic variational matrix `\widehat{B}(s)` must include both the direct perturbation
  `\widehat{B}_{\mathrm{mat}}(\hat{\Gamma}_0, \hat{a}_0 s)` and the oscillatory action Taylor
  term `(\hat{c}_1 \cos(\hat{a}_0 s) + \hat{c}_2 \cos(2\hat{a}_0 s)) \partial_\sigma \mathbf{X}`
  evaluated at `\sigma_0` so that the remainder is `O(\delta^2)`.
-/

public section

namespace Papers.arxiv_2405_14593

open Real Filter Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### Section 1: Scaled Autonomous Matrix, Variational Systems, and 4D Monodromy -/

/-- Shifted dimensionless action parameter `\sigma_0(\hat{\Gamma}_0; \delta) = \hat{\Gamma}_0 +
\delta \hat{c}_0(\hat{\Gamma}_0; \delta)`. -/
noncomputable def sigma0OfInit (s0 d : ℝ) : ℝ :=
  s0 + d * hatC0 s0 d

/-- Dimensionless autonomous `2 × 2` variational matrix `\mathbf{X}(\sigma; \delta)` from
`\eqref{expression_variational_periodic}`. -/
noncomputable def hatX0 (σ d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -aDeltaMinus σ d)
    else (if j = 0 then aDeltaPlus σ d else 0)

/-- Partial derivative `\partial_\sigma \mathbf{X}(\sigma; \delta)` with respect to `\sigma`. -/
noncomputable def hatX0Deriv (σ d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let da : ℝ := (1 + (U2_00 / 2) * d) * (-16 - 40 * σ)
  let db : ℝ := (5 * U2_10 / 3) * d *
    (-8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2))
  (1 / 4 : ℝ) • Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -(da - db))
    else (if j = 0 then da + db else 0)

/-- Dimensional normal `2 × 2` variational matrix along the circular periodic orbit. -/
noncomputable def normalVarMat (L E t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  originJac L (orbitGamma L E t) +
    ((alpha L) ^ 3 * rho1Model / L ^ 3) • tildeBHat (orbitGamma L E t / L) (orbitH L E t)

/-- Normal `2 × 2` fundamental matrix `\Psi(t; E, L)` with `\Psi(0) = I`. -/
noncomputable def psiNormal (L E t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.dysonSeriesLeft (normalVarMat L E) t

/-- Normal `2 × 2` monodromy matrix `\Psi(\mathcal{T}; E, L)` for initial condition
`(0, \Gamma_0, 0, 0)`. -/
noncomputable def monodromyNormal (L Γ0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  psiNormal L (calHCP L 0 Γ0 0 0) (orbitPeriod L (calHCP L 0 Γ0 0 0))

/-- Full 4D block-diagonal variational matrix along the circular periodic orbit. -/
noncomputable def fullVarMat (L E t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  blockDiagMat (normalVarMat L E t) (circJac L (orbitGamma L E t) (orbitH L E t))

/-- Full 4D monodromy matrix `\Phi(\mathcal{T}; \Gamma_0, L)` from
`\eqref{def:monodromy_matrix}`. -/
noncomputable def monodromy4D (L Γ0 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  TauCeti.dysonSeriesLeft (fullVarMat L (calHCP L 0 Γ0 0 0))
    (orbitPeriod L (calHCP L 0 Γ0 0 0))

/-- Time-rescaled dimensionless normal variational matrix on `s = (3\rho_0 / (4L^7)) t`. -/
noncomputable def hatVarMat (L E s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (4 * L ^ 7 / (3 * rho0)) • normalVarMat L E ((4 * L ^ 7 / (3 * rho0)) * s)

/-- Time-rescaled dimensionless fundamental matrix `\widehat{\Psi}(s; E, L)`. -/
noncomputable def hatPsi (L E s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.dysonSeriesLeft (hatVarMat L E) s

/-- Full first-order `O(\delta)` time-periodic perturbation matrix `\widehat{B}(s)` in
`\eqref{final_variational_delta}`, including both `hatBMat` and the oscillatory action Taylor
term `(\hat{c}_1 \cos(\hat{a}_0 s) + \hat{c}_2 \cos(2\hat{a}_0 s))` times
`\partial_\sigma \mathbf{X}(\sigma_0)`. -/
noncomputable def hatBFull (s0 d u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  hatBMat s0 (hatA0 s0 d * u) +
    (hatC1 s0 d * Real.cos (hatA0 s0 d * u) + hatC2 s0 d * Real.cos (2 * hatA0 s0 d * u)) •
      hatX0Deriv (sigma0OfInit s0 d) d

lemma sigma0OfInit_def (s0 d : ℝ) : sigma0OfInit s0 d = s0 + d * hatC0 s0 d := by rfl

lemma hatX0_def (σ d : ℝ) : hatX0 σ d = (1 / 4 : ℝ) • Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -aDeltaMinus σ d)
    else (if j = 0 then aDeltaPlus σ d else 0) := by rfl

@[simp] lemma hatX0_apply (σ d : ℝ) (i j : Fin 2) : hatX0 σ d i j = (1 / 4 : ℝ) *
    (if i = 0 then (if j = 0 then 0 else -aDeltaMinus σ d)
     else (if j = 0 then aDeltaPlus σ d else 0)) := by rfl

lemma hatX0Deriv_def (σ d : ℝ) : hatX0Deriv σ d =
    let da := (1 + (U2_00 / 2) * d) * (-16 - 40 * σ)
    let db := (5 * U2_10 / 3) * d * (-8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2))
    (1 / 4 : ℝ) • Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else -(da - db)) else (if j = 0 then da + db else 0) := by rfl

@[simp] lemma hatX0Deriv_apply (σ d : ℝ) (i j : Fin 2) : hatX0Deriv σ d i j = (1 / 4 : ℝ) *
    (let da := (1 + (U2_00 / 2) * d) * (-16 - 40 * σ)
     let db := (5 * U2_10 / 3) * d * (-8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2))
     if i = 0 then (if j = 0 then 0 else -(da - db)) else (if j = 0 then da + db else 0)) := by rfl

lemma normalVarMat_def (L E t : ℝ) : normalVarMat L E t = originJac L (orbitGamma L E t) +
    ((alpha L) ^ 3 * rho1Model / L ^ 3) •
      tildeBHat (orbitGamma L E t / L) (orbitH L E t) := by rfl

lemma psiNormal_def (L E t : ℝ) :
    psiNormal L E t = TauCeti.dysonSeriesLeft (normalVarMat L E) t := by rfl

lemma monodromyNormal_def (L Γ0 : ℝ) : monodromyNormal L Γ0 =
    psiNormal L (calHCP L 0 Γ0 0 0) (orbitPeriod L (calHCP L 0 Γ0 0 0)) := by rfl

lemma fullVarMat_def (L E t : ℝ) : fullVarMat L E t =
    blockDiagMat (normalVarMat L E t) (circJac L (orbitGamma L E t) (orbitH L E t)) := by rfl

lemma monodromy4D_def (L Γ0 : ℝ) : monodromy4D L Γ0 =
    TauCeti.dysonSeriesLeft (fullVarMat L (calHCP L 0 Γ0 0 0))
      (orbitPeriod L (calHCP L 0 Γ0 0 0)) := by rfl

lemma hatVarMat_def (L E s : ℝ) : hatVarMat L E s =
    (4 * L ^ 7 / (3 * rho0)) • normalVarMat L E ((4 * L ^ 7 / (3 * rho0)) * s) := by rfl

lemma hatPsi_def (L E s : ℝ) : hatPsi L E s = TauCeti.dysonSeriesLeft (hatVarMat L E) s := by rfl

lemma hatBFull_def (s0 d u : ℝ) : hatBFull s0 d u = hatBMat s0 (hatA0 s0 d * u) +
    (hatC1 s0 d * Real.cos (hatA0 s0 d * u) + hatC2 s0 d * Real.cos (2 * hatA0 s0 d * u)) •
      hatX0Deriv (sigma0OfInit s0 d) d := by rfl

/-- Scaling identity `(4L^7 / (3\rho_0)) \partial_{\xi,\eta} X_{\AV}(0, 0, L\sigma) =
\mathbf{X}(\sigma; \delta(L))`. -/
theorem originJac_rescaled_eq_hatX0 {L : ℝ} (hL : 0 < L) (σ : ℝ) :
    (4 * L ^ 7 / (3 * rho0)) • originJac L (L * σ) = hatX0 σ (delta L) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, originJac_def, Matrix.of_apply, hatX0_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
  · ring
  · rw [Xeta_eq_div hL, mul_div_cancel_left₀ _ hL.ne', calXMinus_eq_aDeltaMinus, gCirc_def]
    field_simp [hL.ne', rho0_pos.ne']; ring
  · rw [Xxi_eq_div hL, mul_div_cancel_left₀ _ hL.ne', calXPlus_eq_aDeltaPlus, gCirc_def]
    field_simp [hL.ne', rho0_pos.ne']; ring
  · ring

/-- `hatX0 σ d` is traceless. -/
theorem hatX0_trace (σ d : ℝ) : (hatX0 σ d).trace = 0 := by
  rw [Matrix.trace_fin_two]; simp

/-- Determinant `(hatX0 σ d).det = -hatMcal σ d`. -/
theorem hatX0_det (σ d : ℝ) : (hatX0 σ d).det = -hatMcal σ d := by
  rw [Matrix.det_fin_two, hatMcal_def]; simp; ring

/-- Cayley–Hamilton identity `(hatX0 σ d)^2 = hatMcal σ d • 1`. -/
theorem hatX0_sq (σ d : ℝ) :
    hatX0 σ d ^ 2 = hatMcal σ d • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [sq]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hatMcal_def] <;> ring

/-- `hatX0Deriv σ d` is traceless. -/
theorem hatX0Deriv_trace (σ d : ℝ) : (hatX0Deriv σ d).trace = 0 := by
  rw [Matrix.trace_fin_two]; simp

/-- `hatBFull s0 d u` is traceless. -/
theorem hatBFull_trace (s0 d u : ℝ) : (hatBFull s0 d u).trace = 0 := by
  rw [hatBFull_def, Matrix.trace_add, hatBMat_trace_zero, Matrix.trace_smul,
    hatX0Deriv_trace, smul_zero, add_zero]

/-- `normalVarMat L E t` is traceless. -/
theorem normalVarMat_trace (L E t : ℝ) : (normalVarMat L E t).trace = 0 := by
  rw [normalVarMat_def, Matrix.trace_add, originJac_trace, Matrix.trace_smul,
    tildeBHat_trace, smul_zero, add_zero]

/-- `hatVarMat L E s` is traceless. -/
theorem hatVarMat_trace (L E s : ℝ) : (hatVarMat L E s).trace = 0 := by
  rw [hatVarMat_def, Matrix.trace_smul, normalVarMat_trace, smul_zero]

/-- Operator-norm (`\ell_\infty`) bound for `2 × 2` matrices via row sums. -/
lemma norm_matrix_le_of_row_sum {A : Matrix (Fin 2) (Fin 2) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h0 : |A 0 0| + |A 0 1| ≤ C) (h1 : |A 1 0| + |A 1 1| ≤ C) : ‖A‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe]
  refine Finset.sup_le fun r _ ↦ ?_
  rw [Fin.sum_univ_two, ← NNReal.coe_le_coe]; push_cast
  fin_cases r <;> simpa [Real.coe_toNNReal C hC] using by first | exact h0 | exact h1

private lemma blockDiagMat_one : blockDiagMat (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiagMat_apply]

private lemma blockDiagMat_mul (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂ = blockDiagMat (A₁ * A₂) (B₁ * B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiagMat_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private lemma blockDiagMat_eq_reindex_fromBlocks (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiagMat A B = Matrix.reindex (finSumFinEquiv (m := 2) (n := 2))
      (finSumFinEquiv (m := 2) (n := 2)) (Matrix.fromBlocks A 0 0 B) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiagMat_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv,
      Fin.addCases]

private lemma blockDiagMat_det (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiagMat A B).det = A.det * B.det := by
  rw [blockDiagMat_eq_reindex_fromBlocks, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

private lemma blockDiagMat_charpoly (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiagMat A B).charpoly = A.charpoly * B.charpoly := by
  rw [blockDiagMat_eq_reindex_fromBlocks, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂]

private lemma hasDerivAt_blockDiagMat {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ blockDiagMat (A s) (B s)) (blockDiagMat A' B') t := by
  let L : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ blockDiagMat p.1 p.2
        map_add' := fun p q ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiagMat_apply]
        map_smul' := fun c p ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiagMat_apply] }
      1 fun p ↦ by
        change ‖blockDiagMat p.1 p.2‖ ≤ 1 * ‖p‖
        have hrow (X : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) : |X i 0| + |X i 1| ≤ ‖X‖ := by
          rw [Matrix.linfty_opNorm_def]
          simpa [Fin.sum_univ_two, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun s : Fin 2 ↦ ∑ k : Fin 2, ‖X s k‖₊) (Finset.mem_univ i))
        rw [one_mul, Matrix.linfty_opNorm_def, Prod.norm_def,
          ← Real.coe_toNNReal (max ‖p.1‖ ‖p.2‖) (le_max_of_le_left (norm_nonneg _)),
          NNReal.coe_le_coe]
        refine Finset.sup_le fun r _ ↦ ?_
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_of_le_left (norm_nonneg _)),
          Fin.sum_univ_four]
        push_cast [coe_nnNorm]
        fin_cases r
        · simpa [blockDiagMat_apply, Real.norm_eq_abs] using Or.inl (hrow p.1 0)
        · simpa [blockDiagMat_apply, Real.norm_eq_abs] using Or.inl (hrow p.1 1)
        · simpa [blockDiagMat_apply, Real.norm_eq_abs] using Or.inr (hrow p.2 0)
        · simpa [blockDiagMat_apply, Real.norm_eq_abs] using Or.inr (hrow p.2 1)
  exact L.hasFDerivAt.comp_hasDerivAt t (hA.prodMk hB)

private lemma continuous_blockDiagMat {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun s ↦ blockDiagMat (A s) (B s)) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, blockDiagMat_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.isValue, Nat.ofNat_pos, ↓reduceDIte, not_lt_of_ge,
      Nat.le_refl, Nat.reduceLT, Nat.reduceSub]
  all_goals first | exact continuous_const | exact (continuous_apply_apply _ _).comp hA |
    exact (continuous_apply_apply _ _).comp hB

/-- Shared ratio membership `\Gamma_0 / L \in [0, 0.49]` whenever `\Gamma_0 \in [0, 0.49 L]`. -/
lemma div_mem_Icc_49 {L Γ0 : ℝ} (hL : 0 < L) (hΓ0 : Γ0 ∈ Set.Icc 0 (0.49 * L)) :
    Γ0 / L ∈ Set.Icc (0 : ℝ) 0.49 :=
  ⟨div_nonneg hΓ0.1 hL.le, (div_le_iff₀ hL).mpr (by linarith [hΓ0.2])⟩

/-- Dimensionless energy rescaling and admissibility for `(0, \Gamma_0, 0, 0)`. -/
lemma hatE_of_mem {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L)) :
    (16 * L ^ 6 / rho0) * calHCP L 0 Γ0 0 0 = hatHCPCirc (Γ0 / L) 0 (delta L) ∧
      hatHCPCirc (Γ0 / L) 0 (delta L) ∈ Set.Icc (hatEMin (delta L)) (hatEMax (delta L)) := by
  have hl := hL.1; have hr := rho0_pos
  have hEq : (16 * L ^ 6 / rho0) * calHCP L 0 Γ0 0 0 = hatHCPCirc (Γ0 / L) 0 (delta L) := by
    have h1 := calHCPCirc_eq_hatHCPCirc (L := L) (s := Γ0 / L) (h := 0) hl
    rw [mul_div_cancel₀ _ hl.ne'] at h1; change calHCP L 0 Γ0 0 0 = _ at h1
    rw [h1]; field_simp [hr.ne', hl.ne']
  have hk : 0 ≤ 16 * L ^ 6 / rho0 := by positivity
  have hlo := mul_le_mul_of_nonneg_left hE.1 hk; have hhi := mul_le_mul_of_nonneg_left hE.2 hk
  rw [EMin_eq hl] at hlo; rw [EMax_eq hl] at hhi
  have h1 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMin (delta L)) =
      hatEMin (delta L) := by field_simp [hr.ne', hl.ne']
  have h2 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMax (delta L)) =
      hatEMax (delta L) := by field_simp [hr.ne', hl.ne']
  exact ⟨hEq, hEq ▸ ⟨h1 ▸ hlo, h2 ▸ hhi⟩⟩

private lemma continuous_normalVarMat {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) : Continuous (normalVarMat L E) := by
  have ⟨hH_cd, hG_cd⟩ := contDiff_orbit hL hE
  have hG_mem : ∀ t, orbitGamma L E t / L ∈ Set.Ioo (-(3 / 2 : ℝ)) (1 / 2) := fun t ↦ by
    have hm := orbitGamma_mem_Icc hL hE t
    exact ⟨by have := div_nonneg hm.1 hL.1.le; linarith,
      (div_lt_iff₀ hL.1).mpr (by nlinarith [hm.2, hL.1])⟩
  have horig : Continuous (fun t ↦ originJac L (orbitGamma L E t)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, originJac_def, Matrix.of_apply, ↓reduceIte, one_ne_zero]
    · exact continuous_const
    · simp_rw [Xeta_eq_div hL.1, calXMinus_eq_aDeltaMinus, aDeltaMinus_def, aCirc_def, bCirc_def]
      fun_prop
    · simp_rw [Xxi_eq_div hL.1, calXPlus_eq_aDeltaPlus, aDeltaPlus_def, aCirc_def, bCirc_def]
      fun_prop
    · exact continuous_const
  have htilde : Continuous (fun t ↦ tildeBHat (orbitGamma L E t / L) (orbitH L E t)) :=
    contDiffOn_tildeBHat.continuousOn.comp_continuous
      ((hG_cd.continuous.div_const L).prodMk hH_cd.continuous) fun t ↦ ⟨hG_mem t, trivial⟩
  rw [show normalVarMat L E = fun t ↦ originJac L (orbitGamma L E t) +
      ((alpha L) ^ 3 * rho1Model / L ^ 3) • tildeBHat (orbitGamma L E t / L) (orbitH L E t)
      from funext (normalVarMat_def L E)]
  exact horig.add (Continuous.smul
    (continuous_const : Continuous fun _ : ℝ ↦ (alpha L) ^ 3 * rho1Model / L ^ 3) htilde)

/-- Continuity of the rescaled normal variational matrix `hatVarMat L E`. -/
lemma continuous_hatVarMat {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) : Continuous (hatVarMat L E) := by
  rw [show hatVarMat L E = fun s ↦ (4 * L ^ 7 / (3 * rho0)) •
      normalVarMat L E ((4 * L ^ 7 / (3 * rho0)) * s) from funext (hatVarMat_def L E)]
  exact Continuous.smul (continuous_const : Continuous fun _ : ℝ ↦ 4 * L ^ 7 / (3 * rho0))
    ((continuous_normalVarMat hL hE).comp (continuous_const.mul continuous_id))

private lemma contDiffAt_circField {L Γ h : ℝ}
    (h1 : 0 < 2 * L - 4 * Γ) (h2 : 0 < 6 * L + 4 * Γ) :
    ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ (calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2))
      (Γ, h) := by
  have hrad : 0 < (L - 2 * Γ) * (3 * L + 2 * Γ) := mul_pos (by linarith) (by linarith)
  have hsq : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.sqrt ((L - 2 * q.1) * (3 * L + 2 * q.1)))
      (Γ, h) := (by fun_prop : ContDiffAt ℝ ω
    (fun q : ℝ × ℝ ↦ (L - 2 * q.1) * (3 * L + 2 * q.1)) (Γ, h)).sqrt hrad.ne'
  have hdotG : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ calHCPCircDotGamma L q.1 q.2) (Γ, h) := by
    simp_rw [calHCPCircDotGamma_def]
    exact contDiffAt_const.mul
      ((((contDiffAt_const.mul hsq).mul (by fun_prop)).mul (by fun_prop)).add (by fun_prop))
  have hdotH : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ calHCPCircDotH L q.1 q.2) (Γ, h) := by
    simp_rw [calHCPCircDotH_def]
    exact (by fun_prop : ContDiffAt ℝ ω
        (fun q : ℝ × ℝ ↦ -(3 * rho0 * (L + 2 * q.1) / (4 * L ^ 8))) (Γ, h)).sub
      (contDiffAt_const.mul (((by fun_prop : ContDiffAt ℝ ω
          (fun q : ℝ × ℝ ↦ U2_00 * (L + 2 * q.1)) (Γ, h)).add
        ((contDiffAt_const.mul ((by fun_prop : ContDiffAt ℝ ω
            (fun q : ℝ × ℝ ↦ L ^ 2 - 4 * L * q.1 - 4 * q.1 ^ 2) (Γ, h)).div hsq
            (Real.sqrt_pos.mpr hrad).ne')).mul (by fun_prop))).sub (by fun_prop)))
  exact hdotG.prodMk hdotH

private lemma continuous_circJac_orbit {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    Continuous (fun t ↦ circJac L (orbitGamma L E t) (orbitH L E t)) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun q ↦ (calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2)
  have ⟨hH_cd, hG_cd⟩ := contDiff_orbit hL hE
  have hf_cont : Continuous (fun t ↦ fderiv ℝ f (orbitGamma L E t, orbitH L E t)) := by
    rw [continuous_iff_continuousAt]; intro t
    have hm := orbitGamma_mem_Icc hL hE t
    have hcd := contDiffAt_circField (L := L) (Γ := orbitGamma L E t) (h := orbitH L E t)
      (by nlinarith [hm.2, hL.1]) (by linarith [hm.1, hL.1])
    exact ContinuousAt.comp (g := fderiv ℝ f) ((hcd.fderiv_right (m := 1) (by simp)).continuousAt)
      ((hG_cd.continuous.prodMk hH_cd.continuous).continuousAt (x := t))
  have hap (v : ℝ × ℝ) : Continuous fun t ↦ fderiv ℝ f (orbitGamma L E t, orbitH L E t) v :=
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).continuous.comp hf_cont
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, circJac_def, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  · exact continuous_fst.comp (hap (1, 0))
  · exact continuous_fst.comp (hap (0, 1))
  · exact continuous_snd.comp (hap (1, 0))
  · exact continuous_snd.comp (hap (0, 1))

/-- Block-diagonal factorization of the 4D monodromy matrix (`\eqref{def:fundamentalmatrix_1}`). -/
theorem monodromy4D_eq_blockDiag {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L)) :
    let E := calHCP L 0 Γ0 0 0
    monodromy4D L Γ0 =
      blockDiagMat (monodromyNormal L Γ0)
        (TauCeti.dysonSeriesLeft (fun t ↦ circJac L (orbitGamma L E t) (orbitH L E t))
          (orbitPeriod L E)) := by
  intro E
  have hA := continuous_normalVarMat hL hE; have hB := continuous_circJac_orbit hL hE
  have hF : Continuous (fullVarMat L E) := by
    rw [show fullVarMat L E = fun t ↦ blockDiagMat (normalVarMat L E t)
        (circJac L (orbitGamma L E t) (orbitH L E t)) from funext (fullVarMat_def L E)]
    exact continuous_blockDiagMat hA hB
  let Y : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t ↦
    blockDiagMat (TauCeti.dysonSeriesLeft (normalVarMat L E) t)
      (TauCeti.dysonSeriesLeft (fun τ ↦ circJac L (orbitGamma L E τ) (orbitH L E τ)) t)
  have hY_deriv : ∀ t, HasDerivAt Y (fullVarMat L E t * Y t) t := fun t ↦
    (hasDerivAt_blockDiagMat (TauCeti.hasDerivAt_dysonSeriesLeft hA t)
      (TauCeti.hasDerivAt_dysonSeriesLeft hB t)).congr_deriv
        (by rw [fullVarMat_def, blockDiagMat_mul])
  have huniq := TauCeti.eq_dysonSeriesLeft_mul hF hY_deriv (orbitPeriod L E)
  have hY0 : Y 0 = 1 := by
    dsimp [Y]; rw [TauCeti.dysonSeriesLeft_zero, TauCeti.dysonSeriesLeft_zero, blockDiagMat_one]
  rw [hY0, mul_one] at huniq
  rw [monodromy4D_def, monodromyNormal_def, psiNormal_def]; exact huniq.symm

/-- Unit determinant `(monodromyNormal L Γ0).det = 1`. -/
theorem monodromyNormal_det {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L)) :
    (monodromyNormal L Γ0).det = 1 := by
  rw [monodromyNormal_def, psiNormal_def]
  exact TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero
    (continuous_normalVarMat hL hE) (by simp [normalVarMat_trace])

/-- Unit determinant `(monodromy4D L Γ0).det = 1`. -/
theorem monodromy4D_det {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L)) :
    (monodromy4D L Γ0).det = 1 := by
  rw [monodromy4D_eq_blockDiag hL hE, blockDiagMat_det, monodromyNormal_det hL hE, one_mul]
  refine TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero
    (continuous_circJac_orbit hL hE) ?_
  have htr : ∀ t, (circJac L (orbitGamma L (calHCP L 0 Γ0 0 0) t)
      (orbitH L (calHCP L 0 Γ0 0 0) t)).trace = 0 := fun t ↦ by
    have hm := orbitGamma_mem_Icc hL hE t
    exact circJac_trace_zero hL.1 (by nlinarith [hm.2, hL.1]) (by linarith [hm.1, hL.1])
  simp [htr]

/-- Factorization of the 4D monodromy characteristic polynomial (`\eqref{def:muCP}`): the circular
`(\Gamma, h)` block contributes `(X - 1)^2` because the periodic velocity is a fixed vector of
the determinant-`1` circular monodromy block. -/
theorem monodromy4D_charpoly_eq {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L)) :
    (monodromy4D L Γ0).charpoly =
      (monodromyNormal L Γ0).charpoly * (Polynomial.X - 1) ^ 2 := by
  set E := calHCP L 0 Γ0 0 0; set T := orbitPeriod L E
  set B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ circJac L (orbitGamma L E t) (orbitH L E t)
  set M := TauCeti.dysonSeriesLeft B T
  rw [monodromy4D_eq_blockDiag hL hE, blockDiagMat_charpoly]; congr 1
  have hB_cont := continuous_circJac_orbit hL hE
  have hdetM : M.det = 1 := by
    refine TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hB_cont ?_
    have htr : ∀ t, (B t).trace = 0 := fun t ↦ by
      have hm := orbitGamma_mem_Icc hL hE t
      exact circJac_trace_zero hL.1 (by nlinarith [hm.2, hL.1]) (by linarith [hm.1, hL.1])
    dsimp [B] at htr; simp_rw [htr]; exact intervalIntegral.integral_zero
  let f : ℝ × ℝ → ℝ × ℝ := fun q ↦ (calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2)
  let v : ℝ → Fin 2 → ℝ := fun t ↦ ![calHCPCircDotGamma L (orbitGamma L E t) (orbitH L E t),
    calHCPCircDotH L (orbitGamma L E t) (orbitH L E t)]
  have hv_ode : ∀ t, HasDerivAt v (B t *ᵥ v t) t := fun t ↦ by
    have hm := orbitGamma_mem_Icc hL hE t
    have hfd := ((contDiffAt_circField (L := L) (Γ := orbitGamma L E t) (h := orbitH L E t)
      (by linarith [hm.2, hL.1]) (by linarith [hm.1, hL.1])).differentiableAt
      (by simp)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt t ((hasDerivAt_orbitGamma hL hE t).prodMk
      (hasDerivAt_orbitH hL hE t))
    have hsplit : f (orbitGamma L E t, orbitH L E t) =
        (v t 0) • ((1 : ℝ), (0 : ℝ)) + (v t 1) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [f, v]
    have hmul_eq : fderiv ℝ f (orbitGamma L E t, orbitH L E t)
        (f (orbitGamma L E t, orbitH L E t)) = ((B t *ᵥ v t) 0, (B t *ᵥ v t) 1) := by
      rw [hsplit, map_add, map_smul, map_smul]
      ext <;> simp [B, circJac_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, f] <;> ring
    rw [hmul_eq] at hcomp; refine hasDerivAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact hasFDerivAt_fst.comp_hasDerivAt t hcomp
    · exact hasFDerivAt_snd.comp_hasDerivAt t hcomp
  have hvT : v T = M *ᵥ v 0 := TauCeti.eq_dysonSeriesLeft_mulVec hB_cont hv_ode T
  have hv_per : v T = v 0 := by
    have hG_per := orbitGamma_periodic hL hE 0; have hH_per := orbitH_add_period hL hE 0
    rw [zero_add] at hG_per hH_per
    have hper_f := cylCircField_periodic_h L (orbitGamma L E 0) (orbitH L E 0 - 2 * Real.pi)
    rw [sub_add_cancel, cylCircField_def, cylCircField_def, Prod.mk.injEq] at hper_f
    dsimp only at hper_f; ext i; fin_cases i <;> dsimp [v] <;> rw [hG_per, hH_per]
    · exact hper_f.2.symm
    · exact hper_f.1.symm
  have hfix : M *ᵥ v 0 = v 0 := hvT.symm.trans hv_per
  have hv0_ne : v 0 ≠ 0 := by
    intro h0
    have h1 : calHCPCircDotH L (orbitGamma L E 0) (orbitH L E 0) = 0 := by
      simpa [v] using congrFun h0 1
    have hm := orbitGamma_mem_Icc hL hE 0
    have hF := (lem_firstcondition_op (h := orbitH L E 0) (div_mem_Icc_49 hL.1 hm)
      ⟨(delta_pos_and_le_deltaMax hL).1.le, (delta_pos_and_le_deltaMax hL).2⟩).2.2.2.2.1
    have hdot := calHCPCircDotH_eq_periodicF hL.1 (s := orbitGamma L E 0 / L) (h := orbitH L E 0)
    rw [mul_div_cancel₀ _ hL.1.ne', h1] at hdot
    have hpos : 0 < (3 * rho0 / (4 * L ^ 7)) * periodicF (orbitGamma L E 0 / L) (orbitH L E 0)
        (delta L) := mul_pos (by positivity [rho0_pos, hL.1]) (by linarith)
    linarith
  have htrM : M.trace = 2 := by
    have hMsub : (M - 1) *ᵥ v 0 = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
    have hdet0 : (M - 1).det = 0 := by
      by_contra hne; apply hv0_ne
      have := congrArg ((M - 1)⁻¹ *ᵥ ·) hMsub
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    rw [Matrix.det_fin_two] at hdet0 hdetM; rw [Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hdet0
    linarith
  rw [Matrix.charpoly_fin_two, htrM, hdetM]; simp only [map_one]
  rw [show (Polynomial.C (2 : ℝ) : Polynomial ℝ) = 2 from map_ofNat Polynomial.C 2]; ring

/-! ### Section 2: Lemma 5.2 (`\ref{lem:scaled_eigenvalues}`) -/

private lemma hatPsi_eq_psiNormal {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) (s : ℝ) :
    hatPsi L E s = psiNormal L E ((4 * L ^ 7 / (3 * rho0)) * s) := by
  set c := 4 * L ^ 7 / (3 * rho0)
  have hA := continuous_normalVarMat hL hE; have hH := continuous_hatVarMat hL hE
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦ psiNormal L E (c * τ)
  have hYd : ∀ τ, HasDerivAt Y (hatVarMat L E τ * Y τ) τ := fun τ ↦ by
    have hd := (TauCeti.hasDerivAt_dysonSeriesLeft hA (c * τ)).scomp τ
      (by simpa using (hasDerivAt_id' τ).const_mul c)
    exact hd.congr_deriv (by dsimp [Y, c]; rw [hatVarMat_def, Matrix.smul_mul, psiNormal_def])
  have huniq := TauCeti.eq_dysonSeriesLeft_mul hH hYd s
  have hY0 : Y 0 = 1 := by dsimp [Y]; rw [mul_zero, psiNormal_def, TauCeti.dysonSeriesLeft_zero]
  rw [hY0, mul_one] at huniq; rw [hatPsi_def]; exact huniq.symm

/-- Uniform bounds on the first-order perturbation coefficients `\hat{c}_{0,1,2}` and
`\sigma_0 \in [0, 0.495]`. -/
lemma hatC_bounds {s0 d : ℝ} (hs0 : s0 ∈ Set.Icc (0 : ℝ) 0.49)
    (hd : d ∈ Set.Icc 0 deltaMax) :
    0 ≤ hatC0 s0 d ∧ hatC0 s0 d ≤ 0.25 ∧ |hatC1 s0 d| ≤ 0.7 ∧ |hatC2 s0 d| ≤ 0.04 ∧
      sigma0OfInit s0 d ∈ Set.Icc (0 : ℝ) 0.495 := by
  have hrad_nn : 0 ≤ (1 - 2 * s0) * (3 + 2 * s0) := by nlinarith [hs0.1, hs0.2]
  have hrad_le : (1 - 2 * s0) * (3 + 2 * s0) ≤ 3 := by nlinarith [hs0.1, hs0.2]
  have hsq_nn := Real.sqrt_nonneg ((1 - 2 * s0) * (3 + 2 * s0))
  have hsq_le : Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h2s1_nn : 0 ≤ 2 * s0 + 1 := by linarith [hs0.1]
  have ha_neg : hatA0 s0 d ≤ -(1 + 2 * s0) := hatA0_neg hs0.1 hd.1
  have ha_abs : 1 + 2 * s0 ≤ |hatA0 s0 d| := by rw [abs_of_neg (by linarith [hs0.1])]; linarith
  have hU1 := U2_10_def; have hU2 := U2_20_def
  have hC0_nn : 0 ≤ hatC0 s0 d := by
    rw [hatC0_def]; refine div_nonneg_of_nonpos ?_ (by linarith [hs0.1])
    have h1 : 0 ≤ 4 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) := by
      rw [hU1]; positivity
    have h2 : 0 ≤ U2_20 * (1 - 2 * s0) * (3 + 2 * s0) := by rw [hU2]; nlinarith [hrad_nn]
    linarith
  have hC0_from (rs bs bd : ℝ) (hbd : 0 ≤ bd)
      (hrs : (1 - 2 * s0) * (3 + 2 * s0) ≤ rs)
      (hbs : Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) ≤ bs)
      (hnum : 4 * 0.547442 * bs * (2 * s0 + 1) + 0.237353 * rs ≤ 24 * (1 + 2 * s0) * bd) :
      hatC0 s0 d ≤ bd := by
    rw [hatC0_def, div_le_iff_of_neg (by linarith [hs0.1] : 24 * hatA0 s0 d < 0)]
    have h1 : 4 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) ≤
        4 * 0.547442 * bs * (2 * s0 + 1) := by rw [hU1]; nlinarith [hs0.1]
    have h2 : U2_20 * (1 - 2 * s0) * (3 + 2 * s0) ≤ 0.237353 * rs := by rw [hU2]; nlinarith
    nlinarith [hs0.1, ha_neg, hbd]
  have hC0_le : hatC0 s0 d ≤ 0.25 := hC0_from 3 2 0.25 (by norm_num) hrad_le hsq_le
    (by nlinarith [hs0.1, hs0.2])
  have hC0_near49 : s0 + d * hatC0 s0 d ≤ 0.495 := by
    have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
    by_cases hs_hi : s0 ≤ 0.46
    · nlinarith [hd.1, hC0_le]
    · push Not at hs_hi; by_cases hs_mid : s0 ≤ 0.48
      · have hC0_sm := hC0_from 0.32 0.6 0.06 (by norm_num) (by nlinarith [hs0.2])
          ((Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [hs0.2])) (by nlinarith [hs0.2])
        nlinarith [hd.1]
      · push Not at hs_mid
        have hC0_sm := hC0_from 0.16 0.4 0.04 (by norm_num) (by nlinarith [hs0.2])
          ((Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [hs0.2])) (by nlinarith [hs0.2])
        nlinarith [hd.1, hs0.2]
  have hC1 : |hatC1 s0 d| ≤ 0.7 := by
    rw [hatC1_def, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos U2_10_pos,
      abs_of_nonneg hsq_nn, abs_of_nonneg h2s1_nn, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      div_le_iff₀ (by linarith [hs0.1] : 0 < 6 * |hatA0 s0 d|)]
    have : U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) ≤
        0.547442 * 2 * (2 * s0 + 1) := by rw [hU1]; nlinarith [hs0.1]
    nlinarith [ha_abs, hs0.1]
  have hC2 : |hatC2 s0 d| ≤ 0.04 := by
    rw [hatC2_def, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos U2_20_pos,
      abs_of_nonneg (by linarith [hs0.2] : 0 ≤ 1 - 2 * s0),
      abs_of_nonneg (by linarith [hs0.1] : 0 ≤ 3 + 2 * s0),
      abs_of_pos (by norm_num : (0 : ℝ) < 24),
      div_le_iff₀ (by linarith [hs0.1] : 0 < 24 * |hatA0 s0 d|)]
    rw [U2_20_def]; nlinarith [hrad_le, ha_abs, hs0.1]
  exact ⟨hC0_nn, hC0_le, hC1, hC2, ⟨by rw [sigma0OfInit_def]; nlinarith [hs0.1, hd.1], hC0_near49⟩⟩

private lemma hasDerivAt_bCirc {σ : ℝ} (h0 : -(3 / 2 : ℝ) < σ) (h1 : σ < 1 / 2) :
    HasDerivAt bCirc (-8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2)) σ := by
  have hrad : 0 < 3 - 4 * σ - 4 * σ ^ 2 := by
    rw [show 3 - 4 * σ - 4 * σ ^ 2 = (1 - 2 * σ) * (3 + 2 * σ) by ring]
    exact mul_pos (by linarith) (by linarith)
  have hrad_d : HasDerivAt (fun t ↦ 3 - 4 * t - 4 * t ^ 2) (-4 - 8 * σ) σ :=
    (((hasDerivAt_const σ (3 : ℝ)).sub ((hasDerivAt_id' σ).const_mul 4)).sub
      ((hasDerivAt_pow 2 σ).const_mul 4)).congr_deriv (by norm_num; ring)
  rw [show bCirc = fun t ↦ (2 * t + 3) * Real.sqrt (3 - 4 * t - 4 * t ^ 2) from funext bCirc_def]
  refine ((((hasDerivAt_id' σ).const_mul 2).add_const 3).fun_mul
    (hrad_d.sqrt hrad.ne')).congr_deriv ?_
  have hs_ne : Real.sqrt (3 - 4 * σ - 4 * σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have hs_sq := Real.sq_sqrt hrad.le; field_simp [hs_ne]; rw [hs_sq]; ring

private lemma bCirc_taylor_bound {s σ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.495)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 0.495) :
    |bCirc s - bCirc σ -
        (-8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2)) * (s - σ)| ≤
      30000 * (s - σ) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ -8 * t * (2 * t + 3) / Real.sqrt (3 - 4 * t - 4 * t ^ 2)
  have hrad : ∀ t ∈ Set.Icc (0 : ℝ) 0.495, (0.039 : ℝ) ≤ 3 - 4 * t - 4 * t ^ 2 := fun t ht ↦ by
    rw [show 3 - 4 * t - 4 * t ^ 2 = (1 - 2 * t) * (3 + 2 * t) by ring]; nlinarith [ht.1, ht.2]
  have hsq_lo : ∀ t ∈ Set.Icc (0 : ℝ) 0.495, (0.19 : ℝ) < Real.sqrt (3 - 4 * t - 4 * t ^ 2) :=
    fun t ht ↦ Real.lt_sqrt_of_sq_lt (by norm_num; linarith [hrad t ht])
  have hg_lip : ∀ t ∈ Set.Icc (0 : ℝ) 0.495, |g t - g σ| ≤ 30000 * |t - σ| := fun t ht ↦ by
    let g' : ℝ → ℝ := fun u ↦
      ((-32 * u - 24) * (3 - 4 * u - 4 * u ^ 2) - 4 * u * (2 * u + 3) * (4 + 8 * u)) /
        ((3 - 4 * u - 4 * u ^ 2) * Real.sqrt (3 - 4 * u - 4 * u ^ 2))
    have hgd : ∀ u ∈ Set.Icc (0 : ℝ) 0.495, HasDerivAt g (g' u) u := fun u hu ↦ by
      have hr_pos : 0 < 3 - 4 * u - 4 * u ^ 2 := by linarith [hrad u hu]
      have hnum : HasDerivAt (fun x : ℝ ↦ -8 * x * (2 * x + 3)) (-32 * u - 24) u :=
        (((hasDerivAt_id' u).const_mul (-8)).fun_mul
          (((hasDerivAt_id' u).const_mul 2).add_const 3)).congr_deriv (by ring)
      have hr_d : HasDerivAt (fun x : ℝ ↦ 3 - 4 * x - 4 * x ^ 2) (-4 - 8 * u) u :=
        (((hasDerivAt_const u (3 : ℝ)).sub ((hasDerivAt_id' u).const_mul 4)).sub
          ((hasDerivAt_pow 2 u).const_mul 4)).congr_deriv (by norm_num; ring)
      set r := Real.sqrt (3 - 4 * u - 4 * u ^ 2)
      have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
      refine (hnum.fun_div (hr_d.sqrt hr_pos.ne') hr_ne).congr_deriv ?_
      have hr2 : 3 - 4 * u - 4 * u ^ 2 = r ^ 2 := (Real.sq_sqrt hr_pos.le).symm
      dsimp [g']; rw [show √(3 - 4 * u - 4 * u ^ 2) = r from rfl, hr2]; field_simp [hr_ne]; ring
    have hbd : ∀ u ∈ Set.Icc (0 : ℝ) 0.495, ‖g' u‖ ≤ 30000 := fun u hu ↦ by
      have hr := hrad u hu; have hsq := hsq_lo u hu
      have hden_pos : 0 < (3 - 4 * u - 4 * u ^ 2) * Real.sqrt (3 - 4 * u - 4 * u ^ 2) := by
        nlinarith
      have hnum_le : |(-32 * u - 24) * (3 - 4 * u - 4 * u ^ 2) -
          4 * u * (2 * u + 3) * (4 + 8 * u)| ≤ 200 := by
        rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2]
      rw [Real.norm_eq_abs]; dsimp [g']; rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      nlinarith
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hgd u hu).hasDerivWithinAt) hbd (convex_Icc (0 : ℝ) 0.495) hσ ht
  let f : ℝ → ℝ := fun t ↦ bCirc t - bCirc σ - g σ * (t - σ)
  have hf_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t ↦ g t - g σ) (C := 30000 * |s - σ|)
    (fun t ht ↦ by
      have hm := Set.uIcc_subset_Icc hσ hs ht
      exact (((hasDerivAt_bCirc (by linarith [hm.1]) (by linarith [hm.2])).sub_const
        (bCirc σ)).fun_sub (by simpa using ((hasDerivAt_id' t).sub_const σ).const_mul (g σ))
        ).hasDerivWithinAt)
    (fun t ht ↦ by
      have hts : |t - σ| ≤ |s - σ| := by
        rcases le_total σ s with hle | hle <;>
          simp only [hle, Set.uIcc_of_le, Set.uIcc_of_ge] at ht <;>
          rw [abs_le] <;> constructor <;>
          linarith [ht.1, ht.2, le_abs_self (s - σ), neg_le_abs (s - σ)]
      rw [Real.norm_eq_abs]
      exact (hg_lip t (Set.uIcc_subset_Icc hσ hs ht)).trans
        (mul_le_mul_of_nonneg_left hts (by norm_num)))
    (convex_uIcc σ s) Set.left_mem_uIcc Set.right_mem_uIcc
  have hfσ : f σ = 0 := by dsimp [f]; ring
  rw [hfσ, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hf_mvt
  simpa only [f, g, sq_abs] using hf_mvt

private lemma norm_skew2_le {x y C : ℝ} (hx : |x| ≤ 4 * C) (hy : |y| ≤ 4 * C) :
    ‖(1 / 4 : ℝ) • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else -x) else (if j = 0 then y else 0)‖ ≤ C := by
  refine norm_matrix_le_of_row_sum (by linarith [abs_nonneg x]) ?_ ?_ <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ↓reduceIte, one_ne_zero, mul_zero,
      abs_zero, zero_add, add_zero, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] <;> linarith

private lemma norm_hatX0_sub_taylor {s σ d : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.495)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 0.495) (hd : d ∈ Set.Icc 0 deltaMax) :
    ‖hatX0 s d - (hatX0 σ d + (s - σ) • hatX0Deriv σ d)‖ ≤ 5000 * (s - σ) ^ 2 := by
  have hb_t := bCirc_taylor_bound hs hσ
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hU0 := U2_00_def; have hU1 := U2_10_def
  have hsign (sgn : ℝ) (hsgn : |sgn| = 1) :
      |aDelta sgn s d - aDelta sgn σ d -
          ((1 + (U2_00 / 2) * d) * (-16 - 40 * σ) + sgn * (5 * U2_10 / 3) * d *
            (-8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2))) * (s - σ)| ≤
        4 * (5000 * (s - σ) ^ 2) := by
    rw [aDelta_def, aDelta_def, show (aCirc s * (1 + U2_00 / 2 * d) +
        sgn * (5 * U2_10 / 3) * d * bCirc s) - (aCirc σ * (1 + U2_00 / 2 * d) +
        sgn * (5 * U2_10 / 3) * d * bCirc σ) - ((1 + U2_00 / 2 * d) * (-16 - 40 * σ) +
        sgn * (5 * U2_10 / 3) * d * (-8 * σ * (2 * σ + 3) /
          Real.sqrt (3 - 4 * σ - 4 * σ ^ 2))) * (s - σ) =
        (1 + U2_00 / 2 * d) * (-20 * (s - σ) ^ 2) + sgn * (5 * U2_10 / 3) * d *
          (bCirc s - bCirc σ - (-8 * σ * (2 * σ + 3) /
            Real.sqrt (3 - 4 * σ - 4 * σ ^ 2)) * (s - σ)) by rw [aCirc_def, aCirc_def]; ring]
    have h1 : |(1 + U2_00 / 2 * d) * (-20 * (s - σ) ^ 2)| ≤ 30 * (s - σ) ^ 2 := by
      rw [abs_mul, abs_of_pos (by rw [hU0]; nlinarith [hd.1]), abs_mul, abs_neg,
        abs_of_pos (by norm_num), abs_sq, hU0]; nlinarith [sq_nonneg (s - σ), hd.1]
    have h2 : |sgn * (5 * U2_10 / 3) * d * (bCirc s - bCirc σ -
        -8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2) * (s - σ))| ≤
        19000 * (s - σ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos (by rw [hU1]; positivity),
        abs_of_nonneg hd.1]
      exact (mul_le_mul (by rw [hU1]; nlinarith [hd.1]) hb_t (abs_nonneg _) hd.1).trans
        (by nlinarith [sq_nonneg (s - σ)])
    exact (abs_add_le _ _).trans (by linarith [sq_nonneg (s - σ)])
  have hm := hsign (-1) (by norm_num); rw [aDelta_neg_one, aDelta_neg_one] at hm
  have hp := hsign 1 (by norm_num); rw [aDelta_one, aDelta_one] at hp
  have heq : hatX0 s d - (hatX0 σ d + (s - σ) • hatX0Deriv σ d) =
      (1 / 4 : ℝ) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else -(aDeltaMinus s d - aDeltaMinus σ d -
          ((1 + U2_00 / 2 * d) * (-16 - 40 * σ) + (-1 : ℝ) * (5 * U2_10 / 3) * d *
            (-8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2))) * (s - σ)))
        else (if j = 0 then aDeltaPlus s d - aDeltaPlus σ d -
          ((1 + U2_00 / 2 * d) * (-16 - 40 * σ) + (1 : ℝ) * (5 * U2_10 / 3) * d *
            (-8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2))) * (s - σ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hatX0_apply, hatX0Deriv_apply] <;> ring
  rw [heq]; exact norm_skew2_le hm hp

/-- Uniform norm bound `‖hatX0Deriv σ d‖ ≤ 15` on `[0, 0.495] × [0, deltaMax]`. -/
lemma norm_hatX0Deriv_le {σ d : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 0.495)
    (hd : d ∈ Set.Icc 0 deltaMax) : ‖hatX0Deriv σ d‖ ≤ 15 := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hsq_lo : (0.19 : ℝ) < Real.sqrt (3 - 4 * σ - 4 * σ ^ 2) := Real.lt_sqrt_of_sq_lt (by
    rw [show 3 - 4 * σ - 4 * σ ^ 2 = (1 - 2 * σ) * (3 + 2 * σ) by ring]; nlinarith [hσ.1, hσ.2])
  set da := (1 + U2_00 / 2 * d) * (-16 - 40 * σ)
  set db := 5 * U2_10 / 3 * d * (-8 * σ * (2 * σ + 3) / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2))
  have hda : |da| ≤ 40 := by
    dsimp [da]; rw [U2_00_def, abs_le]; constructor <;> nlinarith [hσ.1, hσ.2, hd.1]
  have hdb : |db| ≤ 15 := by
    have hnum : |-8 * σ * (2 * σ + 3)| ≤ 16 := by
      rw [abs_le]; constructor <;> nlinarith [hσ.1, hσ.2]
    dsimp [db]; rw [abs_mul, abs_mul, abs_div, abs_mul, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos U2_10_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hd.1,
      abs_of_pos (by linarith : 0 < Real.sqrt _)]
    have hq : |-8 * σ * (2 * σ + 3)| / Real.sqrt (3 - 4 * σ - 4 * σ ^ 2) ≤ 90 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hc : 5 * U2_10 / 3 * d ≤ 1 / 6 := by rw [U2_10_def]; nlinarith [hd.1]
    exact (mul_le_mul hc hq (by positivity) (by norm_num)).trans (by norm_num)
  rw [hatX0Deriv_def]
  exact norm_skew2_le ((abs_sub da db).trans (by linarith)) ((abs_add_le da db).trans (by linarith))

lemma abs_bosc_le {c1 c2 θ₁ θ₂ : ℝ} (h1 : |c1| ≤ 0.7) (h2 : |c2| ≤ 0.04) :
    |c1 * Real.cos θ₁ + c2 * Real.cos θ₂| ≤ 0.8 := by
  have a1 : |c1 * Real.cos θ₁| ≤ 0.7 := by
    rw [abs_mul]; exact (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  have a2 : |c2 * Real.cos θ₂| ≤ 0.04 := by
    rw [abs_mul]; exact (mul_le_mul h2 (Real.abs_cos_le_one _) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  linarith [abs_add_le (c1 * Real.cos θ₁) (c2 * Real.cos θ₂)]

/-- Uniform operator-norm bound `‖hatBFull s0 d u‖ ≤ 24` on `[0, 0.49] × [0, deltaMax] × ℝ`. -/
lemma norm_hatBFull_le {s0 d : ℝ} (hs0 : s0 ∈ Set.Icc (0 : ℝ) 0.49)
    (hd : d ∈ Set.Icc 0 deltaMax) (u : ℝ) : ‖hatBFull s0 d u‖ ≤ 24 := by
  have ⟨_, _, hC1, hC2, hσ⟩ := hatC_bounds hs0 hd
  rw [hatBFull_def]; refine (norm_add_le _ _).trans ?_
  have h1 := norm_hatBMat_le hs0 (hatA0 s0 d * u)
  have h2 : ‖(hatC1 s0 d * Real.cos (hatA0 s0 d * u) +
      hatC2 s0 d * Real.cos (2 * hatA0 s0 d * u)) • hatX0Deriv (sigma0OfInit s0 d) d‖ ≤ 12 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_bosc_le hC1 hC2) (norm_hatX0Deriv_le hσ hd) (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  linarith

/-- Continuity of `hatBFull s0 d` in time. -/
lemma continuous_hatBFull (s0 d : ℝ) : Continuous (hatBFull s0 d) := by
  rw [show hatBFull s0 d = fun u ↦ hatBMat s0 (hatA0 s0 d * u) +
      (hatC1 s0 d * Real.cos (hatA0 s0 d * u) + hatC2 s0 d * Real.cos (2 * hatA0 s0 d * u)) •
        hatX0Deriv (sigma0OfInit s0 d) d from funext (hatBFull_def s0 d)]
  exact ((continuous_hatBMat s0).comp (continuous_const.mul continuous_id)).add
    ((by fun_prop : Continuous fun u : ℝ ↦
      hatC1 s0 d * Real.cos (hatA0 s0 d * u) +
        hatC2 s0 d * Real.cos (2 * hatA0 s0 d * u)).smul continuous_const)

private lemma hatBFull_integral_zero_exact {s0 d : ℝ} (ha : hatA0 s0 d ≠ 0) :
    ∫ u in (0 : ℝ)..(2 * Real.pi / |hatA0 s0 d|), hatBFull s0 d u = 0 := by
  set a := hatA0 s0 d
  have hint_mat : ∫ u in (0 : ℝ)..(2 * Real.pi / |a|), hatBMat s0 (a * u) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (f := hatBMat s0) ha, mul_zero]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · rw [abs_of_neg hneg, show a * (2 * Real.pi / -a) = -(2 * Real.pi) by field_simp [ha],
        intervalIntegral.integral_symm]
      have hcomp := intervalIntegral.integral_comp_add_right (hatBMat s0) (2 * Real.pi)
        (a := -(2 * Real.pi)) (b := (0 : ℝ))
      rw [neg_add_cancel, zero_add] at hcomp
      have hper : ∫ x in -(2 * Real.pi)..(0 : ℝ), hatBMat s0 x =
          ∫ x in (0 : ℝ)..(2 * Real.pi), hatBMat s0 x := by
        rw [← hcomp]; exact intervalIntegral.integral_congr fun x _ ↦ (hatBMat_periodic s0 x).symm
      rw [hper, hatBMat_integral_eq_zero, neg_zero, smul_zero]
    · rw [abs_of_pos hpos, mul_div_cancel₀ _ ha, hatBMat_integral_eq_zero, smul_zero]
  have hint_cos (k : ℤ) (hk : k ≠ 0) :
      ∫ u in (0 : ℝ)..(2 * Real.pi / |a|), Real.cos ((k : ℝ) * (a * u)) = 0 := by
    have hka : (k : ℝ) * a ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) ha
    have hd (u : ℝ) : HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * (a * t)) / ((k : ℝ) * a))
        (Real.cos ((k : ℝ) * (a * u))) u :=
      (((Real.hasDerivAt_sin _).comp u (by simpa [mul_assoc] using
        ((hasDerivAt_id' u).const_mul a).const_mul (k : ℝ))).div_const _).congr_deriv
        (by field_simp [hka])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, mul_zero, Real.sin_zero,
      zero_div, sub_zero]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · rw [abs_of_neg hneg,
        show (k : ℝ) * (a * (2 * Real.pi / -a)) = 0 + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; field_simp [ha]; ring, Real.sin_add_int_mul_two_pi, Real.sin_zero, zero_div]
    · rw [abs_of_pos hpos, mul_div_cancel₀ _ ha,
        show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_zero, zero_div]
  have hint_osc : ∫ u in (0 : ℝ)..(2 * Real.pi / |a|),
      (hatC1 s0 d * Real.cos (a * u) + hatC2 s0 d * Real.cos (2 * a * u)) •
        hatX0Deriv (sigma0OfInit s0 d) d = 0 := by
    rw [intervalIntegral.integral_smul_const,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 := hint_cos 1 (by decide); have h2 := hint_cos 2 (by decide)
    simp only [Int.cast_one, one_mul, Int.cast_ofNat] at h1 h2
    rw [show (fun u ↦ Real.cos (2 * a * u)) = fun u ↦ Real.cos (2 * (a * u)) from
      funext fun u ↦ congrArg Real.cos (by ring), h1, h2]; simp
  let _ : ENormedAddMonoid (Matrix (Fin 2) (Fin 2) ℝ) := NormedAddGroup.toENormedAddMonoid
  have hF1 : Continuous fun u ↦ hatBMat s0 (a * u) :=
    (continuous_hatBMat s0).comp (continuous_const.mul continuous_id)
  have hF2 : Continuous fun u ↦
      (hatC1 s0 d * Real.cos (a * u) + hatC2 s0 d * Real.cos (2 * a * u)) •
        hatX0Deriv (sigma0OfInit s0 d) d :=
    (by fun_prop : Continuous fun u : ℝ ↦
      hatC1 s0 d * Real.cos (a * u) + hatC2 s0 d * Real.cos (2 * a * u)).smul continuous_const
  rw [show (fun u ↦ hatBFull s0 d u) = fun u ↦ hatBMat s0 (a * u) +
      (hatC1 s0 d * Real.cos (a * u) + hatC2 s0 d * Real.cos (2 * a * u)) •
        hatX0Deriv (sigma0OfInit s0 d) d from funext (hatBFull_def s0 d),
    intervalIntegral.integral_add (hF1.intervalIntegrable _ _) (hF2.intervalIntegrable _ _)]
  exact (congrArg₂ (· + ·) hint_mat hint_osc).trans (add_zero 0)

private lemma abs_hatH1Approx_le {s0 d s : ℝ} (hs0 : s0 ∈ Set.Icc (0 : ℝ) 0.49)
    (hd : d ∈ Set.Icc 0 deltaMax) (hs : s ∈ Set.Icc (0 : ℝ) (4 * Real.pi)) :
    |hatH1Approx s0 s d| ≤ 25 := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have ⟨hC0_nn, hC0_le, _, _, _⟩ := hatC_bounds hs0 hd
  have hsq_pos : 0.24 < Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num; nlinarith [hs0.1, hs0.2])
  have ha0_ge : 1 ≤ |hatA0 s0 d| := by
    have := hatA0_neg hs0.1 hd.1; rw [abs_of_neg (by linarith [hs0.1])]; linarith [hs0.1]
  have ha_ne : hatA0 s0 d ≠ 0 := hatA0_ne_zero hs0.1 hd.1
  have h12_pos : 0 < 1 + 2 * s0 := by linarith [hs0.1]
  have hD1 : |hatD1 s0 d| ≤ 10 := by
    rw [hatD1_def, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos U2_10_pos, abs_of_nonneg (sq_nonneg _), abs_of_pos (by linarith : 0 < Real.sqrt _),
      div_le_iff₀ (by positivity [ha_ne])]
    have hpoly : (1 + 2 * s0) ^ 2 ≤ 5 := by nlinarith [hs0.1, hs0.2]
    rw [U2_10_def]; nlinarith [ha0_ge]
  have hD2 : |hatD2 s0 d| ≤ 0.2 := by
    rw [hatD2_def, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
      abs_of_pos U2_20_pos, abs_of_pos h12_pos, div_le_iff₀ (by positivity [ha_ne, h12_pos])]
    have hpoly : |5 + 4 * s0 + 4 * s0 ^ 2| ≤ 8 := by
      rw [abs_le]; constructor <;> nlinarith [hs0.1, hs0.2]
    rw [U2_20_def]; nlinarith [ha0_ge, hs0.1]
  have hDa : |hatA0Deriv d| ≤ 3 := by
    rw [hatA0Deriv_def, U2_00_def, abs_le]; constructor <;> nlinarith [hd.1]
  have ht0 : |hatA0Deriv d * hatC0 s0 d * s| ≤ 12 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hC0_nn, abs_of_nonneg hs.1]
    have hs16 : s ≤ 16 := hs.2.trans (by linarith [Real.pi_lt_four])
    exact (mul_le_mul (mul_le_mul hDa hC0_le hC0_nn (by norm_num)) hs16 hs.1
      (by positivity)).trans (by norm_num)
  have ht1 : |hatD1 s0 d * Real.sin (hatA0 s0 d * s)| ≤ 10 := by
    rw [abs_mul]; exact (mul_le_mul hD1 (Real.abs_sin_le_one _) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  have ht2 : |hatD2 s0 d * Real.sin (2 * hatA0 s0 d * s)| ≤ 0.2 := by
    rw [abs_mul]; exact (mul_le_mul hD2 (Real.abs_sin_le_one _) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  rw [hatH1Approx_def]
  linarith [abs_add_le (hatA0Deriv d * hatC0 s0 d * s + hatD1 s0 d * Real.sin (hatA0 s0 d * s))
      (hatD2 s0 d * Real.sin (2 * hatA0 s0 d * s)),
    abs_add_le (hatA0Deriv d * hatC0 s0 d * s) (hatD1 s0 d * Real.sin (hatA0 s0 d * s))]

private lemma hatHOfEnergy_sub_hatA0_le {d s0 s : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) 0.49)
    (hE : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d))
    (hs : s ∈ Set.Icc (0 : ℝ) (4 * Real.pi)) :
    |hatHOfEnergy d (hatHCPCirc s0 0 d) s - hatA0 s0 d * s| ≤ 8000 * d := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have h1 := hatHOfEnergy_first_order hd ⟨hs0.1, by linarith [hs0.2]⟩ hE hs
  have h2 := abs_hatH1Approx_le hs0 hd hs
  rw [show hatHOfEnergy d (hatHCPCirc s0 0 d) s - hatA0 s0 d * s =
      (hatHOfEnergy d (hatHCPCirc s0 0 d) s - (hatH0Approx s0 s d + d * hatH1Approx s0 s d)) +
      d * hatH1Approx s0 s d by rw [hatH0Approx_def]; ring]
  have hdh1 : |d * hatH1Approx s0 s d| ≤ 25 * d := by
    rw [abs_mul, abs_of_nonneg hd.1]; exact (mul_le_mul_of_nonneg_left h2 hd.1).trans_eq (by ring)
  have h64 : 64000 * d ^ 2 ≤ 7680 * d := by nlinarith [hd.1]
  exact (abs_add_le _ _).trans (by linarith [hd.1])

/-- Uniform `O(\delta)` mean-value integral bound for `hatBFull` over one period `hatT`. -/
lemma hatBFull_integral_bound {d s0 : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) 0.49)
    (hE : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    ‖∫ u in (0 : ℝ)..(hatPeriodOfEnergy d (hatHCPCirc s0 0 d)), hatBFull s0 d u‖ ≤ 200000 * d := by
  have ha_ne := hatA0_ne_zero hs0.1 hd.1
  set T := hatPeriodOfEnergy d (hatHCPCirc s0 0 d); set T0 := 2 * Real.pi / |hatA0 s0 d|
  have hHT : hatHOfEnergy d (hatHCPCirc s0 0 d) T = -2 * Real.pi := by
    have := hatHOfEnergy_add_period hd hE 0
    rwa [zero_add, hatHOfEnergy_zero hd hE, zero_sub, ← neg_mul] at this
  have hH0 := hatHOfEnergy_sub_hatA0_le hd hs0 hE
    ⟨(hatPeriodOfEnergy_pos hd hE).le, (hatPeriodOfEnergy_bounds hd hE).2⟩
  have hT_diff : |T - T0| ≤ 8000 * d := by
    have ha_neg : hatA0 s0 d ≤ -1 := by linarith [hatA0_neg hs0.1 hd.1, hs0.1]
    have heq : T - T0 = (-2 * Real.pi - hatA0 s0 d * T) / (-hatA0 s0 d) := by
      dsimp [T0]; rw [abs_of_neg (by linarith)]; field_simp [(by linarith : -hatA0 s0 d ≠ 0)]; ring
    rw [heq, abs_div, abs_of_pos (by linarith : 0 < -hatA0 s0 d), ← hHT]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hH0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_hatBFull s0 d).intervalIntegrable (μ := MeasureTheory.volume) 0 T0)
    ((continuous_hatBFull s0 d).intervalIntegrable (μ := MeasureTheory.volume) T0 T)
  change ‖∫ u in (0 : ℝ)..T, hatBFull s0 d u‖ ≤ 200000 * d
  rw [← hsplit, hatBFull_integral_zero_exact ha_ne, zero_add]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := T0) (b := T) (C := 24)
    (fun u _ ↦ norm_hatBFull_le hs0 hd u)
  dsimp [T] at hbd hT_diff ⊢; linarith [hbd, hT_diff, hd.1]

/-- Lemma 5.2 (`\ref{lem:scaled_eigenvalues}`): dimensionless time rescaling of the normal
variational equation, unit determinant, monodromy equality, uniform `O(\delta^2)` approximation
by `\mathbf{X}(\sigma_0) + \delta \widehat{B}(s)`, and uniform `O(\delta)` period average of
`\widehat{B}`. -/
theorem lem_scaled_eigenvalues :
    ∃ M > 0, ∀ L ∈ Set.Ioc 0 LMax, ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let E := calHCP L 0 Γ0 0 0
      let d := delta L
      let s0 := Γ0 / L
      let σ0 := sigma0OfInit s0 d
      let hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
      (∀ s : ℝ, hatPsi L E s = psiNormal L E ((4 * L ^ 7 / (3 * rho0)) * s)) ∧
        hatPsi L E 0 = 1 ∧
        (∀ s : ℝ, (hatPsi L E s).det = 1) ∧
        hatPsi L E hatT = monodromyNormal L Γ0 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) hatT,
          ‖hatVarMat L E s - (hatX0 σ0 d + d • hatBFull s0 d s)‖ ≤ M * d ^ 2) ∧
        ‖∫ u in (0 : ℝ)..hatT, hatBFull s0 d u‖ ≤ M * d := by
  refine ⟨100000000, by norm_num, fun L hL Γ0 hΓ0 hE ↦ ?_⟩
  intro E d s0 σ0 hatT
  have hd := delta_pos_and_le_deltaMax hL; have ⟨hE_eq, hEhat⟩ := hatE_of_mem hL hE
  have hs0 := div_mem_Icc_49 hL.1 hΓ0; have hPsi_eq := hatPsi_eq_psiNormal hL hE
  have hPsi_det (s : ℝ) : (hatPsi L E s).det = 1 := by
    rw [hatPsi_def]; exact TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero
      (continuous_hatVarMat hL hE) (by simp [hatVarMat_trace])
  have hPsi_T : hatPsi L E hatT = monodromyNormal L Γ0 := by
    rw [hPsi_eq, monodromyNormal_def, orbitPeriod_def, hE_eq]
  refine ⟨hPsi_eq, by rw [hatPsi_def, TauCeti.dysonSeriesLeft_zero], hPsi_det, hPsi_T, ?_,
    (hatBFull_integral_bound ⟨hd.1.le, hd.2⟩ hs0 hEhat).trans (by nlinarith [hd.1])⟩
  intro s hs
  have hs_4pi : s ∈ Set.Icc (0 : ℝ) (4 * Real.pi) :=
    ⟨hs.1, hs.2.trans (hatPeriodOfEnergy_bounds ⟨hd.1.le, hd.2⟩ hEhat).2⟩
  have hc_eq : (3 * rho0 / (4 * L ^ 7)) * ((4 * L ^ 7 / (3 * rho0)) * s) = s := by
    field_simp [hL.1.ne', rho0_pos.ne']
  have hΓ_eq : orbitGamma L E ((4 * L ^ 7 / (3 * rho0)) * s) / L =
      hatGammaOfEnergy d (hatHCPCirc s0 0 d) s := by
    rw [orbitGamma_def, hE_eq, hc_eq, mul_div_cancel_left₀ _ hL.1.ne']
  have hH_eq : orbitH L E ((4 * L ^ 7 / (3 * rho0)) * s) =
      hatHOfEnergy d (hatHCPCirc s0 0 d) s := by rw [orbitH_def, hE_eq, hc_eq]
  set gs := hatGammaOfEnergy d (hatHCPCirc s0 0 d) s
  set hs_val := hatHOfEnergy d (hatHCPCirc s0 0 d) s
  have hmat_eq : hatVarMat L E s = hatX0 gs d + d • hatBMat gs hs_val := by
    rw [hatVarMat_def, normalVarMat_def, smul_add,
      show orbitGamma L E ((4 * L ^ 7 / (3 * rho0)) * s) = L * gs by
        rw [← hΓ_eq]; field_simp [hL.1.ne'],
      originJac_rescaled_eq_hatX0 hL.1 gs, mul_div_cancel_left₀ _ hL.1.ne', hH_eq,
      smul_smul, hatBMat_def, smul_smul]
    congr 1; dsimp [d]; rw [delta_def, rho1Model_def]; field_simp [hL.1.ne', rho0_pos.ne']
  have hgs_mem : gs ∈ Set.Icc (0 : ℝ) 0.49 := by
    rw [← hΓ_eq]; exact div_mem_Icc_49 hL.1 (orbitGamma_mem_Icc hL hE _)
  have hG1 := hatGammaOfEnergy_first_order ⟨hd.1.le, hd.2⟩ ⟨hs0.1, by linarith [hs0.2]⟩ hEhat hs_4pi
  have ⟨hC0_nn, _, hC1_bd, hC2_bd, hσ0_mem⟩ := hatC_bounds hs0 ⟨hd.1.le, hd.2⟩
  set bosc := hatC1 s0 d * Real.cos (hatA0 s0 d * s) + hatC2 s0 d * Real.cos (2 * hatA0 s0 d * s)
  have hbosc_bd : |bosc| ≤ 0.8 := abs_bosc_le hC1_bd hC2_bd
  have hgs_sub_σ0_rem : |gs - (σ0 + d * bosc)| ≤ 1100 * d ^ 2 := by
    rw [show σ0 + d * bosc = s0 + d * hatGamma1Approx s0 s d by
      dsimp [σ0, bosc]; rw [sigma0OfInit_def, hatGamma1Approx_def]; ring]; exact hG1
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hgs_sub_σ0 : |gs - σ0| ≤ 140 * d := by
    rw [show gs - σ0 = (gs - (σ0 + d * bosc)) + d * bosc by ring]
    have hdb : |d * bosc| ≤ 0.8 * d := by rw [abs_mul, abs_of_pos hd.1]; nlinarith [hd.1, hbosc_bd]
    exact (abs_add_le _ _).trans (by nlinarith [hgs_sub_σ0_rem, hd.1])
  have hgs_sub_s0 : |gs - s0| ≤ 141 * d := by
    rw [show gs - s0 = (gs - σ0) + d * hatC0 s0 d by dsimp [σ0]; rw [sigma0OfInit_def]; ring]
    have hdc0 : |d * hatC0 s0 d| ≤ 0.25 * d := by
      rw [abs_mul, abs_of_pos hd.1, abs_of_nonneg hC0_nn]; nlinarith [hd.1]
    exact (abs_add_le _ _).trans (by linarith)
  have hH_sub := hatHOfEnergy_sub_hatA0_le ⟨hd.1.le, hd.2⟩ hs0 hEhat hs_4pi
  have hsplit : hatVarMat L E s - (hatX0 σ0 d + d • hatBFull s0 d s) =
      (hatX0 gs d - (hatX0 σ0 d + (gs - σ0) • hatX0Deriv σ0 d)) +
        (gs - (σ0 + d * bosc)) • hatX0Deriv σ0 d +
        d • (hatBMat gs hs_val - hatBMat s0 (hatA0 s0 d * s)) := by
    rw [hmat_eq, hatBFull_def, smul_add, smul_smul, smul_sub]
    have hsc : (gs - σ0) • hatX0Deriv σ0 d + (gs - (σ0 + d * bosc)) • hatX0Deriv σ0 d =
        (2 * gs - 2 * σ0 - d * bosc) • hatX0Deriv σ0 d := by rw [← add_smul]; congr 1; ring
    module
  rw [hsplit]
  have ht1 : ‖hatX0 gs d - (hatX0 σ0 d + (gs - σ0) • hatX0Deriv σ0 d)‖ ≤ 5000 * (140 * d) ^ 2 := by
    refine (norm_hatX0_sub_taylor ⟨hgs_mem.1, by linarith [hgs_mem.2]⟩ hσ0_mem
      ⟨hd.1.le, hd.2⟩).trans ?_
    have hsq : (gs - σ0) ^ 2 ≤ (140 * d) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgs_sub_σ0 2
    nlinarith
  have ht2 : ‖(gs - (σ0 + d * bosc)) • hatX0Deriv σ0 d‖ ≤ 16500 * d ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hgs_sub_σ0_rem (norm_hatX0Deriv_le hσ0_mem ⟨hd.1.le, hd.2⟩)
      (norm_nonneg _) (by positivity)).trans (by nlinarith [sq_nonneg d])
  have ht3 : ‖d • (hatBMat gs hs_val - hatBMat s0 (hatA0 s0 d * s))‖ ≤ 235000 * d ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd.1]
    have : ‖hatBMat gs hs_val - hatBMat s0 (hatA0 s0 d * s)‖ ≤ 235000 * d := by
      linarith [norm_hatBMat_sub_le hgs_mem hs0 hs_val (hatA0 s0 d * s), hgs_sub_s0, hH_sub]
    nlinarith [hd.1]
  have htri : ‖(hatX0 gs d - (hatX0 σ0 d + (gs - σ0) • hatX0Deriv σ0 d)) +
      (gs - (σ0 + d * bosc)) • hatX0Deriv σ0 d +
      d • (hatBMat gs hs_val - hatBMat s0 (hatA0 s0 d * s))‖ ≤
      5000 * (140 * d) ^ 2 + 16500 * d ^ 2 + 235000 * d ^ 2 :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
  linarith [htri, sq_nonneg d, show 5000 * (140 * d) ^ 2 = 98000000 * d ^ 2 by ring]

/-! ### Shared Matrix, Dyson, and Lipschitz Bounds -/

lemma aCirc_abs_le {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 0.495) : |aCirc σ| ≤ 12 := by
  rw [aCirc_def, abs_le]; constructor <;> nlinarith [hσ.1, hσ.2]

lemma bCirc_abs_le {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 0.495) : |bCirc σ| ≤ 8 := by
  rw [bCirc_def, abs_of_nonneg (mul_nonneg (by linarith [hσ.1]) (Real.sqrt_nonneg _))]
  have hsq : Real.sqrt (3 - 4 * σ - 4 * σ ^ 2) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [hσ.1, hσ.2])
  nlinarith [hσ.1, hσ.2]

lemma norm_hatX0_le {σ d : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 0.495)
    (hd : d ∈ Set.Icc 0 deltaMax) : ‖hatX0 σ d‖ ≤ 4 := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have ha := aCirc_abs_le hσ; have hb := bCirc_abs_le hσ
  have hpm (sgn : ℝ) (hsgn : |sgn| = 1) : |aDelta sgn σ d| ≤ 4 * 4 := by
    rw [aDelta_def]
    have h1 : |aCirc σ * (1 + U2_00 / 2 * d)| ≤ 13 := by
      rw [abs_mul, abs_of_pos (by rw [U2_00_def]; nlinarith [hd.1] : 0 < 1 + U2_00 / 2 * d),
        U2_00_def]; nlinarith [abs_le.mp ha, hd.1]
    have h2 : |sgn * (5 * U2_10 / 3) * d * bCirc σ| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul,
        abs_of_pos (by rw [U2_10_def]; positivity : 0 < 5 * U2_10 / 3),
        abs_of_nonneg hd.1, U2_10_def]; nlinarith [abs_le.mp hb, hd.1]
    linarith [abs_add_le (aCirc σ * (1 + U2_00 / 2 * d)) (sgn * (5 * U2_10 / 3) * d * bCirc σ)]
  have hm := hpm (-1) (by norm_num); rw [aDelta_neg_one] at hm
  have hp := hpm 1 (by norm_num); rw [aDelta_one] at hp
  rw [hatX0_def]; exact norm_skew2_le hm hp

lemma norm_dysonSeriesLeft_le {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {K T : ℝ}
    (hA : Continuous A) (hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖A t‖ ≤ K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖TauCeti.dysonSeriesLeft A t‖ ≤ Real.exp (K * t) := by
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := TauCeti.dysonSeriesLeft A) (f' := fun u ↦ A u * TauCeti.dysonSeriesLeft A u)
    (δ := 1) (K := K) (ε := 0) (a := 0) (b := T)
    (TauCeti.continuous_dysonSeriesLeft hA).continuousOn
    (fun u _ ↦ (TauCeti.hasDerivAt_dysonSeriesLeft hA u).hasDerivWithinAt)
    (by rw [TauCeti.dysonSeriesLeft_zero, norm_one])
    (fun u hu ↦ ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hbd u ⟨hu.1, hu.2.le⟩) (norm_nonneg _))).trans_eq (add_zero _).symm) t ht
  simpa [gronwallBound_ε0, sub_zero] using hg

lemma finTwo_det_one_add (E : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + E).det = 1 + E.trace + E.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]; ring

private lemma entry_abs_le (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : |A i j| ≤ ‖A‖ := by
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm A i j

lemma abs_trace_le_two_norm (A : Matrix (Fin 2) (Fin 2) ℝ) : |A.trace| ≤ 2 * ‖A‖ := by
  rw [Matrix.trace_fin_two]
  linarith [abs_add_le (A 0 0) (A 1 1), entry_abs_le A 0 0, entry_abs_le A 1 1]

lemma abs_det_le_two_norm_sq (A : Matrix (Fin 2) (Fin 2) ℝ) : |A.det| ≤ 2 * ‖A‖ ^ 2 := by
  rw [Matrix.det_fin_two]
  have hm (i j k l : Fin 2) : |A i j * A k l| ≤ ‖A‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (entry_abs_le A i j) (entry_abs_le A k l) (abs_nonneg _) (norm_nonneg _)
  linarith [abs_sub (A 0 0 * A 1 1) (A 0 1 * A 1 0), hm 0 0 1 1, hm 0 1 1 0]

lemma det_add_sub_det (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    |(A + B).det - A.det| ≤ 4 * ‖A‖ * ‖B‖ + 2 * ‖B‖ ^ 2 := by
  have hp (X Y : Matrix (Fin 2) (Fin 2) ℝ) (i j k l : Fin 2) : |X i j * Y k l| ≤ ‖X‖ * ‖Y‖ := by
    rw [abs_mul]
    exact mul_le_mul (entry_abs_le X i j) (entry_abs_le Y k l) (abs_nonneg _) (norm_nonneg _)
  rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp only [Matrix.add_apply]
  rw [show (A 0 0 + B 0 0) * (A 1 1 + B 1 1) - (A 0 1 + B 0 1) * (A 1 0 + B 1 0) -
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) =
      (A 0 0 * B 1 1 + A 1 1 * B 0 0) - (A 0 1 * B 1 0 + A 1 0 * B 0 1) +
        (B 0 0 * B 1 1 - B 0 1 * B 1 0) by ring]
  have hpB (i j k l : Fin 2) : |B i j * B k l| ≤ ‖B‖ ^ 2 := by rw [sq]; exact hp B B i j k l
  linarith [abs_add_le ((A 0 0 * B 1 1 + A 1 1 * B 0 0) - (A 0 1 * B 1 0 + A 1 0 * B 0 1))
    (B 0 0 * B 1 1 - B 0 1 * B 1 0),
    abs_sub (A 0 0 * B 1 1 + A 1 1 * B 0 0) (A 0 1 * B 1 0 + A 1 0 * B 0 1),
    abs_add_le (A 0 0 * B 1 1) (A 1 1 * B 0 0), abs_add_le (A 0 1 * B 1 0) (A 1 0 * B 0 1),
    abs_sub (B 0 0 * B 1 1) (B 0 1 * B 1 0),
    hp A B 0 0 1 1, hp A B 1 1 0 0, hp A B 0 1 1 0, hp A B 1 0 0 1, hpB 0 0 1 1, hpB 0 1 1 0]

lemma monodromy_setup {L Γ0 : ℝ} (hL : L ∈ Set.Ioc 0 LMax) (hΓ0 : Γ0 ∈ Set.Icc 0 (0.49 * L))
    (hE : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L)) :
    let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
    let hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
    (0 < d ∧ d ≤ deltaMax) ∧ s0 ∈ Set.Icc (0 : ℝ) 0.49 ∧
      hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) ∧
      σ0 ∈ Set.Icc (0 : ℝ) 0.495 ∧ 0 < hatT ∧ hatT ≤ 4 * Real.pi ∧ hatT ≤ 16 := by
  have hd := delta_pos_and_le_deltaMax hL; have ⟨_, hEhat⟩ := hatE_of_mem hL hE
  have hs0 := div_mem_Icc_49 hL.1 hΓ0; have ⟨_, _, _, _, hσ0⟩ := hatC_bounds hs0 ⟨hd.1.le, hd.2⟩
  have hTl := (hatPeriodOfEnergy_bounds ⟨hd.1.le, hd.2⟩ hEhat).2
  exact ⟨hd, hs0, hEhat, hσ0, hatPeriodOfEnergy_pos ⟨hd.1.le, hd.2⟩ hEhat, hTl,
    hTl.trans (by linarith [Real.pi_lt_four])⟩

lemma hatHCPCirc_strictAntiOn_49 {h d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    StrictAntiOn (fun s ↦ hatHCPCirc s h d) (Set.Icc (0 : ℝ) 0.49) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (0 : ℝ) 0.49)
    (fun s hs ↦ ((hasDerivAt_hatHCPCirc (by linarith [hs.1]) (by linarith [hs.2])).continuousAt
      ).continuousWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hasDerivAt_hatHCPCirc (by linarith [hs.1]) (by linarith [hs.2])).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (lem_firstcondition_op (h := h) ⟨hs.1.le, hs.2.le⟩ hd).2.2.2.2.2.2.2)

lemma hatHCPCirc_admissible_of_le_40 {d s0 : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) 0.40) :
    hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hhi : hatHCPCirc s0 0 d ≤ hatEMax d := by
    rw [hatEMax_def]
    exact (hatHCPCirc_strictAntiOn_49 hd).antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨hs0.1, by linarith [hs0.2]⟩ hs0.1
  have hmin : hatEMin d < -7 := by
    have hsq49 : Real.sqrt ((1 - 2 * (0.49 : ℝ)) * (3 + 2 * 0.49)) < 1 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsq49_nn := Real.sqrt_nonneg ((1 - 2 * (0.49 : ℝ)) * (3 + 2 * 0.49))
    rw [hatEMin_def, hatHCPCirc_def, U2_00_def, U2_10_def, U2_20_def, Real.cos_pi,
      Real.cos_two_pi]; nlinarith [hd.1]
  have hlo : -6.6 < hatHCPCirc s0 0 d := by
    have hsq_le : Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) ≤ 2 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [hs0.1, hs0.2])
    have hsq_nn := Real.sqrt_nonneg ((1 - 2 * s0) * (3 + 2 * s0))
    rw [hatHCPCirc_def, U2_00_def, U2_10_def, U2_20_def, Real.cos_zero,
      show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero, mul_one, mul_one]
    have hmul : 2 * 0.547442 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) ≤ 4 := by
      nlinarith [hs0.1, hs0.2]
    nlinarith [hd.1, hs0.1, hs0.2]
  exact ⟨by linarith, hhi⟩

lemma norm_dysonConst_sub_le {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ‖A‖ ≤ 4) (hB : ‖B‖ ≤ 4) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 16) :
    ‖TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ A) u - TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ B) u‖ ≤
      16 * Real.exp 64 ^ 2 * ‖A - B‖ := by
  rw [TauCeti.dysonSeriesLeft_sub_dysonSeriesLeft (p := fun _ : ℝ ↦ B) (q := fun _ : ℝ ↦ A)
    continuous_const continuous_const u]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
    (C := Real.exp 64 ^ 2 * ‖A - B‖) fun s hs ↦ by
      rw [Set.uIoc_of_le hu.1] at hs
      have hsub1 : u - s ∈ Set.Icc (0 : ℝ) 16 := ⟨by linarith [hs.2], by linarith [hs.1, hu.2]⟩
      have h1 : ‖TauCeti.linearPropagator (fun _ : ℝ ↦ B) u s‖ ≤ Real.exp 64 := by
        rw [TauCeti.linearPropagator_const, ← TauCeti.dysonSeriesLeft_const B (u - s)]
        exact (norm_dysonSeriesLeft_le continuous_const (fun _ _ ↦ hB) hsub1).trans
          (Real.exp_le_exp.mpr (by nlinarith [hsub1.2]))
      have h2 : ‖TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ A) s‖ ≤ Real.exp 64 :=
        (norm_dysonSeriesLeft_le continuous_const (fun _ _ ↦ hA)
          ⟨hs.1.le, hs.2.trans hu.2⟩).trans (Real.exp_le_exp.mpr (by nlinarith [hs.2, hu.2]))
      exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) h2 (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
  rw [sub_zero, abs_of_nonneg hu.1] at hint
  exact (hint.trans (mul_le_mul_of_nonneg_left hu.2
    (mul_nonneg (sq_nonneg _) (norm_nonneg _)))).trans_eq (by ring)

end Papers.arxiv_2405_14593

end

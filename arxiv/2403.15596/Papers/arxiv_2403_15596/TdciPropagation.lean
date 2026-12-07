module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Karnamohit
   Ranka, Christine M. Isborn, "Incorporating memory into propagation of 1-electron reduced
   density matrices", arXiv:2403.15596, https://arxiv.org/abs/2403.15596, DOI:
   https://doi.org/10.1063/5.0223327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2403_15596.HermitianBasis
public import Papers.arxiv_2403_15596.LinearDelay
public import Papers.arxiv_2403_15596.ReducedDensity
public import Papers.arxiv_2403_15596.SlaterOrbitals
public import Papers.arxiv_2403_15596.SuperoperatorSchur
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Time-Delay 1RDM Propagation, Constraint Preservation, and Error Metrics

This module formalizes the TDCI 1-electron reduced density matrix (1RDM) time-delay propagation
equations, symmetry/trace constraint preservation, and error metrics from
`mainREVISED.tex` (Harish S. Bhat, Hardeep Bassi, Karnamohit Ranka,
and Christine M. Isborn, *Incorporating Memory into Propagation of 1-Electron Reduced Density
Matrices*, `arXiv:2403.15596v4`), proved under standard Lean axioms:

1. **TDCI superoperator propagator and backward Kronecker factors** (Section 3.2, Section 4.3,
   Appendix A.2): `tdciHamiltonian`, `tdciStepPropagator`, `tdciCProd`, `tdciAProd`, `tdciDBlock`,
   `tdciDelayMatrix`, `rdmObsVec`, and `tdciDelayMatrix_eq_delaySysMatrix`.
2. **Exact and SVD-truncated 1RDM propagation** (Proposition 2 `\label{Qprop}`,
   `\label{eqn:Qprop}`, `\label{eqn:sigreltol}`): `qprop_exact`, `qprop_of_ciWavefn`,
   `qprop_truncated_svd_of_rtol`, and `qprop_truncated_svd`.
3. **Constraint-preserving propagation and Section 6 affine map** (Proposition 6
   `\label{Qpropsymm}`, `\label{eqn:Qpropsymm}`, constant trace line 642, Section 6 line 878):
   `zeroLiftAffineMap`, `qpropsymm_exact`, `bTensor_conj_swap`, `qpropsymmAffineMap`, and
   `qpropsymm_preserves_constraints`.
4. **Section 5 error metrics and delay-orbit exactness** (`\label{eqn:RMSE}`, `\label{eqn:MAE}`,
   `\label{eqn:residual}`): `rdmRMSE`, `rdmMAE`, `linearResidual`, `tdciDelayOrbit`, and exactness
   of `tdciDelayOrbit` (`rdmRMSE_tdciDelayOrbit_eq_zero`, `rdmMAE_tdciDelayOrbit_eq_zero`).

## Main declarations

- `Papers.«arxiv-2403.15596».tdciHamiltonian`, `Papers.«arxiv-2403.15596».tdciStepPropagator`,
  `Papers.«arxiv-2403.15596».tdciCProd`, `Papers.«arxiv-2403.15596».tdciAProd`,
  `Papers.«arxiv-2403.15596».tdciDBlock`, `Papers.«arxiv-2403.15596».tdciDelayMatrix`,
  `Papers.«arxiv-2403.15596».rdmObsVec`,
  `Papers.«arxiv-2403.15596».tdciDelayMatrix_eq_delaySysMatrix`
- `Papers.«arxiv-2403.15596».qprop_exact`, `Papers.«arxiv-2403.15596».qprop_of_ciWavefn`,
  `Papers.«arxiv-2403.15596».qprop_truncated_svd_of_rtol`,
  `Papers.«arxiv-2403.15596».qprop_truncated_svd`
- `Papers.«arxiv-2403.15596».zeroLiftAffineMap`, `Papers.«arxiv-2403.15596».qpropsymm_exact`,
  `Papers.«arxiv-2403.15596».bTensor_conj_swap`, `Papers.«arxiv-2403.15596».qpropsymmAffineMap`,
  `Papers.«arxiv-2403.15596».qpropsymm_preserves_constraints`
- `Papers.«arxiv-2403.15596».rdmRMSE`, `Papers.«arxiv-2403.15596».rdmMAE`,
  `Papers.«arxiv-2403.15596».linearResidual`, `Papers.«arxiv-2403.15596».tdciDelayOrbit`,
  `Papers.«arxiv-2403.15596».tdciDelayOrbit_eq_of_qpropsymm`,
  `Papers.«arxiv-2403.15596».rdmRMSE_tdciDelayOrbit_eq_zero`

## Source correspondence

- `\label{eqn:matrixham}`: `tdciHamiltonian`, `tdciHamiltonian_isHermitian`.
- `\label{eqn:discsuper}`, `\label{eqn:kronsum}`, `\label{eqn:CjAj}`, `\label{eqn:Bsubj}`,
  `\label{eqn:cj}`, `\label{eqn:aj}`, `\label{eqn:Mtql}`: `tdciStepPropagator`,
  `tdciStepPropagator_eq_kronecker`, `tdciStepPropagator_mem_unitaryGroup`,
  `vecCol_exp_neg_I_mul_mul_exp_I`, `tdciCProd`, `tdciAProd`,
  `tdciAProd_eq_conjTranspose_tdciCProd`, `tdciCProd_transpose_kronecker_tdciAProd`, `tdciDBlock`,
  `tdciDelayMatrix`, `rdmObsVec`, `tdciDelayMatrix_eq_delaySysMatrix`.
- Proposition 2 (`\label{Qprop}`, `\label{eqn:Qprop}`, `\label{eqn:sigreltol}`): `qprop_exact`,
  `qprop_of_ciWavefn`, `qprop_truncated_svd_of_rtol`, `qprop_truncated_svd`.
- Proposition 6 (`\label{Qpropsymm}`, `\label{eqn:Qpropsymm}`, line 642, line 878):
  `zeroLiftAffineMap`, `qpropsymm_exact`, `bTensor_conj_swap`, `rdmOfP_isHermitian`,
  `qpropsymmAffineMap`, `qpropsymm_preserves_constraints`.
- Section 5 (`\label{eqn:RMSE}`, `\label{eqn:MAE}`, `\label{eqn:residual}`, lines 714–728,
  842–846): `rdmRMSE`, `rdmMAE`, `linearResidual`, `tdciDelayOrbit`,
  `tdciDelayOrbit_eq_of_qpropsymm`, `rdmRMSE_tdciDelayOrbit_eq_zero`,
  `rdmMAE_tdciDelayOrbit_eq_zero`.

## Formalization notes

None (see `HermitianBasis.lean` for Proposition 5 zero-pattern side-condition errata).
-/

public section

open MeasureTheory
open scoped Matrix ComplexOrder Kronecker

namespace Papers.arxiv_2403_15596

/-! ### 1. TDCI Superoperator Propagator and Backward Kronecker Factors -/

section TdciPropagator

/-- Dipole-approximation TDCI Hamiltonian `H(t) = H₀ + f(t) • M_dip` (`eqn:matrixham`). -/
def tdciHamiltonian {N_C : ℕ} (H₀ M_dip : Matrix (Fin N_C) (Fin N_C) ℂ) (f : ℝ → ℝ)
    (t : ℝ) : Matrix (Fin N_C) (Fin N_C) ℂ :=
  H₀ + (f t : ℂ) • M_dip

theorem tdciHamiltonian_def {N_C : ℕ} (H₀ M_dip : Matrix (Fin N_C) (Fin N_C) ℂ) (f : ℝ → ℝ)
    (t : ℝ) : tdciHamiltonian H₀ M_dip f t = H₀ + (f t : ℂ) • M_dip := by rfl

@[simp, grind =] theorem tdciHamiltonian_apply {N_C : ℕ}
    (H₀ M_dip : Matrix (Fin N_C) (Fin N_C) ℂ) (f : ℝ → ℝ) (t : ℝ) (i j : Fin N_C) :
    tdciHamiltonian H₀ M_dip f t i j = H₀ i j + (f t : ℂ) * M_dip i j := by
  simp [tdciHamiltonian_def]

/-- When `H₀` and `M_dip` are Hermitian and `f` is real-valued, `tdciHamiltonian` is Hermitian. -/
theorem tdciHamiltonian_isHermitian {N_C : ℕ} {H₀ M_dip : Matrix (Fin N_C) (Fin N_C) ℂ}
    (hH₀ : H₀.IsHermitian) (hM : M_dip.IsHermitian) (f : ℝ → ℝ) (t : ℝ) :
    (tdciHamiltonian H₀ M_dip f t).IsHermitian := by
  rw [tdciHamiltonian_def]
  exact hH₀.add (hM.smul (by rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]))

/-- Discrete superoperator step propagator `exp((-i Δt) • ℋ(s))` (`eqn:discsuper`). -/
noncomputable def tdciStepPropagator {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (s : ℕ) : Matrix (Fin N_C × Fin N_C) (Fin N_C × Fin N_C) ℂ :=
  NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • superHamiltonian (H s))

theorem tdciStepPropagator_def {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (s : ℕ) :
    tdciStepPropagator H Δt s =
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • superHamiltonian (H s)) := by rfl

/-- Kronecker-exponential factorization of `tdciStepPropagator` (`eqn:kronsum`). -/
theorem tdciStepPropagator_eq_kronecker {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (s : ℕ) :
    tdciStepPropagator H Δt s =
      NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H s)ᵀ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H s) := by
  rw [tdciStepPropagator_def, exp_neg_I_dt_superHamiltonian]

/-- When `(H s).IsHermitian`, `tdciStepPropagator H Δt s` is unitary. -/
theorem tdciStepPropagator_mem_unitaryGroup {N_C : ℕ} {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    (Δt : ℝ) {s : ℕ} (hs : (H s).IsHermitian) :
    tdciStepPropagator H Δt s ∈ Matrix.unitaryGroup (Fin N_C × Fin N_C) ℂ := by
  rw [tdciStepPropagator_def]; exact exp_neg_I_dt_superHamiltonian_mem_unitaryGroup hs Δt

/-- Vectorized unitary similarity step `vecCol (exp(-i Δt H(s)) P exp(i Δt H(s))) =
tdciStepPropagator H Δt s *ᵥ vecCol P`. -/
theorem vecCol_exp_neg_I_mul_mul_exp_I {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (s : ℕ) (P : Matrix (Fin N_C) (Fin N_C) ℂ) :
    vecCol (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H s) * P *
        NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H s)) =
      tdciStepPropagator H Δt s *ᵥ vecCol P := by
  rw [vecCol_mul_mul, ← Matrix.exp_transpose, Matrix.transpose_smul,
    ← tdciStepPropagator_eq_kronecker]

/-- Right-growing backward propagator product `C_m(t)` from `eqn:cj`. -/
noncomputable def tdciCProd {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (t : ℕ) :
    ℕ → Matrix (Fin N_C) (Fin N_C) ℂ
  | 0 => 1
  | m + 1 => tdciCProd H Δt t m * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H (t - (m + 1)))

@[simp, grind =] theorem tdciCProd_zero {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (t : ℕ) : tdciCProd H Δt t 0 = 1 := by rfl

@[simp, grind =] theorem tdciCProd_succ {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (t m : ℕ) :
    tdciCProd H Δt t (m + 1) =
      tdciCProd H Δt t m * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H (t - (m + 1))) := by rfl

@[grind =] theorem tdciCProd_one {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (t : ℕ) :
    tdciCProd H Δt t 1 = NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H (t - 1)) := by simp

/-- Left-growing backward propagator product `A_m(t)` from `eqn:aj`. -/
noncomputable def tdciAProd {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (t : ℕ) :
    ℕ → Matrix (Fin N_C) (Fin N_C) ℂ
  | 0 => 1
  | m + 1 => NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H (t - (m + 1))) * tdciAProd H Δt t m

@[simp, grind =] theorem tdciAProd_zero {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (t : ℕ) : tdciAProd H Δt t 0 = 1 := by rfl

@[simp, grind =] theorem tdciAProd_succ {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (t m : ℕ) :
    tdciAProd H Δt t (m + 1) =
      NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H (t - (m + 1))) * tdciAProd H Δt t m := by rfl

@[grind =] theorem tdciAProd_one {N_C : ℕ} (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (t : ℕ) :
    tdciAProd H Δt t 1 = NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H (t - 1)) := by simp

private lemma exp_neg_I_dt_mem_unitaryGroup {N_C : ℕ} {H : Matrix (Fin N_C) (Fin N_C) ℂ}
    (hH : H.IsHermitian) (Δt : ℝ) :
    NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) ∈ Matrix.unitaryGroup (Fin N_C) ℂ := by
  have hEq : (-Complex.I * (Δt : ℂ)) • H = (Complex.I * ((-Δt : ℝ) : ℂ)) • H := by
    push_cast; ring_nf
  rw [hEq]; exact exp_I_smul_mem_unitaryGroup hH (-Δt)

private lemma conjTranspose_exp_neg_I_dt {N_C : ℕ} {H : Matrix (Fin N_C) (Fin N_C) ℂ}
    (hH : H.IsHermitian) (Δt : ℝ) :
    (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp [mul_comm]

private lemma conjTranspose_exp_I_dt {N_C : ℕ} {H : Matrix (Fin N_C) (Fin N_C) ℂ}
    (hH : H.IsHermitian) (Δt : ℝ) :
    (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H))ᴴ =
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp [mul_comm]

/-- When `H s` is Hermitian on `[t - m, t)` and `m ≤ t`, `tdciCProd H Δt t m` is unitary. -/
theorem tdciCProd_mem_unitaryGroup {N_C : ℕ} {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    (Δt : ℝ) {t m : ℕ} (hm : m ≤ t) (hH : ∀ s, t - m ≤ s → s < t → (H s).IsHermitian) :
    tdciCProd H Δt t m ∈ Matrix.unitaryGroup (Fin N_C) ℂ := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [tdciCProd_succ]
    exact Submonoid.mul_mem _ (ih (Nat.le_of_succ_le hm) fun s hs hlt ↦ hH s (by omega) hlt)
      (exp_neg_I_dt_mem_unitaryGroup (hH (t - (m + 1)) le_rfl (by omega)) Δt)

/-- When `H s` is Hermitian on `[t - m, t)` and `m ≤ t`, `tdciAProd H Δt t m` is unitary. -/
theorem tdciAProd_mem_unitaryGroup {N_C : ℕ} {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    (Δt : ℝ) {t m : ℕ} (hm : m ≤ t) (hH : ∀ s, t - m ≤ s → s < t → (H s).IsHermitian) :
    tdciAProd H Δt t m ∈ Matrix.unitaryGroup (Fin N_C) ℂ := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [tdciAProd_succ]
    exact Submonoid.mul_mem _
      (exp_I_smul_mem_unitaryGroup (hH (t - (m + 1)) le_rfl (by omega)) Δt)
      (ih (Nat.le_of_succ_le hm) fun s hs hlt ↦ hH s (by omega) hlt)

/-- When `H s` is Hermitian on `[t - m, t)` and `m ≤ t`, `A_m(t) = C_m(t)ᴴ` (Appendix A.2). -/
theorem tdciAProd_eq_conjTranspose_tdciCProd {N_C : ℕ} {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    (Δt : ℝ) {t m : ℕ} (hm : m ≤ t) (hH : ∀ s, t - m ≤ s → s < t → (H s).IsHermitian) :
    tdciAProd H Δt t m = (tdciCProd H Δt t m)ᴴ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tdciAProd_succ, tdciCProd_succ, Matrix.conjTranspose_mul,
      conjTranspose_exp_neg_I_dt (hH (t - (m + 1)) le_rfl (by omega)) Δt,
      ih (Nat.le_of_succ_le hm) fun s hs hlt ↦ hH s (by omega) hlt]

private lemma conjTranspose_kronecker {m n p q : Type*} (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, star_mul']

/-- Kronecker factorization of the backward superoperator product:
`(C_m(t))ᵀ ⊗ₖ A_m(t) = backwardUnitaryProd (tdciStepPropagator H Δt) t m` when `m ≤ t` and
`H s` is Hermitian on `[t - m, t)`. -/
theorem tdciCProd_transpose_kronecker_tdciAProd {N_C : ℕ}
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} (Δt : ℝ) {t m : ℕ} (hm : m ≤ t)
    (hH : ∀ s, t - m ≤ s → s < t → (H s).IsHermitian) :
    (tdciCProd H Δt t m)ᵀ ⊗ₖ tdciAProd H Δt t m =
      backwardUnitaryProd (tdciStepPropagator H Δt) t m := by
  induction m with
  | zero =>
    rw [tdciCProd_zero, tdciAProd_zero, Matrix.transpose_one, Matrix.one_kronecker_one,
      backwardUnitaryProd_zero]
  | succ m ih =>
    have hm' : m ≤ t := Nat.le_of_succ_le hm
    have hHs : (H (t - (m + 1))).IsHermitian := hH (t - (m + 1)) le_rfl (by omega)
    have hstep : (tdciStepPropagator H Δt (t - (m + 1)))ᴴ =
        (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H (t - (m + 1))))ᵀ ⊗ₖ
          NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H (t - (m + 1))) := by
      rw [tdciStepPropagator_eq_kronecker, conjTranspose_kronecker,
        conjTranspose_exp_I_dt hHs.transpose Δt,
        conjTranspose_exp_neg_I_dt hHs Δt, ← Matrix.exp_transpose, Matrix.transpose_smul]
    rw [tdciCProd_succ, tdciAProd_succ, Matrix.transpose_mul, Matrix.mul_kronecker_mul,
      backwardUnitaryProd_succ, hstep, ih hm' fun s hs hlt ↦ hH s (by omega) hlt]

/-- Delay block `𝒟_j = B̃ * (C_{jk}(t)ᵀ ⊗ₖ A_{jk}(t))` (`eqn:Bsubj`). -/
noncomputable def tdciDBlock {K N_C : ℕ}
    (Btilde : Matrix (Fin K × Fin K) (Fin N_C × Fin N_C) ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (k t j : ℕ) :
    Matrix (Fin K × Fin K) (Fin N_C × Fin N_C) ℂ :=
  Btilde * ((tdciCProd H Δt t (j * k))ᵀ ⊗ₖ tdciAProd H Δt t (j * k))

theorem tdciDBlock_def {K N_C : ℕ} (Btilde : Matrix (Fin K × Fin K) (Fin N_C × Fin N_C) ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (k t j : ℕ) :
    tdciDBlock Btilde H Δt k t j =
      Btilde * ((tdciCProd H Δt t (j * k))ᵀ ⊗ₖ tdciAProd H Δt t (j * k)) := by rfl

@[simp, grind =] theorem tdciDBlock_zero {K N_C : ℕ}
    (Btilde : Matrix (Fin K × Fin K) (Fin N_C × Fin N_C) ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (k t : ℕ) :
    tdciDBlock Btilde H Δt k t 0 = Btilde := by simp [tdciDBlock_def]

/-- Stacked TDCI delay matrix `M(t)` with block rows `𝒟_j` for `0 ≤ j ≤ l` (`eqn:Mtql`). -/
noncomputable def tdciDelayMatrix {K N_C : ℕ}
    (Btilde : Matrix (Fin K × Fin K) (Fin N_C × Fin N_C) ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l k t : ℕ) :
    Matrix (Fin (l + 1) × (Fin K × Fin K)) (Fin N_C × Fin N_C) ℂ :=
  Matrix.of fun ji col ↦ tdciDBlock Btilde H Δt k t ji.1.val ji.2 col

theorem tdciDelayMatrix_def {K N_C : ℕ} (Btilde : Matrix (Fin K × Fin K) (Fin N_C × Fin N_C) ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l k t : ℕ) :
    tdciDelayMatrix Btilde H Δt l k t =
      Matrix.of fun ji col ↦ tdciDBlock Btilde H Δt k t ji.1.val ji.2 col := by rfl

@[simp, grind =] theorem tdciDelayMatrix_apply {K N_C : ℕ}
    (Btilde : Matrix (Fin K × Fin K) (Fin N_C × Fin N_C) ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l k t : ℕ)
    (ji : Fin (l + 1) × (Fin K × Fin K)) (col : Fin N_C × Fin N_C) :
    tdciDelayMatrix Btilde H Δt l k t ji col = tdciDBlock Btilde H Δt k t ji.1.val ji.2 col := by
  rfl

/-- Stacked strided 1RDM observation vector `q_l(t)` (`eqn:Mtql`). -/
def rdmObsVec {K : ℕ} (Q : ℕ → Matrix (Fin K) (Fin K) ℂ) (l k t : ℕ) :
    Fin (l + 1) × (Fin K × Fin K) → ℂ :=
  delayObsVec (fun s ↦ vecCol (Q s)) l k t

theorem rdmObsVec_def {K : ℕ} (Q : ℕ → Matrix (Fin K) (Fin K) ℂ) (l k t : ℕ) :
    rdmObsVec Q l k t = delayObsVec (fun s ↦ vecCol (Q s)) l k t := by rfl

@[simp, grind =] theorem rdmObsVec_apply {K : ℕ} (Q : ℕ → Matrix (Fin K) (Fin K) ℂ)
    (l k t : ℕ) (ji : Fin (l + 1) × (Fin K × Fin K)) :
    rdmObsVec Q l k t ji = vecCol (Q (t - ji.1.val * k)) ji.2 := by
  rw [rdmObsVec_def, delayObsVec_apply]

/-- Identification of `tdciDelayMatrix` with `delaySysMatrix` of `LinearDelay` under `l * k ≤ t`
and Hermiticity on `[t - l * k, t)`. -/
theorem tdciDelayMatrix_eq_delaySysMatrix {K N_C : ℕ}
    (Btilde : Matrix (Fin K × Fin K) (Fin N_C × Fin N_C) ℂ)
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} (Δt : ℝ) {l k t : ℕ} (hlk : l * k ≤ t)
    (hH : ∀ s, t - l * k ≤ s → s < t → (H s).IsHermitian) :
    tdciDelayMatrix Btilde H Δt l k t =
      delaySysMatrix Btilde (tdciStepPropagator H Δt) l k t := by
  ext ⟨j, r⟩ col
  have hjk : j.val * k ≤ l * k := Nat.mul_le_mul_right k (Nat.lt_succ_iff.mp j.isLt)
  rw [tdciDelayMatrix_apply, tdciDBlock_def, delaySysMatrix_apply,
    tdciCProd_transpose_kronecker_tdciAProd Δt (hjk.trans hlk)
      fun s hs hlt ↦ hH s ((Nat.sub_le_sub_left hjk t).trans hs) hlt]

/-- Vectorized form of `Q = rdmOfP B P` (`eqn:matvec`). -/
theorem vecCol_rdmOfP {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (P : Matrix (Fin N_C) (Fin N_C) ℂ) : vecCol (rdmOfP B P) = bMatrix B *ᵥ vecCol P := by
  ext ⟨c, b⟩; rw [vecCol_apply, ← bMatrix_mulVec_entry B P c b, vecCol_def]

/-- TDCI stacked observation equation `q_l(t) = M(t) *ᵥ vecCol (P t)` (`eqn:bigsys`). -/
theorem rdmObsVec_eq_tdciDelayMatrix_mulVec {K N_C : ℕ}
    (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ) {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    (Δt : ℝ) {P : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Q : ℕ → Matrix (Fin K) (Fin K) ℂ}
    {l k t : ℕ} (hlk : l * k ≤ t) (hH : ∀ s, t - l * k ≤ s → s < t → (H s).IsHermitian)
    (hP : ∀ s, t - l * k ≤ s → s < t →
      vecCol (P (s + 1)) = tdciStepPropagator H Δt s *ᵥ vecCol (P s))
    (hQ : ∀ s, t - l * k ≤ s → s ≤ t → Q s = rdmOfP B (P s)) :
    rdmObsVec Q l k t = tdciDelayMatrix (bMatrix B) H Δt l k t *ᵥ vecCol (P t) := by
  rw [rdmObsVec_def, tdciDelayMatrix_eq_delaySysMatrix (bMatrix B) Δt hlk hH]
  exact delayObsVec_eq_delaySysMatrix_mulVec (R := bMatrix B) (A := tdciStepPropagator H Δt)
    (z := fun s ↦ vecCol (P s)) (y := fun s ↦ vecCol (Q s)) hlk hP
    (fun s hs hle ↦ by rw [hQ s hs hle, vecCol_rdmOfP])
    (fun s hs hlt ↦ tdciStepPropagator_mem_unitaryGroup Δt (hH s hs hlt))

end TdciPropagator

/-! ### 2. Proposition 2 (`Qprop`, `eqn:Qprop`, `eqn:sigreltol`) -/

section Proposition2

/-- **Proposition 2 (`Qprop`, `eqn:Qprop`)**: under full column rank of `tdciDelayMatrix`,
discrete superoperator propagation of `P` implies the closed time-delay propagation equation for
`Q`. -/
theorem qprop_exact {K N_C : ℕ} {B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ}
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Δt : ℝ} {P : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    {Q : ℕ → Matrix (Fin K) (Fin K) ℂ} {l k t : ℕ} (hlk : l * k ≤ t)
    (hH : ∀ s, t - l * k ≤ s → s < t → (H s).IsHermitian)
    (hP : ∀ s ≤ t, vecCol (P (s + 1)) = tdciStepPropagator H Δt s *ᵥ vecCol (P s))
    (hQ : ∀ s ≤ t + 1, Q s = rdmOfP B (P s))
    (hrank : (tdciDelayMatrix (bMatrix B) H Δt l k t).rank = N_C * N_C) :
    vecCol (Q (t + 1)) =
      (bMatrix B *
          (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
            NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t))) *ᵥ
        ((tdciDelayMatrix (bMatrix B) H Δt l k t).pinv *ᵥ rdmObsVec Q l k t) := by
  have hM := tdciDelayMatrix_eq_delaySysMatrix (bMatrix B) Δt hlk hH
  have hrank' : (delaySysMatrix (bMatrix B) (tdciStepPropagator H Δt) l k t).rank =
      Fintype.card (Fin N_C × Fin N_C) := by
    rw [← hM, Fintype.card_prod, Fintype.card_fin, hrank]
  have hprop := delay_propagation_unitary (R := bMatrix B) (A := tdciStepPropagator H Δt)
    (z := fun s ↦ vecCol (P s)) (y := fun s ↦ vecCol (Q s)) hlk hP
    (fun s hs ↦ by rw [hQ s hs, vecCol_rdmOfP])
    (fun s hs hlt ↦ tdciStepPropagator_mem_unitaryGroup Δt (hH s hs hlt)) hrank'
  rw [hprop, delayPropagator_def, tdciStepPropagator_eq_kronecker, ← hM, ← rdmObsVec_def,
    Matrix.mulVec_mulVec]

/-- One discrete Schrödinger step `a (s + 1) = exp(-i Δt H(s)) a(s)` induces unitary conjugation
`P (s + 1) = exp(-i Δt H(s)) * P s * exp(i Δt H(s))` on `fullDensityMatrix (a s)`. -/
theorem fullDensityMatrix_step_of_schrodinger {N_C : ℕ} {H : Matrix (Fin N_C) (Fin N_C) ℂ}
    (hH : H.IsHermitian) (Δt : ℝ) {a aNext : Fin N_C → ℂ}
    (ha : aNext = NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) *ᵥ a) :
    fullDensityMatrix aNext =
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) * fullDensityMatrix a *
        NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H) := by
  rw [← conjTranspose_exp_neg_I_dt hH Δt]
  ext i j
  simp only [fullDensityMatrix_apply, ha, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Vectorized form of `fullDensityMatrix_step_of_schrodinger`. -/
theorem vecCol_fullDensityMatrix_step_of_schrodinger {N_C : ℕ}
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Δt : ℝ} {s : ℕ} (hH : (H s).IsHermitian)
    {a : ℕ → Fin N_C → ℂ}
    (ha : a (s + 1) = NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H s) *ᵥ a s) :
    vecCol (fullDensityMatrix (a (s + 1))) =
      tdciStepPropagator H Δt s *ᵥ vecCol (fullDensityMatrix (a s)) := by
  rw [fullDensityMatrix_step_of_schrodinger hH Δt ha, vecCol_exp_neg_I_mul_mul_exp_I]

/-- **Proposition 2 specialized to CI wave functions**: discrete Schrödinger evolution of the CI
coefficient vector `a` in an orthonormal spin-orbital CI basis yields `eqn:Qprop` for the
resulting 1RDMs `rdmMatrix`. -/
theorem qprop_of_ciWavefn {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ)
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Δt : ℝ} {a : ℕ → Fin N_C → ℂ} {l k t : ℕ}
    (hlk : l * k ≤ t) (hH : ∀ s ≤ t, (H s).IsHermitian)
    (ha : ∀ s ≤ t, a (s + 1) = NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H s) *ᵥ a s)
    (hrank :
      (tdciDelayMatrix (bMatrix (bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ))
        H Δt l k t).rank = N_C * N_C) :
    let B := bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ
    let Q : ℕ → Matrix (Fin K) (Fin K) ℂ :=
      fun s ↦ rdmMatrix μR μS (ciWavefn (ciBasisFn (spinOrbital φ α β) ι C) (a s)) φ
    vecCol (Q (t + 1)) =
      (bMatrix B *
          (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
            NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t))) *ᵥ
        ((tdciDelayMatrix (bMatrix B) H Δt l k t).pinv *ᵥ rdmObsVec Q l k t) := by
  intro B Q
  exact qprop_exact (B := B) (P := fun s ↦ fullDensityMatrix (a s)) (Q := Q) hlk
    (fun s _ hlt ↦ hH s (Nat.le_of_lt hlt))
    (fun s hs ↦ vecCol_fullDensityMatrix_step_of_schrodinger (hH s hs) (ha s hs))
    (fun s _ ↦ by
      dsimp only [Q, B]
      rw [rdmMatrix_eq_rdmOfP_ciBasisFn hφ hS ι C (a s), fullDensityMatrix_def])
    hrank

/-- Flattening equivalence `Fin (l + 1) × (Fin K × Fin K) ≃ Fin ((l + 1) * (K * K))`. -/
def tdciRowEquiv (l K : ℕ) : Fin (l + 1) × (Fin K × Fin K) ≃ Fin ((l + 1) * (K * K)) :=
  (Equiv.prodCongr (Equiv.refl (Fin (l + 1))) (finProdFinEquiv (m := K) (n := K))).trans
    finProdFinEquiv

private lemma reindex_mul {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    (A * B).reindex e₁ e₃ = A.reindex e₁ e₂ * B.reindex e₂ e₃ := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv e₂ _ _ fun x ↦ by simp

private lemma isMoorePenroseInverse_reindex_symm {r₁ r₂ c₁ c₂ : Type*}
    [Fintype r₁] [Fintype r₂] [Fintype c₁] [Fintype c₂]
    (eR : r₁ ≃ r₂) (eC : c₁ ≃ c₂) (M : Matrix r₁ c₁ ℂ) (G : Matrix c₂ r₂ ℂ)
    (hG : Matrix.IsMoorePenroseInverse (M.reindex eR eC) G) :
    Matrix.IsMoorePenroseInverse M (G.reindex eC.symm eR.symm) := by
  rw [Matrix.isMoorePenroseInverse_iff] at hG ⊢
  rcases hG with ⟨h1, h2, h3, h4⟩
  have hM : M = (M.reindex eR eC).reindex eR.symm eC.symm := by simp
  have hMG : M * G.reindex eC.symm eR.symm = (M.reindex eR eC * G).reindex eR.symm eR.symm := by
    conv_lhs => rw [hM]
    exact (reindex_mul eR.symm eC.symm eR.symm (M.reindex eR eC) G).symm
  have hGM : G.reindex eC.symm eR.symm * M = (G * M.reindex eR eC).reindex eC.symm eC.symm := by
    conv_lhs => rw [hM]
    exact (reindex_mul eC.symm eR.symm eC.symm G (M.reindex eR eC)).symm
  refine ⟨?_, ?_, hMG ▸ h3.reindex eR.symm, hGM ▸ h4.reindex eC.symm⟩
  · rw [hMG]; conv_lhs => rhs; rw [hM]
    rw [← reindex_mul eR.symm eR.symm eC.symm (M.reindex eR eC * G) (M.reindex eR eC),
      h1, ← hM]
  · rw [hGM]
    rw [← reindex_mul eC.symm eC.symm eR.symm (G * M.reindex eR eC) G, h2]

private lemma reindex_symm_mulVec {r₁ r₂ c₁ c₂ : Type*} [Fintype r₁] [Fintype r₂]
    (eR : r₁ ≃ r₂) (eC : c₁ ≃ c₂) (G : Matrix c₂ r₂ ℂ) (q : r₁ → ℂ) :
    (G.reindex eC.symm eR.symm) *ᵥ q = (G *ᵥ (q ∘ eR.symm)) ∘ eC := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Function.comp_apply]
  exact Fintype.sum_equiv eR _ _ fun r ↦ by simp

/-- **Proposition 2 with explicit SVD-thresholded pseudoinverse (`eqn:sigreltol`)**: for any
`rtol ≥ 0` strictly below all relative singular values `σ j / σ 0` of
`M.reindex (tdciRowEquiv l K) finProdFinEquiv`, `truncatedSvdPinv U V σ rtol` gives the exact same
formula as `qprop_exact`. -/
theorem qprop_truncated_svd_of_rtol {K N_C : ℕ} {B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ}
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Δt : ℝ} {P : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    {Q : ℕ → Matrix (Fin K) (Fin K) ℂ} {l k t : ℕ} (hN : 0 < N_C) (hlk : l * k ≤ t)
    (hH : ∀ s, t - l * k ≤ s → s < t → (H s).IsHermitian)
    (hP : ∀ s ≤ t, vecCol (P (s + 1)) = tdciStepPropagator H Δt s *ᵥ vecCol (P s))
    (hQ : ∀ s ≤ t + 1, Q s = rdmOfP B (P s)) (hcr : N_C * N_C ≤ (l + 1) * (K * K))
    {U : Matrix.unitaryGroup (Fin ((l + 1) * (K * K))) ℂ}
    {V : Matrix.unitaryGroup (Fin (N_C * N_C)) ℂ}
    {σ : Fin (min ((l + 1) * (K * K)) (N_C * N_C)) → ℝ} {rtol : ℝ}
    (hM : (tdciDelayMatrix (bMatrix B) H Δt l k t).reindex (tdciRowEquiv l K) finProdFinEquiv =
      (U : Matrix (Fin ((l + 1) * (K * K))) (Fin ((l + 1) * (K * K))) ℂ) *
        svdDiagMatrix ((l + 1) * (K * K)) (N_C * N_C) σ *
        (V : Matrix (Fin (N_C * N_C)) (Fin (N_C * N_C)) ℂ)ᴴ)
    (hσ0 : 0 ≤ σ ⟨0, lt_min (Nat.lt_of_lt_of_le (Nat.mul_pos hN hN) hcr) (Nat.mul_pos hN hN)⟩)
    (hrtol : 0 ≤ rtol)
    (htol : ∀ i : Fin (N_C * N_C),
      rtol * σ ⟨0, lt_min (Nat.lt_of_lt_of_le (Nat.mul_pos hN hN) hcr) (Nat.mul_pos hN hN)⟩ <
        σ ⟨i, lt_min (Nat.lt_of_lt_of_le i.isLt hcr) i.isLt⟩) :
    vecCol (Q (t + 1)) =
      (bMatrix B *
          (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
            NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t))) *ᵥ
        ((truncatedSvdPinv U V σ rtol).reindex finProdFinEquiv.symm (tdciRowEquiv l K).symm *ᵥ
          rdmObsVec Q l k t) := by
  let M := tdciDelayMatrix (bMatrix B) H Δt l k t
  let M_fin := M.reindex (tdciRowEquiv l K) finProdFinEquiv
  let G_fin := truncatedSvdPinv U V σ rtol
  have hc : 0 < N_C * N_C := Nat.mul_pos hN hN
  have hMP_fin : Matrix.IsMoorePenroseInverse M_fin G_fin :=
    truncatedSvdPinv_isMoorePenroseInverse hcr hc hM hσ0 hrtol htol
  have hGpinv : G_fin.reindex finProdFinEquiv.symm (tdciRowEquiv l K).symm = M.pinv :=
    (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
      (isMoorePenroseInverse_reindex_symm (tdciRowEquiv l K) finProdFinEquiv
        M G_fin hMP_fin)).symm
  have hGM_fin : G_fin * M_fin = 1 := truncatedSvdPinv_mul_eq_one hcr hc hM hσ0 hrtol htol
  have hrank_fin : M_fin.rank = N_C * N_C := by
    refine le_antisymm (by simpa using M_fin.rank_le_card_width) ?_
    calc N_C * N_C = (1 : Matrix (Fin (N_C * N_C)) (Fin (N_C * N_C)) ℂ).rank := by simp
      _ = (G_fin * M_fin).rank := by rw [hGM_fin]
      _ ≤ M_fin.rank := Matrix.rank_mul_le_right G_fin M_fin
  have hrank : M.rank = N_C * N_C := by
    simpa [M_fin, Matrix.reindex_apply, Matrix.rank_submatrix] using hrank_fin
  rw [hGpinv]; exact qprop_exact hlk hH hP hQ hrank

/-- **Proposition 2 SVD-thresholded existence (`eqn:sigreltol`)**: for `0 < N_C` and full column
rank `M.rank = N_C * N_C`, there exist SVD factors `U, V, σ` of `M.reindex (tdciRowEquiv l K)
finProdFinEquiv` and `rtol > 0` such that `truncatedSvdPinv U V σ rtol` recovers `eqn:Qprop`. -/
theorem qprop_truncated_svd {K N_C : ℕ} {B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ}
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Δt : ℝ} {P : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    {Q : ℕ → Matrix (Fin K) (Fin K) ℂ} {l k t : ℕ} (hN : 0 < N_C) (hlk : l * k ≤ t)
    (hH : ∀ s, t - l * k ≤ s → s < t → (H s).IsHermitian)
    (hP : ∀ s ≤ t, vecCol (P (s + 1)) = tdciStepPropagator H Δt s *ᵥ vecCol (P s))
    (hQ : ∀ s ≤ t + 1, Q s = rdmOfP B (P s))
    (hrank : (tdciDelayMatrix (bMatrix B) H Δt l k t).rank = N_C * N_C) :
    let M := tdciDelayMatrix (bMatrix B) H Δt l k t
    let M_fin := M.reindex (tdciRowEquiv l K) finProdFinEquiv
    ∃ (U : Matrix.unitaryGroup (Fin ((l + 1) * (K * K))) ℂ)
      (V : Matrix.unitaryGroup (Fin (N_C * N_C)) ℂ)
      (σ : Fin (min ((l + 1) * (K * K)) (N_C * N_C)) → ℝ) (rtol : ℝ),
      0 < rtol ∧
      (∀ i, σ i = (Matrix.toEuclideanLin M_fin).singularValues i) ∧
      M_fin = (U : Matrix (Fin ((l + 1) * (K * K))) (Fin ((l + 1) * (K * K))) ℂ) *
        svdDiagMatrix ((l + 1) * (K * K)) (N_C * N_C) σ *
        (V : Matrix (Fin (N_C * N_C)) (Fin (N_C * N_C)) ℂ)ᴴ ∧
      (truncatedSvdPinv U V σ rtol).reindex finProdFinEquiv.symm (tdciRowEquiv l K).symm =
        M.pinv ∧
      vecCol (Q (t + 1)) =
        (bMatrix B *
            (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
              NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t))) *ᵥ
          (((truncatedSvdPinv U V σ rtol *ᵥ
              (rdmObsVec Q l k t ∘ (tdciRowEquiv l K).symm)) ∘ finProdFinEquiv)) := by
  intro M M_fin
  have hM := tdciDelayMatrix_eq_delaySysMatrix (bMatrix B) Δt hlk hH
  have hcr : N_C * N_C ≤ (l + 1) * (K * K) := by
    have hle := card_le_of_delaySysMatrix_rank_eq_card (R := bMatrix B)
      (A := tdciStepPropagator H Δt) (l := l) (k := k) (t := t)
      (by rw [← hM, Fintype.card_prod, Fintype.card_fin, hrank])
    simpa [Fintype.card_prod, Fintype.card_fin] using hle
  have hrank_fin : M_fin.rank = N_C * N_C := by
    simpa [M_fin, Matrix.reindex_apply, Matrix.rank_submatrix] using hrank
  obtain ⟨U, V, σ, hσ, _, _, hSVD⟩ := exists_complex_svd M_fin
  obtain ⟨rtol, hrtol_pos, _, hMP_fin⟩ :=
    exists_rtol_truncatedSvdPinv_isMoorePenroseInverse hcr (Nat.mul_pos hN hN) hrank_fin hSVD hσ
  have hpinv :
      (truncatedSvdPinv U V σ rtol).reindex finProdFinEquiv.symm (tdciRowEquiv l K).symm =
        M.pinv :=
    (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
      (isMoorePenroseInverse_reindex_symm (tdciRowEquiv l K) finProdFinEquiv M
        (truncatedSvdPinv U V σ rtol) hMP_fin)).symm
  refine ⟨U, V, σ, rtol, hrtol_pos, hσ, hSVD, hpinv, ?_⟩
  rw [← reindex_symm_mulVec (tdciRowEquiv l K) finProdFinEquiv, hpinv]
  exact qprop_exact hlk hH hP hQ hrank

end Proposition2

/-! ### 3. Proposition 6 (`Qpropsymm`, `eqn:Qpropsymm`) and Constraint Preservation -/

section Proposition6

private def zeroLiftLinear {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C) :
    (Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) →ₗ[ℝ] (Fin (N_C * N_C) → ℝ) where
  toFun v k :=
    if k = diagIdx N_C p₀ then
      -(∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
        if (keptCoordIndex pat p₀ m).val < N_C then v m else 0)
    else
      ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
        if keptCoordIndex pat p₀ m = k then v m else 0
  map_add' u v := by
    ext k; dsimp only [Pi.add_apply]; split_ifs
    · rw [← neg_add]; congr 1; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  map_smul' c v := by
    ext k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
    · rw [mul_neg]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Affine lift `zeroLiftAffine pat p₀` packaged as an explicit `AffineMap` `ℝ`. -/
def zeroLiftAffineMap {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C) :
    (Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) →ᵃ[ℝ] (Fin (N_C * N_C) → ℝ) where
  toFun := zeroLiftAffine pat p₀
  linear := zeroLiftLinear pat p₀
  map_vadd' p v := by
    ext k
    simp only [vadd_eq_add, Pi.add_apply, zeroLiftAffine_def, zeroLiftLinear,
      LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · have hsum : (∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
          if (keptCoordIndex pat p₀ m).val < N_C then v m + p m else 0) =
          (∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
            if (keptCoordIndex pat p₀ m).val < N_C then v m else 0) +
          ∑ m : Fin (N_C * N_C - 1 - pat.numZeroEntries),
            if (keptCoordIndex pat p₀ m).val < N_C then p m else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [hsum]; ring
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

theorem zeroLiftAffineMap_def {N_C : ℕ} (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C) :
    ⇑(zeroLiftAffineMap pat p₀) = zeroLiftAffine pat p₀ := by rfl

@[simp, grind =] theorem zeroLiftAffineMap_apply {N_C : ℕ} (pat : HermitianZeroPattern N_C)
    (p₀ : Fin N_C) (xMinus : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) :
    zeroLiftAffineMap pat p₀ xMinus = zeroLiftAffine pat p₀ xMinus := by rfl

/-- **Proposition 6 (`Qpropsymm`, `eqn:Qpropsymm`)**: under the hypotheses of Proposition 2,
Hermiticity, unit trace, and `pat`-satisfaction of `P t` (with `p₀ ∉ pat.zeroDiag`), if
`M'' = zeroReducedMatrix M pat p₀` has full column rank `N_C * N_C - 1 - pat.numZeroEntries`,
then `M''.pinv *ᵥ b_l` is real-valued, `vecCol (P t)` is reconstructed via
`zeroLiftAffineMap pat p₀`, and `Q (t + 1)` satisfies `eqn:Qpropsymm`. -/
theorem qpropsymm_exact {K N_C : ℕ} {B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ}
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Δt : ℝ} {P : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    {Q : ℕ → Matrix (Fin K) (Fin K) ℂ} {l k t : ℕ} (hlk : l * k ≤ t)
    (hH : ∀ s, t - l * k ≤ s → s < t → (H s).IsHermitian)
    (hP : ∀ s ≤ t, vecCol (P (s + 1)) = tdciStepPropagator H Δt s *ᵥ vecCol (P s))
    (hQ : ∀ s ≤ t + 1, Q s = rdmOfP B (P s))
    (hHermP : (P t).IsHermitian) (hTraceP : (P t).trace = 1)
    {pat : HermitianZeroPattern N_C} {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag)
    (hSatP : pat.Satisfied (P t))
    (hrank :
      (zeroReducedMatrix (tdciDelayMatrix (bMatrix B) H Δt l k t) pat p₀).rank =
        N_C * N_C - 1 - pat.numZeroEntries) :
    let M := tdciDelayMatrix (bMatrix B) H Δt l k t
    let M'' := zeroReducedMatrix M pat p₀
    let b_l := traceShiftRHS M p₀ (rdmObsVec Q l k t)
    let xMinus := Complex.re ∘ (M''.pinv *ᵥ b_l)
    Complex.ofReal ∘ xMinus = M''.pinv *ᵥ b_l ∧
      vecCol (P t) =
        hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ zeroLiftAffineMap pat p₀ xMinus) ∧
      vecCol (Q (t + 1)) =
        (bMatrix B *
            (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
              NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t))) *ᵥ
          (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ zeroLiftAffineMap pat p₀ xMinus)) := by
  intro M M'' b_l xMinus
  have hobs : M *ᵥ vecCol (P t) = rdmObsVec Q l k t :=
    (rdmObsVec_eq_tdciDelayMatrix_mulVec B Δt hlk hH
      (fun s _ hlt ↦ hP s (Nat.le_of_lt hlt))
      (fun s _ hle ↦ hQ s (hle.trans (Nat.le_succ t)))).symm
  obtain ⟨x₀, hx₀, hvecP⟩ :=
    (identzero_equiv hp₀ (P t)).mp ⟨hHermP, hTraceP, hSatP, hobs⟩
  have hpinvM : M''.pinv * M'' = 1 :=
    pinv_mul_self_of_rank_eq_card (by simpa [Fintype.card_fin] using hrank)
  have hpinvb : M''.pinv *ᵥ b_l = Complex.ofReal ∘ x₀ := by
    change M''.pinv *ᵥ traceShiftRHS M p₀ (rdmObsVec Q l k t) = _
    rw [← hx₀, Matrix.mulVec_mulVec, hpinvM, Matrix.one_mulVec]
  have hxMinus_eq : xMinus = x₀ := by
    ext m; simp only [xMinus, Function.comp_apply, hpinvb, Complex.ofReal_re]
  have hofReal : Complex.ofReal ∘ xMinus = M''.pinv *ᵥ b_l := by rw [hxMinus_eq, hpinvb]
  have hvecP' :
      vecCol (P t) =
        hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ zeroLiftAffineMap pat p₀ xMinus) := by
    rw [hxMinus_eq, zeroLiftAffineMap_apply, hvecP]
  refine ⟨hofReal, hvecP', ?_⟩
  rw [← hvecP', ← Matrix.mulVec_mulVec, ← tdciStepPropagator_eq_kronecker, ← hP t le_rfl,
    ← vecCol_rdmOfP, ← hQ (t + 1) le_rfl]

/-- Swapping both determinant and orbital pairs leaves `slaterMarginalCoeff` unchanged. -/
theorem slaterMarginalCoeff_swap {N K : ℕ} [NeZero N] (i i' : Fin N ↪ Fin (2 * K))
    (b c : Fin K) :
    slaterMarginalCoeff i' i c b = slaterMarginalCoeff i i' b c := by
  rw [slaterMarginalCoeff_def, slaterMarginalCoeff_def, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hiff :
      (spinOrbitalSpatialIdx (i' (τ 0)) = c ∧ spinOrbitalSpatialIdx (i (σ 0)) = b ∧
          spinOrbitalSpinParity (i' (τ 0)) = spinOrbitalSpinParity (i (σ 0)) ∧
          (∀ j ≠ 0, i' (τ j) = i (σ j))) ↔
        (spinOrbitalSpatialIdx (i (σ 0)) = b ∧ spinOrbitalSpatialIdx (i' (τ 0)) = c ∧
          spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0)) ∧
          (∀ j ≠ 0, i (σ j) = i' (τ j))) :=
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h3.symm, fun j hj ↦ (h4 j hj).symm⟩,
     fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h3.symm, fun j hj ↦ (h4 j hj).symm⟩⟩
  simp only [hiff, Int.cast_mul]; ring

/-- Every entry `slaterMarginalCoeff i i' b c` is real (invariant under `star`). -/
theorem star_slaterMarginalCoeff {N K : ℕ} [NeZero N] (i i' : Fin N ↪ Fin (2 * K))
    (b c : Fin K) :
    star (slaterMarginalCoeff i i' b c) = slaterMarginalCoeff i i' b c := by
  rw [slaterMarginalCoeff_def]
  simp only [Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum, map_intCast]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_)
  congr 1; split_ifs <;> simp

/-- Hermitian index-swap symmetry of `bTensor` for any CI basis built from orthonormal spatial
orbitals `φ` and an orthonormal spin basis `(α, β)`. -/
theorem bTensor_conj_swap {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ)
    (k l : Fin N_C) (b c : Fin K) :
    star (bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ l k c b) =
      bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ k l b c := by
  rw [bTensor_eq_sum_slater hφ hS ι C l k c b, bTensor_eq_sum_slater hφ hS ι C k l b c,
    star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [star_mul', star_mul', star_slaterMarginalCoeff, slaterMarginalCoeff_swap, star_star]; ring

/-- Whenever `P` is Hermitian and `B` satisfies `star (B l k c b) = B k l b c`, `rdmOfP B P` is
Hermitian. -/
theorem rdmOfP_isHermitian {K N_C : ℕ} {B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ}
    (hB : ∀ k l b c, star (B l k c b) = B k l b c)
    {P : Matrix (Fin N_C) (Fin N_C) ℂ} (hP : P.IsHermitian) :
    (rdmOfP B P).IsHermitian := by
  ext b c
  rw [Matrix.conjTranspose_apply, rdmOfP_apply, rdmOfP_apply]
  simp_rw [star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hB k l b c, hP.apply k l, mul_comm]

private noncomputable def qpropsymmStepLinear {K N_C : ℕ}
    (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l t : ℕ)
    (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (G : Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ) :
    (Fin (l + 1) × (Fin K × Fin K) → ℂ) →ₗ[ℝ] (Fin K × Fin K → ℂ) where
  toFun v :=
    (bMatrix B *
        (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t))) *ᵥ
      (hermitianBasisMatrix N_C *ᵥ
        (Complex.ofReal ∘ (zeroLiftAffineMap pat p₀).linear (Complex.re ∘ (G *ᵥ v))))
  map_add' u v := by
    have hre : Complex.re ∘ (G *ᵥ (u + v)) =
        (Complex.re ∘ (G *ᵥ u)) + (Complex.re ∘ (G *ᵥ v)) := by
      ext m; simp [Matrix.mulVec_add]
    have hof : ∀ x y : Fin (N_C * N_C) → ℝ,
        Complex.ofReal ∘ (x + y) = (Complex.ofReal ∘ x) + (Complex.ofReal ∘ y) := fun x y ↦ by
      ext j; simp
    rw [hre, map_add, hof, Matrix.mulVec_add, Matrix.mulVec_add]
  map_smul' c v := by
    have hre : Complex.re ∘ (G *ᵥ (c • v)) = c • (Complex.re ∘ (G *ᵥ v)) := by
      ext m
      have hsm : (c • v : Fin (l + 1) × (Fin K × Fin K) → ℂ) = (c : ℂ) • v := by
        ext r; simp [Complex.real_smul]
      rw [hsm, Matrix.mulVec_smul]; simp [Complex.mul_re]
    have hof : ∀ x : Fin (N_C * N_C) → ℝ,
        Complex.ofReal ∘ (c • x) = (c : ℂ) • (Complex.ofReal ∘ x) := fun x ↦ by
      ext j; simp
    rw [hre, map_smul, hof, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext cb; simp

/-- **Section 6 time-dependent affine propagation map** (`eqn:Qpropsymm`, line 878): maps the
past/present 1RDM stack `q_obs` (`q_l(t)`) to `vecCol (Q_next)` for any pseudoinverse `G`. -/
noncomputable def qpropsymmAffineMap {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l k t : ℕ)
    (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (G : Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ) :
    (Fin (l + 1) × (Fin K × Fin K) → ℂ) →ᵃ[ℝ] (Fin K × Fin K → ℂ) where
  toFun q_obs :=
    let M := tdciDelayMatrix (bMatrix B) H Δt l k t
    let xMinus := Complex.re ∘ (G *ᵥ traceShiftRHS M p₀ q_obs)
    (bMatrix B *
        (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t))) *ᵥ
      (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ zeroLiftAffineMap pat p₀ xMinus))
  linear := qpropsymmStepLinear B H Δt l t pat p₀ G
  map_vadd' q_obs v := by
    let M := tdciDelayMatrix (bMatrix B) H Δt l k t
    have hshift : traceShiftRHS M p₀ (v +ᵥ q_obs) = v + traceShiftRHS M p₀ q_obs := by
      ext r; simp only [vadd_eq_add, Pi.add_apply, traceShiftRHS_apply]; ring
    have hre : Complex.re ∘ (G *ᵥ traceShiftRHS M p₀ (v +ᵥ q_obs)) =
        (Complex.re ∘ (G *ᵥ v)) +ᵥ (Complex.re ∘ (G *ᵥ traceShiftRHS M p₀ q_obs)) := by
      ext m; rw [hshift, Matrix.mulVec_add]; simp [vadd_eq_add]
    have hof : ∀ x y : Fin (N_C * N_C) → ℝ,
        Complex.ofReal ∘ (x +ᵥ y) = (Complex.ofReal ∘ x) +ᵥ (Complex.ofReal ∘ y) := fun x y ↦ by
      ext j; simp [vadd_eq_add]
    dsimp only
    rw [hre, AffineMap.map_vadd, hof]
    simp only [M, vadd_eq_add, Matrix.mulVec_add, qpropsymmStepLinear, LinearMap.coe_mk,
      AddHom.coe_mk]

theorem qpropsymmAffineMap_def {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l k t : ℕ)
    (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (G : Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ) :
    ⇑(qpropsymmAffineMap B H Δt l k t pat p₀ G) = fun q_obs ↦
      let M := tdciDelayMatrix (bMatrix B) H Δt l k t
      let xMinus := Complex.re ∘ (G *ᵥ traceShiftRHS M p₀ q_obs)
      (bMatrix B *
          (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
            NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t))) *ᵥ
        (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ zeroLiftAffineMap pat p₀ xMinus)) := by
  rfl

@[simp, grind =] theorem qpropsymmAffineMap_apply {K N_C : ℕ}
    (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l k t : ℕ)
    (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (G : Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ)
    (q_obs : Fin (l + 1) × (Fin K × Fin K) → ℂ) :
    qpropsymmAffineMap B H Δt l k t pat p₀ G q_obs =
      let M := tdciDelayMatrix (bMatrix B) H Δt l k t
      let xMinus := Complex.re ∘ (G *ᵥ traceShiftRHS M p₀ q_obs)
      (bMatrix B *
          (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
            NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t))) *ᵥ
        (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ zeroLiftAffineMap pat p₀ xMinus)) := by
  rfl

/-- **Constraint preservation of `eqn:Qpropsymm`** (Section 4.4, lines 638–643): for ANY reduced
vector `z` (e.g. `Complex.re ∘ (G *ᵥ b_l)`), when `(H t).IsHermitian`, `p₀ ∉ pat.zeroDiag`, and
`B` arises from orthonormal orbitals and unitary `C`, `P_rec` is Hermitian, unit-trace, and
satisfies `pat`; `P_next` is Hermitian and unit-trace; and `Q_next` is Hermitian with trace
`N`. -/
theorem qpropsymm_preserves_constraints {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))}
    (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    {C : Matrix (Fin N_C) (Fin N_C) ℂ} (hC : C ∈ Matrix.unitaryGroup (Fin N_C) ℂ)
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} (Δt : ℝ) {t : ℕ} (hHt : (H t).IsHermitian)
    {pat : HermitianZeroPattern N_C} {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag)
    (z : Fin (N_C * N_C - 1 - pat.numZeroEntries) → ℝ) :
    let B := bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ
    let P_rec :=
      unvecCol (hermitianBasisMatrix N_C *ᵥ (Complex.ofReal ∘ zeroLiftAffineMap pat p₀ z))
    let P_next :=
      unvecCol
        ((NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t)) *ᵥ vecCol P_rec)
    let Q_next := unvecCol (bMatrix B *ᵥ vecCol P_next)
    P_rec.IsHermitian ∧ P_rec.trace = 1 ∧ pat.Satisfied P_rec ∧
      P_next.IsHermitian ∧ P_next.trace = 1 ∧ Q_next.IsHermitian ∧ Q_next.trace = (N : ℂ) := by
  intro B P_rec P_next Q_next
  have hPrec_herm : P_rec.IsHermitian := unvecCol_hermitianBasisMatrix_mulVec_ofReal_isHermitian _
  have hPrec_tr : P_rec.trace = 1 := by simpa [P_rec] using zeroLiftAffine_trace_eq_one hp₀ z
  have hPrec_sat : pat.Satisfied P_rec := by simpa [P_rec] using zeroLiftAffine_satisfied hp₀ z
  let U := NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t)
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin N_C) ℂ := exp_neg_I_dt_mem_unitaryGroup hHt Δt
  have hUH : Uᴴ = NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H t) :=
    conjTranspose_exp_neg_I_dt hHt Δt
  have hPnext_eq : P_next = U * P_rec * Uᴴ := by
    have hvec : vecCol (U * P_rec * Uᴴ) =
        (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t)) *ᵥ vecCol P_rec := by
      rw [hUH, vecCol_exp_neg_I_mul_mul_exp_I, tdciStepPropagator_eq_kronecker]
    rw [show P_next = unvecCol (vecCol (U * P_rec * Uᴴ)) from by rw [hvec], unvecCol_vecCol]
  have hPnext_herm : P_next.IsHermitian := by
    rw [hPnext_eq]; exact Matrix.isHermitian_mul_mul_conjTranspose U hPrec_herm
  have hPnext_tr : P_next.trace = 1 := by
    have hUHU : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_unit
    rw [hPnext_eq, Matrix.trace_mul_cycle, hUHU, Matrix.one_mul, hPrec_tr]
  have hQnext_eq : Q_next = rdmOfP B P_next := by
    rw [show Q_next = unvecCol (vecCol (rdmOfP B P_next)) from by rw [vecCol_rdmOfP],
      unvecCol_vecCol]
  exact ⟨hPrec_herm, hPrec_tr, hPrec_sat, hPnext_herm, hPnext_tr,
    by rw [hQnext_eq]; exact rdmOfP_isHermitian (bTensor_conj_swap hφ hS ι C) hPnext_herm,
    by rw [hQnext_eq]; exact rdmOfP_trace_eq hφ hS hι hC hPnext_tr⟩

/-- Specialization of `qpropsymm_preserves_constraints` to `qpropsymmAffineMap`. -/
theorem qpropsymmAffineMap_preserves_constraints {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))}
    (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    {C : Matrix (Fin N_C) (Fin N_C) ℂ} (hC : C ∈ Matrix.unitaryGroup (Fin N_C) ℂ)
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} (Δt : ℝ) {l k t : ℕ} (hHt : (H t).IsHermitian)
    {pat : HermitianZeroPattern N_C} {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag)
    (G : Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ)
    (q_obs : Fin (l + 1) × (Fin K × Fin K) → ℂ) :
    let B := bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ
    let Q_next := unvecCol (qpropsymmAffineMap B H Δt l k t pat p₀ G q_obs)
    Q_next.IsHermitian ∧ Q_next.trace = (N : ℂ) := by
  intro B Q_next
  let M := tdciDelayMatrix (bMatrix B) H Δt l k t
  let z := Complex.re ∘ (G *ᵥ traceShiftRHS M p₀ q_obs)
  have hcons := qpropsymm_preserves_constraints hφ hS hι hC Δt hHt hp₀ z
  have hQeq : Q_next = unvecCol (bMatrix B *ᵥ vecCol (unvecCol
      ((NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (H t)ᵀ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H t)) *ᵥ
      vecCol (unvecCol (hermitianBasisMatrix N_C *ᵥ
        (Complex.ofReal ∘ zeroLiftAffineMap pat p₀ z)))))) := by
    simp only [Q_next, M, z, qpropsymmAffineMap_apply, vecCol_unvecCol, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [hQeq]; exact ⟨hcons.2.2.2.2.2.1, hcons.2.2.2.2.2.2⟩

end Proposition6

/-! ### 4. Section 5 Error Metrics and Delay-Orbit Exactness -/

section ErrorMetrics

open scoped Matrix.Norms.Frobenius

/-- Root mean-squared error (RMSE) across steps `l + 1 .. nSteps` (`eqn:RMSE`). -/
noncomputable def rdmRMSE {K : ℕ} (Q_model Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ)
    (l nSteps : ℕ) : ℝ :=
  Real.sqrt ((1 / ((K : ℝ) ^ 2)) * (1 / ((nSteps - l : ℕ) : ℝ)) *
    ∑ j ∈ Finset.Icc (l + 1) nSteps, ‖Q_model j - Q_true j‖ ^ 2)

theorem rdmRMSE_def {K : ℕ} (Q_model Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ) (l nSteps : ℕ) :
    rdmRMSE Q_model Q_true l nSteps =
      Real.sqrt ((1 / ((K : ℝ) ^ 2)) * (1 / ((nSteps - l : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (l + 1) nSteps, ‖Q_model j - Q_true j‖ ^ 2) := by rfl

/-- Frobenius expansion of `rdmRMSE` as entrywise `Complex.normSq` sums. -/
theorem rdmRMSE_eq_sqrt_sum_normSq {K : ℕ} (Q_model Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ)
    (l nSteps : ℕ) :
    rdmRMSE Q_model Q_true l nSteps =
      Real.sqrt ((1 / ((K : ℝ) ^ 2)) * (1 / ((nSteps - l : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (l + 1) nSteps, ∑ b : Fin K, ∑ c : Fin K,
          Complex.normSq (Q_model j b c - Q_true j b c)) := by
  rw [rdmRMSE_def]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp only [Matrix.sub_apply]

theorem rdmRMSE_nonneg {K : ℕ} (Q_model Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ) (l nSteps : ℕ) :
    0 ≤ rdmRMSE Q_model Q_true l nSteps :=
  Real.sqrt_nonneg _

/-- When `0 < K` and `l < nSteps`, `rdmRMSE` vanishes iff `Q_model j = Q_true j` on
`[l + 1, nSteps]`. -/
theorem rdmRMSE_eq_zero_iff {K : ℕ} (hK : 0 < K)
    (Q_model Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ) {l nSteps : ℕ} (hln : l < nSteps) :
    rdmRMSE Q_model Q_true l nSteps = 0 ↔
      ∀ j ∈ Finset.Icc (l + 1) nSteps, Q_model j = Q_true j := by
  rw [rdmRMSE_eq_sqrt_sum_normSq]
  have hKpos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hNpos : (0 : ℝ) < ((nSteps - l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hln
  have hpref : (0 : ℝ) < (1 / ((K : ℝ) ^ 2)) * (1 / ((nSteps - l : ℕ) : ℝ)) := by positivity
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc (l + 1) nSteps, ∑ b : Fin K, ∑ c : Fin K,
      Complex.normSq (Q_model j b c - Q_true j b c) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [Real.sqrt_eq_zero (mul_nonneg hpref.le hsum_nn), mul_eq_zero, or_iff_right hpref.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _]
  refine forall₂_congr fun j _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _]
  refine ⟨fun hj ↦ ?_, fun heq b _ ↦ Finset.sum_eq_zero fun c _ ↦ by simp [heq]⟩
  ext b c
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Complex.normSq_nonneg _).mp (hj b (Finset.mem_univ b)) c (Finset.mem_univ c)))

/-- Mean absolute error (MAE) between two `K × K` 1RDMs (`eqn:MAE`). -/
noncomputable def rdmMAE {K : ℕ} (Q₁ Q₂ : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  (1 / ((K : ℝ) ^ 2)) * ∑ i : Fin K, ∑ j : Fin K, ‖Q₁ i j - Q₂ i j‖

theorem rdmMAE_def {K : ℕ} (Q₁ Q₂ : Matrix (Fin K) (Fin K) ℂ) :
    rdmMAE Q₁ Q₂ = (1 / ((K : ℝ) ^ 2)) * ∑ i : Fin K, ∑ j : Fin K, ‖Q₁ i j - Q₂ i j‖ := by rfl

theorem rdmMAE_nonneg {K : ℕ} (Q₁ Q₂ : Matrix (Fin K) (Fin K) ℂ) : 0 ≤ rdmMAE Q₁ Q₂ := by
  rw [rdmMAE_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- When `0 < K`, `rdmMAE Q₁ Q₂ = 0` iff `Q₁ = Q₂`. -/
theorem rdmMAE_eq_zero_iff {K : ℕ} (hK : 0 < K) (Q₁ Q₂ : Matrix (Fin K) (Fin K) ℂ) :
    rdmMAE Q₁ Q₂ = 0 ↔ Q₁ = Q₂ := by
  rw [rdmMAE_def]
  have hKpos : (0 : ℝ) < 1 / ((K : ℝ) ^ 2) := by positivity
  rw [mul_eq_zero, or_iff_right hKpos.ne', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _]
  refine ⟨fun h ↦ ?_, fun heq i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [heq]⟩
  ext i j
  exact sub_eq_zero.mp (norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    norm_nonneg _).mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)))

/-- Residual norm `‖M'' * xMinus - b_l‖₂` of the reduced linear system (`eqn:residual`). -/
noncomputable def linearResidual {rIdx : Type*} [Fintype rIdx] {cDim : ℕ}
    (M'' : Matrix rIdx (Fin cDim) ℂ) (xMinus : Fin cDim → ℝ) (b_l : rIdx → ℂ) : ℝ :=
  ‖(WithLp.equiv 2 (rIdx → ℂ)).symm (M'' *ᵥ (Complex.ofReal ∘ xMinus) - b_l)‖

theorem linearResidual_def {rIdx : Type*} [Fintype rIdx] {cDim : ℕ}
    (M'' : Matrix rIdx (Fin cDim) ℂ) (xMinus : Fin cDim → ℝ) (b_l : rIdx → ℂ) :
    linearResidual M'' xMinus b_l =
      ‖(WithLp.equiv 2 (rIdx → ℂ)).symm (M'' *ᵥ (Complex.ofReal ∘ xMinus) - b_l)‖ := by rfl

theorem linearResidual_nonneg {rIdx : Type*} [Fintype rIdx] {cDim : ℕ}
    (M'' : Matrix rIdx (Fin cDim) ℂ) (xMinus : Fin cDim → ℝ) (b_l : rIdx → ℂ) :
    0 ≤ linearResidual M'' xMinus b_l :=
  norm_nonneg _

/-- Entrywise squared-modulus expansion of `linearResidual`. -/
theorem linearResidual_eq_sqrt_sum_normSq {rIdx : Type*} [Fintype rIdx] {cDim : ℕ}
    (M'' : Matrix rIdx (Fin cDim) ℂ) (xMinus : Fin cDim → ℝ) (b_l : rIdx → ℂ) :
    linearResidual M'' xMinus b_l =
      Real.sqrt (∑ r : rIdx, Complex.normSq ((M'' *ᵥ (Complex.ofReal ∘ xMinus) - b_l) r)) := by
  rw [linearResidual_def, EuclideanSpace.norm_eq]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, WithLp.equiv_symm_apply]

/-- When `xMinus` is an exact solution of `M'' *ᵥ (Complex.ofReal ∘ xMinus) = b_l`, the residual
norm vanishes. -/
theorem linearResidual_eq_zero_of_exact {rIdx : Type*} [Fintype rIdx] {cDim : ℕ}
    {M'' : Matrix rIdx (Fin cDim) ℂ} {xMinus : Fin cDim → ℝ} {b_l : rIdx → ℂ}
    (hex : M'' *ᵥ (Complex.ofReal ∘ xMinus) = b_l) :
    linearResidual M'' xMinus b_l = 0 := by
  rw [linearResidual_eq_sqrt_sum_normSq, hex, sub_self]; simp

/-- Closed-loop delay-propagated orbit `Q_model` initialized to `Q_true` on the history segment
`s ≤ l * k` and propagated via `qpropsymmAffineMap` for `s ≥ l * k` (Section 5, lines
714–716). -/
noncomputable def tdciDelayOrbit {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l k : ℕ)
    (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (G : ℕ → Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ)
    (Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ) : ℕ → Matrix (Fin K) (Fin K) ℂ
  | 0 => Q_true 0
  | s + 1 =>
    if s < l * k then Q_true (s + 1)
    else
      let hist : ℕ → Matrix (Fin K) (Fin K) ℂ := fun m ↦
        if hm : m ≤ s then
          have : m < s + 1 := Nat.lt_succ_of_le hm
          tdciDelayOrbit B H Δt l k pat p₀ G Q_true m
        else 0
      unvecCol (qpropsymmAffineMap B H Δt l k s pat p₀ (G s) (rdmObsVec hist l k s))

@[simp, grind =] theorem tdciDelayOrbit_zero {K N_C : ℕ}
    (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ) (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ)
    (Δt : ℝ) (l k : ℕ) (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (G : ℕ → Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ)
    (Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ) :
    tdciDelayOrbit B H Δt l k pat p₀ G Q_true 0 = Q_true 0 := by rw [tdciDelayOrbit]

theorem tdciDelayOrbit_of_le {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l k : ℕ)
    (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (G : ℕ → Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ)
    (Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ) {s : ℕ} (hs : s ≤ l * k) :
    tdciDelayOrbit B H Δt l k pat p₀ G Q_true s = Q_true s := by
  cases s with
  | zero => rw [tdciDelayOrbit]
  | succ s =>
    have hlt : s < l * k := Nat.lt_of_succ_le hs
    rw [tdciDelayOrbit, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]

theorem tdciDelayOrbit_succ_of_le {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ) (Δt : ℝ) (l k : ℕ)
    (pat : HermitianZeroPattern N_C) (p₀ : Fin N_C)
    (G : ℕ → Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ)
    (Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ) {s : ℕ} (hs : l * k ≤ s) :
    tdciDelayOrbit B H Δt l k pat p₀ G Q_true (s + 1) =
      unvecCol (qpropsymmAffineMap B H Δt l k s pat p₀ (G s)
        (rdmObsVec (tdciDelayOrbit B H Δt l k pat p₀ G Q_true) l k s)) := by
  have hnot : ¬ s < l * k := Nat.not_lt_of_ge hs
  rw [tdciDelayOrbit, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  refine congrArg unvecCol (congrArg _ ?_)
  ext ⟨j, r⟩; simp only [rdmObsVec_apply]
  split_ifs with hm
  · rfl
  · exact (hm (Nat.sub_le _ _)).elim

/-- **Exactness of `tdciDelayOrbit` under Proposition 6**: when `M''(t)` has full column rank on
`[l * k, nSteps)` and `G t = M''(t).pinv`, the closed-loop delay orbit reproduces `Q_true`
exactly at every time step `s ≤ nSteps`. -/
theorem tdciDelayOrbit_eq_of_qpropsymm {K N_C : ℕ} {B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ}
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Δt : ℝ} {P : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    {Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ} {l k nSteps : ℕ} {pat : HermitianZeroPattern N_C}
    {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag) (hH : ∀ s < nSteps, (H s).IsHermitian)
    (hP : ∀ s < nSteps, vecCol (P (s + 1)) = tdciStepPropagator H Δt s *ᵥ vecCol (P s))
    (hQ : ∀ s ≤ nSteps, Q_true s = rdmOfP B (P s))
    (hHermP : ∀ t, l * k ≤ t → t < nSteps → (P t).IsHermitian)
    (hTraceP : ∀ t, l * k ≤ t → t < nSteps → (P t).trace = 1)
    (hSatP : ∀ t, l * k ≤ t → t < nSteps → pat.Satisfied (P t))
    (hRank : ∀ t, l * k ≤ t → t < nSteps →
      (zeroReducedMatrix (tdciDelayMatrix (bMatrix B) H Δt l k t) pat p₀).rank =
        N_C * N_C - 1 - pat.numZeroEntries)
    {G : ℕ → Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ}
    (hG : ∀ t, l * k ≤ t → t < nSteps →
      G t = (zeroReducedMatrix (tdciDelayMatrix (bMatrix B) H Δt l k t) pat p₀).pinv) :
    ∀ s ≤ nSteps, tdciDelayOrbit B H Δt l k pat p₀ G Q_true s = Q_true s := by
  intro s hs
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hle : s ≤ l * k
    · exact tdciDelayOrbit_of_le B H Δt l k pat p₀ G Q_true hle
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hlk : l * k ≤ t := by omega
      have ht : t < nSteps := by omega
      have hobs : rdmObsVec (tdciDelayOrbit B H Δt l k pat p₀ G Q_true) l k t =
          rdmObsVec Q_true l k t := by
        ext ⟨j, r⟩; simp only [rdmObsVec_apply]; rw [ih (t - j.val * k) (by omega) (by omega)]
      have hprop := qpropsymm_exact (B := B) (H := H) (Δt := Δt) (P := P) (Q := Q_true)
        hlk (fun u _ hlt ↦ hH u (lt_trans hlt ht)) (fun u hu ↦ hP u (lt_of_le_of_lt hu ht))
        (fun u hu ↦ hQ u (le_trans hu hs)) (hHermP t hlk ht) (hTraceP t hlk ht) hp₀
        (hSatP t hlk ht) (hRank t hlk ht)
      rw [tdciDelayOrbit_succ_of_le B H Δt l k pat p₀ G Q_true hlk, hobs, hG t hlk ht]
      have hstep : vecCol (Q_true (t + 1)) =
          qpropsymmAffineMap B H Δt l k t pat p₀
            (zeroReducedMatrix (tdciDelayMatrix (bMatrix B) H Δt l k t) pat p₀).pinv
            (rdmObsVec Q_true l k t) := by
        rw [qpropsymmAffineMap_apply]; exact hprop.2.2
      rw [← hstep, unvecCol_vecCol]

/-- Under the hypotheses of `tdciDelayOrbit_eq_of_qpropsymm`, `rdmRMSE` is identically `0`. -/
theorem rdmRMSE_tdciDelayOrbit_eq_zero {K N_C : ℕ} {B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ}
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Δt : ℝ} {P : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    {Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ} {l k nSteps : ℕ} {pat : HermitianZeroPattern N_C}
    {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag) (hH : ∀ s < nSteps, (H s).IsHermitian)
    (hP : ∀ s < nSteps, vecCol (P (s + 1)) = tdciStepPropagator H Δt s *ᵥ vecCol (P s))
    (hQ : ∀ s ≤ nSteps, Q_true s = rdmOfP B (P s))
    (hHermP : ∀ t, l * k ≤ t → t < nSteps → (P t).IsHermitian)
    (hTraceP : ∀ t, l * k ≤ t → t < nSteps → (P t).trace = 1)
    (hSatP : ∀ t, l * k ≤ t → t < nSteps → pat.Satisfied (P t))
    (hRank : ∀ t, l * k ≤ t → t < nSteps →
      (zeroReducedMatrix (tdciDelayMatrix (bMatrix B) H Δt l k t) pat p₀).rank =
        N_C * N_C - 1 - pat.numZeroEntries)
    {G : ℕ → Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ}
    (hG : ∀ t, l * k ≤ t → t < nSteps →
      G t = (zeroReducedMatrix (tdciDelayMatrix (bMatrix B) H Δt l k t) pat p₀).pinv) :
    rdmRMSE (tdciDelayOrbit B H Δt l k pat p₀ G Q_true) Q_true l nSteps = 0 := by
  have heq := tdciDelayOrbit_eq_of_qpropsymm hp₀ hH hP hQ hHermP hTraceP hSatP hRank hG
  rw [rdmRMSE_def]
  have hsum : ∑ j ∈ Finset.Icc (l + 1) nSteps,
      ‖tdciDelayOrbit B H Δt l k pat p₀ G Q_true j - Q_true j‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [heq j (Finset.mem_Icc.mp hj).2, sub_self, norm_zero, sq, mul_zero]
  rw [hsum, mul_zero, Real.sqrt_zero]

/-- Under the hypotheses of `tdciDelayOrbit_eq_of_qpropsymm`, `rdmMAE` vanishes at every step
`s ≤ nSteps`. -/
theorem rdmMAE_tdciDelayOrbit_eq_zero {K N_C : ℕ} {B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ}
    {H : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ} {Δt : ℝ} {P : ℕ → Matrix (Fin N_C) (Fin N_C) ℂ}
    {Q_true : ℕ → Matrix (Fin K) (Fin K) ℂ} {l k nSteps : ℕ} {pat : HermitianZeroPattern N_C}
    {p₀ : Fin N_C} (hp₀ : p₀ ∉ pat.zeroDiag) (hH : ∀ s < nSteps, (H s).IsHermitian)
    (hP : ∀ s < nSteps, vecCol (P (s + 1)) = tdciStepPropagator H Δt s *ᵥ vecCol (P s))
    (hQ : ∀ s ≤ nSteps, Q_true s = rdmOfP B (P s))
    (hHermP : ∀ t, l * k ≤ t → t < nSteps → (P t).IsHermitian)
    (hTraceP : ∀ t, l * k ≤ t → t < nSteps → (P t).trace = 1)
    (hSatP : ∀ t, l * k ≤ t → t < nSteps → pat.Satisfied (P t))
    (hRank : ∀ t, l * k ≤ t → t < nSteps →
      (zeroReducedMatrix (tdciDelayMatrix (bMatrix B) H Δt l k t) pat p₀).rank =
        N_C * N_C - 1 - pat.numZeroEntries)
    {G : ℕ → Matrix (Fin (N_C * N_C - 1 - pat.numZeroEntries))
      (Fin (l + 1) × (Fin K × Fin K)) ℂ}
    (hG : ∀ t, l * k ≤ t → t < nSteps →
      G t = (zeroReducedMatrix (tdciDelayMatrix (bMatrix B) H Δt l k t) pat p₀).pinv)
    {s : ℕ} (hs : s ≤ nSteps) :
    rdmMAE (tdciDelayOrbit B H Δt l k pat p₀ G Q_true s) (Q_true s) = 0 := by
  rw [tdciDelayOrbit_eq_of_qpropsymm hp₀ hH hP hQ hHermP hTraceP hSatP hRank hG s hs, rdmMAE_def]
  simp

end ErrorMetrics

end Papers.arxiv_2403_15596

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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2403_15596.OneElectronBase
public import Papers.arxiv_2403_15596.ReducedDensity
public import Papers.arxiv_2403_15596.SlaterOrbitals
public import Papers.arxiv_2403_15596.SuperoperatorSchur

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Memoryless 1-Electron Propagation, Continuous-Time LvN, and Errata (Appendix C.3–C.4)

This module formalizes Appendix C.3–C.4 (`\label{sect:rhsqprop}`, `\label{sect:appgen}`,
lines 1149–1186, 1278–1374) of `mainREVISED.tex` (Harish S. Bhat,
Hardeep Bassi, Karnamohit Ranka, and Christine M. Isborn, *Incorporating Memory into Propagation of
1-Electron Reduced Density Matrices*, `arXiv:2403.15596v4`), proved under standard Lean axioms.

Building on `Papers.arxiv_2403_15596.OneElectronBase`, we prove:

1. **Exact cancellation of the unitary CI coefficient matrix `C`**
   (`oneElectron_prop_C_cancellation`).
2. **Exact memoryless (`ℓ = 0`) propagation equivalence (`eqn:Qpropderived`, `eqn:Qallegedprop`)**
   for general `K ≥ 1` (`oneElectron_qprop_memoryless`), plus explicit STO-3G (`K = 2, N_C = 4`,
   `oneElectron_qprop_memoryless_sto3g`) and 6-31G (`K = 4, N_C = 16`,
   `oneElectron_qprop_memoryless_631g`) specializations.
3. **Continuous-time closed 1-electron Liouville–von Neumann ODE (`eqn:appendixQLVN`)**
   (`oneElectron_hasDerivAt_rdmOfP_lvn`).
4. **Appendix C source discrepancy counterexamples** refuting the literal trace-free formulas
   `4 W + 4 I` at `K = 2` (`appC_sto3g_erratum_counterexample`) and `8 W + 4 I` at `K = 4`
   (`appC_631g_erratum_counterexample`).

## Main declarations

- `Papers.arxiv_2403_15596.oneElectron_prop_C_cancellation`
- `Papers.arxiv_2403_15596.oneElectron_qprop_memoryless`
- `Papers.arxiv_2403_15596.oneElectron_qprop_memoryless_sto3g`
- `Papers.arxiv_2403_15596.oneElectron_qprop_memoryless_631g`
- `Papers.arxiv_2403_15596.oneElectron_hasDerivAt_rdmOfP_lvn`
- `Papers.arxiv_2403_15596.appC_sto3g_erratum_counterexample`
- `Papers.arxiv_2403_15596.appC_631g_erratum_counterexample`

## Source correspondence

- `\label{sect:rhsqprop}`, `\label{eqn:memorylessprop}`, `\label{eqn:Qpropderived}`,
  `\label{eqn:Qallegedprop}`, `\label{eqn:appgen}`: `oneElectron_prop_C_cancellation`,
  `oneElectron_qprop_memoryless`, `oneElectron_qprop_memoryless_sto3g`,
  `oneElectron_qprop_memoryless_631g`.
- `\label{eqn:appendixQLVN}`: `oneElectron_hasDerivAt_rdmOfP_lvn`.
- `\label{eqn:bplus}`, `\label{eqn:baction}`, `\label{eqn:newBBplus}`:
  `appC_sto3g_erratum_counterexample`, `appC_631g_erratum_counterexample`.

## Formalization notes

1. In `arXiv:2403.15596v4`, Appendix C, lines 1248–1257 (`eqn:bplus`, `eqn:baction`) claim that
   `\widetilde{\mathscr{B}} \mathrm{vec}(W \otimes I + I \otimes W) =`
   `\mathrm{vec}(4 W + 4 I)`
   for any `2 × 2` matrix `W`, and lines 1363–1370 (`eqn:newBBplus`) claim
   `\mathrm{vec}(8 W + 4 I)` for any `4 × 4` matrix `W`. On general `K × K` matrices `W`
   over the `K²` opposite-spin determinants, the constant diagonal shift is `2 * W.trace • 1`
   rather than `4 • 1` (`pairedScriptBMatrix_mulVec_kronSum`), so both literal equations fail on
   `W = E_{00}` (`appC_sto3g_erratum_counterexample`, `appC_631g_erratum_counterexample`), and
   `eqn:Qtilde` should read `(Q(t) - (Q(t).trace / (2 * K)) • 1) / (2 * K)`.
-/

public section

open MeasureTheory
open scoped Matrix Kronecker ComplexOrder

namespace Papers.arxiv_2403_15596

/-! ### 1. Cancellation of C and Memoryless Qprop Reduction -/

section MemorylessAndCont

/-- **Exact cancellation of the unitary CI coefficient matrix `C`** (Appendix C.3, lines
1278–1319): for `H = oneElectronFullHam C h` with unitary `C`, `Btilde * (exp(i Hᵀ Δt) ⊗
exp(-i H Δt)) * pairedBPinv K C` equals `pairedScriptBMatrix K * (exp(i H₁ᵀ Δt) ⊗
exp(-i H₁ Δt)) * pairedScriptBPinv K`. -/
theorem oneElectron_prop_C_cancellation {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin K × Fin K) ℂ)
    (h : Matrix (Fin K) (Fin K) ℂ) (Δt : ℝ) :
    let Btilde := pairedBMatrix μR μS φ α β C
    let H := oneElectronFullHam C h
    let H1 := oneElectronH1 h
    Btilde * (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • Hᵀ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H)) * pairedBPinv K C =
      pairedScriptBMatrix K *
        (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1)) *
        pairedScriptBPinv K := by
  intro Btilde H H1
  have hCC : C * Cᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC
  have hC'C : Cᴴ * C = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC
  have hCinv : C⁻¹ = Cᴴ := Matrix.inv_eq_right_inv hCC
  have hCtinv : (Cᵀ)⁻¹ = (Cᴴ)ᵀ :=
    Matrix.inv_eq_right_inv (by rw [← Matrix.transpose_mul, hC'C, Matrix.transpose_one])
  have hY : NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) =
      (Cᴴ)ᵀ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1) * Cᵀ := by
    have hinv2 : ((Cᴴ)ᵀ)⁻¹ = Cᵀ :=
      Matrix.inv_eq_right_inv (by rw [← Matrix.transpose_mul, hCC, Matrix.transpose_one])
    have hsm : (-Complex.I * (Δt : ℂ)) • H =
        (Cᴴ)ᵀ * ((-Complex.I * (Δt : ℂ)) • H1) * ((Cᴴ)ᵀ)⁻¹ := by
      simp only [H, H1, oneElectronFullHam_def, hinv2, Matrix.smul_mul, Matrix.mul_smul]
    have hunit : IsUnit (Cᴴ)ᵀ :=
      ⟨⟨(Cᴴ)ᵀ, Cᵀ, by rw [← Matrix.transpose_mul, hCC, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, hC'C, Matrix.transpose_one]⟩, rfl⟩
    rw [hsm, Matrix.exp_conj (Cᴴ)ᵀ _ hunit, hinv2]
  have hX : NormedSpace.exp ((Complex.I * (Δt : ℂ)) • Hᵀ) =
      C * NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) * Cᴴ := by
    have hHT : Hᵀ = C * H1ᵀ * Cᴴ := by
      simp only [H, H1, oneElectronFullHam_def, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    have hsm : (Complex.I * (Δt : ℂ)) • Hᵀ = C * ((Complex.I * (Δt : ℂ)) • H1ᵀ) * C⁻¹ := by
      simp only [hHT, hCinv, Matrix.smul_mul, Matrix.mul_smul]
    have hunitC : IsUnit C := ⟨⟨C, Cᴴ, hCC, hC'C⟩, rfl⟩
    rw [hsm, Matrix.exp_conj C _ hunitC, hCinv]
  have hB : Btilde = pairedScriptBMatrix K * (Cᴴ ⊗ₖ Cᵀ) :=
    pairedBMatrix_eq_mul_kronecker hφ hS C
  have hBp : pairedBPinv K C = (C ⊗ₖ (Cᵀ)ᴴ) * pairedScriptBPinv K := by
    rw [pairedBPinv_def]
    congr 1
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.kroneckerMap_apply, star_mul']
  have hCT_id1 : Cᵀ * (Cᴴ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hC'C, Matrix.transpose_one]
  have hCT_id2 : Cᵀ * (Cᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      hC'C, Matrix.transpose_one]
  have hK_cancel : (Cᴴ ⊗ₖ Cᵀ) *
      ((C * NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) * Cᴴ) ⊗ₖ
        ((Cᴴ)ᵀ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1) * Cᵀ)) *
      (C ⊗ₖ (Cᵀ)ᴴ) =
      NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    congr 1
    · calc Cᴴ * (C * NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) * Cᴴ) * C
          = (Cᴴ * C) * NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) * (Cᴴ * C) := by
            simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) := by
            rw [hC'C, Matrix.one_mul, Matrix.mul_one]
    · calc Cᵀ * ((Cᴴ)ᵀ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1) * Cᵀ) * (Cᵀ)ᴴ
          = (Cᵀ * (Cᴴ)ᵀ) * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1) * (Cᵀ * (Cᵀ)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1) := by
            rw [hCT_id1, hCT_id2, Matrix.one_mul, Matrix.mul_one]
  calc Btilde * (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • Hᵀ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H)) * pairedBPinv K C
      = (pairedScriptBMatrix K * (Cᴴ ⊗ₖ Cᵀ)) *
          ((C * NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) * Cᴴ) ⊗ₖ
            ((Cᴴ)ᵀ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1) * Cᵀ)) *
          ((C ⊗ₖ (Cᵀ)ᴴ) * pairedScriptBPinv K) := by rw [hB, hX, hY, hBp]
    _ = pairedScriptBMatrix K *
          ((Cᴴ ⊗ₖ Cᵀ) *
            ((C * NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) * Cᴴ) ⊗ₖ
              ((Cᴴ)ᵀ * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1) * Cᵀ)) *
            (C ⊗ₖ (Cᵀ)ᴴ)) *
          pairedScriptBPinv K := by
        simp only [Matrix.mul_assoc]
    _ = pairedScriptBMatrix K *
          (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • H1ᵀ) ⊗ₖ
            NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H1)) *
          pairedScriptBPinv K := by
        rw [hK_cancel]

private lemma kronecker_exp_oneElectronH1_conj {K : ℕ}
    (U Uinv W : Matrix (Fin K) (Fin K) ℂ) (hUU : U * Uinv = 1) :
    (U ⊗ₖ U) * oneElectronH1 W * (Uinv ⊗ₖ Uinv) = oneElectronH1 (U * W * Uinv) := by
  rw [oneElectronH1_def, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, hUU, oneElectronH1_def]

/-- **Memoryless `ℓ = 0` exact 1-electron propagation (`eqn:Qpropderived`, `eqn:Qallegedprop`)**
for arbitrary `K ≥ 1` and unitary `C`:
`B̃ * (exp(i Hᵀ Δt) ⊗ exp(-i H Δt)) * B̃⁺ *ᵥ vecCol Q = vecCol (exp(-i h Δt) * Q * exp(i h Δt))`.
-/
theorem oneElectron_qprop_memoryless {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} (hK : 0 < K) {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin K × Fin K) ℂ)
    (h : Matrix (Fin K) (Fin K) ℂ) (Δt : ℝ) (Q : Matrix (Fin K) (Fin K) ℂ) :
    (pairedBMatrix μR μS φ α β C *
        (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (oneElectronFullHam C h)ᵀ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • oneElectronFullHam C h)) *
        (pairedBMatrix μR μS φ α β C).pinv) *ᵥ vecCol Q =
      vecCol (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • h) * Q *
        NormedSpace.exp ((Complex.I * (Δt : ℂ)) • h)) := by
  let Btilde := pairedBMatrix μR μS φ α β C
  let H := oneElectronFullHam C h
  obtain ⟨_, _, hBp_eq⟩ := pairedBPinv_isMoorePenrose hK hφ hS hC
  rw [show (pairedBMatrix μR μS φ α β C *
        (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (oneElectronFullHam C h)ᵀ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • oneElectronFullHam C h)) *
        (pairedBMatrix μR μS φ α β C).pinv) =
      Btilde * (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • Hᵀ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H)) * Btilde.pinv from rfl]
  rw [← hBp_eq, oneElectron_prop_C_cancellation hφ hS hC h Δt]
  have hQlift := pairedScriptBPinv_mulVec_vecCol hK Q
  set Qtilde := ((2 * (K : ℂ))⁻¹) •
    (Q - (Q.trace / (2 * (K : ℂ))) • (1 : Matrix (Fin K) (Fin K) ℂ))
  have hH1_neg : NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • oneElectronH1 h) =
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • h) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • h) := by
    rw [oneElectronH1_def, smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
      exp_kronecker_sum]
  have hH1_pos : NormedSpace.exp ((Complex.I * (Δt : ℂ)) • oneElectronH1 h) =
      NormedSpace.exp ((Complex.I * (Δt : ℂ)) • h) ⊗ₖ
        NormedSpace.exp ((Complex.I * (Δt : ℂ)) • h) := by
    rw [oneElectronH1_def, smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
      exp_kronecker_sum]
  have hU_inv : NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • h) *
      NormedSpace.exp ((Complex.I * (Δt : ℂ)) • h) = 1 := by
    have hcomm : Commute ((-Complex.I * (Δt : ℂ)) • h) ((Complex.I * (Δt : ℂ)) • h) := by
      simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; ring_nf
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
      show (-Complex.I * (Δt : ℂ) + Complex.I * (Δt : ℂ)) = 0 by ring, zero_smul,
      NormedSpace.exp_zero]
  have hstep1 : (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (oneElectronH1 h)ᵀ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • oneElectronH1 h)) *ᵥ
      (pairedScriptBPinv K *ᵥ vecCol Q) =
      vecCol (oneElectronH1 (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • h) * Qtilde *
        NormedSpace.exp ((Complex.I * (Δt : ℂ)) • h))) := by
    rw [hQlift.1, ← Matrix.transpose_smul, Matrix.exp_transpose, ← vecCol_mul_mul,
      hH1_neg, hH1_pos, kronecker_exp_oneElectronH1_conj _ _ Qtilde hU_inv]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep1,
    pairedScriptBMatrix_mulVec_kronSum]
  congr 1
  let U := NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • h)
  let V := NormedSpace.exp ((Complex.I * (Δt : ℂ)) • h)
  have hVU : V * U = 1 := by
    have hcomm : Commute ((Complex.I * (Δt : ℂ)) • h) ((-Complex.I * (Δt : ℂ)) • h) := by
      simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; ring_nf
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
      show (Complex.I * (Δt : ℂ) + -Complex.I * (Δt : ℂ)) = 0 by ring, zero_smul,
      NormedSpace.exp_zero]
  have htr_conj : (U * Qtilde * V).trace = Qtilde.trace := by
    rw [Matrix.trace_mul_cycle, hVU, Matrix.one_mul]
  rw [htr_conj]
  calc (2 * (K : ℂ)) • (U * Qtilde * V) + (2 * Qtilde.trace) • (1 : Matrix (Fin K) (Fin K) ℂ)
      = U * ((2 * (K : ℂ)) • Qtilde) * V +
          U * ((2 * Qtilde.trace) • (1 : Matrix (Fin K) (Fin K) ℂ)) * V := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
        congr 1; rw [hU_inv]
    _ = U * (((2 * (K : ℂ)) • Qtilde) + (2 * Qtilde.trace) •
          (1 : Matrix (Fin K) (Fin K) ℂ)) * V := by
        rw [Matrix.mul_add, Matrix.add_mul]
    _ = U * Q * V := by rw [hQlift.2]

/-- STO-3G specialization (`K = 2, N_C = 4`, lines 1072–1348) of `oneElectron_qprop_memoryless`. -/
theorem oneElectron_qprop_memoryless_sto3g {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {φ : Fin 2 → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (h : Matrix (Fin 2) (Fin 2) ℂ) (Δt : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    let Btilde := pairedBMatrix μR μS φ α β C
    let H := oneElectronFullHam C h
    (Btilde * (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • Hᵀ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H)) * Btilde.pinv) *ᵥ vecCol Q =
      vecCol (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • h) * Q *
        NormedSpace.exp ((Complex.I * (Δt : ℂ)) • h)) :=
  oneElectron_qprop_memoryless (by decide) hφ hS hC h Δt Q

/-- 6-31G specialization (`K = 4, N_C = 16`, Section C.4 lines 1350–1374) of
`oneElectron_qprop_memoryless`. -/
theorem oneElectron_qprop_memoryless_631g {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {φ : Fin 4 → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {C : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ)
    (h : Matrix (Fin 4) (Fin 4) ℂ) (Δt : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℂ) :
    (pairedBMatrix μR μS φ α β C *
        (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • (oneElectronFullHam C h)ᵀ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • oneElectronFullHam C h)) *
        (pairedBMatrix μR μS φ α β C).pinv) *ᵥ vecCol Q =
      vecCol (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • h) * Q *
        NormedSpace.exp ((Complex.I * (Δt : ℂ)) • h)) :=
  oneElectron_qprop_memoryless (by decide) hφ hS hC h Δt Q

private lemma pairedScriptBTensor_sum_mul {K : ℕ}
    (X : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) (b c : Fin K) :
    (∑ q : Fin K × Fin K, ∑ q' : Fin K × Fin K,
        X q q' * pairedScriptBTensor K q q' b c) =
      ∑ r : Fin K, X (b, r) (c, r) + ∑ r : Fin K, X (r, b) (r, c) := by
  simp only [Fintype.sum_prod_type, pairedScriptBTensor_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single b (fun q₁ _ hq ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ (hq h.2.1).elim, mul_zero]) (by simp)]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single c (fun q'₁ _ hq ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ (hq h.2.2).elim, mul_zero]) (by simp)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r (fun q'₂ _ hq ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ (hq h.1.symm).elim, mul_zero]) (by simp)]
    simp
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single b (fun q₂ _ hq ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ (hq h.2.1).elim, mul_zero]) (by simp),
      Finset.sum_eq_single r (fun q'₁ _ hq ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ (hq h.1.symm).elim, mul_zero]) (by simp),
      Finset.sum_eq_single c (fun q'₂ _ hq ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ (hq h.2.2).elim, mul_zero]) (by simp)]
    simp

private lemma pairedTraceProj_mul_oneElectronH1 {K : ℕ}
    (h : Matrix (Fin K) (Fin K) ℂ) (P : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    (b c : Fin K) :
    (∑ r : Fin K, (oneElectronH1 h * P) (b, r) (c, r) +
        ∑ r : Fin K, (oneElectronH1 h * P) (r, b) (r, c)) -
      (∑ r : Fin K, (P * oneElectronH1 h) (b, r) (c, r) +
        ∑ r : Fin K, (P * oneElectronH1 h) (r, b) (r, c)) =
      ∑ x : Fin K, h b x * (∑ r : Fin K, P (x, r) (c, r) + ∑ r : Fin K, P (r, x) (r, c)) -
        ∑ x : Fin K, (∑ r : Fin K, P (b, r) (x, r) + ∑ r : Fin K, P (r, b) (r, x)) * h x c := by
  have hL1 : ∀ r : Fin K, (oneElectronH1 h * P) (b, r) (c, r) =
      (∑ x : Fin K, h b x * P (x, r) (c, r)) + ∑ x : Fin K, h r x * P (b, x) (c, r) := fun r ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, oneElectronH1_apply, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single r (fun y _ hy ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ (hy heq.symm).elim, mul_zero, zero_mul]) (by simp)]
      simp
    · rw [Finset.sum_eq_single b (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ (hx heq.symm).elim, zero_mul, zero_mul]) (by simp)]
      simp
  have hL2 : ∀ r : Fin K, (oneElectronH1 h * P) (r, b) (r, c) =
      (∑ x : Fin K, h r x * P (x, b) (r, c)) + ∑ x : Fin K, h b x * P (r, x) (r, c) := fun r ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, oneElectronH1_apply, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single b (fun y _ hy ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ (hy heq.symm).elim, mul_zero, zero_mul]) (by simp)]
      simp
    · rw [Finset.sum_eq_single r (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ (hx heq.symm).elim, zero_mul, zero_mul]) (by simp)]
      simp
  have hR1 : ∀ r : Fin K, (P * oneElectronH1 h) (b, r) (c, r) =
      (∑ x : Fin K, P (b, r) (x, r) * h x c) + ∑ x : Fin K, P (b, r) (c, x) * h x r := fun r ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, oneElectronH1_apply, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single r (fun y _ hy ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ (hy heq).elim, mul_zero, mul_zero]) (by simp)]
      simp
    · rw [Finset.sum_eq_single c (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ (hx heq).elim, zero_mul, mul_zero]) (by simp)]
      simp
  have hR2 : ∀ r : Fin K, (P * oneElectronH1 h) (r, b) (r, c) =
      (∑ x : Fin K, P (r, b) (x, c) * h x r) + ∑ x : Fin K, P (r, b) (r, x) * h x c := fun r ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, oneElectronH1_apply, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single c (fun y _ hy ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ (hy heq).elim, mul_zero, mul_zero]) (by simp)]
      simp
    · rw [Finset.sum_eq_single r (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ (hx heq).elim, zero_mul, mul_zero]) (by simp)]
      simp
  simp_rw [hL1, hL2, hR1, hR2, Finset.sum_add_distrib]
  have hc1 : (∑ r : Fin K, ∑ x : Fin K, h r x * P (b, x) (c, r)) =
      ∑ r : Fin K, ∑ x : Fin K, P (b, r) (c, x) * h x r := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hc2 : (∑ r : Fin K, ∑ x : Fin K, h r x * P (x, b) (r, c)) =
      ∑ r : Fin K, ∑ x : Fin K, P (r, b) (x, c) * h x r := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hs1 : (∑ r : Fin K, ∑ x : Fin K, h b x * P (x, r) (c, r)) =
      ∑ x : Fin K, h b x * ∑ r : Fin K, P (x, r) (c, r) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  have hs2 : (∑ r : Fin K, ∑ x : Fin K, h b x * P (r, x) (r, c)) =
      ∑ x : Fin K, h b x * ∑ r : Fin K, P (r, x) (r, c) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  have hs3 : (∑ r : Fin K, ∑ x : Fin K, P (b, r) (x, r) * h x c) =
      ∑ x : Fin K, (∑ r : Fin K, P (b, r) (x, r)) * h x c := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
  have hs4 : (∑ r : Fin K, ∑ x : Fin K, P (r, b) (r, x) * h x c) =
      ∑ x : Fin K, (∑ r : Fin K, P (r, b) (r, x)) * h x c := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [hc1, hc2, hs1, hs2, hs3, hs4]
  ring

private lemma oneElectron_sum_rot {K : ℕ} (C X : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    (b c : Fin K) :
    (∑ k, ∑ l, X k l * ∑ q, ∑ q', C k q * star (C l q') * pairedScriptBTensor K q q' b c) =
      ∑ q, ∑ q', (Cᵀ * X * (Cᴴ)ᵀ) q q' * pairedScriptBTensor K q q' b c := by
  have hXrot : ∀ q q', (Cᵀ * X * (Cᴴ)ᵀ) q q' =
      ∑ k, ∑ l, X k l * (C k q * star (C l q')) := fun q q' ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  calc ∑ k, ∑ l, X k l * ∑ q, ∑ q', C k q * star (C l q') * pairedScriptBTensor K q q' b c
      = ∑ k, ∑ q, ∑ q', (∑ l, X k l * (C k q * star (C l q'))) *
          pairedScriptBTensor K q q' b c := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ q, ∑ q', (∑ k, ∑ l, X k l * (C k q * star (C l q'))) *
          pairedScriptBTensor K q q' b c := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ by rw [hXrot]

private lemma oneElectron_comm_conj {K : ℕ} {C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ}
    (hCT_id : Cᵀ * (Cᴴ)ᵀ = 1) (h P : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) :
    Cᵀ * ((Cᴴ)ᵀ * h * Cᵀ * P - P * ((Cᴴ)ᵀ * h * Cᵀ)) * (Cᴴ)ᵀ =
      h * (Cᵀ * P * (Cᴴ)ᵀ) - (Cᵀ * P * (Cᴴ)ᵀ) * h := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have h1 : Cᵀ * ((Cᴴ)ᵀ * (h * (Cᵀ * (P * (Cᴴ)ᵀ)))) = h * (Cᵀ * (P * (Cᴴ)ᵀ)) := by
    rw [← Matrix.mul_assoc Cᵀ (Cᴴ)ᵀ, hCT_id, Matrix.one_mul]
  have h2 : Cᵀ * (P * ((Cᴴ)ᵀ * (h * (Cᵀ * (Cᴴ)ᵀ)))) = Cᵀ * (P * ((Cᴴ)ᵀ * h)) := by
    rw [hCT_id, Matrix.mul_one]
  rw [h1, h2]

section LvnCont

open scoped Matrix.Norms.Elementwise

private lemma oneElectron_hasDerivAt_entries {n : Type*} [Fintype n]
    {a : ℝ → n → ℂ} {H : Matrix n n ℂ} {t : ℝ} (hH : H.IsHermitian)
    (ha : HasDerivAt a (-Complex.I • (H *ᵥ a t)) t) :
    ∀ k l, HasDerivAt (fun s ↦ fullDensityMatrix (a s) k l)
      ((-Complex.I • (H * fullDensityMatrix (a t) - fullDensityMatrix (a t) * H)) k l) t := by
  have hP := hasDerivAt_fullDensityMatrix_lvn (H := fun _ ↦ H) ha hH
  intro k l
  have hpi := (hasDerivAt_pi (φ := fun s ↦ fullDensityMatrix (a s))
    (φ' := -Complex.I • (H * fullDensityMatrix (a t) - fullDensityMatrix (a t) * H))).mp hP
  exact (hasDerivAt_pi.mp (hpi k)) l

/-- **Continuous-time closed 1-electron Liouville–von Neumann equation (`eqn:appendixQLVN`)**:
when `C ∈ U(K²)` and `a(t)` solves `d/dt a = -i * oneElectronFullHam C (h t) * a(t)`
with `h(t)` Hermitian, the 1RDM `Q(t)` satisfies `dQ/dt = -i (h(t) Q(t) - Q(t) h(t))`. -/
theorem oneElectron_hasDerivAt_rdmOfP_lvn {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ)
    (hS : IsSpinBasis μS α β) {C : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin K × Fin K) ℂ)
    {h : ℝ → Matrix (Fin K) (Fin K) ℂ} {a : ℝ → (Fin K × Fin K) → ℂ} {t : ℝ}
    (hh : (h t).IsHermitian)
    (ha : HasDerivAt a (-Complex.I • (oneElectronFullHam C (h t) *ᵥ a t)) t) :
    let Q : ℝ → Matrix (Fin K) (Fin K) ℂ := fun s ↦
      unvecCol (pairedBMatrix μR μS φ α β C *ᵥ vecCol (fullDensityMatrix (a s)))
    HasDerivAt Q (-Complex.I • (h t * Q t - Q t * h t)) t := by
  intro Q
  let B : (Fin K × Fin K) → (Fin K × Fin K) → Fin K → Fin K → ℂ := fun k l b c ↦
    ∑ q, ∑ q', C k q * star (C l q') * pairedScriptBTensor K q q' b c
  have hB_eq : ∀ k l b c,
      pairedBMatrix μR μS φ α β C (c, b) (l, k) = B k l b c := fun k l b c ↦ by
    rw [pairedBMatrix_eq_mul_kronecker hφ hS C, Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
    simp only [pairedScriptBMatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.star_def]
    ring
  have hQ_eq : ∀ s b c,
      Q s b c = ∑ k, ∑ l, fullDensityMatrix (a s) k l * B k l b c := fun s b c ↦ by
    simp only [Q, unvecCol_apply, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [vecCol_apply, hB_eq, mul_comm]
  have hC'C : Cᴴ * C = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC
  have hCT_id : Cᵀ * (Cᴴ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hC'C, Matrix.transpose_one]
  have hP_ent := oneElectron_hasDerivAt_entries (oneElectronFullHam_isHermitian C hh) ha
  refine hasDerivAt_pi.mpr fun b ↦ hasDerivAt_pi.mpr fun c ↦ ?_
  have hlin0 : HasDerivAt (fun s ↦ ∑ k, ∑ l, fullDensityMatrix (a s) k l * B k l b c)
      (∑ k, ∑ l, ((-Complex.I • (oneElectronFullHam C (h t) * fullDensityMatrix (a t) -
        fullDensityMatrix (a t) * oneElectronFullHam C (h t))) k l) * B k l b c) t :=
    HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ (hP_ent k l).mul_const _
  have hlin : HasDerivAt (fun s ↦ Q s b c)
      (∑ k, ∑ l, ((-Complex.I • (oneElectronFullHam C (h t) * fullDensityMatrix (a t) -
        fullDensityMatrix (a t) * oneElectronFullHam C (h t))) k l) * B k l b c) t := by
    convert hlin0 using 1
    funext s
    exact hQ_eq s b c
  refine hlin.congr_deriv ?_
  let Ptilde := Cᵀ * fullDensityMatrix (a t) * (Cᴴ)ᵀ
  have hPQ : ∀ b' c', Q t b' c' =
      ∑ r : Fin K, Ptilde (b', r) (c', r) + ∑ r : Fin K, Ptilde (r, b') (r, c') := fun b' c' ↦ by
    rw [hQ_eq t b' c']
    rw [oneElectron_sum_rot C (fullDensityMatrix (a t)) b' c', pairedScriptBTensor_sum_mul]
  let D := oneElectronFullHam C (h t) * fullDensityMatrix (a t) -
    fullDensityMatrix (a t) * oneElectronFullHam C (h t)
  have hcomm_C : Cᵀ * D * (Cᴴ)ᵀ = oneElectronH1 (h t) * Ptilde - Ptilde * oneElectronH1 (h t) := by
    simpa [D, Ptilde, oneElectronFullHam_def] using
      oneElectron_comm_conj hCT_id (oneElectronH1 (h t)) (fullDensityMatrix (a t))
  have hLHS : (∑ k, ∑ l, ((-Complex.I • D) k l) * B k l b c) =
      -Complex.I * ((∑ r : Fin K, (oneElectronH1 (h t) * Ptilde) (b, r) (c, r) +
          ∑ r : Fin K, (oneElectronH1 (h t) * Ptilde) (r, b) (r, c)) -
        (∑ r : Fin K, (Ptilde * oneElectronH1 (h t)) (b, r) (c, r) +
          ∑ r : Fin K, (Ptilde * oneElectronH1 (h t)) (r, b) (r, c))) := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_assoc (-Complex.I), ← Finset.mul_sum]
    congr 1
    change (∑ k, ∑ l, D k l * B k l b c) = _
    rw [oneElectron_sum_rot C D b c, hcomm_C, pairedScriptBTensor_sum_mul]
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib]; ring
  rw [hLHS, pairedTraceProj_mul_oneElectronH1]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, hPQ, smul_eq_mul]

end LvnCont

end MemorylessAndCont

/-! ### 2. Appendix C Errata Counterexamples -/

section AppendixCErrata

/-- **Appendix C STO-3G Erratum Counterexample** (`eqn:bplus`, `eqn:baction`, lines 1248–1257,
`K = 2`): for `W = Matrix.of ![![1, 0], ![0, 0]]`, `\widetilde{\mathscr{B}} \mathrm{vec}(W ⊗ I
+ I ⊗ W)` has `(0, 0)` entry `6`, not `8` as claimed by `4 W + 4 I`; and
`\widetilde{\mathscr{B}}^+ \mathrm{vec}(4 W + 4 I)` gives `5/2 ≠ 2` at `((0, 0), (0, 0))`. -/
theorem appC_sto3g_erratum_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
    pairedScriptBMatrix 2 *ᵥ vecCol (oneElectronH1 W) =
      vecCol ((4 : ℂ) • W + (2 * W.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (pairedScriptBMatrix 2 *ᵥ vecCol (oneElectronH1 W)) (0, 0) = 6 ∧
    (vecCol ((4 : ℂ) • W + (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) (0, 0) = 8 ∧
    (6 : ℂ) ≠ 8 ∧
    (pairedScriptBPinv 2 *ᵥ vecCol ((4 : ℂ) • W + (4 : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ))) ((0, 0), (0, 0)) = 5 / 2 ∧
    (vecCol (oneElectronH1 W)) ((0, 0), (0, 0)) = 2 ∧ (5 / 2 : ℂ) ≠ 2 := by
  intro W
  have hfwd : pairedScriptBMatrix 2 *ᵥ vecCol (oneElectronH1 W) =
      vecCol ((4 : ℂ) • W + (2 * W.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simpa only [show (2 * ((2 : ℕ) : ℂ)) = 4 by norm_num] using
      pairedScriptBMatrix_mulVec_kronSum W
  have htr : W.trace = 1 := by simp [W, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hp00 : (pairedScriptBMatrix 2 *ᵥ vecCol (oneElectronH1 W)) (0, 0) = 6 := by
    rw [hfwd]; simp [W, htr]; norm_num
  have hq00 : (vecCol ((4 : ℂ) • W + (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) (0, 0) = 8 := by
    simp [W]; norm_num
  have hbp : (pairedScriptBPinv 2 *ᵥ vecCol ((4 : ℂ) • W + (4 : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ))) ((0, 0), (0, 0)) = 5 / 2 := by
    have htr' : (W + (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 3 / 2 := by
      simp [W, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    have hdecomp : (4 : ℂ) • W + (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        ((4 : ℂ) • (W + (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          (2 * (W + (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [htr']
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdecomp]
    have hres : pairedScriptBPinv 2 *ᵥ vecCol ((4 : ℂ) • (W + (1 / 4 : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) + (2 * (W + (1 / 4 : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        vecCol (oneElectronH1 (W + (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
      simpa only [show (2 * ((2 : ℕ) : ℂ)) = 4 by norm_num] using
        pairedScriptBPinv_mulVec_kronSum (K := 2) (by decide)
          (W + (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [hres]
    simp [W]; norm_num
  refine ⟨hfwd, hp00, hq00, by norm_num, hbp, by simp [W]; norm_num, by norm_num⟩

/-- **Appendix C 6-31G Erratum Counterexample** (`eqn:newBBplus`, lines 1363–1370, `K = 4`):
for `W = Matrix.single 0 0 1`, `\widetilde{\mathscr{B}} \mathrm{vec}(W ⊗ I + I ⊗ W)` equals
`\mathrm{vec}(8 W + 2 I)` (not `8 W + 4 I`), so entry `(0, 0)` is `10 ≠ 12` and
`\widetilde{\mathscr{B}}^+ \mathrm{vec}(8 W + 4 I)` gives `9/4 ≠ 2` at `((0, 0), (0, 0))`. -/
theorem appC_631g_erratum_counterexample :
    let W : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 0 0 1
    pairedScriptBMatrix 4 *ᵥ vecCol (oneElectronH1 W) =
      vecCol ((8 : ℂ) • W + (2 * W.trace) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    (pairedScriptBMatrix 4 *ᵥ vecCol (oneElectronH1 W)) (0, 0) = 10 ∧
    (vecCol ((8 : ℂ) • W + (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) (0, 0) = 12 ∧
    (10 : ℂ) ≠ 12 ∧
    (pairedScriptBPinv 4 *ᵥ vecCol ((8 : ℂ) • W + (4 : ℂ) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ))) ((0, 0), (0, 0)) = 9 / 4 ∧
    (vecCol (oneElectronH1 W)) ((0, 0), (0, 0)) = 2 ∧ (9 / 4 : ℂ) ≠ 2 := by
  intro W
  have hfwd : pairedScriptBMatrix 4 *ᵥ vecCol (oneElectronH1 W) =
      vecCol ((8 : ℂ) • W + (2 * W.trace) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    simpa only [show (2 * ((4 : ℕ) : ℂ)) = 8 by norm_num] using
      pairedScriptBMatrix_mulVec_kronSum W
  have htr : W.trace = 1 := by simp [W, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  have hp00 : (pairedScriptBMatrix 4 *ᵥ vecCol (oneElectronH1 W)) (0, 0) = 10 := by
    rw [hfwd]; simp [W, htr]; norm_num
  have hq00 : (vecCol ((8 : ℂ) • W + (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) (0, 0) = 12 := by
    simp [W]; norm_num
  have hbp : (pairedScriptBPinv 4 *ᵥ vecCol ((8 : ℂ) • W + (4 : ℂ) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ))) ((0, 0), (0, 0)) = 9 / 4 := by
    have htr' : (W + (1 / 8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).trace = 3 / 2 := by
      simp [W, Matrix.trace, Matrix.diag, Fin.sum_univ_four]; norm_num
    have hdecomp : (8 : ℂ) • W + (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        ((8 : ℂ) • (W + (1 / 8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) +
          (2 * (W + (1 / 8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).trace) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
      rw [htr']
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdecomp]
    have hres : pairedScriptBPinv 4 *ᵥ vecCol ((8 : ℂ) • (W + (1 / 8 : ℂ) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) + (2 * (W + (1 / 8 : ℂ) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)).trace) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
        vecCol (oneElectronH1 (W + (1 / 8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) := by
      simpa only [show (2 * ((4 : ℕ) : ℂ)) = 8 by norm_num] using
        pairedScriptBPinv_mulVec_kronSum (K := 4) (by decide)
          (W + (1 / 8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    rw [hres]
    simp [W]; norm_num
  refine ⟨hfwd, hp00, hq00, by norm_num, hbp, by simp [W]; norm_num, by norm_num⟩

end AppendixCErrata

end Papers.arxiv_2403_15596

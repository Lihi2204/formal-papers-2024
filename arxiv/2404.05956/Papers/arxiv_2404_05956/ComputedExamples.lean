module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian
   perspective", arXiv:2404.05956, https://arxiv.org/abs/2404.05956v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov
public import PaperLib.NumericalAnalysis.LinearAlgebra.Tridiagonal
public import Papers.arxiv_2404_05956.KrylovLanczos
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computed Examples: SNR Parameter Selection, Differentiation, and Tomography

Formalization of Section 6 of D. Calvetti and E. Somersalo,
"Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian perspective"
(`arXiv:2404.05956`), together with counterexamples documenting the factor-of-four discrepancy
inside the radical of Theorem 4.1 and the Section 5.2 printed Golub–Kahan–Lanczos residual
formula:

1. **SNR parameter selection and single-block IAS bridge (Section 6.1)**:
   - Squared Frobenius norm `frobeniusNormSq A = ∑ i, ∑ j, (A i j) ^ 2 = (Aᵀ * A).trace`,
     empirical SNR `empiricalSNR b m σ = ‖b‖₂² / (m σ²)`, Bayesian prior SNR
     `bayesianSNR A m β ϑ σ = (β ϑ ‖A‖_F² + m σ²) / (m σ²)`, and scaling parameter selection
     rule `snrScaleParam A m β σ snr = (m σ² / (β ‖A‖_F²)) (snr - 1)`.
   - Exact equivalence `bayesianSNR A m β ϑ σ = snr ↔ ϑ = snrScaleParam A m β σ snr` and
     substitution of `empiricalSNR`.
   - Equivalence between the single-block whitened IAS objective with `α_IAS = σ / √θ` and
     generalized Tikhonov regularization.
2. **Numerical differentiation benchmark (Section 6.1)**:
   - Volterra lower-triangular quadrature matrix `volterraQuadMatrix n`, explicit lower
     bidiagonal inverse `volterraQuadInv n`, and invertibility `IsUnit (volterraQuadMatrix n)`.
   - Second-order Dirichlet finite-difference matrix `secondDiffMatrix n`, symmetry,
     summation-by-parts identity, strict positive definiteness of `-secondDiffMatrix n`,
     and invertibility `IsUnit (secondDiffMatrix n)`.
   - Error function `erf` and exact derivative of `t ↦ 1 + erf (6 * t - 3)`.
3. **Sparse fan-beam tomography (Section 6.2)**:
   - Beer-Lambert exponential attenuation law `I(s) = I₀ exp(-∫₀ˢ ρ(τ) dτ) > 0` and logarithmic
     ray-integral formula `log(I(L) / I₀) = -∫₀ᴸ ρ(s) ds`.
   - Full column rank (`Function.Injective L_mesh.mulVec`) of the interior edge-incidence matrix
     when every interior vertex is connected to at least one boundary vertex.
4. **Compiled-source discrepancy witnesses (Theorem 4.1 and Section 5.2)**:
   - Explicit counterexample at `n = 1, ϑ = 1, η = 1, z = 1` showing that the printed map
     `ϑ (η / 2 + √(η² / 4 + 2 z² / ϑ)) = 2` fails to minimize the component objective
     `g(θ) = z² / (2 θ) + θ / ϑ - η log(θ / ϑ)` on `(0, ∞)`, whereas the Phase II formula
     `ϑ (η / 2 + √(η² / 4 + z² / (2 ϑ))) = (1 + √3) / 2` strictly improves upon both `θ = 1`
     and `θ = 2`.
   - Explicit counterexample (`gkl_residual_norm_printed_counterexample`) at `A = !![1, 1; 0, 1]`,
     `b = ![10, 0]`, `ℓ = 1` showing that the exact Galerkin residual norm `‖r_1‖₂ = 10 / 3`
     disagrees with `σ_1 = 10`, `σ_2 = 1 / √2`, and `γ_1 = σ_2 ρ_1 = 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `frobeniusNormSq`, `frobeniusNormSq_eq_trace_transpose_mul`, `empiricalSNR`, `bayesianSNR`,
  `snrScaleParam`, `bayesianSNR_eq_iff_eq_snrScaleParam`, `snrScaleParam_empiricalSNR`,
  `iasSingleBlockRegParam`, `singleBlockWhitenedObj_eq_tikhonov`: SNR parameter selection and
  single-block IAS regularization bridge.
- `volterraQuadMatrix`, `volterraQuadInv`, `isUnit_volterraQuadMatrix`,
  `inv_volterraQuadMatrix`: Volterra quadrature matrix and its exact bidiagonal inverse.
- `secondDiffMatrix`, `secondDiffMatrix_isSymm`, `dotProduct_neg_secondDiffMatrix_mulVec`,
  `neg_secondDiffMatrix_posDef`, `isUnit_secondDiffMatrix`: second-order Dirichlet finite
  difference matrix and negative definiteness.
- `erf`, `hasDerivAt_erf`, `hasDerivAt_one_add_erf_six_sub_three`: error function derivative.
- `beerLambert_attenuation_pos`, `beerLambert_log_ratio`: Beer-Lambert attenuation law.
- `meshIncidenceMatrix`, `meshIncidenceMatrix_mulVec_injective`,
  `orientedIncidentEdge_mulVec_injective`: full column rank of interior edge-incidence matrices.
- `iasComponentObj`, `theorem41PrintedMap`, `phase2ExactMap`,
  `theorem41PrintedMap_not_isMinOn_counterexample`,
  `gkl_residual_norm_printed_counterexample`: discrepancy witnesses for Theorem 4.1 and
  Section 5.2.

## Source correspondence

- `Napoli_2024_Article_4.tex`, Section 6.1 (`Eqs. (22)–(24)`) and Section 6.2,
  plus Section 4 Theorem 4.1 and Section 5.2 (lines 630–633).

## Formalization Notes

- In Section 4, Theorem 4.1, the printed fixed-point map writes `2 z_j^2 / \vartheta_j` under
  the radical instead of `z_j^2 / (2 \vartheta_j)` from Section 3 Phase II (`t_\ell =
  \|z_\ell\| / \sqrt{\vartheta_\ell}`, `\lambda_\ell = (\eta_\ell + \sqrt{\eta_\ell^2 +
  2 t_\ell^2}) / 2`).
- In Section 6.1 (line 774), `\alpha_{\mathrm{IAS}} = \sigma / \sqrt{\theta}` is defined so
  that its square `\alpha_{\mathrm{IAS}}^2 = \sigma^2 / \theta` enters the Section 1 Tikhonov
  objective `\|A x - b\|_2^2 + \alpha \|L x\|_2^2` (compare `\alpha = 1 / \theta` at
  line 263), as formalized in `singleBlockWhitenedObj_eq_tikhonov`.
- In Section 5.2 (lines 630–633), the printed text claims `\sigma_\ell = \|r_\ell\|_2` for
  `r_\ell = b - (A A^T + I_m) V_\ell y^{(\ell)}`; `gkl_residual_norm_printed_counterexample`
  exhibits `A = !![1, 1; 0, 1]`, `b = ![10, 0]`, `\ell = 1` where `\|r_1\|_2 = 10 / 3` whereas
  `\sigma_1 = 10`, `\sigma_2 = 1 / \sqrt{2}`, and `\gamma_1 = \sigma_2 \rho_1 = 1`.
-/

public section

open Filter MeasureTheory PaperLib Real Set
open scoped Matrix Topology

namespace Papers.arxiv_2404_05956

/-! ### 1. SNR Parameter Selection and Single-Block IAS Bridge (Section 6.1) -/

section SNRParameterSelection

variable {ι n : Type*} [Fintype ι] [Fintype n]

/-- Squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, (A i j)²` of a real matrix. -/
@[expose] def frobeniusNormSq (A : Matrix ι n ℝ) : ℝ := ∑ i : ι, ∑ j : n, (A i j) ^ 2

/-- Definitional expansion of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def (A : Matrix ι n ℝ) :
    frobeniusNormSq A = ∑ i : ι, ∑ j : n, (A i j) ^ 2 := rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
lemma frobeniusNormSq_nonneg (A : Matrix ι n ℝ) : 0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Trace identity `‖A‖_F² = tr(Aᵀ A)` for real matrices. -/
theorem frobeniusNormSq_eq_trace_transpose_mul (A : Matrix ι n ℝ) :
    frobeniusNormSq A = (Aᵀ * A).trace := by
  rw [frobeniusNormSq_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, sq]

/-- Classical empirical signal-to-noise ratio `SNR = ‖b‖₂² / (m σ²)` (`Eq. (22)`). -/
@[expose] noncomputable def empiricalSNR (b : ι → ℝ) (m σ : ℝ) : ℝ :=
  Matrix.vecL2NormSq b / (m * σ ^ 2)

/-- Definitional expansion of `empiricalSNR`. -/
theorem empiricalSNR_def (b : ι → ℝ) (m σ : ℝ) :
    empiricalSNR b m σ = Matrix.vecL2NormSq b / (m * σ ^ 2) := rfl

/-- Bayesian prior signal-to-noise ratio `SNR = (β ϑ ‖A‖_F² + m σ²) / (m σ²)` (`Eq. (23)`). -/
@[expose] noncomputable def bayesianSNR (A : Matrix ι n ℝ) (m β ϑ σ : ℝ) : ℝ :=
  (β * ϑ * frobeniusNormSq A + m * σ ^ 2) / (m * σ ^ 2)

/-- Definitional expansion of `bayesianSNR`. -/
theorem bayesianSNR_def (A : Matrix ι n ℝ) (m β ϑ σ : ℝ) :
    bayesianSNR A m β ϑ σ = (β * ϑ * frobeniusNormSq A + m * σ ^ 2) / (m * σ ^ 2) := rfl

/-- Hyperprior scaling parameter rule `ϑ = (m σ² / (β ‖A‖_F²)) (SNR - 1)` (`Eq. (24)`). -/
@[expose] noncomputable def snrScaleParam (A : Matrix ι n ℝ) (m β σ snr : ℝ) : ℝ :=
  (m * σ ^ 2) / (β * frobeniusNormSq A) * (snr - 1)

/-- Definitional expansion of `snrScaleParam`. -/
theorem snrScaleParam_def (A : Matrix ι n ℝ) (m β σ snr : ℝ) :
    snrScaleParam A m β σ snr = (m * σ ^ 2) / (β * frobeniusNormSq A) * (snr - 1) := rfl

/-- Exact equivalence between the Bayesian SNR equation (`Eq. (23)`) and the scaling parameter
selection rule (`Eq. (24)`) when `m ≠ 0`, `σ ≠ 0`, `β ≠ 0`, and `‖A‖_F² ≠ 0`. -/
theorem bayesianSNR_eq_iff_eq_snrScaleParam (A : Matrix ι n ℝ) {m β ϑ σ snr : ℝ}
    (hm : m ≠ 0) (hσ : σ ≠ 0) (hβ : β ≠ 0) (hA : frobeniusNormSq A ≠ 0) :
    bayesianSNR A m β ϑ σ = snr ↔ ϑ = snrScaleParam A m β σ snr := by
  have hmσ : m * σ ^ 2 ≠ 0 := mul_ne_zero hm (pow_ne_zero 2 hσ)
  have hβA : β * frobeniusNormSq A ≠ 0 := mul_ne_zero hβ hA
  rw [bayesianSNR_def, snrScaleParam_def, div_eq_iff hmσ]
  constructor
  · intro h
    have h1 : β * ϑ * frobeniusNormSq A = (m * σ ^ 2) * (snr - 1) := by linarith
    calc ϑ = (β * ϑ * frobeniusNormSq A) / (β * frobeniusNormSq A) := by
          field_simp [hβ, hA]
      _ = ((m * σ ^ 2) * (snr - 1)) / (β * frobeniusNormSq A) := by rw [h1]
      _ = (m * σ ^ 2) / (β * frobeniusNormSq A) * (snr - 1) := by ring
  · intro h
    rw [h]
    field_simp [hβ, hA]
    ring

/-- Substituting the empirical SNR (`Eq. (22)`) into the scaling parameter rule
(`Eq. (24)`) yields `ϑ = (‖b‖₂² - m σ²) / (β ‖A‖_F²)`. -/
theorem snrScaleParam_empiricalSNR (A : Matrix ι n ℝ) (b : ι → ℝ) {m β σ : ℝ}
    (hm : m ≠ 0) (hσ : σ ≠ 0) (hβ : β ≠ 0) (hA : frobeniusNormSq A ≠ 0) :
    snrScaleParam A m β σ (empiricalSNR b m σ) =
      (Matrix.vecL2NormSq b - m * σ ^ 2) / (β * frobeniusNormSq A) := by
  have hmσ : m * σ ^ 2 ≠ 0 := mul_ne_zero hm (pow_ne_zero 2 hσ)
  have hβA : β * frobeniusNormSq A ≠ 0 := mul_ne_zero hβ hA
  rw [snrScaleParam_def, empiricalSNR_def]
  field_simp [hmσ, hβA]

/-- Single-block IAS regularization parameter `α_IAS = σ / √θ` from Section 6.1. -/
@[expose] noncomputable def iasSingleBlockRegParam (σ θ : ℝ) : ℝ := σ / Real.sqrt θ

/-- Definitional expansion of `iasSingleBlockRegParam`. -/
theorem iasSingleBlockRegParam_def (σ θ : ℝ) :
    iasSingleBlockRegParam σ θ = σ / Real.sqrt θ := rfl

/-- Exact equivalence between the noise-whitened single-block IAS objective and generalized
Tikhonov regularization with parameter `α_IAS² = σ² / θ`. -/
theorem singleBlockWhitenedObj_eq_tikhonov {k : Type*} [Fintype k]
    (A : Matrix ι n ℝ) (b : ι → ℝ) (L : Matrix k n ℝ) {σ θ : ℝ}
    (hσ : 0 < σ) (hθ : 0 < θ) (x : n → ℝ) :
    (1 / 2) * Matrix.vecL2NormSq ((1 / σ) • b - (1 / σ) • (A *ᵥ x)) +
        (1 / 2) * (Matrix.vecL2NormSq (L *ᵥ x) / θ) =
      (1 / (2 * σ ^ 2)) *
        (Matrix.vecL2NormSq (A *ᵥ x - b) +
          (iasSingleBlockRegParam σ θ) ^ 2 * Matrix.vecL2NormSq (L *ᵥ x)) := by
  have hdiff : (1 / σ) • b - (1 / σ) • (A *ᵥ x) = (-(1 / σ)) • (A *ᵥ x - b) := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsq : (iasSingleBlockRegParam σ θ) ^ 2 = σ ^ 2 / θ := by
    rw [iasSingleBlockRegParam_def, div_pow, Real.sq_sqrt hθ.le]
  rw [hdiff, Matrix.vecL2NormSq_smul, hsq]
  field_simp [hσ.ne', hθ.ne']

end SNRParameterSelection

/-! ### 2. Numerical Differentiation Benchmark (Section 6.1) -/

section NumericalDifferentiation

/-- Lower-triangular Volterra quadrature matrix `A ∈ ℝ^{n × n}` with `(i, j)` entry `1 / n` for
`j ≤ i` and `0` otherwise. -/
@[expose]
noncomputable def volterraQuadMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.1 ≤ i.1 then (1 / (n : ℝ)) else 0

/-- Definitional expansion of `volterraQuadMatrix`. -/
theorem volterraQuadMatrix_def (n : ℕ) :
    volterraQuadMatrix n = Matrix.of fun i j ↦ if j.1 ≤ i.1 then (1 / (n : ℝ)) else 0 := rfl

private lemma volterraQuadMatrix_apply_eq (n : ℕ) (i j : Fin n) :
    volterraQuadMatrix n i j = if j.1 ≤ i.1 then (1 / (n : ℝ)) else 0 := rfl

/-- Lower-triangular entry evaluation for `volterraQuadMatrix`. -/
lemma volterraQuadMatrix_apply_of_le {n : ℕ} {i j : Fin n} (hij : j.1 ≤ i.1) :
    volterraQuadMatrix n i j = 1 / (n : ℝ) := by
  simp [volterraQuadMatrix_apply_eq, hij]

/-- Strict upper-triangular vanishing for `volterraQuadMatrix`. -/
lemma volterraQuadMatrix_apply_of_gt {n : ℕ} {i j : Fin n} (hij : i.1 < j.1) :
    volterraQuadMatrix n i j = 0 := by
  simp [volterraQuadMatrix_apply_eq, Nat.not_le_of_gt hij]

/-- Explicit lower-bidiagonal inverse of `volterraQuadMatrix n`, with `n` on the main diagonal
and `-n` on the subdiagonal `(k + 1, k)`. -/
@[expose]
def volterraQuadInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then (n : ℝ) else if j.1 + 1 = i.1 then -(n : ℝ) else 0

/-- Definitional expansion of `volterraQuadInv`. -/
theorem volterraQuadInv_def (n : ℕ) :
    volterraQuadInv n =
      Matrix.of fun i j ↦ if i = j then (n : ℝ) else if j.1 + 1 = i.1 then -(n : ℝ) else 0 := rfl

private lemma volterraQuadInv_apply_eq (n : ℕ) (i j : Fin n) :
    volterraQuadInv n i j = if i = j then (n : ℝ) else if j.1 + 1 = i.1 then -(n : ℝ) else 0 := rfl

/-- Left inverse identity `volterraQuadInv n * volterraQuadMatrix n = 1` for `1 ≤ n`. -/
theorem volterraQuadInv_mul_volterraQuadMatrix {n : ℕ} (hn : 1 ≤ n) :
    volterraQuadInv n * volterraQuadMatrix n = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ⟨iv, hiv⟩ ⟨jv, hjv⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases iv with _ | k
  · have hsum : (∑ m : Fin n, volterraQuadInv n ⟨0, hiv⟩ m * volterraQuadMatrix n m ⟨jv, hjv⟩) =
        volterraQuadInv n ⟨0, hiv⟩ ⟨0, hiv⟩ * volterraQuadMatrix n ⟨0, hiv⟩ ⟨jv, hjv⟩ := by
      refine Finset.sum_eq_single (⟨0, hiv⟩ : Fin n) (fun m _ hm ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      have hne : (⟨0, hiv⟩ : Fin n) ≠ m := Ne.symm hm
      simp [volterraQuadInv_apply_eq, hne]
    rw [hsum]
    simp only [volterraQuadInv_apply_eq, ↓reduceIte, volterraQuadMatrix_apply_eq]
    by_cases hj0 : jv = 0
    · subst hj0
      simp [hn_ne]
    · have hne : (⟨0, hiv⟩ : Fin n) ≠ ⟨jv, hjv⟩ := Fin.ne_of_val_ne (Ne.symm hj0)
      have hnotle : ¬ (jv ≤ 0) := by omega
      simp [hne, hnotle]
  · let i0 : Fin n := ⟨k + 1, hiv⟩
    let i1 : Fin n := ⟨k, by omega⟩
    have hi_ne : i1 ≠ i0 := Fin.ne_of_val_ne (by dsimp [i1, i0]; omega)
    have hsum : (∑ m : Fin n, volterraQuadInv n i0 m * volterraQuadMatrix n m ⟨jv, hjv⟩) =
        volterraQuadInv n i0 i1 * volterraQuadMatrix n i1 ⟨jv, hjv⟩ +
          volterraQuadInv n i0 i0 * volterraQuadMatrix n i0 ⟨jv, hjv⟩ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i0⟩)]
      suffices hzero : ∑ m ∈ (Finset.univ.erase i1).erase i0,
          volterraQuadInv n i0 m * volterraQuadMatrix n m ⟨jv, hjv⟩ = 0 by
        rw [hzero, add_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm0 : i0 ≠ m := Ne.symm (Finset.mem_erase.mp hm).1
      have hm1 : m ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      have hm0' : (⟨k + 1, hiv⟩ : Fin n) ≠ m := hm0
      have hm_ne : m.1 ≠ k := fun h ↦ hm1 (Fin.ext h)
      dsimp only [i0]
      simp [volterraQuadInv_apply_eq, hm0', hm_ne]
    rw [hsum]
    have hB0 : volterraQuadInv n i0 i0 = (n : ℝ) := by simp [volterraQuadInv_apply_eq]
    have hB1 : volterraQuadInv n i0 i1 = -(n : ℝ) := by
      simp [volterraQuadInv_apply_eq, i0, i1, hi_ne.symm]
    rw [hB0, hB1, volterraQuadMatrix_apply_eq, volterraQuadMatrix_apply_eq]
    dsimp [i0, i1]
    by_cases hjk : jv ≤ k
    · have hjk1 : jv ≤ k + 1 := by omega
      have hne : (⟨k + 1, hiv⟩ : Fin n) ≠ ⟨jv, hjv⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hjk, hjk1, ↓reduceIte, hne]
      ring
    · by_cases hjk1 : jv = k + 1
      · subst hjk1
        simp only [hjk, le_rfl, ↓reduceIte]
        field_simp [hn_ne]
        ring
      · have hnot1 : ¬ (jv ≤ k + 1) := by omega
        have hne : (⟨k + 1, hiv⟩ : Fin n) ≠ ⟨jv, hjv⟩ := Fin.ne_of_val_ne (Ne.symm hjk1)
        simp [hjk, hnot1, hne]

/-- Right inverse identity `volterraQuadMatrix n * volterraQuadInv n = 1` for `1 ≤ n`. -/
theorem volterraQuadMatrix_mul_volterraQuadInv {n : ℕ} (hn : 1 ≤ n) :
    volterraQuadMatrix n * volterraQuadInv n = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ⟨iv, hiv⟩ ⟨jv, hjv⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj_next : jv + 1 < n
  · let j0 : Fin n := ⟨jv, hjv⟩
    let j1 : Fin n := ⟨jv + 1, hj_next⟩
    have hj_ne : j1 ≠ j0 := Fin.ne_of_val_ne (by dsimp [j1, j0]; omega)
    have hsum : (∑ m : Fin n, volterraQuadMatrix n ⟨iv, hiv⟩ m * volterraQuadInv n m j0) =
        volterraQuadMatrix n ⟨iv, hiv⟩ j0 * volterraQuadInv n j0 j0 +
          volterraQuadMatrix n ⟨iv, hiv⟩ j1 * volterraQuadInv n j1 j0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j1⟩)]
      suffices hzero : ∑ m ∈ (Finset.univ.erase j0).erase j1,
          volterraQuadMatrix n ⟨iv, hiv⟩ m * volterraQuadInv n m j0 = 0 by
        rw [hzero, add_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm1 : m ≠ j1 := (Finset.mem_erase.mp hm).1
      have hm0 : m ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      have hm0' : m ≠ ⟨jv, hjv⟩ := hm0
      have hstep : jv + 1 ≠ m.1 := fun h ↦ hm1 (Fin.ext h.symm)
      dsimp only [j0]
      simp [volterraQuadInv_apply_eq, hm0', hstep]
    rw [hsum]
    have hB0 : volterraQuadInv n j0 j0 = (n : ℝ) := by simp [volterraQuadInv_apply_eq]
    have hB1 : volterraQuadInv n j1 j0 = -(n : ℝ) := by
      simp [volterraQuadInv_apply_eq, j0, j1, hj_ne]
    rw [hB0, hB1, volterraQuadMatrix_apply_eq, volterraQuadMatrix_apply_eq]
    dsimp [j0, j1]
    by_cases hij1 : jv + 1 ≤ iv
    · have hij0 : jv ≤ iv := by omega
      have hne : (⟨iv, hiv⟩ : Fin n) ≠ ⟨jv, hjv⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hij0, hij1, ↓reduceIte, hne]
      ring
    · by_cases hij0 : jv = iv
      · subst hij0
        simp only [le_rfl, hij1, ↓reduceIte]
        field_simp [hn_ne]
        ring
      · have hnot0 : ¬ (jv ≤ iv) := by omega
        have hne : (⟨iv, hiv⟩ : Fin n) ≠ ⟨jv, hjv⟩ := Fin.ne_of_val_ne (Ne.symm hij0)
        simp [hnot0, hij1, hne]
  · let j0 : Fin n := ⟨jv, hjv⟩
    have hsum : (∑ m : Fin n, volterraQuadMatrix n ⟨iv, hiv⟩ m * volterraQuadInv n m j0) =
        volterraQuadMatrix n ⟨iv, hiv⟩ j0 * volterraQuadInv n j0 j0 := by
      refine Finset.sum_eq_single j0 (fun m _ hm ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hstep : j0.1 + 1 ≠ m.1 := by dsimp [j0]; omega
      simp [volterraQuadInv_apply_eq, hm, hstep]
    rw [hsum]
    have hB0 : volterraQuadInv n j0 j0 = (n : ℝ) := by simp [volterraQuadInv_apply_eq]
    rw [hB0, volterraQuadMatrix_apply_eq]
    dsimp [j0]
    by_cases hij : iv = jv
    · subst hij
      simp [hn_ne]
    · have hnotle : ¬ (jv ≤ iv) := by omega
      have hne : (⟨iv, hiv⟩ : Fin n) ≠ ⟨jv, hjv⟩ := Fin.ne_of_val_ne hij
      simp [hnotle, hne]

/-- Invertibility (`IsUnit`) of the Volterra quadrature matrix `volterraQuadMatrix n` for all
`1 ≤ n`. -/
theorem isUnit_volterraQuadMatrix {n : ℕ} (hn : 1 ≤ n) : IsUnit (volterraQuadMatrix n) :=
  ⟨⟨volterraQuadMatrix n, volterraQuadInv n,
    volterraQuadMatrix_mul_volterraQuadInv hn, volterraQuadInv_mul_volterraQuadMatrix hn⟩, rfl⟩

/-- Exact bidiagonal inverse `(volterraQuadMatrix n)⁻¹ = volterraQuadInv n` for `1 ≤ n`. -/
theorem inv_volterraQuadMatrix {n : ℕ} (hn : 1 ≤ n) :
    (volterraQuadMatrix n)⁻¹ = volterraQuadInv n :=
  Matrix.inv_eq_right_inv (volterraQuadMatrix_mul_volterraQuadInv hn)

/-- Second-order Dirichlet finite-difference matrix `L ∈ ℝ^{n × n}` with `-2` on the main
diagonal and `1` on the subdiagonal and superdiagonal. -/
@[expose]
def secondDiffMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.tridiag n (fun _ ↦ (-2 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))

/-- Definitional expansion of `secondDiffMatrix`. -/
theorem secondDiffMatrix_def (n : ℕ) :
    secondDiffMatrix n =
      Matrix.tridiag n (fun _ ↦ (-2 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := rfl

/-- Symmetry of `secondDiffMatrix n`. -/
theorem secondDiffMatrix_isSymm (n : ℕ) : (secondDiffMatrix n).IsSymm :=
  Matrix.isSymm_tridiag_self (fun _ ↦ (-2 : ℝ)) (fun _ ↦ (1 : ℝ))

/-- Discrete summation-by-parts identity for `-secondDiffMatrix n`:
`xᵀ (-L) x = x₀² + ∑_{k=0}^{n-2} (x_{k+1} - x_k)² + x_{n-1}²`. -/
theorem dotProduct_neg_secondDiffMatrix_mulVec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    dotProduct x ((-secondDiffMatrix n) *ᵥ x) =
      (x ⟨0, hn⟩) ^ 2 +
        (∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2) +
        (x ⟨n - 1, by omega⟩) ^ 2 := by
  rcases n with _ | m
  · omega
  · have hL : dotProduct x ((-secondDiffMatrix (m + 1)) *ᵥ x) =
        ∑ i : Fin (m + 1),
          (2 * (x i) ^ 2 -
            (if h : 0 < i.1 then x i * x ⟨i.1 - 1, by omega⟩ else 0) -
            (if h : i.1 + 1 < m + 1 then x i * x ⟨i.1 + 1, h⟩ else 0)) := by
      rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [secondDiffMatrix_def, Matrix.mulVec_tridiag_apply]
      set a := if h : 0 < i.1 then (1 : ℝ) * x ⟨i.1 - 1, by omega⟩ else 0
      set b := if h : i.1 + 1 < m + 1 then (1 : ℝ) * x ⟨i.1 + 1, h⟩ else 0
      have ha : (if h : 0 < i.1 then x i * x ⟨i.1 - 1, by omega⟩ else 0) = x i * a := by
        dsimp only [a]; split_ifs <;> ring
      have hb : (if h : i.1 + 1 < m + 1 then x i * x ⟨i.1 + 1, h⟩ else 0) = x i * b := by
        dsimp only [b]; split_ifs <;> ring
      rw [ha, hb]
      ring
    have hsub_sum :
        (∑ i : Fin (m + 1), if h : 0 < i.1 then x i * x ⟨i.1 - 1, by omega⟩ else 0) =
          ∑ k : Fin m, x k.succ * x k.castSucc := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_succ, Nat.succ_pos,
        Nat.add_sub_cancel, zero_add]
      rfl
    have hsup_sum :
        (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then x i * x ⟨i.1 + 1, h⟩ else 0) =
          ∑ k : Fin m, x k.castSucc * x k.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, add_lt_add_iff_right, Fin.isLt, ↓reduceDIte, Fin.val_last,
        lt_self_iff_false, add_zero]
      rfl
    have hsq_hi :
        (x ⟨0, hn⟩) ^ 2 + ∑ k : Fin m, (x k.succ) ^ 2 = ∑ i : Fin (m + 1), (x i) ^ 2 := by
      rw [Fin.sum_univ_succ]
      rfl
    have hsq_lo :
        (∑ k : Fin m, (x k.castSucc) ^ 2) + (x ⟨m, by omega⟩) ^ 2 =
          ∑ i : Fin (m + 1), (x i) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have htwo : (∑ i : Fin (m + 1), 2 * (x i) ^ 2) =
        (∑ i : Fin (m + 1), (x i) ^ 2) + ∑ i : Fin (m + 1), (x i) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcross :
        (∑ k : Fin m, 2 * x k.succ * x k.castSucc) =
          (∑ k : Fin m, x k.succ * x k.castSucc) + ∑ k : Fin m, x k.castSucc * x k.succ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs_eq :
        (∑ k : Fin (m + 1 - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2) =
          ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 := rfl
    have hlast_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel m 1)
    rw [hL, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsub_sum, hsup_sum, hrhs_eq, hlast_eq]
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linear_combination htwo - hsq_hi - hsq_lo + hcross

/-- Strict negative definiteness of `secondDiffMatrix n`, formulated as
`(-secondDiffMatrix n).PosDef`, for every dimension `n : ℕ`. -/
theorem neg_secondDiffMatrix_posDef (n : ℕ) : (-secondDiffMatrix n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg]
    exact congrArg Neg.neg (secondDiffMatrix_isSymm n)
  · have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hx (funext fun i ↦ Fin.elim0 i)
    simp only [star_trivial]
    rw [dotProduct_neg_secondDiffMatrix_mulVec hn x]
    by_contra hle
    push Not at hle
    have h0_nn : 0 ≤ (x ⟨0, hn⟩) ^ 2 := sq_nonneg _
    have hlast_nn : 0 ≤ (x ⟨n - 1, by omega⟩) ^ 2 := sq_nonneg _
    have hsum_nn : 0 ≤ ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h0_eq : x ⟨0, hn⟩ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hsum_eq : ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 = 0 := by
      linarith
    have hstep : ∀ k : Fin (n - 1), x ⟨k.1 + 1, by omega⟩ = x ⟨k.1, by omega⟩ := fun k ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq k
          (Finset.mem_univ k)))
    have hall : ∀ m : ℕ, (hm : m < n) → x ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero => intro _; exact h0_eq
      | succ k ih =>
          intro hk
          rw [hstep ⟨k, by omega⟩]
          exact ih (by omega)
    exact hx (funext fun i ↦ hall i.1 i.isLt)

/-- Invertibility (`IsUnit`) of `secondDiffMatrix n` for every dimension `n : ℕ`. -/
theorem isUnit_secondDiffMatrix (n : ℕ) : IsUnit (secondDiffMatrix n) :=
  neg_neg (secondDiffMatrix n) ▸ (neg_secondDiffMatrix_posDef n).isUnit.neg

/-- Gaussian error function `erf(x) = (2 / √π) ∫₀ˣ exp(-t²) dt`. -/
@[expose]
noncomputable def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-- Definitional expansion of `erf`. -/
theorem erf_def (x : ℝ) :
    erf x = (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := rfl

/-- Exact derivative `erf'(x) = (2 / √π) exp(-x²)`. -/
theorem hasDerivAt_erf (x : ℝ) :
    HasDerivAt erf ((2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)) x := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  have hint := (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hmul :
      HasDerivAt (fun y : ℝ ↦ (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2))
        ((2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)) x :=
    hint.const_mul (2 / Real.sqrt Real.pi)
  exact hmul

/-- Exact derivative of the numerical differentiation test profile `u(t) = 1 + erf(6t - 3)`:
`u'(t) = (12 / √π) exp(-(6t - 3)²)`. -/
theorem hasDerivAt_one_add_erf_six_sub_three (t : ℝ) :
    HasDerivAt (fun s ↦ 1 + erf (6 * s - 3))
      ((12 / Real.sqrt Real.pi) * Real.exp (-((6 * t - 3) ^ 2))) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 6 * s - 3) 6 t := by
    simpa using ((hasDerivAt_id t).const_mul 6).sub_const 3
  have hcomp := (hasDerivAt_erf (6 * t - 3)).comp t hinner
  have hderiv : (2 / Real.sqrt Real.pi) * Real.exp (-((6 * t - 3) ^ 2)) * 6 =
      (12 / Real.sqrt Real.pi) * Real.exp (-((6 * t - 3) ^ 2)) := by ring
  rw [hderiv] at hcomp
  exact hcomp.const_add 1

end NumericalDifferentiation

/-! ### 3. Sparse Fan-Beam Tomography (Section 6.2) -/

section SparseTomography

/-- Beer-Lambert exponential attenuation law along a ray of length `L ≥ 0`: if `I'(s) = -I(s) ρ(s)`
on `[0, L]` with `I(0) = I₀ > 0` and continuous attenuation density `ρ`, then
`I(s) = I₀ exp(-∫₀ˢ ρ(τ) dτ) > 0` for all `s ∈ [0, L]`. -/
theorem beerLambert_attenuation_pos {I ρ : ℝ → ℝ} {L I₀ : ℝ}
    (hL : 0 ≤ L) (hI₀ : 0 < I₀) (hI0 : I 0 = I₀)
    (hρ : ContinuousOn ρ (Icc 0 L))
    (hI : ∀ s ∈ Icc 0 L, HasDerivAt I (-I s * ρ s) s) :
    ∀ s ∈ Icc 0 L, I s = I₀ * Real.exp (-∫ τ in (0 : ℝ)..s, ρ τ) ∧ 0 < I s := by
  let F : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, ρ τ
  let Φ : ℝ → ℝ := fun s ↦ I s * Real.exp (F s)
  have hρ_int : IntegrableOn ρ (uIcc 0 L) volume := by
    rw [uIcc_of_le hL]
    exact hρ.integrableOn_Icc
  have hF_cont : ContinuousOn F (Icc 0 L) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval hρ_int
    rwa [uIcc_of_le hL] at hcont
  have hI_cont : ContinuousOn I (Icc 0 L) := by
    have hcont := HasDerivAt.continuousOn (uIcc_of_le hL ▸ hI)
    rwa [uIcc_of_le hL] at hcont
  have hΦ_cont : ContinuousOn Φ (Icc 0 L) :=
    hI_cont.mul (Real.continuous_exp.comp_continuousOn hF_cont)
  have hF_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt F (ρ x) x := by
    intro x hx
    have hx_sub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc le_rfl hx.2.le
    have hρ_x : ContinuousAt ρ x := hρ.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hρ_meas : StronglyMeasurableAtFilter ρ (𝓝 x) :=
      (hρ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    exact intervalIntegral.integral_hasDerivAt_right
      ((hρ.mono hx_sub).intervalIntegrable_of_Icc hx.1.le) hρ_meas hρ_x
  have hΦ_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt Φ 0 x := by
    intro x hx
    have hmul := (hI x (Ioo_subset_Icc_self hx)).mul (hF_deriv x hx).exp
    have hzero : (-I x * ρ x) * Real.exp (F x) + I x * (Real.exp (F x) * ρ x) = 0 := by ring
    rwa [hzero] at hmul
  intro s hs
  have hsub_s : Icc 0 s ⊆ Icc 0 L := Icc_subset_Icc le_rfl hs.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hΦ_cont.mono hsub_s) (fun x hx ↦ hΦ_deriv x (Ioo_subset_Ioo le_rfl hs.2 hx))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hΦ0 : Φ 0 = I₀ := by
    simp [Φ, F, hI0]
  have hΦs : I s * Real.exp (F s) = I₀ := by
    have : Φ s = Φ 0 := sub_eq_zero.mp hftc.symm
    rwa [hΦ0] at this
  have hIs : I s = I₀ * Real.exp (-F s) := by
    calc I s = (I s * Real.exp (F s)) * Real.exp (-F s) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = I₀ * Real.exp (-F s) := by rw [hΦs]
  exact ⟨hIs, hIs ▸ mul_pos hI₀ (Real.exp_pos _)⟩

/-- Logarithmic Beer-Lambert ray-integral relation `log(I(L) / I₀) = -∫₀ᴸ ρ(s) ds`. -/
theorem beerLambert_log_ratio {I ρ : ℝ → ℝ} {L I₀ : ℝ}
    (hL : 0 ≤ L) (hI₀ : 0 < I₀) (hI0 : I 0 = I₀)
    (hρ : ContinuousOn ρ (Icc 0 L))
    (hI : ∀ s ∈ Icc 0 L, HasDerivAt I (-I s * ρ s) s) :
    Real.log (I L / I₀) = -∫ s in (0 : ℝ)..L, ρ s := by
  have hIL := (beerLambert_attenuation_pos hL hI₀ hI0 hρ hI L ⟨hL, le_rfl⟩).1
  rw [hIL, mul_div_cancel_left₀ _ hI₀.ne', Real.log_exp]

/-- Interior first-order smoothness incidence matrix `L_mesh : Matrix E U ℝ` for a mesh with
vertex set `V`, interior vertex set `U ⊆ V`, boundary `Uᶜ`, and edge set `E` with endpoints
`endpoints : E → V × V`. Rows corresponding to interior-interior edges `(p, q)` take differences
`x q - x p`, rows corresponding to interior-boundary or boundary-interior edges take the interior
nodal value `x p` (Dirichlet zero boundary condition), and boundary-boundary rows vanish. -/
@[expose]
noncomputable def meshIncidenceMatrix {V E : Type*} (U : Set V)
    (endpoints : E → V × V) : Matrix E U ℝ := by
  classical
  exact Matrix.of fun e w ↦
    let p := (endpoints e).1
    let q := (endpoints e).2
    if hp : p ∈ U then
      if hq : q ∈ U then
        (if w = ⟨q, hq⟩ then 1 else 0) - (if w = ⟨p, hp⟩ then 1 else 0)
      else
        if w = ⟨p, hp⟩ then 1 else 0
    else
      if hq : q ∈ U then
        if w = ⟨q, hq⟩ then 1 else 0
      else
        0

/-- Definitional expansion of `meshIncidenceMatrix`. -/
theorem meshIncidenceMatrix_def {V E : Type*} (U : Set V) (endpoints : E → V × V) :
    meshIncidenceMatrix U endpoints = by
      classical
      exact Matrix.of fun e w ↦
        let p := (endpoints e).1
        let q := (endpoints e).2
        if hp : p ∈ U then
          if hq : q ∈ U then
            (if w = ⟨q, hq⟩ then 1 else 0) - (if w = ⟨p, hp⟩ then 1 else 0)
          else
            if w = ⟨p, hp⟩ then 1 else 0
        else
          if hq : q ∈ U then
            if w = ⟨q, hq⟩ then 1 else 0
          else
            0 := rfl

private lemma meshIncidenceMatrix_mulVec_interior {V E : Type*} (U : Set V) [Fintype U]
    (endpoints : E → V × V) (x : U → ℝ) (e : E)
    (hp : (endpoints e).1 ∈ U) (hq : (endpoints e).2 ∈ U) :
    (meshIncidenceMatrix U endpoints *ᵥ x) e =
      x ⟨(endpoints e).2, hq⟩ - x ⟨(endpoints e).1, hp⟩ := by
  classical
  rw [meshIncidenceMatrix_def, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, hp, hq, ↓reduceDIte, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma meshIncidenceMatrix_mulVec_interior_boundary {V E : Type*} (U : Set V) [Fintype U]
    (endpoints : E → V × V) (x : U → ℝ) (e : E)
    (hp : (endpoints e).1 ∈ U) (hq : (endpoints e).2 ∉ U) :
    (meshIncidenceMatrix U endpoints *ᵥ x) e = x ⟨(endpoints e).1, hp⟩ := by
  classical
  rw [meshIncidenceMatrix_def, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, hp, hq, ↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma meshIncidenceMatrix_mulVec_boundary_interior {V E : Type*} (U : Set V) [Fintype U]
    (endpoints : E → V × V) (x : U → ℝ) (e : E)
    (hp : (endpoints e).1 ∉ U) (hq : (endpoints e).2 ∈ U) :
    (meshIncidenceMatrix U endpoints *ᵥ x) e = x ⟨(endpoints e).2, hq⟩ := by
  classical
  rw [meshIncidenceMatrix_def, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, hp, hq, ↓reduceDIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Full column rank (`Function.Injective L_mesh.mulVec`) of the interior edge-incidence matrix
when every edge incident to `U` is represented in `endpoints` and every interior vertex in `U`
is connected in `G` to at least one boundary vertex in `Uᶜ`. -/
theorem meshIncidenceMatrix_mulVec_injective {V E : Type*} (G : SimpleGraph V)
    (U : Set V) [Fintype U] (endpoints : E → V × V)
    (hcover : ∀ u v : V, G.Adj u v → (u ∈ U ∨ v ∈ U) →
      ∃ e : E, endpoints e = (u, v) ∨ endpoints e = (v, u))
    (hconn : ∀ u ∈ U, ∃ b ∈ Uᶜ, G.Reachable u b) :
    Function.Injective (meshIncidenceMatrix U endpoints).mulVec := by
  change Function.Injective (meshIncidenceMatrix U endpoints).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hwalk : ∀ {a b : V}, G.Walk a b → b ∈ Uᶜ → ∀ ha : a ∈ U, x ⟨a, ha⟩ = 0 := by
    intro a b w hb
    induction w with
    | nil =>
        intro ha
        exact absurd ha hb
    | @cons a c b hadj w' ih =>
        intro ha
        obtain ⟨e, he⟩ := hcover a c hadj (Or.inl ha)
        have he0 : (meshIncidenceMatrix U endpoints *ᵥ x) e = 0 := congr_fun hx e
        by_cases hc : c ∈ U
        · have hxc : x ⟨c, hc⟩ = 0 := ih hb hc
          rcases he with hpq | hpq
          · have hp : (endpoints e).1 ∈ U := by rw [hpq]; exact ha
            have hq : (endpoints e).2 ∈ U := by rw [hpq]; exact hc
            have hrow := meshIncidenceMatrix_mulVec_interior U endpoints x e hp hq
            have h1 : (⟨(endpoints e).1, hp⟩ : U) = ⟨a, ha⟩ :=
              Subtype.ext (congrArg Prod.fst hpq)
            have h2 : (⟨(endpoints e).2, hq⟩ : U) = ⟨c, hc⟩ :=
              Subtype.ext (congrArg Prod.snd hpq)
            rw [he0, h1, h2, hxc, zero_sub] at hrow
            exact neg_eq_zero.mp hrow.symm
          · have hp : (endpoints e).1 ∈ U := by rw [hpq]; exact hc
            have hq : (endpoints e).2 ∈ U := by rw [hpq]; exact ha
            have hrow := meshIncidenceMatrix_mulVec_interior U endpoints x e hp hq
            have h1 : (⟨(endpoints e).1, hp⟩ : U) = ⟨c, hc⟩ :=
              Subtype.ext (congrArg Prod.fst hpq)
            have h2 : (⟨(endpoints e).2, hq⟩ : U) = ⟨a, ha⟩ :=
              Subtype.ext (congrArg Prod.snd hpq)
            rw [he0, h1, h2, hxc, sub_zero] at hrow
            exact hrow.symm
        · rcases he with hpq | hpq
          · have hp : (endpoints e).1 ∈ U := by rw [hpq]; exact ha
            have hq : (endpoints e).2 ∉ U := by rw [hpq]; exact hc
            have hrow := meshIncidenceMatrix_mulVec_interior_boundary U endpoints x e hp hq
            have h1 : (⟨(endpoints e).1, hp⟩ : U) = ⟨a, ha⟩ :=
              Subtype.ext (congrArg Prod.fst hpq)
            rw [he0, h1] at hrow
            exact hrow.symm
          · have hp : (endpoints e).1 ∉ U := by rw [hpq]; exact hc
            have hq : (endpoints e).2 ∈ U := by rw [hpq]; exact ha
            have hrow := meshIncidenceMatrix_mulVec_boundary_interior U endpoints x e hp hq
            have h2 : (⟨(endpoints e).2, hq⟩ : U) = ⟨a, ha⟩ :=
              Subtype.ext (congrArg Prod.snd hpq)
            rw [he0, h2] at hrow
            exact hrow.symm
  ext ⟨u, hu⟩
  obtain ⟨b, hb, ⟨w⟩⟩ := hconn u hu
  exact hwalk w hb hu

/-- Canonical type of oriented edges of `G` incident to the interior vertex set `U`. -/
abbrev OrientedIncidentEdge {V : Type*} (G : SimpleGraph V) (U : Set V) :=
  {e : V × V // G.Adj e.1 e.2 ∧ (e.1 ∈ U ∨ e.2 ∈ U)}

/-- Full column rank of the canonical interior edge-incidence matrix on
`OrientedIncidentEdge G U` whenever every interior vertex is reachable from the boundary. -/
theorem orientedIncidentEdge_mulVec_injective {V : Type*} (G : SimpleGraph V)
    (U : Set V) [Fintype U] (hconn : ∀ u ∈ U, ∃ b ∈ Uᶜ, G.Reachable u b) :
    Function.Injective
      (meshIncidenceMatrix U (Subtype.val : OrientedIncidentEdge G U → V × V)).mulVec :=
  meshIncidenceMatrix_mulVec_injective G U Subtype.val
    (fun u v hadj huv ↦ ⟨⟨(u, v), hadj, huv⟩, Or.inl rfl⟩) hconn

end SparseTomography

/-! ### 4. Compiled-Source Erratum Counterexample (Theorem 4.1) -/

section Theorem41Erratum

/-- Component-wise Phase II variance objective
`g(θ) = z² / (2 θ) + θ / ϑ - η log(θ / ϑ)` for `r = 1`. -/
@[expose]
noncomputable def iasComponentObj (z ϑ η θ : ℝ) : ℝ :=
  z ^ 2 / (2 * θ) + θ / ϑ - η * Real.log (θ / ϑ)

/-- Definitional expansion of `iasComponentObj`. -/
theorem iasComponentObj_def (z ϑ η θ : ℝ) :
    iasComponentObj z ϑ η θ = z ^ 2 / (2 * θ) + θ / ϑ - η * Real.log (θ / ϑ) := rfl

/-- Printed fixed-point map in Section 4 Theorem 4.1 (`2 z² / ϑ` under the radical). -/
@[expose]
noncomputable def theorem41PrintedMap (ϑ η z : ℝ) : ℝ :=
  ϑ * (η / 2 + Real.sqrt (η ^ 2 / 4 + 2 * z ^ 2 / ϑ))

/-- Definitional expansion of `theorem41PrintedMap`. -/
theorem theorem41PrintedMap_def (ϑ η z : ℝ) :
    theorem41PrintedMap ϑ η z = ϑ * (η / 2 + Real.sqrt (η ^ 2 / 4 + 2 * z ^ 2 / ϑ)) := rfl

/-- Exact Phase II fixed-point map (`z² / (2 ϑ)` under the radical). -/
@[expose]
noncomputable def phase2ExactMap (ϑ η z : ℝ) : ℝ :=
  ϑ * (η / 2 + Real.sqrt (η ^ 2 / 4 + z ^ 2 / (2 * ϑ)))

/-- Definitional expansion of `phase2ExactMap`. -/
theorem phase2ExactMap_def (ϑ η z : ℝ) :
    phase2ExactMap ϑ η z = ϑ * (η / 2 + Real.sqrt (η ^ 2 / 4 + z ^ 2 / (2 * ϑ))) := rfl

/-- At `ϑ = 1, η = 1, z = 1`, the printed Theorem 4.1 map evaluates to `2`. -/
theorem theorem41PrintedMap_unit_eval : theorem41PrintedMap 1 1 1 = 2 := by
  rw [theorem41PrintedMap_def]
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 / 4 + 2 * (1 : ℝ) ^ 2 / 1) = 3 / 2 := by
    rw [show (1 : ℝ) ^ 2 / 4 + 2 * (1 : ℝ) ^ 2 / 1 = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- At `ϑ = 1, η = 1, z = 1`, the exact Phase II map evaluates to `(1 + √3) / 2`. -/
theorem phase2ExactMap_unit_eval : phase2ExactMap 1 1 1 = (1 + Real.sqrt 3) / 2 := by
  rw [phase2ExactMap_def]
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 / 4 + (1 : ℝ) ^ 2 / (2 * 1)) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) ^ 2 / 4 + (1 : ℝ) ^ 2 / (2 * 1) = 3 * (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  rw [hsqrt]
  ring

/-- Evaluation `g(1) = 3 / 2` at `z = 1, ϑ = 1, η = 1`. -/
theorem iasComponentObj_unit_eval_one : iasComponentObj 1 1 1 1 = 3 / 2 := by
  rw [iasComponentObj_def]
  norm_num

/-- Evaluation `g(2) = 9 / 4 - log 2` at `z = 1, ϑ = 1, η = 1`. -/
theorem iasComponentObj_unit_eval_two : iasComponentObj 1 1 1 2 = 9 / 4 - Real.log 2 := by
  rw [iasComponentObj_def]
  norm_num

/-- **Erratum counterexample for Theorem 4.1**: at `n = 1, ϑ = 1, η = 1, z = 1`,
1. `g(phase2ExactMap 1 1 1) < g(1) = 3 / 2 < 9 / 4 - log 2 = g(theorem41PrintedMap 1 1 1)`, and
2. `theorem41PrintedMap 1 1 1 = 2` is not a minimizer of `iasComponentObj 1 1 1` on `(0, ∞)`. -/
theorem theorem41PrintedMap_not_isMinOn_counterexample :
    iasComponentObj 1 1 1 (phase2ExactMap 1 1 1) < iasComponentObj 1 1 1 1 ∧
      iasComponentObj 1 1 1 1 < iasComponentObj 1 1 1 (theorem41PrintedMap 1 1 1) ∧
      ¬ IsMinOn (iasComponentObj 1 1 1) (Set.Ioi 0) (theorem41PrintedMap 1 1 1) := by
  have hg1 : iasComponentObj 1 1 1 1 = 3 / 2 := iasComponentObj_unit_eval_one
  have hg2 : iasComponentObj 1 1 1 (theorem41PrintedMap 1 1 1) = 9 / 4 - Real.log 2 := by
    rw [theorem41PrintedMap_unit_eval, iasComponentObj_unit_eval_two]
  have h1_lt_2 : iasComponentObj 1 1 1 1 < iasComponentObj 1 1 1 (theorem41PrintedMap 1 1 1) := by
    rw [hg1, hg2]
    linarith [Real.log_two_lt_d9]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 7 / 4 := by
    nlinarith
  have hsqrt3_gt : 5 / 3 < Real.sqrt 3 := by
    nlinarith
  have hθ_gt : (4 / 3 : ℝ) < (1 + Real.sqrt 3) / 2 := by linarith
  have hexp_quarter : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    by_contra hle
    push Not at hle
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hle 4]
  have hlog_quarter : (1 / 4 : ℝ) < Real.log (4 / 3) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_quarter
  have hlog_lt : (1 / 4 : ℝ) < Real.log ((1 + Real.sqrt 3) / 2) :=
    hlog_quarter.trans (Real.log_lt_log (by norm_num) hθ_gt)
  have hθ_ne : (1 + Real.sqrt 3) / 2 ≠ 0 := by linarith
  have hphase2_eval :
      iasComponentObj 1 1 1 (phase2ExactMap 1 1 1) =
        Real.sqrt 3 - Real.log ((1 + Real.sqrt 3) / 2) := by
    rw [phase2ExactMap_unit_eval, iasComponentObj_def]
    simp only [one_pow, div_one, one_mul]
    have hinv : 1 / (2 * ((1 + Real.sqrt 3) / 2)) + (1 + Real.sqrt 3) / 2 = Real.sqrt 3 := by
      field_simp [hθ_ne]
      linarith [hsqrt3_sq]
    linarith
  have hphase2_lt_1 :
      iasComponentObj 1 1 1 (phase2ExactMap 1 1 1) < iasComponentObj 1 1 1 1 := by
    rw [hphase2_eval, hg1]
    linarith
  refine ⟨hphase2_lt_1, h1_lt_2, fun hmin ↦ ?_⟩
  have hle := isMinOn_iff.mp hmin 1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
  linarith

end Theorem41Erratum

/-! ### 5. Section 5.2 Golub–Kahan–Lanczos Residual Formula Counterexample -/

section Section52ResidualCounterexample

/-- **Counterexample to the printed Section 5.2 Golub–Kahan–Lanczos residual formula
(`Napoli_2024_Article_4.tex`, lines 630–633)**: at `A = !![1, 1; 0, 1]`, `b = ![10, 0]`, `ℓ = 1`,
the Galerkin solution `z = ![10 / 3]` satisfies `(C_1 C_1ᵀ + 1) *ᵥ z = ‖b‖₂ e_1` and has exact
residual norm `‖b - (A Aᵀ + 1) *ᵥ (V_1 *ᵥ z)‖₂ = 10 / 3`, which differs from `σ_1 = 10`,
`σ_2 = 1 / √2`, and `γ_1 = σ_2 ρ_1 = 1`. -/
theorem gkl_residual_norm_printed_counterexample :
    ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (z : Fin 1 → ℝ),
      A = !![1, 1; 0, 1] → b = ![10, 0] → z = ![10 / 3] →
      (gklBidiag A b 1 * (gklBidiag A b 1)ᵀ + 1) *ᵥ z =
        Real.sqrt (Matrix.vecL2NormSq b) • Pi.single (0 : Fin 1) 1 ∧
      Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b 1 *ᵥ z))) =
        (10 / 3 : ℝ) ∧
      gklSigma A b 0 = 10 ∧
      gklSigma A b 1 = 1 / Real.sqrt 2 ∧
      gklSigma A b 1 * gklRho A b 0 = 1 ∧
      Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b 1 *ᵥ z))) ≠
        gklSigma A b 0 ∧
      Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b 1 *ᵥ z))) ≠
        gklSigma A b 1 ∧
      Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b 1 *ᵥ z))) ≠
        gklSigma A b 1 * gklRho A b 0 := by
  intro _ _ _ rfl rfl rfl
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let b : Fin 2 → ℝ := ![10, 0]
  let z : Fin 1 → ℝ := ![10 / 3]
  change (gklBidiag A b 1 * (gklBidiag A b 1)ᵀ + 1) *ᵥ z =
      Real.sqrt (Matrix.vecL2NormSq b) • Pi.single (0 : Fin 1) 1 ∧
    Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b 1 *ᵥ z))) = (10 / 3 : ℝ) ∧
    gklSigma A b 0 = 10 ∧ gklSigma A b 1 = 1 / Real.sqrt 2 ∧ gklSigma A b 1 * gklRho A b 0 = 1 ∧
    Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b 1 *ᵥ z))) ≠ gklSigma A b 0 ∧
    Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b 1 *ᵥ z))) ≠ gklSigma A b 1 ∧
    Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b 1 *ᵥ z))) ≠
      gklSigma A b 1 * gklRho A b 0
  have hbNormSq : Matrix.vecL2NormSq b = 100 := by
    simp [b, Matrix.vecL2NormSq_def, Fin.sum_univ_two]; norm_num
  have hbNorm : Real.sqrt (Matrix.vecL2NormSq b) = 10 := by
    rw [hbNormSq, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ0 : gklSigma A b 0 = 10 := by
    rw [gklSigma_def, gklState_zero]; exact hbNorm
  have hv0 : gklV A b 0 = ![1, 0] := by
    rw [gklV_def, gklState_zero]; dsimp only; rw [hbNorm]
    ext i; fin_cases i <;> norm_num [b]
  have hAv0 : Aᵀ *ᵥ gklV A b 0 = ![1, 1] := by
    rw [hv0]; ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAuNormSq : Matrix.vecL2NormSq (Aᵀ *ᵥ gklV A b 0) = 2 := by
    rw [hAv0, Matrix.vecL2NormSq_def, Fin.sum_univ_two]; norm_num
  have hρ0 : gklRho A b 0 = Real.sqrt 2 := by
    rw [gklRho_def, gklState_zero]; dsimp only
    change Real.sqrt (Matrix.vecL2NormSq (Aᵀ *ᵥ gklV A b 0)) = Real.sqrt 2
    rw [hAuNormSq]
  have hu0 : gklU A b 0 = (Real.sqrt 2)⁻¹ • ![1, 1] := by
    rw [gklU_def, gklState_zero]; dsimp only
    change (if gklRho A b 0 = 0 then 0 else (gklRho A b 0)⁻¹ • (Aᵀ *ᵥ gklV A b 0)) = _
    rw [hρ0, hAv0, ite_eq_right_iff.mpr fun h ↦ absurd h (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hvTilde1 : A *ᵥ gklU A b 0 - gklRho A b 0 • gklV A b 0 = ![0, (Real.sqrt 2)⁻¹] := by
    rw [hu0, hρ0, hv0]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i
    · simp [A]; field_simp; linarith
    · simp [A]
  have hσ1 : gklSigma A b 1 = 1 / Real.sqrt 2 := by
    rw [gklSigma_def, gklState_succ, gklStep_def]; dsimp only
    change Real.sqrt (Matrix.vecL2NormSq (A *ᵥ gklU A b 0 - gklRho A b 0 • gklV A b 0)) = _
    rw [hvTilde1, Matrix.vecL2NormSq_def, Fin.sum_univ_two]
    simp [Real.sqrt_inv, one_div]
  have hγ1 : gklSigma A b 1 * gklRho A b 0 = 1 := by
    rw [hσ1, hρ0, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hz : (gklBidiag A b 1 * (gklBidiag A b 1)ᵀ + 1) *ᵥ z =
      Real.sqrt (Matrix.vecL2NormSq b) • Pi.single (0 : Fin 1) 1 := by
    ext i; fin_cases i
    simp [gklBidiag_def, hρ0, hbNorm, Matrix.mulVec, dotProduct, Matrix.mul_apply, z]
    norm_num
  have hres : Real.sqrt (Matrix.vecL2NormSq (b - (A * Aᵀ + 1) *ᵥ (gklBasisV A b 1 *ᵥ z))) =
      10 / 3 := by
    rw [gkl_residual_norm_eq A b Nat.one_pos hz]
    simp only [Nat.sub_self]
    rw [hγ1, one_mul]
    simp [z]; norm_num
  have hne1 : (10 / 3 : ℝ) ≠ 1 / Real.sqrt 2 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  refine ⟨hz, hres, hσ0, hσ1, hγ1, ?_, ?_, ?_⟩
  · rw [hres, hσ0]; norm_num
  · rw [hres, hσ1]; exact hne1
  · rw [hres, hγ1]; norm_num

end Section52ResidualCounterexample

end Papers.arxiv_2404_05956

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rudikov, Vladimir Fanaskov,
   Ekaterina Muravleva, Yuri M. Laevsky, Ivan Oseledets, "Neural operators meet conjugate
   gradients: The FCG-NO method for efficient PDE solving", arXiv:2402.05598,
   https://arxiv.org/abs/2402.05598. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.LinearAlgebra.Matrix.Spark
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Complex.Exponential

/-!
# Spectral Neural Operators and 2D Trigonometric Polynomial Spaces

Formalizes the Spectral Neural Operator (SNO) architectures and dataset function spaces from
`main_parts/preconditioner.tex` (§2.4.2), `main_parts/experiments.tex` (§3.2), and
`main_parts/architecture_NO.tex` (Appendix A) of `arXiv:2402.05598`, under standard Lean axioms.

## Main declarations

* **Section 1 (1D $N$-node Gauss--Jacobi SNO & GeLU, §2.4.2)**: `snoSynthesis`, `snoGramDiag`,
  `snoAnalysis`, `snoIntegralKernel`, `legendre_two_sno_quadrature_witness`, `gelu`,
  `gelu_eq_mul_gaussianReal_cdf`, `snoPointwiseAffine`, `snoChannelKernel`, `snoLayer`,
  `snoForward`, `snoFourLayerForward`, `continuous_snoForward`, `continuous_snoFourLayerForward`,
  and `snoFourLayerForward_identity_kernel_witness`.
* **Section 2 (2D Fourier-basis SNO, Appendix A)**: `dftTruncAnalysis`, `dftTruncSynthesis`,
  `dftTruncAnalysis_mul_dftTruncSynthesis`, `dftTruncSynthesis_mul_dftTruncAnalysis_of_eq`,
  `fourier2DAnalysis`, `fourier2DSynthesis`, `fourier2DAnalysis_mul_fourier2DSynthesis`,
  `fourier2DSnoIntegralKernel`, `fourier2DSnoIntegralKernel_one_full`,
  `fourier2DSnoIntegralKernel_const`, `fourier2DSnoPointwiseAffine`,
  `fourier2DSnoChannelKernel`, `fourier2DSnoLayer`, `fourier2DSnoForward`,
  `fourier2DSnoFourLayerForward`, `continuous_fourier2DSnoPointwiseAffine`,
  `continuous_fourier2DSnoLayer`, `continuous_fourier2DSnoForward`,
  `continuous_fourier2DSnoFourLayerForward`, `fourier2DSnoFourLayerForward_const_identity_kernel`,
  and `fourier2DSnoFourLayerForward_resolution_witness`.
* **Section 3 (Deterministic 2D trigonometric spaces, §3.2)**: `trigPoly2DComplex`, `trigPoly2D`,
  `trigPoly2DSpace`, `mem_trigPoly2DSpace_iff`, `poissonCoeff`, `diffusionCoeff`,
  `abs_trigPoly2D_le_sum`, `sub_sum_le_trigPoly2D_add_ten`, `diffusionCoeff_pos_of_sum_lt_ten`,
  and `poisson_diffusion_trig_witness`. Here `trigPoly2DSpace` formalizes the deterministic space
  `P(N₁, N₂, α)` realized as real parts of `g(x)`; the random coefficient law
  `Re(c) ~ N(0, I)` in `eq:random_trig_2D` (`eq:poisson`, `eq:diffusion`) is outside scope.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05598

open Finset Polynomial
open scoped Matrix Kronecker

/-! ### 1. 1D Gauss--Jacobi SNO, GeLU, and 4-Layer Block -/

section GaussJacobiSNO

/-- 1D $N$-node Gauss--Jacobi synthesis matrix `S_{ij} = P_j^{(\alpha,\beta)}(x_i)`
(Section 2.4.2). -/
noncomputable def snoSynthesis (α β : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Polynomial.gaussJacobiEvalMatrix α β N

/-- Definitional expansion of `snoSynthesis`. -/
theorem snoSynthesis_def (α β : ℝ) (N : ℕ) :
    snoSynthesis α β N = Polynomial.gaussJacobiEvalMatrix α β N := by
  rfl

/-- Entrywise formula for `snoSynthesis`. -/
@[simp]
theorem snoSynthesis_apply (α β : ℝ) (N : ℕ) (i k : Fin N) :
    snoSynthesis α β N i k =
      (Polynomial.jacobiPoly ℝ α β k).eval (Polynomial.jacobiZero α β N i) := by
  rw [snoSynthesis_def, Polynomial.gaussJacobiEvalMatrix_apply]

/-- Diagonal Gram matrix of 1D Gauss--Jacobi quadrature inner products
`D_{kk} = ∑_j w_j P_k(x_j)^2`. -/
noncomputable def snoGramDiag (α β : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun k : Fin N ↦
    ∑ j : Fin N, Polynomial.gaussJacobiWeight α β N j *
      ((Polynomial.jacobiPoly ℝ α β k).eval (Polynomial.jacobiZero α β N j)) ^ 2

/-- Definitional expansion of `snoGramDiag`. -/
theorem snoGramDiag_def (α β : ℝ) (N : ℕ) :
    snoGramDiag α β N = Matrix.diagonal fun k : Fin N ↦
      ∑ j : Fin N, Polynomial.gaussJacobiWeight α β N j *
        ((Polynomial.jacobiPoly ℝ α β k).eval (Polynomial.jacobiZero α β N j)) ^ 2 := by
  rfl

/-- 1D Gauss--Jacobi SNO analysis matrix `A = D⁻¹ Sᵀ diag(w)`. -/
noncomputable def snoAnalysis (α β : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (snoGramDiag α β N)⁻¹ * (snoSynthesis α β N)ᵀ *
    Matrix.diagonal (Polynomial.gaussJacobiWeight α β N)

/-- Definitional expansion of `snoAnalysis`. -/
theorem snoAnalysis_def (α β : ℝ) (N : ℕ) :
    snoAnalysis α β N = (snoGramDiag α β N)⁻¹ * (snoSynthesis α β N)ᵀ *
      Matrix.diagonal (Polynomial.gaussJacobiWeight α β N) := by
  rfl

/-- By Gauss--Jacobi quadrature exactness, `snoGramDiag α β N` equals
`Matrix.diagonal (Polynomial.jacobiNormSq α β ·)` for all `-1 < α` and `-1 < β`. -/
theorem snoGramDiag_eq_diagonal_jacobiNormSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ) :
    snoGramDiag α β N = Matrix.diagonal fun k : Fin N ↦ Polynomial.jacobiNormSq α β k := by
  rw [snoGramDiag_def]
  congr 1
  ext k
  have hq := Polynomial.sum_gaussJacobiWeight_mul_jacobiPoly_mul hα hβ k.isLt k.isLt
  simp only [↓reduceIte] at hq
  rw [← hq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact identification `snoAnalysis α β N = Polynomial.gaussJacobiModalMatrix α β N`
for `-1 < α` and `-1 < β`. -/
theorem snoAnalysis_eq_gaussJacobiModalMatrix {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ) :
    snoAnalysis α β N = Polynomial.gaussJacobiModalMatrix α β N := by
  have hgram : snoGramDiag α β N =
      Matrix.diagonal fun k : Fin N ↦ Polynomial.jacobiNormSq α β k :=
    snoGramDiag_eq_diagonal_jacobiNormSq hα hβ N
  have hinv : (snoGramDiag α β N)⁻¹ =
      Matrix.diagonal fun k : Fin N ↦ (Polynomial.jacobiNormSq α β k)⁻¹ := by
    rw [hgram]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have hdiag : (fun k : Fin N ↦
        Polynomial.jacobiNormSq α β k * (Polynomial.jacobiNormSq α β k)⁻¹) = fun _ ↦ 1 := by
      ext k
      exact mul_inv_cancel₀ (Polynomial.jacobiNormSq_pos hα hβ k).ne'
    rw [hdiag, Matrix.diagonal_one]
  rw [snoAnalysis_def, hinv]
  ext k j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    snoSynthesis_apply, Polynomial.gaussJacobiModalMatrix_apply]
  ring

/-- Left inverse identity `snoAnalysis α β N * snoSynthesis α β N = 1`. -/
theorem snoAnalysis_mul_snoSynthesis {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ) :
    snoAnalysis α β N * snoSynthesis α β N = 1 := by
  rw [snoAnalysis_eq_gaussJacobiModalMatrix hα hβ N, snoSynthesis_def]
  exact Polynomial.gaussJacobiModalMatrix_mul_evalMatrix hα hβ N

/-- Right inverse identity `snoSynthesis α β N * snoAnalysis α β N = 1`. -/
theorem snoSynthesis_mul_snoAnalysis {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ) :
    snoSynthesis α β N * snoAnalysis α β N = 1 := by
  rw [snoAnalysis_eq_gaussJacobiModalMatrix hα hβ N, snoSynthesis_def]
  exact Polynomial.gaussJacobiEvalMatrix_mul_modalMatrix hα hβ N

/-- 1D $N$-node Gauss--Jacobi SNO linear integral kernel `(S * L * A) *ᵥ u`. -/
noncomputable def snoIntegralKernel (α β : ℝ) (N : ℕ)
    (L : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  (snoSynthesis α β N * L * snoAnalysis α β N) *ᵥ u

/-- Definitional expansion of `snoIntegralKernel`. -/
theorem snoIntegralKernel_def (α β : ℝ) (N : ℕ)
    (L : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    snoIntegralKernel α β N L u = (snoSynthesis α β N * L * snoAnalysis α β N) *ᵥ u := by
  rfl

/-- Exact modal action of `snoIntegralKernel` on synthesized states `S *ᵥ c`. -/
theorem snoIntegralKernel_snoSynthesis {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ)
    (L : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) :
    snoIntegralKernel α β N L (snoSynthesis α β N *ᵥ c) = snoSynthesis α β N *ᵥ (L *ᵥ c) := by
  rw [snoIntegralKernel_def, Matrix.mulVec_mulVec, Matrix.mul_assoc (snoSynthesis α β N * L),
    snoAnalysis_mul_snoSynthesis hα hβ N, Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- With `L = 1`, `snoIntegralKernel` reduces to the identity operator. -/
theorem snoIntegralKernel_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ)
    (u : Fin N → ℝ) :
    snoIntegralKernel α β N 1 u = u := by
  rw [snoIntegralKernel_def, Matrix.mul_one, snoSynthesis_mul_snoAnalysis hα hβ N,
    Matrix.one_mulVec]

/-- Concrete 1D Legendre `(α = 0, β = 0, N = 2)` witness verifying exact Gauss--Legendre Gram
diagonal `diag(2, 2/3)`, inverse identities, and diagonal modal kernel action. -/
theorem legendre_two_sno_quadrature_witness (c : Fin 2 → ℝ) :
    snoGramDiag 0 0 2 = Matrix.diagonal ![2, 2 / 3] ∧
      snoAnalysis 0 0 2 * snoSynthesis 0 0 2 = 1 ∧
      snoSynthesis 0 0 2 * snoAnalysis 0 0 2 = 1 ∧
      snoIntegralKernel 0 0 2 (Matrix.diagonal ![3, 5]) (snoSynthesis 0 0 2 *ᵥ c) =
        snoSynthesis 0 0 2 *ᵥ (Matrix.diagonal ![3, 5] *ᵥ c) ∧
      snoIntegralKernel 0 0 2 1 c = c := by
  have hgram : snoGramDiag 0 0 2 = Matrix.diagonal ![2, 2 / 3] := by
    rw [snoGramDiag_eq_diagonal_jacobiNormSq (by norm_num) (by norm_num) 2]
    congr 1
    ext k
    fin_cases k
    · simpa using Polynomial.jacobiNormSq_zero_zero 0
    · simpa using Polynomial.jacobiNormSq_zero_zero 1 |>.trans (by norm_num)
  exact ⟨hgram, snoAnalysis_mul_snoSynthesis (by norm_num) (by norm_num) 2,
    snoSynthesis_mul_snoAnalysis (by norm_num) (by norm_num) 2,
    snoIntegralKernel_snoSynthesis (by norm_num) (by norm_num) 2 (Matrix.diagonal ![3, 5]) c,
    snoIntegralKernel_one (by norm_num) (by norm_num) 2 c⟩

/-- Exact Gaussian Error Linear Unit `gelu x = x * (1 + erf (x / √2)) / 2`. -/
noncomputable def gelu (x : ℝ) : ℝ :=
  x * ((1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2)

/-- Definitional expansion of `gelu`. -/
theorem gelu_def (x : ℝ) :
    gelu x = x * ((1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2) := by
  rfl

/-- Identification `gelu x = x * cdf (gaussianReal 0 1) x` via the standard Gaussian CDF. -/
theorem gelu_eq_mul_gaussianReal_cdf (x : ℝ) :
    gelu x = x * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  rw [gelu_def, TauCeti.Probability.cdf_gaussianReal_zero_one]

/-- `gelu 0 = 0`. -/
@[simp]
theorem gelu_zero : gelu 0 = 0 := by
  simp [gelu_def]

/-- Strict positivity of `gelu x` for `0 < x`. -/
theorem gelu_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < gelu x := by
  rw [gelu_eq_mul_gaussianReal_cdf]
  exact mul_pos hx (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)

/-- Nonnegativity of `gelu x` for `0 ≤ x`. -/
theorem gelu_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gelu x := by
  rw [gelu_eq_mul_gaussianReal_cdf]
  exact mul_nonneg hx (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).le

/-- Strict negativity of `gelu x` for `x < 0`. -/
theorem gelu_neg_of_neg {x : ℝ} (hx : x < 0) : gelu x < 0 := by
  rw [gelu_eq_mul_gaussianReal_cdf]
  exact mul_neg_of_neg_of_pos hx (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)

/-- Continuity of `gelu`. -/
theorem continuous_gelu : Continuous gelu := by
  have hfun : gelu = fun x ↦ x * ((1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2) := by
    ext x
    exact gelu_def x
  rw [hfun]
  exact continuous_id.mul (((continuous_const.add
    (TauCeti.Real.continuous_erf.comp (continuous_id.div_const _))).div_const 2))

/-- Pointwise channel-mixing affine layer acting at each 1D quadrature node. -/
def snoPointwiseAffine {N C_in C_out : ℕ}
    (W : Matrix (Fin C_out) (Fin C_in) ℝ) (b : Fin C_out → ℝ)
    (u : Fin C_in → Fin N → ℝ) : Fin C_out → Fin N → ℝ :=
  fun c j ↦ (∑ c' : Fin C_in, W c c' * u c' j) + b c

/-- Definitional expansion of `snoPointwiseAffine`. -/
theorem snoPointwiseAffine_def {N C_in C_out : ℕ}
    (W : Matrix (Fin C_out) (Fin C_in) ℝ) (b : Fin C_out → ℝ)
    (u : Fin C_in → Fin N → ℝ) :
    snoPointwiseAffine W b u = fun c j ↦ (∑ c' : Fin C_in, W c c' * u c' j) + b c := by
  rfl

/-- Multi-channel 1D Gauss--Jacobi SNO integral kernel operator applying modal matrices
`K c c'` across channels. -/
noncomputable def snoChannelKernel (α β : ℝ) {N C : ℕ}
    (K : Fin C → Fin C → Matrix (Fin N) (Fin N) ℝ)
    (u : Fin C → Fin N → ℝ) : Fin C → Fin N → ℝ :=
  fun c ↦ ∑ c' : Fin C, snoIntegralKernel α β N (K c c') (u c')

/-- Definitional expansion of `snoChannelKernel`. -/
theorem snoChannelKernel_def (α β : ℝ) {N C : ℕ}
    (K : Fin C → Fin C → Matrix (Fin N) (Fin N) ℝ)
    (u : Fin C → Fin N → ℝ) :
    snoChannelKernel α β K u =
      fun c ↦ ∑ c' : Fin C, snoIntegralKernel α β N (K c c') (u c') := by
  rfl

/-- Single 1D $N$-node Gauss--Jacobi quadrature SNO layer `u ↦ gelu (W u + K u + b)` on `C`
channels, modeling the polynomial integral kernel of Section 2.4.2 (distinct from Appendix A's
2D Fourier-basis SNO). -/
noncomputable def snoLayer (α β : ℝ) {N C : ℕ}
    (W : Matrix (Fin C) (Fin C) ℝ)
    (K : Fin C → Fin C → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin C → ℝ) (u : Fin C → Fin N → ℝ) : Fin C → Fin N → ℝ :=
  fun c j ↦ gelu ((∑ c' : Fin C, W c c' * u c' j) + snoChannelKernel α β K u c j + b c)

/-- Definitional expansion of `snoLayer`. -/
theorem snoLayer_def (α β : ℝ) {N C : ℕ}
    (W : Matrix (Fin C) (Fin C) ℝ)
    (K : Fin C → Fin C → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin C → ℝ) (u : Fin C → Fin N → ℝ) :
    snoLayer α β W K b u = fun c j ↦
      gelu ((∑ c' : Fin C, W c c' * u c' j) + snoChannelKernel α β K u c j + b c) := by
  rfl

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] {k : ℕ}
    (f : Fin k → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin k, f i x) := by
  induction k with
  | zero =>
    simp only [Fin.sum_univ_zero]
    exact continuous_const
  | succ k ih =>
    simp only [Fin.sum_univ_succ]
    exact (hf 0).add (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)

/-- Continuity of `snoPointwiseAffine` with respect to its input state `u`. -/
theorem continuous_snoPointwiseAffine {N C_in C_out : ℕ}
    (W : Matrix (Fin C_out) (Fin C_in) ℝ) (b : Fin C_out → ℝ) :
    Continuous (snoPointwiseAffine W b : (Fin C_in → Fin N → ℝ) → (Fin C_out → Fin N → ℝ)) := by
  have hfun : (snoPointwiseAffine W b :
      (Fin C_in → Fin N → ℝ) → (Fin C_out → Fin N → ℝ)) =
      fun u c j ↦ (∑ c' : Fin C_in, W c c' * u c' j) + b c := by
    ext u c j
    exact congrFun (congrFun (snoPointwiseAffine_def W b u) c) j
  rw [hfun]
  refine continuous_pi fun c ↦ continuous_pi fun j ↦ ?_
  exact (continuous_sum_fin _ fun c' ↦
    continuous_const.mul ((continuous_apply j).comp (continuous_apply c'))).add continuous_const

/-- Continuity of a single 1D Gauss--Jacobi SNO layer `snoLayer` with respect to its input
state `u`. -/
theorem continuous_snoLayer (α β : ℝ) {N C : ℕ}
    (W : Matrix (Fin C) (Fin C) ℝ)
    (K : Fin C → Fin C → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin C → ℝ) :
    Continuous (snoLayer α β W K b : (Fin C → Fin N → ℝ) → (Fin C → Fin N → ℝ)) := by
  have hfun : (snoLayer α β W K b : (Fin C → Fin N → ℝ) → (Fin C → Fin N → ℝ)) =
      fun u c j ↦
        gelu ((∑ c' : Fin C, W c c' * u c' j) + snoChannelKernel α β K u c j + b c) := by
    ext u c j
    exact congrFun (congrFun (snoLayer_def α β W K b u) c) j
  rw [hfun]
  refine continuous_pi fun c ↦ continuous_pi fun j ↦ ?_
  have hlin1 : Continuous (fun u : Fin C → Fin N → ℝ ↦ ∑ c' : Fin C, W c c' * u c' j) :=
    continuous_sum_fin _ fun c' ↦
      continuous_const.mul ((continuous_apply j).comp (continuous_apply c'))
  have hker : Continuous (fun u : Fin C → Fin N → ℝ ↦ snoChannelKernel α β K u c j) := by
    simp only [snoChannelKernel_def, Finset.sum_apply, snoIntegralKernel_def, Matrix.mulVec,
      dotProduct]
    refine continuous_sum_fin _ fun c' ↦ continuous_sum_fin _ fun i ↦ ?_
    exact continuous_const.mul ((continuous_apply i).comp (continuous_apply c'))
  exact continuous_gelu.comp ((hlin1.add hker).add continuous_const)

/-- General `L`-layer encoder-processor-decoder 1D $N$-node Gauss--Jacobi quadrature SNO
forward block, modeling Section 2.4.2's polynomial integral kernel (distinct from Appendix A's
2D Fourier-basis SNO). -/
noncomputable def snoForward (α β : ℝ) (N C_in C_hid C_out L : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin L → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin L → Fin C_hid → Fin C_hid → Matrix (Fin N) (Fin N) ℝ)
    (b_proc : Fin L → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ)
    (u : Fin C_in → Fin N → ℝ) : Fin C_out → Fin N → ℝ :=
  let h₀ := snoPointwiseAffine W_enc b_enc u
  let hL := Fin.foldl L
    (fun h ℓ ↦ snoLayer α β (W_proc ℓ) (K_proc ℓ) (b_proc ℓ) h) h₀
  snoPointwiseAffine W_dec b_dec hL

/-- Definitional expansion of `snoForward`. -/
theorem snoForward_def (α β : ℝ) (N C_in C_hid C_out L : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin L → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin L → Fin C_hid → Fin C_hid → Matrix (Fin N) (Fin N) ℝ)
    (b_proc : Fin L → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ)
    (u : Fin C_in → Fin N → ℝ) :
    snoForward α β N C_in C_hid C_out L W_enc b_enc W_proc K_proc b_proc W_dec b_dec u =
      snoPointwiseAffine W_dec b_dec
        (Fin.foldl L (fun h ℓ ↦ snoLayer α β (W_proc ℓ) (K_proc ℓ) (b_proc ℓ) h)
          (snoPointwiseAffine W_enc b_enc u)) := by
  rfl

private lemma continuous_foldl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    ∀ (L : ℕ) (F : Fin L → Y → Y), (∀ ℓ, Continuous (F ℓ)) →
      ∀ (g : X → Y), Continuous g →
      Continuous (fun x ↦ Fin.foldl L (fun acc ℓ ↦ F ℓ acc) (g x)) := by
  intro L
  induction L with
  | zero =>
    intro F _ g hg
    simpa using hg
  | succ L ih =>
    intro F hF g hg
    have hfun : (fun x ↦ Fin.foldl (L + 1) (fun acc ℓ ↦ F ℓ acc) (g x)) =
        fun x ↦ F (Fin.last L) (Fin.foldl L (fun acc ℓ ↦ F ℓ.castSucc acc) (g x)) := by
      ext x
      exact Fin.foldl_succ_last _ _
    rw [hfun]
    exact (hF (Fin.last L)).comp (ih (fun ℓ ↦ F ℓ.castSucc) (fun ℓ ↦ hF ℓ.castSucc) g hg)

/-- Continuity of the 1D Gauss--Jacobi SNO block `snoForward` with respect to its input `u`. -/
theorem continuous_snoForward (α β : ℝ) (N C_in C_hid C_out L : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin L → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin L → Fin C_hid → Fin C_hid → Matrix (Fin N) (Fin N) ℝ)
    (b_proc : Fin L → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ) :
    Continuous (snoForward α β N C_in C_hid C_out L W_enc b_enc W_proc K_proc b_proc W_dec
      b_dec) := by
  have hfun : snoForward α β N C_in C_hid C_out L W_enc b_enc W_proc K_proc b_proc W_dec b_dec =
      fun u ↦ snoPointwiseAffine W_dec b_dec
        (Fin.foldl L (fun h ℓ ↦ snoLayer α β (W_proc ℓ) (K_proc ℓ) (b_proc ℓ) h)
          (snoPointwiseAffine W_enc b_enc u)) := by
    ext u c j
    exact congrFun (congrFun
      (snoForward_def α β N C_in C_hid C_out L W_enc b_enc W_proc K_proc b_proc W_dec b_dec u)
      c) j
  rw [hfun]
  refine (continuous_snoPointwiseAffine W_dec b_dec).comp ?_
  exact continuous_foldl L (fun ℓ h ↦ snoLayer α β (W_proc ℓ) (K_proc ℓ) (b_proc ℓ) h)
    (fun ℓ ↦ continuous_snoLayer α β (W_proc ℓ) (K_proc ℓ) (b_proc ℓ))
    (snoPointwiseAffine W_enc b_enc) (continuous_snoPointwiseAffine W_enc b_enc)

/-- 4-layer 1D $N = 20$ Gauss--Jacobi quadrature SNO forward block, modeling Section 2.4.2's
polynomial integral kernel on 1D quadrature nodes (see `fourier2DSnoFourLayerForward` in Section 2
for Appendix A's 2D Fourier-basis SNO). -/
noncomputable def snoFourLayerForward (α β : ℝ) (C_in C_hid C_out : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin 4 → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin 4 → Fin C_hid → Fin C_hid → Matrix (Fin 20) (Fin 20) ℝ)
    (b_proc : Fin 4 → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ)
    (u : Fin C_in → Fin 20 → ℝ) : Fin C_out → Fin 20 → ℝ :=
  snoForward α β 20 C_in C_hid C_out 4 W_enc b_enc W_proc K_proc b_proc W_dec b_dec u

/-- Definitional expansion of `snoFourLayerForward`. -/
theorem snoFourLayerForward_def (α β : ℝ) (C_in C_hid C_out : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin 4 → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin 4 → Fin C_hid → Fin C_hid → Matrix (Fin 20) (Fin 20) ℝ)
    (b_proc : Fin 4 → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ)
    (u : Fin C_in → Fin 20 → ℝ) :
    snoFourLayerForward α β C_in C_hid C_out W_enc b_enc W_proc K_proc b_proc W_dec b_dec u =
      snoForward α β 20 C_in C_hid C_out 4 W_enc b_enc W_proc K_proc b_proc W_dec b_dec u := by
  rfl

/-- Continuity of the 4-layer 1D $N = 20$ Gauss--Jacobi SNO block `snoFourLayerForward`. -/
theorem continuous_snoFourLayerForward (α β : ℝ) (C_in C_hid C_out : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin 4 → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin 4 → Fin C_hid → Fin C_hid → Matrix (Fin 20) (Fin 20) ℝ)
    (b_proc : Fin 4 → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ) :
    Continuous (snoFourLayerForward α β C_in C_hid C_out W_enc b_enc W_proc K_proc b_proc W_dec
      b_dec) := by
  have hfun :
      snoFourLayerForward α β C_in C_hid C_out W_enc b_enc W_proc K_proc b_proc W_dec b_dec =
      snoForward α β 20 C_in C_hid C_out 4 W_enc b_enc W_proc K_proc b_proc W_dec b_dec := by
    ext u c j
    exact congrFun (congrFun
      (snoFourLayerForward_def α β C_in C_hid C_out W_enc b_enc W_proc K_proc b_proc
        W_dec b_dec u)
      c) j
  rw [hfun]
  exact continuous_snoForward α β 20 C_in C_hid C_out 4 W_enc b_enc W_proc K_proc b_proc W_dec
    b_dec

private lemma foldl_preserves_nonneg {X : Type*} {C : ℕ} :
    ∀ (L : ℕ) (F : Fin L → (Fin C → X → ℝ) → (Fin C → X → ℝ)),
      (∀ ℓ h, (∀ c x, 0 ≤ h c x) → ∀ c x, 0 ≤ F ℓ h c x) →
      ∀ h₀, (∀ c x, 0 ≤ h₀ c x) →
      ∀ c x, 0 ≤ (Fin.foldl L (fun acc ℓ ↦ F ℓ acc) h₀) c x := by
  intro L
  induction L with
  | zero =>
    intro F _ h₀ hh₀ c x
    simpa using hh₀ c x
  | succ L ih =>
    intro F hF h₀ hh₀ c x
    rw [Fin.foldl_succ_last]
    refine hF (Fin.last L) _ (fun c' x' ↦ ?_) c x
    exact ih (fun ℓ acc ↦ F ℓ.castSucc acc) (fun ℓ h hh ↦ hF ℓ.castSucc h hh) h₀ hh₀ c' x'

private lemma foldl_preserves_zero {X : Type*} {C : ℕ} :
    ∀ (L : ℕ) (F : Fin L → (Fin C → X → ℝ) → (Fin C → X → ℝ)),
      (∀ ℓ, F ℓ 0 = 0) →
      Fin.foldl L (fun acc ℓ ↦ F ℓ acc) 0 = 0 := by
  intro L
  induction L with
  | zero =>
    intro F _
    simp
  | succ L ih =>
    intro F hF
    rw [Fin.foldl_succ_last, ih (fun ℓ acc ↦ F ℓ.castSucc acc) (fun ℓ ↦ hF ℓ.castSucc),
      hF (Fin.last L)]

/-- Concrete 1D $N = 20$, `32`-channel 4-layer Legendre Gauss--Jacobi SNO witness: with identity
channel-diagonal modal kernels, `snoLayer` acts nodewise by `gelu`, and the 4-layer block
preserves nonnegativity on nonnegative inputs while vanishing at `0`. -/
theorem snoFourLayerForward_identity_kernel_witness
    (W_enc : Matrix (Fin 32) (Fin 1) ℝ) (W_dec : Matrix (Fin 1) (Fin 32) ℝ)
    (hW_enc : ∀ c j, 0 ≤ W_enc c j) (hW_dec : ∀ c j, 0 ≤ W_dec c j)
    (u : Fin 1 → Fin 20 → ℝ) (hu : ∀ c j, 0 ≤ u c j) :
    let K_id : Fin 4 → Fin 32 → Fin 32 → Matrix (Fin 20) (Fin 20) ℝ :=
      fun _ c c' ↦ if c = c' then 1 else 0
    let out := snoFourLayerForward 0 0 1 32 1 W_enc 0 (fun _ ↦ 0) K_id (fun _ ↦ 0) W_dec 0 u
    (∀ c j, 0 ≤ out c j) ∧
      snoFourLayerForward 0 0 1 32 1 W_enc 0 (fun _ ↦ 0) K_id (fun _ ↦ 0) W_dec 0 0 = 0 := by
  intro K_id out
  have hlayer_id : ∀ (ℓ : Fin 4) (h : Fin 32 → Fin 20 → ℝ),
      snoLayer 0 0 (0 : Matrix (Fin 32) (Fin 32) ℝ) (K_id ℓ) 0 h =
        fun c j ↦ gelu (h c j) := by
    intro ℓ h
    ext c j
    simp only [snoLayer_def, Matrix.zero_apply, zero_mul, sum_const_zero, zero_add, add_zero,
      Pi.zero_apply, snoChannelKernel_def, Finset.sum_apply, K_id]
    have hsum : ∑ c' : Fin 32, snoIntegralKernel 0 0 20 (if c = c' then 1 else 0) (h c') j =
        h c j := by
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte]
        exact congrFun (snoIntegralKernel_one (by norm_num) (by norm_num) 20 (h c)) j
      · intro c' _ hcc'
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hcc')]
        simp [snoIntegralKernel_def]
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    rw [hsum]
  have hlift_nonneg : ∀ c j, 0 ≤ snoPointwiseAffine W_enc (0 : Fin 32 → ℝ) u c j := fun c j ↦ by
    simp only [snoPointwiseAffine_def, Pi.zero_apply, add_zero]
    exact Finset.sum_nonneg fun c' _ ↦ mul_nonneg (hW_enc c c') (hu c' j)
  refine ⟨fun c j ↦ ?_, ?_⟩
  · simp only [out, snoFourLayerForward_def, snoForward_def]
    rw [snoPointwiseAffine_def]
    simp only [Pi.zero_apply, add_zero]
    refine Finset.sum_nonneg fun c' _ ↦ mul_nonneg (hW_dec c c') ?_
    refine foldl_preserves_nonneg 4
      (fun ℓ h ↦ snoLayer 0 0 (0 : Matrix (Fin 32) (Fin 32) ℝ) (K_id ℓ) 0 h)
      (fun ℓ h hh c'' j'' ↦ ?_) (snoPointwiseAffine W_enc 0 u) hlift_nonneg c' j
    rw [hlayer_id ℓ h]
    exact gelu_nonneg_of_nonneg (hh c'' j'')
  · have henc0 : snoPointwiseAffine W_enc (0 : Fin 32 → ℝ) (0 : Fin 1 → Fin 20 → ℝ) = 0 := by
      ext c j
      simp [snoPointwiseAffine_def]
    have hfold0 : Fin.foldl 4
        (fun acc (ℓ : Fin 4) ↦ snoLayer 0 0 (0 : Matrix (Fin 32) (Fin 32) ℝ) (K_id ℓ) 0 acc)
        0 = 0 := by
      refine foldl_preserves_zero 4
        (fun ℓ acc ↦ snoLayer 0 0 (0 : Matrix (Fin 32) (Fin 32) ℝ) (K_id ℓ) 0 acc)
        fun ℓ ↦ ?_
      rw [hlayer_id ℓ 0]
      ext c j
      simp
    simp only [snoFourLayerForward_def, snoForward_def, henc0, hfold0]
    ext c j
    simp [snoPointwiseAffine_def]

end GaussJacobiSNO

/-! ### 2. 2D Fourier-Basis Spectral Neural Operator (Appendix A) -/

section Fourier2DSNO

/-- Truncated 1D DFT analysis matrix retaining the lowest `K ≤ G` Fourier modes on a `G`-point
grid, built from canonical `Matrix.dftMatrix G`. -/
noncomputable def dftTruncAnalysis (G K : ℕ) (hKG : K ≤ G) : Matrix (Fin K) (Fin G) ℂ :=
  Matrix.of fun k g ↦ Matrix.dftMatrix G (Fin.castLE hKG k) g

/-- Definitional expansion of `dftTruncAnalysis`. -/
theorem dftTruncAnalysis_def (G K : ℕ) (hKG : K ≤ G) :
    dftTruncAnalysis G K hKG =
      Matrix.of fun k g ↦ Matrix.dftMatrix G (Fin.castLE hKG k) g := by
  rfl

/-- Entrywise formula for `dftTruncAnalysis`. -/
@[simp]
theorem dftTruncAnalysis_apply (G K : ℕ) (hKG : K ≤ G) (k : Fin K) (g : Fin G) :
    dftTruncAnalysis G K hKG k g = Matrix.dftMatrix G (Fin.castLE hKG k) g := by
  rfl

/-- Without truncation (`K = G`), `dftTruncAnalysis G G le_rfl` coincides with
`Matrix.dftMatrix G`. -/
theorem dftTruncAnalysis_eq_dftMatrix (G : ℕ) :
    dftTruncAnalysis G G le_rfl = Matrix.dftMatrix G := by
  ext k g
  rfl

/-- Truncated 1D DFT synthesis matrix `(dftTruncAnalysis G K hKG)ᴴ`. -/
noncomputable def dftTruncSynthesis (G K : ℕ) (hKG : K ≤ G) : Matrix (Fin G) (Fin K) ℂ :=
  (dftTruncAnalysis G K hKG)ᴴ

/-- Definitional expansion of `dftTruncSynthesis`. -/
theorem dftTruncSynthesis_def (G K : ℕ) (hKG : K ≤ G) :
    dftTruncSynthesis G K hKG = (dftTruncAnalysis G K hKG)ᴴ := by
  rfl

/-- Entrywise formula for `dftTruncSynthesis`. -/
@[simp]
theorem dftTruncSynthesis_apply (G K : ℕ) (hKG : K ≤ G) (g : Fin G) (k : Fin K) :
    dftTruncSynthesis G K hKG g k = star (Matrix.dftMatrix G (Fin.castLE hKG k) g) := by
  rfl

/-- Right-inverse identity `dftTruncAnalysis G K hKG * dftTruncSynthesis G K hKG = 1` for any
nonzero spatial grid size `G` and retained mode count `K ≤ G`. -/
theorem dftTruncAnalysis_mul_dftTruncSynthesis (G K : ℕ) [NeZero G] (hKG : K ≤ G) :
    dftTruncAnalysis G K hKG * dftTruncSynthesis G K hKG = 1 := by
  have hunit : Matrix.dftMatrix G * (Matrix.dftMatrix G)ᴴ = 1 :=
    mul_eq_one_comm.mp (Matrix.dftMatrix_conjTranspose_mul_self G)
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow :
      (∑ g : Fin G, dftTruncAnalysis G K hKG k₁ g * dftTruncSynthesis G K hKG g k₂) =
        (Matrix.dftMatrix G * (Matrix.dftMatrix G)ᴴ)
          (Fin.castLE hKG k₁) (Fin.castLE hKG k₂) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [dftTruncAnalysis_apply, dftTruncSynthesis_apply, Matrix.conjTranspose_apply]
  rw [hrow, hunit, Matrix.one_apply]
  simp [Fin.ext_iff]

/-- Full-mode inverse identity `dftTruncSynthesis G G le_rfl * dftTruncAnalysis G G le_rfl = 1`
for any nonzero spatial grid size `G`. -/
theorem dftTruncSynthesis_mul_dftTruncAnalysis_of_eq (G : ℕ) [NeZero G] :
    dftTruncSynthesis G G le_rfl * dftTruncAnalysis G G le_rfl = 1 := by
  rw [dftTruncSynthesis_def, dftTruncAnalysis_eq_dftMatrix]
  exact Matrix.dftMatrix_conjTranspose_mul_self G

/-- 2D truncated DFT analysis matrix `dftTruncAnalysis G₁ K₁ h₁ ⊗ₖ dftTruncAnalysis G₂ K₂ h₂`
mapping `(G₁ × G₂)` spatial grid values to `(K₁ × K₂)` retained Fourier modes (Appendix A). -/
noncomputable def fourier2DAnalysis (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂) :
    Matrix (Fin K₁ × Fin K₂) (Fin G₁ × Fin G₂) ℂ :=
  dftTruncAnalysis G₁ K₁ h₁ ⊗ₖ dftTruncAnalysis G₂ K₂ h₂

/-- Definitional expansion of `fourier2DAnalysis`. -/
theorem fourier2DAnalysis_def (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂) :
    fourier2DAnalysis G₁ G₂ K₁ K₂ h₁ h₂ =
      dftTruncAnalysis G₁ K₁ h₁ ⊗ₖ dftTruncAnalysis G₂ K₂ h₂ := by
  rfl

/-- 2D truncated DFT synthesis matrix `(fourier2DAnalysis G₁ G₂ K₁ K₂ h₁ h₂)ᴴ`. -/
noncomputable def fourier2DSynthesis (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂) :
    Matrix (Fin G₁ × Fin G₂) (Fin K₁ × Fin K₂) ℂ :=
  (fourier2DAnalysis G₁ G₂ K₁ K₂ h₁ h₂)ᴴ

/-- Definitional expansion of `fourier2DSynthesis`. -/
theorem fourier2DSynthesis_def (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂) :
    fourier2DSynthesis G₁ G₂ K₁ K₂ h₁ h₂ = (fourier2DAnalysis G₁ G₂ K₁ K₂ h₁ h₂)ᴴ := by
  rfl

/-- Kronecker decomposition of `fourier2DSynthesis`. -/
theorem fourier2DSynthesis_eq_kronecker (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂) :
    fourier2DSynthesis G₁ G₂ K₁ K₂ h₁ h₂ =
      dftTruncSynthesis G₁ K₁ h₁ ⊗ₖ dftTruncSynthesis G₂ K₂ h₂ := by
  rw [fourier2DSynthesis_def, fourier2DAnalysis_def, Matrix.conjTranspose_kronecker,
    dftTruncSynthesis_def, dftTruncSynthesis_def]

/-- Right-inverse identity `fourier2DAnalysis * fourier2DSynthesis = 1` for nonzero grid sizes
`G₁, G₂` and retained mode counts `K₁ ≤ G₁`, `K₂ ≤ G₂`. -/
theorem fourier2DAnalysis_mul_fourier2DSynthesis (G₁ G₂ K₁ K₂ : ℕ)
    [NeZero G₁] [NeZero G₂] (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂) :
    fourier2DAnalysis G₁ G₂ K₁ K₂ h₁ h₂ * fourier2DSynthesis G₁ G₂ K₁ K₂ h₁ h₂ = 1 := by
  rw [fourier2DAnalysis_def, fourier2DSynthesis_eq_kronecker, ← Matrix.mul_kronecker_mul,
    dftTruncAnalysis_mul_dftTruncSynthesis G₁ K₁ h₁,
    dftTruncAnalysis_mul_dftTruncSynthesis G₂ K₂ h₂, Matrix.one_kronecker_one]

/-- Full-mode inverse identity `fourier2DSynthesis * fourier2DAnalysis = 1` when `K₁ = G₁` and
`K₂ = G₂` for nonzero grid sizes `G₁, G₂`. -/
theorem fourier2DSynthesis_mul_fourier2DAnalysis_of_eq (G₁ G₂ : ℕ) [NeZero G₁] [NeZero G₂] :
    fourier2DSynthesis G₁ G₂ G₁ G₂ le_rfl le_rfl *
      fourier2DAnalysis G₁ G₂ G₁ G₂ le_rfl le_rfl = 1 := by
  rw [fourier2DAnalysis_def, fourier2DSynthesis_eq_kronecker, ← Matrix.mul_kronecker_mul,
    dftTruncSynthesis_mul_dftTruncAnalysis_of_eq G₁,
    dftTruncSynthesis_mul_dftTruncAnalysis_of_eq G₂, Matrix.one_kronecker_one]

/-- Linear 2D Fourier-basis SNO integral kernel
`u ↦ Re((S_{G₁,G₂,K₁,K₂} * L * A_{G₁,G₂,K₁,K₂}) *ᵥ u)` acting on real-valued `(G₁ × G₂)`
spatial fields with modal operator `L : Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ`,
decoupling spatial grid resolution `(G₁, G₂)` from retained Fourier modes `(K₁, K₂)`
(Appendix A). -/
noncomputable def fourier2DSnoIntegralKernel (G₁ G₂ K₁ K₂ : ℕ)
    (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    (L : Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (u : Fin G₁ × Fin G₂ → ℝ) : Fin G₁ × Fin G₂ → ℝ :=
  fun x ↦ (((fourier2DSynthesis G₁ G₂ K₁ K₂ h₁ h₂ * L *
    fourier2DAnalysis G₁ G₂ K₁ K₂ h₁ h₂) *ᵥ (fun y ↦ (u y : ℂ))) x).re

/-- Definitional expansion of `fourier2DSnoIntegralKernel`. -/
theorem fourier2DSnoIntegralKernel_def (G₁ G₂ K₁ K₂ : ℕ)
    (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    (L : Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (u : Fin G₁ × Fin G₂ → ℝ) :
    fourier2DSnoIntegralKernel G₁ G₂ K₁ K₂ h₁ h₂ L u =
      fun x ↦ (((fourier2DSynthesis G₁ G₂ K₁ K₂ h₁ h₂ * L *
        fourier2DAnalysis G₁ G₂ K₁ K₂ h₁ h₂) *ᵥ (fun y ↦ (u y : ℂ))) x).re := by
  rfl

/-- At `u = 0`, `fourier2DSnoIntegralKernel` vanishes. -/
@[simp]
theorem fourier2DSnoIntegralKernel_zero_input (G₁ G₂ K₁ K₂ : ℕ)
    (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    (L : Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ) :
    fourier2DSnoIntegralKernel G₁ G₂ K₁ K₂ h₁ h₂ L 0 = 0 := by
  ext x
  rw [fourier2DSnoIntegralKernel_def]
  simp only [Pi.zero_apply, Complex.ofReal_zero]
  rw [show (fun _ : Fin G₁ × Fin G₂ ↦ (0 : ℂ)) = 0 from rfl, Matrix.mulVec_zero,
    Pi.zero_apply, Complex.zero_re]

/-- With zero modal kernel `L = 0`, `fourier2DSnoIntegralKernel` vanishes. -/
@[simp]
theorem fourier2DSnoIntegralKernel_zero_kernel (G₁ G₂ K₁ K₂ : ℕ)
    (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    (u : Fin G₁ × Fin G₂ → ℝ) :
    fourier2DSnoIntegralKernel G₁ G₂ K₁ K₂ h₁ h₂ 0 u = 0 := by
  ext x
  simp [fourier2DSnoIntegralKernel_def]

/-- When all modes are retained (`K₁ = G₁`, `K₂ = G₂`) and `L = 1`, `fourier2DSnoIntegralKernel`
reduces to the identity operator on `(G₁ × G₂)` grids. -/
theorem fourier2DSnoIntegralKernel_one_full (G₁ G₂ : ℕ) [NeZero G₁] [NeZero G₂]
    (u : Fin G₁ × Fin G₂ → ℝ) :
    fourier2DSnoIntegralKernel G₁ G₂ G₁ G₂ le_rfl le_rfl 1 u = u := by
  ext x
  rw [fourier2DSnoIntegralKernel_def, Matrix.mul_one,
    fourier2DSynthesis_mul_fourier2DAnalysis_of_eq G₁ G₂, Matrix.one_mulVec]
  exact Complex.ofReal_re (u x)

/-- Since the `(0, 0)` DFT basis vector is constant `(√(G₁ G₂))⁻¹`, any truncated 2D Fourier
integral kernel with `0 < K₁ ≤ G₁`, `0 < K₂ ≤ G₂`, and `L = 1` reproduces constant fields
`fun _ ↦ c` exactly. -/
theorem fourier2DSnoIntegralKernel_const (G₁ G₂ K₁ K₂ : ℕ)
    [NeZero G₁] [NeZero G₂] [NeZero K₁] [NeZero K₂]
    (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂) (c : ℝ) :
    fourier2DSnoIntegralKernel G₁ G₂ K₁ K₂ h₁ h₂ 1 (fun _ ↦ c) = fun _ ↦ c := by
  let e₀ : Fin K₁ × Fin K₂ := (⟨0, NeZero.pos K₁⟩, ⟨0, NeZero.pos K₂⟩)
  let s : ℂ := (c : ℂ) * (Real.sqrt G₁ : ℂ) * (Real.sqrt G₂ : ℂ)
  have hcol : ∀ x : Fin G₁ × Fin G₂,
      (fourier2DSynthesis G₁ G₂ K₁ K₂ h₁ h₂ *ᵥ Pi.single e₀ (1 : ℂ)) x =
        (Real.sqrt G₁ : ℂ)⁻¹ * (Real.sqrt G₂ : ℂ)⁻¹ := by
    intro ⟨x₁, x₂⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply, fourier2DSynthesis_eq_kronecker,
      Matrix.kronecker_apply, dftTruncSynthesis_apply, dftTruncSynthesis_apply]
    simp [Matrix.dftMatrix_apply]
  have hconst_eq : (fun _ : Fin G₁ × Fin G₂ ↦ (c : ℂ)) =
      s • (fourier2DSynthesis G₁ G₂ K₁ K₂ h₁ h₂ *ᵥ Pi.single e₀ (1 : ℂ)) := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, hcol x]
    have hs1 : (Real.sqrt G₁ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos G₁)))
    have hs2 : (Real.sqrt G₂ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos G₂)))
    dsimp only [s]
    field_simp [hs1, hs2]
  have hAS :
      fourier2DAnalysis G₁ G₂ K₁ K₂ h₁ h₂ *ᵥ (fun _ : Fin G₁ × Fin G₂ ↦ (c : ℂ)) =
        s • Pi.single e₀ (1 : ℂ) := by
    rw [hconst_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      fourier2DAnalysis_mul_fourier2DSynthesis G₁ G₂ K₁ K₂ h₁ h₂, Matrix.one_mulVec]
  ext x
  rw [fourier2DSnoIntegralKernel_def, Matrix.mul_one]
  dsimp only
  rw [← Matrix.mulVec_mulVec, hAS, Matrix.mulVec_smul, ← hconst_eq]
  exact Complex.ofReal_re c

/-- Pointwise channel-mixing affine layer acting at each `(G₁ × G₂)` spatial grid point. -/
def fourier2DSnoPointwiseAffine {G₁ G₂ C_in C_out : ℕ}
    (W : Matrix (Fin C_out) (Fin C_in) ℝ) (b : Fin C_out → ℝ)
    (u : Fin C_in → Fin G₁ × Fin G₂ → ℝ) : Fin C_out → Fin G₁ × Fin G₂ → ℝ :=
  fun c x ↦ (∑ c' : Fin C_in, W c c' * u c' x) + b c

/-- Definitional expansion of `fourier2DSnoPointwiseAffine`. -/
theorem fourier2DSnoPointwiseAffine_def {G₁ G₂ C_in C_out : ℕ}
    (W : Matrix (Fin C_out) (Fin C_in) ℝ) (b : Fin C_out → ℝ)
    (u : Fin C_in → Fin G₁ × Fin G₂ → ℝ) :
    fourier2DSnoPointwiseAffine W b u =
      fun c x ↦ (∑ c' : Fin C_in, W c c' * u c' x) + b c := by
  rfl

/-- Multi-channel 2D Fourier-basis SNO integral kernel operator applying modal tensors
`K c c'` across channels on a `(G₁ × G₂)` spatial grid with `(K₁ × K₂)` retained modes. -/
noncomputable def fourier2DSnoChannelKernel (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    {C : ℕ} (K : Fin C → Fin C → Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (u : Fin C → Fin G₁ × Fin G₂ → ℝ) : Fin C → Fin G₁ × Fin G₂ → ℝ :=
  fun c ↦ ∑ c' : Fin C, fourier2DSnoIntegralKernel G₁ G₂ K₁ K₂ h₁ h₂ (K c c') (u c')

/-- Definitional expansion of `fourier2DSnoChannelKernel`. -/
theorem fourier2DSnoChannelKernel_def (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    {C : ℕ} (K : Fin C → Fin C → Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (u : Fin C → Fin G₁ × Fin G₂ → ℝ) :
    fourier2DSnoChannelKernel G₁ G₂ K₁ K₂ h₁ h₂ K u =
      fun c ↦ ∑ c' : Fin C, fourier2DSnoIntegralKernel G₁ G₂ K₁ K₂ h₁ h₂ (K c c') (u c') := by
  rfl

/-- Single 2D Fourier-basis SNO layer `u ↦ gelu (W u + K u + b)` on a `(G₁ × G₂)` spatial grid
with `K₁ ≤ G₁`, `K₂ ≤ G₂` retained Fourier modes and `C` channels (Appendix A). -/
noncomputable def fourier2DSnoLayer (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    {C : ℕ} (W : Matrix (Fin C) (Fin C) ℝ)
    (K : Fin C → Fin C → Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (b : Fin C → ℝ) (u : Fin C → Fin G₁ × Fin G₂ → ℝ) : Fin C → Fin G₁ × Fin G₂ → ℝ :=
  fun c x ↦ gelu
    ((∑ c' : Fin C, W c c' * u c' x) +
      fourier2DSnoChannelKernel G₁ G₂ K₁ K₂ h₁ h₂ K u c x + b c)

/-- Definitional expansion of `fourier2DSnoLayer`. -/
theorem fourier2DSnoLayer_def (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    {C : ℕ} (W : Matrix (Fin C) (Fin C) ℝ)
    (K : Fin C → Fin C → Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (b : Fin C → ℝ) (u : Fin C → Fin G₁ × Fin G₂ → ℝ) :
    fourier2DSnoLayer G₁ G₂ K₁ K₂ h₁ h₂ W K b u = fun c x ↦ gelu
      ((∑ c' : Fin C, W c c' * u c' x) +
        fourier2DSnoChannelKernel G₁ G₂ K₁ K₂ h₁ h₂ K u c x + b c) := by
  rfl

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_complex {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `fourier2DSnoPointwiseAffine` with respect to its 2D input field `u`. -/
theorem continuous_fourier2DSnoPointwiseAffine {G₁ G₂ C_in C_out : ℕ}
    (W : Matrix (Fin C_out) (Fin C_in) ℝ) (b : Fin C_out → ℝ) :
    Continuous (fourier2DSnoPointwiseAffine W b :
      (Fin C_in → Fin G₁ × Fin G₂ → ℝ) → (Fin C_out → Fin G₁ × Fin G₂ → ℝ)) := by
  have hfun : (fourier2DSnoPointwiseAffine W b :
      (Fin C_in → Fin G₁ × Fin G₂ → ℝ) → (Fin C_out → Fin G₁ × Fin G₂ → ℝ)) =
      fun u c x ↦ (∑ c' : Fin C_in, W c c' * u c' x) + b c := by
    ext u c x
    exact congrFun (congrFun (fourier2DSnoPointwiseAffine_def W b u) c) x
  rw [hfun]
  refine continuous_pi fun c ↦ continuous_pi fun x ↦ ?_
  exact (continuous_sum_fin _ fun c' ↦
    continuous_const.mul ((continuous_apply x).comp (continuous_apply c'))).add continuous_const

/-- Continuity of a single 2D Fourier-basis SNO layer `fourier2DSnoLayer` with respect to its
input field `u`. -/
theorem continuous_fourier2DSnoLayer (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    {C : ℕ} (W : Matrix (Fin C) (Fin C) ℝ)
    (K : Fin C → Fin C → Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (b : Fin C → ℝ) :
    Continuous (fourier2DSnoLayer G₁ G₂ K₁ K₂ h₁ h₂ W K b :
      (Fin C → Fin G₁ × Fin G₂ → ℝ) → (Fin C → Fin G₁ × Fin G₂ → ℝ)) := by
  have hfun : (fourier2DSnoLayer G₁ G₂ K₁ K₂ h₁ h₂ W K b :
      (Fin C → Fin G₁ × Fin G₂ → ℝ) → (Fin C → Fin G₁ × Fin G₂ → ℝ)) =
      fun u c x ↦ gelu
        ((∑ c' : Fin C, W c c' * u c' x) +
          fourier2DSnoChannelKernel G₁ G₂ K₁ K₂ h₁ h₂ K u c x + b c) := by
    ext u c x
    exact congrFun (congrFun (fourier2DSnoLayer_def G₁ G₂ K₁ K₂ h₁ h₂ W K b u) c) x
  rw [hfun]
  refine continuous_pi fun c ↦ continuous_pi fun x ↦ ?_
  have hlin : Continuous
      (fun u : Fin C → Fin G₁ × Fin G₂ → ℝ ↦ ∑ c' : Fin C, W c c' * u c' x) :=
    continuous_sum_fin _ fun c' ↦
      continuous_const.mul ((continuous_apply x).comp (continuous_apply c'))
  have hker : Continuous
      (fun u : Fin C → Fin G₁ × Fin G₂ → ℝ ↦
        fourier2DSnoChannelKernel G₁ G₂ K₁ K₂ h₁ h₂ K u c x) := by
    simp only [fourier2DSnoChannelKernel_def, Finset.sum_apply, fourier2DSnoIntegralKernel_def,
      Matrix.mulVec, dotProduct]
    refine continuous_finset_sum_real Finset.univ _ fun c' _ ↦ Complex.continuous_re.comp ?_
    refine continuous_finset_sum_complex Finset.univ _ fun y _ ↦ ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_apply y).comp (continuous_apply c')))
  exact continuous_gelu.comp ((hlin.add hker).add continuous_const)

/-- General `L`-layer encoder-processor-decoder 2D Fourier-basis SNO forward map on a `(G₁ × G₂)`
spatial grid with retained modes `(K₁, K₂)` (`K₁ ≤ G₁`, `K₂ ≤ G₂`), decoupling parameter tensors
from spatial grid resolution (Appendix A, `architecture_NO.tex`). -/
noncomputable def fourier2DSnoForward (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    (C_in C_hid C_out L : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin L → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin L → Fin C_hid → Fin C_hid → Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (b_proc : Fin L → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ)
    (u : Fin C_in → Fin G₁ × Fin G₂ → ℝ) : Fin C_out → Fin G₁ × Fin G₂ → ℝ :=
  let h₀ := fourier2DSnoPointwiseAffine W_enc b_enc u
  let hL := Fin.foldl L
    (fun h ℓ ↦ fourier2DSnoLayer G₁ G₂ K₁ K₂ h₁ h₂ (W_proc ℓ) (K_proc ℓ) (b_proc ℓ) h) h₀
  fourier2DSnoPointwiseAffine W_dec b_dec hL

/-- Definitional expansion of `fourier2DSnoForward`. -/
theorem fourier2DSnoForward_def (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    (C_in C_hid C_out L : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin L → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin L → Fin C_hid → Fin C_hid → Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (b_proc : Fin L → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ)
    (u : Fin C_in → Fin G₁ × Fin G₂ → ℝ) :
    fourier2DSnoForward G₁ G₂ K₁ K₂ h₁ h₂ C_in C_hid C_out L
        W_enc b_enc W_proc K_proc b_proc W_dec b_dec u =
      fourier2DSnoPointwiseAffine W_dec b_dec
        (Fin.foldl L
          (fun h ℓ ↦ fourier2DSnoLayer G₁ G₂ K₁ K₂ h₁ h₂ (W_proc ℓ) (K_proc ℓ) (b_proc ℓ) h)
          (fourier2DSnoPointwiseAffine W_enc b_enc u)) := by
  rfl

/-- Continuity of `fourier2DSnoForward` with respect to its 2D input field `u`. -/
theorem continuous_fourier2DSnoForward (G₁ G₂ K₁ K₂ : ℕ) (h₁ : K₁ ≤ G₁) (h₂ : K₂ ≤ G₂)
    (C_in C_hid C_out L : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin L → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin L → Fin C_hid → Fin C_hid → Matrix (Fin K₁ × Fin K₂) (Fin K₁ × Fin K₂) ℂ)
    (b_proc : Fin L → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ) :
    Continuous (fourier2DSnoForward G₁ G₂ K₁ K₂ h₁ h₂ C_in C_hid C_out L
      W_enc b_enc W_proc K_proc b_proc W_dec b_dec) := by
  have hfun :
      fourier2DSnoForward G₁ G₂ K₁ K₂ h₁ h₂ C_in C_hid C_out L
        W_enc b_enc W_proc K_proc b_proc W_dec b_dec =
      fun u ↦ fourier2DSnoPointwiseAffine W_dec b_dec
        (Fin.foldl L
          (fun h ℓ ↦ fourier2DSnoLayer G₁ G₂ K₁ K₂ h₁ h₂ (W_proc ℓ) (K_proc ℓ) (b_proc ℓ) h)
          (fourier2DSnoPointwiseAffine W_enc b_enc u)) := by
    ext u c x
    exact congrFun (congrFun (fourier2DSnoForward_def G₁ G₂ K₁ K₂ h₁ h₂ C_in C_hid C_out L
      W_enc b_enc W_proc K_proc b_proc W_dec b_dec u) c) x
  rw [hfun]
  refine (continuous_fourier2DSnoPointwiseAffine W_dec b_dec).comp ?_
  exact continuous_foldl L
    (fun ℓ h ↦ fourier2DSnoLayer G₁ G₂ K₁ K₂ h₁ h₂ (W_proc ℓ) (K_proc ℓ) (b_proc ℓ) h)
    (fun ℓ ↦ continuous_fourier2DSnoLayer G₁ G₂ K₁ K₂ h₁ h₂ (W_proc ℓ) (K_proc ℓ) (b_proc ℓ))
    (fourier2DSnoPointwiseAffine W_enc b_enc)
    (continuous_fourier2DSnoPointwiseAffine W_enc b_enc)

/-- 4-layer 2D Fourier-basis SNO forward map with `K₁ = K₂ = 20` retained modes per axis on any
2D grid `(G₁ × G₂)` with `20 ≤ G₁` and `20 ≤ G₂` (Appendix A, `architecture_NO.tex`: `C_hid = 32`
for Poisson and `C_hid ∈ {32, 48, 85}` for Diffusion). -/
noncomputable def fourier2DSnoFourLayerForward (G₁ G₂ : ℕ) (h₁ : 20 ≤ G₁) (h₂ : 20 ≤ G₂)
    (C_in C_hid C_out : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin 4 → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin 4 → Fin C_hid → Fin C_hid → Matrix (Fin 20 × Fin 20) (Fin 20 × Fin 20) ℂ)
    (b_proc : Fin 4 → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ)
    (u : Fin C_in → Fin G₁ × Fin G₂ → ℝ) : Fin C_out → Fin G₁ × Fin G₂ → ℝ :=
  fourier2DSnoForward G₁ G₂ 20 20 h₁ h₂ C_in C_hid C_out 4
    W_enc b_enc W_proc K_proc b_proc W_dec b_dec u

/-- Definitional expansion of `fourier2DSnoFourLayerForward`. -/
theorem fourier2DSnoFourLayerForward_def (G₁ G₂ : ℕ) (h₁ : 20 ≤ G₁) (h₂ : 20 ≤ G₂)
    (C_in C_hid C_out : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin 4 → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin 4 → Fin C_hid → Fin C_hid → Matrix (Fin 20 × Fin 20) (Fin 20 × Fin 20) ℂ)
    (b_proc : Fin 4 → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ)
    (u : Fin C_in → Fin G₁ × Fin G₂ → ℝ) :
    fourier2DSnoFourLayerForward G₁ G₂ h₁ h₂ C_in C_hid C_out
        W_enc b_enc W_proc K_proc b_proc W_dec b_dec u =
      fourier2DSnoForward G₁ G₂ 20 20 h₁ h₂ C_in C_hid C_out 4
        W_enc b_enc W_proc K_proc b_proc W_dec b_dec u := by
  rfl

/-- Continuity of the 4-layer `K₁ = K₂ = 20` 2D Fourier-basis SNO forward map
`fourier2DSnoFourLayerForward`. -/
theorem continuous_fourier2DSnoFourLayerForward (G₁ G₂ : ℕ) (h₁ : 20 ≤ G₁) (h₂ : 20 ≤ G₂)
    (C_in C_hid C_out : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (b_enc : Fin C_hid → ℝ)
    (W_proc : Fin 4 → Matrix (Fin C_hid) (Fin C_hid) ℝ)
    (K_proc : Fin 4 → Fin C_hid → Fin C_hid → Matrix (Fin 20 × Fin 20) (Fin 20 × Fin 20) ℂ)
    (b_proc : Fin 4 → Fin C_hid → ℝ)
    (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ) (b_dec : Fin C_out → ℝ) :
    Continuous (fourier2DSnoFourLayerForward G₁ G₂ h₁ h₂ C_in C_hid C_out
      W_enc b_enc W_proc K_proc b_proc W_dec b_dec) := by
  have hfun :
      fourier2DSnoFourLayerForward G₁ G₂ h₁ h₂ C_in C_hid C_out
        W_enc b_enc W_proc K_proc b_proc W_dec b_dec =
      fourier2DSnoForward G₁ G₂ 20 20 h₁ h₂ C_in C_hid C_out 4
        W_enc b_enc W_proc K_proc b_proc W_dec b_dec := by
    ext u c x
    exact congrFun (congrFun (fourier2DSnoFourLayerForward_def G₁ G₂ h₁ h₂ C_in C_hid C_out
      W_enc b_enc W_proc K_proc b_proc W_dec b_dec u) c) x
  rw [hfun]
  exact continuous_fourier2DSnoForward G₁ G₂ 20 20 h₁ h₂ C_in C_hid C_out 4
    W_enc b_enc W_proc K_proc b_proc W_dec b_dec

/-- Exact resolution-independent action of `fourier2DSnoFourLayerForward` with identity
channel-diagonal modal kernels on spatially constant inputs `fun c _ ↦ a c` for every grid size
`G₁ ≥ 20`, `G₂ ≥ 20` and hidden width `C_hid`. -/
theorem fourier2DSnoFourLayerForward_const_identity_kernel
    (G₁ G₂ : ℕ) (h₁ : 20 ≤ G₁) (h₂ : 20 ≤ G₂) (C_in C_hid C_out : ℕ)
    (W_enc : Matrix (Fin C_hid) (Fin C_in) ℝ) (W_dec : Matrix (Fin C_out) (Fin C_hid) ℝ)
    (a : Fin C_in → ℝ) :
    let K_id : Fin 4 → Fin C_hid → Fin C_hid →
        Matrix (Fin 20 × Fin 20) (Fin 20 × Fin 20) ℂ :=
      fun _ c c' ↦ if c = c' then 1 else 0
    fourier2DSnoFourLayerForward G₁ G₂ h₁ h₂ C_in C_hid C_out
        W_enc 0 (fun _ ↦ 0) K_id (fun _ ↦ 0) W_dec 0 (fun c _ ↦ a c) =
      fun c _ ↦ ∑ c' : Fin C_hid, W_dec c c' *
        (gelu^[4] (∑ c'' : Fin C_in, W_enc c' c'' * a c'')) := by
  intro K_id
  let _ : NeZero G₁ := ⟨by omega⟩
  let _ : NeZero G₂ := ⟨by omega⟩
  have hlayer_const : ∀ (ℓ : Fin 4) (v : Fin C_hid → ℝ),
      fourier2DSnoLayer G₁ G₂ 20 20 h₁ h₂ (0 : Matrix (Fin C_hid) (Fin C_hid) ℝ)
        (K_id ℓ) 0 (fun c _ ↦ v c) = fun c _ ↦ gelu (v c) := by
    intro ℓ v
    ext c x
    simp only [fourier2DSnoLayer_def, Matrix.zero_apply, zero_mul, sum_const_zero, zero_add,
      add_zero, Pi.zero_apply, fourier2DSnoChannelKernel_def, Finset.sum_apply, K_id]
    have hsum :
        (∑ c' : Fin C_hid, fourier2DSnoIntegralKernel G₁ G₂ 20 20 h₁ h₂
          (if c = c' then 1 else 0) (fun _ ↦ v c') x) = v c := by
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte]
        exact congrFun (fourier2DSnoIntegralKernel_const G₁ G₂ 20 20 h₁ h₂ (v c)) x
      · intro c' _ hcc'
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hcc')]
        simp
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    rw [hsum]
  have hfold_const : ∀ (L : ℕ) (F : Fin L → Fin C_hid → Fin C_hid →
        Matrix (Fin 20 × Fin 20) (Fin 20 × Fin 20) ℂ)
      (hF : ∀ (ℓ : Fin L) (v : Fin C_hid → ℝ),
        fourier2DSnoLayer G₁ G₂ 20 20 h₁ h₂ 0 (F ℓ) 0 (fun c _ ↦ v c) =
          fun c _ ↦ gelu (v c))
      (v₀ : Fin C_hid → ℝ),
      Fin.foldl L
        (fun h ℓ ↦ fourier2DSnoLayer G₁ G₂ 20 20 h₁ h₂ 0 (F ℓ) 0 h) (fun c _ ↦ v₀ c) =
      fun c _ ↦ gelu^[L] (v₀ c) := by
    intro L
    induction L with
    | zero =>
      intro F hF v₀
      simp
    | succ L ih =>
      intro F hF v₀
      rw [Fin.foldl_succ_last, ih (fun ℓ ↦ F ℓ.castSucc) (fun ℓ v ↦ hF ℓ.castSucc v) v₀,
        hF (Fin.last L)]
      ext c x
      rw [Function.iterate_succ_apply']
  have henc : fourier2DSnoPointwiseAffine W_enc (0 : Fin C_hid → ℝ)
      (fun c (_ : Fin G₁ × Fin G₂) ↦ a c) =
      fun c _ ↦ ∑ c'' : Fin C_in, W_enc c c'' * a c'' := by
    ext c x
    simp [fourier2DSnoPointwiseAffine_def]
  rw [fourier2DSnoFourLayerForward_def, fourier2DSnoForward_def, henc,
    hfold_const 4 K_id hlayer_const]
  ext c x
  simp [fourier2DSnoPointwiseAffine_def]

/-- Joint resolution-independence witness for the 4-layer `K₁ = K₂ = 20`, `C_hid = 32` 2D
Fourier-basis SNO: applying the exact same parameter tensors simultaneously to both `32 × 32`
and `64 × 64` 2D spatial grids preserves `0` on both grids, yields strictly positive outputs
everywhere on `u = fun _ _ ↦ 1` whenever `W_enc, W_dec ≥ 0` have a positive coupled channel,
and produces identical constant outputs across both resolutions. -/
theorem fourier2DSnoFourLayerForward_resolution_witness
    (W_enc : Matrix (Fin 32) (Fin 1) ℝ) (W_dec : Matrix (Fin 1) (Fin 32) ℝ)
    (hW_enc : ∀ c j, 0 ≤ W_enc c j) (hW_dec : ∀ c j, 0 ≤ W_dec c j)
    (hpos : ∃ c₀ : Fin 32, 0 < W_dec 0 c₀ ∧ 0 < W_enc c₀ 0) :
    let K_id : Fin 4 → Fin 32 → Fin 32 → Matrix (Fin 20 × Fin 20) (Fin 20 × Fin 20) ℂ :=
      fun _ c c' ↦ if c = c' then 1 else 0
    let out32 := fourier2DSnoFourLayerForward 32 32 (by omega) (by omega) 1 32 1
      W_enc 0 (fun _ ↦ 0) K_id (fun _ ↦ 0) W_dec 0 (fun _ _ ↦ 1)
    let out64 := fourier2DSnoFourLayerForward 64 64 (by omega) (by omega) 1 32 1
      W_enc 0 (fun _ ↦ 0) K_id (fun _ ↦ 0) W_dec 0 (fun _ _ ↦ 1)
    fourier2DSnoFourLayerForward 32 32 (by omega) (by omega) 1 32 1
      W_enc 0 (fun _ ↦ 0) K_id (fun _ ↦ 0) W_dec 0 0 = 0 ∧
    fourier2DSnoFourLayerForward 64 64 (by omega) (by omega) 1 32 1
      W_enc 0 (fun _ ↦ 0) K_id (fun _ ↦ 0) W_dec 0 0 = 0 ∧
    (∀ c x, 0 < out32 c x) ∧ (∀ c x, 0 < out64 c x) ∧
    (∀ c x y, out32 c x = out64 c y) := by
  intro K_id out32 out64
  have h32_0 := fourier2DSnoFourLayerForward_const_identity_kernel 32 32 (by omega) (by omega)
    1 32 1 W_enc W_dec 0
  have h64_0 := fourier2DSnoFourLayerForward_const_identity_kernel 64 64 (by omega) (by omega)
    1 32 1 W_enc W_dec 0
  have h32_1 := fourier2DSnoFourLayerForward_const_identity_kernel 32 32 (by omega) (by omega)
    1 32 1 W_enc W_dec (fun _ ↦ 1)
  have h64_1 := fourier2DSnoFourLayerForward_const_identity_kernel 64 64 (by omega) (by omega)
    1 32 1 W_enc W_dec (fun _ ↦ 1)
  have hgelu4_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ gelu^[4] t := by
    intro t ht
    simpa only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq] using
      gelu_nonneg_of_nonneg (gelu_nonneg_of_nonneg (gelu_nonneg_of_nonneg
        (gelu_nonneg_of_nonneg ht)))
  have hgelu4_pos : ∀ t : ℝ, 0 < t → 0 < gelu^[4] t := by
    intro t ht
    simpa only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq] using
      gelu_pos_of_pos (gelu_pos_of_pos (gelu_pos_of_pos (gelu_pos_of_pos ht)))
  obtain ⟨c₀, hdec0, henc0⟩ := hpos
  have hval_pos : 0 < ∑ c' : Fin 32, W_dec 0 c' * gelu^[4] (W_enc c' 0) := by
    have hnonneg : ∀ c' ∈ (Finset.univ : Finset (Fin 32)),
        0 ≤ W_dec 0 c' * gelu^[4] (W_enc c' 0) := fun c' _ ↦
      mul_nonneg (hW_dec 0 c') (hgelu4_nonneg _ (hW_enc c' 0))
    have hc0_pos : 0 < W_dec 0 c₀ * gelu^[4] (W_enc c₀ 0) :=
      mul_pos hdec0 (hgelu4_pos _ henc0)
    exact lt_of_lt_of_le hc0_pos
      (Finset.single_le_sum hnonneg (Finset.mem_univ c₀))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hzero : (0 : Fin 1 → Fin 32 × Fin 32 → ℝ) = fun c _ ↦ (0 : Fin 1 → ℝ) c := rfl
    rw [hzero, h32_0]
    ext c x
    simp
  · have hzero : (0 : Fin 1 → Fin 64 × Fin 64 → ℝ) = fun c _ ↦ (0 : Fin 1 → ℝ) c := rfl
    rw [hzero, h64_0]
    ext c x
    simp
  · intro c x
    rw [Fin.eq_zero c]
    have hL : out32 0 x = ∑ c' : Fin 32, W_dec 0 c' * gelu^[4] (W_enc c' 0) := by
      simpa [out32, K_id, Fin.sum_univ_one, mul_one] using congrFun (congrFun h32_1 0) x
    rw [hL]
    exact hval_pos
  · intro c x
    rw [Fin.eq_zero c]
    have hL : out64 0 x = ∑ c' : Fin 32, W_dec 0 c' * gelu^[4] (W_enc c' 0) := by
      simpa [out64, K_id, Fin.sum_univ_one, mul_one] using congrFun (congrFun h64_1 0) x
    rw [hL]
    exact hval_pos
  · intro c x y
    have hL := congrFun (congrFun h32_1 c) x
    have hR := congrFun (congrFun h64_1 c) y
    dsimp only [out32, out64]
    rw [hL, hR]

end Fourier2DSNO

/-! ### 3. Deterministic 2D Trigonometric Polynomial Spaces (`Poisson` and `Diffusion`) -/

section TrigonometricSpaces

/-- Complex-valued 2D trigonometric polynomial
`g(x) = ∑_{m=0}^{N₁} ∑_{n=0}^{N₂} c_{mn} exp(2π i (m x₁ + n x₂)) / (1 + m + n)^α`. -/
noncomputable def trigPoly2DComplex (N₁ N₂ : ℕ) (α : ℝ)
    (c : Fin (N₁ + 1) → Fin (N₂ + 1) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  ∑ m : Fin (N₁ + 1), ∑ n : Fin (N₂ + 1),
    c m n * Complex.exp (2 * Real.pi * Complex.I *
      ((m : ℂ) * (x 0 : ℂ) + (n : ℂ) * (x 1 : ℂ))) /
        (((1 + (m : ℝ) + (n : ℝ)) ^ α : ℝ) : ℂ)

/-- Definitional expansion of `trigPoly2DComplex`. -/
theorem trigPoly2DComplex_def (N₁ N₂ : ℕ) (α : ℝ)
    (c : Fin (N₁ + 1) → Fin (N₂ + 1) → ℂ) (x : Fin 2 → ℝ) :
    trigPoly2DComplex N₁ N₂ α c x =
      ∑ m : Fin (N₁ + 1), ∑ n : Fin (N₂ + 1),
        c m n * Complex.exp (2 * Real.pi * Complex.I *
          ((m : ℂ) * (x 0 : ℂ) + (n : ℂ) * (x 1 : ℂ))) /
            (((1 + (m : ℝ) + (n : ℝ)) ^ α : ℝ) : ℂ) := by
  rfl

/-- Real-valued 2D trigonometric polynomial `Re(g(x))` spanning the deterministic space
`P(N₁, N₂, α)`. -/
noncomputable def trigPoly2D (N₁ N₂ : ℕ) (α : ℝ)
    (c : Fin (N₁ + 1) → Fin (N₂ + 1) → ℂ) (x : Fin 2 → ℝ) : ℝ :=
  (trigPoly2DComplex N₁ N₂ α c x).re

/-- Definitional expansion of `trigPoly2D`. -/
theorem trigPoly2D_def (N₁ N₂ : ℕ) (α : ℝ)
    (c : Fin (N₁ + 1) → Fin (N₂ + 1) → ℂ) (x : Fin 2 → ℝ) :
    trigPoly2D N₁ N₂ α c x = (trigPoly2DComplex N₁ N₂ α c x).re := by
  rfl

/-- Deterministic 2D trigonometric polynomial space `P(N₁, N₂, α)` realized as real parts of
`g(x)`; the random coefficient law `Re(c) ~ N(0, I)` in `eq:random_trig_2D` is outside
deterministic scope. -/
noncomputable def trigPoly2DSpace (N₁ N₂ : ℕ) (α : ℝ) : Set ((Fin 2 → ℝ) → ℝ) :=
  Set.range (trigPoly2D N₁ N₂ α)

/-- Definitional expansion of `trigPoly2DSpace`. -/
theorem trigPoly2DSpace_def (N₁ N₂ : ℕ) (α : ℝ) :
    trigPoly2DSpace N₁ N₂ α = Set.range (trigPoly2D N₁ N₂ α) := by
  rfl

/-- Membership characterization for `trigPoly2DSpace N₁ N₂ α`. -/
@[simp]
theorem mem_trigPoly2DSpace_iff {N₁ N₂ : ℕ} {α : ℝ} {f : (Fin 2 → ℝ) → ℝ} :
    f ∈ trigPoly2DSpace N₁ N₂ α ↔ ∃ c : Fin (N₁ + 1) → Fin (N₂ + 1) → ℂ,
      trigPoly2D N₁ N₂ α c = f := by
  rw [trigPoly2DSpace_def]
  exact Set.mem_range

/-- Constant unit diffusion coefficient `a(x) = 1` for the Poisson dataset. -/
def poissonCoeff (_ : Fin 2 → ℝ) : ℝ := 1

/-- Definitional characterization of `poissonCoeff`. -/
@[simp]
theorem poissonCoeff_def (x : Fin 2 → ℝ) : poissonCoeff x = 1 := by
  rfl

/-- Deterministic diffusion coefficient `a(x) = Re(g(x)) + 10` for the Diffusion dataset with
`(N₁, N₂, α) = (5, 5, 2)`. -/
noncomputable def diffusionCoeff (c : Fin 6 → Fin 6 → ℂ) (x : Fin 2 → ℝ) : ℝ :=
  trigPoly2D 5 5 2 c x + 10

/-- Definitional expansion of `diffusionCoeff`. -/
theorem diffusionCoeff_def (c : Fin 6 → Fin 6 → ℂ) (x : Fin 2 → ℝ) :
    diffusionCoeff c x = trigPoly2D 5 5 2 c x + 10 := by
  rfl

/-- Deterministic modulus upper bound on `trigPoly2D N₁ N₂ α c x`:
`|Re(g(x))| ≤ ∑_{m,n} ‖c_{mn}‖ / (1 + m + n)^α`. -/
theorem abs_trigPoly2D_le_sum (N₁ N₂ : ℕ) (α : ℝ)
    (c : Fin (N₁ + 1) → Fin (N₂ + 1) → ℂ) (x : Fin 2 → ℝ) :
    |trigPoly2D N₁ N₂ α c x| ≤
      ∑ m : Fin (N₁ + 1), ∑ n : Fin (N₂ + 1),
        ‖c m n‖ / (1 + (m : ℝ) + (n : ℝ)) ^ α := by
  rw [trigPoly2D_def]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [trigPoly2DComplex_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  have hbase_pos : 0 < 1 + (m : ℝ) + (n : ℝ) := by positivity
  have hpow_pos : 0 < (1 + (m : ℝ) + (n : ℝ)) ^ α := Real.rpow_pos_of_pos hbase_pos α
  have hexp_arg : 2 * Real.pi * Complex.I * ((m : ℂ) * (x 0 : ℂ) + (n : ℂ) * (x 1 : ℂ)) =
      ((2 * Real.pi * ((m : ℝ) * x 0 + (n : ℝ) * x 1) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_div, norm_mul, hexp_arg, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]

/-- Deterministic uniform lower bound for `trigPoly2D N₁ N₂ α c x + 10`:
`10 - ∑_{m,n} ‖c_{mn}‖ / (1 + m + n)^α ≤ Re(g(x)) + 10`. -/
theorem sub_sum_le_trigPoly2D_add_ten (N₁ N₂ : ℕ) (α : ℝ)
    (c : Fin (N₁ + 1) → Fin (N₂ + 1) → ℂ) (x : Fin 2 → ℝ) :
    10 - ∑ m : Fin (N₁ + 1), ∑ n : Fin (N₂ + 1),
        ‖c m n‖ / (1 + (m : ℝ) + (n : ℝ)) ^ α ≤
      trigPoly2D N₁ N₂ α c x + 10 := by
  have h := (abs_le.mp (abs_trigPoly2D_le_sum N₁ N₂ α c x)).1
  linarith

/-- Strict uniform positivity `0 < 10 - ∑ ‖c_{mn}‖ / (1 + m + n)^2 ≤ diffusionCoeff c x` whenever
the weighted coefficient sum is `< 10`. -/
theorem diffusionCoeff_pos_of_sum_lt_ten {c : Fin 6 → Fin 6 → ℂ}
    (hc : ∑ m : Fin 6, ∑ n : Fin 6, ‖c m n‖ / (1 + (m : ℝ) + (n : ℝ)) ^ (2 : ℝ) < 10)
    (x : Fin 2 → ℝ) :
    0 < 10 - ∑ m : Fin 6, ∑ n : Fin 6, ‖c m n‖ / (1 + (m : ℝ) + (n : ℝ)) ^ (2 : ℝ) ∧
      10 - ∑ m : Fin 6, ∑ n : Fin 6, ‖c m n‖ / (1 + (m : ℝ) + (n : ℝ)) ^ (2 : ℝ) ≤
        diffusionCoeff c x :=
  ⟨sub_pos.mpr hc, sub_sum_le_trigPoly2D_add_ten 5 5 2 c x⟩

/-- Concrete Poisson and Diffusion dataset witness on `P(5, 5, 2)`: nonzero oscillatory
coefficients satisfy the strict ellipticity lower bound `17 / 2 ≤ diffusionCoeff c x`. -/
theorem poisson_diffusion_trig_witness :
    let c : Fin 6 → Fin 6 → ℂ := fun m n ↦
      if m = 0 ∧ n = 0 then 1 else if m = 1 ∧ n = 0 then 1 else if m = 0 ∧ n = 1 then Complex.I
      else 0
    (∀ x, poissonCoeff x = 1) ∧
      trigPoly2D 5 5 2 c ∈ trigPoly2DSpace 5 5 2 ∧
      (∀ x : Fin 2 → ℝ, 0 < (17 / 2 : ℝ) ∧ (17 / 2 : ℝ) ≤ diffusionCoeff c x) := by
  intro c
  have hsum : ∑ m : Fin 6, ∑ n : Fin 6, ‖c m n‖ / (1 + (m : ℝ) + (n : ℝ)) ^ (2 : ℝ) = 3 / 2 := by
    have hinner0 : ∑ n : Fin 6, ‖c 0 n‖ / (1 + ((0 : Fin 6) : ℝ) + (n : ℝ)) ^ (2 : ℝ) =
        5 / 4 := by
      rw [Fin.sum_univ_six]
      simp [c]
      norm_num
    have hinner1 : ∑ n : Fin 6, ‖c 1 n‖ / (1 + ((1 : Fin 6) : ℝ) + (n : ℝ)) ^ (2 : ℝ) =
        1 / 4 := by
      rw [Fin.sum_univ_six]
      simp [c]
      norm_num
    have hinner_ge : ∀ m : Fin 6, 2 ≤ m.1 →
        ∑ n : Fin 6, ‖c m n‖ / (1 + (m : ℝ) + (n : ℝ)) ^ (2 : ℝ) = 0 := by
      intro m hm
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
      have hm1 : m ≠ 1 := fun h ↦ by simp [h] at hm
      simp [c, hm0, hm1]
    rw [Fin.sum_univ_six, hinner0, hinner1, hinner_ge 2 (by decide), hinner_ge 3 (by decide),
      hinner_ge 4 (by decide), hinner_ge 5 (by decide)]
    norm_num
  have hpos := diffusionCoeff_pos_of_sum_lt_ten (c := c) (by rw [hsum]; norm_num)
  refine ⟨fun _ ↦ rfl, mem_trigPoly2DSpace_iff.mpr ⟨c, rfl⟩, fun x ↦ ?_⟩
  have hpx := (hpos x).2
  rw [hsum] at hpx
  norm_num at hpx
  exact ⟨by norm_num, hpx⟩

end TrigonometricSpaces

end Papers.arxiv_2402_05598

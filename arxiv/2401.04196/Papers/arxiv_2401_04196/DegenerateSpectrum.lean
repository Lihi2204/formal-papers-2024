module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Papers.arxiv_2401_04196.CompositionOrder
public import Papers.arxiv_2401_04196.SpectralSuperconvergence

import PaperLib.Analysis.Matrix.IsolatedSpectrum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-!
# Degenerate-Spectrum Counterexample to Smooth Unitary Eigenbasis Perturbation

Explicit $3 \times 3$ strictly negative-definite real symmetric counterexample demonstrating that
the simple-spectrum hypothesis on $A + B$ in
`SplittingScheme.exists_unitary_diag_perturbation_of_injective` cannot be omitted when asserting
$U_h = U_0 + \mathcal{O}(h^p)$ and $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$ for the unitary
diagonalization $H_h = U_h D_h U_h^{\mathsf{H}}$ of a symmetric-conjugate splitting scheme of
odd classical order $p$, accompanying Section 3 of Blanes, Casas, González, and Thalhammer
(`arXiv:2401.04196v1`).

## Main declarations

- **Third-order four-stage symmetric-conjugate scheme**: `orderThreeFourStageSCScheme`,
  `orderThreeFourStageSCScheme_isConsistent`, `orderThreeFourStageSCScheme_isSymmetricConjugate`,
  `orderThreeFourStageSCScheme_hasPositiveRealParts`,
  `orderThreeFourStageSCScheme_hasNonnegRealParts`,
  `orderThreeFourStageSCScheme_hasClassicalOrderOn_three`.
- **Negative-definite matrices with repeated sum eigenvalue**: `degenerateSpectrumMatA`,
  `degenerateSpectrumMatB`, `degenerateSpectrumMatA_isSymm`, `degenerateSpectrumMatB_isSymm`,
  `neg_degenerateSpectrumMatA_posDef`, `neg_degenerateSpectrumMatB_posDef`,
  `degenerateSpectrumMatA_add_B_eq`, `not_injective_eigenvalues_degenerateSpectrumMatA_add_B`.
- **Leading local-error asymptotics and unitary-perturbation obstruction**:
  `orderThreeFourStageSCScheme_localErrorOp_im_zero_one_isBigO`,
  `not_exists_unitary_diag_imPart_isBigO_degenerateSpectrum`,
  `not_exists_unitary_diag_perturbation_degenerateSpectrum`.

## Source correspondence

- `arXiv:2401.04196v1` (`CCParabolic.tex`, Section 3, lines 686–702): necessity of the
  simple-spectrum hypothesis on $A + B$ for smooth unitary eigenbasis perturbation
  $U_h = U_0 + \mathcal{O}(h^p)$ and $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$:
  `orderThreeFourStageSCScheme`, `orderThreeFourStageSCScheme_hasClassicalOrderOn_three`,
  `degenerateSpectrumMatA`, `degenerateSpectrumMatB`, `degenerateSpectrumMatA_add_B_eq`,
  `not_injective_eigenvalues_degenerateSpectrumMatA_add_B`,
  `orderThreeFourStageSCScheme_localErrorOp_im_zero_one_isBigO`,
  `not_exists_unitary_diag_imPart_isBigO_degenerateSpectrum`,
  `not_exists_unitary_diag_perturbation_degenerateSpectrum`.

## Formalization Notes

- In `arXiv:2401.04196v1`, Section 3 (`CCParabolic.tex`, lines 686–702), for a symmetric-conjugate
  splitting method of classical order $p$ on real symmetric matrices $A, B$ with self-adjoint
  effective generator $H_h = H_0 + \mathcal{O}(h^p)$ ($H_0 = A + B = U_0 D_0 U_0^{\mathsf{T}}$,
  $U_0 \in \mathbb{R}^{M \times M}$), the spectral diagonalization $H_h = U_h D_h U_h^*$ is stated
  to satisfy $U_h = U_0 + \mathcal{O}(h^p)$ and $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$ without a
  simple-spectrum assumption on $A + B$. When $A + B$ has simple spectrum
  (`Function.Injective hAB.eigenvalues`), this holds via
  `SplittingScheme.exists_unitary_diag_perturbation_of_injective`. When $A + B$ has a repeated
  eigenvalue, the degree-$p$ skew-symmetric error $H_h^{(\mathbb{R}, \mathrm{skew})}$ of an
  odd-order scheme can mix the degenerate eigenspace at leading order relative to the
  $\mathcal{O}(h^{p+1})$ symmetric perturbation, obstructing both
  $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$ and $U_h = U_0 + \mathcal{O}(h^p)$ even on $3 \times 3$
  strictly negative-definite real symmetric matrices
  (`not_exists_unitary_diag_imPart_isBigO_degenerateSpectrum`,
  `not_exists_unitary_diag_perturbation_degenerateSpectrum`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators
open Asymptotics Filter

namespace Papers.arxiv_2401_04196

/-! ### 1. Third-Order Symmetric-Conjugate Scheme and Degenerate-Spectrum Matrix Pair -/

/-- Four-stage third-order symmetric-conjugate splitting scheme with positive stage real parts
$a = (0, 1/3, 1/3, 1/3)$ and $b = (1/8 - \mathrm{i}\sqrt{3}/24, 3/8 + \mathrm{i}\sqrt{3}/8,
3/8 - \mathrm{i}\sqrt{3}/8, 1/8 + \mathrm{i}\sqrt{3}/24)$. -/
noncomputable def orderThreeFourStageSCScheme : SplittingScheme 4 where
  a := ![0, 1 / 3, 1 / 3, 1 / 3]
  b := ![1 / 8 - Complex.I * (Real.sqrt 3 : ℂ) / 24, 3 / 8 + Complex.I * (Real.sqrt 3 : ℂ) / 8,
    3 / 8 - Complex.I * (Real.sqrt 3 : ℂ) / 8, 1 / 8 + Complex.I * (Real.sqrt 3 : ℂ) / 24]

lemma orderThreeFourStageSCScheme_def :
    orderThreeFourStageSCScheme =
      { a := ![0, 1 / 3, 1 / 3, 1 / 3]
        b := ![1 / 8 - Complex.I * (Real.sqrt 3 : ℂ) / 24,
          3 / 8 + Complex.I * (Real.sqrt 3 : ℂ) / 8,
          3 / 8 - Complex.I * (Real.sqrt 3 : ℂ) / 8,
          1 / 8 + Complex.I * (Real.sqrt 3 : ℂ) / 24] } := rfl

@[simp, grind =] lemma orderThreeFourStageSCScheme_a_zero :
    orderThreeFourStageSCScheme.a 0 = 0 := rfl
@[simp, grind =] lemma orderThreeFourStageSCScheme_a_one :
    orderThreeFourStageSCScheme.a 1 = 1 / 3 := rfl
@[simp, grind =] lemma orderThreeFourStageSCScheme_a_two :
    orderThreeFourStageSCScheme.a 2 = 1 / 3 := rfl
@[simp, grind =] lemma orderThreeFourStageSCScheme_a_three :
    orderThreeFourStageSCScheme.a 3 = 1 / 3 := rfl
@[simp, grind =] lemma orderThreeFourStageSCScheme_b_zero :
    orderThreeFourStageSCScheme.b 0 = 1 / 8 - Complex.I * (Real.sqrt 3 : ℂ) / 24 := rfl
@[simp, grind =] lemma orderThreeFourStageSCScheme_b_one :
    orderThreeFourStageSCScheme.b 1 = 3 / 8 + Complex.I * (Real.sqrt 3 : ℂ) / 8 := rfl
@[simp, grind =] lemma orderThreeFourStageSCScheme_b_two :
    orderThreeFourStageSCScheme.b 2 = 3 / 8 - Complex.I * (Real.sqrt 3 : ℂ) / 8 := rfl
@[simp, grind =] lemma orderThreeFourStageSCScheme_b_three :
    orderThreeFourStageSCScheme.b 3 = 1 / 8 + Complex.I * (Real.sqrt 3 : ℂ) / 24 := rfl

/-- `orderThreeFourStageSCScheme` satisfies the consistency condition. -/
theorem orderThreeFourStageSCScheme_isConsistent : orderThreeFourStageSCScheme.IsConsistent := by
  rw [SplittingScheme.isConsistent_iff, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [orderThreeFourStageSCScheme_a_zero, orderThreeFourStageSCScheme_a_one,
    orderThreeFourStageSCScheme_a_two, orderThreeFourStageSCScheme_a_three,
    orderThreeFourStageSCScheme_b_zero, orderThreeFourStageSCScheme_b_one,
    orderThreeFourStageSCScheme_b_two, orderThreeFourStageSCScheme_b_three]
  constructor <;> ring

/-- `orderThreeFourStageSCScheme` is symmetric-conjugate. -/
theorem orderThreeFourStageSCScheme_isSymmetricConjugate :
    orderThreeFourStageSCScheme.IsSymmetricConjugate := by
  refine ⟨by decide, fun _ ↦ rfl, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · rcases j with ⟨_ | _ | _ | _ | k, hk⟩
    · simp at hj
    · simp
    · simp
    · simp
    · omega
  · fin_cases j <;> simp [sub_eq_add_neg] <;> ring

/-- `orderThreeFourStageSCScheme` has strictly positive real parts on all active stages. -/
theorem orderThreeFourStageSCScheme_hasPositiveRealParts :
    orderThreeFourStageSCScheme.HasPositiveRealParts := by
  rw [SplittingScheme.hasPositiveRealParts_iff]
  refine ⟨fun j hj ↦ ?_, fun j ↦ by fin_cases j <;> simp⟩
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · simp at hj
  · simp
  · simp
  · simp
  · omega

/-- `orderThreeFourStageSCScheme` has nonnegative real parts on all stages. -/
theorem orderThreeFourStageSCScheme_hasNonnegRealParts :
    orderThreeFourStageSCScheme.HasNonnegRealParts :=
  orderThreeFourStageSCScheme_hasPositiveRealParts.hasNonnegRealParts (fun _ ↦ rfl)

/-- Concrete $3 \times 3$ strictly negative-definite real symmetric matrix $A$ for the
degenerate-spectrum unitary-perturbation counterexample. -/
noncomputable def degenerateSpectrumMatA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(-5 : ℝ), 1, 1], ![1, -4, 1 / 2], ![1, 1 / 2, -1]]

lemma degenerateSpectrumMatA_def :
    degenerateSpectrumMatA =
      Matrix.of ![![(-5 : ℝ), 1, 1], ![1, -4, 1 / 2], ![1, 1 / 2, -1]] := rfl

/-- Concrete $3 \times 3$ strictly negative-definite real symmetric matrix $B$ whose sum with
`degenerateSpectrumMatA` is $\mathrm{diag}(-10, -10, -2)$. -/
noncomputable def degenerateSpectrumMatB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(-5 : ℝ), -1, -1], ![-1, -6, -1 / 2], ![-1, -1 / 2, -1]]

lemma degenerateSpectrumMatB_def :
    degenerateSpectrumMatB =
      Matrix.of ![![(-5 : ℝ), -1, -1], ![-1, -6, -1 / 2], ![-1, -1 / 2, -1]] := rfl

/-- `degenerateSpectrumMatA` is symmetric. -/
theorem degenerateSpectrumMatA_isSymm : degenerateSpectrumMatA.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [degenerateSpectrumMatA_def]

/-- `degenerateSpectrumMatB` is symmetric. -/
theorem degenerateSpectrumMatB_isSymm : degenerateSpectrumMatB.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [degenerateSpectrumMatB_def]

/-- `-degenerateSpectrumMatA` is strictly positive definite on $\mathbb{R}^3$. -/
theorem neg_degenerateSpectrumMatA_posDef : (-degenerateSpectrumMatA).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [degenerateSpectrumMatA_def])
    fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h])
  rw [show star x ⬝ᵥ ((-degenerateSpectrumMatA) *ᵥ x) =
      (x 2 - x 0 - x 1 / 2) ^ 2 + (2 * x 0 - 3 / 4 * x 1) ^ 2 + 51 / 16 * (x 1) ^ 2 by
    simp [degenerateSpectrumMatA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring]
  by_contra! hle
  have h1 : x 1 = 0 := by
    nlinarith [sq_nonneg (x 2 - x 0 - x 1 / 2), sq_nonneg (2 * x 0 - 3 / 4 * x 1), sq_nonneg (x 1)]
  have h0 : x 0 = 0 := by
    rw [h1] at hle; nlinarith [sq_nonneg (x 2 - x 0 - (0 : ℝ) / 2), sq_nonneg (x 0)]
  have h2 : x 2 = 0 := by rw [h1, h0] at hle; nlinarith [sq_nonneg (x 2)]
  rcases hne with h | h | h <;> exact h (by assumption)

/-- `-degenerateSpectrumMatB` is strictly positive definite on $\mathbb{R}^3$. -/
theorem neg_degenerateSpectrumMatB_posDef : (-degenerateSpectrumMatB).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [degenerateSpectrumMatB_def])
    fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h])
  rw [show star x ⬝ᵥ ((-degenerateSpectrumMatB) *ᵥ x) =
      (x 2 + x 0 + x 1 / 2) ^ 2 + (2 * x 0 + 1 / 4 * x 1) ^ 2 + 91 / 16 * (x 1) ^ 2 by
    simp [degenerateSpectrumMatB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring]
  by_contra! hle
  have h1 : x 1 = 0 := by
    nlinarith [sq_nonneg (x 2 + x 0 + x 1 / 2), sq_nonneg (2 * x 0 + 1 / 4 * x 1), sq_nonneg (x 1)]
  have h0 : x 0 = 0 := by
    rw [h1] at hle; nlinarith [sq_nonneg (x 2 + x 0 + (0 : ℝ) / 2), sq_nonneg (x 0)]
  have h2 : x 2 = 0 := by rw [h1, h0] at hle; nlinarith [sq_nonneg (x 2)]
  rcases hne with h | h | h <;> exact h (by assumption)

/-- The exact generator $A + B$ equals $\mathrm{diag}(-10, -10, -2)$ and therefore has repeated
eigenvalue $-10$ of multiplicity two. -/
theorem degenerateSpectrumMatA_add_B_eq :
    degenerateSpectrumMatA + degenerateSpectrumMatB = Matrix.diagonal ![-10, -10, -2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [degenerateSpectrumMatA_def, degenerateSpectrumMatB_def] <;> norm_num

/-- The eigenvalue map of $A + B = \mathrm{diag}(-10, -10, -2)$ is not injective, confirming that
the simple-spectrum hypothesis of `SplittingScheme.exists_unitary_diag_perturbation_of_injective`
is violated. -/
theorem not_injective_eigenvalues_degenerateSpectrumMatA_add_B :
    ¬ Function.Injective
      (Matrix.isHermitian_iff_isSymm.mpr
        (degenerateSpectrumMatA_isSymm.add degenerateSpectrumMatB_isSymm)).eigenvalues := by
  intro hinj
  let hAB := Matrix.isHermitian_iff_isSymm.mpr
    (degenerateSpectrumMatA_isSymm.add degenerateSpectrumMatB_isSymm)
  set d := hAB.eigenvalues
  have hchar : (Polynomial.X - Polynomial.C (d 0)) *
      ((Polynomial.X - Polynomial.C (d 1)) * (Polynomial.X - Polynomial.C (d 2))) =
      (Polynomial.X - Polynomial.C (-10 : ℝ)) *
        ((Polynomial.X - Polynomial.C (-10 : ℝ)) * (Polynomial.X - Polynomial.C (-2 : ℝ))) := by
    have h1 : (degenerateSpectrumMatA + degenerateSpectrumMatB).charpoly =
        ∏ i : Fin 3, (Polynomial.X - Polynomial.C (d i)) := hAB.charpoly_eq
    have h2 : (degenerateSpectrumMatA + degenerateSpectrumMatB).charpoly =
        ∏ i : Fin 3, (Polynomial.X - Polynomial.C ((![-10, -10, -2] : Fin 3 → ℝ) i)) := by
      rw [degenerateSpectrumMatA_add_B_eq, Matrix.charpoly_diagonal]
    have h3 := h1.symm.trans h2
    simp only [Fin.prod_univ_three, mul_assoc] at h3; exact h3
  have hev := congr_arg (Polynomial.eval (-10 : ℝ)) hchar
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul] at hev
  have hdv := congr_arg (fun p ↦ Polynomial.eval (-10 : ℝ) (Polynomial.derivative p)) hchar
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
    mul_one] at hdv
  have hne : ∀ {i j : Fin 3}, i ≠ j → d i = -10 → -10 - d j ≠ 0 :=
    fun hij hi ↦ sub_ne_zero.mpr (hi ▸ fun h ↦ hij (hinj h))
  rcases mul_eq_zero.mp hev with h0 | h12
  · have hd0 : d 0 = -10 := by linarith
    rw [hd0] at hdv
    exact mul_ne_zero (@hne 0 1 (by decide) hd0) (@hne 0 2 (by decide) hd0) (by linarith)
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hd1 : d 1 = -10 := by linarith
      rw [hd1] at hdv
      exact mul_ne_zero (@hne 1 0 (by decide) hd1) (@hne 1 2 (by decide) hd1) (by linarith)
    · have hd2 : d 2 = -10 := by linarith
      rw [hd2] at hdv
      exact mul_ne_zero (@hne 2 0 (by decide) hd2) (@hne 2 1 (by decide) hd2) (by linarith)

/-! ### 2. Fourth-Order Banach Jet and Unitary-Perturbation Obstruction -/

section DegenerateSpectrumJetAndProof
open scoped Nat

private noncomputable def qω (p q : ℂ) : ℂ := p + q * (Complex.I * (Real.sqrt 3 : ℂ))

private lemma qω_add (p₁ q₁ p₂ q₂ : ℂ) : qω p₁ q₁ + qω p₂ q₂ = qω (p₁ + p₂) (q₁ + q₂) := by
  dsimp [qω]; ring

private lemma qω_mul (p₁ q₁ p₂ q₂ : ℂ) :
    qω p₁ q₁ * qω p₂ q₂ = qω (p₁ * p₂ - 3 * q₁ * q₂) (p₁ * q₂ + q₁ * p₂) := by
  dsimp [qω]; set s : ℂ := (Real.sqrt 3 : ℂ)
  have hs2 : s ^ 2 = 3 := by
    dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  calc (p₁ + q₁ * (Complex.I * s)) * (p₂ + q₂ * (Complex.I * s))
      = p₁ * p₂ + q₁ * q₂ * Complex.I ^ 2 * s ^ 2 + (p₁ * q₂ + q₁ * p₂) * (Complex.I * s) := by
        ring
    _ = (p₁ * p₂ - 3 * q₁ * q₂) + (p₁ * q₂ + q₁ * p₂) * (Complex.I * s) := by
        rw [Complex.I_sq, hs2]; ring

private lemma qω_pow_two (p q : ℂ) : (qω p q) ^ 2 = qω (p ^ 2 - 3 * q ^ 2) (2 * p * q) := by
  rw [sq, qω_mul]; congr 1 <;> ring

private lemma qω_pow_three (p q : ℂ) :
    (qω p q) ^ 3 = qω (p ^ 3 - 9 * p * q ^ 2) (3 * p ^ 2 * q - 3 * q ^ 3) := by
  rw [pow_succ, qω_pow_two, qω_mul]; congr 1 <;> ring

private lemma qω_pow_four (p q : ℂ) :
    (qω p q) ^ 4 =
      qω (p ^ 4 - 18 * p ^ 2 * q ^ 2 + 9 * q ^ 4) (4 * p ^ 3 * q - 12 * p * q ^ 3) := by
  rw [pow_succ, qω_pow_three, qω_mul]; congr 1 <;> ring

private lemma qω_div (p q c : ℂ) : qω p q / c = qω (p / c) (q / c) := by
  dsimp [qω]; rw [add_div, mul_div_right_comm]

section BanachJet4
variable {𝔸 : Type*} [NormedRing 𝔸]

private lemma isBigO_mul_sub_mul' {f₁ g₁ f₂ g₂ : ℂ → 𝔸} {k : ℕ}
    (h₁ : (fun z ↦ f₁ z - g₁ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ k))
    (h₂ : (fun z ↦ f₂ z - g₂ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ k))
    (hg₁ : g₁ =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ))) (hg₂ : g₂ =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ))) :
    (fun z ↦ f₁ z * f₂ z - g₁ z * g₂ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ k) := by
  have hzk_one : (fun z : ℂ ↦ z ^ k) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [norm_pow, norm_one, one_mul]; exact pow_le_one₀ (norm_nonneg z) hz
  have hf₂_bdd : f₂ =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
    simpa [sub_add_cancel] using (h₂.trans hzk_one).add hg₂
  obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp h₁; obtain ⟨C₂, hC₂⟩ := isBigO_iff.mp hf₂_bdd
  obtain ⟨C₃, hC₃⟩ := isBigO_iff.mp hg₁; obtain ⟨C₄, hC₄⟩ := isBigO_iff.mp h₂
  set M₁ := max C₁ 0; set M₂ := max C₂ 0; set M₃ := max C₃ 0; set M₄ := max C₄ 0
  refine Asymptotics.IsBigO.of_bound (M₁ * M₂ + M₃ * M₄) ?_
  filter_upwards [hC₁, hC₂, hC₃, hC₄] with z hz₁ hz₂ hz₃ hz₄
  simp only [norm_one, mul_one] at hz₂ hz₃
  rw [show f₁ z * f₂ z - g₁ z * g₂ z = (f₁ z - g₁ z) * f₂ z + g₁ z * (f₂ z - g₂ z) by noncomm_ring]
  have hL : ‖(f₁ z - g₁ z) * f₂ z‖ ≤ (M₁ * M₂) * ‖z ^ k‖ := (norm_mul_le _ _).trans <|
    (mul_le_mul (hz₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (hz₂.trans (le_max_left _ _)) (norm_nonneg _)
      (mul_nonneg (le_max_right _ _) (norm_nonneg _))).trans_eq (by ring)
  have hR : ‖g₁ z * (f₂ z - g₂ z)‖ ≤ (M₃ * M₄) * ‖z ^ k‖ := (norm_mul_le _ _).trans <|
    (mul_le_mul (hz₃.trans (le_max_left _ _)) (hz₄.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _))) (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hL hR).trans_eq (by ring))

variable [NormedAlgebra ℂ 𝔸]

private lemma smul_pow_eq' (z : ℂ) (X : 𝔸) (m : ℕ) : (z • X) ^ m = (z ^ m) • X ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, smul_mul_smul_comm, ← pow_succ, ← pow_succ]

private lemma isBigO_zpow_smul' {m k : ℕ} (hmk : k ≤ m) (M : 𝔸) :
    (fun z : ℂ ↦ (z ^ m) • M) =O[𝓝 0] (fun z : ℂ ↦ z ^ k) := by
  refine IsBigO.of_bound ‖M‖ ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [norm_smul, norm_pow, norm_pow, pow_add, mul_comm ‖M‖]
  calc ‖z‖ ^ k * ‖z‖ ^ d * ‖M‖ ≤ ‖z‖ ^ k * 1 * ‖M‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (by positivity)) (norm_nonneg M)
    _ = ‖z‖ ^ k * ‖M‖ := by ring

private def jet4Poly' (c₀ c₁ c₂ c₃ c₄ : 𝔸) (z : ℂ) : 𝔸 :=
  c₀ + z • c₁ + (z ^ 2) • c₂ + (z ^ 3) • c₃ + (z ^ 4) • c₄

private lemma jet4Poly'_isBigO_one (c₀ c₁ c₂ c₃ c₄ : 𝔸) :
    jet4Poly' c₀ c₁ c₂ c₃ c₄ =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) :=
  ((((show (fun _ : ℂ ↦ c₀) =O[𝓝 0] _ by simpa using isBigO_zpow_smul' (Nat.zero_le 0) c₀).add
    (by simpa using isBigO_zpow_smul' (Nat.zero_le 1) c₁)).add
    (by simpa using isBigO_zpow_smul' (Nat.zero_le 2) c₂)).add
    (by simpa using isBigO_zpow_smul' (Nat.zero_le 3) c₃)).add
    (by simpa using isBigO_zpow_smul' (Nat.zero_le 4) c₄)

private lemma exp_smul_sub_jet4'_isBigO [CompleteSpace 𝔸] (X : 𝔸) :
    (fun z : ℂ ↦ NormedSpace.exp (z • X) -
      jet4Poly' 1 X ((1 / 2 : ℂ) • X ^ 2) ((1 / 6 : ℂ) • X ^ 3) ((1 / 24 : ℂ) • X ^ 4) z)
      =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
  have hsumO : (fun z : ℂ ↦ NormedSpace.exp (z • X) -
      ∑ k ∈ Finset.range 5, (z ^ k / (k ! : ℂ)) • X ^ k) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    refine IsBigO.of_bound (‖X ^ 5‖ * Real.exp ‖X‖) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hsum := NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • X)
    have hshift : Summable (fun m : ℕ ↦ ‖((m + 5)!⁻¹ : ℂ) • (z • X) ^ (m + 5)‖) :=
      (summable_nat_add_iff 5).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (z • X))
    have hsum_eq : NormedSpace.exp (z • X) - ∑ k ∈ Finset.range 5, (z ^ k / (k ! : ℂ)) • X ^ k =
        ∑' m : ℕ, ((m + 5)!⁻¹ : ℂ) • (z • X) ^ (m + 5) := by
      rw [congr_fun (NormedSpace.exp_eq_tsum ℂ) (z • X), ← hsum.sum_add_tsum_nat_add 5,
        show ∑ k ∈ Finset.range 5, ((k !⁻¹ : ℂ) • (z • X) ^ k) =
          ∑ k ∈ Finset.range 5, (z ^ k / (k ! : ℂ)) • X ^ k from Finset.sum_congr rfl fun k _ ↦
          by rw [smul_pow_eq', smul_smul, div_eq_inv_mul, mul_comm], add_sub_cancel_left]
    rw [hsum_eq]
    have hterm : ∀ m : ℕ, ‖((m + 5)!⁻¹ : ℂ) • (z • X) ^ (m + 5)‖ ≤
        (‖X ^ 5‖ * ‖z ^ 5‖) * (‖X‖ ^ m / (m ! : ℝ)) := fun m ↦ by
      rw [smul_pow_eq', pow_add X m 5, smul_smul, norm_smul, norm_mul, norm_inv,
        Complex.norm_natCast, norm_pow z (m + 5), norm_pow z 5, pow_add ‖z‖ m 5]
      have hfac : ((m + 5)! : ℝ)⁻¹ ≤ (m ! : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))
          (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right m 5)))
      have h2 : ((m + 5)! : ℝ)⁻¹ * (‖z‖ ^ m * ‖z‖ ^ 5) ≤ (m ! : ℝ)⁻¹ * (1 * ‖z‖ ^ 5) :=
        mul_le_mul hfac (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz)
          (by positivity)) (by positivity) (by positivity)
      have hpm : ‖X ^ m * X ^ 5‖ ≤ ‖X‖ ^ m * ‖X ^ 5‖ := by
        cases m with
        | zero => simp
        | succ m => exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_pow_le' X (Nat.succ_pos m)) (norm_nonneg _))
      exact (mul_le_mul h2 hpm (norm_nonneg _) (by positivity)).trans_eq
        (by rw [div_eq_mul_inv]; ring)
    refine (norm_tsum_le_tsum_norm hshift).trans
      ((hshift.tsum_le_tsum hterm ((Real.summable_pow_div_factorial ‖X‖).mul_left _)).trans_eq ?_)
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; ring
  refine hsumO.congr' (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
  simp only [jet4Poly', Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial, smul_smul, div_eq_mul_inv]

private lemma jet4'_comp_mul {f : ℂ → 𝔸} {a₀ a₁ a₂ a₃ a₄ : 𝔸} (c : ℂ)
    (hf : (fun z ↦ f z - jet4Poly' a₀ a₁ a₂ a₃ a₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) :
    (fun z ↦ f (c * z) -
      jet4Poly' a₀ (c • a₁) ((c ^ 2) • a₂) ((c ^ 3) • a₃) ((c ^ 4) • a₄) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
  have ht : Tendsto (fun z : ℂ ↦ c * z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul (tendsto_id (x := 𝓝 (0 : ℂ)))
  have hpow : (fun z : ℂ ↦ (c * z) ^ 5) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) :=
    IsBigO.of_bound (‖c‖ ^ 5) (Filter.Eventually.of_forall fun z ↦ by
      simp [norm_pow]; ring_nf; rfl)
  exact ((hf.comp_tendsto ht).trans hpow).congr'
    (Filter.Eventually.of_forall fun z ↦ by
      simp only [Function.comp_def, jet4Poly', smul_smul, mul_pow, mul_comm])
    Filter.EventuallyEq.rfl

private lemma jet4'_congr {f : ℂ → 𝔸} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : 𝔸}
    (hf : (fun z ↦ f z - jet4Poly' a₀ a₁ a₂ a₃ a₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5))
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    (fun z ↦ f z - jet4Poly' b₀ b₁ b₂ b₃ b₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
  subst h₀ h₁ h₂ h₃ h₄; exact hf

private lemma jet4'_mul {f g : ℂ → 𝔸} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : 𝔸}
    (hf : (fun z ↦ f z - jet4Poly' a₀ a₁ a₂ a₃ a₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5))
    (hg : (fun z ↦ g z - jet4Poly' b₀ b₁ b₂ b₃ b₄ z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5)) :
    (fun z ↦ f z * g z -
      jet4Poly' (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
  set pA := jet4Poly' a₀ a₁ a₂ a₃ a₄; set pB := jet4Poly' b₀ b₁ b₂ b₃ b₄
  have hprod : (fun z ↦ f z * g z - pA z * pB z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) :=
    isBigO_mul_sub_mul' hf hg (jet4Poly'_isBigO_one a₀ a₁ a₂ a₃ a₄)
      (jet4Poly'_isBigO_one b₀ b₁ b₂ b₃ b₄)
  have hrem : (fun z : ℂ ↦ pA z * pB z -
      jet4Poly' (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
    refine ((((isBigO_zpow_smul' (m := 5) (k := 5) le_rfl
      (a₁ * b₄ + a₂ * b₃ + a₃ * b₂ + a₄ * b₁)).add
      (isBigO_zpow_smul' (m := 6) (k := 5) (by decide) (a₂ * b₄ + a₃ * b₃ + a₄ * b₂))).add
      (isBigO_zpow_smul' (m := 7) (k := 5) (by decide) (a₃ * b₄ + a₄ * b₃))).add
      (isBigO_zpow_smul' (m := 8) (k := 5) (by decide) (a₄ * b₄))).congr'
      (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
    simp only [pA, pB, jet4Poly', add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul]
    have hp : ∀ (m n : ℕ) (X : 𝔸), (z ^ m * z ^ n) • X = (z ^ (m + n)) • X :=
      fun m n X ↦ by rw [← pow_add]
    have hp1l : ∀ (n : ℕ) (X : 𝔸), (z * z ^ n) • X = (z ^ (n + 1)) • X :=
      fun n X ↦ by rw [← pow_succ']
    have hp1r : ∀ (m : ℕ) (X : 𝔸), (z ^ m * z) • X = (z ^ (m + 1)) • X :=
      fun m X ↦ by rw [← pow_succ]
    have hp11 : ∀ X : 𝔸, (z * z) • X = (z ^ 2) • X := fun X ↦ by rw [← sq]
    simp only [hp11, hp1l, hp1r, hp]; norm_num; abel
  simpa [sub_add_sub_cancel] using hprod.add hrem

private lemma jet4'_bab [CompleteSpace 𝔸] (u w v : ℂ) (A B : 𝔸) :
    (fun z : ℂ ↦
      NormedSpace.exp ((u * z) • B) * NormedSpace.exp ((w * z) • A) *
        NormedSpace.exp ((v * z) • B) -
      jet4Poly' 1 (w • A + (u + v) • B)
        ((w ^ 2 / 2) • (A * A) + ((u + v) ^ 2 / 2) • (B * B) +
          (w * v) • (A * B) + (u * w) • (B * A))
        ((w ^ 3 / 6) • (A * (A * A)) + ((u + v) ^ 3 / 6) • (B * (B * B)) +
          (w ^ 2 * v / 2) • (A * (A * B)) + (w * v ^ 2 / 2) • (A * (B * B)) +
          (u * w ^ 2 / 2) • (B * (A * A)) + (u ^ 2 * w / 2) • (B * (B * A)) +
          (u * w * v) • (B * (A * B)))
        ((w ^ 4 / 24) • (A * (A * (A * A))) + ((u + v) ^ 4 / 24) • (B * (B * (B * B))) +
          (w ^ 3 * v / 6) • (A * (A * (A * B))) + (w ^ 2 * v ^ 2 / 4) • (A * (A * (B * B))) +
          (w * v ^ 3 / 6) • (A * (B * (B * B))) + (u * w ^ 3 / 6) • (B * (A * (A * A))) +
          (u * w ^ 2 * v / 2) • (B * (A * (A * B))) + (u * w * v ^ 2 / 2) • (B * (A * (B * B))) +
          (u ^ 2 * w ^ 2 / 4) • (B * (B * (A * A))) + (u ^ 2 * w * v / 2) • (B * (B * (A * B))) +
          (u ^ 3 * w / 6) • (B * (B * (B * A)))) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
  have hprod := jet4'_mul
    (jet4'_mul (jet4'_comp_mul u (exp_smul_sub_jet4'_isBigO B))
      (jet4'_comp_mul w (exp_smul_sub_jet4'_isBigO A)))
    (jet4'_comp_mul v (exp_smul_sub_jet4'_isBigO B))
  have hp2 : ∀ X : 𝔸, X ^ 2 = X * X := fun X ↦ sq X
  have hp3 : ∀ X : 𝔸, X ^ 3 = X * (X * X) := fun X ↦ by rw [pow_succ, sq, mul_assoc]
  have hp4 : ∀ X : 𝔸, X ^ 4 = X * (X * (X * X)) := fun X ↦ by rw [pow_succ', hp3]
  refine jet4'_congr hprod (by simp) ?_ ?_ ?_ ?_
  all_goals
    simp only [hp4, hp3, hp2, one_mul, mul_one, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, mul_assoc]
    module

private noncomputable def orderThreeFourStageJet4Err (A B : 𝔸) : 𝔸 :=
  -(Complex.I * (Real.sqrt 3 : ℂ)) •
    ((1 / 648 : ℂ) • (A * wordE31.eval A B - wordE31.eval A B * A) +
      (1 / 288 : ℂ) • (A * wordE32.eval A B - wordE32.eval A B * A) +
      (7 / 3456 : ℂ) • (B * wordE32.eval A B - wordE32.eval A B * B))

private lemma orderThreeFourStageSCScheme_error_jet4 [CompleteSpace 𝔸] (A B : 𝔸) :
    (fun z : ℂ ↦
      (orderThreeFourStageSCScheme.complexStepOp A B z - exactComplexStepOp A B z) -
        (z ^ 4) • orderThreeFourStageJet4Err A B) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
  set b0 := qω (1 / 8) (-1 / 24); set b1 := qω (3 / 8) (1 / 8)
  set b2 := qω (3 / 8) (-1 / 8); set b3 := qω (1 / 8) (1 / 24); set a1 := qω (1 / 3) 0
  have hstep : ∀ z : ℂ, orderThreeFourStageSCScheme.complexStepOp A B z =
      ((NormedSpace.exp ((b3 * z) • B) * NormedSpace.exp ((a1 * z) • A) *
        NormedSpace.exp ((b2 * z) • B)) * NormedSpace.exp ((a1 * z) • A)) *
      (NormedSpace.exp ((b1 * z) • B) * NormedSpace.exp ((a1 * z) • A) *
        NormedSpace.exp ((b0 * z) • B)) := fun z ↦ by
    rw [SplittingScheme.complexStepOp_four]
    simp only [orderThreeFourStageSCScheme_a_zero, orderThreeFourStageSCScheme_a_one,
      orderThreeFourStageSCScheme_a_two, orderThreeFourStageSCScheme_a_three,
      orderThreeFourStageSCScheme_b_zero, orderThreeFourStageSCScheme_b_one,
      orderThreeFourStageSCScheme_b_two, orderThreeFourStageSCScheme_b_three,
      zero_mul, zero_smul, NormedSpace.exp_zero, mul_one]
    have hb0 : 1 / 8 - Complex.I * (Real.sqrt 3 : ℂ) / 24 = b0 := by dsimp [b0, qω]; ring
    have hb1 : 3 / 8 + Complex.I * (Real.sqrt 3 : ℂ) / 8 = b1 := by dsimp [b1, qω]; ring
    have hb2 : 3 / 8 - Complex.I * (Real.sqrt 3 : ℂ) / 8 = b2 := by dsimp [b2, qω]; ring
    have hb3 : 1 / 8 + Complex.I * (Real.sqrt 3 : ℂ) / 24 = b3 := by dsimp [b3, qω]; ring
    have ha1 : (1 / 3 : ℂ) = a1 := by dsimp [a1, qω]; ring
    rw [hb3, hb2, hb1, hb0, ha1]; simp only [mul_assoc]
  have hL : (fun z : ℂ ↦
      NormedSpace.exp ((b3 * z) • B) * NormedSpace.exp ((a1 * z) • A) *
        NormedSpace.exp ((b2 * z) • B) -
      jet4Poly' 1 (qω (1 / 3) 0 • A + qω (1 / 2) (-1 / 12) • B)
        (qω (1 / 18) 0 • (A * A) + qω (11 / 96) (-1 / 24) • (B * B) +
          qω (1 / 8) (-1 / 24) • (A * B) + qω (1 / 24) (1 / 72) • (B * A))
        (qω (1 / 162) 0 • (A * (A * A)) + qω (1 / 64) (-35 / 3456) • (B * (B * B)) +
          qω (1 / 48) (-1 / 144) • (A * (A * B)) + qω (1 / 64) (-1 / 64) • (A * (B * B)) +
          qω (1 / 144) (1 / 432) • (B * (A * A)) + qω (1 / 576) (1 / 576) • (B * (B * A)) +
          qω (1 / 48) 0 • (B * (A * B)))
        (qω (1 / 1944) 0 • (A * (A * (A * A)))
          + qω (73 / 55296) (-11 / 6912) • (B * (B * (B * B)))
          + qω (1 / 432) (-1 / 1296) • (A * (A * (A * B)))
          + qω (1 / 384) (-1 / 384) • (A * (A * (B * B)))
          + qω 0 (-1 / 384) • (A * (B * (B * B)))
          + qω (1 / 1296) (1 / 3888) • (B * (A * (A * A)))
          + qω (1 / 288) 0 • (B * (A * (A * B)))
          + qω (1 / 256) (-1 / 768) • (B * (A * (B * B)))
          + qω (1 / 3456) (1 / 3456) • (B * (B * (A * A)))
          + qω (1 / 768) (1 / 2304) • (B * (B * (A * B)))
          + qω 0 (1 / 10368) • (B * (B * (B * A)))) z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    refine jet4'_congr (jet4'_bab b3 a1 b2 A B) rfl ?_ ?_ ?_ ?_
    all_goals
      simp only [b3, a1, b2, qω_add, qω_mul, qω_pow_two, qω_pow_three, qω_pow_four, qω_div]
      norm_num
  have hR : (fun z : ℂ ↦
      NormedSpace.exp ((b1 * z) • B) * NormedSpace.exp ((a1 * z) • A) *
        NormedSpace.exp ((b0 * z) • B) -
      jet4Poly' 1 (qω (1 / 3) 0 • A + qω (1 / 2) (1 / 12) • B)
        (qω (1 / 18) 0 • (A * A) + qω (11 / 96) (1 / 24) • (B * B) +
          qω (1 / 24) (-1 / 72) • (A * B) + qω (1 / 8) (1 / 24) • (B * A))
        (qω (1 / 162) 0 • (A * (A * A)) + qω (1 / 64) (35 / 3456) • (B * (B * B)) +
          qω (1 / 144) (-1 / 432) • (A * (A * B)) + qω (1 / 576) (-1 / 576) • (A * (B * B)) +
          qω (1 / 48) (1 / 144) • (B * (A * A)) + qω (1 / 64) (1 / 64) • (B * (B * A)) +
          qω (1 / 48) 0 • (B * (A * B)))
        (qω (1 / 1944) 0 • (A * (A * (A * A)))
          + qω (73 / 55296) (11 / 6912) • (B * (B * (B * B)))
          + qω (1 / 1296) (-1 / 3888) • (A * (A * (A * B)))
          + qω (1 / 3456) (-1 / 3456) • (A * (A * (B * B)))
          + qω 0 (-1 / 10368) • (A * (B * (B * B)))
          + qω (1 / 432) (1 / 1296) • (B * (A * (A * A)))
          + qω (1 / 288) 0 • (B * (A * (A * B)))
          + qω (1 / 768) (-1 / 2304) • (B * (A * (B * B)))
          + qω (1 / 384) (1 / 384) • (B * (B * (A * A)))
          + qω (1 / 256) (1 / 768) • (B * (B * (A * B)))
          + qω 0 (1 / 384) • (B * (B * (B * A)))) z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    refine jet4'_congr (jet4'_bab b1 a1 b0 A B) rfl ?_ ?_ ?_ ?_
    all_goals
      simp only [b1, a1, b0, qω_add, qω_mul, qω_pow_two, qω_pow_three, qω_pow_four, qω_div]
      norm_num
  have hp2 : ∀ X : 𝔸, X ^ 2 = X * X := fun X ↦ sq X
  have hp3 : ∀ X : 𝔸, X ^ 3 = X * (X * X) := fun X ↦ by rw [pow_succ, sq, mul_assoc]
  have hp4 : ∀ X : 𝔸, X ^ 4 = X * (X * (X * X)) := fun X ↦ by rw [pow_succ', hp3]
  have hM : (fun z : ℂ ↦ NormedSpace.exp ((a1 * z) • A) -
      jet4Poly' 1 (qω (1 / 3) 0 • A) (qω (1 / 18) 0 • (A * A))
        (qω (1 / 162) 0 • (A * (A * A))) (qω (1 / 1944) 0 • (A * (A * (A * A)))) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) :=
    jet4'_congr (jet4'_comp_mul a1 (exp_smul_sub_jet4'_isBigO A)) rfl rfl
      (by rw [hp2, smul_smul]; dsimp [a1, qω]; norm_num)
      (by rw [hp3, smul_smul]; dsimp [a1, qω]; norm_num)
      (by rw [hp4, smul_smul]; dsimp [a1, qω]; norm_num)
  have hLM : (fun z : ℂ ↦
      (NormedSpace.exp ((b3 * z) • B) * NormedSpace.exp ((a1 * z) • A) *
        NormedSpace.exp ((b2 * z) • B)) * NormedSpace.exp ((a1 * z) • A) -
      jet4Poly' 1 (qω (2 / 3) 0 • A + qω (1 / 2) (-1 / 12) • B)
        (qω (2 / 9) 0 • (A * A) + qω (11 / 96) (-1 / 24) • (B * B) +
          qω (1 / 8) (-1 / 24) • (A * B) + qω (5 / 24) (-1 / 72) • (B * A))
        (qω (4 / 81) 0 • (A * (A * A)) + qω (1 / 64) (-35 / 3456) • (B * (B * B)) +
          qω (1 / 48) (-1 / 144) • (A * (A * B)) + qω (1 / 24) (-1 / 72) • (A * (B * A)) +
          qω (1 / 64) (-1 / 64) • (A * (B * B)) + qω (7 / 144) (1 / 432) • (B * (A * A)) +
          qω (1 / 48) 0 • (B * (A * B)) + qω (23 / 576) (-7 / 576) • (B * (B * A)))
        (qω (2 / 243) 0 • (A * (A * (A * A)))
          + qω (73 / 55296) (-11 / 6912) • (B * (B * (B * B)))
          + qω (1 / 432) (-1 / 1296) • (A * (A * (A * B)))
          + qω (1 / 144) (-1 / 432) • (A * (A * (B * A)))
          + qω (1 / 384) (-1 / 384) • (A * (A * (B * B)))
          + qω (1 / 144) (-1 / 432) • (A * (B * (A * A)))
          + qω (1 / 192) (-1 / 192) • (A * (B * (B * A)))
          + qω 0 (-1 / 384) • (A * (B * (B * B)))
          + qω (11 / 1296) (5 / 3888) • (B * (A * (A * A)))
          + qω (1 / 288) 0 • (B * (A * (A * B)))
          + qω (1 / 144) 0 • (B * (A * (B * A)))
          + qω (1 / 256) (-1 / 768) • (B * (A * (B * B)))
          + qω (25 / 3456) (-5 / 3456) • (B * (B * (A * A)))
          + qω (1 / 768) (1 / 2304) • (B * (B * (A * B)))
          + qω (1 / 192) (-17 / 5184) • (B * (B * (B * A)))) z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    refine jet4'_congr (jet4'_mul hL hM) (one_mul 1) ?_ ?_ ?_ ?_
    all_goals
      simp only [one_mul, mul_one, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_add, mul_assoc, qω_mul]
      dsimp only [qω]
      module
  have hS : (fun z : ℂ ↦ orderThreeFourStageSCScheme.complexStepOp A B z -
      jet4Poly' 1 (A + B) ((1 / 2 : ℂ) • (A + B) ^ 2) ((1 / 6 : ℂ) • (A + B) ^ 3)
        ((1 / 24 : ℂ) • (A + B) ^ 4 + orderThreeFourStageJet4Err A B) z) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 5) := by
    refine (jet4'_congr (jet4'_mul hLM hR) (one_mul 1) ?_ ?_ ?_ ?_).congr'
      (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [← hstep z]) Filter.EventuallyEq.rfl
    all_goals
      try rw [orderThreeFourStageJet4Err, eval_wordE31, eval_wordE32]
      simp only [hp4, hp3, hp2, one_mul, mul_one, add_mul, mul_add, sub_mul, mul_sub,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub, mul_assoc, qω_mul]
      dsimp only [qω]
      module
  have hE : (fun z : ℂ ↦ exactComplexStepOp A B z -
      jet4Poly' 1 (A + B) ((1 / 2 : ℂ) • (A + B) ^ 2) ((1 / 6 : ℂ) • (A + B) ^ 3)
        ((1 / 24 : ℂ) • (A + B) ^ 4) z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 5) := by
    simpa [exactComplexStepOp_def] using exp_smul_sub_jet4'_isBigO (A + B)
  exact (hS.sub hE).congr' (Filter.Eventually.of_forall fun z ↦ by
    simp only [jet4Poly', smul_add]; abel) Filter.EventuallyEq.rfl

end BanachJet4

/-- The $4$-stage symmetric-conjugate scheme `orderThreeFourStageSCScheme` achieves classical
nonstiff order three in any complete normed $\mathbb{C}$-algebra. -/
theorem orderThreeFourStageSCScheme_hasClassicalOrderOn_three {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    orderThreeFourStageSCScheme.HasClassicalOrderOn A B 3 := by
  rw [SplittingScheme.hasClassicalOrderOn_iff]
  have h54 : (fun z : ℂ ↦ z ^ 5) =O[𝓝 0] (fun z : ℂ ↦ z ^ 4) := by
    simpa using isBigO_zpow_smul' (𝔸 := ℂ) (m := 5) (k := 4) (by decide) 1
  have hsub : (fun z : ℂ ↦ orderThreeFourStageSCScheme.complexStepOp A B z -
      exactComplexStepOp A B z) =O[𝓝 0] (fun z : ℂ ↦ z ^ 4) := by
    simpa [sub_add_cancel] using ((orderThreeFourStageSCScheme_error_jet4 A B).trans h54).add
      (isBigO_zpow_smul' (m := 4) (k := 4) le_rfl (orderThreeFourStageJet4Err A B))
  refine ((hsub.comp_tendsto
      (by simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := 0))).trans
      (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ by simp))).congr'
    (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  simp [SplittingScheme.localErrorOp_def, SplittingScheme.stepOp_def, exactStepOp_def]

/-- Exact leading $h^4$ imaginary-part asymptotics of the $(0, 1)$ entry of the local error matrix
of `orderThreeFourStageSCScheme` on `(degenerateSpectrumMatA, degenerateSpectrumMatB)`:
$\mathrm{Im}((\mathcal{L}_h)_{0,1}) = -\frac{5\sqrt{3}}{1728} h^4 + \mathcal{O}(h^5)$. -/
theorem orderThreeFourStageSCScheme_localErrorOp_im_zero_one_isBigO :
    let Ac := degenerateSpectrumMatA.map Complex.ofReal
    let Bc := degenerateSpectrumMatB.map Complex.ofReal
    (fun h : ℝ ↦ ((orderThreeFourStageSCScheme.localErrorOp Ac Bc h) 0 1).im -
      (-(5 * Real.sqrt 3 / 1728)) * h ^ 4) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  dsimp only; set A := degenerateSpectrumMatA; set B := degenerateSpectrumMatB
  set Ac := A.map Complex.ofReal; set Bc := B.map Complex.ofReal
  have hjet_real : (fun h : ℝ ↦ orderThreeFourStageSCScheme.localErrorOp Ac Bc h -
      ((h : ℂ) ^ 4) • orderThreeFourStageJet4Err Ac Bc) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    refine (((orderThreeFourStageSCScheme_error_jet4 Ac Bc).comp_tendsto
        (by simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := 0))).trans
        (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ by simp))).congr'
      (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
    simp [SplittingScheme.localErrorOp_def, SplittingScheme.stepOp_def, exactStepOp_def]
  have hentry : (orderThreeFourStageJet4Err Ac Bc 0 1).im = -(5 * Real.sqrt 3 / 1728) := by
    let ψ : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ :=
      RingHom.mapMatrix Complex.ofRealHom
    have hψ_eval : ∀ w : LieBracketWord, w.eval Ac Bc = ψ (w.eval A B) := fun w ↦ by
      induction w with | genA => rfl | genB => rfl | bracket _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    let W : Matrix (Fin 3) (Fin 3) ℝ :=
      (1 / 648 : ℝ) • (A * wordE31.eval A B - wordE31.eval A B * A) +
        (1 / 288 : ℝ) • (A * wordE32.eval A B - wordE32.eval A B * A) +
        (7 / 3456 : ℝ) • (B * wordE32.eval A B - wordE32.eval A B * B)
    have hW01 : W 0 1 = 5 / 1728 := by
      dsimp only [W, A, B]
      rw [eval_wordE31, eval_wordE32, degenerateSpectrumMatA_def, degenerateSpectrumMatB_def]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, smul_eq_mul]
      norm_num
    have hψ_smul : ∀ (r : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ), ψ (r • M) = (r : ℂ) • ψ M :=
      fun r M ↦ by ext i j; simp [ψ]
    have herr_eq : orderThreeFourStageJet4Err Ac Bc = -(Complex.I * (Real.sqrt 3 : ℂ)) • ψ W := by
      rw [orderThreeFourStageJet4Err, hψ_eval wordE31, hψ_eval wordE32]
      have hψA : Ac = ψ A := rfl; have hψB : Bc = ψ B := rfl
      rw [hψA, hψB]; dsimp only [W]; simp only [map_add, map_sub, map_mul, hψ_smul]; norm_num
    rw [herr_eq]; change (-(Complex.I * (Real.sqrt 3 : ℂ)) * (W 0 1 : ℂ)).im = _
    rw [hW01]; simp; ring
  refine (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)).trans hjet_real
  rw [one_mul, Real.norm_eq_abs]
  have him : ((orderThreeFourStageSCScheme.localErrorOp Ac Bc h -
      ((h : ℂ) ^ 4) • orderThreeFourStageJet4Err Ac Bc) 0 1).im =
      ((orderThreeFourStageSCScheme.localErrorOp Ac Bc h) 0 1).im -
        (-(5 * Real.sqrt 3 / 1728)) * h ^ 4 := by
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_pow, Complex.sub_im,
      Complex.im_ofReal_mul, hentry, mul_comm]
  rw [← him]; exact (Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm _ 0 1)

private lemma norm_exp_add_sub_exp_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (x y : 𝔸) :
    ‖NormedSpace.exp (x + y) - NormedSpace.exp x - y‖ ≤
      Real.exp (‖x‖ + ‖y‖) * ((‖x‖ + ‖y‖) * ‖y‖) := by
  have hdiff : HasSum (fun k : ℕ ↦ (k !⁻¹ : ℚ) • ((x + y) ^ k - x ^ k))
      (NormedSpace.exp (x + y) - NormedSpace.exp x) := by
    simpa only [smul_sub] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (x + y)).sub
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) x)
  rw [← hasSum_nat_add_iff' 2] at hdiff
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    sub_self, smul_zero, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    add_sub_cancel_left] at hdiff
  have hreal : HasSum (fun k : ℕ ↦ ((k !⁻¹ : ℝ) * (‖x‖ + ‖y‖) ^ k) * ((‖x‖ + ‖y‖) * ‖y‖))
      (Real.exp (‖x‖ + ‖y‖) * ((‖x‖ + ‖y‖) * ‖y‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖x‖ + ‖y‖)).mul_right ((‖x‖ + ‖y‖) * ‖y‖)
  rw [← hdiff.tsum_eq]; refine tsum_of_norm_bounded hreal fun k ↦ ?_
  rw [norm_smul, ← Rat.norm_cast_real]
  have hfac : ‖(((k + 2)!⁻¹ : ℚ) : ℝ)‖ = ((k + 2)! : ℝ)⁻¹ := by
    rw [Rat.cast_inv, Rat.cast_natCast, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hpow : ‖(x + y) ^ (k + 2) - x ^ (k + 2)‖ ≤
      (↑(k + 2) : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1) * ‖y‖ := by
    simpa using NormedSpace.norm_add_pow_sub_pow_le x y (k + 2)
  have hcancel : ((k + 2)! : ℝ)⁻¹ * (↑(k + 2) : ℝ) = ((k + 1)! : ℝ)⁻¹ := by
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul, mul_inv, mul_comm ((↑(k + 2) : ℝ)⁻¹),
      inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega))]
  have hfac_le : ((k + 1)! : ℝ)⁻¹ ≤ (k ! : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k)))
  calc ‖(((k + 2)!⁻¹ : ℚ) : ℝ)‖ * ‖(x + y) ^ (k + 2) - x ^ (k + 2)‖
      ≤ ((k + 2)! : ℝ)⁻¹ * ((↑(k + 2) : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1) * ‖y‖) := by
        rw [hfac]; exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (((k + 2)! : ℝ)⁻¹ * (↑(k + 2) : ℝ)) * ((‖x‖ + ‖y‖) ^ (k + 1) * ‖y‖) := by ring
    _ ≤ (k ! : ℝ)⁻¹ * ((‖x‖ + ‖y‖) ^ (k + 1) * ‖y‖) := by
        rw [hcancel]; exact mul_le_mul_of_nonneg_right hfac_le (by positivity)
    _ = ((k !⁻¹ : ℝ) * (‖x‖ + ‖y‖) ^ k) * ((‖x‖ + ‖y‖) * ‖y‖) := by rw [pow_succ]; ring

private lemma norm_unitary_le_one' {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma isBigO_entry_of_matrix {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {l : Filter ℝ} {M : ℝ → Matrix n n 𝕜} {g : ℝ → ℝ} (hM : M =O[l] g) (i j : n) :
    (fun h : ℝ ↦ M h i j) =O[l] g :=
  (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ by
    rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm (M h) i j)).trans hM

private lemma isBigO_hpow_mono {l : Filter ℝ} (hl : l ≤ 𝓝 0) {m k : ℕ} (hmk : k ≤ m) :
    (fun h : ℝ ↦ h ^ m) =O[l] (fun h : ℝ ↦ h ^ k) := by
  refine (IsBigO.of_bound 1 ?_).mono hl
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg h) hh)

/-- **Counterexample to $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$ without simple spectrum**: for the
third-order ($p = 3$) symmetric-conjugate positive-real-part scheme `orderThreeFourStageSCScheme`
applied to the $3 \times 3$ strictly negative-definite real symmetric matrices
`degenerateSpectrumMatA` and `degenerateSpectrumMatB` (whose sum $\mathrm{diag}(-10, -10, -2)$ has
a double eigenvalue $-10$), no punctured-neighborhood unitary diagonalization
$H_h = U_h D_h U_h^{\mathsf{H}}$ satisfies $\mathrm{Im}(U_h) = \mathcal{O}(h^3)$ as $h \to 0$. -/
theorem not_exists_unitary_diag_imPart_isBigO_degenerateSpectrum :
    ¬ ∃ (U : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (d : ℝ → Fin 3 → ℝ),
      (∀ᶠ h in 𝓝[≠] (0 : ℝ), U h ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
        orderThreeFourStageSCScheme.effectiveGenerator
          degenerateSpectrumMatA degenerateSpectrumMatB h =
          U h * (Matrix.diagonal (d h)).map Complex.ofReal * (U h)ᴴ) ∧
      (fun h : ℝ ↦ Matrix.of fun i j ↦ (U h i j).im) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := .restrictScalars ℚ ℂ _
  rintro ⟨U, d, hUd, himO⟩
  set S := orderThreeFourStageSCScheme
  set A := degenerateSpectrumMatA; set B := degenerateSpectrumMatB
  set Ac := A.map Complex.ofReal; set Bc := B.map Complex.ofReal
  have hS := orderThreeFourStageSCScheme_isSymmetricConjugate
  have hcons := orderThreeFourStageSCScheme_isConsistent
  have hA := degenerateSpectrumMatA_isSymm; have hB := degenerateSpectrumMatB_isSymm
  have hord := orderThreeFourStageSCScheme_hasClassicalOrderOn_three Ac Bc
  obtain ⟨hR_O, hK_O⟩ := S.effectiveSymmError_and_skewError_isBigO_of_odd hS hcons hA hB
    (by decide : Odd 3) hord
  set l := 𝓝[≠] (0 : ℝ); have hl : l ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hUim : ∀ i j : Fin 3, (fun h : ℝ ↦ (U h i j).im) =O[l] (fun h : ℝ ↦ h ^ 3) := fun i j ↦
    (isBigO_entry_of_matrix himO i j).mono hl
  have hUre : ∀ i j : Fin 3,
      (fun h : ℝ ↦ (U h i j).re) =O[l] (fun _ : ℝ ↦ (1 : ℝ)) := fun i j ↦ by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hUd] with h ⟨hU, _⟩
    rw [norm_one, mul_one, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      ((Matrix.norm_apply_le_l2_opNorm (U h) i j).trans (norm_unitary_le_one' hU))
  have hRe_O : ∀ i m : Fin 3,
      (fun h : ℝ ↦ S.effectiveSymmError A B h i m) =O[l] (fun h : ℝ ↦ h ^ 4) :=
    fun i m ↦ (isBigO_entry_of_matrix hR_O i m).mono hl
  have hKe_O : ∀ i m : Fin 3,
      (fun h : ℝ ↦ S.effectiveSkewError A B h i m) =O[l] (fun h : ℝ ↦ h ^ 3) :=
    fun i m ↦ (isBigO_entry_of_matrix hK_O i m).mono hl
  have hshift_re : ∀ (i : Fin 3), (i = 0 ∨ i = 1) → ∀ k : Fin 3,
      (fun h : ℝ ↦ (U h i k).re * (d h k + 10)) =O[l] (fun h : ℝ ↦ h ^ 4) := by
    intro i hi k
    have hterm_O : ∀ m : Fin 3, (fun h : ℝ ↦
        S.effectiveSymmError A B h i m * (U h m k).re -
          S.effectiveSkewError A B h i m * (U h m k).im) =O[l] (fun h : ℝ ↦ h ^ 4) := fun m ↦ by
      have ht1 : (fun h : ℝ ↦ S.effectiveSymmError A B h i m * (U h m k).re) =O[l]
          (fun h : ℝ ↦ h ^ 4) := by simpa using (hRe_O i m).mul (hUre m k)
      have ht2 : (fun h : ℝ ↦ S.effectiveSkewError A B h i m * (U h m k).im) =O[l]
          (fun h : ℝ ↦ h ^ 4) :=
        (((hKe_O i m).mul (hUim m k)).congr' Filter.EventuallyEq.rfl
          (Filter.Eventually.of_forall fun h ↦ by ring)).trans
          (isBigO_hpow_mono hl (by decide : 4 ≤ 6))
      exact ht1.sub ht2
    have hsum_O : (fun h : ℝ ↦ ∑ m : Fin 3, (S.effectiveSymmError A B h i m * (U h m k).re -
        S.effectiveSkewError A B h i m * (U h m k).im)) =O[l] (fun h : ℝ ↦ h ^ 4) := by
      simpa only [Fin.sum_univ_three] using ((hterm_O 0).add (hterm_O 1)).add (hterm_O 2)
    refine hsum_O.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hUd] with h ⟨hU, hdiag⟩
    have hHU : S.effectiveGenerator A B h * U h =
        U h * (Matrix.diagonal (d h)).map Complex.ofReal := by
      have hUU : (U h)ᴴ * U h = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hU
      calc S.effectiveGenerator A B h * U h
          = U h * (Matrix.diagonal (d h)).map Complex.ofReal * ((U h)ᴴ * U h) := by
            rw [hdiag]; simp only [mul_assoc]
        _ = U h * (Matrix.diagonal (d h)).map Complex.ofReal := by rw [hUU, mul_one]
    have hik := congr_arg Complex.re (congr_fun₂ hHU i k)
    have hrhs : ((U h * (Matrix.diagonal (d h)).map Complex.ofReal) i k).re =
        (U h i k).re * d h k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [hmk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hlhs : ((S.effectiveGenerator A B h * U h) i k).re =
        -10 * (U h i k).re + ∑ m : Fin 3,
          (S.effectiveSymmError A B h i m * (U h m k).re -
            S.effectiveSkewError A B h i m * (U h m k).im) := by
      rw [Matrix.mul_apply, Complex.re_sum]
      have hterm : ∀ m : Fin 3, (S.effectiveGenerator A B h i m * U h m k).re =
          (A + B) i m * (U h m k).re +
            (S.effectiveSymmError A B h i m * (U h m k).re -
              S.effectiveSkewError A B h i m * (U h m k).im) := fun m ↦ by
        have hre : (S.effectiveGenerator A B h i m).re =
            (A + B) i m + S.effectiveSymmError A B h i m := by
          simp [SplittingScheme.effectiveSymmError_def]
        have him : (S.effectiveGenerator A B h i m).im = S.effectiveSkewError A B h i m := rfl
        rw [Complex.mul_re, hre, him]; ring
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1
      rw [degenerateSpectrumMatA_add_B_eq]
      rcases hi with rfl | rfl <;> simp [Fin.sum_univ_three]
    rw [hlhs, hrhs] at hik; linarith
  have hK01_O4 : (fun h : ℝ ↦ S.effectiveSkewError A B h 0 1) =O[l] (fun h : ℝ ↦ h ^ 4) := by
    have hterm_O : ∀ k : Fin 3, (fun h : ℝ ↦
        (U h 0 k).im * ((U h 1 k).re * (d h k + 10)) -
          ((U h 0 k).re * (d h k + 10)) * (U h 1 k).im) =O[l] (fun h : ℝ ↦ h ^ 4) := fun k ↦ by
      have ht1 : (fun h : ℝ ↦ (U h 0 k).im * ((U h 1 k).re * (d h k + 10))) =O[l]
          (fun h : ℝ ↦ h ^ 4) :=
        (((hUim 0 k).mul (hshift_re 1 (Or.inr rfl) k)).congr' Filter.EventuallyEq.rfl
          (Filter.Eventually.of_forall fun h ↦ by ring)).trans
          (isBigO_hpow_mono hl (by decide : 4 ≤ 7))
      have ht2 : (fun h : ℝ ↦ ((U h 0 k).re * (d h k + 10)) * (U h 1 k).im) =O[l]
          (fun h : ℝ ↦ h ^ 4) :=
        (((hshift_re 0 (Or.inl rfl) k).mul (hUim 1 k)).congr' Filter.EventuallyEq.rfl
          (Filter.Eventually.of_forall fun h ↦ by ring)).trans
          (isBigO_hpow_mono hl (by decide : 4 ≤ 7))
      exact ht1.sub ht2
    have hsum_O : (fun h : ℝ ↦ ∑ k : Fin 3,
        ((U h 0 k).im * ((U h 1 k).re * (d h k + 10)) -
          ((U h 0 k).re * (d h k + 10)) * (U h 1 k).im)) =O[l] (fun h : ℝ ↦ h ^ 4) := by
      simpa only [Fin.sum_univ_three] using ((hterm_O 0).add (hterm_O 1)).add (hterm_O 2)
    refine hsum_O.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hUd] with h ⟨hU, hdiag⟩
    have horth01 : ∑ k : Fin 3, U h 0 k * star (U h 1 k) = 0 := by
      have hUU' : U h * (U h)ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem hU
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congr_fun₂ hUU' 0 1
    have hH01 : S.effectiveGenerator A B h 0 1 =
        ∑ k : Fin 3, U h 0 k * ((d h k + 10 : ℝ) : ℂ) * star (U h 1 k) := by
      have hd01 : (U h * (Matrix.diagonal (d h)).map Complex.ofReal * (U h)ᴴ) 0 1 =
          ∑ k : Fin 3, U h 0 k * (d h k : ℂ) * star (U h 1 k) := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.conjTranspose_apply, Matrix.mul_apply, Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [hmk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hdiag, hd01]
      have hzero : ∑ k : Fin 3, U h 0 k * (10 : ℂ) * star (U h 1 k) = 0 := by
        calc ∑ k : Fin 3, U h 0 k * (10 : ℂ) * star (U h 1 k)
            = (10 : ℂ) * ∑ k : Fin 3, U h 0 k * star (U h 1 k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 0 := by rw [horth01, mul_zero]
      calc ∑ k : Fin 3, U h 0 k * (d h k : ℂ) * star (U h 1 k)
          = ∑ k : Fin 3, U h 0 k * (d h k : ℂ) * star (U h 1 k) +
              ∑ k : Fin 3, U h 0 k * (10 : ℂ) * star (U h 1 k) := by rw [hzero, add_zero]
        _ = ∑ k : Fin 3, U h 0 k * ((d h k + 10 : ℝ) : ℂ) * star (U h 1 k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    have him01 := congr_arg Complex.im hH01
    change _ = (S.effectiveGenerator A B h 0 1).im
    rw [him01, Complex.im_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  set AB_C : Matrix (Fin 3) (Fin 3) ℂ := (A + B).map Complex.ofReal
  set X : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun h ↦ (h : ℂ) • AB_C
  set Y : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun h ↦ (h : ℂ) • (S.effectiveGenerator A B h - AB_C)
  have hY_O4 : Y =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp
      ((S.hasClassicalOrderOn_iff_effectiveGenerator_isBigO hS hA hB 3).mp hord)
    refine IsBigO.of_bound (max C 0) ?_
    filter_upwards [hC] with h hh
    rw [Real.norm_eq_abs, abs_pow] at hh ⊢
    rw [show ‖Y h‖ = |h| * ‖S.effectiveGenerator A B h - AB_C‖ by
      simp [Y, norm_smul, Real.norm_eq_abs]]
    calc |h| * ‖S.effectiveGenerator A B h - AB_C‖
        ≤ |h| * (max C 0 * |h| ^ 3) := mul_le_mul_of_nonneg_left
          (hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (abs_nonneg h)
      _ = max C 0 * |h| ^ 4 := by ring
  have hdiff_Y : (fun h : ℝ ↦ S.localErrorOp Ac Bc h - Y h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp hY_O4; set M := max C 0
    refine IsBigO.of_bound (Real.exp (‖AB_C‖ + M) * (‖AB_C‖ + M) * M) ?_
    filter_upwards [hC, Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh hball
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
    rw [Real.norm_eq_abs, abs_pow] at hh ⊢
    have hY_le : ‖Y h‖ ≤ M * |h| ^ 4 :=
      hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hY_bdd : ‖Y h‖ ≤ M :=
      hY_le.trans (mul_le_of_le_one_right (le_max_right _ _) (pow_le_one₀ (abs_nonneg h) hball))
    have hX_le : ‖X h‖ ≤ ‖AB_C‖ * |h| := by simp [X, norm_smul, Real.norm_eq_abs, mul_comm]
    have hX_bdd : ‖X h‖ ≤ ‖AB_C‖ := hX_le.trans (mul_le_of_le_one_right (norm_nonneg _) hball)
    have hXY_sum : ‖X h‖ + ‖Y h‖ ≤ (‖AB_C‖ + M) * |h| := by
      have h41 : |h| ^ 4 ≤ |h| := by
        calc |h| ^ 4 = |h| * |h| ^ 3 := by ring
          _ ≤ |h| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg h) hball) (abs_nonneg h)
          _ = |h| := mul_one _
      nlinarith [le_max_right C 0]
    have hloc_eq :
        S.localErrorOp Ac Bc h = NormedSpace.exp (X h + Y h) - NormedSpace.exp (X h) := by
      have hAB_eq : Ac + Bc = AB_C := by ext i j; simp [Ac, Bc, AB_C]
      have hXY : X h + Y h = (h : ℂ) • S.effectiveGenerator A B h := by
        dsimp [X, Y]; rw [← smul_add, add_sub_cancel]
      rw [SplittingScheme.localErrorOp_def, ← SplittingScheme.matStepOp_def,
        ← S.exp_smul_effectiveGenerator hS hA hB h, hXY, exactStepOp_def, exactComplexStepOp_def,
        hAB_eq]
    rw [hloc_eq]
    calc ‖NormedSpace.exp (X h + Y h) - NormedSpace.exp (X h) - Y h‖
        ≤ Real.exp (‖X h‖ + ‖Y h‖) * ((‖X h‖ + ‖Y h‖) * ‖Y h‖) :=
          norm_exp_add_sub_exp_sub_le (X h) (Y h)
      _ ≤ Real.exp (‖AB_C‖ + M) * (((‖AB_C‖ + M) * |h|) * (M * |h| ^ 4)) := by gcongr
      _ = Real.exp (‖AB_C‖ + M) * (‖AB_C‖ + M) * M * |h| ^ 5 := by ring
  have him_diff : (fun h : ℝ ↦ ((S.localErrorOp Ac Bc h) 0 1).im -
      h * S.effectiveSkewError A B h 0 1) =O[l] (fun h : ℝ ↦ h ^ 5) := by
    refine ((IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)).trans hdiff_Y).mono hl
    rw [one_mul, Real.norm_eq_abs]
    have himY : ((S.localErrorOp Ac Bc h - Y h) 0 1).im =
        ((S.localErrorOp Ac Bc h) 0 1).im - h * S.effectiveSkewError A B h 0 1 := by
      simp [Y, AB_C, SplittingScheme.effectiveSkewError_def]
    rw [← himY]; exact (Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm _ 0 1)
  have hhK_O5 : (fun h : ℝ ↦ h * S.effectiveSkewError A B h 0 1) =O[l] (fun h : ℝ ↦ h ^ 5) :=
    ((isBigO_refl (fun h : ℝ ↦ h) l).mul hK01_O4).congr' Filter.EventuallyEq.rfl
      (Filter.Eventually.of_forall fun h ↦ by ring)
  have hloc_O5 : (fun h : ℝ ↦ ((S.localErrorOp Ac Bc h) 0 1).im) =O[l] (fun h : ℝ ↦ h ^ 5) := by
    simpa [sub_add_cancel] using him_diff.add hhK_O5
  have hlead_O5 : (fun h : ℝ ↦ (-(5 * Real.sqrt 3 / 1728)) * h ^ 4) =O[l] (fun h : ℝ ↦ h ^ 5) :=
    (hloc_O5.sub (orderThreeFourStageSCScheme_localErrorOp_im_zero_one_isBigO.mono hl)).congr'
      (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring) Filter.EventuallyEq.rfl
  obtain ⟨C, hC⟩ := isBigO_iff.mp hlead_O5; rw [eventually_nhdsWithin_iff] at hC
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  set c : ℝ := 5 * Real.sqrt 3 / 1728; have hc_pos : 0 < c := by dsimp [c]; positivity
  set K : ℝ := max C 1; have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  set t : ℝ := min (δ / 2) (c / (2 * K))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos hc_pos (mul_pos two_pos hK_pos))
  have hb := hball (show dist t 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)) ht_pos.ne'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc_pos, abs_pow, abs_pow,
    abs_of_pos ht_pos] at hb
  have hc_le : c ≤ K * t := le_of_mul_le_mul_right (hb.trans (by
    calc C * t ^ 5 ≤ K * t ^ 5 := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      _ = (K * t) * t ^ 4 := by ring)) (pow_pos ht_pos 4)
  have hKt_le : K * t ≤ c / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  linarith

private lemma norm_matrix_le_sum_norm_entry {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (M : Matrix n n 𝕜) : ‖M‖ ≤ ∑ i : n, ∑ j : n, ‖M i j‖ := by
  have hsingle : ∀ (i j : n) (c : 𝕜), ‖Matrix.single i j c‖ ≤ ‖c‖ := fun i j c ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ ?_
    rw [← WithLp.toLp_ofLp (p := 2) x, Matrix.toEuclideanCLM_toLp]
    have hmv : Matrix.single i j c *ᵥ x.ofLp = Pi.single i (c * x.ofLp j) := by
      ext k; simp only [Matrix.mulVec, dotProduct, Matrix.single, Pi.single_apply, Matrix.of_apply]
      by_cases hki : i = k
      · subst hki; simp
      · simp [hki, Ne.symm hki]
    rw [hmv, PiLp.toLp_single, PiLp.norm_single, norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg c)
  have hM : M = ∑ i : n, ∑ j : n, Matrix.single i j (M i j) := by
    ext i j; simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by
        change (if a = i ∧ b = j then M a b else 0) = 0
        split_ifs with h
        · exact absurd h.1 hai
        · rfl
    · intro hi; exact absurd (Finset.mem_univ i) hi
  conv_lhs => rw [hM]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hsingle i j (M i j)))

/-- **Counterexample to $U_h = U_0 + \mathcal{O}(h^p)$ without simple spectrum**: for the
third-order ($p = 3$) symmetric-conjugate positive-real-part scheme `orderThreeFourStageSCScheme`
applied to `degenerateSpectrumMatA` and `degenerateSpectrumMatB`, no real matrix $U_0 \in
\mathbb{R}^{3 \times 3}$ and punctured-neighborhood unitary diagonalization
$H_h = U_h D_h U_h^{\mathsf{H}}$ satisfy $U_h - U_0 = \mathcal{O}(h^3)$ as $h \to 0$. -/
theorem not_exists_unitary_diag_perturbation_degenerateSpectrum :
    ¬ ∃ (U₀ : Matrix (Fin 3) (Fin 3) ℝ) (U : ℝ → Matrix (Fin 3) (Fin 3) ℂ)
        (d : ℝ → Fin 3 → ℝ),
      (∀ᶠ h in 𝓝[≠] (0 : ℝ), U h ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
        orderThreeFourStageSCScheme.effectiveGenerator
          degenerateSpectrumMatA degenerateSpectrumMatB h =
          U h * (Matrix.diagonal (d h)).map Complex.ofReal * (U h)ᴴ) ∧
      (fun h : ℝ ↦ U h - U₀.map Complex.ofReal) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  rintro ⟨U₀, U, d, hUd, hpert⟩
  refine not_exists_unitary_diag_imPart_isBigO_degenerateSpectrum ⟨U, d, hUd, ?_⟩
  refine (IsBigO.of_bound 9 (Filter.Eventually.of_forall fun h ↦ ?_)).trans hpert
  refine (norm_matrix_le_sum_norm_entry _).trans ?_
  calc ∑ i : Fin 3, ∑ j : Fin 3, ‖(Matrix.of fun a b ↦ (U h a b).im) i j‖
      ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖U h - U₀.map Complex.ofReal‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [Matrix.of_apply, Real.norm_eq_abs, show (U h i j).im =
            ((U h - U₀.map Complex.ofReal) i j).im by simp]
          exact (Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm _ i j)
    _ = 9 * ‖U h - U₀.map Complex.ofReal‖ := by simp; ring

end DegenerateSpectrumJetAndProof

end Papers.arxiv_2401_04196

end

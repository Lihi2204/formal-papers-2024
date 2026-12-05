module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Bin Xu, Zhu-Jun Zheng, Zheng Zheng,
   "Quantum Krylov-Subspace Method Based Linear Solver", arXiv:2405.06359,
   https://arxiv.org/abs/2405.06359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2405_06359.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Fourier Approach Redundancy Analysis for `arXiv:2405.06359`

This module formalizes Section 2 (`\label{F}`, `main.tex:60-86`) of Rui-Bin Xu, Zhu-Jun Zheng,
and Zheng Zheng, *Quantum Krylov-Subspace Method Based Linear Solver* (`arXiv:2405.06359`),
analyzing the algebraic structure of the Childs–Kothari–Somma Fourier approximation to
$\mathcal{H}^{-1}$.

## Main definitions

* `Papers.arxiv_2405_06359.fourierApprox`: the Childs–Kothari–Somma Fourier approximation
  operator from Eq. (1) (`main.tex:62-64`).
* `Papers.arxiv_2405_06359.fourierOddCoeff`: scalar coefficients in the odd-power series
  expansion of `fourierApprox`.

## Main results

* `Papers.arxiv_2405_06359.fourierApprox_eq_sin_sum`: exact algebraic identity Eq. (2)
  (`main.tex:71-79`), reducing Eq. (1) to a weighted sum of matrix sines
  $\sin(\mathcal{H} y_j z_k)$.
* `Papers.arxiv_2405_06359.fourierApprox_neg` and
  `Papers.arxiv_2405_06359.fourierApprox_eq_tsum_odd_powers`: `fourierApprox` is an odd
  function of $\mathcal{H}$ whose power series contains only odd powers $\mathcal{H}^{2m+1}$
  (`main.tex:81`).
* `Papers.arxiv_2405_06359.inv_eq_neg_inv_const_mul_sum_of_aeval_eq_zero`,
  `Papers.arxiv_2405_06359.inv_eq_minpoly_sum`, and
  `Papers.arxiv_2405_06359.inv_eq_charpoly_sum`: inverse representation
  $\mathcal{H}^{-1} = (-1/b_0)\sum_{p=1}^d b_p \mathcal{H}^{p-1}$ from the minimal and
  characteristic polynomials (`main.tex:82`).
* `Papers.arxiv_2405_06359.exists_qlsp_inv_requires_even_power`: concrete $2 \times 2$
  QLSP-admissible Hermitian witness whose minimal polynomial inverse contains a nonzero
  even-order term and cannot be represented by an odd polynomial of degree $< 2$.
-/

public section

namespace Papers.arxiv_2405_06359

open scoped Matrix

section FourierDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourier approximation operator for `H⁻¹` from Childs–Kothari–Somma, Eq. (1)
(`main.tex:62-64`), with `y_j = j Δy` and `z_k = k Δz`. -/
noncomputable def fourierApprox (H : Matrix ι ι ℂ) (J K : ℕ) (Δy Δz : ℝ) : Matrix ι ι ℂ :=
  (Complex.I / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) •
    ∑ j ∈ Finset.range J, ((Δy : ℝ) : ℂ) •
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (((Δz * ((k : ℝ) * Δz) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
          NormedSpace.exp ((-Complex.I * (((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ)) • H)

/-- Scalar coefficient of `H ^ (2 * m + 1)` in the odd-power series expansion of
`fourierApprox H J K Δy Δz` (`main.tex:81`). -/
noncomputable def fourierOddCoeff (J K : ℕ) (Δy Δz : ℝ) (m : ℕ) : ℂ :=
  ((2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range J, ((Δy * Δz ^ 2 : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc (1 : ℕ) K,
        ((((k : ℝ) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) *
          (((-1 : ℂ) ^ m / (((2 * m + 1).factorial : ℕ) : ℂ)) *
            ((((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ) ^ (2 * m + 1)))

end FourierDefinitions

section SineReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pairing of the `+m` and `-m` Fourier terms for a single positive index `m : ℕ`. -/
private lemma fourier_term_pair (H : Matrix ι ι ℂ) (y Δz : ℝ) (m : ℕ) :
    let term : ℤ → Matrix ι ι ℂ := fun k ↦
      (((Δz * ((k : ℝ) * Δz) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
        NormedSpace.exp ((-Complex.I * (((y * ((k : ℝ) * Δz) : ℝ) : ℂ))) • H)
    term (-(m : ℤ)) + term (m : ℤ) =
      ((-2 * Complex.I) * ((Δz ^ 2 : ℝ) : ℂ)) •
        ((((m : ℝ) * Real.exp (-(((m : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
          matrixSin ((((y * ((m : ℝ) * Δz) : ℝ) : ℂ)) • H) := by
  intro term
  set z : ℝ := (m : ℝ) * Δz
  set α : ℂ := ((Δz ^ 2 : ℝ) : ℂ) * ((((m : ℝ) * Real.exp (-(z ^ 2) / 2)) : ℝ) : ℂ)
  have hneg :
      term (-(m : ℤ)) = -(α • NormedSpace.exp (Complex.I • ((((y * z : ℝ) : ℂ)) • H))) := by
    simp only [term, Int.cast_neg, Int.cast_natCast, neg_mul, neg_sq]
    rw [← neg_smul]
    congr 1
    · simp only [α, z]; push_cast; ring
    · congr 1
      rw [smul_smul]
      congr 1
      simp only [z]; push_cast; ring
  have hpos :
      term (m : ℤ) = α • NormedSpace.exp (-Complex.I • ((((y * z : ℝ) : ℂ)) • H)) := by
    simp only [term, Int.cast_natCast]
    congr 1
    · simp only [α, z]; push_cast; ring
    · congr 1
      rw [smul_smul]
  rw [hneg, hpos, ← sub_eq_neg_add, ← smul_sub, exp_neg_I_sub_exp_I_eq, smul_smul, smul_smul]
  congr 1
  simp only [α]
  ring

/-- Symmetric inner-sum pairing for `k ∈ [-K, K]` (`main.tex:72-78`). -/
private lemma inner_sum_pair (H : Matrix ι ι ℂ) (K : ℕ) (y Δz : ℝ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (((Δz * ((k : ℝ) * Δz) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
          NormedSpace.exp ((-Complex.I * (((y * ((k : ℝ) * Δz) : ℝ) : ℂ))) • H) =
      ((-2 * Complex.I) * ((Δz ^ 2 : ℝ) : ℂ)) •
        ∑ k ∈ Finset.Icc (1 : ℕ) K,
          ((((k : ℝ) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
            matrixSin ((((y * ((k : ℝ) * Δz) : ℝ) : ℂ)) • H) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    have hpos_not_mem : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hneg_not_mem : (-((K + 1 : ℕ) : ℤ)) ∉
        insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hIcc_eq : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ))
          (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIcc_nat : Finset.Icc (1 : ℕ) (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_nat : (K + 1) ∉ Finset.Icc (1 : ℕ) K := by
      simp [Finset.mem_Icc]
    rw [hIcc_eq, Finset.sum_insert hneg_not_mem, Finset.sum_insert hpos_not_mem, ih,
      hIcc_nat, Finset.sum_insert hnot_nat, smul_add, ← add_assoc]
    congr 1
    exact fourier_term_pair H y Δz (K + 1)

/-- Exact algebraic reduction of the Fourier approximation Eq. (1) to a weighted sum of matrix
sines, formalizing Eq. (2) (`main.tex:71-79`). -/
theorem fourierApprox_eq_sin_sum (H : Matrix ι ι ℂ) (J K : ℕ) (Δy Δz : ℝ) :
    fourierApprox H J K Δy Δz =
      ((2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
        ∑ j ∈ Finset.range J, ((Δy * Δz ^ 2 : ℝ) : ℂ) •
          ∑ k ∈ Finset.Icc (1 : ℕ) K,
            ((((k : ℝ) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
              matrixSin ((((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ) • H) := by
  unfold fourierApprox
  have hinner : ∀ j ∈ Finset.range J,
      ((Δy : ℝ) : ℂ) •
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((Δz * ((k : ℝ) * Δz) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
            NormedSpace.exp ((-Complex.I * (((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ)) • H) =
      (-2 * Complex.I) • (((Δy * Δz ^ 2 : ℝ) : ℂ) •
        ∑ k ∈ Finset.Icc (1 : ℕ) K,
          ((((k : ℝ) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
            matrixSin ((((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ) • H)) := by
    intro j _
    rw [inner_sum_pair H K ((j : ℝ) * Δy) Δz, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, smul_smul]
  congr 1
  have hI : Complex.I * (-2 * Complex.I) = 2 := by
    calc
      Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = -2 * (-1) := by rw [Complex.I_mul_I]
      _ = 2 := by ring
  push_cast
  calc
    Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) * (-2 * Complex.I)
      = (Complex.I * (-2 * Complex.I)) / (Real.sqrt (2 * Real.pi) : ℂ) := by ring
    _ = 2 / (Real.sqrt (2 * Real.pi) : ℂ) := by rw [hI]

/-- The Fourier approximation operator is an odd function of `H` (`main.tex:81`). -/
theorem fourierApprox_neg (H : Matrix ι ι ℂ) (J K : ℕ) (Δy Δz : ℝ) :
    fourierApprox (-H) J K Δy Δz = -fourierApprox H J K Δy Δz := by
  rw [fourierApprox_eq_sin_sum, fourierApprox_eq_sin_sum]
  simp_rw [smul_neg, matrixSin_neg, smul_neg, Finset.sum_neg_distrib, smul_neg,
    Finset.sum_neg_distrib, smul_neg]

private lemma hasSum_matrixSin_odd_powers (A : Matrix ι ι ℂ) :
    HasSum
      (fun m : ℕ ↦ (((-1 : ℂ) ^ m / (((2 * m + 1).factorial : ℕ) : ℂ)) • A ^ (2 * m + 1)))
      (matrixSin A) := by
  open scoped Matrix.Norms.L2Operator in
  have hpos : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (Complex.I • A) ^ n))
      (NormedSpace.exp (Complex.I • A)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (Complex.I • A)
  have hneg : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (-Complex.I • A) ^ n))
      (NormedSpace.exp (-Complex.I • A)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (-Complex.I • A)
  have hsmul := (hpos.sub hneg).const_smul ((2 * Complex.I)⁻¹ : ℂ)
  have hterm : ∀ n : ℕ,
      ((2 * Complex.I)⁻¹ : ℂ) •
        (((n.factorial : ℂ)⁻¹ • (Complex.I • A) ^ n) -
          ((n.factorial : ℂ)⁻¹ • (-Complex.I • A) ^ n)) =
      if n % 2 = 1 then
        (((-1 : ℂ) ^ (n / 2) / ((n.factorial : ℕ) : ℂ)) • A ^ n)
      else 0 := by
    intro n
    rw [smul_pow, smul_pow, smul_smul, smul_smul, ← sub_smul, smul_smul]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hmod : (2 * m) % 2 ≠ 1 := by omega
      simp only [hmod, ↓reduceIte]
      have heven : (-Complex.I) ^ (2 * m) = Complex.I ^ (2 * m) := by
        rw [pow_mul, pow_mul, neg_sq]
      rw [heven, sub_self, mul_zero, zero_smul]
    · have hmod : (2 * m + 1) % 2 = 1 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      congr 1
      have hIodd : Complex.I ^ (2 * m + 1) = Complex.I * (-1 : ℂ) ^ m := by
        rw [pow_succ, pow_mul, Complex.I_sq]
        ring
      have hnegIodd : (-Complex.I) ^ (2 * m + 1) = -(Complex.I * (-1 : ℂ) ^ m) := by
        rw [pow_succ, pow_mul, neg_sq, Complex.I_sq]
        ring
      rw [hIodd, hnegIodd]
      have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hne]
      ring
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := by
    intro a b h
    dsimp only at h
    omega
  have hcomp :
      HasSum ((fun n : ℕ ↦
        if n % 2 = 1 then
          (((-1 : ℂ) ^ (n / 2) / ((n.factorial : ℕ) : ℂ)) • A ^ n)
        else 0) ∘ fun m : ℕ ↦ 2 * m + 1) (matrixSin A) := by
    refine (hinj.hasSum_iff ?_).mpr ?_
    · intro n hn
      have hnotodd : n % 2 ≠ 1 := by
        intro h1
        exact hn ⟨n / 2, by dsimp only; omega⟩
      simp [hnotodd]
    · rw [matrixSin_eq]
      exact hsmul.congr_fun fun n ↦ (hterm n).symm
  refine hcomp.congr_fun fun m ↦ ?_
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [Function.comp_apply, hmod, hdiv]

/-- Odd-power series expansion of `matrixSin A`:
`sin(A) = ∑' m, ((-1)^m / (2m+1)!) • A^(2m+1)`. -/
theorem matrixSin_eq_tsum_odd_powers (A : Matrix ι ι ℂ) :
    matrixSin A =
      ∑' m : ℕ, (((-1 : ℂ) ^ m / (((2 * m + 1).factorial : ℕ) : ℂ)) • A ^ (2 * m + 1)) :=
  (hasSum_matrixSin_odd_powers A).tsum_eq.symm

/-- Exact odd-power series representation of `fourierApprox`: every term in the power series of
Eq. (2) is an odd power `H ^ (2 * m + 1)`, with zero coefficient on all even powers
(`main.tex:81`). -/
theorem fourierApprox_eq_tsum_odd_powers (H : Matrix ι ι ℂ) (J K : ℕ) (Δy Δz : ℝ) :
    fourierApprox H J K Δy Δz =
      ∑' m : ℕ, fourierOddCoeff J K Δy Δz m • H ^ (2 * m + 1) := by
  have hterm_hasSum : ∀ (j k : ℕ),
      HasSum
        (fun m : ℕ ↦
          ((((k : ℝ) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
            ((((-1 : ℂ) ^ m / (((2 * m + 1).factorial : ℕ) : ℂ)) *
              ((((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ) ^ (2 * m + 1))) • H ^ (2 * m + 1)))
        (((((k : ℝ) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
          matrixSin ((((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ) • H)) := by
    intro j k
    set c : ℂ := (((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ)
    have hsin : HasSum
        (fun m : ℕ ↦
          ((((-1 : ℂ) ^ m / (((2 * m + 1).factorial : ℕ) : ℂ)) * c ^ (2 * m + 1)) • H ^ (2 * m +
            1)))
        (matrixSin (c • H)) := by
      refine (hasSum_matrixSin_odd_powers (c • H)).congr_fun fun m ↦ ?_
      rw [smul_pow, smul_smul]
    exact hsin.const_smul _
  have hinner_hasSum : ∀ j : ℕ,
      HasSum
        (fun m : ℕ ↦
          ((Δy * Δz ^ 2 : ℝ) : ℂ) •
            ∑ k ∈ Finset.Icc (1 : ℕ) K,
              ((((k : ℝ) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
                ((((-1 : ℂ) ^ m / (((2 * m + 1).factorial : ℕ) : ℂ)) *
                  ((((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ) ^ (2 * m + 1))) • H ^ (2 * m + 1)))
        (((Δy * Δz ^ 2 : ℝ) : ℂ) •
          ∑ k ∈ Finset.Icc (1 : ℕ) K,
            ((((k : ℝ) * Real.exp (-(((k : ℝ) * Δz) ^ 2) / 2)) : ℝ) : ℂ) •
              matrixSin ((((j : ℝ) * Δy * ((k : ℝ) * Δz) : ℝ) : ℂ) • H)) := by
    intro j
    exact (hasSum_sum fun k _ ↦ hterm_hasSum j k).const_smul _
  have houter := (hasSum_sum (s := Finset.range J) fun j _ ↦ hinner_hasSum j).const_smul
    ((2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  rw [fourierApprox_eq_sin_sum]
  refine (houter.congr_fun fun m ↦ ?_).tsum_eq.symm
  unfold fourierOddCoeff
  rw [Finset.smul_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring

end SineReduction

section MinimalPolynomialInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polynomial inverse formula (`main.tex:82`): if `f = ∑_{p=0}^d b_p X^p` annihilates `H` and
`b_0 ≠ 0`, then `H` is invertible and `H⁻¹ = -(b_0)⁻¹ ∑_{p=1}^d b_p H^{p-1}`. -/
theorem inv_eq_neg_inv_const_mul_sum_of_aeval_eq_zero (H : Matrix ι ι ℂ) (f : Polynomial ℂ)
    (hzero : Polynomial.aeval H f = 0) (hb0 : f.coeff 0 ≠ 0) :
    IsUnit H ∧
      H⁻¹ = -(f.coeff 0)⁻¹ • ∑ p ∈ Finset.Icc 1 f.natDegree, f.coeff p • H ^ (p - 1) := by
  set S : Matrix ι ι ℂ := ∑ p ∈ Finset.Icc 1 f.natDegree, f.coeff p • H ^ (p - 1)
  have hsplit : Polynomial.aeval H f = f.coeff 0 • (1 : Matrix ι ι ℂ) + H * S := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ']
    simp only [pow_zero]
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    have hbij : Finset.Icc 1 f.natDegree =
        (Finset.range f.natDegree).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext p
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨p - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hbij, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one, Matrix.mul_smul, pow_succ']
  rw [hsplit] at hzero
  have hmul_right : H * (-(f.coeff 0)⁻¹ • S) = 1 := by
    have hHS : H * S = -(f.coeff 0 • (1 : Matrix ι ι ℂ)) := eq_neg_of_add_eq_zero_right hzero
    rw [Matrix.mul_smul, hHS, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, inv_mul_cancel₀ hb0,
      one_smul]
  have hmul_left : (-(f.coeff 0)⁻¹ • S) * H = 1 := mul_eq_one_comm.mp hmul_right
  have hunit : IsUnit H := ⟨⟨H, -(f.coeff 0)⁻¹ • S, hmul_right, hmul_left⟩, rfl⟩
  refine ⟨hunit, ?_⟩
  exact Matrix.inv_eq_right_inv hmul_right

/-- For an invertible matrix, the constant term of its minimal polynomial is nonzero
(`main.tex:82`). -/
theorem minpoly_coeff_zero_ne_zero_of_isUnit {H : Matrix ι ι ℂ} (hH : IsUnit H) :
    (minpoly ℂ H).coeff 0 ≠ 0 := by
  intro h0
  have hdvd : Polynomial.X ∣ minpoly ℂ H := Polynomial.X_dvd_iff.mpr h0
  obtain ⟨q, hq⟩ := hdvd
  have hint : IsIntegral ℂ H := Algebra.IsIntegral.isIntegral H
  have hmonic : (minpoly ℂ H).Monic := minpoly.monic hint
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hmonic.ne_zero hq
  have hq_monic : q.Monic := by
    have hlc : (Polynomial.X * q).leadingCoeff = 1 := hq ▸ hmonic.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hlc
    exact hlc
  have haeval_q : Polynomial.aeval H q = 0 := by
    have h0' : Polynomial.aeval H (minpoly ℂ H) = 0 := minpoly.aeval ℂ H
    rw [hq, map_mul, Polynomial.aeval_X] at h0'
    calc
      Polynomial.aeval H q = 1 * Polynomial.aeval H q := (one_mul _).symm
      _ = (H⁻¹ * H) * Polynomial.aeval H q := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det H).mp hH)]
      _ = H⁻¹ * (H * Polynomial.aeval H q) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [h0', Matrix.mul_zero]
  have hdeg_le := minpoly.min ℂ H hq_monic haeval_q
  have hdeg_lt : q.degree < (minpoly ℂ H).degree := by
    rw [Polynomial.degree_eq_natDegree hq_ne, Polynomial.degree_eq_natDegree hmonic.ne_zero, hq,
      Polynomial.natDegree_X_mul hq_ne]
    exact_mod_cast Nat.lt_succ_self q.natDegree
  exact not_lt_of_ge hdeg_le hdeg_lt

/-- Minimal-polynomial inverse representation `H⁻¹ = (-1/b_0) ∑_{p=1}^d b_p H^{p-1}`
(`main.tex:82`). -/
theorem inv_eq_minpoly_sum {H : Matrix ι ι ℂ} (hH : IsUnit H) :
    H⁻¹ =
      -((minpoly ℂ H).coeff 0)⁻¹ •
        ∑ p ∈ Finset.Icc 1 (minpoly ℂ H).natDegree, (minpoly ℂ H).coeff p • H ^ (p - 1) :=
  (inv_eq_neg_inv_const_mul_sum_of_aeval_eq_zero H (minpoly ℂ H) (minpoly.aeval ℂ H)
    (minpoly_coeff_zero_ne_zero_of_isUnit hH)).2

/-- Cayley–Hamilton characteristic-polynomial inverse representation
`H⁻¹ = (-1/b_0) ∑_{p=1}^N b_p H^{p-1}` (`main.tex:82`). -/
theorem inv_eq_charpoly_sum {H : Matrix ι ι ℂ} (hH : IsUnit H) :
    H⁻¹ =
      -(H.charpoly.coeff 0)⁻¹ •
        ∑ p ∈ Finset.Icc 1 H.charpoly.natDegree, H.charpoly.coeff p • H ^ (p - 1) := by
  have hb0 : H.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have hdet := Matrix.det_eq_sign_charpoly_coeff H
    rw [h0, mul_zero] at hdet
    exact ((Matrix.isUnit_iff_isUnit_det H).mp hH).ne_zero hdet
  exact (inv_eq_neg_inv_const_mul_sum_of_aeval_eq_zero H H.charpoly H.aeval_self_charpoly hb0).2

/-- Concrete $2 \times 2$ QLSP-admissible Hermitian matrix whose minimal polynomial inverse
contains a nonzero even-order (`H^0`) term and cannot be represented by any odd polynomial of
degree `< 2` (`main.tex:82`). -/
theorem exists_qlsp_inv_requires_even_power :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian),
      HasQLSPEigenvalues hH 2 ∧
      H⁻¹ = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • H ∧
      ∀ a : ℂ, Polynomial.aeval H (Polynomial.C a * Polynomial.X) ≠ H⁻¹ := by
  let d : Fin 2 → ℝ := ![1, (2 : ℝ)⁻¹]
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hH : H.IsHermitian := isHermitian_diagonal_ofReal d
  have hspec : HasQLSPEigenvalues hH 2 := by
    refine hasQLSPEigenvalues_diagonal_ofReal (by norm_num) fun i ↦ ?_
    fin_cases i <;> simp [d] <;> norm_num
  have hmul : H * ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • H) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, d, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv : H⁻¹ = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • H :=
    Matrix.inv_eq_right_inv hmul
  refine ⟨H, hH, hspec, hinv, fun a ha ↦ ?_⟩
  rw [hinv, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Matrix.algebraMap_eq_diagonal] at ha
  have ha1 : a = 1 := by
    have h00 := congr_fun (congr_fun ha 0) 0
    have h00' : a = 3 - 2 := by
      simpa [H, d, Matrix.mul_apply, Fin.sum_univ_two] using h00
    linear_combination h00'
  have h11' : a * (2 : ℂ)⁻¹ = 3 - 1 := by
    have h11 := congr_fun (congr_fun ha 1) 1
    simpa [H, d, Matrix.mul_apply, Fin.sum_univ_two] using h11
  rw [ha1] at h11'
  norm_num at h11'

end MinimalPolynomialInverse

end Papers.arxiv_2405_06359

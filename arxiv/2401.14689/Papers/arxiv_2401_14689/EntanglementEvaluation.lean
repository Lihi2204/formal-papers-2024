module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.OperatorJets
public import Papers.arxiv_2401_14689.EntanglementCoeffs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Contour.Cycle.Residue

/-!
# Explicit Entanglement Coefficient Formulas and Effective Contour Residues

Section 4 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L1663–1824):
explicit entanglement coefficient formulas at `p = 2` (`lem:entexp`: `entexp0`, `entexp1`, and
repaired `entexp2`) and effective contour residue formulas (`rem:res`: `residuevalue`,
`residuevalue1`, `residuevalue2`, and higher-order vanishing).

## Source notes

* Statement note (`paritymatters` / `entexp2`, `PD7.tex` L1710–1714 and L1745–1747): the source
  prints `\mathcal{B}_{1,n}^{[\kappa]}` and its entanglement coefficient `entexp2` with shifted
  index `p_{n-1}^{[\kappa]} \delta \varepsilon^{n-1}` and parity condition
  `κ ≢ n (mod 2)`, `|κ| ≤ n - 1`, conflicting with `B2sano`–`B4sano` (`PD7.tex` L1398–1409),
  `cB evodd` (`PD7.tex` L1415–1420), and the `p_2^{[2]}` evaluation of `Θ` (`PD7.tex` L2165).
  In `entCoeff_BJetModeOp_one_succ` and `entCoeff_BJetMode_one_succ`, `\mathcal{B}_{1,n}^{[\kappa]}`
  carries `p_n^{[\kappa]} \delta \varepsilon^n` supported on `κ ≡ n (mod 2)` with `|κ| ≤ n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate Interval

/-! ### 1. Explicit entanglement coefficient formulas at `p = 2` (`lem:entexp`) -/

theorem add_quarter_ne_zero (j : ℤ) : (j : ℝ) + 1 / 4 ≠ 0 := by
  intro h
  have h4 : (4 : ℝ) * j = -1 := by linarith
  have h4z : 4 * j = -1 := by exact_mod_cast h4
  omega

theorem OmegaVal_quarter_pos (j : ℤ) : 0 < OmegaVal j (1 / 4) := by
  rw [OmegaVal_def]
  exact Real.sqrt_pos.2 (abs_pos.2 (add_quarter_ne_zero j))

theorem add_quarter_eq_OmegaVal_sq_mul_sgnPlus (j : ℤ) :
    (j : ℝ) + 1 / 4 = OmegaVal j (1 / 4) ^ 2 * sgnPlus j := by
  rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _), sgnPlus_def]
  by_cases hj : 0 ≤ j
  · have hjR : (0 : ℝ) ≤ j := Int.cast_nonneg hj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, abs_of_nonneg (by linarith), mul_one]
  · have hj1 : j ≤ -1 := by omega
    have hjR : (j : ℝ) ≤ -1 := by exact_mod_cast hj1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, abs_of_neg (by linarith)]
    ring

private theorem norm_prod_quarter (j₁ j₂ : ℤ) :
    ((1 / Real.sqrt (2 * OmegaVal j₁ (1 / 4)) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * OmegaVal j₂ (1 / 4)) : ℝ) : ℂ) =
      1 / (2 * (Real.sqrt (OmegaVal j₂ (1 / 4) * OmegaVal j₁ (1 / 4)) : ℂ)) := by
  have h1 : 0 < OmegaVal j₁ (1 / 4) := OmegaVal_quarter_pos j₁
  have h2 : 0 < OmegaVal j₂ (1 / 4) := OmegaVal_quarter_pos j₂
  have hreal : (1 / Real.sqrt (2 * OmegaVal j₁ (1 / 4))) *
      (1 / Real.sqrt (2 * OmegaVal j₂ (1 / 4))) =
      1 / (2 * Real.sqrt (OmegaVal j₂ (1 / 4) * OmegaVal j₁ (1 / 4))) := by
    have hmul : Real.sqrt (2 * OmegaVal j₁ (1 / 4)) * Real.sqrt (2 * OmegaVal j₂ (1 / 4)) =
        2 * Real.sqrt (OmegaVal j₂ (1 / 4) * OmegaVal j₁ (1 / 4)) := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * OmegaVal j₁ (1 / 4)) * (2 * OmegaVal j₂ (1 / 4)) =
          (2 : ℝ) ^ 2 * (OmegaVal j₂ (1 / 4) * OmegaVal j₁ (1 / 4)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [one_div_mul_one_div, hmul]
  simpa using congrArg (Complex.ofReal : ℝ → ℂ) hreal

/-- Entanglement coefficient of `\mathcal{B}_{1,0}^{[0]}` at `p = 2` (`entexp0`, `lem:entexp`). -/
theorem entCoeff_BJetModeOp_one_zero (j : ℤ) (σ' σ : Sign) :
    entCoeff 2 (BJetModeOp 2 1 0 0) j j σ' σ =
      (σ.cSqrt * star σ'.cSqrt / (2 * (OmegaVal j (1 / 4) : ℂ))) *
        ((σ.toComplex * σ'.toComplex * (sgnPlus j : ℂ)) -
          (σ.toComplex + σ'.toComplex) * (OmegaVal j (1 / 4) : ℂ)) := by
  have hmu : muBar 2 = 1 / 4 := by simp [muBar_def]
  have hOm : 0 < OmegaVal j (1 / 4) := OmegaVal_quarter_pos j
  have hs2 : ((1 / Real.sqrt (2 * OmegaVal j (1 / 4)) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * OmegaVal j (1 / 4)) : ℝ) : ℂ) =
      1 / (2 * (OmegaVal j (1 / 4) : ℂ)) := by
    rw [norm_prod_quarter j j, ← sq, Real.sqrt_sq hOm.le]
  rcases Sign.idsqrtsigma σ σ' with ⟨hid1, hid2, hid3⟩
  rw [entCoeff_def, hmu, BJetModeOp_one_zero_zero, entCoeffAt_def, sesqForm_eq_tsum,
    tsum_eq_single j]
  · simp only [coeff_BJetOp_one_zero_zero, coeff_BJetOp_one_zero_one, coeff_inclYX, coeff_fEig,
      ↓reduceIte, fEigVec_apply_zero, fEigVec_apply_one, star_neg, star_mul]
    have hconj : star ((1 / Real.sqrt (2 * OmegaVal j (1 / 4)) : ℝ) : ℂ) =
        ((1 / Real.sqrt (2 * OmegaVal j (1 / 4)) : ℝ) : ℂ) := Complex.conj_ofReal _
    have hconjOm : star (OmegaVal j (1 / 4) : ℂ) = (OmegaVal j (1 / 4) : ℂ) :=
      Complex.conj_ofReal _
    rw [hconj, hconjOm]
    generalize ((1 / Real.sqrt (2 * OmegaVal j (1 / 4)) : ℝ) : ℂ) = s at hs2 ⊢
    linear_combination
      (s ^ 2 * (sgnPlus j : ℂ)) * hid1 +
      (s ^ 2 * (OmegaVal j (1 / 4) : ℂ)) * hid2 +
      (s ^ 2 * (OmegaVal j (1 / 4) : ℂ)) * hid3 +
      (σ.cSqrt * star σ'.cSqrt *
        (σ.toComplex * σ'.toComplex * (sgnPlus j : ℂ) -
          (σ.toComplex + σ'.toComplex) * (OmegaVal j (1 / 4) : ℂ))) * hs2
  · intro k hk; simp [hk]

/-- Scaled entanglement coefficient of `\mathcal{B}_{1,0}^{[0]}(\delta, \varepsilon)` at `p = 2`
(`entexp0`). -/
theorem entCoeff_BJetMode_one_zero (δ ε : ℝ) (j : ℤ) (σ' σ : Sign) :
    entCoeff 2 (BJetMode 2 1 0 0 δ ε) j j σ' σ =
      (σ.cSqrt * star σ'.cSqrt / (2 * (OmegaVal j (1 / 4) : ℂ))) *
        ((σ.toComplex * σ'.toComplex * (sgnPlus j : ℂ)) -
          (σ.toComplex + σ'.toComplex) * (OmegaVal j (1 / 4) : ℂ)) * (δ : ℂ) := by
  rw [BJetMode_def, pow_one, pow_zero, mul_one, entCoeff_smul, entCoeff_BJetModeOp_one_zero]
  ring

/-- Entanglement coefficient of `\mathcal{B}_{0,n}^{[\kappa]}` at `p = 2` for `1 ≤ n ≤ 4`
(`entexp1`, `lem:entexp`). -/
theorem entCoeff_BJetModeOp_zero_succ {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (κ j : ℤ) (σ' σ : Sign) :
    entCoeff 2 (BJetModeOp 2 0 n κ) (j + κ) j σ' σ =
      (1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt *
        (Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) : ℂ) *
        ((stokesACoeff n κ : ℂ) -
          σ.toComplex * (stokesPCoeff n κ : ℂ) * (OmegaVal j (1 / 4) : ℂ) * (sgnPlus j : ℂ) -
          σ'.toComplex * (stokesPCoeff n κ : ℂ) *
            (OmegaVal (j + κ) (1 / 4) : ℂ) * (sgnPlus (j + κ) : ℂ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmu : muBar 2 = 1 / 4 := by simp [muBar_def]
  have hOm1 : 0 < OmegaVal j (1 / 4) := OmegaVal_quarter_pos j
  have hOm2 : 0 < OmegaVal (j + κ) (1 / 4) := OmegaVal_quarter_pos (j + κ)
  have hprod_pos : 0 < Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) :=
    Real.sqrt_pos.2 (mul_pos hOm2 hOm1)
  have hsqR : ((Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) : ℝ) : ℂ) ^ 2 =
      (OmegaVal (j + κ) (1 / 4) : ℂ) * (OmegaVal j (1 / 4) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hOm2 hOm1).le, Complex.ofReal_mul]
  have hs12 := norm_prod_quarter j (j + κ)
  have hj1 : ((j : ℂ) + (1 / 4 : ℂ)) =
      (OmegaVal j (1 / 4) : ℂ) ^ 2 * (sgnPlus j : ℂ) := by
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) (add_quarter_eq_OmegaVal_sq_mul_sgnPlus j)
  have hj2 : (((j + κ : ℤ) : ℂ) + (1 / 4 : ℂ)) =
      (OmegaVal (j + κ) (1 / 4) : ℂ) ^ 2 * (sgnPlus (j + κ) : ℂ) := by
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) (add_quarter_eq_OmegaVal_sq_mul_sgnPlus (j + κ))
  rcases Sign.idsqrtsigma σ σ' with ⟨_, hid2, hid3⟩
  rw [entCoeff_def, hmu, entCoeffAt_def, sesqForm_eq_tsum, tsum_eq_single (j + κ)]
  · simp only [BJetModeOp_zero_succ_coeff_zero, BJetModeOp_zero_succ_coeff_one, hmu,
      coeff_stokesA_of_le_four hn4, coeff_stokesP_of_le_four hn4,
      show j + κ - κ = j by ring, show ((j + κ : ℤ) : ℂ) - (κ : ℂ) = (j : ℂ) by push_cast; ring,
      coeff_inclYX, coeff_fEig, ↓reduceIte, fEigVec_apply_zero, fEigVec_apply_one,
      star_neg, star_mul]
    have hc1 : star ((1 / Real.sqrt (2 * OmegaVal (j + κ) (1 / 4)) : ℝ) : ℂ) =
        ((1 / Real.sqrt (2 * OmegaVal (j + κ) (1 / 4)) : ℝ) : ℂ) := Complex.conj_ofReal _
    have hc2 : star (OmegaVal (j + κ) (1 / 4) : ℂ) = (OmegaVal (j + κ) (1 / 4) : ℂ) :=
      Complex.conj_ofReal _
    have hcast : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
    rw [hc1, hc2, hcast, hj1, hj2]
    set R : ℂ := (Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) : ℂ)
    have hRne : R ≠ 0 := Complex.ofReal_ne_zero.2 hprod_pos.ne'
    have hsR : ((1 / Real.sqrt (2 * OmegaVal j (1 / 4)) : ℝ) : ℂ) *
        ((1 / Real.sqrt (2 * OmegaVal (j + κ) (1 / 4)) : ℝ) : ℂ) * (2 * R) = 1 := by
      rw [hs12]; exact one_div_mul_cancel (mul_ne_zero two_ne_zero hRne)
    push_cast at hsR ⊢
    generalize (1 / (Real.sqrt (2 * OmegaVal j (1 / 4)) : ℂ)) = s₁ at hsR ⊢
    generalize (1 / (Real.sqrt (2 * OmegaVal (j + κ) (1 / 4)) : ℂ)) = s₂ at hsR ⊢
    apply mul_right_cancel₀ hRne
    linear_combination
      (s₁ * s₂ * R * (stokesPCoeff (m + 1) κ : ℂ) * (OmegaVal j (1 / 4) : ℂ) ^ 2 *
        (OmegaVal (j + κ) (1 / 4) : ℂ) * (sgnPlus j : ℂ) / 2) * hid2 +
      (s₁ * s₂ * R * (stokesPCoeff (m + 1) κ : ℂ) * (OmegaVal j (1 / 4) : ℂ) *
        (OmegaVal (j + κ) (1 / 4) : ℂ) ^ 2 * (sgnPlus (j + κ) : ℂ) / 2) * hid3 -
      ((1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt *
        ((stokesACoeff (m + 1) κ : ℂ) -
          σ.toComplex * (stokesPCoeff (m + 1) κ : ℂ) *
            (OmegaVal j (1 / 4) : ℂ) * (sgnPlus j : ℂ) -
          σ'.toComplex * (stokesPCoeff (m + 1) κ : ℂ) *
            (OmegaVal (j + κ) (1 / 4) : ℂ) * (sgnPlus (j + κ) : ℂ))) * hsqR +
      ((1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt * (OmegaVal (j + κ) (1 / 4) : ℂ) *
        (OmegaVal j (1 / 4) : ℂ) *
        ((stokesACoeff (m + 1) κ : ℂ) -
          σ.toComplex * (stokesPCoeff (m + 1) κ : ℂ) *
            (OmegaVal j (1 / 4) : ℂ) * (sgnPlus j : ℂ) -
          σ'.toComplex * (stokesPCoeff (m + 1) κ : ℂ) *
            (OmegaVal (j + κ) (1 / 4) : ℂ) * (sgnPlus (j + κ) : ℂ))) * hsR
  · intro k hk; simp [hk]

/-- Scaled entanglement coefficient of `\mathcal{B}_{0,n}^{[\kappa]}(\delta, \varepsilon)` at
`p = 2` for `1 ≤ n ≤ 4` (`entexp1`). -/
theorem entCoeff_BJetMode_zero_succ {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (δ ε : ℝ) (κ j : ℤ) (σ' σ : Sign) :
    entCoeff 2 (BJetMode 2 0 n κ δ ε) (j + κ) j σ' σ =
      (1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt *
        (Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) : ℂ) *
        ((stokesACoeff n κ : ℂ) -
          σ.toComplex * (stokesPCoeff n κ : ℂ) * (OmegaVal j (1 / 4) : ℂ) * (sgnPlus j : ℂ) -
          σ'.toComplex * (stokesPCoeff n κ : ℂ) *
            (OmegaVal (j + κ) (1 / 4) : ℂ) * (sgnPlus (j + κ) : ℂ)) * (ε : ℂ) ^ n := by
  rw [BJetMode_def, pow_zero, one_mul, Complex.ofReal_pow, entCoeff_smul,
    entCoeff_BJetModeOp_zero_succ hn1 hn4]
  ring

/-- Piecewise harmonic-support form of `entexp1` (`lem:entexp`). -/
theorem entCoeff_BJetMode_zero_succ_ite {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (δ ε : ℝ) (κ j : ℤ) (σ' σ : Sign) :
    entCoeff 2 (BJetMode 2 0 n κ δ ε) (j + κ) j σ' σ =
      if (κ - (n : ℤ)) % 2 = 0 ∧ |κ| ≤ (n : ℤ) then
        (1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt *
          (Real.sqrt (OmegaVal (j + κ) (1 / 4) * OmegaVal j (1 / 4)) : ℂ) *
          ((stokesACoeff n κ : ℂ) -
            σ.toComplex * (stokesPCoeff n κ : ℂ) * (OmegaVal j (1 / 4) : ℂ) * (sgnPlus j : ℂ) -
            σ'.toComplex * (stokesPCoeff n κ : ℂ) *
              (OmegaVal (j + κ) (1 / 4) : ℂ) * (sgnPlus (j + κ) : ℂ)) * (ε : ℂ) ^ n
      else 0 := by
  by_cases h : (κ - (n : ℤ)) % 2 = 0 ∧ |κ| ≤ (n : ℤ)
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    exact entCoeff_BJetMode_zero_succ hn1 hn4 δ ε κ j σ' σ
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    have hpar : ¬ ((κ - (n : ℤ)) % 2 = 0) ∨ (n : ℤ) < |κ| := by
      rw [not_and_or, not_le] at h; exact h
    rw [BJetMode_eq_zero_of_parity 2 0 n κ δ ε hpar, entCoeff_def, entCoeffAt_def]
    simp

/-- Repaired entanglement coefficient of `\mathcal{B}_{1,n}^{[\kappa]}` at `p = 2` for `1 ≤ n ≤ 4`
(repaired `entexp2`, `lem:entexp`). -/
theorem entCoeff_BJetModeOp_one_succ {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (κ j : ℤ) (σ' σ : Sign) :
    entCoeff 2 (BJetModeOp 2 1 n κ) (j + κ) j σ' σ =
      -(1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt /
        (Real.sqrt (OmegaVal j (1 / 4) * OmegaVal (j + κ) (1 / 4)) : ℂ) *
        (σ.toComplex * (OmegaVal (j + κ) (1 / 4) : ℂ) +
          σ'.toComplex * (OmegaVal j (1 / 4) : ℂ)) *
        (stokesPCoeff n κ : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmu : muBar 2 = 1 / 4 := by simp [muBar_def]
  have hs12 : ((1 / Real.sqrt (2 * OmegaVal j (1 / 4)) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * OmegaVal (j + κ) (1 / 4)) : ℝ) : ℂ) =
      1 / (2 * (Real.sqrt (OmegaVal j (1 / 4) * OmegaVal (j + κ) (1 / 4)) : ℂ)) := by
    rw [norm_prod_quarter j (j + κ), mul_comm (OmegaVal (j + κ) (1 / 4))]
  rcases Sign.idsqrtsigma σ σ' with ⟨_, hid2, hid3⟩
  rw [entCoeff_def, hmu, entCoeffAt_def, sesqForm_eq_tsum, tsum_eq_single (j + κ)]
  · simp only [BJetModeOp_one_succ_coeff_zero, BJetModeOp_one_succ_coeff_one,
      coeff_stokesP_of_le_four hn4, show j + κ - κ = j by ring,
      coeff_inclYX, coeff_fEig, ↓reduceIte, fEigVec_apply_zero, fEigVec_apply_one,
      star_neg, star_mul]
    have hc1 : star ((1 / Real.sqrt (2 * OmegaVal (j + κ) (1 / 4)) : ℝ) : ℂ) =
        ((1 / Real.sqrt (2 * OmegaVal (j + κ) (1 / 4)) : ℝ) : ℂ) := Complex.conj_ofReal _
    have hc2 : star (OmegaVal (j + κ) (1 / 4) : ℂ) = (OmegaVal (j + κ) (1 / 4) : ℂ) :=
      Complex.conj_ofReal _
    rw [hc1, hc2]
    push_cast at hs12 ⊢
    generalize (1 / (Real.sqrt (2 * OmegaVal j (1 / 4)) : ℂ)) = s₁ at hs12 ⊢
    generalize (1 / (Real.sqrt (2 * OmegaVal (j + κ) (1 / 4)) : ℂ)) = s₂ at hs12 ⊢
    set R : ℂ := (Real.sqrt (OmegaVal j (1 / 4) * OmegaVal (j + κ) (1 / 4)) : ℂ)
    have hs12' : s₁ * s₂ = (1 / 2 : ℂ) * R⁻¹ := by
      rw [hs12, one_div, mul_inv]; ring
    have hdiv : -(1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt / R =
        -(1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt * R⁻¹ := div_eq_mul_inv _ _
    rw [hdiv]
    linear_combination
      (s₁ * s₂ * (stokesPCoeff (m + 1) κ : ℂ) * (OmegaVal (j + κ) (1 / 4) : ℂ) / 2) * hid2 +
      (s₁ * s₂ * (stokesPCoeff (m + 1) κ : ℂ) * (OmegaVal j (1 / 4) : ℂ) / 2) * hid3 -
      (σ.cSqrt * star σ'.cSqrt *
        (σ.toComplex * (OmegaVal (j + κ) (1 / 4) : ℂ) +
          σ'.toComplex * (OmegaVal j (1 / 4) : ℂ)) *
        (stokesPCoeff (m + 1) κ : ℂ) / 2) * hs12'
  · intro k hk; simp [hk]

/-- Scaled entanglement coefficient of repaired `\mathcal{B}_{1,n}^{[\kappa]}(\delta, \varepsilon)`
at `p = 2` for `1 ≤ n ≤ 4` (repaired `entexp2`). -/
theorem entCoeff_BJetMode_one_succ {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (δ ε : ℝ) (κ j : ℤ) (σ' σ : Sign) :
    entCoeff 2 (BJetMode 2 1 n κ δ ε) (j + κ) j σ' σ =
      -(1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt /
        (Real.sqrt (OmegaVal j (1 / 4) * OmegaVal (j + κ) (1 / 4)) : ℂ) *
        (σ.toComplex * (OmegaVal (j + κ) (1 / 4) : ℂ) +
          σ'.toComplex * (OmegaVal j (1 / 4) : ℂ)) *
        (stokesPCoeff n κ : ℂ) * ((δ : ℂ) * (ε : ℂ) ^ n) := by
  rw [BJetMode_def, pow_one, Complex.ofReal_mul, Complex.ofReal_pow, entCoeff_smul,
    entCoeff_BJetModeOp_one_succ hn1 hn4]
  ring

/-- Piecewise harmonic-support form of repaired `entexp2` (`lem:entexp`). -/
theorem entCoeff_BJetMode_one_succ_ite {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (δ ε : ℝ) (κ j : ℤ) (σ' σ : Sign) :
    entCoeff 2 (BJetMode 2 1 n κ δ ε) (j + κ) j σ' σ =
      if (κ - (n : ℤ)) % 2 = 0 ∧ |κ| ≤ (n : ℤ) then
        -(1 / 4 : ℂ) * σ.cSqrt * star σ'.cSqrt /
          (Real.sqrt (OmegaVal j (1 / 4) * OmegaVal (j + κ) (1 / 4)) : ℂ) *
          (σ.toComplex * (OmegaVal (j + κ) (1 / 4) : ℂ) +
            σ'.toComplex * (OmegaVal j (1 / 4) : ℂ)) *
          (stokesPCoeff n κ : ℂ) * ((δ : ℂ) * (ε : ℂ) ^ n)
      else 0 := by
  by_cases h : (κ - (n : ℤ)) % 2 = 0 ∧ |κ| ≤ (n : ℤ)
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    exact entCoeff_BJetMode_one_succ hn1 hn4 δ ε κ j σ' σ
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    have hpar : ¬ ((κ - (n : ℤ)) % 2 = 0) ∨ (n : ℤ) < |κ| := by
      rw [not_and_or, not_le] at h; exact h
    rw [BJetMode_eq_zero_of_parity 2 1 n κ δ ε hpar, entCoeff_def, entCoeffAt_def]
    simp

/-! ### 2. Effective contour residue formulas (`rem:res`) -/

private theorem exists_ball_avoiding_nonpoles {p : ℕ} (hp : 2 ≤ p) {r : ℝ}
    (hr : IsSeparatingRadius p r) (rest : List (ℤ × Sign))
    (hrest : ∀ q ∈ rest, omegaVal q.1 q.2 (muBar p) ≠ omegaStar p) :
    ∃ R' > r, ∀ z ∈ Metric.ball (I * (omegaStar p : ℂ)) R',
      ∀ q ∈ rest, z ≠ I * (omegaVal q.1 q.2 (muBar p) : ℂ) := by
  classical
  have hgt : ∀ q ∈ rest, r < |omegaVal q.1 q.2 (muBar p) - omegaStar p| := by
    intro q hq
    have hne_eq := hrest q hq
    have h1 : q ≠ (kIdx p, .neg) := by
      rintro rfl; exact hne_eq (omegaVal_kIdx_neg hp)
    have h2 : q ≠ (kPrimeIdx p, .pos) := by
      rintro rfl; exact hne_eq (omegaVal_kPrimeIdx_pos hp)
    exact ((isSeparatingRadius_def p r).1 hr).2 q.1 q.2 |>.2 h1 h2
  let S : Finset ℝ :=
    insert (r + 1) (rest.toFinset.image fun q ↦ |omegaVal q.1 q.2 (muBar p) - omegaStar p|)
  let R' : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hR' : r < R' := (Finset.lt_min'_iff _ _).2 fun y hy ↦ by
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · linarith
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy'
      exact hgt q (List.mem_toFinset.1 hq)
  refine ⟨R', hR', fun z hz q hq heq ↦ ?_⟩
  have hle : R' ≤ |omegaVal q.1 q.2 (muBar p) - omegaStar p| :=
    Finset.min'_le S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hq)))
  rw [Metric.mem_ball, heq, Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz
  linarith

private theorem differentiableOn_inv_listProd {μ : ℝ} {U : Set ℂ} (rest : List (ℤ × Sign))
    (hU : ∀ z ∈ U, ∀ q ∈ rest, z ≠ I * (omegaVal q.1 q.2 μ : ℂ)) :
    DifferentiableOn ℂ
      (fun lam ↦ ((rest.map fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)).prod)⁻¹) U := by
  have hdiff : Differentiable ℂ
      (fun lam : ℂ ↦ (rest.map fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)).prod) := by
    clear hU
    induction rest with
    | nil => simp [differentiable_const]
    | cons q l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (differentiable_id.sub (differentiable_const _)).mul ih
  refine hdiff.differentiableOn.inv fun z hz h0 ↦ ?_
  rcases List.mem_map.1 (List.prod_eq_zero_iff.1 h0) with ⟨q, hq, hq0⟩
  exact hU z hz q hq (sub_eq_zero.1 hq0)

private theorem circleCycle_ball_props (c : ℂ) {r R' : ℝ} (hr0 : 0 < r) (hrR : r < R') :
    TauCeti.Contour.Cycle.IsIn (TauCeti.Contour.circleCycle c r) (Metric.ball c R') ∧
    TauCeti.Contour.Cycle.IsNullHomologous (TauCeti.Contour.circleCycle c r) (Metric.ball c R') ∧
    c ∉ TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle c r) ∧
    TauCeti.Contour.Cycle.windingNumber c (TauCeti.Contour.circleCycle c r) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle,
      abs_of_pos hr0]
    exact fun z hz ↦ Metric.mem_ball.2 ((Metric.mem_sphere.1 hz).trans_lt hrR)
  · refine TauCeti.Contour.Cycle.isNullHomologous_iff.mpr fun z hz ↦ ?_
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr0.le
      (hrR.trans_le (not_lt.1 (Metric.mem_ball.not.1 hz)))
  · rw [TauCeti.Contour.Cycle.trace_circleCycle, Metric.mem_sphere, dist_self, abs_of_pos hr0]
    exact hr0.ne
  · exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr0)

/-- Lemma 4.4 I (`rem:res`, `residuevalue`): if no entry of `js` has pole `ω_*^{(p)}`, then
`generalResidue p r js = 0`. -/
theorem generalResidue_no_pole {p : ℕ} (hp : 2 ≤ p) {r : ℝ} (hr : IsSeparatingRadius p r)
    (js : List (ℤ × Sign)) (hno : ∀ q ∈ js, omegaVal q.1 q.2 (muBar p) ≠ omegaStar p) :
    generalResidue p r js = 0 := by
  have hr0 : 0 < r := ((isSeparatingRadius_def p r).1 hr).1
  obtain ⟨R', hrR', hball⟩ := exists_ball_avoiding_nonpoles hp hr js hno
  let c : ℂ := I * (omegaStar p : ℂ)
  rcases circleCycle_ball_props c hr0 hrR' with ⟨hisIn, hnull, _, _⟩
  have hdiff := differentiableOn_inv_listProd js hball
  rw [generalResidue_def, generalResidueAt_def,
    TauCeti.Contour.Cycle.homologyCauchyTheorem Metric.isOpen_ball hisIn hdiff hnull, mul_zero]

private theorem list_prod_neg_I_mul {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map fun x ↦ (-I) * f x).prod = (-I) ^ l.length * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]
    ring

/-- Lemma 4.4 II (`rem:res`, `residuevalue1`): single-pole evaluation of `generalResidue`. -/
theorem generalResidue_single_pole {p : ℕ} (hp : 2 ≤ p) {r : ℝ} (hr : IsSeparatingRadius p r)
    {js : List (ℤ × Sign)} {q₀ : ℤ × Sign} {rest : List (ℤ × Sign)}
    (hperm : js.Perm (q₀ :: rest))
    (hpole : omegaVal q₀.1 q₀.2 (muBar p) = omegaStar p)
    (hrest : ∀ q ∈ rest, omegaVal q.1 q.2 (muBar p) ≠ omegaStar p) :
    generalResidue p r js =
      ((rest.map fun q ↦ ((omegaVal q.1 q.2 (muBar p) - omegaStar p : ℝ) : ℂ)).prod)⁻¹ := by
  rw [generalResidue_perm p r hperm]
  have hr0 : 0 < r := ((isSeparatingRadius_def p r).1 hr).1
  obtain ⟨R', hrR', hball⟩ := exists_ball_avoiding_nonpoles hp hr rest hrest
  let c : ℂ := I * (omegaStar p : ℂ)
  rcases circleCycle_ball_props c hr0 hrR' with ⟨hisIn, hnull, hoff, hwind⟩
  let g : ℂ → ℂ := fun lam ↦
    ((rest.map fun q ↦ lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod)⁻¹
  have hg : DifferentiableOn ℂ g (Metric.ball c R') := differentiableOn_inv_listProd rest hball
  have hcauchy := TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous
    Metric.isOpen_ball hg hisIn hnull hoff
  have hint : TauCeti.Contour.Cycle.integral
      (fun lam ↦ (((q₀ :: rest).map fun q ↦
        lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod)⁻¹)
      (TauCeti.Contour.circleCycle c r) =
      2 * (Real.pi : ℂ) * Complex.I * g c := by
    have hcongr : TauCeti.Contour.Cycle.integral
        (fun lam ↦ (((q₀ :: rest).map fun q ↦
          lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod)⁻¹)
        (TauCeti.Contour.circleCycle c r) =
        TauCeti.Contour.Cycle.integral (fun lam ↦ g lam / (lam - c))
          (TauCeti.Contour.circleCycle c r) :=
      TauCeti.Contour.Cycle.integral_congr fun lam _ ↦ by
        simp only [List.map_cons, List.prod_cons, hpole, g, c, div_eq_mul_inv, mul_inv, mul_comm]
    rw [hcongr, hcauchy, hwind, mul_one]
  have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  have hgc : g c = (((-I) ^ rest.length)⁻¹) *
      ((rest.map fun q ↦ ((omegaVal q.1 q.2 (muBar p) - omegaStar p : ℝ) : ℂ)).prod)⁻¹ := by
    have hmap : (rest.map fun q ↦ c - I * (omegaVal q.1 q.2 (muBar p) : ℂ)) =
        rest.map fun q ↦ (-I) * ((omegaVal q.1 q.2 (muBar p) - omegaStar p : ℝ) : ℂ) := by
      refine List.map_congr_left fun q _ ↦ ?_
      dsimp only [c]; push_cast; ring
    dsimp only [g]
    rw [hmap, list_prod_neg_I_mul, mul_inv]
  have hpow : (-I : ℂ) ^ rest.length ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)
  rw [generalResidue_def, generalResidueAt_def, show (q₀ :: rest).length - 1 = rest.length by simp,
    hint, hgc]
  calc
    (-I) ^ rest.length / (2 * (Real.pi : ℂ) * I) *
        (2 * (Real.pi : ℂ) * I * (((-I) ^ rest.length)⁻¹ *
          (rest.map fun q ↦ ((omegaVal q.1 q.2 (muBar p) - omegaStar p : ℝ) : ℂ)).prod⁻¹))
      = ((-I) ^ rest.length / (2 * (Real.pi : ℂ) * I) * (2 * (Real.pi : ℂ) * I)) *
          (((-I) ^ rest.length)⁻¹ *
            (rest.map fun q ↦ ((omegaVal q.1 q.2 (muBar p) - omegaStar p : ℝ) : ℂ)).prod⁻¹) := by
          ring
    _ = ((-I) ^ rest.length * ((-I) ^ rest.length)⁻¹) *
          (rest.map fun q ↦ ((omegaVal q.1 q.2 (muBar p) - omegaStar p : ℝ) : ℂ)).prod⁻¹ := by
          rw [div_mul_cancel₀ _ hpiI, mul_assoc]
    _ = (rest.map fun q ↦ ((omegaVal q.1 q.2 (muBar p) - omegaStar p : ℝ) : ℂ)).prod⁻¹ := by
          rw [mul_inv_cancel₀ hpow, one_mul]

/-- Fin-indexed formulation of Lemma 4.4 II (`rem:res`, `residuevalue1`). -/
theorem generalResidue_single_pole_fin {p : ℕ} (hp : 2 ≤ p) {r : ℝ} (hr : IsSeparatingRadius p r)
    (js : List (ℤ × Sign)) (ι : Fin js.length)
    (hpole : omegaVal (js[ι.1]).1 (js[ι.1]).2 (muBar p) = omegaStar p)
    (hother : ∀ m : Fin js.length, m ≠ ι →
      omegaVal (js[m.1]).1 (js[m.1]).2 (muBar p) ≠ omegaStar p) :
    generalResidue p r js =
      ∏ m ∈ Finset.univ.erase ι,
        (((omegaVal (js[m.1]).1 (js[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹ := by
  let restIdx : List (Fin js.length) := (Finset.univ.erase ι).toList
  let rest : List (ℤ × Sign) := restIdx.map fun m ↦ js[m.1]
  have hperm_fin : (List.finRange js.length).Perm (ι :: restIdx) := by
    have h1 : (Finset.univ : Finset (Fin js.length)).toList.Perm
        (ι :: (Finset.univ.erase ι).toList) := by
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ι)]
      exact Finset.toList_insert (Finset.notMem_erase ι _)
    have hnodup_univ : (Finset.univ : Finset (Fin js.length)).toList.Nodup :=
      Finset.nodup_toList _
    have hperm_u : (List.finRange js.length).Perm
        (Finset.univ : Finset (Fin js.length)).toList :=
      (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hnodup_univ).2 fun m ↦ by simp
    exact hperm_u.trans h1
  have hjs_eq : (List.finRange js.length).map (fun m : Fin js.length ↦ js[m.1]) = js :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hperm : js.Perm (js[ι.1] :: rest) :=
    (List.Perm.of_eq hjs_eq.symm).trans
      (by simpa [rest] using hperm_fin.map (fun m : Fin js.length ↦ js[m.1]))
  have hrest : ∀ q ∈ rest, omegaVal q.1 q.2 (muBar p) ≠ omegaStar p := by
    intro q hq
    rcases List.mem_map.1 hq with ⟨m, hm, rfl⟩
    exact hother m (Finset.ne_of_mem_erase (Finset.mem_toList.1 hm))
  rw [generalResidue_single_pole hp hr hperm hpole hrest]
  have hprod : ((rest.map fun q ↦
        ((omegaVal q.1 q.2 (muBar p) - omegaStar p : ℝ) : ℂ)).prod)⁻¹ =
      ∏ m ∈ Finset.univ.erase ι,
        (((omegaVal (js[m.1]).1 (js[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹ := by
    simp only [rest, restIdx, List.map_map]
    rw [← List.prod_toFinset _ (Finset.nodup_toList (Finset.univ.erase ι)),
      Finset.toList_toFinset, ← Finset.prod_inv_distrib]
    rfl
  exact hprod

private theorem hasDerivAt_fin_inv_prod {n : ℕ} (w : Fin n → ℂ) (c : ℂ)
    (hne : ∀ m : Fin n, c - w m ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ ∏ m : Fin n, (z - w m)⁻¹)
      (-(∑ m : Fin n, (c - w m)⁻¹) * ∏ k : Fin n, (c - w k)⁻¹) c := by
  have hstep (m : Fin n) :
      HasDerivAt (fun z : ℂ ↦ (z - w m)⁻¹) (-1 / (c - w m) ^ 2) c := by
    exact ((hasDerivAt_id c).sub_const (w m)).inv (hne m)
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
    (f := fun m z ↦ (z - w m)⁻¹) (fun m _ ↦ hstep m)
  convert hprod using 1
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have herase := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun k ↦ (c - w k)⁻¹) (Finset.mem_univ m)
  rw [← herase, smul_eq_mul]
  have hsq : (c - w m)⁻¹ * (c - w m)⁻¹ = 1 / (c - w m) ^ 2 := by
    rw [one_div, sq, mul_inv]
  linear_combination -(∏ x ∈ Finset.univ.erase m, (c - w x)⁻¹) * hsq

/-- Lemma 4.4 III (`rem:res`, `residuevalue2`): double-pole evaluation of `generalResidue`. -/
theorem generalResidue_double_pole {p : ℕ} (hp : 2 ≤ p) {r : ℝ} (hr : IsSeparatingRadius p r)
    {js : List (ℤ × Sign)} {q₁ q₂ : ℤ × Sign} {rest : List (ℤ × Sign)}
    (hperm : js.Perm (q₁ :: q₂ :: rest))
    (hpole₁ : omegaVal q₁.1 q₁.2 (muBar p) = omegaStar p)
    (hpole₂ : omegaVal q₂.1 q₂.2 (muBar p) = omegaStar p)
    (hrest : ∀ q ∈ rest, omegaVal q.1 q.2 (muBar p) ≠ omegaStar p) :
    generalResidue p r js =
      -(∑ m : Fin rest.length,
          (((omegaVal (rest[m.1]).1 (rest[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹) *
        (∏ k : Fin rest.length,
          (((omegaVal (rest[k.1]).1 (rest[k.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹) := by
  rw [generalResidue_perm p r hperm]
  have hr0 : 0 < r := ((isSeparatingRadius_def p r).1 hr).1
  obtain ⟨R', hrR', hball⟩ := exists_ball_avoiding_nonpoles hp hr rest hrest
  let c : ℂ := I * (omegaStar p : ℂ)
  rcases circleCycle_ball_props c hr0 hrR' with ⟨hisIn, hnull, hoff, hwind⟩
  let g : ℂ → ℂ := fun lam ↦
    ((rest.map fun q ↦ lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod)⁻¹
  have hg : DifferentiableOn ℂ g (Metric.ball c R') := differentiableOn_inv_listProd rest hball
  have hcauchy := TauCeti.Contour.Cycle.cauchyIntegralFormula_deriv_nullHomologous
    Metric.isOpen_ball hg hisIn hnull hoff
  have hint : TauCeti.Contour.Cycle.integral
      (fun lam ↦ (((q₁ :: q₂ :: rest).map fun q ↦
        lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod)⁻¹)
      (TauCeti.Contour.circleCycle c r) =
      2 * (Real.pi : ℂ) * Complex.I * deriv g c := by
    have hcongr : TauCeti.Contour.Cycle.integral
        (fun lam ↦ (((q₁ :: q₂ :: rest).map fun q ↦
          lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod)⁻¹)
        (TauCeti.Contour.circleCycle c r) =
        TauCeti.Contour.Cycle.integral (fun lam ↦ g lam / (lam - c) ^ 2)
          (TauCeti.Contour.circleCycle c r) :=
      TauCeti.Contour.Cycle.integral_congr fun lam _ ↦ by
        simp only [List.map_cons, List.prod_cons, hpole₁, hpole₂, g, c, sq, div_eq_mul_inv,
          mul_inv]
        ring
    rw [hcongr, hcauchy, hwind, mul_one]
  let w : Fin rest.length → ℂ := fun m ↦ I * (omegaVal (rest[m.1]).1 (rest[m.1]).2 (muBar p) : ℂ)
  have hg_eq : g = fun z : ℂ ↦ ∏ m : Fin rest.length, (z - w m)⁻¹ := by
    funext z
    have hl : (rest.map fun q ↦ z - I * (omegaVal q.1 q.2 (muBar p) : ℂ)) =
        List.ofFn fun m : Fin rest.length ↦ z - w m :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [w]
    simp only [g, hl, List.prod_ofFn, Finset.prod_inv_distrib]
  have hw_ne : ∀ m : Fin rest.length, c - w m ≠ 0 := fun m hm0 ↦
    hball c (Metric.mem_ball_self (hr0.trans hrR')) rest[m.1] (List.getElem_mem m.2)
      (sub_eq_zero.1 hm0)
  have hderiv : deriv g c =
      -(∑ m : Fin rest.length, (c - w m)⁻¹) * ∏ k : Fin rest.length, (c - w k)⁻¹ := by
    rw [hg_eq]
    exact (hasDerivAt_fin_inv_prod w c hw_ne).deriv
  have hcw (m : Fin rest.length) :
      (c - w m)⁻¹ =
        (-I)⁻¹ * (((omegaVal (rest[m.1]).1 (rest[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹ := by
    have h1 : c - w m =
        (-I) * ((omegaVal (rest[m.1]).1 (rest[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ) := by
      dsimp only [c, w]; push_cast; ring
    rw [h1, mul_inv]
  have hsum_cw : (∑ m : Fin rest.length, (c - w m)⁻¹) =
      (-I)⁻¹ * ∑ m : Fin rest.length,
        (((omegaVal (rest[m.1]).1 (rest[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹ := by
    simp only [hcw, ← Finset.mul_sum]
  have hprod_cw : (∏ k : Fin rest.length, (c - w k)⁻¹) =
      ((-I)⁻¹) ^ rest.length * ∏ k : Fin rest.length,
        (((omegaVal (rest[k.1]).1 (rest[k.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹ := by
    simp only [hcw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  have hnegI : (-I : ℂ) ≠ 0 := neg_ne_zero.2 I_ne_zero
  have hpowI : (-I : ℂ) ^ (rest.length + 1) * ((-I)⁻¹ * ((-I)⁻¹) ^ rest.length) = 1 := by
    rw [pow_succ', inv_pow]
    calc
      -I * (-I) ^ rest.length * ((-I)⁻¹ * ((-I) ^ rest.length)⁻¹)
          = (-I * (-I)⁻¹) * ((-I) ^ rest.length * ((-I) ^ rest.length)⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hnegI, mul_inv_cancel₀ (pow_ne_zero _ hnegI), one_mul]
  rw [generalResidue_def, generalResidueAt_def,
    show (q₁ :: q₂ :: rest).length - 1 = rest.length + 1 by simp, hint, hderiv, hsum_cw, hprod_cw]
  set S := ∑ m : Fin rest.length,
    (((omegaVal (rest[m.1]).1 (rest[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹
  set P := ∏ k : Fin rest.length,
    (((omegaVal (rest[k.1]).1 (rest[k.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹
  calc
    (-I) ^ (rest.length + 1) / (2 * (Real.pi : ℂ) * I) *
        (2 * (Real.pi : ℂ) * I * (-((-I)⁻¹ * S) * (((-I)⁻¹) ^ rest.length * P)))
      = ((-I) ^ (rest.length + 1) / (2 * (Real.pi : ℂ) * I) * (2 * (Real.pi : ℂ) * I)) *
          (-((-I)⁻¹ * S) * (((-I)⁻¹) ^ rest.length * P)) := by ring
    _ = -(((-I) ^ (rest.length + 1) * ((-I)⁻¹ * ((-I)⁻¹) ^ rest.length)) * (S * P)) := by
          rw [div_mul_cancel₀ _ hpiI]; ring
    _ = -S * P := by rw [hpowI, one_mul, neg_mul]

/-- Fin-indexed formulation of Lemma 4.4 III (`rem:res`, `residuevalue2`). -/
theorem generalResidue_double_pole_fin {p : ℕ} (hp : 2 ≤ p) {r : ℝ} (hr : IsSeparatingRadius p r)
    (js : List (ℤ × Sign)) {ι₁ ι₂ : Fin js.length} (h12 : ι₁ ≠ ι₂)
    (hpole₁ : omegaVal (js[ι₁.1]).1 (js[ι₁.1]).2 (muBar p) = omegaStar p)
    (hpole₂ : omegaVal (js[ι₂.1]).1 (js[ι₂.1]).2 (muBar p) = omegaStar p)
    (hother : ∀ m : Fin js.length, m ≠ ι₁ → m ≠ ι₂ →
      omegaVal (js[m.1]).1 (js[m.1]).2 (muBar p) ≠ omegaStar p) :
    generalResidue p r js =
      -(∑ m ∈ (Finset.univ.erase ι₁).erase ι₂,
          (((omegaVal (js[m.1]).1 (js[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹) *
        (∏ k ∈ (Finset.univ.erase ι₁).erase ι₂,
          (((omegaVal (js[k.1]).1 (js[k.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹) := by
  let S : Finset (Fin js.length) := (Finset.univ.erase ι₁).erase ι₂
  let restIdx : List (Fin js.length) := S.toList
  let rest : List (ℤ × Sign) := restIdx.map fun m ↦ js[m.1]
  have h2_mem : ι₂ ∈ Finset.univ.erase ι₁ :=
    Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ _⟩
  have hperm_fin : (List.finRange js.length).Perm (ι₁ :: ι₂ :: restIdx) := by
    have hp1 : (Finset.univ : Finset (Fin js.length)).toList.Perm
        (ι₁ :: (Finset.univ.erase ι₁).toList) := by
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ι₁)]
      exact Finset.toList_insert (Finset.notMem_erase ι₁ _)
    have hp2 : (Finset.univ.erase ι₁).toList.Perm (ι₂ :: restIdx) := by
      dsimp only [restIdx, S]
      conv_lhs => rw [← Finset.insert_erase h2_mem]
      exact Finset.toList_insert (Finset.notMem_erase ι₂ _)
    have hperm_u : (List.finRange js.length).Perm
        (Finset.univ : Finset (Fin js.length)).toList :=
      (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).2
        fun m ↦ by simp
    exact hperm_u.trans (hp1.trans (hp2.cons ι₁))
  have hjs_eq : (List.finRange js.length).map (fun m : Fin js.length ↦ js[m.1]) = js :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hperm : js.Perm (js[ι₁.1] :: js[ι₂.1] :: rest) :=
    (List.Perm.of_eq hjs_eq.symm).trans
      (by simpa [rest] using hperm_fin.map (fun m : Fin js.length ↦ js[m.1]))
  have hrest : ∀ q ∈ rest, omegaVal q.1 q.2 (muBar p) ≠ omegaStar p := by
    intro q hq
    rcases List.mem_map.1 hq with ⟨m, hm, rfl⟩
    have hmS : m ∈ S := Finset.mem_toList.1 hm
    exact hother m (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmS))
      (Finset.ne_of_mem_erase hmS)
  rw [generalResidue_double_pole hp hr hperm hpole₁ hpole₂ hrest]
  let φ : Fin js.length → ℂ := fun m ↦
    (((omegaVal (js[m.1]).1 (js[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹
  have hsum_eq : (∑ m : Fin rest.length,
        (((omegaVal (rest[m.1]).1 (rest[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹) =
      ∑ m ∈ S, φ m := by
    have hl : (List.ofFn fun m : Fin rest.length ↦
        (((omegaVal (rest[m.1]).1 (rest[m.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹) =
        restIdx.map φ :=
      List.ext_getElem (by simp [rest]) fun i _ _ ↦ by simp [rest, φ]
    rw [← List.sum_ofFn, hl, ← List.sum_toFinset _ (Finset.nodup_toList S),
      Finset.toList_toFinset]
  have hprod_eq : (∏ k : Fin rest.length,
        (((omegaVal (rest[k.1]).1 (rest[k.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹) =
      ∏ k ∈ S, φ k := by
    have hl : (List.ofFn fun k : Fin rest.length ↦
        (((omegaVal (rest[k.1]).1 (rest[k.1]).2 (muBar p) - omegaStar p : ℝ) : ℂ))⁻¹) =
        restIdx.map φ :=
      List.ext_getElem (by simp [rest]) fun i _ _ ↦ by simp [rest, φ]
    rw [← List.prod_ofFn, hl, ← List.prod_toFinset _ (Finset.nodup_toList S),
      Finset.toList_toFinset]
  rw [hsum_eq, hprod_eq]

/-- Lemma 4.4 IV (`rem:res`): if `2 ≤ js.length` and all entries of `js` equal the pole
`ω_*^{(p)}`, then `generalResidue p r js = 0`. -/
theorem generalResidue_all_pole {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (js : List (ℤ × Sign)) (hlen : 2 ≤ js.length)
    (hall : ∀ q ∈ js, omegaVal q.1 q.2 (muBar p) = omegaStar p) :
    generalResidue p r js = 0 := by
  have hr0 : 0 < r := ((isSeparatingRadius_def p r).1 hr).1
  let c : ℂ := I * (omegaStar p : ℂ)
  have hoff : c ∉ TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle c r) := by
    rw [TauCeti.Contour.Cycle.trace_circleCycle, Metric.mem_sphere, dist_self, abs_of_pos hr0]
    exact hr0.ne
  let k : ℕ := js.length - 1
  have hk_ne : k ≠ 0 := by omega
  have hlen_eq : js.length = k + 1 := by omega
  have hprod_eq (lam : ℂ) :
      (js.map fun q ↦ lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod =
        (lam - c) ^ (k + 1) := by
    have hmap : (js.map fun q ↦ lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)) =
        List.replicate js.length (lam - c) := by
      refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
      simp only [List.getElem_map, List.getElem_replicate]
      have hi' : i < js.length := by simpa using hi1
      rw [hall js[i] (List.getElem_mem hi')]
    rw [hmap, List.prod_replicate, hlen_eq]
  have hcauchy := TauCeti.Contour.Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous
    (f := fun _ : ℂ ↦ (1 : ℂ)) (z := c) isOpen_univ (differentiableOn_const 1)
    (TauCeti.Contour.Cycle.isIn_iff.mpr (Set.subset_univ _))
    (TauCeti.Contour.Cycle.isNullHomologous_univ _) hoff k
  have hiter : iteratedDeriv k (fun _ : ℂ ↦ (1 : ℂ)) c = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    rw [hm, iteratedDeriv_succ']
    simp [deriv_const']
  have hint0 : TauCeti.Contour.Cycle.integral
      (fun lam ↦ ((js.map fun q ↦ lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod)⁻¹)
      (TauCeti.Contour.circleCycle c r) = 0 := by
    have hcongr : TauCeti.Contour.Cycle.integral
        (fun lam ↦ ((js.map fun q ↦ lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod)⁻¹)
        (TauCeti.Contour.circleCycle c r) =
        TauCeti.Contour.Cycle.integral (fun lam ↦ (1 : ℂ) / (lam - c) ^ (k + 1))
          (TauCeti.Contour.circleCycle c r) :=
      TauCeti.Contour.Cycle.integral_congr fun lam _ ↦ by rw [hprod_eq, one_div]
    rw [hcongr, hcauchy, hiter, zero_div, mul_zero]
  rw [generalResidue_def, generalResidueAt_def, hint0, mul_zero]

end Papers.arxiv_2401_14689

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Zhen-Hang Yang, "Absolutely
   monotonic functions related to the asymptotic formula for the complete elliptic integral of
   the first kind", arXiv:2405.19651, https://arxiv.org/abs/2405.19651. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import PaperLib.Analysis.SpecialFunctions.CentralBinom

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Absolute Monotonicity of Complete Elliptic Integral Functions

Definitions and basic algebraic recurrences for the Wallis ratio sequence `W_n`, the Maclaurin
coefficients `b_n` of `exp(K(√x))`, the auxiliary functions `F_p`, `G_p`, `G`, `g`, `g_0`, the
coefficient sequences `u_n` and `v_n`, the remainder `R_{p,m}`, and the symmetry quotients `H` and
`J`.

## Main declarations

* `Papers.arxiv_2405_19651.wallisRatio`: Wallis ratio `W_n = (2n-1)!! / (2n)!! = C(2n,n) / 4^n`.
* `Papers.arxiv_2405_19651.expEllipticCoeff`: Maclaurin coefficient `b_n` of `exp(K(√x))`,
  defined recursively via `b_0 = exp(π / 2)` and
  `(n + 1) b_{n+1} = n b_n + (π / 8) ∑_{k=0}^n (W_k^2 / (k + 1)) b_{n-k}`.
* `Papers.arxiv_2405_19651.gCoeff`: difference sequence `c_n(p) = b_n - p W_n`.
* `Papers.arxiv_2405_19651.funcF`, `Papers.arxiv_2405_19651.funcG`: the functions
  `F_p(x) = (1 - x)^p exp(K(√x))` and `G_p(x) = exp(K(√x)) - p / √(1 - x)`.
* `Papers.arxiv_2405_19651.auxG`, `Papers.arxiv_2405_19651.auxLittleG`,
  `Papers.arxiv_2405_19651.auxLittleG0`: auxiliary hypergeometric functions `G`, `g`, `g_0`.
* `Papers.arxiv_2405_19651.uSeq`, `Papers.arxiv_2405_19651.vSeq`: Maclaurin coefficients
  `u_n` of `g_0` and their partial sums `v_n = ∑_{k=0}^n u_k`.
* `Papers.arxiv_2405_19651.remG`, `Papers.arxiv_2405_19651.symDiffRatio`,
  `Papers.arxiv_2405_19651.ratioJ`: the truncated series remainder `R_{p,m}(x)`, the symmetry
  quotient `H(x)`, and the normalized ratio `J(x)`.

## Source correspondence

* `arXiv:2405.19651v1`:
  - Eq. (1.3): `funcF`, `funcG`.
  - Eqs. (1.5)–(1.6): `wallisRatio`, `wallisRatio_eq_gamma`, `wallisRatio_succ`.
  - Eqs. (1.7)–(1.8): `auxG`, `auxLittleG`.
  - Eq. (2.8) and Lemma 1: `expEllipticCoeff`, `expEllipticCoeff_one`,
    `expEllipticCoeff_two`, `expEllipticCoeff_three`.
  - Eq. (2.10) and Lemma 2: `auxLittleG0`, `uSeq`, `vSeq`.
  - Eq. (2.13), Eq. (3.2), Proposition 4 (Eq. (3.12)), Section 4:
    `gCoeff`, `remG`, `symDiffRatio`, `ratioJ`.
-/

namespace Papers.arxiv_2405_19651

open Finset Real TauCeti.Real

public section

/-- The Wallis ratio `W_n = (2n - 1)!! / (2n)!! = (2n).choose n / 4^n`. -/
noncomputable def wallisRatio (n : ℕ) : ℝ :=
  Real.centralBinomHalf n

/-- Unfolding lemma for `wallisRatio`. -/
theorem wallisRatio_def (n : ℕ) : wallisRatio n = Real.centralBinomHalf n := by
  rw [wallisRatio]

@[simp]
theorem wallisRatio_zero : wallisRatio 0 = 1 := by
  rw [wallisRatio_def, Real.centralBinomHalf_zero]

@[simp]
theorem wallisRatio_one : wallisRatio 1 = 1 / 2 := by
  rw [wallisRatio_def, Real.centralBinomHalf_one]

@[simp]
theorem wallisRatio_two : wallisRatio 2 = 3 / 8 := by
  rw [wallisRatio_def, Real.centralBinomHalf_two]

/-- Positivity of the Wallis ratio `W_n > 0`. -/
theorem wallisRatio_pos (n : ℕ) : 0 < wallisRatio n := by
  rw [wallisRatio_def]
  exact Real.centralBinomHalf_pos n

/-- Nonnegativity of the Wallis ratio `0 ≤ W_n`. -/
theorem wallisRatio_nonneg (n : ℕ) : 0 ≤ wallisRatio n :=
  (wallisRatio_pos n).le

/-- Nonvanishing of the Wallis ratio `W_n ≠ 0`. -/
theorem wallisRatio_ne_zero (n : ℕ) : wallisRatio n ≠ 0 :=
  (wallisRatio_pos n).ne'

/-- Recurrence relation `W_{n+1} = ((n + 1/2) / (n + 1)) * W_n`. -/
theorem wallisRatio_succ (n : ℕ) :
    wallisRatio (n + 1) = ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) * wallisRatio n := by
  rw [wallisRatio_def, wallisRatio_def, Real.centralBinomHalf_succ]
  field_simp

/-- Ratio `W_{n+1} / W_n = (n + 1/2) / (n + 1)`. -/
theorem wallisRatio_succ_div (n : ℕ) :
    wallisRatio (n + 1) / wallisRatio n = ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) := by
  rw [wallisRatio_succ, mul_div_cancel_right₀ _ (wallisRatio_ne_zero n)]

/-- Gamma-function representation `W_n = Γ(n + 1/2) / (Γ(1/2) * Γ(n + 1))`. -/
theorem wallisRatio_eq_gamma (n : ℕ) :
    wallisRatio n =
      Real.Gamma ((n : ℝ) + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma ((n : ℝ) + 1)) := by
  have h1 : Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma (1 / 2) =
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
    induction n with
    | zero =>
      simp [(Real.Gamma_pos_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)).ne']
    | succ m ih =>
      rw [Nat.cast_add_one, add_right_comm,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m]),
        mul_div_assoc, ih, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]
      ring
  have h2 : Real.Gamma ((n : ℝ) + 1) = (Nat.factorial n : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial n
  rw [wallisRatio_def, Real.centralBinomHalf_eq_ascPochhammer_div_factorial, h2, ← h1,
    div_div]

/-- Maclaurin coefficient `b_n` of `exp(K(√x))`, defined recursively by `b_0 = exp(π / 2)` and
`(n + 1) b_{n+1} = n b_n + (π / 8) ∑_{k=0}^n (W_k^2 / (k + 1)) b_{n-k}`. -/
noncomputable def expEllipticCoeff : ℕ → ℝ
  | 0 => Real.exp (Real.pi / 2)
  | n + 1 =>
      ((n : ℝ) * expEllipticCoeff n +
        (Real.pi / 8) * ∑ k ∈ range (n + 1),
          (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k)) / ((n : ℝ) + 1)

@[simp]
theorem expEllipticCoeff_zero : expEllipticCoeff 0 = Real.exp (Real.pi / 2) := by
  simp [expEllipticCoeff]

/-- Recurrence formula for `expEllipticCoeff (n + 1)`. -/
theorem expEllipticCoeff_succ (n : ℕ) :
    expEllipticCoeff (n + 1) =
      ((n : ℝ) / ((n : ℝ) + 1)) * expEllipticCoeff n +
        (Real.pi / (8 * ((n : ℝ) + 1))) * ∑ k ∈ range (n + 1),
          (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k) := by
  simp only [expEllipticCoeff]
  field_simp

/-- Multiplied recurrence
`(n + 1) b_{n+1} = n b_n + (π / 8) ∑_{k=0}^n (W_k^2 / (k + 1)) b_{n-k}`. -/
theorem succ_mul_expEllipticCoeff_succ (n : ℕ) :
    ((n : ℝ) + 1) * expEllipticCoeff (n + 1) =
      (n : ℝ) * expEllipticCoeff n +
        (Real.pi / 8) * ∑ k ∈ range (n + 1),
          (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (n - k) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [expEllipticCoeff]
  exact mul_div_cancel₀ _ hn

/-- Positivity of `b_n > 0` for all `n : ℕ`. -/
theorem expEllipticCoeff_pos (n : ℕ) : 0 < expEllipticCoeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [expEllipticCoeff_zero]
      exact Real.exp_pos _
    | succ m =>
      rw [expEllipticCoeff_succ]
      have h1 : 0 ≤ ((m : ℝ) / ((m : ℝ) + 1)) * expEllipticCoeff m := by
        have hm := ih m (Nat.lt_succ_self m)
        positivity
      have h2 : 0 < (Real.pi / (8 * ((m : ℝ) + 1))) * ∑ k ∈ range (m + 1),
          (wallisRatio k ^ 2 / ((k : ℝ) + 1)) * expEllipticCoeff (m - k) := by
        refine mul_pos (by positivity) ?_
        refine Finset.sum_pos (fun k _ ↦ ?_) Finset.nonempty_range_add_one
        have hk' : m - k < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m k)
        have hpos_b := ih (m - k) hk'
        have hpos_w := wallisRatio_pos k
        positivity
      linarith

/-- Explicit formula `b_1 = (1 / 8) π exp(π / 2)`. -/
theorem expEllipticCoeff_one :
    expEllipticCoeff 1 = (1 / 8) * Real.pi * Real.exp (Real.pi / 2) := by
  rw [expEllipticCoeff_succ]
  simp only [Nat.cast_zero, zero_add, zero_mul, mul_one, Finset.range_one,
    Finset.sum_singleton, tsub_zero, wallisRatio_zero, one_pow, div_one, one_mul,
    expEllipticCoeff_zero]
  ring

/-- Explicit formula `b_2 = (1 / 128) π (π + 9) exp(π / 2)`. -/
theorem expEllipticCoeff_two :
    expEllipticCoeff 2 = (1 / 128) * Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) := by
  rw [expEllipticCoeff_succ]
  simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, tsub_zero, Nat.sub_self, wallisRatio_zero, wallisRatio_one,
    expEllipticCoeff_zero, expEllipticCoeff_one]
  ring

/-- Explicit formula `b_3 = (π / 3072) (π^2 + 27 π + 150) exp(π / 2)`. -/
theorem expEllipticCoeff_three :
    expEllipticCoeff 3 =
      (Real.pi / 3072) * (Real.pi ^ 2 + 27 * Real.pi + 150) * Real.exp (Real.pi / 2) := by
  rw [expEllipticCoeff_succ]
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, Nat.cast_one, tsub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl,
    wallisRatio_zero, wallisRatio_one, wallisRatio_two,
    expEllipticCoeff_zero, expEllipticCoeff_one, expEllipticCoeff_two]
  ring

/-- Explicit ratio `b_0 / W_0 = exp(π / 2)`. -/
theorem expEllipticCoeff_div_wallisRatio_zero :
    expEllipticCoeff 0 / wallisRatio 0 = Real.exp (Real.pi / 2) := by
  simp

/-- Explicit ratio `b_1 / W_1 = (π / 4) exp(π / 2)`. -/
theorem expEllipticCoeff_div_wallisRatio_one :
    expEllipticCoeff 1 / wallisRatio 1 = (Real.pi / 4) * Real.exp (Real.pi / 2) := by
  rw [expEllipticCoeff_one, wallisRatio_one]
  ring

/-- Explicit ratio `b_2 / W_2 = π (π + 9) exp(π / 2) / 48`. -/
theorem expEllipticCoeff_div_wallisRatio_two :
    expEllipticCoeff 2 / wallisRatio 2 =
      Real.pi * (Real.pi + 9) * Real.exp (Real.pi / 2) / 48 := by
  rw [expEllipticCoeff_two, wallisRatio_two]
  ring

/-- The Maclaurin coefficient `c_n(p) = b_n - p W_n` of `G_p(x)`. -/
noncomputable def gCoeff (p : ℝ) (n : ℕ) : ℝ :=
  expEllipticCoeff n - p * wallisRatio n

/-- Unfolding lemma for `gCoeff`. -/
theorem gCoeff_def (p : ℝ) (n : ℕ) :
    gCoeff p n = expEllipticCoeff n - p * wallisRatio n := by
  rw [gCoeff]

/-- `F_p(x) = (1 - x)^p exp(K(√x))` on `(0, 1)`. -/
noncomputable def funcF (p x : ℝ) : ℝ :=
  (1 - x) ^ p * Real.exp (legendreK (Real.sqrt x))

/-- Unfolding lemma for `funcF`. -/
theorem funcF_def (p x : ℝ) :
    funcF p x = (1 - x) ^ p * Real.exp (legendreK (Real.sqrt x)) := by
  rw [funcF]

/-- `G_p(x) = exp(K(√x)) - p / √(1 - x)` on `(0, 1)`. -/
noncomputable def funcG (p x : ℝ) : ℝ :=
  Real.exp (legendreK (Real.sqrt x)) - p / Real.sqrt (1 - x)

/-- Unfolding lemma for `funcG`. -/
theorem funcG_def (p x : ℝ) :
    funcG p x = Real.exp (legendreK (Real.sqrt x)) - p / Real.sqrt (1 - x) := by
  rw [funcG]

/-- The auxiliary function `G(x) = ((π / 8) F(1/2, 1/2; 2; x) - 1/2) exp(K(√x))`. -/
noncomputable def auxG (x : ℝ) : ℝ :=
  ((Real.pi / 8) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 1 / 2) *
    Real.exp (legendreK (Real.sqrt x))

/-- Unfolding lemma for `auxG`. -/
theorem auxG_def (x : ℝ) :
    auxG x =
      ((Real.pi / 8) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 1 / 2) *
        Real.exp (legendreK (Real.sqrt x)) := by
  rw [auxG]

/-- The auxiliary function
`g(x) = F(3/2, 3/2; 3; x) + π F(3/2, 3/2; 2; x) F(1/2, 1/2; 2; x) - 4 F(3/2, 3/2; 2; x)`. -/
noncomputable def auxLittleG (x : ℝ) : ℝ :=
  ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x +
    Real.pi * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 x *
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x -
    4 * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 x

/-- Unfolding lemma for `auxLittleG`. -/
theorem auxLittleG_def (x : ℝ) :
    auxLittleG x =
      ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x +
        Real.pi * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 x *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x -
        4 * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 x := by
  rw [auxLittleG]

/-- The auxiliary function
`g_0(x) = (1 - x) F(3/2, 3/2; 3; x) + π F(1/2, 1/2; 2; x)^2 - 4 F(1/2, 1/2; 2; x)`. -/
noncomputable def auxLittleG0 (x : ℝ) : ℝ :=
  (1 - x) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x +
    Real.pi * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x ^ 2 -
    4 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x

/-- Unfolding lemma for `auxLittleG0`. -/
theorem auxLittleG0_def (x : ℝ) :
    auxLittleG0 x =
      (1 - x) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x +
        Real.pi * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x ^ 2 -
        4 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x := by
  rw [auxLittleG0]

/-- The Maclaurin coefficient sequence `u_n` of `g_0(x)`. -/
noncomputable def uSeq (n : ℕ) : ℝ :=
  Real.pi * ∑ k ∈ range (n + 1),
      (wallisRatio k ^ 2 * wallisRatio (n - k) ^ 2) / (((k : ℝ) + 1) * ((n - k : ℕ) + 1)) -
    6 * (2 * (n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) * wallisRatio n ^ 2

/-- Unfolding lemma for `uSeq`. -/
theorem uSeq_def (n : ℕ) :
    uSeq n =
      Real.pi * ∑ k ∈ range (n + 1),
          (wallisRatio k ^ 2 * wallisRatio (n - k) ^ 2) / (((k : ℝ) + 1) * ((n - k : ℕ) + 1)) -
        6 * (2 * (n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) * wallisRatio n ^ 2 := by
  rw [uSeq]

/-- Partial sums `v_n = ∑_{k=0}^n u_k`, the Maclaurin coefficients of `g(x) = g_0(x) / (1 - x)`. -/
noncomputable def vSeq (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), uSeq k

/-- Unfolding lemma for `vSeq`. -/
theorem vSeq_def (n : ℕ) : vSeq n = ∑ k ∈ range (n + 1), uSeq k := by
  rw [vSeq]

/-- The truncated Taylor remainder
`R_{p,m}(x) = exp(K(√x)) - p / √(1 - x) - ∑_{n=0}^m c_n(p) x^n`. -/
noncomputable def remG (p : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  funcG p x - ∑ n ∈ range (m + 1), gCoeff p n * x ^ n

/-- Unfolding lemma for `remG`. -/
theorem remG_def (p : ℝ) (m : ℕ) (x : ℝ) :
    remG p m x = funcG p x - ∑ n ∈ range (m + 1), gCoeff p n * x ^ n := by
  rw [remG]

/-- The symmetry quotient `H(x) = (G_4(x) - G_4(1 - x)) / (1 - 2x)`. -/
noncomputable def symDiffRatio (x : ℝ) : ℝ :=
  (funcG 4 x - funcG 4 (1 - x)) / (1 - 2 * x)

/-- Unfolding lemma for `symDiffRatio`. -/
theorem symDiffRatio_def (x : ℝ) :
    symDiffRatio x = (funcG 4 x - funcG 4 (1 - x)) / (1 - 2 * x) := by
  rw [symDiffRatio]

/-- The normalized quotient `J(x) = (exp(K(√x)) - exp(π / 2)) / (1 / √(1 - x) - 1)`. -/
noncomputable def ratioJ (x : ℝ) : ℝ :=
  (Real.exp (legendreK (Real.sqrt x)) - Real.exp (Real.pi / 2)) /
    (1 / Real.sqrt (1 - x) - 1)

/-- Unfolding lemma for `ratioJ`. -/
theorem ratioJ_def (x : ℝ) :
    ratioJ x =
      (Real.exp (legendreK (Real.sqrt x)) - Real.exp (Real.pi / 2)) /
        (1 / Real.sqrt (1 - x) - 1) := by
  rw [ratioJ]

end

end Papers.arxiv_2405_19651

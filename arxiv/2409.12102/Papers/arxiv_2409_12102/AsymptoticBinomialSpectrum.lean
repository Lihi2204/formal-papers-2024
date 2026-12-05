module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2409_12102.MatrixSpectralPrelim

import PaperLib.LinearAlgebra.Matrix.EigenvectorIdentity
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Asymptotic Binomial Lead Matrix: Definitions, Gershgorin Radii, and Largest Eigenvalue

This module formalizes the matrix definitions, Gershgorin disk analysis, spectral symmetry, and
largest-eigenvalue convergence results from Section 4.3 of Vivek Kaushik, *Cyclicity Analysis of
the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`). Under standard Lean axioms, we prove
exact binomial telescoping formulas for the Gershgorin radii, the Gershgorin-radius limit
conjecture, spectral symmetry of `i Ω`, exact spectra at `N = 2, 3`, and unconditional
convergence of `asymptoticBinomialMaxEig`.

## Main declarations

* `asymptoticBinomialEntry`, `asymptoticBinomialSkew`, `asymptoticBinomialSkewLiteral`,
  `asymptoticBinomialHermitian`, `submatrix_succ_asymptoticBinomialHermitian`: asymptotic binomial
  entries, skew-symmetric and Hermitian matrices, and `Fin.succ` principal-submatrix block nesting.
* `asymptoticBinomialGershgorinRadius`, `sum_range_asymptoticBinomial_telescope`,
  `asymptoticBinomialGershgorinRadius_last`, `asymptoticBinomialGershgorinRadius_sub`,
  `asymptoticBinomialGershgorinRadius_sub_two`, `centralBinom_div_two_pow_strictAnti`,
  `asymptoticBinomialGershgorinRadius_le_one`, `tendsto_asymptoticBinomialGershgorinRadius`:
  Gershgorin row sums, exact telescoping evaluation, uniform bound `≤ 1`, and convergence.
* `eigenvalues₀_I_smul_map_ofReal_eq_neg_rev`, `asymptoticBinomialMaxEig`,
  `monotone_asymptoticBinomialMaxEig`, `asymptoticBinomialMaxEig_le_one`,
  `asymptoticBinomialMaxEig_two`, `asymptoticBinomialMaxEig_three`,
  `exists_tendsto_asymptoticBinomialMaxEig`: spectral symmetry, exact `N = 2, 3` eigenvalues, and
  unconditional convergence of `asymptoticBinomialMaxEig`.

## Source correspondence

* Matrix entries and block nesting (`ch4-cyclicouprocess.tex`, §4.3, Theorem 4.7, eq. 4.24).
* Gershgorin radii and limit (`ch4-cyclicouprocess.tex`, §4.3.1, eq. 4.35, Conjecture 4.1,
  eqs. 4.36–4.39).
* Largest-eigenvalue convergence (`ch4-cyclicouprocess.tex`, §4.3.1, Theorem 4.8).

## Formalization notes

* In `arXiv:2409.12102v1`, equation `(4.24)` writes the side condition `j, k ≠ N` rather than
  `(j, k) ≠ (N, N)`; equations `(4.32)`–`(4.40)` all use `(j, k) ≠ (N, N)`
  (`asymptoticBinomialSkew`), while `asymptoticBinomialSkewLiteral` records the literal
  `j, k ≠ N` variant (which collapses `N = 2` to zero).
-/

public section

namespace Papers.arxiv_2409_12102

open Filter Topology Matrix
open scoped Matrix

/-! ### 1. Asymptotic Binomial Skew-Symmetric and Hermitian Matrices -/

/-- Entry kernel `(1 / 2) ^ (a + b) * ((a - b) / (a + b)) * choose (a + b) b` for `a + b ≠ 0`
(and `0` at `a = b = 0`), representing the `(j, k)` entry of the asymptotic binomial skew-symmetric
matrix in reflected indices `a = N - 1 - j` and `b = N - 1 - k`. -/
noncomputable def asymptoticBinomialEntry (a b : ℕ) : ℝ :=
  if a + b = 0 then 0
  else (1 / 2 : ℝ) ^ (a + b) * (((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))) *
    (Nat.choose (a + b) b : ℝ)

/-- Explicit formula for `asymptoticBinomialEntry`. -/
theorem asymptoticBinomialEntry_def (a b : ℕ) :
    asymptoticBinomialEntry a b =
      if a + b = 0 then 0
      else (1 / 2 : ℝ) ^ (a + b) * (((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))) *
        (Nat.choose (a + b) b : ℝ) := by rfl

@[simp, grind =]
theorem asymptoticBinomialEntry_self (a : ℕ) : asymptoticBinomialEntry a a = 0 := by
  simp [asymptoticBinomialEntry_def]

/-- Swapping the two indices negates `asymptoticBinomialEntry`. -/
theorem asymptoticBinomialEntry_swap (a b : ℕ) :
    asymptoticBinomialEntry b a = -asymptoticBinomialEntry a b := by
  rw [asymptoticBinomialEntry_def, asymptoticBinomialEntry_def, add_comm b a]
  split_ifs with h0
  · simp
  · rw [Nat.choose_symm_add]; ring

/-- Along `a = 0` and `b ≠ 0`, `asymptoticBinomialEntry 0 b = -(1 / 2) ^ b`. -/
theorem asymptoticBinomialEntry_zero_left {b : ℕ} (hb : b ≠ 0) :
    asymptoticBinomialEntry 0 b = -(1 / 2 : ℝ) ^ b := by
  have hb_real : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [asymptoticBinomialEntry_def]
  split_ifs with h0
  · exact absurd (by omega : b = 0) hb
  · simp only [zero_add, Nat.cast_zero, zero_sub, Nat.choose_self, Nat.cast_one, mul_one]
    rw [neg_div, div_self hb_real]; ring

/-- Along `a ≠ 0` and `b = 0`, `asymptoticBinomialEntry a 0 = (1 / 2) ^ a`. -/
theorem asymptoticBinomialEntry_zero_right {a : ℕ} (ha : a ≠ 0) :
    asymptoticBinomialEntry a 0 = (1 / 2 : ℝ) ^ a := by
  linarith [asymptoticBinomialEntry_swap a 0, asymptoticBinomialEntry_zero_left ha]

/-- The `N × N` real skew-symmetric asymptotic binomial lead matrix with `(j, k)` entry
`asymptoticBinomialEntry (N - 1 - j) (N - 1 - k)` (vanishing along the boundary only at the
bottom-right corner `(N - 1, N - 1)`). -/
noncomputable def asymptoticBinomialSkew (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ asymptoticBinomialEntry (N - 1 - j.1) (N - 1 - k.1)

/-- Explicit matrix constructor formula for `asymptoticBinomialSkew`. -/
theorem asymptoticBinomialSkew_def (N : ℕ) :
    asymptoticBinomialSkew N =
      Matrix.of fun j k ↦ asymptoticBinomialEntry (N - 1 - j.1) (N - 1 - k.1) := by rfl

@[simp, grind =]
theorem asymptoticBinomialSkew_apply (N : ℕ) (j k : Fin N) :
    asymptoticBinomialSkew N j k = asymptoticBinomialEntry (N - 1 - j.1) (N - 1 - k.1) := by rfl

/-- Every diagonal entry of `asymptoticBinomialSkew N` is zero. -/
theorem asymptoticBinomialSkew_apply_self (N : ℕ) (j : Fin N) :
    asymptoticBinomialSkew N j j = 0 := by simp

@[simp]
theorem transpose_asymptoticBinomialSkew (N : ℕ) :
    (asymptoticBinomialSkew N)ᵀ = -asymptoticBinomialSkew N := by
  ext j k; exact asymptoticBinomialEntry_swap _ _

/-- Deleting the first row and column of `asymptoticBinomialSkew (N + 1)` recovers
`asymptoticBinomialSkew N`. -/
@[simp]
theorem submatrix_succ_asymptoticBinomialSkew (N : ℕ) :
    (asymptoticBinomialSkew (N + 1)).submatrix Fin.succ Fin.succ = asymptoticBinomialSkew N := by
  ext j k
  simp only [submatrix_apply, asymptoticBinomialSkew_apply, Fin.val_succ]
  congr 1 <;> omega

/-- Literal boundary variant of the `N × N` skew-symmetric asymptotic binomial matrix setting the
entire last row `j.1 + 1 = N` and last column `k.1 + 1 = N` to zero. -/
noncomputable def asymptoticBinomialSkewLiteral (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    if j.1 + 1 = N ∨ k.1 + 1 = N then 0 else asymptoticBinomialEntry (N - 1 - j.1) (N - 1 - k.1)

/-- Explicit matrix constructor formula for `asymptoticBinomialSkewLiteral`. -/
theorem asymptoticBinomialSkewLiteral_def (N : ℕ) :
    asymptoticBinomialSkewLiteral N = Matrix.of fun j k ↦
      if j.1 + 1 = N ∨ k.1 + 1 = N then 0
      else asymptoticBinomialEntry (N - 1 - j.1) (N - 1 - k.1) := by rfl

@[simp, grind =]
theorem asymptoticBinomialSkewLiteral_apply (N : ℕ) (j k : Fin N) :
    asymptoticBinomialSkewLiteral N j k =
      if j.1 + 1 = N ∨ k.1 + 1 = N then 0
      else asymptoticBinomialEntry (N - 1 - j.1) (N - 1 - k.1) := by rfl

@[simp]
theorem transpose_asymptoticBinomialSkewLiteral (N : ℕ) :
    (asymptoticBinomialSkewLiteral N)ᵀ = -asymptoticBinomialSkewLiteral N := by
  ext j k
  change asymptoticBinomialSkewLiteral N k j = -asymptoticBinomialSkewLiteral N j k
  rw [asymptoticBinomialSkewLiteral_apply, asymptoticBinomialSkewLiteral_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact asymptoticBinomialEntry_swap _ _

/-- On all interior indices `j.1 + 1 < N` and `k.1 + 1 < N`, `asymptoticBinomialSkewLiteral N`
agrees with `asymptoticBinomialSkew N`. -/
theorem asymptoticBinomialSkewLiteral_eq_of_lt {N : ℕ} {j k : Fin N}
    (hj : j.1 + 1 < N) (hk : k.1 + 1 < N) :
    asymptoticBinomialSkewLiteral N j k = asymptoticBinomialSkew N j k := by
  simp [asymptoticBinomialSkewLiteral_apply, show ¬(j.1 + 1 = N ∨ k.1 + 1 = N) by omega]

/-- For every `N ≥ 2`, `asymptoticBinomialSkewLiteral N` differs from `asymptoticBinomialSkew N`
along the last column (`(N - 2, N - 1)` entry `0` versus `1 / 2`). -/
theorem asymptoticBinomialSkewLiteral_ne_asymptoticBinomialSkew {N : ℕ} (hN : 2 ≤ N) :
    asymptoticBinomialSkewLiteral N ≠ asymptoticBinomialSkew N := by
  intro heq
  let j : Fin N := ⟨N - 2, by omega⟩
  let k : Fin N := ⟨N - 1, by omega⟩
  have hval := congr_fun (congr_fun heq j) k
  have hlhs : asymptoticBinomialSkewLiteral N j k = 0 := by
    rw [asymptoticBinomialSkewLiteral_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by dsimp [k]; omega)) h
  have hrhs : asymptoticBinomialSkew N j k = 1 / 2 := by
    rw [asymptoticBinomialSkew_apply, show N - 1 - j.1 = 1 by dsimp [j]; omega,
      show N - 1 - k.1 = 0 by dsimp [k]; omega, asymptoticBinomialEntry_zero_right one_ne_zero,
      pow_one]
  linarith

/-- At `N = 2`, the literal condition `j, k ≠ N` collapses the entire `2 × 2` matrix
`asymptoticBinomialSkewLiteral 2` to zero. -/
@[simp]
theorem asymptoticBinomialSkewLiteral_two : asymptoticBinomialSkewLiteral 2 = 0 := by
  ext j k; fin_cases j <;> fin_cases k <;> simp [asymptoticBinomialSkewLiteral_apply]

/-- The `N × N` complex Hermitian asymptotic binomial matrix
`A_N = i • (asymptoticBinomialSkew N).map Complex.ofReal`. -/
noncomputable def asymptoticBinomialHermitian (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • (asymptoticBinomialSkew N).map Complex.ofReal

/-- Explicit formula for `asymptoticBinomialHermitian`. -/
theorem asymptoticBinomialHermitian_def (N : ℕ) :
    asymptoticBinomialHermitian N =
      Complex.I • (asymptoticBinomialSkew N).map Complex.ofReal := by rfl

@[simp, grind =]
theorem asymptoticBinomialHermitian_apply (N : ℕ) (j k : Fin N) :
    asymptoticBinomialHermitian N j k = Complex.I * (asymptoticBinomialSkew N j k : ℂ) := by rfl

/-- Every diagonal entry of `asymptoticBinomialHermitian N` is zero. -/
theorem asymptoticBinomialHermitian_apply_self (N : ℕ) (j : Fin N) :
    asymptoticBinomialHermitian N j j = 0 := by simp

/-- `asymptoticBinomialHermitian N` is Hermitian for every `N : ℕ`. -/
theorem isHermitian_asymptoticBinomialHermitian (N : ℕ) :
    (asymptoticBinomialHermitian N).IsHermitian :=
  isHermitian_I_smul_map_ofReal (transpose_asymptoticBinomialSkew N)

/-- Deleting the first row and column of `asymptoticBinomialHermitian (N + 1)` recovers
`asymptoticBinomialHermitian N`. -/
@[simp]
theorem submatrix_succ_asymptoticBinomialHermitian (N : ℕ) :
    (asymptoticBinomialHermitian (N + 1)).submatrix Fin.succ Fin.succ =
      asymptoticBinomialHermitian N := by
  ext j k
  simp only [submatrix_apply, asymptoticBinomialHermitian_apply]
  rw [← submatrix_apply (asymptoticBinomialSkew (N + 1)), submatrix_succ_asymptoticBinomialSkew]

/-! ### 2. Gershgorin Radii and Unconditional Asymptotic Evaluation -/

/-- The `j`-th Gershgorin row-sum radius `R_{N, j} = ∑ k, ‖A_{N, j, k}‖` of
`asymptoticBinomialHermitian N` (centered at the zero diagonal entry `A_{N, j, j} = 0`). -/
noncomputable def asymptoticBinomialGershgorinRadius (N : ℕ) (j : Fin N) : ℝ :=
  ∑ k : Fin N, ‖asymptoticBinomialHermitian N j k‖

/-- Explicit sum formula for `asymptoticBinomialGershgorinRadius`. -/
theorem asymptoticBinomialGershgorinRadius_def (N : ℕ) (j : Fin N) :
    asymptoticBinomialGershgorinRadius N j = ∑ k : Fin N, ‖asymptoticBinomialHermitian N j k‖ := by
  rfl

private lemma asymptoticBinomialGershgorinRadius_eq_sum_range (N : ℕ) (j : Fin N) :
    asymptoticBinomialGershgorinRadius N j =
      ∑ b ∈ Finset.range N, |asymptoticBinomialEntry (N - 1 - j.1) b| := by
  rw [asymptoticBinomialGershgorinRadius_def]
  simp_rw [asymptoticBinomialHermitian_apply, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, asymptoticBinomialSkew_apply]
  rw [← Equiv.sum_comp Fin.revPerm
    (fun k : Fin N ↦ |asymptoticBinomialEntry (N - 1 - j.1) (N - 1 - k.1)|), Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 < N := k.isLt
  congr 2; simp only [Fin.revPerm_apply, Fin.val_rev]; omega

/-- **Exact binomial telescoping identity.** For every `a ≥ 1` and `B : ℕ`,
`∑_{b=0}^B ((a - b) / (a + b)) * choose (a + b) b * (1 / 2) ^ (a + b) =
  choose (a + B) B * (1 / 2) ^ (a + B)`. -/
theorem sum_range_asymptoticBinomial_telescope {a : ℕ} (ha : 1 ≤ a) (B : ℕ) :
    ∑ b ∈ Finset.range (B + 1),
        ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) *
          (Nat.choose (a + b) b : ℝ) * (1 / 2 : ℝ) ^ (a + b) =
      (Nat.choose (a + B) B : ℝ) * (1 / 2 : ℝ) ^ (a + B) := by
  induction B with
  | zero => simp [div_self (by positivity : (a : ℝ) ≠ 0)]
  | succ B ih =>
    rw [Finset.sum_range_succ, ih]
    have hab_real : ((a : ℝ) + (B : ℝ) + 1) * (Nat.choose (a + B) B : ℝ) =
        (Nat.choose (a + (B + 1)) (B + 1) : ℝ) * ((B : ℝ) + 1) := by
      simpa [Nat.add_assoc, add_assoc] using
        congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq (a + B) B)
    let d : ℝ := (a : ℝ) + ((B : ℝ) + 1)
    have hd : d ≠ 0 := by dsimp [d]; positivity
    have hch : (Nat.choose (a + B) B : ℝ) =
        (((B : ℝ) + 1) / d) * (Nat.choose (a + (B + 1)) (B + 1) : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hd]; dsimp [d]; linear_combination hab_real
    have hpow : (1 / 2 : ℝ) ^ (a + B) = 2 * (1 / 2 : ℝ) ^ (a + (B + 1)) := by
      rw [show a + (B + 1) = (a + B) + 1 by omega, pow_succ]; ring
    have hsum : 2 * (((B : ℝ) + 1) / d) + ((a : ℝ) - ((B : ℝ) + 1)) / d = 1 := by
      rw [← mul_div_assoc, ← add_div,
        show 2 * ((B : ℝ) + 1) + ((a : ℝ) - ((B : ℝ) + 1)) = d by dsimp [d]; ring, div_self hd]
    rw [hch, hpow, Nat.cast_add, Nat.cast_one]
    linear_combination
      (Nat.choose (a + (B + 1)) (B + 1) : ℝ) * (1 / 2 : ℝ) ^ (a + (B + 1)) * hsum

/-- Exact Gershgorin radius of the last row (`a = 0`, index `N - 1`):
`R_{N, N-1} = 1 - (1 / 2) ^ (N - 1)` for `1 ≤ N`. -/
theorem asymptoticBinomialGershgorinRadius_last {N : ℕ} (hN : 1 ≤ N) :
    asymptoticBinomialGershgorinRadius N ⟨N - 1, by omega⟩ = 1 - (1 / 2 : ℝ) ^ (N - 1) := by
  rw [asymptoticBinomialGershgorinRadius_eq_sum_range,
    show N - 1 - (⟨N - 1, by omega⟩ : Fin N).1 = 0 from Nat.sub_self (N - 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [Nat.succ_sub_one]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega), asymptoticBinomialEntry_zero_left (by omega),
      abs_neg, abs_of_nonneg (by positivity), pow_succ]; ring

/-- Exact closed-form Gershgorin radius for `1 ≤ a < N` at row `N - 1 - a`:
`R_{N, N - 1 - a} = choose (2a) a / 2 ^ (2a - 1) - choose (a + N - 1) (N - 1) / 2 ^ (a + N - 1)`. -/
theorem asymptoticBinomialGershgorinRadius_sub {N a : ℕ} (ha : 1 ≤ a) (haN : a < N) :
    asymptoticBinomialGershgorinRadius N ⟨N - 1 - a, by omega⟩ =
      (Nat.choose (2 * a) a : ℝ) / 2 ^ (2 * a - 1) -
        (Nat.choose (a + N - 1) (N - 1) : ℝ) / 2 ^ (a + N - 1) := by
  rw [asymptoticBinomialGershgorinRadius_eq_sum_range,
    show N - 1 - (⟨N - 1 - a, by omega⟩ : Fin N).1 = a by dsimp; omega]
  set f : ℕ → ℝ := fun b ↦
    ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) *
      (Nat.choose (a + b) b : ℝ) * (1 / 2 : ℝ) ^ (a + b)
  have hentry : ∀ b, asymptoticBinomialEntry a b = f b := fun b ↦ by
    simp only [asymptoticBinomialEntry_def, show a + b ≠ 0 by omega, ↓reduceIte, f]; ring
  simp_rw [hentry]
  have hsplit : ∑ b ∈ Finset.range N, |f b| = 2 * (∑ b ∈ Finset.range (a + 1), f b) -
      ∑ b ∈ Finset.range N, f b := by
    have h1 := (Finset.sum_range_add_sum_Ico (fun b ↦ |f b|) (by omega : a + 1 ≤ N)).symm
    have h2 := (Finset.sum_range_add_sum_Ico f (by omega : a + 1 ≤ N)).symm
    have hpos : ∑ b ∈ Finset.range (a + 1), |f b| = ∑ b ∈ Finset.range (a + 1), f b := by
      refine Finset.sum_congr rfl fun b hb ↦ abs_of_nonneg ?_
      have hnum : 0 ≤ (a : ℝ) - (b : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast Finset.mem_range_succ_iff.mp hb)
      dsimp [f]; positivity
    have hneg : ∑ b ∈ Finset.Ico (a + 1) N, |f b| = -∑ b ∈ Finset.Ico (a + 1) N, f b := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ abs_of_nonpos ?_
      have hnum : (a : ℝ) - (b : ℝ) ≤ 0 :=
        sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by linarith [(Finset.mem_Ico.mp hb).1]))
      dsimp [f]; rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hnum (by positivity)) (by positivity)
    linarith
  rw [hsplit, sum_range_asymptoticBinomial_telescope ha a]
  conv_lhs => rw [show N = (N - 1) + 1 by omega]
  rw [sum_range_asymptoticBinomial_telescope ha (N - 1),
    show a + a = 2 * a from (two_mul a).symm, show a + (N - 1) = a + N - 1 by omega]
  have hp2a : (1 / 2 : ℝ) ^ (2 * a) = (1 / 2 : ℝ) / 2 ^ (2 * a - 1) := by
    conv_lhs => rw [show 2 * a = (2 * a - 1) + 1 by omega, pow_succ]
    rw [one_div, inv_pow, div_eq_mul_inv]; ring
  rw [hp2a, one_div, inv_pow, div_eq_mul_inv]; ring

/-- Specialization to `a = 1` (`2 ≤ N`): `R_{N, N - 2} = 1 - N / 2 ^ N`. -/
theorem asymptoticBinomialGershgorinRadius_sub_two {N : ℕ} (hN : 2 ≤ N) :
    asymptoticBinomialGershgorinRadius N ⟨N - 2, by omega⟩ = 1 - (N : ℝ) / 2 ^ N := by
  have hidx : (⟨N - 2, by omega⟩ : Fin N) = ⟨N - 1 - 1, by omega⟩ := by ext; dsimp; omega
  rw [hidx, asymptoticBinomialGershgorinRadius_sub le_rfl (by omega), show 1 + N - 1 = N by omega]
  have hch : Nat.choose N (N - 1) = N := by
    conv_lhs => rw [← Nat.choose_symm (by omega : N - 1 ≤ N)]
    rw [show N - (N - 1) = 1 by omega, Nat.choose_one_right]
  rw [hch]; norm_num

/-- Strict decrease of the asymptotic Gershgorin-radius limit `(choose (2a) a) / 2 ^ (2a - 1)`
for `a ≥ 1`. -/
theorem centralBinom_div_two_pow_strictAnti {a : ℕ} (ha : 1 ≤ a) :
    (Nat.choose (2 * (a + 1)) (a + 1) : ℝ) / 2 ^ (2 * (a + 1) - 1) <
      (Nat.choose (2 * a) a : ℝ) / 2 ^ (2 * a - 1) := by
  have hrec1 := Nat.add_one_mul_choose_eq (2 * a + 1) a
  have hrec2 : (2 * a + 1) * Nat.choose (2 * a) a = Nat.choose (2 * a + 1) a * (a + 1) := by
    rw [← Nat.choose_symm_half a]; exact Nat.add_one_mul_choose_eq (2 * a) a
  have hrec_nat : Nat.choose (2 * (a + 1)) (a + 1) * (a + 1) =
      2 * (2 * a + 1) * Nat.choose (2 * a) a := by
    rw [show 2 * (a + 1) = 2 * a + 2 by ring]; nlinarith [hrec1, hrec2]
  have hrec_real : (Nat.choose (2 * (a + 1)) (a + 1) : ℝ) * ((a : ℝ) + 1) =
      (4 * (a : ℝ) + 2) * (Nat.choose (2 * a) a : ℝ) := by
    have hc := congrArg (Nat.cast (R := ℝ)) hrec_nat; push_cast at hc; linarith
  have hch_pos : (0 : ℝ) < (Nat.choose (2 * a) a : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : a ≤ 2 * a)
  have hpow : (2 : ℝ) ^ (2 * (a + 1) - 1) = 4 * (2 : ℝ) ^ (2 * a - 1) := by
    rw [show 2 * (a + 1) - 1 = (2 * a - 1) + 2 by omega, pow_add]; ring
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * a - 1) := by positivity
  have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  rw [hpow, div_lt_div_iff₀ (by positivity) hp_pos]; nlinarith

/-- Nonincreasing monotonicity of `(choose (2a) a) / 2 ^ (2a - 1)` for `1 ≤ a ≤ b`. -/
theorem centralBinom_div_two_pow_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (Nat.choose (2 * b) b : ℝ) / 2 ^ (2 * b - 1) ≤
      (Nat.choose (2 * a) a : ℝ) / 2 ^ (2 * a - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := (centralBinom_div_two_pow_strictAnti (a := a + d) (by omega)).le
    simpa [Nat.add_assoc] using hstep.trans (ih (Nat.le_add_right a d))

private lemma centralBinom_div_two_pow_le_one {a : ℕ} (ha : 1 ≤ a) :
    (Nat.choose (2 * a) a : ℝ) / 2 ^ (2 * a - 1) ≤ 1 := by
  have hle := centralBinom_div_two_pow_le_of_le le_rfl ha
  norm_num at hle; exact hle

/-- Every Gershgorin disk radius of `asymptoticBinomialHermitian N` is bounded above by `1`. -/
theorem asymptoticBinomialGershgorinRadius_le_one (N : ℕ) (j : Fin N) :
    asymptoticBinomialGershgorinRadius N j ≤ 1 := by
  have hj_lt : j.1 < N := j.isLt
  have hN : 1 ≤ N := by omega
  let a : ℕ := N - 1 - j.1
  rw [show j = ⟨N - 1 - a, by omega⟩ by ext; dsimp [a]; omega]
  rcases eq_or_ne a 0 with ha0 | ha0
  · rw [show (⟨N - 1 - a, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ by ext; simp [ha0],
      asymptoticBinomialGershgorinRadius_last hN]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - 1) by positivity]
  · have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    rw [asymptoticBinomialGershgorinRadius_sub ha (by dsimp [a]; omega)]
    linarith [centralBinom_div_two_pow_le_one ha,
      show (0 : ℝ) ≤ (Nat.choose (a + N - 1) (N - 1) : ℝ) / 2 ^ (a + N - 1) by positivity]

private lemma nat_choose_le_pow (n j : ℕ) : Nat.choose n j ≤ n ^ j := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => simp
    | succ m =>
      calc
        Nat.choose (m + 1) (j + 1)
          ≤ Nat.choose (m + 1) (j + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ = (m + 1) * Nat.choose m j := (Nat.add_one_mul_choose_eq m j).symm
        _ ≤ (m + 1) * m ^ j := Nat.mul_le_mul_left _ (ih m)
        _ ≤ (m + 1) * (m + 1) ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) j)
        _ = (m + 1) ^ (j + 1) := (pow_succ' (m + 1) j).symm

/-- **Asymptotic limit of the Gershgorin radii.** For every fixed offset `j : ℕ` from the last
row, `R_{N, N - 1 - j}` converges as `N → ∞` to `1` when `j = 0` and to
`choose (2j) j / 2 ^ (2j - 1)` when `j > 0`. -/
theorem tendsto_asymptoticBinomialGershgorinRadius (j : ℕ) :
    Tendsto
      (fun N : ℕ ↦
        if h : j < N then asymptoticBinomialGershgorinRadius N ⟨N - 1 - j, by omega⟩ else 0)
      atTop
      (𝓝 (if j = 0 then 1 else (Nat.choose (2 * j) j : ℝ) / 2 ^ (2 * j - 1))) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [↓reduceIte]
    have hlim : Tendsto (fun N : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (N - 1)) atTop (𝓝 1) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by positivity) (by norm_num)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun N hN ↦ by omega⟩ :
          Tendsto (fun N : ℕ ↦ N - 1) atTop atTop)
      simpa using tendsto_const_nhds.sub hpow
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [hN, ↓reduceDIte, Nat.sub_zero]
    exact (asymptoticBinomialGershgorinRadius_last hN).symm
  · simp only [hj0, ↓reduceIte]
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    have hch_zero : Tendsto (fun n : ℕ ↦ (Nat.choose n j : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity)
        (fun n ↦ div_le_div_of_nonneg_right (by exact_mod_cast nat_choose_le_pow n j)
          (by positivity))
        (tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1 : ℝ) < 2))
    have hrem : Tendsto
        (fun N : ℕ ↦ (Nat.choose (j + N - 1) (N - 1) : ℝ) / (2 : ℝ) ^ (j + N - 1))
        atTop (𝓝 0) := by
      refine (hch_zero.comp ((tendsto_atTop_atTop (f := fun N : ℕ ↦ j + N - 1)).mpr fun b ↦
        ⟨b + 1, fun N hN ↦ by omega⟩)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      dsimp only [Function.comp_def]
      rw [Nat.choose_symm_of_eq_add (by omega : j + N - 1 = j + (N - 1))]
    have hlim : Tendsto
        (fun N : ℕ ↦ (Nat.choose (2 * j) j : ℝ) / 2 ^ (2 * j - 1) -
          (Nat.choose (j + N - 1) (N - 1) : ℝ) / 2 ^ (j + N - 1))
        atTop (𝓝 ((Nat.choose (2 * j) j : ℝ) / 2 ^ (2 * j - 1))) := by
      simpa using tendsto_const_nhds.sub hrem
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop j] with N hN
    simp only [hN, ↓reduceDIte]
    exact (asymptoticBinomialGershgorinRadius_sub hj1 hN).symm

/-! ### 3. Spectral Symmetry and Largest Eigenvalue Convergence -/

/-- The multisets of unsorted and descending-sorted eigenvalues of a complex Hermitian matrix
agree. -/
theorem multiset_map_eigenvalues_eq_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    Multiset.map hB.eigenvalues Finset.univ.val =
      Multiset.map hB.eigenvalues₀ Finset.univ.val := by
  have h := congrArg (Multiset.map (RCLike.re : ℂ → ℝ))
    (hB.roots_charpoly_eq_eigenvalues.symm.trans hB.roots_charpoly_eq_eigenvalues₀)
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using h

/-- Equality of matrices implies equality of their sorted Hermitian eigenvalues. -/
theorem eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℂ} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (heq : M₁ = M₂)
    (i : Fin (Fintype.card ι)) : h₁.eigenvalues₀ i = h₂.eigenvalues₀ i := by subst heq; rfl

private lemma fin_cast_card_one (m : ℕ) :
    Fin.cast (Fintype.card_fin (m + 2)).symm (1 : Fin (m + 2)) =
      (1 : Fin (Fintype.card (Fin (m + 2)))) := by
  ext; change 1 = 1 % Fintype.card (Fin (m + 2))
  rw [Fintype.card_fin, Nat.mod_eq_of_lt (by omega)]

private lemma eq_of_antitone_of_multiset_map_eq {M : ℕ} {f g : Fin M → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hms : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) : f = g := by
  have hperm : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe]; simpa [List.ofFn_eq_map, Fin.univ_val_map] using hms
  have hpw : ∀ {h : Fin M → ℝ}, Antitone h → (List.ofFn h).Pairwise (· ≥ ·) := fun hh ↦ by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simpa [List.getElem_ofFn] using hh (Fin.mk_le_mk.mpr hij.le)
  exact List.ofFn_injective (hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (hpw hf) (hpw hg))

private lemma multiset_eq_of_prod_sub_eq {S T : Multiset ℝ}
    (h : ∀ x : ℝ, (S.map (fun a ↦ x - a)).prod = (T.map (fun a ↦ x - a)).prod) : S = T := by
  have hpoly : (S.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod =
      (T.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod := by
    refine Polynomial.funext fun x ↦ ?_
    rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    simpa only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      using h x
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hpoly

private lemma eigenvalues₀_eq_of_det_smul_one_sub {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) {g : Fin (Fintype.card (Fin N)) → ℝ} (hg : Antitone g)
    (hdet : ∀ x : ℝ,
      ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det =
        ∏ k : Fin (Fintype.card (Fin N)), ((x : ℂ) - (g k : ℂ))) :
    hM.eigenvalues₀ = g := by
  refine eq_of_antitone_of_multiset_map_eq hM.eigenvalues₀_antitone hg
    (multiset_eq_of_prod_sub_eq fun x ↦ ?_)
  have hlhs : ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det =
      ((((Multiset.map hM.eigenvalues₀ Finset.univ.val).map (fun a ↦ x - a)).prod : ℝ) : ℂ) := by
    rw [hM.det_smul_one_sub (x : ℂ)]
    have hms := congrArg (fun U : Multiset ℝ ↦ (U.map (fun a ↦ x - a)).prod)
      (multiset_map_eigenvalues_eq_eigenvalues₀ hM)
    rw [← hms, Multiset.map_map, ← Finset.prod_eq_multiset_prod]; simp
  have hrhs : (∏ k : Fin (Fintype.card (Fin N)), ((x : ℂ) - (g k : ℂ))) =
      ((((Multiset.map g Finset.univ.val).map (fun a ↦ x - a)).prod : ℝ) : ℂ) := by
    rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]; simp
  exact Complex.ofReal_injective (hlhs.symm.trans ((hdet x).trans hrhs))

/-- **Spectral symmetry of purely imaginary skew-symmetric Hermitian matrices.** For any real
skew-symmetric `Ω : Matrix (Fin N) (Fin N) ℝ` (`Ωᵀ = -Ω`), the sorted eigenvalues of `i • Ω` are
symmetric about zero: `λ_k = -λ_{N - 1 - k}`. -/
theorem eigenvalues₀_I_smul_map_ofReal_eq_neg_rev {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : Ωᵀ = -Ω) (k : Fin (Fintype.card (Fin N))) :
    (isHermitian_I_smul_map_ofReal hΩ).eigenvalues₀ k =
      -(isHermitian_I_smul_map_ofReal hΩ).eigenvalues₀ (Fin.rev k) := by
  let A : Matrix (Fin N) (Fin N) ℂ := Complex.I • Ω.map Complex.ofReal
  let hA : A.IsHermitian := isHermitian_I_smul_map_ofReal hΩ
  let g : Fin (Fintype.card (Fin N)) → ℝ := fun r ↦ -hA.eigenvalues₀ (Fin.rev r)
  have hg : Antitone g := fun a b hab ↦
    neg_le_neg (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab))
  suffices hA.eigenvalues₀ = g from congr_fun this k
  refine eigenvalues₀_eq_of_det_smul_one_sub hA hg fun x ↦ ?_
  have hmap_conj : (((-x : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).map (starRingEnd ℂ) =
      (-1 : ℂ) • ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [A]; ring
    · simp [A, one_apply_ne hij]
  have hdet_real : star ((((-x : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det) =
      (((-x : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det := by
    rw [hA.det_smul_one_sub ((-x : ℝ) : ℂ)]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [show (∏ r : Fin N, (((-x : ℝ) : ℂ) - (hA.eigenvalues r : ℂ))) =
        (((∏ r : Fin N, (-x - hA.eigenvalues r) : ℝ) : ℂ)) by simp,
      Complex.star_def, Complex.conj_ofReal]
  have hdet_symm : ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det =
      ((-1 : ℂ) ^ N) * (((-x : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det := by
    have hmap : ((((-x : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).map (starRingEnd ℂ)).det =
        (((-x : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det := by
      rw [← hdet_real]
      simpa [RingHom.mapMatrix_apply] using
        (RingHom.map_det (starRingEnd ℂ) (((-x : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - A)).symm
    have h1 := hmap.symm.trans (congrArg det hmap_conj)
    rw [det_smul, Fintype.card_fin] at h1
    rw [h1, ← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow, one_mul]
  rw [hdet_symm, hA.det_smul_one_sub ((-x : ℝ) : ℂ)]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  have hms := congrArg (fun U : Multiset ℝ ↦ (U.map (fun a : ℝ ↦ ((-x : ℝ) : ℂ) - (a : ℂ))).prod)
    (multiset_map_eigenvalues_eq_eigenvalues₀ hA)
  simp only [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at hms
  rw [hms, show ((-1 : ℂ) ^ N) = ∏ _r : Fin (Fintype.card (Fin N)), (-1 : ℂ) by simp,
    ← Finset.prod_mul_distrib,
    show (∏ r : Fin (Fintype.card (Fin N)),
        ((-1 : ℂ) * (((-x : ℝ) : ℂ) - (hA.eigenvalues₀ r : ℂ)))) =
      ∏ r : Fin (Fintype.card (Fin N)), ((x : ℂ) - ((-hA.eigenvalues₀ r : ℝ) : ℂ)) from
      Finset.prod_congr rfl fun r _ ↦ by push_cast; ring]
  exact (Equiv.prod_comp Fin.revPerm
    (fun r : Fin (Fintype.card (Fin N)) ↦ ((x : ℂ) - ((-hA.eigenvalues₀ r : ℝ) : ℂ)))).symm.trans
    (Finset.prod_congr rfl fun r _ ↦ by simp [g])

/-- For any nonempty real skew-symmetric `Ω : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ`, the smallest
sorted eigenvalue of `i • Ω` equals `-λ₀(i • Ω)`. -/
theorem eigenvalues₀_last_I_smul_map_ofReal {m : ℕ} {Ω : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    (isHermitian_I_smul_map_ofReal hΩ).eigenvalues₀
        (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.last m)) =
      -(isHermitian_I_smul_map_ofReal hΩ).eigenvalues₀ 0 := by
  rw [eigenvalues₀_I_smul_map_ofReal_eq_neg_rev hΩ]
  congr 2; ext; simp [Fintype.card_fin]

/-- Gershgorin spectral bound for any complex Hermitian matrix with zero diagonal: every sorted
eigenvalue has absolute value bounded by any uniform row-sum upper bound `C`. -/
theorem abs_eigenvalues₀_le_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (hdiag : ∀ j, M j j = 0)
    {C : ℝ} (hrow : ∀ j, (∑ k : n, ‖M j k‖) ≤ C) (i : Fin (Fintype.card n)) :
    |hM.eigenvalues₀ i| ≤ C := by
  have hmem : hM.eigenvalues₀ i ∈ Multiset.map hM.eigenvalues Finset.univ.val := by
    rw [multiset_map_eigenvalues_eq_eigenvalues₀ hM]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.mp hmem
  rw [← hk]
  let v : n → ℂ := (hM.eigenvectorBasis k).ofLp
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm := hM.eigenvectorBasis.orthonormal.1 k
    have heq : hM.eigenvectorBasis k = 0 := PiLp.ext fun r ↦ congr_fun h0 r
    simp [heq] at hnorm
  have hv_eig : M.toLin' v = (hM.eigenvalues k : ℂ) • v := by
    ext r; simpa [toLin'_apply, Pi.smul_apply, Complex.real_smul] using
      congr_fun (hM.mulVec_eigenvectorBasis k) r
  obtain ⟨r, hr⟩ := eigenvalue_mem_ball
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hv_eig, hv_ne⟩)
  rw [Metric.mem_closedBall, dist_eq_norm, hdiag r, sub_zero, Complex.norm_real,
    Real.norm_eq_abs] at hr
  exact hr.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans (hrow r))

/-- Largest sorted eigenvalue `λ₀(A_N)` of `asymptoticBinomialHermitian N` for `N ≥ 1`
(and `0` at `N = 0`). -/
noncomputable def asymptoticBinomialMaxEig (N : ℕ) : ℝ :=
  if h : 0 < N then (isHermitian_asymptoticBinomialHermitian N).eigenvalues₀ ⟨0, by simp [h]⟩ else 0

/-- Explicit conditional definition of `asymptoticBinomialMaxEig`. -/
theorem asymptoticBinomialMaxEig_def (N : ℕ) :
    asymptoticBinomialMaxEig N =
      if h : 0 < N then
        (isHermitian_asymptoticBinomialHermitian N).eigenvalues₀ ⟨0, by simp [h]⟩
      else 0 := by rfl

@[simp, grind =]
theorem asymptoticBinomialMaxEig_zero : asymptoticBinomialMaxEig 0 = 0 := by
  simp [asymptoticBinomialMaxEig_def]

@[simp, grind =]
theorem asymptoticBinomialMaxEig_succ (N : ℕ) :
    asymptoticBinomialMaxEig (N + 1) =
      (isHermitian_asymptoticBinomialHermitian (N + 1)).eigenvalues₀ 0 := by
  simp [asymptoticBinomialMaxEig_def]

/-- Any `1 × 1` complex Hermitian matrix with zero entry has sorted eigenvalue `0`. -/
theorem eigenvalues₀_fin_one_zero {M : Matrix (Fin 1) (Fin 1) ℂ}
    (hM : M.IsHermitian) (h00 : M 0 0 = 0) : hM.eigenvalues₀ 0 = 0 := by
  have hall : hM.eigenvalues₀ = fun _ ↦ 0 := by
    refine eigenvalues₀_eq_of_det_smul_one_sub hM antitone_const fun x ↦ ?_
    rw [det_fin_one, ← Equiv.prod_comp (finCongr (Fintype.card_fin 1).symm), Fin.prod_univ_one]
    simp [h00]
  exact congr_fun hall 0

/-- At `N = 1`, `asymptoticBinomialMaxEig 1 = 0`. -/
theorem asymptoticBinomialMaxEig_one : asymptoticBinomialMaxEig 1 = 0 := by
  rw [asymptoticBinomialMaxEig_succ]
  exact eigenvalues₀_fin_one_zero (isHermitian_asymptoticBinomialHermitian 1) (by simp)

/-- `asymptoticBinomialMaxEig` is monotone nondecreasing in `N : ℕ`. -/
theorem monotone_asymptoticBinomialMaxEig : Monotone asymptoticBinomialMaxEig := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  cases N with
  | zero => rw [asymptoticBinomialMaxEig_zero, asymptoticBinomialMaxEig_one]
  | succ m =>
    rw [asymptoticBinomialMaxEig_succ, asymptoticBinomialMaxEig_succ]
    let hA2 := isHermitian_asymptoticBinomialHermitian (m + 2)
    have hinter := hA2.eigenvalues₀_submatrix_le (Fin.succEmb (m + 1)) 0
    rw [show Fin.castLE (Fintype.card_le_of_embedding (Fin.succEmb (m + 1))) 0 = 0 by ext; simp]
      at hinter
    rwa [eigenvalues₀_congr (hA2.submatrix (Fin.succEmb (m + 1)))
      (isHermitian_asymptoticBinomialHermitian (m + 1))
      (submatrix_succ_asymptoticBinomialHermitian (m + 1)) 0] at hinter

/-- `asymptoticBinomialMaxEig N` is nonnegative for every `N : ℕ`. -/
theorem asymptoticBinomialMaxEig_nonneg (N : ℕ) : 0 ≤ asymptoticBinomialMaxEig N := by
  simpa using monotone_asymptoticBinomialMaxEig (Nat.zero_le N)

/-- `asymptoticBinomialMaxEig N ≤ 1` for every `N : ℕ`. -/
theorem asymptoticBinomialMaxEig_le_one (N : ℕ) : asymptoticBinomialMaxEig N ≤ 1 := by
  cases N with
  | zero => norm_num
  | succ m =>
    rw [asymptoticBinomialMaxEig_succ]
    exact (le_abs_self _).trans (abs_eigenvalues₀_le_of_diag_zero
      (isHermitian_asymptoticBinomialHermitian (m + 1))
      (asymptoticBinomialHermitian_apply_self (m + 1))
      (asymptoticBinomialGershgorinRadius_le_one (m + 1)) 0)

/-- Exact sorted eigenvalues `p` and `-p` of a `2 × 2` complex Hermitian matrix with zero diagonal
and off-diagonal entries `i p` and `-i p` (`0 ≤ p`). -/
theorem eigenvalues₀_fin_two_skew {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    {p : ℝ} (hp : 0 ≤ p)
    (h00 : M 0 0 = 0) (h01 : M 0 1 = Complex.I * (p : ℂ))
    (h10 : M 1 0 = -Complex.I * (p : ℂ)) (h11 : M 1 1 = 0) :
    hM.eigenvalues₀ 0 = p ∧ hM.eigenvalues₀ 1 = -p := by
  let g : Fin (Fintype.card (Fin 2)) → ℝ := ![p, -p] ∘ Fin.cast (Fintype.card_fin 2)
  have hg : Antitone g := by
    suffices Antitone (![p, -p] : Fin 2 → ℝ) from fun a b hab ↦ this hab
    intro a' b' hab'; fin_cases a' <;> fin_cases b' <;> simp_all
  have hg_comp : ∀ k : Fin 2, g (finCongr (Fintype.card_fin 2).symm k) = ![p, -p] k := fun _ ↦ rfl
  have hall : hM.eigenvalues₀ = g := by
    refine eigenvalues₀_eq_of_det_smul_one_sub hM hg fun x ↦ ?_
    rw [det_fin_two, ← Equiv.prod_comp (finCongr (Fintype.card_fin 2).symm), Fin.prod_univ_two]
    simp only [hg_comp, cons_val_zero, cons_val_one, Complex.ofReal_neg,
      Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, zero_sub, h00, h01, h10, h11, sub_zero]
    linear_combination ((p : ℂ) ^ 2) * Complex.I_sq
  refine ⟨by simpa [g] using congr_fun hall 0, ?_⟩
  rw [← fin_cast_card_one 0]
  simpa [g] using congr_fun hall (Fin.cast (Fintype.card_fin 2).symm 1)

/-- Exact sorted eigenvalues of `asymptoticBinomialHermitian 2`: `1 / 2` and `-1 / 2`. -/
theorem eigenvalues₀_asymptoticBinomialHermitian_two :
    (isHermitian_asymptoticBinomialHermitian 2).eigenvalues₀ 0 = 1 / 2 ∧
      (isHermitian_asymptoticBinomialHermitian 2).eigenvalues₀ 1 = -(1 / 2) := by
  refine eigenvalues₀_fin_two_skew (isHermitian_asymptoticBinomialHermitian 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by simp) ?_ ?_ (by simp)
  · simp [asymptoticBinomialHermitian_apply, asymptoticBinomialEntry_def]
  · simp [asymptoticBinomialHermitian_apply, asymptoticBinomialEntry_def]

/-- Exact top eigenvalue at `N = 2`: `asymptoticBinomialMaxEig 2 = 1 / 2`. -/
theorem asymptoticBinomialMaxEig_two : asymptoticBinomialMaxEig 2 = 1 / 2 := by
  rw [asymptoticBinomialMaxEig_succ]; exact eigenvalues₀_asymptoticBinomialHermitian_two.1

/-- Exact sorted eigenvalues of `asymptoticBinomialHermitian 3`:
`√21 / 8`, `0`, and `-√21 / 8`. -/
theorem eigenvalues₀_asymptoticBinomialHermitian_three :
    let hA := isHermitian_asymptoticBinomialHermitian 3
    hA.eigenvalues₀ 0 = Real.sqrt 21 / 8 ∧
      hA.eigenvalues₀ 1 = 0 ∧
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm 2) = -(Real.sqrt 21 / 8) := by
  intro hA
  set s : ℝ := Real.sqrt 21 / 8
  have hs_nonneg : 0 ≤ s := by positivity
  have hs_sq_c : (s : ℂ) ^ 2 = 21 / 64 := by
    rw [← Complex.ofReal_pow, show s ^ 2 = 21 / 64 by
      dsimp [s]; rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 21)]; norm_num]; norm_num
  let g : Fin (Fintype.card (Fin 3)) → ℝ := ![s, 0, -s] ∘ Fin.cast (Fintype.card_fin 3)
  have hg : Antitone g := by
    suffices Antitone (![s, 0, -s] : Fin 3 → ℝ) from fun a b hab ↦ this hab
    intro a' b' hab'; fin_cases a' <;> fin_cases b' <;> simp_all
  have hg_comp : ∀ k : Fin 3, g (finCongr (Fintype.card_fin 3).symm k) = ![s, 0, -s] k :=
    fun _ ↦ rfl
  have hall : hA.eigenvalues₀ = g := by
    refine eigenvalues₀_eq_of_det_smul_one_sub hA hg fun x ↦ ?_
    have hm : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - asymptoticBinomialHermitian 3) =
        of ![![(x : ℂ), -Complex.I / 8, -Complex.I / 4],
             ![Complex.I / 8, (x : ℂ), -Complex.I / 2],
             ![Complex.I / 4, Complex.I / 2, (x : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [asymptoticBinomialHermitian_apply, asymptoticBinomialEntry_def] <;> norm_num <;> ring
    rw [hm, det_fin_three, ← Equiv.prod_comp (finCongr (Fintype.card_fin 3).symm),
      Fin.prod_univ_three]
    simp only [hg_comp, of_apply, cons_val_zero, cons_val_one, cons_val_two,
      head_cons, tail_cons, Complex.ofReal_zero, Complex.ofReal_neg]
    linear_combination (21 / 64 : ℂ) * (x : ℂ) * Complex.I_sq + (x : ℂ) * hs_sq_c
  refine ⟨by simpa [g, s] using congr_fun hall 0, ?_, ?_⟩
  · rw [← fin_cast_card_one 1]
    simpa [g] using congr_fun hall (Fin.cast (Fintype.card_fin 3).symm 1)
  · simpa [g, s] using congr_fun hall (Fin.cast (Fintype.card_fin 3).symm 2)

/-- Exact top eigenvalue at `N = 3`: `asymptoticBinomialMaxEig 3 = √21 / 8`. -/
theorem asymptoticBinomialMaxEig_three : asymptoticBinomialMaxEig 3 = Real.sqrt 21 / 8 := by
  rw [asymptoticBinomialMaxEig_succ]; exact eigenvalues₀_asymptoticBinomialHermitian_three.1

/-- **Unconditional convergence of the largest asymptotic binomial eigenvalue.** The monotone
sequence `asymptoticBinomialMaxEig` converges as `N → ∞` to a limit `L ∈ [1 / 2, 1]`. -/
theorem exists_tendsto_asymptoticBinomialMaxEig :
    ∃ L : ℝ, 1 / 2 ≤ L ∧ L ≤ 1 ∧ Tendsto asymptoticBinomialMaxEig atTop (𝓝 L) := by
  have hbdd : BddAbove (Set.range asymptoticBinomialMaxEig) :=
    ⟨1, by rintro _ ⟨N, rfl⟩; exact asymptoticBinomialMaxEig_le_one N⟩
  refine ⟨⨆ N, asymptoticBinomialMaxEig N, ?_, ciSup_le asymptoticBinomialMaxEig_le_one,
    tendsto_atTop_ciSup monotone_asymptoticBinomialMaxEig hbdd⟩
  exact asymptoticBinomialMaxEig_two.symm.trans_le (le_ciSup hbdd 2)

end Papers.arxiv_2409_12102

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

public import Papers.arxiv_2409_12102.AsymptoticBinomialSpectrum

import PaperLib.LinearAlgebra.Matrix.EigenvectorIdentity
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Asymptotic Binomial Lead Matrix: Spectral Gap, Conjectures, and Leading Eigenvector

This module completes the formalization of Section 4.3 of Vivek Kaushik, *Cyclicity Analysis of
the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`), building on
`Papers.«arxiv-2409.12102».AsymptoticBinomialSpectrum`.

Under standard Lean axioms, we establish the uniform spectral gap `λ₁(A_N) ≤ 1 / 2 < √21 / 8 ≤
λ₀(A_N)` for all `N ≥ 3`, formalize the spectral, principal-minor, and trailing-phase conjectures
of Section 4.3, prove unconditional vanishing of the first coordinate of every family of unit top
eigenvectors as `N → ∞`, establish the `N = 2` boundary counterexample and spectral-symmetry
last-index factor reversal, characterize strict coordinate-modulus growth for `N ≥ 3` via the
eigenvalue-difference product, and verify both principal-minor ordering and strict modulus growth
unconditionally at `N = 3`.

## Main declarations

* `sum_norm_submatrix_castSucc_asymptoticBinomialHermitian_le`,
  `eigenvalues₀_one_asymptoticBinomialHermitian_le_half`,
  `asymptoticBinomialHermitian_spectral_gap`: Gershgorin bound `≤ 1 / 2` after deleting the last
  row and column, Cauchy interlacing bound `λ₁(A_{m+3}) ≤ 1 / 2`, and the uniform spectral gap
  for `N ≥ 3`.
* `AsymptoticBinomialEigenvalueLimitConjecture`,
  `AsymptoticBinomialPrincipalMinorConjecture`,
  `AsymptoticBinomialPhaseConjecture`: predicates for the odd-index eigenvalue limit,
  principal-minor top-eigenvalue ordering, and trailing leading-eigenvector phase conjectures.
* `exists_unit_top_eigenvector_asymptoticBinomialHermitian`,
  `tendsto_first_coord_eigenvector_asymptoticBinomialHermitian`,
  `not_asymptoticBinomialPrincipalMinorConjecture_two`,
  `norm_eigenvector_asymptoticBinomialHermitian_two`,
  `sub_eigenvalues₀_last_lt_of_principalMinorConjecture`,
  `norm_lt_iff_prod_lt_of_eigenvector_asymptoticBinomialHermitian`,
  `asymptoticBinomialPrincipalMinorConjecture_three`,
  `norm_lt_of_eigenvector_asymptoticBinomialHermitian_three`: existence of unit top eigenvectors,
  unconditional first-coordinate vanishing, the `N = 2` boundary refutation and modulus equality,
  spectral-symmetry factor reversal, sharp eigenvalue-difference product characterization for
  `N ≥ 3`, and unconditional `N = 3` verification.

## Source correspondence

* Odd-index eigenvalue limit, principal-minor top-eigenvalue ordering, and trailing phase
  conjectures (`ch4-cyclicouprocess.tex`, §4.3.1–§4.3.2, Conjectures 4.2, 4.3, and 4.4).
* Leading-eigenvector component moduli and first-coordinate vanishing (`ch4-cyclicouprocess.tex`,
  §4.3.2, Theorem 4.9 and `eq: Eigenvalue Eigenvector Identity`).

## Formalization notes

* In `arXiv:2409.12102v1`, the first part of Theorem 4.9 asserts `|v_{1,n}(A_N)| < |v_{1,n+1}(A_N)|`
  for all `1 ≤ n < N` by applying principal-minor top-eigenvalue monotonicity termwise to every
  factor `λ₁(A_N) - λ_m(Ã_{N,j})`. At `N = 2`, both `1 × 1` principal minors vanish and every unit
  top eigenvector satisfies `‖u 0‖ = ‖u 1‖ = 1 / √2`; moreover, by spectral symmetry
  `λ_{last} = -λ_0` of `i Ω`, strict decrease of the top principal-minor eigenvalue strictly
  reverses the factor inequality at the smallest eigenvalue index. For all `N ≥ 3`, strict
  coordinate-modulus growth is sharply equivalent to strict growth of the full eigenvalue-difference
  product, which holds unconditionally at `N = 3`.
-/

public section

namespace Papers.arxiv_2409_12102

open Filter Topology Matrix
open scoped Matrix

private lemma fin_cast_card_one (m : ℕ) :
    Fin.cast (Fintype.card_fin (m + 2)).symm (1 : Fin (m + 2)) =
      (1 : Fin (Fintype.card (Fin (m + 2)))) := by
  ext
  change 1 = 1 % Fintype.card (Fin (m + 2))
  rw [Fintype.card_fin, Nat.mod_eq_of_lt (by omega)]

/-! ### 1. Uniform Simplicity and Spectral Gap for `N ≥ 3` -/

private lemma centralBinom_sub_half_pow_le_half {a : ℕ} (ha : 1 ≤ a) :
    (Nat.choose (2 * a) a : ℝ) / 2 ^ (2 * a - 1) - (1 / 2 : ℝ) ^ a ≤ 1 / 2 := by
  by_cases ha5 : 5 ≤ a
  · have h5 := centralBinom_div_two_pow_le_of_le (by norm_num : 1 ≤ 5) ha5
    have h5_val : (Nat.choose (2 * 5) 5 : ℝ) / 2 ^ (2 * 5 - 1) ≤ 1 / 2 := by norm_num [Nat.choose]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ a := by positivity
    linarith
  · interval_cases a <;> norm_num [Nat.choose]

/-- Deleting the last row and column (`Fin.castSucc`) of `asymptoticBinomialHermitian (N + 1)`
reduces every Gershgorin row sum to at most `1 / 2`. -/
theorem sum_norm_submatrix_castSucc_asymptoticBinomialHermitian_le (N : ℕ) (j : Fin N) :
    ∑ k : Fin N,
        ‖(asymptoticBinomialHermitian (N + 1)).submatrix Fin.castSucc Fin.castSucc j k‖ ≤
      1 / 2 := by
  have hj_lt : j.1 < N := j.isLt
  set a : ℕ := N - j.1
  have ha1 : 1 ≤ a := by omega
  have haN1 : a < N + 1 := by omega
  have hfull : asymptoticBinomialGershgorinRadius (N + 1) j.castSucc =
      (∑ k : Fin N,
        ‖(asymptoticBinomialHermitian (N + 1)).submatrix Fin.castSucc Fin.castSucc j k‖) +
      ‖asymptoticBinomialHermitian (N + 1) j.castSucc (Fin.last N)‖ := by
    rw [asymptoticBinomialGershgorinRadius_def, Fin.sum_univ_castSucc]
    simp only [submatrix_apply]
  have hj_eq : j.castSucc = (⟨(N + 1) - 1 - a, by omega⟩ : Fin (N + 1)) := by
    ext; simp [a]; omega
  have hrad : asymptoticBinomialGershgorinRadius (N + 1) j.castSucc =
      (Nat.choose (2 * a) a : ℝ) / 2 ^ (2 * a - 1) -
        (Nat.choose (a + (N + 1) - 1) ((N + 1) - 1) : ℝ) / 2 ^ (a + (N + 1) - 1) := by
    rw [hj_eq]; exact asymptoticBinomialGershgorinRadius_sub ha1 haN1
  have hlast_norm : ‖asymptoticBinomialHermitian (N + 1) j.castSucc (Fin.last N)‖ =
      (1 / 2 : ℝ) ^ a := by
    rw [asymptoticBinomialHermitian_apply, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, asymptoticBinomialSkew_apply]
    have ha_idx : (N + 1) - 1 - j.castSucc.1 = a := by simp [a]
    have hb_idx : (N + 1) - 1 - (Fin.last N).1 = 0 := by simp
    rw [ha_idx, hb_idx, asymptoticBinomialEntry_zero_right (by omega),
      abs_of_nonneg (by positivity)]
  have hrem_nonneg : 0 ≤
      (Nat.choose (a + (N + 1) - 1) ((N + 1) - 1) : ℝ) / 2 ^ (a + (N + 1) - 1) := by positivity
  linarith [centralBinom_sub_half_pow_le_half ha1]

/-- For every `m : ℕ` (`N = m + 3 ≥ 3`), the second largest eigenvalue `λ₁(A_{m+3})` of
`asymptoticBinomialHermitian (m + 3)` is at most `1 / 2`. -/
theorem eigenvalues₀_one_asymptoticBinomialHermitian_le_half (m : ℕ) :
    (isHermitian_asymptoticBinomialHermitian (m + 3)).eigenvalues₀ 1 ≤ 1 / 2 := by
  let hA := isHermitian_asymptoticBinomialHermitian (m + 3)
  let f : Fin (m + 2) ↪ Fin (m + 3) := Fin.castSuccEmb
  have hinter := hA.eigenvalues₀_le_eigenvalues₀_submatrix f 0
  have hidx : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
      ((0 : Fin (Fintype.card (Fin (m + 2)))).addNat
        (Fintype.card (Fin (m + 3)) - Fintype.card (Fin (m + 2)))) = 1 := by
    ext
    change (0 + (Fintype.card (Fin (m + 3)) - Fintype.card (Fin (m + 2)))) =
      1 % Fintype.card (Fin (m + 3))
    rw [Fintype.card_fin, Fintype.card_fin, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hidx] at hinter
  refine hinter.trans ((le_abs_self _).trans (abs_eigenvalues₀_le_of_diag_zero (hA.submatrix f)
    (fun j ↦ by simp [f]) (fun j ↦ ?_) 0))
  exact sum_norm_submatrix_castSucc_asymptoticBinomialHermitian_le (m + 2) j

/-- **Uniform simplicity and spectral gap for `N ≥ 3`.** For every `m : ℕ`,
`λ₁(A_{m+3}) ≤ 1 / 2 < √21 / 8 ≤ λ₀(A_{m+3})`. -/
theorem asymptoticBinomialHermitian_spectral_gap (m : ℕ) :
    (isHermitian_asymptoticBinomialHermitian (m + 3)).eigenvalues₀ 1 ≤ 1 / 2 ∧
      (1 / 2 : ℝ) < Real.sqrt 21 / 8 ∧
      Real.sqrt 21 / 8 ≤ asymptoticBinomialMaxEig (m + 3) := by
  refine ⟨eigenvalues₀_one_asymptoticBinomialHermitian_le_half m, ?_, ?_⟩
  · have hlt : (4 : ℝ) < Real.sqrt 21 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
  · exact asymptoticBinomialMaxEig_three.symm.trans_le
      (monotone_asymptoticBinomialMaxEig (by omega))

/-! ### 2. Spectral and Phase Conjectures -/

/-- Conjecture asserting that for odd-rank mode index `m : ℕ` (the `(2 * m + 1)`-th largest
eigenvalue `λ_{2m+1}(A_N)`), the sorted eigenvalue sequence converges to `2 / ((2 * m + 1) * π)`
as `N → ∞`. -/
def AsymptoticBinomialEigenvalueLimitConjecture (m : ℕ) : Prop :=
  Tendsto
    (fun N : ℕ ↦
      if h : 2 * m < N then
        (isHermitian_asymptoticBinomialHermitian N).eigenvalues₀
          ⟨2 * m, by simp [Fintype.card_fin, h]⟩
      else 0)
    atTop (𝓝 (2 / ((2 * (m : ℝ) + 1) * Real.pi)))

/-- Explicit definition of `AsymptoticBinomialEigenvalueLimitConjecture`. -/
theorem asymptoticBinomialEigenvalueLimitConjecture_def (m : ℕ) :
    AsymptoticBinomialEigenvalueLimitConjecture m =
      Tendsto
        (fun N : ℕ ↦
          if h : 2 * m < N then
            (isHermitian_asymptoticBinomialHermitian N).eigenvalues₀
              ⟨2 * m, by simp [Fintype.card_fin, h]⟩
          else 0)
        atTop (𝓝 (2 / ((2 * (m : ℝ) + 1) * Real.pi))) := by
  rfl

@[simp, grind =]
theorem asymptoticBinomialEigenvalueLimitConjecture_iff (m : ℕ) :
    AsymptoticBinomialEigenvalueLimitConjecture m ↔
      Tendsto
        (fun N : ℕ ↦
          if h : 2 * m < N then
            (isHermitian_asymptoticBinomialHermitian N).eigenvalues₀
              ⟨2 * m, by simp [Fintype.card_fin, h]⟩
          else 0)
        atTop (𝓝 (2 / ((2 * (m : ℝ) + 1) * Real.pi))) :=
  Iff.rfl

/-- At `m = 0`, `AsymptoticBinomialEigenvalueLimitConjecture 0` is equivalent to
`asymptoticBinomialMaxEig N → 2 / π` as `N → ∞`. -/
theorem asymptoticBinomialEigenvalueLimitConjecture_zero_iff :
    AsymptoticBinomialEigenvalueLimitConjecture 0 ↔
      Tendsto asymptoticBinomialMaxEig atTop (𝓝 (2 / Real.pi)) := by
  rw [asymptoticBinomialEigenvalueLimitConjecture_iff]
  simp only [mul_zero, Nat.cast_zero, zero_add, one_mul]
  have hfun : (fun N : ℕ ↦
      if h : 0 < N then (isHermitian_asymptoticBinomialHermitian N).eigenvalues₀
        ⟨0, by simp [Fintype.card_fin, h]⟩
      else 0) = asymptoticBinomialMaxEig := by
    funext N; rw [asymptoticBinomialMaxEig_def]
  rw [hfun]

/-- Conjecture at dimension `N` (`2 ≤ N` so codimension-one principal submatrices are nonempty)
asserting strict decrease of the largest principal-minor eigenvalues:
`λ₀(Ã_{N, j+1}) < λ₀(Ã_{N, j}) < λ₀(A_N)` for every `j : Fin (N - 1)`. -/
def AsymptoticBinomialPrincipalMinorConjecture (N : ℕ) : Prop :=
  match N with
  | 0 | 1 => False
  | m + 2 =>
    let hA := isHermitian_asymptoticBinomialHermitian (m + 2)
    ∀ j : Fin (m + 1),
      (hA.submatrix j.succ.succAbove).eigenvalues₀ 0 <
        (hA.submatrix j.castSucc.succAbove).eigenvalues₀ 0 ∧
      (hA.submatrix j.castSucc.succAbove).eigenvalues₀ 0 < hA.eigenvalues₀ 0

/-- Explicit definition of `AsymptoticBinomialPrincipalMinorConjecture`. -/
theorem asymptoticBinomialPrincipalMinorConjecture_def (N : ℕ) :
    AsymptoticBinomialPrincipalMinorConjecture N =
      match N with
      | 0 | 1 => False
      | m + 2 =>
        let hA := isHermitian_asymptoticBinomialHermitian (m + 2)
        ∀ j : Fin (m + 1),
          (hA.submatrix j.succ.succAbove).eigenvalues₀ 0 <
            (hA.submatrix j.castSucc.succAbove).eigenvalues₀ 0 ∧
          (hA.submatrix j.castSucc.succAbove).eigenvalues₀ 0 < hA.eigenvalues₀ 0 := by
  rfl

@[simp]
theorem asymptoticBinomialPrincipalMinorConjecture_zero :
    ¬ AsymptoticBinomialPrincipalMinorConjecture 0 := by
  simp [asymptoticBinomialPrincipalMinorConjecture_def]

@[simp]
theorem asymptoticBinomialPrincipalMinorConjecture_one :
    ¬ AsymptoticBinomialPrincipalMinorConjecture 1 := by
  simp [asymptoticBinomialPrincipalMinorConjecture_def]

@[simp, grind =]
theorem asymptoticBinomialPrincipalMinorConjecture_add_two_iff (m : ℕ) :
    AsymptoticBinomialPrincipalMinorConjecture (m + 2) ↔
      ∀ j : Fin (m + 1),
        ((isHermitian_asymptoticBinomialHermitian (m + 2)).submatrix
            j.succ.succAbove).eigenvalues₀ 0 <
          ((isHermitian_asymptoticBinomialHermitian (m + 2)).submatrix
            j.castSucc.succAbove).eigenvalues₀ 0 ∧
        ((isHermitian_asymptoticBinomialHermitian (m + 2)).submatrix
            j.castSucc.succAbove).eigenvalues₀ 0 <
          (isHermitian_asymptoticBinomialHermitian (m + 2)).eigenvalues₀ 0 := by
  simp [asymptoticBinomialPrincipalMinorConjecture_def]

/-- Characterization of `AsymptoticBinomialPrincipalMinorConjecture N` for arbitrary `N : ℕ`. -/
theorem asymptoticBinomialPrincipalMinorConjecture_iff (N : ℕ) :
    AsymptoticBinomialPrincipalMinorConjecture N ↔
      ∃ m : ℕ, N = m + 2 ∧
        ∀ j : Fin (m + 1),
          ((isHermitian_asymptoticBinomialHermitian (m + 2)).submatrix
              j.succ.succAbove).eigenvalues₀ 0 <
            ((isHermitian_asymptoticBinomialHermitian (m + 2)).submatrix
              j.castSucc.succAbove).eigenvalues₀ 0 ∧
          ((isHermitian_asymptoticBinomialHermitian (m + 2)).submatrix
              j.castSucc.succAbove).eigenvalues₀ 0 <
            (isHermitian_asymptoticBinomialHermitian (m + 2)).eigenvalues₀ 0 := by
  match N with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    rw [asymptoticBinomialPrincipalMinorConjecture_add_two_iff]
    exact ⟨fun h ↦ ⟨m, rfl, h⟩, fun ⟨m', hm', h⟩ ↦ by cases Nat.add_right_cancel hm'; exact h⟩

/-- Conjecture asserting that for all sufficiently large `N`, there exists `k : Fin N` with
`k.1 + 1 < N` such that unit top eigenvectors `u` of `asymptoticBinomialHermitian N` normalized
with nonzero positive-real last coordinate (`u last ≠ 0` and `Complex.arg (u last) = 0`) exist and
have strictly increasing principal arguments from `N - 1` down to `k` in `[0, π)`:
`0 = arg(u_{N-1}) < arg(u_{N-2}) < ⋯ < arg(u_k) < π`. -/
def AsymptoticBinomialPhaseConjecture : Prop :=
  ∀ᶠ N in atTop, ∃ k : Fin N, k.1 + 1 < N ∧
    let last : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
    (∃ u : EuclideanSpace ℂ (Fin N), ‖u‖ = 1 ∧
      asymptoticBinomialHermitian N *ᵥ u.ofLp = (asymptoticBinomialMaxEig N : ℂ) • u.ofLp ∧
      u last ≠ 0 ∧ Complex.arg (u last) = 0) ∧
    ∀ u : EuclideanSpace ℂ (Fin N), ‖u‖ = 1 →
      asymptoticBinomialHermitian N *ᵥ u.ofLp = (asymptoticBinomialMaxEig N : ℂ) • u.ofLp →
      u last ≠ 0 → Complex.arg (u last) = 0 →
      (∀ j : Fin N, k ≤ j → ∀ hj : j.1 + 1 < N,
        Complex.arg (u ⟨j.1 + 1, hj⟩) < Complex.arg (u j)) ∧ Complex.arg (u k) < Real.pi

/-- Explicit definition of `AsymptoticBinomialPhaseConjecture`. -/
theorem asymptoticBinomialPhaseConjecture_def :
    AsymptoticBinomialPhaseConjecture =
      (∀ᶠ N in atTop, ∃ k : Fin N, k.1 + 1 < N ∧
        let last : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
        (∃ u : EuclideanSpace ℂ (Fin N), ‖u‖ = 1 ∧
          asymptoticBinomialHermitian N *ᵥ u.ofLp = (asymptoticBinomialMaxEig N : ℂ) • u.ofLp ∧
          u last ≠ 0 ∧ Complex.arg (u last) = 0) ∧
        ∀ u : EuclideanSpace ℂ (Fin N), ‖u‖ = 1 →
          asymptoticBinomialHermitian N *ᵥ u.ofLp = (asymptoticBinomialMaxEig N : ℂ) • u.ofLp →
          u last ≠ 0 → Complex.arg (u last) = 0 →
          (∀ j : Fin N, k ≤ j → ∀ hj : j.1 + 1 < N,
            Complex.arg (u ⟨j.1 + 1, hj⟩) < Complex.arg (u j)) ∧
          Complex.arg (u k) < Real.pi) := by
  rfl

@[simp, grind =]
theorem asymptoticBinomialPhaseConjecture_iff :
    AsymptoticBinomialPhaseConjecture ↔
      ∀ᶠ N in atTop, ∃ k : Fin N, k.1 + 1 < N ∧
        let last : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
        (∃ u : EuclideanSpace ℂ (Fin N), ‖u‖ = 1 ∧
          asymptoticBinomialHermitian N *ᵥ u.ofLp = (asymptoticBinomialMaxEig N : ℂ) • u.ofLp ∧
          u last ≠ 0 ∧ Complex.arg (u last) = 0) ∧
        ∀ u : EuclideanSpace ℂ (Fin N), ‖u‖ = 1 →
          asymptoticBinomialHermitian N *ᵥ u.ofLp = (asymptoticBinomialMaxEig N : ℂ) • u.ofLp →
          u last ≠ 0 → Complex.arg (u last) = 0 →
          (∀ j : Fin N, k ≤ j → ∀ hj : j.1 + 1 < N,
            Complex.arg (u ⟨j.1 + 1, hj⟩) < Complex.arg (u j)) ∧
          Complex.arg (u k) < Real.pi :=
  Iff.rfl

/-! ### 3. Leading-Eigenvector Component Structure -/

/-- For every `N ≥ 1`, `asymptoticBinomialHermitian N` admits a unit top eigenvector for
`asymptoticBinomialMaxEig N`. -/
theorem exists_unit_top_eigenvector_asymptoticBinomialHermitian {N : ℕ} (hN : 1 ≤ N) :
    ∃ u : EuclideanSpace ℂ (Fin N),
      ‖u‖ = 1 ∧
      asymptoticBinomialHermitian N *ᵥ u.ofLp = (asymptoticBinomialMaxEig N : ℂ) • u.ofLp := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let hA := isHermitian_asymptoticBinomialHermitian (m + 1)
  have hmem : hA.eigenvalues₀ 0 ∈ Multiset.map hA.eigenvalues Finset.univ.val := by
    rw [multiset_map_eigenvalues_eq_eigenvalues₀ hA]
    exact Multiset.mem_map_of_mem _
      (Finset.mem_val.mpr (Finset.mem_univ (0 : Fin (Fintype.card (Fin (m + 1))))))
  obtain ⟨i₀, -, hi₀⟩ := Multiset.mem_map.mp hmem
  refine ⟨hA.eigenvectorBasis i₀, hA.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
  ext r
  simpa [asymptoticBinomialMaxEig_succ, ← hi₀, Pi.smul_apply, Complex.real_smul] using
    congr_fun (hA.mulVec_eigenvectorBasis i₀) r

/-- **Unconditional vanishing of the first leading-eigenvector coordinate.** For every family
`v : (N : ℕ) → EuclideanSpace ℂ (Fin N)` of unit top eigenvectors of
`asymptoticBinomialHermitian N` (`∀ N ≥ 1`), the first component `v N 0` converges to `0` as
`N → ∞`. -/
theorem tendsto_first_coord_eigenvector_asymptoticBinomialHermitian
    {v : (N : ℕ) → EuclideanSpace ℂ (Fin N)}
    (hv : ∀ N, 1 ≤ N → ‖v N‖ = 1 ∧
      asymptoticBinomialHermitian N *ᵥ (v N).ofLp =
        (asymptoticBinomialMaxEig N : ℂ) • (v N).ofLp) :
    Tendsto (fun N : ℕ ↦ if h : 0 < N then v N ⟨0, h⟩ else 0) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨L, -, -, hL⟩ := exists_tendsto_asymptoticBinomialMaxEig
  let gap : ℝ := Real.sqrt 21 / 8 - 1 / 2
  have hgap_pos : 0 < gap := by
    have hlt := (asymptoticBinomialHermitian_spectral_gap 0).2.1
    dsimp [gap]; linarith
  have hsub1 : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun N hN ↦ by omega⟩
  have hdiff : Tendsto
      (fun N : ℕ ↦ (asymptoticBinomialMaxEig N - asymptoticBinomialMaxEig (N - 1)) / gap)
      atTop (𝓝 0) := by
    simpa [sub_self, zero_div] using (hL.sub (hL.comp hsub1)).div_const gap
  have hsqrt : Tendsto
      (fun N : ℕ ↦ Real.sqrt
        ((asymptoticBinomialMaxEig N - asymptoticBinomialMaxEig (N - 1)) / gap))
      atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘
      fun N ↦ (asymptoticBinomialMaxEig N - asymptoticBinomialMaxEig (N - 1)) / gap) atTop (𝓝 0)
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hdiff
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt
  filter_upwards [eventually_ge_atTop 3] with N hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 3 + m = m + 3 by omega]
  have hpos : 0 < m + 3 := by omega
  simp only [hpos, ↓reduceDIte]
  let hA := isHermitian_asymptoticBinomialHermitian (m + 3)
  have hspec := asymptoticBinomialHermitian_spectral_gap m
  have htop_eq : hA.eigenvalues₀ 0 = asymptoticBinomialMaxEig (m + 3) :=
    (asymptoticBinomialMaxEig_succ (m + 2)).symm
  have hgap_m : hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0 := by
    linarith [hspec.1, hspec.2.1, hspec.2.2, htop_eq]
  have hv_m := hv (m + 3) (by omega)
  have heig_m : asymptoticBinomialHermitian (m + 3) *ᵥ (v (m + 3)).ofLp =
      (hA.eigenvalues₀ 0 : ℂ) • (v (m + 3)).ofLp := by
    rw [htop_eq]; exact hv_m.2
  have hle_sq := hA.norm_sq_eigenvector_le_of_simple_top_eigenvalue hgap_m hv_m.1 heig_m 0
  have hsub_mat : (asymptoticBinomialHermitian (m + 3)).submatrix
      (0 : Fin (m + 3)).succAbove (0 : Fin (m + 3)).succAbove =
      asymptoticBinomialHermitian (m + 2) := by
    simp [Fin.succAbove_zero]
  have hμ0 : (hA.submatrix (0 : Fin (m + 3)).succAbove).eigenvalues₀ 0 =
      asymptoticBinomialMaxEig (m + 2) := by
    rw [asymptoticBinomialMaxEig_succ]
    exact eigenvalues₀_congr (hA.submatrix (0 : Fin (m + 3)).succAbove)
      (isHermitian_asymptoticBinomialHermitian (m + 2)) hsub_mat 0
  have hnum_nonneg : 0 ≤ asymptoticBinomialMaxEig (m + 3) - asymptoticBinomialMaxEig (m + 2) :=
    sub_nonneg.mpr (monotone_asymptoticBinomialMaxEig (by omega))
  have hden_ge : gap ≤ asymptoticBinomialMaxEig (m + 3) - hA.eigenvalues₀ 1 := by
    dsimp [gap]; linarith [hspec.1, hspec.2.2]
  have hsq_bound : ‖v (m + 3) 0‖ ^ 2 ≤
      (asymptoticBinomialMaxEig (m + 3) - asymptoticBinomialMaxEig (m + 2)) / gap := by
    rw [htop_eq, hμ0] at hle_sq
    exact hle_sq.trans (div_le_div_of_nonneg_left hnum_nonneg hgap_pos hden_ge)
  rw [show m + 3 - 1 = m + 2 by omega]
  change ‖v (m + 3) 0‖ ≤ _
  rw [← Real.sqrt_sq (norm_nonneg (v (m + 3) 0))]
  exact Real.sqrt_le_sqrt hsq_bound

/-- **Boundary refutation at `N = 2`.** `AsymptoticBinomialPrincipalMinorConjecture 2` is false,
because both `1 × 1` principal submatrices of `asymptoticBinomialHermitian 2` are `[0]`. -/
theorem not_asymptoticBinomialPrincipalMinorConjecture_two :
    ¬ AsymptoticBinomialPrincipalMinorConjecture 2 := by
  rw [asymptoticBinomialPrincipalMinorConjecture_add_two_iff 0]
  intro h
  have h0 := (h 0).1
  let hA := isHermitian_asymptoticBinomialHermitian 2
  have hsub0 : (hA.submatrix (0 : Fin 1).succ.succAbove).eigenvalues₀ 0 = 0 :=
    eigenvalues₀_fin_one_zero _ (by simp)
  have hsub1 : (hA.submatrix (0 : Fin 1).castSucc.succAbove).eigenvalues₀ 0 = 0 :=
    eigenvalues₀_fin_one_zero _ (by simp)
  linarith

/-- **Boundary eigenvector moduli at `N = 2`.** Every unit top eigenvector
`u : EuclideanSpace ℂ (Fin 2)` of `asymptoticBinomialHermitian 2` satisfies
`‖u 0‖ = 1 / √2` and `‖u 1‖ = 1 / √2` (so `¬ ‖u 0‖ < ‖u 1‖`). -/
theorem norm_eigenvector_asymptoticBinomialHermitian_two {u : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1)
    (heig : asymptoticBinomialHermitian 2 *ᵥ u.ofLp =
      (asymptoticBinomialMaxEig 2 : ℂ) • u.ofLp) :
    ‖u 0‖ = 1 / Real.sqrt 2 ∧ ‖u 1‖ = 1 / Real.sqrt 2 ∧ ¬ ‖u 0‖ < ‖u 1‖ := by
  let hA := isHermitian_asymptoticBinomialHermitian 2
  have heig2 := eigenvalues₀_asymptoticBinomialHermitian_two
  have hgap : hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0 := by linarith [heig2.1, heig2.2]
  have heig' : asymptoticBinomialHermitian 2 *ᵥ u.ofLp = (hA.eigenvalues₀ 0 : ℂ) • u.ofLp := by
    rwa [← asymptoticBinomialMaxEig_succ 1]
  have hcoord : ∀ j : Fin 2, ‖u j‖ = 1 / Real.sqrt 2 := by
    intro j
    have hid := hA.norm_sq_eigenvector_of_simple_top_eigenvalue hgap hu heig' j
    have hμ0 : (hA.submatrix j.succAbove).eigenvalues₀ 0 = 0 :=
      eigenvalues₀_fin_one_zero _ (by simp)
    rw [Fin.prod_univ_one, Fin.prod_univ_one] at hid
    have h0cast : Fin.cast (Fintype.card_fin 1).symm (0 : Fin 1) = 0 := by ext; simp
    have h1cast : Fin.cast (Fintype.card_fin 2).symm (0 : Fin 1).succ = 1 := fin_cast_card_one 0
    rw [h0cast, h1cast, heig2.1, heig2.2, hμ0] at hid
    have hsq : ‖u j‖ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; linarith
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact ⟨hcoord 0, hcoord 1, by rw [hcoord 0, hcoord 1]; exact lt_irrefl _⟩

/-- **Spectral-symmetry factor reversal at the smallest eigenvalue.** Because every principal
submatrix of `asymptoticBinomialHermitian (m + 3)` has the form `i • Ω` with `Ωᵀ = -Ω`, its
smallest eigenvalue satisfies `λ_{last} = -λ_0`; hence under
`AsymptoticBinomialPrincipalMinorConjecture (m + 3)`, the last-index factor inequality strictly
reverses: `λ₀(A) - λ_{last}(Ã_{j+1}) < λ₀(A) - λ_{last}(Ã_j)`. -/
theorem sub_eigenvalues₀_last_lt_of_principalMinorConjecture {m : ℕ}
    (hconj : AsymptoticBinomialPrincipalMinorConjecture (m + 3)) (j : Fin (m + 2)) :
    let hA := isHermitian_asymptoticBinomialHermitian (m + 3)
    let lastIdx : Fin (Fintype.card (Fin (m + 2))) :=
      Fin.cast (Fintype.card_fin (m + 2)).symm (Fin.last (m + 1))
    hA.eigenvalues₀ 0 - (hA.submatrix j.succ.succAbove).eigenvalues₀ lastIdx <
      hA.eigenvalues₀ 0 - (hA.submatrix j.castSucc.succAbove).eigenvalues₀ lastIdx := by
  intro hA lastIdx
  rw [asymptoticBinomialPrincipalMinorConjecture_add_two_iff (m + 1)] at hconj
  have hlt0 := (hconj j).1
  have hskew : ∀ r : Fin (m + 3),
      ((asymptoticBinomialSkew (m + 3)).submatrix r.succAbove r.succAbove)ᵀ =
        -(asymptoticBinomialSkew (m + 3)).submatrix r.succAbove r.succAbove := fun _ ↦ by
    ext a b
    simp only [transpose_apply, Matrix.neg_apply, submatrix_apply, asymptoticBinomialSkew_apply]
    exact asymptoticBinomialEntry_swap _ _
  have hsub_eq : ∀ r : Fin (m + 3),
      (asymptoticBinomialHermitian (m + 3)).submatrix r.succAbove r.succAbove =
        Complex.I • ((asymptoticBinomialSkew (m + 3)).submatrix r.succAbove r.succAbove).map
          Complex.ofReal := fun _ ↦ by
    ext a b; simp [asymptoticBinomialHermitian_apply]
  have hlast_eq : ∀ r : Fin (m + 3),
      (hA.submatrix r.succAbove).eigenvalues₀ lastIdx =
        -(hA.submatrix r.succAbove).eigenvalues₀ 0 := fun r ↦ by
    rw [eigenvalues₀_congr (hA.submatrix r.succAbove)
        (isHermitian_I_smul_map_ofReal (hskew r)) (hsub_eq r) lastIdx,
      eigenvalues₀_congr (hA.submatrix r.succAbove)
        (isHermitian_I_smul_map_ofReal (hskew r)) (hsub_eq r) 0]
    exact eigenvalues₀_last_I_smul_map_ofReal (hskew r)
  rw [hlast_eq j.succ, hlast_eq j.castSucc]; linarith

/-- **Sharp leading-eigenvector coordinate-modulus characterization for `N ≥ 3`.**
For every `m : ℕ`, every unit top eigenvector `u : EuclideanSpace ℂ (Fin (m + 3))` of
`asymptoticBinomialHermitian (m + 3)`, and every `j : Fin (m + 2)`, strict component-modulus growth
`‖u j.castSucc‖ < ‖u j.succ‖` holds if and only if the principal-minor eigenvalue-difference
product strictly increases from `j.castSucc` to `j.succ`. -/
theorem norm_lt_iff_prod_lt_of_eigenvector_asymptoticBinomialHermitian {m : ℕ}
    {u : EuclideanSpace ℂ (Fin (m + 3))} (hu : ‖u‖ = 1)
    (heig : asymptoticBinomialHermitian (m + 3) *ᵥ u.ofLp =
      (asymptoticBinomialMaxEig (m + 3) : ℂ) • u.ofLp)
    (j : Fin (m + 2)) :
    let hA := isHermitian_asymptoticBinomialHermitian (m + 3)
    ‖u j.castSucc‖ < ‖u j.succ‖ ↔
      (∏ k : Fin (m + 2),
        (hA.eigenvalues₀ 0 - (hA.submatrix j.castSucc.succAbove).eigenvalues₀
          (Fin.cast (Fintype.card_fin (m + 2)).symm k))) <
      (∏ k : Fin (m + 2),
        (hA.eigenvalues₀ 0 - (hA.submatrix j.succ.succAbove).eigenvalues₀
          (Fin.cast (Fintype.card_fin (m + 2)).symm k))) := by
  intro hA
  have hspec := asymptoticBinomialHermitian_spectral_gap m
  have htop_eq : hA.eigenvalues₀ 0 = asymptoticBinomialMaxEig (m + 3) :=
    (asymptoticBinomialMaxEig_succ (m + 2)).symm
  have hgap : hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0 := by
    linarith [hspec.1, hspec.2.1, hspec.2.2, htop_eq]
  have heig' : asymptoticBinomialHermitian (m + 3) *ᵥ u.ofLp =
      (hA.eigenvalues₀ 0 : ℂ) • u.ofLp := by rw [htop_eq]; exact heig
  have hid1 := hA.norm_sq_eigenvector_of_simple_top_eigenvalue hgap hu heig' j.castSucc
  have hid2 := hA.norm_sq_eigenvector_of_simple_top_eigenvalue hgap hu heig' j.succ
  have hden_pos : 0 < ∏ k : Fin (m + 2),
      (hA.eigenvalues₀ 0 -
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 3)).symm k.succ)) := by
    refine Finset.prod_pos fun k _ ↦ sub_pos.mpr ?_
    have h1le : (1 : Fin (Fintype.card (Fin (m + 3)))) ≤
        Fin.cast (Fintype.card_fin (m + 3)).symm k.succ := by
      rw [Fin.le_def]
      change 1 % Fintype.card (Fin (m + 3)) ≤ k.1 + 1
      rw [Fintype.card_fin, Nat.mod_eq_of_lt (by omega)]; omega
    exact (hA.eigenvalues₀_antitone h1le).trans_lt hgap
  have hsq_iff : ‖u j.castSucc‖ < ‖u j.succ‖ ↔ ‖u j.castSucc‖ ^ 2 < ‖u j.succ‖ ^ 2 := by
    refine ⟨fun h ↦ sq_lt_sq.mpr ?_, fun h ↦ ?_⟩
    · rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    · have habs := sq_lt_sq.mp h
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  rw [hsq_iff, hid1, hid2, div_lt_div_iff_of_pos_right hden_pos]

private lemma eigenvalues₀_principal_minors_three :
    let hA := isHermitian_asymptoticBinomialHermitian 3
    ((hA.submatrix (0 : Fin 3).succAbove).eigenvalues₀ 0 = 1 / 2 ∧
      (hA.submatrix (0 : Fin 3).succAbove).eigenvalues₀ 1 = -(1 / 2)) ∧
    ((hA.submatrix (1 : Fin 3).succAbove).eigenvalues₀ 0 = 1 / 4 ∧
      (hA.submatrix (1 : Fin 3).succAbove).eigenvalues₀ 1 = -(1 / 4)) ∧
    ((hA.submatrix (2 : Fin 3).succAbove).eigenvalues₀ 0 = 1 / 8 ∧
      (hA.submatrix (2 : Fin 3).succAbove).eigenvalues₀ 1 = -(1 / 8)) := by
  intro hA
  refine ⟨?_, ?_, ?_⟩
  · refine eigenvalues₀_fin_two_skew (hA.submatrix (0 : Fin 3).succAbove)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by simp) ?_ ?_ (by simp)
    · change asymptoticBinomialHermitian 3 1 2 = _; simp [asymptoticBinomialEntry_def]
    · change asymptoticBinomialHermitian 3 2 1 = _; simp [asymptoticBinomialEntry_def]
  · refine eigenvalues₀_fin_two_skew (hA.submatrix (1 : Fin 3).succAbove)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by simp) ?_ ?_ (by simp)
    · change asymptoticBinomialHermitian 3 0 2 = _; simp [asymptoticBinomialEntry_def]; norm_num
    · change asymptoticBinomialHermitian 3 2 0 = _; simp [asymptoticBinomialEntry_def]; norm_num
  · refine eigenvalues₀_fin_two_skew (hA.submatrix (2 : Fin 3).succAbove)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by simp) ?_ ?_ (by simp)
    · change asymptoticBinomialHermitian 3 0 1 = _; simp [asymptoticBinomialEntry_def]; norm_num
    · change asymptoticBinomialHermitian 3 1 0 = _; simp [asymptoticBinomialEntry_def]; norm_num

/-- **Unconditional principal-minor top-eigenvalue ordering at `N = 3`.** The principal-minor top
eigenvalues of `asymptoticBinomialHermitian 3` satisfy `1 / 8 < 1 / 4 < 1 / 2 < √21 / 8`. -/
theorem asymptoticBinomialPrincipalMinorConjecture_three :
    AsymptoticBinomialPrincipalMinorConjecture 3 := by
  rw [asymptoticBinomialPrincipalMinorConjecture_add_two_iff 1]
  have hmin := eigenvalues₀_principal_minors_three
  have htop := eigenvalues₀_asymptoticBinomialHermitian_three.1
  have hgap := (asymptoticBinomialHermitian_spectral_gap 0).2.1
  intro j
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · change ((isHermitian_asymptoticBinomialHermitian 3).submatrix (1 : Fin 3).succAbove
        ).eigenvalues₀ 0 <
      ((isHermitian_asymptoticBinomialHermitian 3).submatrix (0 : Fin 3).succAbove
        ).eigenvalues₀ 0 ∧
      ((isHermitian_asymptoticBinomialHermitian 3).submatrix (0 : Fin 3).succAbove
        ).eigenvalues₀ 0 <
      (isHermitian_asymptoticBinomialHermitian 3).eigenvalues₀ 0
    rw [hmin.1.1, hmin.2.1.1, htop]
    exact ⟨by norm_num, hgap⟩
  · change ((isHermitian_asymptoticBinomialHermitian 3).submatrix (2 : Fin 3).succAbove
        ).eigenvalues₀ 0 <
      ((isHermitian_asymptoticBinomialHermitian 3).submatrix (1 : Fin 3).succAbove
        ).eigenvalues₀ 0 ∧
      ((isHermitian_asymptoticBinomialHermitian 3).submatrix (1 : Fin 3).succAbove
        ).eigenvalues₀ 0 <
      (isHermitian_asymptoticBinomialHermitian 3).eigenvalues₀ 0
    rw [hmin.2.1.1, hmin.2.2.1, htop]
    exact ⟨by norm_num, by linarith⟩

/-- **Unconditional proof of strict leading-eigenvector modulus growth at `N = 3`.** Every unit top
eigenvector `u : EuclideanSpace ℂ (Fin 3)` of `asymptoticBinomialHermitian 3` satisfies
`‖u 0‖ < ‖u 1‖` and `‖u 1‖ < ‖u 2‖`. -/
theorem norm_lt_of_eigenvector_asymptoticBinomialHermitian_three
    {u : EuclideanSpace ℂ (Fin 3)} (hu : ‖u‖ = 1)
    (heig : asymptoticBinomialHermitian 3 *ᵥ u.ofLp =
      (asymptoticBinomialMaxEig 3 : ℂ) • u.ofLp) :
    ‖u 0‖ < ‖u 1‖ ∧ ‖u 1‖ < ‖u 2‖ := by
  have hmin := eigenvalues₀_principal_minors_three
  have h0cast : Fin.cast (Fintype.card_fin 2).symm (0 : Fin 2) = 0 := by ext; simp
  have h1cast : Fin.cast (Fintype.card_fin 2).symm (1 : Fin 2) = 1 := fin_cast_card_one 0
  refine ⟨?_, ?_⟩
  · have hiff := norm_lt_iff_prod_lt_of_eigenvector_asymptoticBinomialHermitian (m := 0) hu heig 0
    dsimp only at hiff
    have hs : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    have hc : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    rw [hs, hc, Fin.prod_univ_two, Fin.prod_univ_two, h0cast, h1cast,
      hmin.1.1, hmin.1.2, hmin.2.1.1, hmin.2.1.2] at hiff
    exact hiff.mpr (by nlinarith)
  · have hiff := norm_lt_iff_prod_lt_of_eigenvector_asymptoticBinomialHermitian (m := 0) hu heig 1
    dsimp only at hiff
    have hs : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    have hc : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    rw [hs, hc, Fin.prod_univ_two, Fin.prod_univ_two, h0cast, h1cast,
      hmin.2.1.1, hmin.2.1.2, hmin.2.2.1, hmin.2.2.2] at hiff
    exact hiff.mpr (by nlinarith)

end Papers.arxiv_2409_12102

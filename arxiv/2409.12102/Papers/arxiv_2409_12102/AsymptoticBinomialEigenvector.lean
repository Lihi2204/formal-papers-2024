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
`Papers.arxiv_2409_12102.AsymptoticBinomialSpectrum`.

Under standard Lean axioms, we establish the uniform spectral gap `λ₁(A_N) ≤ 1 / 2 < √21 / 8 ≤
λ₀(A_N)` for all `N ≥ 3`, formalize the spectral, principal-minor, and trailing-phase conjectures
of Section 4.3, prove unconditional vanishing of the first coordinate of every family of unit top
eigenvectors as `N → ∞`, establish the `N = 2` boundary counterexample, spectral-symmetry
last-index factor reversal, and `N = 5` interior-eigenvalue monotonicity failure, characterize
strict coordinate-modulus growth for `N ≥ 3` via the eigenvalue-difference product, and verify
both principal-minor ordering and strict modulus growth unconditionally at `N = 3` and `N = 4`.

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
  `norm_lt_of_eigenvector_asymptoticBinomialHermitian_three`,
  `asymptoticBinomialMaxEig_three_lt_four`,
  `asymptoticBinomialPrincipalMinorConjecture_four`,
  `norm_lt_of_eigenvector_asymptoticBinomialHermitian_four`,
  `eigenvalues₀_one_principal_minor_five_lt`: existence of unit top eigenvectors, unconditional
  first-coordinate vanishing, the `N = 2` boundary refutation and modulus equality,
  spectral-symmetry factor reversal, sharp eigenvalue-difference product characterization for
  `N ≥ 3`, unconditional `N = 3, 4` verifications, and `N = 5` interior-eigenvalue reversal.

## Source correspondence

* Odd-index eigenvalue limit, principal-minor top-eigenvalue ordering, and trailing phase
  conjectures (`ch4-cyclicouprocess.tex`, §4.3.1–§4.3.2, Conjectures 2, 3, and 4).
* Leading-eigenvector component moduli and first-coordinate vanishing (`ch4-cyclicouprocess.tex`,
  §4.3.2, Theorem 21 and `eq: Eigenvalue Eigenvector Identity`).

## Formalization notes

* In `arXiv:2409.12102v1`, the first part of Theorem 21 asserts `|v_{1,n}(A_N)| < |v_{1,n+1}(A_N)|`
  for all `1 ≤ n < N` by applying principal-minor top-eigenvalue monotonicity termwise to every
  factor `λ₁(A_N) - λ_m(Ã_{N,j})`. At `N = 2`, both `1 × 1` principal minors vanish and every unit
  top eigenvector satisfies `‖u 0‖ = ‖u 1‖ = 1 / √2`; moreover, by spectral symmetry
  `λ_{last} = -λ_0` of `i Ω`, strict decrease of the top principal-minor eigenvalue strictly
  reverses the factor inequality at the smallest eigenvalue index, and at `N = 5` even the
  interior positive eigenvalue `λ₁(Ã_{5, j})` increases from `j = 0` to `j = 1`. For all `N ≥ 3`,
  strict coordinate-modulus growth is sharply equivalent to strict growth of the full
  eigenvalue-difference product, which holds unconditionally at `N = 3` and `N = 4`.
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

@[grind =]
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

private lemma eq_of_antitone_of_multiset_map_eq_local {M : ℕ} {f g : Fin M → ℝ}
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

private lemma multiset_eq_of_prod_sub_eq_local {S T : Multiset ℝ}
    (h : ∀ x : ℝ, (S.map (fun a ↦ x - a)).prod = (T.map (fun a ↦ x - a)).prod) : S = T := by
  have hpoly : (S.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod =
      (T.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod := by
    refine Polynomial.funext fun x ↦ ?_
    rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    simpa only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      using h x
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hpoly

private lemma eigenvalues₀_eq_of_det_smul_one_sub_local {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) {g : Fin (Fintype.card (Fin N)) → ℝ} (hg : Antitone g)
    (hdet : ∀ x : ℝ,
      ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det =
        ∏ k : Fin (Fintype.card (Fin N)), ((x : ℂ) - (g k : ℂ))) :
    hM.eigenvalues₀ = g := by
  refine eq_of_antitone_of_multiset_map_eq_local hM.eigenvalues₀_antitone hg
    (multiset_eq_of_prod_sub_eq_local fun x ↦ ?_)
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

private lemma eigenvalues₀_fin_three_skew {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian)
    (a b c r : ℝ) (hr : 0 ≤ r) (hrsq : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2)
    (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (h22 : M 2 2 = 0)
    (h01 : M 0 1 = Complex.I * (a : ℂ)) (h10 : M 1 0 = -Complex.I * (a : ℂ))
    (h02 : M 0 2 = Complex.I * (b : ℂ)) (h20 : M 2 0 = -Complex.I * (b : ℂ))
    (h12 : M 1 2 = Complex.I * (c : ℂ)) (h21 : M 2 1 = -Complex.I * (c : ℂ)) :
    hM.eigenvalues₀ 0 = r ∧
      hM.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm 1) = 0 ∧
      hM.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm 2) = -r := by
  let g : Fin (Fintype.card (Fin 3)) → ℝ := ![r, 0, -r] ∘ Fin.cast (Fintype.card_fin 3)
  have hg : Antitone g := by
    suffices Antitone (![r, 0, -r] : Fin 3 → ℝ) from fun u v huv ↦ this huv
    intro u v huv; fin_cases u <;> fin_cases v <;> simp_all
  have hg_comp : ∀ k : Fin 3, g (finCongr (Fintype.card_fin 3).symm k) = ![r, 0, -r] k :=
    fun _ ↦ rfl
  have hrsq_c : (r : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 := by
    exact_mod_cast hrsq
  have hall : hM.eigenvalues₀ = g := by
    refine eigenvalues₀_eq_of_det_smul_one_sub_local hM hg fun x ↦ ?_
    have hm : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M) =
        of ![![(x : ℂ), -Complex.I * (a : ℂ), -Complex.I * (b : ℂ)],
             ![Complex.I * (a : ℂ), (x : ℂ), -Complex.I * (c : ℂ)],
             ![Complex.I * (b : ℂ), Complex.I * (c : ℂ), (x : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h00, h11, h22, h01, h10, h02, h20, h12, h21]
    rw [hm, det_fin_three, ← Equiv.prod_comp (finCongr (Fintype.card_fin 3).symm),
      Fin.prod_univ_three]
    simp only [hg_comp, of_apply, cons_val_zero, cons_val_one, cons_val_two,
      head_cons, tail_cons, Complex.ofReal_zero, Complex.ofReal_neg]
    linear_combination ((a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2) * (x : ℂ) * Complex.I_sq +
      (x : ℂ) * hrsq_c
  exact ⟨by simpa [g] using congr_fun hall 0,
    by simpa [g] using congr_fun hall (Fin.cast (Fintype.card_fin 3).symm 1),
    by simpa [g] using congr_fun hall (Fin.cast (Fintype.card_fin 3).symm 2)⟩

private lemma eigenvalues₀_principal_minors_four :
    let hA := isHermitian_asymptoticBinomialHermitian 4
    let i1 : Fin (Fintype.card (Fin 3)) := Fin.cast (Fintype.card_fin 3).symm 1
    let i2 : Fin (Fintype.card (Fin 3)) := Fin.cast (Fintype.card_fin 3).symm 2
    ((hA.submatrix (0 : Fin 4).succAbove).eigenvalues₀ 0 = Real.sqrt 21 / 8 ∧
      (hA.submatrix (0 : Fin 4).succAbove).eigenvalues₀ i1 = 0 ∧
      (hA.submatrix (0 : Fin 4).succAbove).eigenvalues₀ i2 = -(Real.sqrt 21 / 8)) ∧
    ((hA.submatrix (1 : Fin 4).succAbove).eigenvalues₀ 0 = Real.sqrt 18 / 8 ∧
      (hA.submatrix (1 : Fin 4).succAbove).eigenvalues₀ i1 = 0 ∧
      (hA.submatrix (1 : Fin 4).succAbove).eigenvalues₀ i2 = -(Real.sqrt 18 / 8)) ∧
    ((hA.submatrix (2 : Fin 4).succAbove).eigenvalues₀ 0 = Real.sqrt 21 / 16 ∧
      (hA.submatrix (2 : Fin 4).succAbove).eigenvalues₀ i1 = 0 ∧
      (hA.submatrix (2 : Fin 4).succAbove).eigenvalues₀ i2 = -(Real.sqrt 21 / 16)) ∧
    ((hA.submatrix (3 : Fin 4).succAbove).eigenvalues₀ 0 = 3 / 16 ∧
      (hA.submatrix (3 : Fin 4).succAbove).eigenvalues₀ i1 = 0 ∧
      (hA.submatrix (3 : Fin 4).succAbove).eigenvalues₀ i2 = -(3 / 16)) := by
  intro hA i1 i2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine eigenvalues₀_fin_three_skew (hA.submatrix (0 : Fin 4).succAbove)
      (1 / 8) (1 / 4) (1 / 2) (Real.sqrt 21 / 8)
      (by positivity) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [asymptoticBinomialHermitian_apply, asymptoticBinomialEntry_def]
    all_goals norm_num [Nat.choose]
  · refine eigenvalues₀_fin_three_skew (hA.submatrix (1 : Fin 4).succAbove)
      (1 / 8) (1 / 8) (1 / 2) (Real.sqrt 18 / 8)
      (by positivity) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Fin.succAbove, Fin.lt_def, asymptoticBinomialHermitian_apply,
      asymptoticBinomialEntry_def]
    all_goals norm_num [Nat.choose]
  · refine eigenvalues₀_fin_three_skew (hA.submatrix (2 : Fin 4).succAbove)
      (1 / 16) (1 / 8) (1 / 4) (Real.sqrt 21 / 16)
      (by positivity) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Fin.succAbove, Fin.lt_def, asymptoticBinomialHermitian_apply,
      asymptoticBinomialEntry_def]
    all_goals norm_num [Nat.choose]
  · refine eigenvalues₀_fin_three_skew (hA.submatrix (3 : Fin 4).succAbove)
      (1 / 16) (1 / 8) (1 / 8) (3 / 16)
      (by norm_num) (by norm_num) (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Fin.succAbove, Fin.lt_def, asymptoticBinomialHermitian_apply,
      asymptoticBinomialEntry_def]
    all_goals norm_num [Nat.choose]

private lemma det_smul_one_sub_fin_four (x : ℂ) (a b c d e f : ℝ) :
    (of ![![x, -Complex.I * a, -Complex.I * b, -Complex.I * c],
          ![Complex.I * a, x, -Complex.I * d, -Complex.I * e],
          ![Complex.I * b, Complex.I * d, x, -Complex.I * f],
          ![Complex.I * c, Complex.I * e, Complex.I * f, x]]).det =
      x ^ 4 - ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 : ℝ) : ℂ) * x ^ 2 +
        ((a * f - b * e + c * d : ℝ) : ℂ) ^ 2 := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [submatrix_apply, Fin.succAbove_zero, Fin.succAbove, Fin.lt_def, Fin.val_zero,
    Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, det_fin_three, of_apply,
    cons_val_zero, cons_val_one, cons_val_two, cons_val_three, head_cons, tail_cons]
  norm_num
  have hi4 : Complex.I ^ 4 = (1 : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  ring_nf
  simp only [Complex.I_sq, hi4]
  ring

/-- Strict top-eigenvalue increase from `N = 3` to `N = 4`: `√21 / 8 < λ₀(A_4)`. -/
theorem asymptoticBinomialMaxEig_three_lt_four :
    Real.sqrt 21 / 8 < asymptoticBinomialMaxEig 4 := by
  let hA := isHermitian_asymptoticBinomialHermitian 4
  set s : ℝ := Real.sqrt 21 / 8
  have hs_sq : s ^ 2 = 21 / 64 := by
    dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs_half : 1 / 2 < s := (asymptoticBinomialHermitian_spectral_gap 0).2.1
  have h1_le : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 1) ≤ 1 / 2 := by
    simpa [fin_cast_card_one] using eigenvalues₀_one_asymptoticBinomialHermitian_le_half 1
  have hsymm : ∀ k : Fin (Fintype.card (Fin 4)),
      hA.eigenvalues₀ k = -hA.eigenvalues₀ (Fin.rev k) := fun k ↦ by
    rw [eigenvalues₀_congr hA
        (isHermitian_I_smul_map_ofReal (transpose_asymptoticBinomialSkew 4))
        (asymptoticBinomialHermitian_def 4) k,
      eigenvalues₀_congr hA
        (isHermitian_I_smul_map_ofReal (transpose_asymptoticBinomialSkew 4))
        (asymptoticBinomialHermitian_def 4) (Fin.rev k)]
    exact eigenvalues₀_I_smul_map_ofReal_eq_neg_rev (transpose_asymptoticBinomialSkew 4) k
  set l0 : ℝ := hA.eigenvalues₀ 0
  set l1 : ℝ := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 1)
  have hl2 : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 2) = -l1 := by
    have h := hsymm (Fin.cast (Fintype.card_fin 4).symm 2)
    have hrev : Fin.rev (Fin.cast (Fintype.card_fin 4).symm 2) =
        Fin.cast (Fintype.card_fin 4).symm 1 := by ext; simp
    rw [hrev] at h; exact h
  have hl3 : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 3) = -l0 := by
    have h := hsymm (Fin.cast (Fintype.card_fin 4).symm 3)
    have hrev : Fin.rev (Fin.cast (Fintype.card_fin 4).symm 3) = 0 := by ext; simp
    rw [hrev] at h; exact h
  have hl1_nonneg : 0 ≤ l1 := by
    have hle : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 2) ≤ l1 :=
      hA.eigenvalues₀_antitone (by rw [Fin.le_def]; simp)
    rw [hl2] at hle; linarith
  have hs_le_l0 : s ≤ l0 := by
    have hmon := monotone_asymptoticBinomialMaxEig (by omega : 3 ≤ 4)
    rwa [asymptoticBinomialMaxEig_three, asymptoticBinomialMaxEig_succ] at hmon
  have hmat : ((s : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - asymptoticBinomialHermitian 4) =
      of ![![(s : ℂ), -Complex.I * (1 / 16 : ℝ), -Complex.I * (1 / 8 : ℝ),
             -Complex.I * (1 / 8 : ℝ)],
           ![Complex.I * (1 / 16 : ℝ), (s : ℂ), -Complex.I * (1 / 8 : ℝ),
             -Complex.I * (1 / 4 : ℝ)],
           ![Complex.I * (1 / 8 : ℝ), Complex.I * (1 / 8 : ℝ), (s : ℂ),
             -Complex.I * (1 / 2 : ℝ)],
           ![Complex.I * (1 / 8 : ℝ), Complex.I * (1 / 4 : ℝ),
             Complex.I * (1 / 2 : ℝ), (s : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [asymptoticBinomialHermitian_apply, asymptoticBinomialEntry_def] <;>
      norm_num [Nat.choose]
  have hdet_eval : ((s : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - asymptoticBinomialHermitian 4).det =
      ((-185 / 16384 : ℝ) : ℂ) := by
    rw [hmat, det_smul_one_sub_fin_four]
    have hs_sq_c : (s : ℂ) ^ 2 = (21 / 64 : ℂ) := by
      rw [← Complex.ofReal_pow, hs_sq]; norm_num
    rw [show (s : ℂ) ^ 4 = ((s : ℂ) ^ 2) ^ 2 by ring, hs_sq_c]
    norm_num
  have hdet_prod : ((s : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - asymptoticBinomialHermitian 4).det =
      (((s - l0) * (s - l1) * (s + l1) * (s + l0) : ℝ) : ℂ) := by
    rw [hA.det_smul_one_sub (s : ℂ)]
    have hms := congrArg (fun U : Multiset ℝ ↦ (U.map (fun a ↦ s - a)).prod)
      (multiset_map_eigenvalues_eq_eigenvalues₀ hA)
    simp only [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at hms
    rw [← Equiv.prod_comp (finCongr (Fintype.card_fin 4).symm)] at hms
    have hlhs : (∏ i : Fin 4, ((s : ℂ) - (hA.eigenvalues i : ℂ))) =
        (((∏ i : Fin 4, (s - hA.eigenvalues i) : ℝ) : ℂ)) := by simp
    rw [RCLike.ofReal_eq_complex_ofReal, hlhs, hms, Fin.prod_univ_four]
    simp only [finCongr_apply]
    rw [show (Fin.cast (Fintype.card_fin 4).symm 0) = 0 from rfl, hl2, hl3]
    push_cast; ring
  have hneg : (s - l0) * (s - l1) * (s + l1) * (s + l0) = -185 / 16384 :=
    Complex.ofReal_injective (hdet_prod.symm.trans hdet_eval)
  have hpos1 : 0 < s - l1 := by linarith
  have hpos2 : 0 < s + l1 := by linarith
  have hpos3 : 0 < s + l0 := by linarith
  have hpos_prod : 0 < (s - l1) * (s + l1) * (s + l0) := by positivity
  have hlt : s < l0 := by
    by_contra h
    push Not at h
    have hle : 0 ≤ (s - l0) * ((s - l1) * (s + l1) * (s + l0)) :=
      mul_nonneg (sub_nonneg.mpr h) hpos_prod.le
    linarith
  rwa [asymptoticBinomialMaxEig_succ]

/-- **Unconditional principal-minor top-eigenvalue ordering at `N = 4`.** The principal-minor top
eigenvalues of `asymptoticBinomialHermitian 4` satisfy
`3 / 16 < √21 / 16 < √18 / 8 < √21 / 8 < λ₀(A_4)`. -/
theorem asymptoticBinomialPrincipalMinorConjecture_four :
    AsymptoticBinomialPrincipalMinorConjecture 4 := by
  rw [asymptoticBinomialPrincipalMinorConjecture_add_two_iff 2]
  have hmin := eigenvalues₀_principal_minors_four
  have htop : Real.sqrt 21 / 8 < (isHermitian_asymptoticBinomialHermitian 4).eigenvalues₀ 0 := by
    simpa [asymptoticBinomialMaxEig_succ] using asymptoticBinomialMaxEig_three_lt_four
  intro j
  fin_cases j
  · dsimp only
    rw [hmin.1.1, hmin.2.1.1]
    exact ⟨div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num),
      htop⟩
  · dsimp only
    rw [hmin.2.1.1, hmin.2.2.1.1]
    have hlt1 : Real.sqrt 21 / 16 < Real.sqrt 18 / 8 := by
      rw [show Real.sqrt 18 / 8 = (2 * Real.sqrt 18) / 16 by ring]
      refine div_lt_div_of_pos_right ?_ (by norm_num)
      rw [show (2 : ℝ) * Real.sqrt 18 = Real.sqrt 72 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt2 : Real.sqrt 18 / 8 < Real.sqrt 21 / 8 :=
      div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)
    exact ⟨hlt1, hlt2.trans htop⟩
  · dsimp only
    rw [hmin.2.2.1.1, hmin.2.2.2.1]
    have hlt1 : (3 : ℝ) / 16 < Real.sqrt 21 / 16 := by
      refine div_lt_div_of_pos_right ?_ (by norm_num)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt2 : Real.sqrt 21 / 16 < Real.sqrt 21 / 8 := by
      have hp : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    exact ⟨hlt1, hlt2.trans htop⟩

/-- **Unconditional proof of strict leading-eigenvector modulus growth at `N = 4`.** Every unit top
eigenvector `u : EuclideanSpace ℂ (Fin 4)` of `asymptoticBinomialHermitian 4` satisfies
`‖u 0‖ < ‖u 1‖`, `‖u 1‖ < ‖u 2‖`, and `‖u 2‖ < ‖u 3‖`. -/
theorem norm_lt_of_eigenvector_asymptoticBinomialHermitian_four
    {u : EuclideanSpace ℂ (Fin 4)} (hu : ‖u‖ = 1)
    (heig : asymptoticBinomialHermitian 4 *ᵥ u.ofLp =
      (asymptoticBinomialMaxEig 4 : ℂ) • u.ofLp) :
    ‖u 0‖ < ‖u 1‖ ∧ ‖u 1‖ < ‖u 2‖ ∧ ‖u 2‖ < ‖u 3‖ := by
  have hmin := eigenvalues₀_principal_minors_four
  have h0cast : Fin.cast (Fintype.card_fin 3).symm (0 : Fin 3) = 0 := by ext; simp
  have htop_pos : 0 < (isHermitian_asymptoticBinomialHermitian 4).eigenvalues₀ 0 := by
    have hp : (0 : ℝ) < Real.sqrt 21 / 8 := by positivity
    exact hp.trans (by simpa [asymptoticBinomialMaxEig_succ] using
      asymptoticBinomialMaxEig_three_lt_four)
  have hs21 : (Real.sqrt 21 / 8) ^ 2 = 21 / 64 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs18 : (Real.sqrt 18 / 8) ^ 2 = 18 / 64 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs21_16 : (Real.sqrt 21 / 16) ^ 2 = 21 / 256 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hiff := norm_lt_iff_prod_lt_of_eigenvector_asymptoticBinomialHermitian (m := 1) hu heig 0
    dsimp only at hiff
    have hs : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    have hc : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
    rw [hs, hc, Fin.prod_univ_three, Fin.prod_univ_three, h0cast,
      hmin.1.1, hmin.1.2.1, hmin.1.2.2, hmin.2.1.1, hmin.2.1.2.1, hmin.2.1.2.2] at hiff
    refine hiff.mpr ?_
    nlinarith [hs21, hs18]
  · have hiff := norm_lt_iff_prod_lt_of_eigenvector_asymptoticBinomialHermitian (m := 1) hu heig 1
    dsimp only at hiff
    have hs : (1 : Fin 3).succ = (2 : Fin 4) := rfl
    have hc : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
    rw [hs, hc, Fin.prod_univ_three, Fin.prod_univ_three, h0cast,
      hmin.2.1.1, hmin.2.1.2.1, hmin.2.1.2.2, hmin.2.2.1.1, hmin.2.2.1.2.1, hmin.2.2.1.2.2] at hiff
    refine hiff.mpr ?_
    nlinarith [hs18, hs21_16]
  · have hiff := norm_lt_iff_prod_lt_of_eigenvector_asymptoticBinomialHermitian (m := 1) hu heig 2
    dsimp only at hiff
    have hs : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    have hc : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
    rw [hs, hc, Fin.prod_univ_three, Fin.prod_univ_three, h0cast,
      hmin.2.2.1.1, hmin.2.2.1.2.1, hmin.2.2.1.2.2,
      hmin.2.2.2.1, hmin.2.2.2.2.1, hmin.2.2.2.2.2] at hiff
    refine hiff.mpr ?_
    nlinarith [hs21_16]

/-- **Failure of interior positive-eigenvalue monotonicity at `N = 5`.** Even after pairing
opposite eigenvalues `±μ`, the second largest eigenvalue of the `j`-th principal minor of
`asymptoticBinomialHermitian 5` strictly *increases* from `j = 0` to `j = 1`:
`λ₁(Ã_{5, 0}) < 1 / 30 < λ₁(Ã_{5, 1})`. -/
theorem eigenvalues₀_one_principal_minor_five_lt :
    let hA := isHermitian_asymptoticBinomialHermitian 5
    let i1 : Fin (Fintype.card (Fin 4)) := Fin.cast (Fintype.card_fin 4).symm 1
    (hA.submatrix (0 : Fin 5).succAbove).eigenvalues₀ i1 <
      (hA.submatrix (1 : Fin 5).succAbove).eigenvalues₀ i1 := by
  intro hA i1
  have hskew : ∀ r : Fin 5,
      ((asymptoticBinomialSkew 5).submatrix r.succAbove r.succAbove)ᵀ =
        -(asymptoticBinomialSkew 5).submatrix r.succAbove r.succAbove := fun _ ↦ by
    ext a b
    simp only [transpose_apply, Matrix.neg_apply, submatrix_apply, asymptoticBinomialSkew_apply]
    exact asymptoticBinomialEntry_swap _ _
  have hsub_eq : ∀ r : Fin 5,
      (asymptoticBinomialHermitian 5).submatrix r.succAbove r.succAbove =
        Complex.I • ((asymptoticBinomialSkew 5).submatrix r.succAbove r.succAbove).map
          Complex.ofReal := fun _ ↦ by
    ext a b; simp [asymptoticBinomialHermitian_apply]
  have hsymm : ∀ r : Fin 5, ∀ k : Fin (Fintype.card (Fin 4)),
      (hA.submatrix r.succAbove).eigenvalues₀ k =
        -(hA.submatrix r.succAbove).eigenvalues₀ (Fin.rev k) := fun r k ↦ by
    rw [eigenvalues₀_congr (hA.submatrix r.succAbove)
        (isHermitian_I_smul_map_ofReal (hskew r)) (hsub_eq r) k,
      eigenvalues₀_congr (hA.submatrix r.succAbove)
        (isHermitian_I_smul_map_ofReal (hskew r)) (hsub_eq r) (Fin.rev k)]
    exact eigenvalues₀_I_smul_map_ofReal_eq_neg_rev (hskew r) k
  let M0 := hA.submatrix (0 : Fin 5).succAbove
  let M1 := hA.submatrix (1 : Fin 5).succAbove
  set a0 := M0.eigenvalues₀ 0
  set a1 := M0.eigenvalues₀ i1
  set b0 := M1.eigenvalues₀ 0
  set b1 := M1.eigenvalues₀ i1
  have ha_symm : M0.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 2) = -a1 ∧
      M0.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 3) = -a0 := by
    refine ⟨?_, ?_⟩
    · have h := hsymm 0 (Fin.cast (Fintype.card_fin 4).symm 2)
      have hrev : Fin.rev (Fin.cast (Fintype.card_fin 4).symm 2) = i1 := by ext; simp [i1]
      rwa [hrev] at h
    · have h := hsymm 0 (Fin.cast (Fintype.card_fin 4).symm 3)
      have hrev : Fin.rev (Fin.cast (Fintype.card_fin 4).symm 3) = 0 := by ext; simp
      rwa [hrev] at h
  have hb_symm : M1.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 2) = -b1 ∧
      M1.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 3) = -b0 := by
    refine ⟨?_, ?_⟩
    · have h := hsymm 1 (Fin.cast (Fintype.card_fin 4).symm 2)
      have hrev : Fin.rev (Fin.cast (Fintype.card_fin 4).symm 2) = i1 := by ext; simp [i1]
      rwa [hrev] at h
    · have h := hsymm 1 (Fin.cast (Fintype.card_fin 4).symm 3)
      have hrev : Fin.rev (Fin.cast (Fintype.card_fin 4).symm 3) = 0 := by ext; simp
      rwa [hrev] at h
  have ha1_nonneg : 0 ≤ a1 := by
    have hle : M0.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 2) ≤ a1 :=
      M0.eigenvalues₀_antitone (by rw [Fin.le_def]; simp [i1])
    rw [ha_symm.1] at hle; linarith
  have hb1_nonneg : 0 ≤ b1 := by
    have hle : M1.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 2) ≤ b1 :=
      M1.eigenvalues₀_antitone (by rw [Fin.le_def]; simp [i1])
    rw [hb_symm.1] at hle; linarith
  have ha0_gt : 1 / 30 < a0 := by
    have h3 : (asymptoticBinomialHermitian 5).submatrix (0 : Fin 5).succAbove
        (0 : Fin 5).succAbove = asymptoticBinomialHermitian 4 := by
      simp [Fin.succAbove_zero]
    have ha0_eq : a0 = asymptoticBinomialMaxEig 4 := by
      rw [asymptoticBinomialMaxEig_succ]
      exact eigenvalues₀_congr M0 (isHermitian_asymptoticBinomialHermitian 4) h3 0
    have hgap : (1 / 30 : ℝ) < Real.sqrt 21 / 8 := by
      have hlt : (1 / 2 : ℝ) < Real.sqrt 21 / 8 := (asymptoticBinomialHermitian_spectral_gap 0).2.1
      linarith
    exact hgap.trans (ha0_eq ▸ asymptoticBinomialMaxEig_three_lt_four)
  have hb0_gt : 1 / 30 < b0 := by
    let f : Fin 3 ↪ Fin 4 := Fin.succEmb 3
    have hinter := M1.eigenvalues₀_submatrix_le f 0
    rw [show Fin.castLE (Fintype.card_le_of_embedding f) 0 = 0 by ext; simp] at hinter
    have hsub3 : ((asymptoticBinomialHermitian 5).submatrix (1 : Fin 5).succAbove
        (1 : Fin 5).succAbove).submatrix f f = asymptoticBinomialHermitian 3 := by
      ext u v
      fin_cases u <;> fin_cases v <;>
        simp [f, Fin.succAbove, Fin.lt_def, asymptoticBinomialHermitian_apply,
          asymptoticBinomialEntry_def]
    have h3_eq : (M1.submatrix f).eigenvalues₀ 0 = Real.sqrt 21 / 8 := by
      rw [eigenvalues₀_congr (M1.submatrix f) (isHermitian_asymptoticBinomialHermitian 3) hsub3 0]
      exact eigenvalues₀_asymptoticBinomialHermitian_three.1
    have hgap : (1 / 30 : ℝ) < Real.sqrt 21 / 8 := by
      have hlt : (1 / 2 : ℝ) < Real.sqrt 21 / 8 := (asymptoticBinomialHermitian_spectral_gap 0).2.1
      linarith
    exact hgap.trans_le (h3_eq ▸ hinter)
  have hdet_eq : ∀ {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M.IsHermitian) (x : ℝ)
      {l0 l1 : ℝ}
      (hl2 : hM.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 2) = -l1)
      (hl3 : hM.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 3) = -l0)
      (hl0 : hM.eigenvalues₀ 0 = l0)
      (hl1 : hM.eigenvalues₀ (Fin.cast (Fintype.card_fin 4).symm 1) = l1),
      ((x : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - M).det =
        (((x - l0) * (x - l1) * (x + l1) * (x + l0) : ℝ) : ℂ) := by
    intro M hM x l0 l1 hl2 hl3 hl0 hl1
    rw [hM.det_smul_one_sub (x : ℂ)]
    have hms := congrArg (fun U : Multiset ℝ ↦ (U.map (fun a ↦ x - a)).prod)
      (multiset_map_eigenvalues_eq_eigenvalues₀ hM)
    simp only [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at hms
    rw [← Equiv.prod_comp (finCongr (Fintype.card_fin 4).symm)] at hms
    have hlhs : (∏ i : Fin 4, ((x : ℂ) - (hM.eigenvalues i : ℂ))) =
        (((∏ i : Fin 4, (x - hM.eigenvalues i) : ℝ) : ℂ)) := by simp
    rw [RCLike.ofReal_eq_complex_ofReal, hlhs, hms, Fin.prod_univ_four]
    simp only [finCongr_apply]
    rw [show (Fin.cast (Fintype.card_fin 4).symm 0) = 0 from rfl,
      show (Fin.cast (Fintype.card_fin 4).symm 1) = i1 from rfl, hl0, hl1, hl2, hl3]
    push_cast; ring
  have hm0 : (((1 / 30 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (asymptoticBinomialHermitian 5).submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove) =
      of ![![((1 / 30 : ℝ) : ℂ), -Complex.I * (1 / 16 : ℝ), -Complex.I * (1 / 8 : ℝ),
             -Complex.I * (1 / 8 : ℝ)],
           ![Complex.I * (1 / 16 : ℝ), ((1 / 30 : ℝ) : ℂ), -Complex.I * (1 / 8 : ℝ),
             -Complex.I * (1 / 4 : ℝ)],
           ![Complex.I * (1 / 8 : ℝ), Complex.I * (1 / 8 : ℝ), ((1 / 30 : ℝ) : ℂ),
             -Complex.I * (1 / 2 : ℝ)],
           ![Complex.I * (1 / 8 : ℝ), Complex.I * (1 / 4 : ℝ),
             Complex.I * (1 / 2 : ℝ), ((1 / 30 : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [asymptoticBinomialHermitian_apply, asymptoticBinomialEntry_def] <;>
      norm_num [Nat.choose]
  have hm1 : (((1 / 30 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (asymptoticBinomialHermitian 5).submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove) =
      of ![![((1 / 30 : ℝ) : ℂ), -Complex.I * (5 / 64 : ℝ), -Complex.I * (3 / 32 : ℝ),
             -Complex.I * (1 / 16 : ℝ)],
           ![Complex.I * (5 / 64 : ℝ), ((1 / 30 : ℝ) : ℂ), -Complex.I * (1 / 8 : ℝ),
             -Complex.I * (1 / 4 : ℝ)],
           ![Complex.I * (3 / 32 : ℝ), Complex.I * (1 / 8 : ℝ), ((1 / 30 : ℝ) : ℂ),
             -Complex.I * (1 / 2 : ℝ)],
           ![Complex.I * (1 / 16 : ℝ), Complex.I * (1 / 4 : ℝ),
             Complex.I * (1 / 2 : ℝ), ((1 / 30 : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.succAbove, Fin.lt_def, asymptoticBinomialHermitian_apply,
        asymptoticBinomialEntry_def] <;>
      norm_num [Nat.choose]
  have hdet0 : (1 / 30 - a0) * (1 / 30 - a1) * (1 / 30 + a1) * (1 / 30 + a0) =
      -32819 / 207360000 := by
    apply Complex.ofReal_injective
    rw [← hdet_eq M0 (1 / 30) ha_symm.1 ha_symm.2 rfl rfl]
    rw [hm0, det_smul_one_sub_fin_four]
    norm_num
  have hdet1 : (1 / 30 - b0) * (1 / 30 - b1) * (1 / 30 + b1) * (1 / 30 + b0) =
      34231 / 207360000 := by
    apply Complex.ofReal_injective
    rw [← hdet_eq M1 (1 / 30) hb_symm.1 hb_symm.2 rfl rfl]
    rw [hm1, det_smul_one_sub_fin_four]
    norm_num
  have ha_neg : (1 / 30 - a0) * (1 / 30 + a0) < 0 := by nlinarith
  have hb_neg : (1 / 30 - b0) * (1 / 30 + b0) < 0 := by nlinarith
  have ha1_lt : a1 < 1 / 30 := by
    by_contra h
    push Not at h
    have hle : (1 / 30 - a1) * (1 / 30 + a1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hge : 0 ≤ (1 / 30 - a0) * (1 / 30 + a0) * ((1 / 30 - a1) * (1 / 30 + a1)) :=
      mul_nonneg_of_nonpos_of_nonpos ha_neg.le hle
    linarith
  have hb1_gt : 1 / 30 < b1 := by
    by_contra h
    push Not at h
    have hge : 0 ≤ (1 / 30 - b1) * (1 / 30 + b1) :=
      mul_nonneg (by linarith) (by linarith)
    have hle : (1 / 30 - b0) * (1 / 30 + b0) * ((1 / 30 - b1) * (1 / 30 + b1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb_neg.le hge
    linarith
  exact ha1_lt.trans hb1_gt

end Papers.arxiv_2409_12102

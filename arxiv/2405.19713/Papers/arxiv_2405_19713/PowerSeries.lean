module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs
public import Papers.arxiv_2405_19713.Euler
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Matrix Power Series Algorithms and Finite Sum Identities

Formalization of Section 7.1 (summation by parts, Algorithm 4 Padé approximation, and Algorithm 5
Horner evaluation), the exact algebraic formulas of Section 8.4 (`sec:pade-exp`, Padé–Cesàro and
Padé–Euler weights for the binomial series), and the finite algebraic identities of Section 8.6 of
Rongbiao Wang, JungHo Lee, and Lek-Heng Lim, *Summing divergent matrix series*
(`arXiv:2405.19713v2`, Numerische Mathematik, 2025), under standard Lean axioms. Section 7.2
(Algorithm 6 Schur–Parlett) resides in `Papers.arxiv_2405_19713.SchurParlett`.

## Main declarations

* **Summation-by-parts (Section 7, Eqs. (7.1)–(7.3))**: `sum_by_parts_matrix`,
  `sum_by_parts_powerSeries`, `seqSeriesCoeff`, `sum_by_parts_scalar_powerSeries`,
  `exists_seqSeriesCoeff_norm_sub_lt`.
* **Horner / power-accumulation method (Algorithm 5)**: `hornerMatState`, `hornerMatEval`,
  `hornerMatEval_one`, `hornerMatEval_succ_succ`, `hornerMatEval_eq_sum`.
* **Padé approximation with sequential summation (Eqs. (7.4)–(7.5), Algorithm 4)**:
  `pade_poly_sub_coeff_eq_zero`, `pade_poly_sub_coeff_eq_zero_of_monic`,
  `pade_matrix_error_eq_remainder`, `pade_horner_error_eq_remainder`.
* **Padé–Cesàro and Padé–Euler binomial-series formulas (Section 8.4, `sec:pade-exp`)**:
  `binomCoeffReal`, `binomCoeffReal_zero`, `binomCoeffReal_one`, `binomCoeffReal_succ`,
  `binomCoeffReal_nat`, `cesaroSeriesWeight`, `padeCesaro_seqSeriesCoeff`,
  `padeCesaro_seqSeriesCoeff_of_le`, `sum_by_parts_cesaro_powerSeries`,
  `cesaroMean_powerSeries_eq`, `scalarEulerWeight`, `padeEuler_seqSeriesCoeff`,
  `sum_by_parts_scalarEuler_eq_partialSum_eulerTransform`, `partialSum_scalarEuler_powerSeries_eq`.
* **Finite Neumann and Hadamard geometric sums (Section 8.6, Eqs. (8.10)–(8.11), `eq:neu`,
  `eq:had`)**: `fin_neumann_sum_mul`, `fin_neumann_sum`, `hadamardPow`,
  `fin_hadamard_geom_sum_entrywise`, `fin_hadamard_geom_sum`, `fin_hadamard_geom_sum_eq`.

## Source correspondence

Corresponds to Section 7 (Eqs. (7.1)–(7.5), Algorithms 4–5, `arXiv.tex:1238–1303`), Section 8.4
(`sec:pade-exp`, `arXiv.tex:1540–1553`), and Section 8.6 (Eqs. (8.10)–(8.11), `eq:neu`, `eq:had`,
`arXiv.tex:1646–1658`) of `arXiv.tex`.

## Formalization notes

See `Papers/arxiv_2405_19713/README.md` (`## Formalization Notes`) for:
1. In Eq. (7.1) (`eq:BSCA`, `arXiv.tex:1239–1241`), the inner index typo `A_k` is read as `A_j`;
   `seqSeriesCoeff` (`b_{n,k} = a_k ∑_{j=k}^n c_{n,j}`) matches Eq. (7.2) (`eq:DB`,
   `arXiv.tex:1244`), Eq. (7.3) (`eq:trunc`, `arXiv.tex:1249`), and Algorithm 4 line 2
   (`arXiv.tex:1283`) directly.
2. Repaired Eq. (7.4) (`eq:pade`, `arXiv.tex:1258–1260`) supplies the omitted `+ O(X^{m+n+1})`
   remainder, and repaired Eq. (7.5) (`eq:pade-system`, `arXiv.tex:1268–1274`) extends the second
   branch from `k = m + 1, ..., n` (`arXiv.tex:1271`) to `k = m + 1, ..., m + n` to match the
   `m + n + 1` equations stated at `arXiv.tex:1274`.
-/

public section

namespace Papers.arxiv_2405_19713

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Polynomial

/-! ### Section 7: Summation-by-Parts, Horner, and Padé Approximation -/

section MatrixPowerSeries

/-- Summation-by-parts identity (Eq. (7.1), `eq:BSCA`, `arXiv.tex:1239–1241`, with the inner index
typo `A_k` read as `A_j`): `∑_{k=0}^n C_{n,k} S_k = ∑_{j=0}^n (∑_{k=j}^n C_{n,k}) A_j`. -/
theorem sum_by_parts_matrix {d : ℕ} (C : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), C n k * partialSum A k =
      ∑ k ∈ Finset.range (n + 1), (∑ j ∈ Finset.Icc k n, C n j) * A k := by
  have h1 : ∀ k ∈ Finset.range (n + 1),
      partialSum A k = ∑ j ∈ Finset.range (n + 1), if j ≤ k then A j else 0 := by
    intro k hk
    rw [partialSum_def, ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega
  calc
    ∑ k ∈ Finset.range (n + 1), C n k * partialSum A k
        = ∑ k ∈ Finset.range (n + 1), C n k *
            ∑ j ∈ Finset.range (n + 1), (if j ≤ k then A j else 0) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [h1 k hk]
    _ = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            (if j ≤ k then C n k * A j else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (if j ≤ k then C n k * A j else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.Icc j n, C n k) * A j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          omega

/-- Power-series specialization of summation-by-parts (Eqs. (7.1)–(7.2), `eq:BSCA`, `eq:DB`,
`arXiv.tex:1239–1246`): `∑_{k=0}^n C_{n,k} S_k = ∑_{k=0}^n B_{n,k} X^k` where
`B_{n,k} = a_k ∑_{j=k}^n C_{n,j}`. -/
theorem sum_by_parts_powerSeries {d : ℕ} (C : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ)
    (a : ℕ → ℂ) (X : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), C n k * partialSum (fun j ↦ a j • X ^ j) k =
      ∑ k ∈ Finset.range (n + 1), (a k • ∑ j ∈ Finset.Icc k n, C n j) * X ^ k := by
  rw [sum_by_parts_matrix]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Scalar sequential power-series coefficients `b_{N,k} = a_k * ∑_{j=k}^N c_{N,j}` matching
Eq. (7.2) (`eq:DB`, `arXiv.tex:1244`, with `C_{N,j} = c_{N,j} I`) and Algorithm 4 line 2
(`arXiv.tex:1283`). -/
def seqSeriesCoeff (a : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (N k : ℕ) : ℂ :=
  a k * ∑ j ∈ Finset.Icc k N, c N j

theorem seqSeriesCoeff_def (a : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (N k : ℕ) :
    seqSeriesCoeff a c N k = a k * ∑ j ∈ Finset.Icc k N, c N j := by rfl

/-- Summation-by-parts with scalar sequential transform weights `C_{n,k} = c_{n,k} I`
(Eqs. (7.1)–(7.2), `eq:BSCA`, `eq:DB`, `arXiv.tex:1239–1246, 1274`). -/
theorem sum_by_parts_scalar_powerSeries {d : ℕ} (c : ℕ → ℕ → ℂ) (a : ℕ → ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (c n k • (1 : Matrix (Fin d) (Fin d) ℂ)) * partialSum (fun j ↦ a j • X ^ j) k =
      ∑ k ∈ Finset.range (n + 1), seqSeriesCoeff a c n k • X ^ k := by
  rw [sum_by_parts_powerSeries (fun n k ↦ c n k • (1 : Matrix (Fin d) (Fin d) ℂ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, smul_smul, smul_mul_assoc, one_mul, seqSeriesCoeff_def, mul_comm]

/-- Truncation approximation for sequential power series (Eq. (7.3), `eq:trunc`,
`arXiv.tex:1247–1250`): if `∑_{k=0}^n c_{n,k} S_k → f(X)`, then for every `ε > 0` there exists `N`
such that `‖f(X) - ∑_{k=0}^n b_{n,k} X^k‖ < ε` for all `n ≥ N`. -/
theorem exists_seqSeriesCoeff_norm_sub_lt {d : ℕ} (c : ℕ → ℕ → ℂ) (a : ℕ → ℂ)
    (X fX : Matrix (Fin d) (Fin d) ℂ)
    (hconv : Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (n + 1),
        (c n k • (1 : Matrix (Fin d) (Fin d) ℂ)) * partialSum (fun j ↦ a j • X ^ j) k)
      Filter.atTop (nhds fX))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ‖fX - ∑ k ∈ Finset.range (n + 1), seqSeriesCoeff a c n k • X ^ k‖ < ε := by
  have hconv' : Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (n + 1), seqSeriesCoeff a c n k • X ^ k)
      Filter.atTop (nhds fX) :=
    hconv.congr fun n ↦ sum_by_parts_scalar_powerSeries c a X n
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv') ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rwa [dist_comm, dist_eq_norm] at hdist

/-! #### Algorithm 5: Horner / Power-Accumulation Method -/

/-- State `(P, S)` of Algorithm 5 (Horner / power-accumulation evaluation of matrix polynomials). -/
def hornerMatState {d : ℕ} {R : Type*} [CommRing R] (a : ℕ → R)
    (X : Matrix (Fin d) (Fin d) R) : ℕ → Matrix (Fin d) (Fin d) R × Matrix (Fin d) (Fin d) R
  | 0 => (1, a 0 • (1 : Matrix (Fin d) (Fin d) R))
  | 1 => (X, a 0 • (1 : Matrix (Fin d) (Fin d) R) + a 1 • X)
  | k + 2 =>
    let ps := hornerMatState a X (k + 1)
    let p := ps.1 * X
    (p, ps.2 + a (k + 2) • p)

/-- Algorithm 5 output `hornerMatEval a X n = ∑_{k=0}^n a_k X^k`. -/
def hornerMatEval {d : ℕ} {R : Type*} [CommRing R] (a : ℕ → R)
    (X : Matrix (Fin d) (Fin d) R) (n : ℕ) : Matrix (Fin d) (Fin d) R :=
  (hornerMatState a X n).2

theorem hornerMatEval_one {d : ℕ} {R : Type*} [CommRing R] (a : ℕ → R)
    (X : Matrix (Fin d) (Fin d) R) :
    hornerMatEval a X 1 = a 0 • (1 : Matrix (Fin d) (Fin d) R) + a 1 • X := by rfl

theorem hornerMatEval_succ_succ {d : ℕ} {R : Type*} [CommRing R] (a : ℕ → R)
    (X : Matrix (Fin d) (Fin d) R) (k : ℕ) :
    hornerMatEval a X (k + 2) =
      hornerMatEval a X (k + 1) + a (k + 2) • ((hornerMatState a X (k + 1)).1 * X) := by rfl

private lemma hornerMatState_eq_pow_sum {d : ℕ} {R : Type*} [CommRing R] (a : ℕ → R)
    (X : Matrix (Fin d) (Fin d) R) :
    ∀ k : ℕ, hornerMatState a X k = (X ^ k, ∑ j ∈ Finset.range (k + 1), a j • X ^ j)
  | 0 => by simp [hornerMatState]
  | 1 => by simp [hornerMatState, Finset.sum_range_succ]
  | k + 2 => by
    have ih := hornerMatState_eq_pow_sum a X (k + 1)
    change ((hornerMatState a X (k + 1)).1 * X,
        (hornerMatState a X (k + 1)).2 + a (k + 2) • ((hornerMatState a X (k + 1)).1 * X)) = _
    rw [ih]
    simp [pow_succ, Finset.sum_range_succ]

/-- Correctness of Algorithm 5: `hornerMatEval a X n = ∑ k ∈ range (n + 1), a k • X^k`
(for all `n : ℕ`, and in particular `1 ≤ n`). -/
theorem hornerMatEval_eq_sum {d : ℕ} {R : Type*} [CommRing R] (a : ℕ → R)
    (X : Matrix (Fin d) (Fin d) R) (n : ℕ) :
    hornerMatEval a X n = ∑ k ∈ Finset.range (n + 1), a k • X ^ k := by
  change (hornerMatState a X n).2 = _
  rw [hornerMatState_eq_pow_sum]

/-! #### Algorithm 4: Padé Approximation with Sequential Summation -/

/-- Exact vanishing of Padé approximation residual coefficients up to degree `m + n`:
if `p(z) = ∑_{k=0}^m β_k z^k`, `q(z) = ∑_{k=0}^n γ_k z^k`, `β_k = 0` for `k > m`,
`γ_k = 0` for `k > n`, and `β_k = ∑_{j=0}^k γ_{k-j} d_j` for all `k ≤ m + n`, then
`(p - q * D).coeff k = 0` for all `k ≤ m + n`. -/
theorem pade_poly_sub_coeff_eq_zero (m n : ℕ) (β γ d : ℕ → ℂ)
    (hβ_zero : ∀ k, m < k → β k = 0)
    (hγ_zero : ∀ k, n < k → γ k = 0)
    (hsys : ∀ k ≤ m + n, β k = ∑ j ∈ Finset.range (k + 1), γ (k - j) * d j) :
    let p : ℂ[X] := ∑ k ∈ Finset.range (m + 1), Polynomial.C (β k) * Polynomial.X ^ k
    let q : ℂ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (γ k) * Polynomial.X ^ k
    let D : ℂ[X] := ∑ k ∈ Finset.range (m + n + 1), Polynomial.C (d k) * Polynomial.X ^ k
    ∀ k ≤ m + n, (p - q * D).coeff k = 0 := by
  intro p q D k hk
  have hp_coeff : ∀ i, p.coeff i = β i := fun i ↦ by
    change (Polynomial.lcoeff ℂ i) p = β i
    simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hi : i < m + 1
    · simp [hi]
    · simp [hi, hβ_zero i (by omega)]
  have hq_coeff : ∀ i, q.coeff i = γ i := fun i ↦ by
    change (Polynomial.lcoeff ℂ i) q = γ i
    simp only [q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hi : i < n + 1
    · simp [hi]
    · simp [hi, hγ_zero i (by omega)]
  have hD_coeff : ∀ j ≤ k, D.coeff j = d j := fun j hj ↦ by
    have hjm : j < m + n + 1 := by omega
    change (Polynomial.lcoeff ℂ j) D = d j
    simp only [D, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    simp [hjm]
  rw [Polynomial.coeff_sub, hp_coeff, mul_comm q D, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v ↦ D.coeff u * q.coeff v) k,
    hsys k hk, sub_eq_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hD_coeff j hjle, hq_coeff, mul_comm]

/-- Monic normalization (`γ 0 = 1`) form of `pade_poly_sub_coeff_eq_zero` matching repaired
Eq. (7.5) (`eq:pade-system`, `arXiv.tex:1268–1274`, where line 1271 writes `k = m + 1, ..., n`
instead of `k = m + 1, ..., m + n` for the `m + n + 1` equations at line 1274) and Algorithm 4
(`arXiv.tex:1278–1290`) with `b_{m+n,j} = seqSeriesCoeff a c (m + n) j`. -/
theorem pade_poly_sub_coeff_eq_zero_of_monic (m n : ℕ) (β γ a : ℕ → ℂ) (c : ℕ → ℕ → ℂ)
    (hγ0 : γ 0 = 1)
    (hβ_zero : ∀ k, m < k → β k = 0)
    (hγ_zero : ∀ k, n < k → γ k = 0)
    (hsys : ∀ k ≤ m + n,
      β k = seqSeriesCoeff a c (m + n) k +
        ∑ j ∈ Finset.range k, γ (k - j) * seqSeriesCoeff a c (m + n) j) :
    let d := seqSeriesCoeff a c (m + n)
    let p : ℂ[X] := ∑ k ∈ Finset.range (m + 1), Polynomial.C (β k) * Polynomial.X ^ k
    let q : ℂ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (γ k) * Polynomial.X ^ k
    let D : ℂ[X] := ∑ k ∈ Finset.range (m + n + 1), Polynomial.C (d k) * Polynomial.X ^ k
    ∀ k ≤ m + n, (p - q * D).coeff k = 0 := by
  refine pade_poly_sub_coeff_eq_zero m n β γ (seqSeriesCoeff a c (m + n)) hβ_zero hγ_zero ?_
  intro k hk
  rw [hsys k hk, Finset.sum_range_succ, Nat.sub_self, hγ0, one_mul, add_comm]

/-- Repaired matrix Padé remainder identity for Eq. (7.4) (`eq:pade`, `arXiv.tex:1258–1260`,
supplying the omitted `+ O(X^{m+n+1})` remainder): when `q(X)` is invertible and
`(p - q * D).coeff k = 0` for all `k ≤ m + n`, `p(X) q(X)⁻¹ - D(X)` equals the strictly
degree `> m + n` remainder multiplied on the right by `q(X)⁻¹`. -/
theorem pade_matrix_error_eq_remainder {d : ℕ} (m n : ℕ) (p q D : ℂ[X])
    (X : Matrix (Fin d) (Fin d) ℂ)
    (hvanish : ∀ k ≤ m + n, (p - q * D).coeff k = 0)
    (hq : IsUnit (Polynomial.aeval X q)) :
    Polynomial.aeval X p * (Polynomial.aeval X q)⁻¹ - Polynomial.aeval X D =
      (∑ k ∈ Finset.Ico (m + n + 1) ((p - q * D).natDegree + 1),
        (p - q * D).coeff k • X ^ k) * (Polynomial.aeval X q)⁻¹ := by
  have hQinv : Polynomial.aeval X q * (Polynomial.aeval X q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hq)
  have hrem_poly : p - q * D =
      ∑ k ∈ Finset.Ico (m + n + 1) ((p - q * D).natDegree + 1),
        Polynomial.C ((p - q * D).coeff k) * Polynomial.X ^ k := by
    have hasum :=
      Polynomial.as_sum_range' (p - q * D) ((p - q * D).natDegree + 1) (Nat.lt_succ_self _)
    by_cases hmn : m + n + 1 ≤ (p - q * D).natDegree + 1
    · conv_lhs => rw [hasum]
      rw [← Finset.sum_range_add_sum_Ico _ hmn]
      have hlow :
          ∑ k ∈ Finset.range (m + n + 1), Polynomial.monomial k ((p - q * D).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [hvanish k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Polynomial.monomial_zero_right]
      rw [hlow, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
    · have hlt : (p - q * D).natDegree < m + n + 1 := by omega
      have hzero : p - q * D = 0 := by
        rw [hasum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkle : k ≤ m + n := by
          have : k < (p - q * D).natDegree + 1 := Finset.mem_range.mp hk
          omega
        rw [hvanish k hkle, Polynomial.monomial_zero_right]
      rw [hzero]
      simp
  have hrem_mat : Polynomial.aeval X (p - q * D) =
      ∑ k ∈ Finset.Ico (m + n + 1) ((p - q * D).natDegree + 1),
        (p - q * D).coeff k • X ^ k := by
    conv_lhs => rw [hrem_poly]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [← hrem_mat, map_sub, mul_comm q D, map_mul, sub_mul, Matrix.mul_assoc, hQinv, Matrix.mul_one]

private lemma hornerMatEval_eq_aeval {d : ℕ} (f : ℕ → ℂ) (X : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    hornerMatEval f X N =
      Polynomial.aeval X (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Polynomial.X ^ k) := by
  rw [hornerMatEval_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- End-to-end Padé remainder identity for Algorithm 4 (`arXiv.tex:1278–1290`), repaired Eq. (7.4)
(`eq:pade`, `arXiv.tex:1258–1260`), and repaired Eq. (7.5) (`eq:pade-system`,
`arXiv.tex:1268–1274`), evaluating `P(X)`, `Q(X)`, and `D(X)` via Algorithm 5 (`hornerMatEval`,
`arXiv.tex:1292–1303`). -/
theorem pade_horner_error_eq_remainder {d : ℕ} (m n : ℕ) (β γ a : ℕ → ℂ) (c : ℕ → ℕ → ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) (hγ0 : γ 0 = 1) (hβ_zero : ∀ k, m < k → β k = 0)
    (hγ_zero : ∀ k, n < k → γ k = 0)
    (hsys : ∀ k ≤ m + n,
      β k = seqSeriesCoeff a c (m + n) k +
        ∑ j ∈ Finset.range k, γ (k - j) * seqSeriesCoeff a c (m + n) j)
    (hq : IsUnit (hornerMatEval γ X n)) :
    let dSeq := seqSeriesCoeff a c (m + n);
    let p : ℂ[X] := ∑ k ∈ Finset.range (m + 1), Polynomial.C (β k) * Polynomial.X ^ k;
    let q : ℂ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (γ k) * Polynomial.X ^ k;
    let D : ℂ[X] := ∑ k ∈ Finset.range (m + n + 1), Polynomial.C (dSeq k) * Polynomial.X ^ k;
    hornerMatEval β X m * (hornerMatEval γ X n)⁻¹ - hornerMatEval dSeq X (m + n) =
      (∑ k ∈ Finset.Ico (m + n + 1) ((p - q * D).natDegree + 1), (p - q * D).coeff k • X ^ k) *
        (hornerMatEval γ X n)⁻¹ := by
  intro dSeq p q D
  have hp : hornerMatEval β X m = Polynomial.aeval X p := hornerMatEval_eq_aeval β X m
  have hq_eq : hornerMatEval γ X n = Polynomial.aeval X q := hornerMatEval_eq_aeval γ X n
  have hD : hornerMatEval dSeq X (m + n) = Polynomial.aeval X D :=
    hornerMatEval_eq_aeval dSeq X (m + n)
  have hvanish : ∀ k ≤ m + n, (p - q * D).coeff k = 0 :=
    pade_poly_sub_coeff_eq_zero_of_monic m n β γ a c hγ0 hβ_zero hγ_zero hsys
  have hq' : IsUnit (Polynomial.aeval X q) := hq_eq ▸ hq
  rw [hp, hq_eq, hD]
  exact pade_matrix_error_eq_remainder m n p q D X hvanish hq'

end MatrixPowerSeries

/-! ### Section 8.4: Padé–Cesàro and Padé–Euler Binomial-Series Formulas -/

section PadeCesaroEuler

/-- Generalized real binomial coefficient (`arXiv.tex:1543`):
`binom(α, k) = α (α - 1) ⋯ (α - k + 1) / k!` for `α ∈ ℝ` and `k ∈ ℕ`. -/
noncomputable def binomCoeffReal (α : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (α - (i : ℝ))) / (k.factorial : ℝ)

theorem binomCoeffReal_def (α : ℝ) (k : ℕ) :
    binomCoeffReal α k = (∏ i ∈ Finset.range k, (α - (i : ℝ))) / (k.factorial : ℝ) := by rfl

@[simp]
theorem binomCoeffReal_zero (α : ℝ) : binomCoeffReal α 0 = 1 := by
  simp [binomCoeffReal]

@[simp]
theorem binomCoeffReal_one (α : ℝ) : binomCoeffReal α 1 = α := by
  simp [binomCoeffReal]

theorem binomCoeffReal_succ (α : ℝ) (k : ℕ) :
    binomCoeffReal α (k + 1) = binomCoeffReal α k * (α - (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  rw [binomCoeffReal_def, binomCoeffReal_def, Finset.prod_range_succ, Nat.factorial_succ,
    Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- For natural `n`, `binomCoeffReal (n : ℝ) k` agrees with the standard binomial coefficient
`n.choose k` (`arXiv.tex:1543`). -/
theorem binomCoeffReal_nat (n k : ℕ) : binomCoeffReal (n : ℝ) k = (n.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [binomCoeffReal_succ, ih]
    by_cases hk : k < n
    · have hsub : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := (Nat.cast_sub hk.le).symm
      have hchoose := congrArg (fun m : ℕ ↦ (m : ℝ)) (Nat.choose_succ_right_eq n k)
      simp only [Nat.cast_mul] at hchoose
      rw [hsub, ← hchoose, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
    · have hle : n ≤ k := Nat.le_of_not_lt hk
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hle), Nat.cast_zero]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · rw [Nat.choose_eq_zero_of_lt hlt]
        simp

/-- Scalar Cesàro sequential weights `c_{N,j} = (N + 1)⁻¹` (`arXiv.tex:1545–1548`). -/
noncomputable def cesaroSeriesWeight (N _ : ℕ) : ℂ :=
  ((N + 1 : ℂ))⁻¹

theorem cesaroSeriesWeight_def :
    cesaroSeriesWeight = fun (N _ : ℕ) ↦ ((N + 1 : ℂ))⁻¹ := by rfl

@[simp]
theorem cesaroSeriesWeight_apply (N k : ℕ) :
    cesaroSeriesWeight N k = ((N + 1 : ℂ))⁻¹ := by rfl

/-- Padé–Cesàro sequential power-series coefficients (`arXiv.tex:1545–1548`):
`b_{m+n,k} = a_k (m + n + 1 - k) / (m + n + 1)` (yielding
`B_{m+n,k} = binom(α, k) ((m + n + 1 - k) / (m + n + 1)) I` on `arXiv.tex:1547` when
`a_k = binom(α, k)`). -/
theorem padeCesaro_seqSeriesCoeff (a : ℕ → ℂ) (m n k : ℕ) :
    seqSeriesCoeff a cesaroSeriesWeight (m + n) k =
      a k * (((m + n + 1 - k : ℕ) : ℂ) / ((m + n + 1 : ℕ) : ℂ)) := by
  rw [seqSeriesCoeff_def]
  congr 1
  simp only [cesaroSeriesWeight_apply]
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]
  have hcast : ((m + n + 1 : ℕ) : ℂ) = ((m + n : ℕ) : ℂ) + 1 := Nat.cast_succ (m + n)
  rw [hcast]

/-- Complex-subtraction form of `padeCesaro_seqSeriesCoeff` for `k ≤ m + n`
(`arXiv.tex:1547`). -/
theorem padeCesaro_seqSeriesCoeff_of_le (a : ℕ → ℂ) (m n k : ℕ) (hk : k ≤ m + n) :
    seqSeriesCoeff a cesaroSeriesWeight (m + n) k =
      a k * ((((m + n + 1 : ℕ) : ℂ) - (k : ℂ)) / ((m + n + 1 : ℕ) : ℂ)) := by
  rw [padeCesaro_seqSeriesCoeff, Nat.cast_sub (Nat.le_succ_of_le hk)]

/-- Summation-by-parts identity for the scalar Cesàro weights (`arXiv.tex:1545–1548`):
`∑_{k=0}^n (cesaroSeriesWeight n k • I) S_k = Σ_{n+1}(A)`. -/
theorem sum_by_parts_cesaro_powerSeries {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (cesaroSeriesWeight n k • (1 : Matrix (Fin d) (Fin d) ℂ)) * partialSum A k =
      cesaroMean A (n + 1) := by
  rw [cesaroMean_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cesaroSeriesWeight_apply, smul_mul_assoc, one_mul]
  have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := Nat.cast_succ n
  rw [hcast]

/-- Power-series Padé–Cesàro identity (`arXiv.tex:1545–1548`):
`Σ_{m+n+1}(j ↦ a_j X^j) = ∑_{k=0}^{m+n} (a_k (m + n + 1 - k) / (m + n + 1)) X^k`. -/
theorem cesaroMean_powerSeries_eq {d : ℕ} (a : ℕ → ℂ) (X : Matrix (Fin d) (Fin d) ℂ) (m n : ℕ) :
    cesaroMean (fun j ↦ a j • X ^ j) (m + n + 1) =
      ∑ k ∈ Finset.range (m + n + 1),
        (a k * (((m + n + 1 - k : ℕ) : ℂ) / ((m + n + 1 : ℕ) : ℂ))) • X ^ k := by
  rw [← sum_by_parts_cesaro_powerSeries, sum_by_parts_scalar_powerSeries]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [padeCesaro_seqSeriesCoeff]

/-- Scalar Euler sequential weights (`arXiv.tex:1549–1552`):
`c_{N,j} = binom(N + 1, j + 1) ρ^{N - j} / (1 + ρ)^{N + 1}`. -/
noncomputable def scalarEulerWeight (ρ : ℝ) (N j : ℕ) : ℂ :=
  (((N + 1).choose (j + 1) : ℂ) * (ρ : ℂ) ^ (N - j)) / (1 + (ρ : ℂ)) ^ (N + 1)

theorem scalarEulerWeight_def (ρ : ℝ) :
    scalarEulerWeight ρ = fun N j ↦
      (((N + 1).choose (j + 1) : ℂ) * (ρ : ℂ) ^ (N - j)) / (1 + (ρ : ℂ)) ^ (N + 1) := by rfl

@[simp]
theorem scalarEulerWeight_apply (ρ : ℝ) (N j : ℕ) :
    scalarEulerWeight ρ N j =
      (((N + 1).choose (j + 1) : ℂ) * (ρ : ℂ) ^ (N - j)) / (1 + (ρ : ℂ)) ^ (N + 1) := by rfl

/-- Padé–Euler sequential power-series coefficients (`arXiv.tex:1549–1552`):
`b_{m+n,k} = a_k ∑_{j=k}^{m+n} binom(m + n + 1, j + 1) ρ^{m + n - j} / (1 + ρ)^{m + n + 1}`
(yielding `B_{m+n,k}` on `arXiv.tex:1551` when `a_k = binom(α, k)`). -/
theorem padeEuler_seqSeriesCoeff (a : ℕ → ℂ) (ρ : ℝ) (m n k : ℕ) :
    seqSeriesCoeff a (scalarEulerWeight ρ) (m + n) k =
      a k * ∑ j ∈ Finset.Icc k (m + n),
        ((m + n + 1).choose (j + 1) : ℂ) *
          ((ρ : ℂ) ^ (m + n - j) / (1 + (ρ : ℂ)) ^ (m + n + 1)) := by
  rw [seqSeriesCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scalarEulerWeight_apply, mul_div_assoc]

/-- Summation-by-parts identity for the scalar Euler weights (`arXiv.tex:1549–1552`): for `ρ > 0`,
`∑_{k=0}^n (scalarEulerWeight ρ n k • I) S_k = ∑_{k=0}^n ℰ_k^{ρ I}(A)`. -/
theorem sum_by_parts_scalarEuler_eq_partialSum_eulerTransform {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (scalarEulerWeight ρ n k • (1 : Matrix (Fin d) (Fin d) ℂ)) * partialSum A k =
      partialSum (eulerTransform ((ρ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) A) n := by
  let P : Matrix (Fin d) (Fin d) ℂ := (ρ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hP : P.PosDef := by
    have hdiag : P = Matrix.diagonal (fun _ : Fin d ↦ (ρ : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [P, h]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro _
    exact_mod_cast hρ
  have hne : (1 + (ρ : ℂ)) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + ρ := by linarith
    have hcast : (1 + (ρ : ℂ)) = ((1 + ρ : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_one]
    rw [hcast]
    exact_mod_cast hpos.ne'
  have h1P_inv : (1 + P)⁻¹ = (1 + (ρ : ℂ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    have h1P : 1 + P = (1 + (ρ : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      dsimp only [P]
      rw [add_smul, one_smul]
    rw [h1P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, one_mul]
  change ∑ k ∈ Finset.range (n + 1),
      (scalarEulerWeight ρ n k • (1 : Matrix (Fin d) (Fin d) ℂ)) * partialSum A k =
    partialSum (eulerTransform P A) n
  rw [partialSum_eulerTransform_eq hP A n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hPpow : P ^ (n - k) = ((ρ : ℂ) ^ (n - k)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    dsimp only [P]
    rw [smul_pow, one_pow]
  have hinvpow :
      (1 + P)⁻¹ ^ (n + 1) = ((1 + (ρ : ℂ))⁻¹ ^ (n + 1)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [h1P_inv, smul_pow, one_pow]
  have hlhs :
      (scalarEulerWeight ρ n k • (1 : Matrix (Fin d) (Fin d) ℂ)) * partialSum A k =
        scalarEulerWeight ρ n k • partialSum A k := by
    rw [Matrix.smul_mul, one_mul]
  have hrhs :
      ((n + 1).choose (k + 1) : ℂ) • (P ^ (n - k) * (1 + P)⁻¹ ^ (n + 1) * partialSum A k) =
        (((n + 1).choose (k + 1) : ℂ) * ((ρ : ℂ) ^ (n - k) * ((1 + (ρ : ℂ))⁻¹ ^ (n + 1)))) •
          partialSum A k := by
    rw [hPpow, hinvpow, Matrix.smul_mul, one_mul, smul_smul, Matrix.smul_mul, one_mul, smul_smul]
  rw [hlhs, hrhs, scalarEulerWeight_apply]
  congr 1
  rw [inv_pow, div_eq_mul_inv, mul_assoc]

/-- Power-series Padé–Euler identity (`arXiv.tex:1549–1552`): for `ρ > 0`,
`∑_{k=0}^{m+n} ℰ_k^{ρ I}(j ↦ a_j X^j) = ∑_{k=0}^{m+n} b_{m+n,k} X^k` with
`b_{m+n,k} = seqSeriesCoeff a (scalarEulerWeight ρ) (m + n) k`. -/
theorem partialSum_scalarEuler_powerSeries_eq {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (a : ℕ → ℂ) (X : Matrix (Fin d) (Fin d) ℂ) (m n : ℕ) :
    partialSum (eulerTransform ((ρ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
        (fun j ↦ a j • X ^ j)) (m + n) =
      ∑ k ∈ Finset.range (m + n + 1), seqSeriesCoeff a (scalarEulerWeight ρ) (m + n) k • X ^ k := by
  rw [← sum_by_parts_scalarEuler_eq_partialSum_eulerTransform hρ, sum_by_parts_scalar_powerSeries]

end PadeCesaroEuler

/-! ### Section 8.6: Finite Neumann and Hadamard Geometric Sum Identities -/

section FiniteMatrixIdentities

/-- Finite Neumann sum factorization (Eq. (8.10), `eq:neu`, `arXiv.tex:1646–1648`):
`(∑_{k=0}^{n-1} X^k)(I - X) = I - X^n`. -/
theorem fin_neumann_sum_mul {d : ℕ} {R : Type*} [Ring R] (X : Matrix (Fin d) (Fin d) R)
    (n : ℕ) :
    (∑ k ∈ Finset.range n, X ^ k) * (1 - X) = 1 - X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ, mul_sub, mul_one]
    abel

/-- Finite Neumann sum formula (Eq. (8.10), `eq:neu`, `arXiv.tex:1646–1648`):
`∑_{k=0}^{n-1} X^k = (I - X^n)(I - X)^{-1}` whenever `I - X` is invertible. -/
theorem fin_neumann_sum {d : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin d) (Fin d) R)
    (hX : IsUnit (1 - X)) (n : ℕ) :
    ∑ k ∈ Finset.range n, X ^ k = (1 - X ^ n) * (1 - X)⁻¹ := by
  have hinv : (1 - X) * (1 - X)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX)
  calc
    ∑ k ∈ Finset.range n, X ^ k
        = (∑ k ∈ Finset.range n, X ^ k) * ((1 - X) * (1 - X)⁻¹) := by rw [hinv, Matrix.mul_one]
    _ = ((∑ k ∈ Finset.range n, X ^ k) * (1 - X)) * (1 - X)⁻¹ := by rw [Matrix.mul_assoc]
    _ = (1 - X ^ n) * (1 - X)⁻¹ := by rw [fin_neumann_sum_mul]

/-- Entrywise `k`-th Hadamard power `X^{\circ k}` (with `X^{\circ 0} = 𝟙`). -/
def hadamardPow {m n R : Type*} [Mul R] [One R] (X : Matrix m n R) : ℕ → Matrix m n R
  | 0 => Matrix.of fun _ _ ↦ 1
  | k + 1 => hadamardPow X k ⊙ X

@[simp]
theorem hadamardPow_zero {m n R : Type*} [Mul R] [One R] (X : Matrix m n R) :
    hadamardPow X 0 = Matrix.of fun _ _ ↦ (1 : R) := by rfl

@[simp]
theorem hadamardPow_succ {m n R : Type*} [Mul R] [One R] (X : Matrix m n R) (k : ℕ) :
    hadamardPow X (k + 1) = hadamardPow X k ⊙ X := by rfl

@[simp]
theorem hadamardPow_apply {m n R : Type*} [Monoid R] (X : Matrix m n R) (k : ℕ) (i : m)
    (j : n) :
    hadamardPow X k i j = X i j ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, pow_succ]

/-- Unconditional entrywise Hadamard geometric sum identity (clearing denominators). -/
theorem fin_hadamard_geom_sum_entrywise {m n R : Type*} [Ring R] (X : Matrix m n R)
    (k : ℕ) (i : m) (j : n) :
    (∑ r ∈ Finset.range k, hadamardPow X r) i j * (1 - X i j) = 1 - X i j ^ k := by
  rw [Matrix.sum_apply]
  simp_rw [hadamardPow_apply]
  rw [← neg_neg (1 - X i j), neg_sub, mul_neg, geom_sum_mul, neg_sub]

/-- Entrywise finite Hadamard geometric sum formula (Eq. (8.11), `eq:had`, `arXiv.tex:1650–1658`):
`(∑_{k=0}^{n-1} X^{\circ k})_{ij} = (1 - x_{ij}^n) / (1 - x_{ij})` whenever `x_{ij} ≠ 1`. -/
theorem fin_hadamard_geom_sum {m n K : Type*} [Field K] (X : Matrix m n K) (k : ℕ)
    {i : m} {j : n} (hij : X i j ≠ 1) :
    (∑ r ∈ Finset.range k, hadamardPow X r) i j = (1 - X i j ^ k) / (1 - X i j) := by
  rw [Matrix.sum_apply]
  simp_rw [hadamardPow_apply]
  rw [geom_sum_eq hij, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Matrix form of the finite Hadamard geometric sum formula (Eq. (8.11), `eq:had`,
`arXiv.tex:1650–1658`). -/
theorem fin_hadamard_geom_sum_eq {m n K : Type*} [Field K] (X : Matrix m n K) (k : ℕ)
    (hX : ∀ i j, X i j ≠ 1) :
    ∑ r ∈ Finset.range k, hadamardPow X r =
      Matrix.of fun i j ↦ (1 - X i j ^ k) / (1 - X i j) := by
  ext i j
  exact fin_hadamard_geom_sum X k (hX i j)

end FiniteMatrixIdentities

end Papers.arxiv_2405_19713

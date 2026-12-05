module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See Papers/arxiv-2401.14138/README.md. -/

public import Mathlib.NumberTheory.Harmonic.Int
public import TauCeti.NumberTheory.LcmUpto
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-! # Core Definitions and Algebraic Polynomial Identities
Core definitions and algebraic, coefficient, and degree identities for `truncLogPoly`,
`truncLogDerivPoly`, `intTruncLogPoly`, `reducedCoeff`, `reducedIntPoly`, `P`, `Y`, `X`, `E_m`. -/
public section
namespace Papers.arxiv_2401_14138
open Finset
open Polynomial hiding X
private theorem natDegree_add_sum_Icc_le {R : Type*} [Semiring R] (c : R) (a : ℕ → R) (n : ℕ) :
    (C c + ∑ k ∈ Icc 1 n, C (a k) * Polynomial.X ^ k).natDegree ≤ n := (natDegree_add_le _ _).trans
  (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun _ hk ↦
    (natDegree_C_mul_X_pow_le _ _).trans (mem_Icc.mp hk).2))
/-! ### Truncated logarithmic polynomials and their derivatives -/
/-- The `n`-th truncated logarithmic polynomial `F_n(x) = 1 + ∑_{k=1}^n x^k / k` over `ℚ`. -/
noncomputable def truncLogPoly (n : ℕ) : ℚ[X] :=
  1 + ∑ k ∈ Finset.Icc 1 n, C ((1 : ℚ) / k) * Polynomial.X ^ k
theorem truncLogPoly_def (n : ℕ) : truncLogPoly n =
    1 + ∑ k ∈ Finset.Icc 1 n, C ((1 : ℚ) / k) * Polynomial.X ^ k := by unfold truncLogPoly; rfl
@[simp] theorem truncLogPoly_zero : truncLogPoly 0 = 1 := by simp [truncLogPoly_def]
/-- Recurrence relation for `truncLogPoly (n + 1)`. -/
theorem truncLogPoly_succ (n : ℕ) : truncLogPoly (n + 1) =
    truncLogPoly n + C ((1 : ℚ) / ((n + 1 : ℕ) : ℚ)) * Polynomial.X ^ (n + 1) := by
  rw [truncLogPoly_def, truncLogPoly_def, show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
    ext k; simp; omega, sum_insert (by simp)]; ring
/-- The `k`-th coefficient of `truncLogPoly n`. -/
theorem coeff_truncLogPoly (n k : ℕ) : (truncLogPoly n).coeff k =
    if k = 0 then 1 else if k ≤ n then (1 : ℚ) / k else 0 := by
  simp only [truncLogPoly_def, coeff_add, coeff_one, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases eq_or_ne k 0 with rfl | hk <;> [simp; split_ifs <;> simp_all]
@[simp] theorem coeff_truncLogPoly_zero (n : ℕ) :
    (truncLogPoly n).coeff 0 = 1 := by simp [coeff_truncLogPoly]
@[simp] theorem truncLogPoly_ne_zero (n : ℕ) : truncLogPoly n ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h; simp at hc
/-- The degree of `truncLogPoly n` is `n` for every `n : ℕ`. -/
@[simp] theorem natDegree_truncLogPoly (n : ℕ) : (truncLogPoly n).natDegree = n := by
  rcases eq_or_ne n 0 with rfl | hn <;> [simp; exact natDegree_eq_of_le_of_coeff_ne_zero
    (by simpa [truncLogPoly_def] using natDegree_add_sum_Icc_le (1 : ℚ) (fun k ↦ (1 : ℚ) / k) n)
    (by simp [coeff_truncLogPoly, hn])]
/-- For `1 ≤ n`, the leading coefficient of `truncLogPoly n` is `1 / n`. -/
theorem leadingCoeff_truncLogPoly {n : ℕ} (hn : 1 ≤ n) :
    (truncLogPoly n).leadingCoeff = (1 : ℚ) / n := by
  rw [leadingCoeff, natDegree_truncLogPoly, coeff_truncLogPoly]; simp [show n ≠ 0 by omega]
/-- The formal derivative of `truncLogPoly n` is `∑ k ∈ Finset.range n, X ^ k`. -/
theorem derivative_truncLogPoly (n : ℕ) :
    (truncLogPoly n).derivative = ∑ k ∈ Finset.range n, Polynomial.X ^ k := by
  induction n with
  | zero => simp
  | succ n ih => rw [truncLogPoly_succ, derivative_add, ih, derivative_C_mul_X_pow, Nat.cast_add,
      Nat.cast_one, one_div_mul_cancel (by positivity), C_1, one_mul, sum_range_succ]; simp
/-- The geometric-sum polynomial `1 + x + ⋯ + x^(n-1)` in `ℤ[X]`. -/
noncomputable def truncLogDerivPoly (n : ℕ) : ℤ[X] := ∑ k ∈ Finset.range n, Polynomial.X ^ k
theorem truncLogDerivPoly_def (n : ℕ) : truncLogDerivPoly n =
    ∑ k ∈ Finset.range n, Polynomial.X ^ k := by unfold truncLogDerivPoly; rfl
@[simp] theorem truncLogDerivPoly_zero : truncLogDerivPoly 0 = 0 := by simp [truncLogDerivPoly_def]
@[simp] theorem truncLogDerivPoly_one : truncLogDerivPoly 1 = 1 := by simp [truncLogDerivPoly_def]
/-- Recurrence relation for `truncLogDerivPoly (n + 1)`. -/
theorem truncLogDerivPoly_succ (n : ℕ) :
    truncLogDerivPoly (n + 1) = truncLogDerivPoly n + Polynomial.X ^ n := by
  simp [truncLogDerivPoly_def, sum_range_succ]
/-- The `k`-th coefficient of `truncLogDerivPoly n`. -/
theorem coeff_truncLogDerivPoly (n k : ℕ) :
    (truncLogDerivPoly n).coeff k = if k < n then 1 else 0 := by
  simp [truncLogDerivPoly_def, coeff_X_pow]
/-- Mapping `truncLogDerivPoly n` along any ring homomorphism yields `∑ k ∈ range n, X ^ k`. -/
theorem map_truncLogDerivPoly {R : Type*} [Ring R] (φ : ℤ →+* R) (n : ℕ) :
    (truncLogDerivPoly n).map φ = ∑ k ∈ Finset.range n, Polynomial.X ^ k := by
  simp [truncLogDerivPoly_def, Polynomial.map_sum]
/-- Base change of `truncLogDerivPoly n` to `ℚ` equals `(truncLogPoly n).derivative`. -/
theorem map_truncLogDerivPoly_rat (n : ℕ) :
    (truncLogDerivPoly n).map (Int.castRingHom ℚ) = (truncLogPoly n).derivative := by
  rw [map_truncLogDerivPoly, derivative_truncLogPoly]
/-- The degree of `truncLogDerivPoly n` is `n - 1`. -/
@[simp] theorem natDegree_truncLogDerivPoly (n : ℕ) : (truncLogDerivPoly n).natDegree = n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn <;> [simp; exact natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (natDegree_X_pow _).le.trans (Nat.le_sub_one_of_lt (mem_range.mp hk)))
    (by simp [coeff_truncLogDerivPoly, show n - 1 < n by omega])]
/-- For `1 ≤ n`, `truncLogDerivPoly n` is monic. -/
theorem monic_truncLogDerivPoly {n : ℕ} (hn : 1 ≤ n) : (truncLogDerivPoly n).Monic := by
  simpa [truncLogDerivPoly_def] using monic_geom_sum_X (R := ℤ) (by omega)
/-- For `1 ≤ n`, `truncLogDerivPoly n` is nonzero. -/
theorem truncLogDerivPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : truncLogDerivPoly n ≠ 0 :=
  (monic_truncLogDerivPoly hn).ne_zero
/-- The telescoping identity `(X - 1) * truncLogDerivPoly n = X ^ n - 1` in `ℤ[X]`. -/
theorem X_sub_one_mul_truncLogDerivPoly (n : ℕ) :
    (Polynomial.X - 1) * truncLogDerivPoly n = Polynomial.X ^ n - 1 := by
  rw [truncLogDerivPoly_def, mul_comm, geom_sum_mul]

/-! ### Cleared-denominator integral polynomial and its reduced form -/
/-- The cleared-denominator integral polynomial `\widetilde{F}_n(x) = L_n F_n(x) ∈ ℤ[X]`. -/
noncomputable def intTruncLogPoly (n : ℕ) : ℤ[X] := C (Nat.lcmUpto n : ℤ) +
  ∑ k ∈ Finset.Icc 1 n, C ((Nat.lcmUpto n / k : ℕ) : ℤ) * Polynomial.X ^ k
theorem intTruncLogPoly_def (n : ℕ) : intTruncLogPoly n = C (Nat.lcmUpto n : ℤ) +
    ∑ k ∈ Finset.Icc 1 n, C ((Nat.lcmUpto n / k : ℕ) : ℤ) * Polynomial.X ^ k := by
  unfold intTruncLogPoly; rfl
@[simp] theorem intTruncLogPoly_zero : intTruncLogPoly 0 = 1 := by simp [intTruncLogPoly_def]
/-- The `k`-th coefficient of `intTruncLogPoly n`. -/
theorem coeff_intTruncLogPoly (n k : ℕ) : (intTruncLogPoly n).coeff k =
    if k = 0 then (Nat.lcmUpto n : ℤ)
    else if k ≤ n then ((Nat.lcmUpto n / k : ℕ) : ℤ) else 0 := by
  simp only [intTruncLogPoly_def, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases eq_or_ne k 0 with rfl | hk <;> [simp; split_ifs <;> simp_all]
@[simp] theorem coeff_intTruncLogPoly_zero (n : ℕ) :
    (intTruncLogPoly n).coeff 0 = (Nat.lcmUpto n : ℤ) := by simp [coeff_intTruncLogPoly]
/-- Base change of `intTruncLogPoly n` to `ℚ` equals `C (Nat.lcmUpto n : ℚ) * truncLogPoly n`. -/
theorem map_intTruncLogPoly_rat (n : ℕ) :
    (intTruncLogPoly n).map (Int.castRingHom ℚ) = C (Nat.lcmUpto n : ℚ) * truncLogPoly n := by
  rw [intTruncLogPoly_def, truncLogPoly_def, Polynomial.map_add, Polynomial.map_sum,
    Polynomial.map_C, mul_add, mul_one, mul_sum]
  refine congrArg₂ (· + ·) (by simp) (sum_congr rfl fun k hk ↦ ?_)
  obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X, ← mul_assoc, ← C_mul,
    Int.coe_castRingHom, Int.cast_natCast,
    Nat.cast_div (Nat.dvd_lcmUpto hk1 hkn) (Nat.cast_ne_zero.mpr (by omega)), mul_one_div]
@[simp] theorem intTruncLogPoly_ne_zero (n : ℕ) : intTruncLogPoly n ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h; simp [Nat.lcmUpto_ne_zero n] at hc
/-- The degree of `intTruncLogPoly n` is `n` for every `n : ℕ`. -/
@[simp] theorem natDegree_intTruncLogPoly (n : ℕ) : (intTruncLogPoly n).natDegree = n := by
  rcases eq_or_ne n 0 with rfl | hn <;> [simp; exact natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_add_sum_Icc_le (Nat.lcmUpto n : ℤ) (fun k ↦ ((Nat.lcmUpto n / k : ℕ) : ℤ)) n)
    (by rw [coeff_intTruncLogPoly]; simp only [hn, ↓reduceIte, le_rfl]
        exact Int.natCast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos n)
          (Nat.dvd_lcmUpto (Nat.pos_of_ne_zero hn) le_rfl)) (Nat.pos_of_ne_zero hn)).ne')]
/-- For `1 ≤ n`, the leading coefficient of `intTruncLogPoly n` is `Nat.lcmUpto n / n`. -/
theorem leadingCoeff_intTruncLogPoly {n : ℕ} (hn : 1 ≤ n) :
    (intTruncLogPoly n).leadingCoeff = ((Nat.lcmUpto n / n : ℕ) : ℤ) := by
  rw [leadingCoeff, natDegree_intTruncLogPoly, coeff_intTruncLogPoly]; simp [show n ≠ 0 by omega]
/-- The `k`-th coefficient `a_k` of the reduced integral polynomial. -/
@[expose] def reducedCoeff (n k : ℕ) : ℤ := if k = 0 then
  (Nat.lcmUpto n : ℤ) + ((Nat.lcmUpto n / n : ℕ) : ℤ) - ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ)
else ((Nat.lcmUpto n / k : ℕ) : ℤ) - ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ)
theorem reducedCoeff_zero (n : ℕ) : reducedCoeff n 0 = (Nat.lcmUpto n : ℤ) +
    ((Nat.lcmUpto n / n : ℕ) : ℤ) - ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ) := rfl
/-- Explicit formula for `reducedCoeff n k` when `k ≠ 0`. -/
theorem reducedCoeff_of_ne_zero {n k : ℕ} (hk : k ≠ 0) : reducedCoeff n k =
    ((Nat.lcmUpto n / k : ℕ) : ℤ) - ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ) := by
  simp [reducedCoeff, hk]
/-- Rational expansion of `reducedCoeff n k` for `2 ≤ n` and `k < n - 1`. -/
theorem reducedCoeff_coe_rat {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1) : (reducedCoeff n k : ℚ) =
    if k = 0 then (Nat.lcmUpto n : ℚ) + (Nat.lcmUpto n : ℚ) / n - (Nat.lcmUpto n : ℚ) / (n - 1)
    else (Nat.lcmUpto n : ℚ) / k - (Nat.lcmUpto n : ℚ) / (n - 1) := by
  have hd : ∀ m, 1 ≤ m → m ≤ n → ((Nat.lcmUpto n / m : ℕ) : ℚ) = (Nat.lcmUpto n : ℚ) / m :=
    fun m h1 h2 ↦ Nat.cast_div (Nat.dvd_lcmUpto h1 h2) (Nat.cast_ne_zero.mpr (by omega))
  have hs : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by simp [show 1 ≤ n by omega]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [reducedCoeff_zero, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      hd n (by omega) le_rfl, hd (n - 1) (by omega) (by omega), hs, ↓reduceIte]
  · simp only [reducedCoeff_of_ne_zero hk0, hk0, ↓reduceIte, Int.cast_sub, Int.cast_natCast,
      hd k (by omega) (by omega), hd (n - 1) (by omega) (by omega), hs]
/-- The reduced integral polynomial `∑_{k=0}^{n-2} a_k x^k ∈ ℤ[X]`. -/
noncomputable def reducedIntPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n - 1), C (reducedCoeff n k) * Polynomial.X ^ k
theorem reducedIntPoly_def (n : ℕ) : reducedIntPoly n =
    ∑ k ∈ Finset.range (n - 1), C (reducedCoeff n k) * Polynomial.X ^ k := by
  unfold reducedIntPoly; rfl
/-- The `k`-th coefficient of `reducedIntPoly n`. -/
theorem coeff_reducedIntPoly (n k : ℕ) :
    (reducedIntPoly n).coeff k = if k < n - 1 then reducedCoeff n k else 0 := by
  simp [reducedIntPoly_def]
/-- The degree of `reducedIntPoly n` is at most `n - 2`. -/
theorem natDegree_reducedIntPoly_le (n : ℕ) : (reducedIntPoly n).natDegree ≤ n - 2 :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk ↦
    (natDegree_C_mul_X_pow_le _ _).trans (by rw [mem_range] at hk; omega)
/-- For `2 ≤ n`, the degree of `reducedIntPoly n` is `n - 2`. -/
theorem natDegree_reducedIntPoly {n : ℕ} (hn : 2 ≤ n) : (reducedIntPoly n).natDegree = n - 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp [reducedIntPoly_def, reducedCoeff_zero, Nat.lcmUpto_two]
  · refine le_antisymm (natDegree_reducedIntPoly_le n) (le_natDegree_of_ne_zero ?_)
    rw [coeff_reducedIntPoly, ite_eq_left (by omega), reducedCoeff_of_ne_zero (n := n) (by omega)]
    have hm1 := Nat.mul_div_cancel' (Nat.dvd_lcmUpto (m := n - 2) (n := n) (by omega) (by omega))
    have hm2 := Nat.mul_div_cancel' (Nat.dvd_lcmUpto (m := n - 1) (n := n) (by omega) (by omega))
    have hq : 0 < Nat.lcmUpto n / (n - 1) := Nat.div_pos
      (Nat.le_of_dvd (Nat.lcmUpto_pos n) (Nat.dvd_lcmUpto (by omega) (by omega))) (by omega)
    by_contra h0
    have h1 := Nat.mul_le_mul_left (n - 2)
      (by omega : Nat.lcmUpto n / (n - 2) ≤ Nat.lcmUpto n / (n - 1))
    have h2 := Nat.mul_lt_mul_of_pos_right (show n - 2 < n - 1 by omega) hq; omega
/-- Exact `ℤ[X]` identity relating `intTruncLogPoly n` and `reducedIntPoly n`. -/
theorem intTruncLogPoly_sub_reducedIntPoly {n : ℕ} (hn : 2 ≤ n) :
    intTruncLogPoly n - reducedIntPoly n =
      (C ((Nat.lcmUpto n / n : ℕ) : ℤ) * (Polynomial.X - 1) +
        C ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ)) * truncLogDerivPoly n := by
  ext k
  rw [coeff_sub, coeff_intTruncLogPoly, coeff_reducedIntPoly, add_mul, mul_assoc,
    X_sub_one_mul_truncLogDerivPoly, coeff_add, coeff_C_mul, coeff_C_mul, coeff_sub, coeff_X_pow,
    coeff_one, coeff_truncLogDerivPoly]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [reducedCoeff_zero, show 0 < n - 1 by omega, show 0 < n by omega, show 0 ≠ n by omega]
    ring
  · rcases lt_trichotomy k (n - 1) with hk | rfl | hk
    · simp [hk0, hk, show k ≤ n by omega, show k < n by omega, show k ≠ n by omega,
        reducedCoeff_of_ne_zero]
    · simp [hk0, show n - 1 ≤ n by omega, show n - 1 < n by omega, show n - 1 ≠ n by omega]
    · by_cases hkn : k = n
      · rw [hkn]; simp [show ¬(n < n - 1) by omega, show n ≠ 0 by omega]
      · simp [hk0, hk.not_gt, hkn, show ¬(k < n) by omega, show ¬(k ≤ n) by omega]
/-- On roots of `truncLogDerivPoly n`, `intTruncLogPoly n` equals `reducedIntPoly n`. -/
theorem aeval_intTruncLogPoly_eq_reducedIntPoly {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    {θ : R} (hθ : aeval θ (truncLogDerivPoly n) = 0) :
    aeval θ (intTruncLogPoly n) = aeval θ (reducedIntPoly n) := by
  have h := congrArg (aeval θ) (intTruncLogPoly_sub_reducedIntPoly hn)
  simp only [map_sub, map_mul, hθ, mul_zero] at h; exact sub_eq_zero.mp h
/-! ### The integral resultant `P` and Section 4 invariants -/
/-- The integral resultant `\mathcal{P}_n = Res(\widetilde{F}_n, F_n') ∈ ℤ`. -/
noncomputable def P (n : ℕ) : ℤ :=
  (intTruncLogPoly n).resultant (truncLogDerivPoly n) n (n - 1)
theorem P_def (n : ℕ) : P n =
    (intTruncLogPoly n).resultant (truncLogDerivPoly n) n (n - 1) := by unfold P; rfl
@[simp] theorem P_zero : P 0 = 1 := by simp [P_def]
@[simp] theorem P_one : P 1 = 1 := by simp [P_def]
/-- The `m`-th harmonic number `Y(m) = harmonic m = ∑_{k=1}^m 1 / k ∈ ℚ`. -/
abbrev Y : ℕ → ℚ := harmonic
theorem Y_def (m : ℕ) : Y m = harmonic m := rfl
theorem Y_zero : Y 0 = 0 := harmonic_zero
theorem Y_one : Y 1 = 1 := by simp [harmonic]
/-- For `1 ≤ m`, `Y m` is strictly positive. -/
theorem Y_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Y m := harmonic_pos (by omega)
/-- The Section 4 resultant `X(m) ∈ ℚ`. -/
noncomputable def X (m : ℕ) : ℚ := ((truncLogDerivPoly m).map (Int.castRingHom ℚ)).resultant
  (C ((1 : ℚ) / m) + ∑ j ∈ Finset.Ico 1 m, C ((1 : ℚ) / j) * Polynomial.X ^ j)
theorem X_def (m : ℕ) :
    X m = ((truncLogDerivPoly m).map (Int.castRingHom ℚ)).resultant
      (C ((1 : ℚ) / m) + ∑ j ∈ Finset.Ico 1 m, C ((1 : ℚ) / j) * Polynomial.X ^ j) := by
  unfold X; rfl
@[simp] theorem X_zero : X 0 = 1 := by simp [X_def]
@[simp] theorem X_one : X 1 = 1 := by simp [X_def]
/-- The finite set `E_m` of exceptional primes `ℓ` with `m * ℓ ≡ 1 (mod 4)`. -/
noncomputable def exceptionalPrimes (m : ℕ) : Finset ℕ :=
  ((X m).num.natAbs.primeFactors ∪ (harmonic m).num.natAbs.primeFactors).filter
    (fun ℓ ↦ (m * ℓ) % 4 = 1)
theorem exceptionalPrimes_def (m : ℕ) : exceptionalPrimes m =
    ((X m).num.natAbs.primeFactors ∪ (harmonic m).num.natAbs.primeFactors).filter
      (fun ℓ ↦ (m * ℓ) % 4 = 1) := by unfold exceptionalPrimes; rfl

end Papers.arxiv_2401_14138

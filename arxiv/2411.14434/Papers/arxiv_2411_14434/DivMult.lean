module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Burge, Michel Barbeau, Joaquin
   Garcia-Alfaro, "Quantum CORDIC -- Arcsine on a Budget", arXiv:2411.14434,
   https://arxiv.org/abs/2411.14434. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversible `Div` and `Mult` Algorithms (Appendix A)

Formalizes Appendix A (`main.tex:625-724`, `arXiv:2411.14434`) of Burge, Barbeau, and
Garcia-Alfaro, *"Quantum CORDIC -- Arcsine on a Budget"*: the reversible division algorithm
`Div` (Algorithm 3), its exact shear inverse `Mult` (Algorithm 2), Lemma 1
(`\label{lem:divValues}`, `main.tex:630-637`), the geometric-sum remark (`main.tex:675-680`),
the Appendix A convergence theorem (`main.tex:682-689`), and the corresponding exponential
accuracy theorem for `Mult`.

## Main definitions

* `Papers.arxiv_2411_14434.fib1`: 1-indexed Fibonacci sequence `F[i] = Nat.fib (i + 1)`
  (`F[0] = 1`, `F[1] = 1`, `F[2] = 2`, ...).
* `Papers.arxiv_2411_14434.divRatio`: alternating dyadic ratio `r = -2^{-m}`.
* `Papers.arxiv_2411_14434.divStep`, `divLoop`, `divAlg`: Algorithm 3 (`Div`) in exact
  real arithmetic.
* `Papers.arxiv_2411_14434.multStep`, `multLoop`, `multAlg`: Algorithm 2 (`Mult`), the
  exact reversible inverse of `Div`.

## Main results

* `Papers.arxiv_2411_14434.multAlg_divAlg`, `divAlg_multAlg`: exact reversibility of
  `Mult` and `Div`.
* `Papers.arxiv_2411_14434.divLoop_even_eq`: Lemma 1.
* `Papers.arxiv_2411_14434.geom_sum_divRatio`, `geom_sum_divRatio_even`,
  `appendix_remark_odd_counterexample`: exact geometric sum for `r = -2^{-m}` and witness
  for the odd-`J` discrepancy in the Appendix Remark (`main.tex:675-680`).
* `Papers.arxiv_2411_14434.goldenRatio_pow_lt_fib1`, `fib1_one_eq_goldenRatio_pow_zero`:
  `φ ^ (k - 1) < F[k]` for `k ≥ 2` and the `k = 1` equality case (`main.tex:709`).
* `Papers.arxiv_2411_14434.appendix_theorem_minus_sign_counterexample`,
  `appendix_proof_line722_counterexample`: compiling witnesses for the `1 - 2^{-m}` sign
  typo (`main.tex:685`) and the `F[J]` intermediate inequality (`main.tex:722`).
* `Papers.arxiv_2411_14434.divAlg_correct`: repaired Appendix A Theorem proving
  `|in - z / (1 + 2^{-m})| ≤ 2^{-m φ^{J-1}}` (and `< 2^{-m φ^J + 1}`) and
  `|aux| ≤ 2^{-m φ^{J-1} + 2}` (in fact `≤ |z| · 2^{-m F[J]}`) for `|z| ≤ 2`, `m ≥ 1`,
  and even `J ≥ 2`.
* `Papers.arxiv_2411_14434.multAlg_correct`: exponential accuracy of the inverse
  algorithm `Mult` multiplying by `1 + 2^{-m}`.
-/

public section

namespace Papers.arxiv_2411_14434

open Finset

/-! ### 1-indexed Fibonacci sequence and golden-ratio bounds -/

/-- The 1-indexed Fibonacci sequence `F[i] = Nat.fib (i + 1)` used in Appendix A
(`F[0] = 1`, `F[1] = 1`, `F[2] = 2`, `F[3] = 3`, ...), matching the base case `i = 0` of
Lemma 1 (`main.tex:640`). -/
def fib1 (i : ℕ) : ℕ :=
  Nat.fib (i + 1)

@[simp]
theorem fib1_zero : fib1 0 = 1 := by
  simp [fib1]

@[simp]
theorem fib1_one : fib1 1 = 1 := by
  simp [fib1]

@[simp]
theorem fib1_two : fib1 2 = 2 := by
  norm_num [fib1]

@[simp]
theorem fib1_three : fib1 3 = 3 := by
  norm_num [fib1]

theorem fib1_add_two (i : ℕ) : fib1 (i + 2) = fib1 i + fib1 (i + 1) := by
  simp [fib1, Nat.fib_add_two]

theorem fib1_pos (i : ℕ) : 0 < fib1 i := by
  unfold fib1
  exact Nat.fib_pos.mpr (Nat.succ_pos i)

theorem fib1_le_fib1_succ (i : ℕ) : fib1 i ≤ fib1 (i + 1) := by
  unfold fib1
  exact Nat.fib_mono (Nat.le_succ _)

theorem fib1_mono {i j : ℕ} (h : i ≤ j) : fib1 i ≤ fib1 j := by
  unfold fib1
  exact Nat.fib_mono (Nat.add_le_add_right h 1)

theorem self_le_fib1 {i : ℕ} (hi : 1 ≤ i) : i ≤ fib1 i := by
  induction i using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp
    | 2 => simp
    | n + 3 =>
      have h1 : n + 1 ≤ fib1 (n + 1) := ih (n + 1) (by omega) (by omega)
      have h2 : n + 2 ≤ fib1 (n + 2) := ih (n + 2) (by omega) (by omega)
      have hstep : fib1 (n + 3) = fib1 (n + 1) + fib1 (n + 2) := fib1_add_two (n + 1)
      omega

/-- At `k = 1`, `φ^(1 - 1) = 1 = F[1]`, showing that the strict inequality `φ^(k - 1) < F[k]`
stated for positive `k` at `main.tex:709` becomes equality at `k = 1`. -/
theorem fib1_one_eq_goldenRatio_pow_zero :
    (Real.goldenRatio : ℝ) ^ (1 - 1 : ℕ) = (fib1 1 : ℝ) := by
  simp

/-- Sharp golden-ratio lower bound on `fib1`: `φ ^ (k - 1) < F[k]` for every `k ≥ 2`
(`main.tex:709`). -/
theorem goldenRatio_pow_lt_fib1 {k : ℕ} (hk : 2 ≤ k) :
    Real.goldenRatio ^ (k - 1) < (fib1 k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simpa using Real.goldenRatio_lt_two
    | 1 =>
      have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
      have hlt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
      simp only [Nat.reduceAdd, Nat.reduceSub, fib1_three, Nat.cast_ofNat]
      linarith
    | r + 2 =>
      have h1 : Real.goldenRatio ^ (r + 1) < (fib1 (r + 2) : ℝ) := by
        simpa using ih r (by omega)
      have h2 : Real.goldenRatio ^ (r + 2) < (fib1 (r + 3) : ℝ) := by
        simpa using ih (r + 1) (by omega)
      have hpow : Real.goldenRatio ^ (r + 3) =
          Real.goldenRatio ^ (r + 1) + Real.goldenRatio ^ (r + 2) := by
        calc
          Real.goldenRatio ^ (r + 3)
              = Real.goldenRatio ^ (r + 1) * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ (r + 1) * (Real.goldenRatio + 1) := by
              rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ (r + 1) + Real.goldenRatio ^ (r + 2) := by ring
      have hfib : (fib1 (r + 4) : ℝ) = (fib1 (r + 2) : ℝ) + (fib1 (r + 3) : ℝ) := by
        exact_mod_cast fib1_add_two (r + 2)
      simp only [show r + 2 + 2 - 1 = r + 3 by omega, show r + 2 + 2 = r + 4 by omega]
      linarith

/-- Non-strict golden-ratio lower bound `φ ^ (k - 1) ≤ F[k]` for every positive `k ≥ 1`. -/
theorem goldenRatio_pow_le_fib1 {k : ℕ} (hk : 1 ≤ k) :
    Real.goldenRatio ^ (k - 1) ≤ (fib1 k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · exact (goldenRatio_pow_lt_fib1 hlt).le

/-! ### Alternating ratio `r = -2^{-m}` and geometric sum remark -/

/-- The alternating dyadic ratio `r = -2^{-m}` appearing in Appendix A (`main.tex:636`). -/
noncomputable def divRatio (m : ℕ) : ℝ :=
  -((2 : ℝ) ^ m)⁻¹

theorem divRatio_abs (m : ℕ) : |divRatio m| = ((2 : ℝ) ^ m)⁻¹ := by
  simp [divRatio]

theorem one_sub_divRatio (m : ℕ) : 1 - divRatio m = 1 + ((2 : ℝ) ^ m)⁻¹ := by
  simp [divRatio, sub_neg_eq_add]

theorem one_sub_divRatio_gt_one (m : ℕ) : 1 < 1 - divRatio m := by
  rw [one_sub_divRatio]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
  linarith

theorem divRatio_ne_one (m : ℕ) : divRatio m ≠ 1 := by
  have h := one_sub_divRatio_gt_one m
  linarith

theorem divRatio_pow_eq (m k : ℕ) :
    divRatio m ^ k = (-1 : ℝ) ^ k * ((2 : ℝ) ^ (m * k))⁻¹ := by
  rw [divRatio, neg_eq_neg_one_mul, mul_pow, inv_pow, ← pow_mul]

/-- Exact geometric sum for `r = -2^{-m}` (`main.tex:675-680` repaired for arbitrary `J`):
`∑_{k=0}^{J-1} (-2^{-m})^k = (1 - (-1)^J 2^{-m J}) / (1 + 2^{-m})`. -/
theorem geom_sum_divRatio (m J : ℕ) :
    ∑ k ∈ range J, divRatio m ^ k =
      (1 - (-1 : ℝ) ^ J * ((2 : ℝ) ^ (m * J))⁻¹) / (1 + ((2 : ℝ) ^ m)⁻¹) := by
  have hne : divRatio m ≠ 1 := divRatio_ne_one m
  have hgs : ∑ k ∈ range J, divRatio m ^ k = (1 - divRatio m ^ J) / (1 - divRatio m) := by
    rw [geom_sum_eq hne]
    have hsub : divRatio m - 1 = -(1 - divRatio m) := by ring
    have hnum : divRatio m ^ J - 1 = -(1 - divRatio m ^ J) := by ring
    rw [hsub, hnum, neg_div_neg_eq]
  rw [hgs, one_sub_divRatio, divRatio_pow_eq]

/-- When `J` is even, the alternating geometric sum simplifies to `(1 - 2^{-m J}) / (1 + 2^{-m})`,
matching the right-hand side of the Appendix Remark (`main.tex:678`). -/
theorem geom_sum_divRatio_even (m : ℕ) {J : ℕ} (hJ : Even J) :
    ∑ k ∈ range J, divRatio m ^ k =
      (1 - ((2 : ℝ) ^ (m * J))⁻¹) / (1 + ((2 : ℝ) ^ m)⁻¹) := by
  rw [geom_sum_divRatio, hJ.neg_one_pow, one_mul]

/-- Counterexample to the unrestricted integer-`J` equality in the Appendix Remark
(`main.tex:678`): for `m = 1` and odd `J = 1`, `∑_{k=0}^{0} (-2^{-1})^k = 1`, whereas
`(1 - 2^{-1}) / (1 + 2^{-1}) = 1 / 3`. -/
theorem appendix_remark_odd_counterexample :
    ∑ k ∈ range 1, divRatio 1 ^ k ≠
      (1 - ((2 : ℝ) ^ (1 * 1))⁻¹) / (1 + ((2 : ℝ) ^ 1)⁻¹) := by
  norm_num [divRatio]

/-! ### Algorithm 3 (`Div`) and its reversible inverse Algorithm 2 (`Mult`) -/

/-- One shear iteration of Algorithm 3 (`Div`, Appendix A, `main.tex:648-671`) in exact real
arithmetic: on even `i` it adds `r^{F[i]} · in` to `aux`, and on odd `i` it adds
`r^{F[i]} · aux` to `in`. -/
noncomputable def divStep (m i : ℕ) (s : ℝ × ℝ) : ℝ × ℝ :=
  if Even i then
    (s.1, s.2 + divRatio m ^ fib1 i * s.1)
  else
    (s.1 + divRatio m ^ fib1 i * s.2, s.2)

/-- Running the `for` loop of Algorithm 3 (`Div`) for iterations `0, 1, ..., J - 1`. -/
noncomputable def divLoop (m : ℕ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, s => s
  | k + 1, s => divStep m k (divLoop m k s)

/-- Full Algorithm 3 (`Div`) on input registers `(in, aux) = (z, w)`: initialize
`aux ← aux + in`, run `J` shear loop iterations, and finalize with Line 10
`aux ← aux - in` (`main.tex:640, 697-700`). -/
noncomputable def divAlg (m J : ℕ) (z w : ℝ) : ℝ × ℝ :=
  let s := divLoop m J (z, w + z)
  (s.1, s.2 - s.1)

/-- Exact inverse of one `divStep` shear (used in Algorithm 2 `Mult`). -/
noncomputable def multStep (m i : ℕ) (s : ℝ × ℝ) : ℝ × ℝ :=
  if Even i then
    (s.1, s.2 - divRatio m ^ fib1 i * s.1)
  else
    (s.1 - divRatio m ^ fib1 i * s.2, s.2)

/-- Running the inverse shear loop of Algorithm 2 (`Mult`) from iteration `J - 1` down to `0`. -/
noncomputable def multLoop (m : ℕ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, s => s
  | k + 1, s => multLoop m k (multStep m k s)

/-- Full Algorithm 2 (`Mult`), the exact reversible inverse of Algorithm 3 (`Div`): invert
Line 10 (`aux ← aux + in`), undo the `J` shear iterations in reverse order, and invert
initialization (`aux ← aux - in`). -/
noncomputable def multAlg (m J : ℕ) (z w : ℝ) : ℝ × ℝ :=
  let s := multLoop m J (z, w + z)
  (s.1, s.2 - s.1)

theorem multStep_divStep (m i : ℕ) (s : ℝ × ℝ) :
    multStep m i (divStep m i s) = s := by
  unfold multStep divStep
  split_ifs <;> ext <;> dsimp <;> ring

theorem divStep_multStep (m i : ℕ) (s : ℝ × ℝ) :
    divStep m i (multStep m i s) = s := by
  unfold multStep divStep
  split_ifs <;> ext <;> dsimp <;> ring

theorem multLoop_divLoop (m J : ℕ) (s : ℝ × ℝ) :
    multLoop m J (divLoop m J s) = s := by
  induction J generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [divLoop, multLoop, multStep_divStep, ih]

theorem divLoop_multLoop (m J : ℕ) (s : ℝ × ℝ) :
    divLoop m J (multLoop m J s) = s := by
  induction J generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [divLoop, multLoop, ih, divStep_multStep]

/-- **Reversibility of `Mult` and `Div`**: `Mult` is the exact left inverse of `Div`. -/
theorem multAlg_divAlg (m J : ℕ) (z w : ℝ) :
    multAlg m J (divAlg m J z w).1 (divAlg m J z w).2 = (z, w) := by
  unfold multAlg divAlg
  dsimp only
  have hcancel : (divLoop m J (z, w + z)).2 - (divLoop m J (z, w + z)).1 +
      (divLoop m J (z, w + z)).1 = (divLoop m J (z, w + z)).2 := by ring
  rw [hcancel]
  change let s := multLoop m J (divLoop m J (z, w + z)); (s.1, s.2 - s.1) = (z, w)
  rw [multLoop_divLoop]
  ext
  · rfl
  · dsimp; ring

/-- **Reversibility of `Div` and `Mult`**: `Div` is the exact left inverse of `Mult`. -/
theorem divAlg_multAlg (m J : ℕ) (z w : ℝ) :
    divAlg m J (multAlg m J z w).1 (multAlg m J z w).2 = (z, w) := by
  unfold multAlg divAlg
  dsimp only
  have hcancel : (multLoop m J (z, w + z)).2 - (multLoop m J (z, w + z)).1 +
      (multLoop m J (z, w + z)).1 = (multLoop m J (z, w + z)).2 := by ring
  rw [hcancel]
  change let s := divLoop m J (multLoop m J (z, w + z)); (s.1, s.2 - s.1) = (z, w)
  rw [divLoop_multLoop]
  ext
  · rfl
  · dsimp; ring

/-! ### Lemma 1 (`\label{lem:divValues}`, `main.tex:630-637`) -/

/-- Helper identity combining two consecutive geometric-sum blocks using
`fib1 (i + 2) = fib1 i + fib1 (i + 1)`. -/
private theorem sum_range_add_pow_mul_sum_range (r z : ℝ) (a b : ℕ) :
    z * ∑ k ∈ range a, r ^ k + r ^ a * (z * ∑ k ∈ range b, r ^ k) =
      z * ∑ k ∈ range (a + b), r ^ k := by
  rw [Finset.sum_range_add, mul_add]
  congr 1
  rw [← mul_assoc, mul_comm (r ^ a) z, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ (pow_add r a k).symm

/-- Combined even/odd loop invariant for Algorithm 3 (`Div`). -/
theorem divLoop_invariant (m i : ℕ) (z : ℝ) :
    divLoop m i (z, z) =
      if Even i then
        (z * ∑ k ∈ range (fib1 (i + 1)), divRatio m ^ k,
         z * ∑ k ∈ range (fib1 i), divRatio m ^ k)
      else
        (z * ∑ k ∈ range (fib1 i), divRatio m ^ k,
         z * ∑ k ∈ range (fib1 (i + 1)), divRatio m ^ k) := by
  induction i with
  | zero =>
    simp [divLoop]
  | succ k ih =>
    simp only [divLoop, ih, divStep]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hk
      simp only [hk, hk1, ↓reduceIte]
      ext
      · rfl
      · dsimp only
        rw [sum_range_add_pow_mul_sum_range, ← fib1_add_two]
    · have hk1 : Even (k + 1) := by
        rw [Nat.even_add_one]
        exact hk
      simp only [hk, hk1, ↓reduceIte]
      ext
      · dsimp only
        rw [sum_range_add_pow_mul_sum_range, ← fib1_add_two]
      · rfl

/-- **Lemma 1 (`\label{lem:divValues}`, `main.tex:630-637`)**: for every even `i`, at the
beginning of the `i`-th iteration of Algorithm 3's `for` loop starting from `(in, aux) = (z, z)`,
the registers hold `in = z ∑_{k=0}^{F[i+1]-1} r^k` and `aux = z ∑_{k=0}^{F[i]-1} r^k` with
`r = -2^{-m}`. -/
theorem divLoop_even_eq (m : ℕ) {i : ℕ} (hi : Even i) (z : ℝ) :
    divLoop m i (z, z) =
      (z * ∑ k ∈ range (fib1 (i + 1)), divRatio m ^ k,
       z * ∑ k ∈ range (fib1 i), divRatio m ^ k) := by
  rw [divLoop_invariant, ite_eq_left hi]

/-- Odd-iteration companion of Lemma 1. -/
theorem divLoop_odd_eq (m : ℕ) {i : ℕ} (hi : Odd i) (z : ℝ) :
    divLoop m i (z, z) =
      (z * ∑ k ∈ range (fib1 i), divRatio m ^ k,
       z * ∑ k ∈ range (fib1 (i + 1)), divRatio m ^ k) := by
  rw [divLoop_invariant, ite_eq_right (Nat.not_even_iff_odd.mpr hi)]

/-! ### Exact final state of `Div` and Appendix A Theorem (`main.tex:682-724`) -/

/-- Exact closed form of the `in` register at the end of Algorithm 3 (`Div`) after an even
number `J` of iterations starting from `(z, 0)`. -/
theorem divAlg_in_eq (m : ℕ) {J : ℕ} (hJ : Even J) (z : ℝ) :
    (divAlg m J z 0).1 =
      z * (1 - divRatio m ^ fib1 (J + 1)) / (1 + ((2 : ℝ) ^ m)⁻¹) := by
  unfold divAlg
  simp only [zero_add, divLoop_even_eq m hJ z]
  rw [geom_sum_divRatio, ← divRatio_pow_eq, mul_div_assoc]

/-- Exact closed form of the `aux` register at the end of Algorithm 3 (`Div`) after an even
number `J ≥ 2` of iterations starting from `(z, 0)` (`main.tex:707`). -/
theorem divAlg_aux_eq (m : ℕ) {J : ℕ} (hJ : Even J) (hJ2 : 2 ≤ J) (z : ℝ) :
    (divAlg m J z 0).2 =
      -z * divRatio m ^ fib1 J *
        ((1 - divRatio m ^ fib1 (J - 1)) / (1 + ((2 : ℝ) ^ m)⁻¹)) := by
  unfold divAlg
  simp only [zero_add, divLoop_even_eq m hJ z]
  have hfib : fib1 (J + 1) = fib1 J + fib1 (J - 1) := by
    have hJ1 : J + 1 = (J - 1) + 2 := by omega
    have hJ0 : J = (J - 1) + 1 := by omega
    rw [hJ1, fib1_add_two, ← hJ0, add_comm]
  have hsub : z * ∑ k ∈ range (fib1 J), divRatio m ^ k -
      z * ∑ k ∈ range (fib1 (J + 1)), divRatio m ^ k =
      -z * divRatio m ^ fib1 J * ∑ k ∈ range (fib1 (J - 1)), divRatio m ^ k := by
    rw [hfib, Finset.sum_range_add, mul_add, sub_add_eq_sub_sub, sub_self, zero_sub]
    have hshift : ∑ x ∈ range (fib1 (J - 1)), divRatio m ^ (fib1 J + x) =
        divRatio m ^ fib1 J * ∑ x ∈ range (fib1 (J - 1)), divRatio m ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ pow_add _ _ _
    rw [hshift]
    ring
  rw [hsub, geom_sum_divRatio, ← divRatio_pow_eq]

/-- **Counterexample to the literal `1 - 2^{-m}` denominator in the Appendix A Theorem statement**
(`main.tex:685`): with `z = 1` and `m = 1`, `z / (1 - 2^{-m}) = 2`, whereas Algorithm 3
converges to `z / (1 + 2^{-m}) = 2 / 3`, so `|in - z / (1 - 2^{-m})| ≥ 1` for every even
`J ≥ 2`. -/
theorem appendix_theorem_minus_sign_counterexample {J : ℕ} (hJ : Even J) (hJ2 : 2 ≤ J) :
    1 ≤ |(divAlg 1 J 1 0).1 - (1 : ℝ) / (1 - ((2 : ℝ) ^ 1)⁻¹)| := by
  rw [divAlg_in_eq 1 hJ 1]
  have hf3 : 3 ≤ fib1 (J + 1) := by
    have : 3 ≤ J + 1 := by omega
    calc
      3 = fib1 3 := rfl
      _ ≤ fib1 (J + 1) := fib1_mono this
  have hpow_le : |divRatio 1 ^ fib1 (J + 1)| ≤ (1 / 8 : ℝ) := by
    rw [abs_pow, divRatio_abs]
    have hpow : ((2 : ℝ) ^ 1)⁻¹ ^ fib1 (J + 1) ≤ ((2 : ℝ) ^ 1)⁻¹ ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hf3
    linarith [show ((2 : ℝ) ^ 1)⁻¹ ^ 3 = (1 / 8 : ℝ) by norm_num]
  have hbound : divRatio 1 ^ fib1 (J + 1) ≥ -(1 / 8 : ℝ) := by
    have := neg_abs_le (divRatio 1 ^ fib1 (J + 1))
    linarith
  have hin_le : 1 * (1 - divRatio 1 ^ fib1 (J + 1)) / (1 + ((2 : ℝ) ^ 1)⁻¹) ≤ 3 / 4 := by
    norm_num at hbound ⊢
    linarith
  have htarget : (1 : ℝ) / (1 - ((2 : ℝ) ^ 1)⁻¹) = 2 := by norm_num
  rw [htarget]
  have hneg : 1 * (1 - divRatio 1 ^ fib1 (J + 1)) / (1 + ((2 : ℝ) ^ 1)⁻¹) - 2 ≤ -5 / 4 := by
    linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Witness for the intermediate inequality on `main.tex:722`: at `J = 2, m = 1`,
`2 · 2^{-m F[J]} = 1 / 2 > 2^{-m φ^{J-1}}` (since `φ > 1`). The true error of `in` uses
`F[J+1]` rather than `F[J]` and therefore still satisfies `≤ 2^{-m φ^{J-1}}`. -/
theorem appendix_proof_line722_counterexample :
    (2 : ℝ) ^ (-(1 : ℝ) * Real.goldenRatio ^ (2 - 1 : ℕ)) <
      2 * ((2 : ℝ) ^ (1 * fib1 2))⁻¹ := by
  have hphi : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlt : (2 : ℝ) ^ (-Real.goldenRatio) < (2 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hrhs : (2 : ℝ) ^ (-1 : ℝ) = 2 * ((2 : ℝ) ^ (1 * fib1 2))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one]
    norm_num [fib1_two]
  simpa using hlt.trans_eq hrhs

/-- Sharp bound on the `aux` register of `Div` after even `J ≥ 2` iterations:
`|aux| ≤ |z| · 2^{-m F[J]}`. -/
theorem divAlg_aux_abs_le (m : ℕ) {J : ℕ} (hJ : Even J) (hJ2 : 2 ≤ J) (z : ℝ) :
    |(divAlg m J z 0).2| ≤ |z| * ((2 : ℝ) ^ (m * fib1 J))⁻¹ := by
  rw [divAlg_aux_eq m hJ hJ2 z]
  have hden_pos : 0 < 1 + ((2 : ℝ) ^ m)⁻¹ := by positivity
  have hnum_le : |1 - divRatio m ^ fib1 (J - 1)| ≤ 1 + ((2 : ℝ) ^ m)⁻¹ := by
    have htri : |1 - divRatio m ^ fib1 (J - 1)| ≤ |1| + |divRatio m ^ fib1 (J - 1)| :=
      abs_sub 1 _
    have hpow : |divRatio m ^ fib1 (J - 1)| ≤ ((2 : ℝ) ^ m)⁻¹ := by
      rw [abs_pow, divRatio_abs]
      have h1 : 1 ≤ fib1 (J - 1) := fib1_pos (J - 1)
      calc
        ((2 : ℝ) ^ m)⁻¹ ^ fib1 (J - 1)
            ≤ ((2 : ℝ) ^ m)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by
            exact_mod_cast Nat.one_le_two_pow)) h1
        _ = ((2 : ℝ) ^ m)⁻¹ := pow_one _
    simp only [abs_one] at htri
    linarith
  have hfrac_le : |1 - divRatio m ^ fib1 (J - 1)| / (1 + ((2 : ℝ) ^ m)⁻¹) ≤ 1 :=
    (div_le_one hden_pos).mpr hnum_le
  have hpow_abs : |divRatio m ^ fib1 J| = ((2 : ℝ) ^ (m * fib1 J))⁻¹ := by
    rw [abs_pow, divRatio_abs, inv_pow, ← pow_mul]
  calc
    |-z * divRatio m ^ fib1 J *
        ((1 - divRatio m ^ fib1 (J - 1)) / (1 + ((2 : ℝ) ^ m)⁻¹))|
        = |z| * ((2 : ℝ) ^ (m * fib1 J))⁻¹ *
            (|1 - divRatio m ^ fib1 (J - 1)| / (1 + ((2 : ℝ) ^ m)⁻¹)) := by
          rw [abs_mul, abs_mul, abs_neg, hpow_abs, abs_div, abs_of_pos hden_pos]
    _ ≤ |z| * ((2 : ℝ) ^ (m * fib1 J))⁻¹ * 1 := by
          gcongr
    _ = |z| * ((2 : ℝ) ^ (m * fib1 J))⁻¹ := mul_one _

/-- Exact absolute error of the `in` register of `Div` relative to `z / (1 + 2^{-m})` after
even `J` iterations. -/
theorem divAlg_in_error_eq (m : ℕ) {J : ℕ} (hJ : Even J) (z : ℝ) :
    |(divAlg m J z 0).1 - z / (1 + ((2 : ℝ) ^ m)⁻¹)| =
      |z| * ((2 : ℝ) ^ (m * fib1 (J + 1)))⁻¹ / (1 + ((2 : ℝ) ^ m)⁻¹) := by
  rw [divAlg_in_eq m hJ z]
  have hdiff : z * (1 - divRatio m ^ fib1 (J + 1)) / (1 + ((2 : ℝ) ^ m)⁻¹) -
      z / (1 + ((2 : ℝ) ^ m)⁻¹) =
      -(z * divRatio m ^ fib1 (J + 1)) / (1 + ((2 : ℝ) ^ m)⁻¹) := by ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_pow, divRatio_abs, inv_pow, ← pow_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + ((2 : ℝ) ^ m)⁻¹)]

/-- Helper rewriting `((2 : ℝ) ^ k)⁻¹` as a real power `2 ^ (-(k : ℝ))`. -/
private theorem inv_two_pow_eq_rpow (k : ℕ) :
    ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- **Repaired Appendix A Theorem (`main.tex:682-689`)**: assuming `|z| ≤ 2`, `m ≥ 1`, and an
even iteration count `J ≥ 2`, Algorithm 3 (`Div`) computes `z / (1 + 2^{-m})` in `in` and
cleans `aux` to `0` with `O(m φ^J)` bits of precision:
1. `|in - z / (1 + 2^{-m})| ≤ 2^{-m φ^{J-1}}` (and `< 2^{-m φ^J + 1}`),
2. `|aux| ≤ 2^{-m φ^{J-1} + 2}` (in fact `≤ 2^{-m φ^{J-1} + 1}`). -/
theorem divAlg_correct {m J : ℕ} (hm : 1 ≤ m) (hJ : Even J) (hJ2 : 2 ≤ J)
    {z : ℝ} (hz : |z| ≤ 2) :
    |(divAlg m J z 0).1 - z / (1 + ((2 : ℝ) ^ m)⁻¹)| ≤
        (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1)) ∧
    |(divAlg m J z 0).1 - z / (1 + ((2 : ℝ) ^ m)⁻¹)| <
        (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ J + 1) ∧
    |(divAlg m J z 0).2| ≤
        (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1) + 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hden_gt : (1 : ℝ) < 1 + ((2 : ℝ) ^ m)⁻¹ := by
    have : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
    linarith
  have hfibJ : Real.goldenRatio ^ (J - 1) < (fib1 J : ℝ) := goldenRatio_pow_lt_fib1 hJ2
  have hfibJ1 : Real.goldenRatio ^ J < (fib1 (J + 1) : ℝ) := by
    simpa using goldenRatio_pow_lt_fib1 (show 2 ≤ J + 1 by omega)
  have hfib_step : fib1 J + 1 ≤ fib1 (J + 1) := by
    have hJ1 : J + 1 = (J - 1) + 2 := by omega
    have hJ0 : J = (J - 1) + 1 := by omega
    rw [hJ1, fib1_add_two, ← hJ0]
    have := fib1_pos (J - 1)
    omega
  have hin_base : |(divAlg m J z 0).1 - z / (1 + ((2 : ℝ) ^ m)⁻¹)| ≤
      2 * (2 : ℝ) ^ (-((m * fib1 (J + 1) : ℕ) : ℝ)) := by
    rw [divAlg_in_error_eq m hJ z, inv_two_pow_eq_rpow]
    calc
      |z| * (2 : ℝ) ^ (-((m * fib1 (J + 1) : ℕ) : ℝ)) / (1 + ((2 : ℝ) ^ m)⁻¹)
          ≤ |z| * (2 : ℝ) ^ (-((m * fib1 (J + 1) : ℕ) : ℝ)) :=
        div_le_self (by positivity) hden_gt.le
      _ ≤ 2 * (2 : ℝ) ^ (-((m * fib1 (J + 1) : ℕ) : ℝ)) := by gcongr
  have hmul_two : ∀ x : ℝ, 2 * (2 : ℝ) ^ x = (2 : ℝ) ^ (x + 1) := fun x ↦ by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `|in - z / (1 + 2^{-m})| ≤ 2^{-m φ^{J-1}}`
    have hexp : -((m * fib1 (J + 1) : ℕ) : ℝ) + 1 ≤ -(m : ℝ) * Real.goldenRatio ^ (J - 1) := by
      push_cast
      have h1 : (fib1 J : ℝ) + 1 ≤ (fib1 (J + 1) : ℝ) := by exact_mod_cast hfib_step
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    calc
      |(divAlg m J z 0).1 - z / (1 + ((2 : ℝ) ^ m)⁻¹)|
          ≤ (2 : ℝ) ^ (-((m * fib1 (J + 1) : ℕ) : ℝ) + 1) := by
            rw [← hmul_two]; exact hin_base
      _ ≤ (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  · -- Part 2: `|in - z / (1 + 2^{-m})| < 2^{-m φ^J + 1}`
    have hexp : -((m * fib1 (J + 1) : ℕ) : ℝ) + 1 < -(m : ℝ) * Real.goldenRatio ^ J + 1 := by
      push_cast
      nlinarith
    calc
      |(divAlg m J z 0).1 - z / (1 + ((2 : ℝ) ^ m)⁻¹)|
          ≤ (2 : ℝ) ^ (-((m * fib1 (J + 1) : ℕ) : ℝ) + 1) := by
            rw [← hmul_two]; exact hin_base
      _ < (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ J + 1) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  · -- Part 3: `|aux| ≤ 2^{-m φ^{J-1} + 2}`
    have hexp : -((m * fib1 J : ℕ) : ℝ) + 1 ≤ -(m : ℝ) * Real.goldenRatio ^ (J - 1) + 2 := by
      push_cast
      nlinarith
    calc
      |(divAlg m J z 0).2|
          ≤ |z| * ((2 : ℝ) ^ (m * fib1 J))⁻¹ := divAlg_aux_abs_le m hJ hJ2 z
      _ ≤ 2 * (2 : ℝ) ^ (-((m * fib1 J : ℕ) : ℝ)) := by
            rw [inv_two_pow_eq_rpow]; gcongr
      _ = (2 : ℝ) ^ (-((m * fib1 J : ℕ) : ℝ) + 1) := hmul_two _
      _ ≤ (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1) + 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-! ### Linearity, determinant `1`, and exponential accuracy of `Mult` (Algorithm 2) -/

private theorem divStep_linear (m i : ℕ) (a b : ℝ) (s t : ℝ × ℝ) :
    divStep m i (a * s.1 + b * t.1, a * s.2 + b * t.2) =
      (a * (divStep m i s).1 + b * (divStep m i t).1,
       a * (divStep m i s).2 + b * (divStep m i t).2) := by
  unfold divStep
  split_ifs <;> ext <;> dsimp <;> ring

private theorem divLoop_linear (m J : ℕ) (a b : ℝ) (s t : ℝ × ℝ) :
    divLoop m J (a * s.1 + b * t.1, a * s.2 + b * t.2) =
      (a * (divLoop m J s).1 + b * (divLoop m J t).1,
       a * (divLoop m J s).2 + b * (divLoop m J t).2) := by
  induction J with
  | zero => rfl
  | succ k ih =>
    simp only [divLoop, ih, divStep_linear]

private theorem divAlg_linear (m J : ℕ) (z w : ℝ) :
    divAlg m J z w =
      (z * (divAlg m J 1 0).1 + w * (divAlg m J 0 1).1,
       z * (divAlg m J 1 0).2 + w * (divAlg m J 0 1).2) := by
  unfold divAlg
  dsimp only
  have hinit : (z, w + z) =
      (z * ((1 : ℝ), (0 : ℝ) + 1).1 + w * ((0 : ℝ), (1 : ℝ) + 0).1,
       z * ((1 : ℝ), (0 : ℝ) + 1).2 + w * ((0 : ℝ), (1 : ℝ) + 0).2) := by
    ext <;> dsimp <;> ring
  rw [hinit, divLoop_linear]
  ext
  · rfl
  · dsimp; ring

private theorem divStep_det (m i : ℕ) (s t : ℝ × ℝ) :
    (divStep m i s).1 * (divStep m i t).2 - (divStep m i s).2 * (divStep m i t).1 =
      s.1 * t.2 - s.2 * t.1 := by
  unfold divStep
  split_ifs <;> dsimp <;> ring

private theorem divLoop_det (m J : ℕ) (s t : ℝ × ℝ) :
    (divLoop m J s).1 * (divLoop m J t).2 - (divLoop m J s).2 * (divLoop m J t).1 =
      s.1 * t.2 - s.2 * t.1 := by
  induction J with
  | zero => rfl
  | succ k ih =>
    simp only [divLoop, divStep_det, ih]

/-- The `2 × 2` linear transformation `divAlg m J` has determinant `1`. -/
theorem divAlg_det (m J : ℕ) :
    (divAlg m J 1 0).1 * (divAlg m J 0 1).2 -
      (divAlg m J 1 0).2 * (divAlg m J 0 1).1 = 1 := by
  unfold divAlg
  dsimp only
  have hsub : (divLoop m J (1, 0 + 1)).1 * ((divLoop m J (0, 1 + 0)).2 -
        (divLoop m J (0, 1 + 0)).1) -
      ((divLoop m J (1, 0 + 1)).2 - (divLoop m J (1, 0 + 1)).1) *
        (divLoop m J (0, 1 + 0)).1 =
      (divLoop m J (1, 1)).1 * (divLoop m J (0, 1)).2 -
        (divLoop m J (1, 1)).2 * (divLoop m J (0, 1)).1 := by
    simp only [zero_add, add_zero]
    ring
  rw [hsub, divLoop_det]
  norm_num

/-- Explicit inverse-matrix formula for `multAlg m J (y, 0)` in terms of the columns of
`divAlg m J`. -/
theorem multAlg_zero_eq (m J : ℕ) (y : ℝ) :
    multAlg m J y 0 = (y * (divAlg m J 0 1).2, -y * (divAlg m J 1 0).2) := by
  set a := (divAlg m J 1 0).1
  set b := (divAlg m J 1 0).2
  set c := (divAlg m J 0 1).1
  set d := (divAlg m J 0 1).2
  have hdet : a * d - b * c = 1 := divAlg_det m J
  have hdiv : divAlg m J (y * d) (-y * b) = (y, 0) := by
    rw [divAlg_linear]
    change (y * d * a + -y * b * c, y * d * b + -y * b * d) = (y, 0)
    ext
    · dsimp only; linear_combination y * hdet
    · dsimp only; ring
  have h := congrArg (fun p : ℝ × ℝ ↦ multAlg m J p.1 p.2) hdiv
  simpa only [multAlg_divAlg] using h.symm

/-- Uniform bound `|(divLoop m k (0, 1)).1| ≤ 2` and `|(divLoop m k (0, 1)).2| ≤ 2` for `m ≥ 1`. -/
private theorem divLoop_zero_one_abs_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    |(divLoop m k (0, 1)).1| ≤ 2 ∧ |(divLoop m k (0, 1)).2| ≤ 2 := by
  have haux : ∀ n : ℕ, 2 ≤ n →
      |(divLoop m n (0, 1)).1| ≤ 2 - ((2 : ℝ) ^ (n - 2))⁻¹ ∧
      |(divLoop m n (0, 1)).2| ≤ 2 - ((2 : ℝ) ^ (n - 2))⁻¹ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h0 : divLoop m 2 (0, 1) = (divRatio m, 1) := by
        simp [divLoop, divStep]
      rw [h0, divRatio_abs]
      have hm2 : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
          calc
            (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ m := by gcongr; norm_num
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
        linarith
      constructor
      · norm_num; linarith
      · norm_num
    | succ r hr ih =>
      have hpow_le : |divRatio m ^ fib1 r| ≤ ((2 : ℝ) ^ r)⁻¹ := by
        rw [abs_pow, divRatio_abs, inv_pow, ← pow_mul]
        have hmr : r ≤ m * fib1 r := by
          have hrf : r ≤ fib1 r := self_le_fib1 (by omega)
          calc
            r ≤ 1 * fib1 r := by simpa using hrf
            _ ≤ m * fib1 r := Nat.mul_le_mul_right _ hm
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hmr)
      have hstep_bound :
          (2 - ((2 : ℝ) ^ (r - 2))⁻¹) + ((2 : ℝ) ^ r)⁻¹ * (2 - ((2 : ℝ) ^ (r - 2))⁻¹) ≤
            2 - ((2 : ℝ) ^ (r - 1))⁻¹ := by
        have hpow_rel : ((2 : ℝ) ^ (r - 2))⁻¹ = 4 * ((2 : ℝ) ^ r)⁻¹ := by
          have hr2 : r = (r - 2) + 2 := by omega
          conv_rhs => rw [hr2, pow_add]
          ring
        have hpow_rel1 : ((2 : ℝ) ^ (r - 1))⁻¹ = 2 * ((2 : ℝ) ^ r)⁻¹ := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_rhs => rw [hr1, pow_add]
          ring
        rw [hpow_rel, hpow_rel1]
        have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ := by positivity
        nlinarith
      have hmono : 2 - ((2 : ℝ) ^ (r - 2))⁻¹ ≤ 2 - ((2 : ℝ) ^ (r - 1))⁻¹ := by
        have hle : ((2 : ℝ) ^ (r - 1))⁻¹ ≤ ((2 : ℝ) ^ (r - 2))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        linarith
      simp only [divLoop, divStep]
      split_ifs
      · refine ⟨ih.1.trans hmono, ?_⟩
        calc
          |(divLoop m r (0, 1)).2 + divRatio m ^ fib1 r * (divLoop m r (0, 1)).1|
              ≤ |(divLoop m r (0, 1)).2| + |divRatio m ^ fib1 r| * |(divLoop m r (0, 1)).1| := by
                rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ (2 - ((2 : ℝ) ^ (r - 2))⁻¹) +
                ((2 : ℝ) ^ r)⁻¹ * (2 - ((2 : ℝ) ^ (r - 2))⁻¹) := by
                gcongr
                · exact ih.2
                · exact ih.1
          _ ≤ 2 - ((2 : ℝ) ^ (r - 1))⁻¹ := hstep_bound
      · refine ⟨?_, ih.2.trans hmono⟩
        calc
          |(divLoop m r (0, 1)).1 + divRatio m ^ fib1 r * (divLoop m r (0, 1)).2|
              ≤ |(divLoop m r (0, 1)).1| + |divRatio m ^ fib1 r| * |(divLoop m r (0, 1)).2| := by
                rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ (2 - ((2 : ℝ) ^ (r - 2))⁻¹) +
                ((2 : ℝ) ^ r)⁻¹ * (2 - ((2 : ℝ) ^ (r - 2))⁻¹) := by
                gcongr
                · exact ih.1
                · exact ih.2
          _ ≤ 2 - ((2 : ℝ) ^ (r - 1))⁻¹ := hstep_bound
  match k with
  | 0 => simp [divLoop]
  | 1 => simp [divLoop, divStep]
  | n + 2 =>
    obtain ⟨h1, h2⟩ := haux (n + 2) (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2
    have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
    exact ⟨by linarith, by linarith⟩

/-- **Exponential accuracy of Algorithm 2 (`Mult`)**: for `m ≥ 1`, even `J ≥ 2`, and any `y : ℝ`,
`Mult(y, 0, m, J)` multiplies `y` by `1 + 2^{-m}` with error at most `5 |y| · 2^{-m F[J]}`
(hence `≤ 5 |y| · 2^{-m φ^{J-1}}`) and leaves `|aux| ≤ |y| · 2^{-m F[J]}`. -/
theorem multAlg_correct {m J : ℕ} (hm : 1 ≤ m) (hJ : Even J) (hJ2 : 2 ≤ J) (y : ℝ) :
    |(multAlg m J y 0).1 - (1 + ((2 : ℝ) ^ m)⁻¹) * y| ≤
        5 * |y| * (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1)) ∧
    |(multAlg m J y 0).2| ≤
        |y| * (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1)) := by
  set a := (divAlg m J 1 0).1
  set b := (divAlg m J 1 0).2
  set c := (divAlg m J 0 1).1
  set d := (divAlg m J 0 1).2
  have hdet : a * d - b * c = 1 := divAlg_det m J
  have ha_eq : a = (1 - divRatio m ^ fib1 (J + 1)) / (1 + ((2 : ℝ) ^ m)⁻¹) := by
    simpa [a] using divAlg_in_eq m hJ 1
  have hb_le : |b| ≤ ((2 : ℝ) ^ (m * fib1 J))⁻¹ := by
    simpa [b] using divAlg_aux_abs_le m hJ hJ2 1
  have hc_le : |c| ≤ 2 := by
    have h := (divLoop_zero_one_abs_le hm J).1
    simpa [c, divAlg] using h
  have hf3 : 3 ≤ fib1 (J + 1) := by
    calc
      3 = fib1 3 := rfl
      _ ≤ fib1 (J + 1) := fib1_mono (by omega)
  have hpow1_le : |divRatio m ^ fib1 (J + 1)| ≤ 1 / 8 := by
    rw [abs_pow, divRatio_abs, inv_pow, ← pow_mul]
    have h3 : 3 ≤ m * fib1 (J + 1) := by
      calc
        3 = 1 * 3 := (one_mul 3).symm
        _ ≤ m * fib1 (J + 1) := Nat.mul_le_mul hm hf3
    have := inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 3)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h3)
    linarith [show ((2 : ℝ) ^ 3)⁻¹ = 1 / 8 by norm_num]
  have hden_le : 1 + ((2 : ℝ) ^ m)⁻¹ ≤ 3 / 2 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ m := by gcongr; norm_num
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
    linarith
  have ha_ge : (1 / 2 : ℝ) ≤ a := by
    rw [ha_eq]
    have hnum_ge : (7 / 8 : ℝ) ≤ 1 - divRatio m ^ fib1 (J + 1) := by
      have := le_abs_self (divRatio m ^ fib1 (J + 1))
      linarith
    have hden_pos : (0 : ℝ) < 1 + ((2 : ℝ) ^ m)⁻¹ := by positivity
    rw [le_div_iff₀ hden_pos]
    linarith
  have ha_pos : 0 < a := by linarith
  have ha_mul : a * (1 + ((2 : ℝ) ^ m)⁻¹) = 1 - divRatio m ^ fib1 (J + 1) := by
    rw [ha_eq]
    field_simp
  have hd_diff : d - (1 + ((2 : ℝ) ^ m)⁻¹) = (b * c + divRatio m ^ fib1 (J + 1)) / a := by
    apply (eq_div_iff ha_pos.ne').mpr
    linear_combination hdet - ha_mul
  have hpow_step : |divRatio m ^ fib1 (J + 1)| ≤ ((2 : ℝ) ^ (m * fib1 J))⁻¹ / 2 := by
    rw [abs_pow, divRatio_abs, inv_pow, ← pow_mul]
    have hfib_step : m * fib1 J + 1 ≤ m * fib1 (J + 1) := by
      have hf : fib1 J + 1 ≤ fib1 (J + 1) := by
        have hJ1 : J + 1 = (J - 1) + 2 := by omega
        have hJ0 : J = (J - 1) + 1 := by omega
        rw [hJ1, fib1_add_two, ← hJ0]
        have := fib1_pos (J - 1)
        omega
      nlinarith
    have hpow := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m * fib1 J + 1))
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hfib_step)
    rw [pow_succ, mul_inv] at hpow
    linarith
  have hd_err : |d - (1 + ((2 : ℝ) ^ m)⁻¹)| ≤ 5 * ((2 : ℝ) ^ (m * fib1 J))⁻¹ := by
    rw [hd_diff, abs_div, abs_of_pos ha_pos]
    have hnum : |b * c + divRatio m ^ fib1 (J + 1)| ≤
        (5 / 2 : ℝ) * ((2 : ℝ) ^ (m * fib1 J))⁻¹ := by
      calc
        |b * c + divRatio m ^ fib1 (J + 1)|
            ≤ |b| * |c| + |divRatio m ^ fib1 (J + 1)| := by
              rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ ((2 : ℝ) ^ (m * fib1 J))⁻¹ * 2 + ((2 : ℝ) ^ (m * fib1 J))⁻¹ / 2 := by
              gcongr
        _ = (5 / 2 : ℝ) * ((2 : ℝ) ^ (m * fib1 J))⁻¹ := by ring
    rw [div_le_iff₀ ha_pos]
    have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (m * fib1 J))⁻¹ := by positivity
    nlinarith
  have hfib_rpow : ((2 : ℝ) ^ (m * fib1 J))⁻¹ ≤
      (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1)) := by
    rw [inv_two_pow_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hfibJ : Real.goldenRatio ^ (J - 1) < (fib1 J : ℝ) := goldenRatio_pow_lt_fib1 hJ2
    push_cast
    nlinarith
  rw [multAlg_zero_eq]
  refine ⟨?_, ?_⟩
  · have hfac : y * d - (1 + ((2 : ℝ) ^ m)⁻¹) * y = y * (d - (1 + ((2 : ℝ) ^ m)⁻¹)) := by ring
    rw [hfac, abs_mul]
    calc
      |y| * |d - (1 + ((2 : ℝ) ^ m)⁻¹)|
          ≤ |y| * (5 * ((2 : ℝ) ^ (m * fib1 J))⁻¹) := by gcongr
      _ = 5 * |y| * ((2 : ℝ) ^ (m * fib1 J))⁻¹ := by ring
      _ ≤ 5 * |y| * (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1)) := by gcongr
  · rw [abs_mul, abs_neg]
    calc
      |y| * |b| ≤ |y| * ((2 : ℝ) ^ (m * fib1 J))⁻¹ := by gcongr
      _ ≤ |y| * (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1)) := by gcongr

/-- Non-vacuity witness for `divAlg_correct` and `multAlg_correct` on a concrete non-degenerate
input (`m = 2`, `J = 4`, `z = 3/2`). -/
theorem divAlg_multAlg_nonvacuity :
    ∃ m J : ℕ, 1 ≤ m ∧ Even J ∧ 2 ≤ J ∧
      ∃ z : ℝ, z ≠ 0 ∧ |z| ≤ 2 ∧
        |(divAlg m J z 0).1 - z / (1 + ((2 : ℝ) ^ m)⁻¹)| ≤
          (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1)) ∧
        |(multAlg m J z 0).1 - (1 + ((2 : ℝ) ^ m)⁻¹) * z| ≤
          5 * |z| * (2 : ℝ) ^ (-(m : ℝ) * Real.goldenRatio ^ (J - 1)) := by
  refine ⟨2, 4, by omega, ⟨2, rfl⟩, by omega, 3 / 2, by norm_num, by norm_num, ?_, ?_⟩
  · exact (divAlg_correct (m := 2) (J := 4) (by omega) ⟨2, rfl⟩ (by omega)
      (by norm_num : |(3 / 2 : ℝ)| ≤ 2)).1
  · exact (multAlg_correct (m := 2) (J := 4) (by omega) ⟨2, rfl⟩ (by omega) (3 / 2 : ℝ)).1

end Papers.arxiv_2411_14434

end

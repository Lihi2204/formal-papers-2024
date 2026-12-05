module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Hejazi, Modjtaba Shokrian Zini, Juan
   Miguel Arrazola, "Better bounds for low-energy product formulas", arXiv:2402.10362,
   https://arxiv.org/abs/2402.10362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10362.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Hadamard Conjugation and the Arad–Kuwahara–Landau Energy Leakage Bound

This module proves:
1. The Hadamard conjugation expansion
   `e^{z A} X e^{-z A} = \sum_{n=0}^{\infty} \frac{z^n}{n!} \mathrm{ad}_A^n(X)`
   (Supplemental Material Eq. (14)), via the algebraic binomial expansion of `iteratedComm` and
   Cauchy multiplication of absolutely convergent exponential series.
2. The rising-factorial negative-binomial series inequality
   `\sum_{n=0}^{\infty} \frac{x^n}{n!} \prod_{j=0}^{n-1} (\alpha + j) \le e^{2 \alpha x}`
   for all `\alpha \ge 0` and `0 \le x \le 1/2`.
3. Theorem 2.1 of Arad, Kuwahara, and Landau (2016) extended to general (possibly non-positive)
   `k`-local Hamiltonians with interaction strength `J \ge 2 \max_h \min_c \|h + c\|`
   (Section III Eq. (10) and Supplemental Material Eq. (21)):
   `\|\Pi_{> \Lambda'} A \Pi_{\le \Lambda}\| \le \|A\| e^{-\lambda(\Lambda' - \Lambda - 2R)}`,
   proved unconditionally under standard Lean axioms.

## Main results

- `exp_conj_hasSum_iteratedComm`: Hadamard formula for conjugation by `NormedSpace.exp`.
- `norm_exp_conj_le_of_localHamiltonian`: imaginary-time conjugation norm bound
  `\|e^{\lambda H} A e^{-\lambda H}\| \le \|A\| e^{2 \lambda R}` for `0 \le \lambda \le 1/(2Jkd)`.
- `norm_highEnergyProj_mul_lowEnergyProj_le`: Arad–Kuwahara–Landau energy leakage bound
  `\|\Pi_{> \Lambda'} A \Pi_{\le \Lambda}\| \le \|A\| e^{-\lambda(\Lambda' - \Lambda - 2R)}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped Nat

/-! ### Hadamard conjugation formula -/

section HadamardFormula

/-- Binomial expansion of the `n`-fold iterated commutator in any ring:
`\mathrm{ad}_A^n(X) = \sum_{j=0}^n (-1)^{n-j} \binom{n}{j} A^j X A^{n-j}`. -/
theorem iteratedComm_eq_sum_binomial {B : Type*} [Ring B] (A X : B) (n : ℕ) :
    iteratedComm A n X =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ)) • (A ^ j * X * A ^ (n - j)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [iteratedComm_succ, ih, opComm_sum_right]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        opComm A (((-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ)) • (A ^ j * X * A ^ (n - j))) =
          ((-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ)) • (A ^ (j + 1) * X * A ^ (n - j)) +
          ((-1 : ℤ) ^ (n + 1 - j) * (Nat.choose n j : ℤ)) • (A ^ j * X * A ^ (n + 1 - j)) := by
      intro j hj
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [opComm_eq, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      rw [hsub, pow_succ (-1 : ℤ), pow_succ' A j, pow_succ A (n - j)]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have h1 : (((-1 : ℤ) ^ (n - j) : ℤ) : B) * (Nat.choose n j : B) *
          (A * (A ^ j * X * A ^ (n - j)) - A ^ j * X * A ^ (n - j) * A) =
          ((-1 : B) ^ (n - j) * (Nat.choose n j : B)) * (A * A ^ j * X * A ^ (n - j)) +
          ((-1 : B) ^ (n - j) * (-1 : B) * (Nat.choose n j : B)) *
            (A ^ j * X * (A ^ (n - j) * A)) := by
        push_cast
        noncomm_ring
      simpa [mul_assoc] using h1
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    set f : ℕ → B := fun j ↦
      ((-1 : ℤ) ^ (n + 1 - j) * (Nat.choose n (j - 1) : ℤ)) • (A ^ j * X * A ^ (n + 1 - j))
    set g : ℕ → B := fun j ↦
      ((-1 : ℤ) ^ (n + 1 - j) * (Nat.choose n j : ℤ)) • (A ^ j * X * A ^ (n + 1 - j))
    have hshift :
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ)) • (A ^ (j + 1) * X * A ^ (n - j))) =
        ∑ j ∈ Finset.range (n + 2), (if j = 0 then 0 else f j) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, f,
        Nat.add_sub_cancel, Nat.add_sub_add_right]
    have hsecond :
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℤ) ^ (n + 1 - j) * (Nat.choose n j : ℤ)) • (A ^ j * X * A ^ (n + 1 - j))) =
        ∑ j ∈ Finset.range (n + 2), g j := by
      symm
      rw [Finset.sum_range_succ]
      simp [g]
    rw [hshift, hsecond, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero =>
      simp [g]
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, f, g,
        Nat.add_sub_cancel, ← add_smul]
      congr 1
      rw [Nat.choose_succ_succ]
      push_cast
      ring

/-- Hadamard conjugation formula (Supplemental Material Eq. (14)):
`e^{z A} X e^{-z A} = \sum_{n=0}^{\infty} \frac{z^n}{n!} \mathrm{ad}_A^n(X)`. -/
theorem exp_conj_hasSum_iteratedComm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A X : E →L[ℂ] E) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (z ^ n / (n.factorial : ℂ)) • iteratedComm A n X)
      (NormedSpace.exp (z • A) * X * NormedSpace.exp (-z • A)) := by
  have hL : HasSum (fun j : ℕ ↦ ((j.factorial : ℂ)⁻¹ • (z • A) ^ j) * X)
      (NormedSpace.exp (z • A) * X) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • A)).mul_right X
  have hR : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (-z • A) ^ k)
      (NormedSpace.exp (-z • A)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-z • A)
  have hL_norm : Summable (fun j : ℕ ↦ ‖((j.factorial : ℂ)⁻¹ • (z • A) ^ j) * X‖) := by
    have h1 := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (z • A)
    exact (h1.mul_right ‖X‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ norm_mul_le _ _
  have hR_norm : Summable (fun k : ℕ ↦ ‖(k.factorial : ℂ)⁻¹ • (-z • A) ^ k‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (-z • A)
  have hsum_anti :
      Summable (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n,
        (((kl.1.factorial : ℂ)⁻¹ • (z • A) ^ kl.1) * X) *
          ((kl.2.factorial : ℂ)⁻¹ • (-z • A) ^ kl.2)) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hL_norm hR_norm).of_norm
  have htsum_eq :
      (NormedSpace.exp (z • A) * X) * NormedSpace.exp (-z • A) =
      ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
        (((kl.1.factorial : ℂ)⁻¹ • (z • A) ^ kl.1) * X) *
          ((kl.2.factorial : ℂ)⁻¹ • (-z • A) ^ kl.2) := by
    rw [← hL.tsum_eq, ← hR.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hL_norm hR_norm
  have hprod : HasSum (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n,
      (((kl.1.factorial : ℂ)⁻¹ • (z • A) ^ kl.1) * X) *
        ((kl.2.factorial : ℂ)⁻¹ • (-z • A) ^ kl.2))
      (NormedSpace.exp (z • A) * X * NormedSpace.exp (-z • A)) := by
    rw [htsum_eq]
    exact hsum_anti.hasSum
  refine hprod.congr_fun fun n ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k ↦ (((j.factorial : ℂ)⁻¹ • (z • A) ^ j) * X) * ((k.factorial : ℂ)⁻¹ • (-z • A) ^ k))]
  rw [iteratedComm_eq_sum_binomial, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [smul_pow, smul_pow, smul_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_smul, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, mul_assoc]
  congr 1
  have hchoose : (Nat.choose n j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
  have hfac_n : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_j : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfac_nj : ((n - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hpow : (-z) ^ (n - j) = (-1 : ℂ) ^ (n - j) * z ^ (n - j) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hzpow : z ^ j * z ^ (n - j) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hjle]
  rw [hpow]
  push_cast
  field_simp [hfac_n, hfac_j, hfac_nj]
  calc z ^ n * (Nat.choose n j : ℂ) * ((n - j).factorial : ℂ) * (j.factorial : ℂ)
      = ((Nat.choose n j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ)) * z ^ n := by ring
    _ = (n.factorial : ℂ) * (z ^ j * z ^ (n - j)) := by rw [hchoose, hzpow]
    _ = (n.factorial : ℂ) * z ^ (n - j) * z ^ j := by ring

end HadamardFormula

/-! ### Rising-factorial series bound for Arad–Kuwahara–Landau Theorem 2.1 -/

section RisingFactorialSeries

/-- Normalized rising factorial `a_n(\alpha) = \frac{1}{n!} \prod_{j=0}^{n-1} (\alpha + j)`. -/
def risingDivFact (α : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (α + (j : ℝ))) / (n.factorial : ℝ)

/-- Base case `risingDivFact α 0 = 1`. -/
@[simp]
theorem risingDivFact_zero (α : ℝ) : risingDivFact α 0 = 1 := by
  simp [risingDivFact]

/-- Recurrence `(n + 1) * risingDivFact α (n + 1) = (α + n) * risingDivFact α n`. -/
theorem risingDivFact_succ (α : ℝ) (n : ℕ) :
    risingDivFact α (n + 1) = ((α + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) * risingDivFact α n := by
  unfold risingDivFact
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- Nonnegativity of `risingDivFact α n` for `α ≥ 0`. -/
theorem risingDivFact_nonneg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 0 ≤ risingDivFact α n := by
  unfold risingDivFact
  refine div_nonneg (Finset.prod_nonneg fun j _ ↦ by positivity) (Nat.cast_nonneg _)

/-- Monotonicity of `risingDivFact α n` in `α ≥ 0`. -/
theorem risingDivFact_mono {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (n : ℕ) :
    risingDivFact α n ≤ risingDivFact β n := by
  unfold risingDivFact
  gcongr

/-- At a natural number `m = k + 1`, `risingDivFact (k + 1) n = (n + k).choose k`. -/
theorem risingDivFact_nat_succ (k n : ℕ) :
    risingDivFact ((k + 1 : ℕ) : ℝ) n = ((n + k).choose k : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [risingDivFact_succ, ih]
    have hmul : ((n + 1 : ℕ) : ℝ) * (((n + 1 + k).choose k : ℕ) : ℝ) =
        (((k + 1 : ℕ) : ℝ) + (n : ℝ)) * (((n + k).choose k : ℕ) : ℝ) := by
      have hnat : (n + 1) * (n + 1 + k).choose k = (k + 1 + n) * (n + k).choose k := by
        have h1 := Nat.choose_mul_succ_eq (n + k) k
        have h2 : n + k + 1 = n + 1 + k := by omega
        rw [h2] at h1
        have h3 : n + 1 + k - k = n + 1 := by omega
        rw [h3] at h1
        linarith
      exact_mod_cast hnat
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hne]
    linarith

/-- Chu–Vandermonde convolution identity for `risingDivFact`:
`\sum_{j=0}^n a_j(\alpha) a_{n-j}(\beta) = a_n(\alpha + \beta)`. -/
theorem sum_risingDivFact_mul (α β : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), risingDivFact α j * risingDivFact β (n - j) =
      risingDivFact (α + β) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    suffices h :
        ((n + 1 : ℕ) : ℝ) *
          (∑ j ∈ Finset.range (n + 2), risingDivFact α j * risingDivFact β (n + 1 - j)) =
        ((n + 1 : ℕ) : ℝ) * risingDivFact (α + β) (n + 1) from
      mul_left_cancel₀ hne h
    rw [risingDivFact_succ, ← mul_assoc, mul_div_cancel₀ _ hne, ← ih, Finset.mul_sum,
      Finset.mul_sum]
    have hsplit :
        (∑ j ∈ Finset.range (n + 2),
          ((n + 1 : ℕ) : ℝ) * (risingDivFact α j * risingDivFact β (n + 1 - j))) =
        (∑ j ∈ Finset.range (n + 2),
          (j : ℝ) * risingDivFact α j * risingDivFact β (n + 1 - j)) +
        (∑ j ∈ Finset.range (n + 2),
          risingDivFact α j * (((n + 1 - j : ℕ) : ℝ) * risingDivFact β (n + 1 - j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcast : ((j : ℝ) + ((n + 1 - j : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hjle
      rw [← hcast]
      ring
    rw [hsplit]
    have hleft :
        (∑ j ∈ Finset.range (n + 2),
          (j : ℝ) * risingDivFact α j * risingDivFact β (n + 1 - j)) =
        ∑ j ∈ Finset.range (n + 1),
          (α + (j : ℝ)) * risingDivFact α j * risingDivFact β (n - j) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_add_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [risingDivFact_succ]
      have hjne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      field_simp [hjne]
    have hright :
        (∑ j ∈ Finset.range (n + 2),
          risingDivFact α j * (((n + 1 - j : ℕ) : ℝ) * risingDivFact β (n + 1 - j))) =
        ∑ j ∈ Finset.range (n + 1),
          risingDivFact α j * ((β + ((n - j : ℕ) : ℝ)) * risingDivFact β (n - j)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, risingDivFact_succ]
      have hne' : (((n - j) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hne']
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : (j : ℝ) + ((n - j : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hjle
    rw [← hcast]
    ring

/-- Exact negative-binomial sum at positive integers:
`\sum_{n=0}^{\infty} a_n(k + 1) x^n = (1 - x)^{-(k + 1)}` for `0 ≤ x < 1`. -/
theorem hasSum_risingDivFact_nat_succ (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ risingDivFact ((k + 1 : ℕ) : ℝ) n * x ^ n) (1 / (1 - x) ^ (k + 1)) := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have h := hasSum_choose_mul_geometric_of_norm_lt_one k hnorm
  refine h.congr_fun fun n ↦ ?_
  rw [risingDivFact_nat_succ]

/-- Summability of `risingDivFact α n * x ^ n` for `α ≥ 0` and `0 ≤ x < 1`. -/
theorem summable_risingDivFact_mul_pow {α x : ℝ} (hα : 0 ≤ α) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ risingDivFact α n * x ^ n) := by
  let m : ℕ := Nat.ceil α
  have hle : α ≤ ((m + 1 : ℕ) : ℝ) := by
    have : α ≤ (m : ℝ) := Nat.le_ceil α
    push_cast
    linarith
  have hdom : Summable (fun n : ℕ ↦ risingDivFact ((m + 1 : ℕ) : ℝ) n * x ^ n) :=
    (hasSum_risingDivFact_nat_succ m hx0 hx1).summable
  refine hdom.of_nonneg_of_le (fun n ↦ mul_nonneg (risingDivFact_nonneg hα n) (pow_nonneg hx0 n))
    fun n ↦ ?_
  exact mul_le_mul_of_nonneg_right (risingDivFact_mono hα hle n) (pow_nonneg hx0 n)

/-- Multiplicativity of the rising-factorial series
`S(\alpha, x) S(\beta, x) = S(\alpha + \beta, x)`. -/
theorem tsum_risingDivFact_mul_tsum {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' n : ℕ, risingDivFact α n * x ^ n) * (∑' n : ℕ, risingDivFact β n * x ^ n) =
      ∑' n : ℕ, risingDivFact (α + β) n * x ^ n := by
  have hA : Summable (fun n : ℕ ↦ ‖risingDivFact α n * x ^ n‖) :=
    (summable_risingDivFact_mul_pow hα hx0 hx1).congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (risingDivFact_nonneg hα n) (pow_nonneg hx0 n))).symm
  have hB : Summable (fun n : ℕ ↦ ‖risingDivFact β n * x ^ n‖) :=
    (summable_risingDivFact_mul_pow hβ hx0 hx1).congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (risingDivFact_nonneg hβ n) (pow_nonneg hx0 n))).symm
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA hB]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k ↦ (risingDivFact α j * x ^ j) * (risingDivFact β k * x ^ k))]
  rw [← sum_risingDivFact_mul α β n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : x ^ j * x ^ (n - j) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hjle]
  calc risingDivFact α j * x ^ j * (risingDivFact β (n - j) * x ^ (n - j))
      = risingDivFact α j * risingDivFact β (n - j) * (x ^ j * x ^ (n - j)) := by ring
    _ = risingDivFact α j * risingDivFact β (n - j) * x ^ n := by rw [hpow]

/-- Elementary inequality `-\log(1 - x) \le 2 x` for `0 \le x \le 1/2`. -/
theorem neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1mx : 0 < 1 - x := by linarith
  have hlog : -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := by rw [Real.log_inv]
  rw [hlog]
  have h1 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
  have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [h1mx.ne']
    ring
  have h3 : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ h1mx]
    nlinarith
  linarith

/-- Key exponential bound for the rising-factorial series:
for all `\alpha \ge 0` and `0 \le x \le 1/2`,
`\sum_{n=0}^{\infty} \frac{x^n}{n!} \prod_{j=0}^{n-1} (\alpha + j) \le e^{2 \alpha x}`. -/
theorem tsum_risingDivFact_mul_pow_le_exp {α x : ℝ} (hα : 0 ≤ α) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 2) :
    ∑' n : ℕ, risingDivFact α n * x ^ n ≤ Real.exp (2 * α * x) := by
  have hxlt : x < 1 := by linarith
  have h1mx : 0 < 1 - x := by linarith
  set S : ℝ → ℝ := fun β ↦ ∑' n : ℕ, risingDivFact β n * x ^ n
  have hS_pos : 0 < S α := by
    have hsum := summable_risingDivFact_mul_pow hα hx0 hxlt
    have h0 : risingDivFact α 0 * x ^ 0 ≤ S α :=
      hsum.le_tsum 0 fun n _ ↦ mul_nonneg (risingDivFact_nonneg hα n) (pow_nonneg hx0 n)
    simp only [risingDivFact_zero, pow_zero, mul_one] at h0
    linarith
  have hSpow : ∀ q : ℕ, S α ^ q = S ((q : ℝ) * α) := by
    intro q
    induction q with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, S]
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        cases n with
        | zero => exact absurd rfl hn
        | succ n =>
          unfold risingDivFact
          rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n))]
          · simp
          · simp
    | succ q ih =>
      rw [pow_succ, ih, tsum_risingDivFact_mul_tsum (by positivity) hα hx0 hxlt]
      have harg : (q : ℝ) * α + α = ((q + 1 : ℕ) : ℝ) * α := by
        push_cast
        ring
      exact congrArg S harg
  have hlog_bound : Real.log (S α) ≤ α * (-Real.log (1 - x)) := by
    have hlog_nonneg : 0 ≤ -Real.log (1 - x) := by
      have : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1mx.le (by linarith)
      linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨q, hq⟩ := exists_nat_gt (2 * (-Real.log (1 - x)) / ε)
    have hq_pos : 0 < (q : ℝ) := by
      have : 0 ≤ 2 * (-Real.log (1 - x)) / ε := by positivity
      linarith
    let m : ℕ := Nat.ceil ((q : ℝ) * α)
    have hqm : (q : ℝ) * α ≤ ((m + 1 : ℕ) : ℝ) := by
      have : (q : ℝ) * α ≤ (m : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    have hm_lt : ((m + 1 : ℕ) : ℝ) ≤ (q : ℝ) * α + 2 := by
      have hm1 : (m : ℝ) < (q : ℝ) * α + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast
      linarith
    have hmono_S : S ((q : ℝ) * α) ≤ S ((m + 1 : ℕ) : ℝ) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        (summable_risingDivFact_mul_pow (by positivity) hx0 hxlt)
        (summable_risingDivFact_mul_pow (by positivity) hx0 hxlt)
      exact mul_le_mul_of_nonneg_right (risingDivFact_mono (by positivity) hqm n) (pow_nonneg hx0 n)
    have hSm : S ((m + 1 : ℕ) : ℝ) = 1 / (1 - x) ^ (m + 1) :=
      (hasSum_risingDivFact_nat_succ m hx0 hxlt).tsum_eq
    have hpow_le : S α ^ q ≤ 1 / (1 - x) ^ (m + 1) := by
      rw [hSpow q]
      exact hmono_S.trans_eq hSm
    have hlog_pow : Real.log (S α ^ q) ≤ Real.log (1 / (1 - x) ^ (m + 1)) :=
      Real.log_le_log (pow_pos hS_pos q) hpow_le
    rw [Real.log_pow, one_div, Real.log_inv, Real.log_pow] at hlog_pow
    have hdiv : Real.log (S α) ≤ (((m + 1 : ℕ) : ℝ) / (q : ℝ)) * (-Real.log (1 - x)) := by
      have h1 : (q : ℝ) * Real.log (S α) ≤ ((m + 1 : ℕ) : ℝ) * (-Real.log (1 - x)) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hq_pos]
      linarith
    have hdiv2 : ((m + 1 : ℕ) : ℝ) / (q : ℝ) ≤ α + 2 / (q : ℝ) := by
      rw [div_le_iff₀ hq_pos]
      have : (α + 2 / (q : ℝ)) * (q : ℝ) = (q : ℝ) * α + 2 := by
        field_simp [hq_pos.ne']
      linarith
    have hterm_eps : (2 / (q : ℝ)) * (-Real.log (1 - x)) ≤ ε := by
      have hq_mul : 2 * (-Real.log (1 - x)) < (q : ℝ) * ε := (div_lt_iff₀ hε).mp hq
      rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
      linarith
    calc Real.log (S α)
        ≤ (((m + 1 : ℕ) : ℝ) / (q : ℝ)) * (-Real.log (1 - x)) := hdiv
      _ ≤ (α + 2 / (q : ℝ)) * (-Real.log (1 - x)) :=
          mul_le_mul_of_nonneg_right hdiv2 hlog_nonneg
      _ = α * (-Real.log (1 - x)) + (2 / (q : ℝ)) * (-Real.log (1 - x)) := by ring
      _ ≤ α * (-Real.log (1 - x)) + ε := by linarith
  calc S α = Real.exp (Real.log (S α)) := (Real.exp_log hS_pos).symm
    _ ≤ Real.exp (α * (-Real.log (1 - x))) := Real.exp_le_exp.mpr hlog_bound
    _ ≤ Real.exp (α * (2 * x)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_log_one_sub_le_two_mul hx0 hx1) hα)
    _ = Real.exp (2 * α * x) := by ring_nf

end RisingFactorialSeries

/-! ### Arad–Kuwahara–Landau (2016) Theorem 2.1 -/

section AKLTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Index type for all local interaction terms across all groups of `H`. -/
abbrev TermIdx (H : LocalHamiltonian E V) :=
  Σ m : Fin H.M, Fin (H.numTerms m)

/-- The finite set of local interaction terms in `H` that do not commute with `A`. -/
def nonCommTerms (H : LocalHamiltonian E V) (A : E →L[ℂ] E) : Finset (TermIdx H) := by
  classical
  exact Finset.univ.filter fun p : TermIdx H ↦ ¬ Commute (H.term p.1 p.2).op A

/-- Predicate stating that every local term of `H` which commutes with `A` and has support
disjoint from `S` also commutes with `B`. -/
def CommutesOutside (H : LocalHamiltonian E V) (A : E →L[ℂ] E) (S : Finset V)
    (B : E →L[ℂ] E) : Prop :=
  ∀ p : TermIdx H,
    Commute (H.term p.1 p.2).op A → Disjoint (H.term p.1 p.2).supp S →
      Commute (H.term p.1 p.2).op B

/-- Counting local terms of `H` whose support intersects `S`: at most `S.card * H.d`. -/
theorem card_filter_not_disjoint_le (H : LocalHamiltonian E V) (S : Finset V) :
    (Finset.univ.filter fun p : TermIdx H ↦ ¬ Disjoint (H.term p.1 p.2).supp S).card ≤
      S.card * H.d := by
  classical
  have hsub : (Finset.univ.filter fun p : TermIdx H ↦ ¬ Disjoint (H.term p.1 p.2).supp S) ⊆
      S.biUnion fun v ↦ Finset.univ.filter fun p : TermIdx H ↦ v ∈ (H.term p.1 p.2).supp := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hp
    obtain ⟨v, hv1, hv2⟩ := hp
    exact Finset.mem_biUnion.mpr ⟨v, hv2, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hv1⟩⟩
  calc (Finset.univ.filter fun p : TermIdx H ↦ ¬ Disjoint (H.term p.1 p.2).supp S).card
      ≤ (S.biUnion fun v ↦ Finset.univ.filter fun p : TermIdx H ↦
          v ∈ (H.term p.1 p.2).supp).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (Finset.univ.filter fun p : TermIdx H ↦ v ∈ (H.term p.1 p.2).supp).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, H.d := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hcard_eq :
            (Finset.univ.filter fun p : TermIdx H ↦ v ∈ (H.term p.1 p.2).supp).card =
            ∑ m : Fin H.M, (Finset.univ.filter fun α : Fin (H.numTerms m) ↦
              v ∈ (H.term m α).supp).card := by
          rw [Finset.card_filter, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.card_filter]
        rw [hcard_eq]
        exact H.degree_le v
    _ = S.card * H.d := by simp

/-- Inductive iterated-commutator norm bound for any operator `B` satisfying
`CommutesOutside H A S B`:
`\|\mathrm{ad}_H^n(B)\| \le \|B\| \prod_{j < n} ((|\mathrm{nonCommTerms}| + |S| d) J + j k d J)`.
-/
theorem norm_iteratedComm_totalOp_le_prod (H : LocalHamiltonian E V) (A : E →L[ℂ] E) :
    ∀ (n : ℕ) (S : Finset V) (B : E →L[ℂ] E), CommutesOutside H A S B →
      ‖iteratedComm H.totalOp n B‖ ≤
        ‖B‖ * ∏ j ∈ Finset.range n,
          ((((nonCommTerms H A).card + S.card * H.d : ℕ) : ℝ) * H.J +
            (j : ℝ) * ((H.k : ℝ) * (H.d : ℝ) * H.J)) := by
  classical
  choose shift hshift using H.shifted_norm_le
  let sh : TermIdx H → E →L[ℂ] E := fun p ↦ (H.term p.1 p.2).op + (shift p.1 p.2 : ℂ) • 1
  have hsh_norm : ∀ p : TermIdx H, ‖sh p‖ ≤ H.J / 2 := fun p ↦ hshift p.1 p.2
  have hopComm_total : ∀ X : E →L[ℂ] E,
      opComm H.totalOp X = ∑ p : TermIdx H, opComm (sh p) X := by
    intro X
    rw [H.totalOp_eq, opComm_sum_left]
    simp_rw [H.groupOp_eq, opComm_sum_left]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    exact (opComm_add_smul_one_left (H.term m α).op X (shift m α : ℂ)).symm
  intro n
  induction n with
  | zero =>
    intro S B _
    simp
  | succ n ih =>
    intro S B hB
    have hstep :
        iteratedComm H.totalOp (n + 1) B = iteratedComm H.totalOp n (opComm H.totalOp B) := by
      have := iteratedComm_add_nat H.totalOp n 1 B
      simpa using this
    rw [hstep, hopComm_total B, iteratedComm_sum_right]
    let active : Finset (TermIdx H) :=
      nonCommTerms H A ∪
        Finset.univ.filter (fun p : TermIdx H ↦ ¬ Disjoint (H.term p.1 p.2).supp S)
    have hzero : ∀ p : TermIdx H, p ∉ active → opComm (sh p) B = 0 := by
      intro p hp
      simp only [active, Finset.mem_union, nonCommTerms, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_not] at hp
      have hcomm : Commute (H.term p.1 p.2).op B := hB p hp.1 hp.2
      rw [show opComm (sh p) B = opComm (H.term p.1 p.2).op B from
        opComm_add_smul_one_left _ _ _]
      exact opComm_eq_zero_of_commute hcomm
    have hsum_active :
        (∑ p : TermIdx H, iteratedComm H.totalOp n (opComm (sh p) B)) =
        ∑ p ∈ active, iteratedComm H.totalOp n (opComm (sh p) B) := by
      refine (Finset.sum_subset (Finset.subset_univ active) fun p _ hp ↦ ?_).symm
      rw [hzero p hp]
      have : ∀ k, iteratedComm H.totalOp k (0 : E →L[ℂ] E) = 0 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk => simp [ihk]
      exact this n
    rw [hsum_active]
    have hcard_active : active.card ≤ (nonCommTerms H A).card + S.card * H.d :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_filter_not_disjoint_le H S) _)
    set base : ℝ := (((nonCommTerms H A).card + S.card * H.d : ℕ) : ℝ) * H.J
    set step : ℝ := (H.k : ℝ) * (H.d : ℝ) * H.J
    have hterm_le : ∀ p ∈ active,
        ‖iteratedComm H.totalOp n (opComm (sh p) B)‖ ≤
          (H.J * ‖B‖) * ∏ j ∈ Finset.range n, (base + ((j + 1 : ℕ) : ℝ) * step) := by
      intro p _
      have hBp : CommutesOutside H A (S ∪ (H.term p.1 p.2).supp) (opComm (sh p) B) := by
        intro q hqA hqDisj
        rw [Finset.disjoint_union_right] at hqDisj
        have hqB : Commute (H.term q.1 q.2).op B := hB q hqA hqDisj.1
        have hqp : Commute (H.term q.1 q.2).op (H.term p.1 p.2).op :=
          H.disjoint_commute q.1 q.2 p.1 p.2 hqDisj.2
        have hqsh : Commute (H.term q.1 q.2).op (sh p) :=
          hqp.add_right ((Commute.one_right _).smul_right _)
        exact commute_opComm hqsh hqB
      have hih := ih (S ∪ (H.term p.1 p.2).supp) (opComm (sh p) B) hBp
      have hnorm_comm : ‖opComm (sh p) B‖ ≤ H.J * ‖B‖ := by
        calc ‖opComm (sh p) B‖ ≤ 2 * ‖sh p‖ * ‖B‖ := norm_opComm_le _ _
          _ ≤ 2 * (H.J / 2) * ‖B‖ := by gcongr; exact hsh_norm p
          _ = H.J * ‖B‖ := by ring
      have hcard_union : (S ∪ (H.term p.1 p.2).supp).card ≤ S.card + H.k :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (H.supp_card_le p.1 p.2) _)
      have hprod_le :
          (∏ j ∈ Finset.range n,
            ((((nonCommTerms H A).card + (S ∪ (H.term p.1 p.2).supp).card * H.d : ℕ) : ℝ) * H.J +
              (j : ℝ) * step)) ≤
          ∏ j ∈ Finset.range n, (base + ((j + 1 : ℕ) : ℝ) * step) := by
        have hJ := H.J_pos.le
        have hprod_eq : (∏ j ∈ Finset.range n, (base + ((j + 1 : ℕ) : ℝ) * step)) =
            ∏ j ∈ Finset.range n, ((base + step) + (j : ℝ) * step) :=
          Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
        rw [hprod_eq]
        have h1 : (((nonCommTerms H A).card +
            (S ∪ (H.term p.1 p.2).supp).card * H.d : ℕ) : ℝ) ≤
            (((nonCommTerms H A).card + S.card * H.d : ℕ) : ℝ) +
            (H.k : ℝ) * (H.d : ℝ) := by
          have hnat : (nonCommTerms H A).card + (S ∪ (H.term p.1 p.2).supp).card * H.d ≤
              (nonCommTerms H A).card + S.card * H.d + H.k * H.d := by
            have := Nat.mul_le_mul_right H.d hcard_union
            rw [add_mul] at this
            omega
          exact_mod_cast hnat
        have h2 : (((nonCommTerms H A).card +
            (S ∪ (H.term p.1 p.2).supp).card * H.d : ℕ) : ℝ) * H.J ≤ base + step := by
          dsimp only [base, step]
          nlinarith
        gcongr
      calc ‖iteratedComm H.totalOp n (opComm (sh p) B)‖
          ≤ ‖opComm (sh p) B‖ * ∏ j ∈ Finset.range n,
              ((((nonCommTerms H A).card + (S ∪ (H.term p.1 p.2).supp).card * H.d : ℕ) : ℝ) * H.J +
                (j : ℝ) * step) := hih
        _ ≤ (H.J * ‖B‖) * ∏ j ∈ Finset.range n, (base + ((j + 1 : ℕ) : ℝ) * step) := by
            refine mul_le_mul hnorm_comm hprod_le ?_ (mul_nonneg H.J_pos.le (norm_nonneg B))
            refine Finset.prod_nonneg fun j _ ↦ ?_
            have hJ := H.J_pos.le
            positivity
    calc ‖∑ p ∈ active, iteratedComm H.totalOp n (opComm (sh p) B)‖
        ≤ ∑ p ∈ active, ‖iteratedComm H.totalOp n (opComm (sh p) B)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ active, (H.J * ‖B‖) * ∏ j ∈ Finset.range n,
            (base + ((j + 1 : ℕ) : ℝ) * step) := Finset.sum_le_sum hterm_le
      _ = (active.card : ℝ) * ((H.J * ‖B‖) *
            ∏ j ∈ Finset.range n, (base + ((j + 1 : ℕ) : ℝ) * step)) := by simp
      _ ≤ (((nonCommTerms H A).card + S.card * H.d : ℕ) : ℝ) *
            ((H.J * ‖B‖) * ∏ j ∈ Finset.range n, (base + ((j + 1 : ℕ) : ℝ) * step)) := by
          have hJ := H.J_pos.le
          have hcast : (active.card : ℝ) ≤ (((nonCommTerms H A).card + S.card * H.d : ℕ) : ℝ) := by
            exact_mod_cast hcard_active
          have hfac : 0 ≤ (H.J * ‖B‖) *
              ∏ j ∈ Finset.range n, (base + ((j + 1 : ℕ) : ℝ) * step) := by
            refine mul_nonneg (mul_nonneg hJ (norm_nonneg B))
              (Finset.prod_nonneg fun j _ ↦ by positivity)
          exact mul_le_mul_of_nonneg_right hcast hfac
      _ = ‖B‖ * (base * ∏ j ∈ Finset.range n, (base + ((j + 1 : ℕ) : ℝ) * step)) := by
          dsimp only [base]
          ring
      _ = ‖B‖ * ∏ j ∈ Finset.range (n + 1), (base + (j : ℝ) * step) := by
          rw [Finset.prod_range_succ']
          simp [mul_comm]

/-- Imaginary-time conjugation bound for a `k`-local Hamiltonian:
for `0 ≤ t ≤ 1 / (2 J k d)` and any `R ≥ (nonCommTerms H A).card * J`,
`‖e^{t H} A e^{-t H}‖ ≤ ‖A‖ * exp (2 * t * R)`. -/
theorem norm_exp_conj_le_of_localHamiltonian (H : LocalHamiltonian E V) (A : E →L[ℂ] E)
    {R t : ℝ} (hR : ((nonCommTerms H A).card : ℝ) * H.J ≤ R)
    (ht0 : 0 ≤ t) (ht1 : t ≤ H.lambda) :
    ‖NormedSpace.exp ((t : ℂ) • H.totalOp) * A * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)‖ ≤
      ‖A‖ * Real.exp (2 * t * R) := by
  have hk : (0 : ℝ) < H.k := Nat.cast_pos.mpr H.k_pos
  have hd : (0 : ℝ) < H.d := Nat.cast_pos.mpr H.d_pos
  have hJ : 0 < H.J := H.J_pos
  set step : ℝ := (H.k : ℝ) * (H.d : ℝ) * H.J
  have hstep_pos : 0 < step := by positivity
  have hR_nonneg : 0 ≤ R := (mul_nonneg (Nat.cast_nonneg _) hJ.le).trans hR
  set α : ℝ := R / step
  have hα_nonneg : 0 ≤ α := div_nonneg hR_nonneg hstep_pos.le
  set x : ℝ := t * step
  have hx0 : 0 ≤ x := mul_nonneg ht0 hstep_pos.le
  have hx1 : x ≤ 1 / 2 := by
    have hlam : H.lambda * step = 1 / 2 := by
      rw [H.lambda_eq]
      dsimp only [step]
      field_simp [hJ.ne', hk.ne', hd.ne']
    calc x = t * step := rfl
      _ ≤ H.lambda * step := mul_le_mul_of_nonneg_right ht1 hstep_pos.le
      _ = 1 / 2 := hlam
  have hxlt : x < 1 := by linarith
  have hhad := exp_conj_hasSum_iteratedComm H.totalOp A (t : ℂ)
  have hterm_bound : ∀ n : ℕ,
      ‖((t : ℂ) ^ n / (n.factorial : ℂ)) • iteratedComm H.totalOp n A‖ ≤
        ‖A‖ * (risingDivFact α n * x ^ n) := by
    intro n
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
      Complex.norm_natCast]
    have hcomm_out : CommutesOutside H A ∅ A := fun _ hp _ ↦ hp
    have hiter := norm_iteratedComm_totalOp_le_prod H A n ∅ A hcomm_out
    simp only [Finset.card_empty, zero_mul, add_zero] at hiter
    have hprod_le :
        (∏ j ∈ Finset.range n, (((nonCommTerms H A).card : ℝ) * H.J + (j : ℝ) * step)) ≤
        step ^ n * ∏ j ∈ Finset.range n, (α + (j : ℝ)) := by
      calc (∏ j ∈ Finset.range n, (((nonCommTerms H A).card : ℝ) * H.J + (j : ℝ) * step))
          ≤ ∏ j ∈ Finset.range n, (R + (j : ℝ) * step) := by
            gcongr with j _
        _ = ∏ j ∈ Finset.range n, (step * (α + (j : ℝ))) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            dsimp only [α]
            field_simp [hstep_pos.ne']
        _ = step ^ n * ∏ j ∈ Finset.range n, (α + (j : ℝ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have h1 : ‖iteratedComm H.totalOp n A‖ ≤
        ‖A‖ * (step ^ n * ∏ j ∈ Finset.range n, (α + (j : ℝ))) :=
      hiter.trans (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg A))
    calc (t ^ n / (n.factorial : ℝ)) * ‖iteratedComm H.totalOp n A‖
        ≤ (t ^ n / (n.factorial : ℝ)) *
            (‖A‖ * (step ^ n * ∏ j ∈ Finset.range n, (α + (j : ℝ)))) := by
          gcongr
      _ = ‖A‖ * (risingDivFact α n * x ^ n) := by
          unfold risingDivFact
          dsimp only [x]
          rw [mul_pow]
          ring
  have hdom : Summable (fun n : ℕ ↦ ‖A‖ * (risingDivFact α n * x ^ n)) :=
    (summable_risingDivFact_mul_pow hα_nonneg hx0 hxlt).mul_left ‖A‖
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖((t : ℂ) ^ n / (n.factorial : ℂ)) • iteratedComm H.totalOp n A‖) :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound
  have hnorm_le :
      ‖NormedSpace.exp ((t : ℂ) • H.totalOp) * A * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)‖ ≤
      ∑' n : ℕ, ‖((t : ℂ) ^ n / (n.factorial : ℂ)) • iteratedComm H.totalOp n A‖ := by
    rw [← hhad.tsum_eq]
    exact norm_tsum_le_tsum_norm hnorm_sum
  calc ‖NormedSpace.exp ((t : ℂ) • H.totalOp) * A * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)‖
      ≤ ∑' n : ℕ, ‖((t : ℂ) ^ n / (n.factorial : ℂ)) • iteratedComm H.totalOp n A‖ := hnorm_le
    _ ≤ ∑' n : ℕ, ‖A‖ * (risingDivFact α n * x ^ n) :=
        Summable.tsum_le_tsum hterm_bound hnorm_sum hdom
    _ = ‖A‖ * ∑' n : ℕ, risingDivFact α n * x ^ n := tsum_mul_left
    _ ≤ ‖A‖ * Real.exp (2 * α * x) :=
        mul_le_mul_of_nonneg_left (tsum_risingDivFact_mul_pow_le_exp hα_nonneg hx0 hx1)
          (norm_nonneg A)
    _ = ‖A‖ * Real.exp (2 * t * R) := by
        congr 2
        dsimp only [α, x]
        field_simp [hstep_pos.ne']

/-- Arad–Kuwahara–Landau (2016) Theorem 2.1 extended to general (possibly non-positive) local
Hamiltonians with `J ≥ 2 \max_h \min_c \|h + c\|` (Section III Eq. (10) and Supplemental
Material Eq. (21)): for `0 ≤ t ≤ \lambda = 1 / (2 J k d)` and any `R` upper-bounding the sum
of strengths of local terms not commuting with `A`,
`\|\Pi_{> \Lambda'} A \Pi_{\le \Lambda}\| \le \|A\| e^{-t(\Lambda' - \Lambda - 2R)}`. -/
theorem norm_highEnergyProj_mul_lowEnergyProj_le_of_le_lambda
    (H : LocalHamiltonian E V) (A : E →L[ℂ] E) {R t : ℝ}
    (hR : ((nonCommTerms H A).card : ℝ) * H.J ≤ R)
    (ht0 : 0 ≤ t) (ht1 : t ≤ H.lambda) (Λ Λ' : ℝ) :
    ‖highEnergyProj H.totalOp Λ' * A * lowEnergyProj H.totalOp Λ‖ ≤
      ‖A‖ * Real.exp (-t * (Λ' - Λ - 2 * R)) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hneg_mul : NormedSpace.exp ((-(t : ℂ)) • H.totalOp) *
      NormedSpace.exp ((t : ℂ) • H.totalOp) = 1 := by
    have hcomm : Commute ((-(t : ℂ)) • H.totalOp) ((t : ℂ) • H.totalOp) :=
      (Commute.refl H.totalOp).smul_left _ |>.smul_right _
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hfactor :
      highEnergyProj H.totalOp Λ' * A * lowEnergyProj H.totalOp Λ =
      (highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)) *
        (NormedSpace.exp ((t : ℂ) • H.totalOp) * A * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)) *
        (NormedSpace.exp ((t : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ) := by
    calc highEnergyProj H.totalOp Λ' * A * lowEnergyProj H.totalOp Λ
        = highEnergyProj H.totalOp Λ' * 1 * A * 1 * lowEnergyProj H.totalOp Λ := by simp
      _ = highEnergyProj H.totalOp Λ' *
            (NormedSpace.exp ((-(t : ℂ)) • H.totalOp) * NormedSpace.exp ((t : ℂ) • H.totalOp)) *
            A *
            (NormedSpace.exp ((-(t : ℂ)) • H.totalOp) * NormedSpace.exp ((t : ℂ) • H.totalOp)) *
            lowEnergyProj H.totalOp Λ := by rw [hneg_mul]
      _ = (highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)) *
            (NormedSpace.exp ((t : ℂ) • H.totalOp) * A * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)) *
            (NormedSpace.exp ((t : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ) := by
            simp only [mul_assoc]
  rw [hfactor]
  have h1 := norm_highEnergyProj_mul_exp_neg_le H.isSelfAdjoint_totalOp ht0 Λ'
  have h2 := norm_exp_conj_le_of_localHamiltonian H A hR ht0 ht1
  have h3 := norm_exp_mul_lowEnergyProj_le H.isSelfAdjoint_totalOp ht0 Λ
  calc ‖(highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)) *
          (NormedSpace.exp ((t : ℂ) • H.totalOp) * A * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)) *
          (NormedSpace.exp ((t : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ)‖
      ≤ ‖highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)‖ *
          ‖NormedSpace.exp ((t : ℂ) • H.totalOp) * A * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)‖ *
          ‖NormedSpace.exp ((t : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ‖ := by
        calc _ ≤ ‖(highEnergyProj H.totalOp Λ' * NormedSpace.exp ((-(t : ℂ)) • H.totalOp)) *
                (NormedSpace.exp ((t : ℂ) • H.totalOp) * A *
                  NormedSpace.exp ((-(t : ℂ)) • H.totalOp))‖ *
              ‖NormedSpace.exp ((t : ℂ) • H.totalOp) * lowEnergyProj H.totalOp Λ‖ := norm_mul_le _ _
          _ ≤ _ := by gcongr; exact norm_mul_le _ _
    _ ≤ Real.exp (-t * Λ') * (‖A‖ * Real.exp (2 * t * R)) * Real.exp (t * Λ) := by
        gcongr
    _ = ‖A‖ * (Real.exp (-t * Λ') * Real.exp (2 * t * R) * Real.exp (t * Λ)) := by ring
    _ = ‖A‖ * Real.exp (-t * (Λ' - Λ - 2 * R)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- Arad–Kuwahara–Landau (2016) Theorem 2.1 at the paper's canonical decay parameter
`\lambda = \frac{1}{2 J k d}` (Section III Eq. (10) and Supplemental Material Eq. (21)):
`\|\Pi_{> \Lambda'} A \Pi_{\le \Lambda}\| \le \|A\| e^{-\lambda(\Lambda' - \Lambda - 2R)}`. -/
theorem norm_highEnergyProj_mul_lowEnergyProj_le (H : LocalHamiltonian E V) (A : E →L[ℂ] E)
    {R : ℝ} (hR : ((nonCommTerms H A).card : ℝ) * H.J ≤ R) (Λ Λ' : ℝ) :
    ‖highEnergyProj H.totalOp Λ' * A * lowEnergyProj H.totalOp Λ‖ ≤
      ‖A‖ * Real.exp (-H.lambda * (Λ' - Λ - 2 * R)) :=
  norm_highEnergyProj_mul_lowEnergyProj_le_of_le_lambda H A hR H.lambda_pos.le le_rfl Λ Λ'

/-- Support-based specialization of the imaginary-time conjugation bound: if `A` commutes with
every local term of `H` whose support is disjoint from `S`, then
`‖e^{\lambda H} A e^{-\lambda H}‖ \le ‖A‖ e^{2 \lambda |S| d J}`. -/
theorem norm_exp_conj_le_of_supp (H : LocalHamiltonian E V)
    (A : E →L[ℂ] E) (S : Finset V)
    (hS : ∀ p : TermIdx H, Disjoint (H.term p.1 p.2).supp S → Commute (H.term p.1 p.2).op A) :
    ‖NormedSpace.exp ((H.lambda : ℂ) • H.totalOp) * A *
        NormedSpace.exp ((-(H.lambda : ℂ)) • H.totalOp)‖ ≤
      ‖A‖ * Real.exp (2 * H.lambda * ((S.card : ℝ) * (H.d : ℝ) * H.J)) := by
  classical
  refine norm_exp_conj_le_of_localHamiltonian H A ?_ H.lambda_pos.le le_rfl
  have hsub : nonCommTerms H A ⊆
      Finset.univ.filter (fun p : TermIdx H ↦ ¬ Disjoint (H.term p.1 p.2).supp S) := by
    intro p hp
    simp only [nonCommTerms, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact fun hdisj ↦ hp (hS p hdisj)
  have hcard : (nonCommTerms H A).card ≤ S.card * H.d :=
    (Finset.card_le_card hsub).trans (card_filter_not_disjoint_le H S)
  have hcast : ((nonCommTerms H A).card : ℝ) ≤ (S.card : ℝ) * (H.d : ℝ) := by
    exact_mod_cast hcard
  nlinarith [H.J_pos]

/-- Support-based specialization of the energy leakage bound: if `A` commutes with every local
term of `H` whose support is disjoint from `S`, then `R = |S| d J` is valid and
`\|\Pi_{> \Lambda'} A \Pi_{\le \Lambda}\| \le \|A\| e^{-\lambda(\Lambda' - \Lambda - 2 |S| d J)}`.
-/
theorem norm_highEnergyProj_mul_lowEnergyProj_le_of_supp (H : LocalHamiltonian E V)
    (A : E →L[ℂ] E) (S : Finset V)
    (hS : ∀ p : TermIdx H, Disjoint (H.term p.1 p.2).supp S → Commute (H.term p.1 p.2).op A)
    (Λ Λ' : ℝ) :
    ‖highEnergyProj H.totalOp Λ' * A * lowEnergyProj H.totalOp Λ‖ ≤
      ‖A‖ * Real.exp (-H.lambda * (Λ' - Λ - 2 * ((S.card : ℝ) * (H.d : ℝ) * H.J))) := by
  classical
  refine norm_highEnergyProj_mul_lowEnergyProj_le H A ?_ Λ Λ'
  have hsub : nonCommTerms H A ⊆
      Finset.univ.filter (fun p : TermIdx H ↦ ¬ Disjoint (H.term p.1 p.2).supp S) := by
    intro p hp
    simp only [nonCommTerms, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact fun hdisj ↦ hp (hS p hdisj)
  have hcard : (nonCommTerms H A).card ≤ S.card * H.d :=
    (Finset.card_le_card hsub).trans (card_filter_not_disjoint_le H S)
  have hcast : ((nonCommTerms H A).card : ℝ) ≤ (S.card : ℝ) * (H.d : ℝ) := by
    exact_mod_cast hcard
  nlinarith [H.J_pos]

end AKLTheorem

end Papers.arxiv_2402_10362

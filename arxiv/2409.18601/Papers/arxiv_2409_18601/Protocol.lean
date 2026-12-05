module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyang Xie, Yuan Zhang, Sheng Zhong, Qun
   Li, "Privacy-Preserving Quantum Annealing for Quadratic Unconstrained Binary Optimization
   (QUBO) Problems", arXiv:2409.18601, https://arxiv.org/abs/2409.18601. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2409_18601.Defs

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.SignType.Basic

/-!
# Privacy-Preserving QUBO Protocol: Correctness, Approximation, and Sampling Analysis

Formal proofs of the algebraic, approximation, permutation-invariance, Bernoulli-sampling,
worked-example, and accuracy-metric properties of the scheme in
`arXiv:2409.18601` (`main.tex` §2, §3, §4.2, §5, and Appendix Algorithms 1–3).

## Main results

- `example_quadForm_eq`, `example_quboObj_optimal`, `example_isQuboMinimizer`,
  `example_unique_minimizer`:
  Verification of the $4 \times 4$ QUBO worked example (`main.tex` §2, L123–143).
- `abs_normalizeMatrix_lt_one`, `normalizeMatrix_ratio_eq`, `signMatrix_normalizeMatrix`,
  `isQuboMinimizer_normalizeMatrix_iff`, `normalizeMatrix_smul`:
  Range, ratio-preservation, sign-preservation, QUBO-optimality invariance, and scale-hiding
  properties of normalization (`main.tex` §3.1, Eq. 1; §4.1, L281).
- `sum_radixDigit_div_pow`, `abs_sub_reconstructTruncated_lt`,
  `abs_quboObj_sub_reconstructTruncated_le`, `reconstructTruncated_digitMatrices_eq`,
  `reconstructTruncated_injective`:
  Telescoping identity, $O(r^{-k})$ approximation bounds, exact terminating reconstruction,
  and injectivity of base-$r$ digit decomposition (`main.tex` §3.1, Eq. 2).
- `recover_digitMatrix_from_sent`, `quboObj_permuteMatrix`,
  `isQuboMinimizer_recoverPermutedSolutions`, `isQuboMinimizer_recoverSolutions`:
  Exact matrix and QUBO-solution recovery under inverse permutations (`main.tex` §3.1–3.2,
  Eqs. 3–5).
- `weightedAverage_mem_Icc`, `sum_geometricWeights_eq`, `weightedAverage_geometric_mem_Icc`,
  `bernoulliVecPMF_marginal_true`, `obtainFinalResultPMF_of_consensus`,
  `prob_argminQubo_le_threshold`, `prob_argminQubo_le_threshold_mono`:
  Validity of the weighted average and geometric weights, coordinate marginals of Bernoulli
  sampling, exact consensus recovery, and exact sample-size probability $1 - (1 - q)^t$ with
  monotonicity in $t$ (`main.tex` §3.2, Eqs. 6–9; §4.2, L341–345).
- `quboMinVal_nonpos`, `quboAccuracy_le_one`, `quboRelError_eq_one_sub_accuracy`,
  `quboRelError_eq_zero_iff`, `quboAccuracy_eq_one_iff`:
  Exact relationships between the accuracy and relative-error metrics (`main.tex` §5, L391–399).
-/

public section

namespace Papers.arxiv_2409_18601

open scoped BigOperators ENNReal NNReal

section WorkedExample

/-- Model matrix $Q$ from the $4 \times 4$ QUBO worked example (`main.tex` §2, L138). -/
def exampleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 6
    | 0, 1 => 0
    | 0, 2 => 5
    | 0, 3 => -9
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => -3
    | 1, 3 => 2
    | 2, 0 => 5
    | 2, 1 => -3
    | 2, 2 => -18
    | 2, 3 => 2
    | 3, 0 => -9
    | 3, 1 => 2
    | 3, 2 => 2
    | 3, 3 => -2

/-- Optimal binary vector $(x_1, x_2, x_3, x_4) = (0, 1, 1, 0)$ for `exampleMatrix`
(`main.tex` §2, L143). -/
def exampleOptimalVec : Fin 4 → Bool
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => false

/-- The quadratic form $x^T Q x$ for `exampleMatrix` expands identically to the polynomial in
`main.tex` §2, L128. -/
theorem example_quadForm_eq (v : Fin 4 → ℝ) :
    dotProduct v (exampleMatrix.mulVec v) =
      6 * v 0 ^ 2 - 18 * v 2 ^ 2 - 2 * v 3 ^ 2 + 10 * v 0 * v 2 - 18 * v 0 * v 3 -
        6 * v 1 * v 2 + 4 * v 1 * v 3 + 4 * v 2 * v 3 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, exampleMatrix, Matrix.of_apply]
  ring

/-- The claimed solution $(0, 1, 1, 0)$ achieves QUBO value $-24$. -/
theorem example_quboObj_optimal :
    quboObj exampleMatrix exampleOptimalVec = -24 := by
  rw [quboObj_eq_dotProduct, example_quadForm_eq]
  simp only [bitVec_apply, exampleOptimalVec, bitToReal_false, bitToReal_true]
  norm_num

/-- The binary vector $(0, 1, 1, 0)$ is a global QUBO minimizer for `exampleMatrix`
(`main.tex` §2, L143). -/
theorem example_isQuboMinimizer :
    IsQuboMinimizer exampleMatrix exampleOptimalVec := by
  rw [isQuboMinimizer_iff]
  intro y
  rw [example_quboObj_optimal, quboObj_eq_dotProduct, example_quadForm_eq]
  simp only [bitVec_apply]
  cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> cases h3 : y 3 <;>
    simp only [bitToReal_false, bitToReal_true] <;> norm_num

/-- Moreover, $(0, 1, 1, 0)$ is the unique global QUBO minimizer for `exampleMatrix`. -/
theorem example_unique_minimizer (y : Fin 4 → Bool) (hy : IsQuboMinimizer exampleMatrix y) :
    y = exampleOptimalVec := by
  have hle : quboObj exampleMatrix y ≤ -24 := by
    simpa [example_quboObj_optimal] using (isQuboMinimizer_iff _ _).mp hy exampleOptimalVec
  rw [quboObj_eq_dotProduct, example_quadForm_eq] at hle
  simp only [bitVec_apply] at hle
  cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> cases h3 : y 3
  all_goals simp only [h0, h1, h2, h3, bitToReal_false, bitToReal_true] at hle
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · funext i; fin_cases i <;> simp [exampleOptimalVec, h0, h1, h2, h3]
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

end WorkedExample

section NormalizationProperties

/-- For any nonzero matrix $Q$ and $\varepsilon > 0$, every entry of $Q^*$ satisfies
$|Q^*[i,j]| \le (1 + \varepsilon)^{-1}$ (`main.tex` §3.1, Eq. 1). -/
theorem abs_normalizeMatrix_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hQ : Q ≠ 0) (hε : 0 < ε) (i j : Fin n) :
    |normalizeMatrix Q ε i j| ≤ (1 + ε)⁻¹ := by
  have hM : 0 < matrixMaxAbs Q := (matrixMaxAbs_pos_iff Q).mpr hQ
  have h1ε : 0 < 1 + ε := by linarith
  rw [normalizeMatrix_apply, abs_div, abs_of_pos (mul_pos h1ε hM)]
  rw [div_le_iff₀ (mul_pos h1ε hM)]
  have hinv : (1 + ε)⁻¹ * ((1 + ε) * matrixMaxAbs Q) = matrixMaxAbs Q := by
    field_simp
  rw [hinv]
  exact abs_le_matrixMaxAbs Q i j

/-- Every entry of the normalized matrix $Q^*$ lies strictly in $(-1, 1)$ when $Q \neq 0$ and
$\varepsilon > 0$ (`main.tex` §3.1, L185–192). -/
theorem abs_normalizeMatrix_lt_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hQ : Q ≠ 0) (hε : 0 < ε) (i j : Fin n) :
    |normalizeMatrix Q ε i j| < 1 := by
  refine lt_of_le_of_lt (abs_normalizeMatrix_le hQ hε i j) ?_
  have h1 : (1 : ℝ) < 1 + ε := by linarith
  exact (inv_lt_one_iff₀.mpr (Or.inr h1))

/-- Normalization preserves proportionality of all pairs of entries (`main.tex` §3.1, L185). -/
theorem normalizeMatrix_ratio_mul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (i j i' j' : Fin n) :
    normalizeMatrix Q ε i j * Q i' j' = Q i j * normalizeMatrix Q ε i' j' := by
  simp only [normalizeMatrix_apply]
  ring

/-- Normalization preserves exact ratios between entries when the denominator entry is nonzero
(`main.tex` §3.1, L185). -/
theorem normalizeMatrix_ratio_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hQ : Q ≠ 0) (hε : 0 < ε) {i j i' j' : Fin n} (hden : Q i' j' ≠ 0) :
    normalizeMatrix Q ε i j / normalizeMatrix Q ε i' j' = Q i j / Q i' j' := by
  have hM : 0 < matrixMaxAbs Q := (matrixMaxAbs_pos_iff Q).mpr hQ
  have hscale : (1 + ε) * matrixMaxAbs Q ≠ 0 := ne_of_gt (mul_pos (by linarith) hM)
  simp only [normalizeMatrix_apply]
  field_simp

/-- Normalization preserves the sign matrix of $Q$ (`main.tex` §4.1, L292). -/
theorem signMatrix_normalizeMatrix {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hQ : Q ≠ 0) (hε : 0 < ε) :
    signMatrix (normalizeMatrix Q ε) = signMatrix Q := by
  have hM : 0 < matrixMaxAbs Q := (matrixMaxAbs_pos_iff Q).mpr hQ
  have hscale : 0 < (1 + ε) * matrixMaxAbs Q := mul_pos (by linarith) hM
  ext i j
  rw [signMatrix_apply, signMatrix_apply, normalizeMatrix_apply, TauCeti.sign_div,
    sign_pos hscale, mul_one]

/-- The QUBO objective scales by $((1 + \varepsilon)\max(Q))^{-1}$ under matrix normalization. -/
theorem quboObj_normalizeMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : Fin n → Bool) :
    quboObj (normalizeMatrix Q ε) x = quboObj Q x / ((1 + ε) * matrixMaxAbs Q) := by
  have hnorm : normalizeMatrix Q ε = (((1 + ε) * matrixMaxAbs Q)⁻¹) • Q := by
    ext i j
    simp [normalizeMatrix_apply, div_eq_inv_mul]
  rw [hnorm, quboObj_smul, div_eq_inv_mul]

/-- Normalization leaves the set of global QUBO minimizers unchanged (`main.tex` §3.1). -/
theorem isQuboMinimizer_normalizeMatrix_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hQ : Q ≠ 0) (hε : 0 < ε) (x : Fin n → Bool) :
    IsQuboMinimizer (normalizeMatrix Q ε) x ↔ IsQuboMinimizer Q x := by
  have hM : 0 < matrixMaxAbs Q := (matrixMaxAbs_pos_iff Q).mpr hQ
  have hscale : 0 < (1 + ε) * matrixMaxAbs Q := mul_pos (by linarith) hM
  rw [isQuboMinimizer_iff, isQuboMinimizer_iff]
  constructor
  · intro h y
    have hy := h y
    rw [quboObj_normalizeMatrix, quboObj_normalizeMatrix] at hy
    exact (div_le_div_iff_of_pos_right hscale).mp hy
  · intro h y
    rw [quboObj_normalizeMatrix, quboObj_normalizeMatrix]
    exact (div_le_div_iff_of_pos_right hscale).mpr (h y)

/-- Positive scalar multiples $c \cdot Q$ ($c > 0$) produce the exact same normalized matrix
$Q^*$, formalizing scale-hiding privacy of Step 1 (`main.tex` §4.1, L281). -/
theorem normalizeMatrix_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    normalizeMatrix (c • Q) ε = normalizeMatrix Q ε := by
  ext i j
  rw [normalizeMatrix_apply, normalizeMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    matrixMaxAbs_smul, abs_of_pos hc]
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hmul : (1 + ε) * (c * matrixMaxAbs Q) = c * ((1 + ε) * matrixMaxAbs Q) := by ring
  rw [hmul, mul_div_mul_left _ _ hc0]

end NormalizationProperties

section RadixDecomposition

private theorem floor_mul_pow_div {r : ℕ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    ⌊y * (r : ℝ) ^ (m + 1)⌋₊ / r = ⌊y * (r : ℝ) ^ m⌋₊ := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hpow : 0 ≤ y * (r : ℝ) ^ m := by positivity
  have hpow1 : 0 ≤ y * (r : ℝ) ^ (m + 1) := by positivity
  have hlower : (r * ⌊y * (r : ℝ) ^ m⌋₊ : ℕ) ≤ ⌊y * (r : ℝ) ^ (m + 1)⌋₊ := by
    refine (Nat.le_floor_iff hpow1).mpr ?_
    calc
      ((r * ⌊y * (r : ℝ) ^ m⌋₊ : ℕ) : ℝ) = (⌊y * (r : ℝ) ^ m⌋₊ : ℝ) * (r : ℝ) := by
        push_cast; ring
      _ ≤ (y * (r : ℝ) ^ m) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hpow) (le_of_lt hrR)
      _ = y * (r : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hupper : ⌊y * (r : ℝ) ^ (m + 1)⌋₊ < r * (⌊y * (r : ℝ) ^ m⌋₊ + 1) := by
    refine (Nat.floor_lt hpow1).mpr ?_
    calc
      y * (r : ℝ) ^ (m + 1) = (y * (r : ℝ) ^ m) * (r : ℝ) := by rw [pow_succ]; ring
      _ < ((⌊y * (r : ℝ) ^ m⌋₊ : ℝ) + 1) * (r : ℝ) :=
        mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hrR
      _ = ((r * (⌊y * (r : ℝ) ^ m⌋₊ + 1) : ℕ) : ℝ) := by push_cast; ring
  have hge : ⌊y * (r : ℝ) ^ m⌋₊ ≤ ⌊y * (r : ℝ) ^ (m + 1)⌋₊ / r :=
    (Nat.le_div_iff_mul_le hr).mpr (by simpa [mul_comm] using hlower)
  have hlt : ⌊y * (r : ℝ) ^ (m + 1)⌋₊ / r < ⌊y * (r : ℝ) ^ m⌋₊ + 1 :=
    (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hupper)
  omega

/-- Exact telescoping representation of a radix-`r` fractional digit as a difference of scaled
floors. -/
theorem radixDigit_cast_eq_sub {r : ℕ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    (radixDigit r y m : ℝ) =
      (⌊y * (r : ℝ) ^ (m + 1)⌋₊ : ℝ) - (r : ℝ) * (⌊y * (r : ℝ) ^ m⌋₊ : ℝ) := by
  rw [radixDigit_eq, abs_of_nonneg hy]
  have hdm := Nat.div_add_mod ⌊y * (r : ℝ) ^ (m + 1)⌋₊ r
  rw [floor_mul_pow_div hr hy m] at hdm
  have hdmR : (r : ℝ) * (⌊y * (r : ℝ) ^ m⌋₊ : ℝ) + ((⌊y * (r : ℝ) ^ (m + 1)⌋₊ % r : ℕ) : ℝ) =
      (⌊y * (r : ℝ) ^ (m + 1)⌋₊ : ℝ) := by
    exact_mod_cast hdm
  linarith

/-- Telescoping identity for the sum of the first `k` radix-`r` fractional digits of $y \in [0, 1)$:
$\sum_{m=1}^k d_r(y, m) / r^m = \lfloor y r^k \rfloor / r^k$. -/
theorem sum_radixDigit_div_pow {r : ℕ} (hr : 0 < r) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (k : ℕ) :
    ∑ m : Fin k, (radixDigit r y m.val : ℝ) / (r : ℝ) ^ (m.val + 1) =
      (⌊y * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr)
  induction k with
  | zero =>
    have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    simp [hfl]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, radixDigit_cast_eq_sub hr hy0 k]
    have hpow : (r : ℝ) ^ (k + 1) = (r : ℝ) ^ k * (r : ℝ) := pow_succ (r : ℝ) k
    rw [hpow]
    field_simp
    ring

private theorem sign_mul_abs_eq (a : ℝ) : (SignType.sign a : ℝ) * |a| = a := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · rw [sign_neg hneg, SignType.coe_neg_one, abs_of_neg hneg]; ring
  · simp
  · rw [sign_pos hpos, SignType.coe_one, abs_of_pos hpos]; ring

/-- Entrywise $r^{-k}$ approximation bound for reconstructing $Q^*$ from its first `k` radix-`r`
digit matrices (`main.tex` §3.1, Eq. 2). -/
theorem abs_sub_reconstructTruncated_lt {n k r : ℕ} (hr : 0 < r)
    {QStar : Matrix (Fin n) (Fin n) ℝ} (hbound : ∀ i j, |QStar i j| < 1) (i j : Fin n) :
    |QStar i j - reconstructTruncated r (digitMatrices QStar r k) i j| < ((r : ℝ) ^ k)⁻¹ := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrk : (0 : ℝ) < (r : ℝ) ^ k := pow_pos hrR k
  rw [reconstructTruncated_apply]
  have hsum :
      ∑ m : Fin k, digitMatrices QStar r k m i j / (r : ℝ) ^ (m.val + 1) =
        (SignType.sign (QStar i j) : ℝ) *
          ((⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k) := by
    calc
      ∑ m : Fin k, digitMatrices QStar r k m i j / (r : ℝ) ^ (m.val + 1)
          = ∑ m : Fin k, (SignType.sign (QStar i j) : ℝ) *
              ((radixDigit r (QStar i j) m.val : ℝ) / (r : ℝ) ^ (m.val + 1)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp only [digitMatrices_apply, digitMatrix_apply, mul_div_assoc]
      _ = (SignType.sign (QStar i j) : ℝ) *
            ∑ m : Fin k, (radixDigit r (QStar i j) m.val : ℝ) / (r : ℝ) ^ (m.val + 1) := by
            rw [Finset.mul_sum]
      _ = (SignType.sign (QStar i j) : ℝ) *
            ∑ m : Fin k, (radixDigit r |QStar i j| m.val : ℝ) / (r : ℝ) ^ (m.val + 1) := by
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [radixDigit_abs]
      _ = (SignType.sign (QStar i j) : ℝ) *
            ((⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k) := by
            rw [sum_radixDigit_div_pow hr (abs_nonneg _) (hbound i j) k]
  rw [hsum]
  have hdiff : QStar i j - (SignType.sign (QStar i j) : ℝ) *
      ((⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k) =
      (SignType.sign (QStar i j) : ℝ) *
        (|QStar i j| - (⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k) := by
    rw [mul_sub, sign_mul_abs_eq]
  rw [hdiff, abs_mul]
  have hsgn : |(SignType.sign (QStar i j) : ℝ)| ≤ 1 := by
    rcases SignType.trichotomy (SignType.sign (QStar i j)) with h | h | h <;> rw [h] <;> norm_num
  have hnonneg : 0 ≤ |QStar i j| - (⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k := by
    rw [sub_nonneg, div_le_iff₀ hrk]
    exact Nat.floor_le (by positivity)
  have hlt : |QStar i j| - (⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k < ((r : ℝ) ^ k)⁻¹ := by
    rw [inv_eq_one_div, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hrk]
    simpa [add_comm] using Nat.lt_floor_add_one (|QStar i j| * (r : ℝ) ^ k)
  rw [abs_of_nonneg hnonneg]
  calc
    |(SignType.sign (QStar i j) : ℝ)| *
        (|QStar i j| - (⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k)
      ≤ 1 * (|QStar i j| - (⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hsgn hnonneg
    _ < ((r : ℝ) ^ k)⁻¹ := by simpa using hlt

/-- Quadratic-form approximation bound for the `k`-digit radix-`r` truncation:
$|x^T Q^* x - \sum_{m=1}^k r^{-m} (x^T M_m x)| \le n^2 / r^k$. -/
theorem abs_quboObj_sub_reconstructTruncated_le {n k r : ℕ} (hr : 0 < r)
    {QStar : Matrix (Fin n) (Fin n) ℝ} (hbound : ∀ i j, |QStar i j| < 1) (x : Fin n → Bool) :
    |quboObj QStar x - quboObj (reconstructTruncated r (digitMatrices QStar r k)) x| ≤
      (n : ℝ) ^ 2 / (r : ℝ) ^ k := by
  rw [← quboObj_sub, quboObj_eq_sum]
  calc
    |∑ i : Fin n, ∑ j : Fin n,
        bitToReal (x i) * (QStar - reconstructTruncated r (digitMatrices QStar r k)) i j *
          bitToReal (x j)|
      ≤ ∑ i : Fin n, |∑ j : Fin n,
          bitToReal (x i) * (QStar - reconstructTruncated r (digitMatrices QStar r k)) i j *
            bitToReal (x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          |bitToReal (x i) * (QStar - reconstructTruncated r (digitMatrices QStar r k)) i j *
            bitToReal (x j)| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((r : ℝ) ^ k)⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (bitToReal_nonneg _),
            abs_of_nonneg (bitToReal_nonneg _), Matrix.sub_apply]
          set d := |QStar i j - reconstructTruncated r (digitMatrices QStar r k) i j|
          have hd0 : 0 ≤ d := abs_nonneg _
          have h1 : bitToReal (x i) * d ≤ 1 * d :=
            mul_le_mul_of_nonneg_right (bitToReal_le_one (x i)) hd0
          have h2 : bitToReal (x i) * d * bitToReal (x j) ≤ d * 1 :=
            mul_le_mul (by simpa using h1) (bitToReal_le_one (x j)) (bitToReal_nonneg (x j)) hd0
          exact le_trans (by simpa using h2)
            (le_of_lt (abs_sub_reconstructTruncated_lt hr hbound i j))
    _ = (n : ℝ) ^ 2 / (r : ℝ) ^ k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [div_eq_mul_inv]
          ring

/-- Exact reconstruction of $Q^*$ when every entry terminates within `k` base-`r` fractional
digits (`main.tex` §3, L170–174). -/
theorem reconstructTruncated_digitMatrices_eq {n k r : ℕ} (hr : 0 < r)
    {QStar : Matrix (Fin n) (Fin n) ℝ} (hbound : ∀ i j, |QStar i j| < 1)
    (hterm : ∀ i j, ∃ N : ℕ, |QStar i j| * (r : ℝ) ^ k = N) :
    reconstructTruncated r (digitMatrices QStar r k) = QStar := by
  have hrk : (r : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (ne_of_gt hr))
  ext i j
  rw [reconstructTruncated_apply]
  rcases hterm i j with ⟨N, hN⟩
  have hsum :
      ∑ m : Fin k, digitMatrices QStar r k m i j / (r : ℝ) ^ (m.val + 1) =
        (SignType.sign (QStar i j) : ℝ) *
          ((⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k) := by
    calc
      ∑ m : Fin k, digitMatrices QStar r k m i j / (r : ℝ) ^ (m.val + 1)
          = (SignType.sign (QStar i j) : ℝ) *
              ∑ m : Fin k, (radixDigit r |QStar i j| m.val : ℝ) / (r : ℝ) ^ (m.val + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp only [digitMatrices_apply, digitMatrix_apply, radixDigit_abs, mul_div_assoc]
      _ = (SignType.sign (QStar i j) : ℝ) *
            ((⌊|QStar i j| * (r : ℝ) ^ k⌋₊ : ℝ) / (r : ℝ) ^ k) := by
            rw [sum_radixDigit_div_pow hr (abs_nonneg _) (hbound i j) k]
  rw [hsum, hN, Nat.floor_natCast, ← hN, mul_div_cancel_right₀ _ hrk, sign_mul_abs_eq]

private theorem nat_base_rep_injective {r : ℕ} (hr : 2 ≤ r) :
    ∀ {k : ℕ} {d₁ d₂ : Fin k → ℕ}, (∀ m, d₁ m < r) → (∀ m, d₂ m < r) →
      (∑ m : Fin k, d₁ m * r ^ (k - 1 - m.val) = ∑ m : Fin k, d₂ m * r ^ (k - 1 - m.val)) →
      d₁ = d₂
  | 0, d₁, d₂, _, _, _ => by
    funext m
    exact Fin.elim0 m
  | k + 1, d₁, d₂, hd₁, hd₂, hsum => by
    have hsplit : ∀ d : Fin (k + 1) → ℕ,
        ∑ m : Fin (k + 1), d m * r ^ (k - m.val) =
          r * (∑ m : Fin k, d m.castSucc * r ^ (k - 1 - m.val)) + d (Fin.last k) := by
      intro d
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : k - m.val = (k - 1 - m.val) + 1 := by omega
      rw [hm, pow_succ]
      ring
    have heq : r * (∑ m : Fin k, d₁ m.castSucc * r ^ (k - 1 - m.val)) + d₁ (Fin.last k) =
        r * (∑ m : Fin k, d₂ m.castSucc * r ^ (k - 1 - m.val)) + d₂ (Fin.last k) := by
      simpa [hsplit] using hsum
    have hr0 : 0 < r := by omega
    have hmod : d₁ (Fin.last k) = d₂ (Fin.last k) := by
      have h1 := congrArg (· % r) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (hd₁ _),
        Nat.mod_eq_of_lt (hd₂ _)] at h1
      exact h1
    have hdiv : ∑ m : Fin k, d₁ m.castSucc * r ^ (k - 1 - m.val) =
        ∑ m : Fin k, d₂ m.castSucc * r ^ (k - 1 - m.val) := by
      have h1 := congrArg (· / r) heq
      rw [Nat.mul_add_div hr0, Nat.mul_add_div hr0, Nat.div_eq_of_lt (hd₁ _),
        Nat.div_eq_of_lt (hd₂ _), add_zero, add_zero] at h1
      exact h1
    have hinit := nat_base_rep_injective hr (fun m ↦ hd₁ m.castSucc) (fun m ↦ hd₂ m.castSucc) hdiv
    funext m
    refine Fin.lastCases hmod (fun i ↦ congrFun hinit i) m

/-- Injectivity of `reconstructTruncated` on valid base-`r` ($r \ge 2$) signed digit-matrix tuples:
recovering the `k`-digit truncated matrix $Q^*_k = \sum_{m=1}^k r^{-m} M_m$ is equivalent to
recovering the ordered tuple $(M_1, \dots, M_k)$. -/
theorem reconstructTruncated_injective {n k r : ℕ} (hr : 2 ≤ r)
    {M₁ M₂ : Fin k → Matrix (Fin n) (Fin n) ℝ}
    (hM₁ : ∀ i j, ∃ (s : SignType) (d : Fin k → ℕ),
      (∀ m, d m < r) ∧ ∀ m, M₁ m i j = (s : ℝ) * (d m : ℝ))
    (hM₂ : ∀ i j, ∃ (s : SignType) (d : Fin k → ℕ),
      (∀ m, d m < r) ∧ ∀ m, M₂ m i j = (s : ℝ) * (d m : ℝ))
    (heq : reconstructTruncated r M₁ = reconstructTruncated r M₂) :
    M₁ = M₂ := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEntry : ∀ i j m, M₁ m i j = M₂ m i j := by
    intro i j
    rcases hM₁ i j with ⟨s₁, d₁, hd₁, hval₁⟩
    rcases hM₂ i j with ⟨s₂, d₂, hd₂, hval₂⟩
    have hij := congrFun (congrFun heq i) j
    rw [reconstructTruncated_apply, reconstructTruncated_apply] at hij
    have hscale := congrArg (· * (r : ℝ) ^ k) hij
    have hrewrite : ∀ (M : Fin k → Matrix (Fin n) (Fin n) ℝ) (s : SignType) (d : Fin k → ℕ),
        (∀ m, M m i j = (s : ℝ) * (d m : ℝ)) →
        (∑ m : Fin k, M m i j / (r : ℝ) ^ (m.val + 1)) * (r : ℝ) ^ k =
          (s : ℝ) * ((∑ m : Fin k, d m * r ^ (k - 1 - m.val) : ℕ) : ℝ) := by
      intro M s d hval
      rw [Finset.sum_mul, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hval m, Nat.cast_mul, Nat.cast_pow]
      have hexp : k = (m.val + 1) + (k - 1 - m.val) := by omega
      have hpowk : (r : ℝ) ^ k = (r : ℝ) ^ (m.val + 1) * (r : ℝ) ^ (k - 1 - m.val) := by
        rw [← pow_add, ← hexp]
      rw [hpowk]
      have hpm : (r : ℝ) ^ (m.val + 1) ≠ 0 := pow_ne_zero _ hr0
      field_simp
    rw [hrewrite M₁ s₁ d₁ hval₁, hrewrite M₂ s₂ d₂ hval₂] at hscale
    set N₁ : ℕ := ∑ m : Fin k, d₁ m * r ^ (k - 1 - m.val)
    set N₂ : ℕ := ∑ m : Fin k, d₂ m * r ^ (k - 1 - m.val)
    have hcases : (s₁ : ℝ) * (N₁ : ℝ) = 0 ∨ (s₁ = s₂ ∧ N₁ = N₂) := by
      by_cases h0 : (s₁ : ℝ) * (N₁ : ℝ) = 0
      · exact Or.inl h0
      · right
        have hs₁0 : s₁ ≠ 0 := by intro hs; apply h0; simp [hs]
        have hN₁0 : N₁ ≠ 0 := by intro hN; apply h0; simp [hN]
        have hN₁pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₁0)
        have h2ne : (s₂ : ℝ) * (N₂ : ℝ) ≠ 0 := hscale ▸ h0
        have hs₂0 : s₂ ≠ 0 := by intro hs; apply h2ne; simp [hs]
        have hN₂0 : N₂ ≠ 0 := by intro hN; apply h2ne; simp [hN]
        have hN₂pos : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₂0)
        have habs : (N₁ : ℝ) = (N₂ : ℝ) := by
          have habs' := congrArg abs hscale
          rw [abs_mul, abs_mul, abs_of_pos hN₁pos, abs_of_pos hN₂pos] at habs'
          have ha1 : |(s₁ : ℝ)| = 1 := by
            rcases SignType.trichotomy s₁ with h | h | h
            · rw [h]; norm_num
            · exact absurd h hs₁0
            · rw [h]; norm_num
          have ha2 : |(s₂ : ℝ)| = 1 := by
            rcases SignType.trichotomy s₂ with h | h | h
            · rw [h]; norm_num
            · exact absurd h hs₂0
            · rw [h]; norm_num
          simpa [ha1, ha2] using habs'
        have hNeq : N₁ = N₂ := Nat.cast_injective habs
        rw [hNeq] at hscale
        have hsEqR : (s₁ : ℝ) = (s₂ : ℝ) := mul_right_cancel₀ (ne_of_gt hN₂pos) hscale
        have hsEq : s₁ = s₂ := by
          rcases SignType.trichotomy s₁ with h1 | h1 | h1 <;>
            rcases SignType.trichotomy s₂ with h2 | h2 | h2 <;>
            simp [h1, h2] at hsEqR ⊢ <;> norm_num at hsEqR
        exact ⟨hsEq, hNeq⟩
    intro m
    rw [hval₁ m, hval₂ m]
    rcases hcases with h0 | ⟨hs, hN⟩
    · have h0' : (s₂ : ℝ) * (N₂ : ℝ) = 0 := hscale.symm.trans h0
      have hz1 : (s₁ : ℝ) * (d₁ m : ℝ) = 0 := by
        rcases mul_eq_zero.mp h0 with hs1 | hN1
        · simp [hs1]
        · have hN1nat : N₁ = 0 := Nat.cast_eq_zero.mp hN1
          have hterm0 : d₁ m * r ^ (k - 1 - m.val) = 0 :=
            (Finset.sum_eq_zero_iff.mp hN1nat) m (Finset.mem_univ m)
          have hd0 : d₁ m = 0 :=
            (mul_eq_zero.mp hterm0).resolve_right (pow_ne_zero _ (by omega))
          simp [hd0]
      have hz2 : (s₂ : ℝ) * (d₂ m : ℝ) = 0 := by
        rcases mul_eq_zero.mp h0' with hs2 | hN2
        · simp [hs2]
        · have hN2nat : N₂ = 0 := Nat.cast_eq_zero.mp hN2
          have hterm0 : d₂ m * r ^ (k - 1 - m.val) = 0 :=
            (Finset.sum_eq_zero_iff.mp hN2nat) m (Finset.mem_univ m)
          have hd0 : d₂ m = 0 :=
            (mul_eq_zero.mp hterm0).resolve_right (pow_ne_zero _ (by omega))
          simp [hd0]
      rw [hz1, hz2]
    · have hd := nat_base_rep_injective hr hd₁ hd₂ hN
      rw [hs, hd]
  funext m
  ext i j
  exact hEntry i j m

end RadixDecomposition

section PermutationAndRecovery

/-- Applying the true inverse recovery key $(\sigma', (\sigma_{\sigma'(j)}^{-1})_j)$ to the sent
matrices $M^\sigma_{\sigma'(1)}, \dots, M^\sigma_{\sigma'(k)}$ recovers the original digit
matrices $M_1, \dots, M_k$ (`main.tex` §3, L174). -/
theorem recover_digitMatrix_from_sent {n k : ℕ} {α : Type*}
    (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n))
    (M : Fin k → Matrix (Fin n) (Fin n) α) :
    applyRecoveryKey (sendMatrices σ' σ M) (σ', fun j ↦ (σ (σ' j))⁻¹) = M := by
  funext m
  simp only [applyRecoveryKey_apply, sendMatrices_apply, Equiv.apply_symm_apply,
    permuteMatrix_inv_self]

/-- Simultaneous row/column matrix permutation conjugates the QUBO objective by the inverse
coordinate permutation (`main.tex` §3.2, Eq. 5, L231–234). -/
theorem quboObj_permuteMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Bool) :
    quboObj (permuteMatrix σ M) u = quboObj M (fun i ↦ u (σ.symm i)) := by
  simp only [quboObj_eq_sum, permuteMatrix_apply]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  refine Fintype.sum_equiv σ _ _ fun j ↦ ?_
  simp

/-- A binary vector `u` minimizes the permuted QUBO `permuteMatrix σ M` if and only if
`fun i ↦ u (σ.symm i)` minimizes `M`. -/
theorem isQuboMinimizer_permuteMatrix_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Bool) :
    IsQuboMinimizer (permuteMatrix σ M) u ↔ IsQuboMinimizer M (fun i ↦ u (σ.symm i)) := by
  rw [isQuboMinimizer_iff, isQuboMinimizer_iff]
  constructor
  · intro hu y
    have hy := hu (fun j ↦ y (σ j))
    rw [quboObj_permuteMatrix, quboObj_permuteMatrix] at hy
    simpa using hy
  · intro hu y
    rw [quboObj_permuteMatrix, quboObj_permuteMatrix]
    exact hu (fun i ↦ y (σ.symm i))

/-- Step 1a correctness (`main.tex` §3.2, Eq. 4, L225–229): if the server returns optimal solutions
for $M_{\sigma'(1)}^\sigma, \dots, M_{\sigma'(k)}^\sigma$, reordering by $(\sigma')^{-1}$ yields
optimal solutions for $M_1^\sigma, \dots, M_k^\sigma$. -/
theorem isQuboMinimizer_recoverPermutedSolutions {n k : ℕ}
    (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n))
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ) (vSent : Fin k → Fin n → Bool)
    (hopt : ∀ j : Fin k, IsQuboMinimizer (sendMatrices σ' σ M j) (vSent j)) (m : Fin k) :
    IsQuboMinimizer (permuteMatrix (σ m) (M m)) (recoverPermutedSolutions σ' vSent m) := by
  have h := hopt (σ'.symm m)
  simpa [sendMatrices_apply, recoverPermutedSolutions_apply] using h

/-- Step 1b correctness (`main.tex` §3.2, Eq. 5, L231–235): inverting $\sigma'$ and $\sigma_1,
\dots, \sigma_k$ recovers optimal solutions for the unpermuted digit matrices
$M_1, \dots, M_k$. -/
theorem isQuboMinimizer_recoverSolutions {n k : ℕ}
    (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n))
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ) (vSent : Fin k → Fin n → Bool)
    (hopt : ∀ j : Fin k, IsQuboMinimizer (sendMatrices σ' σ M j) (vSent j)) (m : Fin k) :
    IsQuboMinimizer (M m) (recoverSolutions σ' σ vSent m) := by
  have hperm := isQuboMinimizer_recoverPermutedSolutions σ' σ M vSent hopt m
  rw [recoverSolutions_eq_comp]
  exact (isQuboMinimizer_permuteMatrix_iff (σ m) (M m)
    (recoverPermutedSolutions σ' vSent m)).mp hperm

end PermutationAndRecovery

section WeightedAverageAndSampling

/-- For any nonnegative weight vector with positive total weight, every coordinate of the weighted
average $\tilde{x}$ lies in $[0, 1]$ and defines a valid Bernoulli parameter (`main.tex` §3.2,
Eqs. 6 & 8). -/
theorem weightedAverage_mem_Icc {n k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ m, 0 ≤ w m) (hsum : 0 < ∑ m : Fin k, w m) (v : Fin k → Fin n → Bool) (i : Fin n) :
    weightedAverage w v i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [weightedAverage_apply, Set.mem_Icc]
  constructor
  · exact div_nonneg
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw m) (bitToReal_nonneg _))
      (le_of_lt hsum)
  · rw [div_le_one hsum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    calc
      w m * bitToReal (v m i) ≤ w m * 1 := mul_le_mul_of_nonneg_left (bitToReal_le_one _) (hw m)
      _ = w m := mul_one _

/-- Every entry of the default geometric weight vector $w[m] = r^{-m}$ is strictly positive for
$r > 0$ (`main.tex` §3.2, Eq. 7). -/
theorem geometricWeights_pos {r k : ℕ} (hr : 0 < r) (m : Fin k) :
    0 < geometricWeights r k m := by
  rw [geometricWeights_apply]
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  positivity

/-- The sum of the default geometric weights is strictly positive when $r > 0$ and $k > 0$. -/
theorem sum_geometricWeights_pos {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    0 < ∑ m : Fin k, geometricWeights r k m := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun m _ ↦ geometricWeights_pos hr m) hne

/-- Closed form for the total geometric weight:
$\sum_{m=1}^k r^{-m} = (1 - r^{-k}) / (r - 1)$ for $r \ge 2$. -/
theorem sum_geometricWeights_eq {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    ∑ m : Fin k, geometricWeights r k m = (1 - ((r : ℝ) ^ k)⁻¹) / ((r : ℝ) - 1) := by
  have hrR : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hsub : (r : ℝ) - 1 ≠ 0 := by linarith
  have hsub' : (1 : ℝ) - (r : ℝ) ≠ 0 := by linarith
  have hinv_ne : ((r : ℝ)⁻¹) ≠ 1 := by
    intro h
    have := congrArg (· * (r : ℝ)) h
    field_simp at this
    linarith
  calc
    ∑ m : Fin k, geometricWeights r k m
        = ∑ m : Fin k, ((r : ℝ) ^ (m.val + 1))⁻¹ := by
          refine Finset.sum_congr rfl fun m _ ↦ geometricWeights_apply r k m
    _ = ∑ m ∈ Finset.range k, (r : ℝ)⁻¹ * ((r : ℝ)⁻¹) ^ m := by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ ((r : ℝ) ^ (m + 1))⁻¹)]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [pow_succ', mul_inv, inv_pow]
    _ = (r : ℝ)⁻¹ * ∑ m ∈ Finset.range k, ((r : ℝ)⁻¹) ^ m := by rw [Finset.mul_sum]
    _ = (r : ℝ)⁻¹ * ((((r : ℝ)⁻¹) ^ k - 1) / ((r : ℝ)⁻¹ - 1)) := by
          rw [geom_sum_eq hinv_ne]
    _ = (1 - ((r : ℝ) ^ k)⁻¹) / ((r : ℝ) - 1) := by
          rw [inv_pow]
          field_simp
          ring

/-- With the default geometric weights $w[m] = r^{-m}$ ($r > 0, k > 0$), the weighted average
$\tilde{x}$ always lies in $[0, 1]^n$. -/
theorem weightedAverage_geometric_mem_Icc {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (v : Fin k → Fin n → Bool) (i : Fin n) :
    weightedAverage (geometricWeights r k) v i ∈ Set.Icc (0 : ℝ) 1 :=
  weightedAverage_mem_Icc (fun m ↦ le_of_lt (geometricWeights_pos hr m))
    (sum_geometricWeights_pos hr hk) v i

/-- Consensus property: if all recovered digit-matrix solutions equal the same binary vector
`xStar`, then the weighted average equals `bitVec xStar`. -/
theorem weightedAverage_const {n k : ℕ} {w : Fin k → ℝ} (hsum : ∑ m : Fin k, w m ≠ 0)
    (xStar : Fin n → Bool) :
    weightedAverage w (fun _ ↦ xStar) = bitVec xStar := by
  funext i
  rw [weightedAverage_apply, bitVec_apply, ← Finset.sum_mul, mul_div_cancel_left₀ _ hsum]

/-- Coordinate marginal of `bernoulliVecPMF`: $\Pr[X[i] = 1] = p[i]$ (`main.tex` §3.2, Eq. 8,
L257). -/
theorem bernoulliVecPMF_marginal_true {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i : Fin n, p i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    ((bernoulliVecPMF p hp).map (fun x ↦ x i) true).toReal = p i := by
  rw [bernoulliVecPMF_map_eval, Cslib.Probability.PMF.coin_apply_toReal]
  rfl

/-- A `{0, 1}`-valued parameter vector `bitVec xStar` induces the point-mass distribution
`PMF.pure xStar`. -/
theorem bernoulliVecPMF_of_bitVec {n : ℕ} (xStar : Fin n → Bool)
    (hp : ∀ i : Fin n, bitVec xStar i ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliVecPMF (bitVec xStar) hp = PMF.pure xStar := by
  ext x
  rw [bernoulliVecPMF_apply, PMF.pure_apply]
  by_cases hx : x = xStar
  · subst hx
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Cslib.Probability.PMF.coin_apply]
    cases hxi : x i <;> simp [bitVec_apply, hxi]
  · rw [ite_eq_right hx]
    have hex : ∃ i : Fin n, x i ≠ xStar i := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Cslib.Probability.PMF.coin_apply]
    cases hxi : x i <;> cases hxs : xStar i <;> simp [bitVec_apply, hxi, hxs] at hi ⊢

/-- Exact consensus recovery: if all unpermuted server solutions agree on `xStar`, Algorithm 2
outputs `xStar` with probability `1`. -/
theorem obtainFinalResultPMF_of_consensus {n k t : ℕ} (ht : 0 < t)
    (Q : Matrix (Fin n) (Fin n) ℝ) {w : Fin k → ℝ} (hsum : ∑ m : Fin k, w m ≠ 0)
    (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n))
    (vSent : Fin k → Fin n → Bool) (xStar : Fin n → Bool)
    (hcons : ∀ m : Fin k, recoverSolutions σ' σ vSent m = xStar)
    (havg : ∀ i : Fin n, weightedAverage w (recoverSolutions σ' σ vSent) i ∈ Set.Icc (0 : ℝ) 1) :
    obtainFinalResultPMF ht Q w σ' σ vSent havg = PMF.pure xStar := by
  have hrec : recoverSolutions σ' σ vSent = fun _ ↦ xStar := funext hcons
  have havgEq : weightedAverage w (recoverSolutions σ' σ vSent) = bitVec xStar := by
    rw [hrec, weightedAverage_const hsum xStar]
  have hbitIcc : ∀ i : Fin n, bitVec xStar i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    rw [bitVec_apply]
    exact ⟨bitToReal_nonneg _, bitToReal_le_one _⟩
  have hbern : bernoulliVecPMF (weightedAverage w (recoverSolutions σ' σ vSent)) havg =
      PMF.pure xStar := by
    rw [← bernoulliVecPMF_of_bitVec xStar hbitIcc]
    ext x
    simp only [bernoulliVecPMF_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Cslib.Probability.PMF.coin_apply, congrFun havgEq i]
  have hiid : sampleCandidatesPMF (weightedAverage w (recoverSolutions σ' σ vSent)) havg t =
      PMF.pure (fun _ : Fin t ↦ xStar) := by
    rw [sampleCandidatesPMF_eq, hbern]
    ext s
    rw [Cslib.Probability.PMF.iid_apply, PMF.pure_apply]
    by_cases hs : s = fun _ ↦ xStar
    · subst hs
      simp
    · rw [ite_eq_right hs]
      have hex : ∃ l : Fin t, s l ≠ xStar := by
        by_contra hall
        push Not at hall
        exact hs (funext hall)
      rcases hex with ⟨l, hl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [PMF.pure_apply, hl])
  rw [obtainFinalResultPMF_eq, hiid, PMF.pure_map]
  rcases argminQubo_mem_range ht Q (fun _ : Fin t ↦ xStar) with ⟨_, hl⟩
  rw [hl]

/-- Exact probability that the minimum over `t > 0` i.i.d. samples achieves QUBO objective
$\le \theta$: $\Pr[\min_{\ell \le t} X_\ell^T Q X_\ell \le \theta] = 1 - (1 - q)^t$, where
$q = \Pr[X^T Q X \le \theta]$ (`main.tex` §4.2, L341–342). -/
theorem prob_argminQubo_le_threshold {n t : ℕ} (ht : 0 < t)
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ : PMF (Fin n → Bool)) (θ : ℝ) :
    (((Cslib.Probability.PMF.iid μ t).map (argminQubo ht Q)).toOuterMeasure
        {x : Fin n → Bool | quboObj Q x ≤ θ}).toReal =
      1 - (1 - (μ.toOuterMeasure {x : Fin n → Bool | quboObj Q x ≤ θ}).toReal) ^ t := by
  classical
  set A : Set (Fin n → Bool) := {x | quboObj Q x ≤ θ}
  set B : Set (Fin t → Fin n → Bool) := {s | quboObj Q (argminQubo ht Q s) ≤ θ}
  have hpre : argminQubo ht Q ⁻¹' A = B := rfl
  rw [PMF.toOuterMeasure_map_apply, hpre]
  have hBcompl : Bᶜ = {s : Fin t → Fin n → Bool | ∀ l : Fin t, s l ∈ Aᶜ} := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, B, A, quboObj_argminQubo_le_iff]
    push Not
    rfl
  have hsum_A : μ.toOuterMeasure A + μ.toOuterMeasure Aᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
    rw [← Finset.sum_add_distrib]
    calc
      ∑ x : Fin n → Bool, (A.indicator (fun a ↦ μ a) x + Aᶜ.indicator (fun a ↦ μ a) x)
          = ∑ x : Fin n → Bool, μ x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x ∈ A <;> simp [hx]
      _ = 1 := by simpa [tsum_fintype] using μ.tsum_coe
  have hsum_B : (Cslib.Probability.PMF.iid μ t).toOuterMeasure B +
      (Cslib.Probability.PMF.iid μ t).toOuterMeasure Bᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
    rw [← Finset.sum_add_distrib]
    calc
      ∑ s : Fin t → Fin n → Bool,
          (B.indicator (fun a ↦ Cslib.Probability.PMF.iid μ t a) s +
            Bᶜ.indicator (fun a ↦ Cslib.Probability.PMF.iid μ t a) s)
          = ∑ s : Fin t → Fin n → Bool, Cslib.Probability.PMF.iid μ t s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hs : s ∈ B <;> simp [hs]
      _ = 1 := by simpa [tsum_fintype] using (Cslib.Probability.PMF.iid μ t).tsum_coe
  have hBc_pow : (Cslib.Probability.PMF.iid μ t).toOuterMeasure Bᶜ = (μ.toOuterMeasure Aᶜ) ^ t := by
    rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
    have hlhs :
        ∑ s : Fin t → Fin n → Bool, Bᶜ.indicator (fun a ↦ Cslib.Probability.PMF.iid μ t a) s =
          ∑ s : Fin t → Fin n → Bool, ∏ l : Fin t, Aᶜ.indicator (fun a ↦ μ a) (s l) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hBcompl]
      by_cases hs : ∀ l : Fin t, s l ∈ Aᶜ
      · rw [Set.indicator_of_mem hs, Cslib.Probability.PMF.iid_apply]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [Set.indicator_of_mem (hs l)]
      · rw [Set.indicator_of_notMem hs]
        push Not at hs
        rcases hs with ⟨l, hl⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ l) (Set.indicator_of_notMem hl (fun a ↦ μ a))
    rw [hlhs, ← Fintype.prod_sum]
    simp [Finset.prod_const, Finset.card_univ]
  have hAc_real : (μ.toOuterMeasure Aᶜ).toReal = 1 - (μ.toOuterMeasure A).toReal := by
    have h1 := congrArg ENNReal.toReal hsum_A
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), ENNReal.toReal_one] at h1
    linarith
  have hB_real : ((Cslib.Probability.PMF.iid μ t).toOuterMeasure B).toReal =
      1 - ((Cslib.Probability.PMF.iid μ t).toOuterMeasure Bᶜ).toReal := by
    have h1 := congrArg ENNReal.toReal hsum_B
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), ENNReal.toReal_one] at h1
    linarith
  rw [hB_real, hBc_pow, ENNReal.toReal_pow, hAc_real]

/-- Sample-size monotonicity (`main.tex` §4.2, L341–342): increasing the number of i.i.d. samples
$t$ monotonically increases the probability of finding a binary vector with QUBO objective
$\le \theta$. -/
theorem prob_argminQubo_le_threshold_mono {n t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂)
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ : PMF (Fin n → Bool)) (θ : ℝ) :
    (((Cslib.Probability.PMF.iid μ t₁).map (argminQubo ht₁ Q)).toOuterMeasure
        {x : Fin n → Bool | quboObj Q x ≤ θ}).toReal ≤
      (((Cslib.Probability.PMF.iid μ t₂).map (argminQubo (lt_of_lt_of_le ht₁ hle) Q)).toOuterMeasure
        {x : Fin n → Bool | quboObj Q x ≤ θ}).toReal := by
  rw [prob_argminQubo_le_threshold ht₁, prob_argminQubo_le_threshold (lt_of_lt_of_le ht₁ hle)]
  have hq0 : 0 ≤ (μ.toOuterMeasure {x : Fin n → Bool | quboObj Q x ≤ θ}).toReal :=
    ENNReal.toReal_nonneg
  have hq1 : (μ.toOuterMeasure {x : Fin n → Bool | quboObj Q x ≤ θ}).toReal ≤ 1 :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  have hpow : (1 - (μ.toOuterMeasure {x : Fin n → Bool | quboObj Q x ≤ θ}).toReal) ^ t₂ ≤
      (1 - (μ.toOuterMeasure {x : Fin n → Bool | quboObj Q x ≤ θ}).toReal) ^ t₁ :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hle
  linarith

end WeightedAverageAndSampling

section AccuracyMetrics

/-- Every QUBO instance has nonpositive global minimum value $y^* \le 0$, because $x = 0$ gives
$0^T Q 0 = 0$. -/
theorem quboMinVal_nonpos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    quboMinVal Q ≤ 0 := by
  simpa using quboMinVal_le Q (fun _ ↦ false)

/-- Whenever the true optimal QUBO value is nonzero, it is strictly negative. -/
theorem quboMinVal_neg_of_ne_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hne : quboMinVal Q ≠ 0) :
    quboMinVal Q < 0 :=
  lt_of_le_of_ne (quboMinVal_nonpos Q) hne

/-- For any QUBO instance with nonzero optimal value, the accuracy metric satisfies
$\mathrm{acc}(x) \le 1$ (`main.tex` §5, L393). -/
theorem quboAccuracy_le_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hne : quboMinVal Q ≠ 0) (x : Fin n → Bool) :
    quboAccuracy Q x ≤ 1 := by
  have hneg : quboMinVal Q < 0 := quboMinVal_neg_of_ne_zero hne
  rw [quboAccuracy_eq, div_le_one_of_neg hneg]
  exact quboMinVal_le Q x

/-- For any QUBO instance with nonzero optimal value, relative error and accuracy satisfy
$\mathrm{err}(x) = 1 - \mathrm{acc}(x)$ (`main.tex` §5, L393–397). -/
theorem quboRelError_eq_one_sub_accuracy {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hne : quboMinVal Q ≠ 0) (x : Fin n → Bool) :
    quboRelError Q x = 1 - quboAccuracy Q x := by
  have hsub : (quboObj Q x - quboMinVal Q) / quboMinVal Q = quboAccuracy Q x - 1 := by
    rw [quboAccuracy_eq, sub_div, div_self hne]
  rw [quboRelError_eq, hsub, abs_of_nonpos (sub_nonpos.mpr (quboAccuracy_le_one hne x))]
  ring

/-- Zero relative error characterizes global QUBO minimizers when $y^* \neq 0$. -/
theorem quboRelError_eq_zero_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hne : quboMinVal Q ≠ 0) (x : Fin n → Bool) :
    quboRelError Q x = 0 ↔ IsQuboMinimizer Q x := by
  rw [quboRelError_eq, abs_eq_zero, div_eq_zero_iff, or_iff_left hne, sub_eq_zero,
    isQuboMinimizer_iff_eq_quboMinVal]

/-- Unit accuracy characterizes global QUBO minimizers when $y^* \neq 0$. -/
theorem quboAccuracy_eq_one_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hne : quboMinVal Q ≠ 0) (x : Fin n → Bool) :
    quboAccuracy Q x = 1 ↔ IsQuboMinimizer Q x := by
  rw [← quboRelError_eq_zero_iff hne x, quboRelError_eq_one_sub_accuracy hne x, sub_eq_zero,
    eq_comm]

end AccuracyMetrics

end Papers.arxiv_2409_18601

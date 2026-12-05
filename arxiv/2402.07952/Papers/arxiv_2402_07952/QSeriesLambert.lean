module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romulo L. Cruz-Simbron (Romulo Leoncio Cruz
Simbron), "On the inverse Möbius transformation and unrestricted partitions", arXiv:2402.07952v1,
https://arxiv.org/abs/2402.07952v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology

import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Formal $q$-Series Heine--Lambert Reduction and Alternating Divisor Evaluations

This module formalizes the formal power series $q$-binomial, Heine-type reduction, and Lambert
divisor-sum identities in $\mathbb{C}\llbracket X \rrbracket$ together with the alternating divisor
sum evaluations for linear, quadratic, and parity sequences from `arXiv:2402.07952v1`.

Working in `ℂ⟦X⟧` equipped with `PowerSeries.WithPiTopology`, we prove:
1. The formal reciprocal $q$-binomial theorem
   `(w; X)_m⁻¹ = ∑' k, QAnalogue.qBinom X (m - 1 + k) k * w ^ k` for `constantCoeff w = 0` and
   `1 ≤ m`, alongside the symmetric $q$-Pochhammer / $q$-binomial commutation identity
   `(X^(i+1); X)_{m-1} * qBinom X (m - 1 + j) j = (X^(j+1); X)_{m-1} * qBinom X (m - 1 + i) i`.
2. The formal Heine-type reduction of
   `∑' i, (X^(i+1); X)_{m-1} * (C t * X^(i+1); X)_m⁻¹ * X^(m + i)` to the geometric / Lambert
   kernel `∑' j, C (t^j) * X^(m + j) * (1 - X^(m + j))⁻¹`, and extraction of the $n$-th
   coefficient of the weighted Lambert series over `m : ℕ+` as the divisor sum
   `∑ d ∈ n.divisors, t^d * ∑ m ∈ Finset.Icc 1 d, a m / t^m` for `t ≠ 0` and `0 < n`.
3. Closed-form alternating divisor-sum evaluations in terms of `ArithmeticFunction.sigma` and
   odd-divisor counts `#(n.divisors.filter Odd)`.

## Main declarations

* `Papers.arxiv_2402_07952.summable_qBinom_mul_pow`,
  `Papers.arxiv_2402_07952.qPochhammer_mul_tsum_qBinom`,
  `Papers.arxiv_2402_07952.inv_qPochhammer_eq_tsum_qBinom`: formal reciprocal $q$-binomial theorem
  in `ℂ⟦X⟧`.
* `Papers.arxiv_2402_07952.qPochhammer_shift_mul_qBinom_comm`: symmetry of shifted finite
  $q$-Pochhammer products against Gaussian $q$-binomial coefficients in `ℂ⟦X⟧`.
* `Papers.arxiv_2402_07952.summable_qPochhammer_shift`,
  `Papers.arxiv_2402_07952.summable_geom_shift`,
  `Papers.arxiv_2402_07952.tsum_qPochhammer_shift_eq_tsum_geom`: formal Heine-type transformation
  to the Lambert geometric series kernel in `ℂ⟦X⟧`.
* `Papers.arxiv_2402_07952.summable_lambert`,
  `Papers.arxiv_2402_07952.coeff_tsum_lambert_eq_sum_divisors`: summability and $n$-th
  coefficient divisor-sum formula for the weighted Lambert series in `ℂ⟦X⟧`.
* `Papers.arxiv_2402_07952.neg_one_pow_mul_sum_Icc_div_neg_one_pow`,
  `Papers.arxiv_2402_07952.sum_divisors_linear_alternating`,
  `Papers.arxiv_2402_07952.neg_one_pow_mul_sum_Icc_sq_div_neg_one_pow`,
  `Papers.arxiv_2402_07952.sum_divisors_sq_alternating`,
  `Papers.arxiv_2402_07952.sum_divisors_one_sub_neg_one_pow_div_two`: exact evaluations of
  alternating inner sums and divisor sums in terms of $\sigma_1(n)$, $\sigma_2(n)$, and
  $\tau_{\mathrm{odd}}(n)$.

## Source correspondence

* `arXiv:2402.07952v1` Section 3, Proof of Theorem 4:
  - Formal reciprocal $q$-binomial expansion and shifted $q$-Pochhammer symmetry:
    `Papers.arxiv_2402_07952.summable_qBinom_mul_pow`,
    `Papers.arxiv_2402_07952.qPochhammer_mul_tsum_qBinom`,
    `Papers.arxiv_2402_07952.inv_qPochhammer_eq_tsum_qBinom`,
    `Papers.arxiv_2402_07952.qPochhammer_shift_mul_qBinom_comm`.
  - Heine-type series transformation and Lambert divisor-sum coefficient extraction:
    `Papers.arxiv_2402_07952.summable_qPochhammer_shift`,
    `Papers.arxiv_2402_07952.summable_geom_shift`,
    `Papers.arxiv_2402_07952.tsum_qPochhammer_shift_eq_tsum_geom`,
    `Papers.arxiv_2402_07952.summable_lambert`,
    `Papers.arxiv_2402_07952.coeff_tsum_lambert_eq_sum_divisors`.
* `arXiv:2402.07952v1` Section 2, Examples 1–3 divisor evaluations:
  - Linear alternating divisor sum: `neg_one_pow_mul_sum_Icc_div_neg_one_pow`,
    `Papers.arxiv_2402_07952.sum_divisors_linear_alternating`.
  - Quadratic alternating divisor sum:
    `Papers.arxiv_2402_07952.neg_one_pow_mul_sum_Icc_sq_div_neg_one_pow`,
    `Papers.arxiv_2402_07952.sum_divisors_sq_alternating`.
  - Odd-divisor count evaluation: `sum_divisors_one_sub_neg_one_pow_div_two`.
-/

@[expose] public section

open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2402_07952

open PowerSeries

/-! ### Formal reciprocal $q$-binomial theorem and $q$-Pochhammer symmetry in `ℂ⟦X⟧` -/

private lemma order_le_mul_left (φ ψ : ℂ⟦X⟧) : ψ.order ≤ (φ * ψ).order :=
  le_add_self.trans (le_order_mul φ ψ)

private lemma order_le_mul_right (φ ψ : ℂ⟦X⟧) : φ.order ≤ (φ * ψ).order :=
  le_self_add.trans (le_order_mul φ ψ)

private lemma summable_of_nat_le_order {f : ℕ → ℂ⟦X⟧}
    (hf : ∀ k : ℕ, (k : ℕ∞) ≤ (f k).order) : Summable f := by
  refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℂ ?_
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_succ_le hk) (hf k)

private lemma coeff_tsum {ι : Type*} {f : ι → ℂ⟦X⟧} (hf : Summable f) (d : ℕ) :
    coeff d (∑' i, f i) = ∑' i, coeff d (f i) :=
  ((WithPiTopology.hasSum_iff_hasSum_coeff ℂ).mp hf.hasSum d).tsum_eq.symm

private lemma coeff_mul_X_pow_of_lt {φ : ℂ⟦X⟧} {d N : ℕ} (h : d < N) :
    coeff d (φ * (X : ℂ⟦X⟧) ^ N) = 0 :=
  coeff_mul_of_lt_order (by rw [order_X_pow]; exact_mod_cast h)

private lemma constantCoeff_qPochhammer_of_eq_zero {w : ℂ⟦X⟧} (hw : constantCoeff w = 0)
    (q : ℂ⟦X⟧) (m : ℕ) :
    constantCoeff (TauCeti.qPochhammer w q m) = 1 := by
  rw [TauCeti.map_qPochhammer, hw, TauCeti.qPochhammer_zero_left]

private lemma constantCoeff_X_pow_succ (i : ℕ) :
    constantCoeff ((X : ℂ⟦X⟧) ^ (i + 1)) = 0 := by
  rw [map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero i)]

/-- In `ℂ⟦X⟧` with the product topology, the Gaussian $q$-binomial power series
$\sum_{k=0}^\infty \binom{r+k}{k}_X w^k$ is summable whenever `constantCoeff w = 0`. -/
theorem summable_qBinom_mul_pow {w : ℂ⟦X⟧} (hw : constantCoeff w = 0) (r : ℕ) :
    Summable fun k : ℕ ↦ QAnalogue.qBinom (X : ℂ⟦X⟧) (r + k) k * w ^ k :=
  summable_of_nat_le_order fun k ↦
    (le_order_pow_of_constantCoeff_eq_zero k hw).trans (order_le_mul_left _ _)

private lemma one_sub_mul_tsum_qBinom_succ {w : ℂ⟦X⟧} (hw : constantCoeff w = 0) (r : ℕ) :
    (1 - w * (X : ℂ⟦X⟧) ^ (r + 1)) *
        (∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + 1 + k) k * w ^ k) =
      ∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + k) k * w ^ k := by
  have hs0 := summable_qBinom_mul_pow hw r
  have hs1 := summable_qBinom_mul_pow hw (r + 1)
  set S := ∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + 1 + k) k * w ^ k
  have hmul_sum : HasSum
      (fun k : ℕ ↦ w * (X : ℂ⟦X⟧) ^ (r + 1) *
        (QAnalogue.qBinom (X : ℂ⟦X⟧) (r + 1 + k) k * w ^ k))
      (w * (X : ℂ⟦X⟧) ^ (r + 1) * S) :=
    hs1.hasSum.mul_left (w * (X : ℂ⟦X⟧) ^ (r + 1))
  have hsplit0 := hs0.tsum_eq_zero_add
  have hsplit1 := hs1.tsum_eq_zero_add
  simp only [add_zero, QAnalogue.qBinom_zero_right, pow_zero, mul_one] at hsplit0 hsplit1
  have htail :
      (∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + (k + 1)) (k + 1) * w ^ (k + 1)) +
        w * (X : ℂ⟦X⟧) ^ (r + 1) * S =
      ∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + 1 + (k + 1)) (k + 1) * w ^ (k + 1) := by
    have hs0' : Summable fun k : ℕ ↦
        QAnalogue.qBinom (X : ℂ⟦X⟧) (r + (k + 1)) (k + 1) * w ^ (k + 1) :=
      hs0.comp_injective Nat.succ_injective
    rw [← hmul_sum.tsum_eq, ← hs0'.tsum_add hmul_sum.summable]
    refine tsum_congr fun k ↦ ?_
    have hrec := QAnalogue.qBinom_succ_succ' (X : ℂ⟦X⟧) (r + 1 + k) k
    have hsub : r + 1 + k - k = r + 1 := by omega
    have hidx1 : r + 1 + k + 1 = r + 1 + (k + 1) := by omega
    have hidx0 : r + 1 + k = r + (k + 1) := by omega
    rw [hsub, hidx1] at hrec
    rw [hrec, ← hidx0, pow_succ' w k]
    ring
  change S = 1 + _ at hsplit1
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  calc
    S = 1 + ∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + 1 + (k + 1)) (k + 1) * w ^ (k + 1) :=
        hsplit1
    _ = 1 + ((∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + (k + 1)) (k + 1) * w ^ (k + 1)) +
          w * (X : ℂ⟦X⟧) ^ (r + 1) * S) := by rw [← htail]
    _ = (1 + ∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + (k + 1)) (k + 1) * w ^ (k + 1)) +
          w * (X : ℂ⟦X⟧) ^ (r + 1) * S := (add_assoc _ _ _).symm
    _ = (∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + k) k * w ^ k) +
          w * (X : ℂ⟦X⟧) ^ (r + 1) * S := by rw [← hsplit0]

private lemma qPochhammer_succ_mul_tsum_qBinom {w : ℂ⟦X⟧} (hw : constantCoeff w = 0) (r : ℕ) :
    TauCeti.qPochhammer w (X : ℂ⟦X⟧) (r + 1) *
        (∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (r + k) k * w ^ k) = 1 := by
  induction r with
  | zero =>
    rw [TauCeti.qPochhammer_one]
    have hcongr :
        (∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (0 + k) k * w ^ k) = ∑' k : ℕ, w ^ k :=
      tsum_congr fun k ↦ by rw [zero_add, QAnalogue.qBinom_self, one_mul]
    rw [hcongr]
    exact WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hw
  | succ r ih =>
    rw [TauCeti.qPochhammer_succ w (X : ℂ⟦X⟧) (r + 1), mul_assoc,
      one_sub_mul_tsum_qBinom_succ hw r, ih]

/-- Formal reciprocal $q$-binomial identity in `ℂ⟦X⟧`: for `constantCoeff w = 0` and `1 ≤ m`,
multiplying `(w; X)_m` by $\sum_{k=0}^\infty \binom{m-1+k}{k}_X w^k$ yields `1`. -/
theorem qPochhammer_mul_tsum_qBinom {w : ℂ⟦X⟧} (hw : constantCoeff w = 0) {m : ℕ}
    (hm : 1 ≤ m) :
    TauCeti.qPochhammer w (X : ℂ⟦X⟧) m *
        (∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + k) k * w ^ k) = 1 := by
  have hm' : m - 1 + 1 = m := by omega
  rw [← hm']
  exact qPochhammer_succ_mul_tsum_qBinom hw (m - 1)

/-- Inverse formula for a finite $q$-Pochhammer symbol in `ℂ⟦X⟧`: when `constantCoeff w = 0` and
`1 ≤ m`, `(w; X)_m⁻¹` expands as $\sum_{k=0}^\infty \binom{m-1+k}{k}_X w^k$. -/
theorem inv_qPochhammer_eq_tsum_qBinom {w : ℂ⟦X⟧} (hw : constantCoeff w = 0) {m : ℕ}
    (hm : 1 ≤ m) :
    (TauCeti.qPochhammer w (X : ℂ⟦X⟧) m)⁻¹ =
      ∑' k : ℕ, QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + k) k * w ^ k := by
  have hunit : constantCoeff (TauCeti.qPochhammer w (X : ℂ⟦X⟧) m) ≠ 0 := by
    rw [constantCoeff_qPochhammer_of_eq_zero hw]
    exact one_ne_zero
  rw [PowerSeries.inv_eq_iff_mul_eq_one hunit, mul_comm]
  exact qPochhammer_mul_tsum_qBinom hw hm

private lemma qPochhammer_X_mul_shift {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) i *
        TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) =
      TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) (m + i - 1) := by
  have hidx : m + i - 1 = i + (m - 1) := by omega
  rw [hidx, TauCeti.qPochhammer_add, ← pow_succ' (X : ℂ⟦X⟧) i]

private lemma qBinom_X_mul_qPochhammer_pair {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + j) j *
        (TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) j *
          TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) (m - 1)) =
      TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) (m + j - 1) := by
  have h1 : m - 1 + j = m + j - 1 := by omega
  have h2 : m + j - 1 - j = m - 1 := by omega
  have hle : j ≤ m + j - 1 := by omega
  rw [h1, ← h2]
  exact QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer (X : ℂ⟦X⟧) hle

/-- Symmetric commutation law for shifted finite $q$-Pochhammer symbols and Gaussian $q$-binomial
coefficients in `ℂ⟦X⟧` for `1 ≤ m`:
`(X^(i+1); X)_{m-1} * qBinom X (m - 1 + j) j = (X^(j+1); X)_{m-1} * qBinom X (m - 1 + i) i`. -/
theorem qPochhammer_shift_mul_qBinom_comm {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) :
    TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) *
        QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + j) j =
      TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (j + 1)) (X : ℂ⟦X⟧) (m - 1) *
        QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + i) i := by
  set D : ℂ⟦X⟧ :=
    TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) i *
      TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) j *
      TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) (m - 1)
  have hD : D ≠ 0 := by
    intro h0
    have hc : constantCoeff D = 1 := by
      simp only [D, map_mul, constantCoeff_qPochhammer_of_eq_zero constantCoeff_X, mul_one]
    rw [h0, map_zero] at hc
    exact zero_ne_one hc
  apply mul_right_cancel₀ hD
  calc
    TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) *
        QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + j) j * D
      = (TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) i *
          TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1)) *
        (QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + j) j *
          (TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) j *
            TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) (m - 1))) := by
          simp only [D]; ring
    _ = TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) (m + i - 1) *
          TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) (m + j - 1) := by
          rw [qPochhammer_X_mul_shift hm i, qBinom_X_mul_qPochhammer_pair hm j]
    _ = (TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) j *
          TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (j + 1)) (X : ℂ⟦X⟧) (m - 1)) *
        (QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + i) i *
          (TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) i *
            TauCeti.qPochhammer (X : ℂ⟦X⟧) (X : ℂ⟦X⟧) (m - 1))) := by
          rw [qPochhammer_X_mul_shift hm j, qBinom_X_mul_qPochhammer_pair hm i, mul_comm]
    _ = TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (j + 1)) (X : ℂ⟦X⟧) (m - 1) *
          QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + i) i * D := by
          simp only [D]; ring

/-! ### Formal Heine--Lambert reduction and divisor-sum coefficient extraction in `ℂ⟦X⟧` -/

/-- Summability in `ℂ⟦X⟧` of the shifted $q$-Pochhammer series
$\sum_{i=0}^\infty (X^{i+1}; X)_{m-1} (t X^{i+1}; X)_m^{-1} X^{m+i}$. -/
theorem summable_qPochhammer_shift (t : ℂ) (m : ℕ) :
    Summable fun i : ℕ ↦
      TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) *
        (TauCeti.qPochhammer (C t * (X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) m)⁻¹ *
        (X : ℂ⟦X⟧) ^ (m + i) := by
  refine summable_of_nat_le_order fun i ↦ ?_
  have hle : (i : ℕ∞) ≤ (((X : ℂ⟦X⟧) ^ (m + i)).order) := by
    rw [order_X_pow]
    exact_mod_cast Nat.le_add_left i m
  exact hle.trans (order_le_mul_left _ _)

/-- Summability in `ℂ⟦X⟧` of the inner Lambert geometric series
$\sum_{j=0}^\infty t^j X^{m+j} (1 - X^{m+j})^{-1}$. -/
theorem summable_geom_shift (t : ℂ) (m : ℕ) :
    Summable fun j : ℕ ↦
      C (t ^ j) * (X : ℂ⟦X⟧) ^ (m + j) * (1 - (X : ℂ⟦X⟧) ^ (m + j))⁻¹ := by
  refine summable_of_nat_le_order fun j ↦ ?_
  have hle : (j : ℕ∞) ≤ (((X : ℂ⟦X⟧) ^ (m + j)).order) := by
    rw [order_X_pow]
    exact_mod_cast Nat.le_add_left j m
  exact (hle.trans (order_le_mul_left _ _)).trans (order_le_mul_right _ _)

private noncomputable def heineBivTerm (t : ℂ) (m i j : ℕ) : ℂ⟦X⟧ :=
  C (t ^ j) *
    TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (j + 1)) (X : ℂ⟦X⟧) (m - 1) *
    QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + i) i *
    (X : ℂ⟦X⟧) ^ ((j + 1) * i + (m + j))

private lemma qPochhammer_shift_term_eq_tsum (t : ℂ) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) *
        (TauCeti.qPochhammer (C t * (X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) m)⁻¹ *
        (X : ℂ⟦X⟧) ^ (m + i) =
      ∑' j : ℕ, heineBivTerm t m i j := by
  set w : ℂ⟦X⟧ := C t * (X : ℂ⟦X⟧) ^ (i + 1)
  have hw : constantCoeff w = 0 := by
    simp only [w, map_mul, constantCoeff_X_pow_succ, mul_zero]
  rw [inv_qPochhammer_eq_tsum_qBinom hw hm]
  have hs := summable_qBinom_mul_pow hw (m - 1)
  have hmul := (hs.hasSum.mul_left
    (TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1))).mul_right
      ((X : ℂ⟦X⟧) ^ (m + i))
  rw [← hmul.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hwj : w ^ j = C (t ^ j) * (X : ℂ⟦X⟧) ^ ((i + 1) * j) := by
    simp only [w, mul_pow, map_pow, pow_mul]
  have hexp : (i + 1) * j + (m + i) = (j + 1) * i + (m + j) := by ring
  calc
    TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) *
        (QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + j) j * w ^ j) *
        (X : ℂ⟦X⟧) ^ (m + i)
      = (TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) *
          QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + j) j) *
          (C (t ^ j) * ((X : ℂ⟦X⟧) ^ ((i + 1) * j) * (X : ℂ⟦X⟧) ^ (m + i))) := by
          rw [hwj]; ring
    _ = C (t ^ j) *
          TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (j + 1)) (X : ℂ⟦X⟧) (m - 1) *
          QAnalogue.qBinom (X : ℂ⟦X⟧) (m - 1 + i) i *
          (X : ℂ⟦X⟧) ^ ((j + 1) * i + (m + j)) := by
          rw [qPochhammer_shift_mul_qBinom_comm hm i j, ← pow_add, hexp]; ring
    _ = heineBivTerm t m i j := rfl

private lemma summable_heineBivTerm_right (t : ℂ) (m i : ℕ) :
    Summable fun j : ℕ ↦ heineBivTerm t m i j := by
  refine summable_of_nat_le_order fun j ↦ ?_
  have hle : (j : ℕ∞) ≤ (((X : ℂ⟦X⟧) ^ ((j + 1) * i + (m + j))).order) := by
    rw [order_X_pow]
    exact_mod_cast (by omega : j ≤ (j + 1) * i + (m + j))
  exact hle.trans (order_le_mul_left _ _)

private lemma summable_heineBivTerm_left (t : ℂ) (m j : ℕ) :
    Summable fun i : ℕ ↦ heineBivTerm t m i j := by
  refine summable_of_nat_le_order fun i ↦ ?_
  have hle : (i : ℕ∞) ≤ (((X : ℂ⟦X⟧) ^ ((j + 1) * i + (m + j))).order) := by
    rw [order_X_pow]
    exact_mod_cast (by nlinarith : i ≤ (j + 1) * i + (m + j))
  exact hle.trans (order_le_mul_left _ _)

private lemma geom_shift_term_eq_tsum (t : ℂ) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    C (t ^ j) * (X : ℂ⟦X⟧) ^ (m + j) * (1 - (X : ℂ⟦X⟧) ^ (m + j))⁻¹ =
      ∑' i : ℕ, heineBivTerm t m i j := by
  set u : ℂ⟦X⟧ := (X : ℂ⟦X⟧) ^ (j + 1)
  have hu : constantCoeff u = 0 := constantCoeff_X_pow_succ j
  set P : ℂ⟦X⟧ := TauCeti.qPochhammer u (X : ℂ⟦X⟧) (m - 1)
  have hP0 : constantCoeff P ≠ 0 := by
    rw [constantCoeff_qPochhammer_of_eq_zero hu]
    exact one_ne_zero
  have hm' : m - 1 + 1 = m := by omega
  have hexp_mj : j + 1 + (m - 1) = m + j := by omega
  have hPm : TauCeti.qPochhammer u (X : ℂ⟦X⟧) m = P * (1 - (X : ℂ⟦X⟧) ^ (m + j)) := by
    conv_lhs => rw [← hm']
    rw [TauCeti.qPochhammer_succ]
    simp only [P, u, ← pow_add, hexp_mj]
  have hcancel : P * (TauCeti.qPochhammer u (X : ℂ⟦X⟧) m)⁻¹ = (1 - (X : ℂ⟦X⟧) ^ (m + j))⁻¹ := by
    rw [hPm, PowerSeries.mul_inv_rev, mul_comm ((1 - (X : ℂ⟦X⟧) ^ (m + j))⁻¹) P⁻¹,
      ← mul_assoc, PowerSeries.mul_inv_cancel P hP0, one_mul]
  have hs := summable_qBinom_mul_pow hu (m - 1)
  have hmul := (hs.hasSum.mul_left (C (t ^ j) * P)).mul_right ((X : ℂ⟦X⟧) ^ (m + j))
  have hsum : ∑' i : ℕ, heineBivTerm t m i j =
      C (t ^ j) * P * (TauCeti.qPochhammer u (X : ℂ⟦X⟧) m)⁻¹ * (X : ℂ⟦X⟧) ^ (m + j) := by
    rw [inv_qPochhammer_eq_tsum_qBinom hu hm, ← hmul.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    simp only [heineBivTerm, P, u, pow_add]
    ring
  rw [hsum, mul_assoc (C (t ^ j)) P, hcancel]
  ring

/-- Formal Heine-type reduction in `ℂ⟦X⟧`: for `1 ≤ m` and any `t : ℂ`,
$\sum_{i=0}^\infty (X^{i+1}; X)_{m-1} (t X^{i+1}; X)_m^{-1} X^{m+i}
= \sum_{j=0}^\infty t^j X^{m+j} (1 - X^{m+j})^{-1}$. -/
theorem tsum_qPochhammer_shift_eq_tsum_geom (t : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (∑' i : ℕ,
        TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) *
          (TauCeti.qPochhammer
            (C t * (X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) m)⁻¹ *
          (X : ℂ⟦X⟧) ^ (m + i)) =
      ∑' j : ℕ,
        C (t ^ j) * (X : ℂ⟦X⟧) ^ (m + j) *
          (1 - (X : ℂ⟦X⟧) ^ (m + j))⁻¹ := by
  ext d
  rw [coeff_tsum (summable_qPochhammer_shift t m) d, coeff_tsum (summable_geom_shift t m) d]
  have hvanish : ∀ {i j : ℕ}, d < i ∨ d < j → coeff d (heineBivTerm t m i j) = 0 := by
    intro i j hij
    have hlt : d < (j + 1) * i + (m + j) := by
      rcases hij with hi | hj
      · nlinarith
      · omega
    exact coeff_mul_X_pow_of_lt hlt
  have hL :
      (∑' i : ℕ,
          coeff d
            (TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) *
              (TauCeti.qPochhammer (C t * (X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) m)⁻¹ *
              (X : ℂ⟦X⟧) ^ (m + i))) =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
          coeff d (heineBivTerm t m i j) := by
    have h1 : ∀ i : ℕ,
        coeff d
          (TauCeti.qPochhammer ((X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) (m - 1) *
            (TauCeti.qPochhammer (C t * (X : ℂ⟦X⟧) ^ (i + 1)) (X : ℂ⟦X⟧) m)⁻¹ *
            (X : ℂ⟦X⟧) ^ (m + i)) =
          ∑ j ∈ Finset.range (d + 1), coeff d (heineBivTerm t m i j) := by
      intro i
      rw [qPochhammer_shift_term_eq_tsum t hm i,
        coeff_tsum (summable_heineBivTerm_right t m i) d]
      refine tsum_eq_sum fun j hj ↦ hvanish (Or.inr ?_)
      rw [Finset.mem_range] at hj
      omega
    simp_rw [h1]
    refine tsum_eq_sum fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ hvanish (Or.inl ?_)
    rw [Finset.mem_range] at hi
    omega
  have hR :
      (∑' j : ℕ,
          coeff d (C (t ^ j) * (X : ℂ⟦X⟧) ^ (m + j) * (1 - (X : ℂ⟦X⟧) ^ (m + j))⁻¹)) =
        ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1),
          coeff d (heineBivTerm t m i j) := by
    have h2 : ∀ j : ℕ,
        coeff d (C (t ^ j) * (X : ℂ⟦X⟧) ^ (m + j) * (1 - (X : ℂ⟦X⟧) ^ (m + j))⁻¹) =
          ∑ i ∈ Finset.range (d + 1), coeff d (heineBivTerm t m i j) := by
      intro j
      rw [geom_shift_term_eq_tsum t hm j, coeff_tsum (summable_heineBivTerm_left t m j) d]
      refine tsum_eq_sum fun i hi ↦ hvanish (Or.inl ?_)
      rw [Finset.mem_range] at hi
      omega
    simp_rw [h2]
    refine tsum_eq_sum fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ hvanish (Or.inr ?_)
    rw [Finset.mem_range] at hj
    omega
  rw [hL, hR, Finset.sum_comm]

private lemma coeff_lambert_outer_of_lt (a : ℕ → ℂ) (t : ℂ) {d : ℕ} {m : ℕ+}
    (hdm : d < (m : ℕ)) :
    coeff d
        (C (a m) *
          ∑' j : ℕ,
            C (t ^ j) * (X : ℂ⟦X⟧) ^ ((m : ℕ) + j) *
              (1 - (X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹) = 0 := by
  rw [coeff_C_mul, coeff_tsum (summable_geom_shift t m) d]
  have hz : ∀ j : ℕ,
      coeff d (C (t ^ j) * (X : ℂ⟦X⟧) ^ ((m : ℕ) + j) * (1 - (X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹) =
        0 := by
    intro j
    rw [mul_right_comm]
    exact coeff_mul_X_pow_of_lt (by omega)
  simp only [hz, tsum_zero, mul_zero]

private def pnatSuccEquiv : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun m := (m : ℕ) - 1
  left_inv k := by simp
  right_inv m := PNat.eq (Nat.sub_add_cancel m.pos)

/-- Summability in `ℂ⟦X⟧` of the `ℕ+`-indexed weighted Lambert series
$\sum_{m \in \mathbb{N}_+} a_m \sum_{j=0}^\infty t^j X^{m+j} (1 - X^{m+j})^{-1}$. -/
theorem summable_lambert (a : ℕ → ℂ) (t : ℂ) :
    Summable fun m : ℕ+ ↦
      C (a m) *
        ∑' j : ℕ,
          C (t ^ j) * (X : ℂ⟦X⟧) ^ ((m : ℕ) + j) *
            (1 - (X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹ := by
  rw [← pnatSuccEquiv.summable_iff, WithPiTopology.summable_iff_summable_coeff ℂ]
  intro d
  refine summable_of_ne_finset_zero (s := Finset.range d) fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact coeff_lambert_outer_of_lt (m := pnatSuccEquiv k) a t (by change d < k + 1; omega)

private lemma coeff_X_pow_mul_inv_one_sub {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    coeff n ((X : ℂ⟦X⟧) ^ k * (1 - (X : ℂ⟦X⟧) ^ k)⁻¹) =
      if k ∣ n then (1 : ℂ) else 0 := by
  have hk0 : constantCoeff ((X : ℂ⟦X⟧) ^ k) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  have h1k : constantCoeff (1 - (X : ℂ⟦X⟧) ^ k) ≠ 0 := by
    rw [map_sub, constantCoeff_one, hk0, sub_zero]
    exact one_ne_zero
  have hinv : (1 - (X : ℂ⟦X⟧) ^ k)⁻¹ = ∑' r : ℕ, ((X : ℂ⟦X⟧) ^ k) ^ r := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one h1k, mul_comm]
    exact WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hk0
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hk0
  have hmul := hs.hasSum.mul_left ((X : ℂ⟦X⟧) ^ k)
  have hser : (X : ℂ⟦X⟧) ^ k * (1 - (X : ℂ⟦X⟧) ^ k)⁻¹ =
      ∑' r : ℕ, (X : ℂ⟦X⟧) ^ (k * (r + 1)) := by
    rw [hinv, ← hmul.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    rw [← pow_mul, ← pow_add, Nat.mul_succ, add_comm]
  have hs' : Summable fun r : ℕ ↦ (X : ℂ⟦X⟧) ^ (k * (r + 1)) := by
    refine summable_of_nat_le_order fun r ↦ ?_
    rw [order_X_pow]
    exact_mod_cast (by nlinarith : r ≤ k * (r + 1))
  rw [hser, coeff_tsum hs' n]
  simp_rw [coeff_X_pow]
  by_cases hdvd : k ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    have hq : 1 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hn
      · omega
    rw [ite_eq_left ⟨q, rfl⟩, tsum_eq_single (q - 1)]
    · rw [ite_eq_left (by congr 1; omega)]
    · intro r hr
      rw [ite_eq_right]
      intro heq
      have hqr : q = r + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) heq
      omega
  · rw [ite_eq_right hdvd]
    have hz : ∀ r : ℕ, (if n = k * (r + 1) then (1 : ℂ) else 0) = 0 := fun r ↦
      ite_eq_right fun heq ↦ hdvd ⟨r + 1, heq⟩
    simp only [hz, tsum_zero]

/-- Coefficient extraction for the weighted Lambert series in `ℂ⟦X⟧`: for `t ≠ 0` and `0 < n`,
the degree-$n$ coefficient of
$\sum_{m \in \mathbb{N}_+} a_m \sum_{j=0}^\infty t^j X^{m+j} (1 - X^{m+j})^{-1}$ equals
$\sum_{d \mid n} t^d \sum_{m=1}^d a_m / t^m$. -/
theorem coeff_tsum_lambert_eq_sum_divisors (a : ℕ → ℂ) {t : ℂ} (ht0 : t ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    coeff n
        (∑' m : ℕ+,
          C (a m) *
            ∑' j : ℕ,
              C (t ^ j) * (X : ℂ⟦X⟧) ^ ((m : ℕ) + j) *
                (1 - (X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹) =
      ∑ d ∈ n.divisors, t ^ d * ∑ m ∈ Finset.Icc 1 d, a m / t ^ m := by
  classical
  rw [coeff_tsum (summable_lambert a t) n]
  let F : ℕ → ℂ := fun m ↦
    a m * ∑ j ∈ Finset.range (n + 1), if (m + j) ∣ n then t ^ j else 0
  have hterm : ∀ m : ℕ+,
      coeff n
        (C (a m) *
          ∑' j : ℕ,
            C (t ^ j) * (X : ℂ⟦X⟧) ^ ((m : ℕ) + j) *
              (1 - (X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹) = F m := by
    intro m
    rw [coeff_C_mul, coeff_tsum (summable_geom_shift t m) n]
    congr 1
    have hj_eq : ∀ j : ℕ,
        coeff n
          (C (t ^ j) * (X : ℂ⟦X⟧) ^ ((m : ℕ) + j) *
            (1 - (X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹) =
          if ((m : ℕ) + j) ∣ n then t ^ j else 0 := by
      intro j
      rw [mul_assoc, coeff_C_mul,
        coeff_X_pow_mul_inv_one_sub (by exact Nat.le_add_right_of_le m.pos) hn]
      split_ifs <;> ring
    simp_rw [hj_eq]
    refine tsum_eq_sum fun j hj ↦ ite_eq_right fun hdvd ↦ ?_
    rw [Finset.mem_range] at hj
    have hle := Nat.le_of_dvd hn hdvd
    omega
  have houter :
      (∑' m : ℕ+,
        coeff n
          (C (a m) *
            ∑' j : ℕ,
              C (t ^ j) * (X : ℂ⟦X⟧) ^ ((m : ℕ) + j) *
                (1 - (X : ℂ⟦X⟧) ^ ((m : ℕ) + j))⁻¹)) =
        ∑ m ∈ Finset.Icc 1 n, F m := by
    rw [← pnatSuccEquiv.tsum_eq, tsum_eq_sum (s := Finset.range n)]
    · simp_rw [hterm]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ heq
        omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        refine ⟨m - 1, ?_, by omega⟩
        rw [Finset.mem_range]
        omega
      · intro k _
        rfl
    · intro k hk
      rw [Finset.mem_range] at hk
      exact coeff_lambert_outer_of_lt (m := pnatSuccEquiv k) a t (by change n < k + 1; omega)
  rw [houter]
  have hinner : ∀ m ∈ Finset.Icc 1 n,
      (∑ j ∈ Finset.range (n + 1), if (m + j) ∣ n then t ^ j else 0) =
        ∑ d ∈ n.divisors, if m ≤ d then t ^ (d - m) else 0 := by
    intro m _
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ m + j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Nat.mem_divisors.mpr ⟨hj.2, hn.ne'⟩, Nat.le_add_right m j⟩
    · intro j₁ _ j₂ _ heq
      omega
    · intro d hd
      rw [Finset.mem_filter] at hd
      have hdn : d ≤ n := Nat.divisor_le hd.1
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd.1
      refine ⟨d - m, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rwa [Nat.add_sub_of_le hd.2]
    · intro j _
      rw [Nat.add_sub_cancel_left]
  have hsum1 :
      ∑ m ∈ Finset.Icc 1 n, F m =
        ∑ d ∈ n.divisors, ∑ m ∈ Finset.Icc 1 n, if m ≤ d then a m * t ^ (d - m) else 0 := by
    calc
      ∑ m ∈ Finset.Icc 1 n, F m
        = ∑ m ∈ Finset.Icc 1 n,
            a m * ∑ d ∈ n.divisors, if m ≤ d then t ^ (d - m) else 0 :=
          Finset.sum_congr rfl fun m hm ↦ by dsimp only [F]; rw [hinner m hm]
      _ = ∑ m ∈ Finset.Icc 1 n,
            ∑ d ∈ n.divisors, if m ≤ d then a m * t ^ (d - m) else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ d ∈ n.divisors, ∑ m ∈ Finset.Icc 1 n, if m ≤ d then a m * t ^ (d - m) else 0 :=
          Finset.sum_comm
  rw [hsum1]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ≤ n := Nat.divisor_le hd
  have hfilt : ({m ∈ Finset.Icc 1 n | m ≤ d} : Finset ℕ) = Finset.Icc 1 d := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
  have hpow : t ^ (d - m) * t ^ m = t ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hm.2]
  field_simp [htm]
  rw [mul_assoc, hpow, mul_comm]

/-! ### Alternating divisor-sum evaluations in `ℂ` -/

open scoped Finset

private lemma one_sub_neg_one_pow_div_two_eq (d : ℕ) :
    (1 - (-1 : ℂ) ^ d) / 2 = if Odd d then 1 else 0 := by
  rcases d.even_or_odd with hd | hd
  · rw [hd.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr hd)]
    norm_num
  · rw [hd.neg_one_pow, ite_eq_left hd]
    norm_num

/-- Closed-form evaluation of the signed linear finite sum: for every `d : ℕ`,
$(-1)^d \sum_{m=1}^d \frac{m}{(-1)^m} = \frac{d}{2} + \frac{1 - (-1)^d}{2} \cdot \frac{1}{2}$. -/
theorem neg_one_pow_mul_sum_Icc_div_neg_one_pow (d : ℕ) :
    (-1 : ℂ) ^ d * (∑ m ∈ Finset.Icc 1 d, (m : ℂ) / (-1 : ℂ) ^ m) =
      (d : ℂ) / 2 + ((1 - (-1 : ℂ) ^ d) / 2) * (1 / 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hne : (-1 : ℂ) ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) (by norm_num)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos d), mul_add, mul_div_cancel₀ _ hne,
      pow_succ (-1 : ℂ) d]
    push_cast
    linear_combination -ih

/-- For `0 < n`, summing $(1 - (-1)^d) / 2$ over `d ∈ n.divisors` counts the odd divisors of `n`. -/
theorem sum_divisors_one_sub_neg_one_pow_div_two {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (1 - (-1 : ℂ) ^ d) / 2) = (#(n.divisors.filter Odd) : ℂ) := by
  rw [← Nat.filter_dvd_eq_divisors hn.ne']
  simp only [one_sub_neg_one_pow_div_two_eq, Finset.sum_boole]

/-- For `0 < n`, the divisor sum $\sum_{d \mid n} (-1)^d \sum_{m=1}^d \frac{m}{(-1)^m}$ evaluates
to $(\sigma_1(n) + \tau_{\mathrm{odd}}(n)) / 2$. -/
theorem sum_divisors_linear_alternating {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (-1 : ℂ) ^ d * ∑ m ∈ Finset.Icc 1 d, (m : ℂ) / (-1 : ℂ) ^ m) =
      ((ArithmeticFunction.sigma 1 n : ℂ) + (#(n.divisors.filter Odd) : ℂ)) / 2 := by
  simp_rw [neg_one_pow_mul_sum_Icc_div_neg_one_pow]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    sum_divisors_one_sub_neg_one_pow_div_two hn, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  ring

/-- Closed-form evaluation of the signed quadratic finite sum: for every `d : ℕ`,
$(-1)^d \sum_{m=1}^d \frac{m^2}{(-1)^m} = \frac{d(d + 1)}{2}$. -/
theorem neg_one_pow_mul_sum_Icc_sq_div_neg_one_pow (d : ℕ) :
    (-1 : ℂ) ^ d * (∑ m ∈ Finset.Icc 1 d, (m : ℂ) ^ 2 / (-1 : ℂ) ^ m) =
      (d : ℂ) * ((d : ℂ) + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hne : (-1 : ℂ) ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) (by norm_num)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos d), mul_add, mul_div_cancel₀ _ hne,
      pow_succ (-1 : ℂ) d]
    push_cast
    linear_combination -ih

/-- For `0 < n`, the divisor sum $\sum_{d \mid n} (-1)^d \sum_{m=1}^d \frac{m^2}{(-1)^m}$
evaluates to $(\sigma_2(n) + \sigma_1(n)) / 2$. -/
theorem sum_divisors_sq_alternating {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (-1 : ℂ) ^ d * ∑ m ∈ Finset.Icc 1 d, (m : ℂ) ^ 2 / (-1 : ℂ) ^ m) =
      ((ArithmeticFunction.sigma 2 n : ℂ) + (ArithmeticFunction.sigma 1 n : ℂ)) / 2 := by
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_one_apply,
    ← Nat.filter_dvd_eq_divisors hn.ne']
  simp_rw [neg_one_pow_mul_sum_Icc_sq_div_neg_one_pow]
  have hterm : ∀ d : ℕ, (d : ℂ) * ((d : ℂ) + 1) / 2 = ((d : ℂ) ^ 2 + (d : ℂ)) / 2 := fun d ↦ by
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  push_cast
  rfl

end Papers.arxiv_2402_07952

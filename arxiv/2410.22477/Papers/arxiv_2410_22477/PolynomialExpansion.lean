module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.Defs
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilinear Expansion, Monomial Counts, and Coefficient Bounds

This module proves the exact multilinear expansion of the OV polynomial
`Q_ℤ(z) = (z - r)^q` and the scaled CP polynomial `Q_ℤ(z) = (2z - d)^q` on `{0, 1}^d`,
together with the monomial count and coefficient bit-length bounds needed to apply
Fast Polynomial Evaluation (Lemma 2.2, `main.tex:321-327`).

## Main definitions

* `newtonCoeff`: the Newton forward-difference coefficients `c(k, t)` satisfying
  `(a · w - b)^k = ∑_{t=0}^k c(k, t) · C(w, t)` for all `w : ℕ`.
* `bitSubsetIndicator`: the monomial indicator `∏_{k ∈ S} x_k ∈ {0, 1}`.
* `ovGroupMatrix`, `ovQueryMatrix`: the `(N × C(d, t))` and `(C(d, t) × N)` integer matrices
  whose product computes `∑_{x ∈ X_i} C(⟨x, y_j⟩, t)`.

## Main results

* `sum_newtonCoeff_mul_choose`: exact polynomial identity
  `∑ t ∈ range (k + 1), newtonCoeff a b k t * C(w, t) = (a * w - b)^k`.
* `abs_newtonCoeff_le`: explicit coefficient bound `|newtonCoeff a b k t| ≤ (2|a|k + |b|)^k`,
  showing every coefficient is a `polylog(n)`-bit integer.
* `sum_powersetCard_indicator_eq_choose`: multilinear subset expansion
  `∑_{|S|=t} (∏_{k∈S} x_k)(∏_{k∈S} y_k) = C(⟨x, y⟩, t)`.
* `ovGroupSumInt_eq_matrix_mul`: exact reduction of `ovGroupSumInt` to `q + 1` thin rectangular
  integer matrix products with bounded entries in `[0, s]` and `{0, 1}`.
* `cpGroupSumInt_eq_matrix_mul`: analogous reduction for `cpGroupSumInt` in dimension `2d`.
* `sum_choose_le_mul_choose`: `∑_{t=0}^q C(D, t) ≤ (q + 1) · C(D, q)` for `2 * q ≤ D`.
* `monomial_count_le_rpow_large_c`, `monomial_count_le_rpow_small_c`: monomial count bounds
  `∑_{t=0}^q C(D, t) ≤ n ^ 0.05` (`main.tex:321-324`).
-/

public section

namespace Papers.arxiv_2410_22477

open scoped BigOperators

/-! ### Newton forward-difference expansion of `(a · w - b)^k` -/

/-- The Newton forward-difference coefficients `c(k, t)` satisfying
`(a · w - b)^k = ∑_{t=0}^k c(k, t) · C(w, t)`, computed by the 2-term linear recurrence
`c(k + 1, t) = (a · t - b) · c(k, t) + a · t · c(k, t - 1)`. -/
def newtonCoeff (a b : ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => -b * newtonCoeff a b k 0
  | k + 1, t + 1 =>
      (a * ((t + 1 : ℕ) : ℤ) - b) * newtonCoeff a b k (t + 1) +
        a * ((t + 1 : ℕ) : ℤ) * newtonCoeff a b k t

/-- Base value `newtonCoeff a b 0 0 = 1`. -/
theorem newtonCoeff_zero_zero (a b : ℤ) : newtonCoeff a b 0 0 = 1 := by
  rfl

/-- Base value `newtonCoeff a b 0 (t + 1) = 0`. -/
theorem newtonCoeff_zero_succ (a b : ℤ) (t : ℕ) : newtonCoeff a b 0 (t + 1) = 0 := by
  rfl

/-- Recurrence `newtonCoeff a b (k + 1) 0 = -b * newtonCoeff a b k 0`. -/
theorem newtonCoeff_succ_zero (a b : ℤ) (k : ℕ) :
    newtonCoeff a b (k + 1) 0 = -b * newtonCoeff a b k 0 := by
  rfl

/-- Recurrence for `newtonCoeff a b (k + 1) (t + 1)`. -/
theorem newtonCoeff_succ_succ (a b : ℤ) (k t : ℕ) :
    newtonCoeff a b (k + 1) (t + 1) =
      (a * ((t + 1 : ℕ) : ℤ) - b) * newtonCoeff a b k (t + 1) +
        a * ((t + 1 : ℕ) : ℤ) * newtonCoeff a b k t := by
  rfl

/-- `newtonCoeff a b k t` vanishes whenever `k < t`. -/
theorem newtonCoeff_eq_zero_of_lt (a b : ℤ) : ∀ {k t : ℕ}, k < t → newtonCoeff a b k t = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | k + 1, 0, h => by omega
  | k + 1, t + 1, h => by
      simp only [newtonCoeff, newtonCoeff_eq_zero_of_lt a b (show k < t + 1 by omega),
        newtonCoeff_eq_zero_of_lt a b (show k < t by omega), mul_zero, add_zero]

private theorem mul_choose_eq_int (w t : ℕ) :
    (w : ℤ) * (w.choose t : ℤ) =
      ((t + 1 : ℕ) : ℤ) * (w.choose (t + 1) : ℤ) + (t : ℤ) * (w.choose t : ℤ) := by
  by_cases htw : t ≤ w
  · have hch : w.choose t * (w - t) = w.choose (t + 1) * (t + 1) :=
      (Nat.choose_succ_right_eq w t).symm
    have hnat : w * w.choose t = (t + 1) * w.choose (t + 1) + t * w.choose t := by
      have hsub : w = (w - t) + t := (Nat.sub_add_cancel htw).symm
      calc w * w.choose t = ((w - t) + t) * w.choose t := by rw [← hsub]
        _ = w.choose t * (w - t) + t * w.choose t := by ring
        _ = w.choose (t + 1) * (t + 1) + t * w.choose t := by rw [hch]
        _ = (t + 1) * w.choose (t + 1) + t * w.choose t := by ring
    exact_mod_cast hnat
  · have hlt : w < t := Nat.lt_of_not_ge htw
    simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (show w < t + 1 by omega)]

/-- Exact polynomial identity `(a · w - b)^k = ∑_{t=0}^k newtonCoeff a b k t · C(w, t)`
valid for every natural number `w : ℕ`. -/
theorem sum_newtonCoeff_mul_choose (a b : ℤ) (k w : ℕ) :
    ∑ t ∈ Finset.range (k + 1), newtonCoeff a b k t * (w.choose t : ℤ) =
      (a * (w : ℤ) - b) ^ k := by
  induction k with
  | zero => simp [newtonCoeff]
  | succ k ih =>
    rw [pow_succ', ← ih, Finset.mul_sum]
    have hstep : ∀ t : ℕ,
        (a * (w : ℤ) - b) * (newtonCoeff a b k t * (w.choose t : ℤ)) =
          (a * (t : ℤ) - b) * newtonCoeff a b k t * (w.choose t : ℤ) +
            a * ((t + 1 : ℕ) : ℤ) * newtonCoeff a b k t * (w.choose (t + 1) : ℤ) := fun t => by
      have hm := mul_choose_eq_int w t
      calc (a * (w : ℤ) - b) * (newtonCoeff a b k t * (w.choose t : ℤ))
          = newtonCoeff a b k t * (a * ((w : ℤ) * (w.choose t : ℤ)) - b * (w.choose t : ℤ)) := by
              ring
        _ = newtonCoeff a b k t *
              (a * (((t + 1 : ℕ) : ℤ) * (w.choose (t + 1) : ℤ) + (t : ℤ) * (w.choose t : ℤ)) -
                b * (w.choose t : ℤ)) := by rw [hm]
        _ = (a * (t : ℤ) - b) * newtonCoeff a b k t * (w.choose t : ℤ) +
              a * ((t + 1 : ℕ) : ℤ) * newtonCoeff a b k t * (w.choose (t + 1) : ℤ) := by ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have hzero : newtonCoeff a b k (k + 1) = 0 := newtonCoeff_eq_zero_of_lt a b (Nat.lt_succ_self k)
    have hfirst :
        ∑ t ∈ Finset.range (k + 1), (a * (t : ℤ) - b) * newtonCoeff a b k t * (w.choose t : ℤ) =
          (∑ t ∈ Finset.range (k + 1),
              (a * ((t + 1 : ℕ) : ℤ) - b) * newtonCoeff a b k (t + 1) * (w.choose (t + 1) : ℤ)) +
            (-b * newtonCoeff a b k 0) * (w.choose 0 : ℤ) := by
      rw [Finset.sum_range_succ (f := fun t =>
        (a * ((t + 1 : ℕ) : ℤ) - b) * newtonCoeff a b k (t + 1) * (w.choose (t + 1) : ℤ)) k]
      rw [hzero, mul_zero, zero_mul, add_zero, Finset.sum_range_succ' _ k]
      simp
    rw [Finset.sum_range_succ' _ (k + 1), hfirst]
    simp only [newtonCoeff]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => by ring

/-- Explicit coefficient magnitude bound `|newtonCoeff a b k t| ≤ (2 * |a| * k + |b|) ^ k`,
giving a `polylog(n)`-bit integer bound when `k = O(log n / log c)` and `|b| = O(c log n)`. -/
theorem abs_newtonCoeff_le (a b : ℤ) (k : ℕ) :
    ∀ t : ℕ, |newtonCoeff a b k t| ≤ (2 * |a| * (k : ℤ) + |b|) ^ k := by
  induction k with
  | zero =>
    intro t
    cases t with
    | zero => simp [newtonCoeff]
    | succ t => simp [newtonCoeff]
  | succ k ih =>
    intro t
    have hbase_le : 2 * |a| * (k : ℤ) + |b| ≤ 2 * |a| * ((k + 1 : ℕ) : ℤ) + |b| := by
      have ha : 0 ≤ |a| := abs_nonneg a
      push_cast
      nlinarith
    have hbase_nonneg : 0 ≤ 2 * |a| * (k : ℤ) + |b| := by positivity
    have hpow_le : (2 * |a| * (k : ℤ) + |b|) ^ k ≤ (2 * |a| * ((k + 1 : ℕ) : ℤ) + |b|) ^ k :=
      pow_le_pow_left₀ hbase_nonneg hbase_le k
    cases t with
    | zero =>
      simp only [newtonCoeff, abs_mul, abs_neg]
      rw [pow_succ']
      have h1 : |b| ≤ 2 * |a| * ((k + 1 : ℕ) : ℤ) + |b| :=
        le_add_of_nonneg_left (by positivity)
      exact mul_le_mul h1 ((ih 0).trans hpow_le) (abs_nonneg _) (by positivity)
    | succ t =>
      by_cases htk : t ≤ k
      · simp only [newtonCoeff]
        have htri := abs_add_le
          ((a * ((t + 1 : ℕ) : ℤ) - b) * newtonCoeff a b k (t + 1))
          (a * ((t + 1 : ℕ) : ℤ) * newtonCoeff a b k t)
        have ht_le : ((t + 1 : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.succ_le_succ htk
        have h1 : |a * ((t + 1 : ℕ) : ℤ) - b| ≤ |a| * ((k + 1 : ℕ) : ℤ) + |b| := by
          calc |a * ((t + 1 : ℕ) : ℤ) - b|
              ≤ |a * ((t + 1 : ℕ) : ℤ)| + |b| := abs_sub _ _
            _ = |a| * ((t + 1 : ℕ) : ℤ) + |b| := by
                rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            _ ≤ |a| * ((k + 1 : ℕ) : ℤ) + |b| := by
                have ha : 0 ≤ |a| := abs_nonneg a
                nlinarith
        have h2 : |a * ((t + 1 : ℕ) : ℤ)| ≤ |a| * ((k + 1 : ℕ) : ℤ) := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          have ha : 0 ≤ |a| := abs_nonneg a
          nlinarith
        have hb1 := (ih (t + 1)).trans hpow_le
        have hb2 := (ih t).trans hpow_le
        calc |newtonCoeff a b (k + 1) (t + 1)|
            ≤ |a * ((t + 1 : ℕ) : ℤ) - b| * |newtonCoeff a b k (t + 1)| +
                |a * ((t + 1 : ℕ) : ℤ)| * |newtonCoeff a b k t| := by
              simpa [newtonCoeff, abs_mul] using htri
          _ ≤ (|a| * ((k + 1 : ℕ) : ℤ) + |b|) * (2 * |a| * ((k + 1 : ℕ) : ℤ) + |b|) ^ k +
                (|a| * ((k + 1 : ℕ) : ℤ)) * (2 * |a| * ((k + 1 : ℕ) : ℤ) + |b|) ^ k := by
              gcongr
          _ = (2 * |a| * ((k + 1 : ℕ) : ℤ) + |b|) ^ (k + 1) := by
              rw [pow_succ']
              ring
      · rw [newtonCoeff_eq_zero_of_lt a b (by omega), abs_zero]
        positivity

/-! ### Multilinear subset expansion and rectangular matrix factorization -/

/-- The monomial indicator `∏_{k ∈ S} x_k ∈ {0, 1}` for a subset `S ⊆ Fin d` and Boolean vector
`x : Fin d → Bool`. -/
def bitSubsetIndicator {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℤ :=
  if ∀ k ∈ S, x k = true then 1 else 0

/-- `bitSubsetIndicator` takes values in `{0, 1}`. -/
theorem bitSubsetIndicator_nonneg {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) :
    0 ≤ bitSubsetIndicator S x := by
  unfold bitSubsetIndicator; split_ifs <;> decide

/-- `bitSubsetIndicator` is at most `1`. -/
theorem bitSubsetIndicator_le_one {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) :
    bitSubsetIndicator S x ≤ 1 := by
  unfold bitSubsetIndicator; split_ifs <;> decide

/-- Summing the product of subset indicators over all `t`-element subsets `S ⊆ Fin d` equals
`C(⟨x, y⟩, t)`. -/
theorem sum_powersetCard_indicator_eq_choose {d : ℕ} (x y : Fin d → Bool) (t : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard t,
        bitSubsetIndicator S x * bitSubsetIndicator S y =
      ((bitInnerProd x y).choose t : ℤ) := by
  let W : Finset (Fin d) := Finset.univ.filter fun k => x k && y k
  have hWcard : W.card = bitInnerProd x y := (bitInnerProd_eq_card_filter x y).symm
  have hprod : ∀ S : Finset (Fin d),
      bitSubsetIndicator S x * bitSubsetIndicator S y =
        if S ⊆ W then (1 : ℤ) else 0 := fun S => by
    unfold bitSubsetIndicator
    have hiff : S ⊆ W ↔ (∀ k ∈ S, x k = true) ∧ (∀ k ∈ S, y k = true) := by
      simp only [Finset.subset_iff, W, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true]
      exact ⟨fun h => ⟨fun k hk => (h hk).1, fun k hk => (h hk).2⟩,
        fun h k hk => ⟨h.1 k hk, h.2 k hk⟩⟩
    simp only [hiff]
    split_ifs <;> tauto
  simp_rw [hprod]
  have hfilter : ((Finset.univ : Finset (Fin d)).powersetCard t).filter (fun S => S ⊆ W) =
      W.powersetCard t := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard, hWcard]

/-- Canonical equivalence indexing the `C(d, t)` subsets of `Fin d` of cardinality `t`. -/
noncomputable def powersetCardEquiv (d t : ℕ) :
    Fin (d.choose t) ≃ {S : Finset (Fin d) // S ∈ (Finset.univ : Finset (Fin d)).powersetCard t} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])).symm

/-- Left matrix `U'_{(t)} : Fin N × Fin (C(d, t)) → ℤ` whose `(i, S)` entry counts how many
vectors in group `grp i` have all coordinates in `S` equal to `1`. -/
noncomputable def ovGroupMatrix {N s d : ℕ} (grp : Fin N → Fin s → Fin d → Bool) (t : ℕ) :
    Matrix (Fin N) (Fin (d.choose t)) ℤ :=
  fun i col => ∑ l : Fin s, bitSubsetIndicator (powersetCardEquiv d t col).1 (grp i l)

/-- Right matrix `V_{(t)} : Fin (C(d, t)) × Fin N → ℤ` whose `(S, j)` entry is the indicator
`∏_{k ∈ S} Y j k ∈ {0, 1}`. -/
noncomputable def ovQueryMatrix {N d : ℕ} (Y : Fin N → Fin d → Bool) (t : ℕ) :
    Matrix (Fin (d.choose t)) (Fin N) ℤ :=
  fun col j => bitSubsetIndicator (powersetCardEquiv d t col).1 (Y j)

/-- Entries of `ovGroupMatrix` lie in `[0, s]`. -/
theorem abs_ovGroupMatrix_le {N s d : ℕ} (grp : Fin N → Fin s → Fin d → Bool) (t : ℕ)
    (i : Fin N) (col : Fin (d.choose t)) :
    |ovGroupMatrix grp t i col| ≤ (s : ℤ) := by
  have hnonneg : 0 ≤ ovGroupMatrix grp t i col :=
    Finset.sum_nonneg fun l _ => bitSubsetIndicator_nonneg _ _
  rw [abs_of_nonneg hnonneg]
  calc ovGroupMatrix grp t i col
      ≤ ∑ _l : Fin s, (1 : ℤ) := Finset.sum_le_sum fun l _ => bitSubsetIndicator_le_one _ _
    _ = (s : ℤ) := by simp

/-- Entries of `ovQueryMatrix` have absolute value at most `1`. -/
theorem abs_ovQueryMatrix_le {N d : ℕ} (Y : Fin N → Fin d → Bool) (t : ℕ)
    (col : Fin (d.choose t)) (j : Fin N) :
    |ovQueryMatrix Y t col j| ≤ 1 := by
  have hnonneg : 0 ≤ ovQueryMatrix Y t col j := bitSubsetIndicator_nonneg _ _
  rw [abs_of_nonneg hnonneg]
  exact bitSubsetIndicator_le_one _ _

/-- The `(i, j)` entry of `ovGroupMatrix grp t * ovQueryMatrix Y t` equals
`∑_{l : Fin s} C(⟨grp i l, Y j⟩, t)`. -/
theorem ovGroupMatrix_mul_ovQueryMatrix {N s d : ℕ}
    (grp : Fin N → Fin s → Fin d → Bool) (Y : Fin N → Fin d → Bool) (t : ℕ)
    (i j : Fin N) :
    (ovGroupMatrix grp t * ovQueryMatrix Y t) i j =
      ∑ l : Fin s, ((bitInnerProd (grp i l) (Y j)).choose t : ℤ) := by
  simp only [Matrix.mul_apply, ovGroupMatrix, ovQueryMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sum_powersetCard_indicator_eq_choose (grp i l) (Y j) t]
  rw [← Finset.sum_attach ((Finset.univ : Finset (Fin d)).powersetCard t)]
  exact Equiv.sum_comp (powersetCardEquiv d t)
    (fun S => bitSubsetIndicator S.1 (grp i l) * bitSubsetIndicator S.1 (Y j))

/-- **Exact matrix-product reduction for OV**: `ovGroupSumInt r q (grp i) (Y j)` equals the
`newtonCoeff`-weighted combination of the `q + 1` thin rectangular products
`ovGroupMatrix grp t * ovQueryMatrix Y t`. -/
theorem ovGroupSumInt_eq_matrix_mul {N s d : ℕ} (r q : ℕ)
    (grp : Fin N → Fin s → Fin d → Bool) (Y : Fin N → Fin d → Bool) (i j : Fin N) :
    ovGroupSumInt r q (grp i) (Y j) =
      ∑ t ∈ Finset.range (q + 1),
        newtonCoeff 1 (r : ℤ) q t * (ovGroupMatrix grp t * ovQueryMatrix Y t) i j := by
  rw [ovGroupSumInt_eq_sum]
  simp_rw [ovGroupMatrix_mul_ovQueryMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := sum_newtonCoeff_mul_choose 1 (r : ℤ) q (bitInnerProd (grp i l) (Y j))
  simpa only [one_mul] using h.symm

/-- **Exact matrix-product reduction for CP**: after `2d`-dimensional padding (`cpPadX`, `cpPadY`),
`cpGroupSumInt q (grp i) (Y j)` equals the `newtonCoeff 2 d`-weighted combination of `q + 1`
thin rectangular products in dimension `2d`. -/
theorem cpGroupSumInt_eq_matrix_mul {N s d : ℕ} (q : ℕ)
    (grp : Fin N → Fin s → Fin d → Bool) (Y : Fin N → Fin d → Bool) (i j : Fin N) :
    cpGroupSumInt q (grp i) (Y j) =
      ∑ t ∈ Finset.range (q + 1),
        newtonCoeff 2 (d : ℤ) q t *
          (ovGroupMatrix (fun a l => cpPadX (grp a l)) t *
            ovQueryMatrix (fun b => cpPadY (Y b)) t) i j := by
  rw [cpGroupSumInt_eq_sum]
  simp_rw [ovGroupMatrix_mul_ovQueryMatrix, bitInnerProd_cpPad, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (sum_newtonCoeff_mul_choose 2 (d : ℤ) q (hammingDist (grp i l) (Y j))).symm

/-! ### Monomial count upper bounds (`main.tex:321-324`) -/

private theorem exp_nat_eq_pow (k : ℕ) : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
  rw [← Real.exp_nat_mul, mul_one]

private theorem exp_nat_ge_pow_2718 (k : ℕ) : (2.718 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  rw [exp_nat_eq_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k

/-- For `2 * q ≤ D`, the binomial coefficients `C(D, t)` are nondecreasing for `t ≤ q`, so
`∑_{t=0}^q C(D, t) ≤ (q + 1) · C(D, q)`. -/
theorem sum_choose_le_mul_choose {D q : ℕ} (hq : 2 * q ≤ D) :
    ∑ t ∈ Finset.range (q + 1), D.choose t ≤ (q + 1) * D.choose q := by
  have hmono : ∀ t ≤ q, D.choose t ≤ D.choose q := by
    intro t ht
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ht
    have hrec : ∀ k : ℕ, t + k ≤ q → D.choose t ≤ D.choose (t + k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [← Nat.add_assoc]
        refine (ih (by omega)).trans ?_
        exact Nat.choose_le_succ_of_lt_half_left (by omega)
    simpa [← hm] using hrec m hm.symm.le
  calc ∑ t ∈ Finset.range (q + 1), D.choose t
      ≤ ∑ _t ∈ Finset.range (q + 1), D.choose q :=
        Finset.sum_le_sum fun t ht => hmono t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    _ = (q + 1) * D.choose q := by simp [Finset.sum_const]

/-- Real Stirling-free upper bound on `∑_{t=0}^q C(D, t)` for `1 ≤ q` and `2 * q ≤ D`. -/
theorem sum_choose_le_real {D q : ℕ} (hq1 : 1 ≤ q) (hqD : 2 * q ≤ D) :
    ((∑ t ∈ Finset.range (q + 1), D.choose t : ℕ) : ℝ) ≤
      ((q + 1 : ℕ) : ℝ) * (Real.exp 1 * (D : ℝ) / (q : ℝ)) ^ q := by
  calc ((∑ t ∈ Finset.range (q + 1), D.choose t : ℕ) : ℝ)
      ≤ (((q + 1) * D.choose q : ℕ) : ℝ) := by exact_mod_cast sum_choose_le_mul_choose hqD
    _ = ((q + 1 : ℕ) : ℝ) * (D.choose q : ℝ) := by push_cast; rfl
    _ ≤ ((q + 1 : ℕ) : ℝ) * (Real.exp 1 * (D : ℝ) / (q : ℝ)) ^ q := by
        gcongr
        exact Nat.choose_le_exp_mul_div_pow D q

/-- **Monomial count bound (`main.tex:321-324`)**: when `2 * q ≤ D`, `1 ≤ q`, and
`log(q + 1) + q · log(e · D / q) ≤ α · log n`, we have `∑_{t=0}^q C(D, t) ≤ n ^ α`. -/
theorem sum_choose_le_rpow_of_log_bound {D q n : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hq1 : 1 ≤ q) (hqD : 2 * q ≤ D)
    (hlog : Real.log ((q + 1 : ℕ) : ℝ) +
      (q : ℝ) * Real.log (Real.exp 1 * (D : ℝ) / (q : ℝ)) ≤ α * Real.log (n : ℝ)) :
    ((∑ t ∈ Finset.range (q + 1), D.choose t : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hratio_pos : 0 < Real.exp 1 * (D : ℝ) / (q : ℝ) := by positivity
  calc ((∑ t ∈ Finset.range (q + 1), D.choose t : ℕ) : ℝ)
      ≤ ((q + 1 : ℕ) : ℝ) * (Real.exp 1 * (D : ℝ) / (q : ℝ)) ^ q := sum_choose_le_real hq1 hqD
    _ = Real.exp (Real.log ((q + 1 : ℕ) : ℝ) +
          (q : ℝ) * Real.log (Real.exp 1 * (D : ℝ) / (q : ℝ))) := by
        rw [Real.exp_add, Real.exp_log (by positivity), mul_comm (q : ℝ),
          ← Real.rpow_def_of_pos hratio_pos, Real.rpow_natCast]
    _ ≤ Real.exp (α * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog
    _ = (n : ℝ) ^ α := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]

private theorem sum_choose_le_two_pow (D q : ℕ) :
    ∑ t ∈ Finset.range (q + 1), D.choose t ≤ 2 ^ D := by
  by_cases hle : q ≤ D
  · calc ∑ t ∈ Finset.range (q + 1), D.choose t
        ≤ ∑ t ∈ Finset.range (D + 1), D.choose t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => Nat.zero_le _)
      _ = 2 ^ D := Nat.sum_range_choose D
  · have hsub : ∑ t ∈ Finset.range (q + 1), D.choose t =
        ∑ t ∈ Finset.range (D + 1), D.choose t := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ ht => ?_
      simp only [Finset.mem_range, not_lt] at ht
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hsub, Nat.sum_range_choose]

private theorem log_10000_le : Real.log 10000 ≤ 10 := by
  refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
  have h10 := exp_nat_ge_pow_2718 10
  have hnum : (10000 : ℝ) ≤ (2.718 : ℝ) ^ 10 := by norm_num
  simpa using hnum.trans h10

private theorem log_log_le_002_mul {x : ℝ} (hx : 13000 ≤ x) :
    Real.log x ≤ 0.002 * x := by
  have hx0 : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 10000 by linarith)
  rw [Real.log_div hx0.ne' (by norm_num)] at h
  linarith [log_10000_le]

/-- Concrete regime instantiation of the monomial count bound (`main.tex:321-324`):
for any `c ≥ 512`, `D ≤ 2 * c * log₂ n`, and `q ≤ log₂ n / (50 * log₂ c)` with `n`
sufficiently large, the total number of multilinear monomials of degree `≤ q` in `D` variables
is at most `n ^ (0.05 : ℝ)`. -/
theorem monomial_count_le_rpow_large_c {c : ℝ} (hc : 512 ≤ c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ D q : ℕ,
      (D : ℝ) ≤ 2 * c * Real.logb 2 (n : ℝ) →
      1 ≤ q →
      (q : ℝ) ≤ Real.logb 2 (n : ℝ) / (50 * Real.logb 2 c) →
      ((∑ t ∈ Finset.range (q + 1), D.choose t : ℕ) : ℝ) ≤ (n : ℝ) ^ (0.05 : ℝ) := by
  have hc_pos : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc_ge : 9 ≤ Real.logb 2 c := by
    have h9 : (2 : ℝ) ^ (9 : ℕ) ≤ c := by norm_num; linarith
    have hlog9 : Real.logb 2 ((2 : ℝ) ^ (9 : ℕ)) = 9 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      norm_num
    rw [← hlog9]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h9
  have hlogc_pos : 0 < Real.logb 2 c := by linarith
  have hln_c_pos : 0 < Real.log c := Real.log_pos (by linarith)
  have hconst_ratio : Real.log (100 * Real.exp 1 * c * Real.logb 2 c) ≤ 2.4 * Real.log c := by
    have hlogc_ln : Real.logb 2 c = Real.log c / Real.log 2 := rfl
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    have hlog_ge6 : (6.2 : ℝ) ≤ Real.log c := by
      have h1 : 9 * Real.log 2 ≤ Real.log c := by
        rw [Real.logb] at hlogc_ge
        exact (le_div_iff₀ hlog2_pos).mp hlogc_ge
      linarith
    have hsub : Real.log (Real.log c) ≤ 0.35 * Real.log c := by
      have hdiv_pos : 0 < Real.log c / 6.2 := div_pos hln_c_pos (by norm_num)
      have htan : Real.log (Real.log c) - Real.log 6.2 ≤ Real.log c / 6.2 - 1 := by
        have h := Real.log_le_sub_one_of_pos hdiv_pos
        rwa [Real.log_div hln_c_pos.ne' (by norm_num)] at h
      have hlog62 : Real.log 6.2 ≤ 1.85 := by
        refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
        have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h085 : (1 : ℝ) + 0.85 + 0.85 ^ 2 / 2 + 0.85 ^ 3 / 6 ≤ Real.exp 0.85 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.85) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have h185 : Real.exp 1.85 = Real.exp 1 * Real.exp 0.85 := by
          rw [← Real.exp_add]; norm_num
        rw [h185]
        nlinarith
      have hdiv_le : Real.log c / 6.2 ≤ 0.17 * Real.log c := by
        rw [div_le_iff₀ (by norm_num)]
        linarith
      linarith
    have hlog_const : Real.log (100 * Real.exp 1 / Real.log 2) ≤ 6.1 := by
      refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
      have hbound : 100 * Real.exp 1 / Real.log 2 ≤ 435 := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith [he3, hlog2_gt]
      have h6 : (2.718 : ℝ) ^ 6 ≤ Real.exp 6 := by simpa using exp_nat_ge_pow_2718 6
      have h01 : (1.1 : ℝ) ≤ Real.exp 0.1 := by
        have := Real.add_one_le_exp (0.1 : ℝ); linarith
      have h61 : Real.exp 6.1 = Real.exp 6 * Real.exp 0.1 := by
        rw [← Real.exp_add]; norm_num
      have hpow : (400 : ℝ) ≤ (2.718 : ℝ) ^ 6 := by norm_num
      rw [h61]
      nlinarith
    have heq : 100 * Real.exp 1 * c * Real.logb 2 c =
        (100 * Real.exp 1 / Real.log 2) * c * Real.log c := by
      rw [hlogc_ln]; ring
    rw [heq, Real.log_mul (by positivity) hln_c_pos.ne',
      Real.log_mul (by positivity) hc_pos.ne']
    linarith
  refine ⟨Nat.ceil (Real.exp 14000) + 2, fun n hn D q hD hq1 hq_le => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hln_ge : (14000 : ℝ) ≤ Real.log (n : ℝ) := by
    refine (Real.le_log_iff_exp_le hn_pos).mpr ?_
    have hceil : Real.exp 14000 ≤ (Nat.ceil (Real.exp 14000) : ℝ) := Nat.le_ceil _
    have hn' : (Nat.ceil (Real.exp 14000) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show _ ≤ n by omega)
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlogn_pos hlog2_pos
  by_cases hqD : 2 * q ≤ D
  · set Q : ℝ := Real.logb 2 (n : ℝ) / (50 * Real.logb 2 c)
    have hQ_pos : 0 < Q := by positivity
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hmono_q : (q : ℝ) * Real.log (Real.exp 1 * (D : ℝ) / (q : ℝ)) ≤
        Q * Real.log (Real.exp 1 * (2 * c * Real.logb 2 (n : ℝ)) / Q) := by
      set D' : ℝ := 2 * c * Real.logb 2 (n : ℝ)
      have hD'_pos : 0 < D' := by positivity
      have h1 : (q : ℝ) * Real.log (Real.exp 1 * (D : ℝ) / (q : ℝ)) ≤
          (q : ℝ) * Real.log (Real.exp 1 * D' / (q : ℝ)) := by gcongr
      have hDQ : 1 ≤ D' / Q := by
        dsimp only [D', Q]
        have : 2 * c * Real.logb 2 (n : ℝ) / (Real.logb 2 (n : ℝ) / (50 * Real.logb 2 c)) =
            100 * c * Real.logb 2 c := by field_simp; ring
        rw [this]; nlinarith
      have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * D' / Q) := by
        have he : Real.exp 1 ≤ Real.exp 1 * (D' / Q) :=
          le_mul_of_one_le_right (Real.exp_pos 1).le hDQ
        have : Real.exp 1 * (D' / Q) = Real.exp 1 * D' / Q := by ring
        rw [this] at he
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.exp 1 * D' / Q) := Real.log_le_log (Real.exp_pos 1) he
      have hlogQq : (q : ℝ) * Real.log (Q / (q : ℝ)) ≤ Q - (q : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hQ_pos hq_pos)
        have hm := mul_le_mul_of_nonneg_left h hq_pos.le
        have hsimp : (q : ℝ) * (Q / (q : ℝ) - 1) = Q - (q : ℝ) := by field_simp
        linarith
      have hsplit : (q : ℝ) * Real.log (Real.exp 1 * D' / (q : ℝ)) =
          (q : ℝ) * Real.log (Real.exp 1 * D' / Q) + (q : ℝ) * Real.log (Q / (q : ℝ)) := by
        rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
        congr 2; field_simp
      have hdiff : (q : ℝ) * Real.log (Real.exp 1 * D' / (q : ℝ)) ≤
          Q * Real.log (Real.exp 1 * D' / Q) := by
        rw [hsplit]
        nlinarith [hlogQq, hlog_ge1, hq_le]
      exact h1.trans hdiff
    have hQ_term : Q * Real.log (Real.exp 1 * (2 * c * Real.logb 2 (n : ℝ)) / Q) ≤
        0.048 * Real.log (n : ℝ) := by
      have hinside : Real.exp 1 * (2 * c * Real.logb 2 (n : ℝ)) / Q =
          100 * Real.exp 1 * c * Real.logb 2 c := by
        dsimp only [Q]; field_simp; ring
      rw [hinside]
      have hQ_eq : Q = Real.log (n : ℝ) / (50 * Real.log c) := by
        dsimp only [Q]; simp only [Real.logb]; field_simp
      rw [hQ_eq]
      calc Real.log (n : ℝ) / (50 * Real.log c) * Real.log (100 * Real.exp 1 * c * Real.logb 2 c)
          ≤ Real.log (n : ℝ) / (50 * Real.log c) * (2.4 * Real.log c) := by gcongr
        _ = 0.048 * Real.log (n : ℝ) := by field_simp; norm_num
    have hlogq1 : Real.log ((q + 1 : ℕ) : ℝ) ≤ 0.002 * Real.log (n : ℝ) := by
      have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        have hQ_small : Q ≤ 0.005 * Real.log (n : ℝ) := by
          have hQ_eq : Q = Real.log (n : ℝ) / (50 * Real.log c) := by
            dsimp only [Q]; simp only [Real.logb]; field_simp
          rw [hQ_eq, div_le_iff₀ (by positivity)]
          have hlog6 : (6 : ℝ) ≤ Real.log c := by
            have h1 : 9 * Real.log 2 ≤ Real.log c := by
              rw [Real.logb] at hlogc_ge
              exact (le_div_iff₀ hlog2_pos).mp hlogc_ge
            linarith [Real.log_two_gt_d9]
          nlinarith
        push_cast; linarith
      exact (Real.log_le_log (by positivity) hq1_le).trans (log_log_le_002_mul (by linarith))
    exact sum_choose_le_rpow_of_log_bound hn1 hq1 hqD (by linarith)
  · have hD_le : (D : ℝ) ≤ 2 * (q : ℝ) := by
      have : D ≤ 2 * q := by omega
      exact_mod_cast this
    have h2D : (2 : ℝ) ^ D ≤ (n : ℝ) ^ (0.05 : ℝ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hq_bound : (q : ℝ) ≤ Real.log (n : ℝ) / (450 * Real.log 2) := by
        have h1 : (q : ℝ) ≤ Real.logb 2 (n : ℝ) / (50 * 9) :=
          hq_le.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
        rw [Real.logb, div_div, mul_comm (Real.log 2)] at h1
        linarith
      have hq2 : Real.log 2 * (2 * (q : ℝ)) ≤ (2 / 450) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hq_bound hlog2_pos.le
        have hsimp : Real.log 2 * (Real.log (n : ℝ) / (450 * Real.log 2)) =
            Real.log (n : ℝ) / 450 := by field_simp
        linarith
      have h2d : Real.log 2 * (D : ℝ) ≤ Real.log 2 * (2 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hD_le hlog2_pos.le
      linarith
    exact (by exact_mod_cast sum_choose_le_two_pow D q :
      ((∑ t ∈ Finset.range (q + 1), D.choose t : ℕ) : ℝ) ≤ (2 : ℝ) ^ D).trans h2D

/-- Monomial count bound for the bounded-constant regime `1 < c ≤ 512`: choosing
`q ≤ log₂ n / 5000` still keeps the number of degree-`≤ q` monomials in `D ≤ 2 * c * log₂ n`
variables at most `n ^ (0.05 : ℝ)`. -/
theorem monomial_count_le_rpow_small_c {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 512) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ D q : ℕ,
      (D : ℝ) ≤ 2 * c * Real.logb 2 (n : ℝ) →
      1 ≤ q →
      (q : ℝ) ≤ Real.logb 2 (n : ℝ) / 5000 →
      ((∑ t ∈ Finset.range (q + 1), D.choose t : ℕ) : ℝ) ≤ (n : ℝ) ^ (0.05 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  refine ⟨Nat.ceil (Real.exp 14000) + 2, fun n hn D q hD hq1 hq_le => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hln_ge : (14000 : ℝ) ≤ Real.log (n : ℝ) := by
    refine (Real.le_log_iff_exp_le hn_pos).mpr ?_
    have hceil : Real.exp 14000 ≤ (Nat.ceil (Real.exp 14000) : ℝ) := Nat.le_ceil _
    have hn' : (Nat.ceil (Real.exp 14000) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show _ ≤ n by omega)
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlogn_pos hlog2_pos
  by_cases hqD : 2 * q ≤ D
  · set Q : ℝ := Real.logb 2 (n : ℝ) / 5000
    set D' : ℝ := 1024 * Real.logb 2 (n : ℝ)
    have hQ_pos : 0 < Q := by positivity
    have hD'_pos : 0 < D' := by positivity
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hD_le_D' : (D : ℝ) ≤ D' := by
      dsimp only [D']
      nlinarith
    have h1 : (q : ℝ) * Real.log (Real.exp 1 * (D : ℝ) / (q : ℝ)) ≤
        (q : ℝ) * Real.log (Real.exp 1 * D' / (q : ℝ)) := by gcongr
    have hDQ : D' / Q = 5120000 := by
      dsimp only [D', Q]; field_simp; norm_num
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * D' / Q) := by
      have he : Real.exp 1 ≤ Real.exp 1 * (D' / Q) :=
        le_mul_of_one_le_right (Real.exp_pos 1).le (by rw [hDQ]; norm_num)
      have : Real.exp 1 * (D' / Q) = Real.exp 1 * D' / Q := by ring
      rw [this] at he
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * D' / Q) := Real.log_le_log (Real.exp_pos 1) he
    have hlogQq : (q : ℝ) * Real.log (Q / (q : ℝ)) ≤ Q - (q : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hQ_pos hq_pos)
      have hm := mul_le_mul_of_nonneg_left h hq_pos.le
      have hsimp : (q : ℝ) * (Q / (q : ℝ) - 1) = Q - (q : ℝ) := by field_simp
      linarith
    have hsplit : (q : ℝ) * Real.log (Real.exp 1 * D' / (q : ℝ)) =
        (q : ℝ) * Real.log (Real.exp 1 * D' / Q) + (q : ℝ) * Real.log (Q / (q : ℝ)) := by
      rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
      congr 2; field_simp
    have hmono : (q : ℝ) * Real.log (Real.exp 1 * D' / (q : ℝ)) ≤
        Q * Real.log (Real.exp 1 * D' / Q) := by
      rw [hsplit]
      nlinarith [hlogQq, hlog_ge1, hq_le]
    have hlog_big : Real.log (Real.exp 1 * D' / Q) ≤ 17 := by
      rw [show Real.exp 1 * D' / Q = Real.exp 1 * (D' / Q) by ring, hDQ]
      refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
      have h16 : (2.718 : ℝ) ^ 16 ≤ Real.exp 16 := by simpa using exp_nat_ge_pow_2718 16
      have h17 : Real.exp 17 = Real.exp 1 * Real.exp 16 := by rw [← Real.exp_add]; norm_num
      have hnum : (5120000 : ℝ) ≤ (2.718 : ℝ) ^ 16 := by norm_num
      rw [h17]
      nlinarith [Real.exp_pos 1]
    have hQ_bound : Q * Real.log (Real.exp 1 * D' / Q) ≤ 0.04 * Real.log (n : ℝ) := by
      have hQ_le : Q ≤ Real.log (n : ℝ) / (5000 * 0.69) := by
        dsimp only [Q]
        rw [Real.logb, div_div, mul_comm (Real.log 2)]
        exact div_le_div_of_nonneg_left hlogn_pos.le (by positivity) (by nlinarith)
      have hmul := mul_le_mul hQ_le hlog_big (by linarith) (by positivity)
      linarith
    have hlogq1 : Real.log ((q + 1 : ℕ) : ℝ) ≤ 0.002 * Real.log (n : ℝ) := by
      have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        have hQ_le : Q ≤ Real.log (n : ℝ) / 3000 := by
          dsimp only [Q]
          rw [Real.logb, div_div, mul_comm (Real.log 2)]
          exact div_le_div_of_nonneg_left hlogn_pos.le (by positivity) (by nlinarith)
        push_cast; linarith
      exact (Real.log_le_log (by positivity) hq1_le).trans (log_log_le_002_mul (by linarith))
    exact sum_choose_le_rpow_of_log_bound hn1 hq1 hqD (by linarith)
  · have hD_le : (D : ℝ) ≤ 2 * (q : ℝ) := by
      have : D ≤ 2 * q := by omega
      exact_mod_cast this
    have h2D : (2 : ℝ) ^ D ≤ (n : ℝ) ^ (0.05 : ℝ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hq_bound : Real.log 2 * (q : ℝ) ≤ Real.log (n : ℝ) / 5000 := by
        rw [Real.logb] at hq_le
        have := mul_le_mul_of_nonneg_left hq_le hlog2_pos.le
        have hsimp : Real.log 2 * (Real.log (n : ℝ) / Real.log 2 / 5000) =
            Real.log (n : ℝ) / 5000 := by field_simp
        linarith
      have h2d : Real.log 2 * (D : ℝ) ≤ Real.log 2 * (2 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hD_le hlog2_pos.le
      linarith
    exact (by exact_mod_cast sum_choose_le_two_pow D q :
      ((∑ t ∈ Finset.range (q + 1), D.choose t : ℕ) : ℝ) ≤ (2 : ℝ) ^ D).trans h2D

end Papers.arxiv_2410_22477

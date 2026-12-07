module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pang Ern, "Finding Squares in a
   Product of Squares", arXiv:2411.00012, https://arxiv.org/abs/2411.00012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00012.AnalyticBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Restricted Prime-Sum Lower Bound for $n \ge 1831$

Formalization in Lean 4 under standard Lean axioms of the explicit prime-sum lower bound for
$n \ge 1831$ (`lines 452–457`, Eq. (80)) of Thang Pang Ern,
*Finding Squares in a Product involving Squares*, `arXiv:2411.00012v2`
(`main.tex`), together with universe-polymorphic balanced binary
prime-witness trees used to certify partial sums of $\frac{\log p}{p - 1}$.

## Main declarations

- `Papers.«arxiv-2411.00012».BinTree`: balanced binary witness tree carrier and sum-bound lemmas.
- `Papers.«arxiv-2411.00012».four_add_log_two_div_four_lt_sumLogDivPredNotModFourOne_of_ge_1831`:
  $4 + \frac{\log 2}{4} < \sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1}$ for
  $n \ge 1831$.
- `Papers.«arxiv-2411.00012».rat_41732_lt_sumLogDivPredNotModFourOne_of_ge_1831`:
  $\frac{41732}{10000} < \sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1}$ for
  $n \ge 1831$.

## Source correspondence

Corresponds to `main.tex` (`lines 452–457`, Eq. (80)).
-/

namespace Papers.arxiv_2411_00012

@[expose] public section

/-! ### Balanced prime-witness trees -/

/-- Balanced binary tree of prime-witness records. -/
inductive BinTree (α : Type*) where
  | leaf : α → BinTree α
  | node : BinTree α → BinTree α → BinTree α

/-- Associative fold over a `BinTree`. -/
def BinTree.fold {α β : Type*} (f : α → β) (op : β → β → β) : BinTree α → β
  | .leaf x => f x
  | .node l r => op (l.fold f op) (r.fold f op)

/-- Universal predicate lifting to all leaves of a `BinTree`. -/
def BinTree.allProp {α : Type*} (P : α → Prop) : BinTree α → Prop
  | .leaf x => P x
  | .node l r => l.allProp P ∧ r.allProp P

@[simp]
theorem BinTree.allProp_leaf {α : Type*} (P : α → Prop) (x : α) :
    (BinTree.leaf x).allProp P ↔ P x :=
  Iff.rfl

@[simp]
theorem BinTree.allProp_node {α : Type*} (P : α → Prop) (l r : BinTree α) :
    (BinTree.node l r).allProp P ↔ l.allProp P ∧ r.allProp P :=
  Iff.rfl

/-- Boolean universal predicate check over all leaves of a `BinTree`. -/
def BinTree.allBool {α : Type*} (p : α → Bool) : BinTree α → Bool
  | .leaf x => p x
  | .node l r => l.allBool p && r.allBool p

/-- Leftmost key of a `BinTree`. -/
def BinTree.minKey {α : Type*} (key : α → ℕ) : BinTree α → ℕ
  | .leaf x => key x
  | .node l _ => l.minKey key

/-- Rightmost key of a `BinTree`. -/
def BinTree.maxKey {α : Type*} (key : α → ℕ) : BinTree α → ℕ
  | .leaf x => key x
  | .node _ r => r.maxKey key

/-- Strict in-order key monotonicity of a `BinTree`. -/
def BinTree.sortedBy {α : Type*} (key : α → ℕ) : BinTree α → Prop
  | .leaf _ => True
  | .node l r => l.sortedBy key ∧ r.sortedBy key ∧ l.maxKey key < r.minKey key

/-- Boolean check for strict in-order key monotonicity of a `BinTree`. -/
def BinTree.isSortedBy {α : Type*} (key : α → ℕ) : BinTree α → Bool
  | .leaf _ => true
  | .node l r => l.isSortedBy key && r.isSortedBy key && decide (l.maxKey key < r.minKey key)

/-- Finset of keys appearing in a `BinTree`. -/
def BinTree.keySet {α : Type*} (key : α → ℕ) : BinTree α → Finset ℕ
  | .leaf x => {key x}
  | .node l r => l.keySet key ∪ r.keySet key

theorem BinTree.allProp_of_allBool {α : Type*} (p : α → Bool) :
    ∀ t : BinTree α, t.allBool p = true → t.allProp (fun x ↦ p x = true)
  | .leaf _, h => h
  | .node l r, h => by
    simp only [BinTree.allBool, Bool.and_eq_true] at h
    exact ⟨l.allProp_of_allBool p h.1, r.allProp_of_allBool p h.2⟩

theorem BinTree.sortedBy_of_isSortedBy {α : Type*} (key : α → ℕ) :
    ∀ t : BinTree α, t.isSortedBy key = true → t.sortedBy key
  | .leaf _, _ => trivial
  | .node l r, h => by
    simp only [BinTree.isSortedBy, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨l.sortedBy_of_isSortedBy key h.1.1, r.sortedBy_of_isSortedBy key h.1.2, h.2⟩

theorem BinTree.minKey_le_maxKey {α : Type*} (key : α → ℕ) :
    ∀ t : BinTree α, t.sortedBy key → t.minKey key ≤ t.maxKey key
  | .leaf _, _ => le_rfl
  | .node l r, ⟨hl, hr, hlr⟩ =>
    (l.minKey_le_maxKey key hl).trans ((le_of_lt hlr).trans (r.minKey_le_maxKey key hr))

theorem BinTree.mem_keySet_bounds {α : Type*} (key : α → ℕ) :
    ∀ (t : BinTree α) {k : ℕ}, t.sortedBy key → k ∈ t.keySet key →
      t.minKey key ≤ k ∧ k ≤ t.maxKey key
  | .leaf x, k, _, hk => by
    simp only [BinTree.keySet, Finset.mem_singleton] at hk
    subst hk
    exact ⟨le_rfl, le_rfl⟩
  | .node l r, k, ⟨hl, hr, hlr⟩, hk => by
    simp only [BinTree.keySet, Finset.mem_union] at hk
    rcases hk with hkl | hkr
    · obtain ⟨h1, h2⟩ := l.mem_keySet_bounds key hl hkl
      exact ⟨h1, h2.trans ((le_of_lt hlr).trans (r.minKey_le_maxKey key hr))⟩
    · obtain ⟨h1, h2⟩ := r.mem_keySet_bounds key hr hkr
      exact ⟨(l.minKey_le_maxKey key hl).trans ((le_of_lt hlr).trans h1), h2⟩

theorem BinTree.allProp_iff_and {α : Type*} (P Q : α → Prop) :
    ∀ t : BinTree α, t.allProp (fun x ↦ P x ∧ Q x) ↔ t.allProp P ∧ t.allProp Q
  | .leaf _ => Iff.rfl
  | .node l r => by
    simp only [BinTree.allProp, BinTree.allProp_iff_and]
    tauto

theorem BinTree.sum_le_sumLogDivPredNotModFourOne {α : Type*} (key : α → ℕ)
    (coeff : α → ℕ) {N B D : ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D) :
    ∀ t : BinTree α, t.sortedBy key →
      t.allProp (fun x ↦
        key x ≤ N ∧ (key x).Prime ∧ key x % 4 ≠ 1 ∧
          (2 : ℕ) ^ coeff x ≤ (key x) ^ B) →
      ((t.fold (fun x ↦ (D * coeff x) / (B * (key x - 1))) (· + ·) : ℕ) : ℝ) / (D : ℝ) *
        Real.log 2 ≤
        ∑ p ∈ t.keySet key, Real.log (p : ℝ) / ((p : ℝ) - 1)
  | .leaf x, _, ⟨_, hp, _, hpow⟩ => by
    simp only [BinTree.fold, BinTree.keySet, Finset.sum_singleton]
    have hp2 : 2 ≤ key x := hp.two_le
    have hp_real : (2 : ℝ) ≤ (key x : ℝ) := by exact_mod_cast hp2
    have hsub_pos : (0 : ℝ) < (key x : ℝ) - 1 := by linarith
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hpow_real : ((2 : ℝ) ^ coeff x) ≤ ((key x : ℝ) ^ B) := by exact_mod_cast hpow
    have hlog_pow :
        (coeff x : ℝ) * Real.log 2 ≤ (B : ℝ) * Real.log (key x : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow_real
      rwa [Real.log_pow, Real.log_pow] at h1
    have hdiv_le :
        (coeff x : ℝ) / ((B : ℝ) * ((key x : ℝ) - 1)) * Real.log 2 ≤
          Real.log (key x : ℝ) / ((key x : ℝ) - 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hB_pos hsub_pos) hsub_pos]
      have hmul := mul_le_mul_of_nonneg_right hlog_pow hsub_pos.le
      nlinarith
    have hcast_div :
        (((D * coeff x) / (B * (key x - 1)) : ℕ) : ℝ) ≤
          (D : ℝ) * (coeff x : ℝ) / ((B : ℝ) * ((key x : ℝ) - 1)) := by
      have h1 :
          (((D * coeff x) / (B * (key x - 1)) : ℕ) : ℝ) ≤
            ((D * coeff x : ℕ) : ℝ) / ((B * (key x - 1) : ℕ) : ℝ) :=
        Nat.cast_div_le
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ key x), Nat.cast_one] at h1
      exact h1
    have hscaled := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcast_div hD_pos.le) hlog2_nn
    have hcancel :
        (D : ℝ) * (coeff x : ℝ) / ((B : ℝ) * ((key x : ℝ) - 1)) / (D : ℝ) =
          (coeff x : ℝ) / ((B : ℝ) * ((key x : ℝ) - 1)) := by
      field_simp
    rw [hcancel] at hscaled
    exact hscaled.trans hdiv_le
  | .node l r, ⟨hl_s, hr_s, hlr⟩, ⟨hl_p, hr_p⟩ => by
    have hdisj : Disjoint (l.keySet key) (r.keySet key) := by
      rw [Finset.disjoint_left]
      intro k hkl hkr
      have h1 := (l.mem_keySet_bounds key hl_s hkl).2
      have h2 := (r.mem_keySet_bounds key hr_s hkr).1
      omega
    simp only [BinTree.fold, BinTree.keySet, Nat.cast_add]
    rw [Finset.sum_union hdisj, add_div, add_mul]
    exact add_le_add
      (l.sum_le_sumLogDivPredNotModFourOne key coeff hB hD hl_s hl_p)
      (r.sum_le_sumLogDivPredNotModFourOne key coeff hB hD hr_s hr_p)

theorem BinTree.keySet_subset {α : Type*} (key : α → ℕ) {N : ℕ} :
    ∀ t : BinTree α,
      t.allProp (fun x ↦ key x ≤ N ∧ (key x).Prime ∧ key x % 4 ≠ 1) →
      t.keySet key ⊆ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1)
  | .leaf x, ⟨hkN, hp, hp4⟩ => by
    simp only [BinTree.keySet, Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.pos, hkN⟩, hp, hp4⟩
  | .node l r, ⟨hl, hr⟩ => by
    simp only [BinTree.keySet, Finset.union_subset_iff]
    exact ⟨l.keySet_subset key hl, r.keySet_subset key hr⟩

theorem BinTree.bound_sumLogDivPredNotModFourOne {α : Type*} (key : α → ℕ)
    (coeff : α → ℕ) {N B D : ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D) (t : BinTree α)
    (hsort : t.sortedBy key)
    (hprop : t.allProp (fun x ↦
      key x ≤ N ∧ (key x).Prime ∧ key x % 4 ≠ 1 ∧
        (2 : ℕ) ^ coeff x ≤ (key x) ^ B)) :
    ((t.fold (fun x ↦ (D * coeff x) / (B * (key x - 1))) (· + ·) : ℕ) : ℝ) / (D : ℝ) *
      Real.log 2 ≤ sumLogDivPredNotModFourOne N := by
  have h1 := t.sum_le_sumLogDivPredNotModFourOne key coeff hB hD hsort hprop
  have hsub : t.keySet key ⊆ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 ≠ 1) := by
    refine t.keySet_subset key ?_
    rw [BinTree.allProp_iff_and] at hprop ⊢
    refine ⟨hprop.1, ?_⟩
    have h2 := hprop.2
    rw [BinTree.allProp_iff_and] at h2 ⊢
    refine ⟨h2.1, ?_⟩
    have h3 := h2.2
    rw [BinTree.allProp_iff_and] at h3
    exact h3.1
  have h2 : ∑ p ∈ t.keySet key, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
      sumLogDivPredNotModFourOne N := by
    rw [sumLogDivPredNotModFourOne_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
    simp only [Finset.mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.1.two_le
    exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
  exact h1.trans h2

private def witnessTree1831 : BinTree (ℕ × ℕ × ℕ) :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (2, 16, 0)) (BinTree.leaf (3, 25, 46))) (BinTree.node (
  BinTree.leaf (7, 44, 117)) (BinTree.leaf (11, 55, 44)))) (BinTree.node (BinTree.node (
  BinTree.leaf (19, 67, 123)) (BinTree.leaf (23, 72, 48))) (BinTree.node (BinTree.leaf (31,
  79, 34)) (BinTree.node (BinTree.leaf (43, 86, 104)) (BinTree.leaf (47, 88, 111)))))) (
  BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (59, 94, 15)) (BinTree.leaf (67, 97,
  7))) (BinTree.node (BinTree.leaf (71, 98, 50)) (BinTree.leaf (79, 100, 110)))) (
  BinTree.node (BinTree.node (BinTree.leaf (83, 102, 0)) (BinTree.leaf (103, 106, 125))) (
  BinTree.node (BinTree.leaf (107, 107, 110)) (BinTree.node (BinTree.leaf (127, 111, 104)) (
  BinTree.leaf (131, 112, 68))))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (139, 113, 115)) (BinTree.leaf (151, 115, 104))) (BinTree.node (BinTree.leaf (
  163, 117, 74)) (BinTree.leaf (167, 118, 17)))) (BinTree.node (BinTree.node (BinTree.leaf (
  179, 119, 94)) (BinTree.leaf (191, 121, 30))) (BinTree.node (BinTree.leaf (199, 122, 23)) (
  BinTree.node (BinTree.leaf (211, 123, 68)) (BinTree.leaf (223, 124, 104)))))) (BinTree.node
  (BinTree.node (BinTree.node (BinTree.leaf (227, 125, 28)) (BinTree.leaf (239, 126, 52))) (
  BinTree.node (BinTree.leaf (251, 127, 69)) (BinTree.leaf (263, 128, 79)))) (BinTree.node (
  BinTree.node (BinTree.leaf (271, 129, 40)) (BinTree.leaf (283, 130, 40))) (BinTree.node (
  BinTree.leaf (307, 132, 24)) (BinTree.node (BinTree.leaf (311, 132, 63)) (BinTree.leaf (
  331, 133, 119)))))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node
  (BinTree.leaf (347, 135, 2)) (BinTree.leaf (359, 135, 103))) (BinTree.node (BinTree.leaf (
  367, 136, 40)) (BinTree.leaf (379, 137, 7)))) (BinTree.node (BinTree.node (BinTree.leaf (
  383, 137, 38)) (BinTree.leaf (419, 139, 47))) (BinTree.node (BinTree.leaf (431, 140, 3)) (
  BinTree.node (BinTree.leaf (439, 140, 57)) (BinTree.leaf (443, 140, 84)))))) (BinTree.node (
  BinTree.node (BinTree.node (BinTree.leaf (463, 141, 86)) (BinTree.leaf (467, 141, 112))) (
  BinTree.node (BinTree.leaf (479, 142, 59)) (BinTree.leaf (487, 142, 108)))) (BinTree.node (
  BinTree.node (BinTree.leaf (491, 143, 4)) (BinTree.leaf (499, 143, 52))) (BinTree.node (
  BinTree.leaf (503, 143, 75)) (BinTree.node (BinTree.leaf (523, 144, 62)) (BinTree.leaf (
  547, 145, 67))))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  563, 146, 24)) (BinTree.leaf (571, 146, 66))) (BinTree.node (BinTree.leaf (587, 147, 19)) (
  BinTree.leaf (599, 147, 79)))) (BinTree.node (BinTree.node (BinTree.leaf (607, 147, 118)) (
  BinTree.leaf (619, 148, 48))) (BinTree.node (BinTree.leaf (631, 148, 105)) (BinTree.node (
  BinTree.leaf (643, 149, 33)) (BinTree.leaf (647, 149, 51)))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (659, 149, 105)) (BinTree.leaf (683, 150, 83))) (BinTree.node (
  BinTree.leaf (691, 150, 117)) (BinTree.node (BinTree.leaf (719, 151, 107)) (BinTree.leaf (
  727, 152, 11))))) (BinTree.node (BinTree.node (BinTree.leaf (739, 152, 60)) (BinTree.leaf (
  743, 152, 76))) (BinTree.node (BinTree.leaf (751, 152, 107)) (BinTree.node (BinTree.leaf (
  787, 153, 118)) (BinTree.leaf (811, 154, 78))))))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (823, 154, 122)) (
  BinTree.leaf (827, 155, 8))) (BinTree.node (BinTree.leaf (839, 155, 51)) (BinTree.leaf (
  859, 155, 120)))) (BinTree.node (BinTree.node (BinTree.leaf (863, 156, 6)) (BinTree.leaf (
  883, 156, 74))) (BinTree.node (BinTree.leaf (887, 156, 87)) (BinTree.node (BinTree.leaf (
  907, 157, 25)) (BinTree.leaf (911, 157, 38)))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.leaf (919, 157, 64)) (BinTree.leaf (947, 158, 25))) (BinTree.node (BinTree.leaf (
  967, 158, 86)) (BinTree.leaf (971, 158, 98)))) (BinTree.node (BinTree.node (BinTree.leaf (
  983, 159, 7)) (BinTree.leaf (991, 159, 31))) (BinTree.node (BinTree.leaf (1019, 159, 113)) (
  BinTree.node (BinTree.leaf (1031, 160, 20)) (BinTree.leaf (1039, 160, 42))))))) (
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (1051, 160, 76)) (
  BinTree.leaf (1063, 160, 110))) (BinTree.node (BinTree.leaf (1087, 161, 48)) (BinTree.leaf (
  1091, 161, 59)))) (BinTree.node (BinTree.node (BinTree.leaf (1103, 161, 91)) (BinTree.leaf (
  1123, 162, 16))) (BinTree.node (BinTree.leaf (1151, 162, 89)) (BinTree.node (BinTree.leaf (
  1163, 162, 120)) (BinTree.leaf (1171, 163, 12)))))) (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (1187, 163, 52)) (BinTree.leaf (1223, 164, 12))) (BinTree.node (
  BinTree.leaf (1231, 164, 31)) (BinTree.leaf (1259, 164, 98)))) (BinTree.node (BinTree.node (
  BinTree.leaf (1279, 165, 16)) (BinTree.leaf (1283, 165, 26))) (BinTree.node (BinTree.leaf (
  1291, 165, 44)) (BinTree.node (BinTree.leaf (1303, 165, 71)) (BinTree.leaf (1307, 165, 80))
  )))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (
  1319, 165, 107)) (BinTree.leaf (1327, 165, 125))) (BinTree.node (BinTree.leaf (1367, 166, 85
  )) (BinTree.leaf (1399, 167, 25)))) (BinTree.node (BinTree.node (BinTree.leaf (1423, 167, 76
  )) (BinTree.leaf (1427, 167, 84))) (BinTree.node (BinTree.leaf (1439, 167, 109)) (
  BinTree.node (BinTree.leaf (1447, 167, 125)) (BinTree.leaf (1451, 168, 5)))))) (
  BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (1459, 168, 22)) (BinTree.leaf (
  1471, 168, 46))) (BinTree.node (BinTree.leaf (1483, 168, 70)) (BinTree.leaf (1487, 168, 78)
  ))) (BinTree.node (BinTree.node (BinTree.leaf (1499, 168, 101)) (BinTree.leaf (1511, 168,
  125))) (BinTree.node (BinTree.leaf (1523, 169, 20)) (BinTree.node (BinTree.leaf (1531, 169,
  36)) (BinTree.leaf (1543, 169, 59))))))) (BinTree.node (BinTree.node (BinTree.node (
  BinTree.node (BinTree.leaf (1559, 169, 89)) (BinTree.leaf (1567, 169, 105))) (BinTree.node (
  BinTree.leaf (1571, 169, 112)) (BinTree.leaf (1579, 169, 127)))) (BinTree.node (
  BinTree.node (BinTree.leaf (1583, 170, 7)) (BinTree.leaf (1607, 170, 51))) (BinTree.node (
  BinTree.leaf (1619, 170, 73)) (BinTree.node (BinTree.leaf (1627, 170, 88)) (BinTree.leaf (
  1663, 171, 24)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf (1667, 171, 31)
  ) (BinTree.leaf (1699, 171, 88))) (BinTree.node (BinTree.leaf (1723, 172, 1)) (BinTree.node
  (BinTree.leaf (1747, 172, 42)) (BinTree.leaf (1759, 172, 62))))) (BinTree.node (
  BinTree.node (BinTree.leaf (1783, 172, 102)) (BinTree.leaf (1787, 172, 109))) (BinTree.node
  (BinTree.leaf (1811, 173, 20)) (BinTree.node (BinTree.leaf (1823, 173, 40)) (BinTree.leaf (
  1831, 173, 53)))))))))

/-- Explicit lower bound for every $n \ge 1831$ (`lines 452–457`, Eq. (80)):
$4 + \frac{\log 2}{4} < \sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1}$. -/
theorem four_add_log_two_div_four_lt_sumLogDivPredNotModFourOne_of_ge_1831 {n : ℕ}
    (hn : 1831 ≤ n) :
    4 + Real.log 2 / 4 < sumLogDivPredNotModFourOne n := by
  have h1831 : 4 + Real.log 2 / 4 < sumLogDivPredNotModFourOne 1831 := by
    have hsort : witnessTree1831.sortedBy (fun x ↦ x.1) :=
      witnessTree1831.sortedBy_of_isSortedBy _ (by decide)
    have hcond1 : witnessTree1831.allProp (fun x ↦ x.1 ≤ 1831 ∧ x.1 % 4 ≠ 1) := by
      have h := witnessTree1831.allProp_of_allBool
        (fun x ↦ decide (x.1 ≤ 1831) && decide (x.1 % 4 ≠ 1)) (by decide)
      have hconv :
          ∀ t : BinTree (ℕ × ℕ × ℕ),
            t.allProp (fun x ↦ (decide (x.1 ≤ 1831) && decide (x.1 % 4 ≠ 1)) = true) →
              t.allProp (fun x ↦ x.1 ≤ 1831 ∧ x.1 % 4 ≠ 1) := by
        intro t
        induction t with
        | leaf x =>
          intro hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          exact hx
        | node l r ihl ihr =>
          rintro ⟨hl, hr⟩
          exact ⟨ihl hl, ihr hr⟩
      exact hconv witnessTree1831 h
    have hcond2 : witnessTree1831.allProp (fun x ↦ x.1.Prime) := by
      dsimp only [witnessTree1831, BinTree.allProp]
      norm_num
    have hcond3 :
        witnessTree1831.allProp (fun x ↦ (2 ^ x.2.1) ^ 128 * 2 ^ x.2.2 ≤ (x.1 ^ 16) ^ 128) := by
      dsimp only [witnessTree1831, BinTree.allProp]
      norm_num
    have hprop :
        witnessTree1831.allProp (fun x ↦
          x.1 ≤ 1831 ∧ x.1.Prime ∧ x.1 % 4 ≠ 1 ∧
            (2 : ℕ) ^ (128 * x.2.1 + x.2.2) ≤ x.1 ^ (16 * 128)) := by
      rw [BinTree.allProp_iff_and]
      refine ⟨?_, ?_⟩
      · have h := hcond1
        rw [BinTree.allProp_iff_and] at h
        exact h.1
      · rw [BinTree.allProp_iff_and]
        refine ⟨hcond2, ?_⟩
        rw [BinTree.allProp_iff_and]
        refine ⟨?_, ?_⟩
        · have h := hcond1
          rw [BinTree.allProp_iff_and] at h
          exact h.2
        · have hpow_conv :
              ∀ x : ℕ × ℕ × ℕ,
                (2 ^ x.2.1) ^ 128 * 2 ^ x.2.2 ≤ (x.1 ^ 16) ^ 128 →
                  (2 : ℕ) ^ (128 * x.2.1 + x.2.2) ≤ x.1 ^ (16 * 128) := by
            intro ⟨p, q, r⟩ hqr
            have h1 : (2 : ℕ) ^ (128 * q + r) = (2 ^ q) ^ 128 * 2 ^ r := by
              rw [pow_add, mul_comm 128 q, pow_mul]
            have h2 : (p ^ 16) ^ 128 = p ^ (16 * 128) := (pow_mul p 16 128).symm
            linarith [hqr]
          have hstep :
              ∀ t : BinTree (ℕ × ℕ × ℕ),
                t.allProp (fun x ↦ (2 ^ x.2.1) ^ 128 * 2 ^ x.2.2 ≤ (x.1 ^ 16) ^ 128) →
                  t.allProp (fun x ↦ (2 : ℕ) ^ (128 * x.2.1 + x.2.2) ≤ x.1 ^ (16 * 128)) := by
            intro t
            induction t with
            | leaf x => exact hpow_conv x
            | node l r ihl ihr =>
              rintro ⟨hl, hr⟩
              exact ⟨ihl hl, ihr hr⟩
          exact hstep witnessTree1831 hcond3
    have hnum :
        witnessTree1831.fold
          (fun x ↦ (1000000000000 * (128 * x.2.1 + x.2.2)) / (2048 * (x.1 - 1))) (· + ·) =
          6020857372356 := by
      decide
    have hge := witnessTree1831.bound_sumLogDivPredNotModFourOne
      (fun x ↦ x.1) (fun x ↦ 128 * x.2.1 + x.2.2)
      (by decide : 1 ≤ 16 * 128) (by decide : 1 ≤ 1000000000000) hsort hprop
    rw [hnum] at hge
    push_cast at hge
    have hlog_lo := Real.log_two_gt_d9
    have hlog_hi := Real.log_two_lt_d9
    linarith
  exact h1831.trans_le (sumLogDivPredNotModFourOne_mono hn)

/-- For every $n \ge 1831$,
$\frac{41732}{10000} < \sum_{p \le n,\, p \not\equiv 1 \pmod 4} \frac{\log p}{p - 1}$
(`lines 452–457`, Eq. (80)). -/
theorem rat_41732_lt_sumLogDivPredNotModFourOne_of_ge_1831 {n : ℕ} (hn : 1831 ≤ n) :
    41732 / 10000 < sumLogDivPredNotModFourOne n := by
  have h := four_add_log_two_div_four_lt_sumLogDivPredNotModFourOne_of_ge_1831 hn
  have hlog_lo := Real.log_two_gt_d9
  linarith

end

end Papers.arxiv_2411_00012

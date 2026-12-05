module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefan Kuhlmann, Timm Oertel, and Robert Weismantel, "Sparse Approximation in Lattices and
Semigroups", arXiv:2410.23990, https://arxiv.org/abs/2410.23990v3 (Mathematical Programming,
DOI: 10.1007/s10107-026-02340-6). Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Number-Theoretic Lemmas for Sparse Approximation

Formalizes two key auxiliary lemmas from Kuhlmann, Oertel, and Weismantel,
*Sparse Approximation in Lattices and Semigroups* (`arXiv:2410.23990`):

1. **Antichain bounds in the integer grid poset**:
   For $m \ge 1$ and $s \ge 0$, every antichain in $P_{m,s} = \mathbb{Z}^m \cap [0, s]^m$ under
   the componentwise partial order has cardinality at most $(s + 1)^{m - 1}$, and the maximum
   antichain size is $\Theta(s^{m - 1})$ as $s \to \infty$ (witnessed by the constant-sum slice
   $\{z \in P_{m,s} : \sum_{i=1}^m z_i = s\}$ of cardinality $\binom{s + m - 1}{m - 1}$).
2. **Modular binary representation uniqueness**:
   If $\lambda_0, \ldots, \lambda_{n-1} \in \mathbb{N}$ satisfy
   $\sum_{i=0}^{n-1} \lambda_i 2^i \equiv 2^n - 1 \pmod{2^n}$ and
   $\sum_{i=0}^{n-1} \lambda_i \le n$, then $\lambda_i = 1$ for every $i$.

## Main declarations

- `gridPoset`, `gridPosetNat`, `maxAntichainCard`:
  the grid poset $P_{m,s}$ (over $\mathbb{Z}$ and $\mathbb{N}$) and its maximum antichain size.
- `card_antichain_gridPoset_le`, `card_antichain_gridPosetNat_le`,
  `exists_comparable_of_card_gt_pow`, `maxAntichainCard_le`:
  the $(s + 1)^{m - 1}$ antichain upper bound and pigeonhole comparability corollary.
- `antichainSlice`, `isAntichain_antichainSlice`, `card_antichainSlice`,
  `div_factorial_le_card_antichainSlice`, `maxAntichainCard_bounds`, `maxAntichainCard_isTheta`,
  `lemma_semigroup_partial_order`:
  the slice antichain lower bound and $\Theta(s^{m - 1})$ asymptotic order.
- `lemma_semigroup_lower_bound`, `lemma_semigroup_lower_bound_eq`:
  uniqueness of minimal-weight binary representations of $2^n - 1 \pmod{2^n}$.

## Source correspondence

From `sparse_approximation2.tex`:
- Section 5 (`\label{lemma_semigroup_partial_order}`, lines 509–520):
  `gridPoset`, `maxAntichainCard`, `card_antichain_gridPoset_le`, `maxAntichainCard_le`,
  `antichainSlice`, `isAntichain_antichainSlice`, `card_antichainSlice`,
  `maxAntichainCard_isTheta`, `lemma_semigroup_partial_order`.
- Section 7 (`\label{lemma_semigroup_lower_bound}`, lines 650–656):
  `lemma_semigroup_lower_bound`, `lemma_semigroup_lower_bound_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_23990

/-! ### Section 1: The Grid Poset and Maximum Antichain Size -/

/-- The integer grid poset $P_{m,s} = \mathbb{Z}^m \cap [0, s]^m$, ordered componentwise. -/
def gridPoset (m s : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (0 : ℤ) (s : ℤ)

@[simp]
theorem mem_gridPoset_iff {m s : ℕ} {z : Fin m → ℤ} :
    z ∈ gridPoset m s ↔ ∀ i, 0 ≤ z i ∧ z i ≤ (s : ℤ) := by
  simp [gridPoset]

@[simp]
theorem card_gridPoset (m s : ℕ) : (gridPoset m s).card = (s + 1) ^ m := by
  simp only [gridPoset, Fintype.card_piFinset_const, Int.card_Icc, sub_zero]
  have h : ((s : ℤ) + 1).toNat = s + 1 := by omega
  rw [h]

/-- The natural-number grid poset $\{0, \ldots, s\}^m$, ordered componentwise. -/
def gridPosetNat (m s : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 s

@[simp]
theorem mem_gridPosetNat_iff {m s : ℕ} {z : Fin m → ℕ} :
    z ∈ gridPosetNat m s ↔ ∀ i, z i ≤ s := by
  simp [gridPosetNat]

@[simp]
theorem card_gridPosetNat (m s : ℕ) : (gridPosetNat m s).card = (s + 1) ^ m := by
  simp [gridPosetNat]

/-- The cardinality of a largest antichain in $(P_{m,s}, \preceq)$. -/
noncomputable def maxAntichainCard (m s : ℕ) : ℕ := by
  classical
  exact ((gridPoset m s).powerset.filter fun (A : Finset (Fin m → ℤ)) ↦
    IsAntichain (· ≤ ·) (A : Set (Fin m → ℤ))).sup Finset.card

/-- Every antichain in $P_{m,s}$ has cardinality at most `maxAntichainCard m s`. -/
theorem card_le_maxAntichainCard {m s : ℕ} {A : Finset (Fin m → ℤ)}
    (hA_sub : A ⊆ gridPoset m s) (hA_anti : IsAntichain (· ≤ ·) (A : Set (Fin m → ℤ))) :
    A.card ≤ maxAntichainCard m s := by
  classical
  unfold maxAntichainCard
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hA_sub, hA_anti⟩

/-- The maximum `maxAntichainCard m s` is attained by an antichain $A \subseteq P_{m,s}$. -/
theorem exists_antichain_card_eq_maxAntichainCard (m s : ℕ) :
    ∃ A ⊆ gridPoset m s,
      IsAntichain (· ≤ ·) (A : Set (Fin m → ℤ)) ∧ A.card = maxAntichainCard m s := by
  classical
  unfold maxAntichainCard
  let S := (gridPoset m s).powerset.filter fun (A : Finset (Fin m → ℤ)) ↦
    IsAntichain (· ≤ ·) (A : Set (Fin m → ℤ))
  have hne : S.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, by simp⟩
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA_mem
  exact ⟨A, hA_mem.1, hA_mem.2, hA_eq.symm⟩

/-! ### Section 2: Antichain Upper Bound via Projection onto the First $m - 1$ Coordinates -/

private lemma card_antichain_pi_le {α : Type*} [LinearOrder α] {m : ℕ} (hm : 1 ≤ m)
    {I : Finset α} {A : Finset (Fin m → α)}
    (hA_sub : A ⊆ Fintype.piFinset fun _ : Fin m ↦ I)
    (hA_anti : IsAntichain (· ≤ ·) (A : Set (Fin m → α))) :
    A.card ≤ I.card ^ (m - 1) := by
  classical
  let proj : (Fin m → α) → (Fin (m - 1) → α) :=
    fun z i ↦ z ⟨i.val, by omega⟩
  have hinj : Set.InjOn proj (A : Set (Fin m → α)) := by
    intro x hx y hy hxy
    by_contra hne
    have hcoord : ∀ i : Fin m, i.val < m - 1 → x i = y i := by
      intro i hi
      exact congr_fun hxy ⟨i.val, hi⟩
    let last : Fin m := ⟨m - 1, by omega⟩
    rcases le_total (x last) (y last) with hle | hle
    · have hxy_le : x ≤ y := by
        intro i
        by_cases hi : i.val < m - 1
        · exact (hcoord i hi).le
        · have heq : i = last := Fin.ext (by dsimp [last]; omega)
          rwa [heq]
      exact hA_anti hx hy hne hxy_le
    · have hyx_le : y ≤ x := by
        intro i
        by_cases hi : i.val < m - 1
        · exact (hcoord i hi).symm.le
        · have heq : i = last := Fin.ext (by dsimp [last]; omega)
          rwa [heq]
      exact hA_anti hy hx (Ne.symm hne) hyx_le
  have hmaps : A.image proj ⊆ Fintype.piFinset fun _ : Fin (m - 1) ↦ I := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    have hz' := Fintype.mem_piFinset.mp (hA_sub hz)
    exact hz' ⟨i.val, by omega⟩
  calc A.card = (A.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fintype.piFinset fun _ : Fin (m - 1) ↦ I).card := Finset.card_le_card hmaps
    _ = I.card ^ (m - 1) := by simp

/-- Every antichain in $P_{m,s}$ (for $m \ge 1$) has cardinality at most $(s + 1)^{m - 1}$. -/
theorem card_antichain_gridPoset_le {m s : ℕ} (hm : 1 ≤ m) {A : Finset (Fin m → ℤ)}
    (hA_sub : A ⊆ gridPoset m s) (hA_anti : IsAntichain (· ≤ ·) (A : Set (Fin m → ℤ))) :
    A.card ≤ (s + 1) ^ (m - 1) := by
  have h := card_antichain_pi_le hm hA_sub hA_anti
  simpa [Int.card_Icc, show ((s : ℤ) + 1).toNat = s + 1 by omega] using h

/-- Every antichain in $\{0, \ldots, s\}^m$ (for $m \ge 1$) has cardinality at most
$(s + 1)^{m - 1}$. -/
theorem card_antichain_gridPosetNat_le {m s : ℕ} (hm : 1 ≤ m) {A : Finset (Fin m → ℕ)}
    (hA_sub : A ⊆ gridPosetNat m s) (hA_anti : IsAntichain (· ≤ ·) (A : Set (Fin m → ℕ))) :
    A.card ≤ (s + 1) ^ (m - 1) := by
  simpa [Nat.card_Icc] using card_antichain_pi_le hm hA_sub hA_anti

/-- Any subset of $\{0, \ldots, s\}^m$ (for $m \ge 1$) with strictly more than $(s + 1)^{m - 1}$
elements contains two distinct comparable elements. -/
theorem exists_comparable_of_card_gt_pow {m s : ℕ} (hm : 1 ≤ m) {A : Finset (Fin m → ℕ)}
    (hA_sub : A ⊆ gridPosetNat m s) (hcard : (s + 1) ^ (m - 1) < A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x ≤ y := by
  by_contra hno
  push Not at hno
  have hanti : IsAntichain (· ≤ ·) (A : Set (Fin m → ℕ)) := fun x hx y hy hne ↦
    hno x hx y hy hne
  exact absurd (card_antichain_gridPosetNat_le hm hA_sub hanti) (not_le.mpr hcard)

/-- For $m \ge 1$, the maximum antichain size in $P_{m,s}$ is at most $(s + 1)^{m - 1}$. -/
theorem maxAntichainCard_le {m s : ℕ} (hm : 1 ≤ m) :
    maxAntichainCard m s ≤ (s + 1) ^ (m - 1) := by
  obtain ⟨A, hA_sub, hA_anti, hA_card⟩ := exists_antichain_card_eq_maxAntichainCard m s
  rw [← hA_card]
  exact card_antichain_gridPoset_le hm hA_sub hA_anti

/-! ### Section 3: Constant-Sum Slice Antichain and $\Theta(s^{m - 1})$ Order -/

/-- The constant-sum slice $\{z \in P_{m,s} : \sum_{i=1}^m z_i = s\}$. -/
def antichainSlice (m s : ℕ) : Finset (Fin m → ℤ) :=
  (gridPoset m s).filter fun z ↦ ∑ i, z i = (s : ℤ)

@[simp]
theorem mem_antichainSlice_iff {m s : ℕ} {z : Fin m → ℤ} :
    z ∈ antichainSlice m s ↔ (∀ i, 0 ≤ z i ∧ z i ≤ (s : ℤ)) ∧ ∑ i, z i = (s : ℤ) := by
  simp [antichainSlice]

/-- The constant-sum slice is a subset of $P_{m,s}$. -/
theorem antichainSlice_subset_gridPoset (m s : ℕ) : antichainSlice m s ⊆ gridPoset m s :=
  Finset.filter_subset _ _

/-- The constant-sum slice $\{z \in P_{m,s} : \sum_i z_i = s\}$ is an antichain. -/
theorem isAntichain_antichainSlice (m s : ℕ) :
    IsAntichain (· ≤ ·) (antichainSlice m s : Set (Fin m → ℤ)) := by
  intro x hx y hy hne hle
  rw [Finset.mem_coe, mem_antichainSlice_iff] at hx hy
  have hsum : ∑ i : Fin m, x i = ∑ i : Fin m, y i := hx.2.trans hy.2.symm
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin m)), x i = y i :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum
  exact hne (funext fun i ↦ heq i (Finset.mem_univ i))

private lemma sum_range_add_choose (k s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (j + k).choose k = (s + k + 1).choose (k + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : s + 1 + k = s + k + 1 := by omega
    rw [h1, add_comm, ← Nat.choose_succ_succ]

private lemma card_antichainSlice_succ (k : ℕ) :
    ∀ s : ℕ, (antichainSlice (k + 1) s).card = (s + k).choose k := by
  induction k with
  | zero =>
    intro s
    have hEq : antichainSlice 1 s = {fun _ : Fin 1 ↦ (s : ℤ)} := by
      ext z
      simp only [mem_antichainSlice_iff, Fin.sum_univ_one, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsum⟩
        funext i
        rw [Fin.eq_zero i, hsum]
      · rintro rfl
        exact ⟨fun _ ↦ ⟨Nat.cast_nonneg s, le_rfl⟩, rfl⟩
    rw [hEq, Finset.card_singleton, Nat.choose_zero_right]
  | succ k ih =>
    intro s
    let fiber : ℕ → Finset (Fin (k + 2) → ℤ) :=
      fun r ↦ (antichainSlice (k + 1) (s - r)).image (Fin.cons (r : ℤ))
    have hdisj : Set.PairwiseDisjoint (Finset.range (s + 1) : Set ℕ) fiber := by
      intro r₁ _ r₂ _ hne
      change Disjoint (fiber r₁) (fiber r₂)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_image.mp hz₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨w₂, _, hEq⟩
      have h0 : r₂ = r₁ := by
        have := congr_fun hEq 0
        simpa using this
      exact hne h0.symm
    have hbiUnion : antichainSlice (k + 2) s = (Finset.range (s + 1)).biUnion fiber := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_range, fiber, Finset.mem_image]
      constructor
      · intro hz
        rw [mem_antichainSlice_iff] at hz
        obtain ⟨hbounds, hsum⟩ := hz
        have h0_nn : 0 ≤ z 0 := (hbounds 0).1
        have h0_le : z 0 ≤ (s : ℤ) := (hbounds 0).2
        refine ⟨(z 0).toNat, by omega, Fin.tail z, ?_, ?_⟩
        · rw [mem_antichainSlice_iff]
          have htail_sum : ∑ i : Fin (k + 1), Fin.tail z i = ((s - (z 0).toNat : ℕ) : ℤ) := by
            rw [Fin.sum_univ_succ] at hsum
            have hz0 : ((z 0).toNat : ℤ) = z 0 := Int.toNat_of_nonneg h0_nn
            have hle_nat : (z 0).toNat ≤ s := by omega
            rw [Nat.cast_sub hle_nat, hz0]
            simp only [Fin.tail]
            linarith
          refine ⟨fun i ↦ ⟨(hbounds i.succ).1, ?_⟩, htail_sum⟩
          have hle_sum : Fin.tail z i ≤ ∑ j : Fin (k + 1), Fin.tail z j :=
            Finset.single_le_sum (f := Fin.tail z) (fun j _ ↦ (hbounds j.succ).1)
              (Finset.mem_univ i)
          linarith
        · funext i
          refine Fin.cases ?_ (fun j ↦ rfl) i
          simp [Int.toNat_of_nonneg h0_nn]
      · rintro ⟨r, hr, w, hw, rfl⟩
        rw [mem_antichainSlice_iff] at hw ⊢
        obtain ⟨hwb, hwsum⟩ := hw
        have hr_le : r ≤ s := by omega
        refine ⟨fun i ↦ ?_, ?_⟩
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact ⟨Nat.cast_nonneg r, Int.ofNat_le.mpr hr_le⟩
          · refine ⟨(hwb j).1, (hwb j).2.trans ?_⟩
            exact Int.ofNat_le.mpr (Nat.sub_le s r)
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, hwsum, Nat.cast_sub hr_le]
          ring
    have hcard_fiber : ∀ r ∈ Finset.range (s + 1),
        (fiber r).card = (antichainSlice (k + 1) (s - r)).card := by
      intro r _
      apply Finset.card_image_of_injective
      intro w₁ w₂ hEq
      funext i
      have := congr_fun hEq i.succ
      simpa using this
    rw [hbiUnion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_fiber]
    have hsum_eq : ∑ r ∈ Finset.range (s + 1), (antichainSlice (k + 1) (s - r)).card =
        ∑ j ∈ Finset.range (s + 1), (j + k).choose k := by
      rw [← Finset.sum_range_reflect (fun j ↦ (j + k).choose k) (s + 1)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [ih (s - r)]
      have hidx : s + 1 - 1 - r = s - r := by omega
      rw [hidx]
    rw [hsum_eq, sum_range_add_choose]
    have harg : s + k + 1 = s + (k + 1) := by omega
    rw [harg]

/-- For $m \ge 1$, the constant-sum slice $\{z \in P_{m,s} : \sum_i z_i = s\}$ has cardinality
$\binom{s + m - 1}{m - 1}$. -/
theorem card_antichainSlice {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    (antichainSlice m s).card = (s + m - 1).choose (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [Nat.add_sub_cancel] using card_antichainSlice_succ k s

private lemma pow_le_factorial_mul_add_choose (k s : ℕ) :
    s ^ k ≤ k.factorial * (s + k).choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : s + (k + 1) = (s + k) + 1 := by omega
    rw [harg, Nat.succ_descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

/-- For $m \ge 1$ and $s \in \mathbb{N}$, the slice cardinality satisfies
$s^{m - 1} / (m - 1)! \le |\mathrm{antichainSlice}(m, s)|$. -/
theorem div_factorial_le_card_antichainSlice {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    (s : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) ≤ ((antichainSlice m s).card : ℝ) := by
  rw [card_antichainSlice hm s]
  have hfac_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hfac_pos]
  have hnat : s ^ (m - 1) ≤ (s + m - 1).choose (m - 1) * (m - 1).factorial := by
    have h := pow_le_factorial_mul_add_choose (m - 1) s
    have harg : s + (m - 1) = s + m - 1 := by omega
    rw [harg, mul_comm] at h
    exact h
  exact_mod_cast hnat

/-- Explicit two-sided non-asymptotic bounds on `maxAntichainCard m s` for $m \ge 1$ and $s \ge 1$:
$$\frac{1}{(m - 1)!} s^{m - 1} \le \mathrm{maxAntichainCard}(m, s) \le 2^{m - 1} s^{m - 1}.$$ -/
theorem maxAntichainCard_bounds {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    (1 / ((m - 1).factorial : ℝ)) * (s : ℝ) ^ (m - 1) ≤ (maxAntichainCard m s : ℝ) ∧
    (maxAntichainCard m s : ℝ) ≤ (2 : ℝ) ^ (m - 1) * (s : ℝ) ^ (m - 1) := by
  constructor
  · have h1 := div_factorial_le_card_antichainSlice hm s
    have h2 : ((antichainSlice m s).card : ℝ) ≤ (maxAntichainCard m s : ℝ) := by
      exact_mod_cast card_le_maxAntichainCard
        (antichainSlice_subset_gridPoset m s) (isAntichain_antichainSlice m s)
    calc (1 / ((m - 1).factorial : ℝ)) * (s : ℝ) ^ (m - 1)
        = (s : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) := by ring
      _ ≤ ((antichainSlice m s).card : ℝ) := h1
      _ ≤ (maxAntichainCard m s : ℝ) := h2
  · have hup : (maxAntichainCard m s : ℝ) ≤ (((s + 1) ^ (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast maxAntichainCard_le hm
    have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    calc (maxAntichainCard m s : ℝ)
        ≤ (((s + 1) ^ (m - 1) : ℕ) : ℝ) := hup
      _ = ((s : ℝ) + 1) ^ (m - 1) := by push_cast; rfl
      _ ≤ (2 * (s : ℝ)) ^ (m - 1) := by gcongr; linarith
      _ = (2 : ℝ) ^ (m - 1) * (s : ℝ) ^ (m - 1) := mul_pow 2 (s : ℝ) (m - 1)

/-- For $m \ge 1$, the maximum antichain size in $P_{m,s}$ is $\Theta(s^{m - 1})$ as
$s \to \infty$. -/
theorem maxAntichainCard_isTheta {m : ℕ} (hm : 1 ≤ m) :
    (fun s : ℕ ↦ (maxAntichainCard m s : ℝ)) =Θ[Filter.atTop]
      (fun s : ℕ ↦ (s : ℝ) ^ (m - 1)) := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (m - 1)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with s hs
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (maxAntichainCard_bounds hm hs).2
  · refine Asymptotics.IsBigO.of_bound ((m - 1).factorial : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with s hs
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hfac_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) := by positivity
    have hlow := (maxAntichainCard_bounds hm hs).1
    have hlow' : (s : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) ≤ (maxAntichainCard m s : ℝ) := by
      have heq : (s : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) =
          (1 / ((m - 1).factorial : ℝ)) * (s : ℝ) ^ (m - 1) := by ring
      linarith
    have hmul := (div_le_iff₀ hfac_pos).mp hlow'
    linarith

/-- For $m \ge 1$, the largest antichain in $(P_{m,s}, \preceq)$ has size at most
$(s + 1)^{m - 1}$ for every $s$, and grows as $\Theta(s^{m - 1})$ as $s \to \infty$. -/
theorem lemma_semigroup_partial_order {m : ℕ} (hm : 1 ≤ m) :
    (∀ s : ℕ, maxAntichainCard m s ≤ (s + 1) ^ (m - 1)) ∧
    (fun s : ℕ ↦ (maxAntichainCard m s : ℝ)) =Θ[Filter.atTop]
      (fun s : ℕ ↦ (s : ℝ) ^ (m - 1)) :=
  ⟨fun _ ↦ maxAntichainCard_le hm, maxAntichainCard_isTheta hm⟩

/-! ### Section 4: Uniqueness of Minimal-Weight Binary Representations Modulo $2^n$ -/

/-- If $\lambda_0, \ldots, \lambda_{n-1} \in \mathbb{N}$ satisfy
$\sum_{i=0}^{n-1} \lambda_i 2^i \equiv 2^n - 1 \pmod{2^n}$ and $\sum_{i=0}^{n-1} \lambda_i \le n$,
then $\lambda_i = 1$ for every $i \in \{0, \ldots, n - 1\}$. -/
theorem lemma_semigroup_lower_bound {n : ℕ} {lam : Fin n → ℕ}
    (hmod : (∑ i : Fin n, lam i * 2 ^ i.val) ≡ 2 ^ n - 1 [MOD 2 ^ n])
    (hsum : ∑ i : Fin n, lam i ≤ n) :
    ∀ i : Fin n, lam i = 1 := by
  induction n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      intro i
      rw [Fin.eq_zero i]
      rw [Fin.sum_univ_one] at hmod hsum
      change (lam 0 * 2 ^ 0) % (2 ^ 1) = (2 ^ 1 - 1) % (2 ^ 1) at hmod
      omega
    | succ k =>
      have hpow_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by norm_num)
      have hsum_split : ∑ i : Fin (k + 2), lam i * 2 ^ i.val =
          lam 0 + 2 * ∑ i : Fin (k + 1), lam i.succ * 2 ^ i.val := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hrhs_split : 2 ^ (k + 2) - 1 = 1 + 2 * (2 ^ (k + 1) - 1) := by
        rw [pow_succ']
        omega
      have hmod_even : (lam 0 + 2 * ∑ i : Fin (k + 1), lam i.succ * 2 ^ i.val) % 2 =
          (2 ^ (k + 2) - 1) % 2 := by
        have h2dvd : 2 ∣ 2 ^ (k + 2) := by
          rw [pow_succ']
          exact dvd_mul_right 2 _
        rw [← hsum_split]
        exact Nat.ModEq.of_dvd h2dvd hmod
      have hlam0_odd : lam 0 % 2 = 1 := by
        rw [hrhs_split] at hmod_even
        omega
      set q : ℕ := lam 0 / 2
      have hlam0_eq : lam 0 = 2 * q + 1 := by omega
      let lam' : Fin (k + 1) → ℕ :=
        Fin.cases (q + lam 1) (fun j : Fin k ↦ lam j.succ.succ)
      have hS'_eq : ∑ j : Fin (k + 1), lam' j * 2 ^ j.val =
          q + ∑ i : Fin (k + 1), lam i.succ * 2 ^ i.val := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [lam', Fin.cases_zero, Fin.cases_succ, Fin.val_zero, pow_zero, mul_one,
          Fin.val_succ]
        have h1 : (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := rfl
        rw [h1]
        ring
      have hsum_wt : ∑ i : Fin (k + 2), lam i * 2 ^ i.val =
          1 + 2 * ∑ j : Fin (k + 1), lam' j * 2 ^ j.val := by
        rw [hsum_split, hlam0_eq, hS'_eq]
        ring
      have hmod' : (∑ j : Fin (k + 1), lam' j * 2 ^ j.val) ≡ 2 ^ (k + 1) - 1 [MOD 2 ^ (k + 1)] := by
        rw [hsum_wt, hrhs_split, pow_succ'] at hmod
        have h1 : 2 * ∑ j : Fin (k + 1), lam' j * 2 ^ j.val ≡
            2 * (2 ^ (k + 1) - 1) [MOD 2 * 2 ^ (k + 1)] :=
          Nat.ModEq.add_left_cancel' 1 hmod
        change (2 * ∑ j : Fin (k + 1), lam' j * 2 ^ j.val) % (2 * 2 ^ (k + 1)) =
          (2 * (2 ^ (k + 1) - 1)) % (2 * 2 ^ (k + 1)) at h1
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h1
      have hlam'_sum_eq : ∑ j : Fin (k + 1), lam' j = q + ∑ i : Fin (k + 1), lam i.succ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [lam', Fin.cases_zero, Fin.cases_succ]
        have h1 : (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := rfl
        rw [h1]
        ring
      have hq_plus_sum : q + ∑ j : Fin (k + 1), lam' j ≤ k + 1 := by
        rw [Fin.sum_univ_succ] at hsum
        omega
      have hlam'_eq : ∀ j : Fin (k + 1), lam' j = 1 :=
        ih hmod' (by omega)
      have hlam'_sum_val : ∑ j : Fin (k + 1), lam' j = k + 1 := by
        simp [hlam'_eq]
      have hq_zero : q = 0 := by omega
      have hlam1_eq : lam 1 = 1 := by
        have h0 := hlam'_eq 0
        simp only [lam', Fin.cases_zero, hq_zero, zero_add] at h0
        exact h0
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · omega
      · refine Fin.cases ?_ (fun r ↦ ?_) j
        · exact hlam1_eq
        · exact hlam'_eq r.succ

/-- Exact-equality specialization: if $\lambda_0, \ldots, \lambda_{n-1} \in \mathbb{N}$ satisfy
$\sum_{i=0}^{n-1} \lambda_i 2^i = 2^n - 1$ and $\sum_{i=0}^{n-1} \lambda_i \le n$, then
$\lambda_i = 1$ for every $i \in \{0, \ldots, n - 1\}$. -/
theorem lemma_semigroup_lower_bound_eq {n : ℕ} {lam : Fin n → ℕ}
    (heq : ∑ i : Fin n, lam i * 2 ^ i.val = 2 ^ n - 1)
    (hsum : ∑ i : Fin n, lam i ≤ n) :
    ∀ i : Fin n, lam i = 1 :=
  lemma_semigroup_lower_bound (heq ▸ Nat.ModEq.rfl) hsum

/-- Non-degenerate witness realizing the hypotheses of `lemma_semigroup_lower_bound` at $n = 3$
with $\lambda = (1, 1, 1)$. -/
theorem lemma_semigroup_lower_bound_witness :
    let lam : Fin 3 → ℕ := fun _ ↦ 1
    (∑ i : Fin 3, lam i * 2 ^ i.val) ≡ 2 ^ 3 - 1 [MOD 2 ^ 3] ∧ ∑ i : Fin 3, lam i ≤ 3 := by
  decide

end Papers.arxiv_2410_23990

end

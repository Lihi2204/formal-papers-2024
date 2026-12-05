module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Neuberger, Nándor Sieben, James W.
   Swift, "Invariant Polydiagonal Subspaces of Matrices and Constraint Programming",
   arXiv:2411.10904, https://arxiv.org/abs/2411.10904. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Tactic.Linarith

/-!
# Coloring Vectors

This module formalizes coloring vectors in $\mathbb{Z}^n$ from Section 3 of Neuberger, Sieben, and
Swift, *Invariant Polydiagonal Subspaces of Matrices and Constraint Programming*
(`arXiv:2411.10904`).

## Main declarations

- `Papers.arxiv_2411_10904.prefixMax`: the running maximum
  $m_i = \max\{c_1, \ldots, c_{i-1}\}$ for $i \ge 2$ (0-indexed `0 < i.val`).
- `Papers.arxiv_2411_10904.IsColoringVec`: the coloring vector predicate on `Fin n → ℤ`.
- `Papers.arxiv_2411_10904.IsColoringVec.component_bounds`: the finite-domain bounds
  $-i + 1 \le c_i \le i$ (1-indexed), i.e. $-i \le c_i \le i + 1$ (0-indexed).
- `Papers.arxiv_2411_10904.isColoringVec_iff_bounds_and_prefixMax`: equivalence replacing the
  initial-entry condition with the global component bounds $-i + 1 \le c_i \le i$.
- `Papers.arxiv_2411_10904.IsColoringVecAlt`: the alternative three-condition characterization
  of coloring vectors used for disjunctive constraint programming encodings.
- `Papers.arxiv_2411_10904.isColoringVec_iff_isColoringVecAlt`: equivalence between
  `IsColoringVec` and `IsColoringVecAlt`.
- `Papers.arxiv_2411_10904.isColoringVec_example1`,
  `Papers.arxiv_2411_10904.isColoringVec_example2`,
  `Papers.arxiv_2411_10904.not_isColoringVec_example3`,
  `Papers.arxiv_2411_10904.not_isColoringVec_example4`,
  `Papers.arxiv_2411_10904.not_isColoringVec_example5`: concrete positive and negative
  coloring-vector examples.

## Source correspondence

- `\label{def:colVec}` (`poly.tex:172-180`): `prefixMax`, `IsColoringVec`
- Prose precedence characterization (`poly.tex:182-184`):
  `IsColoringVec.first_nonzero_eq_one`, `IsColoringVec.exists_lt_eq_of_eq_neg`,
  `IsColoringVec.exists_lt_eq_of_eq_add_one`, `isColoringVec_iff_first_nonzero_and_preceded`
- `\label{rem:redundant}` (`poly.tex:186-193`): `IsColoringVec.component_bounds`,
  `isColoringVec_iff_bounds_and_prefixMax`
- Concrete tuple examples (`poly.tex:195-198`): `isColoringVec_example1`,
  `isColoringVec_example2`, `not_isColoringVec_example3`, `not_isColoringVec_example4`,
  `not_isColoringVec_example5`
- `\label{def:colVecAlt}` (`poly.tex:201-212`): `IsColoringVecAlt`,
  `isColoringVec_iff_isColoringVecAlt`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_10904

variable {n : ℕ}

/-- Witness that the strict prefix `Finset.Iio i` is nonempty whenever `0 < i.val`. -/
theorem nonempty_Iio_of_pos {i : Fin n} (hi : 0 < i.val) : (Finset.Iio i).Nonempty :=
  ⟨⟨0, by omega⟩, Finset.mem_Iio.mpr hi⟩

/-- The prefix maximum $m_i := \max\{c_1, \ldots, c_{i-1}\}$ of a vector $c \in \mathbb{Z}^n$ at
a 0-based index `i : Fin n` with `0 < i.val` (corresponding to 1-based $i \in \{2, \ldots, n\}$). -/
def prefixMax (c : Fin n → ℤ) (i : Fin n) (hi : 0 < i.val) : ℤ :=
  (Finset.Iio i).sup' (nonempty_Iio_of_pos hi) c

theorem prefixMax_def (c : Fin n → ℤ) (i : Fin n) (hi : 0 < i.val) :
    prefixMax c i hi = (Finset.Iio i).sup' (nonempty_Iio_of_pos hi) c := by
  rfl

/-- Every preceding component `c j` (`j < i`) is bounded above by `prefixMax c i hi`. -/
theorem le_prefixMax {c : Fin n → ℤ} {i j : Fin n} (hi : 0 < i.val) (hji : j < i) :
    c j ≤ prefixMax c i hi :=
  Finset.le_sup' c (Finset.mem_Iio.mpr hji)

@[simp]
theorem prefixMax_le_iff {c : Fin n → ℤ} {i : Fin n} (hi : 0 < i.val) {m : ℤ} :
    prefixMax c i hi ≤ m ↔ ∀ j < i, c j ≤ m := by
  rw [prefixMax_def, Finset.sup'_le_iff]
  simp only [Finset.mem_Iio]

@[simp]
theorem lt_prefixMax_iff {c : Fin n → ℤ} {i : Fin n} (hi : 0 < i.val) {m : ℤ} :
    m < prefixMax c i hi ↔ ∃ j < i, m < c j := by
  rw [prefixMax_def, Finset.lt_sup'_iff]
  simp only [Finset.mem_Iio]

/-- The prefix maximum `prefixMax c i hi` is attained at some strict predecessor `j < i`. -/
theorem exists_lt_eq_prefixMax (c : Fin n → ℤ) (i : Fin n) (hi : 0 < i.val) :
    ∃ j < i, c j = prefixMax c i hi := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' (nonempty_Iio_of_pos hi) c
  exact ⟨j, Finset.mem_Iio.mp hj, hjeq.symm⟩

/-- The prefix maximum is monotone in the index `i`. -/
theorem prefixMax_mono {c : Fin n → ℤ} {i j : Fin n} (hi : 0 < i.val) (hj : 0 < j.val)
    (hij : i ≤ j) : prefixMax c i hi ≤ prefixMax c j hj := by
  rw [prefixMax_le_iff]
  intro k hki
  exact le_prefixMax hj (lt_of_lt_of_le hki hij)

/-- Stepping from `i` to `i'` with `i'.val = i.val + 1` updates `prefixMax` by taking the maximum
with `c i`. -/
theorem prefixMax_step {c : Fin n → ℤ} {i i' : Fin n} (hi : 0 < i.val) (hi' : 0 < i'.val)
    (hstep : i'.val = i.val + 1) :
    prefixMax c i' hi' = max (prefixMax c i hi) (c i) := by
  apply le_antisymm
  · rw [prefixMax_le_iff]
    intro j hji'
    have hle : j.val ≤ i.val := by
      change j.val < i'.val at hji'
      omega
    rcases eq_or_lt_of_le hle with hjeq | hjlt
    · have hj : j = i := Fin.ext hjeq
      rw [hj]
      exact le_max_right _ _
    · exact le_trans (le_prefixMax hi hjlt) (le_max_left _ _)
  · apply max_le
    · exact prefixMax_mono hi hi' (by change i.val ≤ i'.val; omega)
    · exact le_prefixMax hi' (by change i.val < i'.val; omega)

/-- For the second index (`i.val = 1`), the prefix maximum equals the initial component `c 0`. -/
theorem prefixMax_one {c : Fin n → ℤ} {i₀ i₁ : Fin n} (h0 : i₀.val = 0) (h1 : i₁.val = 1) :
    prefixMax c i₁ (by omega) = c i₀ := by
  apply le_antisymm
  · rw [prefixMax_le_iff]
    intro j hj
    have hj0 : j = i₀ := by
      apply Fin.ext
      change j.val < i₁.val at hj
      omega
    rw [hj0]
  · exact le_prefixMax (by omega) (by change i₀.val < i₁.val; omega)

/-- An integer vector $c \in \mathbb{Z}^n$ is a *coloring vector* if $c_1 \in \{0, 1\}$ and
$-m_i \le c_i \le 1 + m_i$ for all $i \in \{2, \ldots, n\}$, where
$m_i = \max\{c_1, \ldots, c_{i-1}\}$. -/
def IsColoringVec (c : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, i.val = 0 → c i = 0 ∨ c i = 1) ∧
    ∀ (i : Fin n) (hi : 0 < i.val), -prefixMax c i hi ≤ c i ∧ c i ≤ 1 + prefixMax c i hi

theorem isColoringVec_def (c : Fin n → ℤ) :
    IsColoringVec c =
      ((∀ i : Fin n, i.val = 0 → c i = 0 ∨ c i = 1) ∧
        ∀ (i : Fin n) (hi : 0 < i.val),
          -prefixMax c i hi ≤ c i ∧ c i ≤ 1 + prefixMax c i hi) := by
  rfl

@[simp]
theorem isColoringVec_iff (c : Fin n → ℤ) :
    IsColoringVec c ↔
      (∀ i : Fin n, i.val = 0 → c i = 0 ∨ c i = 1) ∧
        ∀ (i : Fin n) (hi : 0 < i.val),
          -prefixMax c i hi ≤ c i ∧ c i ≤ 1 + prefixMax c i hi :=
  Iff.rfl

/-- Decidability of `IsColoringVec c`. -/
instance instDecidableIsColoringVec (c : Fin n → ℤ) : Decidable (IsColoringVec c) :=
  inferInstanceAs
    (Decidable
      ((∀ i : Fin n, i.val = 0 → c i = 0 ∨ c i = 1) ∧
        ∀ (i : Fin n) (hi : 0 < i.val), -prefixMax c i hi ≤ c i ∧ c i ≤ 1 + prefixMax c i hi))

theorem IsColoringVec.first_eq_zero_or_one {c : Fin n → ℤ} (hc : IsColoringVec c)
    {i : Fin n} (hi : i.val = 0) : c i = 0 ∨ c i = 1 :=
  hc.1 i hi

theorem IsColoringVec.neg_prefixMax_le {c : Fin n → ℤ} (hc : IsColoringVec c)
    (i : Fin n) (hi : 0 < i.val) : -prefixMax c i hi ≤ c i :=
  (hc.2 i hi).1

theorem IsColoringVec.le_one_add_prefixMax {c : Fin n → ℤ} (hc : IsColoringVec c)
    (i : Fin n) (hi : 0 < i.val) : c i ≤ 1 + prefixMax c i hi :=
  (hc.2 i hi).2

theorem IsColoringVec.zero_le_first {c : Fin n → ℤ} (hc : IsColoringVec c)
    {i : Fin n} (hi : i.val = 0) : 0 ≤ c i := by
  rcases hc.first_eq_zero_or_one hi with h | h <;> omega

theorem IsColoringVec.first_le_one {c : Fin n → ℤ} (hc : IsColoringVec c)
    {i : Fin n} (hi : i.val = 0) : c i ≤ 1 := by
  rcases hc.first_eq_zero_or_one hi with h | h <;> omega

/-- Every prefix maximum of a coloring vector is non-negative. -/
theorem IsColoringVec.zero_le_prefixMax {c : Fin n → ℤ} (hc : IsColoringVec c)
    (i : Fin n) (hi : 0 < i.val) : 0 ≤ prefixMax c i hi := by
  have h0 : (⟨0, by omega⟩ : Fin n) < i := hi
  exact le_trans (hc.zero_le_first rfl) (le_prefixMax hi h0)

/-- Every component of a coloring vector satisfies `c i ≤ (i.val : ℤ) + 1`
(in 1-based indexing, $c_i \le i$). -/
theorem IsColoringVec.le_val_add_one {c : Fin n → ℤ} (hc : IsColoringVec c) (i : Fin n) :
    c i ≤ (i.val : ℤ) + 1 := by
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have h1 := hc.first_le_one hi0
      omega
    · have h1 := hc.le_one_add_prefixMax i hipos
      have h2 : prefixMax c i hipos ≤ (i.val : ℤ) := by
        rw [prefixMax_le_iff]
        intro j hj
        have hjlt : j.val < m := by
          rw [← h]
          exact hj
        have hjle := ih j.val hjlt j rfl
        have hjv : j.val < i.val := hj
        omega
      omega

/-- For a coloring vector $c$, the prefix maximum at 0-based index `i` satisfies
`prefixMax c i hi ≤ i.val` (corresponding to $m_i \le i - 1$ in 1-based indexing). -/
theorem IsColoringVec.prefixMax_le_val {c : Fin n → ℤ} (hc : IsColoringVec c)
    (i : Fin n) (hi : 0 < i.val) : prefixMax c i hi ≤ (i.val : ℤ) := by
  rw [prefixMax_le_iff]
  intro j hj
  have hjle := hc.le_val_add_one j
  have hjv : j.val < i.val := hj
  omega

/-- Every component of a coloring vector satisfies `-(i.val : ℤ) ≤ c i`
(in 1-based indexing, $-i + 1 \le c_i$). -/
theorem IsColoringVec.neg_val_le {c : Fin n → ℤ} (hc : IsColoringVec c) (i : Fin n) :
    -(i.val : ℤ) ≤ c i := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have h0 := hc.zero_le_first hi0
    omega
  · have h1 := hc.neg_prefixMax_le i hipos
    have h2 := hc.prefixMax_le_val i hipos
    omega

/-- If $c \in \mathbb{Z}^n$ is a coloring vector, then $-i + 1 \le c_i \le i$ for all
1-based indices $i = \mathrm{i.val} + 1$. -/
theorem IsColoringVec.component_bounds {c : Fin n → ℤ} (hc : IsColoringVec c) (i : Fin n) :
    -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1 := by
  have h1 := hc.neg_val_le i
  have h2 := hc.le_val_add_one i
  omega

/-- The component bound $-i + 1 \le c_i \le i$ for all $i$ implies $c_1 \in \{0, 1\}$, and
therefore can replace the initial condition $c_1 \in \{0, 1\}$ in the definition of a coloring
vector. -/
theorem isColoringVec_iff_bounds_and_prefixMax (c : Fin n → ℤ) :
    IsColoringVec c ↔
      (∀ i : Fin n, -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1) ∧
        ∀ (i : Fin n) (hi : 0 < i.val),
          -prefixMax c i hi ≤ c i ∧ c i ≤ 1 + prefixMax c i hi := by
  constructor
  · intro hc
    exact ⟨hc.component_bounds, hc.2⟩
  · rintro ⟨hbounds, hpref⟩
    refine ⟨?_, hpref⟩
    intro i hi0
    have hb := hbounds i
    omega

/-- Discrete intermediate value property for coloring vectors: every positive integer
$k \in \{1, \ldots, m_i\}$ appears as a component $c_j = k$ at some index $j < i$. -/
theorem IsColoringVec.exists_lt_eq_of_pos_le_prefixMax {c : Fin n → ℤ} (hc : IsColoringVec c) :
    ∀ (i : Fin n) (hi : 0 < i.val) {k : ℤ},
      1 ≤ k → k ≤ prefixMax c i hi → ∃ j < i, c j = k := by
  intro ⟨m, hm⟩
  induction m with
  | zero =>
    intro hi
    exact False.elim (Nat.not_lt_zero 0 hi)
  | succ m ih =>
    intro hi k hk1 hkle
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      have h0 : (⟨0, by omega⟩ : Fin n).val = 0 := rfl
      have h1 : (⟨1, hm⟩ : Fin n).val = 1 := rfl
      rw [prefixMax_one h0 h1] at hkle
      have hc0 := hc.first_le_one h0
      have hkeq : c ⟨0, by omega⟩ = k := by omega
      exact ⟨⟨0, by omega⟩, by change 0 < 1; omega, hkeq⟩
    · have hmpos' : 0 < (⟨m, by omega⟩ : Fin n).val := hmpos
      have hstep :
          prefixMax c ⟨m + 1, hm⟩ hi =
            max (prefixMax c ⟨m, by omega⟩ hmpos') (c ⟨m, by omega⟩) :=
        prefixMax_step hmpos' hi rfl
      rw [hstep] at hkle
      rcases le_or_gt k (prefixMax c ⟨m, by omega⟩ hmpos') with hkprev | hkgt
      · obtain ⟨j, hjlt, hjeq⟩ := ih (by omega) hmpos' hk1 hkprev
        exact ⟨j, lt_trans hjlt (by change m < m + 1; omega), hjeq⟩
      · have hkle_cm : k ≤ c ⟨m, by omega⟩ := by
          rcases le_max_iff.mp hkle with h1 | h2
          · omega
          · exact h2
        have hcm_le := hc.le_one_add_prefixMax ⟨m, by omega⟩ hmpos'
        have hkeq : c ⟨m, by omega⟩ = k := by omega
        exact ⟨⟨m, by omega⟩, by change m < m + 1; omega, hkeq⟩

/-- Every positive integer $k \in \{1, \ldots, c_i\}$ appears at some index $j \le i$. -/
theorem IsColoringVec.exists_le_eq_of_pos_le {c : Fin n → ℤ} (hc : IsColoringVec c)
    (i : Fin n) {k : ℤ} (hk1 : 1 ≤ k) (hkle : k ≤ c i) :
    ∃ j ≤ i, c j = k := by
  rcases eq_or_lt_of_le hkle with rfl | hklt
  · exact ⟨i, le_refl i, rfl⟩
  · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hc0 := hc.first_le_one hi0
      omega
    · have hc_le := hc.le_one_add_prefixMax i hipos
      have hk_pref : k ≤ prefixMax c i hipos := by omega
      obtain ⟨j, hjlt, hjeq⟩ := hc.exists_lt_eq_of_pos_le_prefixMax i hipos hk1 hk_pref
      exact ⟨j, le_of_lt hjlt, hjeq⟩

/-- The first non-zero component of a coloring vector is equal to $1$. -/
theorem IsColoringVec.first_nonzero_eq_one {c : Fin n → ℤ} (hc : IsColoringVec c)
    {i : Fin n} (hci : c i ≠ 0) (hprev : ∀ j < i, c j = 0) :
    c i = 1 := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · rcases hc.first_eq_zero_or_one hi0 with h0 | h1
    · exact absurd h0 hci
    · exact h1
  · have hpref : prefixMax c i hipos = 0 := by
      apply le_antisymm
      · rw [prefixMax_le_iff]
        intro j hj
        rw [hprev j hj]
      · exact hc.zero_le_prefixMax i hipos
    have hlow := hc.neg_prefixMax_le i hipos
    have hhigh := hc.le_one_add_prefixMax i hipos
    omega

/-- In a coloring vector, any component equal to $-k$ with $k \ge 1$ is preceded by a component
equal to $k$. -/
theorem IsColoringVec.exists_lt_eq_of_eq_neg {c : Fin n → ℤ} (hc : IsColoringVec c)
    {i : Fin n} {k : ℤ} (hk : 1 ≤ k) (hci : c i = -k) :
    ∃ j < i, c j = k := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hc0 := hc.zero_le_first hi0
    omega
  · have hlow := hc.neg_prefixMax_le i hipos
    have hk_le : k ≤ prefixMax c i hipos := by omega
    exact hc.exists_lt_eq_of_pos_le_prefixMax i hipos hk hk_le

/-- In a coloring vector, any component equal to $k + 1$ with $k \ge 1$ is preceded by a component
equal to $k$. -/
theorem IsColoringVec.exists_lt_eq_of_eq_add_one {c : Fin n → ℤ} (hc : IsColoringVec c)
    {i : Fin n} {k : ℤ} (hk : 1 ≤ k) (hci : c i = k + 1) :
    ∃ j < i, c j = k := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hc0 := hc.first_le_one hi0
    omega
  · have hhigh := hc.le_one_add_prefixMax i hipos
    have hk_le : k ≤ prefixMax c i hipos := by omega
    exact hc.exists_lt_eq_of_pos_le_prefixMax i hipos hk hk_le

/-- Equivalence with the prose characterization (`poly.tex:182-184`): a vector $c \in \mathbb{Z}^n$
is a coloring vector if and only if its first non-zero component (if any) is $1$, and for any
$k \ge 1$, any component equal to $-k$ or $k + 1$ is preceded by a component equal to $k$. -/
theorem isColoringVec_iff_first_nonzero_and_preceded (c : Fin n → ℤ) :
    IsColoringVec c ↔
      (∀ i : Fin n, c i ≠ 0 → (∀ j < i, c j = 0) → c i = 1) ∧
        (∀ (i : Fin n) (k : ℤ), 1 ≤ k → c i = -k → ∃ j < i, c j = k) ∧
        (∀ (i : Fin n) (k : ℤ), 1 ≤ k → c i = k + 1 → ∃ j < i, c j = k) := by
  constructor
  · intro hc
    refine ⟨fun i hci hprev ↦ hc.first_nonzero_eq_one hci hprev,
      fun i k hk hci ↦ hc.exists_lt_eq_of_eq_neg hk hci,
      fun i k hk hci ↦ hc.exists_lt_eq_of_eq_add_one hk hci⟩
  · rintro ⟨hfirst, hneg, hadd⟩
    have hc0_nonneg : ∀ i : Fin n, i.val = 0 → c i = 0 ∨ c i = 1 := by
      intro i hi0
      rcases eq_or_ne (c i) 0 with h0 | hne
      · exact Or.inl h0
      · right
        apply hfirst i hne
        intro j hj
        change j.val < i.val at hj
        omega
    refine ⟨hc0_nonneg, ?_⟩
    intro i hi
    have h0_le : 0 ≤ prefixMax c i hi := by
      have h0lt : (⟨0, by omega⟩ : Fin n) < i := hi
      have h0 : 0 ≤ c ⟨0, by omega⟩ := by
        rcases hc0_nonneg ⟨0, by omega⟩ rfl with h | h <;> omega
      exact le_trans h0 (le_prefixMax hi h0lt)
    constructor
    · rcases lt_or_ge (c i) 0 with hlt | hge
      · obtain ⟨j, hjlt, hjeq⟩ := hneg i (-c i) (by omega) (by omega)
        have hj := le_prefixMax (c := c) hi hjlt
        omega
      · omega
    · rcases le_or_gt (c i) 1 with hle | hgt
      · omega
      · obtain ⟨j, hjlt, hjeq⟩ := hadd i (c i - 1) (by omega) (by omega)
        have hj := le_prefixMax (c := c) hi hjlt
        omega

/-- Alternative characterization of a coloring vector $c \in \mathbb{Z}^n$ via three disjunctive
conditions:
1. $-i + 1 \le c_i \le i$ for all $1 \le i \le n$;
2. for all $i \in \{2, \ldots, n\}$, there exists $j < i$ such that $c_i \le 1 + c_j$;
3. for all $i \in \{2, \ldots, n\}$, either $c_i \ge 0$ or $c_i = -c_j$ for some $j < i$. -/
def IsColoringVecAlt (c : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1) ∧
    (∀ i : Fin n, 0 < i.val → ∃ j < i, c i ≤ 1 + c j) ∧
    (∀ i : Fin n, 0 < i.val → 0 ≤ c i ∨ ∃ j < i, c i = -c j)

theorem isColoringVecAlt_def (c : Fin n → ℤ) :
    IsColoringVecAlt c =
      ((∀ i : Fin n, -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1) ∧
        (∀ i : Fin n, 0 < i.val → ∃ j < i, c i ≤ 1 + c j) ∧
        (∀ i : Fin n, 0 < i.val → 0 ≤ c i ∨ ∃ j < i, c i = -c j)) := by
  rfl

@[simp]
theorem isColoringVecAlt_iff (c : Fin n → ℤ) :
    IsColoringVecAlt c ↔
      (∀ i : Fin n, -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1) ∧
        (∀ i : Fin n, 0 < i.val → ∃ j < i, c i ≤ 1 + c j) ∧
        (∀ i : Fin n, 0 < i.val → 0 ≤ c i ∨ ∃ j < i, c i = -c j) :=
  Iff.rfl

/-- Decidability of `IsColoringVecAlt c`. -/
instance instDecidableIsColoringVecAlt (c : Fin n → ℤ) : Decidable (IsColoringVecAlt c) :=
  inferInstanceAs
    (Decidable
      ((∀ i : Fin n, -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1) ∧
        (∀ i : Fin n, 0 < i.val → ∃ j < i, c i ≤ 1 + c j) ∧
        (∀ i : Fin n, 0 < i.val → 0 ≤ c i ∨ ∃ j < i, c i = -c j)))

/-- The coloring vector conditions of `IsColoringVec` are equivalent to the three conditions of
`IsColoringVecAlt`. -/
theorem isColoringVec_iff_isColoringVecAlt (c : Fin n → ℤ) :
    IsColoringVec c ↔ IsColoringVecAlt c := by
  constructor
  · intro hc
    refine ⟨hc.component_bounds, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hjlt, hjeq⟩ := exists_lt_eq_prefixMax c i hi
      refine ⟨j, hjlt, ?_⟩
      have hle := hc.le_one_add_prefixMax i hi
      omega
    · intro i hi
      rcases le_or_gt 0 (c i) with hnonneg | hneg
      · exact Or.inl hnonneg
      · right
        have hk : 1 ≤ -c i := by omega
        obtain ⟨j, hjlt, hjeq⟩ := hc.exists_lt_eq_of_eq_neg (i := i) (k := -c i) hk (by omega)
        exact ⟨j, hjlt, by omega⟩
  · rintro ⟨hbounds, hupper, hlower⟩
    rw [isColoringVec_iff_bounds_and_prefixMax]
    refine ⟨hbounds, ?_⟩
    intro i hi
    have h0_nonneg : 0 ≤ prefixMax c i hi := by
      have h0lt : (⟨0, by omega⟩ : Fin n) < i := hi
      have hb0 := hbounds ⟨0, by omega⟩
      have h0le : 0 ≤ c ⟨0, by omega⟩ := by
        change -(((0 : ℕ) : ℤ) + 1) + 1 ≤ c ⟨0, by omega⟩ ∧
          c ⟨0, by omega⟩ ≤ ((0 : ℕ) : ℤ) + 1 at hb0
        omega
      exact le_trans h0le (le_prefixMax hi h0lt)
    constructor
    · rcases hlower i hi with hnonneg | ⟨j, hjlt, hjeq⟩
      · omega
      · have hjle := le_prefixMax (c := c) hi hjlt
        omega
    · obtain ⟨j, hjlt, hjle⟩ := hupper i hi
      have hjpref := le_prefixMax (c := c) hi hjlt
      omega

/-- The 6-tuple $(1, 0, -1, 2, 1, 2) \in \mathbb{Z}^6$ is a coloring vector. -/
theorem isColoringVec_example1 :
    IsColoringVec (![1, 0, -1, 2, 1, 2] : Fin 6 → ℤ) := by
  decide

/-- The 5-tuple $(0, 0, 1, 2, 3) \in \mathbb{Z}^5$ is a coloring vector. -/
theorem isColoringVec_example2 :
    IsColoringVec (![0, 0, 1, 2, 3] : Fin 5 → ℤ) := by
  decide

/-- The 3-tuple $(1, -2, 1) \in \mathbb{Z}^3$ is not a coloring vector. -/
theorem not_isColoringVec_example3 :
    ¬ IsColoringVec (![1, -2, 1] : Fin 3 → ℤ) := by
  decide

/-- The 3-tuple $(1, 0, 3) \in \mathbb{Z}^3$ is not a coloring vector. -/
theorem not_isColoringVec_example4 :
    ¬ IsColoringVec (![1, 0, 3] : Fin 3 → ℤ) := by
  decide

/-- The 3-tuple $(0, 2, 1) \in \mathbb{Z}^3$ is not a coloring vector. -/
theorem not_isColoringVec_example5 :
    ¬ IsColoringVec (![0, 2, 1] : Fin 3 → ℤ) := by
  decide

end Papers.arxiv_2411_10904

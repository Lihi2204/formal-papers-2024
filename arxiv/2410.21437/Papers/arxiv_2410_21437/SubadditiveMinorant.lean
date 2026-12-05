module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Revisiting Fekete's
   Lemma, Subadditive and Periodic Sequences", arXiv:2410.21437,
   https://arxiv.org/abs/2410.21437. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_21437/README.md.
-/

public import PaperLib.Analysis.Subadditive.PositiveFekete

/-!
# Basic Properties and the Largest Subadditive Minorant

This module formalizes the foundational properties of positive-index subadditive real sequences and
the construction of the largest subadditive minorant of an arbitrary sequence $u : \mathbb{N} \to
\mathbb{R}$, following the positive-index convention $n \ge 1$.

## Main declarations

* `Papers.arxiv_2410_21437.posSubadditive_of_nonneg_of_antitone`: nonnegative decreasing
  sequences on positive indices are positive-index subadditive.
* `Papers.arxiv_2410_21437.nonpos_of_posSubadditive_of_one_le_zero`: positive-index subadditive
  sequences with $u(1) \le 0$ are nonpositive on all positive indices.
* `Papers.arxiv_2410_21437.sub_le_sub_of_posSubadditive`: difference bound
  $u(n) - u(m) \le u(n - m)$ for $1 \le m < n$.
* `Papers.arxiv_2410_21437.subadditiveMinorant`: the greatest subadditive minorant
  $v_n = \inf \{ \sum_i u(n_i) \mid n_i \ge 1,\ \sum_i n_i = n \}$, together with
  `subadditiveMinorant_def` and `subadditiveMinorant_zero`.
* `Papers.arxiv_2410_21437.posCompositions_finite`,
  `Papers.arxiv_2410_21437.subadditiveMinorant_bddBelow`, and
  `Papers.arxiv_2410_21437.exists_list_sum_eq_subadditiveMinorant`: finiteness of positive
  compositions of $n$, lower boundedness, and attainment of the infimum for $1 \le n$.
* `Papers.arxiv_2410_21437.subadditiveMinorant_le` and
  `Papers.arxiv_2410_21437.posSubadditive_subadditiveMinorant`: the minorant lies below $u$ and
  is positive-index subadditive.
* `Papers.arxiv_2410_21437.le_subadditiveMinorant_of_posSubadditive` and
  `Papers.arxiv_2410_21437.eq_subadditiveMinorant_of_between`: maximality and uniqueness of the
  subadditive minorant.
* `Papers.arxiv_2410_21437.exists_posSubadditive_between`: sandwich theorem producing a
  positive-index subadditive sequence between $w$ and $u$.

## Source correspondence

Formalizes Section 1 of Angshuman R. Goswami, "Revisiting Fekete's Lemma, Subadditive and Periodic
Sequences" (`arXiv:2410.21437`), covering basic observations on subadditive sequences, the
partition-minimum construction `(22)` and existence of a subadditive minorant, maximality and
uniqueness of the largest subadditive minorant, and the sandwich corollary.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_21437

noncomputable section

/-! ### 1. Basic properties of positive-index subadditive sequences -/

/-- A sequence $u : \mathbb{N} \to \mathbb{R}$ that is nonnegative and antitone on positive
indices $n \ge 1$ is positive-index subadditive. -/
theorem posSubadditive_of_nonneg_of_antitone {u : ℕ → ℝ}
    (hnonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ u n)
    (hantitone : ∀ m n : ℕ, 1 ≤ m → m ≤ n → u n ≤ u m) :
    Subadditive.PosSubadditive u := by
  intro m n hm hn
  have h1 : u (m + n) ≤ u m := hantitone m (m + n) hm (Nat.le_add_right m n)
  have h2 : 0 ≤ u n := hnonneg n hn
  linarith

/-- A positive-index subadditive sequence $u : \mathbb{N} \to \mathbb{R}$ satisfying
$u(1) \le 0$ is nonpositive on all positive indices $n \ge 1$. -/
theorem nonpos_of_posSubadditive_of_one_le_zero {u : ℕ → ℝ}
    (hu : Subadditive.PosSubadditive u) (hu1 : u 1 ≤ 0) :
    ∀ n : ℕ, 1 ≤ n → u n ≤ 0 := by
  intro n hn
  have hmul : u (n * 1) ≤ (n : ℝ) * u 1 := hu.apply_mul_le hn le_rfl
  rw [mul_one] at hmul
  exact hmul.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu1)

/-- For a positive-index subadditive sequence $u : \mathbb{N} \to \mathbb{R}$ and indices
$1 \le m < n$, the difference bound $u(n) - u(m) \le u(n - m)$ holds. -/
theorem sub_le_sub_of_posSubadditive {u : ℕ → ℝ} (hu : Subadditive.PosSubadditive u)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    u n - u m ≤ u (n - m) := by
  have hdiff : 1 ≤ n - m := Nat.sub_pos_of_lt hmn
  have hadd : u (m + (n - m)) ≤ u m + u (n - m) := hu m (n - m) hm hdiff
  rw [Nat.add_sub_of_le hmn.le] at hadd
  linarith

/-! ### 2. Positive compositions and the subadditive minorant -/

/-- The subadditive minorant of $u : \mathbb{N} \to \mathbb{R}$ at $n$, defined as the infimum of
partition sums $\sum_i u(n_i)$ over nonempty positive-integer compositions $(n_1, \dots, n_k)$
summing to $n$. For $n = 0$ the set is empty and the value defaults to `0`. -/
def subadditiveMinorant (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf { s : ℝ | ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n ∧ s = (l.map u).sum }

/-- Definitional unfolding of `subadditiveMinorant`. -/
theorem subadditiveMinorant_def (u : ℕ → ℝ) (n : ℕ) :
    subadditiveMinorant u n =
      sInf { s : ℝ | ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧
        l.sum = n ∧ s = (l.map u).sum } := rfl

/-- At $n = 0$, there are no nonempty positive compositions summing to $0$, so
`subadditiveMinorant u 0 = 0`. -/
@[simp] theorem subadditiveMinorant_zero (u : ℕ → ℝ) :
    subadditiveMinorant u 0 = 0 := by
  rw [subadditiveMinorant_def]
  have hempty :
      { s : ℝ | ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = 0 ∧ s = (l.map u).sum } =
        ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨l, hl_ne, hl_pos, hl_sum, _⟩
    cases l with
    | nil => exact hl_ne rfl
    | cons a t =>
      have ha : 1 ≤ a := hl_pos a (by simp)
      simp only [List.sum_cons] at hl_sum
      omega
  rw [hempty, Real.sInf_empty]

private theorem finite_list_length_le (k n : ℕ) :
    { l : List ℕ | l.length ≤ k ∧ ∀ x ∈ l, x ≤ n }.Finite := by
  induction k with
  | zero =>
    refine Set.Finite.subset (Set.finite_singleton []) ?_
    intro l ⟨hl, _⟩
    exact List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
  | succ k ih =>
    refine Set.Finite.subset
      ((Set.finite_singleton []).union
        ((Set.finite_Icc 0 n).biUnion fun x _ ↦ ih.image (List.cons x))) ?_
    intro l ⟨hl, hx⟩
    cases l with
    | nil => left; rfl
    | cons a t =>
      right
      refine Set.mem_biUnion ⟨Nat.zero_le a, hx a (by simp)⟩ ?_
      exact ⟨t, ⟨Nat.succ_le_succ_iff.mp hl, fun y hy ↦ hx y (by simp [hy])⟩, rfl⟩

private theorem length_le_sum_of_one_le :
    ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => le_rfl
  | a :: t, h => by
    have ha : 1 ≤ a := h a (by simp)
    have ht : t.length ≤ t.sum := length_le_sum_of_one_le t (fun y hy ↦ h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The set of nonempty positive compositions of $n$ is finite. -/
theorem posCompositions_finite (n : ℕ) :
    { l : List ℕ | l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n }.Finite := by
  refine (finite_list_length_le n n).subset ?_
  rintro l ⟨_, hpos, rfl⟩
  exact ⟨length_le_sum_of_one_le l hpos, fun x hx ↦ List.le_sum_of_mem hx⟩

private theorem minorantSet_finite (u : ℕ → ℝ) (n : ℕ) :
    { s : ℝ | ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n ∧ s = (l.map u).sum }.Finite := by
  have heq :
      { s : ℝ | ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n ∧ s = (l.map u).sum } =
        (fun l : List ℕ ↦ (l.map u).sum) ''
          { l : List ℕ | l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n } := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨l, h1, h2, h3, rfl⟩
      exact ⟨l, ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨l, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨l, h1, h2, h3, rfl⟩
  rw [heq]
  exact (posCompositions_finite n).image _

/-- The set of partition sums defining `subadditiveMinorant u n` is bounded below. -/
theorem subadditiveMinorant_bddBelow (u : ℕ → ℝ) (n : ℕ) :
    BddBelow
      { s : ℝ | ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n ∧ s = (l.map u).sum } :=
  (minorantSet_finite u n).bddBelow

private theorem minorantSet_nonempty (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    { s : ℝ | ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧
      l.sum = n ∧ s = (l.map u).sum }.Nonempty := by
  refine ⟨u n, [n], List.cons_ne_nil n [], fun x hx ↦ ?_, by simp, by simp⟩
  simp only [List.mem_singleton] at hx
  exact hx ▸ hn

/-- For every positive index $n \ge 1$, the infimum in `subadditiveMinorant u n` is attained by a
nonempty positive composition of $n$. -/
theorem exists_list_sum_eq_subadditiveMinorant (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n ∧
      subadditiveMinorant u n = (l.map u).sum := by
  rw [subadditiveMinorant_def]
  exact (minorantSet_finite u n).isClosed.csInf_mem (minorantSet_nonempty u hn)
    (subadditiveMinorant_bddBelow u n)

/-! ### 3. Subadditivity, maximality, uniqueness, and sandwich theorem -/

/-- The subadditive minorant is bounded above by the original sequence at every positive index
$n \ge 1$. -/
theorem subadditiveMinorant_le (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    subadditiveMinorant u n ≤ u n := by
  rw [subadditiveMinorant_def]
  refine csInf_le (subadditiveMinorant_bddBelow u n) ?_
  refine ⟨[n], List.cons_ne_nil n [], fun x hx ↦ ?_, by simp, by simp⟩
  simp only [List.mem_singleton] at hx
  exact hx ▸ hn

/-- The subadditive minorant `subadditiveMinorant u` is positive-index subadditive. -/
theorem posSubadditive_subadditiveMinorant (u : ℕ → ℝ) :
    Subadditive.PosSubadditive (subadditiveMinorant u) := by
  intro m n hm hn
  obtain ⟨l₁, hl₁_ne, hl₁_pos, hl₁_sum, hl₁_val⟩ :=
    exists_list_sum_eq_subadditiveMinorant u hm
  obtain ⟨l₂, hl₂_ne, hl₂_pos, hl₂_sum, hl₂_val⟩ :=
    exists_list_sum_eq_subadditiveMinorant u hn
  rw [hl₁_val, hl₂_val, subadditiveMinorant_def]
  refine csInf_le (subadditiveMinorant_bddBelow u (m + n)) ?_
  refine ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hl₁_ne l₂, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact hl₁_pos x hx₁
    · exact hl₂_pos x hx₂
  · simp [List.sum_append, hl₁_sum, hl₂_sum]
  · simp [List.map_append, List.sum_append]

private theorem posSubadditive_le_list_map_sum {w : ℕ → ℝ} (hw : Subadditive.PosSubadditive w) :
    ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, 1 ≤ x) → w l.sum ≤ (l.map w).sum
  | [], h, _ => absurd rfl h
  | [x], _, _ => by simp
  | x :: y :: t, _, hx => by
    have hx1 : 1 ≤ x := hx x (by simp)
    have hyt_ne : y :: t ≠ [] := List.cons_ne_nil y t
    have hyt_pos : ∀ z ∈ y :: t, 1 ≤ z := fun z hz ↦ hx z (by simp [hz])
    have hyt_sum_pos : 1 ≤ (y :: t).sum := by
      have hy : 1 ≤ y := hyt_pos y (by simp)
      simp only [List.sum_cons]
      omega
    have ih := posSubadditive_le_list_map_sum hw (y :: t) hyt_ne hyt_pos
    calc w (x :: y :: t).sum
        = w (x + (y :: t).sum) := by simp
      _ ≤ w x + w (y :: t).sum := hw x (y :: t).sum hx1 hyt_sum_pos
      _ ≤ w x + ((y :: t).map w).sum := add_le_add_right ih (w x)
      _ = ((x :: y :: t).map w).sum := by simp

private theorem list_map_sum_le_of_le {w u : ℕ → ℝ} (hwu : ∀ n : ℕ, 1 ≤ n → w n ≤ u n) :
    ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → (l.map w).sum ≤ (l.map u).sum
  | [], _ => le_rfl
  | a :: t, h => by
    have ha : w a ≤ u a := hwu a (h a (by simp))
    have ht : (t.map w).sum ≤ (t.map u).sum :=
      list_map_sum_le_of_le hwu t (fun y hy ↦ h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add ha ht

/-- Maximality of the subadditive minorant: any positive-index subadditive sequence `w` bounded
above by `u` on positive indices satisfies `w n ≤ subadditiveMinorant u n` for all `1 ≤ n`. -/
theorem le_subadditiveMinorant_of_posSubadditive {w u : ℕ → ℝ}
    (hw : Subadditive.PosSubadditive w) (hwu : ∀ n : ℕ, 1 ≤ n → w n ≤ u n) :
    ∀ n : ℕ, 1 ≤ n → w n ≤ subadditiveMinorant u n := by
  intro n hn
  rw [subadditiveMinorant_def]
  refine le_csInf (minorantSet_nonempty u hn) ?_
  rintro s ⟨l, hl_ne, hl_pos, hl_sum, rfl⟩
  calc w n = w l.sum := by rw [hl_sum]
    _ ≤ (l.map w).sum := posSubadditive_le_list_map_sum hw l hl_ne hl_pos
    _ ≤ (l.map u).sum := list_map_sum_le_of_le hwu l hl_pos

/-- Uniqueness of the subadditive minorant: any positive-index subadditive sequence `w` lying
between `subadditiveMinorant u` and `u` on positive indices coincides with `subadditiveMinorant u`
on all `1 ≤ n`. -/
theorem eq_subadditiveMinorant_of_between {w u : ℕ → ℝ}
    (hw : Subadditive.PosSubadditive w)
    (hbetween : ∀ n : ℕ, 1 ≤ n → subadditiveMinorant u n ≤ w n ∧ w n ≤ u n) :
    ∀ n : ℕ, 1 ≤ n → w n = subadditiveMinorant u n := by
  intro n hn
  have hle : w n ≤ subadditiveMinorant u n :=
    le_subadditiveMinorant_of_posSubadditive hw (fun k hk ↦ (hbetween k hk).2) n hn
  exact le_antisymm hle (hbetween n hn).1

/-- Sandwich theorem for positive-index subadditive sequences: if $w(n) \le \sum_i u(n_i)$ for
every positive index $n \ge 1$ and every nonempty positive composition $(n_1, \dots, n_k)$ of $n$,
then there exists a positive-index subadditive sequence $v$ satisfying $w(n) \le v(n) \le u(n)$
for all $1 \le n$. -/
theorem exists_posSubadditive_between (w u : ℕ → ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, 1 ≤ x) → l.sum = n →
      w n ≤ (l.map u).sum) :
    ∃ v : ℕ → ℝ, Subadditive.PosSubadditive v ∧ ∀ n : ℕ, 1 ≤ n → w n ≤ v n ∧ v n ≤ u n := by
  refine ⟨subadditiveMinorant u, posSubadditive_subadditiveMinorant u, fun n hn ↦ ⟨?_, ?_⟩⟩
  · rw [subadditiveMinorant_def]
    refine le_csInf (minorantSet_nonempty u hn) ?_
    rintro s ⟨l, hl_ne, hl_pos, hl_sum, rfl⟩
    exact h n hn l hl_ne hl_pos hl_sum
  · exact subadditiveMinorant_le u hn

end

end Papers.arxiv_2410_21437

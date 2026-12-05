module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12389.ClosedForm

/-!
# Fixed-`(n, X_2)` Extrema of Polyomino Chains: Link Families and $ZC_1$ Bounds

This module defines the fixed-`(n, X_2)` extremal link sequences from the end of Section 2
(`L934–943`) of Sigarreta and Cruz-Suárez and proves the fixed-`(n, X_2)` minimum and maximum
theorems for the first Zagreb connection index $ZC_1$ under standard Lean axioms (the
corresponding $ZC_2$ extrema are proved in `Papers.arxiv_2405_12389.FixedKinkExtremaZC2`):

* **Minimum for $ZC_1$**: for any polyomino chain $PC_n$ with $X_2$ kink links,
  $ZC_1(PC_n) \ge ZC_1(\mathrm{minX2Links}(n, X_2))$, where `minX2Links n x₂` has link word
  $2^{\lfloor X_2/2 \rfloor}\,1^{n-2-X_2}\,2^{\lceil X_2/2 \rceil}$.
* **Maximum for $ZC_1$**: whenever $(n - 5)/2 \ge X_2$,
  $ZC_1(PC_n) \le ZC_1(\mathrm{maxZC1X2Links}(n, X_2))$.

## Main declarations

* `Papers.arxiv_2405_12389.minX2Links`, `Papers.arxiv_2405_12389.maxZC1X2Links`,
  `Papers.arxiv_2405_12389.maxZC2X2Links`: extremal link sequences for fixed $(n, X_2)$.
* `Papers.arxiv_2405_12389.zc1Chain_minX2Links_le`: fixed-`(n, X_2)` lower bound for $ZC_1$
  (`L936`).
* `Papers.arxiv_2405_12389.zc1Chain_le_maxZC1X2Links`: fixed-`(n, X_2)` upper bound for $ZC_1$
  when $2 X_2 + 5 \le n$ (`L939–940`).

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2 (`L934–943`): `minX2Links`, `maxZC1X2Links`, `maxZC2X2Links`,
    `zc1Chain_minX2Links_le`, `zc1Chain_le_maxZC1X2Links`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2405_12389

/-! ### Fixed-`(n, X_2)` Extremal Link Families -/

/-- Fixed-`(n, X_2)` minimizing link sequence `PC(2,...,2, 1,...,1, 2,...,2)` (`⌊X_2/2⌋` kinks,
`n - 2 - X_2` collinear links, `⌈X_2/2⌉` kinks). -/
def minX2Links (n x₂ : ℕ) : List LinkType :=
  List.replicate (x₂ / 2) .two ++ List.replicate (n - 2 - x₂) .one ++
    List.replicate ((x₂ + 1) / 2) .two

theorem minX2Links_def (n x₂ : ℕ) :
    minX2Links n x₂ =
      List.replicate (x₂ / 2) .two ++ List.replicate (n - 2 - x₂) .one ++
        List.replicate ((x₂ + 1) / 2) .two := by
  unfold minX2Links; rfl

/-- Fixed-`(n, X_2)` maximizing link sequence for $ZC_1$ when `2 * x₂ + 5 ≤ n`. -/
def maxZC1X2Links (n x₂ : ℕ) : List LinkType :=
  List.replicate (2 + (n - 2 * x₂ - 5) / 2) .one ++
    (List.replicate x₂ [.two, .one]).flatten ++
    List.replicate (1 + (n - 2 * x₂ - 5 + 1) / 2) .one

theorem maxZC1X2Links_def (n x₂ : ℕ) :
    maxZC1X2Links n x₂ =
      List.replicate (2 + (n - 2 * x₂ - 5) / 2) .one ++
        (List.replicate x₂ [.two, .one]).flatten ++
        List.replicate (1 + (n - 2 * x₂ - 5 + 1) / 2) .one := by
  unfold maxZC1X2Links; rfl

/-- Fixed-`(n, X_2)` maximizing link sequence for $ZC_2$ when `3 * x₂ + 6 ≤ n`. -/
def maxZC2X2Links (n x₂ : ℕ) : List LinkType :=
  List.replicate (3 + (n - 3 * x₂ - 6) / 2) .one ++
    (List.replicate x₂ [.two, .one, .one]).flatten ++
    List.replicate (1 + (n - 3 * x₂ - 6 + 1) / 2) .one

theorem maxZC2X2Links_def (n x₂ : ℕ) :
    maxZC2X2Links n x₂ =
      List.replicate (3 + (n - 3 * x₂ - 6) / 2) .one ++
        (List.replicate x₂ [.two, .one, .one]).flatten ++
        List.replicate (1 + (n - 3 * x₂ - 6 + 1) / 2) .one := by
  unfold maxZC2X2Links; rfl

private lemma length_flatten_twoOne (r : ℕ) :
    (List.replicate r [LinkType.two, .one]).flatten.length = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

private lemma count_two_flatten_twoOne (r : ℕ) :
    (List.replicate r [LinkType.two, .one]).flatten.count .two = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.count_append, List.count_cons,
      List.count_nil, ih, beq_iff_eq, show LinkType.one ≠ LinkType.two by decide, ↓reduceIte]
    omega

private lemma length_flatten_twoOneOne (r : ℕ) :
    (List.replicate r [LinkType.two, .one, .one]).flatten.length = 3 * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

private lemma count_two_flatten_twoOneOne (r : ℕ) :
    (List.replicate r [LinkType.two, .one, .one]).flatten.count .two = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.count_append, List.count_cons,
      List.count_nil, ih, beq_iff_eq, show LinkType.one ≠ LinkType.two by decide, ↓reduceIte]
    omega

@[simp] theorem length_minX2Links {n x₂ : ℕ} (hx : x₂ ≤ n - 2) :
    (minX2Links n x₂).length = n - 2 := by
  have hsub : n - 2 - x₂ + x₂ = n - 2 := Nat.sub_add_cancel hx
  rw [minX2Links_def]
  simp only [List.length_append, List.length_replicate]
  omega

@[simp] theorem count_two_minX2Links (n x₂ : ℕ) :
    (minX2Links n x₂).count .two = x₂ := by
  rw [minX2Links_def]
  simp only [List.count_append, List.count_replicate, beq_iff_eq,
    show LinkType.one ≠ LinkType.two by decide, ↓reduceIte]
  omega

@[simp] theorem length_maxZC1X2Links {n x₂ : ℕ} (hb : 2 * x₂ + 5 ≤ n) :
    (maxZC1X2Links n x₂).length = n - 2 := by
  rw [maxZC1X2Links_def]
  simp only [List.length_append, List.length_replicate, length_flatten_twoOne]
  omega

@[simp] theorem count_two_maxZC1X2Links (n x₂ : ℕ) :
    (maxZC1X2Links n x₂).count .two = x₂ := by
  rw [maxZC1X2Links_def]
  simp only [List.count_append, List.count_replicate, count_two_flatten_twoOne, beq_iff_eq,
    show LinkType.one ≠ LinkType.two by decide, ↓reduceIte]
  omega

@[simp] theorem length_maxZC2X2Links {n x₂ : ℕ} (hb : 3 * x₂ + 6 ≤ n) :
    (maxZC2X2Links n x₂).length = n - 2 := by
  rw [maxZC2X2Links_def]
  simp only [List.length_append, List.length_replicate, length_flatten_twoOneOne]
  omega

@[simp] theorem count_two_maxZC2X2Links (n x₂ : ℕ) :
    (maxZC2X2Links n x₂).count .two = x₂ := by
  rw [maxZC2X2Links_def]
  simp only [List.count_append, List.count_replicate, count_two_flatten_twoOneOne, beq_iff_eq,
    show LinkType.one ≠ LinkType.two by decide, ↓reduceIte]
  omega

/-! ### Segment Decompositions and List Utilities -/

private lemma replicate_append_singleton {α : Type*} (k : ℕ) (x : α) :
    List.replicate (k + 1) x = List.replicate k x ++ [x] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (x :: ·) ih

private lemma replicate_add_split {α : Type*} (a b : ℕ) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

private lemma list_eq_replicate_of_forall_eq {α : Type*} (l : List α) (x : α)
    (h : ∀ y ∈ l, y = x) : l = List.replicate l.length x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [List.length_cons, List.replicate_succ, h a List.mem_cons_self,
      ← ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

private lemma link_count_one_add_two (links : List LinkType) :
    links.count .one + links.count .two = links.length := by
  induction links with
  | nil => rfl
  | cons a tl ih =>
    cases a
    · rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.length_cons]; omega
    · rw [List.count_cons_of_ne (by decide), List.count_cons_self, List.length_cons]; omega

private lemma link_eq_replicate_one_of_count_two_zero (links : List LinkType)
    (h : links.count .two = 0) : links = List.replicate links.length .one := by
  refine list_eq_replicate_of_forall_eq links .one fun y hy ↦ ?_
  cases y with
  | one => rfl
  | two =>
    have hpos : 0 < links.count .two := List.count_pos_iff.mpr hy
    omega

private lemma link_eq_replicate_two_of_count_two_eq_length (links : List LinkType)
    (h : links.count .two = links.length) : links = List.replicate links.length .two := by
  refine list_eq_replicate_of_forall_eq links .two fun y hy ↦ ?_
  cases y with
  | two => rfl
  | one =>
    have hc := link_count_one_add_two links
    have hpos : 0 < links.count .one := List.count_pos_iff.mpr hy
    omega

private lemma linksOfSegments_replicate_two_succ (k : ℕ) :
    linksOfSegments (List.replicate (k + 1) 2) = List.replicate k .two := by
  induction k with
  | zero =>
    rw [show List.replicate 1 2 = [2] from rfl, linksOfSegments_singleton]
    rfl
  | succ k ih =>
    conv_lhs => rw [List.replicate_succ, List.replicate_succ]
    rw [linksOfSegments_cons_cons, Nat.sub_self, List.replicate_zero, List.nil_append,
      List.singleton_append, ← List.replicate_succ, ih, List.replicate_succ]

private lemma linksOfSegments_cons_replicate_two (l j : ℕ) :
    linksOfSegments (l :: List.replicate j 2) =
      List.replicate (l - 2) .one ++ List.replicate j .two := by
  cases j with
  | zero => simp [linksOfSegments_singleton]
  | succ j =>
    rw [List.replicate_succ, linksOfSegments_cons_cons,
      ← List.replicate_succ, linksOfSegments_replicate_two_succ]
    simp
    rfl

private lemma linksOfSegments_twoSegs (i d j : ℕ) :
    linksOfSegments (List.replicate i 2 ++ [d] ++ List.replicate j 2) =
      List.replicate i .two ++ List.replicate (d - 2) .one ++ List.replicate j .two := by
  induction i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.singleton_append]
    exact linksOfSegments_cons_replicate_two d j
  | succ i ih =>
    have hne : List.replicate i 2 ++ [d] ++ List.replicate j 2 ≠ [] := by simp
    cases h : List.replicate i 2 ++ [d] ++ List.replicate j 2 with
    | nil => exact absurd h hne
    | cons x xs =>
      rw [List.replicate_succ, List.cons_append, List.cons_append, List.append_assoc]
      rw [List.append_assoc] at h
      rw [h, linksOfSegments_cons_cons, Nat.sub_self, List.replicate_zero, List.nil_append,
        List.singleton_append, ← h, ← List.append_assoc, ih]
      simp [List.replicate_succ, List.append_assoc]

private lemma linksOfSegments_rep3_append (r c : ℕ) :
    linksOfSegments (List.replicate r 3 ++ [c]) =
      (List.replicate r [.one, .two]).flatten ++ List.replicate (c - 2) .one := by
  induction r with
  | zero => simp [linksOfSegments_singleton]
  | succ r ih =>
    have hne : List.replicate r 3 ++ [c] ≠ [] := by simp
    cases h : List.replicate r 3 ++ [c] with
    | nil => exact absurd h hne
    | cons x xs =>
      conv_lhs => rw [List.replicate_succ, List.cons_append, h]
      rw [linksOfSegments_cons_cons, ← h, ih]
      conv_rhs => rw [List.replicate_succ, List.flatten_cons]
      simp

private lemma linksOfSegments_cons_rep3_append (a r c : ℕ) :
    linksOfSegments (a :: (List.replicate r 3 ++ [c])) =
      List.replicate (a - 2) .one ++ [.two] ++
        (List.replicate r [.one, .two]).flatten ++ List.replicate (c - 2) .one := by
  cases r with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.flatten_nil, List.append_nil,
      linksOfSegments_cons_cons, linksOfSegments_singleton, List.append_assoc]
  | succ r =>
    rw [List.replicate_succ, List.cons_append, linksOfSegments_cons_cons,
      ← List.cons_append, ← List.replicate_succ, linksOfSegments_rep3_append]
    simp [List.append_assoc]

private lemma flatten_twoOne_succ_split (r : ℕ) :
    [.two] ++ (List.replicate r [LinkType.one, .two]).flatten ++ [.one] =
      (List.replicate (r + 1) [.two, .one]).flatten := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons]
    conv_rhs => rw [List.replicate_succ, List.flatten_cons]
    simp only [List.cons_append, List.nil_append] at ih ⊢
    exact congrArg (LinkType.two :: LinkType.one :: ·) ih

private lemma minX2Links_eq_of_zero {n : ℕ} :
    minX2Links n 0 = List.replicate (n - 2) .one := by
  simp [minX2Links_def]

private lemma minX2Links_eq_of_full (n : ℕ) :
    minX2Links (n + 2) n = List.replicate n .two := by
  rw [minX2Links_def]
  simp only [Nat.add_sub_cancel, Nat.sub_self, List.replicate_zero, List.append_nil]
  rw [← replicate_add_split, show n / 2 + (n + 1) / 2 = n by omega]

private lemma maxZC1X2Links_eq_of_zero {n : ℕ} (hn : 5 ≤ n) :
    maxZC1X2Links n 0 = List.replicate (n - 2) .one := by
  rw [maxZC1X2Links_def]
  simp only [Nat.mul_zero, Nat.sub_zero, List.replicate_zero, List.flatten_nil, List.append_nil,
    ← replicate_add_split]
  congr 1
  omega

private abbrev twoSegs (i d j : ℕ) : List ℕ :=
  List.replicate i 2 ++ [d] ++ List.replicate j 2

private lemma twoSegs_length (i d j : ℕ) : (twoSegs i d j).length = i + j + 1 := by
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma list_getD_replicate_lt {α : Type*} (n : ℕ) (a d : α) {i : ℕ} (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma list_getLastD_append_singleton {α : Type*} (xs : List α) (a d : α) :
    (xs ++ [a]).getLastD d = a := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih d

private lemma twoSegs_getD (i d j idx : ℕ) :
    (twoSegs i d j).getD idx 0 =
      if idx = i then d else if idx < i + j + 1 then 2 else 0 := by
  by_cases hlt : idx < i
  · rw [list_getD_append_left (List.replicate i 2 ++ [d]) _ 0 (by simp; omega),
      list_getD_append_left (List.replicate i 2) [d] 0 (by simp; omega),
      list_getD_replicate_lt i 2 0 hlt]
    have hne : idx ≠ i := by omega
    have htot : idx < i + j + 1 := by omega
    simp [hne, htot]
  · by_cases heq : idx = i
    · subst heq
      rw [list_getD_append_left (List.replicate idx 2 ++ [d]) _ 0 (by simp),
        list_getD_append_right (List.replicate idx 2) [d] 0 (by simp)]
      simp
    · rw [list_getD_append_right (List.replicate i 2 ++ [d]) _ 0 (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      by_cases htot : idx < i + j + 1
      · have hj : idx - (i + 1) < j := by omega
        rw [list_getD_replicate_lt j 2 0 hj]
        simp [heq, htot]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate,
          show ¬(idx - (i + 1) < j) by omega, ↓reduceIte, Option.getD_none]
        simp [heq, htot]

private lemma twoSegs_headD (i d j : ℕ) :
    (twoSegs i d j).headD 0 = if i = 0 then d else 2 := by
  cases i with
  | zero => simp [twoSegs]
  | succ i => simp [twoSegs, List.replicate_succ]

private lemma twoSegs_getLastD (i d j : ℕ) :
    (twoSegs i d j).getLastD 0 = if j = 0 then d else 2 := by
  cases j with
  | zero => simp [twoSegs]
  | succ j =>
    dsimp only [twoSegs]
    rw [replicate_append_singleton, ← List.append_assoc]
    exact list_getLastD_append_singleton _ 2 0

private lemma twoSegs_gamma1 (i d j : ℕ) (hd : 3 ≤ d) :
    gamma1 (twoSegs i d j) = i + j := by
  simp only [gamma1_def, List.count_append, List.count_replicate, List.count_cons,
    List.count_nil, beq_self_eq_true, ↓reduceIte, beq_iff_eq, show d ≠ 2 by omega]
  omega

private lemma twoSegs_gamma2 (i d j : ℕ) (hd : 3 ≤ d) :
    gamma2 (twoSegs i d j) = (i - 2) + (j - 2) := by
  rw [gamma2_def, twoSegs_length]
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  rw [hsub]
  have hfilt :
      ((Finset.Ico 1 (i + j - 1)).filter fun idx ↦
        (twoSegs i d j).getD idx 0 = 2 ∧ (twoSegs i d j).getD (idx + 1) 0 = 2) =
        Finset.Ico 1 (i - 1) ∪ Finset.Ico (i + 1) (i + j - 1) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    rw [twoSegs_getD, twoSegs_getD]
    split_ifs <;> omega
  have hdisj : Disjoint (Finset.Ico 1 (i - 1)) (Finset.Ico (i + 1) (i + j - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
  omega

private lemma segmentsOfLinks_minX2Links {n x₂ : ℕ} (hx : x₂ < n - 2) :
    segmentsOfLinks (minX2Links n x₂) =
      twoSegs (x₂ / 2) (n - x₂) ((x₂ + 1) / 2) := by
  have heq : minX2Links n x₂ =
      linksOfSegments (twoSegs (x₂ / 2) (n - x₂) ((x₂ + 1) / 2)) := by
    rw [minX2Links_def, linksOfSegments_twoSegs, show n - x₂ - 2 = n - 2 - x₂ by omega]
  rw [heq]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  rcases hl with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega

private lemma segmentsOfLinks_maxZC1X2Links {n x₂ : ℕ} (hx : 1 ≤ x₂) (hb : 2 * x₂ + 5 ≤ n) :
    segmentsOfLinks (maxZC1X2Links n x₂) =
      [4 + (n - 2 * x₂ - 5) / 2] ++ List.replicate (x₂ - 1) 3 ++
        [4 + (n - 2 * x₂ - 5 + 1) / 2] := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  set k := n - 2 * (1 + r) - 5
  have heq : maxZC1X2Links n (1 + r) =
      linksOfSegments ([4 + k / 2] ++ List.replicate r 3 ++ [4 + (k + 1) / 2]) := by
    rw [Nat.add_comm 1 r, maxZC1X2Links_def, List.singleton_append, List.cons_append,
      linksOfSegments_cons_rep3_append,
      show 4 + k / 2 - 2 = 2 + k / 2 by omega,
      show 4 + (k + 1) / 2 - 2 = 1 + (1 + (k + 1) / 2) by omega,
      replicate_add_split 1 (1 + (k + 1) / 2) LinkType.one]
    conv_lhs => rw [← flatten_twoOne_succ_split r]
    simp [k, Nat.add_comm 1 r, List.append_assoc]
  rw [heq, show 1 + r - 1 = r by omega]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
    or_false] at hl
  rcases hl with (rfl | ⟨_, rfl⟩) | rfl <;> omega

/-! ### Counting, Splitting, and Combinatorial Bounds for $ZC_1$ -/

private lemma list_count_add_count_le (l : List ℕ) {a b : ℕ} (hab : a ≠ b) :
    l.count a + l.count b ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      rw [List.count_cons_self, List.count_cons_of_ne hab, List.length_cons]
      omega
    · rw [List.count_cons_of_ne hxa, List.count_cons, List.length_cons]
      split_ifs <;> omega

private lemma list_sum_eq_two_mul_length (l : List ℕ) (h : ∀ x ∈ l, x = 2) :
    l.sum = 2 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, h x List.mem_cons_self,
      ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]
    omega

private lemma gamma1_le_count_two_lt_length {links : List LinkType} {x₂ : ℕ}
    (hx : links.count .two = x₂) (hxlt : x₂ < links.length) :
    gamma1 (segmentsOfLinks links) ≤ x₂ := by
  set segs := segmentsOfLinks links
  have hm : segs.length = x₂ + 1 := by rw [length_segmentsOfLinks, hx]
  have hsum : segs.sum = links.length + 2 + x₂ := by
    have hs := sum_segmentsOfLinks links
    change segs.sum = links.length + 2 + segs.length - 1 at hs
    omega
  by_contra hgt
  have hg1_eq : gamma1 segs = x₂ + 1 := by
    have : gamma1 segs ≤ segs.length := by rw [gamma1_def]; exact List.count_le_length
    omega
  have hall : ∀ l ∈ segs, l = 2 := by
    intro l hl
    have hc2 : segs.count 2 = segs.length := by rw [← gamma1_def, hg1_eq, hm]
    by_contra hne2
    have hsum_le := list_count_add_count_le segs (Ne.symm hne2)
    have hpos : 0 < segs.count l := List.count_pos_iff.mpr hl
    omega
  have hsum2 := list_sum_eq_two_mul_length segs hall
  omega

private lemma sum_range_count_eq (l : List ℕ) (x : ℕ) :
    ∑ j ∈ Finset.range l.length, (if l.getD j 0 = x then 1 else 0) = l.count x := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.count_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih, beq_iff_eq]

private lemma sum_range_split_four_le (w : ℕ → ℕ) {m : ℕ} (hm : 4 ≤ m) :
    ∑ j ∈ Finset.range m, w j =
      w 0 + w 1 + (∑ j ∈ Finset.Ico 2 (m - 2), w j) + w (m - 2) + w (m - 1) := by
  have h1 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h2 : Finset.Ico 1 m = insert 1 (Finset.Ico 2 m) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h3 : Finset.Ico 2 m = Finset.Ico 2 (m - 1) ∪ {m - 1} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have h4 : Finset.Ico 2 (m - 1) = Finset.Ico 2 (m - 2) ∪ {m - 2} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp),
    h3, Finset.sum_union (by rw [Finset.disjoint_right]; intro x hx; simp at hx ⊢; omega),
    h4, Finset.sum_union (by rw [Finset.disjoint_right]; intro x hx; simp at hx ⊢; omega),
    Finset.sum_singleton, Finset.sum_singleton]
  ring

private lemma two_mul_gamma1_sub_gamma2_le (segs : List ℕ) (hm : 5 ≤ segs.length) :
    2 * (gamma1 segs : ℤ) - (gamma2 segs : ℤ) ≤ (segs.length : ℤ) + 3 := by
  set m := segs.length
  let w : ℕ → ℕ := fun j ↦ if segs.getD j 0 = 2 then 0 else 1
  have hg1 : gamma1 segs + ∑ j ∈ Finset.range m, w j = m := by
    rw [gamma1_def, ← sum_range_count_eq segs 2]
    have hadd : ∑ j ∈ Finset.range m, ((if segs.getD j 0 = 2 then 1 else 0) + w j) =
        ∑ _j ∈ Finset.range m, 1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w]; split_ifs <;> omega
    rw [Finset.sum_add_distrib] at hadd
    simpa using hadd
  set P : ℕ → Prop := fun j ↦ segs.getD j 0 = 2 ∧ segs.getD (j + 1) 0 = 2
  have hsplit : ((Finset.Ico 1 (m - 2)).filter P).card +
      ((Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ P j).card = m - 3 := by
    rw [Finset.card_filter_add_card_filter_not, Nat.card_Ico]; omega
  have hg2 : gamma2 segs = ((Finset.Ico 1 (m - 2)).filter P).card := gamma2_def segs
  have hbad : ((Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ P j).card ≤
      ∑ j ∈ Finset.Ico 1 (m - 2), (w j + w (j + 1)) := by
    calc ((Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ P j).card
        = ∑ _j ∈ (Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ P j, 1 := by simp
      _ ≤ ∑ j ∈ (Finset.Ico 1 (m - 2)).filter fun j ↦ ¬ P j, (w j + w (j + 1)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Finset.mem_filter, P, not_and] at hj
        dsimp only [w]
        by_cases h1 : segs.getD j 0 = 2
        · have h2 : segs.getD (j + 1) 0 ≠ 2 := hj.2 h1
          simp only [h1, h2, ↓reduceIte]; omega
        · simp only [h1, ↓reduceIte]; omega
      _ ≤ ∑ j ∈ Finset.Ico 1 (m - 2), (w j + w (j + 1)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_bad : ∑ j ∈ Finset.Ico 1 (m - 2), (w j + w (j + 1)) =
      w 1 + 2 * (∑ j ∈ Finset.Ico 2 (m - 2), w j) + w (m - 2) := by
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.Ico 1 (m - 2), w j =
        w 1 + ∑ j ∈ Finset.Ico 2 (m - 2), w j := by
      have hleft : Finset.Ico 1 (m - 2) = insert 1 (Finset.Ico 2 (m - 2)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hleft, Finset.sum_insert (by simp)]
    have hs2 : ∑ j ∈ Finset.Ico 1 (m - 2), w (j + 1) =
        (∑ j ∈ Finset.Ico 2 (m - 2), w j) + w (m - 2) := by
      have hr1 : ∑ j ∈ Finset.Ico 1 (m - 2), w (j + 1) =
          ∑ j ∈ Finset.Ico 2 (m - 1), w j := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
          show m - 2 - 1 = m - 3 by omega, show m - 1 - 2 = m - 3 by omega]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 1 + k + 1 = 2 + k by omega]
      have hright : Finset.Ico 2 (m - 1) = Finset.Ico 2 (m - 2) ∪ {m - 2} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hr1, hright,
        Finset.sum_union (by rw [Finset.disjoint_right]; intro x hx; simp at hx ⊢; omega),
        Finset.sum_singleton]
    rw [hs1, hs2]
    ring
  have hW := sum_range_split_four_le w (by omega : 4 ≤ m)
  rw [← hg2] at hsplit
  omega

private lemma gamma2_le_gamma1 (segs : List ℕ) : gamma2 segs ≤ gamma1 segs := by
  rw [gamma2_def, gamma1_def, ← sum_range_count_eq segs 2]
  have hsub : ((Finset.Ico 1 (segs.length - 2)).filter fun idx ↦
      segs.getD idx 0 = 2 ∧ segs.getD (idx + 1) 0 = 2) ⊆
      (Finset.range segs.length).filter fun idx ↦ segs.getD idx 0 = 2 := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hidx ⊢
    exact ⟨by omega, hidx.2.1⟩
  have hcard := Finset.card_le_card hsub
  conv_rhs at hcard => rw [Finset.card_filter]
  exact hcard

/-! ### Fixed-`(n, X_2)` Minimum for $ZC_1$ (`L936`) -/

/-- Fixed-`(n, X_2)` minimum for $ZC_1$ (`L936`). -/
theorem zc1Chain_minX2Links_le (links : List LinkType) {x₂ : ℕ} (hx : links.count .two = x₂) :
    zc1Chain (minX2Links (links.length + 2) x₂) ≤ zc1Chain links := by
  have hx_le : x₂ ≤ links.length := hx ▸ List.count_le_length
  by_cases hx0 : x₂ = 0
  · subst hx0
    rw [minX2Links_eq_of_zero, Nat.add_sub_cancel,
      ← link_eq_replicate_one_of_count_two_zero links hx]
  by_cases hxfull : x₂ = links.length
  · subst hxfull
    rw [minX2Links_eq_of_full, ← link_eq_replicate_two_of_count_two_eq_length links hx]
  have hxlt : x₂ < links.length := Nat.lt_of_le_of_ne hx_le hxfull
  have hlen : 2 ≤ links.length := by omega
  have hmin_len : 2 ≤ (minX2Links (links.length + 2) x₂).length := by
    rw [length_minX2Links hx_le]; exact hlen
  have hcf1 := zc1Chain_closed_form links hlen
  have hcf2 := zc1Chain_closed_form (minX2Links (links.length + 2) x₂) hmin_len
  dsimp only at hcf1 hcf2
  rw [length_minX2Links hx_le, segmentsOfLinks_minX2Links (by omega),
    show links.length + 2 - 2 + 2 = links.length + 2 by omega] at hcf2
  set segs := segmentsOfLinks links
  have hm : segs.length = x₂ + 1 := by rw [length_segmentsOfLinks, hx]
  have hsum : segs.sum = links.length + 2 + x₂ := by
    have hs := sum_segmentsOfLinks links
    change segs.sum = links.length + 2 + segs.length - 1 at hs
    omega
  have hge2 : ∀ l ∈ segs, 2 ≤ l := fun _ hl ↦ two_le_of_mem_segmentsOfLinks hl
  set d := links.length + 2 - x₂
  have hd3 : 3 ≤ d := by omega
  have hmin_eq :
      zc1Chain (minX2Links (links.length + 2) x₂) =
        2 * (16 * (links.length + 2) + 10 * (x₂ + 1) + ((x₂ / 2 - 2) + ((x₂ + 1) / 2 - 2)) +
          (if 4 ≤ (if x₂ / 2 = 0 then d else 2) then 1 else 0) +
          (if 4 ≤ (if (x₂ + 1) / 2 = 0 then d else 2) then 1 else 0) - 2 * x₂ - 34) := by
    rw [hcf2, twoSegs_length, twoSegs_gamma1 _ d _ hd3, twoSegs_gamma2 _ d _ hd3,
      twoSegs_headD, twoSegs_getLastD, show x₂ / 2 + (x₂ + 1) / 2 = x₂ by omega]
  clear hcf2
  have hgamma1_le : gamma1 segs ≤ x₂ := gamma1_le_count_two_lt_length hx hxlt
  by_cases hx4 : 4 ≤ x₂
  · have hbound := two_mul_gamma1_sub_gamma2_le segs (by omega)
    rw [hm] at hbound
    rw [hcf1, hmin_eq]
    have hx_div : x₂ / 2 - 2 + ((x₂ + 1) / 2 - 2) = x₂ - 4 := by omega
    have hdiv0 : x₂ / 2 ≠ 0 := by omega
    have hdiv1 : (x₂ + 1) / 2 ≠ 0 := by omega
    simp only [hdiv0, hdiv1, show ¬(4 ≤ (2 : ℕ)) by decide, ↓reduceIte, hx_div]
    rw [hm] at hcf1 ⊢
    omega
  · have hcase : x₂ = 1 ∨ x₂ = 2 ∨ x₂ = 3 := by omega
    rcases hcase with rfl | rfl | rfl
    · have hlen2 : segs.length = 2 := hm
      obtain ⟨a, b, hab⟩ : ∃ a b, segs = [a, b] := by
        rcases segs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen2
        exact ⟨a, b, rfl⟩
      have ha : 2 ≤ a := hge2 a (by rw [hab]; simp)
      have hb : 2 ≤ b := hge2 b (by rw [hab]; simp)
      have hsum_ab : a + b = links.length + 3 := by rw [hab] at hsum; simp at hsum; omega
      have hg1_ab : gamma1 [a, b] = (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) := by
        simp only [gamma1_def, List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
      have hg2_ab : gamma2 [a, b] = 0 := by simp [gamma2_def]
      have hhead_ab : ([a, b] : List ℕ).headD 0 = a := rfl
      have hlast_ab : ([a, b] : List ℕ).getLastD 0 = b := rfl
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      have hd2 : (1 + 1) / 2 = 1 := rfl
      rw [hcf1, hmin_eq, hm, hab, hg1_ab, hg2_ab, hhead_ab, hlast_ab, hd1, hd2]
      simp only [show (1 : ℕ) ≠ 0 by decide, show ¬(4 ≤ (2 : ℕ)) by decide, ↓reduceIte]
      split_ifs <;> omega
    · have hg2 : gamma2 segs = 0 := by
        rw [gamma2_def, hm, show (3 - 2 : ℕ) = 1 by rfl, Finset.Ico_self, Finset.filter_empty,
          Finset.card_empty]
      rw [hcf1, hmin_eq, hm, hg2]
      simp only [show (2 : ℕ) / 2 = 1 by rfl, show (1 : ℕ) ≠ 0 by decide,
        show ¬(4 ≤ (2 : ℕ)) by decide, ↓reduceIte]
      omega
    · rw [hcf1, hmin_eq, hm]
      simp only [show (3 : ℕ) / 2 = 1 by rfl, show (3 + 1) / 2 = 2 by rfl,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show ¬(4 ≤ (2 : ℕ)) by decide, ↓reduceIte]
      omega

/-! ### Fixed-`(n, X_2)` Maximum for $ZC_1$ (`L939–940`) -/

/-- Fixed-`(n, X_2)` maximum for $ZC_1$ when $(n - 5)/2 \ge X_2$ (`L939–940`). -/
theorem zc1Chain_le_maxZC1X2Links (links : List LinkType) {x₂ : ℕ}
    (hx : links.count .two = x₂) (hb : 2 * x₂ + 3 ≤ links.length) :
    zc1Chain links ≤ zc1Chain (maxZC1X2Links (links.length + 2) x₂) := by
  by_cases hx0 : x₂ = 0
  · subst hx0
    rw [maxZC1X2Links_eq_of_zero (by omega), Nat.add_sub_cancel,
      ← link_eq_replicate_one_of_count_two_zero links hx]
  have hx1 : 1 ≤ x₂ := by omega
  have hlen : 2 ≤ links.length := by omega
  have hmax_len : 2 ≤ (maxZC1X2Links (links.length + 2) x₂).length := by
    rw [length_maxZC1X2Links (by omega)]; exact hlen
  have hcf1 := zc1Chain_closed_form links hlen
  have hcf2 := zc1Chain_closed_form (maxZC1X2Links (links.length + 2) x₂) hmax_len
  dsimp only at hcf1 hcf2
  rw [length_maxZC1X2Links (by omega), segmentsOfLinks_maxZC1X2Links hx1 (by omega),
    show links.length + 2 - 2 + 2 = links.length + 2 by omega] at hcf2
  set s := [4 + (links.length + 2 - 2 * x₂ - 5) / 2] ++ List.replicate (x₂ - 1) 3 ++
    [4 + (links.length + 2 - 2 * x₂ - 5 + 1) / 2]
  have hs_len : s.length = x₂ + 1 := by
    simp only [s, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  have hs_h : s.headD 0 = 4 + (links.length + 2 - 2 * x₂ - 5) / 2 := rfl
  have hs_l : s.getLastD 0 = 4 + (links.length + 2 - 2 * x₂ - 5 + 1) / 2 := by
    rw [show s = ([4 + (links.length + 2 - 2 * x₂ - 5) / 2] ++ List.replicate (x₂ - 1) 3) ++
      [4 + (links.length + 2 - 2 * x₂ - 5 + 1) / 2] by rfl]
    exact list_getLastD_append_singleton _ _ 0
  have hs_g1 : gamma1 s = 0 := by
    simp only [gamma1_def, s, List.count_append, List.count_cons, List.count_nil,
      List.count_replicate, beq_iff_eq]
    have h1 : 4 + (links.length + 2 - 2 * x₂ - 5) / 2 ≠ 2 := by omega
    have h2 : (3 : ℕ) ≠ 2 := by decide
    have h3 : 4 + (links.length + 2 - 2 * x₂ - 5 + 1) / 2 ≠ 2 := by omega
    simp [h1, h2, h3]
  have hs_g2 : gamma2 s = 0 := by
    rw [gamma2_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro idx hidx
    rw [Finset.mem_Ico] at hidx
    have hge3 : ∀ x ∈ s, 3 ≤ x := by
      intro x hmem
      simp only [s, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with (rfl | ⟨_, rfl⟩) | rfl <;> omega
    have hget : s.getD idx 0 ∈ s := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < s.length),
        Option.getD_some]
      exact List.getElem_mem (by omega)
    have h3 := hge3 _ hget
    omega
  rw [hs_len, hs_h, hs_l, hs_g1, hs_g2] at hcf2
  have h4h : 4 ≤ 4 + (links.length + 2 - 2 * x₂ - 5) / 2 := by omega
  have h4l : 4 ≤ 4 + (links.length + 2 - 2 * x₂ - 5 + 1) / 2 := by omega
  simp only [h4h, h4l, ↓reduceIte] at hcf2
  set segs := segmentsOfLinks links
  have hm : segs.length = x₂ + 1 := by rw [length_segmentsOfLinks, hx]
  have hg_le : gamma2 segs ≤ gamma1 segs := gamma2_le_gamma1 segs
  have hg1_le : gamma1 segs ≤ x₂ + 1 := by
    rw [gamma1_def, ← hm]; exact List.count_le_length
  have h1_head : (if 4 ≤ segs.headD 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h1_last : (if 4 ≤ segs.getLastD 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  rw [hcf1, hcf2, hm]
  omega

end Papers.arxiv_2405_12389

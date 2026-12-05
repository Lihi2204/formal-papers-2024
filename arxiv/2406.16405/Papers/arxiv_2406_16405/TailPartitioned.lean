
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanaël Hassler, Vincent Vajnovszki,
   Dennis Wong, "Greedy Gray Codes for some Restricted Classes of Binary Words",
   arXiv:2406.16405, https://arxiv.org/abs/2406.16405, DOI:
   https://doi.org/10.4204/EPTCS.403.23. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16405.GreedyDecomposition

/-!
# Section 2: Tail-Partitioned Lists and Theorem 2.2

This module formalizes Section 2 of Hassler, Vajnovszki, and Wong (*Greedy Gray Codes for some
Restricted Classes of Binary Words*, `arXiv:2406.16405`, EPTCS 403, 2024, pp. 108–112):
1. **Tails of binary words**: `tailWord`, `HasTail`, `eq_of_hasTail`, `exists_hasTail_iff`,
   `not_exists_hasTail_iff`, `exists_hasTail_of_weight_lt`, `hasTail_le_iff_replicate_true_suffix`.
2. **Tail-partitioned lists**: `IsIncreasingTailPartitioned`, `IsDecreasingTailPartitioned`,
   adjacent-step characterizations, and `hasTail_contiguous_of_tailPartitioned`.
3. **Definition 2.1 and Equations (2)–(3)**: `eraseTailSublist`, `IsRecursiveTailPartitionedAux`,
   `maxWordLength`, `IsRecursiveTailPartitioned`, `isRecursiveTailPartitionedAux_eq_of_le`,
   `isRecursiveTailPartitioned_iff`, `increasingTailBlockConcat`, `decreasingTailBlockConcat`, and
   `IsRecursiveTailPartitioned.isSuffixPartitioned`.
4. **Theorem 2.2**: `abs_tail_diff_le_one_of_homogeneousTransposition`,
   `isRecursiveTailPartitioned_of_isChain_of_isSuffixPartitioned`, and
   `isRecursiveTailPartitioned_of_isHomogeneousGrayCode`.
-/

@[expose] public section

namespace Papers.arxiv_2406_16405

/-! ## Tails of Binary Words -/

/-- The tail word $01^u$ (`false :: List.replicate u true`) of length $u + 1 \ge 1$. -/
def tailWord (u : ℕ) : List Bool := false :: List.replicate u true
/-- Predicate asserting that the binary word `w` has tail $01^u$ (`tailWord u <:+ w`). -/
def HasTail (u : ℕ) (w : List Bool) : Prop := tailWord u <:+ w
instance instDecidableHasTail (u : ℕ) (w : List Bool) : Decidable (HasTail u w) :=
  inferInstanceAs (Decidable (tailWord u <:+ w))
@[simp] lemma length_tailWord (u : ℕ) : (tailWord u).length = u + 1 := by simp [tailWord]
@[simp] lemma weight_tailWord (u : ℕ) : weight (tailWord u) = u := by simp [tailWord]
lemma hasTail_zero_iff (w : List Bool) : HasTail 0 w ↔ [false] <:+ w := Iff.rfl
lemma hasTail_append_tailWord (p : List Bool) (u : ℕ) : HasTail u (p ++ tailWord u) := ⟨p, rfl⟩
lemma length_le_of_hasTail {u : ℕ} {w : List Bool} (h : HasTail u w) : u + 1 ≤ w.length := by
  simpa using h.length_le
lemma take_append_tailWord_of_hasTail {u : ℕ} {w : List Bool} (h : HasTail u w) :
    w.take (w.length - (u + 1)) ++ tailWord u = w := by
  rcases h with ⟨p, rfl⟩; have hlen : (p ++ tailWord u).length - (u + 1) = p.length := by simp
  rw [hlen, List.take_left]
lemma weight_take_of_hasTail {u : ℕ} {w : List Bool} (h : HasTail u w) :
    weight (w.take (w.length - (u + 1))) = weight w - u ∧ u ≤ weight w := by
  have h1 := congrArg weight (take_append_tailWord_of_hasTail h)
  rw [weight_append, weight_tailWord] at h1; omega
/-- Uniqueness of the tail of a binary word: if `w` has tails $01^{u_1}$ and $01^{u_2}$, then
$u_1 = u_2$. -/
lemma eq_of_hasTail {u₁ u₂ : ℕ} {w : List Bool} (h₁ : HasTail u₁ w) (h₂ : HasTail u₂ w) :
    u₁ = u₂ := by
  have h_le : ∀ {a b : ℕ}, HasTail a w → HasTail b w → a ≤ b → a = b := by
    intro a b ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hab
    rcases List.append_eq_append_iff.mp (hp₁.trans hp₂.symm) with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
    · have hlen := congrArg List.length hc
      simp only [List.length_append, length_tailWord] at hlen; omega
    · rw [tailWord, List.cons_eq_append_iff] at hc
      rcases hc with ⟨rfl, htail⟩ | ⟨a', rfl, hrep⟩
      · have hlen := congrArg List.length htail
        simp only [length_tailWord, List.length_cons, List.length_replicate] at hlen; omega
      · have hmem : false ∈ List.replicate b true := by rw [hrep]; simp [tailWord]
        exact False.elim (Bool.false_ne_true (List.eq_of_mem_replicate hmem))
  exact (le_total u₁ u₂).elim (h_le h₁ h₂) fun h => (h_le h₂ h₁ h).symm
/-- A binary word `w` has a tail iff it contains at least one `0` (`false ∈ w`). -/
lemma exists_hasTail_iff {w : List Bool} : (∃ u, HasTail u w) ↔ false ∈ w := by
  refine ⟨fun ⟨u, p, hp⟩ => by subst hp; simp [tailWord], ?_⟩
  induction w with
  | nil => simp
  | cons b w ih =>
    intro hmem; by_cases hfw : false ∈ w
    · rcases ih hfw with ⟨u, hu⟩; exact ⟨u, hu.trans (List.suffix_cons b w)⟩
    · rcases List.mem_cons.mp hmem with rfl | hfw'
      · have hw : w = List.replicate w.length true := List.eq_replicate_iff.mpr
          ⟨rfl, fun x hx => Bool.eq_true_of_ne_false fun h => hfw (h ▸ hx)⟩
        exact ⟨w.length, [], by simp [tailWord, ← hw]⟩
      · exact False.elim (hfw hfw')
/-- The only binary words with no tail have the form $11\cdots 1$ (`List.replicate`). -/
lemma not_exists_hasTail_iff {w : List Bool} :
    (¬ ∃ u, HasTail u w) ↔ w = List.replicate w.length true := by
  rw [exists_hasTail_iff, List.eq_replicate_iff]; simp only [true_and]
  exact ⟨fun h x hx => Bool.eq_true_of_ne_false fun h0 => h (h0 ▸ hx),
    fun h hmem => Bool.false_ne_true (h false hmem)⟩
lemma exists_hasTail_of_weight_lt {w : List Bool} (h : weight w < w.length) : ∃ u, HasTail u w := by
  rw [exists_hasTail_iff, ← List.count_pos_iff]; have := count_false_add_weight w; omega
lemma weight_lt_length_of_hasTail {u : ℕ} {w : List Bool} (h : HasTail u w) :
    weight w < w.length := by
  have : 0 < w.count false := List.count_pos_iff.mpr (exists_hasTail_iff.mp ⟨u, h⟩)
  have := count_false_add_weight w; omega
lemma hasTail_le_iff_replicate_true_suffix {w : List Bool} (h : weight w < w.length) (a : ℕ) :
    (∃ b ≥ a, HasTail b w) ↔ List.replicate a true <:+ w := by
  constructor
  · rintro ⟨b, hab, p, rfl⟩; refine ⟨p ++ false :: List.replicate (b - a) true, ?_⟩
    have hrep : List.replicate (b - a) true ++ List.replicate a true = List.replicate b true := by
      rw [← List.replicate_add, Nat.sub_add_cancel hab]
    simp [tailWord, List.append_assoc, hrep]
  · rintro ⟨p, hp⟩; rcases exists_hasTail_of_weight_lt h with ⟨b, hb⟩
    refine ⟨b, ?_, hb⟩; by_contra hlt; rcases hb with ⟨q, hq⟩
    rcases List.append_eq_append_iff.mp (hq.trans hp.symm) with ⟨c, _, hc⟩ | ⟨c, _, hc⟩
    · rcases c with _ | ⟨x, xs⟩
      · have hmem : false ∈ List.replicate a true := by
          rw [← List.nil_append (List.replicate a true), ← hc]; simp [tailWord]
        exact Bool.false_ne_true (List.eq_of_mem_replicate hmem)
      · have hlen := congrArg List.length hc
        simp only [List.length_append, List.length_cons, List.length_replicate,
          length_tailWord] at hlen; omega
    · have hmem : false ∈ List.replicate a true := by rw [hc]; simp [tailWord]
      exact Bool.false_ne_true (List.eq_of_mem_replicate hmem)

/-! ## Increasing and Decreasing Tail-Partitioned Lists -/

/-- A list `L` is *increasing tail partitioned* if shorter tails appear before longer tails. -/
def IsIncreasingTailPartitioned (L : List (List Bool)) : Prop :=
  ∀ (i j u₁ u₂ : ℕ) (hi : i < L.length) (hj : j < L.length),
    HasTail u₁ L[i] → HasTail u₂ L[j] → u₁ < u₂ → i < j
/-- A list `L` is *decreasing tail partitioned* if longer tails appear before shorter tails. -/
def IsDecreasingTailPartitioned (L : List (List Bool)) : Prop :=
  ∀ (i j u₁ u₂ : ℕ) (hi : i < L.length) (hj : j < L.length),
    HasTail u₁ L[i] → HasTail u₂ L[j] → u₂ < u₁ → i < j
lemma IsIncreasingTailPartitioned.lt_of_hasTail_succ {L : List (List Bool)}
    (h : IsIncreasingTailPartitioned L) {i j u : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hi_u : HasTail u L[i]) (hj_u : HasTail (u + 1) L[j]) : i < j :=
  h i j u (u + 1) hi hj hi_u hj_u (Nat.lt_succ_self u)
lemma IsDecreasingTailPartitioned.lt_of_hasTail_succ {L : List (List Bool)}
    (h : IsDecreasingTailPartitioned L) {i j u : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hi_u : HasTail (u + 1) L[i]) (hj_u : HasTail u L[j]) : i < j :=
  h i j (u + 1) u hi hj hi_u hj_u (Nat.lt_succ_self u)
/-- Equivalence between `IsIncreasingTailPartitioned` and the adjacent-tail-length condition. -/
lemma isIncreasingTailPartitioned_iff_forall_succ {L : List (List Bool)}
    (h_inter : ∀ (i j u₁ u₂ : ℕ) (hi : i < L.length) (hj : j < L.length),
      HasTail u₁ L[i] → HasTail u₂ L[j] → u₁ < u₂ →
      ∃ k : ℕ, ∃ hk : k < L.length, HasTail (u₁ + 1) L[k]) :
    IsIncreasingTailPartitioned L ↔ ∀ (i j u : ℕ) (hi : i < L.length) (hj : j < L.length),
      HasTail u L[i] → HasTail (u + 1) L[j] → i < j := by
  refine ⟨fun h i j u hi hj hi_u hj_u => h.lt_of_hasTail_succ hi hj hi_u hj_u,
    fun h i j u₁ u₂ hi hj hu₁ hu₂ hlt => ?_⟩
  induction hd : u₂ - u₁ generalizing i u₁ with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le (by omega : u₁ + 1 ≤ u₂) with rfl | hlt'
    · exact h i j u₁ hi hj hu₁ hu₂
    · rcases h_inter i j u₁ u₂ hi hj hu₁ hu₂ hlt with ⟨k, hk, hk_u⟩
      exact Nat.lt_trans (h i k u₁ hi hk hu₁ hk_u) (ih k (u₁ + 1) hk hk_u hlt' (by omega))
/-- In an increasing or decreasing tail-partitioned list where every word has a tail, words with
the same tail appear consecutively. -/
lemma hasTail_contiguous_of_tailPartitioned {L : List (List Bool)}
    (h : IsIncreasingTailPartitioned L ∨ IsDecreasingTailPartitioned L)
    (h_has : ∀ w ∈ L, ∃ v, HasTail v w)
    (u i j k : ℕ) (hi : i < L.length) (hj : j < L.length) (hk : k < L.length)
    (hij : i ≤ j) (hjk : j ≤ k) (hu_i : HasTail u L[i]) (hu_k : HasTail u L[k]) :
    HasTail u L[j] := by
  rcases h_has L[j] (List.getElem_mem hj) with ⟨v, hv_j⟩
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · exact h.elim (fun hinc => False.elim (Nat.not_lt.mpr hij (hinc j i v u hj hi hv_j hu_i hlt)))
      (fun hdec => False.elim (Nat.not_lt.mpr hjk (hdec k j u v hk hj hu_k hv_j hlt)))
  · exact hv_j
  · exact h.elim (fun hinc => False.elim (Nat.not_lt.mpr hjk (hinc k j u v hk hj hu_k hv_j hgt)))
      (fun hdec => False.elim (Nat.not_lt.mpr hij (hdec j i v u hj hi hv_j hu_i hgt)))
lemma IsIncreasingTailPartitioned.append {L₁ L₂ : List (List Bool)}
    (h₁ : IsIncreasingTailPartitioned L₁) (h₂ : IsIncreasingTailPartitioned L₂)
    (h₁₂ : ∀ w₁ ∈ L₁, ∀ w₂ ∈ L₂, ∀ u₁ u₂, HasTail u₁ w₁ → HasTail u₂ w₂ → u₁ < u₂) :
    IsIncreasingTailPartitioned (L₁ ++ L₂) := by
  intro i j u₁ u₂ hi hj hu₁ hu₂ hlt; simp only [List.length_append] at hi hj
  rcases lt_or_ge i L₁.length with hi₁ | hi₂ <;> rcases lt_or_ge j L₁.length with hj₁ | hj₂
  · rw [List.getElem_append_left hi₁] at hu₁; rw [List.getElem_append_left hj₁] at hu₂
    exact h₁ i j u₁ u₂ hi₁ hj₁ hu₁ hu₂ hlt
  · omega
  · rw [List.getElem_append_right hi₂] at hu₁; rw [List.getElem_append_left hj₁] at hu₂
    have := h₁₂ L₁[j] (List.getElem_mem hj₁) L₂[i - L₁.length]
      (List.getElem_mem (by omega)) u₂ u₁ hu₂ hu₁; omega
  · rw [List.getElem_append_right hi₂] at hu₁; rw [List.getElem_append_right hj₂] at hu₂
    have := h₂ (i - L₁.length) (j - L₁.length) u₁ u₂ (by omega) (by omega) hu₁ hu₂ hlt; omega
lemma IsDecreasingTailPartitioned.append {L₁ L₂ : List (List Bool)}
    (h₁ : IsDecreasingTailPartitioned L₁) (h₂ : IsDecreasingTailPartitioned L₂)
    (h₁₂ : ∀ w₁ ∈ L₁, ∀ w₂ ∈ L₂, ∀ u₁ u₂, HasTail u₁ w₁ → HasTail u₂ w₂ → u₂ < u₁) :
    IsDecreasingTailPartitioned (L₁ ++ L₂) := by
  intro i j u₁ u₂ hi hj hu₁ hu₂ hlt; simp only [List.length_append] at hi hj
  rcases lt_or_ge i L₁.length with hi₁ | hi₂ <;> rcases lt_or_ge j L₁.length with hj₁ | hj₂
  · rw [List.getElem_append_left hi₁] at hu₁; rw [List.getElem_append_left hj₁] at hu₂
    exact h₁ i j u₁ u₂ hi₁ hj₁ hu₁ hu₂ hlt
  · omega
  · rw [List.getElem_append_right hi₂] at hu₁; rw [List.getElem_append_left hj₁] at hu₂
    have := h₁₂ L₁[j] (List.getElem_mem hj₁) L₂[i - L₁.length]
      (List.getElem_mem (by omega)) u₂ u₁ hu₂ hu₁; omega
  · rw [List.getElem_append_right hi₂] at hu₁; rw [List.getElem_append_right hj₂] at hu₂
    have := h₂ (i - L₁.length) (j - L₁.length) u₁ u₂ (by omega) (by omega) hu₁ hu₂ hlt; omega

/-! ## Definition 2.1: Recursive Tail-Partitioned Lists and Equations (2)–(3) -/

/-- Extracts the sublist of `L` of words having tail $01^u$ and erases that tail from each word. -/
def eraseTailSublist (u : ℕ) (L : List (List Bool)) : List (List Bool) :=
  (L.filter (fun w => decide (HasTail u w))).map (fun w => w.take (w.length - (u + 1)))
@[simp] lemma eraseTailSublist_nil (u : ℕ) : eraseTailSublist u [] = [] := rfl
lemma eraseTailSublist_cons (u : ℕ) (w : List Bool) (L : List (List Bool)) :
    eraseTailSublist u (w :: L) =
      if HasTail u w then w.take (w.length - (u + 1)) :: eraseTailSublist u L
      else eraseTailSublist u L := by by_cases h : HasTail u w <;> simp [eraseTailSublist, h]
lemma eraseTailSublist_append (u : ℕ) (L₁ L₂ : List (List Bool)) :
    eraseTailSublist u (L₁ ++ L₂) = eraseTailSublist u L₁ ++ eraseTailSublist u L₂ := by
  simp [eraseTailSublist, List.filter_append]
/-- Fuel-bounded auxiliary predicate for **Definition 2.1** (`IsRecursiveTailPartitioned`). -/
def IsRecursiveTailPartitionedAux : ℕ → List (List Bool) → Prop
  | 0, L => L = [] ∨ IsIncreasingTailPartitioned L ∨ IsDecreasingTailPartitioned L
  | N + 1, L =>
    L = [] ∨ ((IsIncreasingTailPartitioned L ∨ IsDecreasingTailPartitioned L) ∧
      ∀ u, IsRecursiveTailPartitionedAux N (eraseTailSublist u L))
/-- Maximum word length in a list of binary words `L`. -/
def maxWordLength (L : List (List Bool)) : ℕ := L.foldr (fun w m => max w.length m) 0
/-- **Definition 2.1**: A list `L` of binary words is *recursive tail partitioned*. -/
def IsRecursiveTailPartitioned (L : List (List Bool)) : Prop :=
  IsRecursiveTailPartitionedAux (maxWordLength L) L
lemma length_le_maxWordLength {w : List Bool} {L : List (List Bool)} (hw : w ∈ L) :
    w.length ≤ maxWordLength L := by
  induction L with
  | nil => simp at hw
  | cons x xs ih =>
    simp only [maxWordLength, List.foldr_cons, le_max_iff]
    exact (List.mem_cons.mp hw).elim (fun h => Or.inl (by simp [h])) (fun h => Or.inr (ih h))
lemma maxWordLength_le_iff {L : List (List Bool)} {n : ℕ} :
    maxWordLength L ≤ n ↔ ∀ w ∈ L, w.length ≤ n := by
  induction L with
  | nil => simp [maxWordLength]
  | cons x xs ih =>
    change max x.length (maxWordLength xs) ≤ n ↔ ∀ w ∈ x :: xs, w.length ≤ n
    rw [max_le_iff, ih]; simp
lemma maxWordLength_eraseTailSublist_le (u : ℕ) (L : List (List Bool)) :
    maxWordLength (eraseTailSublist u L) ≤ maxWordLength L - (u + 1) := by
  rw [maxWordLength_le_iff]; intro w' hw'
  simp only [eraseTailSublist, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw'
  rcases hw' with ⟨w, ⟨hwL, _⟩, rfl⟩
  have := length_le_maxWordLength hwL; simp only [List.length_take]; omega
lemma eraseTailSublist_eq_nil_of_maxWordLength_le {u : ℕ} {L : List (List Bool)}
    (h : maxWordLength L ≤ u) : eraseTailSublist u L = [] := by
  suffices hfilt : L.filter (fun w => decide (HasTail u w)) = [] by simp [eraseTailSublist, hfilt]
  rw [List.filter_eq_nil_iff]; intro w hw htail
  have := length_le_of_hasTail (of_decide_eq_true htail)
  have := length_le_maxWordLength hw; omega
private lemma isRecursiveTailPartitionedAux_succ_iff_of_le :
    ∀ (N : ℕ) {L : List (List Bool)}, maxWordLength L ≤ N →
      (IsRecursiveTailPartitionedAux (N + 1) L ↔ IsRecursiveTailPartitionedAux N L)
  | 0, L, hN => by
    have hnil : ∀ u, eraseTailSublist u L = [] := fun u =>
      eraseTailSublist_eq_nil_of_maxWordLength_le (by omega)
    simp only [IsRecursiveTailPartitionedAux, hnil, true_or, implies_true, and_true]
  | N + 1, L, hN => by
    simp only [IsRecursiveTailPartitionedAux]
    refine or_congr_right (and_congr_right fun _ => forall_congr' fun u => ?_)
    have := maxWordLength_eraseTailSublist_le u L
    exact isRecursiveTailPartitionedAux_succ_iff_of_le N (by omega)
lemma isRecursiveTailPartitionedAux_iff_of_le {N : ℕ} {L : List (List Bool)}
    (hN : maxWordLength L ≤ N) :
    IsRecursiveTailPartitionedAux N L ↔ IsRecursiveTailPartitioned L := by
  unfold IsRecursiveTailPartitioned; induction hd : N - maxWordLength L generalizing N with
  | zero =>
    have h_eq : N = maxWordLength L := by omega
    subst h_eq; rfl
  | succ d ih =>
    have hN' : N = (N - 1) + 1 := by omega
    rw [hN', isRecursiveTailPartitionedAux_succ_iff_of_le (N - 1) (by omega)]
    exact ih (by omega) (by omega)
/-- Fuel invariance of `IsRecursiveTailPartitionedAux` above `maxWordLength L`. -/
lemma isRecursiveTailPartitionedAux_eq_of_le {N₁ N₂ : ℕ} {L : List (List Bool)}
    (h₁ : maxWordLength L ≤ N₁) (h₂ : maxWordLength L ≤ N₂) :
    IsRecursiveTailPartitionedAux N₁ L ↔ IsRecursiveTailPartitionedAux N₂ L :=
  (isRecursiveTailPartitionedAux_iff_of_le h₁).trans
    (isRecursiveTailPartitionedAux_iff_of_le h₂).symm
/-- **Definition 2.1 (Fixed-Point Characterization)** of `IsRecursiveTailPartitioned`. -/
theorem isRecursiveTailPartitioned_iff (L : List (List Bool)) :
    IsRecursiveTailPartitioned L ↔
      L = [] ∨ ((IsIncreasingTailPartitioned L ∨ IsDecreasingTailPartitioned L) ∧
        ∀ u, IsRecursiveTailPartitioned (eraseTailSublist u L)) := by
  rw [← isRecursiveTailPartitionedAux_iff_of_le (N := maxWordLength L + 1) (by omega)]
  simp only [IsRecursiveTailPartitionedAux]
  refine or_congr_right (and_congr_right fun _ => forall_congr' fun u => ?_)
  have := maxWordLength_eraseTailSublist_le u L
  exact isRecursiveTailPartitionedAux_iff_of_le (by omega)
@[simp] lemma isRecursiveTailPartitioned_nil : IsRecursiveTailPartitioned [] :=
  (isRecursiveTailPartitioned_iff []).mpr (Or.inl rfl)
/-- **Equation (2) (`\label{tp1}`)**: Block concatenation with increasing tail lengths. -/
def increasingTailBlockConcat (u : ℕ) (blocks : List (List (List Bool))) : List (List Bool) :=
  (blocks.zipIdx).flatMap (fun ⟨B, i⟩ => B.map (· ++ tailWord (u + i)))
/-- **Equation (3) (`\label{tp2}`)**: Block concatenation with decreasing tail lengths. -/
def decreasingTailBlockConcat (u : ℕ) (blocks : List (List (List Bool))) : List (List Bool) :=
  (blocks.zipIdx).flatMap (fun ⟨B, i⟩ => B.map (· ++ tailWord (u + (blocks.length - 1 - i))))
private lemma zipIdx_succ_eq_map {α : Type*} (l : List α) (k : ℕ) :
    l.zipIdx (k + 1) = (l.zipIdx k).map (fun ⟨x, i⟩ => (x, i + 1)) := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp [List.zipIdx_cons, ih (k + 1)]
lemma increasingTailBlockConcat_cons (u : ℕ) (B : List (List Bool))
    (blocks : List (List (List Bool))) :
    increasingTailBlockConcat u (B :: blocks) =
      B.map (· ++ tailWord u) ++ increasingTailBlockConcat (u + 1) blocks := by
  simp only [increasingTailBlockConcat, List.zipIdx_cons, Nat.zero_add, List.flatMap_cons,
    Nat.add_zero, zipIdx_succ_eq_map blocks 0, List.flatMap_map]
  congr 1; refine List.flatMap_congr fun ⟨B', i⟩ => ?_; simp [Nat.add_right_comm, Nat.add_assoc]
lemma decreasingTailBlockConcat_cons (u : ℕ) (B : List (List Bool))
    (blocks : List (List (List Bool))) :
    decreasingTailBlockConcat u (B :: blocks) =
      B.map (· ++ tailWord (u + blocks.length)) ++ decreasingTailBlockConcat u blocks := by
  simp only [decreasingTailBlockConcat, List.zipIdx_cons, Nat.zero_add, List.length_cons,
    Nat.add_sub_cancel, Nat.sub_zero, List.flatMap_cons, zipIdx_succ_eq_map blocks 0,
    List.flatMap_map]
  congr 1; refine List.flatMap_congr fun ⟨B', i⟩ => ?_
  have hsub : blocks.length - (i + 1) = blocks.length - 1 - i := by omega
  simp [hsub]
private lemma hasTail_of_mem_map_append_tailWord {B : List (List Bool)} {u v : ℕ}
    {w : List Bool} (hw : w ∈ B.map (· ++ tailWord u)) (hv : HasTail v w) : v = u := by
  rcases List.mem_map.mp hw with ⟨x, _, rfl⟩; exact eq_of_hasTail hv (hasTail_append_tailWord x u)
private lemma eraseTailSublist_map_append_tailWord (B : List (List Bool)) (u v : ℕ) :
    eraseTailSublist v (B.map (· ++ tailWord u)) = if v = u then B else [] := by
  induction B with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, eraseTailSublist_cons]; split_ifs with h1 hvu hvu
    · subst hvu; simp [ih]
    · exact False.elim (hvu (eq_of_hasTail h1 (hasTail_append_tailWord x u)))
    · subst hvu; exact False.elim (h1 (hasTail_append_tailWord x v))
    · simpa [hvu] using ih
private lemma le_of_mem_increasingTailBlockConcat {u v : ℕ} {blocks : List (List (List Bool))}
    {w : List Bool} (hw : w ∈ increasingTailBlockConcat u blocks) (hv : HasTail v w) : u ≤ v := by
  induction blocks generalizing u with
  | nil => simp [increasingTailBlockConcat] at hw
  | cons B blocks ih =>
    rcases List.mem_append.mp (increasingTailBlockConcat_cons u B blocks ▸ hw) with hw1 | hw2
    · have := hasTail_of_mem_map_append_tailWord hw1 hv; omega
    · have := ih hw2; omega
private lemma lt_of_mem_decreasingTailBlockConcat {u v : ℕ} {blocks : List (List (List Bool))}
    {w : List Bool} (hw : w ∈ decreasingTailBlockConcat u blocks) (hv : HasTail v w) :
    v < u + blocks.length := by
  induction blocks generalizing u with
  | nil => simp [decreasingTailBlockConcat] at hw
  | cons B blocks ih =>
    simp only [List.length_cons]
    rcases List.mem_append.mp (decreasingTailBlockConcat_cons u B blocks ▸ hw) with hw1 | hw2
    · have := hasTail_of_mem_map_append_tailWord hw1 hv; omega
    · have := ih hw2; omega

/-- **Equation (2)**: If every block `B ∈ blocks` is recursive tail partitioned, then
`increasingTailBlockConcat u blocks` is recursive tail partitioned. -/
theorem isRecursiveTailPartitioned_increasingTailBlockConcat (u : ℕ)
    (blocks : List (List (List Bool))) (hblocks : ∀ B ∈ blocks, IsRecursiveTailPartitioned B) :
    IsRecursiveTailPartitioned (increasingTailBlockConcat u blocks) := by
  rw [isRecursiveTailPartitioned_iff]; refine Or.inr ⟨Or.inl ?_, fun v => ?_⟩
  · induction blocks generalizing u with
    | nil => intro i _ _ _ hi; simp [increasingTailBlockConcat] at hi
    | cons B blocks ih =>
      rw [increasingTailBlockConcat_cons]
      refine IsIncreasingTailPartitioned.append (fun i j u₁ u₂ hi hj hu₁ hu₂ hlt => by
          have := hasTail_of_mem_map_append_tailWord (List.getElem_mem hi) hu₁
          have := hasTail_of_mem_map_append_tailWord (List.getElem_mem hj) hu₂; omega)
        (ih (u + 1) (fun B' hB' => hblocks B' (List.mem_cons_of_mem B hB')))
        fun w₁ hw₁ w₂ hw₂ u₁ u₂ hu₁ hu₂ => ?_
      have := hasTail_of_mem_map_append_tailWord hw₁ hu₁
      have := le_of_mem_increasingTailBlockConcat hw₂ hu₂; omega
  · induction blocks generalizing u with
    | nil => exact isRecursiveTailPartitioned_nil
    | cons B blocks ih =>
      rw [increasingTailBlockConcat_cons, eraseTailSublist_append,
        eraseTailSublist_map_append_tailWord]; split_ifs with hvu
      · subst hvu
        have hnil : eraseTailSublist v (increasingTailBlockConcat (v + 1) blocks) = [] := by
          suffices hfilt : (increasingTailBlockConcat (v + 1) blocks).filter
              (fun w => decide (HasTail v w)) = [] by simp [eraseTailSublist, hfilt]
          rw [List.filter_eq_nil_iff]; intro w hw hv
          have := le_of_mem_increasingTailBlockConcat hw (of_decide_eq_true hv); omega
        rw [hnil, List.append_nil]; exact hblocks B List.mem_cons_self
      · rw [List.nil_append]; exact ih (u + 1) fun B' hB' => hblocks B' (List.mem_cons_of_mem B hB')

/-- **Equation (3)**: If every block `B ∈ blocks` is recursive tail partitioned, then
`decreasingTailBlockConcat u blocks` is recursive tail partitioned. -/
theorem isRecursiveTailPartitioned_decreasingTailBlockConcat (u : ℕ)
    (blocks : List (List (List Bool))) (hblocks : ∀ B ∈ blocks, IsRecursiveTailPartitioned B) :
    IsRecursiveTailPartitioned (decreasingTailBlockConcat u blocks) := by
  rw [isRecursiveTailPartitioned_iff]; refine Or.inr ⟨Or.inr ?_, fun v => ?_⟩
  · induction blocks generalizing u with
    | nil => intro i _ _ _ hi; simp [decreasingTailBlockConcat] at hi
    | cons B blocks ih =>
      rw [decreasingTailBlockConcat_cons]
      refine IsDecreasingTailPartitioned.append (fun i j u₁ u₂ hi hj hu₁ hu₂ hlt => by
          have := hasTail_of_mem_map_append_tailWord (List.getElem_mem hi) hu₁
          have := hasTail_of_mem_map_append_tailWord (List.getElem_mem hj) hu₂; omega)
        (ih u (fun B' hB' => hblocks B' (List.mem_cons_of_mem B hB')))
        fun w₁ hw₁ w₂ hw₂ u₁ u₂ hu₁ hu₂ => ?_
      have := hasTail_of_mem_map_append_tailWord hw₁ hu₁
      have := lt_of_mem_decreasingTailBlockConcat hw₂ hu₂; omega
  · induction blocks generalizing u with
    | nil => exact isRecursiveTailPartitioned_nil
    | cons B blocks ih =>
      rw [decreasingTailBlockConcat_cons, eraseTailSublist_append,
        eraseTailSublist_map_append_tailWord]; split_ifs with hvu
      · subst hvu
        have hnil : eraseTailSublist (u + blocks.length)
            (decreasingTailBlockConcat u blocks) = [] := by
          suffices hfilt : (decreasingTailBlockConcat u blocks).filter
              (fun w => decide (HasTail (u + blocks.length) w)) = [] by
            simp [eraseTailSublist, hfilt]
          rw [List.filter_eq_nil_iff]; intro w hw hv
          have := lt_of_mem_decreasingTailBlockConcat hw (of_decide_eq_true hv); omega
        rw [hnil, List.append_nil]; exact hblocks B List.mem_cons_self
      · rw [List.nil_append]; exact ih u fun B' hB' => hblocks B' (List.mem_cons_of_mem B hB')

/-! ## Every Recursive Tail-Partitioned List is Suffix Partitioned -/

private lemma filter_getElem_of_pos {α : Type*} (p : α → Bool) {L : List α} {idx : ℕ}
    (hidx : idx < L.length) (hp : p L[idx] = true) :
    ∃ hlt : ((L.take idx).filter p).length < (L.filter p).length,
      (L.filter p)[((L.take idx).filter p).length]'hlt = L[idx] := by
  have hsplit : L = L.take idx ++ L[idx] :: L.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have hfilt : L.filter p = (L.take idx).filter p ++ L[idx] :: (L.drop (idx + 1)).filter p := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_cons_of_pos hp]
  have hlt : ((L.take idx).filter p).length < (L.filter p).length := by
    rw [hfilt, List.length_append, List.length_cons]; omega
  refine ⟨hlt, ?_⟩
  have hget : (L.filter p)[((L.take idx).filter p).length]? = some L[idx] := by
    rw [hfilt, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  rwa [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
private lemma getElem_eraseTailSublist_of_hasTail {u : ℕ} {L : List (List Bool)} {idx : ℕ}
    (hidx : idx < L.length) (hu : HasTail u L[idx]) :
    let p := fun w => decide (HasTail u w)
    ∃ hlt : ((L.take idx).filter p).length < (eraseTailSublist u L).length,
      (eraseTailSublist u L)[((L.take idx).filter p).length]'hlt =
        L[idx].take (L[idx].length - (u + 1)) := by
  intro p; rcases filter_getElem_of_pos p hidx (decide_eq_true hu) with ⟨hlt0, hget⟩
  refine ⟨by simpa [eraseTailSublist] using hlt0, ?_⟩
  simp only [eraseTailSublist, List.getElem_map]
  exact congrArg (fun w : List Bool => w.take (w.length - (u + 1))) hget
private lemma length_filter_take_mono {α : Type*} (p : α → Bool) (L : List α) {i j : ℕ}
    (hij : i ≤ j) : ((L.take i).filter p).length ≤ ((L.take j).filter p).length := by
  have h1 : (L.take j).take i ++ (L.take j).drop i = L.take j := List.take_append_drop i _
  have h2 : (L.take j).take i = L.take i := by rw [List.take_take, Nat.min_eq_left hij]
  have h3 := congrArg (fun l => (l.filter p).length) h1
  rw [h2, List.filter_append, List.length_append] at h3; omega
private lemma length_and_weight_of_mem_eraseTailSublist {L : List (List Bool)} {n k u : ℕ}
    (hL : ∀ w ∈ L, w.length = n ∧ weight w = k) {w' : List Bool}
    (hw' : w' ∈ eraseTailSublist u L) : w'.length = n - (u + 1) ∧ weight w' = k - u := by
  simp only [eraseTailSublist, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw'
  rcases hw' with ⟨w, ⟨hwL, hwu⟩, rfl⟩; rcases hL w hwL with ⟨hw_len, hw_wt⟩
  exact ⟨by simp [hw_len], by rw [(weight_take_of_hasTail hwu).1, hw_wt]⟩

/-- Every recursive tail-partitioned list of binary words of fixed length `n` and fixed weight `k`
is suffix partitioned (`abstract_tail_partitioned.tex`, line 149). -/
theorem IsRecursiveTailPartitioned.isSuffixPartitioned {L : List (List Bool)} {n k : ℕ}
    (hL : ∀ w ∈ L, w.length = n ∧ weight w = k) (hrt : IsRecursiveTailPartitioned L) :
    IsSuffixPartitioned L := by
  induction n using Nat.strongRecOn generalizing L k with
  | ind n ih =>
    intro s i j m hi hj hm hij hjm hsi hsm
    rcases (isRecursiveTailPartitioned_iff L).mp hrt with rfl | ⟨hpart, hrec⟩
    · simp at hi
    · rcases lt_or_ge k n with hkn | hkn
      · have h_has : ∀ w ∈ L, ∃ v, HasTail v w := fun w hw =>
          exists_hasTail_of_weight_lt (by rw [(hL w hw).1, (hL w hw).2]; exact hkn)
        by_cases hfs : false ∈ s
        · rcases exists_hasTail_iff.mpr hfs with ⟨u, hus⟩
          have hs_eq : s.take (s.length - (u + 1)) ++ tailWord u = s :=
            take_append_tailWord_of_hasTail hus
          set s' := s.take (s.length - (u + 1))
          have hui : HasTail u L[i] := hus.trans hsi; have hum : HasTail u L[m] := hus.trans hsm
          have huj : HasTail u L[j] :=
            hasTail_contiguous_of_tailPartitioned hpart h_has u i j m hi hj hm hij hjm hui hum
          have hu_le : u + 1 ≤ n := (hL L[i] (List.getElem_mem hi)).1 ▸ length_le_of_hasTail hui
          have hSuff' := ih (n - (u + 1)) (by omega)
            (fun _ => length_and_weight_of_mem_eraseTailSublist hL) (hrec u)
          let p : List Bool → Bool := fun w => decide (HasTail u w)
          rcases getElem_eraseTailSublist_of_hasTail hi hui with ⟨hi'_lt, hpi⟩
          rcases getElem_eraseTailSublist_of_hasTail hj huj with ⟨hj'_lt, hpj⟩
          rcases getElem_eraseTailSublist_of_hasTail hm hum with ⟨hm'_lt, hpm⟩
          have hs'_i : s' <:+ (eraseTailSublist u L)[((L.take i).filter p).length] := by
            rw [hpi]; rcases hsi with ⟨q, hq⟩; rw [← hs_eq, ← List.append_assoc] at hq
            exact ⟨q,
              List.append_inj_left' (hq.trans (take_append_tailWord_of_hasTail hui).symm) rfl⟩
          have hs'_m : s' <:+ (eraseTailSublist u L)[((L.take m).filter p).length] := by
            rw [hpm]; rcases hsm with ⟨q, hq⟩; rw [← hs_eq, ← List.append_assoc] at hq
            exact ⟨q,
              List.append_inj_left' (hq.trans (take_append_tailWord_of_hasTail hum).symm) rfl⟩
          have hs'_j := hSuff' s' ((L.take i).filter p).length ((L.take j).filter p).length
            ((L.take m).filter p).length hi'_lt hj'_lt hm'_lt
            (length_filter_take_mono p L hij) (length_filter_take_mono p L hjm) hs'_i hs'_m
          rw [hpj] at hs'_j; rcases hs'_j with ⟨q, hq⟩; refine ⟨q, ?_⟩
          rw [← hs_eq, ← List.append_assoc, hq, take_append_tailWord_of_hasTail huj]
        · have hs_rep : s = List.replicate s.length true := List.eq_replicate_iff.mpr
            ⟨rfl, fun x hx => Bool.eq_true_of_ne_false fun h => hfs (h ▸ hx)⟩
          rw [hs_rep] at hsi hsm ⊢
          have hwt_lt (idx) (h : idx < L.length) : weight L[idx] < L[idx].length := by
            rw [(hL L[idx] (List.getElem_mem h)).1, (hL L[idx] (List.getElem_mem h)).2]; exact hkn
          rcases (hasTail_le_iff_replicate_true_suffix (hwt_lt i hi) s.length).mpr hsi with
            ⟨ui, hui_ge, hui⟩
          rcases (hasTail_le_iff_replicate_true_suffix (hwt_lt m hm) s.length).mpr hsm with
            ⟨um, hum_ge, hum⟩
          rcases h_has L[j] (List.getElem_mem hj) with ⟨uj, huj⟩
          refine (hasTail_le_iff_replicate_true_suffix (hwt_lt j hj) s.length).mp ⟨uj, ?_, huj⟩
          rcases hpart with hinc | hdec <;> by_contra hlt
          · exact Nat.not_lt.mpr hij (hinc j i uj ui hj hi huj hui (by omega))
          · exact Nat.not_lt.mpr hjm (hdec m j um uj hm hj hum huj (by omega))
      · have hrep : ∀ w ∈ L, w = List.replicate n true := fun w hw => by
          rcases hL w hw with ⟨hlen, hwt⟩; have := count_false_add_weight w
          have hnf : false ∉ w := List.count_eq_zero.mp (by omega)
          rwa [← hlen, ← not_exists_hasTail_iff, exists_hasTail_iff]
        rw [hrep L[j] (List.getElem_mem hj), ← hrep L[i] (List.getElem_mem hi)]; exact hsi

/-! ## Theorem 2.2: Homogeneous Suffix-Partitioned Gray Codes are Recursive Tail Partitioned -/

private lemma getElem?_of_replicate_true_suffix {w : List Bool} {a r : ℕ}
    (h : List.replicate a true <:+ w) (hr1 : w.length - a ≤ r) (hr2 : r < w.length) :
    w[r]? = some true := by
  rcases h with ⟨p, rfl⟩; simp only [List.length_append, List.length_replicate] at hr1 hr2
  rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
  split_ifs with hlt
  · rfl
  · omega
private lemma getElem?_false_of_hasTail {w : List Bool} {b : ℕ} (h : HasTail b w) :
    w[w.length - (b + 1)]? = some false := by
  rcases h with ⟨p, rfl⟩; have hlen : (p ++ tailWord b).length - (b + 1) = p.length := by simp
  rw [hlen, tailWord, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
private lemma tail_le_succ_of_homogeneousTransposition {u v : List Bool} {a b : ℕ}
    (h : HomogeneousTransposition u v) (ha : HasTail a u) (hb : HasTail b v) : a ≤ b + 1 := by
  by_contra hlt; have hba : b + 2 ≤ a := by omega
  have ha_len : a + 1 ≤ u.length := length_le_of_hasTail ha
  have huv_len : u.length = v.length := h.length_eq
  have hrep_u : List.replicate a true <:+ u :=
    (List.suffix_cons false (List.replicate a true)).trans ha
  set p₁ := u.length - (b + 2); set p₂ := u.length - (b + 1)
  have hu_true : ∀ r, p₁ ≤ r → r < u.length → u[r]? = some true := fun r hr1 hr2 =>
    getElem?_of_replicate_true_suffix hrep_u (by omega) hr2
  have hv_p₂ : v[p₂]? = some false := by simpa [← huv_len] using getElem?_false_of_hasTail hb
  rcases h with ⟨i, j, hm, rfl⟩
  have hi_eq : i = p₂ := by
    by_contra hne; by_cases hjp : p₂ = j
    · subst hjp; rw [getElem?_swapBits_second hm] at hv_p₂; cases hv_p₂
    · rw [getElem?_swapBits_of_ne (Ne.symm hne) hjp,
        hu_true p₂ (by omega) (by omega)] at hv_p₂; cases hv_p₂
  have hj_lt : j < p₁ := by
    by_contra hge; have htrue := hu_true j (by omega) hm.2.1; rw [hm.2.2.2.1] at htrue; cases htrue
  have hmid := hm.2.2.2.2 p₁ (by omega) (by omega)
  rw [hu_true p₁ le_rfl (by omega)] at hmid; cases hmid

/-- A homogeneous transposition between binary words `u` and `v` changes the tail length by at
most $1$. -/
lemma abs_tail_diff_le_one_of_homogeneousTransposition {u v : List Bool} {a b : ℕ}
    (h : HomogeneousTransposition u v) (ha : HasTail a u) (hb : HasTail b v) :
    a ≤ b + 1 ∧ b ≤ a + 1 :=
  ⟨tail_le_succ_of_homogeneousTransposition h ha hb,
    tail_le_succ_of_homogeneousTransposition h.symm hb ha⟩
private lemma exists_left_eq_of_isChain_step {t : List ℕ}
    (h_step : t.IsChain (fun a b => a ≤ b + 1 ∧ b ≤ a + 1)) {i j v : ℕ}
    (hi : i < t.length) (hj : j < t.length) (hij : i ≤ j) (h1 : t[i] ≤ v) (h2 : v ≤ t[j]) :
    ∃ i', ∃ hi' : i' < t.length, i ≤ i' ∧ i' ≤ j ∧ t[i'] = v := by
  induction hd : j - i generalizing j with
  | zero =>
    have h_eq : j = i := by omega
    subst h_eq; exact ⟨j, hj, le_rfl, le_rfl, by omega⟩
  | succ d ih =>
    rcases eq_or_lt_of_le h2 with rfl | hv_lt
    · exact ⟨j, hj, hij, le_rfl, rfl⟩
    · have hj1_lt : j - 1 < t.length := by omega
      have hj1_succ : (j - 1) + 1 = j := by omega
      have hstep : t[j] ≤ t[j - 1] + 1 := by
        simpa [hj1_succ] using
          (List.isChain_iff_getElem.mp h_step (j - 1) (by omega : (j - 1) + 1 < t.length)).2
      rcases ih hj1_lt (by omega) (by omega) (by omega) with ⟨i', hi', hle1, hle2, heq⟩
      exact ⟨i', hi', hle1, by omega, heq⟩
private lemma exists_right_eq_of_isChain_step {t : List ℕ}
    (h_step : t.IsChain (fun a b => a ≤ b + 1 ∧ b ≤ a + 1)) {j k v : ℕ}
    (hj : j < t.length) (hk : k < t.length) (hjk : j ≤ k) (h1 : t[k] ≤ v) (h2 : v ≤ t[j]) :
    ∃ k', ∃ hk' : k' < t.length, j ≤ k' ∧ k' ≤ k ∧ t[k'] = v := by
  induction hd : k - j generalizing j with
  | zero =>
    have h_eq : j = k := by omega
    subst h_eq; exact ⟨j, hk, le_rfl, le_rfl, by omega⟩
  | succ d ih =>
    rcases eq_or_lt_of_le h2 with rfl | hv_lt
    · exact ⟨j, hj, le_rfl, hjk, rfl⟩
    · have hj1 : j + 1 ≤ k := by omega
      have hj1_lt : j + 1 < t.length := Nat.lt_of_le_of_lt hj1 hk
      have hstep := (List.isChain_iff_getElem.mp h_step j hj1_lt).1
      rcases ih hj1_lt hj1 (by omega : v ≤ t[j + 1]) (by omega) with ⟨k', hk', hle1, hle2, heq⟩
      exact ⟨k', hk', by omega, hle2, heq⟩
private lemma monotone_or_antitone_of_step_min_eq {t : List ℕ}
    (h_step : t.IsChain (fun a b => a ≤ b + 1 ∧ b ≤ a + 1))
    (h_min : ∀ i j k (hi : i < t.length) (hj : j < t.length) (hk : k < t.length),
      i ≤ j → j ≤ k → min t[i] t[k] ≤ t[j])
    (h_eq : ∀ i j k (hi : i < t.length) (hj : j < t.length) (hk : k < t.length),
      i ≤ j → j ≤ k → t[i] = t[k] → t[j] = t[i]) :
    (∀ i j (hi : i < t.length) (hj : j < t.length), i ≤ j → t[i] ≤ t[j]) ∨
      (∀ i j (hi : i < t.length) (hj : j < t.length), i ≤ j → t[j] ≤ t[i]) := by
  have h_max : ∀ i j k (hi : i < t.length) (hj : j < t.length) (hk : k < t.length),
      i ≤ j → j ≤ k → t[j] ≤ max t[i] t[k] := by
    intro i j k hi hj hk hij hjk; by_contra hgt
    rcases exists_left_eq_of_isChain_step h_step hi hj hij (by omega : t[i] ≤ t[j] - 1)
      (by omega) with ⟨i', hi', _, hi'j, hi'_eq⟩
    rcases exists_right_eq_of_isChain_step h_step hj hk hjk (by omega : t[k] ≤ t[j] - 1)
      (by omega) with ⟨k', hk', hjk', _, hk'_eq⟩
    have := h_eq i' j k' hi' hj hk' hi'j hjk' (hi'_eq.trans hk'_eq.symm); omega
  by_cases h_inc : ∀ i (hi : i + 1 < t.length), t[i] ≤ t[i + 1]
  · refine Or.inl (fun i j hi hj hij => ?_); induction j with
    | zero => cases Nat.eq_zero_of_le_zero hij; exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact Nat.le_trans (ih (Nat.lt_of_succ_lt hj) (by omega)) (h_inc j hj)
  · have h_dec : ∀ k (hk : k + 1 < t.length), t[k + 1] ≤ t[k] := by
      intro k hk; by_contra h_not; simp only [not_forall, not_le] at h_inc h_not
      rcases h_inc with ⟨i, hi, hi_lt⟩
      have hi0 : i < t.length := Nat.lt_of_succ_lt hi
      have hk0 : k < t.length := Nat.lt_of_succ_lt hk
      rcases lt_trichotomy i k with hik | rfl | hki
      · have h1 := min_le_iff.mp (h_min i (i + 1) k hi0 hi hk0 (by omega) (by omega))
        have h2 := min_le_iff.mp (h_min i k (k + 1) hi0 hk0 hk (by omega) (by omega))
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      · omega
      · have h1 := le_max_iff.mp (h_max k (k + 1) i hk0 hk hi0 (by omega) (by omega))
        have h2 := le_max_iff.mp (h_max k i (i + 1) hk0 hi0 hi (by omega) (by omega))
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    refine Or.inr (fun i j hi hj hij => ?_); induction j with
    | zero => cases Nat.eq_zero_of_le_zero hij; exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact Nat.le_trans (h_dec j hj) (ih (Nat.lt_of_succ_lt hj) (by omega))

private lemma filter_prefix_of_contiguous_cons {α : Type*} (p : α → Bool) :
    ∀ (x : α) (xs : List α), p x = true →
      (∀ i j k (hi : i < (x :: xs).length) (hj : j < (x :: xs).length)
        (hk : k < (x :: xs).length), i ≤ j → j ≤ k →
        p (x :: xs)[i] = true → p (x :: xs)[k] = true → p (x :: xs)[j] = true) →
      ∃ B, xs = xs.filter p ++ B
  | x, [], _, _ => ⟨[], rfl⟩
  | x, y :: ys, hpx, hcont => by
    cases hpy : p y with
    | true =>
      rcases filter_prefix_of_contiguous_cons p y ys hpy (fun i j k hi hj hk hij hjk hpi hpk =>
        hcont (i + 1) (j + 1) (k + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_lt_succ hk) (Nat.succ_le_succ hij) (Nat.succ_le_succ hjk) hpi hpk) with ⟨B, hB⟩
      exact ⟨B, by simp [hpy, ← hB]⟩
    | false =>
      have hnil : ys.filter p = [] := List.filter_eq_nil_iff.mpr fun z hz hpz => by
        rcases List.getElem_of_mem hz with ⟨k, hk, rfl⟩
        have hfalse := hcont 0 1 (k + 2) (by simp) (by simp) (by simp; omega)
          (by omega) (by omega) hpx hpz
        simp [hpy] at hfalse
      exact ⟨y :: ys, by simp [hpy, hnil]⟩
private lemma exists_append_filter_append_of_contiguous {α : Type*} (p : α → Bool) :
    ∀ (L : List α),
      (∀ i j k (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
        i ≤ j → j ≤ k → p L[i] = true → p L[k] = true → p L[j] = true) →
      ∃ A B, L = A ++ L.filter p ++ B
  | [], _ => ⟨[], [], rfl⟩
  | x :: xs, hcont => by
    cases hpx : p x with
    | true =>
      rcases filter_prefix_of_contiguous_cons p x xs hpx hcont with ⟨B, hB⟩
      exact ⟨[], B, by simp [hpx, ← hB]⟩
    | false =>
      rcases exists_append_filter_append_of_contiguous p xs (fun i j k hi hj hk hij hjk hpi hpk =>
        hcont (i + 1) (j + 1) (k + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_lt_succ hk) (Nat.succ_le_succ hij) (Nat.succ_le_succ hjk) hpi hpk) with
        ⟨A, B, hAB⟩
      exact ⟨x :: A, B, by simp [hpx, ← hAB]⟩
private lemma IsSuffixPartitioned.of_append_left {L₁ L₂ : List (List Bool)}
    (h : IsSuffixPartitioned (L₁ ++ L₂)) : IsSuffixPartitioned L₁ :=
  fun s i j k hi hj hk hij hjk hsi hsk => by
    have hs := h s i j k (by simp; omega) (by simp; omega) (by simp; omega) hij hjk
      (by rwa [List.getElem_append_left hi]) (by rwa [List.getElem_append_left hk])
    rwa [List.getElem_append_left hj] at hs
private lemma IsSuffixPartitioned.of_append_right {L₁ L₂ : List (List Bool)}
    (h : IsSuffixPartitioned (L₁ ++ L₂)) : IsSuffixPartitioned L₂ :=
  fun s i j k hi hj hk hij hjk hsi hsk => by
    have hget : ∀ idx (hidx : idx < L₂.length),
        (L₁ ++ L₂)[L₁.length + idx]'(by simp [hidx]) = L₂[idx] := fun idx _ => by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    have hs := h s (L₁.length + i) (L₁.length + j) (L₁.length + k) (by simp [hi]) (by simp [hj])
      (by simp [hk]) (by omega) (by omega) (by rwa [hget i hi]) (by rwa [hget k hk])
    rwa [hget j hj] at hs
private lemma IsSuffixPartitioned.of_map_append_suffix {L : List (List Bool)} {t : List Bool}
    (h : IsSuffixPartitioned (L.map (· ++ t))) : IsSuffixPartitioned L :=
  fun s i j k hi hj hk hij hjk hsi hsk => by
    have hiff : ∀ {w : List Bool}, s ++ t <:+ w ++ t ↔ s <:+ w := fun {w} =>
      ⟨fun ⟨q, hq⟩ => ⟨q, List.append_inj_left' (by rwa [← List.append_assoc] at hq) rfl⟩,
        fun ⟨q, hq⟩ => ⟨q, by rw [← hq, List.append_assoc]⟩⟩
    have hs := h (s ++ t) i j k (by simpa using hi) (by simpa using hj) (by simpa using hk)
      hij hjk (by simpa [hiff] using hsi) (by simpa [hiff] using hsk)
    simpa [hiff] using hs
private noncomputable def chosenTail (w : List Bool) : ℕ :=
  @dite _ (∃ v, HasTail v w) (Classical.propDecidable _) (fun h => h.choose) (fun _ => 0)
private lemma hasTail_chosenTail {w : List Bool} (h : ∃ v, HasTail v w) :
    HasTail (chosenTail w) w := by unfold chosenTail; split_ifs; exact h.choose_spec

/-- Any homogeneous, suffix-partitioned list of same-length, same-weight binary words is recursive
tail partitioned (**Theorem 2.2** in chain form). -/
theorem isRecursiveTailPartitioned_of_isChain_of_isSuffixPartitioned
    {L : List (List Bool)} {n k : ℕ} (hL : ∀ w ∈ L, w.length = n ∧ weight w = k)
    (hChain : L.IsChain HomogeneousTransposition) (hSuff : IsSuffixPartitioned L) :
    IsRecursiveTailPartitioned L := by
  induction n using Nat.strongRecOn generalizing L k with
  | ind n ih =>
    rw [isRecursiveTailPartitioned_iff]; refine Or.inr ⟨?_, fun u => ?_⟩
    · rcases lt_or_ge k n with hkn | hkn
      · have h_has : ∀ w ∈ L, ∃ v, HasTail v w := fun w hw =>
          exists_hasTail_of_weight_lt (by rw [(hL w hw).1, (hL w hw).2]; exact hkn)
        let t : List ℕ := L.map chosenTail
        have ht_len : t.length = L.length := List.length_map _
        have ht_spec : ∀ idx (hidx : idx < L.length),
            HasTail (t[idx]'(by simpa [ht_len] using hidx)) L[idx] := fun idx hidx => by
          simp only [t, List.getElem_map]
          exact hasTail_chosenTail (h_has L[idx] (List.getElem_mem hidx))
        have h_step : t.IsChain (fun a b => a ≤ b + 1 ∧ b ≤ a + 1) :=
          List.isChain_iff_getElem.mpr fun i hi => by
            rw [ht_len] at hi
            exact abs_tail_diff_le_one_of_homogeneousTransposition
              (List.isChain_iff_getElem.mp hChain i hi)
              (ht_spec i (Nat.lt_of_succ_lt hi)) (ht_spec (i + 1) hi)
        have h_min : ∀ i j m (hi : i < t.length) (hj : j < t.length) (hm : m < t.length),
            i ≤ j → j ≤ m → min t[i] t[m] ≤ t[j] := by
          intro i j m hi hj hm hij hjm; rw [ht_len] at hi hj hm
          set a := min (t[i]'(by simpa [ht_len] using hi)) (t[m]'(by simpa [ht_len] using hm))
          have h_wt (idx) (h : idx < L.length) : weight L[idx] < L[idx].length := by
            rw [(hL L[idx] (List.getElem_mem h)).1, (hL L[idx] (List.getElem_mem h)).2]; exact hkn
          have hsi := (hasTail_le_iff_replicate_true_suffix (h_wt i hi) a).mp
            ⟨_, Nat.min_le_left _ _, ht_spec i hi⟩
          have hsm := (hasTail_le_iff_replicate_true_suffix (h_wt m hm) a).mp
            ⟨_, Nat.min_le_right _ _, ht_spec m hm⟩
          have hsj := hSuff (List.replicate a true) i j m hi hj hm hij hjm hsi hsm
          rcases (hasTail_le_iff_replicate_true_suffix (h_wt j hj) a).mpr hsj with ⟨b, hab, hbj⟩
          have := eq_of_hasTail hbj (ht_spec j hj); omega
        have h_eq : ∀ i j m (hi : i < t.length) (hj : j < t.length) (hm : m < t.length),
            i ≤ j → j ≤ m → t[i] = t[m] → t[j] = t[i] := by
          intro i j m hi hj hm hij hjm heq; rw [ht_len] at hi hj hm
          have hsj := hSuff (tailWord (t[i]'(by simpa [ht_len] using hi))) i j m hi hj hm hij hjm
            (ht_spec i hi) (heq ▸ ht_spec m hm)
          exact eq_of_hasTail (ht_spec j hj) hsj
        rcases monotone_or_antitone_of_step_min_eq h_step h_min h_eq with hmono | hanti
        · refine Or.inl (fun i j u₁ u₂ hi hj hu₁ hu₂ hlt => ?_); by_contra hge
          have := hmono j i (by simpa [ht_len] using hj) (by simpa [ht_len] using hi) (by omega)
          have := eq_of_hasTail hu₁ (ht_spec i hi); have := eq_of_hasTail hu₂ (ht_spec j hj); omega
        · refine Or.inr (fun i j u₁ u₂ hi hj hu₁ hu₂ hlt => ?_); by_contra hge
          have := hanti j i (by simpa [ht_len] using hj) (by simpa [ht_len] using hi) (by omega)
          have := eq_of_hasTail hu₁ (ht_spec i hi); have := eq_of_hasTail hu₂ (ht_spec j hj); omega
      · refine Or.inl (fun i _ u₁ _ hi _ hu₁ _ _ => ?_)
        rcases hL L[i] (List.getElem_mem hi) with ⟨hlen, hwt⟩
        have := weight_lt_length_of_hasTail hu₁; omega
    · by_cases hne : eraseTailSublist u L = []
      · rw [hne]; exact isRecursiveTailPartitioned_nil
      · obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil (eraseTailSublist u L) hne
        simp only [eraseTailSublist, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw₀
        rcases hw₀ with ⟨w, ⟨hwL, hwu⟩, _⟩
        have hu_len : u + 1 ≤ n := (hL w hwL).1 ▸ length_le_of_hasTail hwu
        let p : List Bool → Bool := fun w => decide (HasTail u w)
        have hcont : ∀ i j m (hi : i < L.length) (hj : j < L.length) (hm : m < L.length),
            i ≤ j → j ≤ m → p L[i] = true → p L[m] = true → p L[j] = true := by
          intro i j m hi hj hm hij hjm hpi hpm; simp only [p, decide_eq_true_eq] at hpi hpm ⊢
          exact hSuff (tailWord u) i j m hi hj hm hij hjm hpi hpm
        rcases exists_append_filter_append_of_contiguous p L hcont with ⟨A, B, hAB⟩
        set L_u := L.filter p
        have hmap_u : (eraseTailSublist u L).map (· ++ tailWord u) = L_u := by
          simp only [eraseTailSublist, List.map_map, L_u, p]
          conv_rhs => rw [← List.map_id (L.filter p)]
          refine List.map_congr_left fun x hx => ?_
          simp only [List.mem_filter, decide_eq_true_eq] at hx
          exact take_append_tailWord_of_hasTail hx.2
        have hChain_Lu : L_u.IsChain HomogeneousTransposition := by
          rw [hAB] at hChain; exact (hChain.left_of_append).right_of_append
        have hChain' : (eraseTailSublist u L).IsChain HomogeneousTransposition := by
          rw [← hmap_u, List.isChain_map] at hChain_Lu
          exact hChain_Lu.imp fun _ _ h => (homogeneousTransposition_append_iff (tailWord u)).mp h
        have hSuff_Lu : IsSuffixPartitioned L_u := by
          rw [hAB] at hSuff; exact hSuff.of_append_left.of_append_right
        have hSuff' : IsSuffixPartitioned (eraseTailSublist u L) := by
          rw [← hmap_u] at hSuff_Lu; exact hSuff_Lu.of_map_append_suffix
        exact ih (n - (u + 1)) (by omega)
          (fun _ => length_and_weight_of_mem_eraseTailSublist hL) hChain' hSuff'

/-- **Theorem 2.2 (`\label{main}`)**: If `L` is a homogeneous and suffix-partitioned Gray code for
a set `S` of same-length and same-weight binary words, then `L` is a recursive tail-partitioned
list. -/
theorem isRecursiveTailPartitioned_of_isHomogeneousGrayCode
    {S : Finset (List Bool)} {L : List (List Bool)} {n k : ℕ}
    (hS : ∀ w ∈ S, w.length = n ∧ weight w = k)
    (hGray : IsHomogeneousGrayCode S L) (hSuff : IsSuffixPartitioned L) :
    IsRecursiveTailPartitioned L :=
  isRecursiveTailPartitioned_of_isChain_of_isSuffixPartitioned
    (fun w hw => hS w ((hGray.2.1 w).mp hw)) hGray.2.2 hSuff
end Papers.arxiv_2406_16405

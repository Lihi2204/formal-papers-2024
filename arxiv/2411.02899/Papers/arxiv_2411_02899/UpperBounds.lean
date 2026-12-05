module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, "Codes with restricted
   overlaps: expandability, constructions, and bounds", arXiv:2411.02899 (v1),
   https://arxiv.org/abs/2411.02899, DOI: https://doi.org/10.1007/s12190-025-02441-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Primitivity
public import PaperLib.Combinatorics.Words.PrimitiveCount
public import Papers.arxiv_2411_02899.Defs

/-!
# Upper Bounds on the Size of `(t₁, t₂)`-Overlap-Free Codes

This module formalizes Section 3 (*Upper bounds*) of Lidija Stanovnik, *"Codes with restricted
overlaps: expandability, constructions, and bounds"* (`arXiv:2411.02899v1`), under standard Lean
axioms, using the Möbius primitive-word enumeration in
`PaperLib.Combinatorics.Words.PrimitiveCount` (Equation (6)).

## Main declarations

- `extendMiddleCode`, `isOverlapFreeCode_extendMiddleCode`, `card_extendMiddleCode`,
  `punctureMiddleWord`, `punctureMiddleCode`, `isOverlapFreeCode_punctureMiddleCode`,
  `card_le_pow_mul_card_punctureMiddleCode`, `maxOverlapFreeSize_eq_pow_mul_of_two_mul_le`,
  `proposition_generalise_cai`: middle-insertion code extension, middle-deletion code projection,
  and the exact scaling relation $S_{t_1}^{t_2}(q, n) = q^{n - 2 t_2} S_{t_1}^{t_2}(q, 2 t_2)$ for
  $n > 2 t_2$ (Proposition 3).
- `counterexampleCodeQ2N4`, `counterexample_upper_bound_q2_n4`, `counterexampleCodeQ3N5`,
  `counterexample_upper_bound_q3_n5_strict`, `proposition_upper_bound_literal_false`,
  `proposition_upper_bound_hypotheses_nonempty`, `shiftWindowWord`, `card_mul_shifts_le_pow_sub`,
  `maxOverlapFreeSize_lt_div_repaired`: explicit disproof of the unadjusted shift count in
  Proposition 4 of `arXiv:2411.02899v1` under all standing and local hypotheses, joint
  non-vacuity witness, and the sharp repaired window-packing upper bound
  $S_{t_1}^{t_2}(q, n) < q^n / \lfloor (2n - t_1 - t_2) / (n - t_2) \rfloor$.
- `maxOverlapFreeSize_one_le_floor_half`: monotonicity
  $S_1^k(q, n) \le S_1^{\lfloor n / 2 \rfloor}(q, n)$ for $k \ge n / 2$.
- `isPrimitive_of_mem_isOverlapFreeCode`, `rotate_injOn_isOverlapFreeCode`,
  `mul_card_le_card_primitiveWords`, `proposition_upper_bound_one_k_int`,
  `proposition_upper_bound_one_k`: primitivity and disjoint cyclic orbits of codewords in a
  $(1, k)$-overlap-free code for $k < n \le 2k$, yielding
  $S_1^k(q, n) \le \sum_{d \mid n} \frac{\mu(d)}{n} q^{n / d}$ (Proposition 5).

## Source correspondence

- Section 2, line 87 (Equation (6)): `List.primitiveWords`,
  `List.card_primitiveWords_eq_primCount`, `List.primCount_def` (imported from
  `PaperLib.Combinatorics.Words.PrimitiveCount`).
- Section 3, lines 135--142 (Proposition 3):
  `extendMiddleCode`, `punctureMiddleCode`, `maxOverlapFreeSize_eq_pow_mul_of_two_mul_le`,
  `proposition_generalise_cai`.
- Section 3, lines 145--165 (Proposition 4): `counterexample_upper_bound_q2_n4`,
  `counterexample_upper_bound_q3_n5_strict`, `proposition_upper_bound_literal_false`,
  `proposition_upper_bound_hypotheses_nonempty`, `card_mul_shifts_le_pow_sub`,
  `maxOverlapFreeSize_lt_div_repaired`.
- Section 3, lines 167--170: `maxOverlapFreeSize_one_le_floor_half`.
- Section 3, lines 173--192 (Proposition 5): `isPrimitive_of_mem_isOverlapFreeCode`,
  `rotate_injOn_isOverlapFreeCode`, `mul_card_le_card_primitiveWords`,
  `proposition_upper_bound_one_k_int`, `proposition_upper_bound_one_k`.

## Formalization Notes

In the unlabelled Proposition on lines 145--165 of `arXiv:2411.02899v1` (Proposition 4), line 152
counts the non-negative integers $k \ge 0$ for which a length-$n$ window starting at $1$-indexed
position $k(n - t_2) + 1$ fits inside a word of length $2n - t_1$ (i.e.,
$k(n - t_2) + n \le 2n - t_1$, equivalently $k(n - t_2) \le n - t_1$) as
$\lfloor (2n - t_1) / (n - t_2) \rfloor$ rather than
$\lfloor (n - t_1) / (n - t_2) \rfloor + 1 = \lfloor (2n - t_1 - t_2) / (n - t_2) \rfloor$.
We provide explicit counterexamples (`counterexample_upper_bound_q2_n4` for
$(q, n, t_1, t_2) = (2, 4, 3, 3)$ and `counterexample_upper_bound_q3_n5_strict` for
$(q, n, t_1, t_2) = (3, 5, 3, 4)$ with strict inequalities $1 < t_1 < t_2 < n \le 2 t_2$) and a
formal disproof of the universally quantified printed inequality
(`proposition_upper_bound_literal_false`), together with the joint non-vacuity theorem
`proposition_upper_bound_hypotheses_nonempty` and the sharp repaired bound
(`card_mul_shifts_le_pow_sub`, `maxOverlapFreeSize_lt_div_repaired`).
-/

public section

namespace Papers.arxiv_2411_02899

/-! ### 1. Middle-insertion extension, middle-deletion projection, and Proposition 3 -/

section Proposition3
variable {α : Type*}

/-- Middle-insertion extension of a code `C : Finset (List α)` of block length `2 * t₂` to block
length `n` (`2 * t₂ ≤ n`), inserting all words in `Σ^{n - 2 * t₂}` between the first `t₂` letters
and the remaining letters of each codeword in `C`. -/
def extendMiddleCode [Fintype α] [DecidableEq α] (t₂ n : ℕ) (C : Finset (List α)) :
    Finset (List α) :=
  (C ×ˢ List.wordsOfLength α (n - 2 * t₂)).image (fun p ↦ p.1.take t₂ ++ p.2 ++ p.1.drop t₂)
lemma extendMiddleCode_def [Fintype α] [DecidableEq α] (t₂ n : ℕ) (C : Finset (List α)) :
    extendMiddleCode t₂ n C =
      (C ×ˢ List.wordsOfLength α (n - 2 * t₂)).image
        (fun p ↦ p.1.take t₂ ++ p.2 ++ p.1.drop t₂) := by rfl
@[simp, grind =] lemma mem_extendMiddleCode [Fintype α] [DecidableEq α] {t₂ n : ℕ}
    {C : Finset (List α)} {x : List α} :
    x ∈ extendMiddleCode t₂ n C ↔
      ∃ w ∈ C, ∃ m ∈ List.wordsOfLength α (n - 2 * t₂), w.take t₂ ++ m ++ w.drop t₂ = x := by
  simp only [extendMiddleCode_def, Finset.mem_image, Finset.mem_product, Prod.exists]; aesop

private lemma length_take_append_middle_append_drop {t₂ n : ℕ} (hn : 2 * t₂ ≤ n) {w m : List α}
    (hw : w.length = 2 * t₂) (hm : m.length = n - 2 * t₂) :
    (w.take t₂ ++ m ++ w.drop t₂).length = n := by
  simp only [List.length_append, List.length_take, List.length_drop, hw, hm]; omega
private lemma take_take_append_middle_append_drop {t t₂ : ℕ} (ht : t ≤ t₂) {w m : List α}
    (hw : w.length = 2 * t₂) : (w.take t₂ ++ m ++ w.drop t₂).take t = w.take t := by
  have hle : t ≤ (w.take t₂).length := by simp only [List.length_take, hw]; omega
  rw [List.append_assoc, List.take_append_of_le_length hle, List.take_take, Nat.min_eq_left ht]
private lemma drop_take_append_middle_append_drop {t t₂ n : ℕ} (ht : t ≤ t₂) (hn : 2 * t₂ ≤ n)
    {w m : List α} (hw : w.length = 2 * t₂) (hm : m.length = n - 2 * t₂) :
    (w.take t₂ ++ m ++ w.drop t₂).drop (n - t) = w.drop (2 * t₂ - t) := by
  have hlen : (w.take t₂ ++ m).length = n - t₂ := by
    simp only [List.length_append, List.length_take, hw, hm]; omega
  have hsub : n - t = (w.take t₂ ++ m).length + (t₂ - t) := by omega
  rw [hsub, ← List.drop_drop, List.drop_left, List.drop_drop,
    show t₂ + (t₂ - t) = 2 * t₂ - t by omega]

/-- For `t ≤ t₂` and `2 * t₂ ≤ n`, directed `t`-overlaps between middle-inserted words of length
`n` coincide with directed `t`-overlaps between the original words of length `2 * t₂`. -/
lemma hasDirectedOverlap_extendMiddle_iff {t t₂ n : ℕ} (ht : t ≤ t₂) (hn : 2 * t₂ ≤ n)
    {u v m₁ m₂ : List α} (hu : u.length = 2 * t₂) (hv : v.length = 2 * t₂)
    (hm₁ : m₁.length = n - 2 * t₂) (hm₂ : m₂.length = n - 2 * t₂) :
    HasDirectedOverlap t (u.take t₂ ++ m₁ ++ u.drop t₂) (v.take t₂ ++ m₂ ++ v.drop t₂) ↔
      HasDirectedOverlap t u v := by
  have hlen₁ := length_take_append_middle_append_drop hn hu hm₁
  have hlen₂ := length_take_append_middle_append_drop hn hv hm₂
  simp only [hasDirectedOverlap_iff, hlen₁, hlen₂, hu, hv,
    take_take_append_middle_append_drop ht hu, drop_take_append_middle_append_drop ht hn hv hm₂]
  exact ⟨fun ⟨h1, _, _, h4⟩ ↦ ⟨h1, by omega, by omega, h4⟩,
    fun ⟨h1, _, _, h4⟩ ↦ ⟨h1, by omega, by omega, h4⟩⟩

/-- Extending a `(t₁, t₂)`-overlap-free code `C` of block length `2 * t₂` by middle insertion
produces a `(t₁, t₂)`-overlap-free code of block length `n` whenever `2 * t₂ ≤ n`. -/
theorem isOverlapFreeCode_extendMiddleCode [Fintype α] [DecidableEq α] {t₁ t₂ n : ℕ}
    (hn : 2 * t₂ ≤ n) {C : Finset (List α)} (hC : IsOverlapFreeCode (2 * t₂) t₁ t₂ C) :
    IsOverlapFreeCode n t₁ t₂ (extendMiddleCode t₂ n C) := by
  rw [isOverlapFreeCode_iff_not_hasDirectedOverlap] at hC ⊢
  refine ⟨fun x hx ↦ ?_, fun t ht₁ ht₂ x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · rcases mem_extendMiddleCode.mp hx with ⟨w, hw, m, hm, rfl⟩
    exact length_take_append_middle_append_drop hn (hC.1 w hw) (List.mem_wordsOfLength.mp hm)
  · rcases mem_extendMiddleCode.mp hx₁ with ⟨u, hu, m₁, hm₁, rfl⟩
    rcases mem_extendMiddleCode.mp hx₂ with ⟨v, hv, m₂, hm₂, rfl⟩
    rw [hasDirectedOverlap_extendMiddle_iff ht₂ hn (hC.1 u hu) (hC.1 v hv)
      (List.mem_wordsOfLength.mp hm₁) (List.mem_wordsOfLength.mp hm₂)]
    exact hC.2 t ht₁ ht₂ u hu v hv

/-- If every codeword in `C` has length `2 * t₂`, then `extendMiddleCode t₂ n C` has cardinality
`Fintype.card α ^ (n - 2 * t₂) * C.card`. -/
theorem card_extendMiddleCode [Fintype α] [DecidableEq α] {t₂ : ℕ} (n : ℕ)
    {C : Finset (List α)} (hC : ∀ w ∈ C, w.length = 2 * t₂) :
    (extendMiddleCode t₂ n C).card = Fintype.card α ^ (n - 2 * t₂) * C.card := by
  rw [extendMiddleCode_def, Finset.card_image_of_injOn, Finset.card_product,
    List.card_wordsOfLength, Nat.mul_comm]
  intro ⟨u₁, m₁⟩ hp₁ ⟨u₂, m₂⟩ hp₂ heq; dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_product, List.mem_wordsOfLength] at hp₁ hp₂
  have hu₁ := hC u₁ hp₁.1; have hu₂ := hC u₂ hp₂.1
  have htake₁ : (u₁.take t₂).length = t₂ := by simp only [List.length_take, hu₁]; omega
  have htake₂ : (u₂.take t₂).length = t₂ := by simp only [List.length_take, hu₂]; omega
  have hpref : u₁.take t₂ = u₂.take t₂ := by
    have h := congrArg (List.take t₂) heq
    rwa [List.append_assoc, List.take_left' htake₁, List.append_assoc, List.take_left' htake₂] at h
  have hrest : m₁ ++ u₁.drop t₂ = m₂ ++ u₂.drop t₂ := by
    have h := congrArg (List.drop t₂) heq
    rwa [List.append_assoc, List.drop_left' htake₁, List.append_assoc, List.drop_left' htake₂] at h
  have hm : m₁ = m₂ := by
    have h := congrArg (List.take (n - 2 * t₂)) hrest
    rwa [List.take_left' hp₁.2, List.take_left' hp₂.2] at h
  subst hm
  have hdrop : u₁.drop t₂ = u₂.drop t₂ := List.append_cancel_left hrest
  have hu : u₁ = u₂ := by
    rw [← List.take_append_drop t₂ u₁, ← List.take_append_drop t₂ u₂, hpref, hdrop]
  exact Prod.ext hu rfl

/-- Middle-deletion projection of a word `w` of length `n` to length `2 * t₂`, retaining the first
`t₂` letters and the last `t₂` letters (`w.take t₂ ++ w.drop (n - t₂)`). -/
def punctureMiddleWord (t₂ n : ℕ) (w : List α) : List α := w.take t₂ ++ w.drop (n - t₂)
lemma punctureMiddleWord_def (t₂ n : ℕ) (w : List α) :
    punctureMiddleWord t₂ n w = w.take t₂ ++ w.drop (n - t₂) := by rfl

/-- For `2 * t₂ ≤ n` and `w.length = n`, `punctureMiddleWord t₂ n w` has length `2 * t₂`. -/
lemma length_punctureMiddleWord {t₂ n : ℕ} (hn : 2 * t₂ ≤ n) {w : List α} (hw : w.length = n) :
    (punctureMiddleWord t₂ n w).length = 2 * t₂ := by
  simp only [punctureMiddleWord_def, List.length_append, List.length_take, List.length_drop, hw]
  omega

/-- Taking the first `t ≤ t₂` letters of `punctureMiddleWord t₂ n w` recovers `w.take t`. -/
lemma take_punctureMiddleWord {t t₂ n : ℕ} (ht : t ≤ t₂) (hn : 2 * t₂ ≤ n)
    {w : List α} (hw : w.length = n) : (punctureMiddleWord t₂ n w).take t = w.take t := by
  have hle : t ≤ (w.take t₂).length := by simp only [List.length_take, hw]; omega
  rw [punctureMiddleWord_def, List.take_append_of_le_length hle, List.take_take,
    Nat.min_eq_left ht]

/-- Taking the last `t ≤ t₂` letters of `punctureMiddleWord t₂ n w` recovers `w.drop (n - t)`. -/
lemma drop_punctureMiddleWord {t t₂ n : ℕ} (ht : t ≤ t₂) (hn : 2 * t₂ ≤ n)
    {w : List α} (hw : w.length = n) :
    (punctureMiddleWord t₂ n w).drop (2 * t₂ - t) = w.drop (n - t) := by
  have htake : (w.take t₂).length = t₂ := by simp only [List.length_take, hw]; omega
  have hsub : 2 * t₂ - t = (w.take t₂).length + (t₂ - t) := by omega
  rw [punctureMiddleWord_def, hsub, ← List.drop_drop, List.drop_left, List.drop_drop,
    show n - t₂ + (t₂ - t) = n - t by omega]

/-- Middle-deletion projection of a code `C : Finset (List α)` of block length `n` to block length
`2 * t₂`. -/
def punctureMiddleCode [DecidableEq α] (t₂ n : ℕ) (C : Finset (List α)) : Finset (List α) :=
  C.image (punctureMiddleWord t₂ n)
lemma punctureMiddleCode_def [DecidableEq α] (t₂ n : ℕ) (C : Finset (List α)) :
    punctureMiddleCode t₂ n C = C.image (punctureMiddleWord t₂ n) := by rfl
@[simp, grind =] lemma mem_punctureMiddleCode [DecidableEq α] {t₂ n : ℕ}
    {C : Finset (List α)} {u : List α} :
    u ∈ punctureMiddleCode t₂ n C ↔ ∃ w ∈ C, punctureMiddleWord t₂ n w = u := Finset.mem_image

/-- Deleting the middle `n - 2 * t₂` letters from every codeword in a `(t₁, t₂)`-overlap-free code
of block length `n` (`2 * t₂ ≤ n`) yields a `(t₁, t₂)`-overlap-free code of block length
`2 * t₂`. -/
theorem isOverlapFreeCode_punctureMiddleCode [DecidableEq α] {t₁ t₂ n : ℕ}
    (hn : 2 * t₂ ≤ n) {C : Finset (List α)} (hC : IsOverlapFreeCode n t₁ t₂ C) :
    IsOverlapFreeCode (2 * t₂) t₁ t₂ (punctureMiddleCode t₂ n C) := by
  rw [isOverlapFreeCode_iff_not_hasDirectedOverlap] at hC ⊢
  refine ⟨fun u hu ↦ ?_, fun t ht₁ ht₂ u₁ hu₁ u₂ hu₂ hover ↦ ?_⟩
  · rcases mem_punctureMiddleCode.mp hu with ⟨w, hw, rfl⟩
    exact length_punctureMiddleWord hn (hC.1 w hw)
  · rcases mem_punctureMiddleCode.mp hu₁ with ⟨w₁, hw₁, rfl⟩
    rcases mem_punctureMiddleCode.mp hu₂ with ⟨w₂, hw₂, rfl⟩
    have hlen₁ := hC.1 w₁ hw₁; have hlen₂ := hC.1 w₂ hw₂
    rw [hasDirectedOverlap_iff, length_punctureMiddleWord hn hlen₁,
      length_punctureMiddleWord hn hlen₂, take_punctureMiddleWord ht₂ hn hlen₁,
      drop_punctureMiddleWord ht₂ hn hlen₂] at hover
    refine hC.2 t ht₁ ht₂ w₁ hw₁ w₂ hw₂ ?_
    rw [hasDirectedOverlap_iff, hlen₁, hlen₂]; exact ⟨hover.1, by omega, by omega, hover.2.2.2⟩

/-- Every code `C` of block length `n` (`2 * t₂ ≤ n`) is contained in the middle-insertion
extension of its middle-deletion projection `punctureMiddleCode t₂ n C`. -/
lemma subset_extendMiddleCode_punctureMiddleCode [Fintype α] [DecidableEq α] {t₂ n : ℕ}
    (hn : 2 * t₂ ≤ n) {C : Finset (List α)} (hC : ∀ w ∈ C, w.length = n) :
    C ⊆ extendMiddleCode t₂ n (punctureMiddleCode t₂ n C) := by
  intro w hw
  have hlen := hC w hw
  have htake_len : (w.take t₂).length = t₂ := by simp only [List.length_take, hlen]; omega
  have hdrop_eq : w.drop (n - t₂) = (w.drop t₂).drop (n - 2 * t₂) := by
    rw [List.drop_drop, show t₂ + (n - 2 * t₂) = n - t₂ by omega]
  rw [mem_extendMiddleCode]
  refine ⟨punctureMiddleWord t₂ n w, mem_punctureMiddleCode.mpr ⟨w, hw, rfl⟩,
    (w.drop t₂).take (n - 2 * t₂), ?_, ?_⟩
  · rw [List.mem_wordsOfLength, List.length_take, List.length_drop, hlen]; omega
  · rw [punctureMiddleWord_def, List.take_left' htake_len, List.drop_left' htake_len,
      hdrop_eq, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- Every code `C` of block length `n` (`2 * t₂ ≤ n`) over a finite alphabet `α` satisfies
`C.card ≤ Fintype.card α ^ (n - 2 * t₂) * (punctureMiddleCode t₂ n C).card`. -/
theorem card_le_pow_mul_card_punctureMiddleCode [Fintype α] [DecidableEq α] {t₂ n : ℕ}
    (hn : 2 * t₂ ≤ n) {C : Finset (List α)} (hC : ∀ w ∈ C, w.length = n) :
    C.card ≤ Fintype.card α ^ (n - 2 * t₂) * (punctureMiddleCode t₂ n C).card := by
  have hpunc : ∀ u ∈ punctureMiddleCode t₂ n C, u.length = 2 * t₂ := by
    intro u hu; rcases mem_punctureMiddleCode.mp hu with ⟨w, hw, rfl⟩
    exact length_punctureMiddleWord hn (hC w hw)
  calc C.card ≤ (extendMiddleCode t₂ n (punctureMiddleCode t₂ n C)).card :=
        Finset.card_le_card (subset_extendMiddleCode_punctureMiddleCode hn hC)
    _ = Fintype.card α ^ (n - 2 * t₂) * (punctureMiddleCode t₂ n C).card :=
        card_extendMiddleCode n hpunc

/-- For `2 * t₂ ≤ n`, the maximum `(t₁, t₂)`-overlap-free code size satisfies
$S_{t_1}^{t_2}(q, n) = q^{n - 2 t_2} S_{t_1}^{t_2}(q, 2 t_2)$. -/
theorem maxOverlapFreeSize_eq_pow_mul_of_two_mul_le (t₁ : ℕ) {t₂ : ℕ} (q : ℕ) {n : ℕ}
    (hn : 2 * t₂ ≤ n) :
    maxOverlapFreeSize t₁ t₂ q n = q ^ (n - 2 * t₂) * maxOverlapFreeSize t₁ t₂ q (2 * t₂) := by
  apply le_antisymm
  · obtain ⟨C, hC, hcard⟩ :=
      exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize (α := Fin q) n t₁ t₂
        (Fintype.card_fin q)
    rw [← hcard]
    calc C.card ≤ Fintype.card (Fin q) ^ (n - 2 * t₂) * (punctureMiddleCode t₂ n C).card :=
          card_le_pow_mul_card_punctureMiddleCode hn hC.1
      _ = q ^ (n - 2 * t₂) * (punctureMiddleCode t₂ n C).card := by rw [Fintype.card_fin]
      _ ≤ q ^ (n - 2 * t₂) * maxOverlapFreeSize t₁ t₂ q (2 * t₂) :=
          Nat.mul_le_mul_left _
            (card_le_maxOverlapFreeSize (Fintype.card_fin q)
              (isOverlapFreeCode_punctureMiddleCode hn hC))
  · obtain ⟨C₀, hC₀, hcard₀⟩ :=
      exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize (α := Fin q) (2 * t₂) t₁ t₂
        (Fintype.card_fin q)
    have hcard_ext : (extendMiddleCode t₂ n C₀).card = q ^ (n - 2 * t₂) * C₀.card := by
      simpa only [Fintype.card_fin] using card_extendMiddleCode n hC₀.1
    rw [← hcard₀, ← hcard_ext]
    exact card_le_maxOverlapFreeSize (Fintype.card_fin q)
      (isOverlapFreeCode_extendMiddleCode hn hC₀)

/-- If `n > 2 * t₂`, then $S_{t_1}^{t_2}(q, n) = q^{n - 2 t_2} S_{t_1}^{t_2}(q, 2 t_2)$. -/
theorem proposition_generalise_cai (t₁ : ℕ) {t₂ : ℕ} (q : ℕ) {n : ℕ} (hn : 2 * t₂ < n) :
    maxOverlapFreeSize t₁ t₂ q n = q ^ (n - 2 * t₂) * maxOverlapFreeSize t₁ t₂ q (2 * t₂) :=
  maxOverlapFreeSize_eq_pow_mul_of_two_mul_le t₁ q hn.le

end Proposition3

/-! ### 2. Counterexamples to the unadjusted shift count and sharp repaired upper bound -/

section Proposition4
variable {α : Type*}

/-- Explicit `(3, 3)`-overlap-free binary code of block length `n = 4` (`q = 2, t₁ = 3, t₂ = 3`)
consisting of the `4` binary words of length `4` starting with `[0, 1]`. -/
def counterexampleCodeQ2N4 : Finset (List (Fin 2)) :=
  {[0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 1, 1, 1]}
/-- `counterexampleCodeQ2N4` is a `(3, 3)`-overlap-free code of length `4` over `Fin 2`. -/
lemma isOverlapFreeCode_counterexampleCodeQ2N4 :
    IsOverlapFreeCode 4 3 3 counterexampleCodeQ2N4 := by decide
/-- `counterexampleCodeQ2N4` has cardinality `4`. -/
lemma card_counterexampleCodeQ2N4 : counterexampleCodeQ2N4.card = 4 := by decide
/-- For `q = 2, n = 4, t₁ = 3, t₂ = 3`, $S_3^3(2, 4) \ge 4$. -/
lemma four_le_maxOverlapFreeSize_3_3_2_4 : 4 ≤ maxOverlapFreeSize 3 3 2 4 := by
  rw [← card_counterexampleCodeQ2N4]
  exact card_le_maxOverlapFreeSize (Fintype.card_fin 2) isOverlapFreeCode_counterexampleCodeQ2N4

/-- Counterexample to the unadjusted shift count for `q = 2, n = 4, t₁ = 3, t₂ = 3`
(satisfying $2 \le q$, $2 \le n$, $1 \le t_1 \le t_2 \le n - 1$, and $t_2 \ge n / 2$):
$S_3^3(2, 4) \ge 4 > 16 / 5 = 2^4 / \lfloor (2 \cdot 4 - 3) / (4 - 3) \rfloor$. -/
theorem counterexample_upper_bound_q2_n4 :
    ¬ ((maxOverlapFreeSize 3 3 2 4 : ℚ) < (2 ^ 4 : ℚ) / (((2 * 4 - 3) / (4 - 3) : ℕ) : ℚ)) := by
  have hge : (4 : ℚ) ≤ (maxOverlapFreeSize 3 3 2 4 : ℚ) :=
    Nat.cast_le.mpr four_le_maxOverlapFreeSize_3_3_2_4
  have hrhs : (2 ^ 4 : ℚ) / (((2 * 4 - 3) / (4 - 3) : ℕ) : ℚ) = 16 / 5 := by norm_num
  linarith

/-- Explicit `(3, 4)`-overlap-free ternary code of block length `n = 5` (`q = 3, t₁ = 3, t₂ = 4`,
with strict inequalities $1 < t_1 < t_2 < n \le 2 t_2$) consisting of the `4 * 3^2 = 36` ternary
words of length `5` with prefix in `{011, 012, 021, 022}`. -/
def counterexampleCodeQ3N5 : Finset (List (Fin 3)) :=
  wordSetMul {[0, 1, 1], [0, 1, 2], [0, 2, 1], [0, 2, 2]} (List.wordsOfLength (Fin 3) 2)
/-- `counterexampleCodeQ3N5` is a `(3, 4)`-overlap-free code of length `5` over `Fin 3`. -/
lemma isOverlapFreeCode_counterexampleCodeQ3N5 :
    IsOverlapFreeCode 5 3 4 counterexampleCodeQ3N5 := by decide
/-- `counterexampleCodeQ3N5` has cardinality `36`. -/
lemma card_counterexampleCodeQ3N5 : counterexampleCodeQ3N5.card = 36 := by decide
/-- For `q = 3, n = 5, t₁ = 3, t₂ = 4`, $S_3^4(3, 5) \ge 36$. -/
lemma thirtySix_le_maxOverlapFreeSize_3_4_3_5 : 36 ≤ maxOverlapFreeSize 3 4 3 5 := by
  rw [← card_counterexampleCodeQ3N5]
  exact card_le_maxOverlapFreeSize (Fintype.card_fin 3) isOverlapFreeCode_counterexampleCodeQ3N5

/-- Counterexample to the unadjusted shift count for `q = 3, n = 5, t₁ = 3, t₂ = 4`
(satisfying strict inequalities $1 < t_1 < t_2 < n$ and $n \le 2 t_2$):
$S_3^4(3, 5) \ge 36 > 243 / 7 = 3^5 / \lfloor (2 \cdot 5 - 3) / (5 - 4) \rfloor$. -/
theorem counterexample_upper_bound_q3_n5_strict :
    ¬ ((maxOverlapFreeSize 3 4 3 5 : ℚ) < (3 ^ 5 : ℚ) / (((2 * 5 - 3) / (5 - 4) : ℕ) : ℚ)) := by
  have hge : (36 : ℚ) ≤ (maxOverlapFreeSize 3 4 3 5 : ℚ) :=
    Nat.cast_le.mpr thirtySix_le_maxOverlapFreeSize_3_4_3_5
  have hrhs : (3 ^ 5 : ℚ) / (((2 * 5 - 3) / (5 - 4) : ℕ) : ℚ) = 243 / 7 := by norm_num
  linarith

/-- Joint non-vacuity witness for all standing and local hypotheses of the unlabelled shift-window
upper bound in Section 3 (`main.tex` lines 84, 143--149) at `(q, n, t₁, t₂) = (3, 5, 3, 4)`,
satisfying strict inequalities `2 < q`, `2 < n`, `1 < t₁ < t₂ < n`, and `n < 2 * t₂`. -/
theorem proposition_upper_bound_hypotheses_nonempty :
    ∃ q n t₁ t₂ : ℕ, 2 ≤ q ∧ 2 ≤ n ∧ 1 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ < n ∧ n ≤ 2 * t₂ :=
  ⟨3, 5, 3, 4, by decide⟩

/-- Case-2 disproof of the unlabelled shift-window upper bound in Section 3 (`main.tex` lines
145--165) under all standing and local paper hypotheses (`2 ≤ q`, `2 ≤ n`, `1 ≤ t₁ ≤ t₂ < n`, and
`n ≤ 2 * t₂`): the printed denominator `⌊(2 * n - t₁) / (n - t₂)⌋` fails already at
`(q, n, t₁, t₂) = (3, 5, 3, 4)` (`counterexample_upper_bound_q3_n5_strict`). -/
theorem proposition_upper_bound_literal_false :
    ¬ ∀ q n t₁ t₂ : ℕ,
      2 ≤ q → 2 ≤ n → 1 ≤ t₁ → t₁ ≤ t₂ → t₂ < n → n ≤ 2 * t₂ →
        (maxOverlapFreeSize t₁ t₂ q n : ℚ) <
          (q : ℚ) ^ n / (((2 * n - t₁) / (n - t₂) : ℕ) : ℚ) :=
  fun h ↦ counterexample_upper_bound_q3_n5_strict
    (h 3 5 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Window-packing map: given a shift index `k`, a codeword `c` of length `n`, and a padding word
`pad` of length `n - t₁`, inserts `c` into `pad` at offset `k * (n - t₂)`. -/
def shiftWindowWord (n t₂ : ℕ) (p : ℕ × List α × List α) : List α :=
  p.2.2.take (p.1 * (n - t₂)) ++ p.2.1 ++ p.2.2.drop (p.1 * (n - t₂))

lemma shiftWindowWord_def (n t₂ : ℕ) (k : ℕ) (c pad : List α) :
    shiftWindowWord n t₂ (k, c, pad) =
      pad.take (k * (n - t₂)) ++ c ++ pad.drop (k * (n - t₂)) := by rfl
private lemma shiftWindowCount_eq {t₁ t₂ n : ℕ} (ht₁ : t₁ ≤ n) (ht₂ : t₂ < n) :
    (2 * n - t₁ - t₂) / (n - t₂) = (n - t₁) / (n - t₂) + 1 := by
  have hadd : 2 * n - t₁ - t₂ = (n - t₁) + (n - t₂) := by omega
  rw [hadd, Nat.add_div_right (n - t₁) (by omega : 0 < n - t₂)]
private lemma shift_offset_le {t₁ t₂ n k : ℕ} (ht₁ : t₁ ≤ n) (ht₂ : t₂ < n)
    (hk : k < (2 * n - t₁ - t₂) / (n - t₂)) : k * (n - t₂) ≤ n - t₁ := by
  rw [shiftWindowCount_eq ht₁ ht₂, Nat.lt_succ_iff] at hk
  exact (Nat.mul_le_mul_right (n - t₂) hk).trans (Nat.div_mul_le_self (n - t₁) (n - t₂))
private lemma length_shiftWindowWord {t₁ t₂ n k : ℕ} (ht₁ : t₁ ≤ n)
    {c pad : List α} (hc : c.length = n) (hpad : pad.length = n - t₁) :
    (shiftWindowWord n t₂ (k, c, pad)).length = 2 * n - t₁ := by
  have hsum : (pad.take (k * (n - t₂))).length + (pad.drop (k * (n - t₂))).length = n - t₁ := by
    rw [← List.length_append, List.take_append_drop, hpad]
  simp only [shiftWindowWord_def, List.length_append, hc]; omega
private lemma extract_codeword_shiftWindowWord {t₁ t₂ n k : ℕ} (ht₁ : t₁ ≤ n) (ht₂ : t₂ < n)
    (hk : k < (2 * n - t₁ - t₂) / (n - t₂)) {c pad : List α}
    (hc : c.length = n) (hpad : pad.length = n - t₁) :
    ((shiftWindowWord n t₂ (k, c, pad)).drop (k * (n - t₂))).take n = c := by
  have hle : k * (n - t₂) ≤ pad.length := by rw [hpad]; exact shift_offset_le ht₁ ht₂ hk
  have htake : (pad.take (k * (n - t₂))).length = k * (n - t₂) := List.length_take_of_le hle
  rw [shiftWindowWord_def, List.append_assoc, List.drop_left' htake, List.take_left' hc]
private lemma extract_pad_shiftWindowWord {t₁ t₂ n k : ℕ} (ht₁ : t₁ ≤ n) (ht₂ : t₂ < n)
    (hk : k < (2 * n - t₁ - t₂) / (n - t₂)) {c pad : List α}
    (hc : c.length = n) (hpad : pad.length = n - t₁) :
    (shiftWindowWord n t₂ (k, c, pad)).take (k * (n - t₂)) ++
      (shiftWindowWord n t₂ (k, c, pad)).drop (k * (n - t₂) + n) = pad := by
  have hle : k * (n - t₂) ≤ pad.length := by rw [hpad]; exact shift_offset_le ht₁ ht₂ hk
  have htake : (pad.take (k * (n - t₂))).length = k * (n - t₂) := List.length_take_of_le hle
  have htake_c : (pad.take (k * (n - t₂)) ++ c).length = k * (n - t₂) + n := by
    rw [List.length_append, htake, hc]
  rw [shiftWindowWord_def, List.drop_left' htake_c, List.append_assoc, List.take_left' htake,
    List.take_append_drop]
private lemma not_shiftWindowWord_eq_of_lt
    {t₁ t₂ n : ℕ} (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n)
    {C : Finset (List α)} (hC : IsOverlapFreeCode n t₁ t₂ C)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < (2 * n - t₁ - t₂) / (n - t₂))
    {c₁ c₂ pad₁ pad₂ : List α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hpad₁ : pad₁.length = n - t₁) (hpad₂ : pad₂.length = n - t₁) :
    shiftWindowWord n t₂ (k₁, c₁, pad₁) ≠ shiftWindowWord n t₂ (k₂, c₂, pad₂) := by
  intro heq; set x := shiftWindowWord n t₂ (k₁, c₁, pad₁)
  have ht₁n : t₁ ≤ n := ht₁₂.trans ht₂.le
  have hk₁ : k₁ < (2 * n - t₁ - t₂) / (n - t₂) := hk₁₂.trans hk₂
  have hlen₁ : c₁.length = n := hC.1 c₁ hc₁; have hlen₂ : c₂.length = n := hC.1 c₂ hc₂
  have hc₁_eq : c₁ = (x.drop (k₁ * (n - t₂))).take n :=
    (extract_codeword_shiftWindowWord ht₁n ht₂ hk₁ hlen₁ hpad₁).symm
  have hc₂_eq : c₂ = (x.drop (k₂ * (n - t₂))).take n := by
    rw [heq, extract_codeword_shiftWindowWord ht₁n ht₂ hk₂ hlen₂ hpad₂]
  set d := (k₂ - k₁) * (n - t₂); set l := n - d
  have hd_ge : n - t₂ ≤ d :=
    le_trans (by simp) (Nat.mul_le_mul_right (n - t₂) (by omega : 1 ≤ k₂ - k₁))
  have hd_le : d ≤ n - t₁ :=
    (Nat.mul_le_mul_right _ (Nat.sub_le k₂ k₁)).trans (shift_offset_le ht₁n ht₂ hk₂)
  have hl₁ : t₁ ≤ l := by omega
  have hl₂ : l ≤ t₂ := by omega
  have hln : l ≤ n := hl₂.trans ht₂.le
  have hs₂ : k₂ * (n - t₂) = k₁ * (n - t₂) + d := by
    dsimp only [d]; rw [← Nat.add_mul, Nat.add_sub_of_le hk₁₂.le]
  have hover : HasDirectedOverlap l c₂ c₁ := by
    rw [hasDirectedOverlap_iff, hlen₁, hlen₂, show n - l = d by omega]
    refine ⟨ht₁.trans hl₁, hln, hln, ?_⟩
    calc c₂.take l = ((x.drop (k₂ * (n - t₂))).take n).take l := by rw [← hc₂_eq]
      _ = (x.drop (k₂ * (n - t₂))).take l := by rw [List.take_take, Nat.min_eq_left hln]
      _ = ((x.drop (k₁ * (n - t₂))).drop d).take (n - d) := by rw [hs₂, List.drop_drop]
      _ = ((x.drop (k₁ * (n - t₂))).take n).drop d := (List.drop_take).symm
      _ = c₁.drop d := by rw [← hc₁_eq]
  exact (isOverlapFreeCode_iff_not_hasDirectedOverlap.mp hC).2 l hl₁ hl₂ c₂ hc₂ c₁ hc₁ hover

/-- The window-packing map `shiftWindowWord n t₂` is injective on
`Finset.range ((2 * n - t₁ - t₂) / (n - t₂)) ×ˢ C ×ˢ List.wordsOfLength α (n - t₁)`. -/
lemma injOn_shiftWindowWord [Fintype α] [DecidableEq α]
    {t₁ t₂ n : ℕ} (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n)
    {C : Finset (List α)} (hC : IsOverlapFreeCode n t₁ t₂ C) :
    Set.InjOn (shiftWindowWord (α := α) n t₂)
      ((Finset.range ((2 * n - t₁ - t₂) / (n - t₂)) ×ˢ C ×ˢ List.wordsOfLength α (n - t₁) :
        Finset (ℕ × List α × List α)) : Set (ℕ × List α × List α)) := by
  have ht₁n : t₁ ≤ n := ht₁₂.trans ht₂.le
  intro ⟨k₁, c₁, pad₁⟩ hp₁ ⟨k₂, c₂, pad₂⟩ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    List.mem_wordsOfLength] at hp₁ hp₂; dsimp only at hp₁ hp₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim
      (not_shiftWindowWord_eq_of_lt ht₁ ht₁₂ ht₂ hC hlt hp₂.1 hp₁.2.1 hp₂.2.1 hp₁.2.2 hp₂.2.2 heq)
  · have hc₁ := extract_codeword_shiftWindowWord ht₁n ht₂ hp₁.1 (hC.1 c₁ hp₁.2.1) hp₁.2.2
    have hc₂ := extract_codeword_shiftWindowWord ht₁n ht₂ hp₂.1 (hC.1 c₂ hp₂.2.1) hp₂.2.2
    have hpad₁ := extract_pad_shiftWindowWord ht₁n ht₂ hp₁.1 (hC.1 c₁ hp₁.2.1) hp₁.2.2
    have hpad₂ := extract_pad_shiftWindowWord ht₁n ht₂ hp₂.1 (hC.1 c₂ hp₂.2.1) hp₂.2.2
    exact Prod.ext rfl (Prod.ext (by rw [← hc₁, heq, hc₂]) (by rw [← hpad₁, heq, hpad₂]))
  · exact False.elim
      (not_shiftWindowWord_eq_of_lt ht₁ ht₁₂ ht₂ hC hgt hp₁.1 hp₂.2.1 hp₁.2.1 hp₂.2.2 hp₁.2.2
        heq.symm)

/-- No constant word `List.replicate n a` can belong to a `(t₁, t₂)`-overlap-free code `C` of block
length `n` when `1 ≤ t₁ ≤ t₂ ≤ n`. -/
lemma replicate_notMem_of_isOverlapFreeCode {t₁ t₂ n : ℕ} (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ n) {C : Finset (List α)} (hC : IsOverlapFreeCode n t₁ t₂ C) (a : α) :
    List.replicate n a ∉ C := by
  intro hmem
  have hover : HasDirectedOverlap t₁ (List.replicate n a) (List.replicate n a) := by
    rw [hasDirectedOverlap_iff, List.length_replicate, List.take_replicate, List.drop_replicate,
      Nat.min_eq_left (ht₁₂.trans ht₂), Nat.sub_sub_self (ht₁₂.trans ht₂)]
    exact ⟨ht₁, ht₁₂.trans ht₂, ht₁₂.trans ht₂, rfl⟩
  exact (isOverlapFreeCode_iff_not_hasDirectedOverlap.mp hC).2 t₁ le_rfl ht₁₂
    _ hmem _ hmem hover

/-- Sharp integer window-packing bound: for any `(t₁, t₂)`-overlap-free code `C` of block length
`n` over a `q`-letter alphabet `α` with `1 ≤ t₁ ≤ t₂ < n`,
$|C| \cdot \lfloor (2n - t_1 - t_2) / (n - t_2) \rfloor \cdot q^{n - t_1} \le q^{2n - t_1} - q$. -/
theorem card_mul_shifts_le_pow_sub [Fintype α]
    {t₁ t₂ n q : ℕ} (hq : Fintype.card α = q) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n)
    {C : Finset (List α)} (hC : IsOverlapFreeCode n t₁ t₂ C) :
    C.card * ((2 * n - t₁ - t₂) / (n - t₂)) * q ^ (n - t₁) ≤ q ^ (2 * n - t₁) - q := by
  classical
  have ht₁n : t₁ ≤ n := ht₁₂.trans ht₂.le
  set m := (2 * n - t₁ - t₂) / (n - t₂)
  set D := Finset.range m ×ˢ C ×ˢ List.wordsOfLength α (n - t₁)
  set X := D.image (shiftWindowWord n t₂)
  set Const : Finset (List α) := Finset.univ.image (List.replicate (2 * n - t₁))
  have hX_card : X.card = C.card * m * q ^ (n - t₁) := by
    rw [Finset.card_image_of_injOn (injOn_shiftWindowWord ht₁ ht₁₂ ht₂ hC),
      Finset.card_product, Finset.card_product, Finset.card_range, List.card_wordsOfLength, hq]
    ring
  have hConst_sub : Const ⊆ List.wordsOfLength α (2 * n - t₁) := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
    rw [List.mem_wordsOfLength, List.length_replicate]
  have hConst_card : Const.card = q := by
    rw [Finset.card_image_of_injective, Finset.card_univ, hq]
    intro a b hab
    obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * n - t₁ ≠ 0)
    have hhead := congrArg List.head? hab
    rw [hL, List.replicate_succ, List.replicate_succ] at hhead
    exact Option.some.inj hhead
  have hX_sub : X ⊆ List.wordsOfLength α (2 * n - t₁) \ Const := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨k, c, pad⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, List.mem_wordsOfLength] at hp
    rw [Finset.mem_sdiff, List.mem_wordsOfLength]
    refine ⟨length_shiftWindowWord ht₁n (hC.1 c hp.2.1) hp.2.2, fun hconst ↦ ?_⟩
    rcases Finset.mem_image.mp hconst with ⟨a, _, hrep⟩
    have hc_eq := extract_codeword_shiftWindowWord ht₁n ht₂ hp.1 (hC.1 c hp.2.1) hp.2.2
    rw [← hrep, List.drop_replicate, List.take_replicate] at hc_eq
    have h1 : k * (n - t₂) ≤ n - t₁ := shift_offset_le ht₁n ht₂ hp.1
    rw [Nat.min_eq_left (by omega : n ≤ 2 * n - t₁ - k * (n - t₂))] at hc_eq
    exact replicate_notMem_of_isOverlapFreeCode ht₁ ht₁₂ ht₂.le hC a (hc_eq ▸ hp.2.1)
  calc C.card * m * q ^ (n - t₁)
      = X.card := hX_card.symm
    _ ≤ (List.wordsOfLength α (2 * n - t₁) \ Const).card := Finset.card_le_card hX_sub
    _ = (List.wordsOfLength α (2 * n - t₁)).card - Const.card :=
        Finset.card_sdiff_of_subset hConst_sub
    _ = q ^ (2 * n - t₁) - q := by rw [List.card_wordsOfLength, hq, hConst_card]

/-- Sharp repaired window-packing upper bound: for `1 ≤ q` and `1 ≤ t₁ ≤ t₂ < n`,
$S_{t_1}^{t_2}(q, n) < \frac{q^n}{\lfloor (2n - t_1 - t_2) / (n - t_2) \rfloor}$. -/
theorem maxOverlapFreeSize_lt_div_repaired {t₁ t₂ q n : ℕ}
    (hq : 1 ≤ q) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n) :
    (maxOverlapFreeSize t₁ t₂ q n : ℚ) <
      (q : ℚ) ^ n / (((2 * n - t₁ - t₂) / (n - t₂) : ℕ) : ℚ) := by
  have ht₁n : t₁ ≤ n := ht₁₂.trans ht₂.le
  obtain ⟨C, hC, hcard⟩ :=
    exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize (α := Fin q) n t₁ t₂ (Fintype.card_fin q)
  have hle := card_mul_shifts_le_pow_sub (Fintype.card_fin q) ht₁ ht₁₂ ht₂ hC
  set m := (2 * n - t₁ - t₂) / (n - t₂)
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [shiftWindowCount_eq ht₁n ht₂]; exact Nat.succ_pos _
  have hsub_lt : q ^ (2 * n - t₁) - q < q ^ (2 * n - t₁) :=
    Nat.sub_lt (Nat.pow_pos (by omega : 0 < q)) (by omega)
  have hpow_split : q ^ (2 * n - t₁) = q ^ n * q ^ (n - t₁) := by
    rw [← pow_add, show n + (n - t₁) = 2 * n - t₁ by omega]
  have hcm_lt : C.card * m < q ^ n :=
    Nat.lt_of_mul_lt_mul_right ((hle.trans_lt hsub_lt).trans_eq hpow_split)
  rw [← hcard, lt_div_iff₀ (Nat.cast_pos.mpr hm_pos)]
  exact_mod_cast hcm_lt

end Proposition4

/-! ### 3. Monotonicity and `(1, k)`-overlap-free upper bound via primitive words -/

/-- Monotonicity of `maxOverlapFreeSize` for `(1, k)`-overlap-free codes with `n ≤ 2 * k`:
any `(1, k)`-overlap-free code is `(1, n / 2)`-overlap-free, so
$S_1^k(q, n) \le S_1^{\lfloor n/2 \rfloor}(q, n)$ (`main.tex` lines 167--170). -/
theorem maxOverlapFreeSize_one_le_floor_half {k q n : ℕ} (hk : n ≤ 2 * k) :
    maxOverlapFreeSize 1 k q n ≤ maxOverlapFreeSize 1 (n / 2) q n :=
  maxOverlapFreeSize_anti_interval le_rfl (by omega) q n

section Proposition5
variable {α : Type*}

/-- In a `(1, k)`-overlap-free code `C` of block length `n` with `1 ≤ n ≤ 2 * k`, every codeword
`w ∈ C` is primitive. -/
theorem isPrimitive_of_mem_isOverlapFreeCode {n k : ℕ} (hn : 1 ≤ n)
    (hnk : n ≤ 2 * k) {C : Finset (List α)} (hC : IsOverlapFreeCode n 1 k C)
    {w : List α} (hw : w ∈ C) : w.IsPrimitive := by
  have hlen : w.length = n := hC.1 w hw
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨m, hm, hpow⟩ := List.wordPow_primitiveRoot hw_ne
  set p := List.primitiveRoot w
  have hp : p.IsPrimitive := List.primitiveRoot_isPrimitive hw_ne
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · rwa [← hpow, List.wordPow_one]
  · exfalso
    set d := p.length
    have hd_pos : 0 < d := hp.length_pos
    have hn_eq : m * d = n := by rw [← List.length_wordPow, hpow, hlen]
    have htwo_d : 2 * d ≤ n := by nlinarith
    have hover : HasDirectedOverlap d w w := by
      have hm_sub : m - 1 + 1 = m := by omega
      have htake_w : w.take d = p := by
        calc w.take d = (p.wordPow m).take d := by rw [hpow]
          _ = (p ++ p.wordPow (m - 1)).take d := by conv_lhs => rw [← hm_sub, List.wordPow_succ]
          _ = p := List.take_left
      have hdrop_w : w.drop (n - d) = p := by
        have hsub_len : (p.wordPow (m - 1)).length = n - d := by
          rw [List.length_wordPow, Nat.sub_mul, one_mul, hn_eq]
        calc w.drop (n - d) = (p.wordPow m).drop (n - d) := by rw [hpow]
          _ = (p.wordPow (m - 1) ++ p).drop (n - d) := by
            conv_lhs => rw [← hm_sub, List.wordPow_succ']
          _ = p := by rw [← hsub_len, List.drop_left]
      rw [hasDirectedOverlap_iff, hlen]
      exact ⟨hd_pos, by omega, by omega, htake_w.trans hdrop_w.symm⟩
    exact (isOverlapFreeCode_iff_not_hasDirectedOverlap.mp hC).2
      d hd_pos (by omega) w hw w hw hover

/-- Every cyclic rotation `w.rotate i` of a codeword `w ∈ C` in a `(1, k)`-overlap-free code `C`
of block length `n` (`1 ≤ n`, `n ≤ 2 * k`) belongs to `List.primitiveWords α n`. -/
lemma rotate_mem_primitiveWords_of_mem_isOverlapFreeCode [Fintype α] [DecidableEq α]
    {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k) {C : Finset (List α)}
    (hC : IsOverlapFreeCode n 1 k C) {w : List α} (hw : w ∈ C) (i : ℕ) :
    w.rotate i ∈ List.primitiveWords α n := by
  rw [List.mem_primitiveWords_iff, List.length_rotate, List.isPrimitive_rotate_iff]
  exact ⟨hC.1 w hw, isPrimitive_of_mem_isOverlapFreeCode hn hnk hC hw⟩

private lemma eq_of_rotate_eq_rotate {u v : List α} {i : ℕ} (h : u.rotate i = v.rotate i) :
    u = v := by
  have hlen : u.length = v.length := by
    simpa only [List.length_rotate] using congrArg List.length h
  rcases Nat.eq_zero_or_pos u.length with h0 | hp
  · exact (List.length_eq_zero_iff.mp h0).trans
      (List.length_eq_zero_iff.mp (hlen.symm.trans h0)).symm
  · have hi : i % u.length ≤ u.length := (Nat.mod_lt i hp).le
    have hinv (w : List α) (hw : w.length = u.length) :
        (w.rotate i).rotate (u.length - i % u.length) = w := by
      rw [← List.rotate_mod w i, hw, List.rotate_rotate, Nat.add_sub_cancel' hi, ← hw,
        List.rotate_length]
    rw [← hinv u rfl, h, hinv v hlen.symm]

private lemma not_rotate_eq_of_lt_isOverlapFreeCode {n k : ℕ} (hnk : n ≤ 2 * k)
    {C : Finset (List α)} (hC : IsOverlapFreeCode n 1 k C)
    {u v : List α} (hu : u ∈ C) (hv : v ∈ C) {i j : ℕ} (hij : i < j) (hjn : j < n) :
    u.rotate i ≠ v.rotate j := by
  intro heq; set d := j - i
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < n := by omega
  have hlen_u : u.length = n := hC.1 u hu; have hlen_v : v.length = n := hC.1 v hv
  rw [show j = d + i by omega, ← List.rotate_rotate] at heq
  have huv : u = v.drop d ++ v.take d := by
    rw [← List.rotate_eq_drop_append_take (by omega : d ≤ v.length)]
    exact eq_of_rotate_eq_rotate heq
  have hdrop_len : (v.drop d).length = n - d := by simp [hlen_v]
  by_cases hdk : d ≤ k
  · have hover : HasDirectedOverlap d v u := by
      rw [hasDirectedOverlap_iff, hlen_u, hlen_v]; refine ⟨hd_pos, hd_lt.le, hd_lt.le, ?_⟩
      have hdrop := congrArg (List.drop (n - d)) huv
      rw [List.drop_left' hdrop_len] at hdrop; exact hdrop.symm
    exact (isOverlapFreeCode_iff_not_hasDirectedOverlap.mp hC).2 d hd_pos hdk v hv u hu hover
  · have hover : HasDirectedOverlap (n - d) u v := by
      rw [hasDirectedOverlap_iff, hlen_u, hlen_v, Nat.sub_sub_self hd_lt.le]
      refine ⟨by omega, by omega, by omega, ?_⟩
      have htake := congrArg (List.take (n - d)) huv; rwa [List.take_left' hdrop_len] at htake
    exact (isOverlapFreeCode_iff_not_hasDirectedOverlap.mp hC).2 (n - d) (by omega) (by omega)
      u hu v hv hover

/-- For any `(1, k)`-overlap-free code `C` of block length `n` with `n ≤ 2 * k`, the cyclic
rotation map `(w, i) ↦ w.rotate i` is injective on `C ×ˢ Finset.range n`. -/
theorem rotate_injOn_isOverlapFreeCode {n k : ℕ} (hnk : n ≤ 2 * k)
    {C : Finset (List α)} (hC : IsOverlapFreeCode n 1 k C) :
    Set.InjOn (fun p : List α × ℕ ↦ p.1.rotate p.2) (C ×ˢ Finset.range n : Finset _) := by
  intro ⟨u, i⟩ hp₁ ⟨v, j⟩ hp₂ heq; dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (not_rotate_eq_of_lt_isOverlapFreeCode hnk hC hp₁.1 hp₂.1 hlt hp₂.2 heq)
  · exact Prod.ext (eq_of_rotate_eq_rotate heq) rfl
  · exact False.elim
      (not_rotate_eq_of_lt_isOverlapFreeCode hnk hC hp₂.1 hp₁.1 hgt hp₁.2 heq.symm)

/-- For any `(1, k)`-overlap-free code `C` of block length `n` (`1 ≤ n`, `n ≤ 2 * k`) over a finite
alphabet `α`, `n * C.card ≤ (List.primitiveWords α n).card`. -/
theorem mul_card_le_card_primitiveWords [Fintype α] [DecidableEq α]
    {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k) {C : Finset (List α)}
    (hC : IsOverlapFreeCode n 1 k C) :
    n * C.card ≤ (List.primitiveWords α n).card := by
  have hsub : (C ×ˢ Finset.range n).image (fun p : List α × ℕ ↦ p.1.rotate p.2) ⊆
      List.primitiveWords α n := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨⟨u, i⟩, hp, rfl⟩
    rw [Finset.mem_product] at hp
    exact rotate_mem_primitiveWords_of_mem_isOverlapFreeCode hn hnk hC hp.1 i
  have hcard : ((C ×ˢ Finset.range n).image (fun p : List α × ℕ ↦ p.1.rotate p.2)).card =
      n * C.card := by
    rw [Finset.card_image_of_injOn (rotate_injOn_isOverlapFreeCode hnk hC),
      Finset.card_product, Finset.card_range, Nat.mul_comm]
  rw [← hcard]; exact Finset.card_le_card hsub

/-- If `1 ≤ n` and `n ≤ 2 * k`, then $n \, S_1^k(q, n) \le \sum_{d \mid n} \mu(d) q^{n / d}$. -/
theorem proposition_upper_bound_one_k_int {n k : ℕ} (q : ℕ) (hn : 1 ≤ n) (hnk : n ≤ 2 * k) :
    (n : ℤ) * (maxOverlapFreeSize 1 k q n : ℤ) ≤
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (q : ℤ) ^ (n / d) := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_isOverlapFreeCode_card_eq_maxOverlapFreeSize (α := Fin q) n 1 k (Fintype.card_fin q)
  have hprim : ((List.primitiveWords (Fin q) n).card : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (q : ℤ) ^ (n / d) := by
    rw [List.card_primitiveWords_eq_primCount hn, List.primCount_def, Fintype.card_fin]
  rw [← hcard, ← hprim]
  exact_mod_cast mul_card_le_card_primitiveWords hn hnk hC

/-- If `1 ≤ n` and `n ≤ 2 * k` ($k \ge n / 2$), then
$S_1^k(q, n) \le \sum_{d \mid n} \frac{\mu(d)}{n} q^{n / d}$. -/
theorem proposition_upper_bound_one_k {n k : ℕ} (q : ℕ) (hn : 1 ≤ n) (hnk : n ≤ 2 * k) :
    (maxOverlapFreeSize 1 k q n : ℚ) ≤
      ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℚ) / (n : ℚ)) * (q : ℚ) ^ (n / d) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  refine le_of_mul_le_mul_left ?_ hn_pos
  have hint : ((n : ℤ) * (maxOverlapFreeSize 1 k q n : ℤ) : ℚ) ≤
      ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (q : ℤ) ^ (n / d) : ℤ) : ℚ) := by
    exact_mod_cast proposition_upper_bound_one_k_int q hn hnk
  push_cast at hint; refine hint.trans_eq ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne']

end Proposition5
end Papers.arxiv_2411_02899

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.PreservedPatterns

import Mathlib.Tactic.FinCases

/-!
# Left-Growing Generating Tree for `I(201, 210)`

Formalization of the left-growing generating tree for inversion sequences avoiding `201` and
`210` from Section 3 of Benjamin Testart, *Generating trees growing on the left for
pattern-avoiding inversion sequences* (`arXiv:2411.05726`, DMTCS 27:1, 2025), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Leading and trailing zeros and the label `s(σ)`**:
   We define `leadingZeros` ($L(\sigma)$), `trailingZeros` ($R(\sigma) = \mathrm{Zeros}(\sigma)
   \setminus L(\sigma)$), `leadingZeroCount` ($\ell(\sigma) = |L(\sigma)|$), and `label201_210`
   ($s(\sigma) = \ell(\sigma) + \chi(R(\sigma) \neq \emptyset)$), together with their interval and
   first-nonzero characterizations.
2. **Characterization of valid children (Proposition 3)**:
   For $\sigma \in \mathcal{I}_n(201, 210)$ and $Z \subseteq \mathrm{Zeros}(\sigma)$, the child
   `leftChild σ Z hZ` avoids `201` and `210` if and only if $Z \cap R(\sigma) \in \{\emptyset,
   R(\sigma)\}$ (`propZeros201_210`), yielding $2^{s(\sigma)}$ children
   (`card_children201_210_eq`).
3. **The succession rule `Ω_{201,210}` (Lemma 4)**:
   We define `omega201_210`, verify its multiplicities (`count_omega201_210_children`) and total
   child count $2^s$ (`card_omega201_210_children`), and prove `isGeneratingTree_omega201_210`
   showing that the left-growing generating tree for $\mathcal{I}(201, 210)$ is described by
   `omega201_210` via $\sigma \mapsto s(\sigma)$.

## Main declarations

- `Papers.arxiv_2411_05726.leadingZeros`, `Papers.arxiv_2411_05726.trailingZeros`,
  `Papers.arxiv_2411_05726.leadingZeroCount`, `Papers.arxiv_2411_05726.label201_210`:
  leading/trailing zero sets and the generating-tree label `s`.
- `Papers.arxiv_2411_05726.propZeros201_210`,
  `Papers.arxiv_2411_05726.propZeros201_210_iff_disjoint_or_subset`,
  `Papers.arxiv_2411_05726.card_children201_210_eq`: Proposition 3 and child count.
- `Papers.arxiv_2411_05726.omega201_210`,
  `Papers.arxiv_2411_05726.count_omega201_210_children`,
  `Papers.arxiv_2411_05726.card_omega201_210_children`,
  `Papers.arxiv_2411_05726.isGeneratingTree_omega201_210`: Lemma 4.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 178–226):
- Leading/trailing zeros and label `s` (`main.tex` lines 180, 193): `leadingZeros`,
  `trailingZeros`, `leadingZeroCount`, `label201_210`.
- Proposition `\ref{propZeros201+210}` (`main.tex` lines 182–191): `propZeros201_210`,
  `propZeros201_210_iff_disjoint_or_subset`, `card_children201_210_eq`.
- Lemma 4 (`\Omega_{\{201,210\}}`, `main.tex` lines 195–225): `omega201_210`,
  `count_omega201_210_children`, `card_omega201_210_children`, `isGeneratingTree_omega201_210`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset

/-! ### 1. Leading zeros, trailing zeros, and the label `s(σ)` -/

section ZerosAndLabel

/-- The set `L(σ)` of leading zero positions of `σ`: indices `i` with `σ j = 0` for all
`j ≤ i`. -/
def leadingZeros {n : ℕ} (σ : InversionSeq n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j ≤ i → (σ j).val = 0

/-- Definitional unfolding of `leadingZeros`. -/
theorem leadingZeros_def {n : ℕ} (σ : InversionSeq n) :
    leadingZeros σ =
      Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j ≤ i → (σ j).val = 0 := by rfl

/-- Membership characterization of `leadingZeros`. -/
@[simp, grind =]
theorem mem_leadingZeros {n : ℕ} {σ : InversionSeq n} {i : Fin n} :
    i ∈ leadingZeros σ ↔ ∀ j : Fin n, j ≤ i → (σ j).val = 0 := by simp [leadingZeros]

/-- The empty sequence has no leading zeros. -/
@[simp]
theorem leadingZeros_emptySeq : leadingZeros emptySeq = ∅ := by ext i; exact Fin.elim0 i

/-- Every leading zero position is a zero position: `L(σ) ⊆ Zeros(σ)`. -/
theorem leadingZeros_subset_zeros {n : ℕ} (σ : InversionSeq n) :
    leadingZeros σ ⊆ zeros σ := fun i hi ↦ mem_zeros.mpr ((mem_leadingZeros.mp hi) i le_rfl)

/-- The set `R(σ) = Zeros(σ) \ L(σ)` of trailing (non-leading) zero positions of `σ`. -/
def trailingZeros {n : ℕ} (σ : InversionSeq n) : Finset (Fin n) :=
  zeros σ \ leadingZeros σ

/-- Definitional unfolding of `trailingZeros`. -/
theorem trailingZeros_def {n : ℕ} (σ : InversionSeq n) :
    trailingZeros σ = zeros σ \ leadingZeros σ := by rfl

/-- Membership characterization of `trailingZeros`: a zero preceded by a positive entry. -/
@[simp, grind =]
theorem mem_trailingZeros {n : ℕ} {σ : InversionSeq n} {i : Fin n} :
    i ∈ trailingZeros σ ↔ (σ i).val = 0 ∧ ∃ j : Fin n, j < i ∧ 0 < (σ j).val := by
  rw [trailingZeros_def, Finset.mem_sdiff, mem_zeros, mem_leadingZeros]
  constructor
  · rintro ⟨hi0, hnot⟩
    push Not at hnot
    obtain ⟨j, hji, hjne⟩ := hnot
    exact ⟨hi0, j, lt_of_le_of_ne hji (fun h ↦ hjne (h ▸ hi0)), Nat.pos_of_ne_zero hjne⟩
  · rintro ⟨hi0, j, hji, hjpos⟩
    exact ⟨hi0, fun h ↦ Nat.ne_of_gt hjpos (h j (le_of_lt hji))⟩

/-- The empty sequence has no trailing zeros. -/
@[simp]
theorem trailingZeros_emptySeq : trailingZeros emptySeq = ∅ := by ext i; exact Fin.elim0 i

/-- Every trailing zero position is a zero position: `R(σ) ⊆ Zeros(σ)`. -/
theorem trailingZeros_subset_zeros {n : ℕ} (σ : InversionSeq n) :
    trailingZeros σ ⊆ zeros σ := fun _ hi ↦ (Finset.mem_sdiff.mp (trailingZeros_def σ ▸ hi)).1

/-- `leadingZeros σ` and `trailingZeros σ` are disjoint. -/
theorem disjoint_leadingZeros_trailingZeros {n : ℕ} (σ : InversionSeq n) :
    Disjoint (leadingZeros σ) (trailingZeros σ) := by
  rw [trailingZeros_def]; exact disjoint_sdiff_self_right

/-- `leadingZeros σ ∪ trailingZeros σ = zeros σ`. -/
theorem leadingZeros_union_trailingZeros {n : ℕ} (σ : InversionSeq n) :
    leadingZeros σ ∪ trailingZeros σ = zeros σ := by
  rw [trailingZeros_def]; exact Finset.union_sdiff_of_subset (leadingZeros_subset_zeros σ)

/-- The number `ℓ(σ) = |L(σ)|` of leading zeros of `σ`. -/
def leadingZeroCount {n : ℕ} (σ : InversionSeq n) : ℕ := (leadingZeros σ).card

/-- Definitional unfolding of `leadingZeroCount`. -/
theorem leadingZeroCount_def {n : ℕ} (σ : InversionSeq n) :
    leadingZeroCount σ = (leadingZeros σ).card := by rfl

/-- The empty sequence has `0` leading zeros. -/
@[simp]
theorem leadingZeroCount_emptySeq : leadingZeroCount emptySeq = 0 := by simp [leadingZeroCount]

/-- Upper bound `leadingZeroCount σ ≤ n`. -/
theorem leadingZeroCount_le {n : ℕ} (σ : InversionSeq n) : leadingZeroCount σ ≤ n := by
  rw [leadingZeroCount_def]; exact le_trans (Finset.card_le_univ _) (by simp)

/-- Every nonempty inversion sequence has at least one leading zero. -/
theorem leadingZeroCount_pos {n : ℕ} (σ : InversionSeq (n + 1)) : 0 < leadingZeroCount σ := by
  rw [leadingZeroCount_def, Finset.card_pos]
  refine ⟨0, mem_leadingZeros.mpr fun j hj ↦ ?_⟩
  rw [Fin.le_zero_iff.mp hj, val_zero_eq_zero]

private theorem card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k := by
  have himg : (Finset.univ.filter fun j : Fin n ↦ j.val < k).image Fin.val = Finset.range k := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨_, h, hx⟩ ↦ hx ▸ h, fun h ↦ ⟨⟨x, by omega⟩, h, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- `L(σ)` is the initial interval `{ i : Fin n | i.val < leadingZeroCount σ }`. -/
theorem leadingZeros_eq_filter_lt {n : ℕ} (σ : InversionSeq n) :
    leadingZeros σ = Finset.univ.filter fun i : Fin n ↦ i.val < leadingZeroCount σ := by
  have hdown : ∀ {a b : Fin n}, b ∈ leadingZeros σ → a ≤ b → a ∈ leadingZeros σ := fun hb hab ↦
    mem_leadingZeros.mpr fun j hja ↦ mem_leadingZeros.mp hb j (le_trans hja hab)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val + 1) ⊆ leadingZeros σ :=
      fun j hj ↦ hdown hi (Fin.mk_le_mk.mpr (by rw [Finset.mem_filter] at hj; omega))
    have hle := Finset.card_le_card hsub
    rw [card_filter_lt_fin (by omega : i.val + 1 ≤ n), ← leadingZeroCount_def] at hle
    omega
  · intro hlt
    by_contra hnot
    have hsub : leadingZeros σ ⊆ Finset.univ.filter fun j : Fin n ↦ j.val < i.val := by
      intro j hj; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; exact hnot (hdown hj (Fin.mk_le_mk.mpr (by omega)))
    have hle := Finset.card_le_card hsub
    rw [card_filter_lt_fin (le_of_lt i.isLt), ← leadingZeroCount_def] at hle
    omega

/-- Every index strictly below `leadingZeroCount σ` has value `0`. -/
theorem val_eq_zero_of_lt_leadingZeroCount {n : ℕ} {σ : InversionSeq n} {i : Fin n}
    (hi : i.val < leadingZeroCount σ) : (σ i).val = 0 := by
  have himem : i ∈ leadingZeros σ := by
    rw [leadingZeros_eq_filter_lt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  exact mem_zeros.mp (leadingZeros_subset_zeros σ himem)

/-- If `leadingZeroCount σ < n`, then the entry at index `leadingZeroCount σ` is positive. -/
theorem pos_at_leadingZeroCount {n : ℕ} {σ : InversionSeq n} (hℓ : leadingZeroCount σ < n) :
    0 < (σ ⟨leadingZeroCount σ, hℓ⟩).val := by
  by_contra h0
  have hzero : (σ ⟨leadingZeroCount σ, hℓ⟩).val = 0 := Nat.eq_zero_of_not_pos h0
  have hmem : (⟨leadingZeroCount σ, hℓ⟩ : Fin n) ∈ leadingZeros σ := by
    rw [mem_leadingZeros]
    intro j hj
    rcases eq_or_lt_of_le (Fin.mk_le_mk.mp hj) with hj_eq | hj_lt
    · exact (congrArg (fun t : Fin n ↦ (σ t).val) (Fin.ext hj_eq)).trans hzero
    · exact val_eq_zero_of_lt_leadingZeroCount hj_lt
  rw [leadingZeros_eq_filter_lt, Finset.mem_filter] at hmem
  exact Nat.lt_irrefl _ hmem.2

private theorem ne_leadingZeroCount_of_eq_zero {n : ℕ} {σ : InversionSeq n} {i : Fin n}
    (hi0 : (σ i).val = 0) : i.val ≠ leadingZeroCount σ := by
  intro heq
  have hlt : leadingZeroCount σ < n := heq ▸ i.isLt
  have hpos := pos_at_leadingZeroCount hlt
  have hi' : (⟨leadingZeroCount σ, hlt⟩ : Fin n) = i := Fin.ext heq.symm
  rw [hi', hi0] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- `R(σ)` is the set of zero positions strictly to the right of `leadingZeroCount σ`. -/
theorem trailingZeros_eq_filter_gt {n : ℕ} (σ : InversionSeq n) :
    trailingZeros σ =
      Finset.univ.filter fun i : Fin n ↦ leadingZeroCount σ < i.val ∧ (σ i).val = 0 := by
  ext i
  rw [trailingZeros_def, Finset.mem_sdiff, mem_zeros, leadingZeros_eq_filter_lt]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hi0, hnot⟩ ↦ ⟨lt_of_le_of_ne (by omega)
      (ne_leadingZeroCount_of_eq_zero hi0).symm, hi0⟩, fun ⟨hgt, hi0⟩ ↦ ⟨hi0, by omega⟩⟩

/-- Every trailing zero position is strictly greater than `leadingZeroCount σ`. -/
theorem lt_of_mem_trailingZeros {n : ℕ} {σ : InversionSeq n} {i : Fin n}
    (hi : i ∈ trailingZeros σ) : leadingZeroCount σ < i.val := by
  rw [trailingZeros_eq_filter_gt, Finset.mem_filter] at hi; exact hi.2.1

/-- If `trailingZeros σ` is nonempty, then `leadingZeroCount σ < n`. -/
theorem leadingZeroCount_lt_of_trailingZeros_nonempty {n : ℕ} {σ : InversionSeq n}
    (hne : (trailingZeros σ).Nonempty) : leadingZeroCount σ < n :=
  let ⟨i, hi⟩ := hne; lt_trans (lt_of_mem_trailingZeros hi) i.isLt

/-- The generating-tree label `s(σ) = ℓ(σ) + χ(R(σ) ≠ ∅)` for `σ ∈ I_n(201, 210)`. -/
def label201_210 {n : ℕ} (σ : InversionSeq n) : ℕ :=
  leadingZeroCount σ + if (trailingZeros σ).Nonempty then 1 else 0

/-- Definitional unfolding of `label201_210`. -/
theorem label201_210_def {n : ℕ} (σ : InversionSeq n) :
    label201_210 σ = leadingZeroCount σ + if (trailingZeros σ).Nonempty then 1 else 0 := by rfl

/-- The empty sequence has label `0`. -/
@[simp]
theorem label201_210_emptySeq : label201_210 emptySeq = 0 := by simp [label201_210]

/-- Upper bound `label201_210 σ ≤ n`. -/
theorem label201_210_le {n : ℕ} (σ : InversionSeq n) : label201_210 σ ≤ n := by
  rw [label201_210_def]
  split_ifs with hne
  · exact leadingZeroCount_lt_of_trailingZeros_nonempty hne
  · exact leadingZeroCount_le σ

end ZerosAndLabel

/-! ### 2. Proposition 3: Valid subsets `Z` and the `2^{s(σ)}` child count -/

section PropZeros

private theorem leftChild_succ_eq_zero_iff {n : ℕ} {σ : InversionSeq n} {Z : Finset (Fin n)}
    (hZ : Z ⊆ zeros σ) (r : Fin n) :
    (leftChild σ Z hZ r.succ).val = 0 ↔ (σ r).val = 0 ∧ r ∉ Z := by
  rw [leftChild_succ]
  by_cases hrZ : r ∈ Z
  · simp [hrZ, mem_zeros.mp (hZ hrZ)]
  · by_cases hr0 : (σ r).val = 0
    · simp [hrZ, hr0]
    · simp only [hrZ, Nat.pos_of_ne_zero hr0, ↓reduceIte, add_zero, hr0, false_and, iff_false]
      omega

private theorem leftChild_succ_eq_one_iff {n : ℕ} {σ : InversionSeq n} {Z : Finset (Fin n)}
    (hZ : Z ⊆ zeros σ) (r : Fin n) :
    (leftChild σ Z hZ r.succ).val = 1 ↔ (σ r).val = 0 ∧ r ∈ Z := by
  rw [leftChild_succ]
  by_cases hrZ : r ∈ Z
  · simp [hrZ, mem_zeros.mp (hZ hrZ)]
  · by_cases hr0 : (σ r).val = 0
    · simp [hrZ, hr0]
    · simp only [hrZ, Nat.pos_of_ne_zero hr0, ↓reduceIte, add_zero, hr0, false_and, iff_false]
      omega

private theorem leftChild_succ_of_pos {n : ℕ} {σ : InversionSeq n} {Z : Finset (Fin n)}
    (hZ : Z ⊆ zeros σ) {r : Fin n} (hpos : 0 < (σ r).val) :
    (leftChild σ Z hZ r.succ).val = (σ r).val + 1 := by
  have hrZ : r ∉ Z := fun hm ↦ Nat.ne_of_gt hpos (mem_zeros.mp (hZ hm))
  simp [leftChild_succ, hpos, hrZ]

private theorem leftChild_succ_ge_two_iff {n : ℕ} {σ : InversionSeq n} {Z : Finset (Fin n)}
    (hZ : Z ⊆ zeros σ) (r : Fin n) :
    2 ≤ (leftChild σ Z hZ r.succ).val ↔ 0 < (σ r).val := by
  rw [leftChild_succ]
  by_cases hrZ : r ∈ Z
  · simp [hrZ, mem_zeros.mp (hZ hrZ)]
  · by_cases hr0 : (σ r).val = 0
    · simp [hrZ, hr0]
    · simp only [hrZ, Nat.pos_of_ne_zero hr0, ↓reduceIte, add_zero, iff_true]; omega

private theorem leftChild_filter_eq {n : ℕ} {σ : InversionSeq n} {τ : InversionSeq (n + 1)}
    (hτ : leftParent τ = σ) :
    ∃ hZ : (Finset.univ.filter fun i : Fin n ↦ (τ i.succ).val = 1) ⊆ zeros σ,
      leftChild σ (Finset.univ.filter fun i : Fin n ↦ (τ i.succ).val = 1) hZ = τ := by
  subst hτ
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [mem_zeros, val_leftParent, (Finset.mem_filter.mp hi).2]
  · simpa [leftParentChildEquiv_apply, leftParentChildEquiv_symm_apply] using
      (leftParentChildEquiv n).right_inv τ

private theorem leftChild_lt_iff_of_ge_leadingZeroCount {n : ℕ} {σ : InversionSeq n}
    {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ)
    (hvalid : Disjoint Z (trailingZeros σ) ∨ trailingZeros σ ⊆ Z)
    {r s : Fin n} (hr : leadingZeroCount σ ≤ r.val) (hs : leadingZeroCount σ ≤ s.val) :
    (leftChild σ Z hZ r.succ).val < (leftChild σ Z hZ s.succ).val ↔ (σ r).val < (σ s).val := by
  have hval : ∀ u : Fin n, leadingZeroCount σ ≤ u.val →
      (leftChild σ Z hZ u.succ).val =
        if (σ u).val = 0 then (if Disjoint Z (trailingZeros σ) then 0 else 1)
        else (σ u).val + 1 := by
    intro u hu
    by_cases hu0 : (σ u).val = 0
    · have huR : u ∈ trailingZeros σ := by
        rw [trailingZeros_eq_filter_gt, Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          lt_of_le_of_ne hu (ne_leadingZeroCount_of_eq_zero hu0).symm, hu0⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu0 h)]
      rcases hvalid with hdisj | hsub
      · have huZ : u ∉ Z := Finset.disjoint_right.mp hdisj huR
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h), leftChild_succ]; simp [hu0, huZ]
      · have huZ : u ∈ Z := hsub huR
        have hnot : ¬ Disjoint Z (trailingZeros σ) := fun hd ↦ Finset.disjoint_right.mp hd huR huZ
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), leftChild_succ]; simp [hu0, huZ]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu0),
        leftChild_succ_of_pos hZ (Nat.pos_of_ne_zero hu0)]
  rw [hval r hr, hval s hs]; split_ifs <;> omega

/-- **Proposition 3 (`propZeros201_210`)**: For `σ ∈ I_n(201, 210)` and `Z ⊆ zeros σ`, the child
`leftChild σ Z hZ` avoids `201` and `210` iff `Z ∩ R(σ) ∈ {∅, R(σ)}`. -/
theorem propZeros201_210 {n : ℕ} {σ : InversionSeq n}
    (h201 : Avoids σ pat201) (h210 : Avoids σ pat210)
    {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ) :
    (Avoids (leftChild σ Z hZ) pat201 ∧ Avoids (leftChild σ Z hZ) pat210) ↔
      Z ∩ trailingZeros σ = ∅ ∨ Z ∩ trailingZeros σ = trailingZeros σ := by
  rw [← Finset.disjoint_iff_inter_eq_empty, Finset.inter_eq_right]
  constructor
  · rintro ⟨ht201, ht210⟩
    by_contra hbad
    push Not at hbad
    rw [Finset.not_disjoint_iff] at hbad
    obtain ⟨⟨i, hiZ, hiR⟩, hnot_sub⟩ := hbad
    obtain ⟨j, hjR, hjZ⟩ := Finset.not_subset.mp hnot_sub
    have hne : i ≠ j := fun heq ↦ hjZ (heq ▸ hiZ)
    have hℓ_lt : leadingZeroCount σ < n := leadingZeroCount_lt_of_trailingZeros_nonempty ⟨i, hiR⟩
    let p : Fin n := ⟨leadingZeroCount σ, hℓ_lt⟩
    have hp_ge2 : 2 ≤ (leftChild σ Z hZ p.succ).val :=
      (leftChild_succ_ge_two_iff hZ p).mpr (pos_at_leadingZeroCount hℓ_lt)
    have hi_one : (leftChild σ Z hZ i.succ).val = 1 :=
      (leftChild_succ_eq_one_iff hZ i).mpr ⟨mem_zeros.mp (trailingZeros_subset_zeros σ hiR), hiZ⟩
    have hj_zero : (leftChild σ Z hZ j.succ).val = 0 :=
      (leftChild_succ_eq_zero_iff hZ j).mpr
        ⟨mem_zeros.mp (trailingZeros_subset_zeros σ hjR), hjZ⟩
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ht210 ((hasOccurrence_pat210_iff _).mpr ⟨p.succ, i.succ, j.succ,
        Fin.succ_lt_succ_iff.mpr (Fin.mk_lt_mk.mpr (lt_of_mem_trailingZeros hiR)),
        Fin.succ_lt_succ_iff.mpr hij, by omega, by omega⟩)
    · exact ht201 ((hasOccurrence_pat201_iff _).mpr ⟨p.succ, j.succ, i.succ,
        Fin.succ_lt_succ_iff.mpr (Fin.mk_lt_mk.mpr (lt_of_mem_trailingZeros hjR)),
        Fin.succ_lt_succ_iff.mpr hji, by omega, by omega⟩)
  · intro hvalid
    have hextract : ∀ a b c : Fin (n + 1), a < b → b < c → 2 ≤ (leftChild σ Z hZ a).val →
        ∃ i j k : Fin n, i < j ∧ j < k ∧ a = i.succ ∧ b = j.succ ∧ c = k.succ ∧
          leadingZeroCount σ ≤ i.val ∧ leadingZeroCount σ ≤ j.val ∧
          leadingZeroCount σ ≤ k.val := by
      intro a b c hab hbc ha2
      cases a using Fin.cases with
      | zero => rw [leftChild_zero] at ha2; omega
      | succ i =>
        cases b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ j =>
          cases c using Fin.cases with
          | zero => exact absurd hbc (Fin.not_lt_zero _)
          | succ k =>
            have hij := Fin.succ_lt_succ_iff.mp hab
            have hjk := Fin.succ_lt_succ_iff.mp hbc
            have hipos := (leftChild_succ_ge_two_iff hZ i).mp ha2
            have hiℓ : leadingZeroCount σ ≤ i.val := by
              by_contra hlt
              exact Nat.ne_of_gt hipos (val_eq_zero_of_lt_leadingZeroCount (by omega))
            have hij_val : i.val < j.val := hij
            have hjk_val : j.val < k.val := hjk
            exact ⟨i, j, k, hij, hjk, rfl, rfl, rfl, hiℓ, by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · rw [avoids_iff, hasOccurrence_pat201_iff]
      rintro ⟨a, b, c, hab, hbc, hbc_val, hca_val⟩
      obtain ⟨i, j, k, hij, hjk, rfl, rfl, rfl, hiℓ, hjℓ, hkℓ⟩ := hextract a b c hab hbc (by omega)
      rw [leftChild_lt_iff_of_ge_leadingZeroCount hZ hvalid hjℓ hkℓ] at hbc_val
      rw [leftChild_lt_iff_of_ge_leadingZeroCount hZ hvalid hkℓ hiℓ] at hca_val
      exact h201 ((hasOccurrence_pat201_iff σ).mpr ⟨i, j, k, hij, hjk, hbc_val, hca_val⟩)
    · rw [avoids_iff, hasOccurrence_pat210_iff]
      rintro ⟨a, b, c, hab, hbc, hcb_val, hba_val⟩
      obtain ⟨i, j, k, hij, hjk, rfl, rfl, rfl, hiℓ, hjℓ, hkℓ⟩ := hextract a b c hab hbc (by omega)
      rw [leftChild_lt_iff_of_ge_leadingZeroCount hZ hvalid hkℓ hjℓ] at hcb_val
      rw [leftChild_lt_iff_of_ge_leadingZeroCount hZ hvalid hjℓ hiℓ] at hba_val
      exact h210 ((hasOccurrence_pat210_iff σ).mpr ⟨i, j, k, hij, hjk, hcb_val, hba_val⟩)

/-- Disjointness/subset reformulation of Proposition 3. -/
theorem propZeros201_210_iff_disjoint_or_subset {n : ℕ} {σ : InversionSeq n}
    (h201 : Avoids σ pat201) (h210 : Avoids σ pat210)
    {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ) :
    (Avoids (leftChild σ Z hZ) pat201 ∧ Avoids (leftChild σ Z hZ) pat210) ↔
      Disjoint Z (trailingZeros σ) ∨ trailingZeros σ ⊆ Z := by
  rw [propZeros201_210 h201 h210 hZ, Finset.disjoint_iff_inter_eq_empty, Finset.inter_eq_right]

private def validZerosEquivOfEmpty {n : ℕ} {σ : InversionSeq n}
    (hR : ¬ (trailingZeros σ).Nonempty) :
    { Z : Finset (Fin n) //
        Z ⊆ zeros σ ∧ (Disjoint Z (trailingZeros σ) ∨ trailingZeros σ ⊆ Z) } ≃
      Finset (Fin (leadingZeroCount σ)) :=
  have hR_empty : trailingZeros σ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
  have hzeros_eq : zeros σ = leadingZeros σ := by
    rw [← leadingZeros_union_trailingZeros σ, hR_empty, Finset.union_empty]
  have hℓ_le : leadingZeroCount σ ≤ n := leadingZeroCount_le σ
  { toFun := fun Z ↦ Finset.univ.filter fun i : Fin (leadingZeroCount σ) ↦
      (⟨i.val, lt_of_lt_of_le i.isLt hℓ_le⟩ : Fin n) ∈ Z.1
    invFun := fun A ↦
      ⟨A.image fun i : Fin (leadingZeroCount σ) ↦ ⟨i.val, lt_of_lt_of_le i.isLt hℓ_le⟩,
        fun x hx ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          rw [hzeros_eq, leadingZeros_eq_filter_lt, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, i.isLt⟩,
        Or.inl (by rw [hR_empty]; exact Finset.disjoint_empty_right _)⟩
    left_inv := fun Z ↦ Subtype.ext (Finset.ext fun x ↦ by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hxZ ↦ ?_⟩
      have hxL : x ∈ leadingZeros σ := hzeros_eq ▸ Z.2.1 hxZ
      rw [leadingZeros_eq_filter_lt, Finset.mem_filter] at hxL
      exact ⟨⟨x.val, hxL.2⟩, hxZ, by ext; rfl⟩)
    right_inv := fun A ↦ Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨j, hj, hj_eq⟩ ↦ ?_, fun hi ↦ ⟨i, hi, rfl⟩⟩
      have hval : j.val = i.val := congrArg (fun x : Fin n ↦ x.val) hj_eq
      exact Fin.ext hval ▸ hj }

private def validZerosEquivOfNonempty {n : ℕ} {σ : InversionSeq n}
    (hR : (trailingZeros σ).Nonempty) :
    { Z : Finset (Fin n) //
        Z ⊆ zeros σ ∧ (Disjoint Z (trailingZeros σ) ∨ trailingZeros σ ⊆ Z) } ≃
      Finset (Fin (leadingZeroCount σ + 1)) :=
  let ℓ := leadingZeroCount σ
  have hℓ_lt : ℓ < n := leadingZeroCount_lt_of_trailingZeros_nonempty hR
  { toFun := fun Z ↦ Finset.univ.filter fun i : Fin (ℓ + 1) ↦
      if hi : i.val < ℓ then (⟨i.val, lt_trans hi hℓ_lt⟩ : Fin n) ∈ Z.1
      else trailingZeros σ ⊆ Z.1
    invFun := fun A ↦
      ⟨(A.filter fun i : Fin (ℓ + 1) ↦ i.val < ℓ).image
          (fun i : Fin (ℓ + 1) ↦ ⟨i.val, by omega⟩) ∪
          (if (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) ∈ A then trailingZeros σ else ∅),
        Finset.union_subset
          (fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact leadingZeros_subset_zeros σ (by
              rw [leadingZeros_eq_filter_lt, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
          (by split_ifs
              · exact trailingZeros_subset_zeros σ
              · exact Finset.empty_subset _),
        by
          by_cases hmem : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) ∈ A
          · right; simp [hmem]
          · left
            simp only [hmem, ↓reduceIte, Finset.union_empty, Finset.disjoint_left]
            intro x hx hxR
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            have hlt : ℓ < i.val := lt_of_mem_trailingZeros hxR
            have hi_lt := (Finset.mem_filter.mp hi).2; omega⟩
    left_inv := fun Z ↦ Subtype.ext (Finset.ext fun x ↦ by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, ⟨hi_mem, hi_lt⟩, hix⟩ | hxR)
        · rw [← hix]; simpa [hi_lt] using hi_mem
        · by_cases hsub : trailingZeros σ ⊆ Z.1
          · simp only [lt_irrefl, ↓reduceDIte, hsub, ↓reduceIte] at hxR; exact hsub hxR
          · simp only [lt_irrefl, ↓reduceDIte, hsub, ↓reduceIte] at hxR
            exact absurd hxR (Finset.notMem_empty _)
      · intro hxZ
        by_cases hx_lt : x.val < ℓ
        · left; refine ⟨⟨x.val, by omega⟩, ⟨?_, hx_lt⟩, by ext; rfl⟩; simp [hx_lt, hxZ]
        · right
          have hxR : x ∈ trailingZeros σ := by
            rw [trailingZeros_eq_filter_gt, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, lt_of_le_of_ne (by omega)
              (ne_leadingZeroCount_of_eq_zero (mem_zeros.mp (Z.2.1 hxZ))).symm,
              mem_zeros.mp (Z.2.1 hxZ)⟩
          have hsub : trailingZeros σ ⊆ Z.1 := Z.2.2.resolve_left (fun hd ↦
            Finset.disjoint_right.mp hd hxR hxZ)
          simp [hsub, hxR])
    right_inv := fun A ↦ Finset.ext fun i ↦ by
      rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
      by_cases hi : i.val < ℓ
      · simp only [hi, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        refine ⟨?_, fun hiA ↦ Or.inl ⟨i, ⟨hiA, hi⟩, by ext; rfl⟩⟩
        rintro (⟨j, ⟨hjA, _⟩, hj_eq⟩ | hR)
        · have hval : j.val = i.val := congrArg (fun x : Fin n ↦ x.val) hj_eq
          exact Fin.ext hval ▸ hjA
        · split_ifs at hR
          · have hlt : ℓ < (⟨i.val, lt_trans hi hℓ_lt⟩ : Fin n).val :=
              lt_of_mem_trailingZeros hR
            dsimp only at hlt; omega
          · exact absurd hR (Finset.notMem_empty _)
      · have hi_lt' : i.val < ℓ + 1 := i.isLt
        have hi_eq : i = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by dsimp only; omega)
        subst hi_eq; simp only [lt_irrefl, ↓reduceDIte]
        refine ⟨fun hsub ↦ ?_, fun hmem ↦ by simp only [hmem, ↓reduceIte]; exact subset_union_right⟩
        by_contra hnot
        obtain ⟨r, hrR⟩ := hR
        have hr_mem := hsub hrR
        simp only [hnot, ↓reduceIte, union_empty, mem_image, mem_filter] at hr_mem
        obtain ⟨j, ⟨_, hj_lt⟩, hj_eq⟩ := hr_mem
        have hlt : ℓ < r.val := lt_of_mem_trailingZeros hrR
        have hval : j.val = r.val := congrArg Fin.val hj_eq
        omega }

/-- For `σ ∈ I_n(201, 210)`, the number of children of `σ` in the left-growing generating tree for
`I(201, 210)` equals `2 ^ label201_210 σ`. -/
theorem card_children201_210_eq {n : ℕ} {σ : InversionSeq n}
    (h201 : Avoids σ pat201) (h210 : Avoids σ pat210) :
    Nat.card { τ : InversionSeq (n + 1) //
        leftParent τ = σ ∧ Avoids τ pat201 ∧ Avoids τ pat210 } = 2 ^ label201_210 σ := by
  let e1 : { τ : InversionSeq (n + 1) //
        leftParent τ = σ ∧ Avoids τ pat201 ∧ Avoids τ pat210 } ≃
      { Z : Finset (Fin n) //
        Z ⊆ zeros σ ∧ (Disjoint Z (trailingZeros σ) ∨ trailingZeros σ ⊆ Z) } :=
    { toFun := fun τ ↦
        let Z := Finset.univ.filter fun i : Fin n ↦ (τ.1 i.succ).val = 1
        let h := leftChild_filter_eq τ.2.1
        ⟨Z, h.1, (propZeros201_210_iff_disjoint_or_subset h201 h210 h.1).mp
          (by rw [h.2]; exact τ.2.2)⟩
      invFun := fun Z ↦
        ⟨leftChild σ Z.1 Z.2.1, leftParent_leftChild σ Z.1 Z.2.1,
          (propZeros201_210_iff_disjoint_or_subset h201 h210 Z.2.1).mpr Z.2.2⟩
      left_inv := fun τ ↦ Subtype.ext (leftChild_filter_eq τ.2.1).2
      right_inv := fun Z ↦ Subtype.ext (Finset.ext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (leftChild_succ_eq_one_iff Z.2.1 i).trans
          ⟨fun h ↦ h.2, fun h ↦ ⟨mem_zeros.mp (Z.2.1 h), h⟩⟩) }
  rw [Nat.card_congr e1, label201_210_def]
  by_cases hR : (trailingZeros σ).Nonempty
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hR h),
      Nat.card_congr (validZerosEquivOfNonempty hR), Nat.card_eq_fintype_card,
      Fintype.card_finset, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hR), add_zero,
      Nat.card_congr (validZerosEquivOfEmpty hR), Nat.card_eq_fintype_card,
      Fintype.card_finset, Fintype.card_fin]

end PropZeros

/-! ### 3. Lemma 4: The succession rule `Ω_{201,210}` and isomorphism -/

section Omega201210

/-- The succession rule `Ω_{201,210}` from Section 3: `(0)` at the root, and
`(s) ⇝ (i)` for `i ∈ [1, s + 1]` together with `(i + 1)^{2^{s - i} - 1}` for `i ∈ [1, s - 1]`. -/
def omega201_210 : SuccessionRule ℕ where
  axiomLabel := 0
  children s :=
    (Finset.Icc 1 (s + 1)).val +
      (Finset.Icc 1 (s - 1)).val.bind fun i ↦ Multiset.replicate (2 ^ (s - i) - 1) (i + 1)

/-- Definitional unfolding of `omega201_210`. -/
theorem omega201_210_def :
    omega201_210 =
      { axiomLabel := 0
        children := fun s ↦
          (Finset.Icc 1 (s + 1)).val +
            (Finset.Icc 1 (s - 1)).val.bind
              fun i ↦ Multiset.replicate (2 ^ (s - i) - 1) (i + 1) } := by rfl

/-- Root label of `omega201_210`. -/
@[simp]
theorem omega201_210_axiomLabel : omega201_210.axiomLabel = 0 := by rfl

/-- Production multiset of `omega201_210` at label `s`. -/
@[simp]
theorem omega201_210_children (s : ℕ) :
    omega201_210.children s =
      (Finset.Icc 1 (s + 1)).val +
        (Finset.Icc 1 (s - 1)).val.bind fun i ↦ Multiset.replicate (2 ^ (s - i) - 1) (i + 1) := by
  rfl

/-- Production multiset of `omega201_210` at label `0`. -/
theorem omega201_210_children_zero : omega201_210.children 0 = {1} := by
  rw [omega201_210_children]; decide

/-- Multiplicity of label `ℓ` in `omega201_210.children s`. -/
theorem count_omega201_210_children (s ℓ : ℕ) :
    (omega201_210.children s).count ℓ =
      if ℓ = 1 then 1 else if 2 ≤ ℓ ∧ ℓ ≤ s + 1 then 2 ^ (s + 1 - ℓ) else 0 := by
  rw [omega201_210_children, Multiset.count_add, Multiset.count_bind]
  have h1 : (Finset.Icc 1 (s + 1)).val.count ℓ = if 1 ≤ ℓ ∧ ℓ ≤ s + 1 then 1 else 0 := by
    by_cases hℓ : 1 ≤ ℓ ∧ ℓ ≤ s + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hℓ h)]
      exact Multiset.count_eq_one_of_mem (Finset.Icc 1 (s + 1)).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr hℓ))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ), Multiset.count_eq_zero]
      simpa [Finset.mem_Icc] using hℓ
  have hsum : ((Finset.Icc 1 (s - 1)).val.map
      fun i ↦ (Multiset.replicate (2 ^ (s - i) - 1) (i + 1)).count ℓ).sum =
      ∑ i ∈ Finset.Icc 1 (s - 1), if ℓ = i + 1 then 2 ^ (s - i) - 1 else 0 := by
    rw [Finset.sum_eq_multiset_sum]; congr 1
    exact Multiset.map_congr rfl fun i _ ↦ by simp only [Multiset.count_replicate, eq_comm]
  have h2 : (∑ i ∈ Finset.Icc 1 (s - 1), if ℓ = i + 1 then 2 ^ (s - i) - 1 else 0) =
      if 2 ≤ ℓ ∧ ℓ ≤ s then 2 ^ (s + 1 - ℓ) - 1 else 0 := by
    by_cases hℓ : 2 ≤ ℓ ∧ ℓ ≤ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hℓ h)]
      rw [Finset.sum_eq_single (ℓ - 1)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : ℓ = ℓ - 1 + 1) h)]; congr 2; omega
      · intro i _ hne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hne)]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ)]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (show 2 ≤ ℓ ∧ ℓ ≤ s by omega) hℓ)]
  rw [h1, hsum, h2]
  split_ifs with h1' h2' h3' h4'
  all_goals try omega
  · have hpow : 1 ≤ 2 ^ (s + 1 - ℓ) := Nat.one_le_pow _ _ (by omega); omega
  · have heq : s + 1 - ℓ = 0 := by omega
    rw [heq, pow_zero]; rfl

private theorem sum_pow_two_sub_one (s : ℕ) :
    (s + 1) + ∑ i ∈ Finset.Icc 1 (s - 1), (2 ^ (s - i) - 1) = 2 ^ s := by
  induction s using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k _ ih1 =>
    have hsub : Finset.Icc 1 (k + 2 - 1) = insert 1 (Finset.Ico 2 (k + 2)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hshift : ∑ i ∈ Finset.Ico 2 (k + 2), (2 ^ (k + 2 - i) - 1) =
        ∑ j ∈ Finset.Icc 1 (k + 1 - 1), (2 ^ (k + 1 - j) - 1) :=
      Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [Finset.mem_Icc]; omega)
        (fun a ha b hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj
                       exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi; congr 2; omega)
    rw [hsub, Finset.sum_insert (by simp), hshift]
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ, mul_comm]
    rw [hsub1]; omega

/-- Total number of child labels produced from label `s` in `omega201_210` is `2 ^ s`. -/
theorem card_omega201_210_children (s : ℕ) : (omega201_210.children s).card = 2 ^ s := by
  rw [omega201_210_children, Multiset.card_add, Multiset.card_bind]
  have hmap : ((Finset.Icc 1 (s - 1)).val.map
      (Multiset.card ∘ fun i ↦ Multiset.replicate (2 ^ (s - i) - 1) (i + 1))).sum =
      ∑ i ∈ Finset.Icc 1 (s - 1), (2 ^ (s - i) - 1) := by
    rw [Finset.sum_eq_multiset_sum]; congr 1
    exact Multiset.map_congr rfl fun i _ ↦ by
      simp only [Function.comp_def, Multiset.card_replicate]
  have hcard_icc : (Finset.Icc 1 (s + 1)).val.card = s + 1 := by
    change (Finset.Icc 1 (s + 1)).card = s + 1; rw [Nat.card_Icc]; omega
  rw [hcard_icc, hmap, sum_pow_two_sub_one]

private def suffixFin (s m : ℕ) : Finset (Fin s) :=
  Finset.univ.filter fun j : Fin s ↦ m ≤ j.val

private def labelOfFinSubset (s : ℕ) (A : Finset (Fin s)) : ℕ :=
  if h : A.Nonempty then
    let m := (A.min' h).val
    if A = suffixFin s m then m + 1 else m + 2
  else s + 1

private theorem card_filter_ge_fin {s a : ℕ} :
    (Finset.univ.filter fun j : Fin s ↦ a ≤ j.val).card = s - a := by
  have himg : (Finset.univ.filter fun j : Fin s ↦ a ≤ j.val).image Fin.val = Finset.Ico a s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ ⟨hj, j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private theorem labelOfFinSubset_pos (s : ℕ) (A : Finset (Fin s)) :
    1 ≤ labelOfFinSubset s A ∧ labelOfFinSubset s A ≤ s + 1 := by
  dsimp only [labelOfFinSubset]
  split_ifs with hA heq
  · have hm := (A.min' hA).isLt; omega
  · have hm := (A.min' hA).isLt; omega
  · omega

private def labelOfFinSubsetEquivPowerset (s t : ℕ) (ht2 : 2 ≤ t) (hts : t ≤ s + 1) :
    (suffixFin s (t - 1)).powerset ≃ { A : Finset (Fin s) // labelOfFinSubset s A = t } :=
  let U := suffixFin s (t - 1)
  { toFun := fun B ↦
      if hB : B.1 = U then
        ⟨U, by
          dsimp only [labelOfFinSubset]
          by_cases htop : t = s + 1
          · have hUe : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
              have hle := (Finset.mem_filter.mp hj).2; have hlt := j.isLt; omega
            simp [hUe, htop]
          · let u0 : Fin s := ⟨t - 1, by omega⟩
            have hUne : U.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
            have hmin : (U.min' hUne).val = t - 1 :=
              congrArg Fin.val ((Finset.min'_eq_iff _ _ u0).mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
                  fun j hj ↦ Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2⟩)
            have heqU : U = suffixFin s (U.min' hUne).val := by rw [hmin]
            rw [dite_eq_left_of_eq_true (eq_true hUne),
              ite_eq_left_iff.mpr (fun h ↦ absurd heqU h), hmin]
            omega⟩
      else
        have hU_ne : U.Nonempty := by
          by_contra hUe
          rw [Finset.not_nonempty_iff_eq_empty] at hUe
          have hsub : B.1 ⊆ U := Finset.mem_powerset.mp B.2
          rw [hUe, Finset.subset_empty] at hsub
          exact hB (hsub.trans hUe.symm)
        have hts' : t ≤ s := by
          by_contra hgt
          obtain ⟨j, hj⟩ := hU_ne
          have hle := (Finset.mem_filter.mp hj).2; have hlt := j.isLt; omega
        let m0 : Fin s := ⟨t - 2, by omega⟩
        ⟨insert m0 B.1, by
          have hne : (insert m0 B.1).Nonempty := Finset.insert_nonempty _ _
          have hmin : (insert m0 B.1).min' hne = m0 :=
            (Finset.min'_eq_iff _ _ m0).mpr ⟨Finset.mem_insert_self _ _, fun j hj ↦ by
              rcases Finset.mem_insert.mp hj with rfl | hjB
              · exact le_rfl
              · have hle := (Finset.mem_filter.mp ((Finset.mem_powerset.mp B.2) hjB)).2
                exact Fin.mk_le_mk.mpr (by omega)⟩
          have hm0_notU : m0 ∉ U := fun hm ↦ by
            have hle := (Finset.mem_filter.mp hm).2; dsimp only [m0] at hle; omega
          have hsuf : suffixFin s m0.val = insert m0 U := by
            ext j; simp only [suffixFin, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, U, Fin.ext_iff, m0]; omega
          have hne_suf : insert m0 B.1 ≠ suffixFin s ((insert m0 B.1).min' hne).val := by
            rw [hmin, hsuf]; intro heq_ins; apply hB; ext j
            have hj_mem := congrArg (j ∈ ·) heq_ins
            simp only [Finset.mem_insert] at hj_mem
            refine ⟨fun hjB ↦ Finset.mem_powerset.mp B.2 hjB, fun hjU ↦ ?_⟩
            rcases hj_mem.mpr (Or.inr hjU) with rfl | hjB
            · exact absurd hjU hm0_notU
            · exact hjB
          dsimp only [labelOfFinSubset]
          rw [dite_eq_left_of_eq_true (eq_true hne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne_suf), hmin]
          dsimp only [m0]; omega⟩
    invFun := fun A ↦ ⟨A.1 ∩ U, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    left_inv := fun B ↦ Subtype.ext (by
      dsimp only
      by_cases hB : B.1 = U
      · simp only [hB, ↓reduceDIte, Finset.inter_self]
      · simp only [hB, ↓reduceDIte]
        have hsub : B.1 ⊆ U := Finset.mem_powerset.mp B.2
        ext j
        rw [Finset.mem_inter, Finset.mem_insert]
        refine ⟨?_, fun hjB ↦ ⟨Or.inr hjB, hsub hjB⟩⟩
        rintro ⟨hj_ins, hjU⟩
        rcases hj_ins with hj_eq | hjB
        · have hj0 : j.val = t - 2 := congrArg Fin.val hj_eq
          have hj1 := (Finset.mem_filter.mp hjU).2
          omega
        · exact hjB)
    right_inv := fun A ↦ Subtype.ext (by
      have hA := A.2; dsimp only [labelOfFinSubset] at hA
      by_cases hAne : A.1.Nonempty
      · simp only [hAne, ↓reduceDIte] at hA
        split_ifs at hA with heq_suf
        · have hm_eq : (A.1.min' hAne).val = t - 1 := by omega
          have hAU : A.1 = U := heq_suf.trans (by simp [U, hm_eq])
          simp [hAU]
        · have hm_eq : (A.1.min' hAne).val = t - 2 := by omega
          have hne_inter : A.1 ∩ U ≠ U := by
            intro hinter; have hU_sub : U ⊆ A.1 := hinter ▸ Finset.inter_subset_left
            apply heq_suf; ext j
            simp only [suffixFin, Finset.mem_filter, Finset.mem_univ, true_and, hm_eq]
            refine ⟨fun hjA ↦ le_trans (Nat.le_of_eq hm_eq.symm)
                (Fin.mk_le_mk.mp (Finset.min'_le _ j hjA)), fun hj_ge ↦ ?_⟩
            rcases eq_or_lt_of_le hj_ge with hj_eq | hj_gt
            · exact (Fin.ext (hj_eq.symm.trans hm_eq.symm)) ▸ Finset.min'_mem A.1 hAne
            · exact hU_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          simp only [hne_inter, ↓reduceDIte]; ext j
          simp only [Finset.mem_insert, Finset.mem_inter, Fin.ext_iff]
          constructor
          · rintro (hj_eq | ⟨hjA, _⟩)
            · exact (Fin.ext (hj_eq.trans hm_eq.symm)) ▸ Finset.min'_mem A.1 hAne
            · exact hjA
          · intro hjA
            have hj_ge := hm_eq ▸ Fin.mk_le_mk.mp (Finset.min'_le _ j hjA)
            rcases eq_or_lt_of_le hj_ge with hj_eq | hj_gt
            · exact Or.inl hj_eq.symm
            · exact Or.inr ⟨hjA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      · simp only [hAne, ↓reduceDIte] at hA
        have hAe : A.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
        have hUe : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
          have hle := (Finset.mem_filter.mp hj).2; have hlt := j.isLt; omega
        simp [hAe, hUe]) }

private theorem card_labelOfFinSubset (s t : ℕ) :
    Nat.card { A : Finset (Fin s) // labelOfFinSubset s A = t } =
      (omega201_210.children s).count t := by
  rw [count_omega201_210_children]
  by_cases h1 : t = 1
  · subst h1; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have huniq : Unique { A : Finset (Fin s) // labelOfFinSubset s A = 1 } :=
      { default := ⟨Finset.univ, by
          dsimp only [labelOfFinSubset]
          by_cases hs : s = 0
          · subst hs; simp
          · let z0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs⟩
            have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨z0, Finset.mem_univ _⟩
            have hmin : ((Finset.univ : Finset (Fin s)).min' hne).val = 0 :=
              le_antisymm (Fin.mk_le_mk.mp (Finset.min'_le _ z0 (Finset.mem_univ _)))
                (Nat.zero_le _)
            have heq : (Finset.univ : Finset (Fin s)) = suffixFin s 0 := by ext j; simp [suffixFin]
            simp only [hne, ↓reduceDIte, hmin]
            rw [← heq]
            simp⟩
        uniq := fun ⟨A, hA⟩ ↦ Subtype.ext (by
          dsimp only [labelOfFinSubset] at hA
          by_cases hne : A.Nonempty
          · simp only [hne, ↓reduceDIte] at hA
            split_ifs at hA with heq
            · have hm0 : (A.min' hne).val = 0 := by omega
              change A = Finset.univ
              rw [heq, hm0]; ext j; simp [suffixFin]
            · omega
          · simp only [hne, ↓reduceDIte] at hA
            have hs0 : s = 0 := by omega
            subst hs0; exact Finset.eq_empty_of_isEmpty _) }
    exact Nat.card_unique
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases hrng : 2 ≤ t ∧ t ≤ s + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrng h),
        ← Nat.card_congr (labelOfFinSubsetEquivPowerset s t hrng.1 hrng.2),
        Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]
      dsimp only [suffixFin]; rw [card_filter_ge_fin]; congr 1; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrng)]
      exact @Nat.card_of_isEmpty _ ⟨fun ⟨A, hA⟩ ↦ by have := labelOfFinSubset_pos s A; omega⟩

private theorem leadingZeroCount_leftChild_eq_of {n : ℕ} {σ : InversionSeq n}
    {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ) {k : ℕ} (hk : k ≤ n)
    (hbelow : ∀ r : Fin n, r.val < k → (σ r).val = 0 ∧ r ∉ Z)
    (hat : ∀ hkn : k < n, 0 < (σ ⟨k, hkn⟩).val ∨ (⟨k, hkn⟩ : Fin n) ∈ Z) :
    leadingZeroCount (leftChild σ Z hZ) = k + 1 := by
  let τ := leftChild σ Z hZ
  have hLτ : leadingZeros τ = Finset.univ.filter fun j : Fin (n + 1) ↦ j.val < k + 1 := by
    ext j; rw [mem_leadingZeros, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    constructor
    · intro hj; by_contra hge
      have hkn : k < n := by omega
      have h0 : (leftChild σ Z hZ (⟨k, hkn⟩ : Fin n).succ).val = 0 :=
        hj _ (Fin.mk_le_mk.mpr (by simp; omega))
      rcases hat hkn with hpos | hkZ
      · rw [leftChild_succ_of_pos hZ hpos] at h0; omega
      · rw [(leftChild_succ_eq_one_iff hZ _).mpr ⟨mem_zeros.mp (hZ hkZ), hkZ⟩] at h0; omega
    · intro hj u huj
      cases u using Fin.cases with
      | zero => exact leftChild_zero σ Z hZ
      | succ r =>
        have hlt : r.succ.val ≤ j.val := huj
        exact (leftChild_succ_eq_zero_iff hZ r).mpr (hbelow r (by simp at hlt; omega))
  rw [leadingZeroCount_def, hLτ, card_filter_lt_fin (by omega)]

private theorem trailingZeros_leftChild_nonempty_iff {n : ℕ} {σ : InversionSeq n}
    {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ) {k : ℕ}
    (hℓ : leadingZeroCount (leftChild σ Z hZ) = k + 1) :
    (trailingZeros (leftChild σ Z hZ)).Nonempty ↔
      ∃ r : Fin n, k < r.val ∧ (σ r).val = 0 ∧ r ∉ Z := by
  constructor
  · rintro ⟨j, hj⟩
    rw [trailingZeros_eq_filter_gt, Finset.mem_filter, hℓ] at hj
    cases j using Fin.cases with
    | zero => simp at hj
    | succ r =>
      have hr_gt : k + 1 < r.succ.val := hj.2.1
      exact ⟨r, by simp at hr_gt; omega, (leftChild_succ_eq_zero_iff hZ r).mp hj.2.2⟩
  · rintro ⟨r, hr_gt, hr0, hrZ⟩
    refine ⟨r.succ, ?_⟩
    rw [trailingZeros_eq_filter_gt, Finset.mem_filter, hℓ]
    exact ⟨Finset.mem_univ _, by simp; omega, (leftChild_succ_eq_zero_iff hZ r).mpr ⟨hr0, hrZ⟩⟩

private theorem label201_210_leftChild_of_empty {n : ℕ} {σ : InversionSeq n}
    (hR : ¬ (trailingZeros σ).Nonempty) {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ) :
    label201_210 (leftChild σ Z hZ) =
      labelOfFinSubset (leadingZeroCount σ)
        (validZerosEquivOfEmpty hR ⟨Z, hZ, Or.inl (by
          rw [Finset.not_nonempty_iff_eq_empty.mp hR]; exact Finset.disjoint_empty_right _)⟩) := by
  let ℓ := leadingZeroCount σ
  have hℓ_le : ℓ ≤ n := leadingZeroCount_le σ
  have hzeros_eq : zeros σ = leadingZeros σ := by
    rw [← leadingZeros_union_trailingZeros σ, Finset.not_nonempty_iff_eq_empty.mp hR,
      Finset.union_empty]
  set A : Finset (Fin ℓ) :=
    validZerosEquivOfEmpty hR ⟨Z, hZ, Or.inl (by
      rw [Finset.not_nonempty_iff_eq_empty.mp hR]; exact Finset.disjoint_empty_right _)⟩
  have hA_mem : ∀ i : Fin ℓ, i ∈ A ↔ (⟨i.val, lt_of_lt_of_le i.isLt hℓ_le⟩ : Fin n) ∈ Z :=
    fun i ↦ by simp [A, validZerosEquivOfEmpty]
  by_cases hAne : A.Nonempty
  · let m := A.min' hAne
    have hm_mem : (⟨m.val, lt_of_lt_of_le m.isLt hℓ_le⟩ : Fin n) ∈ Z :=
      (hA_mem m).mp (Finset.min'_mem A hAne)
    have hℓτ : leadingZeroCount (leftChild σ Z hZ) = m.val + 1 :=
      leadingZeroCount_leftChild_eq_of hZ (le_of_lt (lt_of_lt_of_le m.isLt hℓ_le))
        (fun r hr ↦ ⟨val_eq_zero_of_lt_leadingZeroCount (lt_trans hr m.isLt), fun hrZ ↦ by
          have hle : m ≤ ⟨r.val, lt_trans hr m.isLt⟩ :=
            Finset.min'_le A _ ((hA_mem ⟨r.val, lt_trans hr m.isLt⟩).mpr hrZ)
          have hlev : m.val ≤ r.val := hle; omega⟩)
        (fun _ ↦ Or.inr hm_mem)
    have hRτ_iff : (trailingZeros (leftChild σ Z hZ)).Nonempty ↔ A ≠ suffixFin ℓ m.val := by
      rw [trailingZeros_leftChild_nonempty_iff hZ hℓτ]
      constructor
      · rintro ⟨r, hr_gt, hr0, hrZ⟩ heq
        have hrL : r ∈ leadingZeros σ := hzeros_eq ▸ mem_zeros.mpr hr0
        rw [leadingZeros_eq_filter_lt, Finset.mem_filter] at hrL
        exact hrZ ((hA_mem ⟨r.val, hrL.2⟩).mp (heq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_of_lt hr_gt⟩))
      · intro hne
        have hsub : A ⊆ suffixFin ℓ m.val := fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mp (Finset.min'_le A i hi)⟩
        obtain ⟨i, hi_suf, hiA⟩ := Finset.not_subset.mp fun hsup ↦
          hne (Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card hsup))
        have hi_ge := (Finset.mem_filter.mp hi_suf).2
        have hi_gt : m.val < i.val := lt_of_le_of_ne hi_ge fun heq ↦
          hiA (Fin.ext heq.symm ▸ Finset.min'_mem A hAne)
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hℓ_le⟩, hi_gt,
          val_eq_zero_of_lt_leadingZeroCount i.isLt, fun hrZ ↦ hiA ((hA_mem i).mpr hrZ)⟩
    rw [label201_210_def, hℓτ, labelOfFinSubset, dite_eq_left_of_eq_true (eq_true hAne)]
    by_cases heq : A = suffixFin ℓ m.val
    · have hRτ : ¬ (trailingZeros (leftChild σ Z hZ)).Nonempty :=
        fun h ↦ (hRτ_iff.mp h) heq
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hRτ), add_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
    · have hRτ : (trailingZeros (leftChild σ Z hZ)).Nonempty := hRτ_iff.mpr heq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hRτ h), ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    have hZ_empty : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hxZ ↦ by
      have hxL : x ∈ leadingZeros σ := hzeros_eq ▸ hZ hxZ
      rw [leadingZeros_eq_filter_lt, Finset.mem_filter] at hxL
      have hxA := (hA_mem ⟨x.val, hxL.2⟩).mpr hxZ; rw [hAe] at hxA
      exact Finset.notMem_empty _ hxA
    have hℓτ : leadingZeroCount (leftChild σ Z hZ) = ℓ + 1 :=
      leadingZeroCount_leftChild_eq_of hZ hℓ_le
        (fun r hr ↦ ⟨val_eq_zero_of_lt_leadingZeroCount hr,
          by rw [hZ_empty]; exact Finset.notMem_empty _⟩)
        (fun hℓ_lt ↦ Or.inl (pos_at_leadingZeroCount hℓ_lt))
    have hRτ : ¬ (trailingZeros (leftChild σ Z hZ)).Nonempty := by
      rw [trailingZeros_leftChild_nonempty_iff hZ hℓτ]
      rintro ⟨r, hr_gt, hr0, _⟩
      have hrL : r ∈ leadingZeros σ := hzeros_eq ▸ mem_zeros.mpr hr0
      rw [leadingZeros_eq_filter_lt, Finset.mem_filter] at hrL; omega
    simp [label201_210_def, hℓτ, hRτ, labelOfFinSubset, hAne, ℓ]

private theorem label201_210_leftChild_of_nonempty {n : ℕ} {σ : InversionSeq n}
    (hR : (trailingZeros σ).Nonempty) {Z : Finset (Fin n)} (hZ : Z ⊆ zeros σ)
    (hvalid : Disjoint Z (trailingZeros σ) ∨ trailingZeros σ ⊆ Z) :
    label201_210 (leftChild σ Z hZ) =
      labelOfFinSubset (leadingZeroCount σ + 1)
        (validZerosEquivOfNonempty hR ⟨Z, hZ, hvalid⟩) := by
  let ℓ := leadingZeroCount σ
  have hℓ_lt : ℓ < n := leadingZeroCount_lt_of_trailingZeros_nonempty hR
  set A : Finset (Fin (ℓ + 1)) := validZerosEquivOfNonempty hR ⟨Z, hZ, hvalid⟩
  have hA_lt : ∀ i : Fin (ℓ + 1), (hi : i.val < ℓ) →
      (i ∈ A ↔ (⟨i.val, lt_trans hi hℓ_lt⟩ : Fin n) ∈ Z) := fun i hi ↦ by
    dsimp only [A, validZerosEquivOfNonempty]
    rw [Equiv.coe_fn_mk, Finset.mem_filter]
    have hi' : i.val < leadingZeroCount σ := hi
    simp only [Finset.mem_univ, true_and, dite_eq_left_of_eq_true (eq_true hi')]
  have hA_top : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) ∈ A ↔ trailingZeros σ ⊆ Z := by
    dsimp only [A, validZerosEquivOfNonempty]
    rw [Equiv.coe_fn_mk, Finset.mem_filter]
    dsimp only [ℓ]
    simp only [Finset.mem_univ, true_and, lt_irrefl, ↓reduceDIte]
  by_cases hZL : (A.filter fun i : Fin (ℓ + 1) ↦ i.val < ℓ).Nonempty
  · have hAne : A.Nonempty := ⟨hZL.choose, (Finset.mem_filter.mp hZL.choose_spec).1⟩
    let m := A.min' hAne
    have hm_lt : m.val < ℓ := by
      obtain ⟨j, hj⟩ := hZL; rw [Finset.mem_filter] at hj
      exact lt_of_le_of_lt (Fin.mk_le_mk.mp (Finset.min'_le A j hj.1)) hj.2
    have hm_mem : (⟨m.val, lt_trans hm_lt hℓ_lt⟩ : Fin n) ∈ Z :=
      (hA_lt m hm_lt).mp (Finset.min'_mem A hAne)
    have hℓτ : leadingZeroCount (leftChild σ Z hZ) = m.val + 1 :=
      leadingZeroCount_leftChild_eq_of hZ (le_of_lt (lt_trans hm_lt hℓ_lt))
        (fun r hr ↦ ⟨val_eq_zero_of_lt_leadingZeroCount (lt_trans hr hm_lt), fun hrZ ↦ by
          have hle : m ≤ ⟨r.val, lt_trans (lt_trans hr hm_lt) (Nat.lt_succ_self ℓ)⟩ :=
            Finset.min'_le A _ ((hA_lt _ (lt_trans hr hm_lt)).mpr hrZ)
          have hlev : m.val ≤ r.val := hle; omega⟩)
        (fun _ ↦ Or.inr hm_mem)
    have hRτ_iff : (trailingZeros (leftChild σ Z hZ)).Nonempty ↔ A ≠ suffixFin (ℓ + 1) m.val := by
      rw [trailingZeros_leftChild_nonempty_iff hZ hℓτ]
      constructor
      · rintro ⟨r, hr_gt, hr0, hrZ⟩ heq
        by_cases hr_lt : r.val < ℓ
        · exact hrZ ((hA_lt ⟨r.val, lt_trans hr_lt (Nat.lt_succ_self ℓ)⟩ hr_lt).mp
            (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hr_gt⟩))
        · have hrR : r ∈ trailingZeros σ := by
            rw [trailingZeros_eq_filter_gt, Finset.mem_filter]
            exact ⟨Finset.mem_univ _,
              lt_of_le_of_ne (by omega) (ne_leadingZeroCount_of_eq_zero hr0).symm, hr0⟩
          have htopA : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) ∈ A :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
          exact hrZ ((hA_top.mp htopA) hrR)
      · intro hne
        have hsub : A ⊆ suffixFin (ℓ + 1) m.val := fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mp (Finset.min'_le A i hi)⟩
        obtain ⟨i, hi_suf, hiA⟩ := Finset.not_subset.mp fun hsup ↦
          hne (Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card hsup))
        have hi_gt : m.val < i.val := lt_of_le_of_ne (Finset.mem_filter.mp hi_suf).2
          fun heq ↦ hiA (Fin.ext heq.symm ▸ Finset.min'_mem A hAne)
        by_cases hi_lt : i.val < ℓ
        · exact ⟨⟨i.val, lt_trans hi_lt hℓ_lt⟩, hi_gt,
            val_eq_zero_of_lt_leadingZeroCount hi_lt, fun hrZ ↦ hiA ((hA_lt i hi_lt).mpr hrZ)⟩
        · have hi_lt' : i.val < ℓ + 1 := i.isLt
          have hi_eq : i = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by dsimp only; omega)
          have hdisj : Disjoint Z (trailingZeros σ) :=
            hvalid.resolve_right (fun hsubZ ↦ hiA (hi_eq ▸ hA_top.mpr hsubZ))
          obtain ⟨r, hrR⟩ := hR
          have hr_gt : ℓ < r.val := lt_of_mem_trailingZeros hrR
          exact ⟨r, lt_trans hm_lt hr_gt, mem_zeros.mp (trailingZeros_subset_zeros σ hrR),
            Finset.disjoint_right.mp hdisj hrR⟩
    rw [label201_210_def, hℓτ, labelOfFinSubset, dite_eq_left_of_eq_true (eq_true hAne)]
    by_cases heq : A = suffixFin (ℓ + 1) m.val
    · have hRτ : ¬ (trailingZeros (leftChild σ Z hZ)).Nonempty :=
        fun h ↦ (hRτ_iff.mp h) heq
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hRτ), add_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
    · have hRτ : (trailingZeros (leftChild σ Z hZ)).Nonempty := hRτ_iff.mpr heq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hRτ h), ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
  · have hZL_empty : (A.filter fun i : Fin (ℓ + 1) ↦ i.val < ℓ) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hZL
    have hnotZ_lt : ∀ r : Fin n, r.val < ℓ → r ∉ Z := fun r hr hrZ ↦ by
      have hrA := (hA_lt ⟨r.val, by omega⟩ hr).mpr hrZ
      have hm : (⟨r.val, by omega⟩ : Fin (ℓ + 1)) ∈
          A.filter fun i : Fin (ℓ + 1) ↦ i.val < ℓ := Finset.mem_filter.mpr ⟨hrA, hr⟩
      rw [hZL_empty] at hm; exact Finset.notMem_empty _ hm
    have hℓτ : leadingZeroCount (leftChild σ Z hZ) = ℓ + 1 :=
      leadingZeroCount_leftChild_eq_of hZ (le_of_lt hℓ_lt)
        (fun r hr ↦ ⟨val_eq_zero_of_lt_leadingZeroCount hr, hnotZ_lt r hr⟩)
        (fun _ ↦ Or.inl (pos_at_leadingZeroCount hℓ_lt))
    rcases hvalid with hdisj | hsub
    · have htop_not : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) ∉ A := fun hmem ↦
        let ⟨r, hrR⟩ := hR; Finset.disjoint_right.mp hdisj hrR (hA_top.mp hmem hrR)
      have hAe : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        by_cases hi_lt : i.val < ℓ
        · have hm : i ∈ A.filter fun j : Fin (ℓ + 1) ↦ j.val < ℓ :=
            Finset.mem_filter.mpr ⟨hi, hi_lt⟩
          rw [hZL_empty] at hm; exact Finset.notMem_empty _ hm
        · have hi_lt' : i.val < ℓ + 1 := i.isLt
          have hi_eq : i = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by dsimp only; omega)
          exact htop_not (hi_eq ▸ hi)
      have hRτ : (trailingZeros (leftChild σ Z hZ)).Nonempty := by
        rw [trailingZeros_leftChild_nonempty_iff hZ hℓτ]
        obtain ⟨r, hrR⟩ := hR
        exact ⟨r, lt_of_mem_trailingZeros hrR, mem_zeros.mp (trailingZeros_subset_zeros σ hrR),
          Finset.disjoint_right.mp hdisj hrR⟩
      simp [label201_210_def, hℓτ, hRτ, labelOfFinSubset, hAe, ℓ]
    · have htop_mem : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) ∈ A := hA_top.mpr hsub
      have hAsing : A = {(⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1))} := by
        ext i; simp only [Finset.mem_singleton]
        refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ htop_mem⟩
        by_cases hi_lt : i.val < ℓ
        · have hm : i ∈ A.filter fun j : Fin (ℓ + 1) ↦ j.val < ℓ :=
            Finset.mem_filter.mpr ⟨hi, hi_lt⟩
          rw [hZL_empty] at hm; exact absurd hm (Finset.notMem_empty _)
        · have hi_lt' : i.val < ℓ + 1 := i.isLt
          exact Fin.ext (by dsimp only; omega)
      have hRτ : ¬ (trailingZeros (leftChild σ Z hZ)).Nonempty := by
        rw [trailingZeros_leftChild_nonempty_iff hZ hℓτ]
        rintro ⟨r, hr_gt, hr0, hrZ⟩
        exact hrZ (hsub (by rw [trailingZeros_eq_filter_gt, Finset.mem_filter]
                            exact ⟨Finset.mem_univ _, hr_gt, hr0⟩))
      have hAne : A.Nonempty := ⟨_, htop_mem⟩
      have hmin : (A.min' hAne).val = ℓ := congrArg Fin.val ((Finset.min'_eq_iff _ _ _).mpr
        ⟨htop_mem, fun j hj ↦ by rw [hAsing, Finset.mem_singleton] at hj; rw [hj]⟩)
      have hsuf : A = suffixFin (ℓ + 1) (A.min' hAne).val := by
        rw [hmin, hAsing]; ext i
        simp only [Finset.mem_singleton, suffixFin, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff]; omega
      rw [label201_210_def, hℓτ, ite_eq_right_iff.mpr (fun h ↦ absurd h hRτ), add_zero,
        labelOfFinSubset, dite_eq_left_of_eq_true (eq_true hAne),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsuf h), hmin]

/-- **Lemma 4 (`isGeneratingTree_omega201_210`)**: The left-growing generating tree for
`I(201, 210)` is described by `omega201_210` via the label `σ ↦ label201_210 σ`. -/
theorem isGeneratingTree_omega201_210 :
    IsGeneratingTree omega201_210
      (fun n ↦ {σ : InversionSeq n // Avoids σ pat201 ∧ Avoids σ pat210})
      ⟨emptySeq, avoids_emptySeq (by decide), avoids_emptySeq (by decide)⟩
      (fun τ ↦ ⟨leftParent τ.1, avoids_leftParent_pat201 τ.2.1, avoids_leftParent_pat210 τ.2.2⟩)
      (fun σ ↦ label201_210 σ.1) := by
  rw [isGeneratingTree_iff]
  refine ⟨fun x ↦ Subtype.ext (eq_emptySeq x.1), label201_210_emptySeq, fun {n} σ t ↦ ?_⟩
  let e1 : { y : {τ : InversionSeq (n + 1) // Avoids τ pat201 ∧ Avoids τ pat210} //
        (⟨leftParent y.1, avoids_leftParent_pat201 y.2.1, avoids_leftParent_pat210 y.2.2⟩ :
          {s : InversionSeq n // Avoids s pat201 ∧ Avoids s pat210}) = σ ∧
          label201_210 y.1 = t } ≃
      { Z : { Z : Finset (Fin n) //
          Z ⊆ zeros σ.1 ∧ (Disjoint Z (trailingZeros σ.1) ∨ trailingZeros σ.1 ⊆ Z) } //
        label201_210 (leftChild σ.1 Z.1 Z.2.1) = t } :=
    { toFun := fun y ↦
        let Z := Finset.univ.filter fun i : Fin n ↦ (y.1.1 i.succ).val = 1
        let h := leftChild_filter_eq (congrArg Subtype.val y.2.1)
        ⟨⟨Z, h.1, (propZeros201_210_iff_disjoint_or_subset σ.2.1 σ.2.2 h.1).mp
          (by rw [h.2]; exact y.1.2)⟩, by rw [h.2]; exact y.2.2⟩
      invFun := fun Z ↦
        ⟨⟨leftChild σ.1 Z.1.1 Z.1.2.1,
          (propZeros201_210_iff_disjoint_or_subset σ.2.1 σ.2.2 Z.1.2.1).mpr Z.1.2.2⟩,
          Subtype.ext (leftParent_leftChild σ.1 Z.1.1 Z.1.2.1), Z.2⟩
      left_inv := fun y ↦
        Subtype.ext (Subtype.ext (leftChild_filter_eq (congrArg Subtype.val y.2.1)).2)
      right_inv := fun Z ↦ Subtype.ext (Subtype.ext (Finset.ext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (leftChild_succ_eq_one_iff Z.1.2.1 i).trans
          ⟨fun h ↦ h.2, fun h ↦ ⟨mem_zeros.mp (Z.1.2.1 h), h⟩⟩)) }
  rw [Nat.card_congr e1, label201_210_def]
  by_cases hR : (trailingZeros σ.1).Nonempty
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hR h)]
    let e2 : { Z : { Z : Finset (Fin n) //
          Z ⊆ zeros σ.1 ∧ (Disjoint Z (trailingZeros σ.1) ∨ trailingZeros σ.1 ⊆ Z) } //
          label201_210 (leftChild σ.1 Z.1 Z.2.1) = t } ≃
        { A : Finset (Fin (leadingZeroCount σ.1 + 1)) //
          labelOfFinSubset (leadingZeroCount σ.1 + 1) A = t } :=
      { toFun := fun Z ↦
          ⟨validZerosEquivOfNonempty hR Z.1,
            by rw [← label201_210_leftChild_of_nonempty hR Z.1.2.1 Z.1.2.2]; exact Z.2⟩
        invFun := fun A ↦
          ⟨(validZerosEquivOfNonempty hR).symm A.1, by
            rw [label201_210_leftChild_of_nonempty hR _
                ((validZerosEquivOfNonempty hR).symm A.1).2.2,
              (validZerosEquivOfNonempty hR).apply_symm_apply]
            exact A.2⟩
        left_inv := fun Z ↦ Subtype.ext ((validZerosEquivOfNonempty hR).left_inv Z.1)
        right_inv := fun A ↦ Subtype.ext ((validZerosEquivOfNonempty hR).right_inv A.1) }
    rw [Nat.card_congr e2, card_labelOfFinSubset]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hR), add_zero]
    let e2 : { Z : { Z : Finset (Fin n) //
          Z ⊆ zeros σ.1 ∧ (Disjoint Z (trailingZeros σ.1) ∨ trailingZeros σ.1 ⊆ Z) } //
          label201_210 (leftChild σ.1 Z.1 Z.2.1) = t } ≃
        { A : Finset (Fin (leadingZeroCount σ.1)) //
          labelOfFinSubset (leadingZeroCount σ.1) A = t } :=
      { toFun := fun Z ↦
          ⟨validZerosEquivOfEmpty hR Z.1,
            by rw [← label201_210_leftChild_of_empty hR Z.1.2.1]; exact Z.2⟩
        invFun := fun A ↦
          ⟨(validZerosEquivOfEmpty hR).symm A.1, by
            rw [label201_210_leftChild_of_empty hR,
              (validZerosEquivOfEmpty hR).apply_symm_apply]
            exact A.2⟩
        left_inv := fun Z ↦ Subtype.ext ((validZerosEquivOfEmpty hR).left_inv Z.1)
        right_inv := fun A ↦ Subtype.ext ((validZerosEquivOfEmpty hR).right_inv A.1) }
    rw [Nat.card_congr e2, card_labelOfFinSubset]

end Omega201210

end Papers.arxiv_2411_05726

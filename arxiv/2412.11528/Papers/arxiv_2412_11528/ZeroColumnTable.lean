module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Water Cells in Compositions of 1s and 2s", arXiv:2412.11528,
   https://arxiv.org/abs/2412.11528, DOI: https://doi.org/10.1080/00150517.2025.2513335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11528.ZeroColumnRecurrences
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

/-!
# Linear Recurrence for `w(n, 0)`, Table `wumd`, and Increasable Counts

This module completes Section 2.1's zero-column results from Hopkins and Tangboonduangjit
(`arXiv:2412.11528`, under standard Lean axioms):

- **Second bijection of Theorem `wum` (d)**: `wZeroEquivNonInc :
  2 W(n - 3, 0) ≃ W^j(n - 1, 0) ⊕ W(n - 4, 0)` (`n ≥ 4`), yielding `w_zero_linear_rec` and
  `w_zero_linear_rec_int` (`w(n, 0) = 2 w(n - 1, 0) - 2 w(n - 3, 0) + w(n - 4, 0)`).
- **Table `wumd`**: explicit `n = 6` verification of all counts and bijective pairs
  (`table_wumd_counts`, `table_wumd_inc_bij`, `table_wumd_nonInc_bij`).
- **Cardinality of `W^i(n, 0)` and `n = 0` erratum**: `card_wInc` and `card_wInc_eq_ceil`
  proving `|W^i(n, 0)| = ⌈n / 2⌉` for `n ≥ 1`, `card_wNonInc`, and counterexamples
  `card_wInc_zero_ne` / `card_wInc_zero_ne_ceil` at `n = 0`.

## Main declarations

- `Papers.arxiv_2412_11528.wZeroEquivNonInc`, `Papers.arxiv_2412_11528.w_zero_linear_rec`,
  `Papers.arxiv_2412_11528.w_zero_linear_rec_int`
- `Papers.arxiv_2412_11528.wSetOfList`,
  `Papers.arxiv_2412_11528.table_wumd_counts`, `Papers.arxiv_2412_11528.table_wumd_inc_bij`,
  `Papers.arxiv_2412_11528.table_wumd_nonInc_bij`
- `Papers.arxiv_2412_11528.card_wInc`, `Papers.arxiv_2412_11528.card_wInc_eq_ceil`,
  `Papers.arxiv_2412_11528.card_wNonInc`, `Papers.arxiv_2412_11528.card_wInc_zero`,
  `Papers.arxiv_2412_11528.card_wInc_zero_ne`, `Papers.arxiv_2412_11528.card_wInc_zero_ne_ceil`

## Source correspondence

- `HopTang25.tex`, Section 2.1 (`lines 289–340`, Theorem `wum`
  (d), Table `wumd`, and remark on `|W^i(n, 0)|`).

## Formalization Notes

- Boundary erratum (`HopTang25.tex`, `line 339`, `arXiv:2412.11528`): the remark claims
  `|W^i(n, 0)| = ⌈n / 2⌉` for the increasable subset `W^i(n, 0)` (which contains `(1^n)` and
  compositions ending in `(2, 1)`). This holds for every `n ≥ 1` (`card_wInc`,
  `card_wInc_eq_ceil`), but fails at `n = 0`: `(1^0) = () ∈ W^i(0, 0)` gives
  `|W^i(0, 0)| = 1 ≠ 0 = ⌈0 / 2⌉` (`card_wInc_zero_ne`, `card_wInc_zero_ne_ceil`).
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics

private def onesWSet (n : ℕ) : WSet n 0 :=
  ⟨BoundedComposition.ones n 2, by
    rw [waterCells_def, BoundedComposition.toComposition_ones, Composition.ones_blocks]
    exact waterCellsList_replicate_one n⟩

private noncomputable def mkWZeroSet {n : ℕ} (a b t : ℕ) (hsum : a + 2 * (b + 1) + t = n) :
    WSet n 0 :=
  (wZeroEquiv n).symm (Sum.inr ⟨(a, b, t), hsum⟩)

@[simp]
private lemma onesWSet_blocks (n : ℕ) :
    (onesWSet n).1.toComposition.blocks = List.replicate n 1 := by
  simp [onesWSet, BoundedComposition.toComposition_ones, Composition.ones_blocks]

@[simp]
private lemma mkWZeroSet_blocks {n : ℕ} (a b t : ℕ) (hsum : a + 2 * (b + 1) + t = n) :
    (mkWZeroSet a b t hsum).1.toComposition.blocks = wZeroBlocks a b t :=
  wZeroEquiv_symm_inr n a b t hsum

private lemma wZeroEquiv_onesWSet (m : ℕ) :
    wZeroEquiv m (onesWSet m) = Sum.inl () :=
  wZeroEquiv_ones m

private lemma wZeroEquiv_mkWZeroSet {m : ℕ} (a b t : ℕ) (hsum : a + 2 * (b + 1) + t = m) :
    wZeroEquiv m (mkWZeroSet a b t hsum) = Sum.inr ⟨(a, b, t), hsum⟩ := by
  rw [mkWZeroSet, (wZeroEquiv m).apply_symm_apply]

private noncomputable def wZeroEquivNonIncTo (n : ℕ) (hn : 4 ≤ n) :
    WSet (n - 3) 0 ⊕ WSet (n - 3) 0 → WNonInc (n - 1) ⊕ WSet (n - 4) 0
  | Sum.inl c =>
    match wZeroEquiv (n - 3) c with
    | Sum.inl () => Sum.inr (onesWSet (n - 4))
    | Sum.inr ⟨(a, b, t + 1), hsum⟩ => Sum.inr (mkWZeroSet a b t (by dsimp at hsum ⊢; omega))
    | Sum.inr ⟨(a, b, 0), hsum⟩ =>
      Sum.inl ⟨mkWZeroSet a (b + 1) 0 (by dsimp at hsum ⊢; omega), by
        rw [mkWZeroSet, isWInc_wZeroBlocks_iff]
        omega⟩
  | Sum.inr c =>
    match wZeroEquiv (n - 3) c with
    | Sum.inl () =>
      Sum.inl ⟨mkWZeroSet (n - 3) 0 0 (by dsimp; omega), by
        rw [mkWZeroSet, isWInc_wZeroBlocks_iff]
        omega⟩
    | Sum.inr ⟨(a, b, t), hsum⟩ =>
      Sum.inl ⟨mkWZeroSet a b (t + 2) (by dsimp at hsum ⊢; omega), by
        rw [mkWZeroSet, isWInc_wZeroBlocks_iff]
        omega⟩

private noncomputable def wZeroEquivNonIncInv (n : ℕ) (hn : 4 ≤ n) :
    WNonInc (n - 1) ⊕ WSet (n - 4) 0 → WSet (n - 3) 0 ⊕ WSet (n - 3) 0
  | Sum.inl ⟨d, hd⟩ =>
    match h : wZeroEquiv (n - 1) d with
    | Sum.inl () => absurd ((wZeroEquiv_eq_inl_iff d).mp h) (fun h1 ↦ hd (Or.inl h1))
    | Sum.inr ⟨(a, b, 0), hsum⟩ =>
      match b with
      | 0 => Sum.inr (onesWSet (n - 3))
      | b' + 1 => Sum.inl (mkWZeroSet a b' 0 (by dsimp at hsum ⊢; omega))
    | Sum.inr ⟨(a, b, 1), hsum⟩ =>
      absurd ((isWInc_wZeroBlocks_iff hsum).mpr rfl) (by
        have hd' : d = (wZeroEquiv (n - 1)).symm (Sum.inr ⟨(a, b, 1), hsum⟩) :=
          (wZeroEquiv (n - 1)).eq_symm_apply.mpr h
        rwa [← hd'])
    | Sum.inr ⟨(a, b, t' + 2), hsum⟩ => Sum.inr (mkWZeroSet a b t' (by dsimp at hsum ⊢; omega))
  | Sum.inr d =>
    match wZeroEquiv (n - 4) d with
    | Sum.inl () => Sum.inl (onesWSet (n - 3))
    | Sum.inr ⟨(a, b, t), hsum⟩ => Sum.inl (mkWZeroSet a b (t + 1) (by dsimp at hsum ⊢; omega))

private lemma wZeroEquivNonIncInv_inl_mkWZeroSet (n : ℕ) (hn : 4 ≤ n) (a b t : ℕ)
    (hsum : a + 2 * (b + 1) + t = n - 1) (hd : ¬ IsWInc (mkWZeroSet a b t hsum)) :
    wZeroEquivNonIncInv n hn (Sum.inl ⟨mkWZeroSet a b t hsum, hd⟩) =
      match t with
      | 0 =>
        match b with
        | 0 => Sum.inr (onesWSet (n - 3))
        | b' + 1 => Sum.inl (mkWZeroSet a b' 0 (by omega))
      | 1 => absurd ((mkWZeroSet a b 1 hsum).2) (fun _ ↦ False.elim (by
          apply hd
          rw [mkWZeroSet, isWInc_wZeroBlocks_iff]))
      | t' + 2 => Sum.inr (mkWZeroSet a b t' (by omega)) := by
  dsimp [wZeroEquivNonIncInv]
  split
  · rename_i h1
    rw [wZeroEquiv_mkWZeroSet] at h1
    cases h1
  · rename_i a₁ b₁ hsum₁ h1
    rw [wZeroEquiv_mkWZeroSet] at h1
    have hp := Sum.inr.inj h1
    have ha₁ : a = a₁ := congrArg (fun p ↦ p.1.1) hp
    have hb₁ : b = b₁ := congrArg (fun p ↦ p.1.2.1) hp
    have ht : t = 0 := congrArg (fun p ↦ p.1.2.2) hp
    subst ha₁ hb₁ ht
    cases b <;> rfl
  · rename_i a₁ b₁ hsum₁ h1
    rw [wZeroEquiv_mkWZeroSet] at h1
    have hp := Sum.inr.inj h1
    have ht : t = 1 := congrArg (fun p ↦ p.1.2.2) hp
    subst ht
    exfalso
    apply hd
    rw [mkWZeroSet, isWInc_wZeroBlocks_iff]
  · rename_i a₁ b₁ t₁ hsum₁ h1
    rw [wZeroEquiv_mkWZeroSet] at h1
    have hp := Sum.inr.inj h1
    have ha₁ : a = a₁ := congrArg (fun p ↦ p.1.1) hp
    have hb₁ : b = b₁ := congrArg (fun p ↦ p.1.2.1) hp
    have ht : t = t₁ + 2 := congrArg (fun p ↦ p.1.2.2) hp
    subst ha₁ hb₁ ht
    rfl

/-- Second combinatorial bijection for Theorem `wum` (d): for `n ≥ 4`,
`2 W(n - 3, 0) ≃ W^j(n - 1, 0) ⊕ W(n - 4, 0)`. -/
noncomputable def wZeroEquivNonInc (n : ℕ) (hn : 4 ≤ n) :
    WSet (n - 3) 0 ⊕ WSet (n - 3) 0 ≃ WNonInc (n - 1) ⊕ WSet (n - 4) 0 where
  toFun := wZeroEquivNonIncTo n hn
  invFun := wZeroEquivNonIncInv n hn
  left_inv := fun
    | Sum.inl c => by
      have hc : c = (wZeroEquiv (n - 3)).symm (wZeroEquiv (n - 3) c) :=
        ((wZeroEquiv (n - 3)).symm_apply_apply c).symm
      rcases h : wZeroEquiv (n - 3) c with ⟨⟨⟩⟩ | ⟨⟨a, b, _ | t⟩, hsum⟩
      · dsimp [wZeroEquivNonIncTo, wZeroEquivNonIncInv]
        rw [h]
        dsimp only
        rw [wZeroEquiv_onesWSet (n - 4)]
        dsimp only
        congr 1
        rw [hc, h]
        apply Subtype.ext
        exact (wZeroEquiv_symm_inl (n - 3)).symm
      · dsimp only [wZeroEquivNonIncTo]
        rw [h]
        dsimp only
        rw [wZeroEquivNonIncInv_inl_mkWZeroSet]
        dsimp only
        congr 1
        rw [hc, h]
        rfl
      · dsimp [wZeroEquivNonIncTo, wZeroEquivNonIncInv]
        rw [h]
        dsimp only
        have hsum' : a + 2 * (b + 1) + t = n - 4 := by dsimp at hsum; omega
        rw [wZeroEquiv_mkWZeroSet a b t hsum']
        dsimp only
        congr 1
        rw [hc, h]
        rfl
    | Sum.inr c => by
      have hc : c = (wZeroEquiv (n - 3)).symm (wZeroEquiv (n - 3) c) :=
        ((wZeroEquiv (n - 3)).symm_apply_apply c).symm
      rcases h : wZeroEquiv (n - 3) c with ⟨⟨⟩⟩ | ⟨⟨a, b, t⟩, hsum⟩
      · dsimp only [wZeroEquivNonIncTo]
        rw [h]
        dsimp only
        rw [wZeroEquivNonIncInv_inl_mkWZeroSet]
        dsimp only
        congr 1
        rw [hc, h]
        apply Subtype.ext
        exact (wZeroEquiv_symm_inl (n - 3)).symm
      · dsimp only [wZeroEquivNonIncTo]
        rw [h]
        dsimp only
        rw [wZeroEquivNonIncInv_inl_mkWZeroSet]
        dsimp only
        congr 1
        rw [hc, h]
        rfl
  right_inv := fun
    | Sum.inl ⟨d, hd⟩ => by
      have hd_eq : d = (wZeroEquiv (n - 1)).symm (wZeroEquiv (n - 1) d) :=
        ((wZeroEquiv (n - 1)).symm_apply_apply d).symm
      rcases h : wZeroEquiv (n - 1) d with ⟨⟨⟩⟩ | ⟨⟨a, b, t⟩, hsum⟩
      · exact absurd ((wZeroEquiv_eq_inl_iff d).mp h) (fun h1 ↦ hd (Or.inl h1))
      · have hd' : d = mkWZeroSet a b t hsum := (wZeroEquiv (n - 1)).eq_symm_apply.mpr h
        have hsub : (⟨d, hd⟩ : WNonInc (n - 1)) = ⟨mkWZeroSet a b t hsum, hd' ▸ hd⟩ := by
          apply Subtype.ext; exact hd'
        rw [hsub, wZeroEquivNonIncInv_inl_mkWZeroSet]
        rcases t with _ | _ | t'
        · rcases b with _ | b'
          · dsimp [wZeroEquivNonIncTo]
            rw [wZeroEquiv_onesWSet (n - 3)]
            dsimp only
            congr 1
            apply Subtype.ext
            apply Subtype.ext
            apply BoundedComposition.ext_blocks
            simp only [mkWZeroSet_blocks]
            congr 1
            dsimp at hsum
            omega
          · dsimp [wZeroEquivNonIncTo]
            have hsum' : a + 2 * (b' + 1) + 0 = n - 3 := by dsimp at hsum; omega
            rw [wZeroEquiv_mkWZeroSet a b' 0 hsum']
        · exfalso
          apply hd
          rw [hd', mkWZeroSet, isWInc_wZeroBlocks_iff]
        · dsimp [wZeroEquivNonIncTo]
          have hsum' : a + 2 * (b + 1) + t' = n - 3 := by dsimp at hsum; omega
          rw [wZeroEquiv_mkWZeroSet a b t' hsum']
    | Sum.inr d => by
      have hd_eq : d = (wZeroEquiv (n - 4)).symm (wZeroEquiv (n - 4) d) :=
        ((wZeroEquiv (n - 4)).symm_apply_apply d).symm
      rcases h : wZeroEquiv (n - 4) d with ⟨⟨⟩⟩ | ⟨⟨a, b, t⟩, hsum⟩
      · dsimp [wZeroEquivNonIncInv, wZeroEquivNonIncTo]
        rw [h]
        dsimp only
        rw [wZeroEquiv_onesWSet (n - 3)]
        dsimp only
        congr 1
        rw [hd_eq, h]
        apply Subtype.ext
        exact (wZeroEquiv_symm_inl (n - 4)).symm
      · dsimp [wZeroEquivNonIncInv, wZeroEquivNonIncTo]
        rw [h]
        dsimp only
        have hsum' : a + 2 * (b + 1) + (t + 1) = n - 3 := by dsimp at hsum; omega
        rw [wZeroEquiv_mkWZeroSet a b (t + 1) hsum']
        dsimp only
        congr 1
        rw [hd_eq, h]
        rfl

/-- Linear recurrence for `w(n, 0)` in `ℕ`: `w(n, 0) + 2 w(n - 3, 0) = 2 w(n - 1, 0) + w(n - 4, 0)`
for `n ≥ 4`. -/
theorem w_zero_linear_rec {n : ℕ} (hn : 4 ≤ n) :
    w n 0 + 2 * w (n - 3) 0 = 2 * w (n - 1) 0 + w (n - 4) 0 := by
  have h1 := Fintype.card_congr (wZeroEquivInc n (by omega))
  have h2 := Fintype.card_congr (wZeroEquivNonInc n hn)
  rw [Fintype.card_sum, ← w_def, ← w_def] at h1
  rw [Fintype.card_sum, Fintype.card_sum, ← w_def, ← w_def] at h2
  have hpart := w_zero_eq_card_wInc_add_card_wNonInc (n - 1)
  omega

/-- Linear recurrence for `w(n, 0)` in `ℤ`: `w(n, 0) = 2 w(n - 1, 0) - 2 w(n - 3, 0) + w(n - 4, 0)`
for `n ≥ 4`. -/
theorem w_zero_linear_rec_int {n : ℕ} (hn : 4 ≤ n) :
    (w n 0 : ℤ) = 2 * w (n - 1) 0 - 2 * w (n - 3) 0 + w (n - 4) 0 := by
  have h := congrArg (Nat.cast (R := ℤ)) (w_zero_linear_rec hn)
  push_cast at h
  omega

/-- Construct a `WSet n 0` element from a validated `{1, 2}` block list of sum `n` and `0` water
cells. -/
@[expose] def wSetOfList {n : ℕ} (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n)
    (hw : waterCellsList l = 0) : WSet n 0 :=
  ⟨mkBoundedTwo l hl hsum, by rw [waterCells_def, blocks_mkBoundedTwo]; exact hw⟩

/-- Unfolding formula for `wSetOfList`. -/
theorem wSetOfList_def {n : ℕ} (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n)
    (hw : waterCellsList l = 0) :
    wSetOfList l hl hsum hw =
      ⟨mkBoundedTwo l hl hsum, by rw [waterCells_def, blocks_mkBoundedTwo]; exact hw⟩ :=
  rfl

private lemma wZeroEquivInc_symm_inl_eq {n : ℕ} (hn : 2 ≤ n) (d : WSet (n - 1) 0)
    (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n) (hw : waterCellsList l = 0)
    (hbl : d.1.toComposition.blocks ++ [1] = l) :
    (wZeroEquivInc n hn).symm (Sum.inl d) = wSetOfList l hl hsum hw := by
  apply Subtype.ext
  apply BoundedComposition.ext_blocks
  rw [wZeroEquivInc_symm_inl_blocks, hbl]
  rfl

private lemma wZeroEquivInc_symm_inr_eq {n : ℕ} (hn : 2 ≤ n) (d : WInc (n - 1))
    (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hsum : l.sum = n) (hw : waterCellsList l = 0)
    (hbl : d.1.1.toComposition.blocks.dropLast ++ [2] = l) :
    (wZeroEquivInc n hn).symm (Sum.inr d) = wSetOfList l hl hsum hw := by
  apply Subtype.ext
  apply BoundedComposition.ext_blocks
  rw [wZeroEquivInc_symm_inr_blocks, hbl]
  rfl

private lemma wZeroEquivNonInc_symm_inl_eq {n : ℕ} (hn : 4 ≤ n) (d : WNonInc (n - 1))
    (s : WSet (n - 3) 0 ⊕ WSet (n - 3) 0) (hs :
      match s with
      | Sum.inl c =>
        c.1 ≠ BoundedComposition.ones (n - 3) 2 ∧
          c.1.toComposition.blocks ++ [2] = d.1.1.toComposition.blocks
      | Sum.inr c =>
        (c.1 = BoundedComposition.ones (n - 3) 2 ∧
          c.1.toComposition.blocks ++ [2] = d.1.1.toComposition.blocks) ∨
        (c.1 ≠ BoundedComposition.ones (n - 3) 2 ∧
          c.1.toComposition.blocks ++ [1, 1] = d.1.1.toComposition.blocks)) :
    (wZeroEquivNonInc n hn).symm (Sum.inl d) = s := by
  rw [(wZeroEquivNonInc n hn).symm_apply_eq]
  rcases s with c | c
  · dsimp only at hs
    dsimp [wZeroEquivNonInc, wZeroEquivNonIncTo]
    rcases h : wZeroEquiv (n - 3) c with ⟨⟩ | ⟨⟨a, b, _ | t⟩, hsum⟩
    · exact absurd ((wZeroEquiv_eq_inl_iff c).mp h) hs.1
    · simp only
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      apply BoundedComposition.ext_blocks
      rw [wZeroEquiv_apply_inr_blocks h] at hs
      dsimp only at hs
      rw [mkWZeroSet_blocks, ← hs.2, wZeroBlocks_def, wZeroBlocks_def]
      simp [List.replicate_succ', List.append_assoc]
    · exfalso
      rw [wZeroEquiv_apply_inr_blocks h] at hs
      dsimp only at hs
      have hlen_d : d.1.1.toComposition.blocks =
          (List.replicate a 1 ++ List.replicate (b + 1) 2 ++ List.replicate t 1) ++ [1, 2] := by
        rw [← hs.2, wZeroBlocks_def]
        simp [List.replicate_succ', List.append_assoc]
      have hwc := d.1.2
      rw [waterCells_def, hlen_d] at hwc
      have hmid : ∀ x ∈ (List.replicate b 2 ++ List.replicate t 1 ++ [1]), x = 1 ∨ x = 2 := by
        intro x hx
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl <;> simp
      have hassoc : (List.replicate a 1 ++ List.replicate (b + 1) 2 ++
          List.replicate t 1) ++ [1, 2] =
          List.replicate a 1 ++ [2] ++ (List.replicate b 2 ++ List.replicate t 1 ++ [1]) ++
            [2] ++ List.replicate 0 1 := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hassoc, waterCellsList_bracket_two hmid] at hwc
      simp [List.count_append] at hwc
  · dsimp only at hs
    dsimp [wZeroEquivNonInc, wZeroEquivNonIncTo]
    rcases h : wZeroEquiv (n - 3) c with ⟨⟩ | ⟨⟨a, b, t⟩, hsum⟩
    · have h1 := (wZeroEquiv_eq_inl_iff c).mp h
      rcases hs with ⟨_, hbl⟩ | ⟨hne, _⟩
      · have hb : c.1.toComposition.blocks = List.replicate (n - 3) 1 := by
          simpa [BoundedComposition.toComposition_ones, Composition.ones_blocks] using
            congrArg (fun x : BoundedComposition (n - 3) 2 ↦ x.toComposition.blocks) h1
        rw [hb] at hbl
        simp only
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        apply BoundedComposition.ext_blocks
        rw [mkWZeroSet_blocks, ← hbl, wZeroBlocks_def]
        simp
      · exact absurd h1 hne
    · have hne : c.1 ≠ BoundedComposition.ones (n - 3) 2 := by
        intro h1
        have h2 := (wZeroEquiv_eq_inl_iff c).mpr h1
        rw [h] at h2
        simp at h2
      rcases hs with ⟨h1, _⟩ | ⟨_, hbl⟩
      · exact absurd h1 hne
      · simp only
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        apply BoundedComposition.ext_blocks
        rw [wZeroEquiv_apply_inr_blocks h] at hbl
        dsimp only at hbl
        rw [mkWZeroSet_blocks, ← hbl, wZeroBlocks_def, wZeroBlocks_def]
        have hrep : List.replicate (t + 2) 1 = List.replicate t 1 ++ [1, 1] := by
          rw [show t + 2 = (t + 1) + 1 by rfl, List.replicate_succ', List.replicate_succ']
          simp [List.append_assoc]
        rw [hrep, List.append_assoc, List.append_assoc]

private lemma wZeroEquivNonInc_symm_inr_eq {n : ℕ} (hn : 4 ≤ n) (d : WSet (n - 4) 0)
    (c : WSet (n - 3) 0) (hbl : d.1.toComposition.blocks ++ [1] = c.1.toComposition.blocks) :
    (wZeroEquivNonInc n hn).symm (Sum.inr d) = Sum.inl c := by
  rw [(wZeroEquivNonInc n hn).symm_apply_eq]
  dsimp [wZeroEquivNonInc, wZeroEquivNonIncTo]
  rcases h : wZeroEquiv (n - 3) c with ⟨⟩ | ⟨⟨a, b, _ | t⟩, hsum⟩
  · have h1 := (wZeroEquiv_eq_inl_iff c).mp h
    have hc : c.1.toComposition.blocks = List.replicate (n - 3) 1 := by
      simpa [BoundedComposition.toComposition_ones, Composition.ones_blocks] using
        congrArg (fun x : BoundedComposition (n - 3) 2 ↦ x.toComposition.blocks) h1
    rw [hc, show n - 3 = (n - 4) + 1 by omega, List.replicate_succ'] at hbl
    have hd : d.1.toComposition.blocks = List.replicate (n - 4) 1 :=
      List.append_cancel_right hbl
    congr 1
    apply Subtype.ext
    apply BoundedComposition.ext_blocks
    rw [hd, onesWSet_blocks]
  · exfalso
    rw [wZeroEquiv_apply_inr_blocks h] at hbl
    have hlast := congrArg List.getLast? hbl
    have h1 : (d.1.toComposition.blocks ++ [1]).getLast? = some 1 := List.getLast?_concat
    have h2 : (wZeroBlocks a b 0).getLast? = some 2 := by
      rw [wZeroBlocks_def]
      simp [List.replicate_succ']
    rw [h1, h2] at hlast
    simp at hlast
  · rw [wZeroEquiv_apply_inr_blocks h] at hbl
    have hrep : wZeroBlocks a b (t + 1) = wZeroBlocks a b t ++ [1] := by
      rw [wZeroBlocks_def, wZeroBlocks_def]
      simp [List.replicate_succ', List.append_assoc]
    rw [hrep] at hbl
    have hd : d.1.toComposition.blocks = wZeroBlocks a b t := List.append_cancel_right hbl
    congr 1
    apply Subtype.ext
    apply BoundedComposition.ext_blocks
    rw [hd, mkWZeroSet_blocks]

/-- Concrete counts in `Table wumd` for `n = 6`. -/
theorem table_wumd_counts :
    w 6 0 = 10 ∧ w 5 0 = 7 ∧ Fintype.card (WInc 5) = 3 ∧
      w 3 0 = 3 ∧ w 2 0 = 2 ∧ Fintype.card (WNonInc 5) = 4 := by
  have hw6 : w 6 0 = 10 := by rw [w_zero_eq_sq_div_four]; decide
  have hw5 : w 5 0 = 7 := by rw [w_zero_eq_sq_div_four]; decide
  have hw3 : w 3 0 = 3 := by rw [w_zero_eq_sq_div_four]; decide
  have hw2 : w 2 0 = 2 := by rw [w_zero_eq_sq_div_four]; decide
  have h1 := Fintype.card_congr (wZeroEquivInc 6 (by decide))
  rw [Fintype.card_sum, ← w_def, ← w_def] at h1
  simp only [Nat.reduceSub, hw6, hw5] at h1
  have hpart := w_zero_eq_card_wInc_add_card_wNonInc 5
  rw [hw5] at hpart
  omega

/-- Concrete `n = 6` verification of all `10` pairs in the first bijection
`W(6, 0) ↔ W(5, 0) ∪ W^i(5, 0)` of `Table wumd`. -/
theorem table_wumd_inc_bij :
    let e := (wZeroEquivInc 6 (by decide)).symm
    e (Sum.inl (wSetOfList [2, 2, 1] (by decide) (by decide) (by decide))) =
      wSetOfList [2, 2, 1, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (wSetOfList [2, 1, 1, 1] (by decide) (by decide) (by decide))) =
      wSetOfList [2, 1, 1, 1, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (wSetOfList [1, 2, 2] (by decide) (by decide) (by decide))) =
      wSetOfList [1, 2, 2, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (wSetOfList [1, 2, 1, 1] (by decide) (by decide) (by decide))) =
      wSetOfList [1, 2, 1, 1, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (wSetOfList [1, 1, 2, 1] (by decide) (by decide) (by decide))) =
      wSetOfList [1, 1, 2, 1, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (wSetOfList [1, 1, 1, 2] (by decide) (by decide) (by decide))) =
      wSetOfList [1, 1, 1, 2, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inl (wSetOfList [1, 1, 1, 1, 1] (by decide) (by decide) (by decide))) =
      wSetOfList [1, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide) ∧
    e (Sum.inr ⟨wSetOfList [2, 2, 1] (by decide) (by decide) (by decide), by decide⟩) =
      wSetOfList [2, 2, 2] (by decide) (by decide) (by decide) ∧
    e (Sum.inr ⟨wSetOfList [1, 1, 2, 1] (by decide) (by decide) (by decide), by decide⟩) =
      wSetOfList [1, 1, 2, 2] (by decide) (by decide) (by decide) ∧
    e (Sum.inr ⟨wSetOfList [1, 1, 1, 1, 1] (by decide) (by decide) (by decide), by decide⟩) =
      wSetOfList [1, 1, 1, 1, 2] (by decide) (by decide) (by decide) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact wZeroEquivInc_symm_inl_eq (by decide) _ _ _ _ _ (by decide)
    | exact wZeroEquivInc_symm_inr_eq (by decide) _ _ _ _ _ (by decide)

/-- Concrete `n = 6` verification of all `6` pairs in the second bijection
`2 W(3, 0) ↔ W^j(5, 0) ∪ W(2, 0)` of `Table wumd`. -/
theorem table_wumd_nonInc_bij :
    let e := (wZeroEquivNonInc 6 (by decide)).symm
    e (Sum.inr (wSetOfList [2] (by decide) (by decide) (by decide))) =
      Sum.inl (wSetOfList [2, 1] (by decide) (by decide) (by decide)) ∧
    e (Sum.inr (wSetOfList [1, 1] (by decide) (by decide) (by decide))) =
      Sum.inl (wSetOfList [1, 1, 1] (by decide) (by decide) (by decide)) ∧
    e (Sum.inl ⟨wSetOfList [1, 2, 2] (by decide) (by decide) (by decide), by decide⟩) =
      Sum.inl (wSetOfList [1, 2] (by decide) (by decide) (by decide)) ∧
    e (Sum.inl ⟨wSetOfList [1, 1, 1, 2] (by decide) (by decide) (by decide), by decide⟩) =
      Sum.inr (wSetOfList [1, 1, 1] (by decide) (by decide) (by decide)) ∧
    e (Sum.inl ⟨wSetOfList [2, 1, 1, 1] (by decide) (by decide) (by decide), by decide⟩) =
      Sum.inr (wSetOfList [2, 1] (by decide) (by decide) (by decide)) ∧
    e (Sum.inl ⟨wSetOfList [1, 2, 1, 1] (by decide) (by decide) (by decide), by decide⟩) =
      Sum.inr (wSetOfList [1, 2] (by decide) (by decide) (by decide)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wZeroEquivNonInc_symm_inr_eq (by decide) _ _ (by decide)
  · exact wZeroEquivNonInc_symm_inr_eq (by decide) _ _ (by decide)
  · refine wZeroEquivNonInc_symm_inl_eq (by decide) _ _ ⟨?_, by decide⟩
    intro h
    have hb := congrArg (fun x : BoundedComposition 3 2 ↦ x.toComposition.blocks) h
    revert hb
    decide
  · refine wZeroEquivNonInc_symm_inl_eq (by decide) _ _ (Or.inl ⟨?_, by decide⟩)
    apply BoundedComposition.ext_blocks
    simp [wSetOfList_def, BoundedComposition.toComposition_ones, Composition.ones_blocks]
  · refine wZeroEquivNonInc_symm_inl_eq (by decide) _ _ (Or.inr ⟨?_, by decide⟩)
    intro h
    have hb := congrArg (fun x : BoundedComposition 3 2 ↦ x.toComposition.blocks) h
    revert hb
    decide
  · refine wZeroEquivNonInc_symm_inl_eq (by decide) _ _ (Or.inr ⟨?_, by decide⟩)
    intro h
    have hb := congrArg (fun x : BoundedComposition 3 2 ↦ x.toComposition.blocks) h
    revert hb
    decide

/-- For `n ≥ 1`, the increasable subset satisfies `|W^i(n, 0)| = (n + 1) / 2` (`= ⌈n / 2⌉`). -/
theorem card_wInc {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (WInc n) = (n + 1) / 2 := by
  have h1 := Fintype.card_congr (wZeroEquivInc (n + 1) (by omega))
  rw [Fintype.card_sum, ← w_def, ← w_def, Nat.add_sub_cancel,
    w_zero_eq_sq_div_four (n + 1), w_zero_eq_sq_div_four n] at h1
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h2m : (2 * m) ^ 2 / 4 = m ^ 2 := by
      rw [mul_pow, show 2 ^ 2 = 4 by decide, Nat.mul_div_right _ (by decide)]
    have h2m1 : (2 * m + 1) ^ 2 / 4 = m ^ 2 + m := by
      rw [show (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 by ring]
      omega
    rw [h2m, h2m1] at h1
    omega
  · have h2m1 : (2 * m + 1) ^ 2 / 4 = m ^ 2 + m := by
      rw [show (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 by ring]
      omega
    have h2m2 : (2 * m + 1 + 1) ^ 2 / 4 = (m + 1) ^ 2 := by
      rw [show (2 * m + 1 + 1) ^ 2 = 4 * (m + 1) ^ 2 by ring,
        Nat.mul_div_right _ (by decide)]
    rw [h2m1, h2m2] at h1
    have hlin : (m + 1) ^ 2 = m ^ 2 + m + (m + 1) := by ring
    omega

/-- Ceiling-function form of `card_wInc`: `|W^i(n, 0)| = ⌈n / 2⌉` for all `n ≥ 1`. -/
theorem card_wInc_eq_ceil {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (WInc n) = Nat.ceil ((n : ℚ) / 2) := by
  rw [card_wInc hn]
  symm
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
    rw [hm, Nat.ceil_natCast]
    omega
  · have hq : ((2 * m + 1 : ℕ) : ℚ) / 2 = ((m : ℚ) + 1 / 2) := by push_cast; ring
    have hle : Nat.ceil ((m : ℚ) + 1 / 2) = m + 1 := by
      apply (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).mpr
      constructor <;> push_cast <;> linarith
    rw [hq, hle]
    omega

/-- For `n ≥ 1`, the complementary subset satisfies `|W^j(n, 0)| = ⌊n^2 / 4⌋ + 1 - (n + 1) / 2`. -/
theorem card_wNonInc {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (WNonInc n) = n ^ 2 / 4 + 1 - (n + 1) / 2 := by
  have hpart := w_zero_eq_card_wInc_add_card_wNonInc n
  rw [w_zero_eq_sq_div_four n, card_wInc hn] at hpart
  omega

/-- At `n = 0`, `|W^i(0, 0)| = 1` because `(1^0) = ()` belongs to `W^i(0, 0)`. -/
theorem card_wInc_zero : Fintype.card (WInc 0) = 1 := by
  have huniv : Fintype.card (WInc 0) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨onesWSet 0, Or.inl rfl⟩, fun ⟨c, _⟩ ↦ ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Subsingleton.elim c.1 (BoundedComposition.ones 0 2)
  exact huniv

/-- Boundary erratum counterexample at `n = 0`: `|W^i(0, 0)| = 1 ≠ (0 + 1) / 2 = 0`. -/
theorem card_wInc_zero_ne : Fintype.card (WInc 0) ≠ (0 + 1) / 2 := by
  rw [card_wInc_zero]
  decide

/-- Boundary erratum counterexample at `n = 0` in ceiling form: `|W^i(0, 0)| ≠ ⌈0 / 2⌉`. -/
theorem card_wInc_zero_ne_ceil : Fintype.card (WInc 0) ≠ Nat.ceil ((0 : ℚ) / 2) := by
  rw [card_wInc_zero]
  simp

end Papers.arxiv_2412_11528

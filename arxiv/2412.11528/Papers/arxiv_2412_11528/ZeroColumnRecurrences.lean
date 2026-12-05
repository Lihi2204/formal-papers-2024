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

public import Papers.arxiv_2412_11528.NormalForms

/-!
# Closed Form, Two-Step Recurrence, and Increasable Subset for `W(n, 0)`

This module formalizes parts (b), (c), and the first half of part (d) of Theorem `wum` in
Section 2.1 of Hopkins and Tangboonduangjit (`arXiv:2412.11528`, under standard Lean axioms):

- **Direct formula (Theorem `wum` (b))**: `w_zero_eq_one_add_sum`, `w_zero_two_mul`,
  `w_zero_two_mul_add_one`, and `w_zero_eq_sq_div_four` proving `w(n, 0) = ⌊n^2 / 4⌋ + 1`.
- **Nonhomogeneous recurrence (Theorem `wum` (c))**: combinatorial bijection `wZeroEquivRecTwo`
  and `w_zero_rec_two` proving `w(n, 0) = w(n - 2, 0) + n - 1` for `n ≥ 2`.
- **Increasable subset `W^i(n, 0)` and first bijection of (d)**: `IsWInc`, `WInc`, `WNonInc`,
  normal-form characterization `isWInc_iff_blocks`, and the bijection
  `wZeroEquivInc : W(n, 0) ≃ W(n - 1, 0) ⊕ W^i(n - 1, 0)` for `n ≥ 2`.

## Main declarations

- `Papers.arxiv_2412_11528.w_zero_eq_one_add_sum`, `Papers.arxiv_2412_11528.w_zero_two_mul`,
  `Papers.arxiv_2412_11528.w_zero_two_mul_add_one`,
  `Papers.arxiv_2412_11528.w_zero_eq_sq_div_four`
- `Papers.arxiv_2412_11528.wZeroEquivRecTwo`, `Papers.arxiv_2412_11528.w_zero_rec_two_split`,
  `Papers.arxiv_2412_11528.w_zero_rec_two`
- `Papers.arxiv_2412_11528.IsWInc`, `Papers.arxiv_2412_11528.WInc`,
  `Papers.arxiv_2412_11528.WNonInc`, `Papers.arxiv_2412_11528.isWInc_wZeroBlocks_iff`,
  `Papers.arxiv_2412_11528.isWInc_iff_blocks`,
  `Papers.arxiv_2412_11528.wZeroPartitionIncEquiv`,
  `Papers.arxiv_2412_11528.w_zero_eq_card_wInc_add_card_wNonInc`,
  `Papers.arxiv_2412_11528.wZeroEquivInc`

## Source correspondence

- `HopTang25.tex`, Section 2.1 (`lines 266–301`, Theorem `wum`
  (b), (c), and first bijection of (d)).

## Formalization Notes

None for the definitions and results in this module.
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics

/-! ### 1. Direct Formula `w(n, 0) = ⌊n^2 / 4⌋ + 1` -/

private def wZeroRunFiberEquiv (n : ℕ) :
    {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n} ≃
      (b : Fin (n / 2)) × Fin (n - 2 * b.1 - 1) where
  toFun := fun ⟨(a, b, t), hsum⟩ ↦
    ⟨⟨b, by dsimp at hsum ⊢; omega⟩, ⟨a, by dsimp at hsum ⊢; omega⟩⟩
  invFun := fun ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ ↦
    ⟨(a, b, n - 2 * (b + 1) - a), by dsimp at ha ⊢; omega⟩
  left_inv := fun ⟨⟨a, b, t⟩, hsum⟩ ↦ by
    ext
    · rfl
    · rfl
    · dsimp at hsum ⊢
      omega
  right_inv := fun ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ ↦ by ext <;> rfl

/-- Grouping `W(n, 0)` by the number `b + 1` of parts `2`:
`w(n, 0) = 1 + ∑_{b < ⌊n/2⌋} (n - 2b - 1)`. -/
theorem w_zero_eq_one_add_sum (n : ℕ) :
    w n 0 = 1 + ∑ b ∈ Finset.range (n / 2), (n - 2 * b - 1) := by
  rw [w_def, Fintype.card_congr ((wZeroEquiv n).trans (Equiv.sumCongr (Equiv.refl Unit)
    (wZeroRunFiberEquiv n))), Fintype.card_sum, Fintype.card_unique, Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun b ↦ Fintype.card (Fin (n - 2 * b - 1)))]
  simp

/-- Even case of the closed form: `w(2m, 0) = m^2 + 1`. -/
theorem w_zero_two_mul (m : ℕ) : w (2 * m) 0 = m ^ 2 + 1 := by
  rw [w_zero_eq_one_add_sum (2 * m), Nat.mul_div_right _ (by decide)]
  have hsum : ∀ k : ℕ, ∑ b ∈ Finset.range k, (2 * k - 2 * b - 1) = k ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.mul_zero, Nat.sub_zero]
      have hshift :
          (∑ b ∈ Finset.range k, (2 * (k + 1) - 2 * (b + 1) - 1)) =
            ∑ b ∈ Finset.range k, (2 * k - 2 * b - 1) :=
        Finset.sum_congr rfl fun b _ ↦ by omega
      rw [hshift, ih, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      ring
  rw [hsum m]
  ring

/-- Odd case of the closed form: `w(2m + 1, 0) = m^2 + m + 1`. -/
theorem w_zero_two_mul_add_one (m : ℕ) : w (2 * m + 1) 0 = m ^ 2 + m + 1 := by
  rw [w_zero_eq_one_add_sum (2 * m + 1), show (2 * m + 1) / 2 = m by omega]
  have hsum : ∀ k : ℕ, ∑ b ∈ Finset.range k, (2 * k + 1 - 2 * b - 1) = k ^ 2 + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.mul_zero, Nat.sub_zero]
      have hshift :
          (∑ b ∈ Finset.range k, (2 * (k + 1) + 1 - 2 * (b + 1) - 1)) =
            ∑ b ∈ Finset.range k, (2 * k + 1 - 2 * b - 1) :=
        Finset.sum_congr rfl fun b _ ↦ by omega
      rw [hshift, ih, show 2 * (k + 1) + 1 - 1 = 2 * k + 2 by omega]
      ring
  rw [hsum m]
  ring

/-- Closed-form count for the zero-water-cell column: `w(n, 0) = ⌊n^2 / 4⌋ + 1`. -/
theorem w_zero_eq_sq_div_four (n : ℕ) : w n 0 = n ^ 2 / 4 + 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [w_zero_two_mul]
    have hdiv : (2 * m) ^ 2 / 4 = m ^ 2 := by
      rw [mul_pow, show 2 ^ 2 = 4 by decide, Nat.mul_div_right _ (by decide)]
    rw [hdiv]
  · rw [w_zero_two_mul_add_one]
    have hsq : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
    rw [hsq]
    omega

/-! ### 2. Nonhomogeneous Recurrence `w(n, 0) = w(n - 2, 0) + n - 1` -/

/-- Combinatorial bijection decomposing `W(n, 0)` (`n ≥ 2`) into compositions in `W(n - 2, 0)`
with at least one `2` (adding a `2` to the run), single-`2` compositions in `W(n, 0)`
(`Fin (n - 1)`), and `(1^n)`. -/
noncomputable def wZeroEquivRecTwo (n : ℕ) (hn : 2 ≤ n) :
    WSet n 0 ≃
      {c : WSet (n - 2) 0 // c.1 ≠ BoundedComposition.ones (n - 2) 2} ⊕ Fin (n - 1) ⊕ Unit :=
  let e1 : WSet n 0 ≃ Unit ⊕ {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n} :=
    wZeroEquiv n
  let e2 : Unit ⊕ {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n} ≃
      {q : ℕ × ℕ × ℕ // q.1 + 2 * (q.2.1 + 1) + q.2.2 = n - 2} ⊕ Fin (n - 1) ⊕ Unit :=
    { toFun := fun
        | Sum.inl () => Sum.inr (Sum.inr ())
        | Sum.inr ⟨(a, 0, t), hsum⟩ => Sum.inr (Sum.inl ⟨a, by dsimp at hsum; omega⟩)
        | Sum.inr ⟨(a, b + 1, t), hsum⟩ => Sum.inl ⟨(a, b, t), by dsimp at hsum ⊢; omega⟩
      invFun := fun
        | Sum.inl ⟨(a, b, t), hsum⟩ => Sum.inr ⟨(a, b + 1, t), by dsimp at hsum ⊢; omega⟩
        | Sum.inr (Sum.inl i) =>
          Sum.inr ⟨(i.1, 0, n - 2 - i.1), by have := i.isLt; dsimp; omega⟩
        | Sum.inr (Sum.inr ()) => Sum.inl ()
      left_inv := fun
        | Sum.inl () => rfl
        | Sum.inr ⟨(a, 0, t), hsum⟩ => by
          dsimp only
          apply congrArg Sum.inr
          apply Subtype.ext
          refine Prod.ext rfl (Prod.ext rfl ?_)
          dsimp at hsum ⊢
          omega
        | Sum.inr ⟨(a, b + 1, t), hsum⟩ => rfl
      right_inv := fun
        | Sum.inl ⟨(a, b, t), hsum⟩ => rfl
        | Sum.inr (Sum.inl ⟨i, hi⟩) => rfl
        | Sum.inr (Sum.inr ()) => rfl }
  let e3 : {q : ℕ × ℕ × ℕ // q.1 + 2 * (q.2.1 + 1) + q.2.2 = n - 2} ≃
      {c : WSet (n - 2) 0 // c.1 ≠ BoundedComposition.ones (n - 2) 2} :=
    { toFun := fun q ↦
        ⟨(wZeroEquiv (n - 2)).symm (Sum.inr q), by
          intro h
          have h' := (wZeroEquiv_eq_inl_iff ((wZeroEquiv (n - 2)).symm (Sum.inr q))).mpr h
          simp at h'⟩
      invFun := fun c ↦
        match h : wZeroEquiv (n - 2) c.1 with
        | Sum.inl () => absurd ((wZeroEquiv_eq_inl_iff c.1).mp h) c.2
        | Sum.inr q => q
      left_inv := fun q ↦ by
        dsimp only
        split
        · rename_i h
          have h1 := (wZeroEquiv (n - 2)).apply_symm_apply (Sum.inr q)
          rw [h] at h1
          simp at h1
        · rename_i q' hq'
          have h1 := (wZeroEquiv (n - 2)).apply_symm_apply (Sum.inr q)
          rw [hq'] at h1
          exact Sum.inr.inj h1
      right_inv := fun ⟨c, hc⟩ ↦ by
        dsimp only
        split
        · rename_i h
          exact absurd ((wZeroEquiv_eq_inl_iff c).mp h) hc
        · rename_i q hq
          exact Subtype.ext ((wZeroEquiv (n - 2)).eq_symm_apply.mpr hq).symm }
  e1.trans (e2.trans (Equiv.sumCongr e3 (Equiv.refl (Fin (n - 1) ⊕ Unit))))

/-- Inverse evaluation of `wZeroEquivRecTwo` on single-`2` compositions. -/
@[simp]
theorem wZeroEquivRecTwo_symm_inr_inl (n : ℕ) (hn : 2 ≤ n) (i : Fin (n - 1)) :
    ((wZeroEquivRecTwo n hn).symm (Sum.inr (Sum.inl i))).1.toComposition.blocks =
      wZeroBlocks i.1 0 (n - 2 - i.1) := by
  simp [wZeroEquivRecTwo]

/-- Inverse evaluation of `wZeroEquivRecTwo` on `(1^n)`. -/
@[simp]
theorem wZeroEquivRecTwo_symm_inr_inr (n : ℕ) (hn : 2 ≤ n) :
    ((wZeroEquivRecTwo n hn).symm (Sum.inr (Sum.inr ()))).1 = BoundedComposition.ones n 2 := by
  simp [wZeroEquivRecTwo]

/-- Split nonhomogeneous recurrence `w(n, 0) = (w(n - 2, 0) - 1) + (n - 1) + 1` for `n ≥ 2`. -/
theorem w_zero_rec_two_split {n : ℕ} (hn : 2 ≤ n) :
    w n 0 = (w (n - 2) 0 - 1) + (n - 1) + 1 := by
  have hsub : Fintype.card {c : WSet (n - 2) 0 // c.1 ≠ BoundedComposition.ones (n - 2) 2} =
      w (n - 2) 0 - 1 := by
    have hsplit : WSet (n - 2) 0 ≃
        Unit ⊕ {c : WSet (n - 2) 0 // c.1 ≠ BoundedComposition.ones (n - 2) 2} :=
      { toFun := fun c ↦
          if h : c.1 = BoundedComposition.ones (n - 2) 2 then Sum.inl () else Sum.inr ⟨c, h⟩
        invFun := fun
          | Sum.inl () => ⟨BoundedComposition.ones (n - 2) 2, by
              rw [waterCells_def, BoundedComposition.toComposition_ones, Composition.ones_blocks]
              exact waterCellsList_replicate_one (n - 2)⟩
          | Sum.inr c => c.1
        left_inv := fun c ↦ by
          by_cases h : c.1 = BoundedComposition.ones (n - 2) 2
          · simp only [h, ↓reduceDIte]
            exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun
          | Sum.inl () => by simp
          | Sum.inr ⟨c, hc⟩ => by simp [hc] }
    have hcard := Fintype.card_congr hsplit
    rw [Fintype.card_sum, Fintype.card_unique (α := Unit), ← w_def] at hcard
    omega
  rw [w_def, Fintype.card_congr (wZeroEquivRecTwo n hn), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unique (α := Unit), hsub, add_assoc]

/-- Nonhomogeneous recurrence `w(n, 0) = w(n - 2, 0) + n - 1` for `n ≥ 2`. -/
theorem w_zero_rec_two {n : ℕ} (hn : 2 ≤ n) :
    w n 0 = w (n - 2) 0 + n - 1 := by
  have hpos : 1 ≤ w (n - 2) 0 := by
    rw [w_def]
    exact Fintype.card_pos_iff.mpr ⟨⟨BoundedComposition.ones (n - 2) 2, by
      rw [waterCells_def, BoundedComposition.toComposition_ones, Composition.ones_blocks]
      exact waterCellsList_replicate_one (n - 2)⟩⟩
  have h := w_zero_rec_two_split hn
  omega

/-! ### 3. Increasable Subset `W^i(n, 0)` and First Bijection of Theorem `wum` (d) -/

/-- Predicate characterizing the increasable subset `W^i(n, 0)` of `W(n, 0)`: `(1^n)` and the
compositions whose last two parts are `(2, 1)`. -/
@[expose] def IsWInc {n : ℕ} (c : WSet n 0) : Prop :=
  c.1 = BoundedComposition.ones n 2 ∨
    c.1.toComposition.blocks.drop (c.1.toComposition.blocks.length - 2) = [2, 1]

/-- Unfolding formula for `IsWInc`. -/
theorem isWInc_def {n : ℕ} (c : WSet n 0) :
    IsWInc c = (c.1 = BoundedComposition.ones n 2 ∨
      c.1.toComposition.blocks.drop (c.1.toComposition.blocks.length - 2) = [2, 1]) :=
  rfl

/-- Decidability of `IsWInc`. -/
instance instDecidablePredIsWInc (n : ℕ) : DecidablePred (IsWInc (n := n)) :=
  fun c ↦ inferInstanceAs (Decidable (c.1 = BoundedComposition.ones n 2 ∨
    c.1.toComposition.blocks.drop (c.1.toComposition.blocks.length - 2) = [2, 1]))

/-- The increasable subset `W^i(n, 0) ⊆ W(n, 0)`. -/
@[expose] def WInc (n : ℕ) : Type :=
  {c : WSet n 0 // IsWInc c}

/-- The complementary subset `W^j(n, 0) = W(n, 0) \ W^i(n, 0)`. -/
@[expose] def WNonInc (n : ℕ) : Type :=
  {c : WSet n 0 // ¬ IsWInc c}

/-- Decidable equality on `WInc n`. -/
instance instDecidableEqWInc (n : ℕ) : DecidableEq (WInc n) :=
  inferInstanceAs (DecidableEq {c : WSet n 0 // IsWInc c})

/-- Decidable equality on `WNonInc n`. -/
instance instDecidableEqWNonInc (n : ℕ) : DecidableEq (WNonInc n) :=
  inferInstanceAs (DecidableEq {c : WSet n 0 // ¬ IsWInc c})

/-- Finite type instance on `WInc n`. -/
instance instFintypeWInc (n : ℕ) : Fintype (WInc n) :=
  inferInstanceAs (Fintype {c : WSet n 0 // IsWInc c})

/-- Finite type instance on `WNonInc n`. -/
instance instFintypeWNonInc (n : ℕ) : Fintype (WNonInc n) :=
  inferInstanceAs (Fintype {c : WSet n 0 // ¬ IsWInc c})

/-- Normal-form `wZeroBlocks a b t` lies in `W^i(n, 0)` iff `t = 1`. -/
theorem isWInc_wZeroBlocks_iff {n a b t : ℕ} (hsum : a + 2 * (b + 1) + t = n) :
    IsWInc ((wZeroEquiv n).symm (Sum.inr ⟨(a, b, t), hsum⟩)) ↔ t = 1 := by
  let c : WSet n 0 := (wZeroEquiv n).symm (Sum.inr ⟨(a, b, t), hsum⟩)
  have hne : c.1 ≠ BoundedComposition.ones n 2 := by
    intro h
    have h' := (wZeroEquiv_eq_inl_iff c).mpr h
    simp [c] at h'
  have hblocks : c.1.toComposition.blocks = wZeroBlocks a b t := wZeroEquiv_symm_inr n a b t hsum
  rw [isWInc_def, or_iff_right hne, hblocks]
  rcases t with _ | _ | t'
  · constructor
    · intro h
      have hlt : (wZeroBlocks a b 0).length - 2 < (wZeroBlocks a b 0).length := by
        rw [wZeroBlocks_def]
        simp
      have hlast_w : (wZeroBlocks a b 0).getLast? = some 2 := by
        have hrep : wZeroBlocks a b 0 =
            (List.replicate a 1 ++ List.replicate b 2) ++ [2] := by
          rw [wZeroBlocks_def]
          simp [List.replicate_succ', List.append_assoc]
        rw [hrep, List.getLast?_concat]
      have hdrop_last :
          ((wZeroBlocks a b 0).drop ((wZeroBlocks a b 0).length - 2)).getLast? =
            (wZeroBlocks a b 0).getLast? := by
        rw [List.getLast?_drop]
        split_ifs
        · omega
        · rfl
      rw [hlast_w, h] at hdrop_last
      simp at hdrop_last
    · intro h; omega
  · constructor
    · intro _; rfl
    · intro _
      have hrep : wZeroBlocks a b 1 = (List.replicate a 1 ++ List.replicate b 2) ++ [2, 1] := by
        rw [wZeroBlocks_def]
        simp [List.replicate_succ', List.append_assoc]
      have hlen : (wZeroBlocks a b 1).length = a + b + 2 := by
        rw [wZeroBlocks_def]
        simp
        omega
      rw [hlen, Nat.add_sub_cancel, hrep, List.drop_append,
        List.drop_eq_nil_of_le (by simp)]
      simp
  · constructor
    · intro h
      have hrep : wZeroBlocks a b (t' + 2) =
          (List.replicate a 1 ++ List.replicate (b + 1) 2 ++ List.replicate t' 1) ++ [1, 1] := by
        have h1 : List.replicate (t' + 2) 1 = List.replicate t' 1 ++ [1, 1] := by
          rw [show t' + 2 = (t' + 1) + 1 by rfl, List.replicate_succ', List.replicate_succ']
          simp [List.append_assoc]
        rw [wZeroBlocks_def]
        simp only [h1, List.append_assoc]
      have hlen : (wZeroBlocks a b (t' + 2)).length = a + (b + 1) + t' + 2 := by
        rw [wZeroBlocks_def]
        simp
        omega
      rw [hlen, Nat.add_sub_cancel, hrep] at h
      have hdrop : ((List.replicate a 1 ++ List.replicate (b + 1) 2 ++
          List.replicate t' 1) ++ [1, 1]).drop (a + (b + 1) + t') = [1, 1] := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega)]
        simp [add_assoc]
      rw [hdrop] at h
      simp at h
    · intro h; omega

/-- Normal-form characterization of `W^i(n, 0)`: `c` belongs to `W^i(n, 0)` iff `c = (1^n)` or
`c` has block list `(1^a, 2^{b+1}, 1)` (`wZeroBlocks a b 1`). -/
theorem isWInc_iff_blocks {n : ℕ} (c : WSet n 0) :
    IsWInc c ↔
      c.1 = BoundedComposition.ones n 2 ∨
        ∃ a b : ℕ, c.1.toComposition.blocks = wZeroBlocks a b 1 := by
  rcases h : wZeroEquiv n c with ⟨⟨⟩⟩ | ⟨⟨a, b, t⟩, hsum⟩
  · have h1 := (wZeroEquiv_eq_inl_iff c).mp h
    exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ Or.inl h1⟩
  · have hc : c = (wZeroEquiv n).symm (Sum.inr ⟨(a, b, t), hsum⟩) :=
      (wZeroEquiv n).eq_symm_apply.mpr h
    have hblocks : c.1.toComposition.blocks = wZeroBlocks a b t := wZeroEquiv_apply_inr_blocks h
    have hne : c.1 ≠ BoundedComposition.ones n 2 := by
      intro h1
      have h2 := (wZeroEquiv_eq_inl_iff c).mpr h1
      rw [h] at h2
      simp at h2
    rw [hc, isWInc_wZeroBlocks_iff hsum, ← hc]
    constructor
    · rintro rfl
      exact Or.inr ⟨a, b, hblocks⟩
    · rintro (h1 | ⟨a', b', hblocks'⟩)
      · exact absurd h1 hne
      · rw [hblocks] at hblocks'
        exact (wZeroBlocks_inj hblocks').2.2

/-- Partition of `W(n, 0)` into `W^i(n, 0)` and `W^j(n, 0)`. -/
def wZeroPartitionIncEquiv (n : ℕ) : WSet n 0 ≃ WInc n ⊕ WNonInc n where
  toFun c := if h : IsWInc c then Sum.inl ⟨c, h⟩ else Sum.inr ⟨c, h⟩
  invFun := fun | Sum.inl c => c.1 | Sum.inr c => c.1
  left_inv c := by by_cases h : IsWInc c <;> simp [h]
  right_inv := fun
    | Sum.inl ⟨c, hc⟩ => by simp [hc]
    | Sum.inr ⟨c, hc⟩ => by simp [hc]

/-- Cardinality partition `w(n, 0) = |W^i(n, 0)| + |W^j(n, 0)|`. -/
theorem w_zero_eq_card_wInc_add_card_wNonInc (n : ℕ) :
    w n 0 = Fintype.card (WInc n) + Fintype.card (WNonInc n) := by
  rw [w_def, Fintype.card_congr (wZeroPartitionIncEquiv n), Fintype.card_sum]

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

/-- First combinatorial bijection for Theorem `wum` (d): for `n ≥ 2`,
`W(n, 0) ≃ W(n - 1, 0) ⊕ W^i(n - 1, 0)`, obtained by decreasing the last part by `1`. -/
noncomputable def wZeroEquivInc (n : ℕ) (hn : 2 ≤ n) :
    WSet n 0 ≃ WSet (n - 1) 0 ⊕ WInc (n - 1) where
  toFun c :=
    match wZeroEquiv n c with
    | Sum.inl () => Sum.inl (onesWSet (n - 1))
    | Sum.inr ⟨(a, b, 0), hsum⟩ =>
      match b with
      | 0 => Sum.inr ⟨onesWSet (n - 1), Or.inl rfl⟩
      | b' + 1 =>
        Sum.inr ⟨mkWZeroSet a b' 1 (by dsimp at hsum ⊢; omega),
          (isWInc_wZeroBlocks_iff (n := n - 1) (a := a) (b := b') (t := 1)
            (by dsimp at hsum ⊢; omega)).mpr rfl⟩
    | Sum.inr ⟨(a, b, t + 1), hsum⟩ =>
      Sum.inl (mkWZeroSet a b t (by dsimp at hsum ⊢; omega))
  invFun := fun
    | Sum.inl d =>
      match wZeroEquiv (n - 1) d with
      | Sum.inl () => onesWSet n
      | Sum.inr ⟨(a, b, t), hsum⟩ => mkWZeroSet a b (t + 1) (by dsimp at hsum ⊢; omega)
    | Sum.inr ⟨d, _⟩ =>
      match wZeroEquiv (n - 1) d with
      | Sum.inl () => mkWZeroSet (n - 2) 0 0 (by dsimp; omega)
      | Sum.inr ⟨(a, b, 1), hsum⟩ => mkWZeroSet a (b + 1) 0 (by dsimp at hsum ⊢; omega)
      | Sum.inr ⟨(_, _, 0), _⟩ => onesWSet n
      | Sum.inr ⟨(_, _, _ + 2), _⟩ => onesWSet n
  left_inv c := by
    have hc : c = (wZeroEquiv n).symm (wZeroEquiv n c) := ((wZeroEquiv n).symm_apply_apply c).symm
    rcases h : wZeroEquiv n c with ⟨⟨⟩⟩ | ⟨⟨a, b, _ | t⟩, hsum⟩
    · dsimp only
      rw [h]
      dsimp only
      have h1 : wZeroEquiv (n - 1) (onesWSet (n - 1)) = Sum.inl () := wZeroEquiv_ones (n - 1)
      rw [h1, hc, h]
      apply Subtype.ext
      exact (wZeroEquiv_symm_inl n).symm
    · rcases b with _ | b'
      · dsimp only
        rw [h]
        dsimp only
        have h1 : wZeroEquiv (n - 1) (onesWSet (n - 1)) = Sum.inl () := wZeroEquiv_ones (n - 1)
        simp only [h1]
        rw [hc, h]
        apply Subtype.ext
        apply BoundedComposition.ext_blocks
        simp only [mkWZeroSet_blocks, wZeroEquiv_symm_inr]
        congr 1
        dsimp at hsum
        omega
      · dsimp only
        rw [h]
        dsimp only
        have hsum' : a + 2 * (b' + 1) + 1 = n - 1 := by dsimp at hsum; omega
        have h1 : wZeroEquiv (n - 1) (mkWZeroSet a b' 1 hsum') =
            Sum.inr ⟨(a, b', 1), hsum'⟩ := by
          simp [mkWZeroSet]
        simp only [h1]
        rw [hc, h]
        rfl
    · dsimp only
      rw [h]
      dsimp only
      have hsum' : a + 2 * (b + 1) + t = n - 1 := by dsimp at hsum; omega
      have h1 : wZeroEquiv (n - 1) (mkWZeroSet a b t hsum') =
          Sum.inr ⟨(a, b, t), hsum'⟩ := by
        simp [mkWZeroSet]
      rw [h1, hc, h]
      rfl
  right_inv := fun
    | Sum.inl d => by
      have hd : d = (wZeroEquiv (n - 1)).symm (wZeroEquiv (n - 1) d) :=
        ((wZeroEquiv (n - 1)).symm_apply_apply d).symm
      rcases h : wZeroEquiv (n - 1) d with ⟨⟨⟩⟩ | ⟨⟨a, b, t⟩, hsum⟩
      · dsimp only
        rw [h]
        dsimp only
        have h1 : wZeroEquiv n (onesWSet n) = Sum.inl () := wZeroEquiv_ones n
        rw [h1]
        dsimp only
        congr 1
        rw [hd, h]
        apply Subtype.ext
        exact (wZeroEquiv_symm_inl (n - 1)).symm
      · dsimp only
        rw [h]
        dsimp only
        have hsum' : a + 2 * (b + 1) + (t + 1) = n := by dsimp at hsum; omega
        have h1 : wZeroEquiv n (mkWZeroSet a b (t + 1) hsum') =
            Sum.inr ⟨(a, b, t + 1), hsum'⟩ := by
          simp [mkWZeroSet]
        rw [h1]
        dsimp only
        congr 1
        rw [hd, h]
        rfl
    | Sum.inr ⟨d, hd⟩ => by
      have hd_eq : d = (wZeroEquiv (n - 1)).symm (wZeroEquiv (n - 1) d) :=
        ((wZeroEquiv (n - 1)).symm_apply_apply d).symm
      rcases h : wZeroEquiv (n - 1) d with ⟨⟨⟩⟩ | ⟨⟨a, b, t⟩, hsum⟩
      · dsimp only
        simp only [h]
        have hsum' : n - 2 + 2 * (0 + 1) + 0 = n := by dsimp; omega
        have h1 : wZeroEquiv n (mkWZeroSet (n - 2) 0 0 hsum') =
            Sum.inr ⟨(n - 2, 0, 0), hsum'⟩ := by
          simp [mkWZeroSet]
        rw [h1]
        dsimp only
        congr 1
        apply Subtype.ext
        dsimp only
        rw [hd_eq, h]
        apply Subtype.ext
        exact (wZeroEquiv_symm_inl (n - 1)).symm
      · have ht : t = 1 := by
          rw [hd_eq, h] at hd
          exact (isWInc_wZeroBlocks_iff hsum).mp hd
        subst ht
        dsimp only
        simp only [h]
        have hsum' : a + 2 * (b + 1 + 1) + 0 = n := by dsimp at hsum; omega
        have h1 : wZeroEquiv n (mkWZeroSet a (b + 1) 0 hsum') =
            Sum.inr ⟨(a, b + 1, 0), hsum'⟩ := by
          simp [mkWZeroSet]
        rw [h1]
        dsimp only
        congr 1
        apply Subtype.ext
        dsimp only
        rw [hd_eq, h]
        rfl

/-- Inverse evaluation of `wZeroEquivInc` on `Sum.inl d` appends `1` to `d`. -/
@[simp]
theorem wZeroEquivInc_symm_inl_blocks {n : ℕ} (hn : 2 ≤ n) (d : WSet (n - 1) 0) :
    ((wZeroEquivInc n hn).symm (Sum.inl d)).1.toComposition.blocks =
      d.1.toComposition.blocks ++ [1] := by
  dsimp [wZeroEquivInc]
  rcases h : wZeroEquiv (n - 1) d with ⟨⟨⟩⟩ | ⟨⟨a, b, t⟩, hsum⟩
  · have h1 := (wZeroEquiv_eq_inl_iff d).mp h
    have hb : d.1.toComposition.blocks = List.replicate (n - 1) 1 := by
      simpa [BoundedComposition.toComposition_ones, Composition.ones_blocks] using
        congrArg (fun x : BoundedComposition (n - 1) 2 ↦ x.toComposition.blocks) h1
    rw [hb, onesWSet_blocks, show n = (n - 1) + 1 by omega, List.replicate_succ']
    simp
  · rw [wZeroEquiv_apply_inr_blocks h, mkWZeroSet_blocks, wZeroBlocks_def, wZeroBlocks_def]
    simp [List.replicate_succ', List.append_assoc]

/-- Inverse evaluation of `wZeroEquivInc` on `Sum.inr d` increases the last part of `d` from `1`
to `2`. -/
@[simp]
theorem wZeroEquivInc_symm_inr_blocks {n : ℕ} (hn : 2 ≤ n) (d : WInc (n - 1)) :
    ((wZeroEquivInc n hn).symm (Sum.inr d)).1.toComposition.blocks =
      d.1.1.toComposition.blocks.dropLast ++ [2] := by
  rcases d with ⟨d, hd⟩
  dsimp [wZeroEquivInc]
  rcases h : wZeroEquiv (n - 1) d with ⟨⟨⟩⟩ | ⟨⟨a, b, t⟩, hsum⟩
  · have h1 := (wZeroEquiv_eq_inl_iff d).mp h
    have hb : d.1.toComposition.blocks = List.replicate (n - 1) 1 := by
      simpa [BoundedComposition.toComposition_ones, Composition.ones_blocks] using
        congrArg (fun x : BoundedComposition (n - 1) 2 ↦ x.toComposition.blocks) h1
    rw [hb, mkWZeroSet_blocks, show n - 1 = (n - 2) + 1 by omega, List.replicate_succ',
      List.dropLast_concat, wZeroBlocks_def]
    simp
  · have h' := h
    rw [((wZeroEquiv (n - 1)).symm_apply_apply d).symm, h'] at hd
    have ht : t = 1 := (isWInc_wZeroBlocks_iff hsum).mp hd
    subst ht
    rw [wZeroEquiv_apply_inr_blocks h', mkWZeroSet_blocks]
    have hrep1 : wZeroBlocks a b 1 = (List.replicate a 1 ++ List.replicate (b + 1) 2) ++ [1] := by
      rw [wZeroBlocks_def]; simp
    have hrep2 : wZeroBlocks a (b + 1) 0 =
        (List.replicate a 1 ++ List.replicate (b + 1) 2) ++ [2] := by
      rw [wZeroBlocks_def]
      simp [List.replicate_succ', List.append_assoc]
    rw [hrep1, hrep2, List.dropLast_concat]

end Papers.arxiv_2412_11528

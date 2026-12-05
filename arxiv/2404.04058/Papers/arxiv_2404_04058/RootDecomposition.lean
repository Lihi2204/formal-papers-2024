module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Chen, "Alternative Proof of the Determinant of Complete Non-Ambiguous Trees",
arXiv:2404.04058 (v1), https://arxiv.org/abs/2404.04058v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_04058.Defs
public import Papers.arxiv_2404_04058.SubsetPermSign
public import Papers.arxiv_2404_04058.SubsetSumParity
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Root-Removal Bijection and Signed Determinant Recurrences for CNATs

Formalization of the root-removal / row-column interweaving bijection for complete non-ambiguous
trees (`CNAT n` for $n \ge 2$) and the counting recurrences for $T_n$, $A_n$, and $B_n$ in
Sections 3 and 4 of Daniel Chen, *Alternative Proof of the Determinant of Complete Non-Ambiguous
Trees* (`arXiv:2404.04058v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_04058.isCompleteNonAmbiguousTree_interweaveGrid`,
  `Papers.arxiv_2404_04058.interweaveCNAT` (`_def`, `_grid`), and
  `Papers.arxiv_2404_04058.det_interweaveCNAT`: interweaving a $k \times k$ CNAT `M` and an
  $(n - k) \times (n - k)$ CNAT `M'` along valid row/column subsets produces a size-$n$ CNAT
  with determinant $(-1)^{\sum R_{\mathrm{sub}} + \sum C_{\mathrm{sub}}} \det M \det M'$.
- `Papers.arxiv_2404_04058.natRootBranch` (`_eq`, `_eq_true_of_row_zero`,
  `_eq_false_of_col_zero`, `_row_eq`, `_col_eq`): computable root-entry branch indicator on
  non-root vertices of a non-ambiguous tree, constant along every nonzero row and column.
- `Papers.arxiv_2404_04058.cnatRootDecompEquiv` (`_symm_apply`): computable root-removal
  equivalence decomposing `CNAT n` ($n \ge 2$) into
  $(k, R_{\mathrm{sub}}, C_{\mathrm{sub}}, M, M')$.
- `Papers.arxiv_2404_04058.cnatTotalCount_rec`, `Papers.arxiv_2404_04058.cnatDetPosCount_rec`,
  and `Papers.arxiv_2404_04058.cnatDetNegCount_rec`: counting recurrences for $T_n$, $A_n$,
  and $B_n$ ($n \ge 2$), together with size-$3$ evaluation witnesses.

## Source correspondence

- Section 3, Proposition 9 of `[ABBS14]` (`main.tex` lines 105–108):
  `Papers.arxiv_2404_04058.cnatRootDecompEquiv`, `Papers.arxiv_2404_04058.cnatTotalCount_rec`.
- Section 4, Proposition 4.2 (`\label{prop:recdet1}`, `main.tex` lines 143–169):
  `Papers.arxiv_2404_04058.isCompleteNonAmbiguousTree_interweaveGrid`,
  `Papers.arxiv_2404_04058.interweaveCNAT`, `Papers.arxiv_2404_04058.det_interweaveCNAT`,
  `Papers.arxiv_2404_04058.cnatDetPosCount_rec`.
- Section 4, Lemma 4.3 proof (`\label{lem:dets_diffrec}`, `main.tex` lines 182–190):
  `Papers.arxiv_2404_04058.cnatDetNegCount_rec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04058

/-! ### Block-coordinate order and precursor translation lemmas -/

private lemma subsetSplitEquiv_inl_lt_inl_iff {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (a₁ a₂ : Fin k) :
    subsetSplitEquiv S hS (Sum.inl a₁) < subsetSplitEquiv S hS (Sum.inl a₂) ↔ a₁ < a₂ :=
  StrictMono.lt_iff_lt fun _ _ h ↦ subsetSplitEquiv_inl_lt_inl S hS h

private lemma subsetSplitEquiv_inr_lt_inr_iff {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (b₁ b₂ : Fin (n - k)) :
    subsetSplitEquiv S hS (Sum.inr b₁) < subsetSplitEquiv S hS (Sum.inr b₂) ↔ b₁ < b₂ :=
  StrictMono.lt_iff_lt fun _ _ h ↦ subsetSplitEquiv_inr_lt_inr S hS h

private lemma zero_lt_subsetSplitEquiv_inr_of_mem {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    {hn : 0 < n} (h0 : (⟨0, hn⟩ : Fin n) ∈ S) (b : Fin (n - k)) :
    (⟨0, hn⟩ : Fin n) < subsetSplitEquiv S hS (Sum.inr b) :=
  Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦
    subsetSplitEquiv_inr_notMem S hS b ((Fin.ext hv : subsetSplitEquiv S hS _ = ⟨0, hn⟩) ▸ h0))

private lemma zero_lt_subsetSplitEquiv_inl_of_notMem {n k : ℕ} (S : Finset (Fin n))
    (hS : S.card = k) {hn : 0 < n} (h0 : (⟨0, hn⟩ : Fin n) ∉ S) (a : Fin k) :
    (⟨0, hn⟩ : Fin n) < subsetSplitEquiv S hS (Sum.inl a) :=
  Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦
    h0 ((Fin.ext hv : subsetSplitEquiv S hS _ = ⟨0, hn⟩) ▸ subsetSplitEquiv_inl_mem S hS a))

section BlockCoords

variable {n k_R k_C : ℕ} {hn : 0 < n} {R_full C_sub : Finset (Fin n)} {G : Fin n → Fin n → Bool}

private lemma block_col_inl_above (hRf : R_full.card = k_R) (hC : C_sub.card = k_C)
    (hll : ∀ a b,
      G (subsetSplitEquiv R_full hRf (Sum.inr a)) (subsetSplitEquiv C_sub hC (Sum.inl b)) = false)
    (a : Fin k_R) (b : Fin k_C) :
    (∃ i' < subsetSplitEquiv R_full hRf (Sum.inl a),
        G i' (subsetSplitEquiv C_sub hC (Sum.inl b)) = true) ↔
      ∃ a' < a,
        G (subsetSplitEquiv R_full hRf (Sum.inl a'))
          (subsetSplitEquiv C_sub hC (Sum.inl b)) = true := by
  refine ⟨fun ⟨i', hi', hGi'⟩ ↦ ?_, fun ⟨a', ha', hGa'⟩ ↦
    ⟨_, subsetSplitEquiv_inl_lt_inl R_full hRf ha', hGa'⟩⟩
  obtain ⟨a' | a', rfl⟩ := (subsetSplitEquiv R_full hRf).surjective i'
  · exact ⟨a', (subsetSplitEquiv_inl_lt_inl_iff R_full hRf a' a).mp hi', hGi'⟩
  · rw [hll a' b] at hGi'; cases hGi'

private lemma block_col_inl_below (hRf : R_full.card = k_R) (hC : C_sub.card = k_C)
    (hll : ∀ a b,
      G (subsetSplitEquiv R_full hRf (Sum.inr a)) (subsetSplitEquiv C_sub hC (Sum.inl b)) = false)
    (a : Fin k_R) (b : Fin k_C) :
    (∃ i' > subsetSplitEquiv R_full hRf (Sum.inl a),
        G i' (subsetSplitEquiv C_sub hC (Sum.inl b)) = true) ↔
      ∃ a' > a,
        G (subsetSplitEquiv R_full hRf (Sum.inl a'))
          (subsetSplitEquiv C_sub hC (Sum.inl b)) = true := by
  refine ⟨fun ⟨i', hi', hGi'⟩ ↦ ?_, fun ⟨a', ha', hGa'⟩ ↦
    ⟨_, subsetSplitEquiv_inl_lt_inl R_full hRf ha', hGa'⟩⟩
  obtain ⟨a' | a', rfl⟩ := (subsetSplitEquiv R_full hRf).surjective i'
  · exact ⟨a', (subsetSplitEquiv_inl_lt_inl_iff R_full hRf a a').mp hi', hGi'⟩
  · rw [hll a' b] at hGi'; cases hGi'

private lemma block_row_inl_right (hRf : R_full.card = k_R) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub)
    (hC : C_sub.card = k_C)
    (hur : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inl a))
      (subsetSplitEquiv C_sub hC (Sum.inr b)) = decide (a.val = 0 ∧ b.val = 0))
    (a : Fin k_R) (b : Fin k_C) :
    (∃ j' > subsetSplitEquiv C_sub hC (Sum.inl b),
        G (subsetSplitEquiv R_full hRf (Sum.inl a)) j' = true) ↔
      ∃ b' > b,
        G (subsetSplitEquiv R_full hRf (Sum.inl a))
          (subsetSplitEquiv C_sub hC (Sum.inl b')) = true := by
  refine ⟨fun ⟨j', hj', hGj'⟩ ↦ ?_, fun ⟨b', hb', hGb'⟩ ↦
    ⟨_, subsetSplitEquiv_inl_lt_inl C_sub hC hb', hGb'⟩⟩
  obtain ⟨b' | b', rfl⟩ := (subsetSplitEquiv C_sub hC).surjective j'
  · exact ⟨b', (subsetSplitEquiv_inl_lt_inl_iff C_sub hC b b').mp hj', hGj'⟩
  · rw [hur a b'] at hGj'
    have hj0 := (subsetSplitEquiv_inr_eq_zero_iff C_sub hC hC0 b').mpr (of_decide_eq_true hGj').2
    exact False.elim (lt_asymm (hj0 ▸ hj') (zero_lt_subsetSplitEquiv_inl_of_notMem C_sub hC hC0 b))

private lemma block_row_inl_left_of_ne (hk_R : 0 < k_R) (hk_C : 0 < k_C)
    (hRf : R_full.card = k_R) (hC : C_sub.card = k_C)
    (hur : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inl a))
      (subsetSplitEquiv C_sub hC (Sum.inr b)) = decide (a.val = 0 ∧ b.val = 0))
    (h00 : G (subsetSplitEquiv R_full hRf (Sum.inl ⟨0, hk_R⟩))
      (subsetSplitEquiv C_sub hC (Sum.inl ⟨0, hk_C⟩)) = true)
    {a : Fin k_R} {b : Fin k_C} (hne : (a.val, b.val) ≠ (0, 0)) :
    (∃ j' < subsetSplitEquiv C_sub hC (Sum.inl b),
        G (subsetSplitEquiv R_full hRf (Sum.inl a)) j' = true) ↔
      ∃ b' < b,
        G (subsetSplitEquiv R_full hRf (Sum.inl a))
          (subsetSplitEquiv C_sub hC (Sum.inl b')) = true := by
  refine ⟨fun ⟨j', hj', hGj'⟩ ↦ ?_, fun ⟨b', hb', hGb'⟩ ↦
    ⟨_, subsetSplitEquiv_inl_lt_inl C_sub hC hb', hGb'⟩⟩
  obtain ⟨b' | b', rfl⟩ := (subsetSplitEquiv C_sub hC).surjective j'
  · exact ⟨b', (subsetSplitEquiv_inl_lt_inl_iff C_sub hC b' b).mp hj', hGj'⟩
  · rw [hur a b'] at hGj'
    have ha0 : a.val = 0 := (of_decide_eq_true hGj').1
    have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun hb0 ↦ hne (Prod.ext ha0 hb0)
    exact ⟨⟨0, hk_C⟩, Fin.lt_def.mpr hbpos, (Fin.ext ha0 : a = ⟨0, hk_R⟩) ▸ h00⟩

private lemma block_row_inr_left (hRf : R_full.card = k_R) (hC : C_sub.card = k_C)
    (hll : ∀ a b,
      G (subsetSplitEquiv R_full hRf (Sum.inr a)) (subsetSplitEquiv C_sub hC (Sum.inl b)) = false)
    (a : Fin (n - k_R)) (b : Fin (n - k_C)) :
    (∃ j' < subsetSplitEquiv C_sub hC (Sum.inr b),
        G (subsetSplitEquiv R_full hRf (Sum.inr a)) j' = true) ↔
      ∃ b' < b,
        G (subsetSplitEquiv R_full hRf (Sum.inr a))
          (subsetSplitEquiv C_sub hC (Sum.inr b')) = true := by
  refine ⟨fun ⟨j', hj', hGj'⟩ ↦ ?_, fun ⟨b', hb', hGb'⟩ ↦
    ⟨_, subsetSplitEquiv_inr_lt_inr C_sub hC hb', hGb'⟩⟩
  obtain ⟨b' | b', rfl⟩ := (subsetSplitEquiv C_sub hC).surjective j'
  · rw [hll a b'] at hGj'; cases hGj'
  · exact ⟨b', (subsetSplitEquiv_inr_lt_inr_iff C_sub hC b' b).mp hj', hGj'⟩

private lemma block_row_inr_right (hRf : R_full.card = k_R) (hC : C_sub.card = k_C)
    (hll : ∀ a b,
      G (subsetSplitEquiv R_full hRf (Sum.inr a)) (subsetSplitEquiv C_sub hC (Sum.inl b)) = false)
    (a : Fin (n - k_R)) (b : Fin (n - k_C)) :
    (∃ j' > subsetSplitEquiv C_sub hC (Sum.inr b),
        G (subsetSplitEquiv R_full hRf (Sum.inr a)) j' = true) ↔
      ∃ b' > b,
        G (subsetSplitEquiv R_full hRf (Sum.inr a))
          (subsetSplitEquiv C_sub hC (Sum.inr b')) = true := by
  refine ⟨fun ⟨j', hj', hGj'⟩ ↦ ?_, fun ⟨b', hb', hGb'⟩ ↦
    ⟨_, subsetSplitEquiv_inr_lt_inr C_sub hC hb', hGb'⟩⟩
  obtain ⟨b' | b', rfl⟩ := (subsetSplitEquiv C_sub hC).surjective j'
  · rw [hll a b'] at hGj'; cases hGj'
  · exact ⟨b', (subsetSplitEquiv_inr_lt_inr_iff C_sub hC b b').mp hj', hGj'⟩

private lemma block_col_inr_below (hR0_mem : (⟨0, hn⟩ : Fin n) ∈ R_full)
    (hRf : R_full.card = k_R) (hC : C_sub.card = k_C)
    (hur : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inl a))
      (subsetSplitEquiv C_sub hC (Sum.inr b)) = decide (a.val = 0 ∧ b.val = 0))
    (a : Fin (n - k_R)) (b : Fin (n - k_C)) :
    (∃ i' > subsetSplitEquiv R_full hRf (Sum.inr a),
        G i' (subsetSplitEquiv C_sub hC (Sum.inr b)) = true) ↔
      ∃ a' > a,
        G (subsetSplitEquiv R_full hRf (Sum.inr a'))
          (subsetSplitEquiv C_sub hC (Sum.inr b)) = true := by
  refine ⟨fun ⟨i', hi', hGi'⟩ ↦ ?_, fun ⟨a', ha', hGa'⟩ ↦
    ⟨_, subsetSplitEquiv_inr_lt_inr R_full hRf ha', hGa'⟩⟩
  obtain ⟨a' | a', rfl⟩ := (subsetSplitEquiv R_full hRf).surjective i'
  · rw [hur a' b] at hGi'
    have hi0 :=
      (subsetSplitEquiv_inl_eq_zero_iff R_full hRf hR0_mem a').mpr (of_decide_eq_true hGi').1
    exact False.elim
      (lt_asymm (hi0 ▸ hi') (zero_lt_subsetSplitEquiv_inr_of_mem R_full hRf hR0_mem a))
  · exact ⟨a', (subsetSplitEquiv_inr_lt_inr_iff R_full hRf a a').mp hi', hGi'⟩

private lemma block_col_inr_above_of_ne (hnk_R : 0 < n - k_R) (hnk_C : 0 < n - k_C)
    (hRf : R_full.card = k_R) (hC : C_sub.card = k_C)
    (hur : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inl a))
      (subsetSplitEquiv C_sub hC (Sum.inr b)) = decide (a.val = 0 ∧ b.val = 0))
    (h00 : G (subsetSplitEquiv R_full hRf (Sum.inr ⟨0, hnk_R⟩))
      (subsetSplitEquiv C_sub hC (Sum.inr ⟨0, hnk_C⟩)) = true)
    {a : Fin (n - k_R)} {b : Fin (n - k_C)} (hne : (a.val, b.val) ≠ (0, 0)) :
    (∃ i' < subsetSplitEquiv R_full hRf (Sum.inr a),
        G i' (subsetSplitEquiv C_sub hC (Sum.inr b)) = true) ↔
      ∃ a' < a,
        G (subsetSplitEquiv R_full hRf (Sum.inr a'))
          (subsetSplitEquiv C_sub hC (Sum.inr b)) = true := by
  refine ⟨fun ⟨i', hi', hGi'⟩ ↦ ?_, fun ⟨a', ha', hGa'⟩ ↦
    ⟨_, subsetSplitEquiv_inr_lt_inr R_full hRf ha', hGa'⟩⟩
  obtain ⟨a' | a', rfl⟩ := (subsetSplitEquiv R_full hRf).surjective i'
  · rw [hur a' b] at hGi'
    have hb0 : b.val = 0 := (of_decide_eq_true hGi').2
    have hapos : 0 < a.val := Nat.pos_of_ne_zero fun ha0 ↦ hne (Prod.ext ha0 hb0)
    exact ⟨⟨0, hnk_R⟩, Fin.lt_def.mpr hapos, (Fin.ext hb0 : b = ⟨0, hnk_C⟩) ▸ h00⟩
  · exact ⟨a', (subsetSplitEquiv_inr_lt_inr_iff R_full hRf a' a).mp hi', hGi'⟩

end BlockCoords

/-! ### Forward interweaving of two smaller CNATs -/

/-- Interweaving a size-$k$ CNAT `M` on `(insert 0 R_sub) × C_sub` and a size-$(n - k)$ CNAT `M'`
on `(insert 0 R_sub)ᶜ × C_subᶜ` (with `0 ∉ R_sub`, `0 ∉ C_sub`) yields a complete non-ambiguous
tree on `Fin n × Fin n`. -/
theorem isCompleteNonAmbiguousTree_interweaveGrid {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : CNAT k) (M' : CNAT (n - k)) :
    IsCompleteNonAmbiguousTree (interweaveGrid hk hn hR0 hR hC M.grid M'.grid) := by
  have hnk : 0 < n - k := M'.pos
  let R_full := insert (⟨0, hn⟩ : Fin n) R_sub
  let hRf : R_full.card = k := card_insert_zero_eq hk hn hR0 hR
  have hR0_mem : (⟨0, hn⟩ : Fin n) ∈ R_full := Finset.mem_insert_self _ _
  let e_R := subsetSplitEquiv R_full hRf
  let e_C := subsetSplitEquiv C_sub hC
  let G := interweaveGrid hk hn hR0 hR hC M.grid M'.grid
  have hur : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inl a))
      (subsetSplitEquiv C_sub hC (Sum.inr b)) = decide (a.val = 0 ∧ b.val = 0) :=
    fun a b ↦ interweaveGrid_apply_e_row_e_col hk hn hR0 hR hC M.grid M'.grid (Sum.inl a)
      (Sum.inr b)
  have hll : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inr a))
      (subsetSplitEquiv C_sub hC (Sum.inl b)) = false :=
    fun a b ↦ interweaveGrid_apply_e_row_e_col hk hn hR0 hR hC M.grid M'.grid (Sum.inr a)
      (Sum.inl b)
  have hinl : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inl a))
      (subsetSplitEquiv C_sub hC (Sum.inl b)) = M.grid a b :=
    fun a b ↦ interweaveGrid_apply_e_row_e_col hk hn hR0 hR hC M.grid M'.grid (Sum.inl a)
      (Sum.inl b)
  have hinr : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inr a))
      (subsetSplitEquiv C_sub hC (Sum.inr b)) = M'.grid a b :=
    fun a b ↦ interweaveGrid_apply_e_row_e_col hk hn hR0 hR hC M.grid M'.grid (Sum.inr a)
      (Sum.inr b)
  have hG00 : G ⟨0, hn⟩ ⟨0, hn⟩ = true :=
    interweaveGrid_zero_zero hk hn hR0 hR hC0 hC M.grid M'.grid
  have hM00 : G (subsetSplitEquiv R_full hRf (Sum.inl ⟨0, hk⟩))
      (subsetSplitEquiv C_sub hC (Sum.inl ⟨0, hk⟩)) = true := by
    rw [hinl]; exact M.isNonAmbiguousTree.root_mem
  have hM'00 : G (subsetSplitEquiv R_full hRf (Sum.inr ⟨0, hnk⟩))
      (subsetSplitEquiv C_sub hC (Sum.inr ⟨0, hnk⟩)) = true := by
    rw [hinr]; exact M'.isNonAmbiguousTree.root_mem
  change IsCompleteNonAmbiguousTree G
  rw [isCompleteNonAmbiguousTree_def, isNonAmbiguousTree_def]
  refine ⟨⟨⟨hn, hn, hG00⟩, fun i j hij hne ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · obtain ⟨a | a, rfl⟩ := e_R.surjective i <;> obtain ⟨b | b, rfl⟩ := e_C.surjective j
    · by_cases hab : (a.val, b.val) = (0, 0)
      · have ha0 : a = ⟨0, hk⟩ := Fin.ext (congrArg Prod.fst hab)
        subst ha0
        rw [block_col_inl_above hRf hC hll]
        have hno : ¬ ∃ a' < (⟨0, hk⟩ : Fin k), G (e_R (Sum.inl a')) (e_C (Sum.inl b)) = true :=
          fun ⟨a', ha', _⟩ ↦ Nat.not_lt_zero a'.val ha'
        have hrow0 := subsetSplitEquiv_inl_zero R_full hRf hR0_mem hk
        exact iff_of_false hno (not_not.mpr ⟨⟨0, hn⟩,
          zero_lt_subsetSplitEquiv_inl_of_notMem C_sub hC hC0 b, hrow0.symm ▸ hG00⟩)
      · rw [block_col_inl_above hRf hC hll, block_row_inl_left_of_ne hk hk hRf hC hur hM00 hab]
        simp_rw [hinl]
        exact M.isNonAmbiguousTree.nonambig (hinl a b ▸ hij) hab
    · rw [hur a b] at hij
      have hi0 := (subsetSplitEquiv_inl_eq_zero_iff R_full hRf hR0_mem a).mpr
        (of_decide_eq_true hij).1
      have hj0 := (subsetSplitEquiv_inr_eq_zero_iff C_sub hC hC0 b).mpr (of_decide_eq_true hij).2
      exact False.elim (hne (by rw [hi0, hj0]))
    · rw [hll a b] at hij; cases hij
    · by_cases hab : (a.val, b.val) = (0, 0)
      · have hb0 : b = ⟨0, hnk⟩ := Fin.ext (congrArg Prod.snd hab)
        subst hb0
        rw [block_row_inr_left hRf hC hll]
        have hno : ¬ ∃ b' < (⟨0, hnk⟩ : Fin (n - k)),
            G (e_R (Sum.inr a)) (e_C (Sum.inr b')) = true :=
          fun ⟨b', hb', _⟩ ↦ Nat.not_lt_zero b'.val hb'
        have hcol0 := subsetSplitEquiv_inr_zero C_sub hC hC0 hnk
        exact iff_of_true ⟨⟨0, hn⟩,
          zero_lt_subsetSplitEquiv_inr_of_mem R_full hRf hR0_mem a, hcol0.symm ▸ hG00⟩ hno
      · rw [block_col_inr_above_of_ne hnk hnk hRf hC hur hM'00 hab,
          block_row_inr_left hRf hC hll]
        simp_rw [hinr]
        exact M'.isNonAmbiguousTree.nonambig (hinr a b ▸ hij) hab
  · obtain ⟨a | a, rfl⟩ := e_R.surjective i
    · obtain ⟨b, hb⟩ := M.isNonAmbiguousTree.row_nonempty a
      exact ⟨e_C (Sum.inl b), (hinl a b).trans hb⟩
    · obtain ⟨b, hb⟩ := M'.isNonAmbiguousTree.row_nonempty a
      exact ⟨e_C (Sum.inr b), (hinr a b).trans hb⟩
  · obtain ⟨b | b, rfl⟩ := e_C.surjective j
    · obtain ⟨a, ha⟩ := M.isNonAmbiguousTree.col_nonempty b
      exact ⟨e_R (Sum.inl a), (hinl a b).trans ha⟩
    · obtain ⟨a, ha⟩ := M'.isNonAmbiguousTree.col_nonempty b
      exact ⟨e_R (Sum.inr a), (hinr a b).trans ha⟩
  · obtain ⟨a | a, rfl⟩ := e_R.surjective i <;> obtain ⟨b | b, rfl⟩ := e_C.surjective j
    · rw [block_col_inl_below hRf hC hll, block_row_inl_right hRf hC0 hC hur]
      simp_rw [hinl]
      exact M.isCompleteNonAmbiguousTree.2 a b (hinl a b ▸ hij)
    · rw [hur a b] at hij
      have hi0 := (subsetSplitEquiv_inl_eq_zero_iff R_full hRf hR0_mem a).mpr
        (of_decide_eq_true hij).1
      have hj0 := (subsetSplitEquiv_inr_eq_zero_iff C_sub hC hC0 b).mpr (of_decide_eq_true hij).2
      have hrow0 := subsetSplitEquiv_inl_zero R_full hRf hR0_mem hk
      have hcol0 := subsetSplitEquiv_inr_zero C_sub hC hC0 hnk
      rw [hi0, hj0]
      exact iff_of_true
        ⟨e_R (Sum.inr ⟨0, hnk⟩),
          zero_lt_subsetSplitEquiv_inr_of_mem R_full hRf hR0_mem ⟨0, hnk⟩, hcol0 ▸ hM'00⟩
        ⟨e_C (Sum.inl ⟨0, hk⟩),
          zero_lt_subsetSplitEquiv_inl_of_notMem C_sub hC hC0 ⟨0, hk⟩, hrow0 ▸ hM00⟩
    · rw [hll a b] at hij; cases hij
    · rw [block_col_inr_below hR0_mem hRf hC hur, block_row_inr_right hRf hC hll]
      simp_rw [hinr]
      exact M'.isCompleteNonAmbiguousTree.2 a b (hinr a b ▸ hij)

/-- Construct a size-$n$ CNAT by interweaving a size-$k$ CNAT `M` and a size-$(n - k)$ CNAT `M'`
along row choice `R_sub` (`0 ∉ R_sub`, `|R_sub| = k - 1`) and column choice `C_sub`
(`0 ∉ C_sub`, `|C_sub| = k`). -/
def interweaveCNAT {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : CNAT k) (M' : CNAT (n - k)) : CNAT n :=
  ⟨interweaveGrid hk hn hR0 hR hC M.grid M'.grid,
    isCompleteNonAmbiguousTree_interweaveGrid hk hn hR0 hR hC0 hC M M'⟩

/-- Definitional expansion of `interweaveCNAT`. -/
theorem interweaveCNAT_def {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : CNAT k) (M' : CNAT (n - k)) :
    interweaveCNAT hk hn hR0 hR hC0 hC M M' =
      ⟨interweaveGrid hk hn hR0 hR hC M.grid M'.grid,
        isCompleteNonAmbiguousTree_interweaveGrid hk hn hR0 hR hC0 hC M M'⟩ := by
  rfl

/-- Underlying Boolean grid of `interweaveCNAT`. -/
@[simp, grind =]
theorem interweaveCNAT_grid {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : CNAT k) (M' : CNAT (n - k)) :
    (interweaveCNAT hk hn hR0 hR hC0 hC M M').grid =
      interweaveGrid hk hn hR0 hR hC M.grid M'.grid := by
  rfl

private lemma cnat_toMatrix_eq_boolGridToMatrix {m : ℕ} (T : CNAT m) :
    T.toMatrix = boolGridToMatrix T.grid := by
  ext i j
  rw [CNAT.toMatrix_apply, boolGridToMatrix_apply]

/-- Determinant of an interweaved CNAT in terms of the row/column index sums and the determinants
of the two smaller CNATs. -/
theorem det_interweaveCNAT {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : CNAT k) (M' : CNAT (n - k)) :
    (interweaveCNAT hk hn hR0 hR hC0 hC M M').toMatrix.det =
      (-1 : ℤ) ^ ((∑ x ∈ R_sub, x.val) + (∑ y ∈ C_sub, y.val)) *
        M.toMatrix.det * M'.toMatrix.det := by
  rw [cnat_toMatrix_eq_boolGridToMatrix, interweaveCNAT_grid, det_interweaveGrid,
    ← cnat_toMatrix_eq_boolGridToMatrix, ← cnat_toMatrix_eq_boolGridToMatrix]

/-! ### Root-branch indicator and row/column constancy -/

/-- Branch indicator of a non-root vertex `v` in a non-ambiguous tree: `true` if the unique
precursor path from `v` to `(0, 0)` enters the root horizontally along row `0`, and `false` if it
enters the root vertically along column `0`. -/
def natRootBranch {m n : ℕ} {G : Fin m → Fin n → Bool} (hG : IsNonAmbiguousTree G)
    (v : natVertices G) (hv : v ≠ natRoot hG) : Bool :=
  if hp : natParent hG v hv = natRoot hG then
    decide (v.1.1.val = 0)
  else
    natRootBranch hG (natParent hG v hv) hp
termination_by v.1.1.val + v.1.2.val
decreasing_by exact natParent_coordSum_lt hG v hv

/-- Unfolding equation for `natRootBranch`. -/
theorem natRootBranch_eq {m n : ℕ} {G : Fin m → Fin n → Bool} (hG : IsNonAmbiguousTree G)
    (v : natVertices G) (hv : v ≠ natRoot hG) :
    natRootBranch hG v hv =
      if hp : natParent hG v hv = natRoot hG then
        decide (v.1.1.val = 0)
      else
        natRootBranch hG (natParent hG v hv) hp := by
  rw [natRootBranch]

private lemma natRootBranch_eq_of_natParent_eq {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) {v p : natVertices G} (hv : v ≠ natRoot hG)
    (hpar : natParent hG v hv = p) (hp : p ≠ natRoot hG) :
    natRootBranch hG v hv = natRootBranch hG p hp := by
  rw [natRootBranch_eq]
  split_ifs with h
  · exact False.elim (hp (hpar ▸ h))
  · cases hpar; rfl

/-- Every non-root vertex in row `0` has `natRootBranch = true`. -/
theorem natRootBranch_eq_true_of_row_zero {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) (hv : v ≠ natRoot hG)
    (hi : v.1.1.val = 0) : natRootBranch hG v hv = true := by
  rw [natRootBranch_eq]
  split_ifs with hp
  · exact decide_eq_true hi
  · rcases natParent_eq_cases (hG := hG) (hw := hv) rfl with ⟨hlt, _⟩ | ⟨_, hrow⟩
    · exact False.elim (by omega)
    · exact natRootBranch_eq_true_of_row_zero hG (natParent hG v hv) hp (hrow ▸ hi)
termination_by v.1.1.val + v.1.2.val
decreasing_by exact natParent_coordSum_lt hG v hv

/-- Every non-root vertex in column `0` has `natRootBranch = false`. -/
theorem natRootBranch_eq_false_of_col_zero {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) (v : natVertices G) (hv : v ≠ natRoot hG)
    (hj : v.1.2.val = 0) : natRootBranch hG v hv = false := by
  rw [natRootBranch_eq]
  split_ifs with hp
  · exact decide_eq_false fun hi ↦ (natVertices_ne_root_iff hG v).mp hv (Prod.ext hi hj)
  · rcases natParent_eq_cases (hG := hG) (hw := hv) rfl with ⟨_, hcol⟩ | ⟨hlt, _⟩
    · exact natRootBranch_eq_false_of_col_zero hG (natParent hG v hv) hp (hcol ▸ hj)
    · exact False.elim (by omega)
termination_by v.1.1.val + v.1.2.val
decreasing_by exact natParent_coordSum_lt hG v hv

private lemma natRootBranch_row_le {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) {i : Fin m} (hi : 0 < i.val)
    {j₁ j₂ : Fin n} (hle : j₁ ≤ j₂) (h₁ : G i j₁ = true) (h₂ : G i j₂ = true)
    (hv₁ : (⟨(i, j₁), h₁⟩ : natVertices G) ≠ natRoot hG)
    (hv₂ : (⟨(i, j₂), h₂⟩ : natVertices G) ≠ natRoot hG) :
    natRootBranch hG ⟨(i, j₁), h₁⟩ hv₁ = natRootBranch hG ⟨(i, j₂), h₂⟩ hv₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · rcases hp_def : natParent hG ⟨(i, j₂), h₂⟩ hv₂ with ⟨⟨pi, pj⟩, hp_dot⟩
    rcases natParent_eq_cases hp_def with ⟨hcol, hjeq⟩ | ⟨hrow, hieq⟩
    · change j₂ = pj at hjeq; subst pj
      exact False.elim (hG.not_both_precursors h₂ ⟨⟨pi, hcol, hp_dot⟩, ⟨j₁, hlt, h₁⟩⟩)
    · change i = pi at hieq; subst pi
      have hp_ne : (⟨(i, pj), hp_dot⟩ : natVertices G) ≠ natRoot hG :=
        (natVertices_ne_root_iff hG _).mpr fun hc ↦ Nat.ne_of_gt hi (congrArg Prod.fst hc)
      have hspec := (natParent_row_eq_iff hG ⟨(i, pj), hp_dot⟩ ⟨(i, j₂), h₂⟩ hv₂).mp ⟨hp_def, rfl⟩
      have hj₁_le : j₁ ≤ pj := not_lt.mp fun hgt ↦ by
        have hf := hspec.2.2 j₁ hgt hlt; rw [h₁] at hf; cases hf
      rw [natRootBranch_eq_of_natParent_eq hG hv₂ hp_def hp_ne]
      exact natRootBranch_row_le hG hi hj₁_le h₁ hp_dot hv₁ hp_ne
termination_by j₂.val
decreasing_by exact hrow

/-- In any row `i` with `0 < i.val`, all dotted cells share the same `natRootBranch`. -/
theorem natRootBranch_row_eq {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) {i : Fin m} (hi : 0 < i.val)
    {j₁ j₂ : Fin n} (h₁ : G i j₁ = true) (h₂ : G i j₂ = true)
    (hv₁ : (⟨(i, j₁), h₁⟩ : natVertices G) ≠ natRoot hG)
    (hv₂ : (⟨(i, j₂), h₂⟩ : natVertices G) ≠ natRoot hG) :
    natRootBranch hG ⟨(i, j₁), h₁⟩ hv₁ = natRootBranch hG ⟨(i, j₂), h₂⟩ hv₂ :=
  (le_total j₁ j₂).elim (fun h ↦ natRootBranch_row_le hG hi h h₁ h₂ hv₁ hv₂)
    fun h ↦ (natRootBranch_row_le hG hi h h₂ h₁ hv₂ hv₁).symm

private lemma natRootBranch_col_le {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) {j : Fin n} (hj : 0 < j.val)
    {i₁ i₂ : Fin m} (hle : i₁ ≤ i₂) (h₁ : G i₁ j = true) (h₂ : G i₂ j = true)
    (hv₁ : (⟨(i₁, j), h₁⟩ : natVertices G) ≠ natRoot hG)
    (hv₂ : (⟨(i₂, j), h₂⟩ : natVertices G) ≠ natRoot hG) :
    natRootBranch hG ⟨(i₁, j), h₁⟩ hv₁ = natRootBranch hG ⟨(i₂, j), h₂⟩ hv₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · rcases hp_def : natParent hG ⟨(i₂, j), h₂⟩ hv₂ with ⟨⟨pi, pj⟩, hp_dot⟩
    rcases natParent_eq_cases hp_def with ⟨hcol, hjeq⟩ | ⟨hrow, hieq⟩
    · change j = pj at hjeq; subst pj
      have hp_ne : (⟨(pi, j), hp_dot⟩ : natVertices G) ≠ natRoot hG :=
        (natVertices_ne_root_iff hG _).mpr fun hc ↦ Nat.ne_of_gt hj (congrArg Prod.snd hc)
      have hspec := (natParent_col_eq_iff hG ⟨(pi, j), hp_dot⟩ ⟨(i₂, j), h₂⟩ hv₂).mp ⟨hp_def, rfl⟩
      have hi₁_le : i₁ ≤ pi := not_lt.mp fun hgt ↦ by
        have hf := hspec.2.2 i₁ hgt hlt; rw [h₁] at hf; cases hf
      rw [natRootBranch_eq_of_natParent_eq hG hv₂ hp_def hp_ne]
      exact natRootBranch_col_le hG hj hi₁_le h₁ hp_dot hv₁ hp_ne
    · change i₂ = pi at hieq; subst pi
      exact False.elim (hG.not_both_precursors h₂ ⟨⟨i₁, hlt, h₁⟩, ⟨pj, hrow, hp_dot⟩⟩)
termination_by i₂.val
decreasing_by exact hcol

/-- In any column `j` with `0 < j.val`, all dotted cells share the same `natRootBranch`. -/
theorem natRootBranch_col_eq {m n : ℕ} {G : Fin m → Fin n → Bool}
    (hG : IsNonAmbiguousTree G) {j : Fin n} (hj : 0 < j.val)
    {i₁ i₂ : Fin m} (h₁ : G i₁ j = true) (h₂ : G i₂ j = true)
    (hv₁ : (⟨(i₁, j), h₁⟩ : natVertices G) ≠ natRoot hG)
    (hv₂ : (⟨(i₂, j), h₂⟩ : natVertices G) ≠ natRoot hG) :
    natRootBranch hG ⟨(i₁, j), h₁⟩ hv₁ = natRootBranch hG ⟨(i₂, j), h₂⟩ hv₂ :=
  (le_total i₁ i₂).elim (fun h ↦ natRootBranch_col_le hG hj h h₁ h₂ hv₁ hv₂)
    fun h ↦ (natRootBranch_col_le hG hj h h₂ h₁ hv₂ hv₁).symm

/-! ### Converse subgrid extraction and root-removal equivalence -/

private lemma isCompleteNonAmbiguousTree_inl_block {n k_R k_C : ℕ} (hk_R : 1 ≤ k_R)
    (hk_C : 1 ≤ k_C) {hn : 0 < n} {R_full C_sub : Finset (Fin n)}
    (hRf : R_full.card = k_R) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k_C)
    {G : Fin n → Fin n → Bool} (hG : IsCompleteNonAmbiguousTree G)
    (hur : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inl a))
      (subsetSplitEquiv C_sub hC (Sum.inr b)) = decide (a.val = 0 ∧ b.val = 0))
    (hll : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inr a))
      (subsetSplitEquiv C_sub hC (Sum.inl b)) = false)
    (h00 : G (subsetSplitEquiv R_full hRf (Sum.inl ⟨0, hk_R⟩))
      (subsetSplitEquiv C_sub hC (Sum.inl ⟨0, hk_C⟩)) = true) :
    IsCompleteNonAmbiguousTree (fun a b ↦
      G (subsetSplitEquiv R_full hRf (Sum.inl a)) (subsetSplitEquiv C_sub hC (Sum.inl b))) := by
  let e_R := subsetSplitEquiv R_full hRf
  let e_C := subsetSplitEquiv C_sub hC
  rw [isCompleteNonAmbiguousTree_def, isNonAmbiguousTree_def]
  refine ⟨⟨⟨hk_R, hk_C, h00⟩, fun a b hab hne ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · have hneG : ((e_R (Sum.inl a)).val, (e_C (Sum.inl b)).val) ≠ (0, 0) := fun hc ↦
      (zero_lt_subsetSplitEquiv_inl_of_notMem C_sub hC hC0 b).ne' (Fin.ext (congrArg Prod.snd hc))
    rw [← block_col_inl_above hRf hC hll,
      ← block_row_inl_left_of_ne hk_R hk_C hRf hC hur h00 hne]
    exact hG.1.nonambig hab hneG
  · by_cases ha0 : a.val = 0
    · exact ⟨⟨0, hk_C⟩, (Fin.ext ha0 : a = ⟨0, hk_R⟩) ▸ h00⟩
    · obtain ⟨j, hj⟩ := hG.1.row_nonempty (e_R (Sum.inl a))
      obtain ⟨b | b, rfl⟩ := e_C.surjective j
      · exact ⟨b, hj⟩
      · rw [hur a b] at hj; exact False.elim (ha0 (of_decide_eq_true hj).1)
  · obtain ⟨i, hi⟩ := hG.1.col_nonempty (e_C (Sum.inl b))
    obtain ⟨a | a, rfl⟩ := e_R.surjective i
    · exact ⟨a, hi⟩
    · rw [hll a b] at hi; cases hi
  · rw [← block_col_inl_below hRf hC hll, ← block_row_inl_right hRf hC0 hC hur]
    exact hG.2 _ _ hab

private lemma isCompleteNonAmbiguousTree_inr_block {n k_R k_C : ℕ} (hnk_R : 0 < n - k_R)
    (hnk_C : 0 < n - k_C) {hn : 0 < n} {R_full C_sub : Finset (Fin n)}
    (hR0_mem : (⟨0, hn⟩ : Fin n) ∈ R_full) (hRf : R_full.card = k_R) (hC : C_sub.card = k_C)
    {G : Fin n → Fin n → Bool} (hG : IsCompleteNonAmbiguousTree G)
    (hur : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inl a))
      (subsetSplitEquiv C_sub hC (Sum.inr b)) = decide (a.val = 0 ∧ b.val = 0))
    (hll : ∀ a b, G (subsetSplitEquiv R_full hRf (Sum.inr a))
      (subsetSplitEquiv C_sub hC (Sum.inl b)) = false)
    (h00 : G (subsetSplitEquiv R_full hRf (Sum.inr ⟨0, hnk_R⟩))
      (subsetSplitEquiv C_sub hC (Sum.inr ⟨0, hnk_C⟩)) = true) :
    IsCompleteNonAmbiguousTree (fun a b ↦
      G (subsetSplitEquiv R_full hRf (Sum.inr a)) (subsetSplitEquiv C_sub hC (Sum.inr b))) := by
  let e_R := subsetSplitEquiv R_full hRf
  let e_C := subsetSplitEquiv C_sub hC
  rw [isCompleteNonAmbiguousTree_def, isNonAmbiguousTree_def]
  refine ⟨⟨⟨hnk_R, hnk_C, h00⟩, fun a b hab hne ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · have hneG : ((e_R (Sum.inr a)).val, (e_C (Sum.inr b)).val) ≠ (0, 0) := fun hc ↦
      (zero_lt_subsetSplitEquiv_inr_of_mem R_full hRf hR0_mem a).ne'
        (Fin.ext (congrArg Prod.fst hc))
    rw [← block_col_inr_above_of_ne hnk_R hnk_C hRf hC hur h00 hne,
      ← block_row_inr_left hRf hC hll]
    exact hG.1.nonambig hab hneG
  · obtain ⟨j, hj⟩ := hG.1.row_nonempty (e_R (Sum.inr a))
    obtain ⟨b | b, rfl⟩ := e_C.surjective j
    · rw [hll a b] at hj; cases hj
    · exact ⟨b, hj⟩
  · by_cases hb0 : b.val = 0
    · exact ⟨⟨0, hnk_R⟩, (Fin.ext hb0 : b = ⟨0, hnk_C⟩) ▸ h00⟩
    · obtain ⟨i, hi⟩ := hG.1.col_nonempty (e_C (Sum.inr b))
      obtain ⟨a | a, rfl⟩ := e_R.surjective i
      · rw [hur a b] at hi; exact False.elim (hb0 (of_decide_eq_true hi).2)
      · exact ⟨a, hi⟩
  · rw [← block_col_inr_below hR0_mem hRf hC hur, ← block_row_inr_right hRf hC hll]
    exact hG.2 _ _ hab

private def cnatRowSub {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).filter fun i ↦
    ∃ (j : Fin n) (hj : T.grid i j = true)
      (hv : (⟨(i, j), hj⟩ : natVertices T.grid) ≠ natRoot T.isNonAmbiguousTree),
      natRootBranch T.isNonAmbiguousTree ⟨(i, j), hj⟩ hv = true

private def cnatColSub {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).filter fun j ↦
    ∃ (i : Fin n) (hi : T.grid i j = true)
      (hv : (⟨(i, j), hi⟩ : natVertices T.grid) ≠ natRoot T.isNonAmbiguousTree),
      natRootBranch T.isNonAmbiguousTree ⟨(i, j), hi⟩ hv = true

private lemma zero_notMem_cnatRowSub {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) :
    (⟨0, by omega⟩ : Fin n) ∉ cnatRowSub hn T := by simp [cnatRowSub]

private lemma zero_notMem_cnatColSub {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) :
    (⟨0, by omega⟩ : Fin n) ∉ cnatColSub hn T := by simp [cnatColSub]

private lemma mem_insert_cnatRowSub_iff {n : ℕ} (hn : 2 ≤ n) (T : CNAT n)
    {i j : Fin n} (hij : T.grid i j = true)
    (hv : (⟨(i, j), hij⟩ : natVertices T.grid) ≠ natRoot T.isNonAmbiguousTree) :
    i ∈ insert (⟨0, by omega⟩ : Fin n) (cnatRowSub hn T) ↔
      natRootBranch T.isNonAmbiguousTree ⟨(i, j), hij⟩ hv = true := by
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0
    exact iff_of_true (Finset.mem_insert_self _ _)
      (natRootBranch_eq_true_of_row_zero T.isNonAmbiguousTree _ hv rfl)
  · refine ⟨fun hm ↦ ?_, fun hbr ↦ Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩, j, hij, hv, hbr⟩)⟩
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact False.elim (hi0 rfl)
    · obtain ⟨j', hj', hv', hbr⟩ := (Finset.mem_filter.mp hm').2
      exact (natRootBranch_row_eq T.isNonAmbiguousTree
        (Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)) hij hj' hv hv').trans hbr

private lemma mem_cnatColSub_iff {n : ℕ} (hn : 2 ≤ n) (T : CNAT n)
    {i j : Fin n} (hij : T.grid i j = true)
    (hv : (⟨(i, j), hij⟩ : natVertices T.grid) ≠ natRoot T.isNonAmbiguousTree) :
    j ∈ cnatColSub hn T ↔
      natRootBranch T.isNonAmbiguousTree ⟨(i, j), hij⟩ hv = true := by
  by_cases hj0 : j = ⟨0, by omega⟩
  · subst hj0
    exact iff_of_false (zero_notMem_cnatColSub hn T)
      (by rw [natRootBranch_eq_false_of_col_zero T.isNonAmbiguousTree _ hv rfl]; decide)
  · refine ⟨fun hm ↦ ?_, fun hbr ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩, i, hij, hv, hbr⟩⟩
    obtain ⟨i', hi', hv', hbr⟩ := (Finset.mem_filter.mp hm).2
    exact (natRootBranch_col_eq T.isNonAmbiguousTree
      (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)) hij hi' hv hv').trans hbr

private lemma cnat_grid_notMem_mem {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) {i j : Fin n}
    (hi : i ∉ insert (⟨0, by omega⟩ : Fin n) (cnatRowSub hn T)) (hj : j ∈ cnatColSub hn T) :
    T.grid i j = false := by
  by_contra ht
  have hij : T.grid i j = true := Bool.eq_true_of_not_eq_false ht
  have hv : (⟨(i, j), hij⟩ : natVertices T.grid) ≠ natRoot T.isNonAmbiguousTree :=
    (natVertices_ne_root_iff T.isNonAmbiguousTree _).mpr fun hc ↦
      hi (Finset.mem_insert.mpr (Or.inl (Fin.ext (congrArg Prod.fst hc))))
  exact hi ((mem_insert_cnatRowSub_iff hn T hij hv).mpr ((mem_cnatColSub_iff hn T hij hv).mp hj))

private lemma cnat_grid_mem_notMem {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) {i j : Fin n}
    (hi : i ∈ insert (⟨0, by omega⟩ : Fin n) (cnatRowSub hn T)) (hj : j ∉ cnatColSub hn T) :
    T.grid i j = decide (i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩) := by
  by_cases h0 : i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩
  · rcases h0 with ⟨rfl, rfl⟩; simpa using T.isNonAmbiguousTree.root_mem
  · rw [decide_eq_false h0]
    by_contra ht
    have hij : T.grid i j = true := Bool.eq_true_of_not_eq_false ht
    have hv : (⟨(i, j), hij⟩ : natVertices T.grid) ≠ natRoot T.isNonAmbiguousTree :=
      (natVertices_ne_root_iff T.isNonAmbiguousTree _).mpr fun hc ↦
        h0 ⟨Fin.ext (congrArg Prod.fst hc), Fin.ext (congrArg Prod.snd hc)⟩
    exact hj ((mem_cnatColSub_iff hn T hij hv).mpr ((mem_insert_cnatRowSub_iff hn T hij hv).mp hi))

private lemma cnat_root_children_nonempty {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) :
    (∃ i' : Fin n, ⟨0, by omega⟩ < i' ∧ T.grid i' ⟨0, by omega⟩ = true) ∧
      (∃ j' : Fin n, ⟨0, by omega⟩ < j' ∧ T.grid ⟨0, by omega⟩ j' = true) := by
  have hG := T.isNonAmbiguousTree
  have hC := T.isCompleteNonAmbiguousTree
  have hS : (Finset.univ.erase (natRoot hG)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_natVertices_eq hC]
    omega
  obtain ⟨w, hw_mem, hw_min⟩ :=
    Finset.exists_min_image (Finset.univ.erase (natRoot hG))
      (fun v : natVertices T.grid ↦ v.1.1.val + v.1.2.val) hS
  have hw : w ≠ natRoot hG := (Finset.mem_erase.mp hw_mem).1
  have hpar_root : natParent hG w hw = natRoot hG := by_contra fun hp ↦
    not_lt_of_ge (hw_min _ (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩))
      (natParent_coordSum_lt hG w hw)
  have hnot_leaf : ¬ isNatLeaf T.grid ⟨0, by omega⟩ ⟨0, by omega⟩ := fun hleaf ↦
    Finset.card_ne_zero.mpr ⟨w, (mem_natChildren_iff hG (natRoot hG) w).mpr ⟨hw, hpar_root⟩⟩
      ((card_natChildren_eq_zero_iff_isNatLeaf hG (natRoot hG)).mpr hleaf)
  have hiff := hC.2 ⟨0, by omega⟩ ⟨0, by omega⟩ hG.root_mem
  by_cases h1 : ∃ i' : Fin n, ⟨0, by omega⟩ < i' ∧ T.grid i' ⟨0, by omega⟩ = true
  · exact ⟨h1, hiff.mp h1⟩
  · refine False.elim (hnot_leaf ⟨hG.root_mem, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩)
    · exact Bool.eq_false_iff.mpr fun ht ↦ h1 ⟨i', hi', ht⟩
    · exact Bool.eq_false_iff.mpr fun ht ↦ h1 (hiff.mpr ⟨j', hj', ht⟩)

private lemma cnat_decomp_props {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) :
    let r0 : Fin n := ⟨0, by omega⟩
    let R_full := insert r0 (cnatRowSub hn T)
    let C_sub := cnatColSub hn T
    1 ≤ C_sub.card ∧ 0 < n - C_sub.card ∧ R_full.card = C_sub.card ∧
      (1 ≤ C_sub.card → ∀ hRf : R_full.card = C_sub.card,
        IsCompleteNonAmbiguousTree (fun a b ↦
          T.grid (subsetSplitEquiv R_full hRf (Sum.inl a))
            (subsetSplitEquiv C_sub rfl (Sum.inl b)))) ∧
      (0 < n - C_sub.card → ∀ hRf : R_full.card = C_sub.card,
        IsCompleteNonAmbiguousTree (fun a b ↦
          T.grid (subsetSplitEquiv R_full hRf (Sum.inr a))
            (subsetSplitEquiv C_sub rfl (Sum.inr b)))) := by
  intro r0 R_full C_sub
  obtain ⟨⟨i₁, hi₁, hGi₁⟩, ⟨j₁, hj₁, hGj₁⟩⟩ := cnat_root_children_nonempty hn T
  have hk_R : 1 ≤ R_full.card := Finset.card_pos.mpr ⟨r0, Finset.mem_insert_self _ _⟩
  have hv_j₁ : (⟨(r0, j₁), hGj₁⟩ : natVertices T.grid) ≠ natRoot T.isNonAmbiguousTree :=
    (natVertices_ne_root_iff T.isNonAmbiguousTree _).mpr fun hc ↦
      Nat.ne_of_gt hj₁ (congrArg Prod.snd hc)
  have hk_C : 1 ≤ C_sub.card := Finset.card_pos.mpr ⟨j₁, (mem_cnatColSub_iff hn T hGj₁ hv_j₁).mpr
    (natRootBranch_eq_true_of_row_zero T.isNonAmbiguousTree _ hv_j₁ rfl)⟩
  have hv_i₁ : (⟨(i₁, r0), hGi₁⟩ : natVertices T.grid) ≠ natRoot T.isNonAmbiguousTree :=
    (natVertices_ne_root_iff T.isNonAmbiguousTree _).mpr fun hc ↦
      Nat.ne_of_gt hi₁ (congrArg Prod.fst hc)
  have hi₁_nmem : i₁ ∉ R_full := fun hm ↦ by
    have hbr := (mem_insert_cnatRowSub_iff hn T hGi₁ hv_i₁).mp hm
    rw [natRootBranch_eq_false_of_col_zero T.isNonAmbiguousTree _ hv_i₁ rfl] at hbr; cases hbr
  have hnk_R : 0 < n - R_full.card := by
    rw [← card_compl_eq_sub (rfl : R_full.card = R_full.card)]
    exact Finset.card_pos.mpr ⟨i₁, Finset.mem_compl.mpr hi₁_nmem⟩
  have hnk_C : 0 < n - C_sub.card := by
    rw [← card_compl_eq_sub (rfl : C_sub.card = C_sub.card)]
    exact Finset.card_pos.mpr ⟨r0, Finset.mem_compl.mpr (zero_notMem_cnatColSub hn T)⟩
  have hur_gen : ∀ {kR} (hRf : R_full.card = kR) (a : Fin kR) (b : Fin (n - C_sub.card)),
      T.grid (subsetSplitEquiv R_full hRf (Sum.inl a))
        (subsetSplitEquiv C_sub rfl (Sum.inr b)) = decide (a.val = 0 ∧ b.val = 0) := by
    intro kR hRf a b
    rw [cnat_grid_mem_notMem hn T (subsetSplitEquiv_inl_mem R_full hRf a)
      (subsetSplitEquiv_inr_notMem C_sub rfl b)]
    exact decide_eq_decide.mpr (and_congr
      (subsetSplitEquiv_inl_eq_zero_iff R_full hRf (Finset.mem_insert_self _ _) a)
      (subsetSplitEquiv_inr_eq_zero_iff C_sub rfl (zero_notMem_cnatColSub hn T) b))
  have hll_gen : ∀ {kR} (hRf : R_full.card = kR) (a : Fin (n - kR)) (b : Fin C_sub.card),
      T.grid (subsetSplitEquiv R_full hRf (Sum.inr a))
        (subsetSplitEquiv C_sub rfl (Sum.inl b)) = false :=
    fun hRf a b ↦ cnat_grid_notMem_mem hn T (subsetSplitEquiv_inr_notMem R_full hRf a)
      (subsetSplitEquiv_inl_mem C_sub rfl b)
  have h00_inl : ∀ {kR} (hkR : 1 ≤ kR) (hRf : R_full.card = kR),
      T.grid (subsetSplitEquiv R_full hRf (Sum.inl ⟨0, hkR⟩))
        (subsetSplitEquiv C_sub rfl (Sum.inl ⟨0, hk_C⟩)) = true := by
    intro kR hkR hRf
    rw [subsetSplitEquiv_inl_zero R_full hRf (Finset.mem_insert_self _ _) hkR]
    let j₀ := subsetSplitEquiv C_sub rfl (Sum.inl ⟨0, hk_C⟩)
    change T.grid r0 j₀ = true
    by_contra hf
    let colDots := Finset.univ.filter fun i : Fin n ↦ T.grid i j₀ = true
    have hne : colDots.Nonempty := let ⟨i, hi⟩ := T.isNonAmbiguousTree.col_nonempty j₀
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := colDots.min' hne
    have hi₀_dot : T.grid i₀ j₀ = true := (Finset.mem_filter.mp (colDots.min'_mem hne)).2
    have hi₀_ne : i₀ ≠ r0 := fun heq ↦ hf (heq ▸ hi₀_dot)
    have hne_p : (i₀.val, j₀.val) ≠ (0, 0) := fun hc ↦ hi₀_ne (Fin.ext (congrArg Prod.fst hc))
    rcases T.isNonAmbiguousTree.exists_precursor hi₀_dot hne_p with ⟨i', hi', hGi'⟩ | ⟨j', hj', h⟩
    · exact absurd (Finset.min'_le colDots i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGi'⟩))
        (not_le_of_gt hi')
    · have hv₀ := (natVertices_ne_root_iff T.isNonAmbiguousTree ⟨(i₀, j₀), hi₀_dot⟩).mpr hne_p
      have hi₀_mem := (mem_insert_cnatRowSub_iff hn T hi₀_dot hv₀).mpr
        ((mem_cnatColSub_iff hn T hi₀_dot hv₀).mp (subsetSplitEquiv_inl_mem C_sub rfl ⟨0, hk_C⟩))
      have hv' := (natVertices_ne_root_iff T.isNonAmbiguousTree ⟨(i₀, j'), h⟩).mpr
        fun hc ↦ hi₀_ne (Fin.ext (congrArg Prod.fst hc))
      have hj'_mem := (mem_cnatColSub_iff hn T h hv').mpr
        ((mem_insert_cnatRowSub_iff hn T h hv').mp hi₀_mem)
      obtain ⟨b | b, rfl⟩ := (subsetSplitEquiv C_sub rfl).surjective j'
      · exact not_lt_of_ge (by
          rcases eq_or_lt_of_le (Nat.zero_le b.val) with hb0 | hblt
          · rw [show b = ⟨0, hk_C⟩ from Fin.ext hb0.symm]
          · exact le_of_lt (subsetSplitEquiv_inl_lt_inl C_sub rfl (Fin.lt_def.mpr hblt))) hj'
      · exact subsetSplitEquiv_inr_notMem C_sub rfl b hj'_mem
  have h00_inr : ∀ {kR} (hnkR : 0 < n - kR) (hRf : R_full.card = kR),
      T.grid (subsetSplitEquiv R_full hRf (Sum.inr ⟨0, hnkR⟩))
        (subsetSplitEquiv C_sub rfl (Sum.inr ⟨0, hnk_C⟩)) = true := by
    intro kR hnkR hRf
    rw [subsetSplitEquiv_inr_zero C_sub rfl (zero_notMem_cnatColSub hn T) hnk_C]
    let i₀ := subsetSplitEquiv R_full hRf (Sum.inr ⟨0, hnkR⟩)
    change T.grid i₀ r0 = true
    by_contra hf
    let rowDots := Finset.univ.filter fun j : Fin n ↦ T.grid i₀ j = true
    have hne : rowDots.Nonempty := let ⟨j, hj⟩ := T.isNonAmbiguousTree.row_nonempty i₀
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ := rowDots.min' hne
    have hj₀_dot : T.grid i₀ j₀ = true := (Finset.mem_filter.mp (rowDots.min'_mem hne)).2
    have hj₀_ne : j₀ ≠ r0 := fun heq ↦ hf (heq ▸ hj₀_dot)
    have hne_p : (i₀.val, j₀.val) ≠ (0, 0) := fun hc ↦ hj₀_ne (Fin.ext (congrArg Prod.snd hc))
    rcases T.isNonAmbiguousTree.exists_precursor hj₀_dot hne_p with ⟨i', hi', h⟩ | ⟨j', hj', hGj'⟩
    · have hi₀_nmem := subsetSplitEquiv_inr_notMem R_full hRf ⟨0, hnkR⟩
      have hj₀_nmem : j₀ ∉ C_sub := fun hm ↦ by
        rw [cnat_grid_notMem_mem hn T hi₀_nmem hm] at hj₀_dot; cases hj₀_dot
      have hi'_nmem : i' ∉ R_full := fun hm ↦ by
        have hd := cnat_grid_mem_notMem hn T hm hj₀_nmem
        rw [h, decide_eq_false (fun h0 ↦ hj₀_ne h0.2)] at hd; cases hd
      obtain ⟨a | a, rfl⟩ := (subsetSplitEquiv R_full hRf).surjective i'
      · exact hi'_nmem (subsetSplitEquiv_inl_mem R_full hRf a)
      · exact not_lt_of_ge (by
          rcases eq_or_lt_of_le (Nat.zero_le a.val) with ha0 | halt
          · rw [show a = ⟨0, hnkR⟩ from Fin.ext ha0.symm]
          · exact le_of_lt (subsetSplitEquiv_inr_lt_inr R_full hRf (Fin.lt_def.mpr halt))) hi'
    · exact absurd (Finset.min'_le rowDots j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGj'⟩))
        (not_le_of_gt hj')
  have hk_eq : R_full.card = C_sub.card := eq_of_isCompleteNonAmbiguousTree
    (isCompleteNonAmbiguousTree_inl_block hk_R hk_C rfl (zero_notMem_cnatColSub hn T) rfl
      T.isCompleteNonAmbiguousTree (hur_gen rfl) (hll_gen rfl) (h00_inl hk_R rfl))
  exact ⟨hk_C, hnk_C, hk_eq,
    fun hk hRf ↦ isCompleteNonAmbiguousTree_inl_block hk hk hRf (zero_notMem_cnatColSub hn T) rfl
      T.isCompleteNonAmbiguousTree (hur_gen hRf) (hll_gen hRf) (h00_inl hk hRf),
    fun hnk hRf ↦ isCompleteNonAmbiguousTree_inr_block hnk hnk (Finset.mem_insert_self _ _) hRf rfl
      T.isCompleteNonAmbiguousTree (hur_gen hRf) (hll_gen hRf) (h00_inr hnk hRf)⟩

private lemma natRootBranch_interweaveCNAT_inl {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : CNAT k) (M' : CNAT (n - k)) (a b : Fin k)
    (hij : (interweaveCNAT hk hn hR0 hR hC0 hC M M').grid
      (subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub) (card_insert_zero_eq hk hn hR0 hR)
        (Sum.inl a))
      (subsetSplitEquiv C_sub hC (Sum.inl b)) = true)
    (hv : (⟨(_, _), hij⟩ : natVertices (interweaveCNAT hk hn hR0 hR hC0 hC M M').grid) ≠
      natRoot (interweaveCNAT hk hn hR0 hR hC0 hC M M').isNonAmbiguousTree) :
    natRootBranch (interweaveCNAT hk hn hR0 hR hC0 hC M M').isNonAmbiguousTree
      ⟨(_, _), hij⟩ hv = true := by
  let hRf := card_insert_zero_eq hk hn hR0 hR
  let e_R := subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub) hRf
  let e_C := subsetSplitEquiv C_sub hC
  let T := interweaveCNAT hk hn hR0 hR hC0 hC M M'
  by_cases ha0 : a.val = 0
  · exact natRootBranch_eq_true_of_row_zero T.isNonAmbiguousTree _ hv
      (congrArg Fin.val
        ((subsetSplitEquiv_inl_eq_zero_iff _ hRf (Finset.mem_insert_self _ _) a).mpr ha0))
  · rcases hp_def : natParent T.isNonAmbiguousTree ⟨(e_R (Sum.inl a), e_C (Sum.inl b)), hij⟩ hv
      with ⟨⟨pi, pj⟩, hp_dot⟩
    rcases natParent_eq_cases hp_def with ⟨hcol, hjeq⟩ | ⟨hrow, hieq⟩
    · change e_C (Sum.inl b) = pj at hjeq; subst pj
      obtain ⟨a' | a', rfl⟩ := e_R.surjective pi
      · have halt : a' < a := (subsetSplitEquiv_inl_lt_inl_iff _ hRf a' a).mp hcol
        have hp_ne : (⟨(e_R (Sum.inl a'), e_C (Sum.inl b)), hp_dot⟩ : natVertices T.grid) ≠
            natRoot T.isNonAmbiguousTree :=
          (natVertices_ne_root_iff T.isNonAmbiguousTree _).mpr fun hc ↦
            (zero_lt_subsetSplitEquiv_inl_of_notMem C_sub hC hC0 b).ne'
              (Fin.ext (congrArg Prod.snd hc))
        rw [natRootBranch_eq_of_natParent_eq T.isNonAmbiguousTree hv hp_def hp_ne]
        exact natRootBranch_interweaveCNAT_inl hk hn hR0 hR hC0 hC M M' a' b hp_dot hp_ne
      · rw [interweaveCNAT_grid, interweaveGrid_apply_e_row_e_col] at hp_dot; cases hp_dot
    · change e_R (Sum.inl a) = pi at hieq; subst pi
      obtain ⟨b' | b', rfl⟩ := e_C.surjective pj
      · have hblt : b' < b := (subsetSplitEquiv_inl_lt_inl_iff C_sub hC b' b).mp hrow
        have hp_ne : (⟨(e_R (Sum.inl a), e_C (Sum.inl b')), hp_dot⟩ : natVertices T.grid) ≠
            natRoot T.isNonAmbiguousTree :=
          (natVertices_ne_root_iff T.isNonAmbiguousTree _).mpr fun hc ↦
            (zero_lt_subsetSplitEquiv_inl_of_notMem C_sub hC hC0 b').ne'
              (Fin.ext (congrArg Prod.snd hc))
        rw [natRootBranch_eq_of_natParent_eq T.isNonAmbiguousTree hv hp_def hp_ne]
        exact natRootBranch_interweaveCNAT_inl hk hn hR0 hR hC0 hC M M' a b' hp_dot hp_ne
      · rw [interweaveCNAT_grid, interweaveGrid_apply_e_row_e_col] at hp_dot
        exact False.elim (ha0 (of_decide_eq_true hp_dot).1)
termination_by a.val + b.val
decreasing_by all_goals omega

private lemma natRootBranch_interweaveCNAT_inr {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : CNAT k) (M' : CNAT (n - k)) (a b : Fin (n - k))
    (hij : (interweaveCNAT hk hn hR0 hR hC0 hC M M').grid
      (subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub) (card_insert_zero_eq hk hn hR0 hR)
        (Sum.inr a))
      (subsetSplitEquiv C_sub hC (Sum.inr b)) = true)
    (hv : (⟨(_, _), hij⟩ : natVertices (interweaveCNAT hk hn hR0 hR hC0 hC M M').grid) ≠
      natRoot (interweaveCNAT hk hn hR0 hR hC0 hC M M').isNonAmbiguousTree) :
    natRootBranch (interweaveCNAT hk hn hR0 hR hC0 hC M M').isNonAmbiguousTree
      ⟨(_, _), hij⟩ hv = false := by
  let hRf := card_insert_zero_eq hk hn hR0 hR
  let e_R := subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub) hRf
  let e_C := subsetSplitEquiv C_sub hC
  let T := interweaveCNAT hk hn hR0 hR hC0 hC M M'
  by_cases hb0 : b.val = 0
  · exact natRootBranch_eq_false_of_col_zero T.isNonAmbiguousTree _ hv
      (congrArg Fin.val ((subsetSplitEquiv_inr_eq_zero_iff C_sub hC hC0 b).mpr hb0))
  · rcases hp_def : natParent T.isNonAmbiguousTree ⟨(e_R (Sum.inr a), e_C (Sum.inr b)), hij⟩ hv
      with ⟨⟨pi, pj⟩, hp_dot⟩
    rcases natParent_eq_cases hp_def with ⟨hcol, hjeq⟩ | ⟨hrow, hieq⟩
    · change e_C (Sum.inr b) = pj at hjeq; subst pj
      obtain ⟨a' | a', rfl⟩ := e_R.surjective pi
      · rw [interweaveCNAT_grid, interweaveGrid_apply_e_row_e_col] at hp_dot
        exact False.elim (hb0 (of_decide_eq_true hp_dot).2)
      · have halt : a' < a := (subsetSplitEquiv_inr_lt_inr_iff _ hRf a' a).mp hcol
        have hp_ne : (⟨(e_R (Sum.inr a'), e_C (Sum.inr b)), hp_dot⟩ : natVertices T.grid) ≠
            natRoot T.isNonAmbiguousTree :=
          (natVertices_ne_root_iff T.isNonAmbiguousTree _).mpr fun hc ↦
            (zero_lt_subsetSplitEquiv_inr_of_mem _ hRf (Finset.mem_insert_self _ _) a').ne'
              (Fin.ext (congrArg Prod.fst hc))
        rw [natRootBranch_eq_of_natParent_eq T.isNonAmbiguousTree hv hp_def hp_ne]
        exact natRootBranch_interweaveCNAT_inr hk hn hR0 hR hC0 hC M M' a' b hp_dot hp_ne
    · change e_R (Sum.inr a) = pi at hieq; subst pi
      obtain ⟨b' | b', rfl⟩ := e_C.surjective pj
      · rw [interweaveCNAT_grid, interweaveGrid_apply_e_row_e_col] at hp_dot; cases hp_dot
      · have hblt : b' < b := (subsetSplitEquiv_inr_lt_inr_iff C_sub hC b' b).mp hrow
        have hp_ne : (⟨(e_R (Sum.inr a), e_C (Sum.inr b')), hp_dot⟩ : natVertices T.grid) ≠
            natRoot T.isNonAmbiguousTree :=
          (natVertices_ne_root_iff T.isNonAmbiguousTree _).mpr fun hc ↦
            (zero_lt_subsetSplitEquiv_inr_of_mem _ hRf (Finset.mem_insert_self _ _) a).ne'
              (Fin.ext (congrArg Prod.fst hc))
        rw [natRootBranch_eq_of_natParent_eq T.isNonAmbiguousTree hv hp_def hp_ne]
        exact natRootBranch_interweaveCNAT_inr hk hn hR0 hR hC0 hC M M' a b' hp_dot hp_ne
termination_by a.val + b.val
decreasing_by all_goals omega

private lemma cnatRowSub_interweaveCNAT {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, by omega⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, by omega⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : CNAT k) (M' : CNAT (n - k)) :
    cnatRowSub hn (interweaveCNAT hk (by omega) hR0 hR hC0 hC M M') = R_sub := by
  let hn0 : 0 < n := by omega
  let hRf := card_insert_zero_eq hk hn0 hR0 hR
  let e_R := subsetSplitEquiv (insert (⟨0, hn0⟩ : Fin n) R_sub) hRf
  let e_C := subsetSplitEquiv C_sub hC
  let T := interweaveCNAT hk hn0 hR0 hR hC0 hC M M'
  ext i
  by_cases hi0 : i = ⟨0, hn0⟩
  · subst hi0; exact iff_of_false (zero_notMem_cnatRowSub hn T) hR0
  · refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · obtain ⟨j, hj, hv, hbr⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨a | a, rfl⟩ := e_R.surjective i
      · exact (Finset.mem_insert.mp (subsetSplitEquiv_inl_mem _ hRf a)).resolve_left hi0
      · obtain ⟨b | b, rfl⟩ := e_C.surjective j
        · rw [interweaveCNAT_grid, interweaveGrid_apply_e_row_e_col] at hj; cases hj
        · rw [natRootBranch_interweaveCNAT_inr hk hn0 hR0 hR hC0 hC M M' a b hj hv] at hbr
          cases hbr
    · obtain ⟨a | a, ha⟩ := e_R.surjective i
      · obtain ⟨b, hb⟩ := M.isNonAmbiguousTree.row_nonempty a
        have hj : T.grid (e_R (Sum.inl a)) (e_C (Sum.inl b)) = true := by
          rw [interweaveCNAT_grid, interweaveGrid_apply_e_row_e_col]; exact hb
        have hv := (natVertices_ne_root_iff T.isNonAmbiguousTree ⟨(_, _), hj⟩).mpr fun hc ↦
          hi0 (ha ▸ Fin.ext (congrArg Prod.fst hc))
        have hbr := natRootBranch_interweaveCNAT_inl hk hn0 hR0 hR hC0 hC M M' a b hj hv
        subst ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩,
          e_C (Sum.inl b), hj, hv, hbr⟩
      · exact False.elim (subsetSplitEquiv_inr_notMem _ hRf a
          (ha.symm ▸ Finset.mem_insert_of_mem hi))

private lemma cnatColSub_interweaveCNAT {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, by omega⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, by omega⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : CNAT k) (M' : CNAT (n - k)) :
    cnatColSub hn (interweaveCNAT hk (by omega) hR0 hR hC0 hC M M') = C_sub := by
  let hn0 : 0 < n := by omega
  let hRf := card_insert_zero_eq hk hn0 hR0 hR
  let e_R := subsetSplitEquiv (insert (⟨0, hn0⟩ : Fin n) R_sub) hRf
  let e_C := subsetSplitEquiv C_sub hC
  let T := interweaveCNAT hk hn0 hR0 hR hC0 hC M M'
  ext j
  by_cases hj0 : j = ⟨0, hn0⟩
  · subst hj0; exact iff_of_false (zero_notMem_cnatColSub hn T) hC0
  · refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · obtain ⟨i, hi, hv, hbr⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨b | b, rfl⟩ := e_C.surjective j
      · exact subsetSplitEquiv_inl_mem C_sub hC b
      · obtain ⟨a | a, rfl⟩ := e_R.surjective i
        · rw [interweaveCNAT_grid, interweaveGrid_apply_e_row_e_col] at hi
          exact False.elim (hj0 ((subsetSplitEquiv_inr_eq_zero_iff C_sub hC hC0 b).mpr
            (of_decide_eq_true hi).2))
        · rw [natRootBranch_interweaveCNAT_inr hk hn0 hR0 hR hC0 hC M M' a b hi hv] at hbr
          cases hbr
    · obtain ⟨b | b, hb⟩ := e_C.surjective j
      · obtain ⟨a, ha⟩ := M.isNonAmbiguousTree.col_nonempty b
        have hi : T.grid (e_R (Sum.inl a)) (e_C (Sum.inl b)) = true := by
          rw [interweaveCNAT_grid, interweaveGrid_apply_e_row_e_col]; exact ha
        have hv := (natVertices_ne_root_iff T.isNonAmbiguousTree ⟨(_, _), hi⟩).mpr fun hc ↦
          hj0 (hb ▸ Fin.ext (congrArg Prod.snd hc))
        have hbr := natRootBranch_interweaveCNAT_inl hk hn0 hR0 hR hC0 hC M M' a b hi hv
        subst hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩,
          e_R (Sum.inl a), hi, hv, hbr⟩
      · exact False.elim (subsetSplitEquiv_inr_notMem C_sub hC b (hb.symm ▸ hj))

private abbrev cnatDecompTarget (n : ℕ) (hn : 2 ≤ n) : Type :=
  Σ k : Finset.Icc 1 (n - 1),
    (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard (k.1 - 1)) ×
    (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard k.1) ×
    CNAT k.1 × CNAT (n - k.1)

private def cnatDecompToFun {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) : cnatDecompTarget n hn :=
  let hp := cnat_decomp_props hn T
  let R_full := insert (⟨0, by omega⟩ : Fin n) (cnatRowSub hn T)
  let C_sub := cnatColSub hn T
  have hR_card : (cnatRowSub hn T).card = C_sub.card - 1 := by
    have hins : R_full.card = (cnatRowSub hn T).card + 1 :=
      Finset.card_insert_of_notMem (zero_notMem_cnatRowSub hn T)
    have heq : R_full.card = C_sub.card := hp.2.2.1
    omega
  have hk_hi : C_sub.card ≤ n - 1 := by
    have hnk : 0 < n - C_sub.card := hp.2.1
    omega
  ⟨⟨C_sub.card, Finset.mem_Icc.mpr ⟨hp.1, hk_hi⟩⟩,
    ⟨cnatRowSub hn T, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hR_card⟩⟩,
    ⟨C_sub, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩,
    ⟨fun a b ↦ T.grid (subsetSplitEquiv R_full hp.2.2.1 (Sum.inl a))
      (subsetSplitEquiv C_sub rfl (Sum.inl b)), hp.2.2.2.1 hp.1 hp.2.2.1⟩,
    ⟨fun a b ↦ T.grid (subsetSplitEquiv R_full hp.2.2.1 (Sum.inr a))
      (subsetSplitEquiv C_sub rfl (Sum.inr b)), hp.2.2.2.2 hp.2.1 hp.2.2.1⟩⟩

private def cnatDecompInvFun {n : ℕ} (hn : 2 ≤ n) (x : cnatDecompTarget n hn) : CNAT n :=
  interweaveCNAT (Finset.mem_Icc.mp x.1.2).1 (by omega)
    (fun hm ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp x.2.1.2).1 hm)).1 rfl)
    (Finset.mem_powersetCard.mp x.2.1.2).2
    (fun hm ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp x.2.2.1.2).1 hm)).1 rfl)
    (Finset.mem_powersetCard.mp x.2.2.1.2).2 x.2.2.2.1 x.2.2.2.2

private lemma cnatDecomp_left_inv {n : ℕ} (hn : 2 ≤ n) (T : CNAT n) :
    cnatDecompInvFun hn (cnatDecompToFun hn T) = T := by
  apply CNAT.ext
  dsimp only [cnatDecompInvFun]
  rw [interweaveCNAT_grid]
  ext i j
  let hp := cnat_decomp_props hn T
  let r0 : Fin n := ⟨0, by omega⟩
  let R_full := insert r0 (cnatRowSub hn T)
  let C_sub := cnatColSub hn T
  let e_R := subsetSplitEquiv R_full hp.2.2.1
  let e_C := subsetSplitEquiv C_sub (rfl : C_sub.card = C_sub.card)
  obtain ⟨a | a, rfl⟩ := e_R.surjective i <;> obtain ⟨b | b, rfl⟩ := e_C.surjective j
  · exact interweaveGrid_apply_e_row_e_col _ _ _ _ _ _ _ (Sum.inl a) (Sum.inl b)
  · refine (interweaveGrid_apply_e_row_e_col _ _ _ _ _ _ _ (Sum.inl a) (Sum.inr b)).trans ?_
    rw [cnat_grid_mem_notMem hn T (subsetSplitEquiv_inl_mem R_full hp.2.2.1 a)
      (subsetSplitEquiv_inr_notMem C_sub rfl b)]
    exact decide_eq_decide.mpr (and_congr
      (subsetSplitEquiv_inl_eq_zero_iff R_full hp.2.2.1 (Finset.mem_insert_self _ _) a)
      (subsetSplitEquiv_inr_eq_zero_iff C_sub rfl (zero_notMem_cnatColSub hn T) b)).symm
  · refine (interweaveGrid_apply_e_row_e_col _ _ _ _ _ _ _ (Sum.inr a) (Sum.inl b)).trans ?_
    exact (cnat_grid_notMem_mem hn T (subsetSplitEquiv_inr_notMem R_full hp.2.2.1 a)
      (subsetSplitEquiv_inl_mem C_sub rfl b)).symm
  · exact interweaveGrid_apply_e_row_e_col _ _ _ _ _ _ _ (Sum.inr a) (Sum.inr b)

private lemma cnatDecompInvFun_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (cnatDecompInvFun hn) := by
  rintro ⟨k₁, R₁, C₁, M₁, M'₁⟩ ⟨k₂, R₂, C₂, M₂, M'₂⟩ heq
  have hC_eq : C₁.1 = C₂.1 :=
    (cnatColSub_interweaveCNAT hn (Finset.mem_Icc.mp k₁.2).1 _ _ _ _ M₁ M'₁).symm.trans
      ((congrArg (cnatColSub hn) heq).trans
        (cnatColSub_interweaveCNAT hn (Finset.mem_Icc.mp k₂.2).1 _ _ _ _ M₂ M'₂))
  have hk_eq : k₁ = k₂ := Subtype.ext <|
    (Finset.mem_powersetCard.mp C₁.2).2.symm.trans
      ((congrArg Finset.card hC_eq).trans (Finset.mem_powersetCard.mp C₂.2).2)
  subst hk_eq
  have hC_sub : C₁ = C₂ := Subtype.ext hC_eq
  subst hC_sub
  have hR_eq : R₁ = R₂ := Subtype.ext <|
    (cnatRowSub_interweaveCNAT hn (Finset.mem_Icc.mp k₁.2).1 _ _ _ _ M₁ M'₁).symm.trans
      ((congrArg (cnatRowSub hn) heq).trans
        (cnatRowSub_interweaveCNAT hn (Finset.mem_Icc.mp k₁.2).1 _ _ _ _ M₂ M'₂))
  subst hR_eq
  have hgrid := congrArg CNAT.grid heq
  dsimp only [cnatDecompInvFun] at hgrid
  rw [interweaveCNAT_grid, interweaveCNAT_grid] at hgrid
  have hk := (Finset.mem_Icc.mp k₁.2).1
  have hR0 : (⟨0, by omega⟩ : Fin n) ∉ R₁.1 :=
    fun hm ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R₁.2).1 hm)).1 rfl
  have hR := (Finset.mem_powersetCard.mp R₁.2).2
  have hC := (Finset.mem_powersetCard.mp C₁.2).2
  have hM : M₁ = M₂ := CNAT.ext <| funext fun a ↦ funext fun b ↦ by
    have h1 := interweaveGrid_apply_e_row_e_col hk (by omega) hR0 hR hC M₁.grid M'₁.grid
      (Sum.inl a) (Sum.inl b)
    have h2 := interweaveGrid_apply_e_row_e_col hk (by omega) hR0 hR hC M₂.grid M'₂.grid
      (Sum.inl a) (Sum.inl b)
    rw [hgrid] at h1; exact h1.symm.trans h2
  have hM' : M'₁ = M'₂ := CNAT.ext <| funext fun a ↦ funext fun b ↦ by
    have h1 := interweaveGrid_apply_e_row_e_col hk (by omega) hR0 hR hC M₁.grid M'₁.grid
      (Sum.inr a) (Sum.inr b)
    have h2 := interweaveGrid_apply_e_row_e_col hk (by omega) hR0 hR hC M₂.grid M'₂.grid
      (Sum.inr a) (Sum.inr b)
    rw [hgrid] at h1; exact h1.symm.trans h2
  subst hM; subst hM'; rfl

/-- Computable root-removal bijection decomposing any `CNAT n` ($n \ge 2$) into its top-row block
size $k \in \{1, \dots, n - 1\}$, nonzero row subset $R_{\mathrm{sub}}$ of size $k - 1$, nonzero
column subset $C_{\mathrm{sub}}$ of size $k$, and smaller CNATs $M \in \mathrm{CNAT}_k$ and
$M' \in \mathrm{CNAT}_{n - k}$. -/
def cnatRootDecompEquiv {n : ℕ} (hn : 2 ≤ n) :
    CNAT n ≃
      Σ k : Finset.Icc 1 (n - 1),
        (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard (k.1 - 1)) ×
        (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard k.1) ×
        CNAT k.1 × CNAT (n - k.1) where
  toFun := cnatDecompToFun hn
  invFun := cnatDecompInvFun hn
  left_inv := cnatDecomp_left_inv hn
  right_inv x := cnatDecompInvFun_injective hn (cnatDecomp_left_inv hn (cnatDecompInvFun hn x))

/-- Inverse of `cnatRootDecompEquiv` reconstructs the interweaved CNAT via `interweaveCNAT`. -/
@[simp]
theorem cnatRootDecompEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (k : Finset.Icc 1 (n - 1))
    (R : (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard (k.1 - 1)))
    (C : (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard k.1))
    (M : CNAT k.1) (M' : CNAT (n - k.1)) :
    (cnatRootDecompEquiv hn).symm ⟨k, R, C, M, M'⟩ =
      interweaveCNAT (Finset.mem_Icc.mp k.2).1 (by omega)
        (fun hm ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 hm)).1 rfl)
        (Finset.mem_powersetCard.mp R.2).2
        (fun hm ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp C.2).1 hm)).1 rfl)
        (Finset.mem_powersetCard.mp C.2).2 M M' := by
  rfl

/-! ### Counting recurrences for $T_n$, $A_n$, and $B_n$ -/

/-- Recurrence for the total number $T_n$ of size-$n$ CNATs ($n \ge 2$) via root removal. -/
theorem cnatTotalCount_rec {n : ℕ} (hn : 2 ≤ n) :
    cnatTotalCount n =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (n - 1).choose (k - 1) * (n - 1).choose k *
          cnatTotalCount k * cnatTotalCount (n - k) := by
  rw [cnatTotalCount_def, Fintype.card_congr (cnatRootDecompEquiv hn), Fintype.card_sigma]
  have herase : ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_coe_sort (Finset.Icc 1 (n - 1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, herase,
    ← cnatTotalCount_def, mul_assoc]

private lemma card_filter_prod_bool_eq {α β : Type*} [Fintype α] [Fintype β]
    (f : α → Bool) (g : β → Bool) :
    (Finset.univ.filter fun p : α × β ↦ f p.1 = g p.2).card =
      (Finset.univ.filter fun a : α ↦ f a = true).card *
        (Finset.univ.filter fun b : β ↦ g b = true).card +
      (Finset.univ.filter fun a : α ↦ f a = false).card *
        (Finset.univ.filter fun b : β ↦ g b = false).card := by
  classical
  have hpart : (Finset.univ.filter fun p : α × β ↦ f p.1 = g p.2) =
      (Finset.univ.filter fun a : α ↦ f a = true) ×ˢ
        (Finset.univ.filter fun b : β ↦ g b = true) ∪
      (Finset.univ.filter fun a : α ↦ f a = false) ×ˢ
        (Finset.univ.filter fun b : β ↦ g b = false) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product]
    cases f a <;> cases g b <;> decide
  have hdisj : Disjoint
      ((Finset.univ.filter fun a : α ↦ f a = true) ×ˢ
        (Finset.univ.filter fun b : β ↦ g b = true))
      ((Finset.univ.filter fun a : α ↦ f a = false) ×ˢ
        (Finset.univ.filter fun b : β ↦ g b = false)) :=
    Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
      have ht := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have hf := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      rw [ht] at hf; cases hf
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]

private lemma card_subtype_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x : s ↦ p x.1).card = (s.filter p).card :=
  Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)

private lemma card_powerset_even_odd {n r : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun S :
        (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard r) ↦
        decide (Even (∑ x ∈ S.1, x.val)) = true).card = evenSumSubsetCount (n - 1) r ∧
    (Finset.univ.filter fun S :
        (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard r) ↦
        decide (Even (∑ x ∈ S.1, x.val)) = false).card = oddSumSubsetCount (n - 1) r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
  refine ⟨?_, ?_⟩
  · simp_rw [decide_eq_true_eq]
    rw [card_subtype_filter _ (fun s : Finset (Fin (m + 1)) ↦ Even (∑ x ∈ s, x.val)), h0,
      card_filter_even_powersetCard_fin_erase_zero, Nat.add_sub_cancel]
  · simp_rw [decide_eq_false_iff_not, Nat.not_even_iff_odd]
    rw [card_subtype_filter _ (fun s : Finset (Fin (m + 1)) ↦ Odd (∑ x ∈ s, x.val)), h0,
      card_filter_odd_powersetCard_fin_erase_zero, Nat.add_sub_cancel]

private lemma card_cnat_sgn_bool (m : ℕ) :
    (Finset.univ.filter fun M : CNAT m ↦ decide (M.toMatrix.det = 1) = true).card =
      cnatDetPosCount m ∧
    (Finset.univ.filter fun M : CNAT m ↦ decide (M.toMatrix.det = 1) = false).card =
      cnatDetNegCount m := by
  refine ⟨by simp_rw [decide_eq_true_eq, cnatDetPosCount_def], ?_⟩
  simp_rw [decide_eq_false_iff_not, cnatDetNegCount_def]
  congr 1; ext M; rcases M.det_toMatrix_eq_one_or_neg_one with h | h <;> simp [h]

private lemma neg_one_pow_eq_ite_even (m : ℕ) :
    (-1 : ℤ) ^ m = if decide (Even m) then 1 else -1 := by
  by_cases hm : Even m
  · simp [hm, hm.neg_one_pow]
  · simp [hm, (Nat.not_even_iff_odd.mp hm).neg_one_pow]

private lemma cnat_det_eq_ite_decide {m : ℕ} (M : CNAT m) :
    M.toMatrix.det = if decide (M.toMatrix.det = 1) then 1 else -1 := by
  rcases M.det_toMatrix_eq_one_or_neg_one with h | h <;> simp [h]

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter fun a ↦ p (e a)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (Equiv.subtypeEquiv e fun _ ↦ Iff.rfl)).symm

private lemma card_filter_sigma {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)]
    (p : (Σ i, α i) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ i : ι, (Finset.univ.filter fun a : α i ↦ p ⟨i, a⟩).card := by
  classical
  rw [← Fintype.card_subtype]
  have heq : { x : Σ i, α i // p x } ≃ Σ i : ι, { a : α i // p ⟨i, a⟩ } :=
    ⟨fun ⟨⟨i, a⟩, h⟩ ↦ ⟨i, ⟨a, h⟩⟩, fun ⟨i, ⟨a, h⟩⟩ ↦ ⟨⟨i, a⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Fintype.card_subtype _

/-- Signed recurrence for the number $A_n$ of size-$n$ CNATs ($n \ge 2$) with determinant `1`. -/
theorem cnatDetPosCount_rec {n : ℕ} (hn : 2 ≤ n) :
    cnatDetPosCount n =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((cnatDetPosCount k * cnatDetPosCount (n - k) +
            cnatDetNegCount k * cnatDetNegCount (n - k)) *
          (evenSumSubsetCount (n - 1) (k - 1) * evenSumSubsetCount (n - 1) k +
            oddSumSubsetCount (n - 1) (k - 1) * oddSumSubsetCount (n - 1) k) +
        (cnatDetPosCount k * cnatDetNegCount (n - k) +
            cnatDetNegCount k * cnatDetPosCount (n - k)) *
          (evenSumSubsetCount (n - 1) (k - 1) * oddSumSubsetCount (n - 1) k +
            oddSumSubsetCount (n - 1) (k - 1) * evenSumSubsetCount (n - 1) k)) := by
  rw [cnatDetPosCount_def, card_filter_equiv (cnatRootDecompEquiv hn).symm, card_filter_sigma,
    ← Finset.sum_coe_sort (Finset.Icc 1 (n - 1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let P_R := (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard (k.1 - 1))
  let P_C := (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powersetCard k.1)
  let sw : (CNAT k.1 × CNAT (n - k.1)) × (P_R × P_C) ≃ P_R × P_C × CNAT k.1 × CNAT (n - k.1) :=
    ⟨fun ⟨⟨M, M'⟩, ⟨R, C⟩⟩ ↦ (R, C, M, M'), fun ⟨R, C, M, M'⟩ ↦ ((M, M'), (R, C)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  rw [card_filter_equiv sw]
  let parR : P_R → Bool := fun R ↦ decide (Even (∑ x ∈ R.1, x.val))
  let parC : P_C → Bool := fun C ↦ decide (Even (∑ y ∈ C.1, y.val))
  let sgn₁ : CNAT k.1 → Bool := fun M ↦ decide (M.toMatrix.det = 1)
  let sgn₂ : CNAT (n - k.1) → Bool := fun M' ↦ decide (M'.toMatrix.det = 1)
  let f : CNAT k.1 × CNAT (n - k.1) → Bool := fun p ↦ sgn₁ p.1 == sgn₂ p.2
  let g : P_R × P_C → Bool := fun p ↦ parR p.1 == parC p.2
  have hcond : (Finset.univ.filter fun q : (CNAT k.1 × CNAT (n - k.1)) × (P_R × P_C) ↦
      ((cnatRootDecompEquiv hn).symm ⟨k, sw q⟩).toMatrix.det = 1) =
      (Finset.univ.filter fun q : (CNAT k.1 × CNAT (n - k.1)) × (P_R × P_C) ↦ f q.1 = g q.2) := by
    ext ⟨⟨M, M'⟩, ⟨R, C⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ((cnatRootDecompEquiv hn).symm ⟨k, R, C, M, M'⟩).toMatrix.det = 1 ↔
      (sgn₁ M == sgn₂ M') = (parR R == parC C)
    rw [cnatRootDecompEquiv_symm_apply, det_interweaveCNAT, pow_add,
      neg_one_pow_eq_ite_even, neg_one_pow_eq_ite_even,
      cnat_det_eq_ite_decide M, cnat_det_eq_ite_decide M']
    change ((if parR R then (1 : ℤ) else -1) * (if parC C then 1 else -1) *
        (if sgn₁ M then 1 else -1) * (if sgn₂ M' then 1 else -1) = 1) ↔
      ((sgn₁ M == sgn₂ M') = (parR R == parC C))
    cases parR R <;> cases parC C <;> cases sgn₁ M <;> cases sgn₂ M' <;> decide
  rw [hcond, card_filter_prod_bool_eq f g]
  have hM_t : (Finset.univ.filter fun p : CNAT k.1 × CNAT (n - k.1) ↦ f p = true) =
      (Finset.univ.filter fun p ↦ sgn₁ p.1 = sgn₂ p.2) := by
    ext ⟨M, M'⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    cases sgn₁ M <;> cases sgn₂ M' <;> decide
  have hM_f : (Finset.univ.filter fun p : CNAT k.1 × CNAT (n - k.1) ↦ f p = false) =
      (Finset.univ.filter fun p ↦ sgn₁ p.1 = !sgn₂ p.2) := by
    ext ⟨M, M'⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    cases sgn₁ M <;> cases sgn₂ M' <;> decide
  have hRC_t : (Finset.univ.filter fun p : P_R × P_C ↦ g p = true) =
      (Finset.univ.filter fun p ↦ parR p.1 = parC p.2) := by
    ext ⟨R, C⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    cases parR R <;> cases parC C <;> decide
  have hRC_f : (Finset.univ.filter fun p : P_R × P_C ↦ g p = false) =
      (Finset.univ.filter fun p ↦ parR p.1 = !parC p.2) := by
    ext ⟨R, C⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    cases parR R <;> cases parC C <;> decide
  rw [hM_t, hM_f, hRC_t, hRC_f,
    card_filter_prod_bool_eq sgn₁ sgn₂, card_filter_prod_bool_eq sgn₁ (fun x ↦ !sgn₂ x),
    card_filter_prod_bool_eq parR parC, card_filter_prod_bool_eq parR (fun x ↦ !parC x)]
  simp only [Bool.not_eq_true', Bool.not_eq_false']
  rw [(card_cnat_sgn_bool k.1).1, (card_cnat_sgn_bool k.1).2,
    (card_cnat_sgn_bool (n - k.1)).1, (card_cnat_sgn_bool (n - k.1)).2,
    (card_powerset_even_odd hn (r := k.1 - 1)).1, (card_powerset_even_odd hn (r := k.1 - 1)).2,
    (card_powerset_even_odd hn (r := k.1)).1, (card_powerset_even_odd hn (r := k.1)).2]

/-- Signed recurrence for the number $B_n$ of size-$n$ CNATs ($n \ge 2$) with determinant `-1`. -/
theorem cnatDetNegCount_rec {n : ℕ} (hn : 2 ≤ n) :
    cnatDetNegCount n =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((cnatDetPosCount k * cnatDetNegCount (n - k) +
            cnatDetNegCount k * cnatDetPosCount (n - k)) *
          (evenSumSubsetCount (n - 1) (k - 1) * evenSumSubsetCount (n - 1) k +
            oddSumSubsetCount (n - 1) (k - 1) * oddSumSubsetCount (n - 1) k) +
        (cnatDetPosCount k * cnatDetPosCount (n - k) +
            cnatDetNegCount k * cnatDetNegCount (n - k)) *
          (evenSumSubsetCount (n - 1) (k - 1) * oddSumSubsetCount (n - 1) k +
            oddSumSubsetCount (n - 1) (k - 1) * evenSumSubsetCount (n - 1) k)) := by
  have hsum : ∀ k ∈ Finset.Icc 1 (n - 1),
      (n - 1).choose (k - 1) * (n - 1).choose k * cnatTotalCount k * cnatTotalCount (n - k) =
        ((cnatDetPosCount k * cnatDetPosCount (n - k) +
            cnatDetNegCount k * cnatDetNegCount (n - k)) *
          (evenSumSubsetCount (n - 1) (k - 1) * evenSumSubsetCount (n - 1) k +
            oddSumSubsetCount (n - 1) (k - 1) * oddSumSubsetCount (n - 1) k) +
        (cnatDetPosCount k * cnatDetNegCount (n - k) +
            cnatDetNegCount k * cnatDetPosCount (n - k)) *
          (evenSumSubsetCount (n - 1) (k - 1) * oddSumSubsetCount (n - 1) k +
            oddSumSubsetCount (n - 1) (k - 1) * evenSumSubsetCount (n - 1) k)) +
        ((cnatDetPosCount k * cnatDetNegCount (n - k) +
            cnatDetNegCount k * cnatDetPosCount (n - k)) *
          (evenSumSubsetCount (n - 1) (k - 1) * evenSumSubsetCount (n - 1) k +
            oddSumSubsetCount (n - 1) (k - 1) * oddSumSubsetCount (n - 1) k) +
        (cnatDetPosCount k * cnatDetPosCount (n - k) +
            cnatDetNegCount k * cnatDetNegCount (n - k)) *
          (evenSumSubsetCount (n - 1) (k - 1) * oddSumSubsetCount (n - 1) k +
            oddSumSubsetCount (n - 1) (k - 1) * evenSumSubsetCount (n - 1) k)) := by
    intro k _
    rw [← evenSumSubsetCount_add_oddSumSubsetCount (n - 1) (k - 1),
      ← evenSumSubsetCount_add_oddSumSubsetCount (n - 1) k,
      ← cnatDetPosCount_add_cnatDetNegCount k, ← cnatDetPosCount_add_cnatDetNegCount (n - k)]
    ring
  have htot := cnatTotalCount_rec hn
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, ← cnatDetPosCount_rec hn,
    ← cnatDetPosCount_add_cnatDetNegCount n] at htot
  exact Nat.add_left_cancel htot

/-! ### Concrete size-$3$ evaluation witnesses -/

/-- Total number of CNATs of size `3` is $T_3 = 4$. -/
theorem cnatTotalCount_three : cnatTotalCount 3 = 4 := by
  rw [cnatTotalCount_rec (by decide : 2 ≤ 3)]
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num [cnatTotalCount_one, cnatTotalCount_two]

/-- Number of size-`3` CNATs with determinant `1` is $A_3 = 2$. -/
theorem cnatDetPosCount_three : cnatDetPosCount 3 = 2 := by
  rw [cnatDetPosCount_rec (by decide : 2 ≤ 3)]
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have he1 : evenSumSubsetCount 2 1 = 1 := by decide
  have ho1 : oddSumSubsetCount 2 1 = 1 := by decide
  have he2 : evenSumSubsetCount 2 2 = 0 := by decide
  have ho2 : oddSumSubsetCount 2 2 = 1 := by decide
  simp [cnatDetPosCount_one, cnatDetNegCount_one, cnatDetPosCount_two, cnatDetNegCount_two,
    he1, ho1, he2, ho2]

/-- Number of size-`3` CNATs with determinant `-1` is $B_3 = 2$. -/
theorem cnatDetNegCount_three : cnatDetNegCount 3 = 2 := by
  rw [cnatDetNegCount_rec (by decide : 2 ≤ 3)]
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have he1 : evenSumSubsetCount 2 1 = 1 := by decide
  have ho1 : oddSumSubsetCount 2 1 = 1 := by decide
  have he2 : evenSumSubsetCount 2 2 = 0 := by decide
  have ho2 : oddSumSubsetCount 2 2 = 1 := by decide
  simp [cnatDetPosCount_one, cnatDetNegCount_one, cnatDetPosCount_two, cnatDetNegCount_two,
    he1, ho1, he2, ho2]

end Papers.arxiv_2404_04058

end

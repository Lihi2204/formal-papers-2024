module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07857.Swaps
public import Papers.arxiv_2401_07857.Perturbation

/-!
# Elimination of Moves of Types 4, 5, and 6 and $C^*_{\mathbb{Z}}$-Realizability Equivalence

Complete Section 7 state-level case analysis eliminating valid moves of types 4, 5, and 6 along
trajectories starting from `initialState n` (Cases 4A, 4B, 5, 6A, 6B.I, and 6B.II), concluding
that $C^*_{\mathbb{Z},6}$-realizability and $C^*_{\mathbb{Z},3}$-realizability coincide on integer
lists and $n$-tuples, from Borobia and Canogar (`arXiv:2401.07857v1`).

## Main declarations

* `Papers.arxiv_2401_07857.eliminate_type4A`,
  `Papers.arxiv_2401_07857.eliminate_type4B`,
  `Papers.arxiv_2401_07857.eliminate_type4`
* `Papers.arxiv_2401_07857.eliminate_type5`
* `Papers.arxiv_2401_07857.eliminate_type6A`,
  `Papers.arxiv_2401_07857.eliminate_type6B_I`,
  `Papers.arxiv_2401_07857.eliminate_type6B_II`,
  `Papers.arxiv_2401_07857.eliminate_type6B`,
  `Papers.arxiv_2401_07857.eliminate_type6`
* `Papers.arxiv_2401_07857.eliminate_single_valid_move`,
  `Papers.arxiv_2401_07857.exists_validMoveSeq1To3_of_validMoveSeq_initialState`,
  `Papers.arxiv_2401_07857.isCStarZ6RealizableList_iff_isCStarZ3RealizableList`,
  `Papers.arxiv_2401_07857.isCStarZ6Realizable_iff_isCStarZ3Realizable`

## Source correspondence

* Section 7 (, state-level proof of Theorem 28 ):
  - Type 4 (`main.tex:1143-1275`), Subcases 4A and 4B:
    `eliminate_type4A`, `eliminate_type4B`, `eliminate_type4`.
  - Type 5 (`main.tex:1280-1334`): `eliminate_type5`.
  - Type 6A (`main.tex:1351-1414`): `eliminate_type6A`.
  - Type 6B (`main.tex:1419-1696`), Subcases 6B.I and 6B.II:
    `eliminate_type6B_I`, `eliminate_type6B_II`, `eliminate_type6B`, `eliminate_type6`.
  - Trajectory induction and $C^*_{\mathbb{Z},6} \iff C^*_{\mathbb{Z},3}$ (`main.tex:1125-1137`):
    `eliminate_single_valid_move`, `exists_validMoveSeq1To3_of_validMoveSeq_initialState`,
    `isCStarZ6RealizableList_iff_isCStarZ3RealizableList`,
    `isCStarZ6Realizable_iff_isCStarZ3Realizable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

/-! ### 1. Sequence Composition and Two-Step Move Helpers -/

private theorem ValidMoveSeq1To3.trans {Φ Θ Ψ : IntTupleState} {ms₁ ms₂ : List StateMove}
    (h₁ : ValidMoveSeq1To3 Φ ms₁ Θ) (h₂ : ValidMoveSeq1To3 Θ ms₂ Ψ) :
    ValidMoveSeq1To3 Φ (ms₁ ++ ms₂) Ψ := by
  rw [validMoveSeq1To3_append, h₁.applyMoves_eq]; exact ⟨h₁, h₂⟩

private theorem ValidMoveSeq1To3.snoc {Φ Ψ Ξ : IntTupleState} {ms : List StateMove}
    {M : StateMove} (hms : ValidMoveSeq1To3 Φ ms Ψ) (hM13 : M.isType1To3)
    (hMV : M.IsValid Ψ) (hEq : M.apply Ψ = Ξ) :
    ValidMoveSeq1To3 Φ (ms ++ [M]) Ξ := by
  rw [validMoveSeq1To3_append, hms.applyMoves_eq, validMoveSeq1To3_cons, validMoveSeq1To3_nil]
  exact ⟨hms, hM13, hMV, hEq⟩

private theorem validMoveSeq1To3_split3 {Φ₀ Φ_k : IntTupleState}
    {pfx sfx : List StateMove} {M : StateMove}
    (h : ValidMoveSeq1To3 Φ₀ (pfx ++ [M] ++ sfx) Φ_k) :
    ValidMoveSeq1To3 Φ₀ pfx (applyMoves pfx Φ₀) ∧
      M.isType1To3 ∧
      M.IsValid (applyMoves pfx Φ₀) ∧
      ValidMoveSeq1To3 (M.apply (applyMoves pfx Φ₀)) sfx Φ_k := by
  rw [validMoveSeq1To3_append, validMoveSeq1To3_append] at h
  simp only [validMoveSeq1To3_cons, validMoveSeq1To3_nil, applyMoves_append, applyMoves_cons,
    applyMoves_nil] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩

private theorem apply_type2_apply_type2_eq_type6 {Φ : IntTupleState} {i j : ℕ}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    (StateMove.type2 j).apply ((StateMove.type2 i).apply Φ) = (StateMove.type6 i j).apply Φ := by
  rw [StateMove.apply_type2_eq_setEntry hi,
    StateMove.apply_type2_eq_setEntry (by simpa using hj),
    IntTupleState.entry_setEntry_of_ne _ _ hij.symm,
    StateMove.apply_type6_eq_setEntry hi hj hij]

private theorem apply_type6_comm {Φ : IntTupleState} {i j : ℕ}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    (StateMove.type6 j i).apply Φ = (StateMove.type6 i j).apply Φ := by
  rw [StateMove.apply_type6_eq_setEntry hj hi hij.symm,
    StateMove.apply_type6_eq_setEntry hi hj hij, IntTupleState.setEntry_comm _ hij.symm]

/-! ### 2. Case Type 4: Subcases 4A and 4B (`main.tex:1143-1275`) -/

/-- **Subcase 4A (`main.tex:1163-1197`).** If the last move incrementing positive entry `j` is
`StateMove.type2 j` at `Φ_h`, deleting `type2 j` and replacing the final `type4 i j` move at `Φ_k`
by `type2 i` yields a valid sequence of moves of types 1–3 reaching `(type4 i j).apply Φ_k`. -/
theorem eliminate_type4A {n i j : ℕ} {Φ_h Φ_k : IntTupleState} {pfx sfx : List StateMove}
    (hpfx : ValidMoveSeq1To3 (initialState n) pfx Φ_h)
    (h2j : (StateMove.type2 j).IsValid Φ_h)
    (hsfx : ValidMoveSeq1To3 ((StateMove.type2 j).apply Φ_h) sfx Φ_k)
    (hj_const : ∀ pfx' sfx', sfx = pfx' ++ sfx' →
      (applyMoves pfx' ((StateMove.type2 j).apply Φ_h)).entry j =
        ((StateMove.type2 j).apply Φ_h).entry j)
    (h4 : (StateMove.type4 i j).IsValid Φ_k) :
    ValidMoveSeq1To3 (initialState n) (pfx ++ sfx ++ [StateMove.type2 i])
      ((StateMove.type4 i j).apply Φ_k) := by
  obtain ⟨hij, hst_ij, hi_dom_k, hj_pos⟩ := h4
  set Φ_h1 := (StateMove.type2 j).apply Φ_h
  have hj_lt_h : j < Φ_h.totalLen := h2j.lt
  have hΦ_h1_ent : Φ_h1.entry j = Φ_h.entry j + 1 := StateMove.entry_apply_type2_self hj_lt_h
  have hj1 : 1 ≤ Φ_h1.entry j := by have := h2j.nonneg; omega
  have hΦ_h1_sub : Φ_h1.setEntry j (Φ_h1.entry j - 1) = Φ_h := by
    dsimp [Φ_h1]
    rw [StateMove.apply_type2_eq_setEntry hj_lt_h, IntTupleState.entry_setEntry_self hj_lt_h,
      IntTupleState.setEntry_setEntry_same, add_sub_cancel_right, IntTupleState.setEntry_entry_self]
  set Φ'_k := Φ_k.setEntry j (Φ_k.entry j - 1)
  have hsfx' : ValidMoveSeq1To3 Φ_h sfx Φ'_k :=
    hΦ_h1_sub ▸ validMoveSeq1To3_of_sub_one hsfx hj1 hj_const
  have hj_lt_k : j < Φ_k.totalLen := hst_ij.right_lt
  have hΦ'_k_j : Φ'_k.entry j = Φ_k.entry j - 1 := IntTupleState.entry_setEntry_self hj_lt_k _
  have h2i_val : (StateMove.type2 i).IsValid Φ'_k :=
    StateMove.isValid_of_decrease_pos (by simp [Φ'_k]) (by omega) (by omega)
      (fun k _ hkj ↦ IntTupleState.entry_setEntry_of_ne _ _ hkj) trivial hi_dom_k
      (StateMove.entry_apply_type2_of_ne Φ_k hij.symm)
  have happ : (StateMove.type2 i).apply Φ'_k = (StateMove.type4 i j).apply Φ_k := by
    have hi_lt_k : i < Φ_k.totalLen := hst_ij.left_lt
    rw [StateMove.apply_type2_eq_setEntry (by simpa [Φ'_k] using hi_lt_k),
      StateMove.apply_type4_eq_setEntry hi_lt_k hj_lt_k hij]
    dsimp [Φ'_k]
    rw [IntTupleState.entry_setEntry_of_ne _ _ hij, IntTupleState.setEntry_comm _ hij.symm]
  exact (hpfx.trans hsfx').snoc trivial h2i_val happ

/-- **Subcase 4B (`main.tex:1199-1273`).** If the last move incrementing positive entry `j` is
`StateMove.type3 j g` at `Φ_h`, deleting `type3 j g` and replacing the final `type4 i j` move at
`Φ_k` by `type3 i g` yields a valid sequence of moves of types 1–3 reaching
`(type4 i j).apply Φ_k`. -/
theorem eliminate_type4B {n i j g : ℕ} {Φ_h Φ_k : IntTupleState} {pfx sfx : List StateMove}
    (hpfx : ValidMoveSeq1To3 (initialState n) pfx Φ_h)
    (h3jg : (StateMove.type3 j g).IsValid Φ_h)
    (hsfx : ValidMoveSeq1To3 ((StateMove.type3 j g).apply Φ_h) sfx Φ_k)
    (hj_const : ∀ pfx' sfx', sfx = pfx' ++ sfx' →
      (applyMoves pfx' ((StateMove.type3 j g).apply Φ_h)).entry j =
        ((StateMove.type3 j g).apply Φ_h).entry j)
    (h4 : (StateMove.type4 i j).IsValid Φ_k) :
    ValidMoveSeq1To3 (initialState n) (pfx ++ sfx ++ [StateMove.type3 i g])
      ((StateMove.type4 i j).apply Φ_k) := by
  obtain ⟨hjg, hst_jg, hj_dom_h, hg0_h⟩ := h3jg
  obtain ⟨hij, hst_ij, hi_dom_k, hj_pos⟩ := h4
  set Φ_h1 := (StateMove.type3 j g).apply Φ_h
  have hΦ_h1_j : Φ_h1.entry j = Φ_h.entry j + 1 := by
    dsimp [Φ_h1]
    rw [StateMove.entry_apply_type3 hst_jg.left_lt hst_jg.right_lt hjg]; simp
  have hΦ_h1_g : Φ_h1.entry g = Φ_h.entry g - 1 := by
    dsimp [Φ_h1]
    rw [StateMove.entry_apply_type3 hst_jg.left_lt hst_jg.right_lt hjg]; simp [hjg.symm]
  have hj1 : 1 ≤ Φ_h1.entry j := by have := hj_dom_h.nonneg; omega
  have hg1 : Φ_h1.entry g ≤ -1 := by omega
  have hΦ_h1_pert : (Φ_h1.setEntry j (Φ_h1.entry j - 1)).setEntry g (Φ_h1.entry g + 1) = Φ_h := by
    apply IntTupleState.ext_sizes_entry (by simp [Φ_h1])
    intro r _
    rw [StateMove.entry_setEntry_pair (by simpa [Φ_h1] using hst_jg.left_lt)
      (by simpa [Φ_h1] using hst_jg.right_lt) hjg, hΦ_h1_j, hΦ_h1_g]
    dsimp [Φ_h1]
    rw [StateMove.entry_apply_type3 hst_jg.left_lt hst_jg.right_lt hjg]
    by_cases hrj : r = j
    · subst hrj; simp
    · by_cases hrg : r = g
      · subst hrg; simp [hrj]
      · simp [hrj, hrg]
  set Φ'_k := (Φ_k.setEntry j (Φ_k.entry j - 1)).setEntry g (Φ_k.entry g + 1)
  have hsfx' : ValidMoveSeq1To3 Φ_h sfx Φ'_k :=
    hΦ_h1_pert ▸ validMoveSeq1To3_of_sub_one_add_one hsfx hj1 hg1 hj_const
  have hg_neg_k : Φ_k.entry g ≤ -1 := by
    have hle := entry_le_of_validMoveSeq_of_neg (x := g) hsfx.validMoveSeq
      (fun M hM ↦ ((validMoveSeq1To3_iff.mp hsfx).2 M hM).isType1236) (by omega)
    omega
  have hig : i ≠ g := by have := hi_dom_k.nonneg; intro heq; subst heq; omega
  have hst_jg_k : Φ_k.SameTuple j g :=
    sameTuple_applyMoves_of_admissibleMoveSeq (ms := StateMove.type3 j g :: sfx)
      ⟨(StateMove.isValid_type3_iff.mpr ⟨hjg, hst_jg, hj_dom_h, hg0_h⟩).isAdmissible,
        hsfx.admissibleMoveSeq⟩ hst_jg
  have hst_ig_k : Φ_k.SameTuple i g := hst_ij.trans hst_jg_k
  have h3ig_val_k : (StateMove.type3 i g).IsValid Φ_k := ⟨hig, hst_ig_k, hi_dom_k, by omega⟩
  have hΦ'_k_ent := StateMove.entry_setEntry_pair hst_ij.right_lt hst_ig_k.right_lt hjg
    (Φ_k.entry j - 1) (Φ_k.entry g + 1)
  have h3ig_val : (StateMove.type3 i g).IsValid Φ'_k := by
    refine StateMove.isValid_of_decrease_pos_increase_neg (a := j) (b := g) (by simp [Φ'_k]) ?_ ?_
      ?_ ?_ (fun k _ hkj hkg ↦ ?_) trivial h3ig_val_k ?_
    · rw [hΦ'_k_ent]; simp only [↓reduceIte]; omega
    · rw [hΦ'_k_ent]; simp only [↓reduceIte]; omega
    · rw [hΦ'_k_ent]; simp only [hjg.symm, ↓reduceIte]; omega
    · rw [hΦ'_k_ent]; simp only [hjg.symm, ↓reduceIte]; omega
    · rw [hΦ'_k_ent]; simp [hkj, hkg]
    · rw [StateMove.entry_apply_type3 hst_ig_k.left_lt hst_ig_k.right_lt hig]
      simp [hij.symm, hjg]
  have happ : (StateMove.type3 i g).apply Φ'_k = (StateMove.type4 i j).apply Φ_k := by
    apply IntTupleState.ext_sizes_entry (by simp [Φ'_k])
    intro r _
    rw [StateMove.entry_apply_type3 (by simpa [Φ'_k] using hst_ig_k.left_lt)
        (by simpa [Φ'_k] using hst_ig_k.right_lt) hig,
      StateMove.entry_apply_type4 hst_ij.left_lt hst_ij.right_lt hij,
      hΦ'_k_ent, hΦ'_k_ent, hΦ'_k_ent]
    by_cases hri : r = i
    · subst hri; simp [hij, hig]
    · by_cases hrj : r = j
      · subst hrj; simp [hri, hjg]
      · by_cases hrg : r = g
        · subst hrg; simp [hri, hjg.symm]
        · simp [hri, hrj, hrg]
  exact (hpfx.trans hsfx').snoc trivial h3ig_val happ

/-- **Case Type 4 (`main.tex:1143-1275`).** Any `ValidMoveSeq1To3 (initialState n) ms Φ_k` followed
by a valid `StateMove.type4 i j` move can be replaced by a valid sequence of moves of types 1–3
reaching `(StateMove.type4 i j).apply Φ_k`. -/
theorem eliminate_type4 {n i j : ℕ} {Φ_k : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq1To3 (initialState n) ms Φ_k) (h4 : (StateMove.type4 i j).IsValid Φ_k) :
    ∃ ms', ValidMoveSeq1To3 (initialState n) ms' ((StateMove.type4 i j).apply Φ_k) := by
  obtain ⟨_, pfx, M_h, sfx, rfl, hMh_cases, _, hj_const_raw⟩ :=
    exists_decomp_pos_entry_of_validMoveSeq1To3_initialState hms h4.2.2.2
  obtain ⟨hpfx, _, hMh_val, hsfx⟩ := validMoveSeq1To3_split3 hms
  set Φ_h := applyMoves pfx (initialState n)
  have hΦ_h1_eq : (M_h.apply Φ_h).entry j = Φ_k.entry j := by
    simpa [Φ_h] using hj_const_raw [] sfx rfl
  have hj_const (pfx' sfx' : List StateMove) (hE : sfx = pfx' ++ sfx') :
      (applyMoves pfx' (M_h.apply Φ_h)).entry j = (M_h.apply Φ_h).entry j := by
    have h0 := hj_const_raw pfx' sfx' hE
    simpa [Φ_h, hΦ_h1_eq] using h0
  rcases hMh_cases with rfl | ⟨g, rfl⟩
  · exact ⟨_, eliminate_type4A hpfx hMh_val hsfx hj_const h4⟩
  · exact ⟨_, eliminate_type4B hpfx hMh_val hsfx hj_const h4⟩

/-! ### 3. Case Type 5 (`main.tex:1280-1334`) -/

/-- **Case Type 5 (`main.tex:1280-1334`).** Any `ValidMoveSeq1To3 (initialState n) ms Φ_k` followed
by a valid `StateMove.type5 i j` move can be replaced by a valid sequence of moves of types 1–3
reaching `(StateMove.type5 i j).apply Φ_k`. -/
theorem eliminate_type5 {n i j : ℕ} {Φ_k : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq1To3 (initialState n) ms Φ_k) (h5 : (StateMove.type5 i j).IsValid Φ_k) :
    ∃ ms', ValidMoveSeq1To3 (initialState n) ms' ((StateMove.type5 i j).apply Φ_k) := by
  obtain ⟨hij, hst_ij, hi_dom_k, hj_neg⟩ := h5
  obtain ⟨_, pfx, g, sfx, rfl, _, hj_le_neg1, _⟩ :=
    exists_decomp_neg_entry_of_validMoveSeq1To3_initialState hms hj_neg
  obtain ⟨hpfx, _, h3gj, hsfx⟩ := validMoveSeq1To3_split3 hms
  set Φ_h := applyMoves pfx (initialState n)
  obtain ⟨hgj, hst_gj, hg_dom_h, _⟩ := h3gj
  set Φ_h1 := (StateMove.type3 g j).apply Φ_h
  have hj1 : Φ_h1.entry j ≤ -1 := by simpa [Φ_h, Φ_h1] using hj_le_neg1
  have hΦ_h1_add : Φ_h1.setEntry j (Φ_h1.entry j + 1) = (StateMove.type2 g).apply Φ_h := by
    apply IntTupleState.ext_sizes_entry (by simp [Φ_h1])
    intro r _
    rw [IntTupleState.entry_setEntry, StateMove.entry_apply_type2]
    dsimp [Φ_h1]
    rw [StateMove.entry_apply_type3 hst_gj.left_lt hst_gj.right_lt hgj,
      StateMove.entry_apply_type3 hst_gj.left_lt hst_gj.right_lt hgj]
    by_cases hrj : r = j
    · subst hrj; simp [hst_gj.right_lt, hgj.symm]
    · by_cases hrg : r = g
      · subst hrg; simp [hrj, hst_gj.left_lt]
      · simp [hrj, hrg]
  set Φ'_k := Φ_k.setEntry j (Φ_k.entry j + 1)
  have hsfx' : ValidMoveSeq1To3 ((StateMove.type2 g).apply Φ_h) sfx Φ'_k :=
    hΦ_h1_add ▸ validMoveSeq1To3_of_add_one hsfx hj1
  have hΦ'_k_j : Φ'_k.entry j = Φ_k.entry j + 1 :=
    IntTupleState.entry_setEntry_self hst_ij.right_lt _
  have h2i_val : (StateMove.type2 i).IsValid Φ'_k :=
    StateMove.isValid_of_increase_neg (by simp [Φ'_k]) (by omega) (by omega)
      (fun k _ hkj ↦ IntTupleState.entry_setEntry_of_ne _ _ hkj) trivial hi_dom_k
  have happ : (StateMove.type2 i).apply Φ'_k = (StateMove.type5 i j).apply Φ_k := by
    rw [StateMove.apply_type2_eq_setEntry (by simpa [Φ'_k] using hst_ij.left_lt),
      StateMove.apply_type5_eq_setEntry hst_ij.left_lt hst_ij.right_lt hij]
    dsimp [Φ'_k]
    rw [IntTupleState.entry_setEntry_of_ne _ _ hij, IntTupleState.setEntry_comm _ hij.symm]
  exact ⟨pfx ++ [StateMove.type2 g] ++ sfx ++ [StateMove.type2 i],
    ((hpfx.snoc (M := StateMove.type2 g) trivial hg_dom_h rfl).trans hsfx').snoc trivial h2i_val
      happ⟩

/-! ### 4. Case Type 6A (`main.tex:1351-1414`) -/

/-- **Case Type 6A (`main.tex:1351-1414`).** If `ValidMoveSeq1To3 (initialState n) ms Φ_k`,
`(StateMove.type6 i j).IsValid Φ_k`, and `Φ_k.entry i = Φ_k.entry j`, inserting `type2 i` and
`type2 j` immediately before the `type1 h` move that merges `i`'s and `j`'s tuples yields a valid
sequence of moves of types 1–3 reaching `(StateMove.type6 i j).apply Φ_k`. -/
theorem eliminate_type6A {n i j : ℕ} {Φ_k : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq1To3 (initialState n) ms Φ_k)
    (h6 : (StateMove.type6 i j).IsValid Φ_k) (htie : Φ_k.entry i = Φ_k.entry j) :
    ∃ ms', ValidMoveSeq1To3 (initialState n) ms' ((StateMove.type6 i j).apply Φ_k) := by
  obtain ⟨hij, hst_k, hi_dom_k, _⟩ := h6
  have hj_dom_k : Φ_k.IsDominantPos j := hi_dom_k.of_eq_of_sameTuple hst_k htie
  have hnot0 : ¬ (initialState n).SameTuple i j := by simp [hij]
  obtain ⟨pfx, h, sfx, rfl, hpfx, hnot_p, hh_val, hst_p1, hsfx⟩ :=
    exists_type1_merge_of_validMoveSeq1To3 hms hnot0 hst_k
  set Φ_p := applyMoves pfx (initialState n)
  set Φ_p1 := (StateMove.type1 h).apply Φ_p
  have htail_val : ValidMoveSeq Φ_p (StateMove.type1 h :: sfx) Φ_k := ⟨hh_val, hsfx.validMoveSeq⟩
  have hi_dom_p : Φ_p.IsDominantPos i := isDominantPos_of_validMoveSeq htail_val hi_dom_k
  have hj_dom_p : Φ_p.IsDominantPos j := isDominantPos_of_validMoveSeq htail_val hj_dom_k
  set Φ_p_i := (StateMove.type2 i).apply Φ_p
  have h2j_val_pi : (StateMove.type2 j).IsValid Φ_p_i := by
    rw [StateMove.isValid_type2_iff]; dsimp [Φ_p_i]
    rw [StateMove.apply_type2_eq_setEntry hi_dom_p.lt]
    exact hj_dom_p.setEntry_of_not_sameTuple (fun hs ↦ hnot_p hs.symm) _
  set Φ'_p := (Φ_p.setEntry i (Φ_p.entry i + 1)).setEntry j (Φ_p.entry j + 1)
  have h2j_eq : (StateMove.type2 j).apply Φ_p_i = Φ'_p := by
    dsimp [Φ_p_i, Φ'_p]
    rw [apply_type2_apply_type2_eq_type6 hi_dom_p.lt hj_dom_p.lt hij,
      StateMove.apply_type6_eq_setEntry hi_dom_p.lt hj_dom_p.lt hij]
  have hh_val' : (StateMove.type1 h).IsValid Φ'_p := by
    rw [StateMove.isValid_type1_iff]; simpa [Φ'_p] using hh_val
  set Φ'_p1 := (Φ_p1.setEntry i (Φ_p1.entry i + 1)).setEntry j (Φ_p1.entry j + 1)
  have hh_eq : (StateMove.type1 h).apply Φ'_p = Φ'_p1 := by
    dsimp [Φ'_p, Φ'_p1, Φ_p1]
    have hcomm := StateMove.apply_setEntry_pair_add hij 1 1 hh_val.isAdmissible
    simpa using hcomm
  have hsfx' : ValidMoveSeq1To3 Φ'_p1 sfx ((StateMove.type6 i j).apply Φ_k) := by
    rw [StateMove.apply_type6_eq_setEntry hst_k.left_lt hst_k.right_lt hij]
    exact validMoveSeq1To3_of_double_dominant_tie hsfx hij hst_p1 hi_dom_k hj_dom_k
  exact ⟨pfx ++ [StateMove.type2 i] ++ [StateMove.type2 j] ++ [StateMove.type1 h] ++ sfx,
    (((hpfx.snoc (M := StateMove.type2 i) trivial hi_dom_p rfl).snoc
      (M := StateMove.type2 j) trivial h2j_val_pi h2j_eq).snoc
      (M := StateMove.type1 h) trivial hh_val' hh_eq).trans hsfx'⟩

/-! ### 5. Case Type 6B: Subcases 6B.I and 6B.II (`main.tex:1419-1696`) -/

private theorem isValid_type2_apply_type2_of_lt {Φ_k : IntTupleState} {i j : ℕ}
    (h6 : (StateMove.type6 i j).IsValid Φ_k) (hlt : Φ_k.entry j < Φ_k.entry i) :
    (StateMove.type2 i).IsValid ((StateMove.type2 j).apply Φ_k) ∧
      (StateMove.type2 i).apply ((StateMove.type2 j).apply Φ_k) =
        (StateMove.type6 i j).apply Φ_k := by
  obtain ⟨hij, hst_ij, hi_dom_k, hj0_k⟩ := h6
  refine ⟨?_, ?_⟩
  · rw [StateMove.isValid_type2_iff, StateMove.apply_type2_eq_setEntry hst_ij.right_lt,
      IntTupleState.isDominantPos_iff]
    refine ⟨by simpa using hst_ij.left_lt, fun x hx' ↦ ?_⟩
    have hx : Φ_k.SameTuple i x := (IntTupleState.sameTuple_setEntry _ _ _ _ _).mp hx'
    rw [IntTupleState.entry_setEntry_of_ne _ _ hij]
    by_cases hxj : x = j
    · subst hxj
      rw [IntTupleState.entry_setEntry_self hst_ij.right_lt, abs_of_nonneg (by omega)]; omega
    · rw [IntTupleState.entry_setEntry_of_ne _ _ hxj]; exact hi_dom_k.abs_le hx
  · rw [apply_type2_apply_type2_eq_type6 hst_ij.right_lt hst_ij.left_lt hij.symm,
      apply_type6_comm hst_ij.left_lt hst_ij.right_lt hij]

/-- **Subcase 6B.I (`main.tex:1494-1511`).** When backward bubbling of `type2 j` halts at
`M_p = StateMove.type2 g` with `j ≠ g`, `Φ_p.SameTuple j g`, and `Φ_p.entry j = Φ_p.entry g`,
merging `type2 j` and `type2 g` into `type6 j g` and applying Case 6A yields a valid sequence of
moves of types 1–3 reaching `(StateMove.type6 i j).apply Φ_k`. -/
theorem eliminate_type6B_I {n i j g : ℕ} {Φ_p Φ_k : IntTupleState} {pfx sfx : List StateMove}
    (hpfx : ValidMoveSeq1To3 (initialState n) pfx Φ_p)
    (hj_p : (StateMove.type2 j).IsValid Φ_p)
    (hjg : j ≠ g) (hst_jg : Φ_p.SameTuple j g) (heq_jg : Φ_p.entry j = Φ_p.entry g)
    (hsfx_bub : ValidMoveSeq1To3 ((StateMove.type2 g).apply ((StateMove.type2 j).apply Φ_p)) sfx
      ((StateMove.type2 j).apply Φ_k))
    (h6 : (StateMove.type6 i j).IsValid Φ_k) (hlt : Φ_k.entry j < Φ_k.entry i) :
    ∃ ms', ValidMoveSeq1To3 (initialState n) ms' ((StateMove.type6 i j).apply Φ_k) := by
  have hg0_p : 0 ≤ Φ_p.entry g := heq_jg ▸ hj_p.nonneg
  have h6_jg : (StateMove.type6 j g).IsValid Φ_p := ⟨hjg, hst_jg, hj_p, hg0_p⟩
  obtain ⟨ms_p, hms_p⟩ := eliminate_type6A hpfx h6_jg heq_jg
  have hmerge : (StateMove.type2 g).apply ((StateMove.type2 j).apply Φ_p) =
      (StateMove.type6 j g).apply Φ_p :=
    apply_type2_apply_type2_eq_type6 hst_jg.left_lt hst_jg.right_lt hjg
  obtain ⟨h2i_val, h2i_eq⟩ := isValid_type2_apply_type2_of_lt h6 hlt
  exact ⟨ms_p ++ sfx ++ [StateMove.type2 i],
    (hms_p.trans (hmerge ▸ hsfx_bub)).snoc trivial h2i_val h2i_eq⟩

/-- **Subcase 6B.II (`main.tex:1519-1696`).** When backward bubbling of `type2 j` halts at
`M_p = StateMove.type3 g h` with `j ≠ g`, `j ≠ h`, `Φ_p.SameTuple j g`, and
`Φ_p.entry j = Φ_p.entry g`, replacing `type3 g h` by `type2 g` (merged with `type2 j` into
`type6 j g` and eliminated via Case 6A) and replacing the final `type2 i` by `type3 i h` yields a
valid sequence of moves of types 1–3 reaching `(StateMove.type6 i j).apply Φ_k`. -/
theorem eliminate_type6B_II {n i j g h : ℕ} {Φ_p Φ_k : IntTupleState} {pfx sfx : List StateMove}
    (hpfx : ValidMoveSeq1To3 (initialState n) pfx Φ_p)
    (h3gh : (StateMove.type3 g h).IsValid Φ_p)
    (hsfx_orig : ValidMoveSeq1To3 ((StateMove.type3 g h).apply Φ_p) sfx Φ_k)
    (hj_p : (StateMove.type2 j).IsValid Φ_p)
    (hjg : j ≠ g) (hjh : j ≠ h) (hst_jg : Φ_p.SameTuple j g) (heq_jg : Φ_p.entry j = Φ_p.entry g)
    (hsfx_bub : ValidMoveSeq1To3 ((StateMove.type3 g h).apply ((StateMove.type2 j).apply Φ_p)) sfx
      ((StateMove.type2 j).apply Φ_k))
    (h6 : (StateMove.type6 i j).IsValid Φ_k) (hlt : Φ_k.entry j < Φ_k.entry i) :
    ∃ ms', ValidMoveSeq1To3 (initialState n) ms' ((StateMove.type6 i j).apply Φ_k) := by
  obtain ⟨hgh, hst_gh, _, hh0_p⟩ := h3gh
  obtain ⟨hij, hst_ij, hi_dom_k, hj0_k⟩ := h6
  set Ψ_p1 := (StateMove.type2 j).apply Φ_p
  set Ψ_p2 := (StateMove.type3 g h).apply Ψ_p1
  have hΨ_p1_h : Ψ_p1.entry h = Φ_p.entry h := StateMove.entry_apply_type2_of_ne Φ_p hjh.symm
  have hΨ_p2_h : Ψ_p2.entry h = Φ_p.entry h - 1 := by
    dsimp [Ψ_p2]
    rw [StateMove.entry_apply_type3 (by simpa [Ψ_p1] using hst_gh.left_lt)
      (by simpa [Ψ_p1] using hst_gh.right_lt) hgh]
    simp [hgh.symm, hΨ_p1_h]
  have hΨ_p2_add : Ψ_p2.setEntry h (Ψ_p2.entry h + 1) = (StateMove.type6 j g).apply Φ_p := by
    have h1 : Ψ_p2.setEntry h (Ψ_p2.entry h + 1) = (StateMove.type2 g).apply Ψ_p1 := by
      apply IntTupleState.ext_sizes_entry (by simp [Ψ_p2])
      intro r _
      have hg_lt1 : g < Ψ_p1.totalLen := by simpa [Ψ_p1] using hst_gh.left_lt
      have hh_lt1 : h < Ψ_p1.totalLen := by simpa [Ψ_p1] using hst_gh.right_lt
      rw [IntTupleState.entry_setEntry, StateMove.entry_apply_type2]
      dsimp [Ψ_p2]
      rw [StateMove.entry_apply_type3 hg_lt1 hh_lt1 hgh,
        StateMove.entry_apply_type3 hg_lt1 hh_lt1 hgh]
      by_cases hrh : r = h
      · subst hrh; simp [hh_lt1, hgh.symm]
      · by_cases hrg : r = g
        · subst hrg; simp [hrh, hg_lt1]
        · simp [hrh, hrg]
    exact h1.trans (apply_type2_apply_type2_eq_type6 hst_jg.left_lt hst_jg.right_lt hjg)
  set Ψ_k1 := (StateMove.type2 j).apply Φ_k
  set Ψ'_k1 := Ψ_k1.setEntry h (Ψ_k1.entry h + 1)
  have hsfx' : ValidMoveSeq1To3 ((StateMove.type6 j g).apply Φ_p) sfx Ψ'_k1 :=
    hΨ_p2_add ▸ validMoveSeq1To3_of_add_one hsfx_bub (by omega)
  have hh_neg_k : Φ_k.entry h ≤ -1 := by
    have h_p1_neg : ((StateMove.type3 g h).apply Φ_p).entry h ≤ -1 := by
      rw [StateMove.entry_apply_type3 hst_gh.left_lt hst_gh.right_lt hgh]; simp [hgh.symm]; omega
    have hle := entry_le_of_validMoveSeq_of_neg (x := h) hsfx_orig.validMoveSeq
      (fun M hM ↦ ((validMoveSeq1To3_iff.mp hsfx_orig).2 M hM).isType1236) (by omega)
    omega
  have hih : i ≠ h := by have := hi_dom_k.nonneg; intro heq; subst heq; omega
  have hst_jh_k : Φ_k.SameTuple j h :=
    sameTuple_applyMoves_of_admissibleMoveSeq (ms := StateMove.type3 g h :: sfx)
      ⟨⟨hst_gh.left_lt, hst_gh.right_lt, hgh⟩, hsfx_orig.admissibleMoveSeq⟩ (hst_jg.trans hst_gh)
  have hst_ih_k : Φ_k.SameTuple i h := hst_ij.trans hst_jh_k
  have hΨ'_k1_eq : Ψ'_k1 =
      (Φ_k.setEntry j (Φ_k.entry j + 1)).setEntry h (Φ_k.entry h + 1) := by
    dsimp [Ψ'_k1, Ψ_k1]
    rw [StateMove.apply_type2_eq_setEntry hst_ij.right_lt,
      IntTupleState.entry_setEntry_of_ne _ _ hjh.symm]
  have hΨ'_k1_ent := StateMove.entry_setEntry_pair hst_ij.right_lt hst_ih_k.right_lt hjh
    (Φ_k.entry j + 1) (Φ_k.entry h + 1)
  have h3ih_val : (StateMove.type3 i h).IsValid Ψ'_k1 := by
    rw [hΨ'_k1_eq, StateMove.isValid_type3_iff]
    refine ⟨hih, by simpa using hst_ih_k, ?_, ?_⟩
    · rw [IntTupleState.isDominantPos_iff]
      refine ⟨by simpa using hst_ih_k.left_lt, fun x hx' ↦ ?_⟩
      have hx : Φ_k.SameTuple i x := by simpa using hx'
      rw [hΨ'_k1_ent, hΨ'_k1_ent]
      simp only [hij, hih, ↓reduceIte]
      by_cases hxj : x = j
      · subst hxj; simp only [↓reduceIte]; rw [abs_of_nonneg (by omega)]; omega
      · by_cases hxh : x = h
        · subst hxh; simp only [hxj, ↓reduceIte]
          have habs := hi_dom_k.abs_le hst_ih_k
          rw [abs_of_neg (by omega)] at habs
          rw [abs_of_nonpos (by omega)]; omega
        · simp only [hxj, hxh, ↓reduceIte]; exact hi_dom_k.abs_le hx
    · rw [hΨ'_k1_ent]; simp only [hjh.symm, ↓reduceIte]; omega
  have happ : (StateMove.type3 i h).apply Ψ'_k1 = (StateMove.type6 i j).apply Φ_k := by
    rw [hΨ'_k1_eq]
    apply IntTupleState.ext_sizes_entry (by simp)
    intro r _
    rw [StateMove.entry_apply_type3 (by simpa using hst_ih_k.left_lt)
        (by simpa using hst_ih_k.right_lt) hih,
      StateMove.entry_apply_type6 hst_ij.left_lt hst_ij.right_lt hij,
      hΨ'_k1_ent, hΨ'_k1_ent, hΨ'_k1_ent]
    by_cases hri : r = i
    · subst hri; simp [hij, hih]
    · by_cases hrj : r = j
      · subst hrj; simp [hri, hjh]
      · by_cases hrh : r = h
        · subst hrh; simp [hri, hjh.symm]
        · simp [hri, hrj, hrh]
  have h6_jg : (StateMove.type6 j g).IsValid Φ_p :=
    ⟨hjg, hst_jg, hj_p, heq_jg ▸ hj_p.nonneg⟩
  obtain ⟨ms_p, hms_p⟩ := eliminate_type6A hpfx h6_jg heq_jg
  exact ⟨ms_p ++ sfx ++ [StateMove.type3 i h],
    (hms_p.trans hsfx').snoc trivial h3ih_val happ⟩

/-- **Case Type 6B (`main.tex:1419-1696`).** If `ValidMoveSeq1To3 (initialState n) ms Φ_k`,
`(StateMove.type6 i j).IsValid Φ_k`, and `Φ_k.entry j < Φ_k.entry i`, backward bubbling of
`type2 j` followed by Subcase 6B.I or 6B.II yields a valid sequence of moves of types 1–3 reaching
`(StateMove.type6 i j).apply Φ_k`. -/
theorem eliminate_type6B {n i j : ℕ} {Φ_k : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq1To3 (initialState n) ms Φ_k)
    (h6 : (StateMove.type6 i j).IsValid Φ_k) (hlt : Φ_k.entry j < Φ_k.entry i) :
    ∃ ms', ValidMoveSeq1To3 (initialState n) ms' ((StateMove.type6 i j).apply Φ_k) := by
  obtain ⟨hij, hst_ij, hi_dom_k, hj0_k⟩ := h6
  have hno3 := type3_not_mem_of_nonneg_entry_of_validMoveSeq1To3_initialState hms hj0_k
  have hj_lt_n : j < n := by
    have htot := hms.totalLen_eq; rw [initialState_totalLen] at htot; exact htot ▸ hst_ij.right_lt
  have hj_start : (StateMove.type2 j).IsValid (initialState n) :=
    isDominantPos_initialState_iff.mpr hj_lt_n
  have hj_end : (StateMove.type2 j).IsInvalid Φ_k :=
    ⟨hst_ij.right_lt, fun hj_dom ↦ by have := hj_dom.le hst_ij.symm; omega⟩
  rcases exists_bubble_invalid_type2 hms hno3 hj_start hj_end with
      ⟨ms', hms'⟩ | ⟨pfx, M_p, sfx, rfl, hj_p, _, hsfx_bub, hcases⟩
  · obtain ⟨h2i_val, h2i_eq⟩ := isValid_type2_apply_type2_of_lt ⟨hij, hst_ij, hi_dom_k, hj0_k⟩ hlt
    exact ⟨ms' ++ [StateMove.type2 i], hms'.snoc trivial h2i_val h2i_eq⟩
  · obtain ⟨hpfx, _, hMp_val, hsfx_orig⟩ := validMoveSeq1To3_split3 hms
    rcases hcases with ⟨g, rfl, hjg, hst_jg, heq_jg⟩ | ⟨g, h, rfl, hjg, hjh, hst_jg, heq_jg⟩
    · exact eliminate_type6B_I hpfx hj_p hjg hst_jg heq_jg hsfx_bub
        ⟨hij, hst_ij, hi_dom_k, hj0_k⟩ hlt
    · exact eliminate_type6B_II hpfx hMp_val hsfx_orig hj_p hjg hjh hst_jg heq_jg hsfx_bub
        ⟨hij, hst_ij, hi_dom_k, hj0_k⟩ hlt

/-- **Case Type 6 (`main.tex:1339-1696`).** Any `ValidMoveSeq1To3 (initialState n) ms Φ_k` followed
by a valid `StateMove.type6 i j` move can be replaced by a valid sequence of moves of types 1–3
reaching `(StateMove.type6 i j).apply Φ_k`. -/
theorem eliminate_type6 {n i j : ℕ} {Φ_k : IntTupleState} {ms : List StateMove}
    (hms : ValidMoveSeq1To3 (initialState n) ms Φ_k) (h6 : (StateMove.type6 i j).IsValid Φ_k) :
    ∃ ms', ValidMoveSeq1To3 (initialState n) ms' ((StateMove.type6 i j).apply Φ_k) := by
  rcases lt_or_eq_of_le (h6.2.2.1.le h6.2.1) with hlt | heq
  · exact eliminate_type6B hms h6 hlt
  · exact eliminate_type6A hms h6 heq.symm

/-! ### 6. Unified Trajectory Induction and $C^*_{\mathbb{Z},6} \iff C^*_{\mathbb{Z},3}$ -/

/-- Any single valid move `M_k` (of types 1–6) appended to a `ValidMoveSeq1To3 (initialState n) ms
Φ_k` can be replaced by a valid sequence of moves of types 1–3 reaching `M_k.apply Φ_k`. -/
theorem eliminate_single_valid_move {n : ℕ} {Φ_k : IntTupleState} {ms : List StateMove}
    {M_k : StateMove} (hms : ValidMoveSeq1To3 (initialState n) ms Φ_k) (hMV : M_k.IsValid Φ_k) :
    ∃ ms', ValidMoveSeq1To3 (initialState n) ms' (M_k.apply Φ_k) := by
  cases M_k with
  | type1 d => exact ⟨ms ++ [StateMove.type1 d], hms.snoc trivial hMV rfl⟩
  | type2 i => exact ⟨ms ++ [StateMove.type2 i], hms.snoc trivial hMV rfl⟩
  | type3 i j => exact ⟨ms ++ [StateMove.type3 i j], hms.snoc trivial hMV rfl⟩
  | type4 i j => exact eliminate_type4 hms hMV
  | type5 i j => exact eliminate_type5 hms hMV
  | type6 i j => exact eliminate_type6 hms hMV

/-- Every state `Ψ` reachable from `initialState n` by valid moves of types 1–6 is reachable from
`initialState n` by valid moves of types 1–3. -/
theorem exists_validMoveSeq1To3_of_validMoveSeq_initialState {n : ℕ} {Ψ : IntTupleState}
    {ms : List StateMove} (hms : ValidMoveSeq (initialState n) ms Ψ) :
    ∃ ms', ValidMoveSeq1To3 (initialState n) ms' Ψ := by
  suffices ∀ (rev : List StateMove) (Θ : IntTupleState),
      ValidMoveSeq (initialState n) rev.reverse Θ →
        ∃ ms', ValidMoveSeq1To3 (initialState n) ms' Θ by
    exact this ms.reverse Ψ (by simpa)
  intro rev; induction rev with
  | nil =>
    intro Θ hval; simp only [List.reverse_nil, validMoveSeq_nil] at hval
    exact ⟨[], hval⟩
  | cons M rev ih =>
    intro Θ hval
    simp only [List.reverse_cons, validMoveSeq_append, validMoveSeq_cons, validMoveSeq_nil] at hval
    rcases hval with ⟨hinit, hMV, rfl⟩
    obtain ⟨ms', hms'⟩ := ih _ hinit
    exact eliminate_single_valid_move hms' hMV

/-- **State-level Theorem 28 (, list version).** An integer list `l` is
$C^*_{\mathbb{Z},6}$-realizable if and only if it is $C^*_{\mathbb{Z},3}$-realizable. -/
theorem isCStarZ6RealizableList_iff_isCStarZ3RealizableList (l : List ℤ) :
    IsCStarZ6RealizableList l ↔ IsCStarZ3RealizableList l := by
  refine ⟨fun h ↦ ?_, IsCStarZ3RealizableList.isCStarZ6RealizableList⟩
  rw [isCStarZ6RealizableList_def] at h
  rw [isCStarZ3RealizableList_def]
  obtain ⟨ms, hms⟩ := h
  exact exists_validMoveSeq1To3_of_validMoveSeq_initialState hms

/-- **State-level Theorem 28 (, $n$-tuple version).** An integer $n$-tuple
`v : Fin n → ℤ` is $C^*_{\mathbb{Z},6}$-realizable if and only if it is
$C^*_{\mathbb{Z},3}$-realizable. -/
theorem isCStarZ6Realizable_iff_isCStarZ3Realizable {n : ℕ} (v : Fin n → ℤ) :
    IsCStarZ6Realizable v ↔ IsCStarZ3Realizable v := by
  rw [isCStarZ6Realizable_def, isCStarZ3Realizable_def]
  exact isCStarZ6RealizableList_iff_isCStarZ3RealizableList (List.ofFn v)

end Papers.arxiv_2401_07857

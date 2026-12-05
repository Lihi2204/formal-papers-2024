module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Paul Ellis, Michael Richter,
   and Thotsaporn Aek Thanatipanonda, "The Penults of Tak: Adventures in impartial, normal-play,
   positional games", arXiv:2408.01837 (v1), https://arxiv.org/abs/2408.01837v1. Original paper
   copyright (c) 2024 Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek
   Thanatipanonda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_01837.GridGames

/-!
# Upper Bound and Small-Board Penults for Impartial Tak

Formalization of Section 1 and Section 3 small-board results of Alexeev–Ellis–Richter–
Thanatipanonda (`arXiv:2408.01837v1`): the general upper bound $U(n) \le n^2 - 2n$ and
classifications / examples on $2 \times 2$ through $5 \times 5$ boards (including $D_4$
classification on $3 \times 3$, Figures `fig:3x3 example`, `fig:4x4 example`,
`fig:min 5x5 penult`, and $L(5) \le 10$).

## Main declarations

- `Papers.arxiv_2408_01837.two_mul_le_card_compl_of_isPenult_tak`,
  `Papers.arxiv_2408_01837.takMaxPenult_le`
- `Papers.arxiv_2408_01837.eq_empty_of_isPenult_takDigraph_two`,
  `Papers.arxiv_2408_01837.isPPosition_takDigraph_two_empty`
- `Papers.arxiv_2408_01837.tak3x3Diag`, `Papers.arxiv_2408_01837.tak3x3Knight`,
  `Papers.arxiv_2408_01837.row_col_le_one_of_isPenult_tak_three`,
  `Papers.arxiv_2408_01837.card_eq_three_of_isPenult_tak_three`,
  `Papers.arxiv_2408_01837.exists_gridDihedral_map_isPenult_tak_three`,
  `Papers.arxiv_2408_01837.isNPosition_takDigraph_three_empty`
- `Papers.arxiv_2408_01837.tak4x4Ex6`, `Papers.arxiv_2408_01837.tak4x4Ex7`,
  `Papers.arxiv_2408_01837.tak4x4Ex8`, `Papers.arxiv_2408_01837.tak5x5Min10`,
  `Papers.arxiv_2408_01837.takMinPenult_five_le`

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`): Section 1 (lines 95–152) and
  Section 3 (lines 301–305, 663–683).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837
open Combinatorics.Grid
private lemma isPPosition_congr_digraph {V : Type*} {G H : Digraph V} (h : G = H)
    {hwfG : WellFounded (flip G.Adj)} {hwfH : WellFounded (flip H.Adj)} {s : V} :
    G.IsPPosition hwfG s ↔ H.IsPPosition hwfH s := by subst h; rfl
private lemma isNPosition_congr_digraph {V : Type*} {G H : Digraph V} (h : G = H)
    {hwfG : WellFounded (flip G.Adj)} {hwfH : WellFounded (flip H.Adj)} {s : V} :
    G.IsNPosition hwfG s ↔ H.IsNPosition hwfH s := by subst h; rfl
private lemma card_filter_snd_eq {n : ℕ} (S : Finset (Fin n × Fin n)) (r : Fin n) :
    (S.filter fun p ↦ p.2 = r).card = (Finset.univ.filter fun x : Fin n ↦ (x, r) ∈ S).card := by
  have h : S.filter (fun p ↦ p.2 = r) = (Finset.univ.filter fun x : Fin n ↦ (x, r) ∈ S).map
      ⟨fun x ↦ (x, r), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨x, hy ▸ hx, hy ▸ rfl⟩, fun ⟨_, hx', h⟩ ↦ by cases h; exact ⟨hx', rfl⟩⟩
  rw [h, Finset.card_map]
private lemma card_filter_fst_eq {n : ℕ} (S : Finset (Fin n × Fin n)) (c : Fin n) :
    (S.filter fun p ↦ p.1 = c).card = (Finset.univ.filter fun y : Fin n ↦ (c, y) ∈ S).card := by
  have h : S.filter (fun p ↦ p.1 = c) = (Finset.univ.filter fun y : Fin n ↦ (c, y) ∈ S).map
      ⟨fun y ↦ (c, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hx, hc⟩ ↦ ⟨y, hc ▸ hx, hc ▸ rfl⟩, fun ⟨_, hy', h⟩ ↦ by cases h; exact ⟨hy', rfl⟩⟩
  rw [h, Finset.card_map]
section UpperBound

/-- In any penult `S` of **Impartial Tak** on `Fin n × Fin n` (`1 ≤ n`), every row `r` contains
at least two unoccupied cells. -/
theorem two_le_card_row_empty_of_isPenult_tak {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : IsPenult (takDigraph n) S) (r : Fin n) :
    2 ≤ (Finset.univ.filter fun x : Fin n ↦ (x, r) ∉ S).card := by
  obtain ⟨hnW, hstep⟩ := (isPenult_takDigraph_iff hn).mp hS
  let E : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ (x, r) ∉ S
  by_contra hlt; have hlt' : E.card < 2 := Nat.lt_of_not_le hlt
  rcases (by omega : E.card = 0 ∨ E.card = 1) with h0 | h1
  · have hE : E = ∅ := Finset.card_eq_zero.mp h0
    refine hnW (isTakWin_iff.mpr (.inl (isTakHorizWin_of_mem_row hn r fun x ↦ ?_)))
    by_contra hx; have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hE] at hxE; exact Finset.notMem_empty x hxE
  · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
    have hx₀E : x₀ ∈ E := by rw [hx₀]; exact Finset.mem_singleton_self x₀
    have hx₀_not : (x₀, r) ∉ S := (Finset.mem_filter.mp hx₀E).2
    refine (hstep (x₀, r) hx₀_not).1
      (isTakWin_iff.mpr (.inl (isTakHorizWin_of_mem_row hn r fun x ↦ ?_)))
    by_cases hxx₀ : x = x₀
    · exact hxx₀ ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      by_contra hx; have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hx₀, Finset.mem_singleton] at hxE; exact hxx₀ hxE

/-- In any penult `S` of **Impartial Tak** on `Fin n × Fin n` (`1 ≤ n`), every column `c` contains
at least two unoccupied cells. -/
theorem two_le_card_col_empty_of_isPenult_tak {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : IsPenult (takDigraph n) S) (c : Fin n) :
    2 ≤ (Finset.univ.filter fun y : Fin n ↦ (c, y) ∉ S).card := by
  convert two_le_card_row_empty_of_isPenult_tak hn
    ((isPenult_takDigraph_map_gridSwap S).mpr hS) c using 2
  ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    gridSwap_symm, gridSwap_apply, Prod.swap_prod_mk]

/-- Any penult `S` of **Impartial Tak** on `Fin n × Fin n` (`1 ≤ n`) leaves at least `2 * n`
cells unoccupied: `S.card + 2 * n ≤ n * n`. -/
theorem two_mul_le_card_compl_of_isPenult_tak {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : IsPenult (takDigraph n) S) :
    S.card + 2 * n ≤ n * n := by
  let C : Finset (Fin n × Fin n) := Finset.univ \ S
  have hCs : C.card + S.card = n * n := by
    simpa [C, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have h2n : 2 * n ≤ C.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
    calc 2 * n = ∑ _ : Fin n, 2 := by simp [mul_comm]
      _ ≤ ∑ r : Fin n, (C.filter fun p ↦ p.2 = r).card := Finset.sum_le_sum fun r _ ↦ by
          rw [card_filter_snd_eq]; simpa [C] using two_le_card_row_empty_of_isPenult_tak hn hS r
  omega

/-- Every penult `S` of **Impartial Tak** on `Fin n × Fin n` (`1 ≤ n`) satisfies
`S.card ≤ n ^ 2 - 2 * n`. -/
theorem card_le_sub_two_mul_of_isPenult_tak {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : IsPenult (takDigraph n) S) :
    S.card ≤ n ^ 2 - 2 * n := by have := two_mul_le_card_compl_of_isPenult_tak hn hS; rw [sq]; omega

/-- Upper bound on the largest penult size: `takMaxPenult n ≤ n ^ 2 - 2 * n` for `1 ≤ n`. -/
theorem takMaxPenult_le {n : ℕ} (hn : 1 ≤ n) : takMaxPenult n ≤ n ^ 2 - 2 * n := by
  by_cases hne : (takPenultSizes n).Nonempty
  · rw [takMaxPenult_def]; exact csSup_le hne fun k hk ↦
      let ⟨S, hS, hk'⟩ := mem_takPenultSizes_iff.mp hk
      hk' ▸ card_le_sub_two_mul_of_isPenult_tak hn hS
  · rw [takMaxPenult_def, Set.not_nonempty_iff_eq_empty.mp hne]; simp
end UpperBound
section TwoByTwo

/-- On a $2 \times 2$ board, `∅` is the unique penult of **Impartial Tak**. -/
theorem eq_empty_of_isPenult_takDigraph_two {S : Finset (Fin 2 × Fin 2)}
    (hS : IsPenult (takDigraph 2) S) : S = ∅ :=
  Finset.card_eq_zero.mp (by have := two_mul_le_card_compl_of_isPenult_tak (by omega) hS; omega)

/-- On a $2 \times 2$ board, the empty board is a P-position (second-player win) in
**Impartial Tak**. -/
theorem isPPosition_takDigraph_two_empty :
    (takDigraph 2).IsPPosition (wellFounded_flip_takDigraph 2) ∅ := by
  rw [isPPosition_congr_digraph (takDigraph_def 2)
    (hwfH := wellFounded_flip_positionalDigraph (IsTakWin 2))]
  refine isPPosition_empty_of_forall_isPenult_even (isTakWin_univ (by omega))
    (not_isTakWin_singleton_of_two_le (by omega)) fun S hS ↦ ?_
  have hS' : IsPenult (takDigraph 2) S := by rwa [takDigraph_def]
  rw [eq_empty_of_isPenult_takDigraph_two hS', Finset.card_empty]
  exact Even.zero
end TwoByTwo
section ThreeByThree

/-- Diagonal $3 \times 3$ Tak penult `{(0, 0), (1, 1), (2, 2)}` (`fig:3x3 example`, left). -/
def tak3x3Diag : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}

/-- Definitional unfolding of `tak3x3Diag`. -/
lemma tak3x3Diag_def : tak3x3Diag = ({(0, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) := by rfl

/-- Cardinality of `tak3x3Diag`. -/
theorem card_tak3x3Diag : tak3x3Diag.card = 3 := by decide

/-- Knight-like $3 \times 3$ Tak penult `{(0, 0), (1, 2), (2, 1)}` (`fig:3x3 example`, right). -/
def tak3x3Knight : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 2), (2, 1)}

/-- Definitional unfolding of `tak3x3Knight`. -/
lemma tak3x3Knight_def :
    tak3x3Knight = ({(0, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) := by rfl
/-- Cardinality of `tak3x3Knight`. -/
theorem card_tak3x3Knight : tak3x3Knight.card = 3 := by decide

private lemma isPenult_three_of_fn {S : Finset (Fin 3 × Fin 3)} {α : Type}
    (tag : Fin 3 × Fin 3 → Fin 3 × Fin 3 → α)
    (rep : Fin 3 × Fin 3 → (Fin 3 × Fin 3) × Bool × Fin 3) (p : Fin 3 × Fin 3)
    (hadj : ∀ u ∈ insert p S, ∀ v ∈ insert p S,
      (rectGridGraph 3 3).Adj u v → tag p u = tag p v)
    (hsep : ∀ u ∈ insert p S, ∀ v ∈ insert p S, tag p u = tag p v →
      ¬ (u.1.val = 0 ∧ v.1.val = 2) ∧ ¬ (u.2.val = 0 ∧ v.2.val = 2))
    (hq : (rep p).1 ∉ insert p S)
    (hwin : if (rep p).2.1 then ∀ x : Fin 3, (x, (rep p).2.2) ∈ insert (rep p).1 (insert p S)
      else ∀ y : Fin 3, ((rep p).2.2, y) ∈ insert (rep p).1 (insert p S)) :
    ¬ IsTakWin 3 (insert p S) ∧ ∃ q ∉ insert p S, IsTakWin 3 (insert q (insert p S)) := by
  refine ⟨not_isTakWin_of_componentTag (tag p) hadj hsep, (rep p).1, hq, ?_⟩
  cases hR : (rep p).2.1 <;> simp only [hR, Bool.false_eq_true, ↓reduceIte] at hwin
  · exact isTakWin_iff.mpr (.inr (isTakVertWin_of_mem_col (by omega) (rep p).2.2 hwin))
  · exact isTakWin_iff.mpr (.inl (isTakHorizWin_of_mem_row (by omega) (rep p).2.2 hwin))

private def tag3Diag (p c : Fin 3 × Fin 3) : Fin 4 :=
  if p = (0, 1) ∨ p = (1, 0) then if c = (2, 2) then 1 else 0
  else if p = (1, 2) ∨ p = (2, 1) then if c = (0, 0) then 0 else 1
  else if c = (0, 0) then 0 else if c = (1, 1) then 1 else if c = (2, 2) then 2 else 3

private def rep3Diag (p : Fin 3 × Fin 3) : (Fin 3 × Fin 3) × Bool × Fin 3 :=
  if p = (0, 1) then ((0, 2), false, 0) else if p = (0, 2) then ((0, 1), false, 0)
  else if p = (1, 0) then ((2, 0), true, 0) else if p = (2, 0) then ((1, 0), true, 0)
  else if p = (1, 2) then ((0, 2), true, 2) else ((2, 0), false, 2)

/-- The diagonal configuration `tak3x3Diag` is a penult of `takDigraph 3`. -/
theorem isPenult_takDigraph_three_diag : IsPenult (takDigraph 3) tak3x3Diag := by
  rw [isPenult_takDigraph_iff (by omega), tak3x3Diag_def]
  refine ⟨not_isTakWin_of_componentTag id (by decide) (by decide), ?_⟩
  rintro ⟨x, y⟩ hp; fin_cases x <;> fin_cases y <;> dsimp at *
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_self,
    or_true, true_or, not_true_eq_false] at hp
  all_goals
    exact isPenult_three_of_fn (S := ({(0, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)))
      tag3Diag rep3Diag _ (by decide) (by decide) (by decide) (by decide)

private def tag3Knight (p c : Fin 3 × Fin 3) : Fin 3 :=
  let b : Fin 3 × Fin 3 → Fin 3 := fun z ↦ if z = (0, 0) then 0 else if z = (1, 2) then 1 else 2
  if p = (1, 1) ∨ p = (2, 2) then if c = (0, 0) then 0 else 1
  else if c ≠ p then b c else if p = (0, 1) ∨ p = (1, 0) then 0 else if p = (0, 2) then 1 else 2

private def rep3Knight (p : Fin 3 × Fin 3) : (Fin 3 × Fin 3) × Bool × Fin 3 :=
  if p = (0, 1) then ((1, 1), true, 1) else if p = (1, 0) then ((1, 1), false, 1)
  else if p = (1, 1) then ((0, 1), true, 1) else if p = (0, 2) then ((2, 2), true, 2)
  else if p = (2, 0) then ((2, 2), false, 2) else ((0, 2), true, 2)

/-- The knight configuration `tak3x3Knight` is a penult of `takDigraph 3`. -/
theorem isPenult_takDigraph_three_knight : IsPenult (takDigraph 3) tak3x3Knight := by
  rw [isPenult_takDigraph_iff (by omega), tak3x3Knight_def]
  refine ⟨not_isTakWin_of_componentTag id (by decide) (by decide), ?_⟩
  rintro ⟨x, y⟩ hp; fin_cases x <;> fin_cases y <;> dsimp at *
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_self,
    or_true, true_or, not_true_eq_false] at hp
  all_goals
    exact isPenult_three_of_fn (S := ({(0, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)))
      tag3Knight rep3Knight _ (by decide) (by decide) (by decide) (by decide)

/-- Every row and every column of a $3 \times 3$ Tak penult contains at most one token. -/
theorem row_col_le_one_of_isPenult_tak_three {S : Finset (Fin 3 × Fin 3)}
    (hS : IsPenult (takDigraph 3) S) :
    (∀ r : Fin 3, (S.filter fun p ↦ p.2 = r).card ≤ 1) ∧
    (∀ c : Fin 3, (S.filter fun p ↦ p.1 = c).card ≤ 1) := by
  have hle : ∀ (P : Fin 3 → Prop) [DecidablePred P],
      2 ≤ (Finset.univ.filter fun x ↦ ¬ P x).card → (Finset.univ.filter P).card ≤ 1 := by
    intro P _ h2
    simp only [Finset.card_filter, Fin.sum_univ_three] at h2 ⊢; split_ifs at h2 ⊢ <;> omega
  exact ⟨fun r ↦ card_filter_snd_eq S r ▸
      hle _ (two_le_card_row_empty_of_isPenult_tak (by omega) hS r),
    fun c ↦ card_filter_fst_eq S c ▸
      hle _ (two_le_card_col_empty_of_isPenult_tak (by omega) hS c)⟩

/-- Dihedral group $D_4$ acting on `Fin n × Fin n`, generated by `gridReflX`, `gridReflY`,
`gridRot180`, and `gridSwap`. -/
def gridDihedralGroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n × Fin n)) :=
  Subgroup.closure {gridReflX n, gridReflY n, gridRot180 n, gridSwap n}

/-- Definitional unfolding of `gridDihedralGroup`. -/
lemma gridDihedralGroup_def (n : ℕ) : gridDihedralGroup n =
    Subgroup.closure {gridReflX n, gridReflY n, gridRot180 n, gridSwap n} := by rfl

private lemma finset_map_perm_mul {α : Type*} (a b : Equiv.Perm α) (S : Finset α) :
    S.map (a * b).toEmbedding = (S.map b.toEmbedding).map a.toEmbedding := by
  rw [Finset.map_map]; rfl

private lemma finset_map_perm_one {α : Type*} (S : Finset α) :
    S.map (1 : Equiv.Perm α).toEmbedding = S := by
  rw [show (1 : Equiv.Perm α).toEmbedding = Function.Embedding.refl α by ext; rfl, Finset.map_refl]

/-- Every symmetry in `gridDihedralGroup n` preserves penults of **Impartial Tak**. -/
theorem isPenult_takDigraph_map_of_mem_gridDihedralGroup {n : ℕ}
    {g : Equiv.Perm (Fin n × Fin n)} (hg : g ∈ gridDihedralGroup n)
    (S : Finset (Fin n × Fin n)) :
    IsPenult (takDigraph n) (S.map g.toEmbedding) ↔ IsPenult (takDigraph n) S := by
  rw [gridDihedralGroup_def] at hg; revert S
  refine Subgroup.closure_induction (p := fun g _ ↦ ∀ S : Finset (Fin n × Fin n),
      IsPenult (takDigraph n) (S.map g.toEmbedding) ↔ IsPenult (takDigraph n) S)
    (fun x hx S ↦ ?_) (fun S ↦ ?_) (fun a b _ _ ha hb S ↦ ?_) (fun a _ ha S ↦ ?_) hg
  · rcases hx with rfl | rfl | rfl | rfl
    · exact isPenult_takDigraph_map_gridReflX S
    · exact isPenult_takDigraph_map_gridReflY S
    · exact isPenult_takDigraph_map_gridRot180 S
    · exact isPenult_takDigraph_map_gridSwap S
  · rw [finset_map_perm_one]
  · rw [finset_map_perm_mul, ha, hb]
  · have hinv := (ha (S.map a⁻¹.toEmbedding)).symm
    rwa [← finset_map_perm_mul, mul_inv_cancel, finset_map_perm_one] at hinv

/-- Every element of `gridDihedralGroup 3` fixes the center cell `(1, 1)`. -/
theorem mem_gridDihedralGroup_three_fix_center {g : Equiv.Perm (Fin 3 × Fin 3)}
    (hg : g ∈ gridDihedralGroup 3) : g (1, 1) = (1, 1) := by
  rw [gridDihedralGroup_def] at hg
  refine Subgroup.closure_induction (p := fun g _ ↦ g (1, 1) = (1, 1))
    (fun x hx ↦ ?_) rfl (fun a b _ _ ha hb ↦ by rw [Equiv.Perm.mul_apply, hb, ha])
    (fun a _ ha ↦ by rw [Equiv.Perm.inv_eq_iff_eq, ha]) hg
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp only [gridReflX_apply, gridReflY_apply, gridRot180_apply, gridSwap_apply] <;> decide

/-- `tak3x3Diag` and `tak3x3Knight` are not equivalent under `gridDihedralGroup 3`. -/
theorem not_gridDihedral_tak3x3Diag_tak3x3Knight :
    ∀ g ∈ gridDihedralGroup 3, tak3x3Diag.map g.toEmbedding ≠ tak3x3Knight := by
  intro g hg heq
  have hm : g (1, 1) ∈ tak3x3Knight := heq ▸ Finset.mem_map.mpr ⟨(1, 1), by decide, rfl⟩
  rw [mem_gridDihedralGroup_three_fix_center hg] at hm; exact absurd hm (by decide)

/-- Permutation-matrix board `{(i, σ i) | i : Fin n}` associated to `σ : Equiv.Perm (Fin n)`. -/
def permGridFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.map ⟨fun i ↦ (i, σ i), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

/-- Definitional unfolding of `permGridFinset`. -/
lemma permGridFinset_def {n : ℕ} (σ : Equiv.Perm (Fin n)) : permGridFinset σ =
    Finset.univ.map ⟨fun i ↦ (i, σ i), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by rfl

/-- Cardinality of `permGridFinset σ`. -/
@[simp, grind =] theorem card_permGridFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permGridFinset σ).card = n := by
  rw [permGridFinset_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Up to `gridDihedralGroup 3`, every $3 \times 3$ permutation matrix maps to `tak3x3Diag`
or `tak3x3Knight`. -/
theorem exists_gridDihedral_map_permGridFinset_three (σ : Equiv.Perm (Fin 3)) :
    ∃ g ∈ gridDihedralGroup 3,
      (permGridFinset σ).map g.toEmbedding = tak3x3Diag ∨
      (permGridFinset σ).map g.toEmbedding = tak3x3Knight := by
  have hpeq : permGridFinset σ = {(0, σ 0), (1, σ 1), (2, σ 2)} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, permGridFinset_def,
        Finset.mem_map, Finset.mem_univ, true_and]; exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩
    · rw [card_permGridFinset, Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have h01 := σ.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := σ.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := σ.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  generalize hσ0 : σ 0 = a0; generalize hσ1 : σ 1 = a1; generalize hσ2 : σ 2 = a2
  let g : Equiv.Perm (Fin 3 × Fin 3) := if a0.1 = 0 then 1
    else if a0.1 = 1 ∧ a1.1 = 0 then gridRot180 3
    else if a0.1 = 2 ∧ a1.1 = 0 then gridReflY 3 else gridReflX 3
  have hg : g ∈ gridDihedralGroup 3 := by
    rw [gridDihedralGroup_def]; dsimp [g]; split_ifs
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  refine ⟨g, hg, ?_⟩
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> dsimp at *
  all_goals
    first
    | exact absurd (hσ0.trans hσ1.symm) h01
    | exact absurd (hσ0.trans hσ2.symm) h02
    | exact absurd (hσ1.trans hσ2.symm) h12
    | (simp only [g, hpeq, hσ0, hσ1, hσ2, tak3x3Diag_def, tak3x3Knight_def, Finset.map_insert,
        Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, gridRot180_apply,
        gridReflY_apply, gridReflX_apply, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
        and_self, true_and, and_true]; decide)

/-- Every $3 \times 3$ permutation matrix `permGridFinset σ` is a penult of `takDigraph 3`. -/
theorem isPenult_takDigraph_permGridFinset_three (σ : Equiv.Perm (Fin 3)) :
    IsPenult (takDigraph 3) (permGridFinset σ) := by
  obtain ⟨g, hg, hdiag | hknight⟩ := exists_gridDihedral_map_permGridFinset_three σ
  · rw [← isPenult_takDigraph_map_of_mem_gridDihedralGroup hg, hdiag]
    exact isPenult_takDigraph_three_diag
  · rw [← isPenult_takDigraph_map_of_mem_gridDihedralGroup hg, hknight]
    exact isPenult_takDigraph_three_knight

private lemma exists_zero_fiber_three {S : Finset (Fin 3 × Fin 3)} (f : Fin 3 × Fin 3 → Fin 3)
    (hcard : S.card < 3) : ∃ i : Fin 3, (S.filter fun p ↦ f p = i).card = 0 := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (f := f) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  rw [Fin.sum_univ_three] at hfib; by_contra hall; push Not at hall
  have := Nat.one_le_iff_ne_zero.mpr (hall 0); have := Nat.one_le_iff_ne_zero.mpr (hall 1)
  have := Nat.one_le_iff_ne_zero.mpr (hall 2); omega

private lemma exists_permGridFinset_subset_of_row_col_le_one :
    ∀ (k : ℕ) {S : Finset (Fin 3 × Fin 3)}, S.card ≤ 3 → 3 - S.card = k →
      (∀ r : Fin 3, (S.filter fun p ↦ p.2 = r).card ≤ 1) →
      (∀ c : Fin 3, (S.filter fun p ↦ p.1 = c).card ≤ 1) →
      ∃ σ : Equiv.Perm (Fin 3), S ⊆ permGridFinset σ
  | 0, S, _, hdiff, hrow, hcol => by
    have hcard : S.card = 3 := by omega
    have hcol1 : ∀ c : Fin 3, ∃ r : Fin 3, (c, r) ∈ S := fun c ↦ by
      by_contra hne
      have h0 : (S.filter fun p ↦ p.1 = c).card = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun p hp ↦ by rintro rfl; exact hne ⟨p.2, hp⟩)
      have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (f := Prod.fst)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
      rw [Fin.sum_univ_three, hcard] at hfib
      have := hcol 0; have := hcol 1; have := hcol 2
      fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 <;>
        rw [h0] at hfib <;> omega
    choose σ hσ using hcol1
    have hinj : Function.Injective σ := fun c₁ c₂ heq ↦ (Prod.ext_iff.mp (Finset.card_le_one.mp
      (hrow (σ c₁)) (c₁, σ c₁) (Finset.mem_filter.mpr ⟨hσ c₁, rfl⟩)
      (c₂, σ c₁) (Finset.mem_filter.mpr ⟨heq ▸ hσ c₂, rfl⟩))).1
    refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), fun p hp ↦ ?_⟩
    have hp_eq := Finset.card_le_one.mp (hcol p.1)
      p (Finset.mem_filter.mpr ⟨hp, rfl⟩) (p.1, σ p.1) (Finset.mem_filter.mpr ⟨hσ p.1, rfl⟩)
    rw [permGridFinset_def, Finset.mem_map]; exact ⟨p.1, Finset.mem_univ _, hp_eq ▸ rfl⟩
  | k + 1, S, hle, hdiff, hrow, hcol => by
    obtain ⟨r, hr0⟩ := @exists_zero_fiber_three S Prod.snd (by omega)
    obtain ⟨c, hc0⟩ := @exists_zero_fiber_three S Prod.fst (by omega)
    have hcr : (c, r) ∉ S := fun hm ↦ by
      have hm' : (c, r) ∈ S.filter (fun p ↦ p.2 = r) := Finset.mem_filter.mpr ⟨hm, rfl⟩
      rw [Finset.card_eq_zero.mp hr0] at hm'; exact Finset.notMem_empty _ hm'
    have hupd : ∀ (f : Fin 3 × Fin 3 → Fin 3) (i : Fin 3),
        (S.filter fun p ↦ f p = i).card = 0 → (∀ j, (S.filter fun p ↦ f p = j).card ≤ 1) →
        f (c, r) = i → ∀ j, ((insert (c, r) S).filter fun p ↦ f p = j).card ≤ 1 := by
      intro f i hi hle' hf j; rw [Finset.filter_insert]
      by_cases heq : i = j
      · subst heq; simp only [hf, ↓reduceIte]; exact (Finset.card_insert_le _ _).trans (by rw [hi])
      · have hne : f (c, r) ≠ j := hf ▸ heq; simp only [hne, ↓reduceIte]; exact hle' j
    have hcard' : (insert (c, r) S).card = S.card + 1 := Finset.card_insert_of_notMem hcr
    obtain ⟨σ, hσ⟩ := exists_permGridFinset_subset_of_row_col_le_one k (by omega) (by omega)
      (hupd Prod.snd r hr0 hrow rfl) (hupd Prod.fst c hc0 hcol rfl)
    exact ⟨σ, Finset.Subset.trans (Finset.subset_insert _ _) hσ⟩

/-- Every penult of **Impartial Tak** on a $3 \times 3$ board is a permutation matrix
`permGridFinset σ`. -/
theorem exists_permGridFinset_eq_of_isPenult_tak_three {S : Finset (Fin 3 × Fin 3)}
    (hS : IsPenult (takDigraph 3) S) : ∃ σ : Equiv.Perm (Fin 3), S = permGridFinset σ := by
  obtain ⟨hrow, hcol⟩ := row_col_le_one_of_isPenult_tak_three hS
  have hle : S.card ≤ 3 := by calc
    S.card = ∑ r : Fin 3, (S.filter fun p ↦ p.2 = r).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _
    _ ≤ ∑ _ : Fin 3, 1 := Finset.sum_le_sum fun r _ ↦ hrow r
    _ = 3 := by simp
  obtain ⟨σ, hsub⟩ := exists_permGridFinset_subset_of_row_col_le_one (3 - S.card) hle rfl hrow hcol
  refine ⟨σ, ?_⟩; by_contra hne
  obtain ⟨p, hpP, hpS⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  obtain ⟨-, hstep⟩ := (isPenult_takDigraph_iff (by omega)).mp hS
  obtain ⟨q, -, hq_win⟩ := (hstep p hpS).2
  have hP := (isPenult_takDigraph_iff (by omega)).mp (isPenult_takDigraph_permGridFinset_three σ)
  by_cases hqP : q ∈ permGridFinset σ
  · exact hP.1 (hq_win.mono
      (Finset.insert_subset_iff.mpr ⟨hqP, Finset.insert_subset_iff.mpr ⟨hpP, hsub⟩⟩))
  · exact (hP.2 q hqP).1 (hq_win.mono
      (Finset.insert_subset_insert q (Finset.insert_subset_iff.mpr ⟨hpP, hsub⟩)))
/-- Every penult of **Impartial Tak** on a $3 \times 3$ board has cardinality `3`. -/
theorem card_eq_three_of_isPenult_tak_three {S : Finset (Fin 3 × Fin 3)}
    (hS : IsPenult (takDigraph 3) S) : S.card = 3 :=
  let ⟨σ, hσ⟩ := exists_permGridFinset_eq_of_isPenult_tak_three hS; hσ ▸ card_permGridFinset σ

/-- Complete $D_4$-classification of $3 \times 3$ Tak penults: every penult maps under
`gridDihedralGroup 3` to either `tak3x3Diag` or `tak3x3Knight`. -/
theorem exists_gridDihedral_map_isPenult_tak_three {S : Finset (Fin 3 × Fin 3)}
    (hS : IsPenult (takDigraph 3) S) :
    ∃ g ∈ gridDihedralGroup 3,
      S.map g.toEmbedding = tak3x3Diag ∨ S.map g.toEmbedding = tak3x3Knight :=
  let ⟨σ, hσ⟩ := exists_permGridFinset_eq_of_isPenult_tak_three hS
  hσ ▸ exists_gridDihedral_map_permGridFinset_three σ

/-- On a $3 \times 3$ board, the empty board is an N-position (first-player win) in
**Impartial Tak**. -/
theorem isNPosition_takDigraph_three_empty :
    (takDigraph 3).IsNPosition (wellFounded_flip_takDigraph 3) ∅ := by
  rw [isNPosition_congr_digraph (takDigraph_def 3)
    (hwfH := wellFounded_flip_positionalDigraph (IsTakWin 3))]
  refine isNPosition_empty_of_forall_isPenult_odd (isTakWin_univ (by omega))
    (not_isTakWin_empty 3) fun S hS ↦ ?_
  have hS' : IsPenult (takDigraph 3) S := by rwa [takDigraph_def]
  rw [card_eq_three_of_isPenult_tak_three hS']; exact ⟨1, rfl⟩
end ThreeByThree
section FourByFourAndFiveByFive

private def validWalk {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Fin n × Fin n → List (Fin n × Fin n) → Fin n × Fin n → Bool
  | u, [], v => decide (u ∈ S ∧ v ∈ S ∧ (rectGridGraph n n).Adj u v)
  | u, w :: rest, v => decide (u ∈ S ∧ (rectGridGraph n n).Adj u w) && validWalk S w rest v

private lemma exists_walk_of_validWalk {n : ℕ} {S : Finset (Fin n × Fin n)} :
    ∀ (l : List (Fin n × Fin n)) (u v : Fin n × Fin n), validWalk S u l v = true →
      ∃ w : (rectGridGraph n n).Walk u v, ∀ p ∈ w.support, p ∈ S
  | [], u, v, h => by
    simp only [validWalk, decide_eq_true_eq] at h; rcases h with ⟨hu, hv, hadj⟩
    exact ⟨.cons hadj .nil, fun p hp ↦ by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      exact hp.elim (· ▸ hu) (· ▸ hv)⟩
  | w :: rest, u, v, h => by
    simp only [validWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hu, hadj⟩, hrest⟩ := h; obtain ⟨p, hp⟩ := exists_walk_of_validWalk rest w v hrest
    exact ⟨.cons hadj p, fun z hz ↦ by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (· ▸ hu) (hp z)⟩

private lemma isPenult_step_of_fn {n : ℕ} {S : Finset (Fin n × Fin n)} {α : Type}
    (p : Fin n × Fin n) (tag : Fin n × Fin n → Fin n × Fin n → α)
    (cert : Fin n × Fin n →
      (Fin n × Fin n) × Bool × (Fin n × Fin n) × List (Fin n × Fin n) × (Fin n × Fin n))
    (hadj : ∀ u ∈ insert p S, ∀ v ∈ insert p S, (rectGridGraph n n).Adj u v → tag p u = tag p v)
    (hsep : ∀ u ∈ insert p S, ∀ v ∈ insert p S, tag p u = tag p v →
      ¬ (u.1.val = 0 ∧ v.1.val = n - 1) ∧ ¬ (u.2.val = 0 ∧ v.2.val = n - 1))
    (hq : (cert p).1 ∉ insert p S)
    (hbd : if (cert p).2.1 then (cert p).2.2.1.1.val = 0 ∧ (cert p).2.2.2.2.1.val = n - 1
      else (cert p).2.2.1.2.val = 0 ∧ (cert p).2.2.2.2.2.val = n - 1)
    (hw : validWalk (insert (cert p).1 (insert p S))
      (cert p).2.2.1 (cert p).2.2.2.1 (cert p).2.2.2.2 = true) :
    ¬ IsTakWin n (insert p S) ∧ ∃ q ∉ insert p S, IsTakWin n (insert q (insert p S)) := by
  refine ⟨not_isTakWin_of_componentTag (tag p) hadj hsep, (cert p).1, hq, ?_⟩
  obtain ⟨w, hsupp⟩ := exists_walk_of_validWalk (cert p).2.2.2.1 (cert p).2.2.1 (cert p).2.2.2.2 hw
  cases hb : (cert p).2.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbd
  · exact isTakWin_iff.mpr (.inr (isTakVertWin_of_walk_mem hbd.1 hbd.2 w hsupp))
  · exact isTakWin_iff.mpr (.inl (isTakHorizWin_of_walk_mem hbd.1 hbd.2 w hsupp))

/-- $4 \times 4$ Tak penult with $6$ tokens (`fig:4x4 example`, left). -/
def tak4x4Ex6 : Finset (Fin 4 × Fin 4) := {(0, 2), (0, 3), (2, 2), (2, 3), (1, 0), (3, 0)}

/-- Definitional unfolding of `tak4x4Ex6`. -/
lemma tak4x4Ex6_def : tak4x4Ex6 =
    ({(0, 2), (0, 3), (2, 2), (2, 3), (1, 0), (3, 0)} : Finset (Fin 4 × Fin 4)) := by rfl

/-- Cardinality of `tak4x4Ex6`. -/
theorem card_tak4x4Ex6 : tak4x4Ex6.card = 6 := by decide

private def tag4x4Ex6 (p c : Fin 4 × Fin 4) : Fin 4 :=
  let b : Fin 4 × Fin 4 → Fin 4 := fun z ↦
    if 2 ≤ z.2.1 then (if z.1.1 = 0 then 0 else 1) else (if z.1.1 = 1 then 2 else 3)
  if c ≠ p then if (p = (1, 2) ∨ p = (1, 3)) ∧ b c = 1 then 0
    else if p = (2, 0) ∧ b c = 3 then 2 else b c
  else if p = (0, 1) ∨ p = (1, 2) ∨ p = (1, 3) then 0
  else if p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 0) then 2 else if p = (3, 1) then 3 else 1

private def cert4x4Ex6 (p : Fin 4 × Fin 4) :
    (Fin 4 × Fin 4) × Bool × (Fin 4 × Fin 4) × List (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  if p = (0, 0) then ((0, 1), false, (0, 0), [(0, 1), (0, 2)], (0, 3))
  else if p = (0, 1) then ((0, 0), false, (0, 0), [(0, 1), (0, 2)], (0, 3))
  else if p = (1, 1) then ((2, 1), false, (1, 0), [(1, 1), (2, 1), (2, 2)], (2, 3))
  else if p = (3, 1) then ((2, 1), false, (3, 0), [(3, 1), (2, 1), (2, 2)], (2, 3))
  else if p = (2, 1) then ((2, 0), false, (2, 0), [(2, 1), (2, 2)], (2, 3))
  else if p = (2, 0) then ((0, 0), true, (0, 0), [(1, 0), (2, 0)], (3, 0))
  else if p = (1, 2) then ((3, 2), true, (0, 2), [(1, 2), (2, 2)], (3, 2))
  else if p = (3, 2) then ((1, 2), true, (0, 2), [(1, 2), (2, 2)], (3, 2))
  else if p = (1, 3) then ((3, 3), true, (0, 3), [(1, 3), (2, 3)], (3, 3))
  else ((1, 3), true, (0, 3), [(1, 3), (2, 3)], (3, 3))

/-- `tak4x4Ex6` is a penult of `takDigraph 4`. -/
theorem isPenult_takDigraph_four_ex6 : IsPenult (takDigraph 4) tak4x4Ex6 := by
  rw [isPenult_takDigraph_iff (by omega), tak4x4Ex6_def]
  refine ⟨not_isTakWin_of_componentTag (tag4x4Ex6 (3, 2)) (by decide) (by decide), ?_⟩
  rintro ⟨x, y⟩ hp; fin_cases x <;> fin_cases y <;> dsimp at *
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_self,
    or_true, true_or, not_true_eq_false] at hp
  all_goals
    exact isPenult_step_of_fn
      (S := ({(0, 2), (0, 3), (2, 2), (2, 3), (1, 0), (3, 0)} : Finset (Fin 4 × Fin 4)))
      _ tag4x4Ex6 cert4x4Ex6 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- $4 \times 4$ Tak penult with $7$ tokens (`fig:4x4 example`, middle). -/
def tak4x4Ex7 : Finset (Fin 4 × Fin 4) :=
  {(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1)}

/-- Definitional unfolding of `tak4x4Ex7`. -/
lemma tak4x4Ex7_def : tak4x4Ex7 =
    ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1)} : Finset (Fin 4 × Fin 4)) := by rfl

/-- Cardinality of `tak4x4Ex7`. -/
theorem card_tak4x4Ex7 : tak4x4Ex7.card = 7 := by decide

private def tag4x4Ex7 (p c : Fin 4 × Fin 4) : Fin 3 :=
  if (p = (0, 0) ∨ p = (3, 3)) ∧ c = p then 2
  else if p.1 ≤ p.2 then (if c.1 ≤ c.2 then 0 else 1) else (if c.1 < c.2 then 0 else 1)

private def cert4x4Ex7 (p : Fin 4 × Fin 4) :
    (Fin 4 × Fin 4) × Bool × (Fin 4 × Fin 4) × List (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  if p = (0, 1) then ((0, 0), false, (0, 0), [(0, 1), (0, 2)], (0, 3))
  else if p = (0, 0) then ((1, 0), true, (0, 0), [(1, 0), (2, 0)], (3, 0))
  else if p = (1, 0) then ((0, 0), true, (0, 0), [(1, 0), (2, 0)], (3, 0))
  else if p = (1, 1) then ((2, 1), true, (0, 2), [(1, 2), (1, 1), (2, 1), (2, 0)], (3, 0))
  else if p = (2, 2) then ((2, 1), true, (0, 2), [(1, 2), (2, 2), (2, 1), (2, 0)], (3, 0))
  else if p = (2, 1) then ((2, 2), true, (0, 2), [(1, 2), (2, 2), (2, 1), (2, 0)], (3, 0))
  else if p = (3, 2) then ((2, 2), true, (0, 2), [(1, 2), (2, 2)], (3, 2))
  else if p = (2, 3) then ((3, 3), true, (0, 3), [(1, 3), (2, 3)], (3, 3))
  else ((2, 3), true, (0, 3), [(1, 3), (2, 3)], (3, 3))

/-- `tak4x4Ex7` is a penult of `takDigraph 4`. -/
theorem isPenult_takDigraph_four_ex7 : IsPenult (takDigraph 4) tak4x4Ex7 := by
  rw [isPenult_takDigraph_iff (by omega), tak4x4Ex7_def]
  refine ⟨not_isTakWin_of_componentTag (tag4x4Ex7 (0, 0)) (by decide) (by decide), ?_⟩
  rintro ⟨x, y⟩ hp; fin_cases x <;> fin_cases y <;> dsimp at *
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    or_true, true_or, not_true_eq_false] at hp
  all_goals
    exact isPenult_step_of_fn
      (S := ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1)} : Finset (Fin 4 × Fin 4)))
      _ tag4x4Ex7 cert4x4Ex7 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- $4 \times 4$ Tak penult with $8$ tokens (`fig:4x4 example`, right). -/
def tak4x4Ex8 : Finset (Fin 4 × Fin 4) :=
  {(1, 1), (1, 2), (2, 1), (2, 2), (0, 0), (3, 3), (0, 3), (3, 0)}

/-- Definitional unfolding of `tak4x4Ex8`. -/
lemma tak4x4Ex8_def : tak4x4Ex8 =
    ({(1, 1), (1, 2), (2, 1), (2, 2), (0, 0), (3, 3), (0, 3), (3, 0)} :
      Finset (Fin 4 × Fin 4)) := by rfl

/-- Cardinality of `tak4x4Ex8`. -/
theorem card_tak4x4Ex8 : tak4x4Ex8.card = 8 := by decide

private def tag4x4Ex8 (p c : Fin 4 × Fin 4) : Fin 5 :=
  if c = p ∨ (rectGridGraph 4 4).Adj c p then 0 else if c = (0, 0) then 1
  else if c = (0, 3) then 2 else if c = (3, 0) then 3 else if c = (3, 3) then 4 else 0

private def cert4x4Ex8 (p : Fin 4 × Fin 4) :
    (Fin 4 × Fin 4) × Bool × (Fin 4 × Fin 4) × List (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  if p.1.1 = 0 ∨ p.1.1 = 3 then
    ((p.1.rev, p.2), true, (0, p.2), [(1, p.2), (2, p.2)], (3, p.2))
  else ((p.1, p.2.rev), false, (p.1, 0), [(p.1, 1), (p.1, 2)], (p.1, 3))

/-- `tak4x4Ex8` is a penult of `takDigraph 4`. -/
theorem isPenult_takDigraph_four_ex8 : IsPenult (takDigraph 4) tak4x4Ex8 := by
  rw [isPenult_takDigraph_iff (by omega), tak4x4Ex8_def]
  refine ⟨not_isTakWin_of_componentTag (tag4x4Ex8 (0, 1)) (by decide) (by decide), ?_⟩
  rintro ⟨x, y⟩ hp; fin_cases x <;> fin_cases y <;> dsimp at *
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_self,
    or_true, true_or, not_true_eq_false] at hp
  all_goals
    exact isPenult_step_of_fn
      (S := ({(1, 1), (1, 2), (2, 1), (2, 2), (0, 0), (3, 3), (0, 3), (3, 0)} :
        Finset (Fin 4 × Fin 4)))
      _ tag4x4Ex8 cert4x4Ex8 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unique minimal $5 \times 5$ Tak penult with $10$ tokens (`fig:min 5x5 penult`). -/
def tak5x5Min10 : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (2, 0), (4, 0), (3, 2), (3, 3), (3, 4), (0, 4), (1, 3), (1, 4)}

/-- Definitional unfolding of `tak5x5Min10`. -/
lemma tak5x5Min10_def : tak5x5Min10 =
    ({(0, 0), (0, 1), (2, 0), (4, 0), (3, 2), (3, 3), (3, 4), (0, 4), (1, 3), (1, 4)} :
      Finset (Fin 5 × Fin 5)) := by rfl

/-- Cardinality of `tak5x5Min10`. -/
theorem card_tak5x5Min10 : tak5x5Min10.card = 10 := by decide

private def tag5x5Min10 (p c : Fin 5 × Fin 5) : Fin 5 :=
  let b : Fin 5 × Fin 5 → Fin 5 := fun z ↦
    if 3 ≤ z.2.1 ∧ z.1.1 ≤ 1 then 0 else if z.1.1 = 3 then 1
    else if z.1.1 = 0 then 2 else if z.1.1 = 2 then 3 else 4
  if c ≠ p then if p = (1, 0) ∧ b c = 3 then 2 else if (p = (2, 3) ∨ p = (2, 4)) ∧ b c = 1 then 0
    else if p = (3, 0) ∧ b c = 4 then 3 else b c
  else if p = (0, 2) ∨ p = (1, 1) ∨ p = (1, 0) then 2
  else if p = (0, 3) ∨ p = (1, 2) ∨ p = (2, 3) ∨ p = (2, 4) then 0
  else if p = (2, 1) ∨ p = (3, 0) then 3 else if p = (4, 1) then 4 else 1

private def cert5x5Min10 (p : Fin 5 × Fin 5) :
    (Fin 5 × Fin 5) × Bool × (Fin 5 × Fin 5) × List (Fin 5 × Fin 5) × (Fin 5 × Fin 5) :=
  if p = (0, 2) then ((0, 3), false, (0, 0), [(0, 1), (0, 2), (0, 3)], (0, 4))
  else if p = (0, 3) then ((0, 2), false, (0, 0), [(0, 1), (0, 2), (0, 3)], (0, 4))
  else if p = (1, 0) then ((3, 0), true, (0, 0), [(1, 0), (2, 0), (3, 0)], (4, 0))
  else if p = (3, 0) then ((1, 0), true, (0, 0), [(1, 0), (2, 0), (3, 0)], (4, 0))
  else if p = (1, 1) then ((1, 2), false, (0, 0), [(0, 1), (1, 1), (1, 2), (1, 3)], (1, 4))
  else if p = (1, 2) then ((1, 1), false, (0, 0), [(0, 1), (1, 1), (1, 2), (1, 3)], (1, 4))
  else if p = (2, 1) then ((2, 2), false, (2, 0), [(2, 1), (2, 2), (3, 2), (3, 3)], (3, 4))
  else if p = (2, 2) then ((2, 1), false, (2, 0), [(2, 1), (2, 2), (3, 2), (3, 3)], (3, 4))
  else if p = (2, 3) then ((4, 4), true, (0, 4), [(1, 4), (1, 3), (2, 3), (3, 3), (3, 4)], (4, 4))
  else if p = (2, 4) then ((4, 4), true, (0, 4), [(1, 4), (2, 4), (3, 4)], (4, 4))
  else if p = (4, 4) then ((2, 4), true, (0, 4), [(1, 4), (2, 4), (3, 4)], (4, 4))
  else if p = (3, 1) then ((3, 0), false, (2, 0), [(3, 0), (3, 1), (3, 2), (3, 3)], (3, 4))
  else if p = (4, 1) then ((4, 2), false, (4, 0), [(4, 1), (4, 2), (3, 2), (3, 3)], (3, 4))
  else if p = (4, 2) then ((4, 1), false, (4, 0), [(4, 1), (4, 2), (3, 2), (3, 3)], (3, 4))
  else ((2, 3), true, (0, 4), [(1, 4), (1, 3), (2, 3), (3, 3)], (4, 3))

/-- `tak5x5Min10` is a penult of `takDigraph 5`. -/
theorem isPenult_takDigraph_five_min10 : IsPenult (takDigraph 5) tak5x5Min10 := by
  rw [isPenult_takDigraph_iff (by omega), tak5x5Min10_def]
  refine ⟨not_isTakWin_of_componentTag (tag5x5Min10 (0, 2)) (by decide) (by decide), ?_⟩
  rintro ⟨x, y⟩ hp; fin_cases x <;> fin_cases y <;> dsimp at *
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_self,
    or_true, true_or, not_true_eq_false] at hp
  all_goals
    exact isPenult_step_of_fn
      (S := ({(0, 0), (0, 1), (2, 0), (4, 0), (3, 2), (3, 3), (3, 4), (0, 4), (1, 3), (1, 4)} :
        Finset (Fin 5 × Fin 5)))
      _ tag5x5Min10 cert5x5Min10 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Upper bound `takMinPenult 5 ≤ 10` on the minimal $5 \times 5$ Tak penult size. -/
theorem takMinPenult_five_le : takMinPenult 5 ≤ 10 :=
  card_tak5x5Min10 ▸ takMinPenult_le_of_isPenult isPenult_takDigraph_five_min10
end FourByFourAndFiveByFive
end Papers.arxiv_2408_01837

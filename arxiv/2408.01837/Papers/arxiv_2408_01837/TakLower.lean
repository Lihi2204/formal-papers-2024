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
# Lower Bound on Impartial Tak Penult Sizes

Formalizes Section 3 (`fig:cross diagram`, lines 585–661) of Alexeev–Ellis–Richter–Thanatipanonda
(`arXiv:2408.01837v1`): `not_isUlt_of_interior_comp_avoiding_edges`,
`nonempty_takPenultSizes_of_two_le`, `le_card_add_two_of_isPenult_tak`; `crossCells`,
`cross_nonempty_of_isPenult`; `thickCrossCells`, `three_le_thickCross_card_of_isPenult`;
`weightedCrossWeight`, `weightedCrossSum`, `seven_le_weightedCrossSum_of_isPenult`,
`sum_weightedCrossSum_le`; `seven_mul_sq_le_26_mul_card`, `isPenult_tak_card_lower_bound_sub_four`,
`isPenult_tak_card_lower_bound`, `takMinPenult_lower_bound_sub_four`, and
`takMinPenult_lower_bound`.

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`): Section 3, lines 585–661
  (`fig:cross diagram`). Both the sharper $(n - 4)^2$ bound proved in line 660
  (`takMinPenult_lower_bound_sub_four`, summing over valid $5 \times 5$ offsets
  $0 \le r, c \le n - 5$) and the stated $(n - 8)^2$ proposition (`takMinPenult_lower_bound`,
  using `le_card_add_two_of_isPenult_tak` at $n = 5$) are formalized.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837

open Combinatorics.Grid

section InteriorCriterionAndSpan

private lemma walk_mem_q_of_mem_bad {n : ℕ} {S Bad : Finset (Fin n × Fin n)} {p q : Fin n × Fin n}
    (hstep : ∀ y ∈ Bad, ∀ z ∈ insert q (insert p S), (rectGridGraph n n).Adj y z →
      z ∉ Bad → z = q) {a b : Fin n × Fin n} (w : (rectGridGraph n n).Walk a b)
    (hw : ∀ x ∈ w.support, x ∈ insert q (insert p S)) (ha : a ∈ Bad) (hb : b ∉ Bad) :
    q ∈ w.support := by
  induction w with
  | nil => exact absurd ha hb
  | @cons a y b hay rest ih =>
    by_cases hy : y ∈ Bad
    · exact List.mem_cons_of_mem a (ih (fun x hx ↦ hw x (List.mem_cons_of_mem a hx)) hy hb)
    · exact (hstep a ha y (hw y (List.mem_cons_of_mem a rest.start_mem_support)) hay hy) ▸
        List.mem_cons_of_mem a rest.start_mem_support

private lemma walk_avoid_bad_of_isPath {n : ℕ} {S Bad : Finset (Fin n × Fin n)}
    {p q : Fin n × Fin n} (hstep : ∀ y ∈ Bad, ∀ z ∈ insert q (insert p S),
      (rectGridGraph n n).Adj y z → z ∉ Bad → z = q) {u v : Fin n × Fin n}
    (w : (rectGridGraph n n).Walk u v) (hpath : w.IsPath)
    (hw : ∀ x ∈ w.support, x ∈ insert q (insert p S)) (hu : u ∉ Bad) (hv : v ∉ Bad) :
    ∀ x ∈ w.support, x ∉ Bad := by
  induction w with
  | nil => intro x hx; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | @cons u y v huy rest ih =>
    have hrest : ∀ x ∈ rest.support, x ∈ insert q (insert p S) :=
      fun x hx ↦ hw x (List.mem_cons_of_mem u hx)
    intro x hx; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_rest
    · exact hu
    · by_cases hy : y ∈ Bad
      · exact absurd ((hstep y hy u (hw u (.head _)) huy.symm hu) ▸
          walk_mem_q_of_mem_bad hstep rest hrest hy hv) (List.nodup_cons.mp hpath.support_nodup).1
      · exact ih hpath.of_cons hrest hy hv x hx_rest

/-- If `C` is a strictly interior grid region containing `p`, no cell of `C ∩ insert p S` is
grid-adjacent to `(insert p S) \ C`, and every single move from `S` fails to win **Impartial Tak**,
then `insert p S` is not an ult of `takDigraph n`. -/
theorem not_isUlt_of_interior_comp_avoiding_edges {n : ℕ} {S C : Finset (Fin n × Fin n)}
    {p : Fin n × Fin n} (hpC : p ∈ C) (himm : ∀ q ∉ S, ¬ IsTakWin n (insert q S))
    (hC_int : ∀ z ∈ C, 1 ≤ z.1.1 ∧ z.1.1 + 1 < n ∧ 1 ≤ z.2.1 ∧ z.2.1 + 1 < n)
    (hC_iso : ∀ u ∈ C, u ∈ insert p S → ∀ v ∈ insert p S, v ∉ C →
      ¬ (rectGridGraph n n).Adj u v) : ¬ IsUlt (takDigraph n) (insert p S) := by
  have h1n : 1 ≤ n := by have := hC_int p hpC; omega
  intro hult; rw [takDigraph_def, isUlt_positionalDigraph_iff_of_univ (isTakWin_univ h1n)] at hult
  obtain ⟨-, q, hq_ins, hwin⟩ := hult
  have hqS : q ∉ S := fun hq ↦ hq_ins (Finset.mem_insert_of_mem hq)
  let Bad : Finset (Fin n × Fin n) := (C ∩ insert p S).erase q
  have hBad : ∀ y, y ∈ Bad ↔ y ∈ C ∧ y ∈ insert p S ∧ y ≠ q := fun y ↦ by
    simp only [Bad, Finset.mem_erase, Finset.mem_inter, ne_eq]; tauto
  have hstep : ∀ y ∈ Bad, ∀ z ∈ insert q (insert p S), (rectGridGraph n n).Adj y z →
      z ∉ Bad → z = q := fun y hy z hz hadj hz_not ↦ by
    rw [hBad] at hy; rcases Finset.mem_insert.mp hz with rfl | hz_ps
    · rfl
    · by_contra hzq; exact hz_not ((hBad z).mpr
        ⟨by by_contra h; exact hC_iso y hy.1 hy.2.1 z hz_ps h hadj, hz_ps, hzq⟩)
  have hclean : ∀ {u v : Fin n × Fin n}, u ∉ C → v ∉ C → ∀ (w : (rectGridGraph n n).Walk u v),
      w.IsPath → (∀ x ∈ w.support, x ∈ insert q (insert p S)) →
      ∀ x ∈ w.support, x ∈ insert q S := fun {u v} huC hvC w hpath hw x hx ↦ by
    have hxBad := walk_avoid_bad_of_isPath hstep w hpath hw
      (fun hu ↦ huC ((hBad u).mp hu).1) (fun hv ↦ hvC ((hBad v).mp hv).1) x hx
    rcases Finset.mem_insert.mp (hw x hx) with rfl | hxps
    · exact Finset.mem_insert_self _ _
    · by_cases hxq : x = q
      · exact hxq ▸ Finset.mem_insert_self _ _
      · exact (Finset.mem_insert.mp hxps).elim
          (fun h ↦ absurd (h ▸ hpC) (fun hC ↦ hxBad ((hBad x).mpr ⟨hC, hxps, hxq⟩)))
          Finset.mem_insert_of_mem
  have hbdry : ∀ z, (z.1.1 = 0 ∨ z.1.1 = n - 1 ∨ z.2.1 = 0 ∨ z.2.1 = n - 1) → z ∉ C :=
    fun z hz hC ↦ by have := hC_int z hC; omega
  apply himm q hqS; rw [isTakWin_iff] at hwin ⊢; rcases hwin with hH | hV
  · obtain ⟨u, v, hu0, hvn, w, hpath, hw⟩ := isTakHorizWin_iff_exists_isPath.mp hH
    exact .inl (isTakHorizWin_of_walk_mem hu0 hvn w
      (hclean (hbdry u (.inl hu0)) (hbdry v (.inr (.inl hvn))) w hpath hw))
  · obtain ⟨u, v, hu0, hvn, w, hpath, hw⟩ := isTakVertWin_iff_exists_isPath.mp hV
    exact .inr (isTakVertWin_of_walk_mem hu0 hvn w
      (hclean (hbdry u (.inr (.inr (.inl hu0)))) (hbdry v (.inr (.inr (.inr hvn)))) w hpath hw))

private lemma not_isPenult_of_interior_comp_avoiding_edges {n : ℕ}
    {S C : Finset (Fin n × Fin n)} {p : Fin n × Fin n} (hp : p ∉ S) (hpC : p ∈ C)
    (hC_int : ∀ z ∈ C, 1 ≤ z.1.1 ∧ z.1.1 + 1 < n ∧ 1 ≤ z.2.1 ∧ z.2.1 + 1 < n)
    (hC_iso : ∀ u ∈ C, u ∈ insert p S → ∀ v ∈ insert p S, v ∉ C →
      ¬ (rectGridGraph n n).Adj u v) : ¬ IsPenult (takDigraph n) S := fun hS ↦ by
  have hS_pen := (isPenult_takDigraph_iff (by have := hC_int p hpC; omega)).mp hS
  exact not_isUlt_of_interior_comp_avoiding_edges hpC (fun q hq ↦ (hS_pen.2 q hq).1)
    hC_int hC_iso ((isPenult_iff.mp hS).2 _ (takDigraph_adj_iff.mpr ⟨hS_pen.1, p, hp, rfl⟩))

/-- For every `2 ≤ n`, the set of Tak penult sizes `takPenultSizes n` is nonempty. -/
theorem nonempty_takPenultSizes_of_two_le {n : ℕ} (hn : 2 ≤ n) : (takPenultSizes n).Nonempty := by
  have h1n : 1 ≤ n := by omega
  by_cases hP : (takDigraph n).IsPPosition (wellFounded_flip_takDigraph n) ∅
  · obtain ⟨S, -, hS⟩ := exists_twoStep_isPenult_of_isPPosition hP
      ((isSink_takDigraph_iff h1n).not.mpr (not_isTakWin_empty n))
    exact ⟨S.card, mem_takPenultSizes_iff.mpr ⟨S, hS, rfl⟩⟩
  · obtain ⟨T, hTadj, hTP⟩ :=
      Digraph.isNPosition_iff.mp (Digraph.isNPosition_iff_not_isPPosition.mpr hP)
    obtain ⟨-, p, -, rfl⟩ := takDigraph_adj_iff.mp hTadj
    have hnsT : ¬ (takDigraph n).IsSink (insert p ∅) := by
      rw [isSink_takDigraph_iff h1n, show insert p (∅ : Finset (Fin n × Fin n)) = {p} by simp]
      exact not_isTakWin_singleton_of_two_le hn p
    obtain ⟨S, -, hS⟩ := exists_twoStep_isPenult_of_isPPosition hTP hnsT
    exact ⟨S.card, mem_takPenultSizes_iff.mpr ⟨S, hS, rfl⟩⟩

private lemma exists_coord_eq_of_walk {n : ℕ} (f : Fin n × Fin n → ℕ)
    (hstep : ∀ a b, (rectGridGraph n n).Adj a b → f b ≤ f a + 1) {u v : Fin n × Fin n}
    (w : (rectGridGraph n n).Walk u v) (k : ℕ) (huk : f u ≤ k) (hkv : k ≤ f v) :
    ∃ z ∈ w.support, f z = k := by
  induction w with
  | nil => exact ⟨_, .head _, by omega⟩
  | @cons a y v hay rest ih =>
    by_cases hak : f a = k
    · exact ⟨a, .head _, hak⟩
    · have := hstep a y hay; obtain ⟨z, hz, hzk⟩ := ih (by omega) hkv
      exact ⟨z, List.mem_cons_of_mem a hz, hzk⟩

/-- Every penult `S` of **Impartial Tak** on an $n \times n$ board (`1 ≤ n`) satisfies
`n ≤ S.card + 2`, since some two additional tokens complete a winning road of span `n`. -/
theorem le_card_add_two_of_isPenult_tak {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : IsPenult (takDigraph n) S) : n ≤ S.card + 2 := by
  obtain ⟨hnotW, hall⟩ := (isPenult_takDigraph_iff hn).mp hS
  have hp_ex : ∃ p : Fin n × Fin n, p ∉ S := by
    by_contra h; push Not at h; exact hnotW ((Finset.eq_univ_iff_forall.mpr h) ▸ isTakWin_univ hn)
  obtain ⟨p, hp⟩ := hp_ex; obtain ⟨-, q, -, hwin⟩ := hall p hp; let T := insert q (insert p S)
  have hT_card : T.card ≤ S.card + 2 :=
    (Finset.card_insert_le q _).trans (Nat.add_le_add_right (Finset.card_insert_le p S) 1)
  have hspan : ∀ (f : Fin n × Fin n → Fin n),
      (∀ a b, (rectGridGraph n n).Adj a b → (f b).1 ≤ (f a).1 + 1) →
      ∀ u v, (f u).1 = 0 → (f v).1 = n - 1 → ∀ w : (rectGridGraph n n).Walk u v,
      (∀ z ∈ w.support, z ∈ T) → n ≤ T.card := fun f hf u v hu0 hvn w hw ↦ by
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ T.image f := fun x _ ↦ by
      obtain ⟨z, hz, hzx⟩ := exists_coord_eq_of_walk (fun z ↦ (f z).1) hf w x.1
        (hu0 ▸ Nat.zero_le _) (hvn ▸ Nat.le_pred_of_lt x.isLt)
      exact Finset.mem_image.mpr ⟨z, hw z hz, Fin.ext hzx⟩
    exact (Finset.card_fin n ▸ Finset.card_le_card hsub).trans Finset.card_image_le
  have hn_T : n ≤ T.card := by
    rw [isTakWin_iff] at hwin; rcases hwin with hH | hV
    · obtain ⟨u, v, hu0, hvn, w, hw⟩ := isTakHorizWin_iff_exists_walk.mp hH
      exact hspan Prod.fst (fun a b h ↦ by rw [rectGridGraph_adj, rectGridDist_def] at h; omega)
        u v hu0 hvn w hw
    · obtain ⟨u, v, hu0, hvn, w, hw⟩ := isTakVertWin_iff_exists_walk.mp hV
      exact hspan Prod.snd (fun a b h ↦ by rw [rectGridGraph_adj, rectGridDist_def] at h; omega)
        u v hu0 hvn w hw
  omega

end InteriorCriterionAndSpan

section Cross

/-- The $5$-cell **Cross** (`fig:cross diagram` (a)) centered at `(cx, cy)` on `Fin n × Fin n`. -/
def crossCells (n cx cy : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ ((p.1 : ℤ) - cx).natAbs + ((p.2 : ℤ) - cy).natAbs ≤ 1

/-- Definitional unfolding of `crossCells`. -/
lemma crossCells_def (n cx cy : ℕ) : crossCells n cx cy =
    Finset.univ.filter fun p ↦ ((p.1 : ℤ) - cx).natAbs + ((p.2 : ℤ) - cy).natAbs ≤ 1 := by rfl

/-- Membership characterization for `crossCells`. -/
@[simp, grind =] theorem mem_crossCells_iff {n cx cy : ℕ} {p : Fin n × Fin n} :
    p ∈ crossCells n cx cy ↔ ((p.1 : ℤ) - cx).natAbs + ((p.2 : ℤ) - cy).natAbs ≤ 1 := by
  simp only [crossCells_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The Cross Lemma (`fig:cross diagram` (a))**: every interior $5$-cell Cross (`1 ≤ cx`,
`cx + 1 < n`, `1 ≤ cy`, `cy + 1 < n`) contains at least one token of any Tak penult `S`. -/
theorem cross_nonempty_of_isPenult {n cx cy : ℕ} (hcx1 : 1 ≤ cx) (hcx2 : cx + 1 < n)
    (hcy1 : 1 ≤ cy) (hcy2 : cy + 1 < n) {S : Finset (Fin n × Fin n)}
    (hS : IsPenult (takDigraph n) S) : (S ∩ crossCells n cx cy).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  let p : Fin n × Fin n := (⟨cx, by omega⟩, ⟨cy, by omega⟩)
  have hp1 : p.1.1 = cx := rfl; have hp2 : p.2.1 = cy := rfl
  have hpS : p ∉ S := fun hp ↦ Finset.notMem_empty p (hemp ▸ Finset.mem_inter.mpr
    ⟨hp, by rw [mem_crossCells_iff, hp1, hp2]; omega⟩)
  exact not_isPenult_of_interior_comp_avoiding_edges hpS (Finset.mem_singleton_self p)
    (fun z hz ↦ by rw [Finset.mem_singleton.mp hz, hp1, hp2]; exact ⟨hcx1, hcx2, hcy1, hcy2⟩)
    (fun u hu _ v hv hvC hadj ↦ by
      rw [Finset.mem_singleton.mp hu] at hadj
      have hvS := (Finset.mem_insert.mp hv).resolve_left fun h ↦
        hvC (h ▸ Finset.mem_singleton_self p)
      rw [rectGridGraph_adj, rectGridDist_def, hp1, hp2] at hadj
      exact Finset.notMem_empty v
        (hemp ▸ Finset.mem_inter.mpr ⟨hvS, (mem_crossCells_iff).mpr (by omega)⟩)) hS

end Cross

section ThickCross

private def shiftGridEmb {n : ℕ} (k r c : ℕ) (hr : r + k ≤ n) (hc : c + k ≤ n) :
    Fin k × Fin k ↪ Fin n × Fin n where
  toFun p := (⟨r + p.1.1, by omega⟩, ⟨c + p.2.1, by omega⟩)
  inj' a b h := by
    have h1 := congrArg (fun x : Fin n × Fin n ↦ x.1.1) h
    have h2 := congrArg (fun x : Fin n × Fin n ↦ x.2.1) h
    dsimp only at h1 h2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The $12$-cell **Thick Cross** (`fig:cross diagram` (b)) on the $4 \times 4$ subgrid
`[r, r + 3] × [c, c + 3]` inside `Fin n × Fin n`, omitting the four corner squares. -/
def thickCrossCells (n r c : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ r ≤ p.1.1 ∧ p.1.1 ≤ r + 3 ∧ c ≤ p.2.1 ∧ p.2.1 ≤ c + 3 ∧
    ¬ ((p.1.1 = r ∨ p.1.1 = r + 3) ∧ (p.2.1 = c ∨ p.2.1 = c + 3))

/-- Definitional unfolding of `thickCrossCells`. -/
lemma thickCrossCells_def (n r c : ℕ) : thickCrossCells n r c =
    Finset.univ.filter fun p ↦ r ≤ p.1.1 ∧ p.1.1 ≤ r + 3 ∧ c ≤ p.2.1 ∧ p.2.1 ≤ c + 3 ∧
      ¬ ((p.1.1 = r ∨ p.1.1 = r + 3) ∧ (p.2.1 = c ∨ p.2.1 = c + 3)) := by rfl

/-- Membership characterization for `thickCrossCells`. -/
@[simp, grind =] theorem mem_thickCrossCells_iff {n r c : ℕ} {p : Fin n × Fin n} :
    p ∈ thickCrossCells n r c ↔ r ≤ p.1.1 ∧ p.1.1 ≤ r + 3 ∧ c ≤ p.2.1 ∧ p.2.1 ≤ c + 3 ∧
      ¬ ((p.1.1 = r ∨ p.1.1 = r + 3) ∧ (p.2.1 = c ∨ p.2.1 = c + 3)) := by
  simp only [thickCrossCells_def, Finset.mem_filter, Finset.mem_univ, true_and]

private def thickCrossMid {n : ℕ} (r c : ℕ) (hr : r + 3 < n) (hc : c + 3 < n) :
    Finset (Fin n × Fin n) := Finset.univ.map (shiftGridEmb 2 (r + 1) (c + 1) (by omega) (by omega))

private lemma mem_thickCrossMid_iff {n r c : ℕ} (hr : r + 3 < n) (hc : c + 3 < n)
    {p : Fin n × Fin n} : p ∈ thickCrossMid r c hr hc ↔
      r + 1 ≤ p.1.1 ∧ p.1.1 ≤ r + 2 ∧ c + 1 ≤ p.2.1 ∧ p.2.1 ≤ c + 2 := by
  simp only [thickCrossMid, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun hp ↦ ⟨(⟨p.1.1 - (r + 1), by omega⟩, ⟨p.2.1 - (c + 1), by omega⟩),
    Prod.ext (Fin.ext (by change r + 1 + (p.1.1 - (r + 1)) = p.1.1; omega))
      (Fin.ext (by change c + 1 + (p.2.1 - (c + 1)) = p.2.1; omega))⟩⟩
  have h1 := congrArg (fun x : Fin n × Fin n ↦ x.1.1) hd
  have h2 := congrArg (fun x : Fin n × Fin n ↦ x.2.1) hd
  change r + 1 + d.1.1 = p.1.1 at h1; change c + 1 + d.2.1 = p.2.1 at h2; omega

private def thickBoundaryOwner {n : ℕ} (r c : ℕ) (hr : r + 3 < n) (hc : c + 3 < n)
    (b : Fin n × Fin n) : Fin n × Fin n :=
  (⟨if b.1.1 = r then r + 1 else if b.1.1 = r + 3 then r + 2 else b.1.1,
      by have := b.1.isLt; split_ifs <;> omega⟩,
   ⟨if b.2.1 = c then c + 1 else if b.2.1 = c + 3 then c + 2 else b.2.1,
      by have := b.2.isLt; split_ifs <;> omega⟩)

private lemma adj_thickBoundaryOwner_of_adj {n r c : ℕ} (hr : r + 3 < n) (hc : c + 3 < n)
    {b m : Fin n × Fin n} (hb : b ∈ thickCrossCells n r c) (hbM : b ∉ thickCrossMid r c hr hc)
    (hm : m ∈ thickCrossMid r c hr hc) (hadj : (rectGridGraph n n).Adj m b) :
    m = thickBoundaryOwner r c hr hc b := by
  rw [mem_thickCrossCells_iff] at hb; rw [mem_thickCrossMid_iff] at hbM hm
  rw [rectGridGraph_adj, rectGridDist_def] at hadj
  ext <;> dsimp only [thickBoundaryOwner] <;> split_ifs <;> omega

private lemma mem_cross_iff_eq_thickBoundaryOwner {n r c : ℕ} (hr : r + 3 < n) (hc : c + 3 < n)
    {b m : Fin n × Fin n} (hb : b ∈ thickCrossCells n r c) (hbM : b ∉ thickCrossMid r c hr hc)
    (hm : m ∈ thickCrossMid r c hr hc) :
    b ∈ crossCells n m.1.1 m.2.1 ↔ m = thickBoundaryOwner r c hr hc b := by
  rw [mem_crossCells_iff]
  refine ⟨fun hcr ↦ adj_thickBoundaryOwner_of_adj hr hc hb hbM hm (by
    rw [rectGridGraph_adj, rectGridDist_def]
    have : m.1.1 ≠ b.1.1 ∨ m.2.1 ≠ b.2.1 := by
      by_contra h; push Not at h; exact hbM (Prod.ext (Fin.ext h.1) (Fin.ext h.2) ▸ hm)
    omega), fun h ↦ ?_⟩
  subst h; rw [mem_thickCrossCells_iff] at hb; rw [mem_thickCrossMid_iff] at hbM
  dsimp only [thickBoundaryOwner]; split_ifs <;> omega

/-- **The Thick Cross Lemma (`fig:cross diagram` (b))**: every $4 \times 4$ Thick Cross
(`r + 3 < n`, `c + 3 < n`) contains at least three tokens of any Tak penult `S`. -/
theorem three_le_thickCross_card_of_isPenult {n r c : ℕ} (hr : r + 3 < n) (hc : c + 3 < n)
    {S : Finset (Fin n × Fin n)} (hS : IsPenult (takDigraph n) S) :
    3 ≤ (S ∩ thickCrossCells n r c).card := by
  by_contra hlt; have hle : (S ∩ thickCrossCells n r c).card ≤ 2 := by omega
  let M := thickCrossMid r c hr hc; let B := thickCrossCells n r c \ M
  have hM_sub : M ⊆ thickCrossCells n r c := fun x hx ↦ by
    rw [mem_thickCrossMid_iff] at hx; rw [mem_thickCrossCells_iff]; omega
  have hpart : S ∩ thickCrossCells n r c = (S ∩ M) ∪ (S ∩ B) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    have : x ∈ B ↔ x ∈ thickCrossCells n r c ∧ x ∉ M := Finset.mem_sdiff
    have := @hM_sub x; tauto
  have hle_sum : (S ∩ M).card + (S ∩ B).card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxM hxB ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxB).2).2 (Finset.mem_inter.mp hxM).2), ← hpart]
    exact hle
  have hM_card : M.card = 4 := by
    change (Finset.univ.map _).card = 4; rw [Finset.card_map, Finset.card_univ]; decide
  have hM_int : ∀ z ∈ M, 1 ≤ z.1.1 ∧ z.1.1 + 1 < n ∧ 1 ≤ z.2.1 ∧ z.2.1 + 1 < n := fun z hz ↦ by
    rw [mem_thickCrossMid_iff] at hz; omega
  have hM_nbh : ∀ u ∈ M, ∀ v, (rectGridGraph n n).Adj u v → v ∉ M → v ∈ B := fun u hu v h hvM ↦ by
    rw [mem_thickCrossMid_iff] at hu hvM; rw [rectGridGraph_adj, rectGridDist_def] at h
    exact Finset.mem_sdiff.mpr ⟨(mem_thickCrossCells_iff).mpr (by omega),
      (mem_thickCrossMid_iff hr hc).not.mpr hvM⟩
  by_cases hM0 : (S ∩ M).card = 0
  · have hSM_em := Finset.card_eq_zero.mp hM0
    have := Finset.card_image_le (s := S ∩ B) (f := thickBoundaryOwner r c hr hc)
    obtain ⟨m, hmM, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega : ((S ∩ B).image (thickBoundaryOwner r c hr hc)).card < M.card)
    have hm_int := hM_int m hmM
    obtain ⟨w, hw⟩ := cross_nonempty_of_isPenult hm_int.1 hm_int.2.1 hm_int.2.2.1 hm_int.2.2.2 hS
    obtain ⟨hwS, hwCr⟩ := Finset.mem_inter.mp hw
    have hwM : w ∉ M := fun h ↦ Finset.notMem_empty w (hSM_em ▸ Finset.mem_inter.mpr ⟨hwS, h⟩)
    have hwTC : w ∈ thickCrossCells n r c := by
      rw [mem_crossCells_iff] at hwCr; rw [mem_thickCrossMid_iff] at hmM
      rw [mem_thickCrossCells_iff]; omega
    exact hm_not (Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr
      ⟨hwS, Finset.mem_sdiff.mpr ⟨hwTC, hwM⟩⟩,
      ((mem_cross_iff_eq_thickBoundaryOwner hr hc hwTC hwM hmM).mp hwCr).symm⟩)
  · by_cases hB0 : (S ∩ B).card = 0
    · have hSB_em := Finset.card_eq_zero.mp hB0
      obtain ⟨p, hpM, hpSM⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (by omega : (S ∩ M).card < M.card)
      exact not_isPenult_of_interior_comp_avoiding_edges
        (fun h ↦ hpSM (Finset.mem_inter.mpr ⟨h, hpM⟩)) hpM hM_int
        (fun u hu _ v hv hvM hadj ↦ Finset.notMem_empty v (hSB_em ▸ Finset.mem_inter.mpr
          ⟨(Finset.mem_insert.mp hv).resolve_left fun hvp ↦ hvM (hvp ▸ hpM),
            hM_nbh u hu v hadj hvM⟩)) hS
    · obtain ⟨m₀, hm₀_eq⟩ := Finset.card_eq_one.mp (by omega : (S ∩ M).card = 1)
      obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp (by omega : (S ∩ B).card = 1)
      have hm₀M := (Finset.mem_inter.mp (hm₀_eq ▸ Finset.mem_singleton_self m₀)).2
      have hb₀B := (Finset.mem_inter.mp (hb₀_eq ▸ Finset.mem_singleton_self b₀)).2
      have hm₀_b := (mem_thickCrossMid_iff hr hc).mp hm₀M
      let m_opp : Fin n × Fin n := (⟨2 * r + 3 - m₀.1.1, by omega⟩, ⟨2 * c + 3 - m₀.2.1, by omega⟩)
      have hm1 : m_opp.1.1 = 2 * r + 3 - m₀.1.1 := rfl
      have hm2 : m_opp.2.1 = 2 * c + 3 - m₀.2.1 := rfl
      have hm_opp_M : m_opp ∈ M := by rw [mem_thickCrossMid_iff, hm1, hm2]; omega
      have hm_opp_notS : m_opp ∉ S := fun h ↦ by
        have h1 := congrArg (fun x : Fin n × Fin n ↦ x.1.1)
          (Finset.mem_singleton.mp (hm₀_eq ▸ Finset.mem_inter.mpr ⟨h, hm_opp_M⟩))
        rw [hm1] at h1; omega
      have hm_int := hM_int m_opp hm_opp_M
      obtain ⟨w, hw⟩ := cross_nonempty_of_isPenult hm_int.1 hm_int.2.1 hm_int.2.2.1 hm_int.2.2.2 hS
      obtain ⟨hwS, hwCr⟩ := Finset.mem_inter.mp hw; have hwCr' := (mem_crossCells_iff).mp hwCr
      have hwTC : w ∈ thickCrossCells n r c := by
        have := (mem_thickCrossMid_iff hr hc).mp hm_opp_M
        rw [hm1, hm2] at hwCr'; rw [mem_thickCrossCells_iff]; omega
      have hw_not_M : w ∉ M := fun hwM ↦ by
        have hw_eq := Finset.mem_singleton.mp (hm₀_eq ▸ Finset.mem_inter.mpr ⟨hwS, hwM⟩)
        rw [hw_eq, hm1, hm2] at hwCr'; omega
      have hb₀_owner := (mem_cross_iff_eq_thickBoundaryOwner hr hc (Finset.mem_sdiff.mp hb₀B).1
        (Finset.mem_sdiff.mp hb₀B).2 hm_opp_M).mp ((Finset.mem_singleton.mp (hb₀_eq ▸
          Finset.mem_inter.mpr ⟨hwS, Finset.mem_sdiff.mpr ⟨hwTC, hw_not_M⟩⟩)) ▸ hwCr)
      let C := M.erase m_opp
      have hC_card : C.card = 3 := by rw [Finset.card_erase_of_mem hm_opp_M, hM_card]
      have hSC_le : (S ∩ C).card ≤ (S ∩ M).card := Finset.card_le_card
        (Finset.inter_subset_inter (Finset.Subset.refl S) (Finset.erase_subset m_opp M))
      obtain ⟨p, hpC, hpSC⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (by omega : (S ∩ C).card < C.card)
      exact not_isPenult_of_interior_comp_avoiding_edges
        (fun h ↦ hpSC (Finset.mem_inter.mpr ⟨h, hpC⟩)) hpC
        (fun z hz ↦ hM_int z (Finset.mem_of_mem_erase hz)) (fun u hu _ v hv hvC hadj ↦ by
          have huM := Finset.mem_of_mem_erase hu
          have hvS := (Finset.mem_insert.mp hv).resolve_left fun hvp ↦ hvC (hvp ▸ hpC)
          by_cases hvM : v ∈ M
          · exact hm_opp_notS ((by by_contra hne; exact hvC (Finset.mem_erase.mpr ⟨hne, hvM⟩) :
              v = m_opp) ▸ hvS)
          · have hvb₀ := Finset.mem_singleton.mp
              (hb₀_eq ▸ Finset.mem_inter.mpr ⟨hvS, hM_nbh u huM v hadj hvM⟩)
            exact (Finset.mem_erase.mp hu).1 ((adj_thickBoundaryOwner_of_adj hr hc
              (Finset.mem_sdiff.mp hb₀B).1 (Finset.mem_sdiff.mp hb₀B).2 huM
              (hvb₀ ▸ hadj)).trans hb₀_owner.symm)) hS

end ThickCross

section WeightedCross

/-- Cell weight in the $5 \times 5$ **Weighted Cross** (`fig:cross diagram` (c)) shifted by
`(r, c)` on `Fin n × Fin n`: `2` on the $5$ center-cross squares, `0` on the $4$ corners, `1` on
the remaining $16$ squares of `[r, r + 4] × [c, c + 4]`, and `0` outside. -/
def weightedCrossWeight {n : ℕ} (r c : ℕ) (p : Fin n × Fin n) : ℕ :=
  if r ≤ p.1.1 ∧ p.1.1 ≤ r + 4 ∧ c ≤ p.2.1 ∧ p.2.1 ≤ c + 4 then
    if (p.1.1 = r ∨ p.1.1 = r + 4) ∧ (p.2.1 = c ∨ p.2.1 = c + 4) then 0
    else if (p.1.1 = r + 2 ∧ c + 1 ≤ p.2.1 ∧ p.2.1 ≤ c + 3) ∨
        (p.2.1 = c + 2 ∧ r + 1 ≤ p.1.1 ∧ p.1.1 ≤ r + 3) then 2
    else 1
  else 0

/-- Definitional unfolding of `weightedCrossWeight`. -/
lemma weightedCrossWeight_def {n : ℕ} (r c : ℕ) (p : Fin n × Fin n) :
    weightedCrossWeight r c p =
      if r ≤ p.1.1 ∧ p.1.1 ≤ r + 4 ∧ c ≤ p.2.1 ∧ p.2.1 ≤ c + 4 then
        if (p.1.1 = r ∨ p.1.1 = r + 4) ∧ (p.2.1 = c ∨ p.2.1 = c + 4) then 0
        else if (p.1.1 = r + 2 ∧ c + 1 ≤ p.2.1 ∧ p.2.1 ≤ c + 3) ∨
            (p.2.1 = c + 2 ∧ r + 1 ≤ p.1.1 ∧ p.1.1 ≤ r + 3) then 2
        else 1
      else 0 := by rfl

/-- Total token weight `weightedCrossSum S r c` in the $5 \times 5$ Weighted Cross at `(r, c)`. -/
def weightedCrossSum {n : ℕ} (S : Finset (Fin n × Fin n)) (r c : ℕ) : ℕ :=
  ∑ p ∈ S, weightedCrossWeight r c p

/-- Definitional unfolding of `weightedCrossSum`. -/
lemma weightedCrossSum_def {n : ℕ} (S : Finset (Fin n × Fin n)) (r c : ℕ) :
    weightedCrossSum S r c = ∑ p ∈ S, weightedCrossWeight r c p := by rfl

private def inner3Weight (p : Fin 3 × Fin 3) : ℕ := if p.1.1 = 1 ∨ p.2.1 = 1 then 2 else 1

private lemma card_le_sum_inner3Weight (T : Finset (Fin 3 × Fin 3)) :
    T.card ≤ ∑ x ∈ T, inner3Weight x :=
  (Finset.card_eq_sum_ones T).symm ▸ Finset.sum_le_sum fun x _ ↦ by
    dsimp only [inner3Weight]; split_ifs <;> omega

private def nbh3 (v : Fin 3 × Fin 3) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun x ↦ (rectGridGraph 3 3).Adj v x

private lemma mem_nbh3_iff {u v : Fin 3 × Fin 3} : u ∈ nbh3 v ↔ (rectGridGraph 3 3).Adj v u := by
  simp only [nbh3, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma exists_edge_to_sdiff_of_walk {A K S_I : Finset (Fin 3 × Fin 3)}
    (hK_step : ∀ u ∈ K, ∀ v ∈ S_I, (rectGridGraph 3 3).Adj u v → v ∈ K)
    {a b : Fin 3 × Fin 3} (w : (rectGridGraph 3 3).Walk a b) (haK : a ∈ K) (haA : a ∈ A)
    (hb : b ∉ A) (hw : ∀ z ∈ w.support, z ∈ S_I) :
    ∃ u ∈ A, ∃ v ∈ K \ A, (rectGridGraph 3 3).Adj u v := by
  induction w with
  | nil => exact absurd haA hb
  | @cons a y b hay rest ih =>
    have hyK := hK_step a haK y (hw y (List.mem_cons_of_mem a rest.start_mem_support)) hay
    by_cases hy : y ∈ A
    · exact ih hyK hy hb fun z hz ↦ hw z (List.mem_cons_of_mem a hz)
    · exact ⟨a, haA, y, Finset.mem_sdiff.mpr ⟨hyK, hy⟩, hay⟩

private lemma exists_adj_of_walk_ne {S_I : Finset (Fin 3 × Fin 3)} {a b : Fin 3 × Fin 3}
    (w : (rectGridGraph 3 3).Walk a b) (hne : a ≠ b) (hw : ∀ z ∈ w.support, z ∈ S_I) :
    ∃ m ∈ S_I, (rectGridGraph 3 3).Adj b m := by
  induction w with
  | nil => exact absurd rfl hne
  | @cons a y b hay rest ih =>
    by_cases hyb : y = b
    · subst hyb; exact ⟨a, hw a (.head _), hay.symm⟩
    · exact ih hyb fun z hz ↦ hw z (List.mem_cons_of_mem a hz)

private lemma card_reach_aux (K E S_I : Finset (Fin 3 × Fin 3))
    (hK_step : ∀ u ∈ K, ∀ v ∈ S_I, (rectGridGraph 3 3).Adj u v → v ∈ K)
    (hreach : ∀ k ∈ K, ∃ e ∈ E, ∃ w : (rectGridGraph 3 3).Walk e k, ∀ z ∈ w.support, z ∈ S_I)
    (A : Finset (Fin 3 × Fin 3)) (hEA : E ⊆ A) (hAK : A ⊆ K)
    (hA : (A ∪ A.biUnion nbh3).card ≤
      (∑ x ∈ A, inner3Weight x) + 2 * E.card + (if (1, 1) ∈ A then 1 else 0)) :
    (K ∪ K.biUnion nbh3).card ≤
      (∑ x ∈ K, inner3Weight x) + 2 * E.card + (if (1, 1) ∈ K then 1 else 0) := by
  classical
  by_cases heq : A = K
  · exact heq ▸ hA
  · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      heq (Finset.Subset.antisymm hAK (Finset.sdiff_eq_empty_iff_subset.mp h))
    obtain ⟨hkK, hkA⟩ := Finset.mem_sdiff.mp hk; obtain ⟨e, he, w, hw⟩ := hreach k hkK
    obtain ⟨u, huA, v, hv, huv⟩ :=
      exists_edge_to_sdiff_of_walk hK_step w (hAK (hEA he)) (hEA he) hkA hw
    obtain ⟨hvK, hvA⟩ := Finset.mem_sdiff.mp hv; let A' := insert v A
    have hsub : A' ∪ A'.biUnion nbh3 ⊆ (A ∪ A.biUnion nbh3) ∪ ((nbh3 v).erase u) := fun x hx ↦ by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase,
        A'] at hx ⊢
      rcases hx with (rfl | hxA) | ⟨y, hy, hxy⟩
      · exact .inl (.inr ⟨u, huA, mem_nbh3_iff.mpr huv⟩)
      · exact .inl (.inl hxA)
      · rcases hy with rfl | hyA
        · by_cases hxu : x = u <;> [exact .inl (.inl (hxu ▸ huA)); exact .inr ⟨hxu, hxy⟩]
        · exact .inl (.inr ⟨y, hyA, hxy⟩)
    have hc_sub := Finset.card_le_card hsub
    have hc_un := Finset.card_union_le (A ∪ A.biUnion nbh3) ((nbh3 v).erase u)
    have h_er := Finset.card_erase_of_mem (mem_nbh3_iff.mpr huv.symm)
    have hv_b : (nbh3 v).card - 1 ≤ inner3Weight v + (if v = (1, 1) then 1 else 0) := by
      fin_cases v <;> decide
    have hw_s : ∑ x ∈ A', inner3Weight x = inner3Weight v + ∑ x ∈ A, inner3Weight x :=
      Finset.sum_insert hvA
    have h11_s : (if (1, 1) ∈ A' then 1 else 0) =
        (if (1, 1) ∈ A then 1 else 0) + (if v = (1, 1) then 1 else 0) := by
      by_cases hv11 : v = (1, 1) <;> [(subst hv11; simp [A', hvA]);
        simp [A', Finset.mem_insert, hv11, Ne.symm hv11]]
    exact card_reach_aux K E S_I hK_step hreach A' (hEA.trans (Finset.subset_insert v A))
      (Finset.insert_subset_iff.mpr ⟨hvK, hAK⟩) (by omega)
termination_by K.card - A.card
decreasing_by
  have := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2
  have := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hAK⟩)
  have := Finset.card_le_card hAK; omega

private lemma inner3_good_region (S_I B : Finset (Fin 3 × Fin 3)) (h11B : (1, 1) ∉ B)
    (hw : (∑ x ∈ S_I, inner3Weight x) + B.card ≤ 6) : ∃ C : Finset (Fin 3 × Fin 3), ∃ p ∈ C,
      p ∉ S_I ∧ (∀ z ∈ C, z ∉ B) ∧ (∀ u ∈ C, u ∈ insert p S_I → ∀ v ∈ insert p S_I, v ∉ C →
        ¬ (rectGridGraph 3 3).Adj u v) := by
  classical
  let E : Finset (Fin 3 × Fin 3) := S_I ∩ B
  have h11E : (1, 1) ∉ E := fun h ↦ h11B (Finset.mem_inter.mp h).2
  have hES : E ⊆ S_I := Finset.inter_subset_left; have hEB : E ⊆ B := Finset.inter_subset_right
  by_cases hE3 : 3 ≤ E.card
  · have := card_le_sum_inner3Weight E; have := card_le_sum_inner3Weight (S_I \ E)
    have := Finset.sum_sdiff hES (f := inner3Weight); have := Finset.card_sdiff_of_subset hEB
    have := Finset.card_le_card hEB; have hE_eq : E.card = 3 := by omega
    have hB_eq : B = E := (Finset.eq_of_subset_of_card_le hEB (by omega)).symm
    have hS_eq : S_I = E := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))) hES
    have hw1 : ∀ x ∈ E, inner3Weight x = 1 := fun x hx ↦ by
      by_contra hne
      have hx2 : 2 ≤ inner3Weight x := by
        dsimp only [inner3Weight] at hne ⊢; split_ifs at hne ⊢ <;> omega
      have hsub := card_le_sum_inner3Weight (E.erase x)
      have := Finset.add_sum_erase E inner3Weight hx
      rw [Finset.card_erase_of_mem hx] at hsub; omega
    refine ⟨{(1, 1)}, (1, 1), Finset.mem_singleton_self _, hS_eq ▸ h11E,
      fun z hz ↦ (Finset.mem_singleton.mp hz) ▸ hB_eq ▸ h11E, fun u hu _ v hv hvC hadj ↦ ?_⟩
    rw [Finset.mem_singleton.mp hu] at hadj
    have hv1 := hw1 v (hS_eq ▸ (Finset.mem_insert.mp hv).resolve_left fun h ↦
      hvC (h ▸ Finset.mem_singleton_self _))
    dsimp only [inner3Weight] at hv1; rw [rectGridGraph_adj_iff] at hadj
    rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [simp [← congrArg Fin.val h1] at hv1;
      simp [← congrArg Fin.val h2] at hv1]
  · let K : Finset (Fin 3 × Fin 3) :=
      S_I.filter fun k ↦ ∃ e ∈ E, ∃ w : (rectGridGraph 3 3).Walk e k, ∀ z ∈ w.support, z ∈ S_I
    have hK_iff : ∀ k, k ∈ K ↔ k ∈ S_I ∧ ∃ e ∈ E,
        ∃ w : (rectGridGraph 3 3).Walk e k, ∀ z ∈ w.support, z ∈ S_I := fun _ ↦ Finset.mem_filter
    have hEK : E ⊆ K := fun e he ↦ (hK_iff e).mpr ⟨hES he, e, he, .nil, fun z hz ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hES he⟩
    have hKS : K ⊆ S_I := Finset.filter_subset _ _
    have hK_iso : ∀ u ∈ K, ∀ v ∈ S_I, (rectGridGraph 3 3).Adj u v → v ∈ K := fun u hu v hv huv ↦ by
      obtain ⟨-, e, he, w, hw⟩ := (hK_iff u).mp hu
      exact (hK_iff v).mpr ⟨hv, e, he, w.append (.cons huv .nil), fun x hx ↦ by
        rw [SimpleGraph.Walk.support_append] at hx; rcases List.mem_append.mp hx with h1 | h2
        · exact hw x h1
        · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
            List.mem_singleton] at h2; exact h2 ▸ hv⟩
    have hE_base : (E ∪ E.biUnion nbh3).card ≤
        (∑ x ∈ E, inner3Weight x) + 2 * E.card + (if (1, 1) ∈ E then 1 else 0) := by
      have hE_eq : E ∪ E.biUnion nbh3 = E.biUnion (fun e ↦ insert e (nbh3 e)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨x, hx, .inl rfl⟩) (fun ⟨e, he, hxe⟩ ↦ ⟨e, he, .inr hxe⟩),
          fun ⟨e, he, h⟩ ↦ h.elim (fun hxe ↦ .inl (hxe ▸ he)) (fun hxe ↦ .inr ⟨e, he, hxe⟩)⟩
      rw [hE_eq]
      calc (E.biUnion fun e ↦ insert e (nbh3 e)).card
          ≤ ∑ e ∈ E, (insert e (nbh3 e)).card := Finset.card_biUnion_le
        _ ≤ ∑ e ∈ E, (inner3Weight e + 2) := Finset.sum_le_sum fun e he ↦ by
            have hne : e ≠ (1, 1) := fun h ↦ h11E (h ▸ he)
            fin_cases e <;> first | exact absurd rfl hne | decide
        _ = (∑ e ∈ E, inner3Weight e) + 2 * E.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm E.card 2]
        _ ≤ _ := Nat.le_add_right _ _
    have hK_bound : (K ∪ K.biUnion nbh3).card ≤ (∑ x ∈ K, inner3Weight x) + E.card + 2 := by
      have hc := card_reach_aux K E S_I hK_iso (fun k hk ↦ ((hK_iff k).mp hk).2) E
        (Finset.Subset.refl E) hEK hE_base
      by_cases hE0 : E.card = 0
      · have hK_em : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
          obtain ⟨-, e, he, -⟩ := (hK_iff k).mp hk
          exact Finset.notMem_empty e ((Finset.card_eq_zero.mp hE0) ▸ he)
        simp [hK_em]
      · by_cases hE1 : E.card = 1
        · have : (if (1, 1) ∈ K then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · have hE2 : E.card = 2 := by omega
          have h11K : (1, 1) ∉ K := fun h11 ↦ by
            obtain ⟨h11S, e₀, he₀, w, hw⟩ := (hK_iff (1, 1)).mp h11
            obtain ⟨m, hmS, hm_adj⟩ := exists_adj_of_walk_ne w (fun h ↦ h11E (h ▸ he₀)) hw
            have hmw2 : inner3Weight m = 2 := by
              rw [rectGridGraph_adj_iff] at hm_adj; dsimp only [inner3Weight]
              rcases hm_adj with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [simp [← congrArg Fin.val h1];
                simp [← congrArg Fin.val h2]]
            have h11w2 : inner3Weight (1, 1) = 2 := by decide
            have hsum_le := Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr
              ⟨h11S, Finset.insert_subset_iff.mpr ⟨hmS, hES⟩⟩) (f := inner3Weight)
            rw [Finset.sum_insert (by simp [hm_adj.ne, h11E])] at hsum_le
            have hmE_sum : 3 ≤ ∑ x ∈ insert m E, inner3Weight x := by
              have hE_sum := card_le_sum_inner3Weight E
              by_cases hmE : m ∈ E
              · rw [Finset.insert_eq_of_mem hmE, ← Finset.add_sum_erase E inner3Weight hmE]
                have h_rest := card_le_sum_inner3Weight (E.erase m)
                rw [Finset.card_erase_of_mem hmE] at h_rest; omega
              · rw [Finset.sum_insert hmE]; omega
            have := Finset.card_le_card hEB; omega
          simp only [h11K, ↓reduceIte, add_zero] at hc; omega
    have hcov_sub : S_I ∪ B ∪ K.biUnion nbh3 ⊆ (S_I \ K) ∪ (B \ E) ∪ (K ∪ K.biUnion nbh3) := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
      rcases hx with (hxS | hxB) | hxN
      · by_cases hxK : x ∈ K <;> [exact .inr (.inl hxK); exact .inl (.inl ⟨hxS, hxK⟩)]
      · by_cases hxE : x ∈ E <;> [exact .inr (.inl (hEK hxE)); exact .inl (.inr ⟨hxB, hxE⟩)]
      · exact .inr (.inr hxN)
    have hcov_card :
        (S_I ∪ B ∪ K.biUnion nbh3).card < (Finset.univ : Finset (Fin 3 × Fin 3)).card := by
      have := card_le_sum_inner3Weight (S_I \ K); have := Finset.card_sdiff_of_subset hEB
      have := Finset.sum_sdiff hKS (f := inner3Weight); have := Finset.card_le_card hEB
      have := Finset.card_le_card hcov_sub
      have := Finset.card_union_le ((S_I \ K) ∪ (B \ E)) (K ∪ K.biUnion nbh3)
      have := Finset.card_union_le (S_I \ K) (B \ E)
      have : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
      omega
    obtain ⟨p, -, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcov_card
    simp only [Finset.mem_union, not_or] at hp_not; obtain ⟨⟨hpS, hpB⟩, hpN⟩ := hp_not
    let C : Finset (Fin 3 × Fin 3) := Finset.univ \ (B ∪ K)
    have hpC : p ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun h ↦
      (Finset.mem_union.mp h).elim hpB fun hpK ↦ hpS (hKS hpK)⟩
    refine ⟨C, p, hpC, hpS, fun z hz hzB ↦
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left K hzB), fun u hu huPS v hvPS hvC huv ↦ ?_⟩
    have hvBK : v ∈ B ∪ K := by
      by_contra hnot; exact hvC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
    have hvK : v ∈ K := (Finset.mem_union.mp hvBK).elim (fun hvB ↦ hEK (Finset.mem_inter.mpr
      ⟨(Finset.mem_insert.mp hvPS).resolve_left fun h ↦ hpB (h ▸ hvB), hvB⟩)) id
    rcases Finset.mem_insert.mp huPS with rfl | huS
    · exact hpN (Finset.mem_biUnion.mpr ⟨v, hvK, mem_nbh3_iff.mpr huv.symm⟩)
    · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right B (hK_iso v hvK u huS huv.symm))

/-- **The Weighted Cross Lemma (`fig:cross diagram` (c))**: for any Tak penult `S`, the sum of
weights in every $5 \times 5$ Weighted Cross (`r + 4 < n`, `c + 4 < n`) is at least `7`. -/
theorem seven_le_weightedCrossSum_of_isPenult {n r c : ℕ} (hr : r + 4 < n) (hc : c + 4 < n)
    {S : Finset (Fin n × Fin n)} (hS : IsPenult (takDigraph n) S) : 7 ≤ weightedCrossSum S r c := by
  classical
  by_contra hlt; have hle : weightedCrossSum S r c ≤ 6 := by omega
  let emb := shiftGridEmb (n := n) 3 (r + 1) (c + 1) (by omega) (by omega)
  have emb_fst : ∀ x : Fin 3 × Fin 3, (emb x).1.1 = r + 1 + x.1.1 := fun _ ↦ rfl
  have emb_snd : ∀ x : Fin 3 × Fin 3, (emb x).2.1 = c + 1 + x.2.1 := fun _ ↦ rfl
  let I_n : Finset (Fin n × Fin n) := Finset.univ.map emb
  let R_n : Finset (Fin n × Fin n) := Finset.univ.filter fun q ↦
    r ≤ q.1.1 ∧ q.1.1 ≤ r + 4 ∧ c ≤ q.2.1 ∧ q.2.1 ≤ c + 4 ∧
      ¬ ((q.1.1 = r ∨ q.1.1 = r + 4) ∧ (q.2.1 = c ∨ q.2.1 = c + 4)) ∧ q ∉ I_n
  let S_I : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun x ↦ emb x ∈ S
  let B : Finset (Fin 3 × Fin 3) :=
    Finset.univ.filter fun x ↦ ∃ q ∈ S ∩ R_n, (rectGridGraph n n).Adj (emb x) q
  have h_emb_I : ∀ p : Fin n × Fin n,
      p ∈ I_n ↔ r + 1 ≤ p.1.1 ∧ p.1.1 ≤ r + 3 ∧ c + 1 ≤ p.2.1 ∧ p.2.1 ≤ c + 3 := fun p ↦ by
    simp only [I_n, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, emb_fst, emb_snd]; omega,
      fun hp ↦ ⟨(⟨p.1.1 - (r + 1), by omega⟩, ⟨p.2.1 - (c + 1), by omega⟩),
        Prod.ext (Fin.ext (by rw [emb_fst]; dsimp only; omega))
          (Fin.ext (by rw [emb_snd]; dsimp only; omega))⟩⟩
  have h_wI : ∀ x : Fin 3 × Fin 3, weightedCrossWeight r c (emb x) = inner3Weight x := fun x ↦ by
    rw [weightedCrossWeight_def, emb_fst, emb_snd]; dsimp only [inner3Weight]; split_ifs <;> omega
  have h_sum_I : ∑ x ∈ S_I, inner3Weight x = ∑ p ∈ S ∩ I_n, weightedCrossWeight r c p := by
    have hmap : S ∩ I_n = S_I.map emb := by
      ext p; simp only [Finset.mem_inter, Finset.mem_map, S_I, Finset.mem_filter, Finset.mem_univ,
        true_and, I_n]
      exact ⟨fun ⟨hpS, x, hxp⟩ ↦ ⟨x, hxp.symm ▸ hpS, hxp⟩, fun ⟨x, hxS, hxp⟩ ↦ ⟨hxp ▸ hxS, x, hxp⟩⟩
    rw [hmap, Finset.sum_map]; exact Finset.sum_congr rfl fun x _ ↦ (h_wI x).symm
  have h_sum_le : (∑ x ∈ S_I, inner3Weight x) + (S ∩ R_n).card ≤ weightedCrossSum S r c := by
    rw [h_sum_I, weightedCrossSum_def]
    have hcard_eq : (S ∩ R_n).card = ∑ q ∈ S ∩ R_n, weightedCrossWeight r c q :=
      (Finset.card_eq_sum_ones _).symm ▸ Finset.sum_congr rfl fun q hq ↦ by
        have hqR := (Finset.mem_inter.mp hq).2
        simp only [R_n, Finset.mem_filter, Finset.mem_univ, true_and, h_emb_I] at hqR
        rw [weightedCrossWeight_def]; split_ifs <;> omega
    have hdisj : Disjoint (S ∩ I_n) (S ∩ R_n) := Finset.disjoint_left.mpr fun q h1 h2 ↦
      (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.2.2.2.2.2 (Finset.mem_inter.mp h1).2
    rw [hcard_eq, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  let owner : Fin n × Fin n → Fin 3 × Fin 3 := fun q ↦
    (⟨if q.1.1 = r then 0 else if q.1.1 = r + 4 then 2 else (q.1.1 - (r + 1)) % 3,
        by split_ifs <;> [omega; omega; exact Nat.mod_lt _ (by omega)]⟩,
     ⟨if q.2.1 = c then 0 else if q.2.1 = c + 4 then 2 else (q.2.1 - (c + 1)) % 3,
        by split_ifs <;> [omega; omega; exact Nat.mod_lt _ (by omega)]⟩)
  have hB_sub : B ⊆ (S ∩ R_n).image owner := fun x hx ↦ by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨q, hqSR, hadj⟩ := hx; have hqR := (Finset.mem_inter.mp hqSR).2
    simp only [R_n, Finset.mem_filter, Finset.mem_univ, true_and, h_emb_I] at hqR
    rw [rectGridGraph_adj, rectGridDist_def, emb_fst, emb_snd] at hadj
    refine Finset.mem_image.mpr ⟨q, hqSR, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
      (dsimp only [owner]; split_ifs <;> omega)
  have hB_le : B.card ≤ (S ∩ R_n).card := (Finset.card_le_card hB_sub).trans Finset.card_image_le
  have h11B : (1, 1) ∉ B := fun h11 ↦ by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h11
    obtain ⟨q, hqSR, hadj⟩ := h11; have hqR := (Finset.mem_inter.mp hqSR).2
    simp only [R_n, Finset.mem_filter, Finset.mem_univ, true_and, h_emb_I] at hqR
    have h11_1 : ((1 : Fin 3) : ℕ) = 1 := rfl
    rw [rectGridGraph_adj, rectGridDist_def, emb_fst, emb_snd, h11_1] at hadj; omega
  obtain ⟨C3, p3, hp3C, hp3S, hC3_B, hC3_iso⟩ := inner3_good_region S_I B h11B (by omega)
  let p := emb p3; let C := C3.map emb
  have hpC : p ∈ C := Finset.mem_map_of_mem emb hp3C
  have hpS : p ∉ S := fun hp ↦ hp3S (Finset.mem_filter.mpr ⟨Finset.mem_univ p3, hp⟩)
  have hC_int : ∀ z ∈ C, 1 ≤ z.1.1 ∧ z.1.1 + 1 < n ∧ 1 ≤ z.2.1 ∧ z.2.1 + 1 < n := fun z hz ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz; rw [emb_fst, emb_snd]; omega
  have hC_iso : ∀ u ∈ C, u ∈ insert p S → ∀ v ∈ insert p S, v ∉ C →
      ¬ (rectGridGraph n n).Adj u v := fun u huC huPS v hvPS hvC hadj ↦ by
    obtain ⟨x, hxC3, rfl⟩ := Finset.mem_map.mp huC
    have h_in : ∀ {a : Fin 3 × Fin 3}, emb a ∈ insert p S → a ∈ insert p3 S_I := fun {a} ha ↦
      (Finset.mem_insert.mp ha).elim (fun h ↦ emb.injective h ▸ Finset.mem_insert_self _ _)
        (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))
    by_cases hvI : v ∈ I_n
    · obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hvI
      rw [rectGridGraph_adj, rectGridDist_def, emb_fst, emb_snd, emb_fst, emb_snd] at hadj
      exact hC3_iso x hxC3 (h_in huPS) y (h_in hvPS) (fun hy ↦ hvC (Finset.mem_map_of_mem emb hy))
        (by rw [rectGridGraph_adj, rectGridDist_def]; omega)
    · have hvS := (Finset.mem_insert.mp hvPS).resolve_left fun hvp ↦ hvC (hvp ▸ hpC)
      refine hC3_B x hxC3 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, v, Finset.mem_inter.mpr
        ⟨hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩, hadj⟩)
      rw [rectGridGraph_adj, rectGridDist_def, emb_fst, emb_snd] at hadj
      exact ⟨by omega, by omega, by omega, by omega, by omega, hvI⟩
  exact not_isPenult_of_interior_comp_avoiding_edges hpS hpC hC_int hC_iso hS

private def templateWeight5 (d : Fin 5 × Fin 5) : ℕ :=
  if (d.1.1 = 0 ∨ d.1.1 = 4) ∧ (d.2.1 = 0 ∨ d.2.1 = 4) then 0
  else if (d.1.1 = 2 ∧ 1 ≤ d.2.1 ∧ d.2.1 ≤ 3) ∨ (d.2.1 = 2 ∧ 1 ≤ d.1.1 ∧ d.1.1 ≤ 3) then 2
  else 1

/-- **Double-Counting Upper Bound**: summing `weightedCrossSum S r c` over all `r, c < n - 4`
counts each token of `S` with weight at most `26`. -/
theorem sum_weightedCrossSum_le (n : ℕ) (S : Finset (Fin n × Fin n)) :
    ∑ r : Fin (n - 4), ∑ c : Fin (n - 4), weightedCrossSum S r.1 c.1 ≤ 26 * S.card := by
  have hpt : ∀ p : Fin n × Fin n,
      ∑ r : Fin (n - 4), ∑ c : Fin (n - 4), weightedCrossWeight r.1 c.1 p ≤ 26 := fun p ↦ by
    let S_rc : Finset (Fin (n - 4) × Fin (n - 4)) := Finset.univ.filter fun rc ↦
      rc.1.1 ≤ p.1.1 ∧ p.1.1 ≤ rc.1.1 + 4 ∧ rc.2.1 ≤ p.2.1 ∧ p.2.1 ≤ rc.2.1 + 4
    have hsum_eq : ∑ r : Fin (n - 4), ∑ c : Fin (n - 4), weightedCrossWeight r.1 c.1 p =
        ∑ rc ∈ S_rc, weightedCrossWeight rc.1.1 rc.2.1 p := by
      rw [← Fintype.sum_prod_type']; symm; apply Finset.sum_subset (Finset.subset_univ S_rc)
      intro rc _ hrc; simp only [S_rc, Finset.mem_filter, Finset.mem_univ, true_and] at hrc
      rw [weightedCrossWeight_def, ite_eq_right]; exact fun h ↦ absurd h hrc
    let f : Fin (n - 4) × Fin (n - 4) → Fin 5 × Fin 5 := fun rc ↦
      (⟨(p.1.1 - rc.1.1) % 5, Nat.mod_lt _ (by omega)⟩,
       ⟨(p.2.1 - rc.2.1) % 5, Nat.mod_lt _ (by omega)⟩)
    have hfinj : Set.InjOn f S_rc := fun a ha b hb hab ↦ by
      simp only [S_rc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      have h1 := congrArg (fun x : Fin 5 × Fin 5 ↦ x.1.1) hab
      have h2 := congrArg (fun x : Fin 5 × Fin 5 ↦ x.2.1) hab; dsimp only [f] at h1 h2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1 h2; ext <;> omega
    have hval : ∀ rc ∈ S_rc, weightedCrossWeight rc.1.1 rc.2.1 p = templateWeight5 (f rc) :=
      fun rc hrc ↦ by
        simp only [S_rc, Finset.mem_filter, Finset.mem_univ, true_and] at hrc
        have hdx : (f rc).1.1 = p.1.1 - rc.1.1 := Nat.mod_eq_of_lt (by omega)
        have hdy : (f rc).2.1 = p.2.1 - rc.2.1 := Nat.mod_eq_of_lt (by omega)
        rw [weightedCrossWeight_def]; dsimp [templateWeight5]; rw [hdx, hdy]; split_ifs <;> omega
    rw [hsum_eq, Finset.sum_congr rfl hval, ← Finset.sum_image hfinj]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ (S_rc.image f))).trans
      (by decide : ∑ d : Fin 5 × Fin 5, templateWeight5 d ≤ 26)
  simp only [weightedCrossSum_def]
  calc ∑ r : Fin (n - 4), ∑ c : Fin (n - 4), ∑ p ∈ S, weightedCrossWeight r.1 c.1 p
      = ∑ r : Fin (n - 4), ∑ p ∈ S, ∑ c : Fin (n - 4), weightedCrossWeight r.1 c.1 p :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p ∈ S, ∑ r : Fin (n - 4), ∑ c : Fin (n - 4), weightedCrossWeight r.1 c.1 p :=
          Finset.sum_comm
    _ ≤ ∑ _ ∈ S, 26 := Finset.sum_le_sum fun p _ ↦ hpt p
    _ = 26 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end WeightedCross

section MainLowerBound

/-- Integer bound `7 * (n - 4)^2 ≤ 26 * S.card` for every Tak penult `S` on `Fin n × Fin n`. -/
theorem seven_mul_sq_le_26_mul_card {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsPenult (takDigraph n) S) : 7 * (n - 4) ^ 2 ≤ 26 * S.card := by
  refine le_trans ?_ (sum_weightedCrossSum_le n S)
  calc 7 * (n - 4) ^ 2 = ∑ _ : Fin (n - 4), ∑ _ : Fin (n - 4), 7 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    _ ≤ ∑ r : Fin (n - 4), ∑ c : Fin (n - 4), weightedCrossSum S r.1 c.1 :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          seven_le_weightedCrossSum_of_isPenult (by omega) (by omega) hS

/-- Real bound `(7 / 26 : ℝ) * ((n : ℝ) - 4) ^ 2 ≤ (S.card : ℝ)` for Tak penults (`5 ≤ n`). -/
theorem isPenult_tak_card_lower_bound_sub_four {n : ℕ} (hn : 5 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : IsPenult (takDigraph n) S) :
    (7 / 26 : ℝ) * ((n : ℝ) - 4) ^ 2 ≤ (S.card : ℝ) := by
  have hreal : (7 : ℝ) * ((n - 4 : ℕ) : ℝ) ^ 2 ≤ 26 * (S.card : ℝ) := by
    exact_mod_cast seven_mul_sq_le_26_mul_card hS
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at hreal; linarith

/-- **Main Lower Bound Proposition**: for `5 ≤ n`, every Tak penult `S` has
`(7 / 26 : ℝ) * ((n : ℝ) - 8) ^ 2 ≤ (S.card : ℝ)`. -/
theorem isPenult_tak_card_lower_bound {n : ℕ} (hn : 5 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : IsPenult (takDigraph n) S) : (7 / 26 : ℝ) * ((n : ℝ) - 8) ^ 2 ≤ (S.card : ℝ) := by
  by_cases hn5 : n = 5
  · subst hn5; have hspan := le_card_add_two_of_isPenult_tak (by omega) hS
    have hcard : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 3 ≤ S.card)
    norm_num; linarith
  · have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
    have h4 := isPenult_tak_card_lower_bound_sub_four hn hS; nlinarith

/-- Minimum penult token count bound `(7 / 26 : ℝ) * ((n : ℝ) - 4) ^ 2 ≤ (takMinPenult n : ℝ)`. -/
theorem takMinPenult_lower_bound_sub_four {n : ℕ} (hn : 5 ≤ n) :
    (7 / 26 : ℝ) * ((n : ℝ) - 4) ^ 2 ≤ (takMinPenult n : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := mem_takPenultSizes_iff.mp
    (takMinPenult_mem_of_nonempty (nonempty_takPenultSizes_of_two_le (n := n) (by omega)))
  exact hcard ▸ isPenult_tak_card_lower_bound_sub_four hn hS

/-- Minimum penult token count bound `(7 / 26 : ℝ) * ((n : ℝ) - 8) ^ 2 ≤ (takMinPenult n : ℝ)`. -/
theorem takMinPenult_lower_bound {n : ℕ} (hn : 5 ≤ n) :
    (7 / 26 : ℝ) * ((n : ℝ) - 8) ^ 2 ≤ (takMinPenult n : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := mem_takPenultSizes_iff.mp
    (takMinPenult_mem_of_nonempty (nonempty_takPenultSizes_of_two_le (n := n) (by omega)))
  exact hcard ▸ isPenult_tak_card_lower_bound hn hS

end MainLowerBound
end Papers.arxiv_2408_01837

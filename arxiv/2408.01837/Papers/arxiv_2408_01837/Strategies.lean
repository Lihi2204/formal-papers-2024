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
# Winning Strategies for Impartial Tic and Impartial Tak

This module formalizes Section 4 of Alexeev–Ellis–Richter–Thanatipanonda (`arXiv:2408.01837v1`):

1. **Positional Strategy Soundness (`isPPosition_positionalDigraph_of_invariant`)**:
   - Any invariant `I : Finset α → Prop` maintained by a reply policy that either wins immediately
     or restores `I` (and guarantees no opponent move wins immediately) certifies a P-position in
     `positionalDigraph W`.
2. **Impartial Tic Winning Strategies**:
   - Even `n`: second-player win via origin mirroring (`gridRot180`) with deviation whenever an
     opponent move creates an `(n - 1)`-token row or column
     (`isPPosition_ticDigraph_empty_of_even`).
   - Odd `n`: first-player win by taking the center square and mirroring across the origin
     (`isNPosition_ticDigraph_empty_of_odd`).
3. **Impartial Tak Winning Strategies**:
   - Even `n`: second-player win via vertical-centerline mirroring (`gridReflX`) with horizontal
     half-reflection and vertical centerline-folding (`isPPosition_takDigraph_empty_of_even`).
   - `5 × 5`: first-player win by taking the center square `(2, 2)` and mirroring across the origin
     (`gridRot180`) (`isNPosition_takDigraph_five_empty`).
4. **Counterexamples to Alternative Mirroring Strategies (Figure 9) and Odd Conjecture**:
   - Explicit counterexamples `takWrongEvenOrigin` (`4 × 4`), `takWrongOddCenterline` (`5 × 5`),
     `takWrongOddOrigin` (`7 × 7`), and `takWrongOddDiag` (`7 × 7`), each symmetric and
     non-winning yet admitting an immediate 1-move Tak win (with `takWrongOddOrigin` also shown to
     admit no prior immediate win after removing the marked mirroring reply `(4, 6)`).
   - Open conjecture `takOddFirstPlayerWinConjecture` for odd `n > 5`.

## Main declarations

- `Papers.arxiv_2408_01837.isPPosition_positionalDigraph_of_invariant`
- `Papers.arxiv_2408_01837.isPPosition_ticDigraph_empty_of_even`
- `Papers.arxiv_2408_01837.isNPosition_ticDigraph_empty_of_odd`
- `Papers.arxiv_2408_01837.isPPosition_takDigraph_empty_of_even`
- `Papers.arxiv_2408_01837.isNPosition_takDigraph_five_empty`
- `Papers.arxiv_2408_01837.gridAntiDiag`, `Papers.arxiv_2408_01837.takWrongEvenOrigin`,
  `Papers.arxiv_2408_01837.takWrongOddCenterline`,
  `Papers.arxiv_2408_01837.takWrongOddOrigin`, `Papers.arxiv_2408_01837.takWrongOddDiag`
- `Papers.arxiv_2408_01837.takOddFirstPlayerWinConjecture`

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`, Section 4, lines 684–775).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837

open Function Relation
open Combinatorics.Grid

section StrategySoundness

/-- **Positional Strategy Soundness**: on a finite board `α`, suppose an invariant `I` holds at `S`
such that from every non-winning `T` satisfying `I T` and every legal opponent move `p ∉ T`:
(1) `p` does not win immediately (`¬ W (insert p T)`), and
(2) there is a reply `q ∉ insert p T` that either wins immediately (`W (insert q (insert p T))`) or
avoids winning while restoring `I (insert q (insert p T))`.
Then `S` is a P-position in `positionalDigraph W`. -/
theorem isPPosition_positionalDigraph_of_invariant {α : Type*} [DecidableEq α] [Finite α]
    {W : Finset α → Prop} (I : Finset α → Prop)
    (hstep : ∀ T : Finset α, I T → ¬ W T → ∀ p ∉ T, ¬ W (insert p T) ∧
      ((∃ q ∉ insert p T, W (insert q (insert p T))) ∨
       (∃ q ∉ insert p T, ¬ W (insert q (insert p T)) ∧ I (insert q (insert p T)))))
    {S : Finset α} (hS : I S) :
    (positionalDigraph W).IsPPosition (wellFounded_flip_positionalDigraph W) S := by
  cases nonempty_fintype α
  induction S using (wellFounded_flip_positionalDigraph W).transGen.induction with
  | h T ih =>
    rw [Digraph.isPPosition_iff_forall_isNPosition]; intro U hTU
    obtain ⟨hnotWT, p, hp, rfl⟩ := positionalDigraph_adj_iff.mp hTU
    obtain ⟨hWp, ⟨q, hq, hWq⟩ | ⟨q, hq, _, hIq⟩⟩ := hstep T hS hnotWT p hp
    · exact Digraph.isNPosition_iff.mpr ⟨insert q (insert p T),
        positionalDigraph_adj_iff.mpr ⟨hWp, q, hq, rfl⟩,
        Digraph.isPPosition_of_isSink (isSink_positionalDigraph_iff.mpr (.inl hWq))⟩
    · have hUq : (positionalDigraph W).Adj (insert p T) (insert q (insert p T)) :=
        positionalDigraph_adj_iff.mpr ⟨hWp, q, hq, rfl⟩
      exact Digraph.isNPosition_iff.mpr ⟨_, hUq,
        ih _ (TransGen.tail (r := flip (positionalDigraph W).Adj) (TransGen.single hUq) hTU) hIq⟩

private lemma isPPosition_positionalDigraph_congr {α : Type*} [Finite α]
    {W : Finset α → Prop} {G : Digraph (Finset α)} (hG : G = positionalDigraph W)
    {hwf : WellFounded (flip G.Adj)} {S : Finset α}
    (hP : (positionalDigraph W).IsPPosition (wellFounded_flip_positionalDigraph W) S) :
    G.IsPPosition hwf S := by subst hG; exact hP

private lemma mem_symm_iff_of_map_eq {α : Type*} {e : α ≃ α} {S : Finset α}
    (hsym : S.map e.toEmbedding = S) {x : α} : e x ∈ S ↔ x ∈ S :=
  ⟨fun h ↦ let ⟨_, hy, hyx⟩ := Finset.mem_map.mp (hsym ▸ h); (e.injective hyx) ▸ hy,
   fun h ↦ hsym ▸ Finset.mem_map.mpr ⟨x, h, rfl⟩⟩

private lemma finset_map_eq_self_of_forall_mem {α : Type*} {e : α ≃ α}
    (he : Involutive e) {S : Finset α} (h : ∀ x ∈ S, e x ∈ S) : S.map e.toEmbedding = S := by
  ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ h y hy, fun hx ↦ ⟨e x, h x hx, he x⟩⟩

private lemma map_insert_pair_of_map_eq {α : Type*} [DecidableEq α] {e : α ≃ α}
    (he : Involutive e) {S : Finset α} (hsym : S.map e.toEmbedding = S) (a : α) :
    (insert (e a) (insert a S)).map e.toEmbedding = insert (e a) (insert a S) :=
  finset_map_eq_self_of_forall_mem he fun _ hx ↦ by
    simp only [Finset.mem_insert] at hx ⊢
    exact hx.elim (fun h ↦ .inr (.inl (h ▸ he a))) fun h ↦ h.elim (fun h ↦ .inl (h ▸ rfl))
      fun hxS ↦ .inr (.inr ((mem_symm_iff_of_map_eq hsym).mpr hxS))

private lemma inv_notMem_insert_of_notMem {α : Type*} [DecidableEq α] {e : α ≃ α}
    (he : Involutive e) {S : Finset α} (hsym : S.map e.toEmbedding = S) {p r : α}
    (hr : r ∉ insert (e p) (insert p S)) : e r ∉ insert p S := fun h ↦
  (Finset.mem_insert.mp h).elim
    (fun h1 ↦ hr ((by simpa [he r] using congrArg e h1 : r = e p) ▸ Finset.mem_insert_self _ _))
    fun h2 ↦ hr (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem ((mem_symm_iff_of_map_eq hsym).mp h2)))

private lemma equiv_notMem_insert_of_ne {α : Type*} [DecidableEq α] {e : α ≃ α}
    {S : Finset α} (hsym : S.map e.toEmbedding = S) {p : α} (hp : p ∉ S)
    (hne : e p ≠ p) : e p ∉ insert p S :=
  fun h ↦ (Finset.mem_insert.mp h).elim hne fun hS ↦ hp ((mem_symm_iff_of_map_eq hsym).mp hS)

private lemma fin_rev_ne_self_of_even {n : ℕ} (heven : Even n) (x : Fin n) : x.rev ≠ x := fun h ↦ by
  have hv := congrArg Fin.val h; rw [Fin.val_rev] at hv
  obtain ⟨m, rfl⟩ := heven; have := x.isLt; omega

private lemma fin_rev_eq_self_iff_of_odd {m : ℕ} (x : Fin (2 * m + 1)) :
    x.rev = x ↔ x = ⟨m, by omega⟩ :=
  ⟨fun h ↦ by have hv := congrArg Fin.val h; rw [Fin.val_rev] at hv; ext; dsimp; omega,
   fun h ↦ by subst h; ext; rw [Fin.val_rev]; dsimp; omega⟩

private lemma rot180_notMem_insert_of_odd {m : ℕ}
    {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))} (hc : (⟨m, by omega⟩, ⟨m, by omega⟩) ∈ S)
    (hsym : S.map (gridRot180 (2 * m + 1)).toEmbedding = S)
    {p : Fin (2 * m + 1) × Fin (2 * m + 1)} (hp : p ∉ S) :
    gridRot180 (2 * m + 1) p ∉ insert p S :=
  equiv_notMem_insert_of_ne hsym hp fun heq ↦ hp <| by
    rw [gridRot180_apply] at heq
    exact (Prod.ext ((fin_rev_eq_self_iff_of_odd p.1).mp (congrArg Prod.fst heq))
      ((fin_rev_eq_self_iff_of_odd p.2).mp (congrArg Prod.snd heq)) :
        p = (⟨m, by omega⟩, ⟨m, by omega⟩)) ▸ hc

private lemma rot180_mem_swap_symm {n : ℕ} {T : Finset (Fin n × Fin n)}
    (hsym : T.map (gridRot180 n).toEmbedding = T) :
    (T.map (gridSwap n).toEmbedding).map (gridRot180 n).toEmbedding =
      T.map (gridSwap n).toEmbedding :=
  finset_map_eq_self_of_forall_mem (gridRot180_involutive n) fun _ hx ↦
    let ⟨a, ha, haeq⟩ := Finset.mem_map.mp hx
    haeq ▸ Finset.mem_map.mpr ⟨gridRot180 n a, (mem_symm_iff_of_map_eq hsym).mpr ha,
      by simp [gridSwap_apply, gridRot180_apply]⟩

private lemma exists_walk_map_grid_equiv {n : ℕ} (e : Fin n × Fin n ≃ Fin n × Fin n)
    (hadj : ∀ {u v : Fin n × Fin n},
      (rectGridGraph n n).Adj (e u) (e v) ↔ (rectGridGraph n n).Adj u v)
    {u v : Fin n × Fin n} (w : (rectGridGraph n n).Walk u v) :
    ∃ w' : (rectGridGraph n n).Walk (e u) (e v), w'.support = w.support.map e := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a _ _ hab _ ih => obtain ⟨w', hw'⟩ := ih; exact ⟨.cons (hadj.mpr hab) w', by simp [hw']⟩

private lemma exists_path_map_grid_equiv {n : ℕ} (e : Fin n × Fin n ≃ Fin n × Fin n)
    (hadj : ∀ {u v : Fin n × Fin n},
      (rectGridGraph n n).Adj (e u) (e v) ↔ (rectGridGraph n n).Adj u v)
    {u v : Fin n × Fin n} {w : (rectGridGraph n n).Walk u v} (hpath : w.IsPath) :
    ∃ w' : (rectGridGraph n n).Walk (e u) (e v),
      w'.IsPath ∧ w'.length = w.length ∧ ∀ q ∈ w'.support, ∃ p ∈ w.support, e p = q := by
  obtain ⟨w', hsupp⟩ := exists_walk_map_grid_equiv e hadj w
  refine ⟨w', (SimpleGraph.Walk.isPath_def w').mpr (hsupp ▸ hpath.support_nodup.map e.injective),
    ?_, fun q hq ↦ by rwa [hsupp, List.mem_map] at hq⟩
  have h1 := SimpleGraph.Walk.length_support w'; have h2 := SimpleGraph.Walk.length_support w
  rw [hsupp, List.length_map] at h1; omega

private lemma exists_walk_map_of_symm {n : ℕ} (e : Fin n × Fin n ≃ Fin n × Fin n)
    (hadj : ∀ {u v : Fin n × Fin n},
      (rectGridGraph n n).Adj (e u) (e v) ↔ (rectGridGraph n n).Adj u v)
    {S : Finset (Fin n × Fin n)} (hsym : S.map e.toEmbedding = S) {u v : Fin n × Fin n}
    (w : (rectGridGraph n n).Walk u v) (hw : ∀ p ∈ w.support, p ∈ S) :
    ∃ w' : (rectGridGraph n n).Walk (e u) (e v), ∀ q ∈ w'.support, q ∈ S :=
  let ⟨w', hsupp⟩ := exists_walk_map_grid_equiv e hadj w
  ⟨w', fun _ hq ↦ let ⟨p, hp, hpe⟩ := List.mem_map.mp (hsupp ▸ hq)
    hpe ▸ (mem_symm_iff_of_map_eq hsym).mpr (hw p hp)⟩

private lemma walk_append_mem {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v w : V}
    {p1 : G.Walk u v} {p2 : G.Walk v w} (h1 : ∀ z ∈ p1.support, z ∈ S)
    (h2 : ∀ z ∈ p2.support, z ∈ S) : ∀ z ∈ (p1.append p2).support, z ∈ S := fun z hz ↦
  (List.mem_append.mp (SimpleGraph.Walk.support_append p1 p2 ▸ hz)).elim
    (h1 z) fun h ↦ h2 z (List.tail_subset _ h)

private lemma walk_crossing_pred {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    {u v : V} (w : G.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b : V, a ∈ w.support ∧ b ∈ w.support ∧ G.Adj a b ∧ P a ∧ ¬ P b := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y _ hxy rest ih =>
    by_cases hy : P y
    · obtain ⟨a, b, ha, hb, hab, hPa, hPb⟩ := ih hy hv
      exact ⟨a, b, List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb, hab, hPa, hPb⟩
    · exact ⟨x, y, .head _, List.mem_cons_of_mem x rest.start_mem_support, hxy, hu, hy⟩

private def isGridAdjChain {n : ℕ} : Fin n × Fin n → List (Fin n × Fin n) → Bool
  | _, [] => true
  | u, b :: rest =>
    decide ((u.1 = b.1 ∧ (u.2.val + 1 = b.2.val ∨ b.2.val + 1 = u.2.val)) ∨
      (u.2 = b.2 ∧ (u.1.val + 1 = b.1.val ∨ b.1.val + 1 = u.1.val))) && isGridAdjChain b rest

private lemma exists_walk_of_chain {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∀ (u v : Fin n × Fin n) (l : List (Fin n × Fin n)),
      isGridAdjChain u l = true → (u :: l).getLast (List.cons_ne_nil u l) = v →
      (∀ p ∈ u :: l, p ∈ S) → ∃ w : (rectGridGraph n n).Walk u v, ∀ p ∈ w.support, p ∈ S
  | u, _, [], _, rfl, hmem => ⟨.nil, fun _ hp ↦ hmem _ (by simpa using hp)⟩
  | u, v, b :: rest, hchain, hlast, hmem => by
    simp only [isGridAdjChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
    obtain ⟨w, hw⟩ := exists_walk_of_chain S b v rest hchain.2
      (by simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hlast)
      fun p hp ↦ hmem p (List.mem_cons_of_mem u hp)
    refine ⟨.cons (rectGridGraph_adj_iff.mpr hchain.1) w, fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hp
    exact hp.elim (fun h ↦ h ▸ hmem u (.head _)) (hw p)

private lemma isPPosition_positionalDigraph_pair_invariant {α : Type*} [DecidableEq α] [Finite α]
    {W : Finset α → Prop} {e : α ≃ α} (he : Involutive e) (P : Finset α → Prop)
    (hstep : ∀ S : Finset α, P S → S.map e.toEmbedding = S → ¬ W S →
      (∀ r ∉ S, ¬ W (insert r S)) → ∀ p ∉ S, e p ∉ insert p S ∧
      ((∀ q ∉ insert p S, ¬ W (insert q (insert p S))) →
        P (insert (e p) (insert p S)) ∧
        ∀ r ∉ insert (e p) (insert p S), ¬ W (insert r (insert (e p) (insert p S)))))
    {S0 : Finset α} (hP0 : P S0) (hsym0 : S0.map e.toEmbedding = S0) (hW0 : ¬ W S0)
    (hno0 : ∀ r ∉ S0, ¬ W (insert r S0)) :
    (positionalDigraph W).IsPPosition (wellFounded_flip_positionalDigraph W) S0 := by
  refine isPPosition_positionalDigraph_of_invariant
    (fun S ↦ P S ∧ S.map e.toEmbedding = S ∧ ¬ W S ∧ ∀ r ∉ S, ¬ W (insert r S))
    (fun T ⟨hPT, hsymT, hWT, hnoT⟩ _ p hp ↦ ⟨hnoT p hp, ?_⟩) ⟨hP0, hsym0, hW0, hno0⟩
  by_cases hwin : ∃ q ∉ insert p T, W (insert q (insert p T))
  · exact .inl hwin
  · push Not at hwin; obtain ⟨hp'_not, hrest⟩ := hstep T hPT hsymT hWT hnoT p hp
    obtain ⟨hP', hno'⟩ := hrest hwin
    exact .inr ⟨e p, hp'_not, hwin _ hp'_not, hP', map_insert_pair_of_map_eq he hsymT p,
      hwin _ hp'_not, hno'⟩

end StrategySoundness

section ImpartialTicStrategies

private lemma not_isTicWin_of_card_lt {n : ℕ} {S : Finset (Fin n × Fin n)} (hcard : S.card < n) :
    ¬ IsTicWin n S := fun h ↦ by
  rcases isTicWin_iff.mp h with ⟨r, hr⟩ | ⟨c, hc⟩
  · have := Finset.card_le_card (s := Finset.univ.image (fun x : Fin n ↦ (x, r))) (t := S)
      fun _ hq ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp hq; hx ▸ hr x
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin] at this; omega
  · have := Finset.card_le_card (s := Finset.univ.image (fun y : Fin n ↦ (c, y))) (t := S)
      fun _ hq ↦ let ⟨y, _, hy⟩ := Finset.mem_image.mp hq; hy ▸ hc y
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin] at this; omega

private lemma not_row_full_insert_pair {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hsym : S.map (gridRot180 n).toEmbedding = S) {p r : Fin n × Fin n}
    (hno : ∀ q ∉ insert p S, ¬ IsTicWin n (insert q (insert p S)))
    (hrmem : r ∉ insert p S) (hrot_r_not : gridRot180 n r ∉ insert p S)
    {y : Fin n} (hy_ne_rev : y ≠ p.2.rev ∨ p.2.rev ≠ p.2) :
    ¬ ∀ x : Fin n, (x, y) ∈ insert r (insert (gridRot180 n p) (insert p S)) := fun hy ↦ by
  by_cases hy2 : y = p.2.rev
  · have hp2_ne : p.2.rev ≠ p.2 := hy_ne_rev.resolve_left (not_not.mpr hy2)
    refine hno (gridRot180 n r) hrot_r_not (isTicWin_iff.mpr (.inl ⟨y.rev, fun u ↦ ?_⟩))
    have hu := hy u.rev; simp only [Finset.mem_insert, gridRot180_apply] at hu ⊢
    rcases hu with h1 | h2 | h3 | huS
    · exact .inl (Prod.ext (by rw [← congrArg Prod.fst h1, Fin.rev_rev])
        (by rw [← congrArg Prod.snd h1]))
    · exact .inr (.inl (Prod.ext
        (by simpa [Fin.rev_rev] using congrArg Fin.rev (congrArg Prod.fst h2))
        (by rw [hy2, Fin.rev_rev])))
    · exact absurd (hy2.symm.trans (congrArg Prod.snd h3)) hp2_ne
    · exact .inr (.inr ((mem_symm_iff_of_map_eq hsym (x := (u, y.rev))).mp
        (by simpa [gridRot180_apply] using huS)))
  · refine hno r hrmem (isTicWin_iff.mpr (.inl ⟨y, fun u ↦ ?_⟩))
    have hu := hy u; simp only [Finset.mem_insert, gridRot180_apply] at hu ⊢
    exact hu.elim .inl fun h ↦ h.elim (fun h2 ↦ absurd (congrArg Prod.snd h2) hy2) .inr

private lemma not_col_full_insert_pair {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hsym : S.map (gridRot180 n).toEmbedding = S) {p r : Fin n × Fin n}
    (hno : ∀ q ∉ insert p S, ¬ IsTicWin n (insert q (insert p S)))
    (hrmem : r ∉ insert p S) (hrot_r_not : gridRot180 n r ∉ insert p S)
    {x : Fin n} (hx_ne_rev : x ≠ p.1.rev ∨ p.1.rev ≠ p.1)
    (hx : ∀ y : Fin n, (x, y) ∈ insert r (insert (gridRot180 n p) (insert p S))) : False := by
  let S' := S.map (gridSwap n).toEmbedding
  have hmap_in : ∀ {A : Finset (Fin n × Fin n)} {a : Fin n × Fin n},
      a ∉ A → gridSwap n a ∉ A.map (gridSwap n).toEmbedding := fun ha h ↦
    let ⟨_, hb, hba⟩ := Finset.mem_map.mp h; ha ((gridSwap n).injective hba ▸ hb)
  have hno' : ∀ q' ∉ insert (gridSwap n p) S',
      ¬ IsTicWin n (insert q' (insert (gridSwap n p) S')) := fun q' hq' hw ↦
    hno (gridSwap n q') (fun h ↦ hq' (Finset.map_insert (gridSwap n).toEmbedding p S ▸
      Finset.mem_map.mpr ⟨gridSwap n q', h, by simp⟩)) ((isTicWin_map_gridSwap _).mp <| by
        rw [Finset.map_insert, Finset.map_insert]
        simpa [Equiv.coe_toEmbedding, gridSwap_involutive n q', S'] using hw)
  refine not_row_full_insert_pair (rot180_mem_swap_symm hsym) hno'
    (Finset.map_insert (gridSwap n).toEmbedding p S ▸ hmap_in hrmem)
    (by have h1 := Finset.map_insert (gridSwap n).toEmbedding p S ▸ hmap_in hrot_r_not
        rwa [show gridSwap n (gridRot180 n r) = gridRot180 n (gridSwap n r) by
          simp [gridSwap_apply, gridRot180_apply]] at h1)
    (by simpa [gridSwap_apply] using hx_ne_rev) fun y ↦ ?_
  rcases Finset.mem_insert.mp (hx y) with h1 | h2
  · exact Finset.mem_insert.mpr (.inl (by simpa [gridSwap_apply] using congrArg (gridSwap n) h1))
  · rcases Finset.mem_insert.mp h2 with h2' | h3
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (.inl (by
        simpa [gridSwap_apply, gridRot180_apply] using congrArg (gridSwap n) h2')))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.map_insert
        (gridSwap n).toEmbedding p S ▸ Finset.mem_map.mpr ⟨(x, y), h3, by simp [gridSwap_apply]⟩))

/-- **Even Impartial Tic Strategy** (Section 4): on an even $n \times n$ board, the second player
wins **Impartial Tic** via mirroring across the origin (`gridRot180`), deviating whenever an
opponent move creates a row or column with $n - 1$ tokens. -/
theorem isPPosition_ticDigraph_empty_of_even {n : ℕ} (heven : Even n) :
    (ticDigraph n).IsPPosition (wellFounded_flip_ticDigraph n) ∅ := by
  refine isPPosition_positionalDigraph_congr (ticDigraph_def n) ?_
  by_cases hn0 : n = 0
  · subst hn0; exact Digraph.isPPosition_of_isSink
      (isSink_positionalDigraph_iff.mpr (.inr (by ext ⟨x, _⟩; exact Fin.elim0 x)))
  · have hn2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
    refine isPPosition_positionalDigraph_pair_invariant (gridRot180_involutive n) (fun _ ↦ True)
      (fun T _ hsym _ _ p hp ↦ ?_) trivial (by simp) (not_isTicWin_empty n) fun r _ ↦
        not_isTicWin_of_card_lt ((Finset.card_singleton r).symm ▸ (by omega : 1 < n))
    refine ⟨equiv_notMem_insert_of_ne hsym hp fun heq ↦ fin_rev_ne_self_of_even heven p.1
        (by simpa [gridRot180_apply] using congrArg Prod.fst heq),
      fun hwin ↦ ⟨trivial, fun r hr htic ↦ ?_⟩⟩
    have hrmem : r ∉ insert p T := fun h ↦ hr (Finset.mem_insert_of_mem h)
    have hrot_r := inv_notMem_insert_of_notMem (gridRot180_involutive n) hsym hr
    rcases isTicWin_iff.mp htic with ⟨y, hy⟩ | ⟨x, hx⟩
    · exact not_row_full_insert_pair hsym hwin hrmem hrot_r
        (.inr (fin_rev_ne_self_of_even heven p.2)) hy
    · exact not_col_full_insert_pair hsym hwin hrmem hrot_r
        (.inr (fin_rev_ne_self_of_even heven p.1)) hx

private lemma not_mid_row_full_insert {m : ℕ}
    {T : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))} (hc : (⟨m, by omega⟩, ⟨m, by omega⟩) ∈ T)
    (hsym : T.map (gridRot180 (2 * m + 1)).toEmbedding = T)
    (hnotT : ¬ IsTicWin (2 * m + 1) T) {r : Fin (2 * m + 1) × Fin (2 * m + 1)} :
    ¬ ∀ x : Fin (2 * m + 1), (x, ⟨m, by omega⟩) ∈ insert r T := fun hall ↦ by
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hmid_rev : mid.rev = mid := (fin_rev_eq_self_iff_of_odd mid).mpr rfl
  obtain ⟨u, hu⟩ : ∃ u : Fin (2 * m + 1), (u, mid) ∉ T := by
    by_contra h; push Not at h; exact hnotT (isTicWin_iff.mpr (.inl ⟨mid, h⟩))
  have hur : (u, mid) = r := (Finset.mem_insert.mp (hall u)).resolve_right hu
  rcases Finset.mem_insert.mp (hall u.rev) with h1 | h2
  · exact hu (((fin_rev_eq_self_iff_of_odd u).mp (congrArg Prod.fst (h1.trans hur.symm))) ▸ hc)
  · exact hu ((mem_symm_iff_of_map_eq hsym (x := (u, mid))).mp
      (by simpa [gridRot180_apply, hmid_rev] using h2))

/-- **Odd Impartial Tic Strategy** (Section 4): on an odd $n \times n$ board, the first player
wins **Impartial Tic** by first taking the center square and then mirroring across the origin
(`gridRot180`), deviating whenever an opponent move creates a row or column with $n - 1$ tokens. -/
theorem isNPosition_ticDigraph_empty_of_odd {n : ℕ} (hodd : Odd n) :
    (ticDigraph n).IsNPosition (wellFounded_flip_ticDigraph n) ∅ := by
  obtain ⟨m, rfl⟩ := hodd; let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hmid_rev : mid.rev = mid := (fin_rev_eq_self_iff_of_odd mid).mpr rfl
  have hadj0 : (ticDigraph (2 * m + 1)).Adj ∅ {(mid, mid)} :=
    ticDigraph_adj_iff.mpr ⟨not_isTicWin_empty _, (mid, mid), Finset.notMem_empty _, by ext; simp⟩
  by_cases hm0 : m = 0
  · subst hm0
    exact Digraph.isNPosition_iff.mpr ⟨{(mid, mid)}, hadj0, Digraph.isPPosition_of_isSink
      ((isSink_ticDigraph_iff (by omega)).mpr (isTicWin_iff.mpr
        (.inl ⟨0, fun x ↦ by fin_cases x; simp [mid]⟩)))⟩
  · have hnot2 : ∀ r, ¬ IsTicWin (2 * m + 1) (insert r {(mid, mid)}) := fun r ↦
      not_isTicWin_of_card_lt ((Finset.card_insert_le _ _).trans_lt (by simp; omega))
    refine Digraph.isNPosition_iff.mpr ⟨{(mid, mid)}, hadj0, isPPosition_positionalDigraph_congr
      (ticDigraph_def (2 * m + 1)) (isPPosition_positionalDigraph_pair_invariant
        (gridRot180_involutive (2 * m + 1)) (fun S ↦ (mid, mid) ∈ S)
        (fun T hc hsym _ _ p hp ↦ ?_) (Finset.mem_singleton_self _)
        (finset_map_eq_self_of_forall_mem (gridRot180_involutive (2 * m + 1)) fun x hx ↦ by
          rw [Finset.mem_singleton.mp hx, gridRot180_apply, hmid_rev]
          exact Finset.mem_singleton_self _)
        (fun h ↦ hnot2 (mid, mid) (by simpa using h)) fun r _ ↦ hnot2 r)⟩
    have hp'_not := rot180_notMem_insert_of_odd hc hsym hp
    refine ⟨hp'_not, fun hwin ↦ ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc),
      fun r hr htic ↦ ?_⟩⟩
    let T' := insert (gridRot180 (2 * m + 1) p) (insert p T)
    have hT'sym := map_insert_pair_of_map_eq (gridRot180_involutive (2 * m + 1)) hsym p
    have hT'c : (mid, mid) ∈ T' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
    have hrmem : r ∉ insert p T := fun h ↦ hr (Finset.mem_insert_of_mem h)
    have hrot_r := inv_notMem_insert_of_notMem (gridRot180_involutive (2 * m + 1)) hsym hr
    rcases isTicWin_iff.mp htic with ⟨y, hy⟩ | ⟨x, hx⟩
    · by_cases hy_mid : y = mid
      · exact not_mid_row_full_insert hT'c hT'sym (hwin _ hp'_not) (hy_mid ▸ hy)
      · exact not_row_full_insert_pair hsym hwin hrmem hrot_r
          (if h2 : y = p.2.rev then .inr fun heq ↦ hy_mid
            (h2.trans (heq.trans ((fin_rev_eq_self_iff_of_odd p.2).mp heq))) else .inl h2) hy
    · by_cases hx_mid : x = mid
      · refine not_mid_row_full_insert (Finset.mem_map.mpr
          ⟨(mid, mid), hT'c, by simp [gridSwap_apply, mid]⟩) (rot180_mem_swap_symm hT'sym)
          (fun h ↦ hwin _ hp'_not ((isTicWin_map_gridSwap T').mp h)) (r := r.swap) fun y ↦
          (Finset.mem_insert.mp (hx_mid ▸ hx y)).elim
            (fun h1 ↦ Finset.mem_insert.mpr (.inl (by simpa using congrArg Prod.swap h1)))
            fun h2 ↦ Finset.mem_insert.mpr (.inr
              (Finset.mem_map.mpr ⟨(mid, y), h2, by simp [gridSwap_apply, mid]⟩))
      · exact not_col_full_insert_pair hsym hwin hrmem hrot_r
          (if h1 : x = p.1.rev then .inr fun heq ↦ hx_mid
            (h1.trans (heq.trans ((fin_rev_eq_self_iff_of_odd p.1).mp heq))) else .inl h1) hx

end ImpartialTicStrategies

section EvenImpartialTakStrategy

private lemma adj_same_x_val {n : ℕ} {a b : Fin n × Fin n}
    (h : (rectGridGraph n n).Adj a b) (hne : a.1 ≠ b.1) :
    a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) :=
  (rectGridGraph_adj_iff.mp h).elim (fun ⟨hx, _⟩ ↦ absurd hx hne) id

private lemma adj_same_y_val {n : ℕ} {a b : Fin n × Fin n}
    (h : (rectGridGraph n n).Adj a b) (hne : a.2 ≠ b.2) :
    a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val) :=
  (rectGridGraph_adj_iff.mp h).elim id fun ⟨hy, _⟩ ↦ absurd hy hne

private lemma walk_right_suffix_crossing {m : ℕ} (hm : 1 ≤ m) :
    ∀ {u v : Fin (2 * m) × Fin (2 * m)} (w : (rectGridGraph (2 * m) (2 * m)).Walk u v),
      (∃ z ∈ w.support, z.1.val < m) → m ≤ v.1.val →
      ∃ (y : Fin (2 * m)) (w' : (rectGridGraph (2 * m) (2 * m)).Walk (⟨m, by omega⟩, y) v),
        (∀ q ∈ w'.support, m ≤ q.1.val) ∧ (∀ q ∈ w'.support, q ∈ w.support) := by
  intro u v w; induction w with
  | nil =>
    rintro ⟨z, hz, _⟩ _
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz; omega
  | @cons a b _ hab rest ih =>
    intro hex hc; by_cases hex_rest : ∃ z ∈ rest.support, z.1.val < m
    · obtain ⟨y, w', hge, hsub⟩ := ih hex_rest hc
      exact ⟨y, w', hge, fun q hq ↦ List.mem_cons_of_mem a (hsub q hq)⟩
    · push Not at hex_rest; obtain ⟨z0, hz0, hz0_lt⟩ := hex
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz0
      have ha_lt : a.1.val < m :=
        hz0.elim (fun h ↦ h ▸ hz0_lt) fun h ↦ absurd (hex_rest z0 h) (by omega)
      have hb_ge := hex_rest b rest.start_mem_support
      have ⟨_, _⟩ := adj_same_x_val hab fun h ↦ by have := congrArg Fin.val h; omega
      exact ⟨b.2, rest.copy (Prod.ext (Fin.ext (by dsimp; omega)) rfl) rfl,
        fun q hq ↦ hex_rest q (SimpleGraph.Walk.support_copy _ _ _ ▸ hq),
        fun q hq ↦ List.mem_cons_of_mem a (SimpleGraph.Walk.support_copy _ _ _ ▸ hq)⟩

private def foldLeft {m : ℕ} (p : Fin (2 * m) × Fin (2 * m)) : Fin (2 * m) × Fin (2 * m) :=
  if p.1.val < m then p else gridReflX (2 * m) p

private lemma foldLeft_adj_or_eq {m : ℕ} {u v : Fin (2 * m) × Fin (2 * m)}
    (h : (rectGridGraph (2 * m) (2 * m)).Adj u v) :
    foldLeft u = foldLeft v ∨ (rectGridGraph (2 * m) (2 * m)).Adj (foldLeft u) (foldLeft v) := by
  by_cases hu : u.1.val < m <;> by_cases hv : v.1.val < m <;>
    simp only [foldLeft, hu, hv, ↓reduceIte]
  · exact .inr h
  · have ⟨hy, _⟩ := adj_same_x_val h fun h1 ↦ by have := congrArg Fin.val h1; omega
    rw [gridReflX_apply]; exact .inl (Prod.ext (Fin.ext (by rw [Fin.val_rev]; omega)) hy)
  · have ⟨hy, _⟩ := adj_same_x_val h fun h1 ↦ by have := congrArg Fin.val h1; omega
    rw [gridReflX_apply]; exact .inl (Prod.ext (Fin.ext (by rw [Fin.val_rev]; omega)) hy)
  · exact .inr (rectGridGraph_adj_gridReflX.mpr h)

private lemma exists_walk_foldLeft {m : ℕ} {T : Finset (Fin (2 * m) × Fin (2 * m))}
    (hsym : T.map (gridReflX (2 * m)).toEmbedding = T)
    {r : Fin (2 * m) × Fin (2 * m)} (hr : r.1.val < m)
    {u v : Fin (2 * m) × Fin (2 * m)} (w : (rectGridGraph (2 * m) (2 * m)).Walk u v)
    (hw : ∀ q ∈ w.support, q ∈ insert r T) :
    ∃ w' : (rectGridGraph (2 * m) (2 * m)).Walk (foldLeft u) (foldLeft v),
      ∀ q ∈ w'.support, q ∈ insert r T ∧ q.1.val < m := by
  have hfold : ∀ q ∈ insert r T, foldLeft q ∈ insert r T ∧ (foldLeft q).1.val < m := fun q hq ↦ by
    by_cases hqm : q.1.val < m
    · rw [foldLeft, ite_eq_left hqm]; exact ⟨hq, hqm⟩
    · rw [foldLeft, ite_eq_right hqm]
      exact ⟨Finset.mem_insert_of_mem ((mem_symm_iff_of_map_eq hsym).mpr
        ((Finset.mem_insert.mp hq).resolve_left fun heq ↦ hqm (heq ▸ hr))),
        by simp only [gridReflX_apply, Fin.val_rev]; have := q.1.isLt; omega⟩
  induction w with
  | @nil a =>
    exact ⟨.nil, fun q hq ↦ (by simpa using hq : q = foldLeft a) ▸ hfold a (hw a (.head _))⟩
  | @cons a _ _ hab _ ih =>
    obtain ⟨w', hw'⟩ := ih fun q hq ↦ hw q (List.mem_cons_of_mem a hq)
    rcases foldLeft_adj_or_eq hab with heq | hadj
    · exact ⟨w'.copy heq.symm rfl, fun q hq ↦ hw' q (SimpleGraph.Walk.support_copy _ _ _ ▸ hq)⟩
    · refine ⟨.cons hadj w', fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
      exact hq.elim (fun h ↦ h ▸ hfold a (hw a (.head _))) (hw' q)

private lemma not_isTakWin_insert_reflX_even {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 * m) × Fin (2 * m))} (hsym : S.map (gridReflX (2 * m)).toEmbedding = S)
    {p : Fin (2 * m) × Fin (2 * m)} (hp : p ∉ S)
    (hno : ∀ q ∉ insert p S, ¬ IsTakWin (2 * m) (insert q (insert p S)))
    (r : Fin (2 * m) × Fin (2 * m)) (hr : r ∉ insert (gridReflX (2 * m) p) (insert p S)) :
    ¬ IsTakWin (2 * m) (insert r (insert (gridReflX (2 * m) p) (insert p S))) := by
  let T := insert (gridReflX (2 * m) p) (insert p S)
  have hTsym := map_insert_pair_of_map_eq (gridReflX_involutive (2 * m)) hsym p
  have hp'_not := equiv_notMem_insert_of_ne hsym hp fun heq ↦ fin_rev_ne_self_of_even
    ⟨m, by omega⟩ p.1 (by simpa [gridReflX_apply] using congrArg Prod.fst heq)
  suffices hleft : ∀ r' : Fin (2 * m) × Fin (2 * m), r' ∉ T → r'.1.val < m →
      ¬ IsTakWin (2 * m) (insert r' T) by
    by_cases hrm : r.1.val < m; · exact hleft r hr hrm
    intro hwin
    have hmap : (insert r T).map (gridReflX (2 * m)).toEmbedding =
        insert (gridReflX (2 * m) r) T := by rw [Finset.map_insert, hTsym]; rfl
    exact hleft (gridReflX (2 * m) r) (fun h ↦ hr ((mem_symm_iff_of_map_eq hTsym).mp h))
      (by simp only [gridReflX_apply, Fin.val_rev]; have := r.1.isLt; omega)
      (hmap ▸ (isTakWin_map_gridReflX (insert r T)).mpr hwin)
  intro r' hr' hr'm hwin; rcases isTakWin_iff.mp hwin with hH | hV
  · obtain ⟨u, _, hu0, hv_end, w, hw⟩ := isTakHorizWin_iff_exists_walk.mp hH
    obtain ⟨y, wR, hRge, hRsub⟩ :=
      walk_right_suffix_crossing hm w ⟨u, w.start_mem_support, by omega⟩ (by omega)
    have hR_in_T : ∀ q ∈ wR.support, q ∈ T := fun q hq ↦
      (Finset.mem_insert.mp (hw q (hRsub q hq))).resolve_left fun heq ↦ by
        have := hRge q hq; rw [heq] at this; omega
    obtain ⟨wL, hL_in_T⟩ := exists_walk_map_of_symm (gridReflX (2 * m))
      rectGridGraph_adj_gridReflX hTsym wR.reverse fun q hq ↦
        hR_in_T q (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq; exact hq)
    have hbridge : (rectGridGraph (2 * m) (2 * m)).Adj
        (gridReflX (2 * m) (⟨m, by omega⟩, y)) (⟨m, by omega⟩, y) := by
      rw [rectGridGraph_adj_iff, gridReflX_apply]
      exact .inr ⟨rfl, .inl (by rw [Fin.val_rev]; dsimp; omega)⟩
    refine hno _ hp'_not (isTakWin_iff.mpr (.inl (isTakHorizWin_of_walk_mem
      (by simp only [gridReflX_apply, Fin.val_rev]; omega) hv_end
      (wL.append (.cons hbridge wR)) (walk_append_mem hL_in_T fun q hq ↦ ?_))))
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
    exact hq.elim (fun h ↦ h ▸ (mem_symm_iff_of_map_eq hTsym).mpr
      (hR_in_T _ wR.start_mem_support)) (hR_in_T q)
  · obtain ⟨u, v, hu0, hv_end, w, hw⟩ := isTakVertWin_iff_exists_walk.mp hV
    obtain ⟨wL, hwL⟩ := exists_walk_foldLeft hTsym hr'm w hw
    have hu_y : (foldLeft u).2.val = 0 := by simp only [foldLeft]; split_ifs <;> simpa using hu0
    have hv_y : (foldLeft v).2.val = 2 * m - 1 := by
      simp only [foldLeft]; split_ifs <;> simpa using hv_end
    by_cases hpm : p.1.val < m
    · refine hno r' (fun h ↦ hr' (Finset.mem_insert_of_mem h)) (isTakWin_iff.mpr (.inr
        (isTakVertWin_of_walk_mem hu_y hv_y wL fun q hq ↦ ?_)))
      obtain ⟨hq_in, hq_lt⟩ := hwL q hq
      rcases Finset.mem_insert.mp hq_in with rfl | hqT; · exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hqT with rfl | hq_pS
      · exfalso; simp only [gridReflX_apply, Fin.val_rev] at hq_lt; omega
      · exact Finset.mem_insert_of_mem hq_pS
    · obtain ⟨wR, hsuppR⟩ := exists_walk_map_grid_equiv (gridReflX (2 * m))
        rectGridGraph_adj_gridReflX wL
      refine hno (gridReflX (2 * m) r')
        (inv_notMem_insert_of_notMem (gridReflX_involutive (2 * m)) hsym hr')
        (isTakWin_iff.mpr (.inr (isTakVertWin_of_walk_mem
          (by simpa [gridReflX_apply] using hu_y) (by simpa [gridReflX_apply] using hv_y) wR ?_)))
      intro z hz; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hsuppR ▸ hz)
      obtain ⟨hq_in, hq_lt⟩ := hwL q hq
      rcases Finset.mem_insert.mp hq_in with rfl | hqT; · exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp ((mem_symm_iff_of_map_eq hTsym).mpr hqT) with heq | hq'pS
      · exfalso; have hqp : q = p := by
          simpa [gridReflX_involutive (2 * m) q] using congrArg (gridReflX (2 * m)) heq
        rw [hqp] at hq_lt; omega
      · exact Finset.mem_insert_of_mem hq'pS

/-- **Even Impartial Tak Strategy** (Section 4, Proposition `\ref{prop:strategy for even tak}`):
on an even $n \times n$ board, the second player wins **Impartial Tak** via mirroring across the
vertical centerline (`gridReflX`), deviating whenever an opponent move creates a 1-move win. -/
theorem isPPosition_takDigraph_empty_of_even {n : ℕ} (heven : Even n) :
    (takDigraph n).IsPPosition (wellFounded_flip_takDigraph n) ∅ := by
  by_cases hn0 : n = 0
  · subst hn0; exact isPPosition_positionalDigraph_congr (takDigraph_def 0)
      (Digraph.isPPosition_of_isSink (isSink_positionalDigraph_iff.mpr (.inr (by
        ext ⟨x, _⟩; exact Fin.elim0 x))))
  · obtain ⟨m, hm_eq⟩ := heven; have hn_eq : n = 2 * m := by omega
    subst hn_eq; have hm : 1 ≤ m := by omega
    refine isPPosition_positionalDigraph_congr (takDigraph_def (2 * m))
      (isPPosition_positionalDigraph_pair_invariant (gridReflX_involutive (2 * m)) (fun _ ↦ True)
        (fun T _ hsym _ _ p hp ↦ ⟨equiv_notMem_insert_of_ne hsym hp fun heq ↦
          fin_rev_ne_self_of_even ⟨m, by omega⟩ p.1
            (by simpa [gridReflX_apply] using congrArg Prod.fst heq),
          fun hwin ↦ ⟨trivial, fun r hr ↦ not_isTakWin_insert_reflX_even hm hsym hp hwin r hr⟩⟩)
        trivial (by simp) (not_isTakWin_empty (2 * m)) fun r _ ↦ by
          simpa using not_isTakWin_singleton_of_two_le (n := 2 * m) (by omega) r)

end EvenImpartialTakStrategy

section FiveByFiveImpartialTakStrategy

private def HasTakWinLen (S : Finset (Fin 5 × Fin 5)) (k : ℕ) : Prop :=
  ∃ u v : Fin 5 × Fin 5, ((u.1.val = 0 ∧ v.1.val = 4) ∨ (u.2.val = 0 ∧ v.2.val = 4)) ∧
    ∃ w : (rectGridGraph 5 5).Walk u v, w.IsPath ∧ w.length = k ∧ ∀ p ∈ w.support, p ∈ S

private lemma exists_hasTakWinLen_le_of_walk {S : Finset (Fin 5 × Fin 5)}
    {u v : Fin 5 × Fin 5} (w : (rectGridGraph 5 5).Walk u v) (hw : ∀ p ∈ w.support, p ∈ S)
    (hend : (u.1.val = 0 ∧ v.1.val = 4) ∨ (u.2.val = 0 ∧ v.2.val = 4)) :
    ∃ m ≤ w.length, HasTakWinLen S m :=
  ⟨w.bypass.length, SimpleGraph.Walk.length_bypass_le_length w, u, v, hend, w.bypass,
    SimpleGraph.Walk.bypass_isPath w, rfl,
    fun p hp ↦ hw p (SimpleGraph.Walk.support_bypass_subset_support w hp)⟩

private lemma not_mem_takeUntil_and_dropUntil_of_isPath {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v a b : V} {w : G.Walk u v} (hpath : w.IsPath)
    (ha : a ∈ w.support) (hba : b ≠ a) :
    ¬ (b ∈ (w.takeUntil a ha).support ∧ b ∈ (w.dropUntil a ha).support) := by
  rintro ⟨hb1, hb2⟩; have hnd := hpath.support_nodup
  have hsupp : w.support = (w.takeUntil a ha).support ++ (w.dropUntil a ha).support.tail := by
    conv_lhs => rw [← SimpleGraph.Walk.take_spec w ha]; exact SimpleGraph.Walk.support_append _ _
  rw [hsupp, List.nodup_append] at hnd
  have hhead : (w.dropUntil a ha).support = a :: (w.dropUntil a ha).support.tail := by
    cases w.dropUntil a ha <;> simp
  rw [hhead, List.mem_cons] at hb2; exact hnd.2.2 b hb1 b (hb2.resolve_left hba) rfl

private lemma walk_mem_reverse {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v : V}
    {w : G.Walk u v} (hw : ∀ z ∈ w.support, z ∈ S) : ∀ z ∈ w.reverse.support, z ∈ S :=
  fun z hz ↦ hw z (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hz)

private lemma not_mem_center_or_cardinal_of_not_win {T : Finset (Fin 5 × Fin 5)}
    (hc : ((2 : Fin 5), (2 : Fin 5)) ∈ T) (hsym : T.map (gridRot180 5).toEmbedding = T)
    (hnotT : ¬ IsTakWin 5 T) {r u v : Fin 5 × Fin 5} (hu : u.1.val = 0) (hv : v.1.val = 4)
    {w : (rectGridGraph 5 5).Walk u v} (hpath : w.IsPath) (hw : ∀ z ∈ w.support, z ∈ insert r T)
    {q : Fin 5 × Fin 5} (hq : q ∈ w.support) (hqr : q ≠ r)
    (hqc : q = (2, 2) ∨ (rectGridGraph 5 5).Adj q (2, 2)) : False := by
  obtain ⟨b, hb⟩ : ∃ b : (rectGridGraph 5 5).Walk q (gridRot180 5 q), ∀ z ∈ b.support, z ∈ T := by
    rcases hqc with rfl | hadj
    · exact ⟨SimpleGraph.Walk.nil.copy rfl (by rw [gridRot180_apply]; decide), fun z hz ↦ by
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ hc⟩
    · have hqT : q ∈ T := (Finset.mem_insert.mp (hw q hq)).resolve_left hqr
      have hq'T : gridRot180 5 q ∈ T := (mem_symm_iff_of_map_eq hsym).mpr hqT
      have hadj' : (rectGridGraph 5 5).Adj ((2 : Fin 5), (2 : Fin 5)) (gridRot180 5 q) := by
        simpa [gridRot180_apply] using rectGridGraph_adj_gridRot180.mpr hadj.symm
      exact ⟨.cons hadj (.cons hadj' .nil), fun z hz ↦ by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption⟩
  have hsplit := not_mem_takeUntil_and_dropUntil_of_isPath hpath hq hqr.symm
  by_cases hr1 : r ∈ (w.takeUntil q hq).support
  · have h2T : ∀ z ∈ (w.dropUntil q hq).support, z ∈ T := fun z hz ↦
      (Finset.mem_insert.mp (hw z (SimpleGraph.Walk.support_dropUntil_subset_support w hq
        hz))).resolve_left fun hzr ↦ hsplit ⟨hr1, hzr ▸ hz⟩
    obtain ⟨w2', hw2'⟩ := exists_walk_map_of_symm (gridRot180 5)
      rectGridGraph_adj_gridRot180 hsym (w.dropUntil q hq).reverse (walk_mem_reverse h2T)
    exact hnotT (isTakWin_iff.mpr (.inl (isTakHorizWin_of_walk_mem
      (by simp only [gridRot180_apply, Fin.val_rev]; omega) hv
      ((w2'.append b.reverse).append (w.dropUntil q hq))
      (walk_append_mem (walk_append_mem hw2' (walk_mem_reverse hb)) h2T))))
  · have h1T : ∀ z ∈ (w.takeUntil q hq).support, z ∈ T := fun z hz ↦
      (Finset.mem_insert.mp (hw z (SimpleGraph.Walk.support_takeUntil_subset_support w hq
        hz))).resolve_left fun hzr ↦ hr1 (hzr ▸ hz)
    obtain ⟨w1', hw1'⟩ := exists_walk_map_of_symm (gridRot180 5)
      rectGridGraph_adj_gridRot180 hsym (w.takeUntil q hq).reverse (walk_mem_reverse h1T)
    exact hnotT (isTakWin_iff.mpr (.inl (isTakHorizWin_of_walk_mem
      hu (by simp only [gridRot180_apply, Fin.val_rev]; omega)
      (((w.takeUntil q hq).append b).append w1') (walk_append_mem (walk_append_mem h1T hb) hw1'))))

private lemma exists_subwalk_between {V : Type*} {G : SimpleGraph V}
    {u v a b : V} (w : G.Walk u v) (ha : a ∈ w.support) (hb : b ∈ w.support) :
    ∃ p : G.Walk a b, (∀ z ∈ p.support, z ∈ w.support) ∧
      (p.length < w.length ∨ (a = u ∧ b = v) ∨ (b = u ∧ a = v)) := by
  classical
  have hsub : ∀ {x y : V} (hx : x ∈ w.support) (hy : y ∈ (w.dropUntil x hx).support),
      ∃ p : G.Walk x y, (∀ z ∈ p.support, z ∈ w.support) ∧
        (p.length < w.length ∨ (x = u ∧ y = v)) := fun {x y} hx hy ↦ by
    let w1 := w.takeUntil x hx; let d := w.dropUntil x hx
    let w2 := d.takeUntil y hy; let w3 := d.dropUntil y hy
    have h12 : w1.length + d.length = w.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec w hx]
    have h23 : w2.length + w3.length = d.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec d hy]
    refine ⟨w2, fun z hz ↦ SimpleGraph.Walk.support_dropUntil_subset_support w hx
      (SimpleGraph.Walk.support_takeUntil_subset_support _ hy hz), ?_⟩
    by_cases hlt : w2.length < w.length; · exact .inl hlt
    exact .inr ⟨(SimpleGraph.Walk.eq_of_length_eq_zero (p := w1) (by omega)).symm,
      SimpleGraph.Walk.eq_of_length_eq_zero (p := w3) (by omega)⟩
  have hsplit : ∀ {x y : V} (hx : x ∈ w.support), y ∈ w.support →
      y ∈ (w.takeUntil x hx).support ∨ y ∈ (w.dropUntil x hx).support := fun hx hy ↦ by
    rw [← SimpleGraph.Walk.take_spec w hx, SimpleGraph.Walk.support_append] at hy
    exact (List.mem_append.mp hy).imp id fun h ↦ List.tail_subset _ h
  rcases hsplit ha hb with hb_before | hb_after
  · have ha_after : a ∈ (w.dropUntil b hb).support := (hsplit hb ha).elim (fun ha_before ↦ by
      by_cases hba : b = a; · subst hba; exact SimpleGraph.Walk.start_mem_support _
      have h1 := SimpleGraph.Walk.length_takeUntil_lt_length (p := w.takeUntil a ha) hb_before hba
      have h2 := SimpleGraph.Walk.length_takeUntil_lt_length (p := w.takeUntil b hb)
        ha_before (Ne.symm hba)
      rw [SimpleGraph.Walk.takeUntil_takeUntil] at h1 h2; omega) id
    obtain ⟨p, hsupp, hc⟩ := hsub hb ha_after
    exact ⟨p.reverse, fun z hz ↦ hsupp z (by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hz),
      by rw [SimpleGraph.Walk.length_reverse]; exact hc.elim .inl (.inr ∘ .inr)⟩
  · obtain ⟨p, hsupp, hc⟩ := hsub ha hb_after; exact ⟨p, hsupp, hc.elim .inl (.inr ∘ .inl)⟩

private lemma shortest_horiz_walk_no_y4_or_y0 {S : Finset (Fin 5 × Fin 5)}
    {k : ℕ} (hmin : ∀ m < k, ¬ HasTakWinLen S m)
    {u v : Fin 5 × Fin 5} (hu : u.1.val = 0) (hv : v.1.val = 4)
    {w : (rectGridGraph 5 5).Walk u v} (hlen : w.length = k) (hw : ∀ z ∈ w.support, z ∈ S) :
    (∀ z ∈ w.support, z.2.val ≠ 4) ∨ (∀ z ∈ w.support, z.2.val ≠ 0) := by
  by_contra hboth; rw [not_or] at hboth; push Not at hboth
  obtain ⟨⟨b, hb, hb4⟩, ⟨a, ha, ha0⟩⟩ := hboth
  have hkill : ∀ {x y} (p : (rectGridGraph 5 5).Walk x y), (∀ z ∈ p.support, z ∈ S) →
      p.length < k → ((x.1.val = 0 ∧ y.1.val = 4) ∨ (x.2.val = 0 ∧ y.2.val = 4)) → False :=
    fun p hp hlt hend ↦
      let ⟨m, _, hwm⟩ := exists_hasTakWinLen_le_of_walk p hp hend; hmin m (by omega) hwm
  obtain ⟨p, hpsupp, hlt | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_subwalk_between w ha hb
  · exact hkill p (fun z hz ↦ hw z (hpsupp z hz)) (hlen ▸ hlt) (.inr ⟨ha0, hb4⟩)
  · cases w with | nil => omega | @cons _ y _ hxy rest =>
    exact hkill rest (fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)) (by simp [← hlen])
      ((rectGridGraph_adj_iff.mp hxy).elim (fun ⟨hx, _⟩ ↦ .inl ⟨hx ▸ hu, hv⟩)
        fun ⟨hy, _⟩ ↦ .inr ⟨hy ▸ ha0, hb4⟩)
  · cases w with | nil => omega | @cons _ y _ hxy rest =>
    have hrest : ∀ z ∈ rest.support, z ∈ S := fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)
    exact (rectGridGraph_adj_iff.mp hxy).elim
      (fun ⟨hxf, _⟩ ↦ hkill rest hrest (by simp [← hlen]) (.inl ⟨hxf ▸ hu, hv⟩))
      fun ⟨hyf, _⟩ ↦ hkill rest.reverse (walk_mem_reverse hrest) (by simp [← hlen])
        (.inr ⟨ha0, hyf ▸ hb4⟩)

private lemma walk_crossing_x_five {u v : Fin 5 × Fin 5} (w : (rectGridGraph 5 5).Walk u v)
    {c : ℕ} (hu : u.1.val ≤ c) (hv : c < v.1.val) :
    ∃ a b : Fin 5 × Fin 5, a ∈ w.support ∧ b ∈ w.support ∧ (rectGridGraph 5 5).Adj a b ∧
      a.1.val = c ∧ b.1.val = c + 1 ∧ a.2 = b.2 := by
  obtain ⟨a, b, ha, hb, hab, _, _⟩ :=
    walk_crossing_pred (fun q : Fin 5 × Fin 5 ↦ q.1.val ≤ c) w hu (by omega)
  obtain ⟨hy, _⟩ := adj_same_x_val hab fun h ↦ by have := congrArg Fin.val h; omega
  exact ⟨a, b, ha, hb, hab, by omega, by omega, hy⟩

private lemma walk_crossing_y_five {u v : Fin 5 × Fin 5} (w : (rectGridGraph 5 5).Walk u v)
    {c : ℕ} (hu : u.2.val ≤ c) (hv : c < v.2.val) :
    ∃ a b : Fin 5 × Fin 5, a ∈ w.support ∧ b ∈ w.support ∧ (rectGridGraph 5 5).Adj a b ∧
      a.2.val = c ∧ b.2.val = c + 1 ∧ a.1 = b.1 := by
  obtain ⟨a, b, ha, hb, hab, _, _⟩ :=
    walk_crossing_pred (fun q : Fin 5 × Fin 5 ↦ q.2.val ≤ c) w hu (by omega)
  obtain ⟨hx, _⟩ := adj_same_y_val hab fun h ↦ by have := congrArg Fin.val h; omega
  exact ⟨a, b, ha, hb, hab, by omega, by omega, hx⟩

private lemma shortest_horiz_walk_no_y4_antipodal_free {T : Finset (Fin 5 × Fin 5)}
    (hc : ((2 : Fin 5), (2 : Fin 5)) ∈ T) (hsym : T.map (gridRot180 5).toEmbedding = T)
    (hnotT : ¬ IsTakWin 5 T) {r : Fin 5 × Fin 5}
    {k : ℕ} (hmin : ∀ m < k, ¬ HasTakWinLen (insert r T) m)
    {u v : Fin 5 × Fin 5} (hu : u.1.val = 0) (hv : v.1.val = 4)
    {w : (rectGridGraph 5 5).Walk u v} (hpath : w.IsPath)
    (hw : ∀ z ∈ w.support, z ∈ insert r T) (hno4 : ∀ z ∈ w.support, z.2.val ≠ 4)
    (hlen : w.length = k) :
    ∃ W ⊆ insert r T, IsTakWin 5 W ∧ ∀ z ∈ W, gridRot180 5 z ∉ W := by
  by_cases hfree : ∀ z ∈ w.support, gridRot180 5 z ∉ w.support
  · exact ⟨w.support.toFinset, fun z hz ↦ hw z (List.mem_toFinset.mp hz),
      isTakWin_iff.mpr (.inl (isTakHorizWin_of_walk_mem hu hv w fun _ ↦ List.mem_toFinset.mpr)),
      fun z hz hz' ↦ hfree z (List.mem_toFinset.mp hz) (List.mem_toFinset.mp hz')⟩
  push Not at hfree; obtain ⟨z, hz, hz'⟩ := hfree
  have hno_card : ∀ q ∈ w.support, q ≠ r → q ≠ (2, 2) ∧ ¬ (rectGridGraph 5 5).Adj q (2, 2) :=
    fun q hq hqr ↦
      ⟨fun h ↦ not_mem_center_or_cardinal_of_not_win hc hsym hnotT hu hv hpath hw hq hqr (.inl h),
       fun h ↦ not_mem_center_or_cardinal_of_not_win hc hsym hnotT hu hv hpath hw hq hqr (.inr h)⟩
  have h22_not : ((2 : Fin 5), (2 : Fin 5)) ∉ w.support := fun h22 ↦ by
    by_cases hr22 : ((2 : Fin 5), (2 : Fin 5)) = r
    · exact hnotT (isTakWin_iff.mpr (.inl (isTakHorizWin_of_walk_mem hu hv w fun q hq ↦
        (Finset.mem_insert.mp (hw q hq)).elim (fun h ↦ h ▸ hr22 ▸ hc) id)))
    · exact (hno_card _ h22 hr22).1 rfl
  have hinter : ∀ {q : Fin 5 × Fin 5}, q ∈ w.support →
      (q.1.val = 0 → q = u) ∧ (q.1.val = 4 → q = v) := fun {q} hq ↦ by
    let wt := w.takeUntil q hq; let wd := w.dropUntil q hq
    have hadd : wt.length + wd.length = w.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec w hq]
    refine ⟨fun hq0 ↦ by_contra fun hqu ↦ ?_, fun hq4 ↦ by_contra fun hqv ↦ ?_⟩
    · have : 0 < wt.length := by
        by_contra h0; exact hqu (SimpleGraph.Walk.eq_of_length_eq_zero (p := wt) (by omega)).symm
      obtain ⟨m, _, hwm⟩ := exists_hasTakWinLen_le_of_walk wd
        (fun x hx ↦ hw x (SimpleGraph.Walk.support_dropUntil_subset_support w hq hx))
        (.inl ⟨hq0, hv⟩); exact hmin m (by omega) hwm
    · have : 0 < wd.length := by
        by_contra h0; exact hqv (SimpleGraph.Walk.eq_of_length_eq_zero (p := wd) (by omega))
      obtain ⟨m, _, hwm⟩ := exists_hasTakWinLen_le_of_walk wt
        (fun x hx ↦ hw x (SimpleGraph.Walk.support_takeUntil_subset_support w hq hx))
        (.inl ⟨hu, hq4⟩); exact hmin m (by omega) hwm
  have h02_12 : ((0 : Fin 5), (2 : Fin 5)) ∈ w.support →
      ((1 : Fin 5), (2 : Fin 5)) ∈ w.support := fun h02 ↦ by
    have h02u := (hinter h02).1 rfl
    cases w with | nil => omega | @cons _ y _ hxy rest =>
    have hy : y ∈ (SimpleGraph.Walk.cons hxy rest).support :=
      List.mem_cons_of_mem _ rest.start_mem_support
    obtain ⟨hyf, _⟩ := adj_same_x_val hxy fun h ↦
      hxy.ne ((hinter hy).1 (by rw [← h]; exact hu) |>.symm)
    exact (Prod.ext (Fin.ext (by change y.1.val = 1; omega))
      (hyf.symm.trans (congrArg Prod.snd h02u).symm) : y = (1, 2)) ▸ hy
  have h42_32 : ((4 : Fin 5), (2 : Fin 5)) ∈ w.support →
      ((3 : Fin 5), (2 : Fin 5)) ∈ w.support := fun h42 ↦ by
    have h42v := (hinter h42).2 rfl
    cases hr_w : w.reverse with
    | nil =>
      have := congrArg SimpleGraph.Walk.length hr_w; rw [SimpleGraph.Walk.length_reverse] at this
      have := SimpleGraph.Walk.eq_of_length_eq_zero (p := w) (by simp [this]); omega
    | @cons _ y _ hxy rest =>
      have hy : y ∈ w.support := by
        rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hr_w]
        exact List.mem_cons_of_mem _ rest.start_mem_support
      obtain ⟨hyf, _⟩ := adj_same_x_val hxy fun h ↦
        hxy.ne ((hinter hy).2 (by rw [← h]; exact hv) |>.symm)
      exact (Prod.ext (Fin.ext (by change y.1.val = 3; omega))
        (hyf.symm.trans (congrArg Prod.snd h42v).symm) : y = (3, 2)) ▸ hy
  have hrow2_eq : ∀ q ∈ w.support, q.2.val = 2 →
      q = (0, 2) ∨ q = (4, 2) ∨ q = (1, 2) ∨ q = (3, 2) := fun q hq hq2 ↦ by
    rcases q with ⟨⟨qx, _⟩, ⟨qy, _⟩⟩; simp only at hq2
    rcases (by omega : qx = 0 ∨ qx = 1 ∨ qx = 2 ∨ qx = 3 ∨ qx = 4) with rfl | rfl | rfl | rfl | rfl
    · exact .inl (Prod.ext rfl (Fin.ext hq2))
    · exact .inr (.inr (.inl (Prod.ext rfl (Fin.ext hq2))))
    · exact absurd (by convert hq using 1; exact Prod.ext rfl (Fin.ext hq2.symm)) h22_not
    · exact .inr (.inr (.inr (Prod.ext rfl (Fin.ext hq2))))
    · exact .inr (.inl (Prod.ext rfl (Fin.ext hq2)))
  have h12_or_32_eq_r : ∀ q ∈ w.support, (q = (1, 2) ∨ q = (3, 2)) → q = r := fun q hq hq13 ↦ by
    by_contra hqr; rcases hq13 with rfl | rfl <;> exact (hno_card _ hq hqr).2 (by decide)
  have hhas_r12_or_32 : r = (1, 2) ∨ r = (3, 2) := by
    by_contra hnot_r; push Not at hnot_r
    have hno_row2 : ∀ q ∈ w.support, q.2.val ≠ 2 := fun q hq hq2 ↦ by
      rcases hrow2_eq q hq hq2 with rfl | rfl | rfl | rfl
      · exact hnot_r.1 (h12_or_32_eq_r (1, 2) (h02_12 hq) (.inl rfl)).symm
      · exact hnot_r.2 (h12_or_32_eq_r (3, 2) (h42_32 hq) (.inr rfl)).symm
      · exact hnot_r.1 (h12_or_32_eq_r (1, 2) hq (.inl rfl)).symm
      · exact hnot_r.2 (h12_or_32_eq_r (3, 2) hq (.inr rfl)).symm
    have hside : ∀ {a b : Fin 5 × Fin 5} (p : (rectGridGraph 5 5).Walk a b),
        (∀ q ∈ p.support, q.2.val ≠ 2) → (a.2.val < 2 ↔ b.2.val < 2) := fun p hp ↦ by
      induction p with | nil => rfl | @cons x y _ hxy rest ih =>
      have := hp x (.head _); have := hp y (List.mem_cons_of_mem x rest.start_mem_support)
      refine (?_ : x.2.val < 2 ↔ y.2.val < 2).trans
        (ih fun q hq ↦ hp q (List.mem_cons_of_mem x hq))
      rcases rectGridGraph_adj_iff.mp hxy with ⟨_, _ | _⟩ | ⟨hyf, _⟩ <;> [omega; omega; rw [hyf]]
    have hzz' := (hside (w.takeUntil z hz) fun q hq ↦
        hno_row2 q (SimpleGraph.Walk.support_takeUntil_subset_support w hz hq)).symm.trans
      (hside (w.takeUntil (gridRot180 5 z) hz') fun q hq ↦
        hno_row2 q (SimpleGraph.Walk.support_takeUntil_subset_support w hz' hq))
    have := hno_row2 z hz
    simp only [gridRot180_apply, Fin.val_rev] at hzz'; have := z.2.isLt; omega
  have hcol2_only : ∀ q ∈ w.support, q.1.val = 2 → q = (2, 0) := fun q hq hq1 ↦ by
    have hq4 := hno4 q hq; rcases q with ⟨⟨qx, _⟩, ⟨qy, _⟩⟩; simp only at hq1 hq4
    rcases (by omega : qy = 0 ∨ qy = 1 ∨ qy = 2 ∨ qy = 3) with rfl | rfl | rfl | rfl
    · exact Prod.ext (Fin.ext hq1) rfl
    · exact absurd (by convert hq using 1; exact Prod.ext (Fin.ext hq1.symm) rfl) fun h ↦
        (hno_card (2, 1) h (by rcases hhas_r12_or_32 with rfl | rfl <;> decide)).2 (by decide)
    · exact absurd (by convert hq using 1; exact Prod.ext (Fin.ext hq1.symm) rfl) h22_not
    · exact absurd (by convert hq using 1; exact Prod.ext (Fin.ext hq1.symm) rfl) fun h ↦
        (hno_card (2, 3) h (by rcases hhas_r12_or_32 with rfl | rfl <;> decide)).2 (by decide)
  obtain ⟨aL, bL, haL, hbL, _, haL1, hbL2, hyL⟩ :=
    walk_crossing_x_five w (c := 1) (by omega) (by omega)
  obtain ⟨aR, bR, haR, hbR, _, haR2, hbR3, hyR⟩ :=
    walk_crossing_x_five w (c := 2) (by omega) (by omega)
  obtain ⟨c, hc_mem, _⟩ : ∃ c ∈ w.support, c.2.val = 3 := by
    have := hno4 z hz; have := hno4 (gridRot180 5 z) hz'; have := z.2.isLt
    have : (gridRot180 5 z).2.val = 4 - z.2.val := by simp [gridRot180_apply, Fin.val_rev]
    by_cases hz3 : z.2.val = 3; · exact ⟨z, hz, hz3⟩
    by_cases hz1 : z.2.val = 1; · exact ⟨gridRot180 5 z, hz', by omega⟩
    exfalso
    have hboth : ((1 : Fin 5), (2 : Fin 5)) ∈ w.support ∧
        ((3 : Fin 5), (2 : Fin 5)) ∈ w.support := by
      rcases hrow2_eq z hz (by omega) with rfl | rfl | rfl | rfl
      · exact ⟨h02_12 hz, h42_32 (by simpa [gridRot180_apply] using hz')⟩
      · exact ⟨h02_12 (by simpa [gridRot180_apply] using hz'), h42_32 hz⟩
      · exact ⟨hz, by simpa [gridRot180_apply] using hz'⟩
      · exact ⟨by simpa [gridRot180_apply] using hz', hz⟩
    exact absurd ((h12_or_32_eq_r (1, 2) hboth.1 (.inl rfl)).trans
      (h12_or_32_eq_r (3, 2) hboth.2 (.inr rfl)).symm) (by decide)
  obtain ⟨p20c, hp20c, -⟩ := exists_subwalk_between w ((hcol2_only bL hbL hbL2) ▸ hbL) hc_mem
  have hrow2_eq_r : ∀ {a b : Fin 5 × Fin 5}, a ∈ w.support → b ∈ w.support →
      (rectGridGraph 5 5).Adj a b → a.2.val = 2 → b.2.val ≠ 2 → a = r :=
    fun {a b} ha hb hab ha2 hb2 ↦ by
      rcases hrow2_eq a ha ha2 with rfl | rfl | rfl | rfl
      · exact absurd ((adj_same_y_val hab (fun h ↦ hb2 (by rw [← h]; rfl))).1) fun hxf ↦
          hab.ne ((hinter ha).1 rfl |>.trans ((hinter hb).1 (by rw [← hxf]; rfl)).symm)
      · exact absurd ((adj_same_y_val hab (fun h ↦ hb2 (by rw [← h]; rfl))).1) fun hxf ↦
          hab.ne ((hinter ha).2 rfl |>.trans ((hinter hb).2 (by rw [← hxf]; rfl)).symm)
      · exact h12_or_32_eq_r (1, 2) ha (.inl rfl)
      · exact h12_or_32_eq_r (3, 2) ha (.inr rfl)
  obtain ⟨aD, bD, haD, hbD, habD, haD1, hbD2, hxD⟩ :=
    walk_crossing_y_five p20c (c := 1) (by decide) (by omega)
  obtain ⟨aU, bU, haU, hbU, habU, haU2, hbU3, hxU⟩ :=
    walk_crossing_y_five p20c (c := 2) (by decide) (by omega)
  have h10T : ((1 : Fin 5), (0 : Fin 5)) ∈ T := (Finset.mem_insert.mp (hw _
    ((by rw [hcol2_only bL hbL hbL2] at hyL; exact Prod.ext (Fin.ext haL1) hyL : aL = (1, 0)) ▸
      haL))).resolve_left (by rcases hhas_r12_or_32 with rfl | rfl <;> decide)
  have h30T : ((3 : Fin 5), (0 : Fin 5)) ∈ T := (Finset.mem_insert.mp (hw _
    ((by rw [hcol2_only aR haR haR2] at hyR; exact Prod.ext (Fin.ext hbR3) hyR.symm : bR = (3, 0)) ▸
      hbR))).resolve_left (by rcases hhas_r12_or_32 with rfl | rfl <;> decide)
  have h14T : ((1 : Fin 5), (4 : Fin 5)) ∈ T := by
    simpa [gridRot180_apply] using (mem_symm_iff_of_map_eq hsym).mpr h30T
  have h34T : ((3 : Fin 5), (4 : Fin 5)) ∈ T := by
    simpa [gridRot180_apply] using (mem_symm_iff_of_map_eq hsym).mpr h10T
  refine ⟨Finset.univ.image (fun y : Fin 5 ↦ (r.1, y)), fun q hq ↦ ?_,
    isTakWin_iff.mpr (.inr (isTakVertWin_of_mem_col (by omega) r.1 fun y ↦
      Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)), fun q hq hq' ↦ ?_⟩
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq; fin_cases y
    · rcases hhas_r12_or_32 with rfl | rfl <;> exact Finset.mem_insert_of_mem (by assumption)
    · have haD' : aD = (r.1, 1) := by
        rw [hrow2_eq_r (hp20c bD hbD) (hp20c aD haD) habD.symm hbD2 (by omega)] at hxD
        exact Prod.ext hxD (Fin.ext haD1)
      exact hw _ (haD' ▸ hp20c aD haD)
    · rcases hhas_r12_or_32 with rfl | rfl <;> exact Finset.mem_insert_self _ _
    · have hbU' : bU = (r.1, 3) := by
        rw [hrow2_eq_r (hp20c aU haU) (hp20c bU hbU) habU haU2 (by omega)] at hxU
        exact Prod.ext hxU.symm (Fin.ext hbU3)
      exact hw _ (hbU' ▸ hp20c bU hbU)
    · rcases hhas_r12_or_32 with rfl | rfl <;> exact Finset.mem_insert_of_mem (by assumption)
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq; obtain ⟨y', _, hy'⟩ := Finset.mem_image.mp hq'
    have hfst := congrArg Prod.fst hy'; rw [gridRot180_apply] at hfst
    rcases hhas_r12_or_32 with rfl | rfl <;> simp at hfst

private lemma exists_antipodal_free_takWin_five_via (e : Fin 5 × Fin 5 ≃ Fin 5 × Fin 5)
    (he : Involutive e) (hrot : ∀ a, e (gridRot180 5 a) = gridRot180 5 (e a))
    (hadj : ∀ {u v}, (rectGridGraph 5 5).Adj (e u) (e v) ↔ (rectGridGraph 5 5).Adj u v)
    (hwin_e : ∀ W, IsTakWin 5 (W.map e.toEmbedding) ↔ IsTakWin 5 W) (hc22 : e (2, 2) = (2, 2))
    (hend : ∀ u v : Fin 5 × Fin 5,
      ((u.1.val = 0 ∧ v.1.val = 4) ∨ (u.2.val = 0 ∧ v.2.val = 4)) →
      ((e u).1.val = 0 ∧ (e v).1.val = 4) ∨ ((e u).2.val = 0 ∧ (e v).2.val = 4) ∨
      ((e v).1.val = 0 ∧ (e u).1.val = 4) ∨ ((e v).2.val = 0 ∧ (e u).2.val = 4))
    {A : Finset (Fin 5 × Fin 5)} {q : Fin 5 × Fin 5} {k : ℕ}
    (hcA : ((2 : Fin 5), (2 : Fin 5)) ∈ A) (hsymA : A.map (gridRot180 5).toEmbedding = A)
    (hnotA : ¬ IsTakWin 5 A) (hminA : ∀ m < k, ¬ HasTakWinLen (insert q A) m)
    {u v : Fin 5 × Fin 5} {w : (rectGridGraph 5 5).Walk u v} (hp : w.IsPath) (hlen : w.length = k)
    (hw : ∀ z ∈ w.support, z ∈ insert q A)
    (hcont : ∀ {A' : Finset (Fin 5 × Fin 5)} {q' : Fin 5 × Fin 5},
      ((2 : Fin 5), (2 : Fin 5)) ∈ A' → A'.map (gridRot180 5).toEmbedding = A' → ¬ IsTakWin 5 A' →
      (∀ m < k, ¬ HasTakWinLen (insert q' A') m) →
      ∀ (w' : (rectGridGraph 5 5).Walk (e u) (e v)), w'.IsPath → w'.length = k →
        (∀ z ∈ w'.support, z ∈ insert q' A') → (∀ z ∈ w'.support, ∃ a ∈ w.support, e a = z) →
      ∃ W ⊆ insert q' A', IsTakWin 5 W ∧ ∀ z ∈ W, gridRot180 5 z ∉ W) :
    ∃ W ⊆ insert q A, IsTakWin 5 W ∧ ∀ z ∈ W, gridRot180 5 z ∉ W := by
  have hmem_inv : ∀ {a : Fin 5 × Fin 5},
      a ∈ insert (e q) (A.map e.toEmbedding) → e a ∈ insert q A := fun {a} h ↦
    let ⟨b, hb, hba⟩ := Finset.mem_map.mp (Finset.map_insert e.toEmbedding q A ▸ h)
    (by simpa [he b] using congrArg e hba.symm : e a = b) ▸ hb
  have hsym' : (A.map e.toEmbedding).map (gridRot180 5).toEmbedding = A.map e.toEmbedding :=
    finset_map_eq_self_of_forall_mem (gridRot180_involutive 5) fun _ hz ↦
      let ⟨a, ha, hae⟩ := Finset.mem_map.mp hz
      hae ▸ Finset.mem_map.mpr ⟨gridRot180 5 a, (mem_symm_iff_of_map_eq hsymA).mpr ha, hrot a⟩
  have hmin' : ∀ m < k, ¬ HasTakWinLen (insert (e q) (A.map e.toEmbedding)) m := by
    intro m hm ⟨u', v', hend', w', hp', hl', hw'⟩
    obtain ⟨w'', hp'', hl'', hw''⟩ := exists_path_map_grid_equiv e hadj hp'
    have hmem : ∀ z ∈ w''.support, z ∈ insert q A := fun z hz ↦
      let ⟨a, ha, hae⟩ := hw'' z hz; hae ▸ hmem_inv (hw' a ha)
    refine hminA m hm ?_; rcases hend u' v' hend' with h1 | h2 | h3 | h4
    · exact ⟨e u', e v', .inl h1, w'', hp'', hl''.trans hl', hmem⟩
    · exact ⟨e u', e v', .inr h2, w'', hp'', hl''.trans hl', hmem⟩
    · exact ⟨e v', e u', .inl h3, w''.reverse, hp''.reverse,
        by rw [SimpleGraph.Walk.length_reverse, hl'', hl'], walk_mem_reverse hmem⟩
    · exact ⟨e v', e u', .inr h4, w''.reverse, hp''.reverse,
        by rw [SimpleGraph.Walk.length_reverse, hl'', hl'], walk_mem_reverse hmem⟩
  obtain ⟨w', hp', hl', hw'⟩ := exists_path_map_grid_equiv e hadj hp
  obtain ⟨W', hW'sub, hW'win, hW'af⟩ := hcont
    (Finset.mem_map.mpr ⟨(2, 2), hcA, hc22⟩) hsym' (fun h ↦ hnotA ((hwin_e A).mp h))
    hmin' w' hp' (hl'.trans hlen) (fun z hz ↦
      let ⟨a, ha, hae⟩ := hw' z hz
      hae ▸ Finset.map_insert e.toEmbedding q A ▸ Finset.mem_map.mpr ⟨a, hw a ha, rfl⟩) hw'
  refine ⟨W'.map e.toEmbedding, fun z hz ↦ ?_, (hwin_e W').mpr hW'win, fun z hz hz' ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz; exact hmem_inv (hW'sub ha)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz; obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hz'
    have hab : gridRot180 5 a = b := by
      have := congrArg e hba; rw [Equiv.coe_toEmbedding, hrot, he, he] at this; exact this.symm
    exact hW'af a ha (hab ▸ hb)

private lemma exists_antipodal_free_takWin_five {T : Finset (Fin 5 × Fin 5)}
    (hc : ((2 : Fin 5), (2 : Fin 5)) ∈ T) (hsym : T.map (gridRot180 5).toEmbedding = T)
    (hnotT : ¬ IsTakWin 5 T) {r : Fin 5 × Fin 5} (hwin : IsTakWin 5 (insert r T)) :
    ∃ W ⊆ insert r T, IsTakWin 5 W ∧ ∀ z ∈ W, gridRot180 5 z ∉ W := by
  classical
  have hex : ∃ k : ℕ, HasTakWinLen (insert r T) k := (isTakWin_iff.mp hwin).elim
    (fun hH ↦ let ⟨u, v, hu, hv, w, hp, hw⟩ := isTakHorizWin_iff_exists_isPath.mp hH
      ⟨w.length, u, v, .inl ⟨hu, hv⟩, w, hp, rfl, hw⟩)
    (fun hV ↦ let ⟨u, v, hu, hv, w, hp, hw⟩ := isTakVertWin_iff_exists_isPath.mp hV
      ⟨w.length, u, v, .inr ⟨hu, hv⟩, w, hp, rfl, hw⟩)
  let k := Nat.find hex
  have hhoriz : ∀ {A : Finset (Fin 5 × Fin 5)} {q : Fin 5 × Fin 5},
      ((2 : Fin 5), (2 : Fin 5)) ∈ A → A.map (gridRot180 5).toEmbedding = A → ¬ IsTakWin 5 A →
      (∀ m < k, ¬ HasTakWinLen (insert q A) m) →
      ∀ {u v : Fin 5 × Fin 5} (hu : u.1.val = 0) (hv : v.1.val = 4)
        {w : (rectGridGraph 5 5).Walk u v}, w.IsPath → w.length = k →
        (∀ z ∈ w.support, z ∈ insert q A) →
      ∃ W ⊆ insert q A, IsTakWin 5 W ∧ ∀ z ∈ W, gridRot180 5 z ∉ W := by
    intro A q hcA hsymA hnotA hminA u v hu hv w hpath hlen hw
    rcases shortest_horiz_walk_no_y4_or_y0 hminA hu hv hlen hw with hno4 | hno0
    · exact shortest_horiz_walk_no_y4_antipodal_free hcA hsymA hnotA hminA hu hv hpath hw hno4 hlen
    · refine exists_antipodal_free_takWin_five_via (gridReflY 5) (gridReflY_involutive 5)
        (fun a ↦ by simp [gridReflY_apply, gridRot180_apply]) rectGridGraph_adj_gridReflY
        isTakWin_map_gridReflY (by rw [gridReflY_apply]; decide)
        (fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨by simpa using h1, by simpa using h2⟩)
          fun ⟨h1, h2⟩ ↦ .inr (.inr (.inr
            ⟨by simp [gridReflY_apply, Fin.val_rev]; omega,
             by simp [gridReflY_apply, Fin.val_rev]; omega⟩)))
        hcA hsymA hnotA hminA hpath hlen hw
        fun hcB hsymB hnotB hminB _ hpB hlB hwB hsup ↦
          shortest_horiz_walk_no_y4_antipodal_free hcB hsymB hnotB hminB
            (by simpa [gridReflY_apply] using hu) (by simpa [gridReflY_apply] using hv)
            hpB hwB (fun z hz ↦ by
              obtain ⟨a, ha, rfl⟩ := hsup z hz
              have := hno0 a ha; have := a.2.isLt; simp [gridReflY_apply, Fin.val_rev]; omega) hlB
  obtain ⟨u, v, ⟨hu, hv⟩ | ⟨hu, hv⟩, w, hpath, hlen, hw⟩ := Nat.find_spec hex
  · exact hhoriz hc hsym hnotT (fun m hm ↦ Nat.find_min hex hm) hu hv hpath hlen hw
  · refine exists_antipodal_free_takWin_five_via (gridSwap 5) (gridSwap_involutive 5)
      (fun a ↦ by simp [gridSwap_apply, gridRot180_apply])
      rectGridGraph_adj_gridSwap isTakWin_map_gridSwap (by rw [gridSwap_apply]; decide)
      (fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr (.inl ⟨by simpa using h1, by simpa using h2⟩))
        (fun ⟨h1, h2⟩ ↦ .inl ⟨by simpa using h1, by simpa using h2⟩))
      hc hsym hnotT (fun m hm ↦ Nat.find_min hex hm) hpath hlen hw
      fun hcB hsymB hnotB hminB _ hpB hlB hwB _ ↦
        hhoriz hcB hsymB hnotB hminB (by simpa [gridSwap_apply] using hu)
          (by simpa [gridSwap_apply] using hv) hpB hlB hwB

private lemma not_isTakWin_insert_rot180_five {S : Finset (Fin 5 × Fin 5)}
    (hc : ((2 : Fin 5), (2 : Fin 5)) ∈ S) (hsym : S.map (gridRot180 5).toEmbedding = S)
    {p : Fin 5 × Fin 5} (hp : p ∉ S)
    (hno : ∀ q ∉ insert p S, ¬ IsTakWin 5 (insert q (insert p S)))
    (r : Fin 5 × Fin 5) (hr : r ∉ insert (gridRot180 5 p) (insert p S)) :
    ¬ IsTakWin 5 (insert r (insert (gridRot180 5 p) (insert p S))) := fun hwin ↦ by
  have hTsym := map_insert_pair_of_map_eq (gridRot180_involutive 5) hsym p
  have hTc : ((2 : Fin 5), (2 : Fin 5)) ∈ insert (gridRot180 5 p) (insert p S) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
  have hp'_not := rot180_notMem_insert_of_odd (m := 2) hc hsym hp
  obtain ⟨W, hWsub, hWwin, hWaf⟩ :=
    exists_antipodal_free_takWin_five hTc hTsym (hno _ hp'_not) hwin
  by_cases hp'W : gridRot180 5 p ∈ W
  · refine hno (gridRot180 5 r) (inv_notMem_insert_of_notMem (gridRot180_involutive 5) hsym hr)
      (((isTakWin_map_gridRot180 W).mpr hWwin).mono fun z hz ↦ ?_)
    obtain ⟨a, haW, rfl⟩ := Finset.mem_map.mp hz
    rcases Finset.mem_insert.mp (hWsub haW) with rfl | h1
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · rw [Equiv.coe_toEmbedding, gridRot180_involutive 5 p]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp h2 with rfl | haS
        · exact absurd hp'W (hWaf a haW)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((mem_symm_iff_of_map_eq hsym).mpr haS))
  · exact hno r (fun h ↦ hr (Finset.mem_insert_of_mem h)) (hWwin.mono fun a haW ↦
      (Finset.mem_insert.mp (hWsub haW)).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
        fun haT ↦ Finset.mem_insert_of_mem ((Finset.mem_insert.mp haT).resolve_left
          fun h ↦ hp'W (h ▸ haW)))

/-- **$5 \times 5$ Impartial Tak Strategy** (Section 4, Proposition
`\ref{prop:strategy for odd tak}`): on the $5 \times 5$ board, the first player wins
**Impartial Tak** by first taking the center square `(2, 2)` and then mirroring across the origin
(`gridRot180`), deviating whenever an opponent move creates a 1-move win. -/
theorem isNPosition_takDigraph_five_empty :
    (takDigraph 5).IsNPosition (wellFounded_flip_takDigraph 5) ∅ := by
  have hadj0 : (takDigraph 5).Adj ∅ {((2 : Fin 5), (2 : Fin 5))} :=
    takDigraph_adj_iff.mpr ⟨not_isTakWin_empty 5, (2, 2), Finset.notMem_empty _, by ext; simp⟩
  refine Digraph.isNPosition_iff.mpr ⟨{(2, 2)}, hadj0, isPPosition_positionalDigraph_congr
    (takDigraph_def 5) (isPPosition_positionalDigraph_pair_invariant (gridRot180_involutive 5)
      (fun S ↦ ((2 : Fin 5), (2 : Fin 5)) ∈ S)
      (fun T hc hsym _ _ p hp ↦ ⟨rot180_notMem_insert_of_odd (m := 2) hc hsym hp, fun hwin ↦
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc),
          fun r hr ↦ not_isTakWin_insert_rot180_five hc hsym hp hwin r hr⟩⟩)
      (Finset.mem_singleton_self _)
      (finset_map_eq_self_of_forall_mem (gridRot180_involutive 5) fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx, gridRot180_apply]; decide)
      (not_isTakWin_singleton_of_two_le (by omega) _) fun r _ ↦
        not_isTakWin_of_componentTag (fun _ ↦ ()) (fun _ _ _ _ _ ↦ rfl) fun u hu v hv _ ↦ ?_)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  refine ⟨?_, ?_⟩ <;> rintro ⟨h0, h4⟩ <;>
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at h0 h4 <;> omega

end FiveByFiveImpartialTakStrategy

section WrongMirroringCounterexamples

/-- Anti-diagonal reflection `(x, y) ↦ (y.rev, x.rev)` across `x + y = n` in Figure 9(d). -/
def gridAntiDiag (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n := (gridSwap n).trans (gridRot180 n)

/-- Definitional unfolding of `gridAntiDiag`. -/
lemma gridAntiDiag_def (n : ℕ) : gridAntiDiag n = (gridSwap n).trans (gridRot180 n) := by rfl

/-- Evaluation of `gridAntiDiag`. -/
@[simp, grind =] theorem gridAntiDiag_apply {n : ℕ} (p : Fin n × Fin n) :
    gridAntiDiag n p = (p.2.rev, p.1.rev) := by
  rw [gridAntiDiag_def, Equiv.trans_apply, gridSwap_apply, gridRot180_apply]; rfl

/-- Figure 9(a) counterexample on $4 \times 4$: origin-symmetric (`gridRot180`) and non-winning,
yet admitting the immediate vertical Tak win `(2, 1)`. -/
def takWrongEvenOrigin : Finset (Fin 4 × Fin 4) := {(1, 0), (1, 1), (2, 2), (2, 3)}

/-- Definitional unfolding of `takWrongEvenOrigin`. -/
lemma takWrongEvenOrigin_def :
    takWrongEvenOrigin = ({(1, 0), (1, 1), (2, 2), (2, 3)} : Finset (Fin 4 × Fin 4)) := by rfl

/-- `takWrongEvenOrigin` is symmetric about the origin (`gridRot180 4`). -/
theorem takWrongEvenOrigin_symm :
    takWrongEvenOrigin.map (gridRot180 4).toEmbedding = takWrongEvenOrigin := by
  rw [takWrongEvenOrigin_def]
  exact finset_map_eq_self_of_forall_mem (gridRot180_involutive 4) fun x hx ↦ by
    rw [gridRot180_apply]; revert x hx; decide

/-- `takWrongEvenOrigin` is not a Tak win on `4 × 4`. -/
theorem not_isTakWin_takWrongEvenOrigin : ¬ IsTakWin 4 takWrongEvenOrigin := by
  rw [takWrongEvenOrigin_def]
  exact not_isTakWin_of_componentTag (fun p : Fin 4 × Fin 4 ↦ p.1.val < 2)
    (by decide) (by decide)

/-- `takWrongEvenOrigin` admits an immediate 1-move vertical Tak win at `(2, 1)`. -/
theorem isTakWin_insert_takWrongEvenOrigin :
    IsTakWin 4 (insert ((2 : Fin 4), (1 : Fin 4)) takWrongEvenOrigin) := by
  rw [takWrongEvenOrigin_def, isTakWin_iff]
  obtain ⟨w, hw⟩ := exists_walk_of_chain
    (insert ((2 : Fin 4), (1 : Fin 4)) {(1, 0), (1, 1), (2, 2), (2, 3)}) (1, 0) (2, 3)
    [(1, 1), (2, 1), (2, 2), (2, 3)] (by decide) rfl (by decide)
  exact .inr (isTakVertWin_of_walk_mem rfl rfl w hw)

/-- Figure 9(b) counterexample on $5 \times 5$: contains `(2, 2)`, is `gridReflY 5`-symmetric, and
is non-winning, yet admits an immediate vertical Tak win at `(0, 2)`. -/
def takWrongOddCenterline : Finset (Fin 5 × Fin 5) := {(0, 0), (0, 1), (2, 2), (0, 3), (0, 4)}

/-- Definitional unfolding of `takWrongOddCenterline`. -/
lemma takWrongOddCenterline_def : takWrongOddCenterline =
    ({(0, 0), (0, 1), (2, 2), (0, 3), (0, 4)} : Finset (Fin 5 × Fin 5)) := by rfl

/-- `takWrongOddCenterline` contains the center `(2, 2)` and is `gridReflY 5`-symmetric. -/
theorem takWrongOddCenterline_symm : ((2 : Fin 5), (2 : Fin 5)) ∈ takWrongOddCenterline ∧
    takWrongOddCenterline.map (gridReflY 5).toEmbedding = takWrongOddCenterline := by
  rw [takWrongOddCenterline_def]
  exact ⟨by decide, finset_map_eq_self_of_forall_mem (gridReflY_involutive 5) fun x hx ↦ by
    rw [gridReflY_apply]; revert x hx; decide⟩

/-- `takWrongOddCenterline` is not a Tak win on `5 × 5`. -/
theorem not_isTakWin_takWrongOddCenterline : ¬ IsTakWin 5 takWrongOddCenterline := by
  rw [takWrongOddCenterline_def]
  exact not_isTakWin_of_componentTag (fun p : Fin 5 × Fin 5 ↦ p.2.val < 2)
    (by decide) (by decide)

/-- `takWrongOddCenterline` admits an immediate 1-move vertical Tak win at `(0, 2)`. -/
theorem isTakWin_insert_takWrongOddCenterline :
    IsTakWin 5 (insert ((0 : Fin 5), (2 : Fin 5)) takWrongOddCenterline) := by
  rw [takWrongOddCenterline_def, isTakWin_iff]
  exact .inr (isTakVertWin_of_mem_col (by omega) 0 fun y ↦ by fin_cases y <;> decide)

/-- Figure 9(c) counterexample on $7 \times 7$: contains `(3, 3)`, is `gridRot180 7`-symmetric, and
is non-winning, yet admits an immediate vertical Tak win at `(1, 3)` even though before the marked
mirroring reply `(4, 6)` no 1-move win existed. -/
def takWrongOddOrigin : Finset (Fin 7 × Fin 7) :=
  {(3, 3), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 0), (1, 2), (5, 2),
    (5, 4), (1, 4), (1, 5), (2, 5), (3, 5), (4, 5), (5, 5), (4, 6)}

/-- Definitional unfolding of `takWrongOddOrigin`. -/
lemma takWrongOddOrigin_def : takWrongOddOrigin =
    ({(3, 3), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 0), (1, 2), (5, 2), (5, 4), (1, 4),
      (1, 5), (2, 5), (3, 5), (4, 5), (5, 5), (4, 6)} : Finset (Fin 7 × Fin 7)) := by rfl

/-- `takWrongOddOrigin` contains the center `(3, 3)` and is `gridRot180 7`-symmetric. -/
theorem takWrongOddOrigin_symm : ((3 : Fin 7), (3 : Fin 7)) ∈ takWrongOddOrigin ∧
    takWrongOddOrigin.map (gridRot180 7).toEmbedding = takWrongOddOrigin := by
  rw [takWrongOddOrigin_def]
  exact ⟨by decide, finset_map_eq_self_of_forall_mem (gridRot180_involutive 7) fun x hx ↦ by
    rw [gridRot180_apply]; revert x hx; decide⟩

/-- `takWrongOddOrigin` is not a Tak win on `7 × 7`. -/
theorem not_isTakWin_takWrongOddOrigin : ¬ IsTakWin 7 takWrongOddOrigin := by
  rw [takWrongOddOrigin_def]
  exact not_isTakWin_of_componentTag (fun p : Fin 7 × Fin 7 ↦ p.2.val < 3)
    (by decide) (by decide)

/-- Removing the marked mirroring reply `(4, 6)` from `takWrongOddOrigin` leaves a position
admitting no 1-move Tak win (confirming the first player had no immediate winning deviation). -/
theorem not_isTakWin_insert_takWrongOddOrigin_erase :
    ∀ q : Fin 7 × Fin 7, q ∉ takWrongOddOrigin.erase (4, 6) →
      ¬ IsTakWin 7 (insert q (takWrongOddOrigin.erase (4, 6))) := by
  intro q _ hwin; rw [takWrongOddOrigin_def, isTakWin_iff] at hwin
  let B : Finset (Fin 7 × Fin 7) :=
    ({(3, 3), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 0), (1, 2), (5, 2), (5, 4), (1, 4),
      (1, 5), (2, 5), (3, 5), (4, 5), (5, 5), (4, 6)} : Finset (Fin 7 × Fin 7)).erase (4, 6)
  have hB_xy : ∀ p ∈ B, 1 ≤ p.1.val ∧ p.1.val ≤ 5 ∧ p.2.val ≤ 5 := by decide
  have hB_adj : ∀ a ∈ B, ∀ b ∈ B, (rectGridGraph 7 7).Adj a b → (a.2.val ≤ 3 ↔ b.2.val ≤ 3) := by
    decide
  have hq_of : ∀ {p : Fin 7 × Fin 7}, p ∈ insert q B → p.1.val = 0 ∨ p.1.val = 6 ∨ p.2.val = 6 →
      p = q :=
    fun hp hbd ↦ (Finset.mem_insert.mp hp).resolve_right fun h ↦ by have := hB_xy _ h; omega
  rcases hwin with hH | hV
  · obtain ⟨u, v, hu0, hv6, w, hw⟩ := isTakHorizWin_iff_exists_walk.mp hH
    have huq := hq_of (hw u w.start_mem_support) (.inl hu0)
    have hvq := hq_of (hw v w.end_mem_support) (.inr (.inl hv6))
    rw [huq] at hu0; rw [hvq] at hv6; omega
  · obtain ⟨u, v, _, hv6, w, hw⟩ := isTakVertWin_iff_exists_walk.mp hV
    have hq6 : q.2.val = 6 := (hq_of (hw v w.end_mem_support) (.inr (.inr hv6))) ▸ hv6
    refine not_isTakWin_of_componentTag (S := insert q B) (fun p : Fin 7 × Fin 7 ↦ p.2.val ≤ 3)
      (fun a ha b hb hab ↦ propext ?_) (fun a ha b hb htag ↦ ?_) (isTakWin_iff.mpr (.inr hV))
    · have hadj_q : ∀ z : Fin 7 × Fin 7, z ∈ B → (rectGridGraph 7 7).Adj q z →
          (q.2.val ≤ 3 ↔ z.2.val ≤ 3) := fun z hz hqz ↦ by
        have := hB_xy z hz
        rcases rectGridGraph_adj_iff.mp hqz with ⟨_, h1 | h2⟩ | ⟨hyf, _⟩
        · omega
        · omega
        · have := congrArg Fin.val hyf; omega
      rcases Finset.mem_insert.mp ha with rfl | haB
      · exact hadj_q b ((Finset.mem_insert.mp hb).resolve_left fun h ↦ hab.ne h.symm) hab
      · rcases Finset.mem_insert.mp hb with rfl | hbB
        · exact (hadj_q a haB hab.symm).symm
        · exact hB_adj a haB b hbB hab
    · simp only [eq_iff_iff] at htag
      exact ⟨fun ⟨ha0, hb6⟩ ↦ by
        have haq := hq_of ha (.inl ha0)
        have hbq := hq_of hb (.inr (.inl hb6))
        rw [haq] at ha0; rw [hbq] at hb6; omega, fun ⟨ha0, hb6⟩ ↦ by omega⟩

/-- `takWrongOddOrigin` admits an immediate 1-move vertical Tak win at `(1, 3)`. -/
theorem isTakWin_insert_takWrongOddOrigin :
    IsTakWin 7 (insert ((1 : Fin 7), (3 : Fin 7)) takWrongOddOrigin) := by
  rw [takWrongOddOrigin_def, isTakWin_iff]
  obtain ⟨w, hw⟩ := exists_walk_of_chain
    (insert ((1 : Fin 7), (3 : Fin 7)) {(3, 3), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 0),
      (1, 2), (5, 2), (5, 4), (1, 4), (1, 5), (2, 5), (3, 5), (4, 5), (5, 5), (4, 6)})
    (2, 0) (4, 6) [(2, 1), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 5), (4, 5), (4, 6)]
    (by decide) rfl (by decide)
  exact .inr (isTakVertWin_of_walk_mem rfl rfl w hw)

/-- Figure 9(d) counterexample on $7 \times 7$: contains `(3, 3)`, is `gridAntiDiag 7`-symmetric,
and is non-winning, yet admits an immediate horizontal Tak win at `(4, 2)`. -/
def takWrongOddDiag : Finset (Fin 7 × Fin 7) :=
  {(3, 3), (0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1),
    (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (6, 6)}

/-- Definitional unfolding of `takWrongOddDiag`. -/
lemma takWrongOddDiag_def : takWrongOddDiag =
    ({(3, 3), (0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (5, 3), (5, 4), (5, 5),
      (5, 6), (6, 6)} : Finset (Fin 7 × Fin 7)) := by rfl

/-- `takWrongOddDiag` contains the center `(3, 3)` and is `gridAntiDiag 7`-symmetric. -/
theorem takWrongOddDiag_symm : ((3 : Fin 7), (3 : Fin 7)) ∈ takWrongOddDiag ∧
    takWrongOddDiag.map (gridAntiDiag 7).toEmbedding = takWrongOddDiag := by
  rw [takWrongOddDiag_def]
  exact ⟨by decide, finset_map_eq_self_of_forall_mem (fun p ↦ by simp [gridAntiDiag_apply])
    fun x hx ↦ by rw [gridAntiDiag_apply]; revert x hx; decide⟩

/-- `takWrongOddDiag` is not a Tak win on `7 × 7`. -/
theorem not_isTakWin_takWrongOddDiag : ¬ IsTakWin 7 takWrongOddDiag := by
  rw [takWrongOddDiag_def]
  exact not_isTakWin_of_componentTag (fun p : Fin 7 × Fin 7 ↦ p.1.val ≤ 4 ∧ p.2.val ≤ 1)
    (by decide) (by decide)

/-- `takWrongOddDiag` admits an immediate 1-move horizontal Tak win at `(4, 2)`. -/
theorem isTakWin_insert_takWrongOddDiag :
    IsTakWin 7 (insert ((4 : Fin 7), (2 : Fin 7)) takWrongOddDiag) := by
  rw [takWrongOddDiag_def, isTakWin_iff]
  obtain ⟨w, hw⟩ := exists_walk_of_chain
    (insert ((4 : Fin 7), (2 : Fin 7)) {(3, 3), (0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1),
      (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (6, 6)})
    (0, 1) (6, 6) [(1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (5, 2), (5, 3), (5, 4), (5, 5),
      (5, 6), (6, 6)] (by decide) rfl (by decide)
  exact .inl (isTakHorizWin_of_walk_mem rfl rfl w hw)

end WrongMirroringCounterexamples

section OddTakConjecture

/-- **Odd Impartial Tak First-Player Win Conjecture** (Alexeev–Ellis–Richter–Thanatipanonda,
`arXiv:2408.01837v1`, Section 4): for every odd integer `n > 5`, the empty $n \times n$ board is
an N-position (first-player win) in **Impartial Tak**. -/
def takOddFirstPlayerWinConjecture : Prop :=
  ∀ n : ℕ, 5 < n → Odd n → (takDigraph n).IsNPosition (wellFounded_flip_takDigraph n) ∅

/-- Definitional unfolding of `takOddFirstPlayerWinConjecture`. -/
lemma takOddFirstPlayerWinConjecture_def : takOddFirstPlayerWinConjecture =
    (∀ n : ℕ, 5 < n → Odd n → (takDigraph n).IsNPosition (wellFounded_flip_takDigraph n) ∅) := by
  rfl

/-- Characterization of `takOddFirstPlayerWinConjecture`. -/
@[simp, grind =] theorem takOddFirstPlayerWinConjecture_iff :
    takOddFirstPlayerWinConjecture ↔
      ∀ n : ℕ, 5 < n → Odd n → (takDigraph n).IsNPosition (wellFounded_flip_takDigraph n) ∅ :=
  .rfl

end OddTakConjecture

end Papers.arxiv_2408_01837

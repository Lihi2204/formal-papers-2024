module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_17947.NonBlockingStrategy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# In-End Avoidance and Theorem `thm:compressed-lower-bound`

This module proves in-end avoidance (`inEnd_move_of_far_cordons`), **Theorem
`thm:compressed-lower-bound`** (`arXiv:2407.17947`, Section 6.1: an unconditional `Ω(J)`-round
robber strategy in the non-blocking compressed `(k + t)`-Cops and Robber game for all
`1 ≤ t ≤ k - 1`), and the compiling witness `literal_cordon_counterexample` for
`## Formalization Notes`.

## Main results

- `Papers.arxiv_2407_17947.exists_free_end_cols`
- `Papers.arxiv_2407_17947.inEnd_move_of_far_cordons`
- `Papers.arxiv_2407_17947.compressed_lower_bound` (Theorem `thm:compressed-lower-bound`)
- `Papers.arxiv_2407_17947.literal_cordon_counterexample`
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### In-end avoidance, Theorem `thm:compressed-lower-bound`, and literal-cordon counterexample -/

section InEndAndNonBlockingLB

/-- Pigeonhole helper: for any set `W` of at most `2 * k` classes, there is a `W`-free column
strictly inside LeftEnd (`0 < jL < fLen`) and a `W`-free column strictly inside RightEnd
(`fLen + intLen ≤ jR < totalLen - 1`). -/
theorem exists_free_end_cols {k t : ℕ} (P : GridCompParams k t)
    {W : Finset (GridClass P)} (hcard : W.card ≤ 2 * k) :
    (∃ jL : Fin P.totalLen, 0 < jL.val ∧ jL.val < P.fLen ∧
      ∀ i : Fin k, gridClass P ⟨i, jL⟩ ∉ W) ∧
    (∃ jR : Fin P.totalLen, P.fLen + P.intLen ≤ jR.val ∧ jR.val + 1 < P.totalLen ∧
      ∀ i : Fin k, gridClass P ⟨i, jR⟩ ∉ W) := by
  have hk := P.hk
  have htot := P.totalLen_eq
  have hf := P.fLen_eq
  -- LeftEnd columns `1 .. 4k - 1` (`4k - 1` columns): each class in `W` hits at most 1 end column!
  have hL : ∃ jL : Fin P.totalLen, 0 < jL.val ∧ jL.val < P.fLen ∧
      ∀ i : Fin k, gridClass P ⟨i, jL⟩ ∉ W := by
    let cols : Finset (Fin P.totalLen) :=
      (Finset.Ioo 0 P.fLen).attach.image fun j ↦
        ⟨j.1, by have := (Finset.mem_Ioo.1 j.2).2; omega⟩
    let hit := cols.filter fun j ↦ ∃ i : Fin k, gridClass P ⟨i, j⟩ ∈ W
    have hhit_le : hit.card ≤ W.card := by
      let pick : Fin P.totalLen → GridClass P := fun j ↦
        if hj : ∃ i : Fin k, gridClass P ⟨i, j⟩ ∈ W then gridClass P ⟨Classical.choose hj, j⟩
        else gridClass P ⟨⟨0, by omega⟩, j⟩
      have hmaps : Set.MapsTo pick ↑hit ↑W := by
        intro j hj
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
        simp only [Finset.mem_coe, pick, h1, ↓reduceDIte]
        exact Classical.choose_spec h1
      have hinj : Set.InjOn pick ↑hit := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hc₁ := (Finset.mem_filter.1 (Finset.mem_coe.1 hj₁)).1
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj₁)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj₂)).2
        simp only [pick, h1, h2, ↓reduceDIte, gridClass_eq_iff] at heq
        rcases (P.gridComp_iff _ _).1 heq with hEq | ⟨_, hint, _, _⟩
        · exact congrArg GridPos.col hEq
        · exfalso
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.1 hc₁
          rw [Finset.mem_Ioo] at ha
          rw [P.isInterior_iff] at hint
          dsimp only at hint
          omega
      calc hit.card = (hit.image pick).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ W.card := Finset.card_le_card (Finset.image_subset_iff.2 fun j hj ↦ hmaps hj)
    have hcols_card : cols.card = 4 * k - 1 := by
      rw [Finset.card_image_of_injOn (fun a _ b _ h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ioo, hf]
      omega
    have hdiff_ne : (cols \ hit).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp)
      omega
    obtain ⟨jL, hjL⟩ := hdiff_ne
    obtain ⟨hjC, hjNot⟩ := Finset.mem_sdiff.1 hjL
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.1 hjC
    have ha' := Finset.mem_Ioo.1 ha
    refine ⟨⟨a, by omega⟩, ha'.1, ha'.2, fun i hi ↦
      hjNot (Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, i, hi⟩)⟩
  -- RightEnd columns `fLen + intLen .. totalLen - 2` (`4k - 1` columns): identical proof!
  have hR : ∃ jR : Fin P.totalLen, P.fLen + P.intLen ≤ jR.val ∧ jR.val + 1 < P.totalLen ∧
      ∀ i : Fin k, gridClass P ⟨i, jR⟩ ∉ W := by
    let cols : Finset (Fin P.totalLen) :=
      (Finset.Ico (P.fLen + P.intLen) (P.totalLen - 1)).attach.image fun j ↦
        ⟨j.1, by have := (Finset.mem_Ico.1 j.2).2; omega⟩
    let hit := cols.filter fun j ↦ ∃ i : Fin k, gridClass P ⟨i, j⟩ ∈ W
    have hhit_le : hit.card ≤ W.card := by
      let pick : Fin P.totalLen → GridClass P := fun j ↦
        if hj : ∃ i : Fin k, gridClass P ⟨i, j⟩ ∈ W then gridClass P ⟨Classical.choose hj, j⟩
        else gridClass P ⟨⟨0, by omega⟩, j⟩
      have hmaps : Set.MapsTo pick ↑hit ↑W := by
        intro j hj
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
        simp only [Finset.mem_coe, pick, h1, ↓reduceDIte]
        exact Classical.choose_spec h1
      have hinj : Set.InjOn pick ↑hit := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hc₁ := (Finset.mem_filter.1 (Finset.mem_coe.1 hj₁)).1
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj₁)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj₂)).2
        simp only [pick, h1, h2, ↓reduceDIte, gridClass_eq_iff] at heq
        rcases (P.gridComp_iff _ _).1 heq with hEq | ⟨_, hint, _, _⟩
        · exact congrArg GridPos.col hEq
        · exfalso
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.1 hc₁
          rw [Finset.mem_Ico] at ha
          rw [P.isInterior_iff] at hint
          dsimp only at hint
          omega
      calc hit.card = (hit.image pick).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ W.card := Finset.card_le_card (Finset.image_subset_iff.2 fun j hj ↦ hmaps hj)
    have hcols_card : cols.card = 4 * k - 1 := by
      rw [Finset.card_image_of_injOn (fun a _ b _ h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico]
      omega
    have hdiff_ne : (cols \ hit).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp)
      omega
    obtain ⟨jR, hjR⟩ := hdiff_ne
    obtain ⟨hjC, hjNot⟩ := Finset.mem_sdiff.1 hjR
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.1 hjC
    have ha' := Finset.mem_Ico.1 ha
    refine ⟨⟨a, by omega⟩, ha'.1, by dsimp; omega, fun i hi ↦
      hjNot (Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, i, hi⟩)⟩
  exact ⟨hL, hR⟩

/-- **In-End Avoidance Lemma**:
suppose `W.card ≤ 2 * k - 1`, `j₁, j₂` are two `W`-free columns strictly inside the same end
(either LeftEnd with `endRef = 0`, or RightEnd with `endRef = P.intLen`), and every torus
`t`-virtual cordon `y` for `W` stays at distance at least `8 * k` from `endRef` on all rows.
Then there exists a `gridComp P`-compressible twisting `T` moving the robber from
`colCapEdge P.hk j₁` to `colCapEdge P.hk j₂` while fixing every vertex in every class of `W`. -/
theorem inEnd_move_of_far_cordons {k t : ℕ} (P : GridCompParams k t)
    {W : Finset (GridClass P)} (hcard : W.card ≤ 2 * k - 1)
    (j₁ j₂ : Fin P.totalLen) (endRef : ℕ)
    (hEnd : (0 < j₁.val ∧ j₁.val < P.fLen ∧ 0 < j₂.val ∧ j₂.val < P.fLen ∧ endRef = 0) ∨
            (P.fLen + P.intLen ≤ j₁.val ∧ j₁.val + 1 < P.totalLen ∧
             P.fLen + P.intLen ≤ j₂.val ∧ j₂.val + 1 < P.totalLen ∧ endRef = P.intLen))
    (hfree₁ : ∀ i : Fin k, gridClass P ⟨i, j₁⟩ ∉ W)
    (hfree₂ : ∀ i : Fin k, gridClass P ⟨i, j₂⟩ ∉ W)
    (hfar : ∀ y, IsTorusCordon P W y → ∀ i : Fin k, 8 * k ≤ torDist P.fullPeriod (y i) endRef) :
    ∃ T : Finset (GridPos k P.totalLen × GridPos k P.totalLen),
      IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
      (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
        (TwistsEdge T u v ↔
          (colCapEdge P.hk j₁ ≠ colCapEdge P.hk j₂ ∧
            (s(u, v) = colCapEdge P.hk j₁ ∨ s(u, v) = colCapEdge P.hk j₂)))) ∧
      (∀ u : GridPos k P.totalLen, gridClass P u ∈ W → FixesVertex T u) := by
  classical
  have hk := P.hk
  have hJ : 0 < P.fullPeriod := P.fullPeriod_pos
  have htot := P.totalLen_eq
  have hf := P.fLen_eq
  by_cases heq : j₁ = j₂
  · subst heq
    refine ⟨∅, isCompressibleTwisting_empty _ _, fun u v _ ↦ by simp [twistsEdge_iff],
      fun u _ ↦ by rw [fixesVertex_iff]; simp⟩
  -- WLOG `j₁.val < j₂.val` (symmetric otherwise, since `TwistsEdge` is symmetric in `j₁, j₂`!).
  have hlt_case : ∀ (a b : Fin P.totalLen), a.val < b.val →
      ((0 < a.val ∧ b.val < P.fLen ∧ endRef = 0) ∨
       (P.fLen + P.intLen ≤ a.val ∧ b.val + 1 < P.totalLen ∧ endRef = P.intLen)) →
      (∀ i : Fin k, gridClass P ⟨i, a⟩ ∉ W) →
      (∀ i : Fin k, gridClass P ⟨i, b⟩ ∉ W) →
      ∃ T : Finset (GridPos k P.totalLen × GridPos k P.totalLen),
        IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
        (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
          (TwistsEdge T u v ↔ s(u, v) = colCapEdge P.hk a ∨ s(u, v) = colCapEdge P.hk b)) ∧
        (∀ u : GridPos k P.totalLen, gridClass P u ∈ W → FixesVertex T u) := by
    intro a b hab hEnd' hfa hfb
    let w := b.val - a.val + 1
    let B : Fin k → Fin w → Prop := fun i j ↦
      gridClass P ⟨i, ⟨a.val + j.val, by have := j.isLt; have := b.isLt; omega⟩⟩ ∈ W
    rcases rect_path_or_king_walk (by omega : 1 ≤ k) (by omega : 1 ≤ w) B with
      ⟨rL, rR, walk, hwalk⟩ | ⟨cT, cB, K, hK⟩
    · have hEnd_wt : (0 < a.val ∧ b.val < P.fLen) ∨
          (P.fLen + P.intLen ≤ a.val ∧ b.val + 1 < P.totalLen) :=
        hEnd'.imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)
      have hfree1' : ∀ i : Fin k, ¬ B i ⟨0, by omega⟩ := fun i h ↦
        hfa i (by simpa [B] using h)
      have hfree2' : ∀ i : Fin k, ¬ B i ⟨b.val - a.val, by omega⟩ := fun i h ↦
        hfb i (by convert h using 2; exact GridPos.ext rfl (Fin.ext (by dsimp; omega)))
      have hwalk' : IsRectWalk B walk (rL, ⟨0, by omega⟩) (rR, ⟨b.val - a.val, by omega⟩) := by
        convert hwalk using 2
        exact Fin.ext rfl
      obtain ⟨hComp, hTw, hout, hfixB⟩ :=
        inEndWalk_to_twisting P a b hab hEnd_wt hfree1' hfree2' hwalk'
      refine ⟨inEndWalkTwisting P.hk a b hab rL rR walk, hComp, hTw, fun u huW ↦ ?_⟩
      by_cases hrange : a.val ≤ u.col.val ∧ u.col.val ≤ b.val
      · apply hfixB u hrange.1 hrange.2
        have hu_eq : (⟨u.row, ⟨a.val + (u.col.val - a.val), by have := b.isLt; omega⟩⟩ :
            GridPos k P.totalLen) = u :=
          GridPos.ext rfl (Fin.ext (by dsimp; omega))
        simpa [B, hu_eq] using huW
      · exact hout u (by omega)
    · -- A `Nodup` king-walk `K` inside `[a, b]` builds an `IsTorusCordon P W y` at distance `< 8k`!
      exfalso
      -- Distinct vertices in `K` map to DISTINCT singleton classes in `W`, so `K.length ≤ W.card`!
      have hK_len : K.length ≤ W.card := by
        let f : Fin k × Fin w → GridClass P := fun p ↦
          gridClass P ⟨p.1, ⟨a.val + p.2.val, by have := p.2.isLt; have := b.isLt; omega⟩⟩
        have hmaps : Set.MapsTo f ↑K.toFinset ↑W := fun p hp ↦
          hK.2.2.2.1 p (List.mem_toFinset.1 (Finset.mem_coe.1 hp))
        have hinj : Set.InjOn f ↑K.toFinset := by
          intro p₁ _ p₂ _ heq
          simp only [f, gridClass_eq_iff] at heq
          rcases (P.gridComp_iff _ _).1 heq with hEq | ⟨_, hint, _, _⟩
          · have h1 := congrArg GridPos.row hEq
            have h2 := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) hEq
            dsimp at h1 h2
            exact Prod.ext h1 (Fin.ext (by omega))
          · exfalso
            rw [P.isInterior_iff] at hint
            dsimp only at hint
            have := p₁.2.isLt
            rcases hEnd' with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ <;> omega
        calc K.length = K.toFinset.card := (List.toFinset_card_of_nodup hK.1).symm
          _ = (K.toFinset.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ W.card := Finset.card_le_card (Finset.image_subset_iff.2 fun p hp ↦ hmaps hp)
      have hhit : ∀ i : Fin k, ∃ j : Fin w, (i, j) ∈ K :=
        kingWalk_hits_every_row (by omega) hK.2.1 hK.2.2.1 hK.2.2.2.2
      let y : Fin k → ℕ := fun i ↦ a.val + (Classical.choose (hhit i)).val
      have hy_cordon : IsTorusCordon P W y := by
        refine ⟨fun i ↦ ?_, fun i C hC ↦ ?_, fun i₁ i₂ ↦ ?_⟩
        · have hmem := hK.2.2.2.1 _ (Classical.choose_spec (hhit i))
          exact ⟨_, (mem_rowClasses P).2 ⟨hmem, classRow_mk P _⟩⟩
        · have hmem := hK.2.2.2.1 _ (Classical.choose_spec (hhit i))
          have hylt : y i < P.totalLen := by
            dsimp [y]; have := (Classical.choose (hhit i)).isLt; have := b.isLt; omega
          have hEq : gridClass P ⟨i, ⟨y i, hylt⟩⟩ = C :=
            Finset.mem_singleton.1 (hC ▸ (mem_rowClasses P).2 ⟨hmem, classRow_mk P _⟩)
          rw [← hEq, classMod_mk]
        · -- `|y i₁ - y i₂| ≤ K.length - 1 ≤ W.card - 1 ≤ 2 * k - 1`!
          have hcol_any : ∀ (L : List (Fin k × Fin w)), L.IsChain KingAdj →
              ∀ p ∈ L, ∀ q ∈ L,
                ((p.2.val : ℤ) - (q.2.val : ℤ)) ≤ (L.length - 1 : ℕ) := by
            intro L
            induction L with
            | nil => intro _ _ hp; simp at hp
            | cons x rest ih =>
              intro hch p hp q hq
              cases rest with
              | nil =>
                simp only [List.mem_singleton] at hp hq; subst hp; subst hq; simp
              | cons z tail =>
                have hstep := (List.isChain_cons_cons.1 hch).1
                have hch' := (List.isChain_cons_cons.1 hch).2
                rcases List.mem_cons.1 hp with rfl | hp' <;>
                  rcases List.mem_cons.1 hq with rfl | hq'
                · simp only [sub_self]; exact Nat.cast_nonneg _
                · have h1 := ih hch' z List.mem_cons_self q hq'
                  have h2 := hstep.2.2
                  simp only [List.length_cons] at h1 ⊢; omega
                · have h1 := ih hch' p hp' z List.mem_cons_self
                  have h2 := hstep.2.2
                  simp only [List.length_cons] at h1 ⊢; omega
                · have h1 := ih hch' p hp' q hq'
                  simp only [List.length_cons] at h1 ⊢; omega
          have h1 := hcol_any K hK.2.2.2.2 _ (Classical.choose_spec (hhit i₁)) _
            (Classical.choose_spec (hhit i₂))
          have h2 := hcol_any K hK.2.2.2.2 _ (Classical.choose_spec (hhit i₂)) _
            (Classical.choose_spec (hhit i₁))
          rcases le_total (y i₁) (y i₂) with hle | hle
          · exact (torDist_le_sub hJ hle).trans (by dsimp [y] at *; omega)
          · rw [torDist_comm]; exact (torDist_le_sub hJ hle).trans (by dsimp [y] at *; omega)
      have hfar0 := hfar y hy_cordon ⟨0, by omega⟩
      have hlt_8k : torDist P.fullPeriod (y ⟨0, by omega⟩) endRef < 8 * k := by
        have hj_lt := (Classical.choose (hhit ⟨0, by omega⟩)).isLt
        rcases hEnd' with ⟨_, hbL, rfl⟩ | ⟨haR, hbR, rfl⟩
        · have hy_lt : y ⟨0, by omega⟩ < 4 * k := by dsimp [y]; omega
          rw [torDist_comm]
          exact (torDist_le_sub hJ (Nat.zero_le _)).trans_lt (by omega)
        · have hy_lo : P.intLen ≤ y ⟨0, by omega⟩ := by dsimp [y]; omega
          have hy_hi : y ⟨0, by omega⟩ < P.intLen + 8 * k := by dsimp [y]; omega
          rw [torDist_comm]
          exact (torDist_le_sub hJ hy_lo).trans_lt (by omega)
      omega
  have hne_caps : colCapEdge P.hk j₁ ≠ colCapEdge P.hk j₂ := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact heq (congrArg GridPos.col h1)
  rcases lt_or_gt_of_ne (fun h ↦ heq (Fin.ext h)) with hlt | hgt
  · obtain ⟨T, hComp, hTw, hfix⟩ :=
      hlt_case j₁ j₂ hlt (hEnd.imp (fun h ↦ ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
        (fun h ↦ ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)) hfree₁ hfree₂
    exact ⟨T, hComp, fun u v hadj ↦ by simp [hne_caps, hTw u v hadj], hfix⟩
  · obtain ⟨T, hComp, hTw, hfix⟩ :=
      hlt_case j₂ j₁ hgt (hEnd.imp (fun h ↦ ⟨h.2.2.1, h.2.1, h.2.2.2.2⟩)
        (fun h ↦ ⟨h.2.2.1, h.2.1, h.2.2.2.2⟩)) hfree₂ hfree₁
    exact ⟨T, hComp, fun u v hadj ↦ by simp [hne_caps, hTw u v hadj, or_comm], hfix⟩

/-- **Theorem `thm:compressed-lower-bound`** (`arXiv:2407.17947`, Section 6.1;
de Rezende–Fleming–Janett–Nordström–Pang 2024):
for every `1 ≤ t ≤ k - 1`, in the non-blocking compressed `(k + t)`-Cops and Robber game on
`cylGrid k P.totalLen` and `P.gridComp`, if the robber starts on `colCapEdge P.hk j₀` strictly
inside the left or right end, the robber has a winning strategy for
`(P.intLen / 2 - 12 * k) / (2 * k)` rounds (which is `Ω(J) = Ω(w ^ k)`). -/
theorem compressed_lower_bound {k t : ℕ} (P : GridCompParams k t)
    (j₀ : Fin P.totalLen)
    (hj₀ : (0 < j₀.val ∧ j₀.val < P.fLen) ∨
           (P.fLen + P.intLen ≤ j₀.val ∧ j₀.val + 1 < P.totalLen)) :
    RobberWins (cylGrid k P.totalLen) P.gridComp ((P.intLen / 2 - 12 * k) / (2 * k))
      (fun _ : Fin (k + t) ↦ none) (colCapEdge P.hk j₀) := by
  classical
  have hk := P.hk
  have ht1 := P.ht1
  have htk := P.htk
  have hJ : 0 < P.fullPeriod := P.fullPeriod_pos
  have htot := P.totalLen_eq
  have hf := P.fLen_eq
  -- Set of classes currently occupied by cops:
  let copSet (cops : Fin (k + t) → Option (GridPos k P.totalLen)) : Finset (GridClass P) :=
    Finset.univ.biUnion fun i ↦
      match cops i with
      | none => ∅
      | some u => {gridClass P u}
  have hmem_copSet : ∀ cops C, C ∈ copSet cops ↔ ∃ i u, cops i = some u ∧ gridClass P u = C := by
    intro cops C
    simp only [copSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      cases hc : cops i with
      | none => rw [hc] at hi; simp at hi
      | some u => rw [hc] at hi; exact ⟨i, u, hc, (Finset.mem_singleton.1 hi).symm⟩
    · rintro ⟨i, u, hc, rfl⟩
      exact ⟨i, by rw [hc]; simp⟩
  have hcard_copSet : ∀ cops, (copSet cops).card ≤ k + t := fun cops ↦ by
    let f : Fin (k + t) → Finset (GridClass P) := fun i ↦
      match cops i with | none => ∅ | some u => {gridClass P u}
    calc (copSet cops).card
        ≤ ∑ i : Fin (k + t), (f i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin (k + t), 1 := Finset.sum_le_sum fun i _ ↦ by dsimp [f]; cases cops i <;> simp
      _ = k + t := by simp
  have hcard_update_none : ∀ cops p, (copSet (Function.update cops p none)).card ≤ k + t - 1 := by
    intro cops p
    let f : Fin (k + t) → Finset (GridClass P) := fun i ↦
      match cops i with | none => ∅ | some u => {gridClass P u}
    have hsplit : copSet (Function.update cops p none) = (Finset.univ.erase p).biUnion f := by
      ext C
      simp only [copSet, f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hip : i = p
        · subst hip; simp at hi
        · rw [Function.update_of_ne hip] at hi; exact ⟨i, hip, hi⟩
      · rintro ⟨i, hip, hi⟩
        exact ⟨i, by rw [Function.update_of_ne hip]; exact hi⟩
    rw [hsplit]
    calc ((Finset.univ.erase p).biUnion f).card
        ≤ ∑ i ∈ Finset.univ.erase p, (f i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.univ.erase p, 1 :=
          Finset.sum_le_sum fun i _ ↦ by dsimp [f]; cases cops i <;> simp
      _ = (Finset.univ.erase p).card := by simp
      _ = k + t - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ p)]; simp
  -- Main invariant for `m` remaining rounds:
  -- `j` is in end `side : Bool` (`false` = LeftEnd, `endRef = 0`; `true` = RightEnd, `endRef =
  -- intLen`),
  -- column `j` is completely free of `copSet cops`, and every cordon `y` of `copSet cops` has
  -- `8 * k + m * (2 * k) ≤ torDist J (y i) endRef` (with `m ≤ (intLen / 2 - 12 * k) / (2 * k)`).
  let endRef (side : Bool) : ℕ := if side then P.intLen else 0
  let inEnd (side : Bool) (j : Fin P.totalLen) : Prop :=
    if side then P.fLen + P.intLen ≤ j.val ∧ j.val + 1 < P.totalLen
    else 0 < j.val ∧ j.val < P.fLen
  have hmain : ∀ m : ℕ, m ≤ (P.intLen / 2 - 12 * k) / (2 * k) →
      ∀ (cops : Fin (k + t) → Option (GridPos k P.totalLen)) (side : Bool) (j : Fin P.totalLen),
      inEnd side j →
      (∀ i : Fin k, gridClass P ⟨i, j⟩ ∉ copSet cops) →
      (∀ y, IsTorusCordon P (copSet cops) y →
        ∀ i : Fin k, 8 * k + m * (2 * k) ≤ torDist P.fullPeriod (y i) (endRef side)) →
      RobberWins (cylGrid k P.totalLen) P.gridComp m cops (colCapEdge P.hk j) := by
    intro m
    induction m with
    | zero =>
      intro _ cops side j _ hfree _
      rw [robberWins_zero]
      refine ⟨colCapEdge_mem_edgeSet P.hk j, ?_⟩
      rw [robberCaughtNonBlocking_iff]
      intro hcatch
      obtain ⟨p, c, hpc, hrel⟩ := hcatch ⟨⟨0, by omega⟩, j⟩ (by simp [colCapEdge_eq])
      have hmem : gridClass P ⟨⟨0, by omega⟩, j⟩ ∈ copSet cops :=
        (hmem_copSet cops _).2 ⟨p, c, hpc, (gridClass_eq_iff P).2 (P.gridComp_symm hrel)⟩
      exact hfree ⟨0, by omega⟩ hmem
    | succ m ih =>
      intro hm cops side j hjEnd hfree hfar
      rw [robberWins_succ]
      refine ⟨colCapEdge_mem_edgeSet P.hk j, ?_, ?_⟩
      · rw [robberCaughtNonBlocking_iff]
        intro hcatch
        obtain ⟨p, c, hpc, hrel⟩ := hcatch ⟨⟨0, by omega⟩, j⟩ (by simp [colCapEdge_eq])
        have hmem : gridClass P ⟨⟨0, by omega⟩, j⟩ ∈ copSet cops :=
          (hmem_copSet cops _).2 ⟨p, c, hpc, (gridClass_eq_iff P).2 (P.gridComp_symm hrel)⟩
        exact hfree ⟨0, by omega⟩ hmem
      · intro p c
        let copsMinus := Function.update cops p none
        let copsNext := Function.update cops p (some c)
        let Wminus := copSet copsMinus
        let Wnext := copSet copsNext
        have hsub_minus : Wminus ⊆ copSet cops := by
          intro C hC
          obtain ⟨i, u, hi, rfl⟩ := (hmem_copSet copsMinus C).1 hC
          by_cases hip : i = p
          · subst hip; simp [copsMinus] at hi
          · simp only [copsMinus, Function.update_of_ne hip] at hi
            exact (hmem_copSet cops _).2 ⟨i, u, hi, rfl⟩
        have hsub_next : Wminus ⊆ Wnext := by
          intro C hC
          obtain ⟨i, u, hi, rfl⟩ := (hmem_copSet copsMinus C).1 hC
          by_cases hip : i = p
          · subst hip; simp [copsMinus] at hi
          · simp only [copsMinus, Function.update_of_ne hip] at hi
            exact (hmem_copSet copsNext _).2 ⟨i, u, by
              simp [copsNext, Function.update_of_ne hip, hi], rfl⟩
        have hfree_minus : ∀ i : Fin k, gridClass P ⟨i, j⟩ ∉ Wminus := fun i h ↦
          hfree i (hsub_minus h)
        -- Helper: stay in `side`, moving inside `side` ONLY if `c` lands in column `j`!
        have hstay : (∀ y, IsTorusCordon P Wminus y →
              ∀ i : Fin k, 8 * k ≤ torDist P.fullPeriod (y i) (endRef side)) →
            ∃ j' T, inEnd side j' ∧ (∀ i : Fin k, gridClass P ⟨i, j'⟩ ∉ Wnext) ∧
              ValidNonBlockingMove (cylGrid k P.totalLen) P.gridComp copsMinus
                (colCapEdge P.hk j) (colCapEdge P.hk j') T := by
          intro hfarM
          by_cases hfree_next : ∀ i : Fin k, gridClass P ⟨i, j⟩ ∉ Wnext
          · refine ⟨j, ∅, hjEnd, hfree_next, ?_⟩
            rw [validNonBlockingMove_iff]
            refine ⟨colCapEdge_mem_edgeSet P.hk j, isCompressibleTwisting_empty _ _,
              fun _ _ _ ↦ by simp [twistsEdge_iff], fun _ _ _ _ _ ↦ by rw [fixesVertex_iff]; simp⟩
          · obtain ⟨⟨jL, hjL1, hjL2, hLfree⟩, ⟨jR, hjR1, hjR2, hRfree⟩⟩ :=
              exists_free_end_cols P
                (by dsimp [Wnext]; have := hcard_copSet copsNext; omega : Wnext.card ≤ 2 * k)
            let j' : Fin P.totalLen := if side then jR else jL
            have hj'End : inEnd side j' := by
              cases side
              · simp only [inEnd, j', Bool.false_eq_true, ↓reduceIte]; exact ⟨hjL1, hjL2⟩
              · simp only [inEnd, j', ↓reduceIte]; exact ⟨hjR1, hjR2⟩
            have hj'freeN : ∀ i : Fin k, gridClass P ⟨i, j'⟩ ∉ Wnext := by
              cases side <;> simp [j', hLfree, hRfree]
            have hEnd_both : (0 < j.val ∧ j.val < P.fLen ∧ 0 < j'.val ∧ j'.val < P.fLen ∧
              endRef side = 0) ∨
                (P.fLen + P.intLen ≤ j.val ∧ j.val + 1 < P.totalLen ∧
                 P.fLen + P.intLen ≤ j'.val ∧ j'.val + 1 < P.totalLen ∧
                   endRef side = P.intLen) := by
              cases side
              · left; simp only [inEnd, endRef, j', Bool.false_eq_true, ↓reduceIte] at hjEnd ⊢
                exact ⟨hjEnd.1, hjEnd.2, hjL1, hjL2, trivial⟩
              · right; simp only [inEnd, endRef, j', ↓reduceIte] at hjEnd ⊢
                exact ⟨hjEnd.1, hjEnd.2, hjR1, hjR2, trivial⟩
            obtain ⟨T, hComp, hTw, hfix⟩ :=
              inEnd_move_of_far_cordons P
                (by dsimp [Wminus, copsMinus]; have := hcard_update_none cops p; omega :
                  Wminus.card ≤ 2 * k - 1)
                j j' (endRef side) hEnd_both hfree_minus (fun i h ↦ hj'freeN i (hsub_next h)) hfarM
            refine ⟨j', T, hj'End, hj'freeN, ?_⟩
            rw [validNonBlockingMove_iff]
            refine ⟨colCapEdge_mem_edgeSet P.hk j', hComp, by convert hTw, fun i c' hi u hrel ↦ ?_⟩
            exact hfix u ((hmem_copSet copsMinus _).2 ⟨i, c', hi,
              (gridClass_eq_iff P).2 (P.gridComp_symm hrel)⟩)
        -- Case split on whether `Wminus` is `t`-critical!
        by_cases hcritM : IsTCritical P Wminus
        · -- `Wminus` IS `t`-critical (`∃ yM, IsTorusCordon P Wminus yM`): stay in `side`!
          obtain ⟨yM, hyM⟩ := hcritM
          have hfarM : ∀ y, IsTorusCordon P Wminus y →
              ∀ i : Fin k, 8 * k ≤ torDist P.fullPeriod (y i) (endRef side) := fun y hy i ↦ by
            have := hfar y (hy.mono hsub_minus) i; omega
          obtain ⟨j', T, hj'End, hj'free, hmov⟩ := hstay hfarM
          refine ⟨colCapEdge P.hk j', T, hmov, ih (by omega) copsNext side j' hj'End hj'free ?_⟩
          intro y' hy' i
          have hyM_next : IsTorusCordon P Wnext yM := hyM.mono hsub_next
          obtain ⟨r₁, C₁, hr₁, _⟩ :=
            exists_single_row_of_card_le P (hcard_copSet copsNext) hy'.1 ⟨0, by omega⟩
          have heq_r₁ :=
            (torusCordon_agree_on_single_rows P (hcard_copSet copsNext) hy' hyM_next).1 r₁ C₁ hr₁
          have hdist_r₁ : torDist P.fullPeriod (y' i) (yM r₁) ≤ 2 * k - 1 := by
            rw [← torDist_mod_right, ← heq_r₁, torDist_mod_right]
            exact hy'.2.2 i r₁
          have hfarM_r₁ := hfar yM (hyM.mono hsub_minus) r₁
          have htri := torDist_triangle hJ (yM r₁) (y' i) (endRef side)
          rw [torDist_comm P.fullPeriod (yM r₁) (y' i)] at htri
          have hmul : (m + 1) * (2 * k) = m * (2 * k) + 2 * k := by ring
          omega
        · -- `Wminus` is NOT `t`-critical!
          by_cases hcritN : IsTCritical P Wnext
          · -- `Wnext` IS `t`-critical (`∃ y₀, IsTorusCordon P Wnext y₀`): pick the farther end!
            obtain ⟨y₀, hy₀⟩ := hcritN
            have hint_pos : 0 < P.intLen := by
              have hpow : 1 ≤ (4 * k) ^ k := Nat.one_le_pow k (4 * k) (by omega)
              nlinarith [P.intLen_ge]
            have hant := torDist_antipodal (L := P.intLen) hint_pos (y₀ ⟨0, by omega⟩)
            rw [P.two_mul_intLen, le_max_iff] at hant
            let side' : Bool := decide (torDist P.fullPeriod (y₀ ⟨0, by omega⟩) 0 <
              torDist P.fullPeriod (y₀ ⟨0, by omega⟩) P.intLen)
            have hfar0 : P.intLen / 2 ≤ torDist P.fullPeriod (y₀ ⟨0, by omega⟩) (endRef side') := by
              by_cases hlt : torDist P.fullPeriod (y₀ ⟨0, by omega⟩) 0 <
                  torDist P.fullPeriod (y₀ ⟨0, by omega⟩) P.intLen
              · simp only [side', endRef, hlt, decide_true, ↓reduceIte]; omega
              · simp only [side', endRef, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
            have hfarN : ∀ y, IsTorusCordon P Wnext y →
                ∀ i : Fin k, 8 * k + m * (2 * k) ≤ torDist P.fullPeriod (y i) (endRef side') := by
              intro y hy i
              obtain ⟨r₁, C₁, hr₁, _⟩ :=
                exists_single_row_of_card_le P (hcard_copSet copsNext) hy.1 ⟨0, by omega⟩
              have heq_r₁ :=
                (torusCordon_agree_on_single_rows P (hcard_copSet copsNext) hy hy₀).1 r₁ C₁ hr₁
              have hdist : torDist P.fullPeriod (y i) (y₀ ⟨0, by omega⟩) ≤ 2 * (2 * k - 1) := by
                calc torDist P.fullPeriod (y i) (y₀ ⟨0, by omega⟩)
                    ≤ torDist P.fullPeriod (y i) (y r₁) +
                      torDist P.fullPeriod (y r₁) (y₀ ⟨0, by omega⟩) := torDist_triangle hJ _ _ _
                  _ = torDist P.fullPeriod (y i) (y r₁) +
                      torDist P.fullPeriod (y₀ r₁) (y₀ ⟨0, by omega⟩) := by
                      rw [← torDist_mod_left P.fullPeriod (y r₁), heq_r₁, torDist_mod_left]
                  _ ≤ (2 * k - 1) + (2 * k - 1) := Nat.add_le_add (hy.2.2 i r₁) (hy₀.2.2 r₁ _)
                  _ = 2 * (2 * k - 1) := by ring
              have htri := torDist_triangle hJ (y₀ ⟨0, by omega⟩) (y i) (endRef side')
              rw [torDist_comm P.fullPeriod (y₀ ⟨0, by omega⟩) (y i)] at htri
              have hm_bound : (m + 1) * (2 * k) ≤ P.intLen / 2 - 12 * k := by
                have := Nat.mul_le_mul_right (2 * k) hm
                exact this.trans (Nat.div_mul_le_self _ _)
              have hmul : (m + 1) * (2 * k) = m * (2 * k) + 2 * k := by ring
              omega
            by_cases hsame : side' = side
            · subst hsame
              obtain ⟨j', T, hj'End, hj'free, hmov⟩ :=
                hstay (fun y hy ↦ absurd ⟨y, hy⟩ hcritM)
              exact ⟨colCapEdge P.hk j', T, hmov,
                ih (by omega) copsNext side' j' hj'End hj'free hfarN⟩
            · -- Switch ends using `compressed_non_blocking_strategy` on `Wminus`!
              obtain ⟨⟨jL, hjL1, hjL2, hLfree⟩, ⟨jR, hjR1, hjR2, hRfree⟩⟩ :=
                exists_free_end_cols P
                  (by dsimp [Wnext]; have := hcard_copSet copsNext; omega : Wnext.card ≤ 2 * k)
              cases side
              · -- `side = false` (LeftEnd), `side' = true` (RightEnd)!
                have hs' : side' = true := by revert hsame; cases side' <;> simp
                rw [hs'] at hfarN
                simp only [inEnd, Bool.false_eq_true, ↓reduceIte] at hjEnd
                obtain ⟨T, hComp, hTw, hfix⟩ :=
                  compressed_non_blocking_strategy P (hcard_update_none cops p) hcritM
                    j jR hjEnd.1 hjEnd.2 hjR1 hjR2 hfree_minus (fun i h ↦ hRfree i (hsub_next h))
                have hne_cap : colCapEdge P.hk j ≠ colCapEdge P.hk jR := by
                  intro h
                  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                    (have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h1
                     dsimp at this; omega)
                refine ⟨colCapEdge P.hk jR, T, ?_,
                  ih (by omega) copsNext true jR ⟨hjR1, hjR2⟩ hRfree hfarN⟩
                rw [validNonBlockingMove_iff]
                refine ⟨colCapEdge_mem_edgeSet P.hk jR, hComp, fun u v hadj ↦ ?_,
                  fun i c' hi u hrel ↦ ?_⟩
                · have hdec : @TwistsEdge (GridPos k P.totalLen) LinearOrder.toDecidableEq T u v =
                      @TwistsEdge (GridPos k P.totalLen) instDecidableEqGridPos T u v := by congr
                  rw [hdec]; simp [hne_cap, hTw u v hadj]
                · exact hfix u ((hmem_copSet copsMinus _).2 ⟨i, c', hi,
                    (gridClass_eq_iff P).2 (P.gridComp_symm hrel)⟩)
              · -- `side = true` (RightEnd), `side' = false` (LeftEnd)!
                have hs' : side' = false := by revert hsame; cases side' <;> simp
                rw [hs'] at hfarN
                simp only [inEnd, ↓reduceIte] at hjEnd
                obtain ⟨T, hComp, hTw, hfix⟩ :=
                  compressed_non_blocking_strategy P (hcard_update_none cops p) hcritM
                    jL j hjL1 hjL2 hjEnd.1 hjEnd.2 (fun i h ↦ hLfree i (hsub_next h)) hfree_minus
                have hne_cap : colCapEdge P.hk j ≠ colCapEdge P.hk jL := by
                  intro h
                  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                    (have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h1
                     dsimp at this; omega)
                refine ⟨colCapEdge P.hk jL, T, ?_,
                  ih (by omega) copsNext false jL ⟨hjL1, hjL2⟩ hLfree hfarN⟩
                rw [validNonBlockingMove_iff]
                refine ⟨colCapEdge_mem_edgeSet P.hk jL, hComp, fun u v hadj ↦ ?_,
                  fun i c' hi u hrel ↦ ?_⟩
                · have hdec : @TwistsEdge (GridPos k P.totalLen) LinearOrder.toDecidableEq T u v =
                      @TwistsEdge (GridPos k P.totalLen) instDecidableEqGridPos T u v := by congr
                  rw [hdec]; simp [hne_cap, hTw u v hadj, or_comm]
                · exact hfix u ((hmem_copSet copsMinus _).2 ⟨i, c', hi,
                    (gridClass_eq_iff P).2 (P.gridComp_symm hrel)⟩)
          · -- Neither `Wminus` nor `Wnext` is `t`-critical: stay in `side`!
            obtain ⟨j', T, hj'End, hj'free, hmov⟩ := hstay (fun y hy ↦ absurd ⟨y, hy⟩ hcritM)
            exact ⟨colCapEdge P.hk j', T, hmov,
              ih (by omega) copsNext side j' hj'End hj'free (fun y hy ↦ absurd ⟨y, hy⟩ hcritN)⟩
  rcases hj₀ with hL | hR
  · exact hmain _ le_rfl (fun _ ↦ none) false j₀ hL (fun i h ↦ by simp [hmem_copSet] at h)
      (fun y hy ↦ by have ⟨C, hC⟩ := hy.1 ⟨0, by omega⟩; simp [mem_rowClasses, hmem_copSet] at hC)
  · exact hmain _ le_rfl (fun _ ↦ none) true j₀ hR (fun i h ↦ by simp [hmem_copSet] at h)
      (fun y hy ↦ by have ⟨C, hC⟩ := hy.1 ⟨0, by omega⟩; simp [mem_rowClasses, hmem_copSet] at hC)

/-- **Compiling witness for `## Formalization Notes`**:
for any `P : GridCompParams k t` with `t ≤ k - 2` (so each row period satisfies `P.rowPeriod i <
P.intLen`), the `k`-element set `W = {[(i, P.rowPeriod i)] | i : Fin k}` satisfies:
1. `W.card = k ≤ k + t - 1`,
2. `W` IS `t`-critical on the `J`-torus (`IsTorusCordon P W (fun _ ↦ 0)`),
3. NO `q`-periodic cycle `C` (`q ∣ P.rowPeriod i` on all rows `i` it uses) avoids all vertices
   of `W` at column `0 (mod q)` (contradicting any literal finite-grid reading of
   Lemma `lem:compressed-non-blocking-strategy`), AND
4. NO finite-grid vertical separator `S : Fin k → Fin P.totalLen` inside the compressed interior
   (`∀ i, P.isInterior (S i)`) satisfies `∀ i, gridClass P ⟨i, S i⟩ ∈ rowClasses P W i` and
   `∀ i j, |S i - S j| ≤ k - 1`. -/
theorem literal_cordon_counterexample {k t : ℕ} (P : GridCompParams k t) (ht2 : t ≤ k - 2) :
    ∃ W : Finset (GridClass P),
      W.card = k ∧
      W.card ≤ k + t - 1 ∧
      IsTCritical P W ∧
      (∀ (q : ℕ) (C : PeriodicCycle k q P.hk),
        (∀ i : Fin k, (∃ z : ℤ, C.hEdge i z = true) → q ∣ P.rowPeriod i) →
        ∃ i : Fin k, C.hEdge i 0 = true ∧
          ∃ Cw ∈ rowClasses P W i, classMod P Cw % q = 0) ∧
      (¬ ∃ S : Fin k → Fin P.totalLen,
        (∀ i, P.isInterior (S i)) ∧
        (∀ i, gridClass P ⟨i, S i⟩ ∈ rowClasses P W i) ∧
        (∀ i j : Fin k, (S i).val ≤ (S j).val + (k - 1))) := by
  have hk := P.hk
  have ht1 := P.ht1
  have hJ := P.fullPeriod_pos
  have htot := P.totalLen_eq
  have hf := P.fLen_eq
  -- Show `P.rowPeriod i < P.intLen` for every `i` using `t ≤ k - 2`!
  have hP_lt_int : ∀ i : Fin k, P.rowPeriod i < P.intLen := by
    intro i
    -- There is some `s : Fin k` not in `{rowShift i u | u : Fin (t + 1)}` (since `t + 1 < k`).
    let used : Finset (Fin k) := Finset.univ.image fun u : Fin (t + 1) ↦ rowShift (by omega) i u.val
    have hcard_u : used.card ≤ t + 1 := Finset.card_image_le.trans (by simp)
    have hdiff : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 h)
      simp at this; omega
    obtain ⟨s, hs⟩ := hdiff
    have hs_not : s ∉ used := (Finset.mem_sdiff.1 hs).2
    have hcop : Nat.Coprime (P.p s) (P.rowPeriod i) := by
      rw [P.rowPeriod_eq]
      refine (P.hp_cop_f s).symm.mul_right (Nat.Coprime.prod_right fun u _ ↦ P.hp_cop s _ ?_)
      intro heq
      exact hs_not (Finset.mem_image.2 ⟨u, Finset.mem_univ u,
        Fin.ext ((rowShift_val (by omega) i u.val).trans (congrArg Fin.val heq).symm)⟩)
    have hdvd_both : P.p s * P.rowPeriod i ∣ P.fullPeriod :=
      hcop.mul_dvd_of_dvd_of_dvd (P.p_dvd_fullPeriod s) (P.rowPeriod_dvd_fullPeriod i)
    have hle : P.p s * P.rowPeriod i ≤ P.fullPeriod := Nat.le_of_dvd hJ hdvd_both
    have h2 : 2 * P.intLen = P.fullPeriod := P.two_mul_intLen
    have hps := P.hp_ge s
    have hPr := P.twelve_le_rowPeriod i
    nlinarith
  have hP_lt_tot : ∀ i : Fin k, P.rowPeriod i < P.totalLen := fun i ↦ by
    have := hP_lt_int i; omega
  let W : Finset (GridClass P) :=
    Finset.univ.image fun i : Fin k ↦ gridClass P ⟨i, ⟨P.rowPeriod i, hP_lt_tot i⟩⟩
  have hrow_W : ∀ i : Fin k,
      rowClasses P W i = {gridClass P ⟨i, ⟨P.rowPeriod i, hP_lt_tot i⟩⟩} := by
    intro i
    ext C
    simp only [mem_rowClasses, W, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      simp only [classRow_mk] at hj
      subst hj; rfl
    · rintro rfl
      exact ⟨⟨i, rfl⟩, classRow_mk P _⟩
  have hW_card : W.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := congrArg (classRow P) hab
      simpa using this
  refine ⟨W, hW_card, by omega, ?_, ?_, ?_⟩
  · -- `y := fun _ ↦ 0` is a torus `t`-virtual cordon for `W`!
    refine ⟨fun _ ↦ 0, fun i ↦ by rw [hrow_W i]; simp, fun i C hC ↦ ?_, fun _ _ ↦ by simp⟩
    rw [hrow_W i] at hC
    have hEq := Finset.singleton_injective hC
    subst hEq; simp
  · -- No `q`-periodic cycle avoids `W` at column `0 (mod q)`!
    intro q C hq_dvd
    have hex : ∃ i : Fin k, C.hEdge i 0 = true := by
      by_contra hno
      push Not at hno
      have hfn : (fun i : Fin k ↦ C.hEdge i 0) = fun _ ↦ false :=
        funext fun i ↦ Bool.eq_false_iff.2 (hno i)
      have := C.odd_cut
      rw [hfn, fold_xor_const_false] at this
      exact Bool.false_ne_true this
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, gridClass P ⟨i, ⟨P.rowPeriod i, hP_lt_tot i⟩⟩, by rw [hrow_W i]; simp, ?_⟩
    simp
  · -- No finite-grid interior separator `S` exists!
    rintro ⟨S, hSint, hSmem, hSdiam⟩
    have hSmod : ∀ i : Fin k, (S i).val % P.rowPeriod i = 0 := by
      intro i
      have h1 := hSmem i
      rw [hrow_W i, Finset.mem_singleton, gridClass_eq_iff] at h1
      rcases (P.gridComp_iff _ _).1 h1 with hEq | ⟨_, _, _, hm⟩
      · have hcol := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) hEq
        dsimp at hcol; rw [hcol, Nat.mod_self]
      · simpa using hm
    have hSeq : ∀ i j : Fin k, (S i).val = (S j).val := by
      intro i j
      have hd1 : 4 * k ∣ (S i).val :=
        (P.four_k_dvd_rowPeriod i).trans (Nat.dvd_of_mod_eq_zero (hSmod i))
      have hd2 : 4 * k ∣ (S j).val :=
        (P.four_k_dvd_rowPeriod j).trans (Nat.dvd_of_mod_eq_zero (hSmod j))
      have h1 := hSdiam i j
      have h2 := hSdiam j i
      rcases le_total (S j).val (S i).val with hle | hle
      · have hd : 4 * k ∣ (S i).val - (S j).val := Nat.dvd_sub hd1 hd2
        have h0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
      · have hd : 4 * k ∣ (S j).val - (S i).val := Nat.dvd_sub hd2 hd1
        have h0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
    let x := (S ⟨0, by omega⟩).val
    have h4k_x : 4 * k ∣ x :=
      (P.four_k_dvd_rowPeriod ⟨0, by omega⟩).trans (Nat.dvd_of_mod_eq_zero (hSmod ⟨0, by omega⟩))
    have hps_x : ∀ s : Fin k, P.p s ∣ x := fun s ↦ by
      have hx : x = (S s).val := hSeq ⟨0, by omega⟩ s
      rw [hx]
      have h1 : P.p s ∣ P.rowPeriod s := by
        simpa [Nat.mod_eq_of_lt s.isLt] using P.p_dvd_rowPeriod_of_shift s ⟨0, by omega⟩
      exact h1.trans (Nat.dvd_of_mod_eq_zero (hSmod s))
    have hJ_x : P.fullPeriod ∣ x := by
      rw [P.fullPeriod_eq]
      exact (Nat.Coprime.prod_right fun s _ ↦ P.hp_cop_f s).mul_dvd_of_dvd_of_dvd h4k_x
        (prod_dvd_of_pairwise_coprime Finset.univ P.p x (fun a _ b _ hne ↦ P.hp_cop a b hne)
          (fun s _ ↦ hps_x s))
    have hx_int := (P.isInterior_iff (S ⟨0, by omega⟩)).1 (hSint ⟨0, by omega⟩)
    have hx_pos : 0 < x := by dsimp [x]; omega
    have hJ_le : P.fullPeriod ≤ x := Nat.le_of_dvd hx_pos hJ_x
    have h2 := P.two_mul_intLen
    have hint_ge := P.intLen_ge
    have hpow : 4 ≤ (4 * k) ^ k :=
      calc 4 ≤ 4 * k := by omega
        _ = (4 * k) ^ 1 := (pow_one _).symm
        _ ≤ (4 * k) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [x] at hJ_le
    nlinarith [hx_int.2]

end InEndAndNonBlockingLB

end Papers.arxiv_2407_17947

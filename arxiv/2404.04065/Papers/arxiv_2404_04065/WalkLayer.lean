module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.Defs

/-!
# Layer-by-Layer Walk Characterization of the Discrete Fréchet Distance

Establishes structural walk-splitting lemmas for `discreteFrechet` directly from `IsFrechetWalk`
without unfolding opaque definitions from `Defs.lean`:

* `max_endpoints_le_discreteFrechet`: `max (dist (A 0) (B 0)) (dist (A (m-1)) (B (n-1))) ≤ d_dF`.
* `takeCurve`: length-`k` prefix of a curve.
* `discreteFrechet_one_le_iff`: base layer (`k = 1`).
* `discreteFrechet_succ_le_iff`: inductive layer (`j + 1`) decomposing a monotone walk into a
  prefix walk on `B[0..j-1]` and a suffix matched to `B j`.
-/

public section

namespace Papers.arxiv_2404_04065

/-- Endpoint lower bound directly in terms of `max` of first and last pair distances. -/
theorem max_endpoints_le_discreteFrechet {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (A : Curve X m) (B : Curve X n) (hm : 0 < m) (hn : 0 < n) :
    max (dist (A ⟨0, hm⟩) (B ⟨0, hn⟩))
      (dist (A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
        (B ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)) ≤ discreteFrechet A B hm hn := by
  obtain ⟨w, ⟨hh, hl, _⟩, hcost⟩ := exists_optimal_frechetWalk A B hm hn
  rw [← hcost]
  exact max_le (dist_le_walkCost A B (List.mem_of_head? hh))
    (dist_le_walkCost A B (List.mem_of_getLast? hl))

/-- Prefix curve of length `k` taking the first `k` vertices of `A`. -/
@[expose] def takeCurve {X : Type*} {m : ℕ} (A : Curve X m) (k : ℕ) (hk : k ≤ m) : Curve X k :=
  fun i ↦ A ⟨i.val, by omega⟩

/-- Indexing evaluation of `takeCurve`. -/
theorem takeCurve_apply {X : Type*} {m : ℕ} (A : Curve X m) (k : ℕ) (hk : k ≤ m) (i : Fin k) :
    takeCurve A k hk i = A ⟨i.val, by omega⟩ := rfl

/-- Base layer (`k = 1`): `d_dF(A, B) ≤ r` iff every vertex of `A` lies within `r` of `B 0`. -/
theorem discreteFrechet_one_le_iff {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (A : Curve X m) (hm : 0 < m) (B : Curve X 1) (r : ℝ) :
    discreteFrechet A B hm Nat.zero_lt_one ≤ r ↔
      ∀ t : Fin m, dist (A t) (B ⟨0, Nat.zero_lt_one⟩) ≤ r := by
  have hB : B = fun _ : Fin 1 ↦ B ⟨0, Nat.zero_lt_one⟩ := by
    funext i; fin_cases i; rfl
  rw [hB, discreteFrechet_single_right, dMax_le_iff]

private lemma walkChain_mono_head {m n : ℕ} {l : List (Fin m × Fin n)} (hc : l.IsChain WalkStep) :
    ∀ {u p}, l.head? = some u → p ∈ l → u.1.val ≤ p.1.val ∧ u.2.val ≤ p.2.val := by
  induction l with
  | nil => intro _ _ h; simp at h
  | cons x tl ih =>
    intro u p hhd hp
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    rcases List.mem_cons.mp hp with rfl | hptl
    · exact ⟨le_rfl, le_rfl⟩
    · cases tl with
      | nil => simp at hptl
      | cons y tl' =>
        rw [List.isChain_cons_cons] at hc
        have hstep : x.1.val ≤ y.1.val ∧ x.2.val ≤ y.2.val := by
          rcases hc.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have h2 := ih hc.2 rfl hptl
        exact ⟨hstep.1.trans h2.1, hstep.2.trans h2.2⟩

private lemma walkChain_mono_last {m n : ℕ} {l : List (Fin m × Fin n)} (hc : l.IsChain WalkStep) :
    ∀ {v p}, l.getLast? = some v → p ∈ l → p.1.val ≤ v.1.val ∧ p.2.val ≤ v.2.val := by
  induction l with
  | nil => intro _ _ h; simp at h
  | cons x tl ih =>
    intro v p hlst hp
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlst; subst hlst
      rcases List.mem_cons.mp hp with rfl | hnil
      · exact ⟨le_rfl, le_rfl⟩
      · simp at hnil
    | cons y tl' =>
      rw [List.isChain_cons_cons] at hc
      have hlst' : (y :: tl').getLast? = some v := by simpa using hlst
      rcases List.mem_cons.mp hp with rfl | hptl
      · have hstep : p.1.val ≤ y.1.val ∧ p.2.val ≤ y.2.val := by
          rcases hc.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have h2 := ih hc.2 hlst' List.mem_cons_self
        exact ⟨hstep.1.trans h2.1, hstep.2.trans h2.2⟩
      · exact ih hc.2 hlst' hptl

private lemma walkChain_hits_fst {m n : ℕ} {l : List (Fin m × Fin n)} (hc : l.IsChain WalkStep) :
    ∀ {u v}, l.head? = some u → l.getLast? = some v →
      ∀ t : ℕ, u.1.val ≤ t → t ≤ v.1.val → ∃ p ∈ l, p.1.val = t := by
  induction l with
  | nil => intro _ _ h; simp at h
  | cons x tl ih =>
    intro u v hhd hlst t hut htv
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    by_cases htu : t = x.1.val
    · exact ⟨x, List.mem_cons_self, htu.symm⟩
    · cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlst; subst hlst; omega
      | cons y tl' =>
        rw [List.isChain_cons_cons] at hc
        have hstep : y.1.val ≤ x.1.val + 1 := by
          rcases hc.1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        have hlst' : (y :: tl').getLast? = some v := by simpa using hlst
        obtain ⟨p, hp, hpeq⟩ := ih hc.2 rfl hlst' t (by omega) htv
        exact ⟨p, List.mem_cons_of_mem x hp, hpeq⟩

private lemma walkChain_split_snd {m j : ℕ} (w : List (Fin m × Fin (j + 1)))
    (hc : w.IsChain WalkStep) :
    ∀ u v, w.head? = some u → w.getLast? = some v → u.2.val < j → v.2.val = j →
      ∃ (w₁ w₂ : List (Fin m × Fin (j + 1))) (a b : Fin m × Fin (j + 1)),
        w = w₁ ++ w₂ ∧ w₁.head? = some u ∧ w₁.getLast? = some a ∧
        w₂.head? = some b ∧ w₂.getLast? = some v ∧
        w₁.IsChain WalkStep ∧ w₂.IsChain WalkStep ∧ WalkStep a b ∧
        (∀ p ∈ w₁, p.2.val < j) ∧ (∀ p ∈ w₂, p.2.val = j) := by
  induction w with
  | nil => intro _ _ h; simp at h
  | cons x tl ih =>
    intro u v hhd hlst hu hv
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlst; subst hlst; omega
    | cons y tl' =>
      rw [List.isChain_cons_cons] at hc
      have hlst' : (y :: tl').getLast? = some v := by simpa using hlst
      by_cases hy : y.2.val < j
      · obtain ⟨w₁, w₂, a, b, heq, h1h, h1l, h2h, h2l, h1c, h2c, hab, h1p, h2p⟩ :=
          ih hc.2 y v rfl hlst' hy hv
        refine ⟨x :: w₁, w₂, a, b, by rw [heq]; rfl, rfl, ?_, h2h, h2l, ?_, h2c, hab, ?_, h2p⟩
        · cases w₁ with
          | nil => simp at h1h
          | cons z zs => simpa using h1l
        · cases w₁ with
          | nil => simp at h1h
          | cons z zs =>
            simp only [List.head?_cons, Option.some.injEq] at h1h; subst h1h
            exact List.isChain_cons_cons.mpr ⟨hc.1, h1c⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hu
          · exact h1p p hp'
      · have hyj : y.2.val = j := by omega
        refine ⟨[x], y :: tl', x, y, rfl, rfl, rfl, rfl, hlst', List.isChain_singleton _,
          hc.2, hc.1, by simp [hu], fun p hp ↦ ?_⟩
        have hle := (walkChain_mono_head hc.2 rfl hp).2
        omega

private lemma isChain_append_walk {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α} {a b : α}
    (hc1 : l₁.IsChain R) (hc2 : l₂.IsChain R)
    (hl1 : l₁.getLast? = some a) (hh2 : l₂.head? = some b) (hab : R a b) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simp at hl1
  | cons x tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl1; subst hl1
      cases l₂ with
      | nil => simp at hh2
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hh2; subst hh2
        exact List.isChain_cons_cons.mpr ⟨hab, hc2⟩
    | cons y tl' =>
      rw [List.isChain_cons_cons] at hc1
      have hl1' : (y :: tl').getLast? = some a := by simpa using hl1
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      exact ⟨hc1.1, ih hc1.2 hl1'⟩

/-- Inductive layer (`j + 1`): `d_dF(A, B) ≤ r` iff there exists a split index `s < m` where
`d_dF(A[0..s], B[0..j-1]) ≤ r` and either `[s, m-1]` (vertical transition) or `[s + 1, m-1]`
(diagonal transition, `s + 1 < m`) lies entirely within distance `r` of `B j`. -/
theorem discreteFrechet_succ_le_iff {X : Type*} [PseudoMetricSpace X] {m j : ℕ}
    (A : Curve X m) (B : Curve X (j + 1)) (hm : 0 < m) (hj : 0 < j) (r : ℝ) :
    discreteFrechet A B hm (Nat.succ_pos j) ≤ r ↔
      ∃ s : ℕ, ∃ hs : s < m,
        discreteFrechet (takeCurve A (s + 1) (by omega)) (takeCurve B j (by omega))
          (Nat.succ_pos s) hj ≤ r ∧
        ((∀ t : Fin m, s ≤ t.val → dist (A t) (B ⟨j, by omega⟩) ≤ r) ∨
         (s + 1 < m ∧ ∀ t : Fin m, s + 1 ≤ t.val → dist (A t) (B ⟨j, by omega⟩) ≤ r)) := by
  constructor
  · intro hle
    have hr : 0 ≤ r := (discreteFrechet_nonneg A B hm (Nat.succ_pos j)).trans hle
    obtain ⟨w, ⟨hh, hl, hc⟩, hall⟩ := (discreteFrechet_le_iff A B hm (Nat.succ_pos j) hr).mp hle
    obtain ⟨w₁, w₂, a, b, hweq, h1h, h1l, h2h, h2l, h1c, h2c, hab, h1p, h2p⟩ :=
      walkChain_split_snd w hc (⟨0, hm⟩, ⟨0, Nat.succ_pos j⟩)
        (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ⟨j, by omega⟩) hh hl hj rfl
    have ha2_lt : a.2.val < j := h1p a (List.mem_of_getLast? h1l)
    have hb2_eq : b.2.val = j := h2p b (List.mem_of_head? h2h)
    have ha2_eq : a.2.val = j - 1 ∧ (b.1.val = a.1.val ∨ b.1.val = a.1.val + 1) := by
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    refine ⟨a.1.val, a.1.isLt, ?_, ?_⟩
    · rw [discreteFrechet_le_iff _ _ _ _ hr]
      let f : {p // p ∈ w₁} → Fin (a.1.val + 1) × Fin j := fun ⟨p, hp⟩ ↦
        (⟨p.1.val, by have := (walkChain_mono_last h1c h1l hp).1; omega⟩, ⟨p.2.val, h1p p hp⟩)
      let w₁' : List (Fin (a.1.val + 1) × Fin j) := w₁.attach.map f
      have hw1_ne : w₁ ≠ [] := by intro h; rw [h] at h1h; simp at h1h
      have hw1_pos : 0 < w₁.length := List.length_pos_of_ne_nil hw1_ne
      have hw1'_ne : w₁' ≠ [] := by simp [w₁', hw1_ne]
      refine ⟨w₁', ⟨?_, ?_, ?_⟩, ?_⟩
      · have h0 : w₁[0]'hw1_pos = (⟨0, hm⟩, ⟨0, Nat.succ_pos j⟩) := by
          have := List.head?_eq_some_head hw1_ne
          rw [h1h, Option.some.injEq, List.head_eq_getElem_zero] at this
          exact this.symm
        rw [List.head?_eq_some_head hw1'_ne, Option.some.injEq, List.head_eq_getElem_zero]
        simp only [w₁', List.getElem_map, List.getElem_attach, f]
        exact Prod.ext (Fin.ext (by simp [h0])) (Fin.ext (by simp [h0]))
      · have hl : w₁[w₁.length - 1]'(Nat.sub_lt hw1_pos Nat.zero_lt_one) = a := by
          have := List.getLast?_eq_some_getLast hw1_ne
          rw [h1l, Option.some.injEq, List.getLast_eq_getElem] at this
          exact this.symm
        rw [List.getLast?_eq_some_getLast hw1'_ne, Option.some.injEq, List.getLast_eq_getElem]
        simp only [w₁', List.length_map, List.length_attach, List.getElem_map, List.getElem_attach,
          f]
        exact Prod.ext (Fin.ext (by simp [hl])) (Fin.ext (by simp [hl, ha2_eq.1]))
      · rw [List.isChain_iff_getElem]
        intro idx hidx
        simp only [w₁', List.length_map, List.length_attach] at hidx
        simp only [w₁', List.getElem_map, List.getElem_attach, f]
        have hstep := (List.isChain_iff_getElem.mp h1c) idx hidx
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · intro p hp
        obtain ⟨⟨q, hq⟩, _, rfl⟩ := List.mem_map.mp hp
        have hqw : q ∈ w := by rw [hweq]; exact List.mem_append_left _ hq
        exact hall q hqw
    · rcases ha2_eq.2 with hsame | hdiag
      · left; intro t ht
        have htv : t.val ≤
            ((⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin m),
              (⟨j, by omega⟩ : Fin (j + 1))).1.val := by
          dsimp; omega
        obtain ⟨p, hp, hpfst⟩ := walkChain_hits_fst h2c h2h h2l t.val (by omega) htv
        have hp2 : p.2 = ⟨j, by omega⟩ := Fin.ext (h2p p hp)
        have hp1 : p.1 = t := Fin.ext hpfst
        have hpw : p ∈ w := by rw [hweq]; exact List.mem_append_right _ hp
        have hd := hall p hpw
        rwa [hp1, hp2] at hd
      · right; refine ⟨by omega, fun t ht ↦ ?_⟩
        have htv : t.val ≤
            ((⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin m),
              (⟨j, by omega⟩ : Fin (j + 1))).1.val := by
          dsimp; omega
        obtain ⟨p, hp, hpfst⟩ := walkChain_hits_fst h2c h2h h2l t.val (by omega) htv
        have hp2 : p.2 = ⟨j, by omega⟩ := Fin.ext (h2p p hp)
        have hp1 : p.1 = t := Fin.ext hpfst
        have hpw : p ∈ w := by rw [hweq]; exact List.mem_append_right _ hp
        have hd := hall p hpw
        rwa [hp1, hp2] at hd
  · rintro ⟨s, hs, hpref, hcase⟩
    have hr : 0 ≤ r := (discreteFrechet_nonneg _ _ _ _).trans hpref
    obtain ⟨w₁, ⟨h1h, h1l, h1c⟩, h1all⟩ := (discreteFrechet_le_iff _ _ _ _ hr).mp hpref
    let emb : Fin (s + 1) × Fin j → Fin m × Fin (j + 1) :=
      fun p ↦ (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
    let w₁' : List (Fin m × Fin (j + 1)) := w₁.map emb
    have hw1_ne : w₁ ≠ [] := by intro h; rw [h] at h1h; simp at h1h
    have hw1'_h : w₁'.head? = some (⟨0, hm⟩, ⟨0, Nat.succ_pos j⟩) := by
      simp [w₁', List.head?_map, h1h, emb]
    have hw1'_l : w₁'.getLast? = some (⟨s, hs⟩, ⟨j - 1, by omega⟩) := by
      simp only [w₁', List.getLast?_map, h1l, Option.map_some, emb]; rfl
    have hw1'_c : w₁'.IsChain WalkStep := by
      rw [List.isChain_iff_getElem]
      intro idx hidx
      simp only [w₁', List.length_map] at hidx
      simp only [w₁', List.getElem_map, emb]
      have hstep := (List.isChain_iff_getElem.mp h1c) idx hidx
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hbuild : ∀ (start : ℕ) (hstart_lt : start < m)
        (hstep0 : WalkStep ((⟨s, hs⟩, ⟨j - 1, by omega⟩) : Fin m × Fin (j + 1))
          (⟨start, hstart_lt⟩, ⟨j, by omega⟩))
        (hsuf : ∀ t : Fin m, start ≤ t.val → dist (A t) (B ⟨j, by omega⟩) ≤ r),
        discreteFrechet A B hm (Nat.succ_pos j) ≤ r := by
      intro start hstart_lt hstep0 hsuf
      rw [discreteFrechet_le_iff A B hm (Nat.succ_pos j) hr]
      let w₂ : List (Fin m × Fin (j + 1)) :=
        (List.finRange (m - start)).map fun k ↦ (⟨start + k.val, by omega⟩, ⟨j, by omega⟩)
      have hw2_ne : w₂ ≠ [] := by
        simp [w₂, List.eq_nil_iff_length_eq_zero]; omega
      have hw2_h : w₂.head? = some (⟨start, hstart_lt⟩, ⟨j, by omega⟩) := by
        rw [List.head?_eq_some_head hw2_ne, Option.some.injEq, List.head_eq_getElem_zero]
        simp only [w₂, List.getElem_map, List.getElem_finRange]
        exact Prod.ext (Fin.ext (by simp)) rfl
      have hw2_l : w₂.getLast? = some (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ⟨j, by omega⟩) := by
        rw [List.getLast?_eq_some_getLast hw2_ne, Option.some.injEq]
        rw [List.getLast_eq_getElem]
        simp only [w₂, List.length_map, List.length_finRange, List.getElem_map,
          List.getElem_finRange]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      have hw2_c : w₂.IsChain WalkStep := by
        rw [List.isChain_iff_getElem]
        intro idx hidx
        simp only [w₂, List.length_map, List.length_finRange] at hidx
        simp only [w₂, List.getElem_map, List.getElem_finRange]
        exact Or.inl ⟨by dsimp; omega, rfl⟩
      refine ⟨w₁' ++ w₂, ⟨?_, ?_, isChain_append_walk hw1'_c hw2_c hw1'_l hw2_h hstep0⟩, ?_⟩
      · have hw1'_ne : w₁' ≠ [] := by simp [w₁', hw1_ne]
        rw [List.head?_append_of_ne_nil _ hw1'_ne, hw1'_h]
      · rw [List.getLast?_append_of_ne_nil _ hw2_ne, hw2_l]; rfl
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp1
          exact h1all q hq
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp2
          exact hsuf ⟨start + k.val, by omega⟩ (by dsimp; omega)
    rcases hcase with h1 | ⟨hlt, h2⟩
    · exact hbuild s hs (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)) h1
    · exact hbuild (s + 1) hlt (Or.inr (Or.inr ⟨rfl, by dsimp; omega⟩)) h2

end Papers.arxiv_2404_04065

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

public import Papers.arxiv_2408_01837.TakSnakeDefs

/-!
# Periodic Band Walk Completion for the Snake Diagrams

This module establishes the uniform periodic $6$-column snake-band 2-move walk completion theorem
(`exists_walk_band`) for `takSnakeBand` strips of width at least `4` and height at least `4`
(`arXiv:2408.01837v1`, Proposition `\ref{prop:snake}`).

## Main declarations

- `Papers.arxiv_2408_01837.exists_walk_band`

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`):
  - Section 3, Proposition `\ref{prop:snake}` and Figure `\ref{fig:snake diagram}` (lines 433–569).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837

open Combinatorics.Grid

section SnakeBandWalk

private abbrev mkPt {n : ℕ} (x y : ℕ) (hx : x < n) (hy : y < n) : Fin n × Fin n :=
  (⟨x, hx⟩, ⟨y, hy⟩)

private lemma ite_pos_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private lemma ite_neg_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hc ↦ absurd hc h

private lemma adj_grid {n : ℕ} {a b : Fin n × Fin n}
    (h : (a.1.val = b.1.val ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
      (a.2.val = b.2.val ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))) :
    (rectGridGraph n n).Adj a b := by
  rw [rectGridGraph_adj_iff, Fin.ext_iff, Fin.ext_iff]; exact h

private lemma adj_coords {n : ℕ} {u v : Fin n × Fin n} (hadj : (rectGridGraph n n).Adj u v) :
    (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
  rw [rectGridGraph_adj_iff, Fin.ext_iff, Fin.ext_iff] at hadj; exact hadj

private lemma mem_ins2_p {α : Type*} [DecidableEq α] {p q : α} {S : Finset α} :
    p ∈ insert q (insert p S) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self p S)

private lemma mem_ins2_q {α : Type*} [DecidableEq α] {p q : α} {S : Finset α} :
    q ∈ insert q (insert p S) :=
  Finset.mem_insert_self q (insert p S)

private lemma mem_ins2_S {α : Type*} [DecidableEq α] {p q x : α} {S : Finset α} (hx : x ∈ S) :
    x ∈ insert q (insert p S) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)

private lemma mem_ins2_of_eq_p {n : ℕ} {a p q : Fin n × Fin n} {S : Finset (Fin n × Fin n)}
    (h1 : a.1.val = p.1.val) (h2 : a.2.val = p.2.val) : a ∈ insert q (insert p S) :=
  (Prod.ext (Fin.ext h1) (Fin.ext h2)) ▸ mem_ins2_p

private lemma mem_ins2_of_eq_q {n : ℕ} {a p q : Fin n × Fin n} {S : Finset (Fin n × Fin n)}
    (h1 : a.1.val = q.1.val) (h2 : a.2.val = q.2.val) : a ∈ insert q (insert p S) :=
  (Prod.ext (Fin.ext h1) (Fin.ext h2)) ▸ mem_ins2_q

private lemma notMem_insert_iff_coord {n : ℕ} {q p : Fin n × Fin n} {S : Finset (Fin n × Fin n)}
    (hne : q.1.val ≠ p.1.val ∨ q.2.val ≠ p.2.val) (hqS : q ∉ S) :
    q ∉ insert p S := by
  rw [Finset.mem_insert, not_or]
  refine ⟨fun h ↦ ?_, hqS⟩
  rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff] at h
  omega

private lemma exists_walk_vert_segment_bounded {n : ℕ} {S : Finset (Fin n × Fin n)} (c : Fin n)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n)
    (hmem : ∀ y : Fin n, a ≤ y.1 → y.1 ≤ b → (c, y) ∈ S) :
    ∃ w : (rectGridGraph n n).Walk (c, ⟨a, by omega⟩) (c, ⟨b, hb⟩),
      ∀ p ∈ w.support, p ∈ S ∧ p.1 = c := by
  induction b, hab using Nat.le_induction with
  | base =>
    exact ⟨.nil, fun p hp ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
      exact ⟨hp ▸ hmem ⟨a, hb⟩ le_rfl le_rfl, by simp [hp]⟩⟩
  | @succ k hk ih =>
    have hk_lt : k < n := by omega
    obtain ⟨w, hw⟩ := ih hk_lt fun y hy1 hy2 ↦ hmem y hy1 (by omega)
    have hadj : (rectGridGraph n n).Adj (c, ⟨k, hk_lt⟩) (c, ⟨k + 1, hb⟩) :=
      adj_grid (.inl ⟨rfl, .inl rfl⟩)
    refine ⟨w.append (.cons hadj .nil), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hw p h1
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at h2
      subst h2; exact ⟨hmem ⟨k + 1, hb⟩ (Nat.le_succ_of_le hk) le_rfl, rfl⟩

private lemma exists_walk_horiz_segment_bounded {n : ℕ} {S : Finset (Fin n × Fin n)} (r : Fin n)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n)
    (hmem : ∀ x : Fin n, a ≤ x.1 → x.1 ≤ b → (x, r) ∈ S) :
    ∃ w : (rectGridGraph n n).Walk (⟨a, by omega⟩, r) (⟨b, hb⟩, r),
      ∀ p ∈ w.support, p ∈ S ∧ a ≤ p.1.val ∧ p.1.val ≤ b := by
  induction b, hab using Nat.le_induction with
  | base =>
    exact ⟨.nil, fun p hp ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
      subst hp; exact ⟨hmem ⟨a, hb⟩ le_rfl le_rfl, le_rfl, le_rfl⟩⟩
  | @succ k hk ih =>
    have hk_lt : k < n := by omega
    obtain ⟨w, hw⟩ := ih hk_lt fun x hx1 hx2 ↦ hmem x hx1 (by omega)
    have hadj : (rectGridGraph n n).Adj (⟨k, hk_lt⟩, r) (⟨k + 1, hb⟩, r) :=
      adj_grid (.inr ⟨rfl, .inl rfl⟩)
    refine ⟨w.append (.cons hadj .nil), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨hpS, h1, h2⟩ := hw p h1
      exact ⟨hpS, h1, by omega⟩
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at h2
      subst h2; exact ⟨hmem ⟨k + 1, hb⟩ (Nat.le_succ_of_le hk) le_rfl, Nat.le_succ_of_le hk, le_rfl⟩

private lemma walk_step_mem_strip {n c : ℕ} {S : Finset (Fin n × Fin n)} {a b d : Fin n × Fin n}
    (hab : (rectGridGraph n n).Adj a b) (ha : a ∈ S) (hac : c ≤ a.1.val ∧ a.1.val ≤ c + 3)
    (hw : ∃ w : (rectGridGraph n n).Walk b d,
      ∀ z ∈ w.support, z ∈ S ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3) :
    ∃ w : (rectGridGraph n n).Walk a d,
      ∀ z ∈ w.support, z ∈ S ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3 := by
  obtain ⟨w, hw⟩ := hw
  refine ⟨.cons hab w, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
  exact hz.elim (fun h ↦ h ▸ ⟨ha, hac⟩) (hw z)

private lemma walk_append_mem_strip {n c : ℕ} {S : Finset (Fin n × Fin n)} {a b d : Fin n × Fin n}
    (hw1 : ∃ w : (rectGridGraph n n).Walk a b,
      ∀ z ∈ w.support, z ∈ S ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3)
    (hw2 : ∃ w : (rectGridGraph n n).Walk b d,
      ∀ z ∈ w.support, z ∈ S ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3) :
    ∃ w : (rectGridGraph n n).Walk a d,
      ∀ z ∈ w.support, z ∈ S ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3 := by
  obtain ⟨w1, h1⟩ := hw1; obtain ⟨w2, h2⟩ := hw2
  refine ⟨w1.append w2, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
  exact hz.elim (h1 z) fun h ↦ h2 z (List.tail_subset _ h)

private lemma walk_reverse_mem_strip {n c : ℕ} {S : Finset (Fin n × Fin n)} {a b : Fin n × Fin n}
    (hw : ∃ w : (rectGridGraph n n).Walk a b,
      ∀ z ∈ w.support, z ∈ S ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3) :
    ∃ w : (rectGridGraph n n).Walk b a,
      ∀ z ∈ w.support, z ∈ S ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3 := by
  obtain ⟨w, hw⟩ := hw
  refine ⟨w.reverse, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
  exact hw z hz

private lemma strip0_mid_walk {n h y0 c : ℕ} {S : Finset (Fin n × Fin n)}
    (hh : 4 ≤ h) (hc3 : c + 3 < n) (hyh : y0 + h ≤ n)
    (hcol0 : ∀ y : Fin n, y0 + 2 ≤ y.val → y.val ≤ y0 + h - 1 → (⟨c, by omega⟩, y) ∈ S)
    (hcol3 : ∀ y : Fin n, y0 ≤ y.val → y.val ≤ y0 + h - 3 → (⟨c + 3, hc3⟩, y) ∈ S)
    {p q : Fin n × Fin n} (hqS : q ∉ S)
    (hpy_lo : y0 + 2 ≤ p.2.val) (hpy_hi : p.2.val ≤ y0 + h - 3) (hqy : q.2 = p.2)
    (h12 : (p.1.val = c + 1 ∧ q.1.val = c + 2) ∨ (p.1.val = c + 2 ∧ q.1.val = c + 1)) :
    ∃ q' : Fin n × Fin n, q' ∉ insert p S ∧ c ≤ q'.1.val ∧ q'.1.val ≤ c + 3 ∧
      y0 ≤ q'.2.val ∧ q'.2.val < y0 + h ∧
      ∃ ux vx : Fin n, c ≤ ux.val ∧ ux.val ≤ c + 3 ∧ c ≤ vx.val ∧ vx.val ≤ c + 3 ∧
        ∃ w : (rectGridGraph n n).Walk (ux, ⟨y0, by omega⟩) (vx, ⟨y0 + h - 1, by omega⟩),
          ∀ z ∈ w.support, z ∈ insert q' (insert p S) ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3 := by
  have hqx : c ≤ q.1.val ∧ q.1.val ≤ c + 3 ∧ q.1.val ≠ p.1.val := by
    rcases h12 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;> omega
  refine ⟨q, notMem_insert_iff_coord (.inl hqx.2.2) hqS, hqx.1, hqx.2.1,
    hqy ▸ by omega, hqy ▸ by omega, ⟨c + 3, hc3⟩, ⟨c, by omega⟩, by dsimp only; omega,
    le_rfl, le_rfl, by dsimp only; omega, ?_⟩
  obtain ⟨w1, hw1⟩ := exists_walk_vert_segment_bounded ⟨c + 3, hc3⟩ (a := y0) (b := p.2.val)
    (by omega) p.2.isLt fun y hy1 hy2 ↦ mem_ins2_S (hcol3 y hy1 (by omega))
  obtain ⟨w3, hw3⟩ := exists_walk_vert_segment_bounded ⟨c, by omega⟩ (a := p.2.val)
    (b := y0 + h - 1) (by omega) (by omega) fun y hy1 hy2 ↦ mem_ins2_S (hcol0 y (by omega) hy2)
  refine walk_append_mem_strip
    ⟨w1, fun z hz ↦ ⟨(hw1 z hz).1, (hw1 z hz).2 ▸ by dsimp only; omega,
      (hw1 z hz).2 ▸ le_rfl⟩⟩
    (walk_append_mem_strip (walk_reverse_mem_strip (exists_walk_horiz_segment_bounded p.2
      (a := c) (b := c + 3) (by omega) hc3 fun x hx1 hx2 ↦ ?_))
      ⟨w3, fun z hz ↦ ⟨(hw3 z hz).1, (hw3 z hz).2 ▸ le_rfl,
        (hw3 z hz).2 ▸ by dsimp only; omega⟩⟩)
  rcases (by omega : x.val = c ∨ x.val = c + 1 ∨ x.val = c + 2 ∨ x.val = c + 3) with
    hx | hx | hx | hx
  · have hx' : x = ⟨c, by omega⟩ := Fin.ext hx
    rw [hx']; exact mem_ins2_S (hcol0 p.2 hpy_lo (by omega))
  · rcases h12 with ⟨hp1, _⟩ | ⟨_, hq1⟩
    · exact mem_ins2_of_eq_p (hx.trans hp1.symm) rfl
    · exact mem_ins2_of_eq_q (hx.trans hq1.symm) (congrArg Fin.val hqy.symm)
  · rcases h12 with ⟨_, hq1⟩ | ⟨hp1, _⟩
    · exact mem_ins2_of_eq_q (hx.trans hq1.symm) (congrArg Fin.val hqy.symm)
    · exact mem_ins2_of_eq_p (hx.trans hp1.symm) rfl
  · have hx' : x = ⟨c + 3, hc3⟩ := Fin.ext hx
    rw [hx']; exact mem_ins2_S (hcol3 p.2 (by omega) hpy_hi)

private lemma exists_walk_band_strip0 {n h y0 c s : ℕ} {S : Finset (Fin n × Fin n)}
    (hh : 4 ≤ h) (hc3 : c + 3 < n) (hyh : y0 + h ≤ n) (hcs : (c + s) % 6 = 0)
    (hband : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) → c ≤ x → x ≤ c + 3 → y0 ≤ y → y < y0 + h →
      (mkPt x y hx hy ∈ S ↔ takSnakeBand h (x + s) (y - y0)))
    (p : Fin n × Fin n) (hpx : p.1.val = c + 1 ∨ p.1.val = c + 2)
    (hpy0 : y0 ≤ p.2.val) (hpy1 : p.2.val < y0 + h) (hpS : p ∉ S) :
    ∃ q : Fin n × Fin n, q ∉ insert p S ∧ c ≤ q.1.val ∧ q.1.val ≤ c + 3 ∧
      y0 ≤ q.2.val ∧ q.2.val < y0 + h ∧
      ∃ ux vx : Fin n, c ≤ ux.val ∧ ux.val ≤ c + 3 ∧ c ≤ vx.val ∧ vx.val ≤ c + 3 ∧
        ∃ w : (rectGridGraph n n).Walk (ux, ⟨y0, by omega⟩) (vx, ⟨y0 + h - 1, by omega⟩),
          ∀ z ∈ w.support, z ∈ insert q (insert p S) ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3 := by
  have hp_nb : ¬ takSnakeBand h (p.1.val + s) (p.2.val - y0) := fun hb ↦
    hpS ((hband p.1.val p.2.val p.1.isLt p.2.isLt (by omega) (by omega) hpy0 hpy1).mpr hb)
  have hcol0 : ∀ y : Fin n, y0 + 2 ≤ y.val → y.val ≤ y0 + h - 1 →
      (⟨c, by omega⟩, y) ∈ S := fun y hy1 hy2 ↦
    (hband c y.val (by omega) y.isLt le_rfl (by omega) (by omega) (by omega)).mpr
      ((takSnakeBand_of_mod0 hcs).mpr ⟨by omega, by omega⟩)
  have hcol3 : ∀ y : Fin n, y0 ≤ y.val → y.val ≤ y0 + h - 3 →
      (⟨c + 3, hc3⟩, y) ∈ S := fun y hy1 hy2 ↦
    (hband (c + 3) y.val hc3 y.isLt (by omega) le_rfl hy1 (by omega)).mpr
      ((takSnakeBand_of_mod3 (by omega)).mpr (by omega))
  have hc1_1 : mkPt (c + 1) (y0 + 1) (by omega) (by omega) ∈ S :=
    (hband (c + 1) (y0 + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr
      ((takSnakeBand_of_mod15 (.inl (by omega))).mpr (.inl (by omega)))
  have hc1_t : mkPt (c + 1) (y0 + h - 1) (by omega) (by omega) ∈ S :=
    (hband (c + 1) (y0 + h - 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).mpr
      ((takSnakeBand_of_mod15 (.inl (by omega))).mpr (.inr (by omega)))
  have hc2_0 : mkPt (c + 2) y0 (by omega) (by omega) ∈ S :=
    (hband (c + 2) y0 (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)).mpr
      ((takSnakeBand_of_mod24 (.inl (by omega))).mpr (.inl (by omega)))
  have hc2_t : mkPt (c + 2) (y0 + h - 2) (by omega) (by omega) ∈ S :=
    (hband (c + 2) (y0 + h - 2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).mpr
      ((takSnakeBand_of_mod24 (.inl (by omega))).mpr (.inr (by omega)))
  rcases hpx with hpx1 | hpx2
  · have hmod1 : (p.1.val + s) % 6 = 1 := by omega
    rw [takSnakeBand_of_mod15 (.inl hmod1)] at hp_nb
    have hpy_cases : p.2.val = y0 ∨ (y0 + 2 ≤ p.2.val ∧ p.2.val ≤ y0 + h - 3) ∨
        p.2.val = y0 + h - 2 := by
      have h1 : p.2.val - y0 ≠ 1 := fun h1 ↦ hp_nb (.inl h1)
      have h2 : p.2.val - y0 + 1 ≠ h := fun h2 ↦ hp_nb (.inr h2)
      omega
    rcases hpy_cases with hpy_b | ⟨hpy_lo, hpy_hi⟩ | hpy_t
    · let q : Fin n × Fin n := mkPt c (y0 + 1) (by omega) (by omega)
      have hqS : q ∉ S := fun hq ↦ by
        have := (takSnakeBand_of_mod0 hcs).mp
          ((hband c (y0 + 1) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)).mp hq)
        omega
      refine ⟨q, notMem_insert_iff_coord (.inl (by dsimp only [q]; omega)) hqS,
        le_rfl, by dsimp only [q]; omega, by dsimp only [q]; omega, by dsimp only [q]; omega,
        ⟨c + 1, by omega⟩, ⟨c, by omega⟩, by dsimp only; omega, by dsimp only; omega,
        le_rfl, by dsimp only; omega, ?_⟩
      refine walk_step_mem_strip (b := mkPt (c + 1) (y0 + 1) (by omega) (by omega))
          (adj_grid (.inl ⟨rfl, .inl rfl⟩))
          (mem_ins2_of_eq_p hpx1.symm hpy_b.symm) ⟨by dsimp only; omega, by dsimp only; omega⟩
        (walk_step_mem_strip (b := q)
            (adj_grid (.inr ⟨rfl, .inr rfl⟩))
            (mem_ins2_S hc1_1) ⟨by dsimp only; omega, by dsimp only; omega⟩
          (walk_step_mem_strip (b := mkPt c (y0 + 2) (by omega) (by omega))
              (adj_grid (.inl ⟨rfl, .inl rfl⟩))
              mem_ins2_q ⟨le_rfl, by dsimp only [q]; omega⟩ ?_))
      obtain ⟨w, hw⟩ := exists_walk_vert_segment_bounded ⟨c, by omega⟩ (a := y0 + 2)
        (b := y0 + h - 1) (by omega) (by omega) fun y hy1 hy2 ↦ mem_ins2_S (hcol0 y hy1 hy2)
      exact ⟨w, fun z hz ↦ ⟨(hw z hz).1, (hw z hz).2 ▸ le_rfl,
        (hw z hz).2 ▸ by dsimp only; omega⟩⟩
    · let q : Fin n × Fin n := mkPt (c + 2) p.2.val (by omega) p.2.isLt
      have hqS : q ∉ S := fun hq ↦ by
        have := (takSnakeBand_of_mod24 (.inl (by omega))).mp
          ((hband (c + 2) p.2.val (by omega) p.2.isLt (by omega) (by omega) hpy0 hpy1).mp hq)
        omega
      exact strip0_mid_walk hh hc3 hyh hcol0 hcol3 hqS hpy_lo hpy_hi rfl (.inl ⟨hpx1, rfl⟩)
    · let q : Fin n × Fin n := mkPt (c + 3) (y0 + h - 2) hc3 (by omega)
      have hqS : q ∉ S := fun hq ↦ by
        have := (takSnakeBand_of_mod3 (by omega)).mp ((hband (c + 3) (y0 + h - 2) hc3 (by omega)
          (by omega) le_rfl (by omega) (by omega)).mp hq)
        omega
      refine ⟨q, notMem_insert_iff_coord (.inl (by dsimp only [q]; omega)) hqS,
        by dsimp only [q]; omega, by dsimp only [q]; omega, by dsimp only [q]; omega,
        by dsimp only [q]; omega, ⟨c + 3, hc3⟩, ⟨c + 1, by omega⟩, by dsimp only; omega, le_rfl,
        by dsimp only; omega, by dsimp only; omega, ?_⟩
      obtain ⟨w0, hw0⟩ := exists_walk_vert_segment_bounded ⟨c + 3, hc3⟩ (a := y0)
        (b := y0 + h - 3) (by omega) (by omega) fun y hy1 hy2 ↦ mem_ins2_S (hcol3 y hy1 hy2)
      refine walk_append_mem_strip
        ⟨w0, fun z hz ↦ ⟨(hw0 z hz).1, (hw0 z hz).2 ▸ by dsimp only; omega,
          (hw0 z hz).2 ▸ le_rfl⟩⟩ ?_
      have hcol3_end : mkPt (c + 3) (y0 + h - 3) hc3 (by omega) ∈ S :=
        hcol3 ⟨y0 + h - 3, by omega⟩ (by dsimp only; omega) le_rfl
      refine walk_step_mem_strip (b := q)
          (adj_grid (.inl ⟨rfl, .inl (by dsimp only [q, mkPt]; omega)⟩))
          (mem_ins2_S hcol3_end) ⟨by dsimp only; omega, le_rfl⟩
        (walk_step_mem_strip (b := mkPt (c + 2) (y0 + h - 2) (by omega) (by omega))
            (adj_grid (.inr ⟨rfl, .inr rfl⟩))
            mem_ins2_q ⟨by dsimp only [q]; omega, by dsimp only [q]; omega⟩
          (walk_step_mem_strip (b := p)
              (adj_grid (.inr ⟨hpy_t.symm, .inr (by dsimp only [mkPt]; omega)⟩))
              (mem_ins2_S hc2_t) ⟨by dsimp only [mkPt]; omega, by dsimp only [mkPt]; omega⟩
            (walk_step_mem_strip (b := mkPt (c + 1) (y0 + h - 1) (by omega) (by omega))
                (adj_grid (.inl ⟨hpx1, .inl (by dsimp only [mkPt]; omega)⟩))
                mem_ins2_p ⟨by omega, by omega⟩
              ⟨.nil, fun z hz ↦ by
                rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                exact hz ▸ ⟨mem_ins2_S hc1_t,
                  by dsimp only [mkPt]; omega, by dsimp only [mkPt]; omega⟩⟩)))
  · have hmod2 : (p.1.val + s) % 6 = 2 := by omega
    rw [takSnakeBand_of_mod24 (.inl hmod2)] at hp_nb
    have hpy_cases : p.2.val = y0 + 1 ∨ (y0 + 2 ≤ p.2.val ∧ p.2.val ≤ y0 + h - 3) ∨
        p.2.val = y0 + h - 1 := by
      have h1 : p.2.val - y0 ≠ 0 := fun h1 ↦ hp_nb (.inl h1)
      have h2 : p.2.val - y0 + 2 ≠ h := fun h2 ↦ hp_nb (.inr h2)
      omega
    rcases hpy_cases with hpy_b | ⟨hpy_lo, hpy_hi⟩ | hpy_t
    · let q : Fin n × Fin n := mkPt c (y0 + 1) (by omega) (by omega)
      have hqS : q ∉ S := fun hq ↦ by
        have := (takSnakeBand_of_mod0 hcs).mp
          ((hband c (y0 + 1) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)).mp hq)
        omega
      refine ⟨q, notMem_insert_iff_coord (.inl (by dsimp only [q]; omega)) hqS,
        le_rfl, by dsimp only [q]; omega, by dsimp only [q]; omega, by dsimp only [q]; omega,
        ⟨c + 2, by omega⟩, ⟨c, by omega⟩, by dsimp only; omega, by dsimp only; omega,
        le_rfl, by dsimp only; omega, ?_⟩
      refine walk_step_mem_strip (b := mkPt (c + 2) (y0 + 1) (by omega) (by omega))
          (adj_grid (.inl ⟨rfl, .inl rfl⟩)) (mem_ins2_S hc2_0)
          ⟨by dsimp only; omega, by dsimp only; omega⟩
        (walk_step_mem_strip (b := mkPt (c + 1) (y0 + 1) (by omega) (by omega))
            (adj_grid (.inr ⟨rfl, .inr rfl⟩))
            (mem_ins2_of_eq_p hpx2.symm hpy_b.symm) ⟨by dsimp only; omega, by dsimp only; omega⟩
          (walk_step_mem_strip (b := q)
              (adj_grid (.inr ⟨rfl, .inr rfl⟩))
              (mem_ins2_S hc1_1) ⟨by dsimp only; omega, by dsimp only; omega⟩
            (walk_step_mem_strip (b := mkPt c (y0 + 2) (by omega) (by omega))
                (adj_grid (.inl ⟨rfl, .inl rfl⟩))
                mem_ins2_q ⟨le_rfl, by dsimp only [q]; omega⟩ ?_)))
      obtain ⟨w, hw⟩ := exists_walk_vert_segment_bounded ⟨c, by omega⟩ (a := y0 + 2)
        (b := y0 + h - 1) (by omega) (by omega) fun y hy1 hy2 ↦ mem_ins2_S (hcol0 y hy1 hy2)
      exact ⟨w, fun z hz ↦ ⟨(hw z hz).1, (hw z hz).2 ▸ le_rfl,
        (hw z hz).2 ▸ by dsimp only; omega⟩⟩
    · let q : Fin n × Fin n := mkPt (c + 1) p.2.val (by omega) p.2.isLt
      have hqS : q ∉ S := fun hq ↦ by
        have := (takSnakeBand_of_mod15 (.inl (by omega))).mp
          ((hband (c + 1) p.2.val (by omega) p.2.isLt (by omega) (by omega) hpy0 hpy1).mp hq)
        omega
      exact strip0_mid_walk hh hc3 hyh hcol0 hcol3 hqS hpy_lo hpy_hi rfl (.inr ⟨hpx2, rfl⟩)
    · let q : Fin n × Fin n := mkPt (c + 3) (y0 + h - 2) hc3 (by omega)
      have hqS : q ∉ S := fun hq ↦ by
        have := (takSnakeBand_of_mod3 (by omega)).mp ((hband (c + 3) (y0 + h - 2) hc3 (by omega)
          (by omega) le_rfl (by omega) (by omega)).mp hq)
        omega
      refine ⟨q, notMem_insert_iff_coord (.inl (by dsimp only [q]; omega)) hqS,
        by dsimp only [q]; omega, by dsimp only [q]; omega, by dsimp only [q]; omega,
        by dsimp only [q]; omega, ⟨c + 3, hc3⟩, ⟨c + 2, by omega⟩, by dsimp only; omega, le_rfl,
        by dsimp only; omega, by dsimp only; omega, ?_⟩
      obtain ⟨w0, hw0⟩ := exists_walk_vert_segment_bounded ⟨c + 3, hc3⟩ (a := y0)
        (b := y0 + h - 3) (by omega) (by omega) fun y hy1 hy2 ↦ mem_ins2_S (hcol3 y hy1 hy2)
      refine walk_append_mem_strip
        ⟨w0, fun z hz ↦ ⟨(hw0 z hz).1, (hw0 z hz).2 ▸ by dsimp only; omega,
          (hw0 z hz).2 ▸ le_rfl⟩⟩ ?_
      have hcol3_end : mkPt (c + 3) (y0 + h - 3) hc3 (by omega) ∈ S :=
        hcol3 ⟨y0 + h - 3, by omega⟩ (by dsimp only; omega) le_rfl
      refine walk_step_mem_strip (b := q)
          (adj_grid (.inl ⟨rfl, .inl (by dsimp only [q, mkPt]; omega)⟩))
          (mem_ins2_S hcol3_end) ⟨by dsimp only; omega, le_rfl⟩
        (walk_step_mem_strip (b := mkPt (c + 2) (y0 + h - 2) (by omega) (by omega))
            (adj_grid (.inr ⟨rfl, .inr rfl⟩))
            mem_ins2_q ⟨by dsimp only [q]; omega, by dsimp only [q]; omega⟩
          (walk_step_mem_strip (b := mkPt (c + 2) (y0 + h - 1) (by omega) (by omega))
              (adj_grid (.inl ⟨rfl, .inl (by dsimp only [mkPt]; omega)⟩))
              (mem_ins2_S hc2_t) ⟨by dsimp only [mkPt]; omega, by dsimp only [mkPt]; omega⟩
            ⟨.nil, fun z hz ↦ by
              rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
              exact hz ▸ ⟨mem_ins2_of_eq_p hpx2.symm hpy_t.symm,
                by dsimp only [mkPt]; omega, by dsimp only [mkPt]; omega⟩⟩))

private def stripFlipVal (c x : ℕ) : ℕ :=
  if c ≤ x ∧ x ≤ c + 3 then 2 * c + 3 - x else x

private lemma stripFlipVal_lt {c n x : ℕ} (hc3 : c + 3 < n) (hx : x < n) :
    stripFlipVal c x < n := by
  dsimp [stripFlipVal]; split_ifs <;> omega

private def stripFlipFin {c n : ℕ} (hc3 : c + 3 < n) (x : Fin n) : Fin n :=
  ⟨stripFlipVal c x.val, stripFlipVal_lt hc3 x.isLt⟩

private lemma stripFlipFin_invol {c n : ℕ} (hc3 : c + 3 < n) (x : Fin n) :
    stripFlipFin hc3 (stripFlipFin hc3 x) = x := by
  ext; dsimp [stripFlipFin, stripFlipVal]; split_ifs <;> omega

private lemma stripFlipPt_adj {c n : ℕ} (hc3 : c + 3 < n) {u v : Fin n × Fin n}
    (hu : c ≤ u.1.val ∧ u.1.val ≤ c + 3) (hv : c ≤ v.1.val ∧ v.1.val ≤ c + 3)
    (hadj : (rectGridGraph n n).Adj u v) :
    (rectGridGraph n n).Adj (stripFlipFin hc3 u.1, u.2) (stripFlipFin hc3 v.1, v.2) := by
  have hc := adj_coords hadj
  refine adj_grid ?_
  dsimp [stripFlipFin, stripFlipVal]
  rw [ite_pos_val hu, ite_pos_val hv]
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨by omega, h2⟩
  · exact .inr ⟨h1, by omega⟩

private lemma walk_strip_flip {c n : ℕ} (hc3 : c + 3 < n) (T : Finset (Fin n × Fin n))
    {a b : Fin n × Fin n} (w : (rectGridGraph n n).Walk a b)
    (hw : ∀ z ∈ w.support, (stripFlipFin hc3 z.1, z.2) ∈ T ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3) :
    ∃ w' : (rectGridGraph n n).Walk (stripFlipFin hc3 a.1, a.2) (stripFlipFin hc3 b.1, b.2),
      ∀ z ∈ w'.support, z ∈ T := by
  induction w with
  | nil =>
    exact ⟨.nil, fun z hz ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ (hw _ (SimpleGraph.Walk.start_mem_support _)).1⟩
  | @cons u v b huv rest ih =>
    have hu := hw u (.head _)
    have hv := hw v (List.mem_cons_of_mem u rest.start_mem_support)
    have hrest : ∀ z ∈ rest.support,
        (stripFlipFin hc3 z.1, z.2) ∈ T ∧ c ≤ z.1.val ∧ z.1.val ≤ c + 3 :=
      fun z hz ↦ hw z (List.mem_cons_of_mem u hz)
    obtain ⟨w', hw'⟩ := ih hrest
    refine ⟨.cons (stripFlipPt_adj hc3 hu.2 hv.2 huv) w', fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ hu.1) (hw' z)

private lemma takSnakeBand_strip_refl {h c s s' x y : ℕ}
    (hcs : (c + s) % 6 = 3) (hcs' : (c + s') % 6 = 0)
    (hx1 : c ≤ x) (hx2 : x ≤ c + 3) :
    takSnakeBand h (stripFlipVal c x + s') y ↔ takSnakeBand h (x + s) y := by
  have hx_cases : x = c ∨ x = c + 1 ∨ x = c + 2 ∨ x = c + 3 := by omega
  dsimp [stripFlipVal]
  rw [ite_pos_val ⟨hx1, hx2⟩]
  rcases hx_cases with hxc | hxc | hxc | hxc <;> rw [hxc]
  · have ha : (2 * c + 3 - c + s') % 6 = 3 := by omega
    rw [takSnakeBand_of_mod3 ha, takSnakeBand_of_mod3 hcs]
  · have ha : (2 * c + 3 - (c + 1) + s') % 6 = 2 := by omega
    have hb : (c + 1 + s) % 6 = 4 := by omega
    rw [takSnakeBand_of_mod24 (.inl ha), takSnakeBand_of_mod24 (.inr hb)]
  · have ha : (2 * c + 3 - (c + 2) + s') % 6 = 1 := by omega
    have hb : (c + 2 + s) % 6 = 5 := by omega
    rw [takSnakeBand_of_mod15 (.inl ha), takSnakeBand_of_mod15 (.inr hb)]
  · have ha : (2 * c + 3 - (c + 3) + s') % 6 = 0 := by omega
    have hb : (c + 3 + s) % 6 = 0 := by omega
    rw [takSnakeBand_of_mod0 ha, takSnakeBand_of_mod0 hb]

private lemma exists_walk_band_strip3 {n h y0 c s : ℕ} {S : Finset (Fin n × Fin n)}
    (hh : 4 ≤ h) (hc3 : c + 3 < n) (hyh : y0 + h ≤ n) (hcs : (c + s) % 6 = 3)
    (hband : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) → c ≤ x → x ≤ c + 3 → y0 ≤ y → y < y0 + h →
      (mkPt x y hx hy ∈ S ↔ takSnakeBand h (x + s) (y - y0)))
    (p : Fin n × Fin n) (hpx : p.1.val = c + 1 ∨ p.1.val = c + 2)
    (hpy0 : y0 ≤ p.2.val) (hpy1 : p.2.val < y0 + h) (hpS : p ∉ S) :
    ∃ q : Fin n × Fin n, q ∉ insert p S ∧ c ≤ q.1.val ∧ q.1.val ≤ c + 3 ∧
      y0 ≤ q.2.val ∧ q.2.val < y0 + h ∧
      ∃ ux vx : Fin n, c ≤ ux.val ∧ ux.val ≤ c + 3 ∧ c ≤ vx.val ∧ vx.val ≤ c + 3 ∧
        ∃ w : (rectGridGraph n n).Walk (ux, ⟨y0, by omega⟩) (vx, ⟨y0 + h - 1, by omega⟩),
          ∀ z ∈ w.support, z ∈ insert q (insert p S) := by
  let f : Fin n × Fin n → Fin n × Fin n := fun z ↦ (stripFlipFin hc3 z.1, z.2)
  have hf_invol : ∀ z, f (f z) = z := fun z ↦ Prod.ext (stripFlipFin_invol hc3 z.1) rfl
  let S' : Finset (Fin n × Fin n) := S.image f
  have hmem_S' : ∀ z, z ∈ S' ↔ f z ∈ S := fun z ↦
    ⟨fun hz ↦ by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz; rw [hf_invol]; exact ha,
      fun hfz ↦ Finset.mem_image.mpr ⟨f z, hfz, hf_invol z⟩⟩
  let s' := 6 - c % 6
  have hcs' : (c + s') % 6 = 0 := by omega
  have hband' : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) → c ≤ x → x ≤ c + 3 → y0 ≤ y → y < y0 + h →
      (mkPt x y hx hy ∈ S' ↔ takSnakeBand h (x + s') (y - y0)) :=
    fun x y hx hy hx1 hx2 hy1 hy2 ↦ by
    rw [hmem_S']
    have hfx1 : c ≤ (stripFlipFin hc3 ⟨x, hx⟩).val := by
      dsimp [stripFlipFin, stripFlipVal]; split_ifs <;> omega
    have hfx2 : (stripFlipFin hc3 ⟨x, hx⟩).val ≤ c + 3 := by
      dsimp [stripFlipFin, stripFlipVal]; split_ifs <;> omega
    have h1 := hband (stripFlipFin hc3 ⟨x, hx⟩).val y (stripFlipFin hc3 ⟨x, hx⟩).isLt
      hy hfx1 hfx2 hy1 hy2
    dsimp [f]
    have hmk : (stripFlipFin hc3 ⟨x, hx⟩, (⟨y, hy⟩ : Fin n)) =
        mkPt (stripFlipFin hc3 ⟨x, hx⟩).val y (stripFlipFin hc3 ⟨x, hx⟩).isLt hy := rfl
    rw [hmk, h1]
    have hinv : stripFlipVal c (stripFlipFin hc3 ⟨x, hx⟩).val = x := by
      dsimp [stripFlipFin, stripFlipVal]; split_ifs <;> omega
    have hrw := takSnakeBand_strip_refl (h := h) hcs hcs' hfx1 hfx2 (y := y - y0)
    rw [hinv] at hrw
    exact hrw.symm
  have hfp_x : (f p).1.val = c + 1 ∨ (f p).1.val = c + 2 := by
    dsimp [f, stripFlipFin, stripFlipVal]; split_ifs <;> omega
  have hpS' : f p ∉ S' := fun hfp ↦ hpS (hf_invol p ▸ (hmem_S' (f p)).mp hfp)
  obtain ⟨q', hq'n, _, _, hq'y0, hq'y1, ux', vx', _, _, _, _, w', hw'⟩ :=
    exists_walk_band_strip0 hh hc3 hyh hcs' hband' (f p) hfp_x hpy0 hpy1 hpS'
  have hfq_1 : c ≤ (f q').1.val ∧ (f q').1.val ≤ c + 3 := by
    dsimp [f, stripFlipFin, stripFlipVal]; split_ifs <;> omega
  have hfq_n : f q' ∉ insert p S := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun heq ↦ hq'n ?_, fun hS ↦ hq'n (Finset.mem_insert_of_mem ((hmem_S' q').mpr hS))⟩
    have := congrArg f heq
    rw [hf_invol] at this
    exact this ▸ Finset.mem_insert_self _ _
  have hux_b : c ≤ (stripFlipFin hc3 ux').val ∧ (stripFlipFin hc3 ux').val ≤ c + 3 := by
    dsimp [stripFlipFin, stripFlipVal]; split_ifs <;> omega
  have hvx_b : c ≤ (stripFlipFin hc3 vx').val ∧ (stripFlipFin hc3 vx').val ≤ c + 3 := by
    dsimp [stripFlipFin, stripFlipVal]; split_ifs <;> omega
  obtain ⟨w, hw⟩ := walk_strip_flip hc3 (insert (f q') (insert p S)) w' fun z hz ↦ by
    obtain ⟨hz_in, hz1, hz2⟩ := hw' z hz
    refine ⟨?_, hz1, hz2⟩
    rcases Finset.mem_insert.mp hz_in with rfl | hz_in
    · exact mem_ins2_q
    · rcases Finset.mem_insert.mp hz_in with hz_p | hz_S
      · rw [hz_p]; dsimp [f]; rw [stripFlipFin_invol]; exact mem_ins2_p
      · exact mem_ins2_S ((hmem_S' z).mp hz_S)
  exact ⟨f q', hfq_n, hfq_1.1, hfq_1.2, hq'y0, hq'y1,
    stripFlipFin hc3 ux', stripFlipFin hc3 vx', hux_b.1, hux_b.2, hvx_b.1, hvx_b.2, w, hw⟩

/-- Uniform 2-move band walk completion across any periodic $6$-column `takSnakeBand` strip of
height `h ≥ 4` and width `R - L ≥ 4` satisfying `(L + s) % 3 = 0` and `(R - 1 + s) % 3 = 0`. -/
theorem exists_walk_band {n h L R s y0 : ℕ} {S : Finset (Fin n × Fin n)}
    (hh : 4 ≤ h) (hLR : L + 4 ≤ R) (hRn : R ≤ n) (hyh : y0 + h ≤ n)
    (hLs : (L + s) % 3 = 0) (hRs : (R - 1 + s) % 3 = 0)
    (hband : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) → L ≤ x → x < R → y0 ≤ y → y < y0 + h →
      ((⟨x, hx⟩, ⟨y, hy⟩) ∈ S ↔ takSnakeBand h (x + s) (y - y0)))
    (p : Fin n × Fin n) (hpL : L ≤ p.1.val) (hpR : p.1.val < R)
    (hpy0 : y0 ≤ p.2.val) (hpy1 : p.2.val < y0 + h) (hpS : p ∉ S) :
    ∃ q : Fin n × Fin n, q ∉ insert p S ∧ L ≤ q.1.val ∧ q.1.val < R ∧
      y0 ≤ q.2.val ∧ q.2.val < y0 + h ∧
      ∃ ux vx : Fin n, L ≤ ux.val ∧ ux.val < R ∧ L ≤ vx.val ∧ vx.val < R ∧
        ∃ w : (rectGridGraph n n).Walk (ux, ⟨y0, by omega⟩) (vx, ⟨y0 + h - 1, by omega⟩),
          ∀ z ∈ w.support, z ∈ insert q (insert p S) := by
  have hp_nb : ¬ takSnakeBand h (p.1.val + s) (p.2.val - y0) := fun hb ↦
    hpS ((hband p.1.val p.2.val p.1.isLt p.2.isLt hpL hpR hpy0 hpy1).mpr hb)
  rcases (by omega :
      (p.1.val + s) % 6 = 0 ∨ (p.1.val + s) % 6 = 3 ∨
        ((p.1.val + s) % 6 = 1 ∨ (p.1.val + s) % 6 = 2) ∨
        ((p.1.val + s) % 6 = 4 ∨ (p.1.val + s) % 6 = 5)) with hr | hr | hr | hr
  · rw [takSnakeBand_of_mod0 hr] at hp_nb
    have hpy_b : p.2.val = y0 ∨ p.2.val = y0 + 1 := by omega
    let qy := if p.2.val = y0 then y0 + 1 else y0
    have hqy_lt : qy < n := by dsimp only [qy]; split_ifs <;> omega
    have hqy_y0 : y0 ≤ qy ∧ qy < y0 + h := by dsimp only [qy]; split_ifs <;> omega
    let q : Fin n × Fin n := mkPt p.1.val qy p.1.isLt hqy_lt
    have hqS : q ∉ S := fun hq ↦ by
      have := (takSnakeBand_of_mod0 hr).mp
        ((hband p.1.val qy p.1.isLt hqy_lt hpL hpR hqy_y0.1 hqy_y0.2).mp hq)
      dsimp only [qy] at this; split_ifs at this <;> omega
    refine ⟨q, notMem_insert_iff_coord (.inr (by dsimp only [q, qy]; split_ifs <;> omega)) hqS,
      hpL, hpR, hqy_y0.1, hqy_y0.2, p.1, p.1, hpL, hpR, hpL, hpR, ?_⟩
    exact exists_walk_vert_segment (S := insert q (insert p S)) p.1 (a := y0) (b := y0 + h - 1)
      (by omega) (by omega) fun y hy1 hy2 ↦ by
      rcases (by omega : y.val = y0 ∨ y.val = y0 + 1 ∨ y0 + 2 ≤ y.val) with hy_0 | hy_1 | hy_2
      · by_cases hp0 : p.2.val = y0
        · exact mem_ins2_of_eq_p rfl (hy_0.trans hp0.symm)
        · have hqy : qy = y0 := ite_neg_val hp0
          exact mem_ins2_of_eq_q rfl (hy_0.trans hqy.symm)
      · by_cases hp0 : p.2.val = y0
        · have hqy : qy = y0 + 1 := ite_pos_val hp0
          exact mem_ins2_of_eq_q rfl (hy_1.trans hqy.symm)
        · exact mem_ins2_of_eq_p rfl (by dsimp only; omega)
      · exact mem_ins2_S ((hband p.1.val y.val p.1.isLt y.isLt hpL hpR
          (by omega) (by omega)).mpr ((takSnakeBand_of_mod0 hr).mpr ⟨by omega, by omega⟩))
  · rw [takSnakeBand_of_mod3 hr] at hp_nb
    have hpy_t : p.2.val = y0 + h - 2 ∨ p.2.val = y0 + h - 1 := by omega
    let qy := if p.2.val + 2 = y0 + h then y0 + h - 1 else y0 + h - 2
    have hqy_lt : qy < n := by dsimp only [qy]; split_ifs <;> omega
    have hqy_y0 : y0 ≤ qy ∧ qy < y0 + h := by dsimp only [qy]; split_ifs <;> omega
    let q : Fin n × Fin n := mkPt p.1.val qy p.1.isLt hqy_lt
    have hqS : q ∉ S := fun hq ↦ by
      have := (takSnakeBand_of_mod3 hr).mp
        ((hband p.1.val qy p.1.isLt hqy_lt hpL hpR hqy_y0.1 hqy_y0.2).mp hq)
      dsimp only [qy] at this; split_ifs at this <;> omega
    refine ⟨q, notMem_insert_iff_coord (.inr (by dsimp only [q, qy]; split_ifs <;> omega)) hqS,
      hpL, hpR, hqy_y0.1, hqy_y0.2, p.1, p.1, hpL, hpR, hpL, hpR, ?_⟩
    exact exists_walk_vert_segment (S := insert q (insert p S)) p.1 (a := y0) (b := y0 + h - 1)
      (by omega) (by omega) fun y hy1 hy2 ↦ by
      rcases (by omega : y.val + 2 < y0 + h ∨ y.val + 2 = y0 + h ∨ y.val + 1 = y0 + h) with
        hy_lo | hy_m2 | hy_m1
      · exact mem_ins2_S ((hband p.1.val y.val p.1.isLt y.isLt hpL hpR
          (by omega) (by omega)).mpr ((takSnakeBand_of_mod3 hr).mpr (by omega)))
      · by_cases hpt : p.2.val + 2 = y0 + h
        · exact mem_ins2_of_eq_p rfl (by dsimp only; omega)
        · have hqy : qy = y0 + h - 2 := ite_neg_val hpt
          exact mem_ins2_of_eq_q rfl (by dsimp only [q]; rw [hqy]; omega)
      · by_cases hpt : p.2.val + 2 = y0 + h
        · have hqy : qy = y0 + h - 1 := ite_pos_val hpt
          exact mem_ins2_of_eq_q rfl (by dsimp only [q]; rw [hqy]; omega)
        · exact mem_ins2_of_eq_p rfl (by dsimp only; omega)
  · let c := p.1.val - (p.1.val + s) % 6
    have hcL : L ≤ c := by omega
    have hc3 : c + 3 < R := by omega
    have hcs : (c + s) % 6 = 0 := by omega
    obtain ⟨q, hqn, _, _, hqy0, hqy1, ux, vx, _, _, _, _, w, hw⟩ :=
      exists_walk_band_strip0 (c := c) (s := s) hh (by omega) hyh hcs
        (fun x y hx hy hx1 hx2 hy1 hy2 ↦ hband x y hx hy (by omega) (by omega) hy1 hy2)
        p (by omega) hpy0 hpy1 hpS
    exact ⟨q, hqn, by omega, by omega, hqy0, hqy1, ux, vx, by omega, by omega, by omega, by omega,
      w, fun z hz ↦ (hw z hz).1⟩
  · let c := p.1.val - ((p.1.val + s) % 6 - 3)
    have hcL : L ≤ c := by omega
    have hc3 : c + 3 < R := by omega
    have hcs : (c + s) % 6 = 3 := by omega
    obtain ⟨q, hqn, _, _, hqy0, hqy1, ux, vx, _, _, _, _, w, hw⟩ :=
      exists_walk_band_strip3 (c := c) (s := s) hh (by omega) hyh hcs
        (fun x y hx hy hx1 hx2 hy1 hy2 ↦ hband x y hx hy (by omega) (by omega) hy1 hy2)
        p (by omega) hpy0 hpy1 hpS
    exact ⟨q, hqn, by omega, by omega, hqy0, hqy1, ux, vx, by omega, by omega, by omega, by omega,
      w, hw⟩

end SnakeBandWalk

end Papers.arxiv_2408_01837

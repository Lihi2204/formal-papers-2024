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

public import Papers.arxiv_2408_01837.TakSnakeBarriers
public import Papers.arxiv_2408_01837.TakSnakeBand

/-!
# Snake Diagram Penults, Quadratic Upper Bound on $L(n)$, and Section 3 Conjectures

This module completes the proof of Proposition `\ref{prop:snake}` for **Impartial Tak** and
formalizes the two open conjectures at the end of Section 3 of
Alexeev–Ellis–Richter–Thanatipanonda (`arXiv:2408.01837v1`):

1. **Two-move winning responses and penult theorem**:
   - `exists_takWin_insert_takSnake` constructing an explicit second cell
     `q ∉ insert p (takSnake n)` that creates a winning road for every `p ∉ takSnake n`, via
     `exists_walk_band` plus boundary completions;
   - `isPenult_takSnake`, `exists_tak_isPenult_card_eq_takSnakeCount`, and the quadratic upper
     bound `takMinPenult_le_of_six_le` ($L(n) \le \frac{n^2}{3} + 2n - \frac{8}{3}$ for `6 ≤ n`).
2. **Section 3 open conjectures**:
   - `takIntermediatePenultConjecture` and `takMinPenultQuadraticConjecture` (together with
     `takMinPenultQuadraticConjecture_iff_forall_nat`).

## Main declarations

- `Papers.arxiv_2408_01837.exists_takWin_insert_takSnake`
- `Papers.arxiv_2408_01837.isPenult_takSnake`
- `Papers.arxiv_2408_01837.exists_tak_isPenult_card_eq_takSnakeCount`
- `Papers.arxiv_2408_01837.takMinPenult_le_of_six_le`
- `Papers.arxiv_2408_01837.takIntermediatePenultConjecture`
- `Papers.arxiv_2408_01837.takMinPenultQuadraticConjecture`
- `Papers.arxiv_2408_01837.takMinPenultQuadraticConjecture_iff_forall_nat`

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`):
  - Section 3, Proposition `\ref{prop:snake}` and Figure `\ref{fig:snake diagram}` (lines 433–569).
  - Section 3 Conjectures (lines 573–581).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837

open Combinatorics.Grid

section SnakeTwoMoveWin

private abbrev mkPt {n : ℕ} (x y : ℕ) (hx : x < n) (hy : y < n) : Fin n × Fin n :=
  (⟨x, hx⟩, ⟨y, hy⟩)

private lemma ite_pos_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private lemma ite_neg_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hc ↦ absurd hc h

private lemma takSnakePred_mod5_zero {n y : ℕ} (hr : n % 6 = 5) :
    takSnakePred n 0 y ↔ y + 2 < n := by rw [takSnakePred_mod5 hr, ite_pos_val rfl]
private lemma takSnakePred_mod5_pos {n x y : ℕ} (hr : n % 6 = 5) (hx : x ≠ 0) :
    takSnakePred n x y ↔ takSnakeBand n (x + 2) y := by rw [takSnakePred_mod5 hr, ite_neg_val hx]

private lemma takSnakePred_mod3_y0 {n x : ℕ} (hr : n % 6 = 3) :
    takSnakePred n x 0 ↔ x + 2 < n := by rw [takSnakePred_mod3 hr, ite_pos_val rfl]
private lemma takSnakePred_mod3_hi {n x y : ℕ} (hr : n % 6 = 3) (hy : y ≠ 0) (hx : n ≤ x + 2) :
    takSnakePred n x y ↔ y = x := by rw [takSnakePred_mod3 hr, ite_neg_val hy, ite_pos_val hx]
private lemma takSnakePred_mod3_mid {n x y : ℕ} (hr : n % 6 = 3) (hy : y ≠ 0) (hx : x + 2 < n) :
    takSnakePred n x y ↔ takSnakeBand (n - 1) (x + 3) (y - 1) := by
  rw [takSnakePred_mod3 hr, ite_neg_val hy, ite_neg_val (by omega)]

private lemma takSnakePred_mod2_y0 {n x : ℕ} (hr : n % 6 = 2) :
    takSnakePred n x 0 ↔ x + 2 < n := by rw [takSnakePred_mod2 hr, ite_pos_val rfl]
private lemma takSnakePred_mod2_yn {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 = n) :
    takSnakePred n x y ↔ 2 ≤ x := by rw [takSnakePred_mod2 hr, ite_neg_val hy0, ite_pos_val hyn]
private lemma takSnakePred_mod2_low {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : x < 2) : takSnakePred n x y ↔ y = x + 1 := by
  rw [takSnakePred_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_pos_val hx]
private lemma takSnakePred_mod2_hi {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx0 : 2 ≤ x) (hx1 : n ≤ x + 2) : takSnakePred n x y ↔ y + 1 = x := by
  rw [takSnakePred_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val (by omega),
    ite_pos_val hx1]
private lemma takSnakePred_mod2_mid {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx0 : 2 ≤ x) (hx1 : x + 2 < n) :
    takSnakePred n x y ↔ takSnakeBand (n - 2) (x + 4) (y - 1) := by
  rw [takSnakePred_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val (by omega),
    ite_neg_val (by omega)]

private lemma takSnakePred_mod0_edge {n x y : ℕ} (hr : n % 6 = 0) (hy : y = 0 ∨ y + 1 = n) :
    takSnakePred n x y ↔ x + 2 < n := by rw [takSnakePred_mod0 hr, ite_pos_val hy]
private lemma takSnakePred_mod0_hi {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : n ≤ x + 2) : takSnakePred n x y ↔ y + 1 = x := by
  rw [takSnakePred_mod0 hr, ite_neg_val (by omega), ite_pos_val hx]
private lemma takSnakePred_mod0_mid {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : x + 2 < n) : takSnakePred n x y ↔ takSnakeBand (n - 2) x (y - 1) := by
  rw [takSnakePred_mod0 hr, ite_neg_val (by omega), ite_neg_val (by omega)]

private lemma adj_grid {n : ℕ} {a b : Fin n × Fin n}
    (h : (a.1.val = b.1.val ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
      (a.2.val = b.2.val ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))) :
    (rectGridGraph n n).Adj a b := by
  rw [rectGridGraph_adj_iff, Fin.ext_iff, Fin.ext_iff]; exact h

private lemma walk_step_mem {n : ℕ} {S : Finset (Fin n × Fin n)} {a b c : Fin n × Fin n}
    (hab : (rectGridGraph n n).Adj a b) (ha : a ∈ S)
    (hw : ∃ w : (rectGridGraph n n).Walk b c, ∀ z ∈ w.support, z ∈ S) :
    ∃ w : (rectGridGraph n n).Walk a c, ∀ z ∈ w.support, z ∈ S := by
  obtain ⟨w, hw⟩ := hw
  refine ⟨.cons hab w, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
  exact hz.elim (fun h ↦ h ▸ ha) (hw z)

private lemma walk_append_mem {n : ℕ} {S : Finset (Fin n × Fin n)} {a b c : Fin n × Fin n}
    (hw1 : ∃ w : (rectGridGraph n n).Walk a b, ∀ z ∈ w.support, z ∈ S)
    (hw2 : ∃ w : (rectGridGraph n n).Walk b c, ∀ z ∈ w.support, z ∈ S) :
    ∃ w : (rectGridGraph n n).Walk a c, ∀ z ∈ w.support, z ∈ S := by
  obtain ⟨w1, h1⟩ := hw1; obtain ⟨w2, h2⟩ := hw2
  refine ⟨w1.append w2, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
  exact hz.elim (h1 z) fun h ↦ h2 z (List.tail_subset _ h)

private lemma walk_snoc_mem {n : ℕ} {S : Finset (Fin n × Fin n)} {a b c : Fin n × Fin n}
    (hw : ∃ w : (rectGridGraph n n).Walk a b, ∀ z ∈ w.support, z ∈ S)
    (hbc : (rectGridGraph n n).Adj b c) (hc : c ∈ S) :
    ∃ w : (rectGridGraph n n).Walk a c, ∀ z ∈ w.support, z ∈ S :=
  walk_append_mem hw ⟨.cons hbc .nil, fun z hz ↦ by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    exact hz.elim (fun h ↦ h ▸ hw.choose_spec b hw.choose.end_mem_support) (fun h ↦ h ▸ hc)⟩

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

private lemma exists_takWin_right_edge_horiz {n : ℕ} (hn : 6 ≤ n) {S : Finset (Fin n × Fin n)}
    (hrow0 : ∀ x : Fin n, x.val ≤ n - 3 → (x, ⟨0, by omega⟩) ∈ S)
    {b : ℕ} (_hb : b < n)
    (hcol_m3 : ∀ y : Fin n, y.val ≤ b → (⟨n - 3, by omega⟩, y) ∈ S)
    (p q : Fin n × Fin n) (_hp1 : n - 2 ≤ p.1.val) (hpy : p.2.val ≤ b)
    (hqx : q.1.val = if p.1.val + 2 = n then n - 1 else n - 2) (hqy : q.2.val = p.2.val)
    (hq : q ∉ insert p S) :
    ∃ q' ∉ insert p S, IsTakWin n (insert q' (insert p S)) := by
  have hm2_mem : mkPt (n - 2) p.2.val (by omega) p.2.isLt ∈ insert q (insert p S) := by
    by_cases hp2 : p.1.val + 2 = n
    · exact mem_ins2_of_eq_p (by dsimp only [mkPt]; omega) rfl
    · exact mem_ins2_of_eq_q (by dsimp only [mkPt]; rw [hqx, ite_neg_val hp2]) hqy.symm
  have hm1_mem : mkPt (n - 1) p.2.val (by omega) p.2.isLt ∈ insert q (insert p S) := by
    by_cases hp2 : p.1.val + 2 = n
    · exact mem_ins2_of_eq_q (by dsimp only [mkPt]; rw [hqx, ite_pos_val hp2]) hqy.symm
    · exact mem_ins2_of_eq_p (by dsimp only [mkPt]; omega) rfl
  obtain ⟨wh, hwh⟩ := exists_walk_horiz_segment (S := insert q (insert p S)) ⟨0, by omega⟩
    (a := 0) (b := n - 3) (Nat.zero_le _) (by omega) fun x _ hx2 ↦ mem_ins2_S (hrow0 x hx2)
  obtain ⟨wv, hwv⟩ := exists_walk_vert_segment (S := insert q (insert p S)) ⟨n - 3, by omega⟩
    (a := 0) (b := p.2.val) (Nat.zero_le _) p.2.isLt
    fun y _ hy2 ↦ mem_ins2_S (hcol_m3 y (hy2.trans hpy))
  have w_to_m2 : ∃ w : (rectGridGraph n n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩)
      (mkPt (n - 2) p.2.val (by omega) p.2.isLt),
      ∀ z ∈ w.support, z ∈ insert q (insert p S) :=
    walk_snoc_mem (walk_append_mem ⟨wh, hwh⟩ ⟨wv, hwv⟩)
      (adj_grid (.inr ⟨rfl, .inl (by dsimp only [mkPt]; omega)⟩)) hm2_mem
  obtain ⟨w, hw⟩ := walk_snoc_mem (c := mkPt (n - 1) p.2.val (by omega) p.2.isLt) w_to_m2
    (adj_grid (.inr ⟨rfl, .inl (by dsimp only [mkPt]; omega)⟩)) hm1_mem
  exact ⟨q, hq, isTakWin_iff.mpr
    (Or.inl (isTakHorizWin_of_walk_mem rfl rfl w hw))⟩

private lemma exists_takWin_right_edge_corner {n : ℕ} (hn : 6 ≤ n) {S : Finset (Fin n × Fin n)}
    (hrow0 : ∀ x : Fin n, x.val ≤ n - 3 → (x, ⟨0, by omega⟩) ∈ S)
    {b : ℕ} (hb : b + 2 < n)
    (hcol_m3 : ∀ y : Fin n, y.val ≤ b → (⟨n - 3, by omega⟩, y) ∈ S)
    (hm2 : mkPt (n - 2) (b + 1) (by omega) (by omega) ∈ S)
    (hm1 : mkPt (n - 1) (b + 2) (by omega) (by omega) ∈ S)
    (p : Fin n × Fin n)
    (hp_cases : (p.1.val = n - 1 ∧ p.2.val = b + 1) ∨ (p.1.val = n - 2 ∧ p.2.val = b + 2))
    (hqS : mkPt (n - 3) (b + 1) (by omega) (by omega) ∉ S) :
    ∃ q' ∉ insert p S, IsTakWin n (insert q' (insert p S)) := by
  let q : Fin n × Fin n := mkPt (n - 3) (b + 1) (by omega) (by omega)
  have hq : q ∉ insert p S := by
    apply notMem_insert_iff_coord _ hqS
    rcases hp_cases with ⟨hp1, _⟩ | ⟨hp1, _⟩ <;> exact .inl (by dsimp only [q]; omega)
  obtain ⟨wh, hwh⟩ := exists_walk_horiz_segment (S := insert q (insert p S)) ⟨0, by omega⟩
    (a := 0) (b := n - 3) (Nat.zero_le _) (by omega) fun x _ hx2 ↦ mem_ins2_S (hrow0 x hx2)
  obtain ⟨wv, hwv⟩ := exists_walk_vert_segment (S := insert q (insert p S)) ⟨n - 3, by omega⟩
    (a := 0) (b := b) (Nat.zero_le _) (by omega) fun y _ hy2 ↦ mem_ins2_S (hcol_m3 y hy2)
  have hto_q : ∃ w : (rectGridGraph n n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) q,
      ∀ z ∈ w.support, z ∈ insert q (insert p S) :=
    walk_snoc_mem (walk_append_mem ⟨wh, hwh⟩ ⟨wv, hwv⟩)
      (adj_grid (.inl ⟨rfl, .inl rfl⟩)) mem_ins2_q
  have w_to_m2 : ∃ w : (rectGridGraph n n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩)
      (mkPt (n - 2) (b + 1) (by omega) (by omega)),
      ∀ z ∈ w.support, z ∈ insert q (insert p S) :=
    walk_snoc_mem hto_q (adj_grid (.inr ⟨rfl, .inl (by dsimp only [q, mkPt]; omega)⟩))
      (mem_ins2_S hm2)
  rcases hp_cases with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · have hp_pt : p = mkPt (n - 1) (b + 1) (by omega) (by omega) :=
      Prod.ext (Fin.ext hp1) (Fin.ext hp2)
    have hmem_m1 : mkPt (n - 1) (b + 1) (by omega) (by omega) ∈ insert q (insert p S) := by
      rw [← hp_pt]; exact mem_ins2_p
    obtain ⟨w, hw⟩ := walk_snoc_mem (c := mkPt (n - 1) (b + 1) (by omega) (by omega)) w_to_m2
      (adj_grid (.inr ⟨rfl, .inl (by dsimp only [mkPt]; omega)⟩)) hmem_m1
    exact ⟨q, hq, isTakWin_iff.mpr
      (Or.inl (isTakHorizWin_of_walk_mem rfl rfl w hw))⟩
  · have hp_pt : p = mkPt (n - 2) (b + 2) (by omega) (by omega) :=
      Prod.ext (Fin.ext hp1) (Fin.ext hp2)
    have w_to_p : ∃ w : (rectGridGraph n n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) p,
        ∀ z ∈ w.support, z ∈ insert q (insert p S) :=
      walk_snoc_mem w_to_m2 (adj_grid (.inl ⟨hp1.symm, .inl (by dsimp only [mkPt]; omega)⟩))
        mem_ins2_p
    obtain ⟨w, hw⟩ := walk_snoc_mem (c := mkPt (n - 1) (b + 2) (by omega) (by omega)) w_to_p
      (adj_grid (.inr ⟨hp2, .inl (by dsimp only [mkPt]; omega)⟩)) (mem_ins2_S hm1)
    exact ⟨q, hq, isTakWin_iff.mpr
      (Or.inl (isTakHorizWin_of_walk_mem rfl rfl w hw))⟩

/-- For every `6 ≤ n` and every `p ∉ takSnake n`, there exists `q ∉ insert p (takSnake n)` such
that `insert q (insert p (takSnake n))` wins **Impartial Tak**. -/
theorem exists_takWin_insert_takSnake {n : ℕ} (hn : 6 ≤ n) (p : Fin n × Fin n)
    (hp : p ∉ takSnake n) :
    ∃ q ∉ insert p (takSnake n), IsTakWin n (insert q (insert p (takSnake n))) := by
  have hp_pred : ¬ takSnakePred n p.1.val p.2.val := fun h ↦ hp (mem_takSnake_iff.mpr h)
  rcases (by omega :
      (n % 6 = 1 ∨ n % 6 = 4) ∨ n % 6 = 5 ∨ n % 6 = 3 ∨ n % 6 = 2 ∨ n % 6 = 0) with
    hr | hr | hr | hr | hr
  · obtain ⟨q, hq, _, _, _, _, ux, vx, _, _, _, _, w, hw⟩ :=
      exists_walk_band (n := n) (h := n) (L := 0) (R := n) (s := 0) (y0 := 0)
        (by omega) (by omega) le_rfl (by omega) rfl (by omega)
        (fun x y hx hy _ _ _ _ ↦ by
          rw [mem_takSnake_iff]
          rcases hr with h1 | h4
          · rw [takSnakePred_mod1 h1, Nat.add_zero, Nat.sub_zero]
          · rw [takSnakePred_mod4 h4, Nat.add_zero, Nat.sub_zero])
        p (Nat.zero_le _) p.1.isLt (Nat.zero_le _) (by simp) hp
    exact ⟨q, hq, isTakWin_iff.mpr
      (Or.inr (isTakVertWin_of_walk_mem rfl (by dsimp only; omega) w hw))⟩
  · by_cases hx0 : p.1.val = 0
    · have hp_pred0 : ¬ takSnakePred n 0 p.2.val := by simpa [hx0] using hp_pred
      rw [takSnakePred_mod5_zero hr] at hp_pred0
      let qy := if p.2.val + 2 = n then n - 1 else n - 2
      have hqy_lt : qy < n := by dsimp only [qy]; split_ifs <;> omega
      let q : Fin n × Fin n := mkPt 0 qy (by omega) hqy_lt
      have hqS : q ∉ takSnake n := fun hq ↦ by
        rw [mem_takSnake_iff, takSnakePred_mod5_zero hr] at hq
        dsimp only [q, qy] at hq; split_ifs at hq <;> omega
      have hq : q ∉ insert p (takSnake n) :=
        notMem_insert_iff_coord (.inr (by dsimp only [q, qy]; split_ifs <;> omega)) hqS
      refine ⟨q, hq, isTakWin_iff.mpr
        (Or.inr (isTakVertWin_of_mem_col (by omega) ⟨0, by omega⟩ fun y ↦ ?_))⟩
      rcases (by omega : y.val + 2 < n ∨ y.val + 2 = n ∨ y.val + 1 = n) with hy1 | hy2 | hy3
      · exact mem_ins2_S (mem_takSnake_iff.mpr ((takSnakePred_mod5_zero hr).mpr hy1))
      · by_cases hp2 : p.2.val + 2 = n
        · exact mem_ins2_of_eq_p hx0.symm (by dsimp only; omega)
        · have hqy : qy = n - 2 := ite_neg_val hp2
          exact mem_ins2_of_eq_q rfl (by dsimp only [q]; omega)
      · by_cases hp2 : p.2.val + 2 = n
        · have hqy : qy = n - 1 := ite_pos_val hp2
          exact mem_ins2_of_eq_q rfl (by dsimp only [q]; omega)
        · exact mem_ins2_of_eq_p hx0.symm (by dsimp only; omega)
    · obtain ⟨q, hq, _, _, _, _, ux, vx, _, _, _, _, w, hw⟩ :=
        exists_walk_band (n := n) (h := n) (L := 1) (R := n) (s := 2) (y0 := 0)
          (by omega) (by omega) le_rfl (by omega) rfl (by omega)
          (fun x y hx hy hx1 _ _ _ ↦ by
            have hx0 : x ≠ 0 := by omega
            rw [mem_takSnake_iff, takSnakePred_mod5_pos hr hx0, Nat.sub_zero])
          p (by omega) p.1.isLt (Nat.zero_le _) (by simp) hp
      exact ⟨q, hq, isTakWin_iff.mpr
        (Or.inr (isTakVertWin_of_walk_mem rfl (by dsimp only; omega) w hw))⟩
  · have hn9 : 9 ≤ n := by omega
    have hrow0 : ∀ x : Fin n, x.val ≤ n - 3 → (x, ⟨0, by omega⟩) ∈ takSnake n := fun x hx ↦
      mem_takSnake_iff.mpr ((takSnakePred_mod3_y0 hr).mpr (by dsimp only; omega))
    have hcol_m3 : ∀ y : Fin n, y.val ≤ n - 3 → (⟨n - 3, by omega⟩, y) ∈ takSnake n := fun y hy ↦
      if hy0 : y.val = 0 then by
        have hy' : y = ⟨0, by omega⟩ := Fin.ext hy0
        rw [hy']; exact hrow0 ⟨n - 3, by omega⟩ le_rfl
      else by
        have hxlt : (⟨n - 3, by omega⟩ : Fin n).val + 2 < n := by dsimp; omega
        have hmod3 : ((⟨n - 3, by omega⟩ : Fin n).val + 3) % 6 = 3 := by dsimp; omega
        rw [mem_takSnake_iff, takSnakePred_mod3_mid hr hy0 hxlt, takSnakeBand_of_mod3 hmod3]
        omega
    by_cases hband_p : p.1.val + 2 < n ∧ 1 ≤ p.2.val
    · obtain ⟨q, hq, _, _, _, _, ux, vx, _, _, _, _, w, hw⟩ :=
        exists_walk_band (n := n) (h := n - 1) (L := 0) (R := n - 2) (s := 3) (y0 := 1)
          (by omega) (by omega) (by omega) (by omega) rfl (by omega)
          (fun x y hx hy _ hxR _ _ ↦ by
            have hy0 : y ≠ 0 := by omega
            have hxlt : x + 2 < n := by omega
            rw [mem_takSnake_iff, takSnakePred_mod3_mid hr hy0 hxlt])
          p (Nat.zero_le _) (by omega) hband_p.2 (by have := p.2.isLt; omega) hp
      have hend : (vx, (⟨1 + (n - 1) - 1, by omega⟩ : Fin n)) = (vx, ⟨n - 1, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by dsimp; omega))
      have hw' : ∃ w : (rectGridGraph n n).Walk (ux, ⟨1, by omega⟩) (vx, ⟨n - 1, by omega⟩),
          ∀ z ∈ w.support, z ∈ insert q (insert p (takSnake n)) := hend ▸ ⟨w, hw⟩
      have w' := walk_step_mem (a := (ux, ⟨0, by omega⟩)) (b := (ux, ⟨1, by omega⟩))
        (adj_grid (.inl ⟨rfl, .inl rfl⟩)) (mem_ins2_S (hrow0 ux (by omega))) hw'
      exact ⟨q, hq, isTakWin_iff.mpr
        (Or.inr (isTakVertWin_of_walk_mem rfl rfl w'.choose w'.choose_spec))⟩
    · have hpx_hi : n - 2 ≤ p.1.val := by
        by_contra hc; have hy0 : p.2.val = 0 := by omega
        exact (by simpa [hy0] using hp_pred : ¬ takSnakePred n p.1.val 0)
          ((takSnakePred_mod3_y0 hr).mpr (by omega))
      by_cases hpy_lo : p.2.val ≤ n - 3
      · let qx := if p.1.val + 2 = n then n - 1 else n - 2
        have hqx_lt : qx < n := by dsimp only [qx]; split_ifs <;> omega
        let q : Fin n × Fin n := mkPt qx p.2.val hqx_lt p.2.isLt
        have hqS : q ∉ takSnake n := fun hq ↦ by
          rw [mem_takSnake_iff] at hq
          by_cases hpy0 : p.2.val = 0
          · rw [hpy0, takSnakePred_mod3_y0 hr] at hq
            dsimp only [q, qx] at hq; split_ifs at hq <;> omega
          · have hqn : n ≤ q.1.val + 2 := by dsimp only [q, qx]; split_ifs <;> omega
            rw [takSnakePred_mod3_hi hr hpy0 hqn] at hq
            dsimp only [q, qx] at hq; split_ifs at hq <;> omega
        exact exists_takWin_right_edge_horiz hn hrow0 (by omega) hcol_m3 p q hpx_hi hpy_lo
          rfl rfl (notMem_insert_iff_coord (.inl (by dsimp only [q, qx]; split_ifs <;> omega)) hqS)
      · let q : Fin n × Fin n := mkPt (n - 3) (n - 2) (by omega) (by omega)
        have hqS : q ∉ takSnake n := fun hq ↦ by
          rw [mem_takSnake_iff, takSnakePred_mod3_mid hr (by dsimp only [q]; omega)
            (by dsimp only [q]; omega), takSnakeBand_of_mod3 (by dsimp only [q]; omega)] at hq
          dsimp only [q] at hq; omega
        have hq : q ∉ insert p (takSnake n) :=
          notMem_insert_iff_coord (.inl (by dsimp only [q]; omega)) hqS
        have hm22 : mkPt (n - 2) (n - 2) (by omega) (by omega) ∈ takSnake n :=
          mem_takSnake_iff.mpr ((takSnakePred_mod3_hi hr (by dsimp only; omega)
            (by dsimp only; omega)).mpr rfl)
        obtain ⟨wv, hwv⟩ := exists_walk_vert_segment (S := insert q (insert p (takSnake n)))
          ⟨n - 3, by omega⟩ (a := 0) (b := n - 3)
          (Nat.zero_le _) (by omega) fun y _ hy2 ↦ mem_ins2_S (hcol_m3 y hy2)
        have hm21 : p.1.val = n - 2 ∧ p.2.val = n - 1 ∨ p.1.val = n - 1 ∧ p.2.val = n - 2 := by
          by_contra hc
          have heq : p.2.val = p.1.val := by have := p.1.isLt; have := p.2.isLt; omega
          exact hp_pred ((takSnakePred_mod3_hi hr (by omega) (by omega)).mpr heq)
        have hbase : ∃ w : (rectGridGraph n n).Walk (⟨n - 3, by omega⟩, ⟨0, by omega⟩)
            (mkPt (n - 2) (n - 2) (by omega) (by omega)),
            ∀ z ∈ w.support, z ∈ insert q (insert p (takSnake n)) :=
          walk_snoc_mem (walk_snoc_mem (c := q) ⟨wv, hwv⟩
            (adj_grid (.inl ⟨rfl, .inl (by dsimp only [q, mkPt]; omega)⟩)) mem_ins2_q)
            (adj_grid (.inr ⟨rfl, .inl (by dsimp only [q, mkPt]; omega)⟩)) (mem_ins2_S hm22)
        rcases hm21 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · have hp_pt : p = mkPt (n - 2) (n - 1) (by omega) (by omega) :=
            Prod.ext (Fin.ext hp1) (Fin.ext hp2)
          have hmem_p :
              mkPt (n - 2) (n - 1) (by omega) (by omega) ∈ insert q (insert p (takSnake n)) := by
            rw [← hp_pt]; exact mem_ins2_p
          obtain ⟨w, hw⟩ := walk_snoc_mem (c := mkPt (n - 2) (n - 1) (by omega) (by omega)) hbase
            (adj_grid (.inl ⟨rfl, .inl (by dsimp only [mkPt]; omega)⟩)) hmem_p
          exact ⟨q, hq, isTakWin_iff.mpr
            (Or.inr (isTakVertWin_of_walk_mem rfl rfl w hw))⟩
        · have hp_pt : p = mkPt (n - 1) (n - 2) (by omega) (by omega) :=
            Prod.ext (Fin.ext hp1) (Fin.ext hp2)
          have hmem_p :
              mkPt (n - 1) (n - 2) (by omega) (by omega) ∈ insert q (insert p (takSnake n)) := by
            rw [← hp_pt]; exact mem_ins2_p
          obtain ⟨wh, hwh⟩ := exists_walk_horiz_segment (S := insert q (insert p (takSnake n)))
            ⟨0, by omega⟩ (a := 0) (b := n - 3)
            (Nat.zero_le _) (by omega) fun x _ hx2 ↦ mem_ins2_S (hrow0 x hx2)
          obtain ⟨w, hw⟩ := walk_snoc_mem (c := mkPt (n - 1) (n - 2) (by omega) (by omega))
            (walk_append_mem ⟨wh, hwh⟩ hbase)
            (adj_grid (.inr ⟨rfl, .inl (by dsimp only [mkPt]; omega)⟩)) hmem_p
          exact ⟨q, hq, isTakWin_iff.mpr
            (Or.inl (isTakHorizWin_of_walk_mem rfl rfl w hw))⟩
  · have hn8 : 8 ≤ n := by omega
    have hrow0 : ∀ x : Fin n, x.val ≤ n - 3 → (x, ⟨0, by omega⟩) ∈ takSnake n := fun x hx ↦
      mem_takSnake_iff.mpr ((takSnakePred_mod2_y0 hr).mpr (by dsimp only; omega))
    have hrown : ∀ x : Fin n, 2 ≤ x.val → (x, ⟨n - 1, by omega⟩) ∈ takSnake n := fun x hx ↦
      mem_takSnake_iff.mpr ((takSnakePred_mod2_yn hr (by dsimp only; omega)
        (by dsimp only; omega)).mpr hx)
    have hcol2 : ∀ y : Fin n, 3 ≤ y.val → (⟨2, by omega⟩, y) ∈ takSnake n := fun y hy ↦
      if hyn : y.val + 1 = n then by
        have hy' : y = ⟨n - 1, by omega⟩ := Fin.ext (show y.val = n - 1 by omega)
        rw [hy']; exact hrown ⟨2, by omega⟩ le_rfl
      else by
        have hy0 : y.val ≠ 0 := by omega
        have hx2 : 2 ≤ (⟨2, by omega⟩ : Fin n).val := le_rfl
        have hxlt : (⟨2, by omega⟩ : Fin n).val + 2 < n := by dsimp; omega
        have hmod0 : ((⟨2, by omega⟩ : Fin n).val + 4) % 6 = 0 := by dsimp
        rw [mem_takSnake_iff, takSnakePred_mod2_mid hr hy0 hyn hx2 hxlt,
          takSnakeBand_of_mod0 hmod0]
        exact ⟨by omega, by have := y.isLt; omega⟩
    have hcol_m3 : ∀ y : Fin n, y.val ≤ n - 4 → (⟨n - 3, by omega⟩, y) ∈ takSnake n := fun y hy ↦
      if hy0 : y.val = 0 then by
        have hy' : y = ⟨0, by omega⟩ := Fin.ext hy0
        rw [hy']; exact hrow0 ⟨n - 3, by omega⟩ le_rfl
      else by
        have hyn : y.val + 1 ≠ n := by omega
        have hx2 : 2 ≤ (⟨n - 3, by omega⟩ : Fin n).val := by dsimp; omega
        have hxlt : (⟨n - 3, by omega⟩ : Fin n).val + 2 < n := by dsimp; omega
        have hmod3 : ((⟨n - 3, by omega⟩ : Fin n).val + 4) % 6 = 3 := by dsimp; omega
        rw [mem_takSnake_iff, takSnakePred_mod2_mid hr hy0 hyn hx2 hxlt,
          takSnakeBand_of_mod3 hmod3]
        omega
    by_cases hband_p : 2 ≤ p.1.val ∧ p.1.val + 2 < n ∧ 1 ≤ p.2.val ∧ p.2.val + 1 < n
    · obtain ⟨q, hq, _, _, _, _, ux, vx, _, _, hvx1, _, w, hw⟩ :=
        exists_walk_band (n := n) (h := n - 2) (L := 2) (R := n - 2) (s := 4) (y0 := 1)
          (by omega) (by omega) (by omega) (by omega) rfl (by omega)
          (fun x y hx hy hxL hxR _ _ ↦ by
            have hy0 : y ≠ 0 := by omega
            have hyn : y + 1 ≠ n := by omega
            have hxlt : x + 2 < n := by omega
            rw [mem_takSnake_iff, takSnakePred_mod2_mid hr hy0 hyn hxL hxlt])
          p hband_p.1 (by omega) hband_p.2.2.1 (by omega) hp
      have hend : (vx, (⟨1 + (n - 2) - 1, by omega⟩ : Fin n)) = (vx, ⟨n - 2, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by dsimp; omega))
      have hw' : ∃ w : (rectGridGraph n n).Walk (ux, ⟨1, by omega⟩) (vx, ⟨n - 2, by omega⟩),
          ∀ z ∈ w.support, z ∈ insert q (insert p (takSnake n)) := hend ▸ ⟨w, hw⟩
      have w' := walk_snoc_mem (c := (vx, ⟨n - 1, by omega⟩))
        (walk_step_mem (a := (ux, ⟨0, by omega⟩)) (b := (ux, ⟨1, by omega⟩))
          (adj_grid (.inl ⟨rfl, .inl rfl⟩)) (mem_ins2_S (hrow0 ux (by omega))) hw')
        (adj_grid (.inl ⟨rfl, .inl (by dsimp only; omega)⟩)) (mem_ins2_S (hrown vx hvx1))
      exact ⟨q, hq, isTakWin_iff.mpr
        (Or.inr (isTakVertWin_of_walk_mem rfl rfl w'.choose w'.choose_spec))⟩
    · by_cases hpx_lo : p.1.val < 2
      · have hpy1 : 1 ≤ p.2.val := by
          by_contra hc; have h0 : p.2.val = 0 := by omega
          exact (by simpa [h0] using hp_pred : ¬ takSnakePred n p.1.val 0)
            ((takSnakePred_mod2_y0 hr).mpr (by omega))
        by_cases hpy3 : 3 ≤ p.2.val
        · let qx := if p.1.val = 0 then 1 else 0
          have hqx_lt : qx < n := by dsimp only [qx]; split_ifs <;> omega
          let q : Fin n × Fin n := mkPt qx p.2.val hqx_lt p.2.isLt
          have hqS : q ∉ takSnake n := fun hq ↦ by
            rw [mem_takSnake_iff] at hq
            have hqy0 : q.2.val ≠ 0 := by dsimp only [q]; omega
            by_cases hyn : p.2.val + 1 = n
            · have hqyn : q.2.val + 1 = n := by dsimp only [q]; exact hyn
              rw [takSnakePred_mod2_yn hr hqy0 hqyn] at hq
              dsimp only [q, qx] at hq; split_ifs at hq <;> omega
            · have hqx2 : q.1.val < 2 := by dsimp only [q, qx]; split_ifs <;> omega
              rw [takSnakePred_mod2_low hr hqy0 hyn hqx2] at hq
              dsimp only [q, qx] at hq; split_ifs at hq <;> omega
          have hq : q ∉ insert p (takSnake n) :=
            notMem_insert_iff_coord (.inl (by dsimp only [q, qx]; split_ifs <;> omega)) hqS
          have h0 : mkPt 0 p.2.val (by omega) p.2.isLt ∈ insert q (insert p (takSnake n)) := by
            by_cases hp0 : p.1.val = 0
            · exact mem_ins2_of_eq_p hp0.symm rfl
            · have hqx : qx = 0 := ite_neg_val hp0
              exact mem_ins2_of_eq_q (by dsimp only [q]; exact hqx.symm) rfl
          have h1 : mkPt 1 p.2.val (by omega) p.2.isLt ∈ insert q (insert p (takSnake n)) := by
            by_cases hp0 : p.1.val = 0
            · have hqx : qx = 1 := ite_pos_val hp0
              exact mem_ins2_of_eq_q (by dsimp only [q]; exact hqx.symm) rfl
            · exact mem_ins2_of_eq_p (a := mkPt 1 p.2.val (by omega) p.2.isLt) (p := p)
                (show (mkPt 1 p.2.val (by omega) p.2.isLt).1.val = p.1.val by dsimp [mkPt]; omega)
                rfl
          obtain ⟨wv, hwv⟩ := exists_walk_vert_segment (S := insert q (insert p (takSnake n)))
            ⟨2, by omega⟩ (a := p.2.val) (b := n - 1)
            (by omega) (by omega) fun y hy1 _ ↦ mem_ins2_S (hcol2 y (by omega))
          obtain ⟨wh, hwh⟩ := exists_walk_horiz_segment (S := insert q (insert p (takSnake n)))
            ⟨n - 1, by omega⟩ (a := 2) (b := n - 1)
            (by omega) (by omega) fun x hx1 _ ↦ mem_ins2_S (hrown x hx1)
          obtain ⟨w, hw⟩ := walk_step_mem
            (a := mkPt 0 p.2.val (by omega) p.2.isLt) (b := mkPt 1 p.2.val (by omega) p.2.isLt)
            (adj_grid (.inr ⟨rfl, .inl rfl⟩)) h0
            (walk_step_mem (a := mkPt 1 p.2.val (by omega) p.2.isLt) (b := (⟨2, by omega⟩, p.2))
              (adj_grid (.inr ⟨rfl, .inl rfl⟩)) h1
              (walk_append_mem ⟨wv, hwv⟩ ⟨wh, hwh⟩))
          exact ⟨q, hq, isTakWin_iff.mpr
            (Or.inl (isTakHorizWin_of_walk_mem rfl rfl w hw))⟩
        · let q : Fin n × Fin n := mkPt 2 2 (by omega) (by omega)
          have hqS : q ∉ takSnake n := fun hq ↦ by
            have hqy0 : q.2.val ≠ 0 := by dsimp only [q]; omega
            have hqyn : q.2.val + 1 ≠ n := by dsimp only [q]; omega
            have hqx2 : 2 ≤ q.1.val := by dsimp only [q]; omega
            have hqxlt : q.1.val + 2 < n := by dsimp only [q]; omega
            have hmod0 : (q.1.val + 4) % 6 = 0 := by dsimp only [q]
            rw [mem_takSnake_iff, takSnakePred_mod2_mid hr hqy0 hqyn hqx2 hqxlt,
              takSnakeBand_of_mod0 hmod0] at hq
            dsimp only [q] at hq; omega
          have hq : q ∉ insert p (takSnake n) :=
            notMem_insert_iff_coord (.inl (by dsimp only [q]; omega)) hqS
          have h01 : mkPt 0 1 (by omega) (by omega) ∈ takSnake n :=
            mem_takSnake_iff.mpr ((takSnakePred_mod2_low hr (by dsimp only; omega)
              (by dsimp only; omega) (by dsimp only; omega)).mpr rfl)
          have h12 : mkPt 1 2 (by omega) (by omega) ∈ takSnake n :=
            mem_takSnake_iff.mpr ((takSnakePred_mod2_low hr (by dsimp only; omega)
              (by dsimp only; omega) (by dsimp only; omega)).mpr rfl)
          obtain ⟨wv, hwv⟩ := exists_walk_vert_segment (S := insert q (insert p (takSnake n)))
            ⟨2, by omega⟩ (a := 3) (b := n - 1)
            (by omega) (by omega) fun y hy1 _ ↦ mem_ins2_S (hcol2 y hy1)
          obtain ⟨wh, hwh⟩ := exists_walk_horiz_segment (S := insert q (insert p (takSnake n)))
            ⟨n - 1, by omega⟩ (a := 2) (b := n - 1)
            (by omega) (by omega) fun x hx1 _ ↦ mem_ins2_S (hrown x hx1)
          have h22_win : ∃ w : (rectGridGraph n n).Walk q (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩),
              ∀ z ∈ w.support, z ∈ insert q (insert p (takSnake n)) :=
            walk_step_mem (b := (⟨2, by omega⟩, ⟨3, by omega⟩))
              (adj_grid (.inl ⟨rfl, .inl rfl⟩)) mem_ins2_q
              (walk_append_mem ⟨wv, hwv⟩ ⟨wh, hwh⟩)
          have hp_nlow := hp_pred
          rw [takSnakePred_mod2_low hr (by omega) (by omega) hpx_lo] at hp_nlow
          rcases (by omega :
              (p.1.val = 0 ∧ p.2.val = 2) ∨ (p.1.val = 1 ∧ p.2.val = 1)) with
            ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · obtain ⟨w, hw⟩ := walk_step_mem
              (a := mkPt 0 2 (by omega) (by omega)) (b := mkPt 1 2 (by omega) (by omega))
              (adj_grid (.inr ⟨rfl, .inl rfl⟩))
              (mem_ins2_of_eq_p (a := mkPt 0 2 (by omega) (by omega)) (p := p) hp1.symm hp2.symm)
              (walk_step_mem (a := mkPt 1 2 (by omega) (by omega)) (b := q)
                (adj_grid (.inr ⟨rfl, .inl rfl⟩)) (mem_ins2_S h12) h22_win)
            exact ⟨q, hq, isTakWin_iff.mpr
              (Or.inl (isTakHorizWin_of_walk_mem rfl rfl w hw))⟩
          · obtain ⟨w, hw⟩ := walk_step_mem
              (a := mkPt 0 1 (by omega) (by omega)) (b := mkPt 1 1 (by omega) (by omega))
              (adj_grid (.inr ⟨rfl, .inl rfl⟩)) (mem_ins2_S h01)
              (walk_step_mem
                (a := mkPt 1 1 (by omega) (by omega)) (b := mkPt 1 2 (by omega) (by omega))
                (adj_grid (.inl ⟨rfl, .inl rfl⟩))
                (mem_ins2_of_eq_p (a := mkPt 1 1 (by omega) (by omega)) (p := p) hp1.symm hp2.symm)
                (walk_step_mem (a := mkPt 1 2 (by omega) (by omega)) (b := q)
                  (adj_grid (.inr ⟨rfl, .inl rfl⟩)) (mem_ins2_S h12) h22_win))
            exact ⟨q, hq, isTakWin_iff.mpr
              (Or.inl (isTakHorizWin_of_walk_mem rfl rfl w hw))⟩
      · have hpx_hi : n - 2 ≤ p.1.val := by
          by_contra hc; have hyn : p.2.val = 0 ∨ p.2.val + 1 = n := by omega
          rcases hyn with h0 | hn1
          · exact (by simpa [h0] using hp_pred : ¬ takSnakePred n p.1.val 0)
              ((takSnakePred_mod2_y0 hr).mpr (by omega))
          · exact hp_pred ((takSnakePred_mod2_yn hr (by omega) hn1).mpr (by omega))
        have hpy_n : p.2.val + 1 < n := by
          by_contra hc
          exact hp_pred ((takSnakePred_mod2_yn hr (by omega) (by have := p.2.isLt; omega)).mpr
            (by omega))
        by_cases hpy_lo : p.2.val ≤ n - 4
        · let qx := if p.1.val + 2 = n then n - 1 else n - 2
          have hqx_lt : qx < n := by dsimp only [qx]; split_ifs <;> omega
          let q : Fin n × Fin n := mkPt qx p.2.val hqx_lt p.2.isLt
          have hqS : q ∉ takSnake n := fun hq ↦ by
            rw [mem_takSnake_iff] at hq
            by_cases hpy0 : p.2.val = 0
            · rw [hpy0, takSnakePred_mod2_y0 hr] at hq
              dsimp only [q, qx] at hq; split_ifs at hq <;> omega
            · have hqyn : q.2.val + 1 ≠ n := by dsimp only [q]; omega
              have hqx2 : 2 ≤ q.1.val := by dsimp only [q, qx]; split_ifs <;> omega
              have hqxn : n ≤ q.1.val + 2 := by dsimp only [q, qx]; split_ifs <;> omega
              rw [takSnakePred_mod2_hi hr hpy0 hqyn hqx2 hqxn] at hq
              dsimp only [q, qx] at hq; split_ifs at hq <;> omega
          exact exists_takWin_right_edge_horiz hn hrow0 (by omega) hcol_m3 p q hpx_hi hpy_lo
            rfl rfl
            (notMem_insert_iff_coord (.inl (by dsimp only [q, qx]; split_ifs <;> omega)) hqS)
        · have hqS : mkPt (n - 3) (n - 4 + 1) (by omega) (by omega) ∉ takSnake n := fun hq ↦ by
            rw [mem_takSnake_iff, takSnakePred_mod2_mid hr (by dsimp only [mkPt]; omega)
              (by dsimp only [mkPt]; omega) (by dsimp only [mkPt]; omega)
              (by dsimp only [mkPt]; omega), takSnakeBand_of_mod3 (by dsimp only [mkPt]; omega)]
              at hq
            dsimp only [mkPt] at hq; omega
          have hm23 : mkPt (n - 2) (n - 4 + 1) (by omega) (by omega) ∈ takSnake n :=
            mem_takSnake_iff.mpr ((takSnakePred_mod2_hi hr (by dsimp only [mkPt]; omega)
              (by dsimp only [mkPt]; omega) (by dsimp only [mkPt]; omega)
              (by dsimp only [mkPt]; omega)).mpr (by dsimp only [mkPt]; omega))
          have hm12 : mkPt (n - 1) (n - 4 + 2) (by omega) (by omega) ∈ takSnake n :=
            mem_takSnake_iff.mpr ((takSnakePred_mod2_hi hr (by dsimp only [mkPt]; omega)
              (by dsimp only [mkPt]; omega) (by dsimp only [mkPt]; omega)
              (by dsimp only [mkPt]; omega)).mpr (by dsimp only [mkPt]; omega))
          have hp_cases : (p.1.val = n - 1 ∧ p.2.val = n - 4 + 1) ∨
              (p.1.val = n - 2 ∧ p.2.val = n - 4 + 2) := by
            by_contra hc
            have heq : p.2.val + 1 = p.1.val := by have := p.1.isLt; have := p.2.isLt; omega
            exact hp_pred ((takSnakePred_mod2_hi hr (by omega) (by omega) (by omega)
              (by omega)).mpr heq)
          exact exists_takWin_right_edge_corner hn hrow0 (by omega) hcol_m3 hm23 hm12 p hp_cases hqS
  · have hrow0 : ∀ x : Fin n, x.val ≤ n - 3 → (x, ⟨0, by omega⟩) ∈ takSnake n := fun x hx ↦
      mem_takSnake_iff.mpr ((takSnakePred_mod0_edge hr (.inl rfl)).mpr (by dsimp only; omega))
    have hrown : ∀ x : Fin n, x.val ≤ n - 3 → (x, ⟨n - 1, by omega⟩) ∈ takSnake n := fun x hx ↦
      mem_takSnake_iff.mpr ((takSnakePred_mod0_edge hr (.inr (by dsimp only; omega))).mpr
        (by dsimp only; omega))
    have hcol_m3 : ∀ y : Fin n, y.val ≤ n - 4 → (⟨n - 3, by omega⟩, y) ∈ takSnake n := fun y hy ↦
      if hy0 : y.val = 0 then by
        have hy' : y = ⟨0, by omega⟩ := Fin.ext hy0
        rw [hy']; exact hrow0 ⟨n - 3, by omega⟩ le_rfl
      else by
        have hyn : y.val + 1 ≠ n := by omega
        have hxlt : (⟨n - 3, by omega⟩ : Fin n).val + 2 < n := by dsimp; omega
        have hmod3 : (⟨n - 3, by omega⟩ : Fin n).val % 6 = 3 := by dsimp; omega
        rw [mem_takSnake_iff, takSnakePred_mod0_mid hr hy0 hyn hxlt,
          takSnakeBand_of_mod3 hmod3]
        omega
    by_cases hband_p : p.1.val + 2 < n ∧ 1 ≤ p.2.val ∧ p.2.val + 1 < n
    · obtain ⟨q, hq, _, _, _, _, ux, vx, _, _, _, _, w, hw⟩ :=
        exists_walk_band (n := n) (h := n - 2) (L := 0) (R := n - 2) (s := 0) (y0 := 1)
          (by omega) (by omega) (by omega) (by omega) rfl (by omega)
          (fun x y hx hy _ hxR _ _ ↦ by
            have hy0 : y ≠ 0 := by omega
            have hyn : y + 1 ≠ n := by omega
            have hxlt : x + 2 < n := by omega
            rw [mem_takSnake_iff, takSnakePred_mod0_mid hr hy0 hyn hxlt, Nat.add_zero])
          p (Nat.zero_le _) (by omega) hband_p.2.1 (by omega) hp
      have hend : (vx, (⟨1 + (n - 2) - 1, by omega⟩ : Fin n)) = (vx, ⟨n - 2, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by dsimp; omega))
      have hw' : ∃ w : (rectGridGraph n n).Walk (ux, ⟨1, by omega⟩) (vx, ⟨n - 2, by omega⟩),
          ∀ z ∈ w.support, z ∈ insert q (insert p (takSnake n)) := hend ▸ ⟨w, hw⟩
      have w' := walk_snoc_mem (c := (vx, ⟨n - 1, by omega⟩))
        (walk_step_mem (a := (ux, ⟨0, by omega⟩)) (b := (ux, ⟨1, by omega⟩))
          (adj_grid (.inl ⟨rfl, .inl rfl⟩)) (mem_ins2_S (hrow0 ux (by omega))) hw')
        (adj_grid (.inl ⟨rfl, .inl (by dsimp only; omega)⟩)) (mem_ins2_S (hrown vx (by omega)))
      exact ⟨q, hq, isTakWin_iff.mpr
        (Or.inr (isTakVertWin_of_walk_mem rfl rfl w'.choose w'.choose_spec))⟩
    · have hpx_hi : n - 2 ≤ p.1.val := by
        by_contra hc
        have hyn : p.2.val = 0 ∨ p.2.val + 1 = n := by have := p.2.isLt; omega
        exact hp_pred ((takSnakePred_mod0_edge hr hyn).mpr (by omega))
      by_cases hpy_lo : p.2.val ≤ n - 4 ∨ p.2.val + 1 = n
      · let qx := if p.1.val + 2 = n then n - 1 else n - 2
        have hqx_lt : qx < n := by dsimp only [qx]; split_ifs <;> omega
        let q : Fin n × Fin n := mkPt qx p.2.val hqx_lt p.2.isLt
        have hqS : q ∉ takSnake n := fun hq ↦ by
          rw [mem_takSnake_iff] at hq
          by_cases hye : p.2.val = 0 ∨ p.2.val + 1 = n
          · have hqye : q.2.val = 0 ∨ q.2.val + 1 = n := by dsimp only [q]; exact hye
            rw [takSnakePred_mod0_edge hr hqye] at hq
            dsimp only [q, qx] at hq; split_ifs at hq <;> omega
          · have hqy0 : q.2.val ≠ 0 := by dsimp only [q]; omega
            have hqyn : q.2.val + 1 ≠ n := by dsimp only [q]; omega
            have hqxn : n ≤ q.1.val + 2 := by dsimp only [q, qx]; split_ifs <;> omega
            rw [takSnakePred_mod0_hi hr hqy0 hqyn hqxn] at hq
            dsimp only [q, qx] at hq; split_ifs at hq <;> omega
        have hq : q ∉ insert p (takSnake n) :=
          notMem_insert_iff_coord (.inl (by dsimp only [q, qx]; split_ifs <;> omega)) hqS
        rcases hpy_lo with hpy4 | hpy_n
        · exact exists_takWin_right_edge_horiz hn hrow0 (by omega) hcol_m3 p q hpx_hi hpy4
            rfl rfl hq
        · refine ⟨q, hq, isTakWin_iff.mpr (Or.inl (isTakHorizWin_of_mem_row (by omega) p.2
            fun x ↦ ?_))⟩
          rcases (by omega : x.val ≤ n - 3 ∨ x.val = n - 2 ∨ x.val = n - 1) with hx | hx | hx
          · have hy' : p.2 = ⟨n - 1, by omega⟩ := Fin.ext (show p.2.val = n - 1 by omega)
            rw [hy']; exact mem_ins2_S (hrown x hx)
          · by_cases hp2 : p.1.val + 2 = n
            · exact mem_ins2_of_eq_p (a := (x, p.2)) (p := p) (by dsimp; omega) rfl
            · have hqx : qx = n - 2 := ite_neg_val hp2
              exact mem_ins2_of_eq_q (a := (x, p.2)) (q := q) (by dsimp [q]; omega) rfl
          · by_cases hp2 : p.1.val + 2 = n
            · have hqx : qx = n - 1 := ite_pos_val hp2
              exact mem_ins2_of_eq_q (a := (x, p.2)) (q := q) (by dsimp [q]; omega) rfl
            · exact mem_ins2_of_eq_p (a := (x, p.2)) (p := p) (by dsimp; omega) rfl
      · have hqS : mkPt (n - 3) (n - 4 + 1) (by omega) (by omega) ∉ takSnake n := fun hq ↦ by
          rw [mem_takSnake_iff, takSnakePred_mod0_mid hr (by dsimp only [mkPt]; omega)
            (by dsimp only [mkPt]; omega) (by dsimp only [mkPt]; omega),
            takSnakeBand_of_mod3 (by dsimp only [mkPt]; omega)] at hq
          dsimp only [mkPt] at hq; omega
        have hm23 : mkPt (n - 2) (n - 4 + 1) (by omega) (by omega) ∈ takSnake n :=
          mem_takSnake_iff.mpr ((takSnakePred_mod0_hi hr (by dsimp only [mkPt]; omega)
            (by dsimp only [mkPt]; omega) (by dsimp only [mkPt]; omega)).mpr
            (by dsimp only [mkPt]; omega))
        have hm12 : mkPt (n - 1) (n - 4 + 2) (by omega) (by omega) ∈ takSnake n :=
          mem_takSnake_iff.mpr ((takSnakePred_mod0_hi hr (by dsimp only [mkPt]; omega)
            (by dsimp only [mkPt]; omega) (by dsimp only [mkPt]; omega)).mpr
            (by dsimp only [mkPt]; omega))
        have hp_cases : (p.1.val = n - 1 ∧ p.2.val = n - 4 + 1) ∨
            (p.1.val = n - 2 ∧ p.2.val = n - 4 + 2) := by
          by_contra hc
          have heq : p.2.val + 1 = p.1.val := by have := p.1.isLt; have := p.2.isLt; omega
          exact hp_pred ((takSnakePred_mod0_hi hr (by omega) (by omega) (by omega)).mpr heq)
        exact exists_takWin_right_edge_corner hn hrow0 (by omega) hcol_m3 hm23 hm12 p hp_cases hqS

/-- For every `6 ≤ n`, the Snake Diagram `takSnake n` is a penult of **Impartial Tak**
(Proposition `\ref{prop:snake}`). -/
theorem isPenult_takSnake {n : ℕ} (hn : 6 ≤ n) : IsPenult (takDigraph n) (takSnake n) := by
  rw [isPenult_takDigraph_iff (by omega)]
  exact ⟨not_isTakWin_takSnake hn, fun p hp ↦
    ⟨not_isTakWin_insert_takSnake hn p, exists_takWin_insert_takSnake hn p hp⟩⟩

/-- For every `6 ≤ n`, there exists a penult of **Impartial Tak** on `Fin n × Fin n` with
`takSnakeCount n` tokens (Proposition `\ref{prop:snake}`). -/
theorem exists_tak_isPenult_card_eq_takSnakeCount {n : ℕ} (hn : 6 ≤ n) :
    ∃ S : Finset (Fin n × Fin n), IsPenult (takDigraph n) S ∧ S.card = takSnakeCount n :=
  ⟨takSnake n, isPenult_takSnake hn, card_takSnake hn⟩

/-- Quadratic upper bound $L(n) \le \frac{n^2}{3} + 2n - \frac{8}{3}$ on `takMinPenult n` for all
`6 ≤ n` (Proposition `\ref{prop:snake}`). -/
theorem takMinPenult_le_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    (takMinPenult n : ℝ) ≤ (n : ℝ) ^ 2 / 3 + 2 * (n : ℝ) - 8 / 3 := by
  have hle : (takMinPenult n : ℝ) ≤ (takSnakeCount n : ℝ) := by
    exact_mod_cast (card_takSnake hn ▸ takMinPenult_le_of_isPenult (isPenult_takSnake hn))
  exact hle.trans (cast_takSnakeCount_le hn)

end SnakeTwoMoveWin

section Conjectures

/-- **Section 3 Intermediate Penult Conjecture** (`arXiv:2408.01837v1`, Section 3, lines 573–575):
for every $n \ge 6$ and every integer $x$ with $M_n \le x \le n^2 - 4(n - 2) - 2$, there exists a
penult of **Impartial Tak** on the $n \times n$ board with $x$ tokens. -/
def takIntermediatePenultConjecture : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ x : ℕ, takSnakeCount n ≤ x → x ≤ n ^ 2 - 4 * (n - 2) - 2 →
    ∃ S : Finset (Fin n × Fin n), IsPenult (takDigraph n) S ∧ S.card = x

/-- Definitional unfolding of `takIntermediatePenultConjecture`. -/
lemma takIntermediatePenultConjecture_def :
    takIntermediatePenultConjecture =
      (∀ n : ℕ, 6 ≤ n → ∀ x : ℕ, takSnakeCount n ≤ x → x ≤ n ^ 2 - 4 * (n - 2) - 2 →
        ∃ S : Finset (Fin n × Fin n), IsPenult (takDigraph n) S ∧ S.card = x) := by
  rfl

/-- Characterization of `takIntermediatePenultConjecture`. -/
@[simp, grind =] theorem takIntermediatePenultConjecture_iff :
    takIntermediatePenultConjecture ↔
      ∀ n : ℕ, 6 ≤ n → ∀ x : ℕ, takSnakeCount n ≤ x → x ≤ n ^ 2 - 4 * (n - 2) - 2 →
        ∃ S : Finset (Fin n × Fin n), IsPenult (takDigraph n) S ∧ S.card = x := by
  rfl

/-- **Section 3 Quadratic Lower Bound Conjecture** (`arXiv:2408.01837v1`, Section 3, lines 579–581):
there exist real constants $a$ and $b$ such that $L(n) \ge \frac{n^2}{3} + a n + b$ for all
$n \ge 1$. -/
def takMinPenultQuadraticConjecture : Prop :=
  ∃ a b : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 / 3 + a * (n : ℝ) + b ≤ (takMinPenult n : ℝ)

/-- Definitional unfolding of `takMinPenultQuadraticConjecture`. -/
lemma takMinPenultQuadraticConjecture_def :
    takMinPenultQuadraticConjecture =
      (∃ a b : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 / 3 + a * (n : ℝ) + b ≤ (takMinPenult n : ℝ)) := by
  rfl

/-- Characterization of `takMinPenultQuadraticConjecture`. -/
@[simp, grind =] theorem takMinPenultQuadraticConjecture_iff :
    takMinPenultQuadraticConjecture ↔
      ∃ a b : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 / 3 + a * (n : ℝ) + b ≤ (takMinPenult n : ℝ) := by
  rfl

/-- Equivalence of `takMinPenultQuadraticConjecture` (`∀ n ≥ 1`) with the unrestricted natural
quantifier `∃ a b : ℝ, ∀ n : ℕ, ...`. -/
theorem takMinPenultQuadraticConjecture_iff_forall_nat :
    takMinPenultQuadraticConjecture ↔
      ∃ a b : ℝ, ∀ n : ℕ, (n : ℝ) ^ 2 / 3 + a * (n : ℝ) + b ≤ (takMinPenult n : ℝ) := by
  rw [takMinPenultQuadraticConjecture_iff]
  refine ⟨fun ⟨a, b, h⟩ ↦ ⟨a, min b (takMinPenult 0 : ℝ), fun n ↦ ?_⟩,
    fun ⟨a, b, h⟩ ↦ ⟨a, b, fun n _ ↦ h n⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · linarith [h n hn, min_le_left b (takMinPenult 0 : ℝ)]

end Conjectures

end Papers.arxiv_2408_01837

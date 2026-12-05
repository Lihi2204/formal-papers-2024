module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06975.WitnessLanguages

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Count

/-!
# Separation Lower Bounds (`DFAwtl`, `NFAwtl`, and `NROWJFA`)

This module proves Lemma `LemLveec` (`L_{∨,c} ∉ L(DFAwtl)`) and the general lower bounds separating
`NFAwtl` and `NROWJFA` from `nr-DFAwtl`, `ROWJFA`, and `DFAwtl` in František Mráz and Friedrich
Otto, *Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`).

## Main results

* `not_isDFAwtlLang_langLveec` (Lemma `LemLveec`), `isDFAwtlLang_ssubset_isRDFAwtlLang`.
* `not_isNFAwtlLang_of_anbn`, `not_isNFAwtlLang_langAnBn`, `not_isNFAwtlLang_langRowSep`.
* `not_isNROWJFALang_of_shift`, `not_isNROWJFALang_langAnBn`, `not_isNROWJFALang_langDfaSep`.
-/

public section

namespace Papers.arxiv_2409_06975

/-! ### Lemma 10 (`LemLveec`): `L_{∨,c} ∉ L(DFAwtl)` -/

section LemLveec

variable {Q : Type*}

/-- A sequence of `k` letter-reading transitions of an `NFAwtl` over `Alpha3` that reads only
`a` and `b` from the prefix `a^x ++ b^y` without touching any trailing suffix. -/
private inductive ABRun (A : NFAwtl Alpha3 Q) : ℕ → Q → ℕ → ℕ → Q → ℕ → ℕ → Prop where
  | refl (q : Q) (x y : ℕ) : ABRun A 0 q x y q x y
  | readA {k : ℕ} {q q₁ q' : Q} {x y x' y' : ℕ}
      (hx : 0 < x) (ha : Alpha3.a ∉ A.tau q) (hq₁ : q₁ ∈ A.step q .a)
      (rest : ABRun A k q₁ (x - 1) y q' x' y') :
      ABRun A (k + 1) q x y q' x' y'
  | readB {k : ℕ} {q q₁ q' : Q} {x y x' y' : ℕ}
      (hy : 0 < y) (hxa : 0 < x → Alpha3.a ∈ A.tau q)
      (hb : Alpha3.b ∉ A.tau q) (hq₁ : q₁ ∈ A.step q .b)
      (rest : ABRun A k q₁ x (y - 1) q' x' y') :
      ABRun A (k + 1) q x y q' x' y'

private theorem ABRun.le_x_le_y {A : NFAwtl Alpha3 Q} {k x y x' y' : ℕ} {q q' : Q}
    (h : ABRun A k q x y q' x' y') : x' ≤ x ∧ y' ≤ y := by
  induction h with
  | refl => exact ⟨le_refl _, le_refl _⟩
  | readA hx _ _ _ ih => exact ⟨by omega, ih.2⟩
  | readB hy _ _ _ _ ih => exact ⟨ih.1, by omega⟩

private theorem ABRun.trans {A : NFAwtl Alpha3 Q} {k₁ k₂ x y x₁ y₁ x₂ y₂ : ℕ} {q q₁ q₂ : Q}
    (h1 : ABRun A k₁ q x y q₁ x₁ y₁) (h2 : ABRun A k₂ q₁ x₁ y₁ q₂ x₂ y₂) :
    ABRun A (k₁ + k₂) q x y q₂ x₂ y₂ := by
  induction h1 with
  | refl => simpa using h2
  | readA hx ha hq₁ _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1] using ABRun.readA hx ha hq₁ (ih h2)
  | readB hy hxa hb hq₁ _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1] using ABRun.readB hy hxa hb hq₁ (ih h2)

private theorem ABRun.toSteps {A : NFAwtl Alpha3 Q} {k x y x' y' : ℕ} {q q' : Q}
    (h : ABRun A k q x y q' x' y') (u : List Alpha3) :
    A.Steps (.running q (List.replicate x .a ++ List.replicate y .b ++ u))
      (.running q' (List.replicate x' .a ++ List.replicate y' .b ++ u)) := by
  induction h with
  | refl => exact .refl
  | @readA _ q₀ q₁ _ x₀ y₀ _ _ hx ha hq₁ _ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    have hs : A.Step (.running q₀ (List.replicate (m + 1) .a ++ List.replicate y₀ .b ++ u))
        (.running q₁ (List.replicate m .a ++ List.replicate y₀ .b ++ u)) := by
      simpa [List.replicate_succ] using
        NFAwtl.Step.read (A := A) (q := q₀) (q' := q₁) (u := []) (a := .a)
          (v := List.replicate m .a ++ List.replicate y₀ .b ++ u) rfl
          (fun _ h => nomatch h) ha hq₁
    exact Relation.ReflTransGen.head hs (by simpa using ih)
  | @readB _ q₀ q₁ _ x₀ y₀ _ _ hy hxa hb hq₁ _ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
    have hs : A.Step (.running q₀ (List.replicate x₀ .a ++ List.replicate (m + 1) .b ++ u))
        (.running q₁ (List.replicate x₀ .a ++ List.replicate m .b ++ u)) := by
      have hw : List.replicate x₀ Alpha3.a ++ List.replicate (m + 1) Alpha3.b ++ u =
          List.replicate x₀ .a ++ .b :: (List.replicate m .b ++ u) := by
        simp [List.replicate_succ, List.append_assoc]
      have hu : ∀ d ∈ List.replicate x₀ Alpha3.a, d ∈ A.tau q₀ := by
        intro d hd
        have hpos : 0 < x₀ := by
          cases x₀ with
          | zero => simp at hd
          | succ _ => omega
        rw [List.eq_of_mem_replicate hd]
        exact hxa hpos
      simpa [List.append_assoc] using NFAwtl.Step.read hw hu hb hq₁
    exact Relation.ReflTransGen.head hs (by simpa using ih)

private theorem ABRun.add_y {A : NFAwtl Alpha3 Q} {k x y x' y' : ℕ} {q q' : Q}
    (h : ABRun A k q x y q' x' y') (d : ℕ) :
    ABRun A k q x (y + d) q' x' (y' + d) := by
  induction h with
  | refl => exact .refl _ _ _
  | readA hx ha hq₁ _ ih => exact .readA hx ha hq₁ ih
  | @readB _ _ _ _ x₀ y₀ _ _ hy hxa hb hq₁ _ ih =>
    have heq : y₀ + d - 1 = y₀ - 1 + d := by omega
    exact .readB (by omega) hxa hb hq₁ (heq ▸ ih)

private theorem ABRun.add_x_of_pos {A : NFAwtl Alpha3 Q} {k x y x' y' : ℕ} {q q' : Q}
    (h : ABRun A k q x y q' x' y') (hx' : 0 < x') (d : ℕ) :
    ABRun A k q (x + d) y q' (x' + d) y' := by
  induction h with
  | refl => exact .refl _ _ _
  | @readA _ _ _ _ x₀ y₀ _ _ hx ha hq₁ _ ih =>
    have heq : x₀ + d - 1 = x₀ - 1 + d := by omega
    exact .readA (by omega) ha hq₁ (heq ▸ ih hx')
  | @readB _ _ _ _ x₀ y₀ _ _ hy hxa hb hq₁ rest ih =>
    have hle := rest.le_x_le_y.1
    exact .readB hy (fun _ => hxa (by omega)) hb hq₁ (ih hx')

/-- Every accepting run of `A` on `a^x ++ b^y ++ [c]` either reaches an accepting configuration
with `c` still unread, or runs an `ABRun` to some state reading `c` and then accepts. -/
private theorem split_accept_ab_c {A : NFAwtl Alpha3 Q} {q : Q} {x y : ℕ}
    (h : A.Steps (.running q (List.replicate x .a ++ List.replicate y .b ++ [.c])) .accept) :
    (∃ k q_r x_r y_r, ABRun A k q x y q_r x_r y_r ∧ q_r ∈ A.accept ∧
      (0 < x_r → Alpha3.a ∈ A.tau q_r) ∧ (0 < y_r → Alpha3.b ∈ A.tau q_r)) ∨
    (∃ k q_j q' x_j y_j, ABRun A k q x y q_j x_j y_j ∧
      (0 < x_j → Alpha3.a ∈ A.tau q_j) ∧ (0 < y_j → Alpha3.b ∈ A.tau q_j) ∧
      Alpha3.c ∉ A.tau q_j ∧ q' ∈ A.step q_j .c ∧
      A.Steps (.running q' (List.replicate x_j .a ++ List.replicate y_j .b)) .accept) := by
  generalize hm : x + y = total
  induction total using Nat.strong_induction_on generalizing q x y with
  | ind total ih =>
    cases h using Relation.ReflTransGen.head_induction_on with
    | head hstep hrest =>
      cases hstep with
      | @read _ q₁ _ u v ch hw hu hch hq₁ =>
        -- Identify which of `a`, `b`, `c` was read as the first non-translucent letter
        by_cases hxa : 0 < x ∧ Alpha3.a ∉ A.tau q
        · obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hxa.1)
          have hsp := split_translucent_unique (τ := A.tau q)
            (show [] ++ Alpha3.a :: (List.replicate x' .a ++ List.replicate y .b ++ [.c]) =
                u ++ ch :: v by simpa [List.replicate_succ] using hw)
            (fun _ h => nomatch h) hxa.2 hu hch
          obtain ⟨rfl, rfl, rfl⟩ := hsp
          simp only [List.nil_append] at hrest
          rcases ih (x' + y) (by omega) hrest rfl with
            ⟨k, qr, xr, yr, hrun, hacc, ha', hb'⟩ |
            ⟨k, qj, q', xj, yj, hrun, ha', hb', hc', hst, htail⟩
          · left
            exact ⟨k + 1, qr, xr, yr, .readA (by omega) hxa.2 hq₁ (by simpa using hrun),
              hacc, ha', hb'⟩
          · right
            exact ⟨k + 1, qj, q', xj, yj, .readA (by omega) hxa.2 hq₁ (by simpa using hrun),
              ha', hb', hc', hst, htail⟩
        · have hxtau : 0 < x → Alpha3.a ∈ A.tau q := by
            intro hxpos; by_contra hna; exact hxa ⟨hxpos, hna⟩
          by_cases hyb : 0 < y ∧ Alpha3.b ∉ A.tau q
          · obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hyb.1)
            have hsp := split_translucent_unique (τ := A.tau q)
              (show List.replicate x Alpha3.a ++
                  Alpha3.b :: (List.replicate y' .b ++ [.c]) = u ++ ch :: v by
                simpa [List.replicate_succ, List.append_assoc] using hw)
              (fun d hd => by
                have hpos : 0 < x := by cases x with | zero => simp at hd | succ _ => omega
                rw [List.eq_of_mem_replicate hd]; exact hxtau hpos)
              hyb.2 hu hch
            obtain ⟨rfl, rfl, rfl⟩ := hsp
            rw [← List.append_assoc] at hrest
            rcases ih (x + y') (by omega) hrest rfl with
              ⟨k, qr, xr, yr, hrun, hacc, ha', hb'⟩ |
              ⟨k, qj, q', xj, yj, hrun, ha', hb', hc', hst, htail⟩
            · left
              exact ⟨k + 1, qr, xr, yr, .readB (by omega) hxtau hyb.2 hq₁ (by simpa using hrun),
                hacc, ha', hb'⟩
            · right
              exact ⟨k + 1, qj, q', xj, yj, .readB (by omega) hxtau hyb.2 hq₁ (by simpa using hrun),
                ha', hb', hc', hst, htail⟩
          · have hytau : 0 < y → Alpha3.b ∈ A.tau q := by
              intro hypos; by_contra hnb; exact hyb ⟨hypos, hnb⟩
            have hctau : Alpha3.c ∉ A.tau q := by
              intro hc
              have hall : ∀ d ∈ List.replicate x Alpha3.a ++ List.replicate y .b ++ [.c],
                  d ∈ A.tau q := by
                intro d hd
                simp only [List.mem_append, List.mem_singleton] at hd
                rcases hd with (hda | hdb) | rfl
                · have hpos : 0 < x := by cases x with | zero => simp at hda | succ _ => omega
                  rw [List.eq_of_mem_replicate hda]; exact hxtau hpos
                · have hpos : 0 < y := by cases y with | zero => simp at hdb | succ _ => omega
                  rw [List.eq_of_mem_replicate hdb]; exact hytau hpos
                · exact hc
              rw [hw] at hall
              exact hch (hall ch (by simp))
            have hsp := split_translucent_unique (τ := A.tau q)
              (show (List.replicate x Alpha3.a ++ List.replicate y .b) ++ Alpha3.c :: [] =
                  u ++ ch :: v by simpa using hw)
              (fun d hd => by
                rcases List.mem_append.mp hd with hda | hdb
                · have hpos : 0 < x := by cases x with | zero => simp at hda | succ _ => omega
                  rw [List.eq_of_mem_replicate hda]; exact hxtau hpos
                · have hpos : 0 < y := by cases y with | zero => simp at hdb | succ _ => omega
                  rw [List.eq_of_mem_replicate hdb]; exact hytau hpos)
              hctau hu hch
            obtain ⟨rfl, rfl, rfl⟩ := hsp
            simp only [List.append_nil] at hrest
            right
            exact ⟨0, q, q₁, x, y, .refl _ _ _, hxtau, hytau, hctau, hq₁, hrest⟩
      | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
      | accept hw hf =>
        left
        refine ⟨0, q, x, y, .refl _ _ _, hf, fun hx => ?_, fun hy => ?_⟩
        · apply hw .a; simp [List.mem_replicate, Nat.ne_of_gt hx]
        · apply hw .b; simp [List.mem_replicate, Nat.ne_of_gt hy]
      | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept

/-- Extract the state and remaining `a`-count at the `t`-th `b`-deletion (`0 ≤ t < y - y'`) along
an `ABRun`, splitting the run at that exact point. -/
private theorem ABRun.split_at_b {A : NFAwtl Alpha3 Q} {k x y x' y' : ℕ} {q q' : Q}
    (h : ABRun A k q x y q' x' y') :
    ∀ t < y - y', ∃ k₁ k₂ p a_t,
      ABRun A k₁ q x y p a_t (y - t) ∧ ABRun A k₂ p a_t (y - t) q' x' y' ∧ k₁ + k₂ = k := by
  induction h with
  | refl => intro t ht; omega
  | @readA k₀ q₀ q₁ q' x₀ y₀ x' y' hx ha hq₁ rest ih =>
    intro t ht
    obtain ⟨k₁, k₂, p, a_t, h1, h2, hsum⟩ := ih t ht
    exact ⟨k₁ + 1, k₂, p, a_t, .readA hx ha hq₁ h1, h2, by omega⟩
  | @readB k₀ q₀ q₁ q' x₀ y₀ x' y' hy hxa hb hq₁ rest ih =>
    intro t ht
    cases t with
    | zero =>
      exact ⟨0, k₀ +
        1, q₀, x₀, .refl _ _ _, by simpa using ABRun.readB hy hxa hb hq₁ rest, by omega⟩
    | succ t' =>
      have ht' : t' < (y₀ - 1) - y' := by omega
      obtain ⟨k₁, k₂, p, a_t, h1, h2, hsum⟩ := ih t' ht'
      have heq : y₀ - 1 - t' = y₀ - (t' + 1) := by omega
      rw [heq] at h1 h2
      exact ⟨k₁ + 1, k₂, p, a_t, .readB hy hxa hb hq₁ h1, h2, by omega⟩

/-- Extract a sub-run between two `b`-deletion indices `i < j` along an `ABRun` on deterministic
`A` (by splitting the second half again!). -/
private theorem ABRun.split_two_b {A : NFAwtl Alpha3 Q} {k x y x' y' : ℕ} {q q' : Q}
    (h : ABRun A k q x y q' x' y') :
    ∃ (st : Fin (y - y') → Q) (ax : Fin (y - y') → ℕ),
      (∀ t : Fin (y - y'), ∃ k₁ k₂,
        ABRun A k₁ q x y (st t) (ax t) (y - t.1) ∧
        ABRun A k₂ (st t) (ax t) (y - t.1) q' x' y') ∧
      (∀ t₁ t₂ : Fin (y - y'), t₁.1 < t₂.1 →
        ax t₂ ≤ ax t₁ ∧
        ∃ k₁ k₂ k₃,
          ABRun A k₁ q x y (st t₁) (ax t₁) (y - t₁.1) ∧
          ABRun A k₂ (st t₁) (ax t₁) (y - t₁.1) (st t₂) (ax t₂) (y - t₂.1) ∧
          ABRun A k₃ (st t₂) (ax t₂) (y - t₂.1) q' x' y') := by
  -- Build by induction on `h`!
  induction h with
  | refl =>
    exact ⟨fun t => False.elim (by have := t.2; omega),
      fun t => False.elim (by have := t.2; omega),
      fun t => False.elim (by have := t.2; omega),
      fun t => False.elim (by have := t.2; omega)⟩
  | @readA k₀ q₀ q₁ q' x₀ y₀ x' y' hx ha hq₁ rest ih =>
    obtain ⟨st, ax, h1, h2⟩ := ih
    refine ⟨st, ax, fun t => ?_, fun t₁ t₂ hlt => ?_⟩
    · obtain ⟨k₁, k₂, ha₁, hb₁⟩ := h1 t
      exact ⟨k₁ + 1, k₂, .readA hx ha hq₁ ha₁, hb₁⟩
    · obtain ⟨hale, k₁, k₂, k₃, ha₁, ha₂, ha₃⟩ := h2 t₁ t₂ hlt
      exact ⟨hale, k₁ + 1, k₂, k₃, .readA hx ha hq₁ ha₁, ha₂, ha₃⟩
  | @readB k₀ q₀ q₁ q' x₀ y₀ x' y' hy hxa hb hq₁ rest ih =>
    obtain ⟨st, ax, h1, h2⟩ := ih
    have hyle : y' ≤ y₀ - 1 := rest.le_x_le_y.2
    have hdiff : y₀ - y' = (y₀ - 1 - y') + 1 := by omega
    let st' : Fin (y₀ - y') → Q := fun t =>
      if hz : t.1 = 0 then q₀ else st ⟨t.1 - 1, by omega⟩
    let ax' : Fin (y₀ - y') → ℕ := fun t =>
      if hz : t.1 = 0 then x₀ else ax ⟨t.1 - 1, by omega⟩
    refine ⟨st', ax', fun t => ?_, fun t₁ t₂ hlt => ?_⟩
    · by_cases hz : t.1 = 0
      · simp only [st', ax', hz, ↓reduceDIte, Nat.sub_zero]
        exact ⟨0, k₀ + 1, .refl _ _ _, .readB hy hxa hb hq₁ rest⟩
      · simp only [st', ax', hz, ↓reduceDIte]
        obtain ⟨k₁, k₂, ha₁, hb₁⟩ := h1 ⟨t.1 - 1, by omega⟩
        have heq : y₀ - 1 - (t.1 - 1) = y₀ - t.1 := by omega
        rw [heq] at ha₁ hb₁
        exact ⟨k₁ + 1, k₂, .readB hy hxa hb hq₁ ha₁, hb₁⟩
    · by_cases hz1 : t₁.1 = 0
      · have hz2 : t₂.1 ≠ 0 := by omega
        simp only [st', ax', hz1, hz2, ↓reduceDIte, Nat.sub_zero]
        obtain ⟨k₁, k₂, ha₁, hb₁⟩ := h1 ⟨t₂.1 - 1, by omega⟩
        have heq : y₀ - 1 - (t₂.1 - 1) = y₀ - t₂.1 := by omega
        rw [heq] at ha₁ hb₁
        exact ⟨ha₁.le_x_le_y.1, 0, k₁ + 1, k₂, .refl _ _ _, .readB hy hxa hb hq₁ ha₁, hb₁⟩
      · have hz2 : t₂.1 ≠ 0 := by omega
        simp only [st', ax', hz1, hz2, ↓reduceDIte]
        obtain ⟨hale, k₁, k₂, k₃, ha₁, ha₂, ha₃⟩ :=
          h2 ⟨t₁.1 - 1, by omega⟩ ⟨t₂.1 - 1, by omega⟩ (by dsimp; omega)
        have heq1 : y₀ - 1 - (t₁.1 - 1) = y₀ - t₁.1 := by omega
        have heq2 : y₀ - 1 - (t₂.1 - 1) = y₀ - t₂.1 := by omega
        rw [heq1] at ha₁ ha₂
        rw [heq2] at ha₂ ha₃
        exact ⟨hale, k₁ + 1, k₂, k₃, .readB hy hxa hb hq₁ ha₁, ha₂, ha₃⟩

/-- Lemma `LemLveec` (`main.tex:626-628`): `L_{∨,c} ∉ L(DFAwtl)`. -/
theorem not_isDFAwtlLang_langLveec : ¬ IsDFAwtlLang langLveec := by
  intro hlang_in
  rw [isDFAwtlLang_iff] at hlang_in
  obtain ⟨Q, hFinQ, A, hdet, hlang⟩ := hlang_in
  obtain ⟨q₀, hstart⟩ := hdet.start_singleton
  let m := Fintype.card Q
  let n := 2 * m + 1
  have hmem_anbnc : List.replicate n Alpha3.a ++ List.replicate n .b ++ [.c] ∈ A.language := by
    rw [hlang, mem_langLveec_iff]
    left
    have hne_ab : (Alpha3.a == Alpha3.b) = false := rfl
    have hne_ba : (Alpha3.b == Alpha3.a) = false := rfl
    have hne_ac : (Alpha3.a == Alpha3.c) = false := rfl
    have hne_bc : (Alpha3.b == Alpha3.c) = false := rfl
    simp [List.count_append, List.count_replicate, hne_ab, hne_ba, hne_ac, hne_bc]
  rw [NFAwtl.mem_language_iff, hstart] at hmem_anbnc
  obtain ⟨q_init, hq_init, hsteps_anbnc⟩ := hmem_anbnc
  have hqi : q_init = q₀ := hq_init
  rw [hqi] at hsteps_anbnc
  have hmem_ab : ∀ x y : ℕ,
      (List.replicate x Alpha3.a ++ List.replicate y .b ∈ A.language) ↔ 2 * x = y := by
    intro x y
    rw [hlang, mem_langLveec_iff]
    have hne_ab : (Alpha3.a == Alpha3.b) = false := rfl
    have hne_ba : (Alpha3.b == Alpha3.a) = false := rfl
    have hne_ac : (Alpha3.a == Alpha3.c) = false := rfl
    have hne_bc : (Alpha3.b == Alpha3.c) = false := rfl
    simp [List.count_append, List.count_replicate, hne_ab, hne_ba, hne_ac, hne_bc]
  have hmem_abc : ∀ x y : ℕ,
      (List.replicate x Alpha3.a ++ List.replicate y .b ++ [.c] ∈ A.language) ↔ x = y := by
    intro x y
    rw [hlang, mem_langLveec_iff]
    have hne_ab : (Alpha3.a == Alpha3.b) = false := rfl
    have hne_ba : (Alpha3.b == Alpha3.a) = false := rfl
    have hne_ac : (Alpha3.a == Alpha3.c) = false := rfl
    have hne_bc : (Alpha3.b == Alpha3.c) = false := rfl
    simp [List.count_append, List.count_replicate, hne_ab, hne_ba, hne_ac, hne_bc]
  rcases split_accept_ab_c hsteps_anbnc with
    ⟨k, qr, xr, yr, hrun, hacc, hxa, hyb⟩ |
    ⟨k, qj, q', xj, yj, hrun, hxa, hyb, hnc, hstepc, htail⟩
  · -- Accepting with `c` still on the tape implies `a^n b^n ∈ L(A)`, contradicting `2n = n`
    have hsteps_ab :
        A.Steps (.running q₀ (List.replicate n .a ++ List.replicate n .b)) .accept := by
      have h1 := hrun.toSteps []
      simp only [List.append_nil] at h1
      have h2 : A.Step (.running qr (List.replicate xr .a ++ List.replicate yr .b)) .accept := by
        refine .accept (fun d hd => ?_) hacc
        rcases List.mem_append.mp hd with hda | hdb
        · have hx : 0 < xr := by cases xr with | zero => simp at hda | succ _ => omega
          rw [List.eq_of_mem_replicate hda]; exact hxa hx
        · have hy : 0 < yr := by cases yr with | zero => simp at hdb | succ _ => omega
          rw [List.eq_of_mem_replicate hdb]; exact hyb hy
      exact h1.tail h2
    have hbad : List.replicate n Alpha3.a ++ List.replicate n .b ∈ A.language := by
      rw [NFAwtl.mem_language_iff, hstart]; exact ⟨q₀, rfl, hsteps_ab⟩
    have h2n := (hmem_ab n n).mp hbad
    omega
  · by_cases hb_tau : Alpha3.b ∈ A.tau qj
    · -- Cases (1) & (2): `b ∈ τ(q_j)` -> `q_j ∈ F` via `a^n b^{2n}`, then accepts `a^n b^{3n}`
      have h2n_mem : List.replicate n Alpha3.a ++ List.replicate (2 * n) .b ∈ A.language :=
        (hmem_ab n (2 * n)).mpr rfl
      rw [NFAwtl.mem_language_iff, hstart] at h2n_mem
      obtain ⟨q_init2, hq_init2, hsteps_2n⟩ := h2n_mem
      have hqi2 : q_init2 = q₀ := hq_init2
      rw [hqi2] at hsteps_2n
      have hreach_2n : A.Steps (.running q₀ (List.replicate n .a ++ List.replicate (2 * n) .b))
          (.running qj (List.replicate xj .a ++ List.replicate (yj + n) .b)) := by
        have h1 := (hrun.add_y n).toSteps []
        simp only [List.append_nil] at h1
        have h2 : n + n = 2 * n := by omega
        rwa [h2] at h1
      have hacc_2n : A.Steps (.running qj (List.replicate xj .a ++ List.replicate (yj + n) .b))
          .accept :=
        (A.steps_accept_iff_of_steps hdet hreach_2n).mp hsteps_2n
      have hall_tau : ∀ (z : ℕ) (d : Alpha3),
          d ∈ List.replicate xj Alpha3.a ++ List.replicate z .b → d ∈ A.tau qj := by
        intro z d hd
        rcases List.mem_append.mp hd with hda | hdb
        · have hx : 0 < xj := by cases xj with | zero => simp at hda | succ _ => omega
          rw [List.eq_of_mem_replicate hda]; exact hxa hx
        · rw [List.eq_of_mem_replicate hdb]; exact hb_tau
      have hqj_acc : qj ∈ A.accept := by
        by_contra hnot
        have hrej : A.Step (.running qj (List.replicate xj .a ++ List.replicate (yj + n) .b))
            .reject := .rejectEnd (hall_tau (yj + n)) hnot
        exact A.not_steps_reject_accept
          ((A.steps_accept_iff_of_step hdet hrej).mp hacc_2n)
      have hreach_3n : A.Steps (.running q₀ (List.replicate n .a ++ List.replicate (3 * n) .b))
          (.running qj (List.replicate xj .a ++ List.replicate (yj + 2 * n) .b)) := by
        have h1 := (hrun.add_y (2 * n)).toSteps []
        simp only [List.append_nil] at h1
        have h2 : n + 2 * n = 3 * n := by omega
        rwa [h2] at h1
      have h3n_mem : List.replicate n Alpha3.a ++ List.replicate (3 * n) .b ∈ A.language := by
        rw [NFAwtl.mem_language_iff, hstart]
        exact ⟨q₀, rfl, hreach_3n.tail (.accept (hall_tau (yj + 2 * n)) hqj_acc)⟩
      have h3n_eq := (hmem_ab n (3 * n)).mp h3n_mem
      omega
    · -- Case (3): `b ∉ τ(q_j)` -> `y_j = 0`, so all `n = 2m + 1` `b`'s were read
      have hyj0 : yj = 0 := by
        by_contra hne
        exact hb_tau (hyb (Nat.pos_of_ne_zero hne))
      subst hyj0
      obtain ⟨st, ax, hsplit1, hsplit2⟩ := hrun.split_two_b
      have hcard_lt : Fintype.card Q < Fintype.card (Fin (m + 1)) := by
        simp [m]
      by_cases hmid : 0 < ax ⟨m, by omega⟩
      · -- Subcase 3A: the first `m + 1` `b`-deletions all have `a`-count ≥ 1
        let f : Fin (m + 1) → Q := fun r => st ⟨r.1, by omega⟩
        obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
        have hlt_or : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂
        · exact this r₂ r₁ hne.symm hfeq.symm hlt_or.symm (hlt_or.resolve_left hlt)
        let t₁ : Fin (n - 0) := ⟨r₁.1, by omega⟩
        let t₂ : Fin (n - 0) := ⟨r₂.1, by omega⟩
        have hst_eq : st t₁ = st t₂ := hfeq
        obtain ⟨hale, k₁, k₂, k₃, hr1, hr2, hr3⟩ := hsplit2 t₁ t₂ hlt
        -- `ax t₂ ≥ ax m ≥ 1`
        have hax2_pos : 0 < ax t₂ := by
          by_cases heq : r₂.1 = m
          · have : t₂ = ⟨m, by omega⟩ := Fin.ext heq
            rwa [this]
          · have hltm : t₂.1 < m := by change r₂.1 < m; omega
            have hle := (hsplit2 t₂ ⟨m, by omega⟩ hltm).1
            omega
        have hax1_pos : 0 < ax t₁ := by omega
        let k_loop := ax t₁ - ax t₂
        let d_loop := t₂.1 - t₁.1
        have hd_pos : 0 < d_loop := by change 0 < r₂.1 - r₁.1; omega
        -- Pump the loop once on `a^n b^n c` to force `k_loop = d_loop`
        have hpump_abc :
            List.replicate (n + k_loop) Alpha3.a ++ List.replicate (n + d_loop) .b ++ [.c] ∈
              A.language := by
          rw [NFAwtl.mem_language_iff, hstart]
          refine ⟨q₀, rfl, ?_⟩
          have hp1 := ((hr1.add_x_of_pos hax1_pos k_loop).add_y d_loop).toSteps [.c]
          have hp2 := ((hr2.add_x_of_pos hax2_pos k_loop).add_y d_loop).toSteps [.c]
          have hp2_orig := hr2.toSteps [.c]
          have hax_eq : ax t₂ + k_loop = ax t₁ := by omega
          have hy_eq : n - t₂.1 + d_loop = n - t₁.1 := by omega
          rw [hax_eq, hy_eq, ← hst_eq] at hp2
          have hp3 := hr3.toSteps [.c]
          have hstep_c : A.Step (.running qj (List.replicate xj .a ++ List.replicate 0 .b ++ [.c]))
              (.running q' (List.replicate xj .a ++ List.replicate 0 .b)) := by
            have hu : ∀ d ∈ List.replicate xj Alpha3.a, d ∈ A.tau qj := by
              intro d hd
              have hx : 0 < xj := by cases xj with | zero => simp at hd | succ _ => omega
              rw [List.eq_of_mem_replicate hd]; exact hxa hx
            simpa using NFAwtl.Step.read (A := A) (q := qj) (q' := q')
              (u := List.replicate xj .a) (a := .c) (v := [])
              (by simp) hu hnc hstepc
          exact ((hp1.trans hp2).trans hp2_orig).trans
            (hp3.trans (Relation.ReflTransGen.head hstep_c htail))
        have hkd : k_loop = d_loop := by
          have := (hmem_abc (n + k_loop) (n + d_loop)).mp hpump_abc
          omega
        -- On `a^{n + d_loop} b^{2(n + d_loop)} ∈ L(A)`, `A` reaches `(q_j, a^{x_j} b^{n + d_loop})`
        have h2nd_mem :
            List.replicate (n + d_loop) Alpha3.a ++ List.replicate (2 * (n + d_loop)) .b ∈
              A.language := (hmem_ab _ _).mpr rfl
        rw [NFAwtl.mem_language_iff, hstart] at h2nd_mem
        obtain ⟨q_init3, hq_init3, hsteps_2nd⟩ := h2nd_mem
        have hqi3 : q_init3 = q₀ := hq_init3
        rw [hqi3] at hsteps_2nd
        have hreach_2nd :
            A.Steps
              (.running q₀ (List.replicate (n + d_loop) .a ++ List.replicate (2 * (n + d_loop)) .b))
              (.running qj (List.replicate xj .a ++ List.replicate (n + d_loop) .b)) := by
          have hp1 := ((hr1.add_x_of_pos hax1_pos d_loop).add_y (n + 2 * d_loop)).toSteps []
          have hp2 := ((hr2.add_x_of_pos hax2_pos d_loop).add_y (n + 2 * d_loop)).toSteps []
          have hp2_orig := (hr2.add_y (n + d_loop)).toSteps []
          have hp3 := (hr3.add_y (n + d_loop)).toSteps []
          simp only [List.append_nil] at hp1 hp2 hp2_orig hp3
          have hax_eq : ax t₂ + d_loop = ax t₁ := by omega
          have hy_eq : n - t₂.1 + (n + 2 * d_loop) = n - t₁.1 + (n + d_loop) := by omega
          have h2eq : n + (n + 2 * d_loop) = 2 * (n + d_loop) := by omega
          have h0eq : 0 + (n + d_loop) = n + d_loop := by omega
          rw [h2eq] at hp1
          rw [hax_eq, hy_eq, ← hst_eq] at hp2
          rw [h0eq] at hp3
          exact ((hp1.trans hp2).trans hp2_orig).trans hp3
        have hacc_mid :
            A.Steps (.running qj (List.replicate xj .a ++ List.replicate (n + d_loop) .b))
              .accept :=
          (A.steps_accept_iff_of_steps hdet hreach_2nd).mp hsteps_2nd
        -- Now `a^n b^{2n + d_loop}` reaches the exact same configuration `(q_j, a^{x_j} b^{n +
        -- d_loop})`
        have hreach_bad :
            A.Steps (.running q₀ (List.replicate n .a ++ List.replicate (2 * n + d_loop) .b))
              (.running qj (List.replicate xj .a ++ List.replicate (n + d_loop) .b)) := by
          have h1 := (hrun.add_y (n + d_loop)).toSteps []
          simp only [List.append_nil] at h1
          have heq1 : n + (n + d_loop) = 2 * n + d_loop := by omega
          have heq2 : 0 + (n + d_loop) = n + d_loop := by omega
          rwa [heq1, heq2] at h1
        have hbad_mem :
            List.replicate n Alpha3.a ++ List.replicate (2 * n + d_loop) .b ∈ A.language := by
          rw [NFAwtl.mem_language_iff, hstart]
          exact ⟨q₀, rfl, hreach_bad.trans hacc_mid⟩
        have hbad_eq := (hmem_ab n (2 * n + d_loop)).mp hbad_mem
        omega
      · -- Subcase 3B: `ax m = 0`, so the last `m + 1` `b`-deletions all occur with `a`-count = 0
        have haxm0 : ax ⟨m, by omega⟩ = 0 := Nat.eq_zero_of_not_pos hmid
        let f : Fin (m + 1) → Q := fun r => st ⟨m + r.1, by omega⟩
        obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
        have hlt_or : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂
        · exact this r₂ r₁ hne.symm hfeq.symm hlt_or.symm (hlt_or.resolve_left hlt)
        let t₁ : Fin (n - 0) := ⟨m + r₁.1, by omega⟩
        let t₂ : Fin (n - 0) := ⟨m + r₂.1, by omega⟩
        have hst_eq : st t₁ = st t₂ := hfeq
        have hax1_0 : ax t₁ = 0 := by
          by_cases hr10 : r₁.1 = 0
          · have : t₁ = ⟨m, by omega⟩ := Fin.ext (by change m + r₁.1 = m; omega)
            rw [this, haxm0]
          · have hle := (hsplit2 ⟨m, by omega⟩ t₁ (by change m < m + r₁.1; omega)).1
            omega
        obtain ⟨hale, k₁, k₂, k₃, hr1, hr2, hr3⟩ :=
          hsplit2 t₁ t₂ (by change m + r₁.1 < m + r₂.1; omega)
        have hax2_0 : ax t₂ = 0 := by omega
        let d_loop := t₂.1 - t₁.1
        have hd_pos : 0 < d_loop := by change 0 < (m + r₂.1) - (m + r₁.1); omega
        -- Pump the pure-`b` loop once on `a^n b^n c` -> `a^n b^{n + d_loop} c ∈ L(A)`!
        have hpump_abc :
            List.replicate n Alpha3.a ++ List.replicate (n + d_loop) .b ++ [.c] ∈ A.language := by
          rw [NFAwtl.mem_language_iff, hstart]
          refine ⟨q₀, rfl, ?_⟩
          have hp1 := (hr1.add_y d_loop).toSteps [.c]
          have hp2 := (hr2.add_y d_loop).toSteps [.c]
          have hp2_orig := hr2.toSteps [.c]
          have hy_eq : n - t₂.1 + d_loop = n - t₁.1 := by omega
          have hax_eq : ax t₂ = ax t₁ := by omega
          rw [hy_eq, hax_eq, ← hst_eq] at hp2
          have hp3 := hr3.toSteps [.c]
          have hstep_c : A.Step (.running qj (List.replicate xj .a ++ List.replicate 0 .b ++ [.c]))
              (.running q' (List.replicate xj .a ++ List.replicate 0 .b)) := by
            have hu : ∀ d ∈ List.replicate xj Alpha3.a, d ∈ A.tau qj := by
              intro d hd
              have hx : 0 < xj := by cases xj with | zero => simp at hd | succ _ => omega
              rw [List.eq_of_mem_replicate hd]; exact hxa hx
            simpa using NFAwtl.Step.read (A := A) (q := qj) (q' := q')
              (u := List.replicate xj .a) (a := .c) (v := [])
              (by simp) hu hnc hstepc
          exact ((hp1.trans hp2).trans hp2_orig).trans
            (hp3.trans (Relation.ReflTransGen.head hstep_c htail))
        have hbad := (hmem_abc n (n + d_loop)).mp hpump_abc
        omega

/-- Proper inclusion `L(DFAwtl) ⊂ L(RDFAwtl)` (`main.tex:623-624`). -/
theorem isDFAwtlLang_ssubset_isRDFAwtlLang.{u} :
    (∀ {α : Type u} {L : Language α}, IsDFAwtlLang L → IsRDFAwtlLang L) ∧
    ∃ L : Language Alpha3, IsRDFAwtlLang L ∧ ¬ IsDFAwtlLang L :=
  ⟨fun h => isDFAwtlLang_subset_isRDFAwtlLang h,
    langLveec, isRDFAwtlLang_langLveec, not_isDFAwtlLang_langLveec⟩

end LemLveec

/-! ### General `NFAwtl` lower bound for `aⁿ bⁿ`-like languages -/

section NFAwtlLowerBound

variable {Q : Type*}

/-- A sequence of `k` leading `a`-reading transitions of an `NFAwtl` over `Alpha2`. -/
private inductive ARun2 (A : NFAwtl Alpha2 Q) : ℕ → Q → Q → Prop where
  | refl (q : Q) : ARun2 A 0 q q
  | step {k : ℕ} {q q₁ q' : Q}
      (ha : Alpha2.a ∉ A.tau q) (hq₁ : q₁ ∈ A.step q .a)
      (rest : ARun2 A k q₁ q') :
      ARun2 A (k + 1) q q'

private theorem ARun2.toSteps {A : NFAwtl Alpha2 Q} {k : ℕ} {q q' : Q}
    (h : ARun2 A k q q') (u : List Alpha2) :
    A.Steps (.running q (List.replicate k .a ++ u)) (.running q' u) := by
  induction h with
  | refl => exact .refl
  | @step k₀ q₀ q₁ _ ha hq₁ _ ih =>
    have hs : A.Step (.running q₀ (List.replicate (k₀ + 1) .a ++ u))
        (.running q₁ (List.replicate k₀ .a ++ u)) := by
      simpa [List.replicate_succ] using
        NFAwtl.Step.read (A := A) (q := q₀) (q' := q₁) (u := []) (a := .a)
          (v := List.replicate k₀ .a ++ u) rfl (fun _ h => nomatch h) ha hq₁
    exact Relation.ReflTransGen.head hs ih

private theorem ARun2.trans {A : NFAwtl Alpha2 Q} {k₁ k₂ : ℕ} {q q₁ q₂ : Q}
    (h1 : ARun2 A k₁ q q₁) (h2 : ARun2 A k₂ q₁ q₂) : ARun2 A (k₁ + k₂) q q₂ := by
  induction h1 with
  | refl => simpa using h2
  | step ha hq₁ _ ih => simpa [Nat.add_assoc, Nat.add_comm 1] using ARun2.step ha hq₁ (ih h2)

/-- If an `ARun2` has length `k > Fintype.card Q`, it can be strictly shortened. -/
private theorem ARun2.shorten [Fintype Q] {A : NFAwtl Alpha2 Q} {k : ℕ} {q q' : Q}
    (h : ARun2 A k q q') (hk : Fintype.card Q < k) :
    ∃ k' < k, ARun2 A k' q q' := by
  have hstates : ∀ {j : ℕ} {p p' : Q}, ARun2 A j p p' →
      ∃ st : Fin (j + 1) → Q,
        st ⟨0, Nat.zero_lt_succ _⟩ = p ∧ st ⟨j, Nat.lt_succ_self _⟩ = p' ∧
        ∀ i₁ i₂ : Fin (j + 1), i₁.1 ≤ i₂.1 → ARun2 A (i₂.1 - i₁.1) (st i₁) (st i₂) := by
    intro j p p' hr
    induction hr with
    | refl q₀ =>
      refine ⟨fun _ => q₀, rfl, rfl, fun i₁ i₂ _ => ?_⟩
      have h0 : i₂.1 - i₁.1 = 0 := by omega
      rw [h0]; exact .refl q₀
    | @step j₀ q₀ q₁ p' ha hq₁ rest ih =>
      obtain ⟨st, h0, hend, hseg⟩ := ih
      let st' : Fin (j₀ + 2) → Q := fun i =>
        if hz : i.1 = 0 then q₀ else st ⟨i.1 - 1, by omega⟩
      refine ⟨st', by simp [st'], by simp [st', hend], fun i₁ i₂ hle => ?_⟩
      by_cases hz1 : i₁.1 = 0
      · by_cases hz2 : i₂.1 = 0
        · simp only [st', hz1, hz2, ↓reduceDIte, Nat.sub_zero]; exact .refl q₀
        · simp only [st', hz1, hz2, ↓reduceDIte, Nat.sub_zero]
          have hs := hseg ⟨0, Nat.zero_lt_succ _⟩ ⟨i₂.1 - 1, by omega⟩ (Nat.zero_le _)
          simp only [h0, Nat.sub_zero] at hs
          have hstep := ARun2.step ha hq₁ hs
          have heq : (i₂.1 - 1) + 1 = i₂.1 := by omega
          exact Eq.mp (congrArg (fun n => ARun2 A n q₀ _) heq) hstep
      · have hz2 : i₂.1 ≠ 0 := by omega
        simp only [st', hz1, hz2, ↓reduceDIte]
        have hs := hseg ⟨i₁.1 - 1, by omega⟩ ⟨i₂.1 - 1, by omega⟩ (by dsimp; omega)
        have heq : (i₂.1 - 1) - (i₁.1 - 1) = i₂.1 - i₁.1 := by omega
        rwa [heq] at hs
  obtain ⟨st, h0, hend, hseg⟩ := hstates h
  have hlt : Fintype.card Q < Fintype.card (Fin (k + 1)) := by simp; omega
  obtain ⟨i₁, i₂, hne, hst_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt st hlt
  have hord : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  wlog hlt' : i₁.1 < i₂.1 generalizing i₁ i₂
  · exact this i₂ i₁ hne.symm hst_eq.symm hord.symm (hord.resolve_left hlt')
  have hpre := hseg ⟨0, Nat.zero_lt_succ _⟩ i₁ (Nat.zero_le _)
  have hsuf := hseg i₂ ⟨k, Nat.lt_succ_self _⟩ (by dsimp; omega)
  rw [h0, Nat.sub_zero] at hpre
  rw [hend, ← hst_eq] at hsuf
  exact ⟨i₁.1 + (k - i₂.1), by omega, hpre.trans hsuf⟩

/-- Decompose an accepting run of `A` on `a^x ++ b^n` (`n ≥ 1`) up to the first `b`-deletion (or
premature acceptance). -/
private theorem split_anbn_nfawtl {A : NFAwtl Alpha2 Q} {q : Q} {x n : ℕ} (hn : 0 < n)
    (h : A.Steps (.running q (List.replicate x .a ++ List.replicate n .b)) .accept) :
    (∃ k qr, k ≤ x ∧ ARun2 A k q qr ∧ qr ∈ A.accept ∧
      (0 < x - k → Alpha2.a ∈ A.tau qr) ∧ Alpha2.b ∈ A.tau qr) ∨
    (∃ k qk q', k ≤ x ∧ ARun2 A k q qk ∧
      (0 < x - k → Alpha2.a ∈ A.tau qk) ∧ Alpha2.b ∉ A.tau qk ∧ q' ∈ A.step qk .b ∧
      A.Steps (.running q' (List.replicate (x - k) .a ++ List.replicate (n - 1) .b)) .accept) := by
  induction x generalizing q with
  | zero =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp only [List.replicate_zero, List.nil_append] at h
    cases h using Relation.ReflTransGen.head_induction_on with
    | head hstep hrest =>
      cases hstep with
      | @read _ q' _ u v ch hw hu hch hq' =>
        have hch_b : ch = .b := by
          have hmem : ch ∈ List.replicate (n' + 1) Alpha2.b := by rw [hw]; simp
          exact List.eq_of_mem_replicate hmem
        subst hch_b
        have hu0 : u = [] := by
          cases u with
          | nil => rfl
          | cons d _ =>
            have hdm : d ∈ List.replicate (n' + 1) Alpha2.b := by rw [hw]; simp
            rw [List.eq_of_mem_replicate hdm] at hu
            exact absurd (hu .b List.mem_cons_self) hch
        subst hu0
        simp only [List.nil_append, List.replicate_succ, List.cons.injEq] at hw
        have hv : v = List.replicate n' .b := hw.2.symm
        subst hv
        right
        exact ⟨0, q, q', le_refl 0, .refl q, by omega, hch, hq', by simpa using hrest⟩
      | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
      | accept hw hf =>
        left
        refine ⟨0, q, le_refl 0, .refl q, hf, by omega, ?_⟩
        exact hw .b (by simp [List.replicate_succ])
      | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept
  | succ x' ih =>
    cases h using Relation.ReflTransGen.head_induction_on with
    | head hstep hrest =>
      cases hstep with
      | @read _ q₁ _ u v ch hw hu hch hq₁ =>
        by_cases ha : Alpha2.a ∈ A.tau q
        · by_cases hb : Alpha2.b ∈ A.tau q
          · have hall : ∀ d ∈ List.replicate (x' + 1) Alpha2.a ++ List.replicate n .b,
                d ∈ A.tau q := by
              intro d hd; cases d <;> assumption
            rw [hw] at hall
            exact absurd (hall ch (by simp)) hch
          · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
            have hsp := split_translucent_unique (τ := A.tau q)
              (show List.replicate (x' + 1) Alpha2.a ++ Alpha2.b :: List.replicate n' .b =
                  u ++ ch :: v by simpa [List.replicate_succ] using hw)
              (fun d hd => by rw [List.eq_of_mem_replicate hd]; exact ha) hb hu hch
            obtain ⟨rfl, rfl, rfl⟩ := hsp
            right
            exact ⟨0, q, q₁, Nat.zero_le _, .refl q, fun _ => ha, hb, hq₁, by simpa using hrest⟩
        · have hsp := split_translucent_unique (τ := A.tau q)
            (show [] ++ Alpha2.a :: (List.replicate x' .a ++ List.replicate n .b) = u ++ ch :: v by
              simpa [List.replicate_succ] using hw)
            (fun _ h => nomatch h) ha hu hch
          obtain ⟨rfl, rfl, rfl⟩ := hsp
          simp only [List.nil_append] at hrest
          rcases ih hrest with
            ⟨k, qr, hk, hrun, hacc, hxa, hbt⟩ |
            ⟨k, qk, q', hk, hrun, hxa, hnb, hst, htail⟩
          · left
            have hsub : x' + 1 - (k + 1) = x' - k := by omega
            exact ⟨k + 1, qr, by omega, .step ha hq₁ hrun, hacc, by rwa [hsub], hbt⟩
          · right
            have hsub : x' + 1 - (k + 1) = x' - k := by omega
            exact ⟨k + 1, qk, q', by omega, .step ha hq₁ hrun, by rwa [hsub], hnb, hst,
              by rwa [hsub]⟩
      | rejectLetter _ _ _ _ => exact absurd hrest A.not_steps_reject_accept
      | accept hw hf =>
        left
        refine ⟨0, q, Nat.zero_le _, .refl q, hf, fun _ => ?_, ?_⟩
        · exact hw .a (by simp [List.replicate_succ])
        · exact hw .b (by simp [List.mem_replicate, Nat.ne_of_gt hn])
      | rejectEnd _ _ => exact absurd hrest A.not_steps_reject_accept

/-- General `NFAwtl` lower bound: any language containing every `aⁿ bⁿ`, maintaining
`|w|_a = |w|_b`, and excluding every `a^{n-x} b a^x b^{n-1}` (`1 ≤ x ≤ n`) is not accepted by
any `NFAwtl`. -/
theorem not_isNFAwtlLang_of_anbn {L : Language Alpha2}
    (hanbn : ∀ n, List.replicate n .a ++ List.replicate n .b ∈ L)
    (hcnt : ∀ w ∈ L, w.count .a = w.count .b)
    (hmis : ∀ n x, 1 ≤ x → x ≤ n →
      List.replicate (n - x) .a ++ .b :: List.replicate x .a ++ List.replicate (n - 1) .b ∉ L) :
    ¬ IsNFAwtlLang L := by
  intro hlang_in
  rw [isNFAwtlLang_iff] at hlang_in
  obtain ⟨Q, hFinQ, A, hlang⟩ := hlang_in
  let n := Fintype.card Q + 1
  have hmem : List.replicate n Alpha2.a ++ List.replicate n .b ∈ A.language := by
    rw [hlang]; exact hanbn n
  rw [NFAwtl.mem_language_iff] at hmem
  obtain ⟨q₀, hq₀, hsteps⟩ := hmem
  have hne_ab : (Alpha2.a == Alpha2.b) = false := rfl
  have hne_ba : (Alpha2.b == Alpha2.a) = false := rfl
  rcases split_anbn_nfawtl (Nat.succ_pos _) hsteps with
    ⟨k, qr, hk, hrun, hacc, hxa, hbt⟩ |
    ⟨k, qk, q', hk, hrun, hxa, hnb, hstepb, htail⟩
  · -- Accepts without reading a `b` -> also accepts `a^n b^{n+1}`!
    have h1 := hrun.toSteps (List.replicate (n - k) .a ++ List.replicate (n + 1) .b)
    have hsplit_a : List.replicate k Alpha2.a ++ List.replicate (n - k) .a =
        List.replicate n .a := by
      rw [← List.replicate_add]; congr 1; omega
    rw [← List.append_assoc, hsplit_a] at h1
    have h2 : A.Step (.running qr (List.replicate (n - k) .a ++ List.replicate (n + 1) .b))
        .accept := by
      refine .accept (fun d hd => ?_) hacc
      rcases List.mem_append.mp hd with hda | hdb
      · have hx : 0 < n - k := by
          cases hnk : n - k with
          | zero => rw [hnk] at hda; simp at hda
          | succ _ => omega
        rw [List.eq_of_mem_replicate hda]; exact hxa hx
      · rw [List.eq_of_mem_replicate hdb]; exact hbt
    have hbad : List.replicate n Alpha2.a ++ List.replicate (n + 1) .b ∈ L := by
      rw [← hlang, NFAwtl.mem_language_iff]
      exact ⟨q₀, hq₀, h1.tail h2⟩
    have hc := hcnt _ hbad
    simp [List.count_append, List.count_replicate, hne_ab, hne_ba] at hc
  · by_cases hkn : k = n
    · -- `k = n = |Q| + 1 > |Q|`: shorten the `ARun2` to accept `a^{k'} b^n` with `k' < n`!
      subst hkn
      obtain ⟨k', hk'lt, hrun'⟩ := hrun.shorten (Nat.lt_succ_self _)
      have h1 := hrun'.toSteps (List.replicate n .b)
      have h2 : A.Step (.running qk (List.replicate n .b))
          (.running q' (List.replicate (n - 1) .b)) := by
        have hw : List.replicate n Alpha2.b = [] ++ .b :: List.replicate (n - 1) .b := by
          dsimp only [n]; rw [List.replicate_succ]; simp
        simpa using NFAwtl.Step.read hw (fun _ h => nomatch h) hnb hstepb
      have hbad : List.replicate k' Alpha2.a ++ List.replicate n .b ∈ L := by
        rw [← hlang, NFAwtl.mem_language_iff]
        refine ⟨q₀, hq₀, h1.trans (Relation.ReflTransGen.head h2 ?_)⟩
        simpa [n] using htail
      have hc := hcnt _ hbad
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, hne_ab, hne_ba,
        ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hc
      omega
    · -- `k < n`, so `x := n - k` satisfies `1 ≤ x ≤ n` and `n - x = k`
      let x := n - k
      have hx1 : 1 ≤ x := by omega
      have hxn : x ≤ n := by omega
      have hnx : n - x = k := by omega
      have h1 := hrun.toSteps (.b :: List.replicate x .a ++ List.replicate (n - 1) .b)
      have h2 : A.Step (.running qk (.b :: List.replicate x .a ++ List.replicate (n - 1) .b))
          (.running q' (List.replicate x .a ++ List.replicate (n - 1) .b)) := by
        simpa using NFAwtl.Step.read (A := A) (q := qk) (q' := q') (u := []) (a := .b)
          (v := List.replicate x .a ++ List.replicate (n - 1) .b) rfl
          (fun _ h => nomatch h) hnb hstepb
      have hbad : List.replicate (n - x) Alpha2.a ++ .b :: List.replicate x .a ++
          List.replicate (n - 1) .b ∈ L := by
        rw [← hlang, NFAwtl.mem_language_iff, hnx]
        refine ⟨q₀, hq₀, ?_⟩
        simpa [List.append_assoc] using h1.trans (Relation.ReflTransGen.head h2 htail)
      exact hmis n x hx1 hxn hbad

/-- `L_2 = {aⁿ bⁿ | n ≥ 0}` is not accepted by any `NFAwtl` (`main.tex:893`). -/
theorem not_isNFAwtlLang_langAnBn : ¬ IsNFAwtlLang langAnBn := by
  refine not_isNFAwtlLang_of_anbn (fun n => (mem_langAnBn_iff _).mpr ⟨n, rfl⟩) ?_ ?_
  · intro w hw
    rw [mem_langAnBn_iff] at hw
    obtain ⟨n, rfl⟩ := hw
    have hne1 : (Alpha2.a == Alpha2.b) = false := rfl
    have hne2 : (Alpha2.b == Alpha2.a) = false := rfl
    simp [List.count_append, List.count_replicate, hne1, hne2]
  · intro n x hx1 hxn hw
    rw [mem_langAnBn_iff] at hw
    obtain ⟨m, hm⟩ := hw
    -- `a^{n-x} ++ b :: a^x ++ b^{n-1}` has a `b` at index `n-x` and an `a` at index `n-x+1`
    have hidx_b :
        (List.replicate m Alpha2.a ++ List.replicate m Alpha2.b)[n - x]? = some Alpha2.b := by
      rw [← hm, List.append_assoc]
      simp
    have hidx_a :
        (List.replicate m Alpha2.a ++ List.replicate m Alpha2.b)[n - x + 1]? = some Alpha2.a := by
      obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      rw [← hm, List.append_assoc, List.replicate_succ]
      have hrw : List.replicate (n - x'.succ) Alpha2.a ++
          (Alpha2.b :: Alpha2.a :: List.replicate x' Alpha2.a ++ List.replicate (n - 1) Alpha2.b) =
          (List.replicate (n - x'.succ) Alpha2.a ++ [Alpha2.b]) ++
          Alpha2.a :: (List.replicate x' Alpha2.a ++ List.replicate (n - 1) Alpha2.b) := by
        simp [List.append_assoc]
      have hlen : (List.replicate (n - x'.succ) Alpha2.a ++ [Alpha2.b]).length =
          n - x'.succ + 1 := by simp
      rw [hrw, ← hlen]
      simp
    have hle : m ≤ n - x := by
      by_contra hlt
      have hlt' : n - x < m := Nat.lt_of_not_ge hlt
      rw [List.getElem?_append_left (by simp [hlt']),
        List.getElem?_replicate_of_lt hlt'] at hidx_b
      cases hidx_b
    rw [List.getElem?_append_right (by simp; omega)] at hidx_a
    have hma : Alpha2.a ∈ List.replicate m Alpha2.b := List.mem_of_getElem? hidx_a
    simp at hma

/-- `langRowSep` is not accepted by any `NFAwtl` (separates `ROWJFA` from `NFAwtl`). -/
theorem not_isNFAwtlLang_langRowSep : ¬ IsNFAwtlLang langRowSep :=
  not_isNFAwtlLang_of_anbn anbn_mem_langRowSep (fun _ hw => count_eq_of_mem_langRowSep hw)
    (fun _ _ hx1 _ => misplaced_notMem_langRowSep hx1)

end NFAwtlLowerBound

/-! ### General `NROWJFA` lower bound via cyclic shift -/

section NROWJFALowerBound

variable {α Q : Type*}

/-- A sequence of `k` leading `a`-reads (with `x = []`) of an `NROWJFA`. -/
private inductive RowARun (J : NROWJFA α Q) (a : α) : ℕ → Q → Q → Prop where
  | refl (q : Q) : RowARun J a 0 q q
  | step {k : ℕ} {q q₁ q' : Q} (hq₁ : q₁ ∈ J.step q a) (rest : RowARun J a k q₁ q') :
      RowARun J a (k + 1) q q'

private theorem RowARun.toSteps {J : NROWJFA α Q} {a : α} {k : ℕ} {q q' : Q}
    (h : RowARun J a k q q') (u : List α) :
    J.Steps (q, List.replicate k a ++ u) (q', u) := by
  induction h with
  | refl => exact .refl
  | @step k₀ q₀ q₁ _ hq₁ _ ih =>
    have hs : J.Step (q₀, List.replicate (k₀ + 1) a ++ u) (q₁, List.replicate k₀ a ++ u) := by
      simpa [List.replicate_succ] using
        NROWJFA.Step.jump (J := J) (q := q₀) (q' := q₁) (x := []) (a := a)
          (y := List.replicate k₀ a ++ u) rfl (fun _ h => nomatch h) hq₁
    exact Relation.ReflTransGen.head hs ih

private theorem RowARun.trans {J : NROWJFA α Q} {a : α} {k₁ k₂ : ℕ} {q q₁ q₂ : Q}
    (h1 : RowARun J a k₁ q q₁) (h2 : RowARun J a k₂ q₁ q₂) : RowARun J a (k₁ + k₂) q q₂ := by
  induction h1 with
  | refl => simpa using h2
  | step hq₁ _ ih => simpa [Nat.add_assoc, Nat.add_comm 1] using RowARun.step hq₁ (ih h2)

private theorem RowARun.shorten [Fintype Q] {J : NROWJFA α Q} {a : α} {k : ℕ} {q q' : Q}
    (h : RowARun J a k q q') (hk : Fintype.card Q < k) :
    ∃ k' < k, RowARun J a k' q q' := by
  have hstates : ∀ {j : ℕ} {p p' : Q}, RowARun J a j p p' →
      ∃ st : Fin (j + 1) → Q,
        st ⟨0, Nat.zero_lt_succ _⟩ = p ∧ st ⟨j, Nat.lt_succ_self _⟩ = p' ∧
        ∀ i₁ i₂ : Fin (j + 1), i₁.1 ≤ i₂.1 → RowARun J a (i₂.1 - i₁.1) (st i₁) (st i₂) := by
    intro j p p' hr
    induction hr with
    | refl q₀ =>
      refine ⟨fun _ => q₀, rfl, rfl, fun i₁ i₂ _ => ?_⟩
      have h0 : i₂.1 - i₁.1 = 0 := by omega
      rw [h0]; exact .refl q₀
    | @step j₀ q₀ q₁ p' hq₁ rest ih =>
      obtain ⟨st, h0, hend, hseg⟩ := ih
      let st' : Fin (j₀ + 2) → Q := fun i =>
        if hz : i.1 = 0 then q₀ else st ⟨i.1 - 1, by omega⟩
      refine ⟨st', by simp [st'], by simp [st', hend], fun i₁ i₂ hle => ?_⟩
      by_cases hz1 : i₁.1 = 0
      · by_cases hz2 : i₂.1 = 0
        · simp only [st', hz1, hz2, ↓reduceDIte, Nat.sub_zero]; exact .refl q₀
        · simp only [st', hz1, hz2, ↓reduceDIte, Nat.sub_zero]
          have hs := hseg ⟨0, Nat.zero_lt_succ _⟩ ⟨i₂.1 - 1, by omega⟩ (Nat.zero_le _)
          simp only [h0, Nat.sub_zero] at hs
          have hstep := RowARun.step hq₁ hs
          have heq : (i₂.1 - 1) + 1 = i₂.1 := by omega
          exact Eq.mp (congrArg (fun n => RowARun J a n q₀ _) heq) hstep
      · have hz2 : i₂.1 ≠ 0 := by omega
        simp only [st', hz1, hz2, ↓reduceDIte]
        have hs := hseg ⟨i₁.1 - 1, by omega⟩ ⟨i₂.1 - 1, by omega⟩ (by dsimp; omega)
        have heq : (i₂.1 - 1) - (i₁.1 - 1) = i₂.1 - i₁.1 := by omega
        rwa [heq] at hs
  obtain ⟨st, h0, hend, hseg⟩ := hstates h
  have hlt : Fintype.card Q < Fintype.card (Fin (k + 1)) := by simp; omega
  obtain ⟨i₁, i₂, hne, hst_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt st hlt
  have hord : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  wlog hlt' : i₁.1 < i₂.1 generalizing i₁ i₂
  · exact this i₂ i₁ hne.symm hst_eq.symm hord.symm (hord.resolve_left hlt')
  have hpre := hseg ⟨0, Nat.zero_lt_succ _⟩ i₁ (Nat.zero_le _)
  have hsuf := hseg i₂ ⟨k, Nat.lt_succ_self _⟩ (by dsimp; omega)
  rw [h0, Nat.sub_zero] at hpre
  rw [hend, ← hst_eq] at hsuf
  exact ⟨i₁.1 + (k - i₂.1), by omega, hpre.trans hsuf⟩

/-- Decompose an accepting run of an `NROWJFA` on `a^r ++ u` (where `a ∉ u`) up to either reading
all `r` leading `a`'s or hitting the first state where `a` is not readable. -/
private theorem split_rowjfa_prefix {J : NROWJFA α Q} {a : α} {q qf : Q} {r : ℕ} {u : List α}
    (h : J.Steps (q, List.replicate r a ++ u) (qf, [])) :
    (∃ qk, RowARun J a r q qk ∧ J.Steps (qk, u) (qf, [])) ∨
    (∃ k qk q' x y d, k < r ∧ RowARun J a k q qk ∧ a ∉ J.readable qk ∧
      List.replicate (r - k) a ++ u = x ++ d :: y ∧
      (∀ c ∈ x, c ∉ J.readable qk) ∧ q' ∈ J.step qk d ∧
      J.Steps (q', y ++ x) (qf, [])) := by
  induction r generalizing q with
  | zero =>
    left; exact ⟨q, .refl q, by simpa using h⟩
  | succ r' ih =>
    rcases Relation.ReflTransGen.cases_head h with heq | ⟨c₂, hstep, hrest⟩
    · have hlen := congrArg (fun p : Q × List α => p.2.length) heq
      simp at hlen
    · cases hstep with
      | @jump _ q₁ _ x y d hw hx hq₁ =>
        by_cases ha : a ∈ J.readable q
        · have hx0 : x = [] := by
            cases x with
            | nil => rfl
            | cons c _ =>
              have hca : c = a := by
                have h1 := congrArg List.head? hw
                simp [List.replicate_succ] at h1
                exact h1.symm
              exact absurd ha (hca ▸ hx c List.mem_cons_self)
          subst hx0
          simp only [List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          simp only [List.append_nil] at hrest
          rcases ih hrest with
            ⟨qk, hrun, htail⟩ | ⟨k, qk, q', x', y', d', hlt, hrun, hna, hw', hx', hst', htail⟩
          · left; exact ⟨qk, .step hq₁ hrun, htail⟩
          · right
            have hsub : r' + 1 - (k + 1) = r' - k := by omega
            exact ⟨k + 1, qk, q', x', y', d', by omega, .step hq₁ hrun, hna, by rwa [hsub],
              hx', hst', htail⟩
        · right
          exact ⟨0, q, q₁, x, y, d, Nat.succ_pos _, .refl q, ha, by simpa using hw, hx, hq₁, hrest⟩

/-- General `NROWJFA` lower bound via cyclic shift: if `aᵐ ++ u m ∈ L`, dropping any `1 ≤ j ≤ m`
leading `a`'s leaves `L`, and shifting one `a` to the right end `a^{m-1} ++ u m ++ [a]` leaves `L`
for `m ≥ 2`, then `L ∉ L(NROWJFA)`. -/
theorem not_isNROWJFALang_of_shift {α : Type*} (a : α) (u : ℕ → List α)
    (L : Language α)
    (hmem : ∀ m, List.replicate m a ++ u m ∈ L)
    (hdrop : ∀ m j, 1 ≤ j → j ≤ m → List.replicate (m - j) a ++ u m ∉ L)
    (hshift : ∀ m, 2 ≤ m → List.replicate (m - 1) a ++ u m ++ [a] ∉ L) :
    ¬ IsNROWJFALang L := by
  intro hlang_in
  rw [isNROWJFALang_iff] at hlang_in
  obtain ⟨Q, hFinQ, J, hlang⟩ := hlang_in
  let m := Fintype.card Q + 2
  have hm2 : 2 ≤ m := by omega
  have hmem_m : List.replicate m a ++ u m ∈ J.language := by rw [hlang]; exact hmem m
  rw [NROWJFA.mem_language_iff] at hmem_m
  obtain ⟨q₀, hq₀, qf, hqf, hsteps⟩ := hmem_m
  rcases split_rowjfa_prefix hsteps with
    ⟨qk, hrun, htail⟩ |
    ⟨k, qk, q', x, y, d, hkm, hrun, hna, hw, hx, hqd, htail⟩
  · -- Read all `m > |Q|` leading `a`'s -> shorten via pigeonhole
    obtain ⟨k', hk'lt, hrun'⟩ := hrun.shorten (by omega : Fintype.card Q < m)
    have hbad : List.replicate k' a ++ u m ∈ L := by
      rw [← hlang, NROWJFA.mem_language_iff]
      exact ⟨q₀, hq₀, qf, hqf, (hrun'.toSteps (u m)).trans htail⟩
    have hsub : m - (m - k') = k' := by omega
    rw [← hsub] at hbad
    exact hdrop m (m - k') (by omega) (by omega) hbad
  · by_cases hk_big : Fintype.card Q < k
    · -- Even `k` leading `a`'s exceed `|Q|` -> shorten!
      obtain ⟨k', hk'lt, hrun'⟩ := hrun.shorten hk_big
      have hbad : List.replicate (k' + (m - k)) a ++ u m ∈ L := by
        rw [← hlang, NROWJFA.mem_language_iff]
        refine ⟨q₀, hq₀, qf, hqf, ?_⟩
        rw [List.replicate_add, List.append_assoc]
        exact (hrun'.toSteps _).trans
          (Relation.ReflTransGen.head (.jump hw hx hqd) htail)
      have hsub : m - (k - k') = k' + (m - k) := by omega
      rw [← hsub] at hbad
      exact hdrop m (k - k') (by omega) (by omega) hbad
    · -- `k ≤ |Q|`, so `r := m - k ≥ 2`!
      let r := m - k
      have hr2 : 2 ≤ r := by omega
      have hd_ne_a : d ≠ a := fun hda =>
        hna ((J.mem_readable_iff qk a).mpr ⟨q', hda ▸ hqd⟩)
      -- Since `a^r ++ u m = x ++ d :: y` and `d ≠ a`, `x` must start with `a^r`: `x = a^r ++ u₁`
      have hrx : r ≤ x.length := by
        by_contra hlt
        have hlt' : x.length < r := Nat.lt_of_not_ge hlt
        have hidx : (List.replicate r a ++ u m)[x.length]? = some d := by rw [hw]; simp
        rw [List.getElem?_append_left (by simp [hlt']),
          List.getElem?_replicate_of_lt hlt'] at hidx
        exact hd_ne_a (Option.some.inj hidx).symm
      have hx_take : x.take r = List.replicate r a := by
        have h1 := congrArg (List.take r) hw
        have hle_r : r ≤ (List.replicate (m - k) a).length := by simp [r]
        rw [List.take_append_of_le_length hle_r, List.take_append_of_le_length hrx] at h1
        simpa [r] using h1.symm
      let u₁ := x.drop r
      have hx_eq : x = List.replicate r a ++ u₁ := by
        calc x = x.take r ++ x.drop r := (List.take_append_drop r x).symm
          _ = List.replicate r a ++ u₁ := by rw [hx_take]
      have hum_eq : u m = u₁ ++ d :: y := by
        rw [hx_eq, List.append_assoc] at hw
        exact List.append_cancel_left hw
      have hu1_unreadable : ∀ c ∈ u₁, c ∉ J.readable qk := by
        intro c hc; apply hx; rw [hx_eq]; exact List.mem_append_right _ hc
      -- Now run `J` on `a^{m-1} ++ u m ++ [a]`!
      have h1 := hrun.toSteps (List.replicate (r - 1) a ++ u m ++ [a])
      have hsplit_a : List.replicate k a ++ (List.replicate (r - 1) a ++ u m ++ [a]) =
          List.replicate (m - 1) a ++ u m ++ [a] := by
        have hsum : k + (r - 1) = m - 1 := by omega
        rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add, hsum]
      rw [hsplit_a] at h1
      have h2 : J.Step (qk, List.replicate (r - 1) a ++ u m ++ [a]) (q', y ++ x) := by
        have hw' : List.replicate (r - 1) a ++ u m ++ [a] =
            (List.replicate (r - 1) a ++ u₁) ++ d :: (y ++ [a]) := by
          rw [hum_eq]; simp [List.append_assoc]
        have hx' : ∀ c ∈ List.replicate (r - 1) a ++ u₁, c ∉ J.readable qk := by
          intro c hc
          rcases List.mem_append.mp hc with hca | hcu
          · rw [List.eq_of_mem_replicate hca]; exact hna
          · exact hu1_unreadable c hcu
        have hshift_eq : (y ++ [a]) ++ (List.replicate (r - 1) a ++ u₁) = y ++ x := by
          have hr_eq : a :: List.replicate (r - 1) a = List.replicate r a := by
            obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
            rw [hr', Nat.succ_sub_one, List.replicate_succ]
          rw [hx_eq, List.append_assoc, List.singleton_append, ← List.cons_append, hr_eq]
        rw [← hshift_eq]
        exact .jump hw' hx' hqd
      have hbad : List.replicate (m - 1) a ++ u m ++ [a] ∈ L := by
        rw [← hlang, NROWJFA.mem_language_iff]
        exact ⟨q₀, hq₀, qf, hqf, h1.trans (Relation.ReflTransGen.head h2 htail)⟩
      exact hshift m hm2 hbad

/-- `L_2 = {aⁿ bⁿ | n ≥ 0}` is not accepted by any `NROWJFA`. -/
theorem not_isNROWJFALang_langAnBn : ¬ IsNROWJFALang langAnBn := by
  refine not_isNROWJFALang_of_shift Alpha2.a (fun m => List.replicate m .b) langAnBn
    (fun m => (mem_langAnBn_iff _).mpr ⟨m, rfl⟩) ?_ ?_
  · intro m j hj1 hjm hw
    rw [mem_langAnBn_iff] at hw
    obtain ⟨k, hk⟩ := hw
    have hne1 : (Alpha2.a == Alpha2.b) = false := rfl
    have hne2 : (Alpha2.b == Alpha2.a) = false := rfl
    have ha := congrArg (List.count Alpha2.a) hk
    have hb := congrArg (List.count Alpha2.b) hk
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, hne1, hne2,
      ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at ha hb
    omega
  · intro m hm2 hw
    rw [mem_langAnBn_iff] at hw
    obtain ⟨k, hk⟩ := hw
    -- The last letter is `a`, whereas `a^k b^k` with `k ≥ 1` ends in `b`
    have hkpos : 0 < k := by
      have hlen := congrArg List.length hk
      simp at hlen; omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
    have hlast := congrArg List.getLast? hk
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    rw [List.getLast?_append_of_ne_nil _ (by simp [List.replicate_succ])] at hlast
    simp [List.getLast?_replicate] at hlast

/-- `langDfaSep` is not accepted by any `NROWJFA` (separates `DFAwtl` from `NROWJFA`). -/
theorem not_isNROWJFALang_langDfaSep : ¬ IsNROWJFALang langDfaSep := by
  refine not_isNROWJFALang_of_shift Alpha3.a (fun m => .b :: List.replicate m .c) langDfaSep
    ambcm_mem_langDfaSep ?_ ?_
  · intro m j hj1 hjm hw
    have hcnt := (props_of_mem_langDfaSep hw).1
    have hne1 : (Alpha3.a == Alpha3.c) = false := rfl
    have hne2 : (Alpha3.c == Alpha3.a) = false := rfl
    have hne3 : (Alpha3.b == Alpha3.a) = false := rfl
    have hne4 : (Alpha3.b == Alpha3.c) = false := rfl
    simp only [List.count_append, List.count_cons, List.count_replicate, beq_self_eq_true,
      hne1, hne2, hne3, hne4, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hcnt
    omega
  · intro m _ hw
    exact (props_of_mem_langDfaSep hw).2 (List.replicate (m - 1) .a) (List.replicate m .c) []
      (by simp [List.append_assoc])

end NROWJFALowerBound

end Papers.arxiv_2409_06975

end

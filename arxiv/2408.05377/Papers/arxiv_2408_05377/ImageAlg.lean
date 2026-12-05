module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samanyu Ganesh, Lanxuan Xia, Bole Ying,
   "More results on stack-sorting for set partitions", arXiv:2408.05377 (v1),
   https://arxiv.org/abs/2408.05377v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05377.StackSort

import Mathlib.Data.List.TakeDrop

/-!
# Image Characterization Algorithm for $\phi_{\overline{aba}}$

This module implements, under standard Lean axioms, the polynomial-time ($O(n^3)$) decision
algorithm for membership in the image of $\phi_{\overline{aba}}$, together with explicit
sandwich-gap preimage reconstruction, exact soundness and completeness proofs, and a coupled
step-counted runner establishing an explicit cubic step-count bound
(`≤ n^3 + 8 * n^2 + 15 * n + 10`), corresponding to the first theorem of Section 3 of Ganesh,
Xia, and Ying (`arXiv:2408.05377v1`). The companion module `Papers.arxiv_2408_05377.ImageAlgAba`
formalizes the corresponding $O(n^3)$ image algorithm for $\phi_{aba}$.

## Main declarations

- `Papers.arxiv_2408_05377.insertSandwiches`: preimage reconstruction inserting sandwiched socks
  after strictly increasing gap indices in an $\overline{aba}$-avoiding sequence.
- `Papers.arxiv_2408_05377.mem_image_phiConsAba_iff`: exact split + sandwich-gap characterization
  of the image of $\phi_{\overline{aba}}$.
- `Papers.arxiv_2408_05377.isInImageConsAba`: $O(n^3)$ DP decision algorithm for membership in
  the image of $\phi_{\overline{aba}}$.
- `Papers.arxiv_2408_05377.isInImageConsAbaTimed`,
  `Papers.arxiv_2408_05377.isInImageConsAbaTimed_fst`,
  `Papers.arxiv_2408_05377.isInImageConsAbaSteps`, and
  `Papers.arxiv_2408_05377.isInImageConsAbaSteps_le`: coupled operational step-counted runner,
  functional equivalence with `isInImageConsAba`, and explicit cubic step-count bound
  (`≤ n^3 + 8 * n^2 + 15 * n + 10`).
- `Papers.arxiv_2408_05377.isInImageConsAba_iff_exists_preimage` and
  `Papers.arxiv_2408_05377.isInImageConsAba_iff_mem_imageFinset`: exact soundness and
  completeness of `isInImageConsAba` on general and standardized sock sequences.

## Source correspondence

Source file: `proofs1.tex`:

- `\label{cons_aba_image}` (`proofs1.tex:7-29`): `isInImageConsAba_iff_exists_preimage`,
  `isInImageConsAba_iff_mem_imageFinset`, `isInImageConsAbaTimed`, `isInImageConsAbaTimed_fst`,
  `isInImageConsAbaSteps`, `isInImageConsAbaSteps_le`.

## Formalization Notes

See `README.md#formalization-notes` for explicit counterexamples (formalized in
`Papers.arxiv_2408_05377.ImageAlgAba`) showing that the greedy heuristic sketched inside the
proof of `\label{cons_aba_image}` (`proofs1.tex:12-22`) produces both false negatives (at length
$4$) and false positives (at length $8$), whereas the theorem statement itself holds via the
verified $O(n^3)$ dynamic-programming algorithm formalized here.
-/

public section

namespace Papers.arxiv_2408_05377

open scoped List

/-! ### 1. Exact Sandwich-Gap Characterization and $O(n^3)$ Algorithm for $\phi_{\overline{aba}}$ -/

/-- Reconstruct a sock sequence `p` from a sandwich sequence `Q`, a reduced sequence `p'`, and a
list of gap positions `gs : List ℕ` (`gs.length = Q.length`) with `gs` strictly increasing and
`< p'.length - 1`, by inserting `Q[t]` immediately after `p'[gs[t]]`. -/
@[expose] def insertSandwichesAux {α : Type*} : List α → List ℕ → ℕ → List α → List α
  | [], _, _, p' => p'
  | _ :: _, [], _, p' => p'
  | _, _, _, [] => []
  | η :: ηs, g :: gs, offset, x :: xs =>
    if offset = g then
      x :: η :: insertSandwichesAux ηs gs (offset + 1) xs
    else
      x :: insertSandwichesAux (η :: ηs) (g :: gs) (offset + 1) xs

/-- Insert each `η_t` of `Q` into `p'` after index `gs[t]`
(for `0 ≤ g_1 < ... < g_k < p'.length - 1`). -/
@[expose] def insertSandwiches {α : Type*} (Q : List α) (gs : List ℕ) (p' : List α) : List α :=
  insertSandwichesAux Q gs 0 p'

/-- Predicate characterizing valid strictly-increasing gap assignments `gs`
(`gs.length = Q.length`) into `p'` so that `sandwichRun (insertSandwiches Q gs p') = (Q, p')`:
1. `gs` is strictly increasing and bounded by `g + 1 < p'.length`;
2. at every gap `g = gs[t]`, `p'[g] = p'[g + 1]` and `p'[g] ≠ Q[t]`;
3. if `g > 0` and `g - 1` was not used as `gs[t - 1]`, then `p'[g - 1] ≠ Q[t]`. -/
@[expose] def ValidSandwichGaps {α : Type*}
    (Q : List α) (gs : List ℕ) (p' : List α) : Prop :=
  ∃ hlen : gs.length = Q.length,
    gs.Pairwise (· < ·) ∧
    (∀ t (ht : t < Q.length),
      ∃ hlt : gs[t]'(hlen ▸ ht) + 1 < p'.length,
        p'[gs[t]'(hlen ▸ ht)]'(by omega) = p'[gs[t]'(hlen ▸ ht) + 1]'hlt ∧
        p'[gs[t]'(hlen ▸ ht)]'(by omega) ≠ Q[t]'ht ∧
        (∀ hg0 : 0 < gs[t]'(hlen ▸ ht),
          (∀ (ht0 : 0 < t), gs[t - 1]'(by omega) + 1 ≠ gs[t]'(hlen ▸ ht)) →
          p'[gs[t]'(hlen ▸ ht) - 1]'(by omega) ≠ Q[t]'ht))

private lemma insertSandwichesAux_nil_left {α : Type*} (gs : List ℕ) (off : ℕ) (p' : List α) :
    insertSandwichesAux [] gs off p' = p' := by
  cases gs <;> cases p' <;> rfl

private lemma insertSandwichesAux_perm {α : Type*} (Q : List α) (gs : List ℕ) (off : ℕ)
    (p' : List α) (hlen : gs.length = Q.length) (hstrict : gs.Pairwise (· < ·))
    (hge : ∀ g ∈ gs, off ≤ g) (hlt : ∀ g ∈ gs, g + 1 < off + p'.length) :
    insertSandwichesAux Q gs off p' ~ Q ++ p' := by
  have haux : ∀ n : ℕ, ∀ (Q : List α) (gs : List ℕ) (off : ℕ) (p' : List α),
      p'.length = n → gs.length = Q.length → gs.Pairwise (· < ·) →
      (∀ g ∈ gs, off ≤ g) → (∀ g ∈ gs, g + 1 < off + p'.length) →
      insertSandwichesAux Q gs off p' ~ Q ++ p' := by
    intro n
    induction n with
    | zero =>
      intro Q gs off p' hp hlen _ hge hlt
      cases p' with
      | nil =>
        cases gs with
        | nil =>
          cases Q with
          | nil => simp [insertSandwichesAux_nil_left]
          | cons => simp at hlen
        | cons g gs' =>
          have := hlt g List.mem_cons_self
          have := hge g List.mem_cons_self
          simp at *
          omega
      | cons => simp at hp
    | succ n ih =>
      intro Q gs off p' hp hlen hstrict hge hlt
      cases p' with
      | nil => simp at hp
      | cons x xs =>
        have hxs : xs.length = n := by simpa using hp
        cases Q with
        | nil =>
          cases gs with
          | nil => simp [insertSandwichesAux_nil_left]
          | cons => simp at hlen
        | cons η ηs =>
          cases gs with
          | nil => simp at hlen
          | cons g gs' =>
            have hlen' : gs'.length = ηs.length := by simpa using hlen
            have hstrict_pair := List.pairwise_cons.1 hstrict
            rw [insertSandwichesAux]
            by_cases hoff : off = g
            · subst hoff
              rw [ite_eq_left rfl]
              have hge' : ∀ g' ∈ gs', off + 1 ≤ g' := fun g' hg' ↦ hstrict_pair.1 g' hg'
              have hlt' : ∀ g' ∈ gs', g' + 1 < (off + 1) + xs.length := fun g' hg' ↦ by
                have := hlt g' (List.mem_cons_of_mem _ hg')
                simp only [List.length_cons] at this
                omega
              have hih := ih ηs gs' (off + 1) xs hxs hlen' hstrict_pair.2 hge' hlt'
              calc
                x :: η :: insertSandwichesAux ηs gs' (off + 1) xs
                    ~ x :: η :: (ηs ++ xs) := List.Perm.cons x (List.Perm.cons η hih)
                _ ~ η :: ηs ++ x :: xs := by
                    change x :: (η :: ηs ++ xs) ~ (η :: ηs) ++ (x :: xs)
                    exact List.perm_middle.symm
            · rw [ite_eq_right hoff]
              have hg_gt : off + 1 ≤ g := by
                have := hge g List.mem_cons_self
                omega
              have hge' : ∀ g' ∈ g :: gs', off + 1 ≤ g' := fun g' hg' ↦ by
                rcases List.mem_cons.1 hg' with rfl | hg''
                · exact hg_gt
                · exact le_trans hg_gt (Nat.le_of_lt (hstrict_pair.1 g' hg''))
              have hlt' : ∀ g' ∈ g :: gs', g' + 1 < (off + 1) + xs.length := fun g' hg' ↦ by
                have := hlt g' hg'
                simp only [List.length_cons] at this
                omega
              have hih := ih (η :: ηs) (g :: gs') (off + 1) xs hxs hlen hstrict hge' hlt'
              calc
                x :: insertSandwichesAux (η :: ηs) (g :: gs') (off + 1) xs
                    ~ x :: ((η :: ηs) ++ xs) := List.Perm.cons x hih
                _ ~ (η :: ηs) ++ (x :: xs) := List.perm_middle.symm
  exact haux p'.length Q gs off p' rfl hlen hstrict hge hlt

/-- Rewriting `insertSandwichesAux` when all gaps `gs` satisfy `off ≤ g` and we take the prefix
up to the first gap `g`: if `off ≤ g` and `g + 1 < off + p'.length`, then `insertSandwichesAux`
copies `p'.take (g - off + 1)` unchanged, emits `η`, and recurses on `p'.drop (g - off + 1)`. -/
private lemma insertSandwichesAux_cons_split {α : Type*}
    (η : α) (ηs : List α) (g : ℕ) (gs : List ℕ) (off : ℕ) (p' : List α)
    (hge : off ≤ g) (hlt : g - off + 1 < p'.length) :
    insertSandwichesAux (η :: ηs) (g :: gs) off p' =
      p'.take (g - off + 1) ++ η ::
        insertSandwichesAux ηs gs (g + 1) (p'.drop (g - off + 1)) := by
  have hlen : ∃ d, g - off = d := ⟨g - off, rfl⟩
  obtain ⟨d, hd⟩ := hlen
  induction d generalizing off p' with
  | zero =>
    have hgoff : off = g := by omega
    subst hgoff
    cases p' with
    | nil => simp at hlt
    | cons x xs =>
      simp [insertSandwichesAux]
  | succ d ih =>
    cases p' with
    | nil => simp at hlt
    | cons x xs =>
      have hne : off ≠ g := by omega
      have h1 : off + 1 ≤ g := by omega
      have h2 : g - (off + 1) = d := by omega
      have h3 : g - (off + 1) + 1 < xs.length := by
        simp only [List.length_cons] at hlt
        omega
      have ih' := ih (off + 1) xs h1 h3 h2
      rw [insertSandwichesAux, ite_eq_right hne, ih', h2]
      simp [show g - off + 1 = d + 1 + 1 by omega]

/-- Re-running `sandwichRun` on `insertSandwiches Q gs p'` recovers `(Q, p')` whenever `p'` avoids
consecutive `aba` and `(Q, gs, p')` satisfies `ValidSandwichGaps`. -/
private lemma sandwichRun_insertSandwiches {α : Type*} [DecidableEq α]
    (Q : List α) (gs : List ℕ) (p' : List α)
    (hp' : ¬ ContainsConsSockPattern p' patAba)
    (hv : ValidSandwichGaps Q gs p') :
    sandwichRun (insertSandwiches Q gs p') = (Q, p') := by
  have hgen : ∀ (k : ℕ) (Q : List α) (gs : List ℕ) (off : ℕ) (p' : List α),
      Q.length = k →
      ¬ ContainsConsSockPattern p' patAba →
      ∀ hlen : gs.length = Q.length,
      gs.Pairwise (· < ·) →
      (∀ g ∈ gs, off ≤ g) →
      (∀ t (ht : t < Q.length),
        ∃ hlt : gs[t]'(hlen ▸ ht) - off + 1 < p'.length,
          p'[gs[t]'(hlen ▸ ht) - off]'(by omega) =
            p'[gs[t]'(hlen ▸ ht) - off + 1]'hlt ∧
          p'[gs[t]'(hlen ▸ ht) - off]'(by omega) ≠ Q[t]'ht ∧
          (∀ hpos : 0 < gs[t]'(hlen ▸ ht) - off,
            (∀ ht0 : 0 < t, gs[t - 1]'(by omega) + 1 ≠ gs[t]'(hlen ▸ ht)) →
            p'[gs[t]'(hlen ▸ ht) - off - 1]'(by omega) ≠ Q[t]'ht)) →
      sandwichRun (insertSandwichesAux Q gs off p') = (Q, p') := by
    intro k
    induction k with
    | zero =>
      intro Q gs off p' hQ hp' hlen _ _ _
      cases Q with
      | nil =>
        rw [insertSandwichesAux_nil_left]
        have hnone : premierSandwichedIdx? p' = none := by
          rw [premierSandwichedIdx?_eq_none_iff]
          intro j hj
          exact hp' (exists_isSandwichedPos_iff.1 ⟨j, hj⟩)
        exact sandwichRun_none hnone
      | cons => simp at hQ
    | succ k ih =>
      intro Q gs off p' hQ hp' hlen hpair hge hvalid
      cases Q with
      | nil => simp at hQ
      | cons η ηs =>
        cases gs with
        | nil => simp at hlen
        | cons g gs' =>
          have hlen' : gs'.length = ηs.length := by simpa using hlen
          have hpair' := List.pairwise_cons.1 hpair
          have h0 := hvalid 0 (by simp)
          obtain ⟨hlt0, heq0, hne0, hprev0⟩ := h0
          simp only [List.getElem_cons_zero] at hlt0 heq0 hne0 hprev0
          have hgoff : off ≤ g := hge g List.mem_cons_self
          have hsplit : insertSandwichesAux (η :: ηs) (g :: gs') off p' =
              p'.take (g - off + 1) ++ η ::
                insertSandwichesAux ηs gs' (g + 1) (p'.drop (g - off + 1)) :=
            insertSandwichesAux_cons_split η ηs g gs' off p' hgoff hlt0
          set p := insertSandwichesAux (η :: ηs) (g :: gs') off p'
          set d := g - off
          have hp_eq : p = p'.take (d + 1) ++ η ::
              insertSandwichesAux ηs gs' (g + 1) (p'.drop (d + 1)) := hsplit
          have hp_head_rest : ∃ rest',
              insertSandwichesAux ηs gs' (g + 1) (p'.drop (d + 1)) =
                p'[d + 1]'hlt0 :: rest' := by
            have hdrop_eq : p'.drop (d + 1) = p'[d + 1]'hlt0 :: p'.drop (d + 2) :=
              List.drop_eq_getElem_cons hlt0
            cases ηs with
            | nil =>
              rw [insertSandwichesAux_nil_left, hdrop_eq]
              exact ⟨_, rfl⟩
            | cons η' ηs' =>
              cases gs' with
              | nil => simp at hlen'
              | cons g' gs'' =>
                have hgt : g + 1 ≤ g' := hpair'.1 g' List.mem_cons_self
                by_cases heqg : g + 1 = g'
                · rw [hdrop_eq, insertSandwichesAux, ite_eq_left heqg]
                  exact ⟨_, rfl⟩
                · rw [hdrop_eq, insertSandwichesAux, ite_eq_right heqg]
                  exact ⟨_, rfl⟩
          obtain ⟨rest', hrest'⟩ := hp_head_rest
          have hp_form : p = p'.take (d + 1) ++ η :: p'[d + 1]'hlt0 :: rest' := by
            rw [hp_eq, hrest']
          have hlen_take : (p'.take (d + 1)).length = d + 1 :=
            List.length_take_of_le (by omega)
          have hlen_p_eq : p.length = d + 3 + rest'.length := by
            rw [hp_form, List.length_append, hlen_take, List.length_cons, List.length_cons]
            omega
          have hp_get_le : ∀ i (hi : i < d + 1) (hip : i < p.length),
              p[i]'hip = p'[i]'(by omega) := by
            intro i hi hip
            have h1 : p[i]? = p'[i]? := by
              rw [hp_form, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]
            rwa [List.getElem?_eq_getElem hip, List.getElem?_eq_getElem (by omega),
              Option.some.injEq] at h1
          have hp_get_d1 : ∀ (hip : d + 1 < p.length), p[d + 1]'hip = η := by
            intro hip
            have h1 : p[d + 1]? = some η := by
              rw [hp_form, List.getElem?_append_right (by omega), hlen_take, Nat.sub_self]
              simp
            rwa [List.getElem?_eq_getElem hip, Option.some.injEq] at h1
          have hp_get_d2 : ∀ (hip : d + 2 < p.length), p[d + 2]'hip = p'[d + 1]'hlt0 := by
            intro hip
            have h1 : p[d + 2]? = some (p'[d + 1]'hlt0) := by
              rw [hp_form, List.getElem?_append_right (by omega), hlen_take,
                show d + 2 - (d + 1) = 1 by omega]
              simp
            rwa [List.getElem?_eq_getElem hip, Option.some.injEq] at h1
          have hsand_d : IsSandwichedPos p d := by
            have hlen_p : d + 2 < p.length := by omega
            refine ⟨hlen_p, ?_, ?_⟩
            · rw [hp_get_le d (by omega), hp_get_d2 hlen_p, heq0]
            · rw [hp_get_le d (by omega), hp_get_d1 (by omega)]
              exact hne0
          have hmin_d : ∀ i < d, ¬ IsSandwichedPos p i := by
            intro i hid ⟨hi_len, hi1, hi2⟩
            rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hid) with hi_lt | hi_eq
            · have hi0 := hp_get_le i (by omega) (by omega)
              have hi1' := hp_get_le (i + 1) (by omega) (by omega)
              have hi2' := hp_get_le (i + 2) (by omega) hi_len
              rw [hi0, hi2'] at hi1
              rw [hi0, hi1'] at hi2
              exact hp' (exists_isSandwichedPos_iff.1 ⟨i, by omega, hi1, hi2⟩)
            · have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hid
              have hprev_ne := hprev0 hd_pos (fun ht0 ↦ False.elim (Nat.not_lt_zero _ ht0))
              have hi0' : p[i]'(by omega) = p'[d - 1]'(by omega) := by
                have := hp_get_le i (by omega) (by omega)
                rw [this]; congr 1; omega
              have hi2' : p[i + 2]'hi_len = η := by
                have hidx : i + 2 = d + 1 := by omega
                have h_eq : p[i + 2]'hi_len = p[d + 1]'(by omega) := by congr 1
                rw [h_eq, hp_get_d1]
              rw [hi0', hi2'] at hi1
              exact hprev_ne hi1
          have hprem : premierSandwichedIdx? p = some d :=
            premierSandwichedIdx?_eq_some_iff.2 ⟨hsand_d, hmin_d⟩
          have hp_d1 : p[d + 1]'(by omega) = η := hp_get_d1 _
          have herase : p.eraseIdx (d + 1) =
              p'.take (d + 1) ++ insertSandwichesAux ηs gs' (g + 1) (p'.drop (d + 1)) := by
            rw [hp_eq, List.eraseIdx_append_of_length_le (by omega), hlen_take, Nat.sub_self,
              List.eraseIdx_zero]
            simp
          have hwalk : p'.take (d + 1) ++
              insertSandwichesAux ηs gs' (g + 1) (p'.drop (d + 1)) =
              insertSandwichesAux ηs gs' off p' := by
            have hstep_walk : ∀ (m : ℕ) (off' : ℕ) (xs : List α),
                off' + m = g + 1 → (∀ g' ∈ gs', g + 1 ≤ g') →
                xs.take m ++ insertSandwichesAux ηs gs' (off' + m) (xs.drop m) =
                  insertSandwichesAux ηs gs' off' xs := by
              intro m
              induction m with
              | zero =>
                intro off' xs _ _
                simp
              | succ m ih_m =>
                intro off' xs hm hgs'
                cases xs with
                | nil =>
                  simp only [List.take_nil, List.drop_nil, List.nil_append]
                  cases ηs <;> cases gs' <;> rfl
                | cons y ys =>
                  cases ηs with
                  | nil =>
                    simp [insertSandwichesAux_nil_left]
                  | cons η'' ηs'' =>
                    cases gs' with
                    | nil =>
                      simp [insertSandwichesAux]
                    | cons g'' gs'' =>
                      have hne : off' ≠ g'' := by
                        have := hgs' g'' List.mem_cons_self
                        omega
                      rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
                        insertSandwichesAux, ite_eq_right hne,
                        show off' + (m + 1) = (off' + 1) + m by omega]
                      congr 1
                      exact ih_m (off' + 1) ys (by omega) hgs'
            have h := hstep_walk (d + 1) off p' (by omega) (fun g' hg' ↦ hpair'.1 g' hg')
            simpa [show off + (d + 1) = g + 1 by omega] using h
          have hge_next : ∀ g' ∈ gs', off ≤ g' := fun g' hg' ↦
            le_trans hgoff (Nat.le_of_lt (hpair'.1 g' hg'))
          have hvalid_next : ∀ t (ht : t < ηs.length),
              ∃ hlt : gs'[t]'(hlen' ▸ ht) - off + 1 < p'.length,
                p'[gs'[t]'(hlen' ▸ ht) - off]'(by omega) =
                  p'[gs'[t]'(hlen' ▸ ht) - off + 1]'hlt ∧
                p'[gs'[t]'(hlen' ▸ ht) - off]'(by omega) ≠ ηs[t]'ht ∧
                (∀ hpos : 0 < gs'[t]'(hlen' ▸ ht) - off,
                  (∀ ht0 : 0 < t, gs'[t - 1]'(by omega) + 1 ≠ gs'[t]'(hlen' ▸ ht)) →
                  p'[gs'[t]'(hlen' ▸ ht) - off - 1]'(by omega) ≠ ηs[t]'ht) := by
            intro t ht
            obtain ⟨hlt_t, heq_t, hne_t, hprev_t⟩ := hvalid (t + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at hlt_t heq_t hne_t hprev_t
            refine ⟨hlt_t, heq_t, hne_t, fun hpos ht_prev ↦ ?_⟩
            by_cases ht0 : t = 0
            · subst ht0
              by_cases hadj : g + 1 = gs'[0]'(by omega)
              · have hp_d_eq : p'[gs'[0]'(by omega) - off - 1]'(by omega) = p'[d]'(by omega) := by
                  congr 1; omega
                have hp_d1_eq : p'[gs'[0]'(by omega) - off]'(by omega) = p'[d + 1]'hlt0 := by
                  congr 1; omega
                rw [hp_d_eq, heq0, ← hp_d1_eq]
                exact hne_t
              · refine hprev_t hpos fun _ ↦ ?_
                simpa [List.getElem_cons_zero] using hadj
            · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
              refine hprev_t hpos fun _ ↦ ?_
              have := ht_prev ht_pos
              have hidx_eq : (g :: gs')[(t + 1) - 1]'(by simp; omega) =
                  gs'[t - 1]'(by omega) := by
                have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
                simp only [hsub, List.getElem_cons_succ]
              rwa [hidx_eq]
          have hih := ih ηs gs' off p' (by simpa using hQ) hp' hlen' hpair'.2 hge_next hvalid_next
          rw [sandwichRun_some hprem, hp_d1, herase, hwalk, hih]
  obtain ⟨hlen, hpair, hvalid⟩ := hv
  refine hgen Q.length Q gs 0 p' rfl hp' hlen hpair (fun _ _ ↦ Nat.zero_le _) ?_
  intro t ht
  simpa [Nat.sub_zero] using hvalid t ht

/-- Strong invariant for the inverse direction: if `p` has no sandwiched index `< b`, then
`(sandwichRun p).2` agrees with `p` on the prefix of length `b + 1` and admits a `ValidSandwichGaps`
witness whose indices are all `≥ b`. -/
private lemma sandwichRun_exists_validGaps_ge {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (p : List α) (b : ℕ), p.length = n →
      (∀ i < b, ¬ IsSandwichedPos p i) →
      ∃ gs : List ℕ, ValidSandwichGaps (sandwichRun p).1 gs (sandwichRun p).2 ∧
        (∀ g ∈ gs, b ≤ g) ∧
        (sandwichRun p).2.take (b + 1) = p.take (b + 1) := by
  intro n
  refine Nat.strong_induction_on n fun n ih p b hp hb ↦ ?_
  cases h : premierSandwichedIdx? p with
  | none =>
    rw [sandwichRun_none h]
    refine ⟨[], ⟨rfl, List.Pairwise.nil, ?_⟩, fun _ hg ↦ False.elim (List.not_mem_nil hg), rfl⟩
    intro t ht
    simp at ht
  | some j =>
    have hj := (premierSandwichedIdx?_eq_some_iff.1 h).1
    have hmin := (premierSandwichedIdx?_eq_some_iff.1 h).2
    obtain ⟨hj_len, hj_eq, hj_ne⟩ := hj
    have hbj : b ≤ j := by
      by_contra hlt
      exact hb j (lt_of_not_ge hlt) ⟨hj_len, hj_eq, hj_ne⟩
    have hq_len : (p.eraseIdx (j + 1)).length = p.length - 1 :=
      List.length_eraseIdx_of_lt (by omega)
    have hlen_lt : (p.eraseIdx (j + 1)).length < n := by omega
    have hq_take : (p.eraseIdx (j + 1)).take (j + 1) = p.take (j + 1) := by
      rw [List.eraseIdx_eq_take_drop_succ, List.take_append_of_le_length (by
        rw [List.length_take_of_le (by omega)])]
      simp [List.take_take]
    have hqj_lt : j < (p.eraseIdx (j + 1)).length := by omega
    have hqj1_lt : j + 1 < (p.eraseIdx (j + 1)).length := by omega
    have hq_j : (p.eraseIdx (j + 1))[j]'hqj_lt = p[j]'(by omega) :=
      List.getElem_eraseIdx_of_lt (by omega) (by omega)
    have hq_j1 : (p.eraseIdx (j + 1))[j + 1]'hqj1_lt = p[j + 2]'hj_len :=
      List.getElem_eraseIdx_of_ge (by omega) (by omega)
    have hq_no_sand : ∀ i < j + 1, ¬ IsSandwichedPos (p.eraseIdx (j + 1)) i := by
      intro i hi ⟨hi_len, hi1, hi2⟩
      have hij_le : i ≤ j := Nat.lt_succ_iff.1 hi
      rcases Nat.lt_or_eq_of_le hij_le with hij | hij_eq
      · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hij) with hij' | hij_eq2
        · have hi0 : (p.eraseIdx (j + 1))[i]'(by omega) = p[i]'(by omega) :=
            List.getElem_eraseIdx_of_lt (by omega) (by omega)
          have hi1' : (p.eraseIdx (j + 1))[i + 1]'(by omega) = p[i + 1]'(by omega) :=
            List.getElem_eraseIdx_of_lt (by omega) (by omega)
          have hi2' : (p.eraseIdx (j + 1))[i + 2]'hi_len = p[i + 2]'(by omega) :=
            List.getElem_eraseIdx_of_lt (by omega) (by omega)
          rw [hi0, hi2'] at hi1
          rw [hi0, hi1'] at hi2
          exact hmin i hij ⟨by omega, hi1, hi2⟩
        · have hi0 : (p.eraseIdx (j + 1))[i]'(by omega) = p[i]'(by omega) :=
            List.getElem_eraseIdx_of_lt (by omega) (by omega)
          have hi1' : (p.eraseIdx (j + 1))[i + 1]'(by omega) = p[j]'(by omega) := by
            have h_eq : (p.eraseIdx (j + 1))[i + 1]'(by omega) =
                (p.eraseIdx (j + 1))[j]'hqj_lt := by
              congr 1
            rw [h_eq, hq_j]
          have hi2' : (p.eraseIdx (j + 1))[i + 2]'hi_len = p[j + 2]'hj_len := by
            have h_eq : (p.eraseIdx (j + 1))[i + 2]'hi_len =
                (p.eraseIdx (j + 1))[j + 1]'hqj1_lt := by
              congr 1; omega
            rw [h_eq, hq_j1]
          rw [hi2'] at hi1
          rw [hi1'] at hi2
          rw [← hj_eq] at hi1
          exact hi2 hi1
      · have hq_i0 : (p.eraseIdx (j + 1))[i]'(by omega) = (p.eraseIdx (j + 1))[j]'hqj_lt := by
          congr 1
        have hq_i1 : (p.eraseIdx (j + 1))[i + 1]'(by omega) =
            (p.eraseIdx (j + 1))[j + 1]'hqj1_lt := by
          congr 1; omega
        rw [hq_i0, hq_j] at hi2
        rw [hq_i1, hq_j1, hj_eq] at hi2
        exact hi2 rfl
    obtain ⟨gs', hv', hge', htake'⟩ :=
      ih (p.eraseIdx (j + 1)).length hlen_lt (p.eraseIdx (j + 1)) (j + 1) rfl hq_no_sand
    obtain ⟨hlen', hpair', hvalid'⟩ := hv'
    rw [sandwichRun_some h]
    set p' := (sandwichRun (p.eraseIdx (j + 1))).2
    have hp'_take : p'.take (j + 2) = (p.eraseIdx (j + 1)).take (j + 2) := htake'
    have hp'_len : j + 2 ≤ p'.length := by
      have hlen_t := congrArg List.length hp'_take
      simp only [List.length_take] at hlen_t
      omega
    have hp'_idx : ∀ i (hi : i < j + 2),
        p'[i]'(by omega) = (p.eraseIdx (j + 1))[i]'(by omega) := by
      intro i hi
      have h1 := congrArg (fun l ↦ l[i]?) hp'_take
      rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    have hp'_j : p'[j]'(by omega) = p[j]'(by omega) := by
      rw [hp'_idx j (by omega), hq_j]
    have hp'_j1 : p'[j + 1]'(by omega) = p[j]'(by omega) := by
      rw [hp'_idx (j + 1) (by omega), hq_j1, hj_eq]
    refine ⟨j :: gs', ?_, ?_, ?_⟩
    · refine ⟨by simp [hlen'], List.pairwise_cons.2 ⟨fun g' hg' ↦ hge' g' hg', hpair'⟩, ?_⟩
      intro t ht
      cases t with
      | zero =>
        simp only [List.getElem_cons_zero]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hp'_j, hp'_j1]
        · rw [hp'_j]; exact hj_ne
        · intro hj_pos _
          have hp'_jm1 : p'[j - 1]'(by omega) = p[j - 1]'(by omega) := by
            rw [hp'_idx (j - 1) (by omega)]
            exact List.getElem_eraseIdx_of_lt (by omega) (by omega)
          rw [hp'_jm1]
          intro hcontra
          refine hmin (j - 1) (by omega) ⟨by omega, ?_, ?_⟩
          · have h1 : p[j - 1 + 2]'(by omega) = p[j + 1]'(by omega) := by congr 1; omega
            rw [h1, hcontra]
          · have h1 : p[j - 1 + 1]'(by omega) = p[j]'(by omega) := by congr 1; omega
            rw [h1, hcontra]
            exact hj_ne.symm
      | succ t' =>
        simp only [List.getElem_cons_succ]
        obtain ⟨hlt_t, heq_t, hne_t, hprev_t⟩ := hvalid' t' (by simpa using ht)
        refine ⟨hlt_t, heq_t, hne_t, fun hpos ht_prev ↦ ?_⟩
        cases t' with
        | zero => exact hprev_t hpos (fun ht0 ↦ False.elim (Nat.not_lt_zero _ ht0))
        | succ t'' =>
          refine hprev_t hpos fun ht'' ↦ ?_
          have := ht_prev (Nat.succ_pos (t'' + 1))
          simpa [List.getElem_cons_succ] using this
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg'
      · exact hbj
      · exact le_trans hbj (Nat.le_of_lt (hge' g hg'))
    · have htake_b : p'.take (b + 1) = (p'.take (j + 2)).take (b + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have htake_p : (p.eraseIdx (j + 1)).take (b + 1) =
          ((p.eraseIdx (j + 1)).take (j + 1)).take (b + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htake_b, hp'_take, List.take_take, Nat.min_eq_left (by omega), htake_p, hq_take,
        List.take_take, Nat.min_eq_left (by omega)]

private lemma sandwichRun_exists_validGaps {α : Type*} [DecidableEq α] (p : List α) :
    ∃ gs : List ℕ, ValidSandwichGaps (sandwichRun p).1 gs (sandwichRun p).2 := by
  obtain ⟨gs, hv, _⟩ := sandwichRun_exists_validGaps_ge p.length p 0 rfl (fun i hi ↦ by omega)
  exact ⟨gs, hv⟩

/-- Exact characterization of the image of `phiConsAba`: `q` lies in the image of `phiConsAba` if
and only if `q = left ++ right` for some split where `right` avoids consecutive `aba` and
`left` admits a `ValidSandwichGaps left gs right.reverse`. -/
theorem mem_image_phiConsAba_iff {α : Type*} [DecidableEq α] (q : List α) :
    (∃ p : List α, phiConsAba p = q) ↔
      ∃ split ≤ q.length,
        ¬ ContainsConsSockPattern (q.drop split) patAba ∧
        ∃ gs : List ℕ, ValidSandwichGaps (q.take split) gs (q.drop split).reverse := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨(sandwichRun p).1.length, ?_, ?_, ?_⟩
    · rw [phiConsAba_eq_sandwich_append_reverse, List.length_append]
      exact Nat.le_add_right _ _
    · rw [phiConsAba_eq_sandwich_append_reverse, List.drop_left]
      intro hcons
      exact not_containsConsSockPattern_sandwichRun_snd p
        (containsConsSockPattern_reverse_iff.1 hcons)
    · rw [phiConsAba_eq_sandwich_append_reverse, List.take_left, List.drop_left,
        List.reverse_reverse]
      exact sandwichRun_exists_validGaps p
  · rintro ⟨split, _, hno, gs, hv⟩
    have hno_rev : ¬ ContainsConsSockPattern (q.drop split).reverse patAba := by
      intro h
      have hpat : patAba.reverse = patAba := rfl
      rw [← hpat] at h
      exact hno (containsConsSockPattern_reverse_iff.1 h)
    refine ⟨insertSandwiches (q.take split) gs (q.drop split).reverse, ?_⟩
    rw [phiConsAba_eq_sandwich_append_reverse,
      sandwichRun_insertSandwiches (q.take split) gs (q.drop split).reverse hno_rev hv,
      List.reverse_reverse, List.take_append_drop]

private def lengthTimed {α : Type*} : List α → ℕ × ℕ
  | [] => (0, 1)
  | _ :: xs => let r := lengthTimed xs; (r.1 + 1, r.2 + 1)

private lemma lengthTimed_spec {α : Type*} (l : List α) :
    lengthTimed l = (l.length, l.length + 1) := by
  induction l with | nil => rfl | cons _ _ ih => simp [lengthTimed, ih]

private def takeTimed {α : Type*} : ℕ → List α → List α × ℕ
  | 0, _ | _ + 1, [] => ([], 1)
  | n + 1, x :: xs => let r := takeTimed n xs; (x :: r.1, r.2 + 1)

private lemma takeTimed_spec {α : Type*} (n : ℕ) (l : List α) :
    (takeTimed n l).1 = l.take n ∧ (takeTimed n l).2 ≤ l.length + 1 := by
  induction n generalizing l with
  | zero => simp [takeTimed]
  | succ n ih =>
    cases l with
    | nil => simp [takeTimed]
    | cons _ xs =>
      have := (ih xs).2
      simp only [takeTimed, (ih xs).1, List.take_succ_cons, List.length_cons, true_and]; omega

private def dropTimed {α : Type*} : ℕ → List α → List α × ℕ
  | 0, l => (l, 1)
  | _ + 1, [] => ([], 1)
  | n + 1, _ :: xs => let r := dropTimed n xs; (r.1, r.2 + 1)

private lemma dropTimed_spec {α : Type*} (n : ℕ) (l : List α) :
    (dropTimed n l).1 = l.drop n ∧ (dropTimed n l).2 ≤ l.length + 1 := by
  induction n generalizing l with
  | zero => simp [dropTimed]
  | succ n ih =>
    cases l with
    | nil => simp [dropTimed]
    | cons _ xs =>
      have := (ih xs).2
      simp only [dropTimed, (ih xs).1, List.drop_succ_cons, List.length_cons, true_and]; omega

private def revAuxTimed {α : Type*} : List α → List α → List α × ℕ
  | [], acc => (acc, 1)
  | x :: xs, acc => let r := revAuxTimed xs (x :: acc); (r.1, r.2 + 1)

private lemma revAuxTimed_spec {α : Type*} (l acc : List α) :
    revAuxTimed l acc = (l.reverseAux acc, l.length + 1) := by
  induction l generalizing acc with | nil => rfl | cons _ _ ih => simp [revAuxTimed, ih]

private def reverseTimed {α : Type*} (l : List α) : List α × ℕ := revAuxTimed l []

private lemma reverseTimed_spec {α : Type*} (l : List α) :
    reverseTimed l = (l.reverse, l.length + 1) := by
  simp [reverseTimed, revAuxTimed_spec, List.reverseAux_eq]

private def toArrayAuxTimed {α : Type*} : List α → Array α → Array α × ℕ
  | [], arr => (arr, 1)
  | x :: xs, arr => let r := toArrayAuxTimed xs (arr.push x); (r.1, r.2 + 1)

private lemma toArrayAuxTimed_spec {α : Type*} (l : List α) (arr : Array α) :
    (toArrayAuxTimed l arr).1.toList = arr.toList ++ l ∧
      (toArrayAuxTimed l arr).2 = l.length + 1 := by
  induction l generalizing arr with
  | nil => simp [toArrayAuxTimed]
  | cons _ _ ih => simp [toArrayAuxTimed, (ih _).1, (ih _).2, Array.toList_push, List.append_assoc]

private def toArrayTimed {α : Type*} (l : List α) : Array α × ℕ := toArrayAuxTimed l #[]

private lemma toArrayTimed_spec {α : Type*} (l : List α) :
    toArrayTimed l = (l.toArray, l.length + 1) :=
  Prod.ext (Array.toList_inj.1 (by simp [toArrayTimed, (toArrayAuxTimed_spec l #[]).1]))
    (toArrayAuxTimed_spec l #[]).2

private def anyBoolTimed : List Bool → Bool × ℕ
  | [] => (false, 1)
  | b :: bs => if b then (true, 1) else let r := anyBoolTimed bs; (r.1, r.2 + 1)

private lemma anyBoolTimed_spec (bs : List Bool) :
    (anyBoolTimed bs).1 = bs.any id ∧ (anyBoolTimed bs).2 ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [anyBoolTimed]
  | cons b _ ih =>
    cases b <;> simp only [anyBoolTimed, ih.1, List.any_cons, id_eq, List.length_cons,
      ↓reduceIte, Bool.false_eq_true, Bool.false_or, Bool.true_or, true_and] <;> omega

/-- Fast $O(n)$ check whether `p` contains consecutive `aba` (scanning adjacent triples). -/
@[expose] def hasConsAbaFast {α : Type*} [DecidableEq α] : List α → Bool
  | a :: b :: c :: rest => (a == c && a != b) || hasConsAbaFast (b :: c :: rest)
  | _ => false

/-- Instrumented `hasConsAbaFast` returning `(hasAba, steps)` with `+ 1` step per triple check. -/
def hasConsAbaFastTimed {α : Type*} [DecidableEq α] : List α → Bool × ℕ
  | a :: b :: c :: rest =>
    if (a == c && a != b) then (true, 1)
    else let r := hasConsAbaFastTimed (b :: c :: rest); (r.1, r.2 + 1)
  | _ => (false, 1)

/-- Functional equivalence between `hasConsAbaFastTimed` and `hasConsAbaFast`. -/
theorem hasConsAbaFastTimed_fst {α : Type*} [DecidableEq α] (p : List α) :
    (hasConsAbaFastTimed p).1 = hasConsAbaFast p := by
  fun_induction hasConsAbaFastTimed p with
  | case1 a b c rest h => simp [hasConsAbaFast, h]
  | case2 a b c rest h r ih => simp [r, hasConsAbaFast, h, ih]
  | case3 p' hp' =>
    rcases p' with _ | ⟨_, _ | ⟨_, _ | ⟨c, rest⟩⟩⟩ <;>
      [rfl; rfl; rfl; exact False.elim (hp' _ _ c rest rfl)]

/-- Coupled operational step count of `hasConsAbaFastTimed p`. -/
def hasConsAbaFastSteps {α : Type*} [DecidableEq α] (p : List α) : ℕ := (hasConsAbaFastTimed p).2

/-- Unfolding lemma for `hasConsAbaFastSteps`. -/
theorem hasConsAbaFastSteps_def {α : Type*} [DecidableEq α] (p : List α) :
    hasConsAbaFastSteps p = (hasConsAbaFastTimed p).2 := by rfl

/-- Linear step bound for `hasConsAbaFastTimed`: at most `p.length + 1` steps. -/
theorem hasConsAbaFastSteps_le {α : Type*} [DecidableEq α] (p : List α) :
    hasConsAbaFastSteps p ≤ p.length + 1 := by
  rw [hasConsAbaFastSteps_def]
  fun_induction hasConsAbaFastTimed p with
  | case1 => simp
  | case2 _ _ _ _ _ r ih => simp only [r, List.length_cons] at ih ⊢; omega
  | case3 => simp

/-- Exact equivalence between `hasConsAbaFast` and consecutive `aba` pattern containment. -/
theorem hasConsAbaFast_eq_true_iff {α : Type*} [DecidableEq α] (p : List α) :
    hasConsAbaFast p = true ↔ ContainsConsSockPattern p patAba := by
  rw [← exists_isSandwichedPos_iff]
  fun_induction hasConsAbaFast p with
  | case1 a b c rest ih =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨hac, hab⟩ | ⟨j, hj, h1, h2⟩)
      · exact ⟨0, by simp, hac, hab⟩
      · refine ⟨j + 1, by simpa using hj, ?_, ?_⟩ <;> simpa using ‹_›
    · rintro ⟨_ | j', hj, h1, h2⟩
      · exact Or.inl (by simpa using And.intro h1 h2)
      · exact Or.inr ⟨j', by simpa using hj, by simpa using h1, by simpa using h2⟩
  | case2 p' hp' =>
    refine ⟨fun h ↦ by simp at h, fun ⟨_, hj, _⟩ ↦ ?_⟩
    rcases p' with _ | ⟨_, _ | ⟨_, _ | ⟨c, rest⟩⟩⟩ <;>
      [simp at hj; simp at hj; simp at hj; exact False.elim (hp' _ _ c rest rfl)]

/-- Initial DP vector of length `p'Arr.size - 1` for the first sandwiched sock `η₀`: position `g`
is `true` iff `p'[g] = p'[g+1] ≠ η₀` and (`g = 0` or `p'[g - 1] ≠ η₀`). -/
@[expose] def sandwichGapInit {α : Type*} [DecidableEq α] (p'Arr : Array α) (η₀ : α) : List Bool :=
  (List.range (p'Arr.size - 1)).map fun g ↦
    if h : g + 1 < p'Arr.size then
      decide (p'Arr[g]'(by omega) = p'Arr[g + 1]'h ∧ p'Arr[g]'(by omega) ≠ η₀ ∧
        (∀ hg0 : 0 < g, p'Arr[g - 1]'(by omega) ≠ η₀))
    else
      false

/-- Linear scan transitioning the DP reachability vector across one more sandwiched sock `η`.
At position `g`, `prev1` equals `reach[g - 1]` (or `false` when `g = 0`) and `anyPrev2` is the
disjunction of `reach[h]` for all `h + 1 < g`. -/
@[expose] def sandwichGapStepAux {α : Type*} [DecidableEq α] (p'Arr : Array α) (η : α) :
    ℕ → Bool → Bool → List Bool → List Bool
  | _, _, _, [] => []
  | g, anyPrev2, prev1, r :: rs =>
    let ok :=
      if h : g + 1 < p'Arr.size then
        decide (p'Arr[g]'(by omega) = p'Arr[g + 1]'h ∧ p'Arr[g]'(by omega) ≠ η ∧
          (prev1 = true ∨ (anyPrev2 = true ∧ ∀ hg0 : 0 < g, p'Arr[g - 1]'(by omega) ≠ η)))
      else
        false
    ok :: sandwichGapStepAux p'Arr η (g + 1) (anyPrev2 || prev1) r rs

/-- Fold `sandwichGapStepAux` over the remaining sandwiched socks `ηs`. -/
@[expose] def sandwichGapFold {α : Type*} [DecidableEq α] (p'Arr : Array α) :
    List α → List Bool → List Bool
  | [], reach => reach
  | η :: ηs, reach => sandwichGapFold p'Arr ηs (sandwichGapStepAux p'Arr η 0 false false reach)

/-- Check for a fixed split `(left, right)` whether there exists a `ValidSandwichGaps` assignment
for `left` into `p' := right.reverse`. Runs in `O(|left| * |right|)` array operations. -/
@[expose] def matchSandwichGaps {α : Type*} [DecidableEq α] (left p' : List α) : Bool :=
  match left with
  | [] => true
  | η₀ :: ηs =>
    let p'Arr := p'.toArray
    if p'Arr.size < 2 then
      false
    else
      (sandwichGapFold p'Arr ηs (sandwichGapInit p'Arr η₀)).any id

private lemma length_sandwichGapInit {α : Type*} [DecidableEq α]
    (p'Arr : Array α) (η₀ : α) :
    (sandwichGapInit p'Arr η₀).length = p'Arr.size - 1 := by
  simp [sandwichGapInit]

private lemma length_sandwichGapStepAux {α : Type*} [DecidableEq α]
    (p'Arr : Array α) (η : α) (g : ℕ) (a b : Bool) (rs : List Bool) :
    (sandwichGapStepAux p'Arr η g a b rs).length = rs.length := by
  induction rs generalizing g a b with
  | nil => rfl
  | cons _ _ ih => simp [sandwichGapStepAux, ih]

private lemma length_sandwichGapFold {α : Type*} [DecidableEq α]
    (p'Arr : Array α) (ηs : List α) (reach : List Bool) :
    (sandwichGapFold p'Arr ηs reach).length = reach.length := by
  induction ηs generalizing reach with
  | nil => rfl
  | cons _ _ ih => simp [sandwichGapFold, ih, length_sandwichGapStepAux]

private def sandwichGapInitAuxTimed {α : Type*} [DecidableEq α]
    (p'Arr : Array α) (η₀ : α) : ℕ → ℕ → List Bool × ℕ
  | _, 0 => ([], 1)
  | g, rem + 1 =>
    let b :=
      if h : g + 1 < p'Arr.size then
        decide (p'Arr[g]'(by omega) = p'Arr[g + 1]'h ∧ p'Arr[g]'(by omega) ≠ η₀ ∧
          (∀ hg0 : 0 < g, p'Arr[g - 1]'(by omega) ≠ η₀))
      else false
    let r := sandwichGapInitAuxTimed p'Arr η₀ (g + 1) rem
    (b :: r.1, r.2 + 1)

private lemma sandwichGapInitAuxTimed_spec {α : Type*} [DecidableEq α]
    (p'Arr : Array α) (η₀ : α) (g rem : ℕ) :
    sandwichGapInitAuxTimed p'Arr η₀ g rem =
      ((List.range' g rem).map (fun i ↦
        if h : i + 1 < p'Arr.size then
          decide (p'Arr[i]'(by omega) = p'Arr[i + 1]'h ∧ p'Arr[i]'(by omega) ≠ η₀ ∧
            (∀ hg0 : 0 < i, p'Arr[i - 1]'(by omega) ≠ η₀))
        else false),
      rem + 1) := by
  induction rem generalizing g with
  | zero => rfl
  | succ _ ih => simp [sandwichGapInitAuxTimed, List.range'_succ, ih]

/-- Instrumented `sandwichGapInit` iterating over `g = 0, ..., p'Arr.size - 2` with `+ 1` step per
gap index. -/
def sandwichGapInitTimed {α : Type*} [DecidableEq α]
    (p'Arr : Array α) (η₀ : α) : List Bool × ℕ :=
  sandwichGapInitAuxTimed p'Arr η₀ 0 (p'Arr.size - 1)

private lemma sandwichGapInitTimed_spec {α : Type*} [DecidableEq α]
    (p'Arr : Array α) (η₀ : α) :
    sandwichGapInitTimed p'Arr η₀ = (sandwichGapInit p'Arr η₀, p'Arr.size - 1 + 1) := by
  simp [sandwichGapInitTimed, sandwichGapInitAuxTimed_spec, sandwichGapInit, List.range_eq_range']

/-- Instrumented `sandwichGapStepAux` returning `(nextReach, steps)` with `+ 1` step at `[]` and
`+ 1` step at each `r :: rs`. -/
def sandwichGapStepAuxTimed {α : Type*} [DecidableEq α] (p'Arr : Array α) (η : α) :
    ℕ → Bool → Bool → List Bool → List Bool × ℕ
  | _, _, _, [] => ([], 1)
  | g, anyPrev2, prev1, r :: rs =>
    let ok :=
      if h : g + 1 < p'Arr.size then
        decide (p'Arr[g]'(by omega) = p'Arr[g + 1]'h ∧ p'Arr[g]'(by omega) ≠ η ∧
          (prev1 = true ∨ (anyPrev2 = true ∧ ∀ hg0 : 0 < g, p'Arr[g - 1]'(by omega) ≠ η)))
      else false
    let rest := sandwichGapStepAuxTimed p'Arr η (g + 1) (anyPrev2 || prev1) r rs
    (ok :: rest.1, rest.2 + 1)

private lemma sandwichGapStepAuxTimed_spec {α : Type*} [DecidableEq α]
    (p'Arr : Array α) (η : α) (g : ℕ) (a b : Bool) (rs : List Bool) :
    sandwichGapStepAuxTimed p'Arr η g a b rs =
      (sandwichGapStepAux p'Arr η g a b rs, rs.length + 1) := by
  induction rs generalizing g a b with
  | nil => rfl
  | cons _ _ ih => simp [sandwichGapStepAuxTimed, sandwichGapStepAux, ih]

/-- Instrumented `sandwichGapFold` returning `(finalReach, steps)` across remaining socks `ηs`. -/
def sandwichGapFoldTimed {α : Type*} [DecidableEq α] (p'Arr : Array α) :
    List α → List Bool → List Bool × ℕ
  | [], reach => (reach, 1)
  | η :: ηs, reach =>
    let step := sandwichGapStepAuxTimed p'Arr η 0 false false reach
    let rest := sandwichGapFoldTimed p'Arr ηs step.1
    (rest.1, step.2 + rest.2 + 1)

private lemma sandwichGapFoldTimed_spec {α : Type*} [DecidableEq α]
    (p'Arr : Array α) (ηs : List α) (reach : List Bool) :
    sandwichGapFoldTimed p'Arr ηs reach =
      (sandwichGapFold p'Arr ηs reach, ηs.length * (reach.length + 2) + 1) := by
  induction ηs generalizing reach with
  | nil => simp [sandwichGapFoldTimed, sandwichGapFold]
  | cons _ _ ih =>
    simp only [sandwichGapFoldTimed, sandwichGapFold, sandwichGapStepAuxTimed_spec, ih,
      length_sandwichGapStepAux, List.length_cons]
    exact Prod.ext rfl (by ring)

/-- Instrumented `matchSandwichGaps` returning `(matched, steps)` coupling array construction,
initial DP vector setup, DP transitions, and final reachability check. -/
def matchSandwichGapsTimed {α : Type*} [DecidableEq α] (left p' : List α) : Bool × ℕ :=
  match left with
  | [] => (true, 1)
  | η₀ :: ηs =>
    let arrRes := toArrayTimed p'
    let p'Arr := arrRes.1
    if p'Arr.size < 2 then (false, arrRes.2 + 1)
    else
      let initRes := sandwichGapInitTimed p'Arr η₀
      let foldRes := sandwichGapFoldTimed p'Arr ηs initRes.1
      let anyRes := anyBoolTimed foldRes.1
      (anyRes.1, arrRes.2 + initRes.2 + foldRes.2 + anyRes.2 + 1)

/-- Functional equivalence between `matchSandwichGapsTimed` and `matchSandwichGaps`. -/
theorem matchSandwichGapsTimed_fst {α : Type*} [DecidableEq α] (left p' : List α) :
    (matchSandwichGapsTimed left p').1 = matchSandwichGaps left p' := by
  cases left with
  | nil => rfl
  | cons η₀ ηs =>
    simp only [matchSandwichGapsTimed, matchSandwichGaps, toArrayTimed_spec]
    split_ifs with hlt
    · rfl
    · simp [sandwichGapInitTimed_spec, sandwichGapFoldTimed_spec, (anyBoolTimed_spec _).1]

/-- Coupled operational step count of `matchSandwichGapsTimed left p'`. -/
def matchSandwichGapsSteps {α : Type*} [DecidableEq α] (left p' : List α) : ℕ :=
  (matchSandwichGapsTimed left p').2

/-- Unfolding lemma for `matchSandwichGapsSteps`. -/
theorem matchSandwichGapsSteps_def {α : Type*} [DecidableEq α] (left p' : List α) :
    matchSandwichGapsSteps left p' = (matchSandwichGapsTimed left p').2 := by rfl

/-- Quadratic step bound for `matchSandwichGapsTimed left p'` in `left.length` and `p'.length`. -/
theorem matchSandwichGapsSteps_le {α : Type*} [DecidableEq α] (left p' : List α) :
    matchSandwichGapsSteps left p' ≤
      left.length * p'.length + 2 * p'.length + left.length + 2 := by
  rw [matchSandwichGapsSteps_def]
  cases left with
  | nil => simp [matchSandwichGapsTimed]
  | cons η₀ ηs =>
    simp only [matchSandwichGapsTimed, toArrayTimed_spec, sandwichGapInitTimed_spec,
      sandwichGapFoldTimed_spec, length_sandwichGapInit, List.size_toArray, List.length_cons]
    split_ifs with hlt
    · nlinarith
    · have hany := (anyBoolTimed_spec
        (sandwichGapFold p'.toArray ηs (sandwichGapInit p'.toArray η₀))).2
      rw [length_sandwichGapFold, length_sandwichGapInit, List.size_toArray] at hany
      have h1 : p'.length - 1 + 1 = p'.length := by omega
      have h2 : p'.length - 1 + 2 = p'.length + 1 := by omega
      rw [h1] at hany ⊢; rw [h2]; nlinarith

private lemma getElem_sandwichGapInit {α : Type*} [DecidableEq α]
    (p' : List α) (η₀ : α) {g : ℕ} (hg : g < p'.toArray.size - 1) :
    (sandwichGapInit p'.toArray η₀)[g]'(by simpa [length_sandwichGapInit] using hg) = true ↔
      ∃ hlt : g + 1 < p'.length,
        p'[g]'(by omega) = p'[g + 1]'hlt ∧
        p'[g]'(by omega) ≠ η₀ ∧
        (∀ hg0 : 0 < g, p'[g - 1]'(by omega) ≠ η₀) := by
  have hg' : g < p'.length - 1 := by simpa using hg
  simp only [sandwichGapInit, List.getElem_map, List.getElem_range]
  have hsz : g + 1 < p'.toArray.size := by simp; omega
  rw [dite_eq_left hsz]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
    · intro hg0; simpa using h3 hg0
  · rintro ⟨hlt, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
    · intro hg0; simpa using h3 hg0

private lemma getElem_sandwichGapStepAux {α : Type*} [DecidableEq α]
    (p' : List α) (η : α) (rs : List Bool) (g₀ : ℕ) (a₀ b₀ : Bool)
    (k : ℕ) (hk : k < rs.length) (hlt : g₀ + k + 1 < p'.length) :
    (sandwichGapStepAux p'.toArray η g₀ a₀ b₀ rs)[k]'(by
      simpa [length_sandwichGapStepAux] using hk) = true ↔
      p'[g₀ + k]'(by omega) = p'[g₀ + k + 1]'hlt ∧
      p'[g₀ + k]'(by omega) ≠ η ∧
      ((if k = 0 then b₀ else rs[k - 1]'(by omega)) = true ∨
        ((a₀ = true ∨ (k > 0 ∧ b₀ = true) ∨
            ∃ h, ∃ (hh : h + 1 < k), rs[h]'(lt_trans (Nat.lt_of_succ_lt hh) hk) = true) ∧
          ∀ hg0 : 0 < g₀ + k, p'[g₀ + k - 1]'(by omega) ≠ η)) := by
  induction rs generalizing g₀ a₀ b₀ k with
  | nil => simp at hk
  | cons r rs ih =>
    cases k with
    | zero =>
      simp only [sandwichGapStepAux, List.getElem_cons_zero]
      have hsz : g₀ + 1 < p'.toArray.size := by simp; omega
      rw [dite_eq_left hsz]
      simp only [decide_eq_true_eq, ↓reduceIte, gt_iff_lt, lt_self_iff_false, false_and,
        false_or, Nat.add_zero]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by simpa using h1, by simpa using h2, ?_⟩
        rcases h3 with hb0 | ⟨ha0, hprev⟩
        · exact Or.inl hb0
        · right
          refine ⟨Or.inl ha0, fun hg0 ↦ ?_⟩
          simpa using hprev hg0
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by simpa using h1, by simpa using h2, ?_⟩
        rcases h3 with hb0 | ⟨hor, hprev⟩
        · exact Or.inl hb0
        · rcases hor with ha0 | ⟨h, hh, _⟩
          · exact Or.inr ⟨ha0, fun hg0 ↦ by simpa using hprev hg0⟩
          · exact False.elim (Nat.not_lt_zero _ hh)
    | succ k' =>
      simp only [sandwichGapStepAux, List.getElem_cons_succ]
      have hk' : k' < rs.length := by simpa using hk
      have hlt' : (g₀ + 1) + k' + 1 < p'.length := by omega
      have ih' := ih (g₀ + 1) (a₀ || b₀) r k' hk' hlt'
      rw [ih']
      have hsum1 : g₀ + 1 + k' = g₀ + (k' + 1) := by omega
      simp only [hsum1, Nat.add_sub_cancel]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by simpa [Nat.add_assoc] using h1, h2, ?_⟩
        rcases h3 with hprev | ⟨hor, hprev_ne⟩
        · cases k' with
          | zero => left; simpa using hprev
          | succ k'' => left; simpa using hprev
        · right
          refine ⟨?_, by simpa [Nat.add_assoc] using hprev_ne⟩
          rcases hor with ha0 | ⟨hk'0, hr⟩ | ⟨h, hh, hr⟩
          · simp only [Bool.or_eq_true] at ha0
            rcases ha0 with ha0 | hb0
            · exact Or.inl ha0
            · exact Or.inr (Or.inl ⟨Nat.succ_pos _, hb0⟩)
          · exact Or.inr (Or.inr ⟨0, by omega, by simpa using hr⟩)
          · exact Or.inr (Or.inr ⟨h + 1, by omega, by simpa using hr⟩)
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by simpa [Nat.add_assoc] using h1, h2, ?_⟩
        rcases h3 with hprev | ⟨hor, hprev_ne⟩
        · cases k' with
          | zero => left; simpa using hprev
          | succ k'' => left; simpa using hprev
        · right
          refine ⟨?_, by simpa [Nat.add_assoc] using hprev_ne⟩
          rcases hor with ha0 | ⟨_, hb0⟩ | ⟨h, hh, hr⟩
          · exact Or.inl (by simp [ha0])
          · exact Or.inl (by simp [hb0])
          · cases h with
            | zero => exact Or.inr (Or.inl ⟨by omega, by simpa using hr⟩)
            | succ h' => exact Or.inr (Or.inr ⟨h', by omega, by simpa using hr⟩)

private lemma validSandwichGaps_append_singleton {α : Type*}
    {Q : List α} {η : α} {gs : List ℕ} {g_prev g : ℕ} {p' : List α}
    (hQ : 0 < Q.length) (hv : ValidSandwichGaps Q gs p')
    (hlast : gs.getLast? = some g_prev) (hlt_prev : g_prev < g)
    (hlt_p' : g + 1 < p'.length)
    (heq : p'[g]'(by omega) = p'[g + 1]'hlt_p')
    (hne : p'[g]'(by omega) ≠ η)
    (hprev_cond : g_prev + 1 = g ∨ (∀ hg0 : 0 < g, p'[g - 1]'(by omega) ≠ η)) :
    ValidSandwichGaps (Q ++ [η]) (gs ++ [g]) p' := by
  obtain ⟨hlen, hpair, hvalid⟩ := hv
  have hgs_len : 0 < gs.length := by omega
  have hlast_eq : gs[gs.length - 1]'(by omega) = g_prev := by
    rw [List.getLast?_eq_some_iff] at hlast
    obtain ⟨ys, hys⟩ := hlast
    have hlen_ys : ys.length = gs.length - 1 := by
      have := congrArg List.length hys
      simp at this
      omega
    have hget : (ys ++ [g_prev])[ys.length]'(by simp) = g_prev := by simp
    have hlast_val : gs[ys.length]'(by rw [hys]; simp) = g_prev := by
      simpa [← hys] using hget
    rw [← hlast_val]
    congr 1
    omega
  refine ⟨by simp [hlen], ?_, ?_⟩
  · refine List.pairwise_append.2 ⟨hpair, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    obtain rfl := List.mem_singleton.1 hb
    have ha_le : a ≤ gs[gs.length - 1]'(by omega) := by
      rw [List.mem_iff_getElem] at ha
      obtain ⟨idx, hidx, rfl⟩ := ha
      rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hidx) with hlt_idx | rfl
      · exact Nat.le_of_lt (List.pairwise_iff_getElem.1 hpair _ _ hidx (by omega) hlt_idx)
      · exact le_rfl
    omega
  · intro t ht
    rw [List.length_append, List.length_singleton] at ht
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with ht_old | rfl
    · obtain ⟨hlt_t, heq_t, hne_t, hprev_t⟩ := hvalid t ht_old
      have hidx_t : (gs ++ [g])[t]'(by simp [hlen]; omega) = gs[t]'(by omega) :=
        List.getElem_append_left (by omega)
      have hQ_t : (Q ++ [η])[t]'(by simp; omega) = Q[t]'ht_old :=
        List.getElem_append_left ht_old
      refine ⟨by simpa [hidx_t] using hlt_t, ?_, ?_, ?_⟩
      · simpa [hidx_t] using heq_t
      · simpa [hidx_t, hQ_t] using hne_t
      · intro hg0 hprev_new
        have hprev_old : ∀ ht0 : 0 < t, gs[t - 1]'(by omega) + 1 ≠ gs[t]'(by omega) := by
          intro ht0
          have h1 := hprev_new ht0
          have hidx_tm1 : (gs ++ [g])[t - 1]'(by simp [hlen]; omega) = gs[t - 1]'(by omega) :=
            List.getElem_append_left (by omega)
          simpa [hidx_t, hidx_tm1] using h1
        simpa [hidx_t, hQ_t] using hprev_t (by simpa [hidx_t] using hg0) hprev_old
    · have hidx_new : (gs ++ [g])[Q.length]'(by simp [hlen]) = g := by simp [hlen]
      have hQ_new : (Q ++ [η])[Q.length]'(by simp) = η := by simp
      refine ⟨by simpa [hidx_new] using hlt_p', ?_, ?_, ?_⟩
      · simpa [hidx_new] using heq
      · simpa [hidx_new, hQ_new] using hne
      · intro hg0 hprev_new
        rcases hprev_cond with h_adj | h_ne
        · exfalso
          have h1 := hprev_new hQ
          have hidx_tm1 : (gs ++ [g])[Q.length - 1]'(by simp [hlen]) = g_prev := by
            rw [List.getElem_append_left (by omega)]
            simpa [hlen] using hlast_eq
          rw [hidx_tm1, hidx_new] at h1
          exact h1 h_adj
        · simpa [hidx_new, hQ_new] using h_ne (by simpa [hidx_new] using hg0)

private lemma validSandwichGaps_split_last {α : Type*}
    {Q : List α} {η : α} {gs : List ℕ} {g : ℕ} {p' : List α}
    (hQ : 0 < Q.length) (hv : ValidSandwichGaps (Q ++ [η]) gs p')
    (hlast : gs.getLast? = some g) :
    ∃ (gs₀ : List ℕ) (g_prev : ℕ),
      gs = gs₀ ++ [g] ∧
      gs₀.getLast? = some g_prev ∧
      g_prev < g ∧
      ValidSandwichGaps Q gs₀ p' ∧
      (∃ hlt_p' : g + 1 < p'.length,
        p'[g]'(by omega) = p'[g + 1]'hlt_p' ∧
        p'[g]'(by omega) ≠ η ∧
        (g_prev + 1 = g ∨ ∀ hg0 : 0 < g, p'[g - 1]'(by omega) ≠ η)) := by
  obtain ⟨hlen, hpair, hvalid⟩ := hv
  obtain ⟨gs₀, hgs_eq⟩ := List.getLast?_eq_some_iff.1 hlast
  subst hgs_eq
  have hlen₀ : gs₀.length = Q.length := by
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  have hgs₀_nonempty : 0 < gs₀.length := by omega
  have hne_gs₀ : gs₀ ≠ [] := List.ne_nil_of_length_pos hgs₀_nonempty
  obtain ⟨gs₀', g_prev, hgs₀_last⟩ : ∃ gs₀' g_prev, gs₀ = gs₀' ++ [g_prev] :=
    ⟨gs₀.dropLast, gs₀.getLast hne_gs₀, (List.dropLast_append_getLast hne_gs₀).symm⟩
  have hlast₀ : gs₀.getLast? = some g_prev := by
    rw [hgs₀_last]; simp
  have hpair_split := List.pairwise_append.1 hpair
  have hlt_prev : g_prev < g := by
    have hmem : g_prev ∈ gs₀ := by rw [hgs₀_last]; simp
    exact hpair_split.2.2 g_prev hmem g (List.mem_singleton_self g)
  have hvalid₀ : ValidSandwichGaps Q gs₀ p' := by
    refine ⟨hlen₀, hpair_split.1, fun t ht ↦ ?_⟩
    obtain ⟨hlt_t, heq_t, hne_t, hprev_t⟩ := hvalid t (by simp; omega)
    have hidx_t : (gs₀ ++ [g])[t]'(by simp [hlen₀]; omega) = gs₀[t]'(by omega) :=
      List.getElem_append_left (by omega)
    have hQ_t : (Q ++ [η])[t]'(by simp; omega) = Q[t]'ht :=
      List.getElem_append_left ht
    refine ⟨by simpa [hidx_t] using hlt_t, ?_, ?_, ?_⟩
    · simpa [hidx_t] using heq_t
    · simpa [hidx_t, hQ_t] using hne_t
    · intro hg0 hprev_old
      have hprev_new : ∀ ht0 : 0 < t,
          (gs₀ ++ [g])[t - 1]'(by simp [hlen₀]; omega) + 1 ≠
            (gs₀ ++ [g])[t]'(by simp [hlen₀]; omega) := by
        intro ht0
        have hidx_tm1 : (gs₀ ++ [g])[t - 1]'(by simp [hlen₀]; omega) = gs₀[t - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hidx_tm1, hidx_t]
        exact hprev_old ht0
      simpa [hidx_t, hQ_t] using hprev_t (by simpa [hidx_t] using hg0) hprev_new
  obtain ⟨hlt_last, heq_last, hne_last, hprev_last⟩ := hvalid Q.length (by simp)
  have hidx_new : (gs₀ ++ [g])[Q.length]'(by simp [hlen₀]) = g := by simp [hlen₀]
  have hQ_new : (Q ++ [η])[Q.length]'(by simp) = η := by simp
  have hidx_prev : (gs₀ ++ [g])[Q.length - 1]'(by simp [hlen₀]) = g_prev := by
    rw [List.getElem_append_left (by omega)]
    have h1 : gs₀[Q.length - 1]'(by omega) = (gs₀' ++ [g_prev])[gs₀'.length]'(by simp) := by
      have hlen₀' : gs₀'.length = Q.length - 1 := by
        have := congrArg List.length hgs₀_last
        simp [hlen₀] at this
        omega
      simp only [← hgs₀_last, hlen₀']
    simpa using h1
  refine ⟨gs₀, g_prev, rfl, hlast₀, hlt_prev, hvalid₀, ?_⟩
  refine ⟨by simpa [hidx_new] using hlt_last, by simpa [hidx_new] using heq_last,
    by simpa [hidx_new, hQ_new] using hne_last, ?_⟩
  by_cases hadj : g_prev + 1 = g
  · exact Or.inl hadj
  · right
    intro hg0
    have h1 := hprev_last (by simpa [hidx_new] using hg0) (fun _ ↦ by
      rw [hidx_prev, hidx_new]; exact hadj)
    simpa [hidx_new, hQ_new] using h1

private lemma sandwichGapFold_invariant {α : Type*} [DecidableEq α]
    (p' : List α) (hp' : 2 ≤ p'.length) :
    ∀ (ηs : List α) (Q_pfx : List α) (reach : List Bool),
      0 < Q_pfx.length →
      ∀ (hlen : reach.length = p'.length - 1),
      (∀ (g : ℕ) (hg : g < p'.length - 1),
        reach[g]'(hlen ▸ hg) = true ↔
          ∃ gs : List ℕ, ValidSandwichGaps Q_pfx gs p' ∧ gs.getLast? = some g) →
      ∀ (g : ℕ) (hg : g < p'.length - 1),
        (sandwichGapFold p'.toArray ηs reach)[g]'(by
          rw [length_sandwichGapFold, hlen]; exact hg) = true ↔
          ∃ gs : List ℕ, ValidSandwichGaps (Q_pfx ++ ηs) gs p' ∧ gs.getLast? = some g := by
  intro ηs
  induction ηs with
  | nil =>
    intro Q_pfx reach _ hlen hinv g hg
    simpa [sandwichGapFold] using hinv g hg
  | cons η ηs ih =>
    intro Q_pfx reach hQ hlen hinv g hg
    simp only [sandwichGapFold]
    rw [show Q_pfx ++ η :: ηs = (Q_pfx ++ [η]) ++ ηs by simp [List.append_assoc]]
    refine ih (Q_pfx ++ [η]) (sandwichGapStepAux p'.toArray η 0 false false reach)
      (by simp) (by rw [length_sandwichGapStepAux, hlen]) ?_ g hg
    intro k hk
    have hk_rs : k < reach.length := by omega
    have hlt_k : 0 + k + 1 < p'.length := by omega
    rw [getElem_sandwichGapStepAux p' η reach 0 false false k hk_rs hlt_k]
    simp only [Nat.zero_add, Bool.false_eq_true, gt_iff_lt, false_or]
    constructor
    · rintro ⟨heq_k, hne_k, hcond⟩
      rcases hcond with hprev1 | ⟨hor, hprev_ne⟩
      · have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          simp [hk0'] at hprev1
        have hprev1' : reach[k - 1]'(by omega) = true := by
          simpa [Nat.ne_of_gt hk_pos] using hprev1
        obtain ⟨gs₀, hv₀, hlast₀⟩ := (hinv (k - 1) (by omega)).1 hprev1'
        refine ⟨gs₀ ++ [k], validSandwichGaps_append_singleton hQ hv₀ hlast₀ (by omega)
          (by omega) heq_k hne_k (Or.inl (by omega)), ?_⟩
        simp
      · rcases hor with ⟨_, hfalse⟩ | ⟨h, hh_lt, hreach_h⟩
        · exact False.elim hfalse
        · obtain ⟨gs₀, hv₀, hlast₀⟩ := (hinv h (by omega)).1 hreach_h
          refine ⟨gs₀ ++ [k], validSandwichGaps_append_singleton hQ hv₀ hlast₀ (by omega)
            (by omega) heq_k hne_k (Or.inr hprev_ne), ?_⟩
          simp
    · rintro ⟨gs, hv_new, hlast_new⟩
      obtain ⟨gs₀, g_prev, rfl, hlast₀, hlt_prev, hv₀, _, heq_k, hne_k, hcond⟩ :=
        validSandwichGaps_split_last hQ hv_new hlast_new
      refine ⟨heq_k, hne_k, ?_⟩
      have hreach_prev : reach[g_prev]'(by omega) = true :=
        (hinv g_prev (by omega)).2 ⟨gs₀, hv₀, hlast₀⟩
      rcases hcond with h_adj | h_ne
      · left
        have hk_pos : k ≠ 0 := by omega
        simp only [hk_pos, ↓reduceIte]
        have heq_idx : k - 1 = g_prev := by omega
        simpa [heq_idx] using hreach_prev
      · by_cases h_adj : g_prev + 1 = k
        · left
          have hk_pos : k ≠ 0 := by omega
          simp only [hk_pos, ↓reduceIte]
          have heq_idx : k - 1 = g_prev := by omega
          simpa [heq_idx] using hreach_prev
        · right
          refine ⟨Or.inr ⟨g_prev, by omega, hreach_prev⟩, h_ne⟩

/-- Exact equivalence between `matchSandwichGaps left p' = true` and the existence of a valid
sandwich-gap assignment `ValidSandwichGaps left gs p'`. -/
theorem matchSandwichGaps_eq_true_iff {α : Type*} [DecidableEq α]
    (left p' : List α) :
    matchSandwichGaps left p' = true ↔ ∃ gs : List ℕ, ValidSandwichGaps left gs p' := by
  cases left with
  | nil =>
    simp only [matchSandwichGaps, true_iff]
    exact ⟨[], rfl, List.Pairwise.nil, fun t ht ↦ by simp at ht⟩
  | cons η₀ ηs =>
    dsimp only [matchSandwichGaps]
    split_ifs with hlt
    · have hlt' : p'.length < 2 := by simpa using hlt
      simp only [false_iff]
      rintro ⟨gs, hlen, _, hvalid⟩
      obtain ⟨hlt0, _⟩ := hvalid 0 (by simp)
      omega
    · have hp' : 2 ≤ p'.length := by simp at hlt; omega
      have hinv := sandwichGapFold_invariant p' hp' ηs [η₀]
        (sandwichGapInit p'.toArray η₀) (by simp) (by simp [length_sandwichGapInit])
        (fun g hg ↦ by
          rw [getElem_sandwichGapInit p' η₀ (by simpa using hg)]
          constructor
          · rintro ⟨hlt_g, heq_g, hne_g, hprev_g⟩
            refine ⟨[g], ⟨by simp, List.pairwise_singleton _ _, fun t ht ↦ ?_⟩, by simp⟩
            have ht0 : t = 0 := by simpa using ht
            subst ht0
            exact ⟨by simpa using hlt_g, by simpa using heq_g, by simpa using hne_g,
              fun hg0 _ ↦ by simpa using hprev_g (by simpa using hg0)⟩
          · rintro ⟨gs, ⟨hlen, _, hvalid⟩, hlast⟩
            have hgs_len : gs.length = 1 := by simpa using hlen
            obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hgs_len
            subst ha
            have hag : a = g := by simpa using hlast
            subst hag
            obtain ⟨hlt_0, heq_0, hne_0, hprev_0⟩ := hvalid 0 (by simp)
            exact ⟨by simpa using hlt_0, by simpa using heq_0, by simpa using hne_0,
              fun hg0 ↦ by simpa using hprev_0 (by simpa using hg0) (fun ht0 ↦ by omega)⟩)
      simp only [List.any_eq_true, id_eq]
      constructor
      · rintro ⟨b, hb_mem, rfl⟩
        rw [List.mem_iff_getElem] at hb_mem
        obtain ⟨g, hg, hb_eq⟩ := hb_mem
        have hg' : g < p'.length - 1 := by
          rwa [length_sandwichGapFold, length_sandwichGapInit, List.size_toArray] at hg
        obtain ⟨gs, hv, _⟩ := (hinv g hg').1 hb_eq
        exact ⟨gs, by simpa using hv⟩
      · rintro ⟨gs, hv⟩
        have hgs_len : gs.length = ηs.length + 1 := by
          obtain ⟨hlen, _⟩ := hv
          simpa using hlen
        have hgs_ne : gs ≠ [] := List.ne_nil_of_length_pos (by omega)
        obtain ⟨ys, g, hys⟩ : ∃ ys g, gs = ys ++ [g] :=
          ⟨gs.dropLast, gs.getLast hgs_ne, (List.dropLast_append_getLast hgs_ne).symm⟩
        have hlast : gs.getLast? = some g := by rw [hys]; simp
        have hg_lt : g < p'.length - 1 := by
          obtain ⟨hlen, _, hvalid⟩ := hv
          obtain ⟨hlt_last, _⟩ := hvalid ηs.length (by simp)
          have hidx_last : gs[ηs.length]'(by omega) = g := by
            have hlen_ys : ys.length = ηs.length := by
              have := congrArg List.length hys
              simp [hgs_len] at this
              omega
            simp [hys, hlen_ys]
          rw [hidx_last] at hlt_last
          omega
        have hb_eq := (hinv g hg_lt).2 ⟨gs, by simpa using hv, hlast⟩
        refine ⟨true, ?_, rfl⟩
        rw [← hb_eq]
        exact List.getElem_mem _

/-- $O(n^3)$ decision algorithm for membership in the image of $\phi_{\overline{aba}}$. Iterates
over all `split ∈ {0, ..., q.length}`, verifies that `q.drop split` avoids consecutive `aba` in
$O(n)$ steps, and checks `ValidSandwichGaps` on `(q.take split, (q.drop split).reverse)` in
$O(n^2)$ steps. -/
@[expose] def isInImageConsAba {α : Type*} [DecidableEq α] (q : List α) : Bool :=
  (List.range (q.length + 1)).any fun split ↦
    !hasConsAbaFast (q.drop split) && matchSandwichGaps (q.take split) (q.drop split).reverse

private def isInImageConsAbaLoopTimed {α : Type*} [DecidableEq α]
    (q : List α) : ℕ → ℕ → Bool × ℕ
  | _, 0 => (false, 1)
  | split, rem + 1 =>
    let dropRes := dropTimed split q
    let abaRes := hasConsAbaFastTimed dropRes.1
    if abaRes.1 then
      let rest := isInImageConsAbaLoopTimed q (split + 1) rem
      (rest.1, dropRes.2 + abaRes.2 + rest.2 + 1)
    else
      let takeRes := takeTimed split q
      let revRes := reverseTimed dropRes.1
      let matchRes := matchSandwichGapsTimed takeRes.1 revRes.1
      let stepCost := dropRes.2 + abaRes.2 + takeRes.2 + revRes.2 + matchRes.2 + 1
      if matchRes.1 then (true, stepCost)
      else
        let rest := isInImageConsAbaLoopTimed q (split + 1) rem
        (rest.1, stepCost + rest.2)

private lemma isInImageConsAbaLoopTimed_fst {α : Type*} [DecidableEq α]
    (q : List α) (split rem : ℕ) :
    (isInImageConsAbaLoopTimed q split rem).1 =
      (List.range' split rem).any fun s ↦
        !hasConsAbaFast (q.drop s) && matchSandwichGaps (q.take s) (q.drop s).reverse := by
  induction rem generalizing split with
  | zero => rfl
  | succ rem ih =>
    simp only [isInImageConsAbaLoopTimed, (dropTimed_spec split q).1, hasConsAbaFastTimed_fst,
      (takeTimed_spec split q).1, reverseTimed_spec, matchSandwichGapsTimed_fst, List.range'_succ,
      List.any_cons]
    cases h1 : hasConsAbaFast (q.drop split)
    · cases h2 : matchSandwichGaps (q.take split) (q.drop split).reverse <;> simp [ih]
    · simp [ih]

private lemma isInImageConsAbaLoopTimed_snd_le {α : Type*} [DecidableEq α]
    (q : List α) (split rem : ℕ) :
    (isInImageConsAbaLoopTimed q split rem).2 ≤
      rem * (q.length ^ 2 + 7 * q.length + 7) + 1 := by
  induction rem generalizing split with
  | zero => simp [isInImageConsAbaLoopTimed]
  | succ rem ih =>
    have hdrop := (dropTimed_spec split q).2
    have hdrop_len : (q.drop split).length ≤ q.length := by simp
    have htake_len : (q.take split).length ≤ q.length := by simp
    have haba : (hasConsAbaFastTimed (dropTimed split q).1).2 ≤ q.length + 1 := by
      rw [(dropTimed_spec split q).1, ← hasConsAbaFastSteps_def]
      exact le_trans (hasConsAbaFastSteps_le _) (by omega)
    have htake := (takeTimed_spec split q).2
    have hrev : (reverseTimed (dropTimed split q).1).2 ≤ q.length + 1 := by
      rw [reverseTimed_spec, (dropTimed_spec split q).1]; omega
    have hmatch : (matchSandwichGapsTimed (takeTimed split q).1
        (reverseTimed (dropTimed split q).1).1).2 ≤ q.length ^ 2 + 3 * q.length + 2 := by
      rw [(takeTimed_spec split q).1, reverseTimed_spec, (dropTimed_spec split q).1,
        ← matchSandwichGapsSteps_def]
      have h := matchSandwichGapsSteps_le (q.take split) (q.drop split).reverse
      have hrev_len : (q.drop split).reverse.length ≤ q.length := by simp
      have hmul := Nat.mul_le_mul htake_len hrev_len
      nlinarith
    have hih := ih (split + 1)
    dsimp only [isInImageConsAbaLoopTimed]
    split_ifs <;> nlinarith

/-- Instrumented $O(n^3)$ runner for `isInImageConsAba` returning `(inImage, steps)`, counting
every list, array, triple-scan, and DP operation by `+ 1`. -/
def isInImageConsAbaTimed {α : Type*} [DecidableEq α] (q : List α) : Bool × ℕ :=
  let lenRes := lengthTimed q
  let loopRes := isInImageConsAbaLoopTimed q 0 (lenRes.1 + 1)
  (loopRes.1, lenRes.2 + loopRes.2 + 1)

/-- Functional equivalence between the step-counted runner `isInImageConsAbaTimed` and
`isInImageConsAba`. -/
theorem isInImageConsAbaTimed_fst {α : Type*} [DecidableEq α] (q : List α) :
    (isInImageConsAbaTimed q).1 = isInImageConsAba q := by
  simp [isInImageConsAbaTimed, lengthTimed_spec, isInImageConsAbaLoopTimed_fst, isInImageConsAba,
    List.range_eq_range']

/-- Coupled operational step count of `isInImageConsAbaTimed q`. -/
def isInImageConsAbaSteps {α : Type*} [DecidableEq α] (q : List α) : ℕ :=
  (isInImageConsAbaTimed q).2

/-- Unfolding lemma for `isInImageConsAbaSteps`. -/
theorem isInImageConsAbaSteps_def {α : Type*} [DecidableEq α] (q : List α) :
    isInImageConsAbaSteps q = (isInImageConsAbaTimed q).2 := by rfl

/-- Cubic operational step-count bound for the $\phi_{\overline{aba}}$ image algorithm:
`isInImageConsAbaTimed q` terminates in at most
`q.length ^ 3 + 8 * q.length ^ 2 + 15 * q.length + 10` primitive steps, i.e., $O(n^3)$ time. -/
theorem isInImageConsAbaSteps_le {α : Type*} [DecidableEq α] (q : List α) :
    isInImageConsAbaSteps q ≤ q.length ^ 3 + 8 * q.length ^ 2 + 15 * q.length + 10 := by
  rw [isInImageConsAbaSteps_def]
  simp only [isInImageConsAbaTimed, lengthTimed_spec]
  have hloop := isInImageConsAbaLoopTimed_snd_le q 0 (q.length + 1)
  nlinarith

/-- Exact correctness of the $O(n^3)$ $\phi_{\overline{aba}}$ image algorithm:
`isInImageConsAba q = true` if and only if there exists a sock sequence `p` with
`phiConsAba p = q`. -/
theorem isInImageConsAba_iff_exists_preimage {α : Type*} [DecidableEq α] (q : List α) :
    isInImageConsAba q = true ↔ ∃ p : List α, phiConsAba p = q := by
  rw [mem_image_phiConsAba_iff]
  simp only [isInImageConsAba, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true, hasConsAbaFast_eq_true_iff,
    matchSandwichGaps_eq_true_iff]
  exact ⟨fun ⟨s, hs, h1, h2⟩ ↦ ⟨s, by omega, h1, h2⟩,
    fun ⟨s, hs, h1, h2⟩ ↦ ⟨s, by omega, h1, h2⟩⟩

/-- Deciding membership in the image of $\phi_{\overline{aba}}$ on standardized set partitions:
for any standardized sequence `q` of length `n`, `isInImageConsAba q = true` if and only if `q`
lies in the image of `stdMap phiConsAba` on `standardizedSeqs n`. -/
theorem isInImageConsAba_iff_mem_imageFinset {n : ℕ} {q : List ℕ}
    (hq : q ∈ standardizedSeqs n) :
    isInImageConsAba q = true ↔ q ∈ imageFinset (stdMap phiConsAba) n := by
  have hq_len : q.length = n := (mem_standardizedSeqs.1 hq).1
  have hq_std : IsStandardized q := (mem_standardizedSeqs.1 hq).2
  rw [isInImageConsAba_iff_exists_preimage, mem_imageFinset]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨standardize p, ?_, ?_⟩
    · rw [mem_standardizedSeqs]
      exact ⟨by simpa [length_phiConsAba] using hq_len, isStandardized_standardize p⟩
    · rw [stdMap_def, standardize_phiConsAba_standardize, isStandardized_def.1 hq_std]
  · rintro ⟨p, _, hp_eq⟩
    set r := phiConsAba p
    have hstd_rq : standardize r = q := by
      simpa [stdMap_def, isStandardized_def.1 hq_std] using hp_eq
    have hiff := standardize_eq_iff.1 (hstd_rq.trans (isStandardized_def.1 hq_std).symm)
    obtain ⟨hlen_rq, heq_rq⟩ := hiff
    let f : ℕ → ℕ := fun x ↦ if h : r.idxOf x < r.length then q[r.idxOf x]'(hlen_rq ▸ h) else 0
    have hf_inj : Set.InjOn f {x | x ∈ r} := by
      intro x hx y hy hxy
      have hx_lt : r.idxOf x < r.length := List.idxOf_lt_length_of_mem hx
      have hy_lt : r.idxOf y < r.length := List.idxOf_lt_length_of_mem hy
      have hfx : f x = q[r.idxOf x]'(hlen_rq ▸ hx_lt) := dite_eq_left hx_lt
      have hfy : f y = q[r.idxOf y]'(hlen_rq ▸ hy_lt) := dite_eq_left hy_lt
      rw [hfx, hfy] at hxy
      have hr := (heq_rq (r.idxOf x) (r.idxOf y) hx_lt hy_lt _ _).2 hxy
      rwa [List.getElem_idxOf hx_lt, List.getElem_idxOf hy_lt] at hr
    have hinj_p : Set.InjOn f {x | x ∈ p} := fun x hx y hy hxy ↦
      hf_inj ((phiConsAba_perm p).mem_iff.2 hx) ((phiConsAba_perm p).mem_iff.2 hy) hxy
    have hmap_r : r.map f = q := by
      refine List.ext_getElem (by simp [hlen_rq]) fun i hi₁ hi₂ ↦ ?_
      have hi_r : i < r.length := by simpa using hi₁
      have hx_mem : r[i]'hi_r ∈ r := List.getElem_mem hi_r
      have hx_lt : r.idxOf (r[i]'hi_r) < r.length := List.idxOf_lt_length_of_mem hx_mem
      have hfx : f (r[i]'hi_r) = q[r.idxOf (r[i]'hi_r)]'(hlen_rq ▸ hx_lt) :=
        dite_eq_left hx_lt
      have hreq : r[r.idxOf (r[i]'hi_r)]'hx_lt = r[i]'hi_r := List.getElem_idxOf hx_lt
      have hqeq : q[r.idxOf (r[i]'hi_r)]'(hlen_rq ▸ hx_lt) = q[i]'hi₂ :=
        (heq_rq _ _ hx_lt hi_r _ hi₂).1 hreq
      simpa [hfx] using hqeq
    refine ⟨p.map f, ?_⟩
    rw [phiConsAba_map_of_injOn hinj_p]
    exact hmap_r

end Papers.arxiv_2408_05377

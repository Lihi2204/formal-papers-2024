module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_02727.Defs
public import Papers.arxiv_2405_02727.Table4Certificates
import all Papers.arxiv_2405_02727.Defs

/-!
# Ostrowski-Base Kernel-Verified Refutation Certificate (`wal21DFAO`, 11 states)

Proves via pure Lean kernel reduction (`by decide`, standard Lean axioms only) that no 11-state
partial DFAO satisfies the repaired Table 3 Ostrowski base encoding (`0 ≤ k ≤ c`) with respect
to the 6-state Ostrowski base DFA for `(√3 - 1)/2` on `wal21PowerWords`.
-/

public section

namespace Papers.arxiv_2405_02727

private theorem partialDFAO_eval_eq_ost {α σ Δ : Type*} (M : PartialDFAO α σ Δ) (w : List α) :
    M.eval w = M.evalFrom (some M.start) w := rfl

private theorem ostEvalFromSimulation {c : ℕ} {Q S Δ : Type*}
    {M : PartialDFAO (Fin (c + 1)) Q Δ} {B : PartialDFA (Fin (c + 1)) S}
    {bRel : Q → S → Prop} (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    (w : List (Fin (c + 1))) :
    ∀ {i j : Q} {s t : S}, bRel i s → bRel j t →
      M.evalFrom (some i) w = some j → B.evalFrom (some s) w = some t := by
  induction w with
  | nil =>
    intro i j s t his hjt heval
    simp only [PartialDFAO.evalFrom_nil, Option.some.injEq] at heval; subst heval
    simp only [PartialDFA.evalFrom_nil, Option.some.injEq]
    by_contra hne; exact h.at_most_one_base i s t hne his hjt
  | cons k rest ih =>
    intro i j s t his hjt heval
    rw [PartialDFAO.evalFrom_some_cons] at heval
    cases hstep : M.step i k with
    | none => rw [hstep, PartialDFAO.evalFrom_none] at heval; cases heval
    | some i' =>
      rw [hstep] at heval
      rcases h.at_least_one_base i' with ⟨s', his'⟩
      have hBstep : B.step s k = some s' := by
        by_contra hne; exact h.transition_compat i i' s s' k hne ⟨his, his'⟩ hstep
      rw [B.evalFrom_some_cons, hBstep]
      exact ih his' hjt heval

private theorem ostEvalSimulation {c : ℕ} {Q S Δ : Type*}
    {M : PartialDFAO (Fin (c + 1)) Q Δ} {B : PartialDFA (Fin (c + 1)) S}
    {bRel : Q → S → Prop} (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    {w : List (Fin (c + 1))} {q : Q} (heval : M.eval w = some q) :
    ∃ t : S, bRel q t ∧ B.eval w = some t := by
  rcases h.at_least_one_base q with ⟨t, hqt⟩
  exact ⟨t, hqt, ostEvalFromSimulation h w h.start_related hqt heval⟩

/-- Transition function of the 6-state Ostrowski base DFA for `(√3 - 1)/2` (`Figure 9`). -/
@[expose] def wal21BaseStepLocal (s : Fin 6) (a : Fin 3) : Option (Fin 6) :=
  match s.val, a.val with
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2
  | 1, 0 => some 0 | 1, 1 => some 3
  | 2, 0 => some 4
  | 3, 0 => some 5
  | 4, 0 => some 5 | 4, 1 => some 5 | 4, 2 => some 2
  | 5, 0 => some 4 | 5, 1 => some 3
  | _, _ => none

private def wal21BaseDFALocal : PartialDFA (Fin 3) (Fin 6) where
  step := wal21BaseStepLocal
  start := 0
  accept := {0, 1, 5}

private inductive OstTree where
  | mn (i1 l1 i2 l2 : ℕ)
  | sl (q a : ℕ)
  | bs (i1 l1 i2 l2 : ℕ)
  | cut (idx : ℕ)
  | br (i l : ℕ) (ch : List (ℕ × OstTree))
  deriving Repr

private def wal21Dag : List (ℕ × List ((Fin 11 × Fin 3) × Fin 11) ×
    List (Fin 11 × Fin 6) × OstTree) := [
  (8,
    [
      ((5, 1), 7), ((5, 0), 7), ((3, 2), 2), ((3, 1), 1), ((4, 0), 7), ((3, 0), 6),
      ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (7, 5), (7, 5), (2, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2), (1, 1),
      (0, 0)
    ],
    .br 11 3 [(5, .mn 7 7 5 5), (8, .br 19 4 [(7, .mn 7 7 5 5), (9, .br 21 2 [(2, .br 13 4 [(2,
    .mn 13 13 5 5), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 8 3 [(1, .br 17 3 [(4, .br 11 4 [(7,
    .br 19 5 [(5, .mn 14 14 12 11), (8, .br 11 9 [(4, .br 13 5 [(5, .mn 13 13 5 5), (8, .mn 13
    13 5 5)])])]), (9, .mn 16 17 7 7)])])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 8 3
    [(1, .br 17 3 [(4, .br 11 4 [(7, .br 19 5 [(5, .mn 14 15 5 5), (8, .br 11 9 [(4, .br 21 3
    [(5, .br 13 4 [(2, .mn 13 13 5 5), (10, .mn 13 13 5 5)]), (8, .mn 12 11 7 6)])])]), (9, .mn
    16 17 7 7)])])])])])])]
  ),
  (9,
    [
      ((5, 1), 8), ((5, 0), 7), ((3, 2), 2), ((3, 1), 1), ((4, 0), 7), ((3, 0), 6),
      ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (8, 5), (7, 5), (2, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2), (1, 1),
      (0, 0)
    ],
    .br 21 2 [(2, .br 11 3 [(5, .br 8 3 [(1, .mn 12 11 7 6), (9, .br 19 3 [(5, .mn 13 13 5 5),
    (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3 [(2, .br 17 3 [(4, .br 9 5 [(4, .br 8 4 [(0,
    .mn 12 11 7 6), (3, .mn 12 11 7 6), (6, .mn 12 11 7 6)])])])])])])]), (9, .br 4 3 [(0, .mn 4
    4 0 1), (3, .br 8 3 [(1, .br 7 6 [(7, .mn 7 7 5 5), (8, .mn 12 12 7 7), (10, .br 10 3 [(2,
    .br 17 3 [(4, .br 9 5 [(4, .br 19 3 [(5, .mn 27 26 16 15), (9, .br 13 4 [(2, .mn 13 13 5
    5)])])])])])]), (10, .br 10 3 [(2, .br 17 3 [(4, .br 9 5 [(4, .br 7 6 [(7, .mn 7 7 5 5), (8,
    .br 19 3 [(5, .mn 24 24 14 14), (9, .br 11 4 [(7, .br 13 4 [(2, .mn 13 13 5 5)]), (8, .mn 15
    15 7 7)])])])])])])]), (10, .br 8 3 [(1, .br 10 3 [(2, .br 17 3 [(4, .br 9 5 [(4, .br 7 6
    [(7, .mn 7 7 5 5), (8, .mn 12 12 7 7)])])])])])])]), (9, .br 4 3 [(0, .mn 4 4 0 1), (3, .br
    8 3 [(1, .br 21 3 [(5, .br 11 3 [(5, .mn 12 11 7 6), (10, .br 17 3 [(4, .br 9 5 [(4, .br 19
    3 [(5, .mn 27 26 16 15), (10, .br 19 4 [(7, .mn 7 7 5 5), (8, .mn 12 12 7 7)])])])])]), (10,
    .br 11 3 [(5, .br 17 3 [(4, .br 19 3 [(5, .br 9 5 [(4, .br 24 8 [(7, .br 23 4 [(2, .mn 26 25
    7 5), (9, .mn 27 26 15 13)]), (8, .mn 12 12 7 7)])]), (10, .mn 14 14 12 11)])]), (10, .mn 12
    11 7 6)])]), (10, .br 11 3 [(5, .br 17 3 [(4, .br 19 3 [(5, .br 9 5 [(4, .br 21 3 [(5, .mn
    13 13 5 5)])])])])])]), (10, .br 8 3 [(1, .br 11 3 [(5, .br 17 3 [(4, .br 19 3 [(5, .br 9 5
    [(4, .br 21 3 [(5, .mn 12 11 7 6)])])])])])])])]
  ),
  (10,
    [
      ((6, 0), 3), ((8, 0), 9), ((5, 2), 2), ((5, 0), 8), ((3, 2), 2), ((3, 1), 1),
      ((4, 0), 7), ((3, 0), 6), ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2),
      ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (3, 0), (9, 4), (2, 2), (8, 5), (2, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0),
      (2, 2), (1, 1), (0, 0)
    ],
    .br 8 3 [(1, .br 10 3 [(2, .br 17 3 [(4, .br 7 6 [(7, .mn 7 7 5 5), (8, .br 19 2 [(7, .br 9
    5 [(4, .br 11 3 [(5, .mn 16 16 13 12), (9, .br 11 4 [(7, .br 13 4 [(2, .mn 26 25 10 8), (10,
    .br 13 5 [(5, .mn 26 25 10 8), (9, .mn 13 13 5 5)])]), (8, .mn 15 15 7 7), (10, .br 13 4
    [(2, .br 17 7 [(5, .mn 10 10 5 5), (9, .mn 27 27 16 16)])])]), (10, .br 11 4 [(7, .br 19 4
    [(7, .mn 10 10 5 5), (8, .br 13 4 [(2, .br 27 21 [(2, .mn 27 26 16 15)])])]), (8, .mn 16 17
    7 7)])]), (10, .br 11 3 [(5, .br 15 4 [(7, .mn 27 28 5 5), (8, .mn 21 20 12 11)]), (9, .br
    11 4 [(7, .br 13 4 [(2, .mn 27 28 5 5)]), (8, .mn 15 15 7 7)])])]), (8, .mn 12 12 7 7), (10,
    .br 9 5 [(4, .br 9 7 [(4, .br 11 3 [(5, .mn 16 17 7 7), (9, .br 13 4 [(2, .br 19 3 [(5, .mn
    27 27 16 16), (9, .br 11 4 [(7, .mn 27 26 15 13), (8, .mn 15 15 7 7), (10, .mn 26 25 10
    8)])])])])])])]), (10, .br 26 7 [(5, .mn 14 14 12 11), (9, .br 19 2 [(7, .br 9 5 [(4, .br 11
    3 [(5, .mn 16 16 13 12), (9, .br 13 4 [(2, .br 11 4 [(7, .mn 26 25 10 8), (8, .mn 16 17 13
    13), (10, .mn 16 17 7 7)])])])]), (8, .br 9 7 [(4, .br 27 13 [(2, .br 11 3 [(5, .mn 13 13 12
    12), (9, .mn 13 13 12 12)])])]), (10, .mn 12 12 7 7)])])]), (10, .br 7 6 [(7, .mn 7 7 5 5),
    (8, .br 19 2 [(7, .br 11 3 [(5, .br 9 5 [(4, .mn 16 16 13 12), (10, .br 15 4 [(7, .mn 27 28
    5 5), (8, .br 23 14 [(2, .br 17 4 [(7, .mn 15 14 13 12), (8, .mn 9 9 7 7)])])])]), (9, .br
    13 4 [(2, .br 11 4 [(7, .mn 27 28 5 5), (8, .br 9 5 [(4, .mn 16 17 7 7), (10, .br 17 4 [(7,
    .mn 15 15 7 7), (8, .mn 9 9 7 7)])])])])]), (8, .mn 12 12 7 7)])])]), (10, .br 17 3 [(4, .br
    7 6 [(7, .mn 7 7 5 5), (8, .br 19 2 [(7, .br 9 5 [(4, .br 11 3 [(5, .mn 16 16 13 12), (9,
    .br 11 4 [(7, .br 13 4 [(2, .mn 26 25 19 17), (10, .br 10 4 [(5, .mn 26 25 10 8), (9, .mn 13
    13 5 5)])]), (8, .mn 15 15 7 7)])])]), (8, .mn 12 12 7 7)])])])]), (10, .br 10 3 [(2, .br 17
    3 [(4, .br 7 6 [(7, .mn 7 7 5 5), (8, .br 19 2 [(7, .br 9 5 [(4, .br 11 3 [(5, .mn 16 16 13
    12), (9, .br 11 4 [(7, .br 13 4 [(2, .mn 26 25 10 8)]), (8, .mn 15 15 7 7)])])]), (8, .br 9
    7 [(4, .br 11 3 [(5, .mn 16 17 7 7), (9, .br 11 4 [(7, .br 13 4 [(2, .mn 24 25 7 7)]), (8,
    .mn 15 15 7 7)])])])])])])])]
  ),
  (10,
    [
      ((8, 0), 9), ((5, 2), 2), ((5, 0), 8), ((3, 2), 2), ((3, 1), 1), ((4, 0), 7),
      ((3, 0), 6), ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (9, 4), (2, 2), (8, 5), (2, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2),
      (1, 1), (0, 0)
    ],
    .br 4 3 [(0, .mn 4 4 0 1), (3, .cut 2), (10, .br 8 3 [(1, .br 10 3 [(2, .br 17 3 [(4, .br 7
    6 [(7, .mn 7 7 5 5), (8, .br 19 2 [(7, .br 9 5 [(4, .br 6 4 [(1, .br 11 3 [(5, .mn 16 16 13
    12), (9, .br 11 4 [(7, .br 13 4 [(2, .mn 26 25 10 8)]), (8, .mn 15 15 7 7)])])])]), (8, .mn
    12 12 7 7)])])])])])]
  ),
  (10,
    [
      ((5, 2), 9), ((5, 0), 8), ((3, 2), 2), ((3, 1), 1), ((4, 0), 7), ((3, 0), 6),
      ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (9, 2), (8, 5), (2, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2), (1, 1),
      (0, 0)
    ],
    .br 4 3 [(0, .mn 4 4 0 1), (3, .br 8 3 [(1, .br 21 3 [(5, .br 15 3 [(5, .mn 12 11 7 6), (10,
    .br 17 3 [(4, .br 7 6 [(7, .mn 7 7 5 5), (8, .br 19 2 [(7, .br 9 5 [(4, .br 11 3 [(5, .mn 16
    16 13 12), (10, .br 11 4 [(7, .br 13 4 [(2, .mn 26 25 19 17), (9, .mn 26 25 19 17)]), (8,
    .mn 15 15 7 7)])])]), (8, .mn 12 12 7 7)])])])]), (10, .br 15 3 [(5, .br 19 2 [(7, .mn 7 7 5
    5), (8, .br 17 3 [(4, .br 11 3 [(5, .mn 15 15 7 7), (10, .br 9 7 [(4, .br 11 4 [(7, .mn 19
    18 12 11), (8, .mn 16 17 7 7)])])])])]), (10, .mn 12 11 7 6)])]), (10, .br 11 3 [(5, .br 15
    3 [(5, .br 19 2 [(7, .mn 7 7 5 5), (8, .br 17 3 [(4, .mn 15 15 7 7)])])])])]), (10, .br 8 3
    [(1, .br 11 3 [(5, .br 15 3 [(5, .br 19 2 [(7, .mn 7 7 5 5), (8, .br 17 3 [(4, .mn 15 15 7
    7)])])])])])]
  ),
  (8,
    [
      ((3, 2), 2), ((3, 1), 1), ((4, 0), 7), ((3, 0), 6), ((2, 0), 5), ((1, 1), 4),
      ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (2, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2), (1, 1), (0, 0)
    ],
    .br 15 2 [(7, .br 19 2 [(7, .cut 0), (8, .cut 1)]), (8, .br 21 2 [(2, .br 15 3 [(5, .br 8 3
    [(1, .mn 12 11 7 6), (9, .br 19 2 [(7, .mn 7 7 5 5), (8, .br 17 3 [(4, .br 11 3 [(5, .mn 15
    14 13 12), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3 [(2, .br 9 7 [(4, .br 8 4 [(0, .mn
    12 11 7 6), (3, .mn 12 11 7 6), (6, .mn 12 11 7 6)])])])])]), (10, .br 4 3 [(0, .mn 4 4 0
    1), (3, .br 10 3 [(2, .br 11 3 [(5, .br 8 4 [(0, .mn 12 11 7 6), (3, .mn 12 11 7 6), (6, .mn
    12 11 7 6)])])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3 [(2, .br 11 3 [(5, .br 17
    3 [(4, .br 8 4 [(0, .mn 12 11 7 6), (3, .mn 12 11 7 6), (6, .mn 12 11 7 6)])])])])])])]),
    (9, .cut 3)]), (9, .cut 4)])]
  ),
  (9,
    [
      ((5, 1), 7), ((5, 0), 7), ((3, 2), 8), ((3, 1), 1), ((4, 0), 7), ((3, 0), 6),
      ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (7, 5), (7, 5), (8, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2), (1, 1),
      (0, 0)
    ],
    .br 4 3 [(0, .mn 4 4 0 1), (3, .br 7 3 [(5, .br 11 3 [(5, .mn 7 7 5 5), (9, .br 19 4 [(7,
    .mn 7 7 5 5), (10, .br 8 3 [(1, .br 17 3 [(4, .br 11 4 [(7, .br 19 5 [(5, .mn 14 15 5 5),
    (9, .br 11 9 [(4, .br 21 2 [(2, .br 13 4 [(2, .mn 13 13 5 5), (8, .mn 13 13 5 5)]), (8, .br
    13 4 [(2, .mn 13 13 5 5), (8, .mn 13 13 5 5)])])])]), (10, .mn 16 17 7 7)])])])])]), (9, .br
    8 3 [(1, .br 17 3 [(4, .br 11 3 [(5, .mn 19 19 5 5), (9, .br 7 4 [(7, .br 9 4 [(7, .mn 7 7 5
    5), (10, .br 13 4 [(2, .br 21 2 [(2, .mn 13 13 5 5), (8, .br 10 3 [(2, .mn 25 26 5 5), (8,
    .br 19 5 [(5, .mn 13 13 5 5), (9, .mn 13 13 5 5)])])]), (8, .mn 12 11 7 6)])]), (10, .br 7 5
    [(5, .mn 7 7 5 5), (9, .br 9 4 [(7, .mn 7 7 5 5), (10, .br 13 4 [(2, .br 21 2 [(2, .mn 13 13
    5 5), (8, .mn 13 13 5 5)]), (8, .mn 12 11 7 6)])])])]), (10, .br 7 4 [(7, .br 9 4 [(7, .br
    11 4 [(7, .br 19 4 [(7, .mn 7 7 5 5)])])])])]), (10, .br 7 4 [(7, .br 11 3 [(5, .mn 7 7 5
    5), (9, .br 9 4 [(7, .mn 7 7 5 5)])])])]), (10, .br 17 3 [(4, .br 11 3 [(5, .mn 19 19 5 5),
    (9, .br 7 4 [(7, .br 9 4 [(7, .mn 7 7 5 5)])])])])])]), (9, .br 11 3 [(5, .br 17 3 [(4, .mn
    19 19 5 5), (10, .br 21 2 [(2, .mn 13 13 5 5), (8, .br 8 3 [(1, .br 10 3 [(2, .mn 10 10 5
    5), (8, .br 7 3 [(5, .mn 7 7 5 5)])])])])]), (10, .br 8 3 [(1, .br 17 3 [(4, .br 6 4 [(1,
    .br 11 4 [(7, .br 19 4 [(7, .mn 19 19 5 5)])])])])])])]
  ),
  (10,
    [
      ((6, 0), 3), ((5, 1), 9), ((5, 0), 7), ((3, 2), 8), ((3, 1), 1), ((4, 0), 7),
      ((3, 0), 6), ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (3, 0), (9, 5), (7, 5), (8, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2),
      (1, 1), (0, 0)
    ],
    .br 7 3 [(5, .br 8 3 [(1, .br 11 3 [(5, .br 21 2 [(2, .mn 12 11 7 6), (8, .mn 12 11 7 6),
    (10, .br 17 3 [(4, .br 19 3 [(5, .br 9 5 [(4, .br 21 3 [(5, .mn 12 11 7 6)])])])])]), (10,
    .br 17 3 [(4, .br 9 5 [(4, .br 7 6 [(7, .mn 7 7 5 5), (9, .br 21 2 [(2, .mn 12 12 7 7), (8,
    .mn 12 12 7 7)])])])])]), (10, .br 11 3 [(5, .br 17 3 [(4, .br 19 3 [(5, .br 21 2 [(2, .mn
    13 13 5 5), (8, .mn 13 13 5 5)])])])])]), (10, .br 8 3 [(1, .br 17 3 [(4, .br 21 2 [(2, .br
    11 3 [(5, .br 19 3 [(5, .mn 13 13 5 5), (10, .br 11 9 [(4, .br 9 4 [(7, .mn 21 21 5 5), (9,
    .br 18 6 [(2, .mn 13 13 5 5), (8, .mn 19 19 12 12)])])])]), (10, .br 10 3 [(2, .br 25 8 [(4,
    .br 19 3 [(5, .br 9 4 [(7, .mn 10 10 5 5), (9, .br 7 4 [(7, .br 13 4 [(2, .mn 12 12 7 7),
    (8, .mn 12 11 7 6)]), (9, .mn 15 15 7 7)])]), (10, .br 13 4 [(2, .mn 13 13 5 5), (8, .br 7 4
    [(7, .mn 12 11 7 6), (9, .mn 12 11 7 6)])])])]), (8, .br 19 3 [(5, .br 19 11 [(4, .br 13 4
    [(2, .mn 13 13 5 5), (8, .br 7 4 [(7, .mn 12 11 7 6), (9, .mn 19 18 12 11)])])]), (10, .br
    13 4 [(2, .mn 13 13 5 5), (8, .br 7 4 [(7, .mn 12 11 7 6), (9, .mn 12 11 7 6)])])])])]), (8,
    .br 11 3 [(5, .br 11 9 [(4, .br 10 3 [(2, .br 19 3 [(5, .br 23 4 [(2, .mn 12 11 10 9), (8,
    .br 9 4 [(7, .mn 27 26 15 13), (9, .mn 12 12 10 10)])]), (10, .br 23 4 [(2, .mn 13 13 5 5),
    (8, .br 7 4 [(7, .mn 14 14 12 11), (9, .mn 12 11 7 6)])])]), (8, .br 19 3 [(5, .br 23 4 [(2,
    .mn 19 18 12 11), (8, .br 9 4 [(7, .mn 27 26 15 13), (9, .mn 12 12 10 10)])]), (10, .br 23 4
    [(2, .mn 13 13 5 5), (8, .br 7 4 [(7, .mn 14 14 12 11), (9, .mn 12 11 7 6)])])])])]), (10,
    .br 10 3 [(2, .br 25 8 [(4, .br 19 3 [(5, .br 9 4 [(7, .mn 10 10 5 5), (9, .br 7 4 [(7, .br
    13 4 [(2, .mn 12 12 7 7), (8, .mn 12 11 7 6)]), (9, .mn 15 15 7 7)])]), (10, .br 7 4 [(7,
    .br 9 4 [(7, .mn 7 7 5 5), (9, .br 13 4 [(2, .mn 12 12 7 7), (8, .mn 12 11 7 6)])]), (9, .br
    9 4 [(7, .mn 7 7 5 5), (9, .mn 15 15 7 7)])])])]), (8, .br 19 3 [(5, .br 19 11 [(4, .br 7 4
    [(7, .br 9 4 [(7, .mn 7 7 5 5), (9, .br 13 4 [(2, .mn 12 12 7 7), (8, .mn 12 11 7 6)])]),
    (9, .br 9 4 [(7, .mn 15 15 7 7), (9, .mn 15 15 7 7)])])]), (10, .br 7 4 [(7, .br 9 4 [(7,
    .mn 7 7 5 5), (9, .br 9 5 [(4, .br 13 4 [(2, .mn 12 12 7 7), (8, .mn 12 11 7 6)])])]), (9,
    .br 11 5 [(4, .br 9 4 [(7, .mn 7 7 5 5), (9, .mn 15 15 7 7)])])])])])])])])])]
  ),
  (11,
    [
      ((8, 0), 10), ((6, 0), 3), ((5, 0), 9), ((3, 2), 8), ((3, 1), 1), ((4, 0), 7),
      ((3, 0), 6), ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (10, 4), (3, 0), (9, 5), (8, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2),
      (1, 1), (0, 0)
    ],
    .br 8 3 [(1, .br 17 3 [(4, .br 19 2 [(7, .br 21 2 [(2, .br 11 3 [(5, .br 11 9 [(4, .br 15 3
    [(5, .mn 15 14 13 12), (10, .br 7 4 [(7, .mn 7 7 5 5), (9, .mn 15 14 13 12)])])]), (10, .br
    15 3 [(5, .br 7 4 [(7, .br 11 5 [(4, .br 9 4 [(7, .mn 7 7 5 5), (9, .mn 14 15 5 5)])]), (9,
    .mn 7 7 5 5)]), (10, .br 10 3 [(2, .br 25 8 [(4, .br 7 4 [(7, .br 9 4 [(7, .mn 7 7 5 5), (9,
    .br 13 4 [(2, .mn 26 25 7 5), (8, .mn 12 11 7 6)])]), (9, .br 9 4 [(7, .mn 7 7 5 5), (9, .mn
    15 15 7 7)])])]), (8, .br 7 4 [(7, .br 11 5 [(4, .br 9 4 [(7, .mn 7 7 5 5), (9, .br 13 4
    [(2, .mn 26 25 7 5), (8, .mn 12 11 7 6)])])]), (9, .br 9 4 [(7, .mn 7 7 5 5), (9, .mn 15 15
    7 7)])])])])]), (8, .br 11 3 [(5, .br 11 9 [(4, .br 15 3 [(5, .mn 19 19 5 5), (10, .br 7 4
    [(7, .mn 7 7 5 5), (9, .br 9 4 [(7, .mn 7 7 5 5), (9, .mn 15 15 7 7)])])])]), (10, .br 10 3
    [(2, .br 25 8 [(4, .br 15 3 [(5, .br 7 4 [(7, .br 9 4 [(7, .mn 7 7 5 5), (9, .mn 14 15 5
    5)]), (9, .mn 7 7 5 5)]), (10, .br 7 4 [(7, .br 9 4 [(7, .mn 7 7 5 5), (9, .br 13 4 [(2, .mn
    25 25 15 14), (8, .mn 12 11 7 6)])]), (9, .br 9 4 [(7, .mn 7 7 5 5), (9, .mn 15 15 7
    7)])])])]), (8, .br 15 3 [(5, .br 7 4 [(7, .br 11 5 [(4, .br 9 4 [(7, .mn 7 7 5 5), (9, .mn
    10 10 5 5)])]), (9, .mn 7 7 5 5)]), (10, .br 7 4 [(7, .br 11 5 [(4, .br 9 4 [(7, .mn 7 7 5
    5), (9, .br 13 4 [(2, .mn 25 25 15 14), (8, .mn 12 11 7 6)])])]), (9, .br 9 4 [(7, .mn 7 7 5
    5), (9, .mn 15 15 7 7)])])])])])]), (9, .br 21 2 [(2, .br 15 3 [(5, .br 11 3 [(5, .mn 15 14
    13 12), (10, .br 9 4 [(7, .mn 21 21 5 5), (9, .br 9 7 [(4, .br 7 4 [(7, .mn 26 25 14 13),
    (9, .mn 15 15 7 7)])])])]), (10, .br 10 3 [(2, .br 25 10 [(4, .br 11 3 [(5, .br 18 6 [(2,
    .mn 13 13 12 12), (8, .br 7 4 [(7, .mn 13 13 5 5), (9, .mn 12 11 7 6)])]), (10, .br 13 4
    [(2, .mn 13 13 12 12), (8, .br 7 4 [(7, .mn 12 11 7 6), (9, .mn 12 11 7 6)])])])]), (8, .br
    11 3 [(5, .br 9 4 [(7, .mn 10 10 5 5), (9, .br 9 7 [(4, .br 7 4 [(7, .mn 15 15 7 7), (9, .mn
    15 15 7 7)])])]), (10, .br 13 4 [(2, .mn 13 13 12 12), (8, .br 7 4 [(7, .mn 12 11 7 6), (9,
    .mn 12 11 7 6)])])])])]), (8, .br 10 3 [(2, .br 25 10 [(4, .br 11 3 [(5, .br 15 3 [(5, .mn
    15 15 10 10), (10, .br 23 4 [(2, .mn 13 13 12 12), (8, .br 7 4 [(7, .mn 14 14 12 11), (9,
    .mn 12 11 7 6)])])]), (10, .br 15 3 [(5, .br 13 4 [(2, .mn 12 11 10 9), (8, .br 7 4 [(7, .mn
    12 11 7 6), (9, .br 9 4 [(7, .mn 15 14 13 12), (9, .mn 12 12 7 7)])])]), (10, .br 7 4 [(7,
    .br 9 4 [(7, .mn 7 7 5 5), (9, .br 13 4 [(2, .mn 12 12 7 7), (8, .mn 12 11 7 6)])]), (9, .br
    9 4 [(7, .mn 7 7 5 5), (9, .mn 15 15 7 7)])])])])]), (8, .br 11 3 [(5, .br 15 3 [(5, .mn 19
    19 15 15), (10, .br 9 4 [(7, .mn 10 10 5 5), (9, .br 9 7 [(4, .br 7 4 [(7, .mn 15 15 7 7),
    (9, .mn 15 15 7 7)])])])]), (10, .br 15 3 [(5, .br 7 4 [(7, .br 11 5 [(4, .br 9 4 [(7, .mn 7
    7 5 5), (9, .br 13 4 [(2, .mn 12 11 10 9), (8, .mn 12 11 7 6)])])]), (9, .br 9 4 [(7, .mn 21
    21 5 5), (9, .mn 15 15 7 7)])]), (10, .br 7 4 [(7, .br 11 5 [(4, .br 9 4 [(7, .mn 7 7 5 5),
    (9, .br 13 4 [(2, .mn 12 12 7 7), (8, .mn 12 11 7 6)])])]), (9, .br 9 4 [(7, .mn 7 7 5 5),
    (9, .mn 15 15 7 7)])])])])])])])])]
  ),
  (10,
    [
      ((6, 0), 3), ((5, 0), 9), ((3, 2), 8), ((3, 1), 1), ((4, 0), 7), ((3, 0), 6),
      ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (3, 0), (9, 5), (8, 2), (1, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2), (1, 1),
      (0, 0)
    ],
    .br 7 3 [(5, .br 8 3 [(1, .br 15 3 [(5, .br 21 2 [(2, .mn 12 11 7 6), (8, .mn 12 11 7 6),
    (10, .br 19 2 [(7, .mn 7 7 5 5), (9, .br 11 3 [(5, .br 17 3 [(4, .mn 15 15 7 7)])])])]),
    (10, .br 17 3 [(4, .br 7 6 [(7, .mn 7 7 5 5), (9, .br 21 2 [(2, .br 19 2 [(7, .br 9 5 [(4,
    .br 11 3 [(5, .mn 16 16 13 12), (10, .br 11 4 [(7, .br 13 4 [(2, .mn 26 25 19 17), (8, .mn
    26 25 19 17)]), (9, .mn 15 15 7 7)])])]), (9, .mn 12 12 7 7)]), (8, .br 19 2 [(7, .br 9 5
    [(4, .br 11 3 [(5, .mn 16 16 13 12), (10, .br 11 4 [(7, .br 13 4 [(2, .mn 26 25 19 17), (8,
    .mn 26 25 19 17)]), (9, .mn 15 15 7 7)])])]), (9, .mn 12 12 7 7)])])])])]), (10, .br 11 3
    [(5, .br 15 3 [(5, .br 19 2 [(7, .mn 7 7 5 5), (9, .br 17 3 [(4, .mn 15 15 7 7)])])])])]),
    (10, .cut 8)]
  ),
  (9,
    [
      ((5, 0), 7), ((3, 2), 2), ((3, 1), 8), ((4, 0), 7), ((3, 0), 6), ((2, 0), 5),
      ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (7, 5), (2, 2), (8, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2), (1, 1), (0, 0)
    ],
    .br 19 2 [(7, .br 21 2 [(2, .br 11 3 [(5, .br 17 3 [(4, .mn 9 9 7 7), (9, .br 17 4 [(7, .mn
    9 9 7 7), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3 [(2, .br 12 3 [(0, .mn 6 6 0 1), (3,
    .br 8 3 [(1, .mn 12 11 7 6), (8, .mn 12 11 7 6)]), (6, .mn 12 11 7 6)])])])])]), (9, .br 17
    3 [(4, .br 19 4 [(7, .mn 9 9 7 7), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3 [(2, .br 5 3
    [(4, .br 13 4 [(2, .mn 13 13 5 5)])])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3
    [(2, .br 11 4 [(7, .br 19 4 [(7, .br 12 3 [(0, .mn 6 6 0 1), (3, .br 8 3 [(1, .mn 12 12 7
    7), (8, .mn 12 12 7 7)]), (6, .mn 12 12 7 7)])])])])])])]), (9, .br 11 3 [(5, .br 17 3 [(4,
    .mn 9 9 7 7), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 5 3 [(4, .mn 7 7 5 5), (10, .br 21 3
    [(5, .br 5 4 [(7, .mn 7 7 5 5)])])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 17 3 [(4,
    .br 5 3 [(4, .br 11 4 [(7, .br 19 4 [(7, .mn 7 7 5 5)])])])])])])]), (9, .br 21 2 [(2, .br
    11 3 [(5, .br 19 3 [(5, .br 17 3 [(4, .mn 26 26 7 6), (10, .br 4 3 [(0, .mn 4 4 0 1), (3,
    .br 10 3 [(2, .br 12 3 [(0, .mn 6 6 0 1), (3, .br 8 3 [(1, .mn 12 11 7 6), (8, .mn 12 11 7
    6)]), (6, .mn 12 11 7 6)])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3 [(2, .br 17 3
    [(4, .br 12 3 [(0, .mn 6 6 0 1), (3, .br 8 3 [(1, .mn 12 11 7 6), (8, .mn 12 11 7 6)]), (6,
    .mn 12 11 7 6)])])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3 [(2, .br 17 3 [(4,
    .br 5 3 [(4, .br 9 5 [(4, .br 7 6 [(7, .mn 7 7 5 5), (9, .br 12 3 [(0, .mn 6 6 0 1), (3, .br
    8 3 [(1, .mn 12 12 7 7), (8, .mn 12 12 7 7)]), (6, .mn 12 12 7 7)])])])])])])])]), (10, .br
    4 3 [(0, .mn 4 4 0 1), (3, .br 11 3 [(5, .br 17 3 [(4, .br 5 3 [(4, .br 19 3 [(5, .br 9 5
    [(4, .br 21 3 [(5, .mn 13 13 5 5)])])])])])])])])]
  ),
  (10,
    [
      ((5, 2), 2), ((5, 0), 9), ((3, 2), 2), ((3, 1), 8), ((4, 0), 7), ((3, 0), 6),
      ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2), ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (2, 2), (9, 5), (2, 2), (8, 1), (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2), (1, 1),
      (0, 0)
    ],
    .br 15 3 [(5, .br 17 3 [(4, .br 11 3 [(5, .br 19 2 [(7, .mn 26 26 7 6), (9, .mn 15 14 13
    12), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3 [(2, .br 12 3 [(0, .mn 6 6 0 1), (3, .br 8
    3 [(1, .mn 12 11 7 6), (8, .mn 12 11 7 6)]), (6, .mn 12 11 7 6)])])])]), (10, .br 4 3 [(0,
    .mn 4 4 0 1), (3, .br 10 3 [(2, .br 12 3 [(0, .mn 6 6 0 1), (3, .br 8 3 [(1, .mn 12 11 7 6),
    (8, .mn 12 11 7 6)]), (6, .mn 12 11 7 6)])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10
    3 [(2, .br 11 3 [(5, .br 12 3 [(0, .mn 6 6 0 1), (3, .br 8 3 [(1, .mn 12 11 7 6), (8, .mn 12
    11 7 6)]), (6, .mn 12 11 7 6)])])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 10 3 [(2,
    .br 5 3 [(4, .br 17 3 [(4, .br 7 6 [(7, .mn 7 7 5 5), (9, .br 19 2 [(7, .br 9 5 [(4, .br 11
    3 [(5, .br 12 3 [(0, .mn 6 6 0 1), (3, .mn 16 16 13 12), (6, .br 8 3 [(1, .mn 16 16 13 12),
    (8, .mn 16 16 13 12)])]), (10, .br 11 4 [(7, .br 13 4 [(2, .mn 26 25 10 8)]), (9, .mn 15 15
    7 7)])])]), (9, .br 9 7 [(4, .br 12 3 [(0, .mn 6 6 0 1), (3, .br 8 3 [(1, .mn 12 12 7 7),
    (8, .mn 12 12 7 7)]), (6, .mn 12 12 7 7)])])])])])])])])]
  ),
  (8,
    [
      ((4, 0), 7), ((3, 0), 6), ((2, 0), 5), ((1, 1), 4), ((1, 0), 3), ((0, 2), 2),
      ((0, 1), 1), ((0, 0), 0)
    ],
    [
      (7, 5), (6, 0), (5, 4), (4, 3), (3, 0), (2, 2), (1, 1), (0, 0)
    ],
    .br 3 2 [(1, .br 7 2 [(2, .cut 5), (8, .br 15 2 [(7, .br 19 2 [(7, .cut 6), (9, .br 4 3 [(0,
    .mn 4 4 0 1), (3, .cut 7), (10, .br 8 3 [(1, .br 11 3 [(5, .br 17 3 [(4, .br 7 3 [(5, .br 21
    2 [(2, .mn 12 11 7 6), (8, .mn 12 11 7 6)])])])])])])]), (9, .br 4 3 [(0, .mn 4 4 0 1), (3,
    .cut 9), (10, .br 8 3 [(1, .br 11 3 [(5, .br 7 3 [(5, .br 15 3 [(5, .br 19 2 [(7, .mn 7 7 5
    5), (9, .br 21 2 [(2, .mn 12 11 7 6), (8, .mn 12 11 7 6)])])])])])])])])]), (8, .br 7 2 [(2,
    .br 15 2 [(7, .cut 10), (9, .br 21 2 [(2, .cut 11), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br
    11 3 [(5, .br 5 3 [(4, .br 15 3 [(5, .br 19 2 [(7, .mn 7 7 5 5), (9, .br 17 3 [(4, .mn 15 15
    7 7)])])])])])])])]), (9, .br 15 2 [(7, .br 19 2 [(7, .br 11 3 [(5, .br 17 3 [(4, .mn 19 19
    11 11), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 7 3 [(5, .br 5 3 [(4, .mn 7 7 5 5), (10, .br
    5 4 [(7, .mn 7 7 5 5)])])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 17 3 [(4, .br 5 3
    [(4, .br 11 4 [(7, .br 19 4 [(7, .mn 19 19 5 5)])])])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1),
    (3, .br 11 3 [(5, .br 17 3 [(4, .br 5 3 [(4, .br 7 3 [(5, .br 19 3 [(5, .br 21 2 [(2, .mn 13
    13 5 5), (9, .mn 13 13 5 5)])])])])])])])]), (10, .br 4 3 [(0, .mn 4 4 0 1), (3, .br 11 3
    [(5, .br 5 3 [(4, .br 7 3 [(5, .br 15 3 [(5, .br 19 2 [(7, .mn 7 7 5 5), (10, .br 17 3 [(4,
    .mn 15 15 7 7)])])])])])])])])])]
  )
]

private def wal21Top : OstTree :=
  .br 1 0 [(1, .br 15 0 [(2, .br 2 1 [(0, .mn 2 2 0 1), (3, .br 11 1 [(4, .br 15 1 [(5, .br 4 2
  [(0, .mn 4 3 0 0), (6, .br 11 2 [(7, .cut 12)])])])])])])]


/-! ### Part 4: Ostrowski-Base Kernel-Verified Refutation Framework -/

private def lookupBase {n S : ℕ} (qBase : List (Fin n × Fin S)) (q : Fin n) : Option (Fin S) :=
  match qBase with
  | [] => none
  | (q', s) :: rest => if q' == q then some s else lookupBase rest q

private def MatchesBase {n S : ℕ} (bRel : Fin n → Fin S → Prop)
    (qBase : List (Fin n × Fin S)) : Prop :=
  ∀ e ∈ qBase, bRel e.1 e.2

private def BaseBound {n S : ℕ} (k : ℕ) (qBase : List (Fin n × Fin S)) : Prop :=
  ∀ e ∈ qBase, e.1.val < k

private theorem lookupBase_sound {n S : ℕ} {bRel : Fin n → Fin S → Prop}
    {qBase : List (Fin n × Fin S)} (hb : MatchesBase bRel qBase)
    {q : Fin n} {s : Fin S} (hl : lookupBase qBase q = some s) : bRel q s := by
  induction qBase with
  | nil => simp [lookupBase] at hl
  | cons hd rest ih =>
    rcases hd with ⟨q', s'⟩
    simp only [lookupBase] at hl
    split_ifs at hl with hq
    · simp only [beq_iff_eq] at hq; subst hq
      have hs : s' = s := Option.some.inj hl
      subst hs
      exact hb (q', s') (by simp)
    · exact ih (fun e he ↦ hb e (by simp [he])) hl

private theorem matchesBase_swap {n S : ℕ} {bRel : Fin n → Fin S → Prop}
    {k : ℕ} {qBase : List (Fin n × Fin S)} (hb : MatchesBase bRel qBase)
    (hbnd : BaseBound k qBase) {r kFin : Fin n} (hr : k ≤ r.val) (hk : kFin.val = k) :
    MatchesBase (fun q s ↦ bRel ((Equiv.swap r kFin).symm q) s) qBase := by
  intro e he
  have hlt := hbnd e he
  have h1 : e.1 ≠ r := fun h ↦ by subst h; omega
  have h2 : e.1 ≠ kFin := fun h ↦ by subst h; omega
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact hb e he

private def lookupOstChild (rVal : ℕ) : List (ℕ × OstTree) → Option OstTree
  | [] => none
  | (key, sub) :: rest => if key == rVal then some sub else lookupOstChild rVal rest

private def OstCutSound {n c S b : ℕ} [NeZero n]
    (B : PartialDFA (Fin (c + 1)) (Fin S))
    (dict : List (List (Fin (c + 1)) × Fin b))
    (cuts : List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S))) : Prop :=
  ∀ entry ∈ cuts,
    ∀ (M : PartialDFAO (Fin (c + 1)) (Fin n) (Fin b)) (bRel : Fin n → Fin S → Prop),
      M.start = 0 → M.HasLeadingZeroLoop 0 →
      SatisfiesOstrowskiBaseEncoding M B bRel → MatchesDictionary M dict →
      MatchesFixed M entry.2.1 → MatchesBase bRel entry.2.2 → False

private def checkOstTree (n c S : ℕ) [NeZero n] {b : ℕ}
    (B : PartialDFA (Fin (c + 1)) (Fin S))
    (dict : List (List (Fin (c + 1)) × Fin b))
    (cuts : List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S)))
    (fuel : ℕ) (k : ℕ) (fixed : List ((Fin n × Fin (c + 1)) × Fin n))
    (qBase : List (Fin n × Fin S)) (t : OstTree) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match t with
    | .mn i1 l1 i2 l2 =>
      match dict[i1]?, dict[i2]? with
      | some (w1, o1), some (w2, o2) =>
        (o1 != o2) && (w1.drop l1 == w2.drop l2) &&
        match evalFixed fixed 0 (w1.take l1), evalFixed fixed 0 (w2.take l2) with
        | some q1, some q2 => q1 == q2
        | _, _ => false
      | _, _ => false
    | .sl q a =>
      if hq : q < n then
        if ha : a < c + 1 then
          (q != 0 || 1 ≤ a) && (lookupFixed fixed ⟨q, hq⟩ ⟨a, ha⟩ == some ⟨q, hq⟩)
        else false
      else false
    | .bs i1 l1 i2 l2 =>
      match dict[i1]?, dict[i2]? with
      | some (w1, _), some (w2, _) =>
        match evalFixed fixed 0 (w1.take l1), evalFixed fixed 0 (w2.take l2) with
        | some q1, some q2 =>
          (q1 == q2) &&
          match B.eval (w1.take l1), B.eval (w2.take l2) with
          | some s1, some s2 => s1 != s2
          | _, _ => false
        | _, _ => false
      | _, _ => false
    | .cut idx =>
      match cuts[idx]? with
      | none => false
      | some (k', fx', qb') => (k == k') && (fixed == fx') && (qBase == qb')
    | .br i l ch =>
      match dict[i]? with
      | none => false
      | some (w, _) =>
        if hl : l < w.length then
          let a := w[l]
          match evalFixed fixed 0 (w.take l), B.eval (w.take (l + 1)) with
          | some q, some sNext =>
            if q.val < k then
              let limit := min (k + 1) n
              (List.finRange n).all fun r ↦
                if r.val < limit then
                  if (q.val != 0 || a.val != 0) && r == q then true
                  else if (match lookupBase qBase r with
                      | some sr => sr != sNext
                      | none => false)
                    then true
                  else match lookupOstChild r.val ch with
                    | none => false
                    | some sub =>
                      checkOstTree n c S B dict cuts fuel (max k (r.val + 1))
                        (((q, a), r) :: fixed) ((r, sNext) :: qBase) sub
                else true
            else false
          | _, _ => false
        else false

private theorem checkOstTree_sound {n c S b : ℕ} [NeZero n]
    {B : PartialDFA (Fin (c + 1)) (Fin S)}
    {dict : List (List (Fin (c + 1)) × Fin b)}
    (fuel : ℕ)
    (cuts : List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S)))
    (hcuts : OstCutSound B dict cuts)
    (t : OstTree) (k : ℕ) (hk1 : 1 ≤ k)
    (fixed : List ((Fin n × Fin (c + 1)) × Fin n))
    (qBase : List (Fin n × Fin S))
    (hfb : FixedBound k fixed) (hbb : BaseBound k qBase)
    (hchk : checkOstTree n c S B dict cuts fuel k fixed qBase t = true)
    (M : PartialDFAO (Fin (c + 1)) (Fin n) (Fin b)) (bRel : Fin n → Fin S → Prop)
    (hm0 : M.start = 0) (hloop : M.HasLeadingZeroLoop 0)
    (hb : SatisfiesOstrowskiBaseEncoding M B bRel)
    (hdict : MatchesDictionary M dict)
    (hfix : MatchesFixed M fixed) (hbase : MatchesBase bRel qBase) : False := by
  induction fuel generalizing t k fixed qBase M bRel with
  | zero => simp [checkOstTree] at hchk
  | succ fuel ih =>
    cases t with
    | mn i1 l1 i2 l2 =>
      simp only [checkOstTree] at hchk
      cases hd1 : dict[i1]? with
      | none => rw [hd1] at hchk; simp at hchk
      | some e1 =>
        cases hd2 : dict[i2]? with
        | none => rw [hd1, hd2] at hchk; simp at hchk
        | some e2 =>
          rcases e1 with ⟨w1, o1⟩; rcases e2 with ⟨w2, o2⟩
          rw [hd1, hd2] at hchk
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨hne_o, hdrop⟩, heq⟩
          cases hev1 : evalFixed fixed 0 (w1.take l1) with
          | none => rw [hev1] at heq; simp at heq
          | some q1 =>
            cases hev2 : evalFixed fixed 0 (w2.take l2) with
            | none => rw [hev1, hev2] at heq; simp at heq
            | some q2 =>
              rw [hev1, hev2] at heq; simp only [beq_iff_eq] at heq; subst heq
              have hm1 : M.eval (w1.take l1) = some q1 := by
                rw [partialDFAO_eval_eq_ost, hm0]; exact evalFixed_sound hfix hev1
              have hm2 : M.eval (w2.take l2) = some q1 := by
                rw [partialDFAO_eval_eq_ost, hm0]; exact evalFixed_sound hfix hev2
              have hcomp1 : M.compute w1 = some o1 := hdict (w1, o1) (List.mem_of_getElem? hd1)
              have hcomp2 : M.compute w2 = some o2 := hdict (w2, o2) (List.mem_of_getElem? hd2)
              have hcw : M.compute w1 = M.compute w2 := by
                rw [PartialDFAO.compute_def, PartialDFAO.compute_def]
                conv_lhs => rw [← List.take_append_drop l1 w1, PartialDFAO.eval_append, hm1]
                conv_rhs => rw [← List.take_append_drop l2 w2, PartialDFAO.eval_append, hm2,
                  ← hdrop]
              rw [hcomp1, hcomp2] at hcw
              exact hne_o (Option.some.inj hcw)
    | sl q a =>
      simp only [checkOstTree] at hchk
      split_ifs at hchk with hq ha
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
        beq_iff_eq] at hchk
      rcases hchk with ⟨hq_or_a, hstep⟩
      have htr := lookupFixed_sound hfix hstep
      rcases hq_or_a with hq0 | ha1
      · have hne : (⟨q, hq⟩ : Fin n) ≠ M.start := fun h ↦ by
          rw [hm0] at h; exact hq0 (congrArg Fin.val h)
        exact hb.no_nonstart_self_loop ⟨q, hq⟩ hne ⟨a, ha⟩ htr
      · by_cases hqm : (⟨q, hq⟩ : Fin n) = M.start
        · rw [hqm] at htr
          exact hb.no_start_nonzero_self_loop ⟨a, ha⟩ ha1 htr
        · exact hb.no_nonstart_self_loop ⟨q, hq⟩ hqm ⟨a, ha⟩ htr
    | bs i1 l1 i2 l2 =>
      simp only [checkOstTree] at hchk
      cases hd1 : dict[i1]? with
      | none => rw [hd1] at hchk; simp at hchk
      | some e1 =>
        cases hd2 : dict[i2]? with
        | none => rw [hd1, hd2] at hchk; simp at hchk
        | some e2 =>
          rcases e1 with ⟨w1, o1⟩; rcases e2 with ⟨w2, o2⟩
          rw [hd1, hd2] at hchk
          dsimp only at hchk
          cases hev1 : evalFixed fixed 0 (w1.take l1) with
          | none => rw [hev1] at hchk; simp at hchk
          | some q1 =>
            cases hev2 : evalFixed fixed 0 (w2.take l2) with
            | none => rw [hev1, hev2] at hchk; simp at hchk
            | some q2 =>
              rw [hev1, hev2] at hchk
              simp only [Bool.and_eq_true, beq_iff_eq] at hchk
              rcases hchk with ⟨rfl, hBeq⟩
              cases hB1 : B.eval (w1.take l1) with
              | none => rw [hB1] at hBeq; simp at hBeq
              | some s1 =>
                cases hB2 : B.eval (w2.take l2) with
                | none => rw [hB1, hB2] at hBeq; simp at hBeq
                | some s2 =>
                  rw [hB1, hB2] at hBeq
                  simp only [bne_iff_ne] at hBeq
                  have hm1 : M.eval (w1.take l1) = some q1 := by
                    rw [partialDFAO_eval_eq_ost, hm0]; exact evalFixed_sound hfix hev1
                  have hm2 : M.eval (w2.take l2) = some q1 := by
                    rw [partialDFAO_eval_eq_ost, hm0]; exact evalFixed_sound hfix hev2
                  rcases ostEvalSimulation hb hm1 with ⟨t1, hqt1, hBt1⟩
                  rcases ostEvalSimulation hb hm2 with ⟨t2, hqt2, hBt2⟩
                  have hs1 : t1 = s1 := Option.some.inj (hBt1.symm.trans hB1)
                  have hs2 : t2 = s2 := Option.some.inj (hBt2.symm.trans hB2)
                  subst hs1 hs2
                  exact hb.at_most_one_base q1 t1 t2 hBeq hqt1 hqt2
    | cut idx =>
      simp only [checkOstTree] at hchk
      cases hget : cuts[idx]? with
      | none => rw [hget] at hchk; simp at hchk
      | some entry =>
        rw [hget] at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
        exact hcuts entry (List.mem_of_getElem? hget) M bRel hm0 hloop hb hdict hfix hbase
    | br i l ch =>
      simp only [checkOstTree] at hchk
      cases hd : dict[i]? with
      | none => rw [hd] at hchk; simp at hchk
      | some e =>
        rcases e with ⟨w, o⟩
        rw [hd] at hchk
        dsimp only at hchk
        split_ifs at hchk with hl
        cases hev : evalFixed fixed 0 (w.take l) with
        | none => rw [hev] at hchk; simp at hchk
        | some q =>
          cases hBnext : B.eval (w.take (l + 1)) with
          | none => rw [hev, hBnext] at hchk; simp at hchk
          | some sNext =>
            rw [hev, hBnext] at hchk
            dsimp only at hchk
            split_ifs at hchk with hqk
            have hmq : M.eval (w.take l) = some q := by
              rw [partialDFAO_eval_eq_ost, hm0]; exact evalFixed_sound hfix hev
            have hcw : M.compute w = some o := hdict (w, o) (List.mem_of_getElem? hd)
            have hspl : w = w.take l ++ w[l] :: w.drop (l + 1) := by
              have := List.take_append_drop l w
              rw [List.drop_eq_getElem_cons hl] at this
              exact this.symm
            cases hstep : M.step q w[l] with
            | none =>
              rw [PartialDFAO.compute_def, hspl, PartialDFAO.eval_append, hmq,
                PartialDFAO.evalFrom_some_cons, hstep, PartialDFAO.evalFrom_none] at hcw
              simp at hcw
            | some r =>
              have hm_next : M.eval (w.take (l + 1)) = some r := by
                rw [List.take_succ_eq_append_getElem hl, PartialDFAO.eval_append, hmq,
                  PartialDFAO.evalFrom_some_cons, PartialDFAO.evalFrom_nil]
                exact hstep
              have hb_r_sNext : bRel r sNext := by
                rcases ostEvalSimulation hb hm_next with ⟨t, hrt, hBt⟩
                have ht : t = sNext := Option.some.inj (hBt.symm.trans hBnext)
                exact ht ▸ hrt
              by_cases hrk : r.val < k
              · have hr_all := List.all_eq_true.mp hchk r (List.mem_finRange r)
                have hr_lim : r.val < min (k + 1) n := lt_min (by omega) r.isLt
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_lim h] at hr_all
                by_cases hself : ((q.val != 0 || (w[l]).val != 0) && r == q) = true
                · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hself
                  rcases hself with ⟨hq_or_a, rfl⟩
                  rcases hq_or_a with hq0 | ha0
                  · have hne : r ≠ M.start := fun h ↦ by
                      rw [hm0] at h; exact hq0 (congrArg Fin.val h)
                    exact hb.no_nonstart_self_loop r hne w[l] hstep
                  · by_cases hrm : r = M.start
                    · rw [hrm] at hstep
                      exact hb.no_start_nonzero_self_loop w[l] (Nat.pos_of_ne_zero ha0) hstep
                    · exact hb.no_nonstart_self_loop r hrm w[l] hstep
                · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hself] at hr_all
                  by_cases hbase_bad :
                      (match lookupBase qBase r with
                        | some sr => sr != sNext
                        | none => false) = true
                  · cases hlb : lookupBase qBase r with
                    | none => rw [hlb] at hbase_bad; simp at hbase_bad
                    | some sr =>
                      rw [hlb] at hbase_bad
                      have hne : sr ≠ sNext := by simpa using hbase_bad
                      exact hb.at_most_one_base r sr sNext hne
                        (lookupBase_sound hbase hlb) hb_r_sNext
                  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbase_bad] at hr_all
                    cases hfind : lookupOstChild r.val ch with
                    | none => rw [hfind] at hr_all; simp at hr_all
                    | some sub =>
                      rw [hfind] at hr_all
                      have hmax : max k (r.val + 1) = k := max_eq_left (by omega)
                      rw [hmax] at hr_all
                      have hfb' : FixedBound k (((q, w[l]), r) :: fixed) := by
                        intro e' he'
                        rcases List.mem_cons.mp he' with rfl | he''
                        · exact ⟨hqk, hrk⟩
                        · exact hfb e' he''
                      have hbb' : BaseBound k ((r, sNext) :: qBase) := by
                        intro e' he'
                        rcases List.mem_cons.mp he' with rfl | he''
                        · exact hrk
                        · exact hbb e' he''
                      have hfix' : MatchesFixed M (((q, w[l]), r) :: fixed) := by
                        intro e' he'
                        rcases List.mem_cons.mp he' with rfl | he''
                        · exact hstep
                        · exact hfix e' he''
                      have hbase' : MatchesBase bRel ((r, sNext) :: qBase) := by
                        intro e' he'
                        rcases List.mem_cons.mp he' with rfl | he''
                        · exact hb_r_sNext
                        · exact hbase e' he''
                      exact ih sub k hk1 (((q, w[l]), r) :: fixed) ((r, sNext) :: qBase)
                        hfb' hbb' hr_all M bRel hm0 hloop hb hdict hfix' hbase'
              · have hk_lt_n : k < n := by have := r.isLt; omega
                let kFin : Fin n := ⟨k, hk_lt_n⟩
                have hkFin : kFin.val = k := rfl
                have hr_all := List.all_eq_true.mp hchk kFin (List.mem_finRange kFin)
                have hr_lim : kFin.val < min (k + 1) n := by
                  rw [hkFin]; exact lt_min (by omega) hk_lt_n
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_lim h] at hr_all
                have hnot_self : ¬ ((q.val != 0 || (w[l]).val != 0) && kFin == q) = true := by
                  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
                  intro _ heq
                  have := congrArg Fin.val heq
                  omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_self] at hr_all
                have hnot_base :
                    ¬ (match lookupBase qBase kFin with
                      | some sr => sr != sNext
                      | none => false) = true := by
                  cases hlb : lookupBase qBase kFin with
                  | none => simp
                  | some sr =>
                    exfalso
                    have hmem : ∃ e ∈ qBase, e.1 = kFin := by
                      clear hchk hr_all hnot_self
                      induction qBase with
                      | nil => simp [lookupBase] at hlb
                      | cons hd tl ihb =>
                        rcases hd with ⟨q', s'⟩
                        simp only [lookupBase] at hlb
                        split_ifs at hlb with hq'
                        · simp only [beq_iff_eq] at hq'; exact ⟨(q', s'), by simp, hq'⟩
                        · rcases ihb (fun e he ↦ hbb e (by simp [he]))
                            (fun e he ↦ hbase e (by simp [he])) hlb with ⟨e, he, hq1⟩
                          exact ⟨e, by simp [he], hq1⟩
                    rcases hmem with ⟨e, he, heq⟩
                    have := hbb e he
                    rw [heq] at this
                    omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_base] at hr_all
                cases hfind : lookupOstChild kFin.val ch with
                | none => rw [hfind] at hr_all; simp at hr_all
                | some sub =>
                  rw [hfind] at hr_all
                  have hmax : max k (kFin.val + 1) = k + 1 := by
                    rw [hkFin]; exact max_eq_right (by omega)
                  rw [hmax] at hr_all
                  let σ := Equiv.swap r kFin
                  let M' := permuteDFAO M σ
                  let bRel' : Fin n → Fin S → Prop := fun x s ↦ bRel (σ.symm x) s
                  have hm0' : M'.start = 0 := by
                    have h0_ne_r : (0 : Fin n) ≠ r := fun h ↦ by
                      have hv : (0 : Fin n).val = r.val := congrArg Fin.val h
                      rw [Fin.val_zero] at hv; omega
                    have h0_ne_k : (0 : Fin n) ≠ kFin := fun h ↦ by
                      have hv : (0 : Fin n).val = kFin.val := congrArg Fin.val h
                      rw [Fin.val_zero, hkFin] at hv; omega
                    simp [M', permuteDFAO_start, σ, hm0,
                      Equiv.swap_apply_of_ne_of_ne h0_ne_r h0_ne_k]
                  have hperm := permuteDFAO_isCompliantOstrowski σ hloop hb hdict
                  have hfix_old : MatchesFixed M' fixed :=
                    matchesFixed_permute_swap hfix hfb (by omega) hkFin
                  have hstep' : M'.step q w[l] = some kFin := by
                    have hq_ne_r : q ≠ r := fun h ↦ by subst h; omega
                    have hq_ne_k : q ≠ kFin := fun h ↦ by subst h; omega
                    simp [M', permuteDFAO_step, σ, Equiv.symm_swap,
                      Equiv.swap_apply_of_ne_of_ne hq_ne_r hq_ne_k, hstep]
                  have hfix' : MatchesFixed M' (((q, w[l]), kFin) :: fixed) := by
                    intro e' he'
                    rcases List.mem_cons.mp he' with rfl | he''
                    · exact hstep'
                    · exact hfix_old e' he''
                  have hbase_old : MatchesBase bRel' qBase :=
                    matchesBase_swap hbase hbb (by omega) hkFin
                  have hb_kFin : bRel' kFin sNext := by
                    simpa [bRel', σ, Equiv.symm_swap] using hb_r_sNext
                  have hbase' : MatchesBase bRel' ((kFin, sNext) :: qBase) := by
                    intro e' he'
                    rcases List.mem_cons.mp he' with rfl | he''
                    · exact hb_kFin
                    · exact hbase_old e' he''
                  have hfb' : FixedBound (k + 1) (((q, w[l]), kFin) :: fixed) := by
                    intro e' he'
                    rcases List.mem_cons.mp he' with rfl | he''
                    · dsimp only; exact ⟨by omega, by rw [hkFin]; omega⟩
                    · have := hfb e' he''; exact ⟨by omega, by omega⟩
                  have hbb' : BaseBound (k + 1) ((kFin, sNext) :: qBase) := by
                    intro e' he'
                    rcases List.mem_cons.mp he' with rfl | he''
                    · dsimp only; rw [hkFin]; omega
                    · have := hbb e' he''; omega
                  exact ih sub (k + 1) (by omega) (((q, w[l]), kFin) :: fixed)
                    ((kFin, sNext) :: qBase) hfb' hbb' hr_all M' bRel' hm0' hperm.1 hperm.2.1
                    hperm.2.2 hfix' hbase'

private def checkOstDag (n c S : ℕ) [NeZero n] {b : ℕ}
    (B : PartialDFA (Fin (c + 1)) (Fin S))
    (dict : List (List (Fin (c + 1)) × Fin b)) (fuel : ℕ)
    (acc : List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S))) :
    List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S) × OstTree) →
    Bool
  | [] => true
  | (k, fx, qb, sub) :: rest =>
    (1 ≤ k) &&
    fx.all (fun e ↦ e.1.1.val < k && e.2.val < k) &&
    qb.all (fun e ↦ e.1.val < k) &&
    checkOstTree n c S B dict acc fuel k fx qb sub &&
    checkOstDag n c S B dict fuel (acc ++ [(k, fx, qb)]) rest

private theorem checkOstDag_sound {n c S b : ℕ} [NeZero n]
    {B : PartialDFA (Fin (c + 1)) (Fin S)}
    {dict : List (List (Fin (c + 1)) × Fin b)} (fuel : ℕ)
    (acc : List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S)))
    (dag : List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S) × OstTree))
    (hacc : OstCutSound B dict acc)
    (hchk : checkOstDag n c S B dict fuel acc dag = true) :
    OstCutSound B dict (acc ++ dag.map (fun e ↦ (e.1, e.2.1, e.2.2.1))) := by
  induction dag generalizing acc with
  | nil => simpa using hacc
  | cons hd tl ih =>
    rcases hd with ⟨k, fx, qb, sub⟩
    simp only [checkOstDag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨hk1, hfx_b⟩, hqb_b⟩, htree⟩, hrest⟩
    have hfb : FixedBound k fx := fun e he ↦ by
      have := hfx_b e he
      simpa [Bool.and_eq_true, decide_eq_true_eq] using this
    have hbb : BaseBound k qb := fun e he ↦ by
      simpa [decide_eq_true_eq] using hqb_b e he
    have hnew : OstCutSound B dict (acc ++ [(k, fx, qb)]) := by
      intro entry hentry M bRel hm0 hloop hb hdict hfix hbase
      rw [List.mem_append, List.mem_singleton] at hentry
      rcases hentry with hmem | rfl
      · exact hacc entry hmem M bRel hm0 hloop hb hdict hfix hbase
      · exact checkOstTree_sound fuel acc hacc sub k hk1 fx qb hfb hbb htree
          M bRel hm0 hloop hb hdict hfix hbase
    have hres := ih (acc ++ [(k, fx, qb)]) hnew hrest
    simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hres

private theorem refute_ostrowski_of_dag {n c S b : ℕ} [NeZero n] [NeZero S]
    {B : PartialDFA (Fin (c + 1)) (Fin S)}
    {dict : List (List (Fin (c + 1)) × Fin b)}
    (hB0 : B.start = 0) (fuel : ℕ)
    (dag : List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S) × OstTree))
    (top : OstTree)
    (hdag : checkOstDag n c S B dict fuel [] dag = true)
    (htop : checkOstTree n c S B dict (dag.map (fun e ↦ (e.1, e.2.1, e.2.2.1)))
      fuel 1 [((0, 0), 0)] [(0, 0)] top = true) :
    ¬ ∃ M : PartialDFAO (Fin (c + 1)) (Fin n) (Fin b),
      IsCompliantOstrowskiBaseDFAO M B dict := by
  rintro ⟨M, hloop, ⟨bRel, hb⟩, hdict⟩
  let σ := Equiv.swap M.start (0 : Fin n)
  let M' := permuteDFAO M σ
  let bRel' : Fin n → Fin S → Prop := fun q s ↦ bRel (σ.symm q) s
  have hperm := permuteDFAO_isCompliantOstrowski σ hloop hb hdict
  have hm0 : M'.start = 0 := by simp [M', permuteDFAO_start, σ]
  have hloop' : M'.step 0 0 = some 0 := by
    have := hperm.1
    rw [PartialDFAO.hasLeadingZeroLoop_iff, hm0] at this
    exact this
  have hfix : MatchesFixed M' [((0, 0), 0)] := by
    intro e he; simp only [List.mem_singleton] at he; subst he; exact hloop'
  have hfb : FixedBound (n := n) (σ := c + 1) 1 [((0, 0), 0)] := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    simp only [Fin.val_zero, zero_lt_one, and_self]
  have hb0 : bRel' 0 0 := by
    have := hperm.2.1.start_related
    rwa [hm0, hB0] at this
  have hbase : MatchesBase bRel' [(0, 0)] := by
    intro e he; simp only [List.mem_singleton] at he; subst he; exact hb0
  have hbb : BaseBound (n := n) (S := S) 1 [(0, 0)] := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    simp only [Fin.val_zero, zero_lt_one]
  have hcuts := checkOstDag_sound fuel [] dag (fun _ h ↦ absurd h List.not_mem_nil) hdag
  rw [List.nil_append] at hcuts
  exact checkOstTree_sound fuel (dag.map (fun e ↦ (e.1, e.2.1, e.2.2.1))) hcuts top 1 le_rfl
    [((0, 0), 0)] [(0, 0)] hfb hbb htop M' bRel' hm0 hperm.1 hperm.2.1 hperm.2.2 hfix hbase


private theorem checkOstDag_append {n c S b : ℕ} [NeZero n]
    {B : PartialDFA (Fin (c + 1)) (Fin S)}
    {dict : List (List (Fin (c + 1)) × Fin b)} {fuel : ℕ}
    (acc : List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S)))
    (d₁ d₂ : List (ℕ × List ((Fin n × Fin (c + 1)) × Fin n) × List (Fin n × Fin S) × OstTree))
    (h1 : checkOstDag n c S B dict fuel acc d₁ = true)
    (h2 : checkOstDag n c S B dict fuel (acc ++ d₁.map (fun e ↦ (e.1, e.2.1, e.2.2.1))) d₂ = true) :
    checkOstDag n c S B dict fuel acc (d₁ ++ d₂) = true := by
  induction d₁ generalizing acc with
  | nil => simpa using h2
  | cons hd tl ih =>
    rcases hd with ⟨k, fx, qb, sub⟩
    simp only [checkOstDag, List.cons_append, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (acc ++ [(k, fx, qb)]) h1.2 ?_⟩
    simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

private def wal21DagCheckAt (i : ℕ) : Bool :=
  checkOstDag 11 2 6 wal21BaseDFALocal wal21PowerWords 16
    ((wal21Dag.take i).map (fun e ↦ (e.1, e.2.1, e.2.2.1))) ((wal21Dag.drop i).take 1)

private theorem checkOstDag_take_succ (i : ℕ)
    (h1 : checkOstDag 11 2 6 wal21BaseDFALocal wal21PowerWords 16 [] (wal21Dag.take i) = true)
    (h2 : wal21DagCheckAt i = true) :
    checkOstDag 11 2 6 wal21BaseDFALocal wal21PowerWords 16 [] (wal21Dag.take (i + 1)) = true := by
  rw [List.take_add]
  exact checkOstDag_append [] (wal21Dag.take i) ((wal21Dag.drop i).take 1) h1
    (by simpa [wal21DagCheckAt] using h2)

private theorem wal21Dag_check_all :
    checkOstDag 11 2 6 wal21BaseDFALocal wal21PowerWords 16 [] wal21Dag = true := by
  have h0 : checkOstDag 11 2 6 wal21BaseDFALocal wal21PowerWords 16 [] (wal21Dag.take 0) = true :=
    rfl
  have h1 := checkOstDag_take_succ 0 h0 (by decide +kernel)
  have h2 := checkOstDag_take_succ 1 h1 (by decide +kernel)
  have h3 := checkOstDag_take_succ 2 h2 (by decide +kernel)
  have h4 := checkOstDag_take_succ 3 h3 (by decide +kernel)
  have h5 := checkOstDag_take_succ 4 h4 (by decide +kernel)
  have h6 := checkOstDag_take_succ 5 h5 (by decide +kernel)
  have h7 := checkOstDag_take_succ 6 h6 (by decide +kernel)
  have h8 := checkOstDag_take_succ 7 h7 (by decide +kernel)
  have h9 := checkOstDag_take_succ 8 h8 (by decide +kernel)
  have h10 := checkOstDag_take_succ 9 h9 (by decide +kernel)
  have h11 := checkOstDag_take_succ 10 h10 (by decide +kernel)
  have h12 := checkOstDag_take_succ 11 h11 (by decide +kernel)
  exact checkOstDag_take_succ 12 h12 (by decide +kernel)

private theorem wal21PowerWords_not_compliant_local :
    ¬ ∃ M : PartialDFAO (Fin 3) (Fin 11) (Fin 2),
      IsCompliantOstrowskiBaseDFAO M wal21BaseDFALocal wal21PowerWords :=
  refute_ostrowski_of_dag rfl 16 wal21Dag wal21Top wal21Dag_check_all (by decide +kernel)

/-- No 11-state partial DFAO satisfies the repaired Table 3 Ostrowski base encoding (`0 ≤ k ≤ c`)
on `wal21PowerWords` for any 6-state base DFA `B` matching `wal21BaseStepLocal` with `B.start = 0`.
-/
theorem wal21PowerWords_not_compliant (B : PartialDFA (Fin 3) (Fin 6))
    (hB0 : B.start = 0) (hBstep : ∀ s a, B.step s a = wal21BaseStepLocal s a) :
    ¬ ∃ M : PartialDFAO (Fin 3) (Fin 11) (Fin 2),
      IsCompliantOstrowskiBaseDFAO M B wal21PowerWords := by
  rintro ⟨M, hloop, ⟨bRel, hb⟩, hdict⟩
  refine wal21PowerWords_not_compliant_local ⟨M, hloop, ⟨bRel, ?_⟩, hdict⟩
  exact
    { no_start_nonzero_self_loop := hb.no_start_nonzero_self_loop
      no_nonstart_self_loop := hb.no_nonstart_self_loop
      start_related := by simpa [wal21BaseDFALocal, hB0] using hb.start_related
      at_most_one_base := hb.at_most_one_base
      at_least_one_base := hb.at_least_one_base
      transition_compat := fun i j s t k hne ↦
        hb.transition_compat i j s t k (by simpa [wal21BaseDFALocal, hBstep s k] using hne) }

end Papers.arxiv_2405_02727

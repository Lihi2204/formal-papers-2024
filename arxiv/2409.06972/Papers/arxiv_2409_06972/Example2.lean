module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Havel, Zbyněk Křivka, Alexander
   Meduna, "How to Demonstrate Metalinearness and Regularity by Tree-Restricted General
   Grammars", arXiv:2409.06972, https://arxiv.org/abs/2409.06972, DOI:
   https://doi.org/10.4204/EPTCS.407.7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06972.MainTheorems
import Mathlib.Tactic.IntervalCases

/-!
# Example 2 and Section 5 Demonstration (`arXiv:2409.06972`)

This module formalizes **Example 2 (`\label{ex:GG}`, Fig. 2, L477–666)** and the **Section 5
(`Use`, L959–1034)** demonstration of `arXiv:2409.06972`:

* The 14-nonterminal, 5-terminal, 22-rule linear core general grammar `example2Grammar`.
* Exact language characterization `mem_example2Grammar_language_iff`:
  `L(G) = {a^{i₁} 0^{r₁} 1^{r₂} a^{i₂} b^j 0^m 1^m c^j a^{p₁} 0^{s₁} 1^{s₂} b^{p₂}}`.
* Membership of the Fig. 2 sample word `aaa0011a0011b` (`example2_sample_word_mem`).
* Structural tree analysis `example2Grammar_tree_properties`: every terminal derivation tree is
  slow-branching of exact degree `4`, satisfies `CtxBoundOnNeighboring 1` and
  `CtxOnlyOnNeighboring`.
* Section 5 application of Theorem 1 (`example2Grammar_isFiveLinear`,
  `example2Grammar_isMetalinear`): `example2Grammar.language` is `5`-linear and metalinear.
-/

public section

namespace Papers.arxiv_2409_06972

/-- Terminal alphabet `T = {a, b, c, 0, 1}` of Example 2 (`\label{ex:GG}`, L482). -/
inductive Ex2T : Type
  | a | b | c | zero | one
  deriving DecidableEq

/-- `Ex2T` is finite (`5` symbols). -/
instance instFintypeEx2T : Fintype Ex2T where
  elems := {.a, .b, .c, .zero, .one}
  complete := fun x => by cases x <;> simp

/-- Nonterminal alphabet `N = {S, X, Y, Z, A₁, A₂, B, C₁, C₂, D₁, D₂, E, F₁, F₂}` of Example 2
(`\label{ex:GG}`, L480–481). -/
inductive Ex2N : Type
  | S | X | Y | Z | A1 | A2 | B | C1 | C2 | D1 | D2 | E | F1 | F2
  deriving DecidableEq

private def mkEx2Rule (nt : Ex2N) (lhs rhs : List (Symbol Ex2T Ex2N))
    (h : Symbol.nonterminal nt ∈ lhs := by simp) : GeneralRule Ex2T Ex2N :=
  ⟨lhs, rhs, ⟨nt, h⟩⟩

/-- The 22-rule linear core general grammar `G` of Example 2 (`\label{ex:GG}`, L489–516). -/
noncomputable def example2Grammar : GeneralGrammar Ex2T Ex2N where
  initial := .S
  rules := by
    classical
    exact { mkEx2Rule .S [.nonterminal .S] [.nonterminal .A1, .nonterminal .X],             -- (1)
      mkEx2Rule .X [.nonterminal .X] [.nonterminal .A2, .nonterminal .Y],             -- (2)
      mkEx2Rule .Y [.nonterminal .Y] [.nonterminal .B, .nonterminal .Z],              -- (3)
      mkEx2Rule .Z [.nonterminal .Z] [.nonterminal .C1, .nonterminal .C2],            -- (4)
      mkEx2Rule .A1 [.nonterminal .A1] [.terminal .a, .nonterminal .A1],              -- (5)
      mkEx2Rule .A2 [.nonterminal .A2] [.nonterminal .A2, .terminal .a],              -- (6)
      mkEx2Rule .B [.nonterminal .B] [.terminal .b, .nonterminal .B, .terminal .c],   -- (7)
      mkEx2Rule .C1 [.nonterminal .C1] [.terminal .a, .nonterminal .C1],              -- (8)
      mkEx2Rule .C2 [.nonterminal .C2] [.nonterminal .C2, .terminal .b],              -- (9)
      mkEx2Rule .A1 [.nonterminal .A1, .nonterminal .A2]
        [.nonterminal .D1, .nonterminal .D2],                                         -- (10)
      mkEx2Rule .B [.nonterminal .B] [.nonterminal .E],                               -- (11)
      mkEx2Rule .C1 [.nonterminal .C1, .nonterminal .C2]
        [.nonterminal .F1, .nonterminal .F2],                                         -- (12)
      mkEx2Rule .D1 [.nonterminal .D1] [.terminal .zero, .nonterminal .D1],           -- (13)
      mkEx2Rule .D2 [.nonterminal .D2] [.nonterminal .D2, .terminal .one],            -- (14)
      mkEx2Rule .E [.nonterminal .E] [.terminal .zero, .nonterminal .E, .terminal .one], -- (15)
      mkEx2Rule .F1 [.nonterminal .F1] [.terminal .zero, .nonterminal .F1],           -- (16)
      mkEx2Rule .F2 [.nonterminal .F2] [.nonterminal .F2, .terminal .one],            -- (17)
      mkEx2Rule .D1 [.nonterminal .D1] [],                                            -- (18)
      mkEx2Rule .D2 [.nonterminal .D2] [],                                            -- (19)
      mkEx2Rule .E [.nonterminal .E] [],                                              -- (20)
      mkEx2Rule .F1 [.nonterminal .F1] [],                                            -- (21)
      mkEx2Rule .F2 [.nonterminal .F2] [] }                                           -- (22)

/-- Example 2 grammar `G` is a linear core general grammar (L1006). -/
theorem example2Grammar_isLinearCore : example2Grammar.IsLinearCore := by
  rw [GeneralGrammar.isLinearCore_iff]
  intro r hr
  simp only [example2Grammar, Finset.mem_insert, Finset.mem_singleton] at hr
  rw [GeneralRule.isLinearCore_iff, GeneralRule.isBinaryNonCF_iff,
    GeneralRule.isBranching_iff, GeneralRule.isLinearRule_iff]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨.S, .A1, .X, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨.X, .A2, .Y, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨.Y, .B, .Z, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨.Z, .C1, .C2, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.A1, [.a], [], some .A1, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.A2, [], [.a], some .A2, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.B, [.b], [.c], some .B, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.C1, [.a], [], some .C1, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.C2, [], [.b], some .C2, rfl, rfl⟩)
  · exact Or.inl ⟨.A1, .A2, .D1, .D2, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨.B, [], [], some .E, rfl, rfl⟩)
  · exact Or.inl ⟨.C1, .C2, .F1, .F2, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨.D1, [.zero], [], some .D1, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.D2, [], [.one], some .D2, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.E, [.zero], [.one], some .E, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.F1, [.zero], [], some .F1, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.F2, [], [.one], some .F2, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.D1, [], [], none, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.D2, [], [], none, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.E, [], [], none, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.F1, [], [], none, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.F2, [], [], none, rfl, rfl⟩)

/-- Canonical parameterized word generated by `example2Grammar`:
`a^{i₁} 0^{r₁} 1^{r₂} a^{i₂} b^j 0^m 1^m c^j a^{p₁} 0^{s₁} 1^{s₂} b^{p₂}`. -/
def example2Word (i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂ : ℕ) : List Ex2T :=
  List.replicate i₁ .a ++ List.replicate r₁ .zero ++ List.replicate r₂ .one ++
    List.replicate i₂ .a ++ List.replicate j .b ++ List.replicate m .zero ++
    List.replicate m .one ++ List.replicate j .c ++ List.replicate p₁ .a ++
    List.replicate s₁ .zero ++ List.replicate s₂ .one ++ List.replicate p₂ .b

private theorem ex2_step {r : GeneralRule Ex2T Ex2N} (hr : r ∈ example2Grammar.rules) :
    example2Grammar.Derives r.lhs r.rhs :=
  GeneralGrammar.Produces.derives
    ((GeneralGrammar.produces_iff).mpr ⟨r, hr, r.rewrites_lhs_rhs⟩)

private theorem ex2_self_loop {nt : Ex2N} {x y : List Ex2T}
    (hr : mkEx2Rule nt [.nonterminal nt]
      (x.map Symbol.terminal ++ [.nonterminal nt] ++ y.map Symbol.terminal) ∈
        example2Grammar.rules) (n : ℕ) :
    example2Grammar.Derives [.nonterminal nt]
      ((List.replicate n x).flatten.map Symbol.terminal ++ [.nonterminal nt] ++
        (List.replicate n y).flatten.map Symbol.terminal) := by
  induction n with
  | zero => exact GeneralGrammar.Derives.refl _ _
  | succ k ih =>
    have hstep : example2Grammar.Derives [.nonterminal nt]
        (x.map Symbol.terminal ++ [.nonterminal nt] ++ y.map Symbol.terminal) := ex2_step hr
    have hmid := (ih.append_left (x.map Symbol.terminal)).append_right (y.map Symbol.terminal)
    have hfin := hstep.trans hmid
    have hL : (x.map (Symbol.terminal : Ex2T → Symbol Ex2T Ex2N)) ++
        (List.replicate k x).flatten.map Symbol.terminal =
        (List.replicate (k + 1) x).flatten.map Symbol.terminal := by
      simp [List.replicate_succ]
    have hR : ((List.replicate k y).flatten.map (Symbol.terminal : Ex2T → Symbol Ex2T Ex2N)) ++
        y.map Symbol.terminal =
        (List.replicate (k + 1) y).flatten.map Symbol.terminal := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.map_append]
    simpa only [List.append_assoc, ← hL, ← hR] using hfin

private theorem ex2_rep_sing (n : ℕ) (ch : Ex2T) :
    (List.replicate n [ch]).flatten = List.replicate n ch := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem ex2_rep_nil (n : ℕ) :
    (List.replicate n ([] : List Ex2T)).flatten = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem ex2_pair_block {nt1 nt2 nt3 nt4 : Ex2N} {t1 t2 t3 t4 : List Ex2T}
    (h1 : example2Grammar.Derives [.nonterminal nt1] (t1.map .terminal ++ [.nonterminal nt1]))
    (h2 : example2Grammar.Derives [.nonterminal nt2] ([.nonterminal nt2] ++ t4.map .terminal))
    (hctx : example2Grammar.Derives [.nonterminal nt1, .nonterminal nt2]
      [.nonterminal nt3, .nonterminal nt4])
    (h3 : example2Grammar.Derives [.nonterminal nt3] (t2.map .terminal))
    (h4 : example2Grammar.Derives [.nonterminal nt4] (t3.map .terminal)) :
    example2Grammar.Derives [.nonterminal nt1, .nonterminal nt2]
      ((t1 ++ t2 ++ t3 ++ t4).map .terminal) := by
  have ha := h1.append h2
  have hb := (hctx.append_right (t4.map .terminal)).append_left (t1.map .terminal)
  have hc := ((h3.append h4).append_right (t4.map .terminal)).append_left (t1.map .terminal)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ha hb hc
  simpa only [List.map_append, List.append_assoc] using ha.trans (hb.trans hc)

/-- Every parameterized word `example2Word ...` belongs to `example2Grammar.language`, via the
five-phase derivation of Section 5 (phases (a)–(e), L966–1000). -/
theorem example2Word_mem_language (i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂ : ℕ) :
    example2Word i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂ ∈ example2Grammar.language := by
  have hA : example2Grammar.Derives [.nonterminal .S]
      [.nonterminal .A1, .nonterminal .A2, .nonterminal .B,
        .nonterminal .C1, .nonterminal .C2] := by
    have h1 := ex2_step (r := mkEx2Rule .S [.nonterminal .S] [.nonterminal .A1, .nonterminal .X])
      (by simp [example2Grammar])
    have h2 := (ex2_step (r := mkEx2Rule .X [.nonterminal .X] [.nonterminal .A2, .nonterminal .Y])
      (by simp [example2Grammar])).append_left [.nonterminal .A1]
    have h3 := (ex2_step (r := mkEx2Rule .Y [.nonterminal .Y] [.nonterminal .B, .nonterminal .Z])
      (by simp [example2Grammar])).append_left [.nonterminal .A1, .nonterminal .A2]
    have h4 := (ex2_step (r := mkEx2Rule .Z [.nonterminal .Z] [.nonterminal .C1, .nonterminal .C2])
      (by simp [example2Grammar])).append_left [.nonterminal .A1, .nonterminal .A2, .nonterminal .B]
    exact h1.trans (h2.trans (h3.trans h4))
  have hA1 : example2Grammar.Derives [.nonterminal .A1]
      ((List.replicate i₁ Ex2T.a).map .terminal ++ [.nonterminal .A1]) := by
    simpa [ex2_rep_sing, ex2_rep_nil] using
      ex2_self_loop (nt := .A1) (x := [.a]) (y := []) (by simp [example2Grammar]) i₁
  have hA2 : example2Grammar.Derives [.nonterminal .A2]
      ([.nonterminal .A2] ++ (List.replicate i₂ Ex2T.a).map .terminal) := by
    simpa [ex2_rep_sing, ex2_rep_nil] using
      ex2_self_loop (nt := .A2) (x := []) (y := [.a]) (by simp [example2Grammar]) i₂
  have hD1 : example2Grammar.Derives [.nonterminal .D1]
      ((List.replicate r₁ Ex2T.zero).map .terminal) := by
    have h : example2Grammar.Derives [.nonterminal .D1]
        ((List.replicate r₁ Ex2T.zero).map .terminal ++ [.nonterminal .D1]) := by
      simpa [ex2_rep_sing, ex2_rep_nil] using
        ex2_self_loop (nt := .D1) (x := [.zero]) (y := []) (by simp [example2Grammar]) r₁
    have he := (ex2_step (r := mkEx2Rule .D1 [.nonterminal .D1] [])
      (by simp [example2Grammar])).append_left ((List.replicate r₁ Ex2T.zero).map .terminal)
    simpa [mkEx2Rule] using h.trans he
  have hD2 : example2Grammar.Derives [.nonterminal .D2]
      ((List.replicate r₂ Ex2T.one).map .terminal) := by
    have h : example2Grammar.Derives [.nonterminal .D2]
        ([.nonterminal .D2] ++ (List.replicate r₂ Ex2T.one).map .terminal) := by
      simpa [ex2_rep_sing, ex2_rep_nil] using
        ex2_self_loop (nt := .D2) (x := []) (y := [.one]) (by simp [example2Grammar]) r₂
    have he := (ex2_step (r := mkEx2Rule .D2 [.nonterminal .D2] [])
      (by simp [example2Grammar])).append_right ((List.replicate r₂ Ex2T.one).map .terminal)
    simpa [mkEx2Rule] using h.trans he
  have hB1 := ex2_pair_block hA1 hA2
    (ex2_step (r := mkEx2Rule .A1 [.nonterminal .A1, .nonterminal .A2]
      [.nonterminal .D1, .nonterminal .D2]) (by simp [example2Grammar])) hD1 hD2
  have hB2 : example2Grammar.Derives [.nonterminal .B]
      ((List.replicate j Ex2T.b ++ List.replicate m Ex2T.zero ++
        List.replicate m Ex2T.one ++ List.replicate j Ex2T.c).map .terminal) := by
    have h7 : example2Grammar.Derives [.nonterminal .B]
        ((List.replicate j Ex2T.b).map .terminal ++ [.nonterminal .B] ++
          (List.replicate j Ex2T.c).map .terminal) := by
      simpa [ex2_rep_sing] using
        ex2_self_loop (nt := .B) (x := [.b]) (y := [.c]) (by simp [example2Grammar]) j
    have h11 : example2Grammar.Derives [.nonterminal .B] [.nonterminal .E] :=
      ex2_step (r := mkEx2Rule .B [.nonterminal .B] [.nonterminal .E])
        (by simp [example2Grammar])
    have h15 : example2Grammar.Derives [.nonterminal .E]
        ((List.replicate m Ex2T.zero).map .terminal ++ [.nonterminal .E] ++
          (List.replicate m Ex2T.one).map .terminal) := by
      simpa [ex2_rep_sing] using
        ex2_self_loop (nt := .E) (x := [.zero]) (y := [.one]) (by simp [example2Grammar]) m
    have h20 := ((ex2_step (r := mkEx2Rule .E [.nonterminal .E] [])
        (by simp [example2Grammar])).append_right
      ((List.replicate m Ex2T.one).map .terminal)).append_left
      ((List.replicate m Ex2T.zero).map .terminal)
    have hE := h15.trans (by simpa [List.append_assoc, mkEx2Rule] using h20)
    have hBE := ((h11.trans hE).append_right ((List.replicate j Ex2T.c).map .terminal)).append_left
      ((List.replicate j Ex2T.b).map .terminal)
    simpa [List.map_append, List.append_assoc] using
      h7.trans (by simpa [List.append_assoc] using hBE)
  have hC1 : example2Grammar.Derives [.nonterminal .C1]
      ((List.replicate p₁ Ex2T.a).map .terminal ++ [.nonterminal .C1]) := by
    simpa [ex2_rep_sing, ex2_rep_nil] using
      ex2_self_loop (nt := .C1) (x := [.a]) (y := []) (by simp [example2Grammar]) p₁
  have hC2 : example2Grammar.Derives [.nonterminal .C2]
      ([.nonterminal .C2] ++ (List.replicate p₂ Ex2T.b).map .terminal) := by
    simpa [ex2_rep_sing, ex2_rep_nil] using
      ex2_self_loop (nt := .C2) (x := []) (y := [.b]) (by simp [example2Grammar]) p₂
  have hF1 : example2Grammar.Derives [.nonterminal .F1]
      ((List.replicate s₁ Ex2T.zero).map .terminal) := by
    have h : example2Grammar.Derives [.nonterminal .F1]
        ((List.replicate s₁ Ex2T.zero).map .terminal ++ [.nonterminal .F1]) := by
      simpa [ex2_rep_sing, ex2_rep_nil] using
        ex2_self_loop (nt := .F1) (x := [.zero]) (y := []) (by simp [example2Grammar]) s₁
    have he := (ex2_step (r := mkEx2Rule .F1 [.nonterminal .F1] [])
      (by simp [example2Grammar])).append_left ((List.replicate s₁ Ex2T.zero).map .terminal)
    simpa [mkEx2Rule] using h.trans he
  have hF2 : example2Grammar.Derives [.nonterminal .F2]
      ((List.replicate s₂ Ex2T.one).map .terminal) := by
    have h : example2Grammar.Derives [.nonterminal .F2]
        ([.nonterminal .F2] ++ (List.replicate s₂ Ex2T.one).map .terminal) := by
      simpa [ex2_rep_sing, ex2_rep_nil] using
        ex2_self_loop (nt := .F2) (x := []) (y := [.one]) (by simp [example2Grammar]) s₂
    have he := (ex2_step (r := mkEx2Rule .F2 [.nonterminal .F2] [])
      (by simp [example2Grammar])).append_right ((List.replicate s₂ Ex2T.one).map .terminal)
    simpa [mkEx2Rule] using h.trans he
  have hB3 := ex2_pair_block hC1 hC2
    (ex2_step (r := mkEx2Rule .C1 [.nonterminal .C1, .nonterminal .C2]
      [.nonterminal .F1, .nonterminal .F2]) (by simp [example2Grammar])) hF1 hF2
  rw [GeneralGrammar.mem_language_iff]
  change example2Grammar.Derives [.nonterminal .S]
    ((example2Word i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂).map .terminal)
  set w1 := (List.replicate i₁ Ex2T.a ++ List.replicate r₁ Ex2T.zero ++
    List.replicate r₂ Ex2T.one ++ List.replicate i₂ Ex2T.a).map (Symbol.terminal (N := Ex2N))
  set w2 := (List.replicate j Ex2T.b ++ List.replicate m Ex2T.zero ++
    List.replicate m Ex2T.one ++ List.replicate j Ex2T.c).map (Symbol.terminal (N := Ex2N))
  set w3 := (List.replicate p₁ Ex2T.a ++ List.replicate s₁ Ex2T.zero ++
    List.replicate s₂ Ex2T.one ++ List.replicate p₂ Ex2T.b).map (Symbol.terminal (N := Ex2N))
  have hs1 : example2Grammar.Derives
      [.nonterminal .A1, .nonterminal .A2, .nonterminal .B, .nonterminal .C1, .nonterminal .C2]
      (w1 ++ [.nonterminal .B, .nonterminal .C1, .nonterminal .C2]) := by
    simpa [List.append_assoc] using
      hB1.append_right [.nonterminal .B, .nonterminal .C1, .nonterminal .C2]
  have hs2 : example2Grammar.Derives
      (w1 ++ [.nonterminal .B, .nonterminal .C1, .nonterminal .C2])
      (w1 ++ w2 ++ [.nonterminal .C1, .nonterminal .C2]) := by
    simpa [List.append_assoc] using
      (hB2.append_right [.nonterminal .C1, .nonterminal .C2]).append_left w1
  have hs3 : example2Grammar.Derives
      (w1 ++ w2 ++ [.nonterminal .C1, .nonterminal .C2]) (w1 ++ w2 ++ w3) := by
    simpa [List.append_assoc] using hB3.append_left (w1 ++ w2)
  simpa [example2Word, w1, w2, w3, List.map_append, List.append_assoc] using
    hA.trans (hs1.trans (hs2.trans hs3))

/-- The sample word `aaa0011a0011b` of Example 2 / Fig. 2 (L553, L648) belongs to
`example2Grammar.language`. -/
theorem example2_sample_word_mem :
    [Ex2T.a, .a, .a, .zero, .zero, .one, .one, .a, .zero, .zero, .one, .one, .b] ∈
      example2Grammar.language := by
  simpa [example2Word] using example2Word_mem_language 1 0 0 2 0 2 1 2 2 1

/-! #### Subtree analysis of terminal derivation trees of `example2Grammar` -/

private theorem ex2_nodeRule_of_nt {d : DerivationTree Ex2T Ex2N} {w : List Ex2T}
    (inv : TreeInv example2Grammar d) (hfront : d.tree.frontier = w.map Symbol.terminal)
    {v : TreeAddr} {A : Ex2N} (hlab : d.tree.labelAt v = some (some (.nonterminal A))) :
    NodeRuleAt example2Grammar d v A := by
  have hnt : d.tree.IsNonterminalNode v :=
    (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A, hlab⟩
  exact inv.node_rule v A (LabeledOrderedTree.isNode_of_isNonterminalNode hnt)
    (not_isLeaf_of_isNonterminalNode_of_terminal_frontier hfront hnt) hlab

private theorem ex2_not_under_term_child {d : DerivationTree Ex2T Ex2N}
    (inv : TreeInv example2Grammar d) {v u : TreeAddr} {j : ℕ}
    (hterm : d.tree.IsTerminalNode (v ++ [j])) (hunt : d.tree.IsNonterminalNode u)
    (hpre : v ++ [j] <+: u) : False := by
  have hleaf := inv.term_isLeaf (v ++ [j]) hterm
  have heq : v ++ [j] = u := by
    by_contra hne
    exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf
      (LabeledOrderedTree.isNode_of_isNonterminalNode hunt) hne hpre
  exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hunt (heq ▸ hterm)

private lemma ex2_exists_subtree {d : DerivationTree Ex2T Ex2N} {nt : Ex2N} {v : TreeAddr}
    (hlab : d.tree.labelAt v = some (some (.nonterminal nt))) :
    ∃ s, d.tree.subtreeAt v = some s :=
  Option.isSome_iff_exists.mp
    ((LabeledOrderedTree.isNode_iff _ _).mp
      (LabeledOrderedTree.isNode_of_isNonterminalNode
        ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨nt, hlab⟩)))

private lemma ex2_subtree_ind {d : DerivationTree Ex2T Ex2N} {nt : Ex2N} {P : TreeAddr → Prop}
    (hstep : ∀ (v : TreeAddr) (s : LabeledOrderedTree (Option (Symbol Ex2T Ex2N))),
      d.tree.subtreeAt v = some s →
      d.tree.labelAt v = some (some (.nonterminal nt)) →
      (∀ (v' : TreeAddr) (s' : LabeledOrderedTree (Option (Symbol Ex2T Ex2N))),
        sizeOf s' < sizeOf s → d.tree.subtreeAt v' = some s' →
        d.tree.labelAt v' = some (some (.nonterminal nt)) → P v') →
      P v)
    {v : TreeAddr} (hlab : d.tree.labelAt v = some (some (.nonterminal nt))) : P v := by
  rcases ex2_exists_subtree hlab with ⟨s, hs⟩
  suffices ∀ (k : ℕ) (v : TreeAddr) (s : LabeledOrderedTree (Option (Symbol Ex2T Ex2N))),
      sizeOf s ≤ k → d.tree.subtreeAt v = some s →
      d.tree.labelAt v = some (some (.nonterminal nt)) → P v from
    this (sizeOf s) v s le_rfl hs hlab
  intro k
  induction k with
  | zero =>
    intro v s hsz _ _
    cases s with | node x cs => have := LabeledOrderedTree.node.sizeOf_spec x cs; omega
  | succ k ih =>
    intro v s hsz hs' hlab'
    exact hstep v s hs' hlab' fun v' s' hlt hs'' hlab'' => ih v' s' (by omega) hs'' hlab''

private theorem ex2_phase2_sub {d : DerivationTree Ex2T Ex2N} {w : List Ex2T}
    (inv : TreeInv example2Grammar d) (hfront : d.tree.frontier = w.map Symbol.terminal)
    {ntZ : Ex2N} {xL xR : List Ex2T}
    (hZ_rules : ∀ r ∈ example2Grammar.rules, r.lhs = [.nonterminal ntZ] →
      r.rhs = xL.map Symbol.terminal ++ [.nonterminal ntZ] ++ xR.map Symbol.terminal ∨ r.rhs = [])
    (hZ_no_ctx : ∀ r ∈ example2Grammar.rules, ∀ ntB : Ex2N,
      r.lhs ≠ [.nonterminal ntZ, .nonterminal ntB] ∧ r.lhs ≠ [.nonterminal ntB, .nonterminal ntZ])
    {v : TreeAddr} (hlab : d.tree.labelAt v = some (some (.nonterminal ntZ))) :
    (∀ bnd, v <+: bnd → ¬ d.tree.IsBranchingNonterminal bnd) ∧
    (∀ p ∈ d.ctxPairs, ¬ v <+: p.1 ∧ ¬ v <+: p.2) ∧
    ∃ n : ℕ, subtreeFrontier d.tree v =
      (List.replicate n xL).flatten.map Symbol.terminal ++
        (List.replicate n xR).flatten.map Symbol.terminal := by
  refine ex2_subtree_ind (d := d) (nt := ntZ) (P := fun v =>
      (∀ bnd, v <+: bnd → ¬ d.tree.IsBranchingNonterminal bnd) ∧
      (∀ p ∈ d.ctxPairs, ¬ v <+: p.1 ∧ ¬ v <+: p.2) ∧
      ∃ n : ℕ, subtreeFrontier d.tree v =
        (List.replicate n xL).flatten.map Symbol.terminal ++
          (List.replicate n xR).flatten.map Symbol.terminal) ?_ hlab
  · intro v s hs hv ih
    rcases (nodeRuleAt_iff _ _ _ _).mp (ex2_nodeRule_of_nt inv hfront hv) with
      ⟨_, ntB, ntC, _, _, _, r, hr, hlhs, hrhs⟩ |
      ⟨hnoctx, x, y, ntE, hdeg, hx, hE, hy, r, hr, hlhs, hrhs⟩ |
      ⟨hnoctx, x, hnil, hcons, r, hr, hlhs, hrhs⟩ |
      ⟨hctx, _, _, _⟩
    · exfalso
      rcases hZ_rules r hr hlhs with hloop | hemp
      · rw [hrhs] at hloop
        have hc := congrArg (List.countP fun sym : Symbol Ex2T Ex2N =>
          match sym with | .nonterminal _ => true | .terminal _ => false) hloop
        simp [List.countP_append, List.countP_map, Function.comp_def] at hc
      · rw [hrhs] at hemp; cases hemp
    · have hloop : xL = x ∧ xR = y ∧ ntZ = ntE := by
        rcases hZ_rules r hr hlhs with hl | hemp
        · rw [hrhs] at hl
          have htw : ∀ (l₁ l₂ : List Ex2T) (M : Ex2N),
              List.takeWhile (fun sym : Symbol Ex2T Ex2N =>
                match sym with | .terminal _ => true | .nonterminal _ => false)
                (l₁.map Symbol.terminal ++ [.nonterminal M] ++ l₂.map Symbol.terminal) =
                l₁.map Symbol.terminal := by
            intro l₁ l₂ M; induction l₁ with | nil => rfl | cons ch cs iha => simp
          have hidx := congrArg (List.takeWhile fun sym : Symbol Ex2T Ex2N =>
            match sym with | .terminal _ => true | .nonterminal _ => false) hl
          rw [htw, htw] at hidx
          rw [hidx] at hl
          have hrest : ntE = ntZ ∧
              y.map (Symbol.terminal : Ex2T → Symbol Ex2T Ex2N) = xR.map Symbol.terminal := by
            simpa using hl
          exact ⟨(List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hidx).symm,
            (List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hrest.2).symm,
            hrest.1.symm⟩
        · rw [hrhs] at hemp; have := congrArg List.length hemp; simp at this
      rcases hloop with ⟨rfl, rfl, rfl⟩
      rcases ex2_exists_subtree hE with ⟨ch, hc⟩
      have hlt : sizeOf ch < sizeOf s := subtreeAt_child_sizeOf_lt hs hc
      rcases ih (v ++ [xL.length]) ch hlt hc hE with ⟨hbr_c, hctx_c, n, hfr_c⟩
      have hchild_term : ∀ j, j < xL.length + 1 + xR.length → j ≠ xL.length →
          d.tree.IsTerminalNode (v ++ [j]) := by
        intro j hj hne
        by_cases h1 : j < xL.length
        · exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨xL[j], hx j h1⟩)
        · have heq : xL.length + 1 + (j - (xL.length + 1)) = j := by omega
          exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr
            (Or.inl ⟨xR[j - (xL.length + 1)], heq ▸ hy _ (by omega)⟩)
      have hsub_nt : ∀ u, d.tree.IsNonterminalNode u → u ≠ v → v <+: u →
          v ++ [xL.length] <+: u := by
        intro u hunt huv ⟨suf, hsuf⟩
        cases suf with
        | nil => exact (huv (by simpa using hsuf.symm)).elim
        | cons j js =>
          have hj_lt : j < xL.length + 1 + xR.length :=
            hdeg ▸ lt_outDegree_of_isNode_child
              (isNode_of_prefix ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
                (LabeledOrderedTree.isNode_of_isNonterminalNode hunt))
          by_cases hj : j = xL.length
          · subst hj; exact ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
          · exact (ex2_not_under_term_child inv (hchild_term j hj_lt hj) hunt
              ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩).elim
      refine ⟨?_, ?_, n + 1, ?_⟩
      · intro bnd hpre hb
        by_cases hbv : bnd = v
        · subst hbv
          rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb with
            ⟨_, hd2, h0, h1⟩
          rcases (by omega : 0 ≠ xL.length ∨ 1 ≠ xL.length) with hne0 | hne1
          · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode h0
              (hchild_term 0 (by omega) hne0)
          · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode h1
              (hchild_term 1 (by omega) hne1)
        · exact hbr_c bnd (hsub_nt bnd
            ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).1 hbv hpre) hb
      · intro p hp
        rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, ntA, ntB, _, _, hAp, hBp, _⟩
        exact ⟨fun h => (hctx_c p hp).1 (hsub_nt p.1
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨ntA, hAp⟩) (hnoctx p hp).1 h),
          fun h => (hctx_c p hp).2 (hsub_nt p.2
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨ntB, hBp⟩) (hnoctx p hp).2 h)⟩
      · rw [subtreeFrontier_linear_nt inv hdeg hx hy, hfr_c,
          List.replicate_succ, List.flatten_cons, List.map_append,
          List.replicate_succ', List.flatten_append, List.flatten_singleton, List.map_append]
        simp [List.append_assoc]
    · have hx0 : x = [] := by
        rcases hZ_rules r hr hlhs with hl | hemp
        · rw [hrhs] at hl
          have hmem : Symbol.nonterminal ntZ ∈ x.map Symbol.terminal := by rw [hl]; simp
          rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
        · exact List.map_eq_nil_iff.mp (hrhs.symm.trans hemp)
      subst hx0
      rcases hnil rfl with ⟨hdeg, h0⟩
      have hterm0 : d.tree.IsTerminalNode (v ++ [0]) :=
        (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inr h0)
      have hno_nt_strict : ∀ u, d.tree.IsNonterminalNode u → u ≠ v → ¬ v <+: u := by
        intro u hunt huv ⟨suf, hsuf⟩
        cases suf with
        | nil => exact huv (by simpa using hsuf.symm)
        | cons j js =>
          have hj0 : j = 0 := by
            have hlt := lt_outDegree_of_isNode_child
              (isNode_of_prefix (u := v ++ [j]) ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
                (LabeledOrderedTree.isNode_of_isNonterminalNode hunt))
            omega
          subst hj0
          exact ex2_not_under_term_child inv hterm0 hunt
            ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
      refine ⟨?_, ?_, 0, ?_⟩
      · intro bnd hpre hb
        by_cases hbv : bnd = v
        · subst hbv
          have hd2 := ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).2.1
          omega
        · exact hno_nt_strict bnd
            ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).1 hbv hpre
      · intro p hp
        rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, ntA, ntB, _, _, hAp, hBp, _⟩
        exact ⟨hno_nt_strict p.1 ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨ntA, hAp⟩)
            (hnoctx p hp).1,
          hno_nt_strict p.2 ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨ntB, hBp⟩)
            (hnoctx p hp).2⟩
      · rw [subtreeFrontier_unary hdeg, subtreeFrontier_of_eps_leaf inv h0]; rfl
    · exfalso
      rcases hctx with ⟨w', hw'⟩ | ⟨u', hu'⟩
      · rcases inv.ctx_props (v, w') hw' with
          ⟨_, _, _, _, _, _, _, ntA, ntB, _, _, hAv, _, _, _, _, _, r, hr, hlhs, _⟩
        have hAZ : ntA = ntZ := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
          (hAv.symm.trans hv)))
        subst hAZ; exact (hZ_no_ctx r hr ntB).1 hlhs
      · rcases inv.ctx_props (u', v) hu' with
          ⟨_, _, _, _, _, _, _, ntA, ntB, _, _, _, hBv, _, _, _, _, r, hr, hlhs, _⟩
        have hBZ : ntB = ntZ := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
          (hBv.symm.trans hv)))
        subst hBZ; exact (hZ_no_ctx r hr ntA).2 hlhs

private theorem ex2_left_ctx_sub {d : DerivationTree Ex2T Ex2N} {w : List Ex2T}
    (inv : TreeInv example2Grammar d) (hfront : d.tree.frontier = w.map Symbol.terminal)
    {ntA ntD : Ex2N} {ch zT : Ex2T}
    (hA_cf : ∀ r ∈ example2Grammar.rules, r.lhs = [.nonterminal ntA] →
      r.rhs = [.terminal ch, .nonterminal ntA])
    (hA_ctx : ∀ r ∈ example2Grammar.rules, ∀ ntB C' D' : Ex2N,
      (r.lhs = [.nonterminal ntA, .nonterminal ntB] →
        r.rhs = [.nonterminal C', .nonterminal D'] → C' = ntD) ∧
      r.lhs ≠ [.nonterminal ntB, .nonterminal ntA])
    (hD_rules : ∀ r ∈ example2Grammar.rules, r.lhs = [.nonterminal ntD] →
      r.rhs = [zT].map Symbol.terminal ++ [.nonterminal ntD] ++
        ([] : List Ex2T).map Symbol.terminal ∨ r.rhs = [])
    (hD_no_ctx : ∀ r ∈ example2Grammar.rules, ∀ ntB : Ex2N,
      r.lhs ≠ [.nonterminal ntD, .nonterminal ntB] ∧ r.lhs ≠ [.nonterminal ntB, .nonterminal ntD])
    {v : TreeAddr} (hlab : d.tree.labelAt v = some (some (.nonterminal ntA))) :
    (∀ bnd, v <+: bnd → ¬ d.tree.IsBranchingNonterminal bnd) ∧
    (∃ u, v <+: u ∧ d.tree.labelAt u = some (some (.nonterminal ntA)) ∧
      OnRightSpine d.tree v u ∧
      (∀ p ∈ d.ctxPairs, v <+: p.1 → p.1 = u) ∧ (∀ p ∈ d.ctxPairs, ¬ v <+: p.2)) ∧
    ∃ i r : ℕ, subtreeFrontier d.tree v =
      (List.replicate i ch ++ List.replicate r zT).map Symbol.terminal := by
  refine ex2_subtree_ind (d := d) (nt := ntA) (P := fun v =>
      (∀ bnd, v <+: bnd → ¬ d.tree.IsBranchingNonterminal bnd) ∧
      (∃ u, v <+: u ∧ d.tree.labelAt u = some (some (.nonterminal ntA)) ∧
        OnRightSpine d.tree v u ∧
        (∀ p ∈ d.ctxPairs, v <+: p.1 → p.1 = u) ∧ (∀ p ∈ d.ctxPairs, ¬ v <+: p.2)) ∧
      ∃ i r : ℕ, subtreeFrontier d.tree v =
        (List.replicate i ch ++ List.replicate r zT).map Symbol.terminal) ?_ hlab
  · intro v s hs hv ih
    rcases (nodeRuleAt_iff _ _ _ _).mp (ex2_nodeRule_of_nt inv hfront hv) with
      ⟨_, _, _, _, _, _, r, hr, hlhs, hrhs⟩ |
      ⟨hnoctx, x, y, ntE, hdeg, hx, hE, hy, r, hr, hlhs, hrhs⟩ |
      ⟨_, x, _, _, r, hr, hlhs, hrhs⟩ |
      ⟨hctx, hdeg, C', hC'⟩
    · have := hA_cf r hr hlhs; rw [hrhs] at this; cases this
    · have hxyE : x = [ch] ∧ y = [] ∧ ntE = ntA := by
        have heq := hA_cf r hr hlhs; rw [hrhs] at heq
        cases x with
        | nil => simp at heq
        | cons x0 xs =>
          simp only [List.map_cons, List.cons_append] at heq
          rcases List.cons.inj heq with ⟨hx0, htail⟩
          cases xs with
          | nil =>
            have htail' : Symbol.nonterminal ntE :: y.map Symbol.terminal =
                [Symbol.nonterminal ntA] := by simpa using htail
            rcases List.cons.inj htail' with ⟨hEA, hy0⟩
            exact ⟨congrArg (· :: []) (Symbol.terminal.inj hx0),
              List.map_eq_nil_iff.mp hy0, Symbol.nonterminal.inj hEA⟩
          | cons _ _ => simp at htail
      rcases hxyE with ⟨hx_eq, hy_eq, hE_eq⟩
      subst hx_eq; subst hy_eq; subst ntE
      have hdeg' : d.tree.outDegree v = 2 := by simpa using hdeg
      have hE' : d.tree.labelAt (v ++ [1]) = some (some (.nonterminal ntA)) := by simpa using hE
      have h0_term : d.tree.IsTerminalNode (v ++ [0]) :=
        (LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨ch, by simpa using hx 0 (by simp)⟩)
      have hsub_nt : ∀ u, d.tree.IsNonterminalNode u → u ≠ v → v <+: u → v ++ [1] <+: u := by
        intro u hunt huv ⟨suf, hsuf⟩
        cases suf with
        | nil => exact (huv (by simpa using hsuf.symm)).elim
        | cons j js =>
          have hj_lt : j < 2 := by
            have := lt_outDegree_of_isNode_child
              (isNode_of_prefix (u := v ++ [j]) ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
                (LabeledOrderedTree.isNode_of_isNonterminalNode hunt))
            omega
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact (ex2_not_under_term_child inv h0_term hunt
              ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩).elim
          · exact ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
      rcases ex2_exists_subtree hE' with ⟨sub, hc⟩
      rcases ih (v ++ [1]) sub (subtreeAt_child_sizeOf_lt hs hc) hc hE' with
        ⟨hbr_c, ⟨u, hu_pre, hu_lab, hu_sp, hu_uniq, hu_no2⟩, i, r', hfr_c⟩
      have hv1_pre : v <+: v ++ [1] := ⟨[1], rfl⟩
      rcases (onRightSpine_iff _ _ _).mp hu_sp with ⟨hu_nd, _, hu_sp_step⟩
      refine ⟨?_, ⟨u, hv1_pre.trans hu_pre, hu_lab, ?_, ?_, ?_⟩, i + 1, r', ?_⟩
      · intro bnd hpre hb
        by_cases hbv : bnd = v
        · subst hbv
          exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
            ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).2.2.1 h0_term
        · exact hbr_c bnd (hsub_nt bnd
            ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).1 hbv hpre) hb
      · rw [onRightSpine_iff]
        refine ⟨hu_nd, hv1_pre.trans hu_pre, fun q m hqm hvq j hmj hqj => ?_⟩
        by_cases hqv : q = v
        · subst hqv
          have hm1 : m = 1 := by
            rcases prefix_or_prefix_of_prefix_same hqm hu_pre with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hm : m = 1 ∧ t = [] := by simpa [List.append_assoc] using ht
              exact hm.1
            · have hm : 1 = m ∧ t = [] := by simpa [List.append_assoc] using ht
              exact hm.1.symm
          have hjlt : j < 2 := by have := lt_outDegree_of_isNode_child hqj; omega
          omega
        · have hv1q : v ++ [1] <+: q :=
            prefix_step_of_strict_prefix hvq (fun h => hqv h.symm)
              ((List.prefix_append _ _).trans hqm) hu_pre
          exact hu_sp_step q m hqm hv1q j hmj hqj
      · intro p hp hpre
        rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, Ap, _, _, _, hAp, _⟩
        exact hu_uniq p hp (hsub_nt p.1
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨Ap, hAp⟩) (hnoctx p hp).1 hpre)
      · intro p hp hpre
        rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, _, Bp, _, _, _, hBp, _⟩
        exact hu_no2 p hp (hsub_nt p.2
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨Bp, hBp⟩) (hnoctx p hp).2 hpre)
      · rw [subtreeFrontier_linear_nt inv hdeg hx hy]
        simp only [List.length_singleton]
        rw [hfr_c]
        simp [List.replicate_succ, List.map_append]
    · have := hA_cf r hr hlhs; rw [hrhs] at this
      have hmem : Symbol.nonterminal ntA ∈ x.map Symbol.terminal := by rw [this]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
    · have hC_eq : C' = ntD := by
        rcases hctx with ⟨w', hw'⟩ | ⟨u', hu'⟩
        · rcases inv.ctx_props (v, w') hw' with
            ⟨_, _, _, _, _, _, _, A', B', C'', D'', hA', _, _, hC'', _, _, r, hr, hlhs, hrhs⟩
          have hAA : A' = ntA := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
            (hA'.symm.trans hv)))
          have hCC : C'' = C' := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
            (hC''.symm.trans hC')))
          subst hAA; subst hCC; exact (hA_ctx r hr B' C'' D'').1 hlhs hrhs
        · exfalso
          rcases inv.ctx_props (u', v) hu' with
            ⟨_, _, _, _, _, _, _, A', B', _, _, _, hB', _, _, _, _, r, hr, hlhs, _⟩
          have hBA : B' = ntA := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
            (hB'.symm.trans hv)))
          subst hBA; exact (hA_ctx r hr A' ntD ntD).2 hlhs
      subst C'
      rcases ex2_phase2_sub inv hfront hD_rules hD_no_ctx hC' with ⟨hbr_D, hctx_D, r', hfr_D⟩
      have hstrict : ∀ u, d.tree.IsNode u → u ≠ v → v <+: u → v ++ [0] <+: u := by
        intro u hun huv ⟨suf, hsuf⟩
        cases suf with
        | nil => exact (huv (by simpa using hsuf.symm)).elim
        | cons j js =>
          have hj0 : j = 0 := by
            have := lt_outDegree_of_isNode_child
              (isNode_of_prefix (u := v ++ [j]) ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩ hun)
            omega
          subst hj0; exact ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
      refine ⟨?_, ⟨v, List.prefix_rfl, hv, ?_, ?_, ?_⟩, 0, r', ?_⟩
      · intro bnd hpre hb
        by_cases hbv : bnd = v
        · subst hbv
          have hd2 := ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).2.1
          omega
        · exact hbr_D bnd (hstrict bnd (LabeledOrderedTree.isNode_of_isNonterminalNode
            ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).1) hbv hpre) hb
      · rw [onRightSpine_iff]
        refine ⟨LabeledOrderedTree.isNode_of_isNonterminalNode
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨ntA, hv⟩),
          List.prefix_rfl, fun q m hqm hvq _ _ _ => ?_⟩
        have h1 := hqm.length_le; have h2 := hvq.length_le; simp at h1; omega
      · intro p hp hpre
        by_cases heq : p.1 = v
        · exact heq
        · exfalso
          rcases inv.ctx_props p hp with ⟨hn1, _⟩
          exact (hctx_D p hp).1 (hstrict p.1 hn1 heq hpre)
      · intro p hp hpre
        by_cases heq : p.2 = v
        · rcases inv.ctx_props p hp with
            ⟨_, _, _, _, _, _, _, A', B', _, _, _, hB', _, _, _, _, r, hr, hlhs, _⟩
          rw [heq] at hB'
          have hBA : B' = ntA := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
            (hB'.symm.trans hv)))
          subst hBA; exact (hA_ctx r hr A' ntD ntD).2 hlhs
        · rcases inv.ctx_props p hp with ⟨_, _, hn2, _⟩
          exact (hctx_D p hp).2 (hstrict p.2 hn2 heq hpre)
      · rw [subtreeFrontier_unary hdeg, hfr_D, ex2_rep_sing, ex2_rep_nil]; simp

private theorem ex2_right_ctx_sub {d : DerivationTree Ex2T Ex2N} {w : List Ex2T}
    (inv : TreeInv example2Grammar d) (hfront : d.tree.frontier = w.map Symbol.terminal)
    {ntA ntD : Ex2N} {ch zT : Ex2T}
    (hA_cf : ∀ r ∈ example2Grammar.rules, r.lhs = [.nonterminal ntA] →
      r.rhs = [.nonterminal ntA, .terminal ch])
    (hA_ctx : ∀ r ∈ example2Grammar.rules, ∀ ntB C' D' : Ex2N,
      (r.lhs = [.nonterminal ntB, .nonterminal ntA] →
        r.rhs = [.nonterminal C', .nonterminal D'] → D' = ntD) ∧
      r.lhs ≠ [.nonterminal ntA, .nonterminal ntB])
    (hD_rules : ∀ r ∈ example2Grammar.rules, r.lhs = [.nonterminal ntD] →
      r.rhs = ([] : List Ex2T).map Symbol.terminal ++ [.nonterminal ntD] ++
        [zT].map Symbol.terminal ∨ r.rhs = [])
    (hD_no_ctx : ∀ r ∈ example2Grammar.rules, ∀ ntB : Ex2N,
      r.lhs ≠ [.nonterminal ntD, .nonterminal ntB] ∧ r.lhs ≠ [.nonterminal ntB, .nonterminal ntD])
    {v : TreeAddr} (hlab : d.tree.labelAt v = some (some (.nonterminal ntA))) :
    (∀ bnd, v <+: bnd → ¬ d.tree.IsBranchingNonterminal bnd) ∧
    (∃ u, v <+: u ∧ d.tree.labelAt u = some (some (.nonterminal ntA)) ∧
      OnLeftSpine d.tree v u ∧
      (∀ p ∈ d.ctxPairs, v <+: p.2 → p.2 = u) ∧ (∀ p ∈ d.ctxPairs, ¬ v <+: p.1)) ∧
    ∃ r i : ℕ, subtreeFrontier d.tree v =
      (List.replicate r zT ++ List.replicate i ch).map Symbol.terminal := by
  refine ex2_subtree_ind (d := d) (nt := ntA) (P := fun v =>
      (∀ bnd, v <+: bnd → ¬ d.tree.IsBranchingNonterminal bnd) ∧
      (∃ u, v <+: u ∧ d.tree.labelAt u = some (some (.nonterminal ntA)) ∧
        OnLeftSpine d.tree v u ∧
        (∀ p ∈ d.ctxPairs, v <+: p.2 → p.2 = u) ∧ (∀ p ∈ d.ctxPairs, ¬ v <+: p.1)) ∧
      ∃ r i : ℕ, subtreeFrontier d.tree v =
        (List.replicate r zT ++ List.replicate i ch).map Symbol.terminal) ?_ hlab
  · intro v s hs hv ih
    rcases (nodeRuleAt_iff _ _ _ _).mp (ex2_nodeRule_of_nt inv hfront hv) with
      ⟨_, _, _, _, _, _, r, hr, hlhs, hrhs⟩ |
      ⟨hnoctx, x, y, ntE, hdeg, hx, hE, hy, r, hr, hlhs, hrhs⟩ |
      ⟨_, x, _, _, r, hr, hlhs, hrhs⟩ |
      ⟨hctx, hdeg, D', hD'⟩
    · have := hA_cf r hr hlhs; rw [hrhs] at this; cases this
    · have hxyE : x = [] ∧ y = [ch] ∧ ntE = ntA := by
        have heq := hA_cf r hr hlhs; rw [hrhs] at heq
        cases x with
        | cons _ _ => simp at heq
        | nil =>
          simp only [List.map_nil, List.nil_append, List.singleton_append] at heq
          rcases List.cons.inj heq with ⟨hEA, hy'⟩
          cases y with
          | nil => simp at hy'
          | cons y0 ys =>
            rcases List.cons.inj hy' with ⟨hy0, hys⟩
            exact ⟨rfl, by rw [Symbol.terminal.inj hy0, List.map_eq_nil_iff.mp hys],
              Symbol.nonterminal.inj hEA⟩
      rcases hxyE with ⟨hx_eq, hy_eq, hE_eq⟩
      subst hx_eq; subst hy_eq; subst ntE
      have hdeg' : d.tree.outDegree v = 2 := by simpa using hdeg
      have hE' : d.tree.labelAt (v ++ [0]) = some (some (.nonterminal ntA)) := by simpa using hE
      have h1_term : d.tree.IsTerminalNode (v ++ [1]) :=
        (LabeledOrderedTree.isTerminalNode_iff _ _).mpr
          (Or.inl ⟨ch, by simpa using hy 0 (by simp)⟩)
      have hsub_nt : ∀ u, d.tree.IsNonterminalNode u → u ≠ v → v <+: u → v ++ [0] <+: u := by
        intro u hunt huv ⟨suf, hsuf⟩
        cases suf with
        | nil => exact (huv (by simpa using hsuf.symm)).elim
        | cons j js =>
          have hj_lt : j < 2 := by
            have := lt_outDegree_of_isNode_child
              (isNode_of_prefix (u := v ++ [j]) ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
                (LabeledOrderedTree.isNode_of_isNonterminalNode hunt))
            omega
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
          · exact (ex2_not_under_term_child inv h1_term hunt
              ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩).elim
      rcases ex2_exists_subtree hE' with ⟨sub, hc⟩
      rcases ih (v ++ [0]) sub (subtreeAt_child_sizeOf_lt hs hc) hc hE' with
        ⟨hbr_c, ⟨u, hu_pre, hu_lab, hu_sp, hu_uniq, hu_no1⟩, r', i, hfr_c⟩
      have hv0_pre : v <+: v ++ [0] := ⟨[0], rfl⟩
      rcases (onLeftSpine_iff _ _ _).mp hu_sp with ⟨hu_nd, _, hu_sp_step⟩
      refine ⟨?_, ⟨u, hv0_pre.trans hu_pre, hu_lab, ?_, ?_, ?_⟩, r', i + 1, ?_⟩
      · intro bnd hpre hb
        by_cases hbv : bnd = v
        · subst hbv
          exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode
            ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).2.2.2 h1_term
        · exact hbr_c bnd (hsub_nt bnd
            ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).1 hbv hpre) hb
      · rw [onLeftSpine_iff]
        refine ⟨hu_nd, hv0_pre.trans hu_pre, fun q m hqm hvq j hjm hqj => ?_⟩
        by_cases hqv : q = v
        · subst hqv
          have hm0 : m = 0 := by
            rcases prefix_or_prefix_of_prefix_same hqm hu_pre with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hm : m = 0 ∧ t = [] := by simpa [List.append_assoc] using ht
              exact hm.1
            · have hm : 0 = m ∧ t = [] := by simpa [List.append_assoc] using ht
              exact hm.1.symm
          omega
        · have hv0q : v ++ [0] <+: q :=
            prefix_step_of_strict_prefix hvq (fun h => hqv h.symm)
              ((List.prefix_append _ _).trans hqm) hu_pre
          exact hu_sp_step q m hqm hv0q j hjm hqj
      · intro p hp hpre
        rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, _, Bp, _, _, _, hBp, _⟩
        exact hu_uniq p hp (hsub_nt p.2
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨Bp, hBp⟩) (hnoctx p hp).2 hpre)
      · intro p hp hpre
        rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, Ap, _, _, _, hAp, _⟩
        exact hu_no1 p hp (hsub_nt p.1
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨Ap, hAp⟩) (hnoctx p hp).1 hpre)
      · rw [subtreeFrontier_linear_nt inv hdeg hx hy]
        simp only [List.length_nil]
        rw [hfr_c, List.replicate_succ', List.map_append]
        simp [List.map_append, List.append_assoc]
    · have := hA_cf r hr hlhs; rw [hrhs] at this
      have hmem : Symbol.nonterminal ntA ∈ x.map Symbol.terminal := by rw [this]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
    · have hD_eq : D' = ntD := by
        rcases hctx with ⟨w', hw'⟩ | ⟨u', hu'⟩
        · exfalso
          rcases inv.ctx_props (v, w') hw' with
            ⟨_, _, _, _, _, _, _, A', B', _, _, hA', _, _, _, _, _, r, hr, hlhs, _⟩
          have hAA : A' = ntA := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
            (hA'.symm.trans hv)))
          subst hAA; exact (hA_ctx r hr B' ntD ntD).2 hlhs
        · rcases inv.ctx_props (u', v) hu' with
            ⟨_, _, _, _, _, _, _, A', B', C'', D'', _, hB', _, _, _, hD'', r, hr, hlhs, hrhs⟩
          have hBA : B' = ntA := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
            (hB'.symm.trans hv)))
          have hDD : D'' = D' := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
            (hD''.symm.trans hD')))
          subst hBA; subst hDD; exact (hA_ctx r hr A' C'' D'').1 hlhs hrhs
      subst D'
      rcases ex2_phase2_sub inv hfront hD_rules hD_no_ctx hD' with ⟨hbr_D, hctx_D, r', hfr_D⟩
      have hstrict : ∀ u, d.tree.IsNode u → u ≠ v → v <+: u → v ++ [0] <+: u := by
        intro u hun huv ⟨suf, hsuf⟩
        cases suf with
        | nil => exact (huv (by simpa using hsuf.symm)).elim
        | cons j js =>
          have hj0 : j = 0 := by
            have := lt_outDegree_of_isNode_child
              (isNode_of_prefix (u := v ++ [j]) ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩ hun)
            omega
          subst hj0; exact ⟨js, by rw [← hsuf]; simp [List.append_assoc]⟩
      refine ⟨?_, ⟨v, List.prefix_rfl, hv, ?_, ?_, ?_⟩, r', 0, ?_⟩
      · intro bnd hpre hb
        by_cases hbv : bnd = v
        · subst hbv
          have hd2 := ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).2.1
          omega
        · exact hbr_D bnd (hstrict bnd (LabeledOrderedTree.isNode_of_isNonterminalNode
            ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).1) hbv hpre) hb
      · rw [onLeftSpine_iff]
        refine ⟨LabeledOrderedTree.isNode_of_isNonterminalNode
            ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨ntA, hv⟩),
          List.prefix_rfl, fun q m hqm hvq _ _ _ => ?_⟩
        have h1 := hqm.length_le; have h2 := hvq.length_le; simp at h1; omega
      · intro p hp hpre
        by_cases heq : p.2 = v
        · exact heq
        · exfalso
          rcases inv.ctx_props p hp with ⟨_, _, hn2, _⟩
          exact (hctx_D p hp).2 (hstrict p.2 hn2 heq hpre)
      · intro p hp hpre
        by_cases heq : p.1 = v
        · rcases inv.ctx_props p hp with
            ⟨_, _, _, _, _, _, _, A', B', _, _, hA', _, _, _, _, _, r, hr, hlhs, _⟩
          rw [heq] at hA'
          have hAA : A' = ntA := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
            (hA'.symm.trans hv)))
          subst hAA; exact (hA_ctx r hr B' ntD ntD).2 hlhs
        · rcases inv.ctx_props p hp with ⟨hn1, _⟩
          exact (hctx_D p hp).1 (hstrict p.1 hn1 heq hpre)
      · rw [subtreeFrontier_unary hdeg, hfr_D, ex2_rep_sing, ex2_rep_nil]; simp

private theorem ex2_B_sub {d : DerivationTree Ex2T Ex2N} {w : List Ex2T}
    (inv : TreeInv example2Grammar d) (hfront : d.tree.frontier = w.map Symbol.terminal)
    {v : TreeAddr} (hlab : d.tree.labelAt v = some (some (.nonterminal .B))) :
    (∀ bnd, v <+: bnd → ¬ d.tree.IsBranchingNonterminal bnd) ∧
    (∀ p ∈ d.ctxPairs, ¬ v <+: p.1 ∧ ¬ v <+: p.2) ∧
    ∃ j m : ℕ, subtreeFrontier d.tree v =
      (List.replicate j Ex2T.b ++ List.replicate m Ex2T.zero ++
        List.replicate m Ex2T.one ++ List.replicate j Ex2T.c).map Symbol.terminal := by
  refine ex2_subtree_ind (d := d) (nt := .B) (P := fun v =>
      (∀ bnd, v <+: bnd → ¬ d.tree.IsBranchingNonterminal bnd) ∧
      (∀ p ∈ d.ctxPairs, ¬ v <+: p.1 ∧ ¬ v <+: p.2) ∧
      ∃ j m : ℕ, subtreeFrontier d.tree v =
        (List.replicate j Ex2T.b ++ List.replicate m Ex2T.zero ++
          List.replicate m Ex2T.one ++ List.replicate j Ex2T.c).map Symbol.terminal) ?_ hlab
  · intro v s hs hv ih
    have hB_cf : ∀ r ∈ example2Grammar.rules, r.lhs = [.nonterminal .B] →
        r.rhs = [.terminal .b, .nonterminal .B, .terminal .c] ∨ r.rhs = [.nonterminal .E] := by
      intro r hr hlhs
      simp only [example2Grammar, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [mkEx2Rule]
    rcases (nodeRuleAt_iff _ _ _ _).mp (ex2_nodeRule_of_nt inv hfront hv) with
      ⟨_, _, _, _, _, _, r, hr, hlhs, hrhs⟩ |
      ⟨hnoctx, x, y, E', hdeg, hx, hE', hy, r, hr, hlhs, hrhs⟩ |
      ⟨_, x, _, _, r, hr, hlhs, hrhs⟩ |
      ⟨hctx, _, _, _⟩
    · rcases hB_cf r hr hlhs with h | h <;> rw [hrhs] at h <;> cases h
    · rcases hB_cf r hr hlhs with h7 | h11
      · rw [hrhs] at h7
        have hxy : x = [.b] ∧ y = [.c] ∧ E' = .B := by
          cases x with
          | nil => simp at h7
          | cons x0 xs =>
            simp only [List.map_cons, List.cons_append] at h7
            rcases List.cons.inj h7 with ⟨hx0, htail⟩
            cases xs with
            | cons _ _ => simp at htail
            | nil =>
              have htail' : Symbol.nonterminal E' :: y.map Symbol.terminal =
                  [Symbol.nonterminal .B, Symbol.terminal .c] := by simpa using htail
              rcases List.cons.inj htail' with ⟨hEB, hy'⟩
              cases y with
              | nil => simp at hy'
              | cons y0 ys =>
                rcases List.cons.inj hy' with ⟨hy0, hys⟩
                exact ⟨congrArg (· :: []) (Symbol.terminal.inj hx0),
                  by rw [Symbol.terminal.inj hy0, List.map_eq_nil_iff.mp hys],
                  Symbol.nonterminal.inj hEB⟩
        rcases hxy with ⟨hx_eq, hy_eq, hE_eq⟩
        subst hx_eq; subst hy_eq; subst E'
        have hdeg' : d.tree.outDegree v = 3 := by simpa using hdeg
        have hE'' : d.tree.labelAt (v ++ [1]) = some (some (.nonterminal .B)) := by simpa using hE'
        have h0_term : d.tree.IsTerminalNode (v ++ [0]) :=
          (LabeledOrderedTree.isTerminalNode_iff _ _).mpr
            (Or.inl ⟨.b, by simpa using hx 0 (by simp)⟩)
        have h2_term : d.tree.IsTerminalNode (v ++ [2]) :=
          (LabeledOrderedTree.isTerminalNode_iff _ _).mpr
            (Or.inl ⟨.c, by simpa using hy 0 (by simp)⟩)
        have hsub_nt : ∀ u, d.tree.IsNonterminalNode u → u ≠ v → v <+: u → v ++ [1] <+: u := by
          intro u hunt huv ⟨suf, hsuf⟩
          cases suf with
          | nil => exact (huv (by simpa using hsuf.symm)).elim
          | cons i is =>
            have hi_lt : i < 3 := by
              have := lt_outDegree_of_isNode_child
                (isNode_of_prefix (u := v ++ [i]) ⟨is, by rw [← hsuf]; simp [List.append_assoc]⟩
                  (LabeledOrderedTree.isNode_of_isNonterminalNode hunt))
              omega
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
            · exact (ex2_not_under_term_child inv h0_term hunt
                ⟨is, by rw [← hsuf]; simp [List.append_assoc]⟩).elim
            · exact ⟨is, by rw [← hsuf]; simp [List.append_assoc]⟩
            · exact (ex2_not_under_term_child inv h2_term hunt
                ⟨is, by rw [← hsuf]; simp [List.append_assoc]⟩).elim
        rcases ex2_exists_subtree hE'' with ⟨sub, hc⟩
        rcases ih (v ++ [1]) sub (subtreeAt_child_sizeOf_lt hs hc) hc hE'' with
          ⟨hbr_c, hctx_c, j, m, hfr_c⟩
        refine ⟨?_, ?_, j + 1, m, ?_⟩
        · intro bnd hpre hb
          by_cases hbv : bnd = v
          · subst hbv
            have hd2 := ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).2.1
            omega
          · exact hbr_c bnd (hsub_nt bnd
              ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).1 hbv hpre) hb
        · intro p hp
          rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, Ap, Bp, _, _, hAp, hBp, _⟩
          exact ⟨fun h => (hctx_c p hp).1 (hsub_nt p.1
              ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨Ap, hAp⟩) (hnoctx p hp).1 h),
            fun h => (hctx_c p hp).2 (hsub_nt p.2
              ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨Bp, hBp⟩) (hnoctx p hp).2 h)⟩
        · rw [subtreeFrontier_linear_nt inv hdeg hx hy]
          simp only [List.length_singleton]
          rw [hfr_c, List.replicate_succ, List.replicate_succ', List.map_append]
          simp [List.map_append, List.append_assoc]
      · rw [hrhs] at h11
        have hxy : x = [] ∧ y = [] ∧ E' = .E := by
          cases x with
          | cons _ _ => simp at h11
          | nil =>
            have h11' : Symbol.nonterminal E' :: y.map Symbol.terminal =
                [Symbol.nonterminal .E] := by simpa using h11
            rcases List.cons.inj h11' with ⟨hEE, hy'⟩
            exact ⟨rfl, List.map_eq_nil_iff.mp hy', Symbol.nonterminal.inj hEE⟩
        rcases hxy with ⟨hx_eq, hy_eq, hE_eq⟩
        subst hx_eq; subst hy_eq; subst E'
        simp only [List.length_nil, zero_add, add_zero] at hdeg hE'
        have hE_rules : ∀ r ∈ example2Grammar.rules, r.lhs = [.nonterminal .E] →
            r.rhs = ([Ex2T.zero].map Symbol.terminal ++ [.nonterminal .E] ++
              [Ex2T.one].map Symbol.terminal) ∨ r.rhs = [] := by
          intro r' hr' hl'
          simp only [example2Grammar, Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp_all [mkEx2Rule]
        have hE_no_ctx : ∀ r ∈ example2Grammar.rules, ∀ ntB : Ex2N,
            r.lhs ≠ [.nonterminal .E, .nonterminal ntB] ∧
              r.lhs ≠ [.nonterminal ntB, .nonterminal .E] := by
          intro r' hr' B'
          simp only [example2Grammar, Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [mkEx2Rule]
        rcases ex2_phase2_sub inv hfront hE_rules hE_no_ctx hE' with ⟨hbr_E, hctx_E, m, hfr_E⟩
        have hstrict : ∀ u, d.tree.IsNode u → u ≠ v → v <+: u → v ++ [0] <+: u := by
          intro u hun huv ⟨suf, hsuf⟩
          cases suf with
          | nil => exact (huv (by simpa using hsuf.symm)).elim
          | cons i is =>
            have hi0 : i = 0 := by
              have hpre_i : v ++ [i] <+: u := ⟨is, by rw [← hsuf]; simp [List.append_assoc]⟩
              have := lt_outDegree_of_isNode_child (isNode_of_prefix hpre_i hun)
              omega
            subst hi0; exact ⟨is, by rw [← hsuf]; simp [List.append_assoc]⟩
        refine ⟨?_, ?_, 0, m, ?_⟩
        · intro bnd hpre hb
          by_cases hbv : bnd = v
          · subst hbv
            have hd2 := ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).2.1
            omega
          · exact hbr_E bnd (hstrict bnd (LabeledOrderedTree.isNode_of_isNonterminalNode
              ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).1) hbv hpre) hb
        · intro p hp
          rcases inv.ctx_props p hp with ⟨hn1, _, hn2, _⟩
          exact ⟨fun h => (hctx_E p hp).1 (hstrict p.1 hn1 (hnoctx p hp).1 h),
            fun h => (hctx_E p hp).2 (hstrict p.2 hn2 (hnoctx p hp).2 h)⟩
        · rw [subtreeFrontier_unary hdeg, hfr_E, ex2_rep_sing, ex2_rep_sing]; simp [List.map_append]
    · rcases hB_cf r hr hlhs with h | h <;> rw [hrhs] at h
      · have hmem : Symbol.nonterminal Ex2N.B ∈ x.map Symbol.terminal := by rw [h]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
      · have hmem : Symbol.nonterminal Ex2N.E ∈ x.map Symbol.terminal := by rw [h]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
    · exfalso
      rcases hctx with ⟨w', hw'⟩ | ⟨u', hu'⟩
      · rcases inv.ctx_props (v, w') hw' with
          ⟨_, _, _, _, _, _, _, A', _, _, _, hA', _, _, _, _, _, r, hr, hlhs, _⟩
        have hAB : A' = .B := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
          (hA'.symm.trans hv)))
        subst hAB
        simp only [example2Grammar, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [mkEx2Rule] at hlhs
      · rcases inv.ctx_props (u', v) hu' with
          ⟨_, _, _, _, _, _, _, _, B', _, _, _, hB', _, _, _, _, r, hr, hlhs, _⟩
        have hBB : B' = .B := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
          (hB'.symm.trans hv)))
        subst hBB
        simp only [example2Grammar, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [mkEx2Rule] at hlhs

private theorem ex2_unique_branch {d : DerivationTree Ex2T Ex2N} {w : List Ex2T}
    (inv : TreeInv example2Grammar d) (hfront : d.tree.frontier = w.map Symbol.terminal)
    {v : TreeAddr} {ntA ntB ntC : Ex2N}
    (hlab : d.tree.labelAt v = some (some (.nonterminal ntA)))
    (honly : ∀ r ∈ example2Grammar.rules, r.lhs = [.nonterminal ntA] →
      r.rhs = [.nonterminal ntB, .nonterminal ntC])
    (hno_ctx : ∀ r ∈ example2Grammar.rules, ∀ M : Ex2N,
      r.lhs ≠ [.nonterminal ntA, .nonterminal M] ∧ r.lhs ≠ [.nonterminal M, .nonterminal ntA]) :
    d.tree.outDegree v = 2 ∧
    d.tree.labelAt (v ++ [0]) = some (some (.nonterminal ntB)) ∧
    d.tree.labelAt (v ++ [1]) = some (some (.nonterminal ntC)) ∧
    (∀ p ∈ d.ctxPairs, p.1 ≠ v ∧ p.2 ≠ v) := by
  rcases (nodeRuleAt_iff _ _ _ _).mp (ex2_nodeRule_of_nt inv hfront hlab) with
    ⟨hnc, B', C', hdeg, h0, h1, r, hr, hlhs, hrhs⟩ |
    ⟨_, x, y, ntE, _, _, _, _, r, hr, hlhs, hrhs⟩ |
    ⟨_, x, _, _, r, hr, hlhs, hrhs⟩ |
    ⟨hctx, _, _, _⟩
  · have hEq := honly r hr hlhs; rw [hrhs] at hEq
    rcases List.cons.inj hEq with ⟨hB, hC⟩
    have hBB : B' = ntB := Symbol.nonterminal.inj hB
    have hCC : C' = ntC := Symbol.nonterminal.inj (List.cons.inj hC).1
    subst hBB; subst hCC; exact ⟨hdeg, h0, h1, hnc⟩
  · exfalso
    have hEq := honly r hr hlhs; rw [hrhs] at hEq
    have hc := congrArg (List.countP fun sym : Symbol Ex2T Ex2N =>
      match sym with | .nonterminal _ => true | .terminal _ => false) hEq
    simp [List.countP_append, List.countP_map, Function.comp_def] at hc
  · exfalso
    have hEq := honly r hr hlhs; rw [hrhs] at hEq
    have hmem : Symbol.nonterminal ntB ∈ x.map Symbol.terminal := by rw [hEq]; simp
    rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
  · exfalso
    rcases hctx with ⟨w', hw'⟩ | ⟨u', hu'⟩
    · rcases inv.ctx_props (v, w') hw' with
        ⟨_, _, _, _, _, _, _, A', M, _, _, hA', _, _, _, _, _, r, hr, hlhs, _⟩
      have hAA : A' = ntA := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
        (hA'.symm.trans hlab)))
      subst hAA; exact (hno_ctx r hr M).1 hlhs
    · rcases inv.ctx_props (u', v) hu' with
        ⟨_, _, _, _, _, _, _, M, B', _, _, _, hB', _, _, _, _, r, hr, hlhs, _⟩
      have hBA : B' = ntA := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj
        (hB'.symm.trans hlab)))
      subst hBA; exact (hno_ctx r hr M).2 hlhs

private theorem ex2_tree_decomp {d : DerivationTree Ex2T Ex2N} {w : List Ex2T}
    (hd : IsDerivationTree example2Grammar (.nonterminal example2Grammar.initial) d)
    (hfront : d.frontier = w.map Symbol.terminal) :
    d.tree.IsSlowBranchingOfDegree 4 ∧ d.CtxBoundOnNeighboring 1 ∧ d.CtxOnlyOnNeighboring ∧
    ∃ i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂ : ℕ, w = example2Word i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂ := by
  have hfront' : d.tree.frontier = w.map Symbol.terminal := by
    simpa [DerivationTree.frontier_eq] using hfront
  have inv : TreeInv example2Grammar d :=
    treeInv_of_isDerivationTree example2Grammar_isLinearCore hd
  have hS : d.tree.labelAt [] = some (some (.nonterminal .S)) := by
    simpa [example2Grammar] using isDerivationTree_root_label hd
  have hrule_elim : ∀ (P : GeneralRule Ex2T Ex2N → Prop),
      (P (mkEx2Rule .S [.nonterminal .S] [.nonterminal .A1, .nonterminal .X]) ∧
       P (mkEx2Rule .X [.nonterminal .X] [.nonterminal .A2, .nonterminal .Y]) ∧
       P (mkEx2Rule .Y [.nonterminal .Y] [.nonterminal .B, .nonterminal .Z]) ∧
       P (mkEx2Rule .Z [.nonterminal .Z] [.nonterminal .C1, .nonterminal .C2]) ∧
       P (mkEx2Rule .A1 [.nonterminal .A1] [.terminal .a, .nonterminal .A1]) ∧
       P (mkEx2Rule .A2 [.nonterminal .A2] [.nonterminal .A2, .terminal .a]) ∧
       P (mkEx2Rule .B [.nonterminal .B] [.terminal .b, .nonterminal .B, .terminal .c]) ∧
       P (mkEx2Rule .C1 [.nonterminal .C1] [.terminal .a, .nonterminal .C1]) ∧
       P (mkEx2Rule .C2 [.nonterminal .C2] [.nonterminal .C2, .terminal .b]) ∧
       P (mkEx2Rule .A1 [.nonterminal .A1, .nonterminal .A2]
         [.nonterminal .D1, .nonterminal .D2]) ∧
       P (mkEx2Rule .B [.nonterminal .B] [.nonterminal .E]) ∧
       P (mkEx2Rule .C1 [.nonterminal .C1, .nonterminal .C2]
         [.nonterminal .F1, .nonterminal .F2]) ∧
       P (mkEx2Rule .D1 [.nonterminal .D1] [.terminal .zero, .nonterminal .D1]) ∧
       P (mkEx2Rule .D2 [.nonterminal .D2] [.nonterminal .D2, .terminal .one]) ∧
       P (mkEx2Rule .E [.nonterminal .E] [.terminal .zero, .nonterminal .E, .terminal .one]) ∧
       P (mkEx2Rule .F1 [.nonterminal .F1] [.terminal .zero, .nonterminal .F1]) ∧
       P (mkEx2Rule .F2 [.nonterminal .F2] [.nonterminal .F2, .terminal .one]) ∧
       P (mkEx2Rule .D1 [.nonterminal .D1] []) ∧ P (mkEx2Rule .D2 [.nonterminal .D2] []) ∧
       P (mkEx2Rule .E [.nonterminal .E] []) ∧ P (mkEx2Rule .F1 [.nonterminal .F1] []) ∧
       P (mkEx2Rule .F2 [.nonterminal .F2] [])) →
      ∀ r ∈ example2Grammar.rules, P r := by
    intro P hP r hr
    simp only [example2Grammar, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hP]
  have h0 : d.tree.outDegree [] = 2 ∧ d.tree.labelAt [0] = some (some (.nonterminal .A1)) ∧
      d.tree.labelAt [1] = some (some (.nonterminal .X)) ∧
      (∀ p ∈ d.ctxPairs, p.1 ≠ [] ∧ p.2 ≠ []) := by
    simpa using ex2_unique_branch inv hfront' hS (ntB := .A1) (ntC := .X)
      (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule]))
  have h1 : d.tree.outDegree [1] = 2 ∧ d.tree.labelAt [1, 0] = some (some (.nonterminal .A2)) ∧
      d.tree.labelAt [1, 1] = some (some (.nonterminal .Y)) ∧
      (∀ p ∈ d.ctxPairs, p.1 ≠ [1] ∧ p.2 ≠ [1]) := by
    simpa using ex2_unique_branch inv hfront' h0.2.2.1 (ntB := .A2) (ntC := .Y)
      (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule]))
  have h2 : d.tree.outDegree [1, 1] = 2 ∧ d.tree.labelAt [1, 1, 0] = some (some (.nonterminal .B)) ∧
      d.tree.labelAt [1, 1, 1] = some (some (.nonterminal .Z)) ∧
      (∀ p ∈ d.ctxPairs, p.1 ≠ [1, 1] ∧ p.2 ≠ [1, 1]) := by
    simpa using ex2_unique_branch inv hfront' h1.2.2.1 (ntB := .B) (ntC := .Z)
      (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule]))
  have h3 : d.tree.outDegree [1, 1, 1] = 2 ∧
      d.tree.labelAt [1, 1, 1, 0] = some (some (.nonterminal .C1)) ∧
      d.tree.labelAt [1, 1, 1, 1] = some (some (.nonterminal .C2)) ∧
      (∀ p ∈ d.ctxPairs, p.1 ≠ [1, 1, 1] ∧ p.2 ≠ [1, 1, 1]) := by
    simpa using ex2_unique_branch inv hfront' h2.2.2.1 (ntB := .C1) (ntC := .C2)
      (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule]))
  have hsubA1 := ex2_left_ctx_sub inv hfront' (ntA := .A1) (ntD := .D1) (ch := .a) (zT := .zero)
    (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule]))
    (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule])) h0.2.1
  have hsubA2 := ex2_right_ctx_sub inv hfront' (ntA := .A2) (ntD := .D2) (ch := .a) (zT := .one)
    (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule]))
    (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule])) h1.2.1
  have hsubB := ex2_B_sub inv hfront' h2.2.1
  have hsubC1 := ex2_left_ctx_sub inv hfront' (ntA := .C1) (ntD := .F1) (ch := .a) (zT := .zero)
    (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule]))
    (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule])) h3.2.1
  have hsubC2 := ex2_right_ctx_sub inv hfront' (ntA := .C2) (ntD := .F2) (ch := .b) (zT := .one)
    (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule]))
    (hrule_elim _ (by simp [mkEx2Rule])) (hrule_elim _ (by simp [mkEx2Rule])) h3.2.2.1
  rcases hsubA1 with ⟨hbrA1, ⟨uA1, huA1_pre, huA1_lab, huA1_sp, huA1_uniq, huA1_no2⟩, i₁, r₁, hfrA1⟩
  rcases hsubA2 with ⟨hbrA2, ⟨uA2, huA2_pre, huA2_lab, huA2_sp, huA2_uniq, huA2_no1⟩, r₂, i₂, hfrA2⟩
  rcases hsubB with ⟨hbrB, hctxB, j, m, hfrB⟩
  rcases hsubC1 with ⟨hbrC1, ⟨uC1, huC1_pre, huC1_lab, huC1_sp, huC1_uniq, huC1_no2⟩, p₁, s₁, hfrC1⟩
  rcases hsubC2 with ⟨hbrC2, ⟨uC2, huC2_pre, huC2_lab, huC2_sp, huC2_uniq, huC2_no1⟩, s₂, p₂, hfrC2⟩
  have hpartition : ∀ v, d.tree.IsNode v →
      v = [] ∨ v = [1] ∨ v = [1, 1] ∨ v = [1, 1, 1] ∨
      [0] <+: v ∨ [1, 0] <+: v ∨ [1, 1, 0] <+: v ∨ [1, 1, 1, 0] <+: v ∨ [1, 1, 1, 1] <+: v := by
    intro v hv
    cases v with
    | nil => exact Or.inl rfl
    | cons a₀ r₀ =>
      have ha₀ : a₀ < 2 := h0.1 ▸ lt_outDegree_of_isNode_child (isNode_of_prefix ⟨r₀, rfl⟩ hv)
      rcases (by omega : a₀ = 0 ∨ a₀ = 1) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r₀, rfl⟩))))
      · cases r₀ with
        | nil => exact Or.inr (Or.inl rfl)
        | cons a₁ r₁ =>
          have ha₁ : a₁ < 2 := h1.1 ▸ lt_outDegree_of_isNode_child (isNode_of_prefix ⟨r₁, rfl⟩ hv)
          rcases (by omega : a₁ = 0 ∨ a₁ = 1) with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r₁, rfl⟩)))))
          · cases r₁ with
            | nil => exact Or.inr (Or.inr (Or.inl rfl))
            | cons a₂ r₂ =>
              have ha₂ : a₂ < 2 :=
                h2.1 ▸ lt_outDegree_of_isNode_child (isNode_of_prefix ⟨r₂, rfl⟩ hv)
              rcases (by omega : a₂ = 0 ∨ a₂ = 1) with rfl | rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r₂, rfl⟩))))))
              · cases r₂ with
                | nil => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                | cons a₃ r₃ =>
                  have ha₃ : a₃ < 2 :=
                    h3.1 ▸ lt_outDegree_of_isNode_child (isNode_of_prefix ⟨r₃, rfl⟩ hv)
                  rcases (by omega : a₃ = 0 ∨ a₃ = 1) with rfl | rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl ⟨r₃, rfl⟩)))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr ⟨r₃, rfl⟩)))))))
  have hctx_class : ∀ p ∈ d.ctxPairs, p = (uA1, uA2) ∨ p = (uC1, uC2) := by
    intro p hp
    rcases inv.ctx_props p hp with ⟨hn1, _, hn2, _⟩
    have hp1 : [0] <+: p.1 ∨ [1, 1, 1, 0] <+: p.1 := by
      rcases hpartition p.1 hn1 with h | h | h | h | h | h | h | h | h
      · exact ((h0.2.2.2 p hp).1 h).elim
      · exact ((h1.2.2.2 p hp).1 h).elim
      · exact ((h2.2.2.2 p hp).1 h).elim
      · exact ((h3.2.2.2 p hp).1 h).elim
      · exact Or.inl h
      · exact (huA2_no1 p hp h).elim
      · exact ((hctxB p hp).1 h).elim
      · exact Or.inr h
      · exact (huC2_no1 p hp h).elim
    have hp2 : [1, 0] <+: p.2 ∨ [1, 1, 1, 1] <+: p.2 := by
      rcases hpartition p.2 hn2 with h | h | h | h | h | h | h | h | h
      · exact ((h0.2.2.2 p hp).2 h).elim
      · exact ((h1.2.2.2 p hp).2 h).elim
      · exact ((h2.2.2.2 p hp).2 h).elim
      · exact ((h3.2.2.2 p hp).2 h).elim
      · exact (huA1_no2 p hp h).elim
      · exact Or.inl h
      · exact ((hctxB p hp).2 h).elim
      · exact (huC1_no2 p hp h).elim
      · exact Or.inr h
    rcases hp1 with h10 | h13 <;> rcases hp2 with h21 | h23
    · exact Or.inl (Prod.ext (huA1_uniq p hp h10) (huA2_uniq p hp h21))
    · exfalso
      rcases inv.ctx_props p hp with
        ⟨_, _, _, _, _, _, _, A', B', _, _, hA', hB', _, _, _, _, r, hr, hlhs, _⟩
      rw [huA1_uniq p hp h10, huA1_lab] at hA'
      rw [huC2_uniq p hp h23, huC2_lab] at hB'
      have hA1 : A' = .A1 := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj hA'.symm))
      have hC2 : B' = .C2 := Symbol.nonterminal.inj (Option.some.inj (Option.some.inj hB'.symm))
      subst hA1; subst hC2
      simp only [example2Grammar, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mkEx2Rule] at hlhs
    · exfalso
      rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, hlt, _⟩
      rcases h13 with ⟨s1, hs1⟩
      rcases h21 with ⟨s2, hs2⟩
      rw [← hs1, ← hs2] at hlt
      have h1lt : addrLt ([1, 0] ++ s2) ([1, 1, 1, 0] ++ s1) := by
        have h := addrLt_of_append_cons_lt (p := [1]) (i := 0) (j := 1)
          (u := s2) (v := [1, 0] ++ s1) Nat.zero_lt_one
        rwa [show ([1] : TreeAddr) ++ 0 :: s2 = [1, 0] ++ s2 from rfl,
          show ([1] : TreeAddr) ++ 1 :: ([1, 0] ++ s1) = [1, 1, 1, 0] ++ s1 from rfl] at h
      exact addrLt_irrefl _ (addrLt_trans hlt h1lt)
    · exact Or.inr (Prod.ext (huC1_uniq p hp h13) (huC2_uniq p hp h23))
  refine ⟨?_, ?_, ?_, i₁, r₁, r₂, i₂, j, m, p₁, s₁, s₂, p₂, ?_⟩
  · apply isSlowBranchingOfDegree_of_rightSpine
    · intro b hb
      have hbn := LabeledOrderedTree.isNode_of_isNonterminalNode
        ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb).1
      rcases hpartition b hbn with rfl | rfl | rfl | rfl | h | h | h | h | h
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact (hbrA1 b h hb).elim
      · exact (hbrA2 b h hb).elim
      · exact (hbrB b h hb).elim
      · exact (hbrC1 b h hb).elim
      · exact (hbrC2 b h hb).elim
    · intro k hk
      interval_cases k
      · exact (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mpr
          ⟨(LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.S, hS⟩, h0.1,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.A1, h0.2.1⟩,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.X, h0.2.2.1⟩⟩
      · exact (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mpr
          ⟨(LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.X, h0.2.2.1⟩, h1.1,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.A2, h1.2.1⟩,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.Y, h1.2.2.1⟩⟩
      · exact (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mpr
          ⟨(LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.Y, h1.2.2.1⟩, h2.1,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.B, h2.2.1⟩,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.Z, h2.2.2.1⟩⟩
      · exact (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mpr
          ⟨(LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.Z, h2.2.2.1⟩, h3.1,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.C1, h3.2.1⟩,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨.C2, h3.2.2.1⟩⟩
  · rw [DerivationTree.ctxBoundOnNeighboring_iff]
    intro α β hnb
    set L := d.ctxPairs.filter fun p => decide (p.1 ∈ α ∧ p.2 ∈ β)
    have hnodup : L.Nodup := inv.ctx_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    by_cases hA_in : (uA1, uA2) ∈ L.toFinset
    · have hsub : L.toFinset ⊆ {(uA1, uA2)} := by
        intro p hp
        simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp hA_in ⊢
        simp only [Finset.mem_singleton]
        rcases hctx_class p hp.1 with rfl | rfl
        · rfl
        · exfalso
          rcases (LabeledOrderedTree.isNonterminalNeighboringPaths_iff _ _ _).mp hnb with
            ⟨hPα, _, _, _, _, _, _, _, _⟩
          rcases List.mem_iff_getElem.mp hA_in.2.1 with ⟨i1, hi1, hα1eq⟩
          rcases List.mem_iff_getElem.mp hp.2.1 with ⟨i2, hi2, hα2eq⟩
          have hpre_ord : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < α.length),
              α[i]'(by omega) <+: α[j] := by
            intro a b hab hb
            induction b with
            | zero =>
              have ha0 : a = 0 := by omega
              subst ha0; exact List.prefix_rfl
            | succ b ihb =>
              by_cases hab' : a = b + 1
              · subst hab'; exact List.prefix_rfl
              · have hpar := ((LabeledOrderedTree.isPath_iff _ _).mp hPα).2.2 b hb
                rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hpar with ⟨_, k, hk⟩
                exact (ihb (by omega) (by omega)).trans ⟨[k], hk.symm⟩
          dsimp only at hα2eq
          have hcomp : uA1 <+: uC1 ∨ uC1 <+: uA1 := by
            rcases le_total i1 i2 with hle | hle
            · exact Or.inl (by rw [← hα1eq, ← hα2eq]; exact hpre_ord i1 i2 hle hi2)
            · exact Or.inr (by rw [← hα1eq, ← hα2eq]; exact hpre_ord i2 i1 hle hi1)
          rcases huA1_pre with ⟨s1, hs1⟩
          rcases huC1_pre with ⟨s2, hs2⟩
          rcases hcomp with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [← hs1, ← hs2] at ht; simp at ht
          · rw [← hs1, ← hs2] at ht; simp at ht
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : L.toFinset ⊆ {(uC1, uC2)} := by
        intro p hp
        simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp ⊢
        simp only [Finset.mem_singleton]
        rcases hctx_class p hp.1 with rfl | rfl
        · exact (hA_in (by simpa [L, List.mem_filter] using hp)).elim
        · rfl
      exact (Finset.card_le_card hsub).trans (by simp)
  · rw [DerivationTree.ctxOnlyOnNeighboring_iff]
    intro p hp
    rcases inv.ctx_props p hp with ⟨_, _, _, _, _, _, _, A', B', _, _, hA', hB', hd1, _, hd2, _, _⟩
    have hnt1 : d.tree.IsNonterminalNode p.1 :=
      (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨A', hA'⟩
    have hnt2 : d.tree.IsNonterminalNode p.2 :=
      (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨B', hB'⟩
    rcases hctx_class p hp with rfl | rfl
    · rcases huA1_pre with ⟨u', hu'⟩
      rcases huA2_pre with ⟨v', hv'⟩
      have hu_sp' : OnRightSpine d.tree ([] ++ [0]) ([] ++ 0 :: u') := by
        simpa [← hu'] using huA1_sp
      have hv_sp' : OnLeftSpine d.tree ([] ++ [1]) ([] ++ 1 :: (0 :: v')) := by
        rcases (onLeftSpine_iff _ _ _).mp huA2_sp with ⟨hu2_nd, _, hu2_step⟩
        rw [onLeftSpine_iff]
        refine ⟨by simpa [← hv'] using hu2_nd, ⟨0 :: v', rfl⟩, fun q k hqk h1q j hjk hqj => ?_⟩
        by_cases hq1 : q = [1]
        · subst hq1
          have hk0 : k = 0 := by
            rcases prefix_or_prefix_of_prefix_same hqk
              (⟨v', rfl⟩ : [1, 0] <+: [] ++ 1 :: 0 :: v') with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hk : k = 0 ∧ t = [] := by simpa [List.append_assoc] using ht
              exact hk.1
            · have hk : 0 = k ∧ t = [] := by simpa [List.append_assoc] using ht
              exact hk.1.symm
          omega
        · have h10q : [1, 0] <+: q :=
            prefix_step_of_strict_prefix (by simpa using h1q) (fun h => hq1 h.symm)
              ((List.prefix_append q [k]).trans hqk) ⟨v', rfl⟩
          exact hu2_step q k (by simpa [← hv'] using hqk) h10q j hjk hqj
      refine ⟨pathFrom [] ((0 :: u') ++ [0]), pathFrom [] ((1 :: 0 :: v') ++ [0]),
        isNonterminalNeighboringPaths_of_spines inv hu_sp' hv_sp'
          (by simpa [← hu'] using hnt1) (by simpa [← hv'] using hnt2)
          (by simpa [← hu'] using hd1) (by simpa [← hv'] using hd2), ?_, ?_⟩
      · rw [mem_pathFrom_iff]; exact ⟨List.nil_prefix, ⟨[0], by simp [← hu']⟩⟩
      · rw [mem_pathFrom_iff]; exact ⟨List.nil_prefix, ⟨[0], by simp [← hv']⟩⟩
    · rcases huC1_pre with ⟨u', hu'⟩
      rcases huC2_pre with ⟨v', hv'⟩
      have hu_eq : [1, 1, 1] ++ 0 :: u' = uC1 := by simpa [List.append_assoc] using hu'
      have hv_eq : [1, 1, 1] ++ 1 :: v' = uC2 := by simpa [List.append_assoc] using hv'
      refine ⟨pathFrom [1, 1, 1] ((0 :: u') ++ [0]), pathFrom [1, 1, 1] ((1 :: v') ++ [0]),
        isNonterminalNeighboringPaths_of_spines inv
          (hu_eq.symm ▸ huC1_sp) (hv_eq.symm ▸ huC2_sp)
          (hu_eq.symm ▸ hnt1) (hv_eq.symm ▸ hnt2)
          (hu_eq.symm ▸ hd1) (hv_eq.symm ▸ hd2), ?_, ?_⟩
      · rw [mem_pathFrom_iff]
        exact ⟨⟨0 :: u', hu_eq⟩, ⟨[0], by rw [← hu_eq, List.append_assoc]⟩⟩
      · rw [mem_pathFrom_iff]
        exact ⟨⟨1 :: v', hv_eq⟩, ⟨[0], by rw [← hv_eq, List.append_assoc]⟩⟩
  · have hroot_fr : w.map Symbol.terminal = subtreeFrontier d.tree [] := by
      rw [← hfront', subtreeFrontier_nil]
    rw [subtreeFrontier_branch h0.1,
      show ([] : TreeAddr) ++ [0] = [0] from rfl, show ([] : TreeAddr) ++ [1] = [1] from rfl,
      subtreeFrontier_branch h1.1,
      show [1] ++ [0] = [1, 0] from rfl, show [1] ++ [1] = [1, 1] from rfl,
      subtreeFrontier_branch h2.1,
      show [1, 1] ++ [0] = [1, 1, 0] from rfl, show [1, 1] ++ [1] = [1, 1, 1] from rfl,
      subtreeFrontier_branch h3.1,
      show [1, 1, 1] ++ [0] = [1, 1, 1, 0] from rfl,
      show [1, 1, 1] ++ [1] = [1, 1, 1, 1] from rfl,
      hfrA1, hfrA2, hfrB, hfrC1, hfrC2] at hroot_fr
    have hmap : w.map (Symbol.terminal : Ex2T → Symbol Ex2T Ex2N) =
        (example2Word i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂).map Symbol.terminal := by
      simpa [example2Word, List.map_append, List.append_assoc] using hroot_fr
    exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hmap

/-- Exact characterization of the language generated by `example2Grammar` (Section 5, L959–1000). -/
theorem mem_example2Grammar_language_iff (w : List Ex2T) :
    w ∈ example2Grammar.language ↔
      ∃ i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂ : ℕ, w = example2Word i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂ := by
  constructor
  · intro hw
    rcases (mem_language_iff_exists_derivationTree example2Grammar_isLinearCore w).mp hw with
      ⟨d, hd, hfront⟩
    exact (ex2_tree_decomp hd hfront).2.2.2
  · rintro ⟨i₁, r₁, r₂, i₂, j, m, p₁, s₁, s₂, p₂, rfl⟩
    exact example2Word_mem_language i₁ r₁ r₂ i₂ j m p₁ s₁ s₂ p₂

/-- Every terminal derivation tree of `example2Grammar` is slow-branching of exact degree `4`,
has at most `1` context-dependent pair on any pair of nonterminal neighboring paths, and has all
context-dependent pairs on nonterminal neighboring paths (Section 5, L1008–1033). -/
theorem example2Grammar_tree_properties {w : List Ex2T} {d : DerivationTree Ex2T Ex2N}
    (hd : IsDerivationTree example2Grammar (.nonterminal example2Grammar.initial) d)
    (hfront : d.frontier = w.map Symbol.terminal) :
    d.tree.IsSlowBranchingOfDegree 4 ∧ d.CtxBoundOnNeighboring 1 ∧ d.CtxOnlyOnNeighboring := by
  have h := ex2_tree_decomp hd hfront
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Section 5 demonstration (`arXiv:2409.06972`, L1030–1033):** Applying `theorem1_sharp` to
`example2Grammar` proves that `example2Grammar.language` is `5`-linear. -/
theorem example2Grammar_isFiveLinear : IsKLinearLanguage 5 example2Grammar.language := by
  refine (theorem1_sharp (by omega : 1 ≤ 5) example2Grammar.language).mpr
    ⟨1, Ex2N, example2Grammar, example2Grammar_isLinearCore, rfl, fun w hw => ?_⟩
  rcases (mem_language_iff_exists_derivationTree example2Grammar_isLinearCore w).mp hw with
    ⟨d, hd, hfront⟩
  rcases example2Grammar_tree_properties hd hfront with ⟨hdeg, hbound, honly⟩
  exact ⟨d, hd, hfront, hdeg, hbound, honly⟩

/-- **Section 5 demonstration (`arXiv:2409.06972`, L1030–1033):** `example2Grammar.language` is
metalinear. -/
theorem example2Grammar_isMetalinear : IsMetalinear example2Grammar.language :=
  example2Grammar_isFiveLinear.isMetalinear (by omega)

end Papers.arxiv_2409_06972

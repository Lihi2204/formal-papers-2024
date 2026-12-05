module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Pantelis, "RA: A machine based rational
   agent, Part 2, Preliminary test", arXiv:2405.16613, https://arxiv.org/abs/2405.16613.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Papers.arxiv_2405_16613.Axioms
public import Papers.arxiv_2405_16613.CoreTheorems
public import Papers.arxiv_2405_16613.Defs
public import Papers.arxiv_2405_16613.Soundness

/-!
# Appendix A2 Arithmetic, Associativity, and Cancellation Theorems (Theorems 60–115)

Formalizes the remaining 39 PECR theorems numbered `60` through `115` from Appendix A2 of
G. Pantelis, *RA: A machine based rational agent, Part 2, Preliminary test* (`arXiv:2405.16613`),
including the Section 9 headline theorems:

- Bounded associative-existence rules for addition and multiplication (`thm60`, `thm74`, `thm76`);
- Order monotonicity and contradiction rules (`thm61`–`thm86`);
- Additive cancellation without subtraction (`thm92`, `paper.md:485`);
- Multiplicative cancellation without division (`thm111`, `paper.md:493`);
- Monotonicity and cancellation of `≤` (`thm98`, `thm115`).

Together with `CoreTheorems.lean` (40 theorems `2`–`59`), this completes all **79** theorems in
Appendix A2, derives every theorem in `Cslib.Logic.InferenceSystem.DerivableIn PecrNatSystem`,
establishes semantic validity for all machines `mnat ≥ 1`, and provides non-degenerate
joint-hypothesis witnesses on concrete bounded machines.

## Main definitions

- `thm60`–`thm115`, `arithTheoremsList`, `natTheoremsList`: the remaining 39 theorems (`60`–`115`)
  and the complete 79-theorem list of Appendix A2.

## Main results

- `thm60_derives`–`thm115_derives`: formal PECR proofs in `Derives natAxioms` following Appendix A2.
- `natTheoremsList_length`, `natTheorems_derives`, `natTheorems_derivableIn`, `natTheorems_valid`:
  completeness of the 79-theorem derivation suite and its semantic soundness.
- `appendixA2_counts`: exact Appendix A2 partition (`28 + 79 + 8 = 115`, `paper.md:1774`).
- `thm74_premise_nonvacuous`, `thm76_premise_nonvacuous`, `thm92_premise_nonvacuous`,
  `thm111_premise_nonvacuous`: non-degenerate joint-hypothesis witnesses on concrete machines.
-/

public section

namespace Papers.arxiv_2405_16613

private lemma cutIot {Γ : List (Atom ℕ)} {C : Conclusion ℕ} (a : Atom ℕ) (t : Term ℕ)
    (ha : a ∈ Γ) (ht : t ∈ a.allTerms) (hclosed : ∀ v ∈ C.inVars, v ∈ Program.vars Γ)
    (hnext : Derives natAxioms (Γ ++ [.typen t]) C) : Derives natAxioms Γ C :=
  cutRel (.iot ha ht) rfl hclosed hnext

/-! ### Theorems 60–73 (Bounded Existence and Strict Order Monotonicity) -/

/-- Appendix A2 Theorem 60 (`paper.md:472–475, 1045`, deps `[12 16 56 50]`):
`add [a b] [c], add [d c] [e] ⊢ add [d b] [j]`. -/
@[expose] def thm60 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 4) (.var 3) 5], .atom (.add (.var 4) (.var 2) 6)⟩

/-- Derivation of Theorem 60 (`[12 16 56 50]`). -/
theorem thm60_derives : Derives natAxioms thm60.premise thm60.conclusion := by
  dsimp only [thm60]
  refine cutOut (useAx12 (a := .var 1) (b := .var 2) (c := 3) (d := 7) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx12 (a := .var 4) (b := .var 3) (c := 5) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 2) (b := .var 1) (c := 7) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm56 (a := .var 1) (b := .var 2) (c := 3) (d := 7) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutOut (useAx50 (a := .var 7) (b := .var 3) (c := .var 4) (d := 8) (e := 9)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (useAx50 (a := .var 2) (b := .var 7) (c := .var 4) (d := 9) (e := 10)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  exact useAx12 (a := .var 2) (b := .var 4) (c := 10) (d := 6) (by simp) (by decide)

/-- Instantiate Theorem 60 (`add a b c, add d c e ⊢ add d b j`). -/
theorem useThm60 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e j : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add d (.var c) e ∈ Γ) (hj : j ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.add d b j)) :=
  useThmOut thm60_derives (σ := mkSubst [a, b, .var c, d, .var e, .var j])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.add _ _ _ _ rfl)) rfl hj

/-- Appendix A2 Theorem 61 (`paper.md:1047`, deps `[12 13 16 56 51]`):
`add [a b] [c], mult [d c] [e] ⊢ mult [d b] [j]`. -/
@[expose] def thm61 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .mult (.var 4) (.var 3) 5], .atom (.mult (.var 4) (.var 2) 6)⟩

/-- Derivation of Theorem 61 (`[12 13 16 56 51]`). -/
theorem thm61_derives : Derives natAxioms thm61.premise thm61.conclusion := by
  dsimp only [thm61]
  refine cutOut (useAx12 (a := .var 1) (b := .var 2) (c := 3) (d := 7) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx13 (a := .var 4) (b := .var 3) (c := 5) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 2) (b := .var 1) (c := 7) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm56 (a := .var 1) (b := .var 2) (c := 3) (d := 7) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutOut (useAx51 (a := .var 7) (b := .var 3) (c := .var 4) (d := 8) (e := 9)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (useAx51 (a := .var 2) (b := .var 7) (c := .var 4) (d := 9) (e := 10)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  exact useAx13 (a := .var 2) (b := .var 4) (c := 10) (d := 6) (by simp) (by decide)

/-- Appendix A2 Theorem 62 (`paper.md:1054`, deps `[3 72 46]`):
`lt [a b] [], lt [c d] [], mult [b d] [e] ⊢ lt [a e] []`. -/
@[expose] def thm62 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.var 3) (.var 4), .mult (.var 2) (.var 4) 5],
   .atom (.lt (.var 1) (.var 5))⟩

/-- Derivation of Theorem 62 (`[3 72 46]`). -/
theorem thm62_derives : Derives natAxioms thm62.premise thm62.conclusion := by
  dsimp only [thm62]
  refine cutIot (.lt (.var 1) (.var 2)) (.var 2) (by simp) (by simp) (by decide) ?_
  refine cutRel (useThm3 (a := .var 2) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx72 (a := .var 2) (b := .var 2) (c := .var 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm46 (a := .var 1) (b := .var 2) (c := .var 5) (by simp) (by simp)

/-- Instantiate Theorem 62 (`lt a b, lt c d, mult b d e ⊢ lt a e`). -/
theorem useThm62 {Γ : List (Atom ℕ)} {a b c d : Term ℕ} {e : ℕ}
    (h1 : .lt a b ∈ Γ) (h2 : .lt c d ∈ Γ) (h3 : .mult b d e ∈ Γ) :
    Derives natAxioms Γ (.atom (.lt a (.var e))) :=
  useThmRel thm62_derives (σ := mkSubst [a, b, c, d, .var e])
    (.cons (.lt _ _) (.cons (.lt _ _) (.cons (.mult _ _ _ _ rfl) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

/-- Appendix A2 Theorem 63 (`paper.md:1066`, deps `[62 15]`):
`lt [a b] [], lt [c d] [], mult [b d] [e] ⊢ le [a e] []`. -/
@[expose] def thm63 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.var 3) (.var 4), .mult (.var 2) (.var 4) 5],
   .atom (.le (.var 1) (.var 5))⟩

/-- Derivation of Theorem 63 (`[62 15]`). -/
theorem thm63_derives : Derives natAxioms thm63.premise thm63.conclusion := by
  dsimp only [thm63]
  refine cutRel (useThm62 (a := .var 1) (b := .var 2) (c := .var 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useAx15 (a := .var 1) (b := .var 5) (by simp)

/-- Appendix A2 Theorem 64 (`paper.md:1080`, deps `[12 16 48 56 52 46]`):
`add [a b] [c], lt [c d] [], add [b d] [e] ⊢ lt [a e] []`. -/
@[expose] def thm64 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .lt (.var 3) (.var 4), .add (.var 2) (.var 4) 5],
   .atom (.lt (.var 1) (.var 5))⟩

/-- Derivation of Theorem 64 (`[12 16 48 56 52 46]`). -/
theorem thm64_derives : Derives natAxioms thm64.premise thm64.conclusion := by
  dsimp only [thm64]
  refine cutOut (useAx12 (a := .var 2) (b := .var 4) (c := 5) (d := 6) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 1) (b := .var 2) (c := 3) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx16 (a := .var 4) (b := .var 2) (c := 6) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx48 (a := .var 1) (b := .var 3) (c := .var 4) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutRel (useThm56 (a := .var 2) (b := .var 4) (c := 5) (d := 6) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutRel (useThm52 (a := .var 4) (b := .var 6) (c := .var 5) (by simp) (by simp))
    rfl (by decide) ?_
  exact useThm46 (a := .var 1) (b := .var 4) (c := .var 5) (by simp) (by simp)

/-- Instantiate Theorem 64 (`add a b c, lt c d, add b d e ⊢ lt a e`). -/
theorem useThm64 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .lt (.var c) d ∈ Γ) (h3 : .add b d e ∈ Γ) :
    Derives natAxioms Γ (.atom (.lt a (.var e))) :=
  useThmRel thm64_derives (σ := mkSubst [a, b, .var c, d, .var e])
    (.cons (.add _ _ _ _ rfl) (.cons (.lt _ _) (.cons (.add _ _ _ _ rfl) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

/-- Appendix A2 Theorem 65 (`paper.md:1111`, deps `[64 15]`):
`add [a b] [c], lt [c d] [], add [b d] [e] ⊢ le [a e] []`. -/
@[expose] def thm65 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .lt (.var 3) (.var 4), .add (.var 2) (.var 4) 5],
   .atom (.le (.var 1) (.var 5))⟩

/-- Derivation of Theorem 65 (`[64 15]`). -/
theorem thm65_derives : Derives natAxioms thm65.premise thm65.conclusion := by
  dsimp only [thm65]
  refine cutRel (useThm64 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useAx15 (a := .var 1) (b := .var 5) (by simp)

/-- Appendix A2 Theorem 68 (`paper.md:1152`, deps `[12 16 49 56 52]`):
`add [a b] [c], le [c d] [], add [b d] [e] ⊢ le [a e] []`. -/
@[expose] def thm68 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .le (.var 3) (.var 4), .add (.var 2) (.var 4) 5],
   .atom (.le (.var 1) (.var 5))⟩

/-- Derivation of Theorem 68 (`[12 16 49 56 52]`). -/
theorem thm68_derives : Derives natAxioms thm68.premise thm68.conclusion := by
  dsimp only [thm68]
  refine cutOut (useAx12 (a := .var 2) (b := .var 4) (c := 5) (d := 6) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 1) (b := .var 2) (c := 3) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx16 (a := .var 4) (b := .var 2) (c := 6) (by simp)) rfl (by decide) ?_
  refine cutRel (a := .le (.var 1) (.var 4))
    (.elim_le (a := .var 3) (b := .var 4) (by simp)
      (useThm49 (a := .var 1) (b := .var 3) (c := .var 4) (by simp) (by simp))
      (sr1Rel (s := .var 3) (t := .var 4) (a := .le (.var 1) (.var 3))
        (by simp) (by simp) (.le (sr1Refl (.var 1)) sr1Rep) rfl))
    rfl (by decide) ?_
  refine cutRel (useThm56 (a := .var 2) (b := .var 4) (c := 5) (d := 6) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutRel (useThm52 (a := .var 4) (b := .var 6) (c := .var 5) (by simp) (by simp))
    rfl (by decide) ?_
  exact useThm52 (a := .var 1) (b := .var 4) (c := .var 5) (by simp) (by simp)

/-- Appendix A2 Theorem 70 (`paper.md:1174`, deps `[12 43 56 84 16 46 48 52]`):
`le [a b] [], lt [c d] [], add [b d] [e] ⊢ lt [a e] []`. -/
@[expose] def thm70 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .lt (.var 3) (.var 4), .add (.var 2) (.var 4) 5],
   .atom (.lt (.var 1) (.var 5))⟩

/-- Derivation of Theorem 70 (`[12 43 56 84 16 46 48 52]`). -/
theorem thm70_derives : Derives natAxioms thm70.premise thm70.conclusion := by
  dsimp only [thm70]
  refine cutOut (useAx12 (a := .var 2) (b := .var 4) (c := 5) (d := 6) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useThm43 (a := .var 3) (b := .var 4) (c := .var 2) (d := 6) (e := 7)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutRel (useThm56 (a := .var 2) (b := .var 4) (c := 5) (d := 6) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutOut (useAx12 (a := .var 3) (b := .var 2) (c := 7) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx84 (a := .var 3) (b := .var 4) (c := .var 2) (d := 7) (e := 6)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx16 (a := .var 2) (b := .var 3) (c := 8) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm46 (a := .var 7) (b := .var 6) (c := .var 5) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutRel (useThm56 (a := .var 3) (b := .var 2) (c := 7) (d := 8) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutRel (useAx48 (a := .var 8) (b := .var 7) (c := .var 5) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutRel (useThm52 (a := .var 1) (b := .var 2) (c := .var 8) (by simp) (by simp))
    rfl (by decide) ?_
  exact useAx48 (a := .var 1) (b := .var 8) (c := .var 5) (by simp) (by simp)

/-- Instantiate Theorem 70 (`le a b, lt c d, add b d e ⊢ lt a e`). -/
theorem useThm70 {Γ : List (Atom ℕ)} {a b c d : Term ℕ} {e : ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .lt c d ∈ Γ) (h3 : .add b d e ∈ Γ) :
    Derives natAxioms Γ (.atom (.lt a (.var e))) :=
  useThmRel thm70_derives (σ := mkSubst [a, b, c, d, .var e])
    (.cons (.le _ _) (.cons (.lt _ _) (.cons (.add _ _ _ _ rfl) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

/-- Appendix A2 Theorem 71 (`paper.md:1195`, deps `[70 15]`):
`le [a b] [], lt [c d] [], add [b d] [e] ⊢ le [a e] []`. -/
@[expose] def thm71 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .lt (.var 3) (.var 4), .add (.var 2) (.var 4) 5],
   .atom (.le (.var 1) (.var 5))⟩

/-- Derivation of Theorem 71 (`[70 15]`). -/
theorem thm71_derives : Derives natAxioms thm71.premise thm71.conclusion := by
  dsimp only [thm71]
  refine cutRel (useThm70 (a := .var 1) (b := .var 2) (c := .var 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useAx15 (a := .var 1) (b := .var 5) (by simp)

/-- Appendix A2 Theorem 73 (`paper.md:1221`, deps `[16 54]`):
`lt [a b] [], add [b c] [d], eqn [a d] [] ⊢ false`. -/
@[expose] def thm73 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .add (.var 2) (.var 3) 4, .eqn (.var 1) (.var 4)], .falsum⟩

/-- Derivation of Theorem 73 (`[16 54]`). -/
theorem thm73_derives : Derives natAxioms thm73.premise thm73.conclusion := by
  dsimp only [thm73]
  refine cutRel (useAx16 (a := .var 2) (b := .var 3) (c := 4) (by simp)) rfl (by decide) ?_
  refine cutRel (sr1Rel (s := .var 1) (t := .var 4) (a := .lt (.var 1) (.var 2))
    (by simp) (by simp) (.lt sr1Rep (sr1Refl (.var 2))) rfl) rfl (by decide) ?_
  exact useThm54 (a := .var 4) (b := .var 2) (by simp) (by simp)

/-! ### Theorems 74–86 (Associative Existence, Contradictions, and Order Compatibility) -/

/-- Appendix A2 Theorem 74 (`paper.md:480, 1240`, deps `[12 60 66]`):
`add [a b] [c], add [b d] [e], add [a e] [f] ⊢ add [c d] [m]`
(bounded associative existence for addition, highlighted in Section 9). -/
@[expose] def thm74 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 2) (.var 4) 5, .add (.var 1) (.var 5) 6],
   .atom (.add (.var 3) (.var 4) 7)⟩

/-- Derivation of Theorem 74 (`[12 60 66]`). -/
theorem thm74_derives : Derives natAxioms thm74.premise thm74.conclusion := by
  dsimp only [thm74]
  refine cutOut (useAx12 (a := .var 1) (b := .var 5) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useThm60 (a := .var 2) (b := .var 4) (c := 5) (d := .var 1) (e := 6) (j := 9)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (useAx12 (a := .var 1) (b := .var 4) (c := 9) (d := 10) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx66 (a := .var 2) (b := .var 4) (c := 5) (d := .var 1) (e := 8) (f := 10)
    (m := 11) (by simp) (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (useAx12 (a := .var 2) (b := .var 10) (c := 11) (d := 12) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx66 (a := .var 4) (b := .var 1) (c := 10) (d := .var 2) (e := 12) (f := 3)
    (m := 13) (by simp) (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  exact useAx12 (a := .var 4) (b := .var 3) (c := 13) (d := 7) (by simp) (by decide)

/-- Appendix A2 Theorem 75 (`paper.md:1267`, deps `[12 13 56 57 51 67]`):
`mult [a b] [c], add [b d] [e], mult [a e] [f] ⊢ add [c d] [m]`. -/
@[expose] def thm75 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .add (.var 2) (.var 4) 5, .mult (.var 1) (.var 5) 6],
   .atom (.add (.var 3) (.var 4) 7)⟩

/-- Derivation of Theorem 75 (`[12 13 56 57 51 67]`). -/
theorem thm75_derives : Derives natAxioms thm75.premise thm75.conclusion := by
  dsimp only [thm75]
  refine cutOut (useAx12 (a := .var 2) (b := .var 4) (c := 5) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx13 (a := .var 1) (b := .var 2) (c := 3) (d := 9) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx13 (a := .var 1) (b := .var 5) (c := 6) (d := 10) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useThm56 (a := .var 2) (b := .var 4) (c := 5) (d := 8) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutRel (useAx57 (a := .var 1) (b := .var 2) (c := 3) (d := 9) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutOut (useAx51 (a := .var 8) (b := .var 5) (c := .var 1) (d := 10) (e := 11)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (useAx67 (a := .var 4) (b := .var 2) (c := 8) (d := .var 1) (e := 11) (f := 9)
    (m := 12) (by simp) (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (sr1Out (s := .var 9) (t := .var 3) (a := .add (.var 4) (.var 9) 12)
    (by simp) (by simp) (.add (c' := 13) (sr1Refl (.var 4)) sr1Rep) rfl (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx12 (a := .var 4) (b := .var 3) (c := 13) (d := 7) (by simp) (by decide)

/-- Appendix A2 Theorem 76 (`paper.md:482, 1304`, deps `[13 57 58 51 69]`):
`mult [a b] [c], mult [b d] [e], mult [a e] [f] ⊢ mult [c d] [m]`
(bounded associative existence for multiplication, highlighted in Section 9). -/
@[expose] def thm76 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .mult (.var 2) (.var 4) 5, .mult (.var 1) (.var 5) 6],
   .atom (.mult (.var 3) (.var 4) 7)⟩

/-- Derivation of Theorem 76 (`[13 57 58 51 69]`). -/
theorem thm76_derives : Derives natAxioms thm76.premise thm76.conclusion := by
  dsimp only [thm76]
  refine cutOut (useAx13 (a := .var 1) (b := .var 2) (c := 3) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx13 (a := .var 2) (b := .var 4) (c := 5) (d := 9) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx13 (a := .var 1) (b := .var 5) (c := 6) (d := 10) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx57 (a := .var 1) (b := .var 2) (c := 3) (d := 8) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutRel (useThm58 (a := .var 2) (b := .var 4) (c := 5) (d := 9) (by simp) (by simp))
    rfl (by decide) ?_
  refine cutOut (useAx51 (a := .var 9) (b := .var 5) (c := .var 1) (d := 10) (e := 11)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (useAx69 (a := .var 4) (b := .var 2) (c := 9) (d := .var 1) (e := 11) (f := 8)
    (m := 12) (by simp) (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (sr1Out (s := .var 8) (t := .var 3) (a := .mult (.var 4) (.var 8) 12)
    (by simp) (by simp) (.mult (c' := 13) (sr1Refl (.var 4)) sr1Rep) rfl (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx13 (a := .var 4) (b := .var 3) (c := 13) (d := 7) (by simp) (by decide)

/-- Appendix A2 Theorem 77 (`paper.md:1325`, deps `[11 62 54]`):
`lt [a b] [], lt [c d] [], mult [b d] [e], eqn [a e] [] ⊢ false`. -/
@[expose] def thm77 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.var 3) (.var 4), .mult (.var 2) (.var 4) 5,
    .eqn (.var 1) (.var 5)], .falsum⟩

/-- Derivation of Theorem 77 (`[11 62 54]`). -/
theorem thm77_derives : Derives natAxioms thm77.premise thm77.conclusion := by
  dsimp only [thm77]
  refine cutRel (useThm11 (a := .var 1) (b := .var 5) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm62 (a := .var 1) (b := .var 2) (c := .var 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm54 (a := .var 1) (b := .var 5) (by simp) (by simp)

/-- Appendix A2 Theorem 78 (`paper.md:1334`, deps `[11 64 54]`):
`add [a b] [c], lt [c d] [], add [b d] [e], eqn [a e] [] ⊢ false`. -/
@[expose] def thm78 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .lt (.var 3) (.var 4), .add (.var 2) (.var 4) 5,
    .eqn (.var 1) (.var 5)], .falsum⟩

/-- Derivation of Theorem 78 (`[11 64 54]`). -/
theorem thm78_derives : Derives natAxioms thm78.premise thm78.conclusion := by
  dsimp only [thm78]
  refine cutRel (useThm11 (a := .var 1) (b := .var 5) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm64 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm54 (a := .var 1) (b := .var 5) (by simp) (by simp)

/-- Appendix A2 Theorem 80 (`paper.md:1354`, deps `[79 14]`):
`add [a b] [c], add [c d] [e], add [b d] [f], add [a f] [g] ⊢ le [g e] []`. -/
@[expose] def thm80 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 3) (.var 4) 5,
    .add (.var 2) (.var 4) 6, .add (.var 1) (.var 6) 7],
   .atom (.le (.var 7) (.var 5))⟩

/-- Derivation of Theorem 80 (`[79 14]`). -/
theorem thm80_derives : Derives natAxioms thm80.premise thm80.conclusion := by
  dsimp only [thm80]
  refine cutRel (useAx79 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5) (f := 6)
    (g := 7) (by simp) (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm14 (a := .var 7) (b := .var 5) (by simp)

/-- Appendix A2 Theorem 82 (`paper.md:1361`, deps `[81 14]`):
`mult [a b] [c], mult [c d] [e], mult [b d] [f], mult [a f] [g] ⊢ le [g e] []`. -/
@[expose] def thm82 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .mult (.var 3) (.var 4) 5,
    .mult (.var 2) (.var 4) 6, .mult (.var 1) (.var 6) 7],
   .atom (.le (.var 7) (.var 5))⟩

/-- Derivation of Theorem 82 (`[81 14]`). -/
theorem thm82_derives : Derives natAxioms thm82.premise thm82.conclusion := by
  dsimp only [thm82]
  refine cutRel (useAx81 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5) (f := 6)
    (g := 7) (by simp) (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm14 (a := .var 7) (b := .var 5) (by simp)

/-- Appendix A2 Theorem 83 (`paper.md:1365`, deps `[11 70 54]`):
`le [a b] [], lt [c d] [], add [b d] [e], eqn [a e] [] ⊢ false`. -/
@[expose] def thm83 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .lt (.var 3) (.var 4), .add (.var 2) (.var 4) 5,
    .eqn (.var 1) (.var 5)], .falsum⟩

/-- Derivation of Theorem 83 (`[11 70 54]`). -/
theorem thm83_derives : Derives natAxioms thm83.premise thm83.conclusion := by
  dsimp only [thm83]
  refine cutRel (useThm11 (a := .var 1) (b := .var 5) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm70 (a := .var 1) (b := .var 2) (c := .var 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm54 (a := .var 1) (b := .var 5) (by simp) (by simp)

/-- Instantiate Theorem 83 (`le a b, lt c d, add b d e, eqn a e ⊢ false`). -/
theorem useThm83 {Γ : List (Atom ℕ)} {a b c d : Term ℕ} {e : ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .lt c d ∈ Γ) (h3 : .add b d e ∈ Γ) (h4 : .eqn a (.var e) ∈ Γ) :
    Derives natAxioms Γ .falsum :=
  useThmFalsum thm83_derives (σ := mkSubst [a, b, c, d, .var e])
    (.cons (.le _ _) (.cons (.lt _ _) (.cons (.add _ _ _ _ rfl) (.cons (.eqn _ _) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    .falsum

/-- Appendix A2 Theorem 85 (`paper.md:1384`, deps `[84 15]`):
`lt [a b] [], add [a c] [d], add [b c] [e] ⊢ le [d e] []`. -/
@[expose] def thm85 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .add (.var 1) (.var 3) 4, .add (.var 2) (.var 3) 5],
   .atom (.le (.var 4) (.var 5))⟩

/-- Derivation of Theorem 85 (`[84 15]`). -/
theorem thm85_derives : Derives natAxioms thm85.premise thm85.conclusion := by
  dsimp only [thm85]
  refine cutRel (useAx84 (a := .var 1) (b := .var 2) (c := .var 3) (d := 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useAx15 (a := .var 4) (b := .var 5) (by simp)

/-- Appendix A2 Theorem 86 (`paper.md:1396`, deps `[15 88]`):
`lt [a b] [], mult [a c] [d], mult [b c] [e] ⊢ le [d e] []`. -/
@[expose] def thm86 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .mult (.var 1) (.var 3) 4, .mult (.var 2) (.var 3) 5],
   .atom (.le (.var 4) (.var 5))⟩

/-- Derivation of Theorem 86 (`[15 88]`). -/
theorem thm86_derives : Derives natAxioms thm86.premise thm86.conclusion := by
  dsimp only [thm86]
  refine cutRel (useAx15 (a := .var 1) (b := .var 2) (by simp)) rfl (by decide) ?_
  exact useAx88 (a := .var 1) (b := .var 2) (c := .var 3) (d := 4) (e := 5)
    (by simp) (by simp) (by simp)

/-! ### Theorems 91–100 (Additive Cancellation and Monotonicity) -/

/-- Appendix A2 Theorem 91 (`paper.md:1422`, deps `[11 84 54]`):
`add [a b] [c], add [d b] [e], eqn [e c] [], lt [d a] [] ⊢ false`. -/
@[expose] def thm91 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 4) (.var 2) 5,
    .eqn (.var 5) (.var 3), .lt (.var 4) (.var 1)], .falsum⟩

/-- Derivation of Theorem 91 (`[11 84 54]`). -/
theorem thm91_derives : Derives natAxioms thm91.premise thm91.conclusion := by
  dsimp only [thm91]
  refine cutRel (useThm11 (a := .var 5) (b := .var 3) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx84 (a := .var 4) (b := .var 1) (c := .var 2) (d := 5) (e := 3)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm54 (a := .var 5) (b := .var 3) (by simp) (by simp)

/-- Instantiate Theorem 91 (`add a b c, add d b e, eqn e c, lt d a ⊢ false`). -/
theorem useThm91 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add d b e ∈ Γ) (h3 : .eqn (.var e) (.var c) ∈ Γ)
    (h4 : .lt d a ∈ Γ) : Derives natAxioms Γ .falsum :=
  useThmFalsum thm91_derives (σ := mkSubst [a, b, .var c, d, .var e])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl)
      (.cons (.eqn _ _) (.cons (.lt _ _) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    .falsum

/-- Appendix A2 Theorem 92 (`paper.md:485, 1426`, deps `[1 10 91 59]`):
`add [a b] [c], add [d b] [e], eqn [e c] [] ⊢ eqn [d a] []`
(additive cancellation derived without subtraction, highlighted in Section 9). -/
@[expose] def thm92 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 4) (.var 2) 5, .eqn (.var 5) (.var 3)],
   .atom (.eqn (.var 4) (.var 1))⟩

/-- Derivation of Theorem 92 (`[1 10 91 59]`). -/
theorem thm92_derives : Derives natAxioms thm92.premise thm92.conclusion := by
  dsimp only [thm92]
  refine cutIot (.add (.var 1) (.var 2) 3) (.var 1) (by simp) (by simp) (by decide) ?_
  refine cutIot (.add (.var 4) (.var 2) 5) (.var 4) (by simp) (by simp) (by decide) ?_
  refine cutRel (useAx1 (a := .var 1) (b := .var 4) (by simp) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx1 (a := .var 4) (b := .var 1) (by simp) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm10 (a := .var 5) (b := .var 3) (by simp)) rfl (by decide) ?_
  refine cutRel (a := .le (.var 1) (.var 4))
    (.dcr2_trich (by simp)
      (useThm91 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
        (by simp) (by simp) (by simp) (by simp)))
    rfl (by decide) ?_
  refine cutRel (a := .le (.var 4) (.var 1))
    (.dcr2_trich (by simp)
      (useThm91 (a := .var 4) (b := .var 2) (c := 5) (d := .var 1) (e := 3)
        (by simp) (by simp) (by simp) (by simp)))
    rfl (by decide) ?_
  exact useThm59 (a := .var 4) (b := .var 1) (by simp) (by simp)

/-- Instantiate Theorem 92 (`add a b c, add d b e, eqn e c ⊢ eqn d a`). -/
theorem useThm92 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add d b e ∈ Γ) (h3 : .eqn (.var e) (.var c) ∈ Γ) :
    Derives natAxioms Γ (.atom (.eqn d a)) :=
  useThmRel thm92_derives (σ := mkSubst [a, b, .var c, d, .var e])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) (.cons (.eqn _ _) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.eqn _ _)) rfl

/-- Appendix A2 Theorem 93 (`paper.md:1429`, deps `[92 14]`):
`add [a b] [c], add [d b] [e], eqn [e c] [] ⊢ le [d a] []`. -/
@[expose] def thm93 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 4) (.var 2) 5, .eqn (.var 5) (.var 3)],
   .atom (.le (.var 4) (.var 1))⟩

/-- Derivation of Theorem 93 (`[92 14]`). -/
theorem thm93_derives : Derives natAxioms thm93.premise thm93.conclusion := by
  dsimp only [thm93]
  refine cutRel (useThm92 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm14 (a := .var 4) (b := .var 1) (by simp)

/-- Instantiate Theorem 93 (`add a b c, add d b e, eqn e c ⊢ le d a`). -/
theorem useThm93 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add d b e ∈ Γ) (h3 : .eqn (.var e) (.var c) ∈ Γ) :
    Derives natAxioms Γ (.atom (.le d a)) :=
  useThmRel thm93_derives (σ := mkSubst [a, b, .var c, d, .var e])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) (.cons (.eqn _ _) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 95 (`paper.md:1440`, deps `[94 15]`):
`add [a b] [c], add [d b] [e], lt [e c] [] ⊢ le [d a] []`. -/
@[expose] def thm95 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 4) (.var 2) 5, .lt (.var 5) (.var 3)],
   .atom (.le (.var 4) (.var 1))⟩

/-- Derivation of Theorem 95 (`[94 15]`). -/
theorem thm95_derives : Derives natAxioms thm95.premise thm95.conclusion := by
  dsimp only [thm95]
  refine cutRel (useAx94 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useAx15 (a := .var 4) (b := .var 1) (by simp)

/-- Instantiate Theorem 95 (`add a b c, add d b e, lt e c ⊢ le d a`). -/
theorem useThm95 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add d b e ∈ Γ) (h3 : .lt (.var e) (.var c) ∈ Γ) :
    Derives natAxioms Γ (.atom (.le d a)) :=
  useThmRel thm95_derives (σ := mkSubst [a, b, .var c, d, .var e])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) (.cons (.lt _ _) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 96 (`paper.md:1452`, deps `[12 16 50]`):
`add [a b] [c], add [d b] [e], add [e c] [f] ⊢ add [d a] [j]`. -/
@[expose] def thm96 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 4) (.var 2) 5, .add (.var 5) (.var 3) 6],
   .atom (.add (.var 4) (.var 1) 7)⟩

/-- Derivation of Theorem 96 (`[12 16 50]`). -/
theorem thm96_derives : Derives natAxioms thm96.premise thm96.conclusion := by
  dsimp only [thm96]
  refine cutOut (useAx12 (a := .var 5) (b := .var 3) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 1) (b := .var 2) (c := 3) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx16 (a := .var 4) (b := .var 2) (c := 5) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx50 (a := .var 1) (b := .var 3) (c := .var 5) (d := 8) (e := 9)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (useAx12 (a := .var 1) (b := .var 5) (c := 9) (d := 10) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx50 (a := .var 4) (b := .var 5) (c := .var 1) (d := 10) (e := 7)
    (by simp) (by simp) (by decide)

/-- Appendix A2 Theorem 97 (`paper.md:1468`, deps `[13 16 51]`):
`add [a b] [c], add [d b] [e], mult [e c] [f] ⊢ mult [d a] [j]`. -/
@[expose] def thm97 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 4) (.var 2) 5, .mult (.var 5) (.var 3) 6],
   .atom (.mult (.var 4) (.var 1) 7)⟩

/-- Derivation of Theorem 97 (`[13 16 51]`). -/
theorem thm97_derives : Derives natAxioms thm97.premise thm97.conclusion := by
  dsimp only [thm97]
  refine cutOut (useAx13 (a := .var 5) (b := .var 3) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 1) (b := .var 2) (c := 3) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx16 (a := .var 4) (b := .var 2) (c := 5) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx51 (a := .var 1) (b := .var 3) (c := .var 5) (d := 8) (e := 9)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (useAx13 (a := .var 1) (b := .var 5) (c := 9) (d := 10) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx51 (a := .var 4) (b := .var 5) (c := .var 1) (d := 10) (e := 7)
    (by simp) (by simp) (by decide)

/-- Appendix A2 Theorem 98 (`paper.md:1484`, deps `[95 93]`):
`add [a b] [c], add [d b] [e], le [e c] [] ⊢ le [d a] []`. -/
@[expose] def thm98 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 4) (.var 2) 5, .le (.var 5) (.var 3)],
   .atom (.le (.var 4) (.var 1))⟩

/-- Derivation of Theorem 98 (`[95 93]`). -/
theorem thm98_derives : Derives natAxioms thm98.premise thm98.conclusion := by
  dsimp only [thm98]
  refine .elim_le (a := .var 5) (b := .var 3) (by simp) ?_ ?_
  · exact useThm95 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
      (by simp) (by simp) (by simp)
  · exact useThm93 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
      (by simp) (by simp) (by simp)

/-- Appendix A2 Theorem 100 (`paper.md:1504`, deps `[99 15]`):
`mult [a b] [c], mult [d b] [e], lt [e c] [] ⊢ le [d a] []`. -/
@[expose] def thm100 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .mult (.var 4) (.var 2) 5, .lt (.var 5) (.var 3)],
   .atom (.le (.var 4) (.var 1))⟩

/-- Derivation of Theorem 100 (`[99 15]`). -/
theorem thm100_derives : Derives natAxioms thm100.premise thm100.conclusion := by
  dsimp only [thm100]
  refine cutRel (useAx99 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useAx15 (a := .var 4) (b := .var 1) (by simp)

/-- Instantiate Theorem 100 (`mult a b c, mult d b e, lt e c ⊢ le d a`). -/
theorem useThm100 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .mult a b c ∈ Γ) (h2 : .mult d b e ∈ Γ) (h3 : .lt (.var e) (.var c) ∈ Γ) :
    Derives natAxioms Γ (.atom (.le d a)) :=
  useThmRel thm100_derives (σ := mkSubst [a, b, .var c, d, .var e])
    (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) (.cons (.lt _ _) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-! ### Theorems 102–115 (Positive-Factor Existence and Multiplicative Cancellation) -/

/-- Appendix A2 Theorem 102 (`paper.md:1521`, deps `[11 90 54]`):
`lt [0 a] [], mult [b a] [c], mult [d a] [e], eqn [e c] [], lt [d b] [] ⊢ false`. -/
@[expose] def thm102 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .mult (.var 2) (.var 1) 3, .mult (.var 4) (.var 1) 5,
    .eqn (.var 5) (.var 3), .lt (.var 4) (.var 2)], .falsum⟩

/-- Derivation of Theorem 102 (`[11 90 54]`). -/
theorem thm102_derives : Derives natAxioms thm102.premise thm102.conclusion := by
  dsimp only [thm102]
  refine cutRel (useThm11 (a := .var 5) (b := .var 3) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx90 (a := .var 4) (b := .var 2) (c := .var 1) (d := 5) (e := 3)
    (by simp) (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm54 (a := .var 5) (b := .var 3) (by simp) (by simp)

/-- Instantiate Theorem 102
(`lt 0 a, mult b a c, mult d a e, eqn e c, lt d b ⊢ false`). -/
theorem useThm102 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .lt (.cst .zero) a ∈ Γ) (h2 : .mult b a c ∈ Γ) (h3 : .mult d a e ∈ Γ)
    (h4 : .eqn (.var e) (.var c) ∈ Γ) (h5 : .lt d b ∈ Γ) :
    Derives natAxioms Γ .falsum :=
  useThmFalsum thm102_derives (σ := mkSubst [a, b, .var c, d, .var e])
    (.cons (.lt _ _) (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl)
      (.cons (.eqn _ _) (.cons (.lt _ _) .nil)))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    .falsum

/-- Appendix A2 Theorem 103 (`paper.md:1538`, deps `[3 13 16 70 44 83 12 43]`):
`lt [0 a] [], add [b a] [c], add [d a] [e], mult [e c] [f] ⊢ add [d b] [j]`. -/
@[expose] def thm103 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .add (.var 2) (.var 1) 3, .add (.var 4) (.var 1) 5,
    .mult (.var 5) (.var 3) 6], .atom (.add (.var 4) (.var 2) 7)⟩

/-- Derivation of Theorem 103 (`[3 13 16 70 44 83 12 43]`). -/
theorem thm103_derives : Derives natAxioms thm103.premise thm103.conclusion := by
  dsimp only [thm103]
  refine cutIot (.add (.var 2) (.var 1) 3) (.var 2) (by simp) (by simp) (by decide) ?_
  refine cutIot (.add (.var 4) (.var 1) 5) (.var 4) (by simp) (by simp) (by decide) ?_
  refine cutRel (useThm3 (a := .var 2) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm3 (a := .var 4) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx13 (a := .var 5) (b := .var 3) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 2) (b := .var 1) (c := 3) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm70 (a := .var 4) (b := .var 4) (c := .cst .zero) (d := .var 1) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  refine cutOut (a := .add (.var 2) (.var 5) 9) (z := 9)
    (.elim_le (a := .var 2) (b := .var 3) (by simp)
      (useAx44 (a := .var 2) (b := .var 3) (c := .var 5) (d := 8) (f := 9)
        (by simp) (by simp) (by decide))
      (.exfalso (useThm83 (a := .var 2) (b := .var 2) (c := .cst .zero) (d := .var 1) (e := 3)
        (by simp) (by simp) (by simp) (by simp))
        ((Conclusion.inVarsIn_iff _ _).mpr (by decide))))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx12 (a := .var 2) (b := .var 5) (c := 9) (d := 10) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useThm43 (a := .var 4) (b := .var 5) (c := .var 2) (d := 10) (e := 7)
    (by simp) (by simp) (by decide)

/-- Appendix A2 Theorem 105 (`paper.md:1570`, deps `[3 12 16 50 72]`):
`lt [0 a] [], add [b a] [c], mult [d a] [e], add [e c] [f] ⊢ add [d b] [j]`. -/
@[expose] def thm105 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .add (.var 2) (.var 1) 3, .mult (.var 4) (.var 1) 5,
    .add (.var 5) (.var 3) 6], .atom (.add (.var 4) (.var 2) 7)⟩

/-- Derivation of Theorem 105 (`[3 12 16 50 72]`). -/
theorem thm105_derives : Derives natAxioms thm105.premise thm105.conclusion := by
  dsimp only [thm105]
  refine cutIot (.mult (.var 4) (.var 1) 5) (.var 4) (by simp) (by simp) (by decide) ?_
  refine cutRel (useThm3 (a := .var 4) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx12 (a := .var 5) (b := .var 3) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 2) (b := .var 1) (c := 3) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx50 (a := .var 2) (b := .var 3) (c := .var 5) (d := 8) (e := 9)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutRel (useAx72 (a := .var 4) (b := .var 4) (c := .cst .zero) (d := .var 1) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx12 (a := .var 2) (b := .var 5) (c := 9) (d := 10) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx50 (a := .var 4) (b := .var 5) (c := .var 2) (d := 10) (e := 7)
    (by simp) (by simp) (by decide)

/-- Instantiate Theorem 105
(`lt 0 a, add b a c, mult d a e, add e c f ⊢ add d b j`). -/
theorem useThm105 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e f j : ℕ}
    (h1 : .lt (.cst .zero) a ∈ Γ) (h2 : .add b a c ∈ Γ) (h3 : .mult d a e ∈ Γ)
    (h4 : .add (.var e) (.var c) f ∈ Γ) (hj : j ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.add d b j)) :=
  useThmOut thm105_derives (σ := mkSubst [a, b, .var c, d, .var e, .var f, .var j])
    (.cons (.lt _ _) (.cons (.add _ _ _ _ rfl)
      (.cons (.mult _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (.atom (.add _ _ _ _ rfl)) rfl hj

/-- Appendix A2 Theorem 106 (`paper.md:1590`, deps `[3 13 16 72 44 83 12 50]`):
`lt [0 a] [], add [b a] [c], mult [d a] [e], mult [e c] [f] ⊢ add [d b] [j]`. -/
@[expose] def thm106 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .add (.var 2) (.var 1) 3, .mult (.var 4) (.var 1) 5,
    .mult (.var 5) (.var 3) 6], .atom (.add (.var 4) (.var 2) 7)⟩

/-- Derivation of Theorem 106 (`[3 13 16 72 44 83 12 50]`). -/
theorem thm106_derives : Derives natAxioms thm106.premise thm106.conclusion := by
  dsimp only [thm106]
  refine cutIot (.add (.var 2) (.var 1) 3) (.var 2) (by simp) (by simp) (by decide) ?_
  refine cutIot (.mult (.var 4) (.var 1) 5) (.var 4) (by simp) (by simp) (by decide) ?_
  refine cutRel (useThm3 (a := .var 2) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm3 (a := .var 4) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx13 (a := .var 5) (b := .var 3) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 2) (b := .var 1) (c := 3) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx72 (a := .var 4) (b := .var 4) (c := .cst .zero) (d := .var 1) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  refine cutOut (a := .add (.var 2) (.var 5) 9) (z := 9)
    (.elim_le (a := .var 2) (b := .var 3) (by simp)
      (useAx44 (a := .var 2) (b := .var 3) (c := .var 5) (d := 8) (f := 9)
        (by simp) (by simp) (by decide))
      (.exfalso (useThm83 (a := .var 2) (b := .var 2) (c := .cst .zero) (d := .var 1) (e := 3)
        (by simp) (by simp) (by simp) (by simp))
        ((Conclusion.inVarsIn_iff _ _).mpr (by decide))))
    rfl (by decide) (by decide) ?_
  refine cutOut (useAx12 (a := .var 2) (b := .var 5) (c := 9) (d := 10) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx50 (a := .var 4) (b := .var 5) (c := .var 2) (d := 10) (e := 7)
    (by simp) (by simp) (by decide)

/-- Instantiate Theorem 106
(`lt 0 a, add b a c, mult d a e, mult e c f ⊢ add d b j`). -/
theorem useThm106 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e f j : ℕ}
    (h1 : .lt (.cst .zero) a ∈ Γ) (h2 : .add b a c ∈ Γ) (h3 : .mult d a e ∈ Γ)
    (h4 : .mult (.var e) (.var c) f ∈ Γ) (hj : j ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.add d b j)) :=
  useThmOut thm106_derives (σ := mkSubst [a, b, .var c, d, .var e, .var f, .var j])
    (.cons (.lt _ _) (.cons (.add _ _ _ _ rfl)
      (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (.atom (.add _ _ _ _ rfl)) rfl hj

/-- Appendix A2 Theorem 107 (`paper.md:1626`, deps `[3 13 16 51 72]`):
`lt [0 a] [], add [b a] [c], mult [d a] [e], mult [e c] [f] ⊢ mult [d b] [j]`. -/
@[expose] def thm107 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .add (.var 2) (.var 1) 3, .mult (.var 4) (.var 1) 5,
    .mult (.var 5) (.var 3) 6], .atom (.mult (.var 4) (.var 2) 7)⟩

/-- Derivation of Theorem 107 (`[3 13 16 51 72]`). -/
theorem thm107_derives : Derives natAxioms thm107.premise thm107.conclusion := by
  dsimp only [thm107]
  refine cutIot (.mult (.var 4) (.var 1) 5) (.var 4) (by simp) (by simp) (by decide) ?_
  refine cutRel (useThm3 (a := .var 4) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx13 (a := .var 5) (b := .var 3) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .var 2) (b := .var 1) (c := 3) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx51 (a := .var 2) (b := .var 3) (c := .var 5) (d := 8) (e := 9)
    (by simp) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutRel (useAx72 (a := .var 4) (b := .var 4) (c := .cst .zero) (d := .var 1) (e := 5)
    (by simp) (by simp) (by simp)) rfl (by decide) ?_
  refine cutOut (useAx13 (a := .var 2) (b := .var 5) (c := 9) (d := 10) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx51 (a := .var 4) (b := .var 5) (c := .var 2) (d := 10) (e := 7)
    (by simp) (by simp) (by decide)

/-- Instantiate Theorem 107
(`lt 0 a, add b a c, mult d a e, mult e c f ⊢ mult d b j`). -/
theorem useThm107 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e f j : ℕ}
    (h1 : .lt (.cst .zero) a ∈ Γ) (h2 : .add b a c ∈ Γ) (h3 : .mult d a e ∈ Γ)
    (h4 : .mult (.var e) (.var c) f ∈ Γ) (hj : j ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.mult d b j)) :=
  useThmOut thm107_derives (σ := mkSubst [a, b, .var c, d, .var e, .var f, .var j])
    (.cons (.lt _ _) (.cons (.add _ _ _ _ rfl)
      (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (.atom (.mult _ _ _ _ rfl)) rfl hj

/-- Appendix A2 Theorem 108 (`paper.md:1659`, deps `[12 105]`):
`lt [0 a] [], mult [b a] [c], add [d a] [e], add [e c] [f] ⊢ add [d b] [i]`. -/
@[expose] def thm108 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .mult (.var 2) (.var 1) 3, .add (.var 4) (.var 1) 5,
    .add (.var 5) (.var 3) 6], .atom (.add (.var 4) (.var 2) 7)⟩

/-- Derivation of Theorem 108 (`[12 105]`). -/
theorem thm108_derives : Derives natAxioms thm108.premise thm108.conclusion := by
  dsimp only [thm108]
  refine cutOut (useAx12 (a := .var 5) (b := .var 3) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useThm105 (a := .var 1) (b := .var 4) (c := 5) (d := .var 2) (e := 3) (f := 8)
    (j := 9) (by simp) (by simp) (by simp) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx12 (a := .var 2) (b := .var 4) (c := 9) (d := 7) (by simp) (by decide)

/-- Appendix A2 Theorem 109 (`paper.md:1683`, deps `[13 106 12]`):
`lt [0 a] [], mult [b a] [c], add [d a] [e], mult [e c] [f] ⊢ add [d b] [i]`. -/
@[expose] def thm109 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .mult (.var 2) (.var 1) 3, .add (.var 4) (.var 1) 5,
    .mult (.var 5) (.var 3) 6], .atom (.add (.var 4) (.var 2) 7)⟩

/-- Derivation of Theorem 109 (`[13 106 12]`). -/
theorem thm109_derives : Derives natAxioms thm109.premise thm109.conclusion := by
  dsimp only [thm109]
  refine cutOut (useAx13 (a := .var 5) (b := .var 3) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useThm106 (a := .var 1) (b := .var 4) (c := 5) (d := .var 2) (e := 3) (f := 8)
    (j := 9) (by simp) (by simp) (by simp) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx12 (a := .var 2) (b := .var 4) (c := 9) (d := 7) (by simp) (by decide)

/-- Appendix A2 Theorem 110 (`paper.md:1710`, deps `[13 107]`):
`lt [0 a] [], mult [b a] [c], add [d a] [e], mult [e c] [f] ⊢ mult [d b] [i]`. -/
@[expose] def thm110 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .mult (.var 2) (.var 1) 3, .add (.var 4) (.var 1) 5,
    .mult (.var 5) (.var 3) 6], .atom (.mult (.var 4) (.var 2) 7)⟩

/-- Derivation of Theorem 110 (`[13 107]`). -/
theorem thm110_derives : Derives natAxioms thm110.premise thm110.conclusion := by
  dsimp only [thm110]
  refine cutOut (useAx13 (a := .var 5) (b := .var 3) (c := 6) (d := 8) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (useThm107 (a := .var 1) (b := .var 4) (c := 5) (d := .var 2) (e := 3) (f := 8)
    (j := 9) (by simp) (by simp) (by simp) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx13 (a := .var 2) (b := .var 4) (c := 9) (d := 7) (by simp) (by decide)

/-- Appendix A2 Theorem 111 (`paper.md:493, 1725`, deps `[1 10 102 59]`):
`lt [0 a] [], mult [b a] [c], mult [d a] [e], eqn [e c] [] ⊢ eqn [d b] []`
(multiplicative cancellation derived without division, highlighted in Section 9). -/
@[expose] def thm111 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .mult (.var 2) (.var 1) 3, .mult (.var 4) (.var 1) 5,
    .eqn (.var 5) (.var 3)], .atom (.eqn (.var 4) (.var 2))⟩

/-- Derivation of Theorem 111 (`[1 10 102 59]`). -/
theorem thm111_derives : Derives natAxioms thm111.premise thm111.conclusion := by
  dsimp only [thm111]
  refine cutIot (.mult (.var 2) (.var 1) 3) (.var 2) (by simp) (by simp) (by decide) ?_
  refine cutIot (.mult (.var 4) (.var 1) 5) (.var 4) (by simp) (by simp) (by decide) ?_
  refine cutRel (useAx1 (a := .var 2) (b := .var 4) (by simp) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx1 (a := .var 4) (b := .var 2) (by simp) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm10 (a := .var 5) (b := .var 3) (by simp)) rfl (by decide) ?_
  refine cutRel (a := .le (.var 2) (.var 4))
    (.dcr2_trich (by simp)
      (useThm102 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
        (by simp) (by simp) (by simp) (by simp) (by simp)))
    rfl (by decide) ?_
  refine cutRel (a := .le (.var 4) (.var 2))
    (.dcr2_trich (by simp)
      (useThm102 (a := .var 1) (b := .var 4) (c := 5) (d := .var 2) (e := 3)
        (by simp) (by simp) (by simp) (by simp) (by simp)))
    rfl (by decide) ?_
  exact useThm59 (a := .var 4) (b := .var 2) (by simp) (by simp)

/-- Instantiate Theorem 111 (`lt 0 a, mult b a c, mult d a e, eqn e c ⊢ eqn d b`). -/
theorem useThm111 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .lt (.cst .zero) a ∈ Γ) (h2 : .mult b a c ∈ Γ) (h3 : .mult d a e ∈ Γ)
    (h4 : .eqn (.var e) (.var c) ∈ Γ) : Derives natAxioms Γ (.atom (.eqn d b)) :=
  useThmRel thm111_derives (σ := mkSubst [a, b, .var c, d, .var e])
    (.cons (.lt _ _) (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl)
      (.cons (.eqn _ _) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (.atom (.eqn _ _)) rfl

/-- Appendix A2 Theorem 112 (`paper.md:1747`, deps `[111 14]`):
`lt [0 a] [], mult [b a] [c], mult [d a] [e], eqn [e c] [] ⊢ le [d b] []`. -/
@[expose] def thm112 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .mult (.var 2) (.var 1) 3, .mult (.var 4) (.var 1) 5,
    .eqn (.var 5) (.var 3)], .atom (.le (.var 4) (.var 2))⟩

/-- Derivation of Theorem 112 (`[111 14]`). -/
theorem thm112_derives : Derives natAxioms thm112.premise thm112.conclusion := by
  dsimp only [thm112]
  refine cutRel (useThm111 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
    (by simp) (by simp) (by simp) (by simp)) rfl (by decide) ?_
  exact useThm14 (a := .var 4) (b := .var 2) (by simp)

/-- Instantiate Theorem 112 (`lt 0 a, mult b a c, mult d a e, eqn e c ⊢ le d b`). -/
theorem useThm112 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .lt (.cst .zero) a ∈ Γ) (h2 : .mult b a c ∈ Γ) (h3 : .mult d a e ∈ Γ)
    (h4 : .eqn (.var e) (.var c) ∈ Γ) : Derives natAxioms Γ (.atom (.le d b)) :=
  useThmRel thm112_derives (σ := mkSubst [a, b, .var c, d, .var e])
    (.cons (.lt _ _) (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl)
      (.cons (.eqn _ _) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 115 (`paper.md:1770`, deps `[100 112]`):
`lt [0 a] [], mult [b a] [c], mult [d a] [e], le [e c] [] ⊢ le [d b] []`. -/
@[expose] def thm115 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .mult (.var 2) (.var 1) 3, .mult (.var 4) (.var 1) 5,
    .le (.var 5) (.var 3)], .atom (.le (.var 4) (.var 2))⟩

/-- Derivation of Theorem 115 (`[100 112]`). -/
theorem thm115_derives : Derives natAxioms thm115.premise thm115.conclusion := by
  dsimp only [thm115]
  refine .elim_le (a := .var 5) (b := .var 3) (by simp) ?_ ?_
  · exact useThm100 (a := .var 2) (b := .var 1) (c := 3) (d := .var 4) (e := 5)
      (by simp) (by simp) (by simp)
  · exact useThm112 (a := .var 1) (b := .var 2) (c := 3) (d := .var 4) (e := 5)
      (by simp) (by simp) (by simp) (by simp)

/-! ### Complete 79-Theorem Summary and Non-Degenerate Witnesses -/

/-- Ordered list of the 39 Appendix A2 theorems numbered `60` through `115`. -/
@[expose] def arithTheoremsList : List (IEP ℕ) :=
  [thm60, thm61, thm62, thm63, thm64, thm65, thm68, thm70, thm71, thm73, thm74, thm75, thm76,
   thm77, thm78, thm80, thm82, thm83, thm85, thm86, thm91, thm92, thm93, thm95, thm96, thm97,
   thm98, thm100, thm102, thm103, thm105, thm106, thm107, thm108, thm109, thm110, thm111, thm112,
   thm115]

/-- Exact count of Appendix A2 theorems in `60..115`. -/
theorem arithTheoremsList_length : arithTheoremsList.length = 39 := rfl

/-- All 39 theorems in `arithTheoremsList` are formally derivable from `natAxioms`. -/
theorem arithTheorems_derives {e : IEP ℕ} (he : e ∈ arithTheoremsList) :
    Derives natAxioms e.premise e.conclusion := by
  simp only [arithTheoremsList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thm60_derives
  · exact thm61_derives
  · exact thm62_derives
  · exact thm63_derives
  · exact thm64_derives
  · exact thm65_derives
  · exact thm68_derives
  · exact thm70_derives
  · exact thm71_derives
  · exact thm73_derives
  · exact thm74_derives
  · exact thm75_derives
  · exact thm76_derives
  · exact thm77_derives
  · exact thm78_derives
  · exact thm80_derives
  · exact thm82_derives
  · exact thm83_derives
  · exact thm85_derives
  · exact thm86_derives
  · exact thm91_derives
  · exact thm92_derives
  · exact thm93_derives
  · exact thm95_derives
  · exact thm96_derives
  · exact thm97_derives
  · exact thm98_derives
  · exact thm100_derives
  · exact thm102_derives
  · exact thm103_derives
  · exact thm105_derives
  · exact thm106_derives
  · exact thm107_derives
  · exact thm108_derives
  · exact thm109_derives
  · exact thm110_derives
  · exact thm111_derives
  · exact thm112_derives
  · exact thm115_derives

/-- Complete list of all 79 theorems proved by RA in Appendix A2 (`paper.md:1774`). -/
@[expose] def natTheoremsList : List (IEP ℕ) :=
  coreTheoremsList ++ arithTheoremsList

/-- Exact Appendix A2 theorem count (`79`, `paper.md:1774`). -/
theorem natTheoremsList_length : natTheoremsList.length = 79 := rfl

/-- Exact Appendix A2 partition (`paper.md:1774`): 28 axioms, 79 theorems, and 8 underivable
IEPs (`UD 8, 37, 87, 89, 101, 104, 113, 114`), totaling 115 IEPs. -/
theorem appendixA2_counts : natAxiomsList.length + natTheoremsList.length + 8 = 115 := rfl

/-- Every one of the 79 Appendix A2 theorems is formally derivable from `natAxioms`. -/
theorem natTheorems_derives {e : IEP ℕ} (he : e ∈ natTheoremsList) :
    Derives natAxioms e.premise e.conclusion := by
  simp only [natTheoremsList, List.mem_append] at he
  rcases he with h | h
  · exact coreTheorems_derives h
  · exact arithTheorems_derives h

/-- Every one of the 79 Appendix A2 theorems is derivable in `PecrNatSystem` via
`Cslib.Logic.InferenceSystem.DerivableIn`. -/
theorem natTheorems_derivableIn {e : IEP ℕ} (he : e ∈ natTheoremsList) :
    Cslib.Logic.InferenceSystem.DerivableIn PecrNatSystem e :=
  (derivableIn_pecrNat_iff e).mpr (natTheorems_derives he)

/-- Every one of the 79 Appendix A2 theorems is semantically valid on every machine `mnat ≥ 1`. -/
theorem natTheorems_valid {e : IEP ℕ} (he : e ∈ natTheoremsList) : e.ValidForAllMachines :=
  pecrNat_sound (natTheorems_derives he)

/-- Non-degenerate joint-hypothesis witness for Theorem 74 on machine bound `mnat = 20`:
`(a, b, c, d, e, f) = (2, 3, 5, 4, 7, 9)`. -/
theorem thm74_premise_nonvacuous :
    ∃ ρ : ℕ → ℕ, Program.Holds 20 ρ thm74.premise ∧ 1 < ρ 1 ∧ 1 < ρ 2 ∧ 1 < ρ 4 := by
  refine ⟨fun n ↦ match n with | 1 => 2 | 2 => 3 | 3 => 5 | 4 => 4 | 5 => 7 | 6 => 9 | _ => 0,
    ?_, by decide, by decide, by decide⟩
  rw [Program.holds_iff]
  intro a ha
  simp only [thm74, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp [Atom.holds_add_iff]

/-- Non-degenerate joint-hypothesis witness for Theorem 76 on machine bound `mnat = 30`:
`(a, b, c, d, e, f) = (2, 3, 6, 4, 12, 24)`. -/
theorem thm76_premise_nonvacuous :
    ∃ ρ : ℕ → ℕ, Program.Holds 30 ρ thm76.premise ∧ 1 < ρ 1 ∧ 1 < ρ 2 ∧ 1 < ρ 4 := by
  refine ⟨fun n ↦ match n with | 1 => 2 | 2 => 3 | 3 => 6 | 4 => 4 | 5 => 12 | 6 => 24 | _ => 0,
    ?_, by decide, by decide, by decide⟩
  rw [Program.holds_iff]
  intro a ha
  simp only [thm76, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp [Atom.holds_mult_iff]

/-- Non-degenerate joint-hypothesis witness for Theorem 92 (additive cancellation) on `mnat = 20`:
`(a, b, c, d, e) = (3, 4, 7, 3, 7)`. -/
theorem thm92_premise_nonvacuous :
    ∃ ρ : ℕ → ℕ, Program.Holds 20 ρ thm92.premise ∧ 1 < ρ 1 ∧ 1 < ρ 2 := by
  refine ⟨fun n ↦ match n with | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 3 | 5 => 7 | _ => 0,
    ?_, by decide, by decide⟩
  rw [Program.holds_iff]
  intro a ha
  simp only [thm92, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp [Atom.holds_add_iff, Atom.holds_eqn_iff]

/-- Non-degenerate joint-hypothesis witness for Theorem 111 (multiplicative cancellation) on
`mnat = 20`: `(a, b, c, d, e) = (3, 4, 12, 4, 12)`. -/
theorem thm111_premise_nonvacuous :
    ∃ ρ : ℕ → ℕ, Program.Holds 20 ρ thm111.premise ∧ 1 < ρ 1 ∧ 1 < ρ 2 := by
  refine ⟨fun n ↦ match n with | 1 => 3 | 2 => 4 | 3 => 12 | 4 => 4 | 5 => 12 | _ => 0,
    ?_, by decide, by decide⟩
  rw [Program.holds_iff]
  intro a ha
  simp only [thm111, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp [Atom.holds_lt_iff, Atom.holds_mult_iff, Atom.holds_eqn_iff]

end Papers.arxiv_2405_16613

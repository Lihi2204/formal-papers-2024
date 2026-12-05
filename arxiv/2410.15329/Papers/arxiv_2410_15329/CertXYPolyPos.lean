module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.CertXYPart2

/-!
# Pruned Positive Half of Round-4 Difference Polynomial for `CertSwapXY`

Pre-evaluates `pruneTerms` on `h₄(x, y, z)` over `0 < x < y < z`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Farkas infeasibility witness for pruning `0 < y - z` on `0 < x < y < z`. -/
@[expose] def xy_fk3 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Farkas infeasibility witness for pruning `0 < -x + y - z` on `0 < x < y < z`. -/
@[expose] def xy_fk5 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Farkas infeasibility witness for pruning `0 < -3x + y - z` on `0 < x < y < z`. -/
@[expose] def xy_fk12 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Farkas infeasibility witness for pruning `0 < -x + y - 2z` on `0 < x < y < z`. -/
@[expose] def xy_fk15 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), 1, (-2)⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ x + y - 3z` on `0 < x < y < z`. -/
@[expose] def xy_fk19 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 < x - 4y` on `0 < x < y < z`. -/
@[expose] def xy_fk20 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, (-4), 0⟩), (3, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ x - 8y` on `0 < x < y < z`. -/
@[expose] def xy_fk22 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-8), 0⟩), (7, .pos ⟨1, 0, 0⟩), (8, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ 3x - 4y` on `0 < x < y < z`. -/
@[expose] def xy_fk23 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-4), 0⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ 5x - 6y` on `0 < x < y < z`. -/
@[expose] def xy_fk25 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-6), 0⟩), (1, .pos ⟨1, 0, 0⟩), (6, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ x - 3y - z` on `0 < x < y < z`. -/
@[expose] def xy_fk27 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-3), (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ 2x - 5y` on `0 < x < y < z`. -/
@[expose] def xy_fk29 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-5), 0⟩), (3, .pos ⟨1, 0, 0⟩), (5, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ 3x - 3y - z` on `0 < x < y < z`. -/
@[expose] def xy_fk30 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, (-3), (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ 3x - 2y - z` on `0 < x < y < z`. -/
@[expose] def xy_fk31 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-2), (-1)⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Cone atoms defining `0 < x < y < z`. -/
@[expose] def coneAtoms : List LinAtom :=
  [.pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, (-1), 1⟩]

theorem coneAtoms_holds {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    ∀ a ∈ coneAtoms, a.holds x y z := by
  intro a ha
  simp only [coneAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;>
    simp only [LinAtom.holds_pos, LinForm.eval_def, Int.cast_one, Int.cast_neg, Int.cast_zero] <;>
    linarith

/-- Unpruned symbolic polynomial for `h₄(x, y, z)`. -/
@[expose] def polyDiff4XYPosRaw : SymPoly := symRoundElim 4

/-- Defining equation for `polyDiff4XYPosRaw`. -/
lemma polyDiff4XYPosRaw_def : polyDiff4XYPosRaw = symRoundElim 4 := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def pruneDiff4XYPos : List (Option (LinAtom × List (ℕ × LinAtom))) :=
  [
    none, none, none, none, none, none, none, none, none, none,
    some (.pos ⟨(-3), 1, (-1)⟩, xy_fk12), some (.pos ⟨(-3), 1, (-1)⟩, xy_fk12), none, none,
    none, none, none, none, none, none, none, none, some (.nonneg ⟨(-3), 1, (-1)⟩, xy_fk13),
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, some (.pos ⟨2, 0, (-3)⟩, xy_fk14), some (.pos ⟨2, 0, (-3)⟩, xy_fk14),
    some (.pos ⟨(-1), 1, (-2)⟩, xy_fk15), some (.pos ⟨(-1), 1, (-2)⟩, xy_fk15),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), none, none, none,
    none, none, none, none, none, none, none, some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), none, none, none, none, none, none, none, none, none,
    none, some (.nonneg ⟨(-1), 1, (-1)⟩, xy_fk6), none, none, none, none, none,
    some (.pos ⟨2, (-3), 0⟩, xy_fk16), some (.pos ⟨2, (-3), 0⟩, xy_fk16), none, none, none,
    none, none, none, none, none, none, none, some (.pos ⟨2, (-2), 0⟩, xy_fk17),
    some (.pos ⟨2, (-2), 0⟩, xy_fk17), none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, some (.nonneg ⟨(-1), 1, (-1)⟩, xy_fk6), none,
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.nonneg ⟨(-3), 1, (-1)⟩, xy_fk13), none, none, none,
    some (.nonneg ⟨0, 2, (-2)⟩, xy_fk18), none, none, none,
    some (.nonneg ⟨1, 1, (-3)⟩, xy_fk19), none, some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, some (.pos ⟨2, (-2), 0⟩, xy_fk17),
    some (.pos ⟨2, (-2), 0⟩, xy_fk17), none, none, none, none, none, none,
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7), none, none, none, none,
    some (.pos ⟨1, (-4), 0⟩, xy_fk20), some (.pos ⟨1, (-4), 0⟩, xy_fk20), none, none, none,
    none, none, none, none, none, none, none, some (.pos ⟨1, (-1), (-1)⟩, xy_fk21),
    some (.pos ⟨1, (-1), (-1)⟩, xy_fk21), none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def polyDiff4XYPosVal : SymPoly :=
  [
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-7), 1, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨(-15), 1, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-7), 1, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨(-8), 0, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-3), 1, 0⟩, .pos ⟨(-4), 0, 1⟩, .nonneg ⟨(-11), 1, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-3), 1, 0⟩, .pos ⟨(-4), 0, 1⟩, .nonneg ⟨(-12), 0, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨7, (-1), 0⟩,
        .pos ⟨(-6), 2, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨(-13), 3, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨7, (-1), 0⟩,
        .pos ⟨(-6), 2, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨(-7), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-6), 2, 0⟩, .pos ⟨3, (-1), 1⟩, .nonneg ⟨(-10), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-6), 2, 0⟩, .pos ⟨3, (-1), 1⟩, .nonneg ⟨(-1), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, (-1)⟩,
        .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-7), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, (-1)⟩,
        .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-4), 0, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-5), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .nonneg ⟨(-13), 1, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-5), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .nonneg ⟨(-10), 0, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨(-6), 0, 1⟩, .nonneg ⟨(-9), 1, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨(-6), 0, 1⟩, .nonneg ⟨(-14), 0, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨5, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨(-2), 0, 1⟩, .nonneg ⟨(-7), 3, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨5, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨(-2), 0, 1⟩, .nonneg ⟨(-7), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨(-6), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨(-5), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨6, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨(-7), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨6, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨(-10), 0, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨(-8), 0, 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨6, (-2), 0⟩, .pos ⟨(-5), 3, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨(-11), 5, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨6, (-2), 0⟩, .pos ⟨(-5), 3, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨(-6), 2, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨6, (-2), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨(-3), 1, 1⟩, .nonneg ⟨(-8), 4, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨6, (-2), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨(-3), 1, 1⟩, .nonneg ⟨(-9), 3, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨5, (-3), 0⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨(-9), 7, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨5, (-3), 0⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨(-5), 3, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨3, (-1), 0⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨2, (-2), 1⟩, .nonneg ⟨(-7), 5, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨3, (-1), 0⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨2, (-2), 1⟩, .nonneg ⟨(-1), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨3, (-1), (-1)⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-5), 3, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨3, (-1), (-1)⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-3), 1, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, (-1)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-5), 3, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨3, (-1), 0⟩, .pos ⟨(-2), 2, (-1)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-3), 1, 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨(-8), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨(-3), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨(-6), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨(-5), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨4, (-2), 0⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨(-8), 6, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨4, (-2), 0⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨(-3), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨3, (-3), 1⟩, .nonneg ⟨(-6), 4, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨3, (-3), 1⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, (-2), 2⟩, .nonneg ⟨(-3), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, (-2), 2⟩, .nonneg ⟨1, (-3), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), 3, (-1)⟩, .pos ⟨2, (-2), 2⟩, .nonneg ⟨(-5), 3, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), 3, (-1)⟩, .pos ⟨2, (-2), 2⟩, .nonneg ⟨0, (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨4, 0, (-2)⟩, .pos ⟨(-3), 1, 1⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-7), 1, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨4, 0, (-2)⟩, .pos ⟨(-3), 1, 1⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-4), 0, 4⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨4, 0, (-2)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 3⟩, .nonneg ⟨(-5), 1, 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨4, 0, (-2)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 3⟩, .nonneg ⟨(-6), 0, 5⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨3, (-1), (-1)⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-5), 3, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨3, (-1), (-1)⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨(-3), 1, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨2, 0, (-1)⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 2⟩, .nonneg ⟨(-4), 2, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨2, 0, (-1)⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 2⟩, .nonneg ⟨(-1), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨(-6), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨(-14), 1, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨(-6), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨(-9), 0, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-5), 0, 1⟩, .nonneg ⟨(-10), 1, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-5), 0, 1⟩, .nonneg ⟨(-13), 0, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨6, (-1), 0⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨(-10), 3, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨6, (-1), 0⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨(-7), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨(-8), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨(-3), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨5, 0, (-1)⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-7), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨5, 0, (-1)⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-7), 0, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-4), 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .nonneg ⟨(-12), 1, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨(-4), 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .nonneg ⟨(-11), 0, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨(-7), 0, 1⟩, .nonneg ⟨(-8), 1, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨8, 0, 0⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨(-7), 0, 1⟩, .nonneg ⟨(-15), 0, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨4, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-3), 0, 1⟩, .nonneg ⟨(-4), 3, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨4, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-3), 0, 1⟩, .nonneg ⟨(-7), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨(-4), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨(-7), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨7, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-6), 0, 2⟩, .nonneg ⟨(-7), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨7, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-6), 0, 2⟩, .nonneg ⟨(-13), 0, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨3, 1, (-1)⟩, .pos ⟨(-6), 0, 2⟩, .nonneg ⟨(-10), 0, 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨4, (-2), 0⟩, .pos ⟨(-2), 3, 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨(-6), 5, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨4, (-2), 0⟩, .pos ⟨(-2), 3, 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨(-5), 2, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨4, (-2), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-3), 1, 1⟩, .nonneg ⟨(-4), 4, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨4, (-2), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-3), 1, 1⟩, .nonneg ⟨(-7), 3, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, (-1), 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨(-1), (-2), 1⟩, .nonneg ⟨(-2), 5, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, (-1), 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨(-1), (-2), 1⟩, .nonneg ⟨(-3), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨3, (-1), (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-3), 3, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨3, (-1), (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-5), 1, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, (-1), 0⟩, .pos ⟨1, 2, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, (-1), 0⟩, .pos ⟨1, 2, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-4), 1, 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨(-6), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨(-5), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨(-4), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨(-7), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨(-1), (-3), 1⟩, .nonneg ⟨(-2), 4, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨(-1), (-3), 1⟩, .nonneg ⟨(-3), (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨3, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-3), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨3, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-5), (-3), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 3, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 3, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-4), (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨6, 0, (-2)⟩, .pos ⟨(-3), 1, 1⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-9), 1, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨6, 0, (-2)⟩, .pos ⟨(-3), 1, 1⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-8), 0, 4⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨6, 0, (-2)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-5), 0, 3⟩, .nonneg ⟨(-6), 1, 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨6, 0, (-2)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-5), 0, 3⟩, .nonneg ⟨(-11), 0, 5⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨3, (-1), (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-3), 3, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨3, (-1), (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-5), 1, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), (-1), 2⟩, .nonneg ⟨(-3), 2, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), (-1), 2⟩, .nonneg ⟨(-5), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨5, 0, (-3)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-5), 1, 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨5, 0, (-3)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-9), 0, 7⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨3, 0, (-1)⟩, .pos ⟨2, 1, (-2)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-7), 0, 5⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨(-8), 0, 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨1, (-1), 1⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨1, 3, (-3)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨1, (-1), 1⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-3), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨(-3), (-1), 3⟩, .nonneg ⟨(-5), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨4, 0, (-2)⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-3), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨4, 0, (-2)⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-8), 0, 6⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨3, 1, (-3)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-6), 0, 4⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .nonneg ⟨(-7), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .nonneg ⟨(-4), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨(-2), (-1), 1⟩, .nonneg ⟨(-5), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨(-2), (-1), 1⟩, .nonneg ⟨(-6), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨3, (-2), 0⟩, .pos ⟨(-2), 4, 0⟩, .pos ⟨0, (-1), 1⟩, .nonneg ⟨(-5), 6, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨3, (-2), 0⟩, .pos ⟨(-2), 4, 0⟩, .pos ⟨0, (-1), 1⟩, .nonneg ⟨(-3), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 4, 0⟩, .pos ⟨1, (-3), 1⟩, .nonneg ⟨(-4), 4, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 4, 0⟩, .pos ⟨1, (-3), 1⟩, .nonneg ⟨(-1), (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨2, 1, (-1)⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-3), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨2, 1, (-1)⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-2), (-3), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-3), 3, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-2), (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨(-6), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨(-5), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨(-4), 2, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨(-7), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨(-1), (-3), 1⟩, .nonneg ⟨(-2), 4, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨(-1), (-3), 1⟩, .nonneg ⟨(-3), (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨3, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-3), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨3, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-5), (-3), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 3, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 3, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-4), (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 4, 0⟩, .pos ⟨0, (-3), 1⟩, .nonneg ⟨(-3), 4, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 4, 0⟩, .pos ⟨0, (-3), 1⟩, .nonneg ⟨(-2), (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 4, 0⟩, .pos ⟨(-1), (-3), 1⟩, .nonneg ⟨(-2), 4, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 4, 0⟩, .pos ⟨(-1), (-3), 1⟩, .nonneg ⟨(-3), (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 8, 0⟩, .pos ⟨0, (-7), 1⟩, .nonneg ⟨(-1), 8, 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 8, 0⟩, .pos ⟨0, (-7), 1⟩, .nonneg ⟨(-1), (-7), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-6), 2⟩, .nonneg ⟨(-1), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-6), 2⟩, .nonneg ⟨(-1), (-9), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 7, (-1)⟩, .pos ⟨0, (-6), 2⟩, .nonneg ⟨(-1), 7, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 7, (-1)⟩, .pos ⟨0, (-6), 2⟩, .nonneg ⟨(-1), (-6), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨(-1), 1, 1⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-3), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨(-1), 1, 1⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-2), (-4), 4⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-3), 3⟩, .nonneg ⟨(-2), 0, 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-3), 3⟩, .nonneg ⟨(-3), (-5), 5⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-4), 2⟩, .nonneg ⟨(-1), 3, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-4), 2⟩, .nonneg ⟨(-1), (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 3, (-3)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨(-1), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 3, (-3)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨(-1), (-7), 7⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 4, (-2)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 4, (-2)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨(-1), (-5), 5⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-3), 3, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-2), (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨(-1), (-2), 2⟩, .nonneg ⟨(-2), 3, (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨(-1), (-2), 2⟩, .nonneg ⟨(-3), (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, (-3), 1⟩, .pos ⟨0, 6, (-2)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-1), 9, (-3)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, (-3), 1⟩, .pos ⟨0, 6, (-2)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨(-1), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 6, (-2)⟩, .pos ⟨0, (-5), 3⟩, .nonneg ⟨(-1), 6, (-2)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 6, (-2)⟩, .pos ⟨0, (-5), 3⟩, .nonneg ⟨(-1), (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 2, (-2)⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨(-1), 1, 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 2, (-2)⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨(-1), (-6), 6⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 5, (-3)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨(-1), 5, (-3)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 5, (-3)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨(-1), (-4), 4⟩
      ],
      1⟩
  ]

/-- Exposed structural boolean equality on lists of `LinAtom`. -/
@[expose] def atomsBeqXY : List LinAtom → List LinAtom → Bool
  | [], [] => true
  | a₁ :: l₁, a₂ :: l₂ => a₁.beq a₂ && atomsBeqXY l₁ l₂
  | _, _ => false

private lemma atomsBeqXY_eq : ∀ l₁ l₂ : List LinAtom, atomsBeqXY l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | a₁ :: l₁, a₂ :: l₂, h => by
    simp only [atomsBeqXY, Bool.and_eq_true] at h
    have ha : a₁ = a₂ := (LinAtom.beq_iff a₁ a₂).mp h.1
    rw [ha, atomsBeqXY_eq l₁ l₂ h.2]
  | [], _ :: _, h => by simp [atomsBeqXY] at h
  | _ :: _, [], h => by simp [atomsBeqXY] at h

/-- Exposed structural boolean equality on `SymPoly`. -/
@[expose] def symPolyBeqXY : SymPoly → SymPoly → Bool
  | [], [] => true
  | t₁ :: P₁, t₂ :: P₂ =>
      atomsBeqXY t₁.conds t₂.conds && decide (t₁.val = t₂.val) && symPolyBeqXY P₁ P₂
  | _, _ => false

theorem symPolyBeqXY_eq : ∀ P₁ P₂ : SymPoly, symPolyBeqXY P₁ P₂ = true → P₁ = P₂
  | [], [], _ => rfl
  | t₁ :: P₁, t₂ :: P₂, h => by
    simp only [symPolyBeqXY, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht : t₁ = t₂ := by
      cases t₁; cases t₂
      simp only [SymTerm.mk.injEq]
      exact ⟨atomsBeqXY_eq _ _ h.1.1, h.1.2⟩
    rw [ht, symPolyBeqXY_eq P₁ P₂ h.2]
  | [], _ :: _, h => by simp [symPolyBeqXY] at h
  | _ :: _, [], h => by simp [symPolyBeqXY] at h

private def xyPosBranch (i : Fin 6) : SymPoly :=
  let cs : List LinAtom := [.pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩]
  let prev := symRoundElimScaled 3 (216 / 6)
  match i with
  | 0 => (prev.subst ⟨2, 0, 0⟩ ⟨-1, 1, 0⟩ ⟨0, 0, 1⟩).guard cs
  | 1 => (prev.subst ⟨2, 0, 0⟩ ⟨0, 1, 0⟩ ⟨-1, 0, 1⟩).guard cs
  | 2 => (prev.subst ⟨1, -1, 0⟩ ⟨0, 2, 0⟩ ⟨0, 0, 1⟩).guard cs
  | 3 => (prev.subst ⟨1, 0, 0⟩ ⟨0, 2, 0⟩ ⟨0, -1, 1⟩).guard cs
  | 4 => (prev.subst ⟨1, 0, -1⟩ ⟨0, 1, 0⟩ ⟨0, 0, 2⟩).guard cs
  | 5 => (prev.subst ⟨1, 0, 0⟩ ⟨0, 1, -1⟩ ⟨0, 0, 2⟩).guard cs

private lemma polyDiff4XYPosRaw_eq_branches :
    polyDiff4XYPosRaw =
      xyPosBranch 0 ++ (xyPosBranch 1 ++ (xyPosBranch 2 ++
        (xyPosBranch 3 ++ (xyPosBranch 4 ++ xyPosBranch 5)))) := by
  simp only [polyDiff4XYPosRaw_def, symRoundElim_def, symRoundElimScaled_succ_succ,
    SymPoly.add_def, SymPoly.guard_def, List.map_append, List.append_assoc, xyPosBranch]

private lemma list_decomp_432 {α : Type*} (l : List α) :
    l.take 72 ++ ((l.drop 72).take 72 ++ ((l.drop 144).take 72 ++
      ((l.drop 216).take 72 ++ ((l.drop 288).take 72 ++ l.drop 360)))) = l := by
  have d4 : (l.drop 288).drop 72 = l.drop 360 := by simp [List.drop_drop]
  have d3 : (l.drop 216).drop 72 = l.drop 288 := by simp [List.drop_drop]
  have d2 : (l.drop 144).drop 72 = l.drop 216 := by simp [List.drop_drop]
  have d1 : (l.drop 72).drop 72 = l.drop 144 := by simp [List.drop_drop]
  rw [← d4, List.take_append_drop, ← d3, List.take_append_drop,
    ← d2, List.take_append_drop, ← d1, List.take_append_drop, List.take_append_drop]

private lemma list_decomp_xy_pos_val {α : Type*} (l : List α) :
    l.take 53 ++ ((l.drop 53).take 59 ++ ([] ++
      ((l.drop 112).take 54 ++ ([] ++ l.drop 166)))) = l := by
  have d2 : (l.drop 53).drop 59 = l.drop 112 := by simp [List.drop_drop]
  have d1 : (l.drop 112).drop 54 = l.drop 166 := by simp [List.drop_drop]
  simp only [List.nil_append]
  rw [← d1, List.take_append_drop, ← d2, List.take_append_drop, List.take_append_drop]

theorem pruneDiff4XYPos_length :
    pruneDiff4XYPos.length = polyDiff4XYPosRaw.length := by
  rw [polyDiff4XYPosRaw_eq_branches, ← list_decomp_432 pruneDiff4XYPos]
  simp only [List.length_append]
  have h1 : (pruneDiff4XYPos.take 72).length = (xyPosBranch 0).length := by decide
  have h2 : ((pruneDiff4XYPos.drop 72).take 72).length = (xyPosBranch 1).length := by decide
  have h3 : ((pruneDiff4XYPos.drop 144).take 72).length = (xyPosBranch 2).length := by decide
  have h4 : ((pruneDiff4XYPos.drop 216).take 72).length = (xyPosBranch 3).length := by decide
  have h5 : ((pruneDiff4XYPos.drop 288).take 72).length = (xyPosBranch 4).length := by decide
  have h6 : (pruneDiff4XYPos.drop 360).length = (xyPosBranch 5).length := by decide
  omega

theorem pruneDiff4XYPos_eq :
    pruneTerms coneAtoms polyDiff4XYPosRaw pruneDiff4XYPos = polyDiff4XYPosVal := by
  rw [polyDiff4XYPosRaw_eq_branches, ← list_decomp_432 pruneDiff4XYPos,
    ← list_decomp_xy_pos_val polyDiff4XYPosVal,
    pruneTerms_append coneAtoms (xyPosBranch 0) _ _ _ (by decide),
    pruneTerms_append coneAtoms (xyPosBranch 1) _ _ _ (by decide),
    pruneTerms_append coneAtoms (xyPosBranch 2) _ _ _ (by decide),
    pruneTerms_append coneAtoms (xyPosBranch 3) _ _ _ (by decide),
    pruneTerms_append coneAtoms (xyPosBranch 4) _ _ _ (by decide)]
  refine congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) ?_
  exact congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) (symPolyBeqXY_eq _ _ (by decide))

end Papers.arxiv_2410_15329

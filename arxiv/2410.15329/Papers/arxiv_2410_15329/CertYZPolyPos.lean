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

public import Papers.arxiv_2410_15329.CertYZPart11

/-!
# Pruned Positive Half of Round-4 Difference Polynomial for `CertSwapYZ`

Pre-evaluates `pruneTerms` on `h₄(y, z, x)` over `0 < x < y < z`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Farkas infeasibility witness for pruning `0 < x - y` on `0 < x < y < z`. -/
@[expose] def yz_fk4 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, (-1), 0⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 < x - z` on `0 < x < y < z`. -/
@[expose] def yz_fk6 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, (-1)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Farkas infeasibility witness for pruning `0 < x - 2y` on `0 < x < y < z`. -/
@[expose] def yz_fk9 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, (-2), 0⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ x - 8y` on `0 < x < y < z`. -/
@[expose] def yz_fk17 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-8), 0⟩), (7, .pos ⟨1, 0, 0⟩), (8, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 < x - 4y` on `0 < x < y < z`. -/
@[expose] def yz_fk18 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, (-4), 0⟩), (3, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ 3x - 4y` on `0 < x < y < z`. -/
@[expose] def yz_fk19 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-4), 0⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ 2x - 4y` on `0 < x < y < z`. -/
@[expose] def yz_fk20 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-4), 0⟩), (2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ x - 3y - z` on `0 < x < y < z`. -/
@[expose] def yz_fk21 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-3), (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 < x - y - z` on `0 < x < y < z`. -/
@[expose] def yz_fk22 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, (-1), (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ x + y - 3z` on `0 < x < y < z`. -/
@[expose] def yz_fk23 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ 5x - 6y` on `0 < x < y < z`. -/
@[expose] def yz_fk26 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-6), 0⟩), (1, .pos ⟨1, 0, 0⟩), (6, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 < 2x - 2y` on `0 < x < y < z`. -/
@[expose] def yz_fk27 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-2), 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 < 2x - 3z` on `0 < x < y < z`. -/
@[expose] def yz_fk29 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨2, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ 2x - 5y` on `0 < x < y < z`. -/
@[expose] def yz_fk31 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-5), 0⟩), (3, .pos ⟨1, 0, 0⟩), (5, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 < 2x - 3y` on `0 < x < y < z`. -/
@[expose] def yz_fk32 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-3), 0⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ 3x - 3y - z` on `0 < x < y < z`. -/
@[expose] def yz_fk33 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, (-3), (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ 3x - 2y - z` on `0 < x < y < z`. -/
@[expose] def yz_fk34 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-2), (-1)⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ y - 2z` on `0 < x < y < z`. -/
@[expose] def yz_fk35 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 1, (-2)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ -5x + y - z` on `0 < x < y < z`. -/
@[expose] def yz_fk36 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), 1, (-1)⟩), (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ 3x - y - 3z` on `0 < x < y < z`. -/
@[expose] def yz_fk38 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, (-1), (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ -x + 3y - 3z` on `0 < x < y < z`. -/
@[expose] def yz_fk41 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), 3, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ -2x + 2y - 3z` on `0 < x < y < z`. -/
@[expose] def yz_fk42 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-2), 2, (-3)⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ 3x - y - 2z` on `0 < x < y < z`. -/
@[expose] def yz_fk43 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-1), (-2)⟩), (3, .pos ⟨(-1), 1, 0⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Farkas infeasibility witness for pruning `0 ≤ -3x + y - 2z` on `0 < x < y < z`. -/
@[expose] def yz_fk44 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), 1, (-2)⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Farkas infeasibility witness for pruning `0 ≤ -7x + y - z` on `0 < x < y < z`. -/
@[expose] def yz_fk45 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, (-1)⟩), (7, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Cone atoms defining `0 < x < y < z`. -/
@[expose] def coneAtomsYZ : List LinAtom :=
  [.pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, (-1), 1⟩]

theorem coneAtomsYZ_holds {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    ∀ a ∈ coneAtomsYZ, a.holds x y z := by
  intro a ha
  simp only [coneAtomsYZ, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;>
    simp only [LinAtom.holds_pos, LinForm.eval_def, Int.cast_one, Int.cast_neg, Int.cast_zero] <;>
    linarith

/-- Unpruned symbolic polynomial for `h₄(y, z, x)`. -/
@[expose] def polyDiff4YZPosRaw : SymPoly :=
  (symRoundElim 4).subst ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩

/-- Defining equation for `polyDiff4YZPosRaw`. -/
lemma polyDiff4YZPosRaw_def :
    polyDiff4YZPosRaw = (symRoundElim 4).subst ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def pruneDiff4YZPos : List (Option (LinAtom × List (ℕ × LinAtom))) :=
  [
    none, some (.nonneg ⟨1, (-8), 0⟩, yz_fk17), some (.pos ⟨1, (-4), 0⟩, yz_fk18),
    some (.pos ⟨1, (-4), 0⟩, yz_fk18), none, none, none,
    some (.nonneg ⟨1, (-1), (-1)⟩, yz_fk10), none, some (.nonneg ⟨3, (-4), 0⟩, yz_fk19), none,
    some (.nonneg ⟨2, (-4), 0⟩, yz_fk20), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), none, none, none, none, none, none, none,
    some (.nonneg ⟨1, (-1), (-1)⟩, yz_fk10), none, none, none, none, none,
    some (.nonneg ⟨1, (-3), (-1)⟩, yz_fk21), some (.pos ⟨1, (-1), (-1)⟩, yz_fk22),
    some (.pos ⟨1, (-1), (-1)⟩, yz_fk22), none, none, none,
    some (.nonneg ⟨1, 1, (-3)⟩, yz_fk23), none, none, none,
    some (.nonneg ⟨2, 0, (-2)⟩, yz_fk24), none, some (.nonneg ⟨4, (-4), 0⟩, yz_fk25), none,
    some (.nonneg ⟨5, (-6), 0⟩, yz_fk26), none, none, none, none, none, none, none, none, none,
    some (.nonneg ⟨2, (-4), 0⟩, yz_fk20), some (.pos ⟨2, (-2), 0⟩, yz_fk27),
    some (.pos ⟨2, (-2), 0⟩, yz_fk27), none, none, none, none, none, none, none, none,
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6), none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), none, none, none, none,
    some (.pos ⟨(-1), 1, (-2)⟩, yz_fk28), some (.pos ⟨(-1), 1, (-2)⟩, yz_fk28),
    some (.pos ⟨2, 0, (-3)⟩, yz_fk29), some (.pos ⟨2, 0, (-3)⟩, yz_fk29), none, none, none,
    none, none, none, none, none, some (.pos ⟨(-3), 1, (-1)⟩, yz_fk30),
    some (.pos ⟨(-3), 1, (-1)⟩, yz_fk30), none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none,
    some (.nonneg ⟨2, (-4), 0⟩, yz_fk20), some (.pos ⟨2, (-2), 0⟩, yz_fk27),
    some (.pos ⟨2, (-2), 0⟩, yz_fk27), none, none, none, none, none, none, none, none, none,
    some (.nonneg ⟨2, (-5), 0⟩, yz_fk31), some (.pos ⟨2, (-3), 0⟩, yz_fk32),
    some (.pos ⟨2, (-3), 0⟩, yz_fk32), none, none, none,
    some (.nonneg ⟨3, (-3), (-1)⟩, yz_fk33), none, none, none,
    some (.nonneg ⟨4, (-4), 0⟩, yz_fk25), none, none, none, none, none, none, none, none,
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), none, none,
    none, some (.nonneg ⟨3, (-2), (-1)⟩, yz_fk34), none,
    some (.nonneg ⟨3, (-3), (-1)⟩, yz_fk33), none, none, none, none, none, none, none, none,
    none, none, none, none, some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def polyDiff4YZPosVal : SymPoly :=
  [
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 8, 0⟩,
        .pos ⟨0, (-7), 1⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨0, (-15), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 7, (-1)⟩,
        .pos ⟨0, (-6), 2⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨0, (-13), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 7, (-1)⟩,
        .pos ⟨0, (-6), 2⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨1, (-7), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩,
        .pos ⟨0, (-6), 2⟩, .pos ⟨1, 3, (-1)⟩, .nonneg ⟨0, (-10), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 4, 0⟩,
        .pos ⟨0, (-3), 1⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, (-7), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 4, 0⟩,
        .pos ⟨(-1), (-3), 1⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-1), (-7), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 6, (-2)⟩, .pos ⟨0, (-5), 3⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨0, (-11), 5⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 6, (-2)⟩, .pos ⟨0, (-5), 3⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨1, (-6), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 6, (-2)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, (-3), 1⟩, .nonneg ⟨0, (-8), 4⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 6, (-2)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, (-3), 1⟩, .nonneg ⟨1, (-9), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 5, (-3)⟩, .pos ⟨0, (-4), 4⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨0, (-9), 7⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 5, (-3)⟩, .pos ⟨0, (-4), 4⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨1, (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-4), 4⟩, .pos ⟨1, 2, (-2)⟩, .nonneg ⟨0, (-7), 5⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨(-1), 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨(-1), 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨3, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 3, (-1)⟩, .pos ⟨(-1), (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-1), (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, 3, (-1)⟩, .pos ⟨(-1), (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨2, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 4, 0⟩,
        .pos ⟨0, (-4), 2⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨0, (-8), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, 4, (-2)⟩, .pos ⟨0, (-4), 4⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨0, (-8), 6⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, 4, (-2)⟩, .pos ⟨0, (-4), 4⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨0, (-4), 4⟩, .pos ⟨1, 3, (-3)⟩, .nonneg ⟨0, (-6), 4⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨(-1), 1, 1⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨2, 2, (-2)⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨(-1), 1, 1⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨2, 2, (-2)⟩, .nonneg ⟨3, 1, (-3)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-1), (-3), 3⟩, .pos ⟨2, 2, (-2)⟩, .nonneg ⟨(-1), (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 4, 0⟩, .pos ⟨1, (-3), 1⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨3, (-7), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 4, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨3, (-2), 0⟩, .nonneg ⟨2, (-5), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 3, (-1)⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨3, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨2, 1, (-1)⟩, .nonneg ⟨1, (-4), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨2, 1, (-1)⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨3, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨7, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 2, 0⟩, .pos ⟨(-2), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-1), (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 2, 0⟩, .pos ⟨(-2), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨5, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 4, 0⟩,
        .pos ⟨(-1), (-3), 1⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-1), (-7), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-3), (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨3, 1, (-1)⟩, .nonneg ⟨(-2), (-4), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨3, 1, (-1)⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨6, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-3), (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨4, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨3, (-3), 1⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨7, (-7), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨3, (-3), 1⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨6, (-4), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨5, (-5), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨8, (-6), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), 3, (-1)⟩, .pos ⟨2, (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨5, (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), 3, (-1)⟩, .pos ⟨2, (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨2, (-2), 2⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨4, (-4), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨2, (-2), 2⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨8, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨6, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨2, (-2), 1⟩, .pos ⟨3, (-1), 0⟩, .nonneg ⟨6, (-6), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨2, (-2), 1⟩, .pos ⟨3, (-1), 0⟩, .nonneg ⟨7, (-5), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨5, (-3), 0⟩, .nonneg ⟨4, (-4), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨5, (-3), 0⟩, .nonneg ⟨9, (-7), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-2), 2, (-1)⟩, .pos ⟨0, 0, 2⟩, .pos ⟨3, (-1), 0⟩, .nonneg ⟨2, (-2), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-2), 2, (-1)⟩, .pos ⟨0, 0, 2⟩, .pos ⟨3, (-1), 0⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨2, (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨5, (-3), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-5), 3, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨6, (-2), 0⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-5), 3, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨6, (-2), 0⟩, .nonneg ⟨11, (-5), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-3), 1, 1⟩, .pos ⟨6, (-2), 0⟩, .nonneg ⟨(-1), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-3), 1, 1⟩, .pos ⟨6, (-2), 0⟩, .nonneg ⟨8, (-4), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 2⟩, .pos ⟨2, 0, (-1)⟩, .nonneg ⟨3, (-3), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨1, (-1), 2⟩, .pos ⟨2, 0, (-1)⟩, .nonneg ⟨4, (-2), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨2, (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨5, (-3), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨0, 0, 2⟩, .pos ⟨4, 0, (-2)⟩, .nonneg ⟨3, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨0, 0, 2⟩, .pos ⟨4, 0, (-2)⟩, .nonneg ⟨7, (-1), (-3)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 3⟩, .pos ⟨4, 0, (-2)⟩, .nonneg ⟨(-1), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 3⟩, .pos ⟨4, 0, (-2)⟩, .nonneg ⟨5, (-1), (-2)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 2, 0⟩,
        .pos ⟨3, (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨9, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 2, 0⟩,
        .pos ⟨3, (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨10, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 2, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨7, (-1), 0⟩, .nonneg ⟨6, (-2), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 2, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨7, (-1), 0⟩, .nonneg ⟨13, (-3), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩,
        .pos ⟨0, 0, 2⟩, .pos ⟨4, 0, (-1)⟩, .nonneg ⟨3, (-1), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩,
        .pos ⟨0, 0, 2⟩, .pos ⟨4, 0, (-1)⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-7), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨7, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-7), 1, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨15, (-1), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩,
        .pos ⟨(-4), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨(-1), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 1, 0⟩,
        .pos ⟨(-4), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨11, (-1), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨6, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨5, (-1), 0⟩, .nonneg ⟨0, (-2), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨5, (-1), 0⟩, .nonneg ⟨7, (-3), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 2⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-5), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 2⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨3, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨(-4), 0, 2⟩, .pos ⟨6, 0, (-1)⟩, .nonneg ⟨(-3), (-1), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨(-4), 0, 2⟩, .pos ⟨6, 0, (-1)⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-5), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨3, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-5), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨13, (-1), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨(-6), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨(-5), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨(-6), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨9, (-1), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 4, 0⟩,
        .pos ⟨(-1), (-3), 1⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-1), (-7), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-3), (-5), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨3, 1, (-1)⟩, .nonneg ⟨(-2), (-4), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨3, 1, (-1)⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨6, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-3), (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨4, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 4, 0⟩,
        .pos ⟨(-1), (-2), 1⟩, .pos ⟨2, (-1), 0⟩, .nonneg ⟨(-1), (-6), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨1, 2, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, (-1), 0⟩, .nonneg ⟨(-3), (-2), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨1, 2, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, (-1), 0⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨(-2), (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-2), 3, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-2), 3, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨6, (-5), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨(-3), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨(-3), (-1), 3⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-5), (-3), 5⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨(-3), (-1), 3⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨0, (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨(-4), (-2), 4⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨(-1), (-3), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨3, 1, (-3)⟩, .pos ⟨(-4), 0, 4⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-7), (-1), 7⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨3, 1, (-3)⟩, .pos ⟨(-4), 0, 4⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-1), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 4⟩, .pos ⟨4, 0, (-2)⟩, .nonneg ⟨(-5), (-1), 5⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 4⟩, .pos ⟨4, 0, (-2)⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 2⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-5), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨(-4), 0, 2⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨3, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-2), (-1), 2⟩, .pos ⟨3, 0, (-1)⟩, .nonneg ⟨(-2), (-3), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨(-2), (-2), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨2, 1, (-2)⟩, .pos ⟨(-4), 0, 4⟩, .pos ⟨3, 0, (-1)⟩, .nonneg ⟨(-6), (-1), 6⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨2, 1, (-2)⟩, .pos ⟨(-4), 0, 4⟩, .pos ⟨3, 0, (-1)⟩, .nonneg ⟨1, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨5, 0, (-3)⟩, .nonneg ⟨(-4), (-1), 4⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨5, 0, (-3)⟩, .nonneg ⟨5, (-1), (-3)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨6, 0, (-2)⟩, .nonneg ⟨1, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨6, 0, (-2)⟩, .nonneg ⟨9, (-1), (-3)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-5), 0, 3⟩, .pos ⟨6, 0, (-2)⟩, .nonneg ⟨(-5), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-5), 0, 3⟩, .pos ⟨6, 0, (-2)⟩, .nonneg ⟨6, (-1), (-2)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨8, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨6, (-1), 0⟩, .nonneg ⟨3, (-2), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨6, (-1), 0⟩, .nonneg ⟨10, (-3), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨5, 0, (-1)⟩, .nonneg ⟨0, (-1), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 1, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨5, 0, (-1)⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-6), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨5, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-6), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨14, (-1), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 1, 0⟩, .pos ⟨(-5), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨(-3), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 1, 0⟩, .pos ⟨(-5), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨10, (-1), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-3), (-3), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨4, (-2), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-3), 0, 1⟩, .pos ⟨4, (-1), 0⟩, .nonneg ⟨(-3), (-2), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨(-3), 0, 1⟩, .pos ⟨4, (-1), 0⟩, .nonneg ⟨4, (-3), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨3, 1, (-1)⟩,
        .pos ⟨(-6), 0, 2⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-9), (-1), 3⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨3, 1, (-1)⟩,
        .pos ⟨(-6), 0, 2⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨1, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-6), 0, 2⟩, .pos ⟨7, 0, (-1)⟩, .nonneg ⟨(-6), (-1), 2⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-6), 0, 2⟩, .pos ⟨7, 0, (-1)⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 1, 0⟩,
        .pos ⟨(-3), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨1, (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 1, 0⟩,
        .pos ⟨(-3), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨12, (-1), 0⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-7), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨(-7), (-1), 1⟩
      ],
      1⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨(-7), 0, 1⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨8, (-1), 0⟩
      ],
      1⟩
  ]

/-- Exposed structural boolean equality on lists of `LinAtom`. -/
@[expose] def atomsBeqYZ : List LinAtom → List LinAtom → Bool
  | [], [] => true
  | a₁ :: l₁, a₂ :: l₂ => a₁.beq a₂ && atomsBeqYZ l₁ l₂
  | _, _ => false

private lemma atomsBeqYZ_eq : ∀ l₁ l₂ : List LinAtom, atomsBeqYZ l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | a₁ :: l₁, a₂ :: l₂, h => by
    simp only [atomsBeqYZ, Bool.and_eq_true] at h
    have ha : a₁ = a₂ := (LinAtom.beq_iff a₁ a₂).mp h.1
    rw [ha, atomsBeqYZ_eq l₁ l₂ h.2]
  | [], _ :: _, h => by simp [atomsBeqYZ] at h
  | _ :: _, [], h => by simp [atomsBeqYZ] at h

/-- Exposed structural boolean equality on `SymPoly`. -/
@[expose] def symPolyBeqYZ : SymPoly → SymPoly → Bool
  | [], [] => true
  | t₁ :: P₁, t₂ :: P₂ =>
      atomsBeqYZ t₁.conds t₂.conds && decide (t₁.val = t₂.val) && symPolyBeqYZ P₁ P₂
  | _, _ => false

theorem symPolyBeqYZ_eq : ∀ P₁ P₂ : SymPoly, symPolyBeqYZ P₁ P₂ = true → P₁ = P₂
  | [], [], _ => rfl
  | t₁ :: P₁, t₂ :: P₂, h => by
    simp only [symPolyBeqYZ, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht : t₁ = t₂ := by
      cases t₁; cases t₂
      simp only [SymTerm.mk.injEq]
      exact ⟨atomsBeqYZ_eq _ _ h.1.1, h.1.2⟩
    rw [ht, symPolyBeqYZ_eq P₁ P₂ h.2]
  | [], _ :: _, h => by simp [symPolyBeqYZ] at h
  | _ :: _, [], h => by simp [symPolyBeqYZ] at h

private def yzPosBranch (i : Fin 6) : SymPoly :=
  let cs : List LinAtom := [.pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩]
  let prev := symRoundElimScaled 3 (216 / 6)
  let raw := match i with
    | 0 => (prev.subst ⟨2, 0, 0⟩ ⟨-1, 1, 0⟩ ⟨0, 0, 1⟩).guard cs
    | 1 => (prev.subst ⟨2, 0, 0⟩ ⟨0, 1, 0⟩ ⟨-1, 0, 1⟩).guard cs
    | 2 => (prev.subst ⟨1, -1, 0⟩ ⟨0, 2, 0⟩ ⟨0, 0, 1⟩).guard cs
    | 3 => (prev.subst ⟨1, 0, 0⟩ ⟨0, 2, 0⟩ ⟨0, -1, 1⟩).guard cs
    | 4 => (prev.subst ⟨1, 0, -1⟩ ⟨0, 1, 0⟩ ⟨0, 0, 2⟩).guard cs
    | 5 => (prev.subst ⟨1, 0, 0⟩ ⟨0, 1, -1⟩ ⟨0, 0, 2⟩).guard cs
  raw.subst ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩

private lemma polyDiff4YZPosRaw_eq_branches :
    polyDiff4YZPosRaw =
      yzPosBranch 0 ++ (yzPosBranch 1 ++ (yzPosBranch 2 ++
        (yzPosBranch 3 ++ (yzPosBranch 4 ++ yzPosBranch 5)))) := by
  rw [polyDiff4YZPosRaw_def, symRoundElim_def, symRoundElimScaled_succ_succ]
  simp only [SymPoly.add_def, SymPoly.guard_def, SymPoly.subst_def, List.map_append,
    List.append_assoc, yzPosBranch]

private lemma list_decomp_432_yz {α : Type*} (l : List α) :
    l.take 72 ++ ((l.drop 72).take 72 ++ ((l.drop 144).take 72 ++
      ((l.drop 216).take 72 ++ ((l.drop 288).take 72 ++ l.drop 360)))) = l := by
  have d4 : (l.drop 288).drop 72 = l.drop 360 := by simp [List.drop_drop]
  have d3 : (l.drop 216).drop 72 = l.drop 288 := by simp [List.drop_drop]
  have d2 : (l.drop 144).drop 72 = l.drop 216 := by simp [List.drop_drop]
  have d1 : (l.drop 72).drop 72 = l.drop 144 := by simp [List.drop_drop]
  rw [← d4, List.take_append_drop, ← d3, List.take_append_drop,
    ← d2, List.take_append_drop, ← d1, List.take_append_drop, List.take_append_drop]

private lemma list_decomp_yz_pos_val {α : Type*} (l : List α) :
    l.take 43 ++ ([] ++ ([] ++
      ([] ++ ((l.drop 43).take 54 ++ l.drop 97)))) = l := by
  have d1 : (l.drop 43).drop 54 = l.drop 97 := by simp [List.drop_drop]
  simp only [List.nil_append]
  rw [← d1, List.take_append_drop, List.take_append_drop]

theorem pruneDiff4YZPos_length :
    pruneDiff4YZPos.length = polyDiff4YZPosRaw.length := by
  rw [polyDiff4YZPosRaw_eq_branches, ← list_decomp_432_yz pruneDiff4YZPos]
  simp only [List.length_append]
  have h1 : (pruneDiff4YZPos.take 72).length = (yzPosBranch 0).length := by decide
  have h2 : ((pruneDiff4YZPos.drop 72).take 72).length = (yzPosBranch 1).length := by decide
  have h3 : ((pruneDiff4YZPos.drop 144).take 72).length = (yzPosBranch 2).length := by decide
  have h4 : ((pruneDiff4YZPos.drop 216).take 72).length = (yzPosBranch 3).length := by decide
  have h5 : ((pruneDiff4YZPos.drop 288).take 72).length = (yzPosBranch 4).length := by decide
  have h6 : (pruneDiff4YZPos.drop 360).length = (yzPosBranch 5).length := by decide
  omega

theorem pruneDiff4YZPos_eq :
    pruneTerms coneAtomsYZ polyDiff4YZPosRaw pruneDiff4YZPos = polyDiff4YZPosVal := by
  rw [polyDiff4YZPosRaw_eq_branches, ← list_decomp_432_yz pruneDiff4YZPos,
    ← list_decomp_yz_pos_val polyDiff4YZPosVal,
    pruneTerms_append coneAtomsYZ (yzPosBranch 0) _ _ _ (by decide),
    pruneTerms_append coneAtomsYZ (yzPosBranch 1) _ _ _ (by decide),
    pruneTerms_append coneAtomsYZ (yzPosBranch 2) _ _ _ (by decide),
    pruneTerms_append coneAtomsYZ (yzPosBranch 3) _ _ _ (by decide),
    pruneTerms_append coneAtomsYZ (yzPosBranch 4) _ _ _ (by decide)]
  refine congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) ?_
  exact congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) (symPolyBeqYZ_eq _ _ (by decide))

end Papers.arxiv_2410_15329

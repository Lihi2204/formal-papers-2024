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

public import Papers.arxiv_2410_15329.CertXYPart22
public import Papers.arxiv_2410_15329.CertXYPolyPos

/-!
# Pruned Negative Half of Round-4 Difference Polynomial for `CertSwapXY`

Pre-evaluates `pruneTerms` on `-h₄(y, x, z)` over `0 < x < y < z`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Unpruned symbolic polynomial for `-h₄(y, x, z)`. -/
@[expose] def polyDiff4XYNegRaw : SymPoly :=
  ((symRoundElim 4).subst ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 1⟩).scale (-1)

/-- Defining equation for `polyDiff4XYNegRaw`. -/
lemma polyDiff4XYNegRaw_def :
    polyDiff4XYNegRaw =
      ((symRoundElim 4).subst ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 1⟩).scale (-1) := rfl

/-- Unpruned symbolic polynomial for `h₄(x, y, z) - h₄(y, x, z)`. -/
@[expose] def polyDiff4XYRaw : SymPoly :=
  polyDiff4XYPosRaw ++ polyDiff4XYNegRaw

/-- Defining equation for `polyDiff4XYRaw`. -/
lemma polyDiff4XYRaw_def : polyDiff4XYRaw = polyDiff4XYPosRaw ++ polyDiff4XYNegRaw := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def pruneDiff4XYNeg : List (Option (LinAtom × List (ℕ × LinAtom))) :=
  [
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
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-4), 0⟩, xy_fk20), some (.pos ⟨1, (-4), 0⟩, xy_fk20),
    some (.nonneg ⟨1, (-8), 0⟩, xy_fk22), none, some (.nonneg ⟨3, (-4), 0⟩, xy_fk23), none,
    some (.nonneg ⟨2, (-4), 0⟩, xy_fk24), none, none, none,
    some (.nonneg ⟨1, (-1), (-1)⟩, xy_fk10), none, some (.nonneg ⟨5, (-6), 0⟩, xy_fk25), none,
    some (.nonneg ⟨4, (-4), 0⟩, xy_fk26), none, none, none, none, none, none, none, none, none,
    some (.pos ⟨2, (-2), 0⟩, xy_fk17), some (.pos ⟨2, (-2), 0⟩, xy_fk17),
    some (.nonneg ⟨2, (-4), 0⟩, xy_fk24), none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none,
    some (.nonneg ⟨1, (-1), (-1)⟩, xy_fk10), none, some (.pos ⟨1, (-1), (-1)⟩, xy_fk21),
    some (.pos ⟨1, (-1), (-1)⟩, xy_fk21), some (.nonneg ⟨1, (-3), (-1)⟩, xy_fk27), none, none,
    none, some (.nonneg ⟨2, 0, (-2)⟩, xy_fk28), none, none, none,
    some (.nonneg ⟨1, 1, (-3)⟩, xy_fk19), none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, some (.pos ⟨(-3), 1, (-1)⟩, xy_fk12),
    some (.pos ⟨(-3), 1, (-1)⟩, xy_fk12), none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), none, none, none, none, none, none, none, none,
    some (.pos ⟨(-1), 1, (-2)⟩, xy_fk15), some (.pos ⟨(-1), 1, (-2)⟩, xy_fk15),
    some (.pos ⟨2, 0, (-3)⟩, xy_fk14), some (.pos ⟨2, 0, (-3)⟩, xy_fk14),
    some (.pos ⟨2, (-3), 0⟩, xy_fk16), some (.pos ⟨2, (-3), 0⟩, xy_fk16),
    some (.nonneg ⟨2, (-5), 0⟩, xy_fk29), none, none, none,
    some (.nonneg ⟨4, (-4), 0⟩, xy_fk26), none, none, none,
    some (.nonneg ⟨3, (-3), (-1)⟩, xy_fk30), none, some (.pos ⟨2, (-2), 0⟩, xy_fk17),
    some (.pos ⟨2, (-2), 0⟩, xy_fk17), some (.nonneg ⟨2, (-4), 0⟩, xy_fk24), none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), none, none, none,
    none, none, none, some (.nonneg ⟨3, (-3), (-1)⟩, xy_fk30), none,
    some (.nonneg ⟨3, (-2), (-1)⟩, xy_fk31), none, none, none, none, none, none, none, none,
    none, some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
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
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def polyDiff4XYNegVal : SymPoly :=
  [
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 8, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-7), 1⟩, .nonneg ⟨0, (-15), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩,
        .pos ⟨(-1), 4, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .nonneg ⟨1, (-7), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-3), 1⟩, .nonneg ⟨(-1), (-7), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩,
        .pos ⟨0, 7, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-6), 2⟩, .nonneg ⟨1, (-7), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩,
        .pos ⟨0, 7, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-6), 2⟩, .nonneg ⟨0, (-13), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨0, (-6), 2⟩, .nonneg ⟨0, (-10), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-2), 4, 0⟩, .pos ⟨3, (-2), 0⟩, .pos ⟨0, (-1), 1⟩, .nonneg ⟨2, (-5), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-2), 4, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-3), 1⟩, .nonneg ⟨3, (-7), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-3), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .nonneg ⟨7, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-3), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .nonneg ⟨3, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-1), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), (-1), 1⟩, .nonneg ⟨5, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-1), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), (-1), 1⟩, .nonneg ⟨(-1), (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-1), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨3, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-1), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨1, (-5), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 1, (-1)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-1), 1⟩,
        .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 1, (-1)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨1, (-4), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 4, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-3), 1⟩, .nonneg ⟨(-1), (-7), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨6, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨4, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨(-3), (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-3), (-5), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨3, 1, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨3, 1, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-2), (-4), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 6, (-2)⟩, .pos ⟨1, (-3), 1⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨1, (-9), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 6, (-2)⟩, .pos ⟨1, (-3), 1⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨0, (-8), 4⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 6, (-2)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-5), 3⟩, .nonneg ⟨1, (-6), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 6, (-2)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-5), 3⟩, .nonneg ⟨0, (-11), 5⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨(-1), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨3, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨(-1), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨1, (-5), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-2), 2⟩, .nonneg ⟨2, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-2), 2⟩, .nonneg ⟨(-1), (-5), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 5, (-3)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨1, (-5), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 5, (-3)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨0, (-9), 7⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 2, (-2)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨0, (-7), 5⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 4, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-4), 2⟩, .nonneg ⟨0, (-8), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨(-1), 1, 1⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨3, 1, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨(-1), 1, 1⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨0, (-2), 2⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨(-1), (-3), 3⟩, .nonneg ⟨(-1), (-5), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 4, (-2)⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 4, (-2)⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨0, (-8), 6⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨0, (-2), 2⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨1, 3, (-3)⟩, .pos ⟨0, (-4), 4⟩, .nonneg ⟨0, (-6), 4⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨5, (-3), 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨9, (-7), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨5, (-3), 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨4, (-4), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨2, (-2), 1⟩, .nonneg ⟨7, (-5), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨2, (-2), 1⟩, .nonneg ⟨6, (-6), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-5), 3, 0⟩, .pos ⟨6, (-2), 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨11, (-5), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-5), 3, 0⟩, .pos ⟨6, (-2), 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨6, (-2), 0⟩, .pos ⟨(-3), 1, 1⟩, .nonneg ⟨8, (-4), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨6, (-2), 0⟩, .pos ⟨(-3), 1, 1⟩, .nonneg ⟨(-1), (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-2), 2, (-1)⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-2), 2, (-1)⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨2, (-2), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨5, (-3), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨2, (-2), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨4, (-2), 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨8, (-6), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨4, (-2), 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨5, (-5), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨3, (-3), 1⟩, .nonneg ⟨6, (-4), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨3, (-3), 1⟩, .nonneg ⟨7, (-7), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨8, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨6, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-3), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨2, (-2), 2⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-3), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨2, (-2), 2⟩, .nonneg ⟨5, (-5), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, (-2), 2⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, (-2), 2⟩, .nonneg ⟨4, (-4), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-6), 2, 0⟩,
        .pos ⟨7, (-1), 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨13, (-3), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-6), 2, 0⟩,
        .pos ⟨7, (-1), 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨6, (-2), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-6), 2, 0⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨3, (-1), 1⟩, .nonneg ⟨10, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-6), 2, 0⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨3, (-1), 1⟩, .nonneg ⟨9, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-7), 1, 0⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨15, (-1), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-7), 1, 0⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨0, 0, 1⟩, .nonneg ⟨7, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨(-4), 0, 1⟩, .nonneg ⟨11, (-1), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨(-4), 0, 1⟩, .nonneg ⟨(-1), (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩,
        .pos ⟨4, 0, (-1)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩,
        .pos ⟨4, 0, (-1)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨3, (-1), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨5, (-1), 0⟩, .pos ⟨(-2), 0, 1⟩, .nonneg ⟨7, (-3), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨5, (-1), 0⟩, .pos ⟨(-2), 0, 1⟩, .nonneg ⟨0, (-2), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨6, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-5), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .nonneg ⟨13, (-1), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-5), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .nonneg ⟨3, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-6), 0, 1⟩, .nonneg ⟨9, (-1), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-6), 0, 1⟩, .nonneg ⟨(-5), (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨3, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨(-5), (-1), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨6, 0, (-1)⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-2), 0, 1⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨6, 0, (-1)⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨(-3), (-1), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨5, (-3), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨2, (-2), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨1, (-1), 2⟩, .nonneg ⟨4, (-2), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨1, (-1), 2⟩, .nonneg ⟨3, (-3), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨4, 0, (-2)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨7, (-1), (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨4, 0, (-2)⟩, .pos ⟨0, 0, 2⟩, .nonneg ⟨3, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, (-2)⟩, .pos ⟨(-2), 0, 3⟩, .nonneg ⟨5, (-1), (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, (-2)⟩, .pos ⟨(-2), 0, 3⟩, .nonneg ⟨(-1), (-1), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨0, 4, 0⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-1), (-2), 1⟩, .nonneg ⟨(-1), (-6), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-2), 3, 0⟩, .pos ⟨4, (-2), 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨6, (-5), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-2), 3, 0⟩, .pos ⟨4, (-2), 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨4, (-2), 0⟩, .pos ⟨(-3), 1, 1⟩, .nonneg ⟨(-3), (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨1, 2, (-1)⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨1, 2, (-1)⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-3), (-2), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-2), (-2), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 4, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-3), 1⟩, .nonneg ⟨(-1), (-7), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨6, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨4, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨(-3), (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨1, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨1, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-3), (-5), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨3, 1, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨3, 1, (-1)⟩, .pos ⟨(-2), (-2), 2⟩, .nonneg ⟨(-2), (-4), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨6, (-1), 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨10, (-3), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨6, (-1), 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨3, (-2), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨8, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-4), 2, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨5, (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-6), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨14, (-1), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-6), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .nonneg ⟨5, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-2), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-5), 0, 1⟩, .nonneg ⟨10, (-1), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-2), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-5), 0, 1⟩, .nonneg ⟨(-3), (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-2), 1, 0⟩, .pos ⟨5, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-1), 0, 1⟩,
        .pos ⟨(-2), 1, 0⟩, .pos ⟨5, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨0, (-1), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨4, (-1), 0⟩, .pos ⟨(-3), 0, 1⟩, .nonneg ⟨4, (-3), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨4, (-1), 0⟩, .pos ⟨(-3), 0, 1⟩, .nonneg ⟨(-3), (-2), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨4, (-2), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨4, 0, 0⟩, .pos ⟨(-3), (-1), 1⟩, .nonneg ⟨(-3), (-3), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨(-4), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .nonneg ⟨12, (-1), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨(-4), 1, 0⟩, .pos ⟨8, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .nonneg ⟨1, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨(-7), 0, 1⟩, .nonneg ⟨8, (-1), 0⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨8, 0, 0⟩, .pos ⟨(-7), 0, 1⟩, .nonneg ⟨(-7), (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨3, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 0, 2⟩, .nonneg ⟨1, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨3, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 0, 2⟩, .nonneg ⟨(-9), (-1), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨7, 0, (-1)⟩, .pos ⟨(-6), 0, 2⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨7, 0, (-1)⟩, .pos ⟨(-6), 0, 2⟩, .nonneg ⟨(-6), (-1), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-1), (-3), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-4), (-2), 4⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-3), (-1), 3⟩, .nonneg ⟨0, (-2), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨2, 2, (-2)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-3), (-1), 3⟩, .nonneg ⟨(-5), (-3), 5⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨3, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 0, 2⟩, .nonneg ⟨(-5), (-1), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨3, 1, (-3)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-1), (-1), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨3, 1, (-3)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-7), (-1), 7⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, (-2)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, (-2)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-5), (-1), 5⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨(-2), (-2), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), (-1), 2⟩, .nonneg ⟨(-2), (-3), 2⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨6, 0, (-2)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨9, (-1), (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨6, 0, (-2)⟩, .pos ⟨(-2), 0, 2⟩, .nonneg ⟨1, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨6, 0, (-2)⟩, .pos ⟨(-5), 0, 3⟩, .nonneg ⟨6, (-1), (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨6, 0, (-2)⟩, .pos ⟨(-5), 0, 3⟩, .nonneg ⟨(-5), (-1), 3⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨2, 1, (-2)⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨1, (-1), 1⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨2, 1, (-2)⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-6), (-1), 6⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨5, 0, (-3)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨5, (-1), (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩, .pos ⟨(-2), 0, 2⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨5, 0, (-3)⟩, .pos ⟨(-4), 0, 4⟩, .nonneg ⟨(-4), (-1), 4⟩
      ],
      (-1)⟩
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def polyDiff4XYVal : SymPoly :=
  polyDiff4XYPosVal ++ polyDiff4XYNegVal

private def xyNegBranch (i : Fin 6) : SymPoly :=
  let cs : List LinAtom := [.pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩]
  let prev := symRoundElimScaled 3 (216 / 6)
  let raw := match i with
    | 0 => (prev.subst ⟨2, 0, 0⟩ ⟨-1, 1, 0⟩ ⟨0, 0, 1⟩).guard cs
    | 1 => (prev.subst ⟨2, 0, 0⟩ ⟨0, 1, 0⟩ ⟨-1, 0, 1⟩).guard cs
    | 2 => (prev.subst ⟨1, -1, 0⟩ ⟨0, 2, 0⟩ ⟨0, 0, 1⟩).guard cs
    | 3 => (prev.subst ⟨1, 0, 0⟩ ⟨0, 2, 0⟩ ⟨0, -1, 1⟩).guard cs
    | 4 => (prev.subst ⟨1, 0, -1⟩ ⟨0, 1, 0⟩ ⟨0, 0, 2⟩).guard cs
    | 5 => (prev.subst ⟨1, 0, 0⟩ ⟨0, 1, -1⟩ ⟨0, 0, 2⟩).guard cs
  (raw.subst ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 1⟩).scale (-1)

private lemma polyDiff4XYNegRaw_eq_branches :
    polyDiff4XYNegRaw =
      xyNegBranch 0 ++ (xyNegBranch 1 ++ (xyNegBranch 2 ++
        (xyNegBranch 3 ++ (xyNegBranch 4 ++ xyNegBranch 5)))) := by
  rw [polyDiff4XYNegRaw_def, symRoundElim_def, symRoundElimScaled_succ_succ]
  simp only [SymPoly.add_def, SymPoly.guard_def, SymPoly.subst_def, SymPoly.scale_def,
    List.map_append, List.append_assoc, xyNegBranch]

private lemma list_decomp_432_neg {α : Type*} (l : List α) :
    l.take 72 ++ ((l.drop 72).take 72 ++ ((l.drop 144).take 72 ++
      ((l.drop 216).take 72 ++ ((l.drop 288).take 72 ++ l.drop 360)))) = l := by
  have d4 : (l.drop 288).drop 72 = l.drop 360 := by simp [List.drop_drop]
  have d3 : (l.drop 216).drop 72 = l.drop 288 := by simp [List.drop_drop]
  have d2 : (l.drop 144).drop 72 = l.drop 216 := by simp [List.drop_drop]
  have d1 : (l.drop 72).drop 72 = l.drop 144 := by simp [List.drop_drop]
  rw [← d4, List.take_append_drop, ← d3, List.take_append_drop,
    ← d2, List.take_append_drop, ← d1, List.take_append_drop, List.take_append_drop]

private lemma list_decomp_xy_neg_val {α : Type*} (l : List α) :
    [] ++ (l.take 43 ++ ((l.drop 43).take 54 ++
      ((l.drop 97).take 58 ++ ([] ++ l.drop 155)))) = l := by
  have d2 : (l.drop 43).drop 54 = l.drop 97 := by simp [List.drop_drop]
  have d1 : (l.drop 97).drop 58 = l.drop 155 := by simp [List.drop_drop]
  simp only [List.nil_append]
  rw [← d1, List.take_append_drop, ← d2, List.take_append_drop, List.take_append_drop]

theorem pruneDiff4XYNeg_eq :
    pruneTerms coneAtoms polyDiff4XYNegRaw pruneDiff4XYNeg = polyDiff4XYNegVal := by
  rw [polyDiff4XYNegRaw_eq_branches, ← list_decomp_432_neg pruneDiff4XYNeg,
    ← list_decomp_xy_neg_val polyDiff4XYNegVal,
    pruneTerms_append coneAtoms (xyNegBranch 0) _ _ _ (by decide),
    pruneTerms_append coneAtoms (xyNegBranch 1) _ _ _ (by decide),
    pruneTerms_append coneAtoms (xyNegBranch 2) _ _ _ (by decide),
    pruneTerms_append coneAtoms (xyNegBranch 3) _ _ _ (by decide),
    pruneTerms_append coneAtoms (xyNegBranch 4) _ _ _ (by decide)]
  refine congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) ?_
  exact congrArg₂ (· ++ ·) (symPolyBeqXY_eq _ _ (by decide)) (symPolyBeqXY_eq _ _ (by decide))

theorem pruneDiff4XY_eq :
    pruneTerms coneAtoms polyDiff4XYRaw (pruneDiff4XYPos ++ pruneDiff4XYNeg) =
      polyDiff4XYVal := by
  rw [polyDiff4XYRaw, pruneTerms_append coneAtoms polyDiff4XYPosRaw polyDiff4XYNegRaw
    pruneDiff4XYPos pruneDiff4XYNeg pruneDiff4XYPos_length, pruneDiff4XYPos_eq,
    pruneDiff4XYNeg_eq, polyDiff4XYVal]

end Papers.arxiv_2410_15329

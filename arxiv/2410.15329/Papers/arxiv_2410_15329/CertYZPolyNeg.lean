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

public import Papers.arxiv_2410_15329.CertYZPolyPos

/-!
# Pruned Negative Half of Round-4 Difference Polynomial for `CertSwapYZ`

Pre-evaluates `pruneTerms` on `-h₄(z, y, x)` over `0 < x < y < z`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Unpruned symbolic polynomial for `-h₄(z, y, x)`. -/
@[expose] def polyDiff4YZNegRaw : SymPoly :=
  (((symRoundElim 4).subst ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 1⟩).scale (-1)).subst
    ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩

/-- Defining equation for `polyDiff4YZNegRaw`. -/
lemma polyDiff4YZNegRaw_def :
    polyDiff4YZNegRaw =
      (((symRoundElim 4).subst ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 1⟩).scale (-1)).subst
        ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ := rfl

/-- Unpruned symbolic polynomial for `h₄(y, z, x) - h₄(z, y, x)`. -/
@[expose] def polyDiff4YZRaw : SymPoly :=
  polyDiff4YZPosRaw ++ polyDiff4YZNegRaw

/-- Defining equation for `polyDiff4YZRaw`. -/
lemma polyDiff4YZRaw_def : polyDiff4YZRaw = polyDiff4YZPosRaw ++ polyDiff4YZNegRaw := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def pruneDiff4YZNeg : List (Option (LinAtom × List (ℕ × LinAtom))) :=
  [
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
    none, none, none, some (.nonneg ⟨1, (-1), (-1)⟩, yz_fk10), none, none, none, none, none,
    none, none, none, none, none, some (.pos ⟨1, (-1), (-1)⟩, yz_fk22),
    some (.pos ⟨1, (-1), (-1)⟩, yz_fk22), none, none, none, none, none, none, none, none, none,
    none, some (.pos ⟨1, (-4), 0⟩, yz_fk18), some (.pos ⟨1, (-4), 0⟩, yz_fk18), none, none,
    none, none, some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9), none, none, none, none,
    none, none, some (.pos ⟨2, (-2), 0⟩, yz_fk27), some (.pos ⟨2, (-2), 0⟩, yz_fk27), none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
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
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4), none, none, none, none,
    none, none, none, none, none, none, some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), none, none, none, none, none, none, none, none, none,
    none, some (.nonneg ⟨(-1), 1, (-1)⟩, yz_fk7), none, none, none, none, none, none, none,
    some (.pos ⟨2, (-2), 0⟩, yz_fk27), some (.pos ⟨2, (-2), 0⟩, yz_fk27), none, none, none,
    none, none, none, none, none, none, none, some (.pos ⟨2, (-3), 0⟩, yz_fk32),
    some (.pos ⟨2, (-3), 0⟩, yz_fk32), none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, some (.nonneg ⟨(-1), 1, (-1)⟩, yz_fk7), none,
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.nonneg ⟨0, 1, (-2)⟩, yz_fk35), none, none, none, none, none, none, none,
    some (.nonneg ⟨(-5), 1, (-1)⟩, yz_fk36), none, some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-2)⟩, yz_fk28),
    some (.pos ⟨(-1), 1, (-2)⟩, yz_fk28), some (.pos ⟨2, 0, (-3)⟩, yz_fk29),
    some (.pos ⟨2, 0, (-3)⟩, yz_fk29), none, some (.nonneg ⟨1, 1, (-3)⟩, yz_fk23),
    some (.nonneg ⟨(-2), 2, (-2)⟩, yz_fk37), some (.nonneg ⟨3, (-1), (-3)⟩, yz_fk38),
    some (.nonneg ⟨1, 1, (-3)⟩, yz_fk23), none, some (.nonneg ⟨(-3), 1, (-1)⟩, yz_fk16),
    some (.nonneg ⟨4, 0, (-4)⟩, yz_fk39), none, some (.nonneg ⟨0, 2, (-2)⟩, yz_fk40), none,
    some (.nonneg ⟨(-1), 3, (-3)⟩, yz_fk41), none, none, none, none, none, none, none, none,
    some (.nonneg ⟨(-2), 2, (-3)⟩, yz_fk42), some (.nonneg ⟨3, (-1), (-2)⟩, yz_fk43),
    some (.nonneg ⟨(-2), 2, (-2)⟩, yz_fk37), some (.nonneg ⟨3, (-1), (-3)⟩, yz_fk38), none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, some (.nonneg ⟨(-3), 1, (-1)⟩, yz_fk16), none,
    some (.pos ⟨(-3), 1, (-1)⟩, yz_fk30), some (.pos ⟨(-3), 1, (-1)⟩, yz_fk30),
    some (.nonneg ⟨(-3), 1, (-2)⟩, yz_fk44), none, none, none, none, none, none, none,
    some (.nonneg ⟨(-7), 1, (-1)⟩, yz_fk45), none
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def polyDiff4YZNegVal : SymPoly :=
  [
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-4), 4⟩, .pos ⟨0, 5, (-3)⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨0, 9, (-7)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-4), 4⟩, .pos ⟨0, 5, (-3)⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨1, 4, (-4)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-4), 4⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 2, (-2)⟩, .nonneg ⟨0, 7, (-5)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-4), 4⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 2, (-2)⟩, .nonneg ⟨1, 6, (-6)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-5), 3⟩, .pos ⟨0, 6, (-2)⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨0, 11, (-5)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-5), 3⟩, .pos ⟨0, 6, (-2)⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨1, 5, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-2), 2⟩, .pos ⟨0, 6, (-2)⟩, .pos ⟨1, (-3), 1⟩, .nonneg ⟨0, 8, (-4)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨(-1), (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, 5, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨(-1), (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨3, 2, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-2), 2⟩, .pos ⟨(-1), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-1), 5, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 3, (-1)⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨0, (-2), 2⟩, .pos ⟨(-1), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨2, 2, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, (-4), 4⟩, .pos ⟨0, 4, (-2)⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨0, 8, (-6)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, (-4), 4⟩, .pos ⟨0, 4, (-2)⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨1, 5, (-5)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, (-4), 4⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 3, (-3)⟩, .nonneg ⟨0, 6, (-4)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, (-4), 4⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 3, (-3)⟩, .nonneg ⟨1, 7, (-7)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, (-4), 2⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨0, 8, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, (-4), 2⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨1, 5, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨(-1), (-3), 3⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 2, (-2)⟩, .nonneg ⟨1, 5, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨(-1), (-3), 3⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 2, (-2)⟩, .nonneg ⟨3, 5, (-5)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, (-2), 2⟩, .pos ⟨(-1), 1, 1⟩, .pos ⟨2, 2, (-2)⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨1, 1, (-1)⟩,
        .pos ⟨0, (-2), 2⟩, .pos ⟨(-1), 1, 1⟩, .pos ⟨2, 2, (-2)⟩, .nonneg ⟨2, 4, (-4)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-6), 2⟩,
        .pos ⟨0, 7, (-1)⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨0, 13, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-6), 2⟩,
        .pos ⟨0, 7, (-1)⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨1, 6, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-6), 2⟩,
        .pos ⟨0, 4, 0⟩, .pos ⟨1, 3, (-1)⟩, .nonneg ⟨0, 10, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-6), 2⟩,
        .pos ⟨0, 4, 0⟩, .pos ⟨1, 3, (-1)⟩, .nonneg ⟨1, 9, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-7), 1⟩,
        .pos ⟨0, 8, 0⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨0, 15, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-7), 1⟩,
        .pos ⟨0, 8, 0⟩, .pos ⟨1, 0, 0⟩, .nonneg ⟨1, 7, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨(-1), (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, 7, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩,
        .pos ⟨(-1), (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨3, 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩,
        .pos ⟨(-1), 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-1), 7, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-3), 1⟩,
        .pos ⟨(-1), 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨2, 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨1, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨3, 5, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨1, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨4, 2, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, 1, (-1)⟩, .nonneg ⟨2, 4, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, 1, (-1)⟩, .nonneg ⟨5, 3, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, 7, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨3, 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨3, 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨7, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨5, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, (-2), 2⟩, .pos ⟨(-1), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-1), 5, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, (-2), 2⟩, .pos ⟨(-1), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨2, 2, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, (-2), 2⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 1, (-1)⟩, .nonneg ⟨(-1), 4, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, (-2), 2⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 1, (-1)⟩, .nonneg ⟨2, 3, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, (-3), 1⟩, .pos ⟨(-2), 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-3), 7, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, (-3), 1⟩, .pos ⟨(-2), 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-2), 4, 0⟩, .pos ⟨3, (-2), 0⟩, .nonneg ⟨(-2), 5, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-2), 4, 0⟩, .pos ⟨3, (-2), 0⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨1, 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨6, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-3), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-3), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨0, 2, 0⟩,
        .pos ⟨1, 0, 0⟩, .pos ⟨0, (-1), 1⟩, .pos ⟨(-1), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨0, (-1), 1⟩, .pos ⟨(-3), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨4, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨3, 1, (-3)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨7, 1, (-7)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨3, 1, (-3)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨6, 0, (-4)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, (-2)⟩, .nonneg ⟨5, 1, (-5)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, (-2)⟩, .nonneg ⟨8, 0, (-6)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), (-1), 3⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨5, 3, (-5)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), (-1), 3⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨5, 1, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨4, 2, (-4)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨2, 2, (-2)⟩, .pos ⟨1, (-1), 1⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨5, 1, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-4), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨8, 0, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨2, 1, (-2)⟩, .pos ⟨3, 0, (-1)⟩, .nonneg ⟨6, 1, (-6)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨2, 1, (-2)⟩, .pos ⟨3, 0, (-1)⟩, .nonneg ⟨7, 0, (-5)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨0, 1, 0⟩, .pos ⟨5, 0, (-3)⟩, .nonneg ⟨4, 1, (-4)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-4), 0, 4⟩, .pos ⟨0, 1, 0⟩, .pos ⟨5, 0, (-3)⟩, .nonneg ⟨9, 0, (-7)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-2), (-1), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, 0, (-1)⟩, .nonneg ⟨2, 3, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-2), (-1), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, 0, (-1)⟩, .nonneg ⟨5, 1, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨2, 2, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨5, (-1), (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-5), 0, 3⟩, .pos ⟨0, 1, 0⟩, .pos ⟨6, 0, (-2)⟩, .nonneg ⟨5, 1, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-5), 0, 3⟩, .pos ⟨0, 1, 0⟩, .pos ⟨6, 0, (-2)⟩, .nonneg ⟨11, 0, (-5)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 1, 0⟩, .pos ⟨3, 0, (-1)⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨(-3), 1, 1⟩, .pos ⟨6, 0, (-2)⟩, .nonneg ⟨8, 0, (-4)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨1, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨3, 5, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨1, 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨4, 2, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, 1, (-1)⟩, .nonneg ⟨2, 4, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-2), (-2), 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, 1, (-1)⟩, .nonneg ⟨5, 3, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨1, 7, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-3), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨3, 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨3, 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨7, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨5, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 2, (-1)⟩, .pos ⟨2, (-1), 0⟩, .nonneg ⟨3, 2, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨1, 2, (-1)⟩, .pos ⟨2, (-1), 0⟩, .nonneg ⟨4, (-1), (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨2, 2, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨0, 2, 0⟩, .pos ⟨3, (-1), (-1)⟩, .nonneg ⟨5, (-1), (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-1), (-2), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨2, (-1), 0⟩, .nonneg ⟨1, 6, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-1), (-2), 1⟩, .pos ⟨0, 4, 0⟩, .pos ⟨2, (-1), 0⟩, .nonneg ⟨3, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨3, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨7, (-3), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 3, 0⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨2, (-1), 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 3, 0⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨5, (-2), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 0, 2⟩,
        .pos ⟨3, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨9, 1, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 0, 2⟩,
        .pos ⟨3, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨10, 0, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 0, 2⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨7, 0, (-1)⟩, .nonneg ⟨6, 1, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-6), 0, 2⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨7, 0, (-1)⟩, .nonneg ⟨13, 0, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨3, 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-3), (-1), 1⟩, .pos ⟨0, 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨7, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨4, (-1), 0⟩, .nonneg ⟨3, 2, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨0, 2, 0⟩, .pos ⟨4, (-1), 0⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-7), 0, 1⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨7, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-7), 0, 1⟩,
        .pos ⟨0, 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨15, 0, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-3), 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-3), 0, 1⟩,
        .pos ⟨(-4), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨11, 0, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 0, 2⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨5, 0, (-1)⟩, .nonneg ⟨7, 0, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨1, (-1), 1⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-5), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨1, (-1), 1⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨3, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨6, (-1), 0⟩, .nonneg ⟨(-3), 2, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨6, (-1), 0⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-5), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨3, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-5), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨13, 0, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨0, 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-1), 0, 1⟩, .pos ⟨(-2), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-1), 0, 1⟩, .pos ⟨(-6), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨9, 0, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨1, (-1), 2⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, (-1)⟩, .nonneg ⟨(-3), 3, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 2⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨2, 0, (-1)⟩,
        .pos ⟨(-2), 0, 3⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, (-2)⟩, .nonneg ⟨6, 0, (-5)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨2, (-2), 2⟩, .pos ⟨(-3), 3, (-1)⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-5), 5, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨2, (-2), 2⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨1, 1, (-1)⟩, .nonneg ⟨(-4), 4, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨3, (-3), 1⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-7), 7, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨3, (-3), 1⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨2, 0, 0⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, (-1), 1⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨(-5), 5, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, (-1), 1⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨4, (-2), 0⟩, .nonneg ⟨3, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨(-1), (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨5, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, (-1), 1⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-5), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨1, (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨2, 0, 0⟩,
        .pos ⟨1, (-1), 1⟩, .pos ⟨(-4), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨3, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨2, (-2), 1⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨3, (-1), 0⟩, .nonneg ⟨(-6), 6, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨2, (-2), 1⟩, .pos ⟨(-4), 4, 0⟩, .pos ⟨3, (-1), 0⟩, .nonneg ⟨1, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨5, (-3), 0⟩, .nonneg ⟨(-4), 4, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-4), 4, 0⟩, .pos ⟨5, (-3), 0⟩, .nonneg ⟨5, (-3), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨6, (-2), 0⟩, .nonneg ⟨1, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩,
        .pos ⟨(-3), 1, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨6, (-2), 0⟩, .nonneg ⟨9, (-3), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-5), 3, 0⟩, .pos ⟨6, (-2), 0⟩, .nonneg ⟨(-5), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨3, (-1), 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-5), 3, 0⟩, .pos ⟨6, (-2), 0⟩, .nonneg ⟨6, (-2), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨5, 1, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 0, 2⟩, .pos ⟨1, 1, (-1)⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨8, 0, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 0, 2⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨6, 0, (-1)⟩, .nonneg ⟨3, 1, (-2)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-4), 0, 2⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨6, 0, (-1)⟩, .nonneg ⟨10, 0, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-1), (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-1), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-1), (-1), 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨5, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨5, (-1), 0⟩, .nonneg ⟨0, 2, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 0, 1⟩, .pos ⟨(-2), 2, 0⟩, .pos ⟨5, (-1), 0⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-6), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨5, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-6), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨14, 0, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨(-2), 0, 1⟩, .pos ⟨(-1), 1, 0⟩, .pos ⟨4, 0, 0⟩,
        .pos ⟨(-2), 0, 1⟩, .pos ⟨(-5), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨10, 0, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 2⟩,
        .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, (-1)⟩, .nonneg ⟨4, 0, (-3)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨3, (-1), 1⟩,
        .pos ⟨(-6), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨(-9), 3, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨3, (-1), 1⟩,
        .pos ⟨(-6), 2, 0⟩, .pos ⟨4, 0, 0⟩, .nonneg ⟨1, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-6), 2, 0⟩, .pos ⟨7, (-1), 0⟩, .nonneg ⟨(-6), 2, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-6), 2, 0⟩, .pos ⟨7, (-1), 0⟩, .nonneg ⟨7, (-1), (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 0, 1⟩,
        .pos ⟨(-3), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨1, 1, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨(-4), 0, 1⟩,
        .pos ⟨(-3), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨12, 0, (-1)⟩
      ],
      (-1)⟩,
    ⟨[
        .pos ⟨0, 0, 1⟩, .pos ⟨0, 1, 0⟩, .pos ⟨1, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-1), 1, 0⟩,
        .pos ⟨2, 0, 0⟩, .pos ⟨0, 0, 1⟩, .pos ⟨(-3), 1, 0⟩, .pos ⟨4, 0, 0⟩, .pos ⟨0, 0, 1⟩,
        .pos ⟨(-7), 1, 0⟩, .pos ⟨8, 0, 0⟩, .nonneg ⟨8, 0, (-1)⟩
      ],
      (-1)⟩
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def polyDiff4YZVal : SymPoly :=
  polyDiff4YZPosVal ++ polyDiff4YZNegVal

private def yzNegBranch (i : Fin 6) : SymPoly :=
  let cs : List LinAtom := [.pos ⟨1, 0, 0⟩, .pos ⟨0, 1, 0⟩, .pos ⟨0, 0, 1⟩]
  let prev := symRoundElimScaled 3 (216 / 6)
  let raw := match i with
    | 0 => (prev.subst ⟨2, 0, 0⟩ ⟨-1, 1, 0⟩ ⟨0, 0, 1⟩).guard cs
    | 1 => (prev.subst ⟨2, 0, 0⟩ ⟨0, 1, 0⟩ ⟨-1, 0, 1⟩).guard cs
    | 2 => (prev.subst ⟨1, -1, 0⟩ ⟨0, 2, 0⟩ ⟨0, 0, 1⟩).guard cs
    | 3 => (prev.subst ⟨1, 0, 0⟩ ⟨0, 2, 0⟩ ⟨0, -1, 1⟩).guard cs
    | 4 => (prev.subst ⟨1, 0, -1⟩ ⟨0, 1, 0⟩ ⟨0, 0, 2⟩).guard cs
    | 5 => (prev.subst ⟨1, 0, 0⟩ ⟨0, 1, -1⟩ ⟨0, 0, 2⟩).guard cs
  (((raw.subst ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 1⟩).scale (-1)).subst
    ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩)

private lemma polyDiff4YZNegRaw_eq_branches :
    polyDiff4YZNegRaw =
      yzNegBranch 0 ++ (yzNegBranch 1 ++ (yzNegBranch 2 ++
        (yzNegBranch 3 ++ (yzNegBranch 4 ++ yzNegBranch 5)))) := by
  rw [polyDiff4YZNegRaw_def, symRoundElim_def, symRoundElimScaled_succ_succ]
  simp only [SymPoly.add_def, SymPoly.guard_def, SymPoly.subst_def, SymPoly.scale_def,
    List.map_append, List.append_assoc, yzNegBranch]

private lemma list_decomp_432_yz_neg {α : Type*} (l : List α) :
    l.take 72 ++ ((l.drop 72).take 72 ++ ((l.drop 144).take 72 ++
      ((l.drop 216).take 72 ++ ((l.drop 288).take 72 ++ l.drop 360)))) = l := by
  have d4 : (l.drop 288).drop 72 = l.drop 360 := by simp [List.drop_drop]
  have d3 : (l.drop 216).drop 72 = l.drop 288 := by simp [List.drop_drop]
  have d2 : (l.drop 144).drop 72 = l.drop 216 := by simp [List.drop_drop]
  have d1 : (l.drop 72).drop 72 = l.drop 144 := by simp [List.drop_drop]
  rw [← d4, List.take_append_drop, ← d3, List.take_append_drop,
    ← d2, List.take_append_drop, ← d1, List.take_append_drop, List.take_append_drop]

private lemma list_decomp_yz_neg_val {α : Type*} (l : List α) :
    [] ++ ([] ++ (l.take 53 ++
      ([] ++ ((l.drop 53).take 60 ++ l.drop 113)))) = l := by
  have d1 : (l.drop 53).drop 60 = l.drop 113 := by simp [List.drop_drop]
  simp only [List.nil_append]
  rw [← d1, List.take_append_drop, List.take_append_drop]

theorem pruneDiff4YZNeg_eq :
    pruneTerms coneAtomsYZ polyDiff4YZNegRaw pruneDiff4YZNeg = polyDiff4YZNegVal := by
  rw [polyDiff4YZNegRaw_eq_branches, ← list_decomp_432_yz_neg pruneDiff4YZNeg,
    ← list_decomp_yz_neg_val polyDiff4YZNegVal,
    pruneTerms_append coneAtomsYZ (yzNegBranch 0) _ _ _ (by decide),
    pruneTerms_append coneAtomsYZ (yzNegBranch 1) _ _ _ (by decide),
    pruneTerms_append coneAtomsYZ (yzNegBranch 2) _ _ _ (by decide),
    pruneTerms_append coneAtomsYZ (yzNegBranch 3) _ _ _ (by decide),
    pruneTerms_append coneAtomsYZ (yzNegBranch 4) _ _ _ (by decide)]
  refine congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) ?_
  refine congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) ?_
  exact congrArg₂ (· ++ ·) (symPolyBeqYZ_eq _ _ (by decide)) (symPolyBeqYZ_eq _ _ (by decide))

theorem pruneDiff4YZ_eq :
    pruneTerms coneAtomsYZ polyDiff4YZRaw (pruneDiff4YZPos ++ pruneDiff4YZNeg) =
      polyDiff4YZVal := by
  rw [polyDiff4YZRaw, pruneTerms_append coneAtomsYZ polyDiff4YZPosRaw polyDiff4YZNegRaw
    pruneDiff4YZPos pruneDiff4YZNeg pruneDiff4YZPos_length, pruneDiff4YZPos_eq,
    pruneDiff4YZNeg_eq, polyDiff4YZVal]

end Papers.arxiv_2410_15329

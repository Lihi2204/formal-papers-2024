module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew C. Brady, "New Strongly Regular
   Graphs Found via Local Search for Partial Difference Sets", arXiv:2406.09550 (v2),
   https://arxiv.org/abs/2406.09550 (DOI: https://doi.org/10.37236/13296). Dedicated to the
   public domain (2024) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2406_09550.Grid2D
public import Papers.arxiv_2406_09550.GridCert
public import Papers.arxiv_2406_09550.Group144
public import Papers.arxiv_2406_09550.Group147
public import Papers.arxiv_2406_09550.LocalSearch
public import Papers.arxiv_2406_09550.Order144Nonabelian
public import Papers.arxiv_2406_09550.Order144PDS
public import Papers.arxiv_2406_09550.Order147Nonabelian
public import Papers.arxiv_2406_09550.Order147PDS
public import Papers.arxiv_2406_09550.PcgsOrder

/-!
# New Strongly Regular Graphs Found via Local Search for Partial Difference Sets

Standalone Lean 4 formalization (under standard Lean axioms) of Andrew C. Brady,
*New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*,
`arXiv:2406.09550v2` (DOI: `10.37236/13296`, *The Electronic Journal of Combinatorics*,
2024).

## Architecture

- **Group-ring local-search formulation (`Papers.arxiv_2406_09550.LocalSearch`)**:
  Regular state space `pdsCandidateSubsets`, single-element swaps `swapElem`, `(n - 1)k` candidate
  swap counts and convergence threshold `α = (n - 1)k`, squared `ℓ₂` residual error `e(D)` on
  `MonoidAlgebra ℤ G`, zero-error PDS characterization, and `O(k)` incremental swap update algebra.
- **Polycyclic enumeration and 2D certificate checker (`PcgsOrder`, `Grid2D`, `GridCert`)**:
  GAP `shortlex` polycyclic coordinate ordering, 1-indexed `Elements(G)` table lookup, and the
  verified `checkCoordRegularPDS` bridge into `Finset.IsRegularMulPDS`.
- **Order-`144` constructions and abelian nonexistence (`Group144`, `Order144PDS`,
  `Order144Nonabelian`)**:
  Non-isomorphic nonabelian groups `SmallGroup144SixtyEight` and `SmallGroup144OneTwentySix`,
  verbatim `(144, 52, 16, 20)` regular PDSs and strongly regular Cayley graphs, plus proof that no
  finite abelian group admits a `(144, 52, 16, 20)` regular PDS.
- **Order-`147` constructions and abelian nonexistence (`Group147`, `Order147PDS`,
  `Order147Nonabelian`)**:
  Non-isomorphic nonabelian groups `SmallGroup147Three` and `SmallGroup147Four`, verbatim
  `(147, 66, 25, 33)` regular PDSs and strongly regular Cayley graphs, plus proof that no finite
  abelian group admits a `(147, 66, 25, 33)` regular PDS.

## Main declarations

- `exists_srg_144_52_16_20_and_147_66_25_33`: Theorem 1 of `arXiv:2406.09550v2` — existence of
  strongly regular graphs with parameters `(144, 52, 16, 20)` and `(147, 66, 25, 33)`.
- `new_pds_families_nonabelian`: both `(144, 52, 16, 20)` and `(147, 66, 25, 33)` regular partial
  difference sets are genuinely nonabelian (no finite abelian group realizes either parameter set,
  whereas explicit non-isomorphic nonabelian realizations exist for both).

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Theorem 1 (lines 91–96): `exists_srg_144_52_16_20_and_147_66_25_33`.
  - Section `\label{newPDSsec}` (line 131) & Table `\label{newSRG}` (lines 160–166):
    `new_pds_families_nonabelian`, `Order144PDS`, `Order144Nonabelian`, `Order147PDS`,
    `Order147Nonabelian`.
  - Section `\label{M}` (lines 108–114): `LocalSearch`.
-/

public section

namespace Papers.arxiv_2406_09550

/-- **Theorem 1** of Andrew C. Brady, *New Strongly Regular Graphs Found via Local Search for
Partial Difference Sets* (`arXiv:2406.09550v2`): there exist strongly regular graphs with
parameters `(144, 52, 16, 20)` and `(147, 66, 25, 33)`. -/
theorem exists_srg_144_52_16_20_and_147_66_25_33 :
    (∃ (V : Type) (_ : Fintype V) (Γ : SimpleGraph V) (_ : DecidableRel Γ.Adj),
      Γ.IsSRGWith 144 52 16 20) ∧
    (∃ (V : Type) (_ : Fintype V) (Γ : SimpleGraph V) (_ : DecidableRel Γ.Adj),
      Γ.IsSRGWith 147 66 25 33) :=
  ⟨exists_srg_144_52_16_20, exists_isSRGWith_147_66_25_33⟩

/-- Genuinely nonabelian summary (Section `\label{newPDSsec}` and Table `\label{newSRG}`):
both `(144, 52, 16, 20)` and `(147, 66, 25, 33)` admit explicit regular partial difference sets
in pairwise non-isomorphic nonabelian groups of orders `144` and `147`, whereas no finite abelian
group (multiplicative or additive) admits a regular partial difference set with either parameter
tuple. -/
theorem new_pds_families_nonabelian :
    (pds144SixtyEight.IsRegularMulPDS 144 52 16 20 ∧
      pds144OneTwentySix.IsRegularMulPDS 144 52 16 20 ∧
      IsEmpty (SmallGroup144SixtyEight ≃* SmallGroup144OneTwentySix) ∧
      (∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (D : Finset G),
        ¬ D.IsRegularMulPDS 144 52 16 20) ∧
      (∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G),
        ¬ D.IsRegularPDS 144 52 16 20)) ∧
    (pds147Three.IsRegularMulPDS 147 66 25 33 ∧
      pds147Four.IsRegularMulPDS 147 66 25 33 ∧
      IsEmpty (SmallGroup147Three ≃* SmallGroup147Four) ∧
      (∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (D : Finset G),
        ¬ D.IsRegularMulPDS 147 66 25 33) ∧
      (∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G),
        ¬ D.IsRegularPDS 147 66 25 33)) :=
  ⟨⟨isRegularMulPDS_pds144SixtyEight, isRegularMulPDS_pds144OneTwentySix,
      isEmpty_mulEquiv_smallGroup144,
      fun _ _ _ _ D ↦ not_isRegularMulPDS_144_52_16_20_of_commGroup D,
      fun _ _ _ _ D ↦ not_isRegularPDS_144_52_16_20_of_addCommGroup D⟩,
    ⟨isRegularMulPDS_pds147Three, isRegularMulPDS_pds147Four,
      isEmpty_mulEquiv_smallGroup147,
      fun _ _ _ _ D ↦ not_isRegularMulPDS_147_66_25_33_of_commGroup D,
      fun _ _ _ _ D ↦ not_isRegularPDS_147_66_25_33_of_addCommGroup D⟩⟩

end Papers.arxiv_2406_09550

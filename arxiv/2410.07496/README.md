# Admissible Yang-Baxter Equation for Nijenhuis Perm Algebras (`arXiv:2410.07496v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All counterexamples, disproofs, and amended statements below are formalized in Lean 4 strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) relative to the source file
`NijPermBialgs.tex` (`arXiv:2410.07496v3`).

1. **Sign on the middle term of the second perm bialgebra compatibility identity**
   (`NijPermBialgs.tex:418`, Eq. (22)):
   - *Source statement*: states
     `Δ(x · y) = (L(x) ⊗ id) Δ(y) + τ ((id ⊗ L(x)) Δ(y)) + (id ⊗ R(y)) Δ(x)` with a `+` sign on
     `τ ((id ⊗ L(x)) Δ(y))`.
   - *Disproof (`Papers.arxiv_2410_07496.disprove_eq_kk_plus_sign`)*: on
     `(ℚ × ℚ, rightProjPermMul ℚ)` with `Δ = coboundaryComul m ((1, 0) ⊗ₜ (1, 0))`,
     `IsBialgebra m Δ` holds, yet the `+`-sign right-hand side evaluates at `x = y = (1, 0)` to
     `3 • ((1, 0) ⊗ₜ (1, 0)) ≠ (1, 0) ⊗ₜ (1, 0) = Δ(m (1, 0) (1, 0))`.
   - *Adjusted formulation*: the middle term takes a `-` sign (`- τ ((id ⊗ L(x)) Δ(y))`), established in
     `PermAlgebra.IsBialgebraCompat2` and `Papers.arxiv_2410_07496.isBialgebra_perm_iff`.

2. **Factor order in the final matched-pair compatibility identity**
   (`NijPermBialgs.tex:436`, Proposition 2.12):
   - *Source statement*: writes `(y₁ y₂) r_g(x) = ... = y₂ (y₁ r_g(x)) + ℓ_g(ℓ_h(y₁)(x))(y₂)`.
   - *Disproof (`Papers.arxiv_2410_07496.disprove_pro_gio_swap`)*: over any field `K`, taking the
     matched pair from `PermAlgebra.rightProj_bialgebra_witness K` swapped via `IsMatchedPair.symm`
     so `(K × K, rightProjPermMul K)` sits in the second factor, `IsMatchedPair` holds while the
     swapped identity fails at `x = LinearMap.snd K K K` and `y₁ = y₂ = (1, 0)`.
   - *Adjusted formulation*: the first term on the right-hand side is `(y₁ r_g(x)) y₂`, established in
     `PermAlgebra.IsMatchedPair` and `Papers.arxiv_2410_07496.isPermMul_bicrossedMul_perm_iff`.

3. **Parameter constraint in the 2D Nijenhuis perm bialgebra example**
   (`NijPermBialgs.tex:571-604`, Example 2.25):
   - *Source statement*: claims `(g, ·, N, Δ, S)` with `N(e₁) = k₁ e₁ + k₂ e₂`, `N(e₂) = k₃ e₂`,
     `S(e₁) = k₃ e₁ + k₄ e₂`, `S(e₂) = k₃ e₂`, `Δ(e₁) = -e₂ ⊗ e₂`, `Δ(e₂) = 0` is a Nijenhuis perm
     bialgebra for arbitrary parameters `k₁, k₂, k₃, k₄`.
   - *Disproof (`Papers.arxiv_2410_07496.disprove_ex_ng_unrestricted`)*: over any field `K`, all
     perm algebra, perm coalgebra, bialgebra, and coadmissibility axioms hold for arbitrary
     `k₁, k₂, k₃, k₄`, whereas `S`-admissibility holds if and only if `(k₁ - k₃) k₄ = 0`
     (`Papers.arxiv_2410_07496.isAdmissible_exNg_iff`); at `k₁ = 1, k₂ = 0, k₃ = 0, k₄ = 1`,
     `IsNijenhuisPermBialgebra` fails.
   - *Adjusted formulation*: `(rightProjPermMul K, exNgComul K, exNgN k₁ k₂ k₃, exNgS k₃ k₄)` is a
     Nijenhuis perm bialgebra iff `(k₁ - k₃) k₄ = 0`
     (`Papers.arxiv_2410_07496.isNijenhuisPermBialgebra_exNg_iff`).

4. **Quoted coboundary perm bialgebra identities**
   (`NijPermBialgs.tex:641-642, 647, 652, 654-655`, Eqs. (34) and (38)):
   - *Source statement*: quotes from the literature
     - Eq. (34) with `+ (id ⊗ R(yx))(r - τ(r))` on the right-hand side instead of
       `+ (L(y) ⊗ L(x))(r - τ(r))` (which vanishes under Eq. (35)); and
     - Eq. (38) with leg-index transpositions in `Q(r)`, `T(r)`, and `M(r)`.
   - *Disproofs (`Papers.arxiv_2410_07496.disprove_coboundary_eq_jp_literal`,
     `Papers.arxiv_2410_07496.disprove_coboundary_eq_hs_literal`)*: on
     `(ℚ × ℚ, rightProjPermMul ℚ)` with `r = (1, 0) ⊗ₜ (0, 1)` and `N = S = 0`,
     `IsNijenhuisPermBialgebra m (coboundaryComul m r) 0 0` holds, yet both literal quoted
     equations fail at `x = y = (1, 0)`.
   - *Adjusted formulation*: the exact six coboundary perm bialgebra conditions are verified in
     `PermAlgebra.isBialgebra_coboundaryComul_iff`,
     `Papers.arxiv_2410_07496.isBialgebra_coboundaryComul_perm_iff`, and
     `Papers.arxiv_2410_07496.isNijenhuisPermBialgebra_coboundaryComul_iff`.

5. **Two-dimensional noncommutative perm algebra and quasitriangular classification**
   (`NijPermBialgs.tex:857-964`, Theorem 2.42):
   - *Source statement*: lists four 2D noncommutative perm algebras `(a)-(d)`, lists only
     `r = λ e₁ ⊗ e₁` and `r = λ e₂ ⊗ e₂` for `(c)`, and writes `δ_r(e₂) = λ e₁ ⊗ e₁` for
     `r = λ e₁ ⊗ e₁` in `(c)` (`NijPermBialgs.tex:925`).
   - *Disproofs and sharp classification*:
     - Tables `(b)` and `(d)` fail associativity over every field `K` (including characteristic `2`):
       `(e₁ · e₁) · e₁ - e₁ · (e₁ · e₁) = e₂ ≠ 0` in `(b)` and
       `(e₂ · e₂) · e₂ - e₂ · (e₂ · e₂) = e₁ ≠ 0` in `(d)`
       (`twoDimMulB_assoc_counterexample`, `not_isAssociative_twoDimMulB`, `not_isPermMul_twoDimMulB`,
       `twoDimMulD_assoc_counterexample`, `not_isAssociative_twoDimMulD`,
       `not_isPermMul_twoDimMulD`). Every 2D noncommutative perm algebra over an arbitrary field `K`
       is isomorphic to `(a)` (`Papers.arxiv_2410_07496.twoDim_noncomm_perm_iso_twoDimMulA`).
     - Table `(c)` is isomorphic to `(a)` via `e₁ ↔ e₂` (`twoDimSwapEquiv_map_twoDimMulC`), so its
       symmetric PYBE solutions form the full family `κ² = λν`
       (`isPermYBESolution_symm_twoDimMulC_iff`), omitting solutions with `κ ≠ 0`
       (`twoDimMulC_omitted_solution_witness`).
     - In `(c)` for `r = λ e₁ ⊗ e₁`, `coboundaryComul (twoDimMulC K) r (0, 1) = -λ (e₁ ⊗ e₁)`
       (`coboundaryComul_twoDimMulC_fst`), giving a counterexample to the `+` sign whenever `(2 : K) ≠ 0`
       (`coboundaryComul_twoDimMulC_fst_ne_paper`).

## Source & Attribution

- **Title**: *Admissible Yang-Baxter equation for Nijenhuis perm algebras*
- **Author(s)**: Tianshui Ma, Feiyan Song
- **Copyright**: Copyright © 2025 Tianshui Ma, Feiyan Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07496v3 (`arXiv:2410.07496v3`); DOI: https://doi.org/10.5802/jolt.1436; Journal of Lie Theory 36(2-3) (2026), 465-486
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, propositions, lemmas, theorems,
corollaries, remarks, and examples in `NijPermBialgs.tex`
(`arXiv:2410.07496v3`) over an arbitrary field `K` (with `[FiniteDimensional K _]` assumptions matching
dualizations and finite basis identifications where mathematically required). All declarations are
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero custom axioms.

Where compiled statements in `NijPermBialgs.tex` contained sign, index-order, or missing-constraint
discrepancies, we formalized concrete counterexample/disproof theorems under standard Lean axioms
alongside the sharp amended statements and all downstream proofs; see `## Formalization Notes` for details.

## Module Structure

### Shared Reusable Foundations (`PaperLib/Algebra/NonAssociative/PermAlgebra/`)

- `PaperLib/Algebra/NonAssociative/PermAlgebra/Basic.lean`: `PermRing`, `PermAlgebra`,
  `LinearMap.IsPermMul`, perm representations (`IsRep`, `IsRepHom`, `IsRepEquiv`), coadjoint
  dual actions, semidirect and bicrossed products (`IsMatchedPair`), invariant/skew-symmetric
  Frobenius bilinear forms, and Manin triples (`IsManinTriple`).
- `PaperLib/Algebra/NonAssociative/PermAlgebra/Bialgebra.lean`: perm coalgebras (`IsCoalgebra`),
  duality (`dualMul`, `dualComul`), perm bialgebras (`IsBialgebra`), and the bialgebra–matched-pair
  equivalence.
- `PaperLib/Algebra/NonAssociative/PermAlgebra/YangBaxter.lean`: symmetric tensors
  (`IsSymmTensor`), coboundary comultiplication (`coboundaryComul`), perm Yang-Baxter equation
  (`permYBETensor`, `IsPermYBESolution`), `tensorSharp`, `O`-operators (`IsOOperator`), and
  semidirect product characterizations.

### Paper Modules (`Papers/arxiv_2410_07496/`)

- `Papers/arxiv_2410_07496.lean`: umbrella module re-exporting all paper modules.
- `Papers/arxiv_2410_07496/NijenhuisPerm.lean`: perm representations, infinitesimal deformations,
  Nijenhuis perm algebras (`IsNijenhuisOp`, `IsNijenhuisPermAlg`, `nijenhuisDeformMul`), Nijenhuis
  representations (`IsNijenhuisRep`, `IsNijenhuisRepHom`, `IsNijenhuisRepEquiv`), semidirect
  products, and dual admissibility (`IsAdmissibleOn`, `IsAdmissible`).
- `Papers/arxiv_2410_07496/BialgebrasAndManinTriples.lean`: coalgebra duality bridges, perm
  bialgebra equations (plus `disprove_eq_kk_plus_sign`), matched pairs of Nijenhuis perm algebras
  (`IsNijenhuisMatchedPair`, plus `disprove_pro_gio_swap`), Nijenhuis Frobenius perm algebras and
  Manin triples (`IsNijenhuisFrobenius`, `IsNFManinTriple`), Nijenhuis perm coalgebras and
  bialgebras (`IsNijenhuisCoalgOp`, `IsCoAdmissible`, `IsNijenhuisPermBialgebra`), the 2D parametric
  example (`isNijenhuisPermBialgebra_exNg_iff`, `disprove_ex_ng_unrestricted`), and the full
  matched-pair / Manin-triple / bialgebra equivalences.
- `Papers/arxiv_2410_07496/AdmissibleYangBaxter.lean`: coboundary Nijenhuis perm bialgebras
  (`IsCoboundaryNijenhuisPermBialgebra`), coboundary counterexamples (`disprove_coboundary_eq_jp_literal`,
  `disprove_coboundary_eq_hs_literal`), `S`-admissible perm Yang-Baxter solutions
  (`IsAdmissiblePermYBESolution`, `IsNondegenerateTensor`), weak and full `O`-operators
  (`IsWeakOOperator`, `IsNijenhuisOOperator`), and semidirect product constructions.
- `Papers/arxiv_2410_07496/TwoDimClassification.lean`: analysis of the four 2D multiplication
  tables `(a)-(d)` (including associativity disproofs for `(b)` and `(d)`, isomorphism `(c) ≃ (a)`,
  full `κ² = λν` symmetric PYBE solution classification on `(a)` and `(c)`, omitted-family witness,
  coboundary sign verification, and the sharp classification `twoDim_noncomm_perm_iso_twoDimMulA`
  showing every 2D noncommutative perm algebra over any field `K` is isomorphic to `twoDimMulA K`).
- `Papers/arxiv_2410_07496/SymplecticAndNijenhuis.lean`: quasitriangular perm bialgebras
  (`IsQuasitriangularPermBialgebra`), classical co-perm Yang-Baxter equation (`coPermYBEForm`,
  `IsCoPermYBESolution`) and duality, dual quasitriangular perm bialgebras (`dualCqtMul`,
  `IsDualQuasitriangularPermBialgebra`), symplectic perm algebras (`IsSymplecticPermAlg`),
  cosymplectic perm coalgebras (`cosympTensor`, `IsCosymplecticPermCoalg`), induced Nijenhuis
  operators (`symplecticNijenhuisOp`, `cosymplecticNijenhuisOp`), and both 2D examples.

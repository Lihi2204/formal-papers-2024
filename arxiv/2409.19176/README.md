# Polynomial Universes in Homotopy Type Theory (`arXiv:2409.19176`)

Lean 4 formalization of *Polynomial Universes in Homotopy Type Theory* by C. B. Aberlé and David I.
Spivak (`arXiv:2409.19176`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

- **Authors**: C. B. Aberlé, David I. Spivak
- **Source**: https://arxiv.org/abs/2409.19176 (`arXiv:2409.19176`, DOI: https://doi.org/10.46298/entics.16885)

None.

## Source & Attribution

- **Title**: *Polynomial Universes in Homotopy Type Theory*
- **Author(s)**: C. B. Aberlé, David I. Spivak
- **Copyright**: Copyright © 2025 C. Aberlé, D. Spivak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19176 (`arXiv:2409.19176`); DOI: https://doi.org/10.46298/entics.16885; Electronic Notes in Theoretical Informatics and Computer Science, Volume 5 - Proceedings of MFPS XLI (December 20, 2025) entics:16885
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, theorems, examples, and Agda appendix developments from Sections 1–5
and Appendices A–D of `arXiv:2409.19176` are formalized inside `namespace Papers.arxiv_2409_19176`
under standard Lean axioms, with zero additional axioms or external hypotheses.

Because Lean's ambient `Prop`-valued equality satisfies uniqueness of identity proofs (UIP), the
homotopy-type-theoretic groupoid structure of base types of positions is modeled explicitly via
Hofmann–Streicher groupoid-enriched polynomial functors (`Poly.{ℓ, m, κ}`): each polynomial functor
consists of a `CategoryTheory.Groupoid` `A` of positions together with a fiber functor
`B : A ⥤ Type κ` transporting directions by equivalences along base paths. Under this semantic
model, univalence of a polynomial functor (`Poly.IsUnivalent`) is formulated directly via subterminal
hom-groupoids of Cartesian lenses (`LensHomotopy`), and proved equivalent to full and faithful
action on fiber equivalences (`Poly.isUnivalent_iff_bijective_fiberEquiv`), faithfully preserving
non-trivial automorphism groups such as symmetric groups `Equiv.Perm (Fin n)` on the Rezk completion
of the list polynomial functor.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_19176/Basic.lean` | Presheaf `NaturalModel`s and representability (`NaturalModel.IsRepresentable`), HoTT equivalences (`BiInvertible`, `IsoData`, `HalfAdjointEquiv`), groupoid-enriched polynomial functors (`Poly`), dependent lenses (`Lens`, `p ⇆ q`), lens homotopies (`LensHomotopy`), Cartesian lenses (`Lens.IsCartesian`, `CartPoly`), and univalent polynomial universes (`Poly.IsUnivalent`, `Poly.Classifies`). |
| `Papers/arxiv_2409_19176/Composition.lean` | Unit polynomial `unitPoly`, substitution product `compPoly` (`p ◃ q`), horizontal composition `compLens`, preservation of Cartesian lenses (`compLens_isCartesian`), and polynomial `⊤`-type and `Σ`-type formation, introduction, elimination, `β`, and `η` rules. |
| `Papers/arxiv_2409_19176/CompositionMonoidal.lean` | Associator and unitor lenses (`compAssoc`, `compUnitLeft`, `compUnitRight`), polynomial monads up to lens homotopy (`IsPolyMonad`), and Theorem 4.1 (`isPolyMonad_of_isUnivalent`) proving unique monad coherence for Cartesian unit and multiplication lenses on a univalent polynomial universe. |
| `Papers/arxiv_2409_19176/Exponential.lean` | Twisted-arrow exponential `twExpPoly` (`p ⇈[q][f] r`) and diagonal exponential `expPoly` (`p ⇈ r`), retract lenses (`RetractLens`), polynomial `Π`-type rules (`piCode`, `piApp`, `piLam`, `pi_beta`, `pi_eta`), and Cartesian monoidal/colaxators (`twExpCurry`, `twExpUnit`, `twExpDistr`). |
| `Papers/arxiv_2409_19176/TensorChart.lean` | Dirichlet tensor product `tensorPoly` (`p ⊗ q`), independent product projection `indep`, charts (`Chart`, `p ↛ q`), and double-category squares (`DoubleSquare`) in `𝕏(Poly)`. |
| `Papers/arxiv_2409_19176/Rezk.lean` | Ambient universe `setUniverse`, proposition universe `propUniverse` (bridged to `Part` and `PFun`), Rezk completion `rezk p` (`isUnivalent_rezk`), the list polynomial monad `listPoly` (bridged to `List`, `not_isUnivalent_listPoly`), and the Bishop finite-set universe `bishopFinUniverse := rezk listPoly` classifying `Finite` types (`mem_rezkCarrier_listPoly_iff`). |
| `Papers/arxiv_2409_19176/Distributors.lean` | Distributor 2-cells (`EqDistributor`), distributor construction `twExpToDistributor`, putative distributive law `putativeDistrLaw`, horizontal and vertical distributor compositions (`distrComp1`, `distrComp2`), distributive-law axioms DL1–DL4 (`IsDistributiveLaw`), and Theorem 4.2 (`isDistributiveLaw_putativeDistrLaw`). |
| `Papers/arxiv_2409_19176/JumpStructure.lean` | Jump structures (`JumpStructure`, Definition 4.3, and `TotalJumpStructure`), equivalence with `(p ⇈[s][φ] q) ⇆ r`, explicit distributor without a jump structure (`nonJumpDistributor`), Cartesian jump structures, and characterization of Cartesian-jump self-distributive laws (`exists_cartesian_jumpStructure_distributiveLaw_iff`). |
| `Papers/arxiv_2409_19176/CompositeMonad.lean` | Pentagon, triangle, and naturality coherences for `(Poly, ◃)` and Beck's composite polynomial monad `distrCompPolyMonad` on `p ◃ q` induced by a distributive law `IsDistributiveLaw`. |
| `Papers/arxiv_2409_19176/ListDistributiveLaw.lean` | Lexicographic tuple equivalence `finPiLexEquiv`, Cartesian `Π`-lens `listPi`, list Cartesian-product distributor `listCartesianProduct` (`listCartProdEval`), failure of unit law DL1 (`isEmpty_dl1_listPi`), and no-go theorem `no_self_distributiveLaw_listPoly_of_cartesian_pi`. |
| `Papers/arxiv_2409_19176/UniverseExamples.lean` | Representable presheaf natural models (`typeFamilyNaturalModel`, `isRepresentable_typeFamilyNaturalModel`), `Π`-closure and self-distributive laws on `setUniverse`, `propUniverse`, and `bishopFinUniverse`, `n!` automorphism cardinality (`natCard_aut_mkBishopFinCode_fin`), composite finite-set monad `bishopFinDoublePolyMonad`, and non-Cartesianness (`not_isCartesian_putativeDistrLaw_bishopFin`, `not_isCartesian_bishopFinDoubleMul`). |

## Main Formalized Results

- **Univalence Characterization** (`Poly.isUnivalent_iff_bijective_fiberEquiv` in `Basic.lean`): A
  groupoid-enriched polynomial functor `u` has subterminal hom-groupoids of Cartesian lenses if and
  only if its fiber transport map `(a₁ ⟶ a₂) → (u.B.obj a₁ ≃ u.B.obj a₂)` is bijective for all
  positions `a₁, a₂`.
- **Automatic Polynomial Monad Coherence** (`isPolyMonad_of_isUnivalent` in
  `CompositionMonoidal.lean`, Theorem 4.1): Any univalent polynomial universe `u` equipped with
  Cartesian lenses `η : unitPoly ⇆ u` and `μ : (u ◃ u) ⇆ u` carries a unique `IsPolyMonad`
  structure.
- **Automatic Self-Distributive Law Coherence** (`isDistributiveLaw_putativeDistrLaw` in
  `Distributors.lean`, Theorem 4.2): If `u` is univalent and `η : unitPoly ⇆ u`,
  `μ : (u ◃ u) ⇆ u`, and `π : (u ⇈ u) ⇆ u` are Cartesian lenses, then `putativeDistrLaw u π`
  satisfies all four distributive-law diagrams DL1–DL4 (`IsDistributiveLaw`).
- **Jump Structures & Cartesian `Π`-Types** (`nonempty_jumpStructure_iff`,
  `exists_distributor_without_jumpStructure`, and
  `exists_cartesian_jumpStructure_distributiveLaw_iff` in `JumpStructure.lean`, Definition 4.3 &
  Section 4.1): Equivalence between jump structures and twisted-arrow exponential lenses, existence
  of distributors admitting no jump structure, and equivalence between Cartesian `Π`-lenses and
  self-distributive laws admitting a Cartesian jump structure.
- **Composite Polynomial Monads** (`distrCompPolyMonad` in `CompositeMonad.lean`): Any distributive
  law `IsDistributiveLaw` between polynomial monads `p` and `q` induces a polynomial monad structure
  on `p ◃ q`.
- **Rezk Completion, Lists & Bishop Finite Sets** (`isUnivalent_rezk`,
  `mem_rezkCarrier_listPoly_iff` in `Rezk.lean`; `isEmpty_dl1_listPi`,
  `no_self_distributiveLaw_listPoly_of_cartesian_pi` in `ListDistributiveLaw.lean`;
  `bishopFinDistrLaw`, `bishopFinDoublePolyMonad`, `not_isCartesian_bishopFinDoubleMul` in
  `UniverseExamples.lean`, Section 5 & Example 5.1): Every polynomial functor admits a univalent
  Rezk completion; `listPoly` has no self-distributive law induced by a Cartesian `Π`-lens (failing
  DL1 on empty inner lists), whereas its Rezk completion `bishopFinUniverse` classifies Bishop
  finite sets, carries a self-distributive law, and induces a non-Cartesian polynomial monad on
  `bishopFinUniverse ◃ bishopFinUniverse`.

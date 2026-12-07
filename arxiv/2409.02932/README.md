# Formalization of *A Problem of Knot* (`arXiv:2409.02932v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical results
and complete 256-diagram classification in Ryohei Miyadera, Hikaru Manabe, Aoi Murakami, and
Shoma Morimoto, *"A Problem of Knot"* (`arXiv:2409.02932v1`). All declarations live inside
`namespace Papers.arxiv_2409_02932` and verify unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below compare the formalization against the compiled LaTeX and embedded EPS figures of
Ryohei Miyadera, Hikaru Manabe, Aoi Murakami, and Shoma Morimoto, *"A Problem of Knot"*,
`arXiv:2409.02932v1` (`main.tex`).

1. **Typographical expression in the Solution to Problem 1 (`main.tex:146`, Section 1)**
   - **Compiled statement**: Following `15 × 8 = 120` favorable pairs out of `15 × 15 = 225` outcomes, the text writes `15 × 15 / (15 × 15) = 8/15`.
   - **Discrepancy & repair**: `15 * 15 / (15 * 15) = 1`, whereas the connectivity fraction is `(15 * 8) / (15 * 15) = 120 / 225 = 8 / 15` (`yaglom_connected_probability` in `Combinatorics.lean`, backed by `card_all_connectedMatchingPairs` and `card_perfectMatching_fin6_prod`).

2. **Membership and table-entry discrepancies in Theorem 1 (`main.tex:574-592`) and Figure 30 (`table1.eps`, `main.tex:602-609`)**
   - **Compiled statements**:
     - Theorem 1 (`main.tex:583`) lists `C3C5` as Type I.
     - Theorem 1 (`main.tex:585`) lists `C5C7` as Type I.
     - Theorem 1 (`main.tex:580`) omits `B3D2`, and Figure 30 (`table1.eps`) prints `C` at row `B3`, column `D2` while printing `N` at row `D2`, column `B3`.
   - **Counterexample and formalization**:
     - `C3 = [(1,5),(2,6),(3,4)]` and `C5 = [(1,3),(2,4),(5,6)]` share no column, so `(gluedPDCode .C3 .C5 b).componentCount = 1` (`not_isTypeI_C3_C5` and `isTypeII_C3_C5` in `Combinatorics.lean`; indeed Theorem 3(ii) at `main.tex:624` and Figure 30 treat `C3C5` as connected / trivial).
     - Only `C1`–`C6` are defined, so `C5C7` has no referent and is omitted from `theoremSeparateList`.
     - `B3 = [(1,6),(2,5),(3,4)]` and `D2 = [(1,3),(2,5),(4,6)]` share column `(2, 5)`, giving `IsTypeI .B3 .D2` (`isTypeI_B3_D2` in `Combinatorics.lean`) and matching `(D2, B3) = N` in `table1.eps`; `(.B3, .D2)` is included in `theoremSeparateList` and `theorem_separate`.

3. **Omitted `B3` pairs in Theorem 3 (`main.tex:622-625`)**
   - **Compiled statement**: Part `(i)` omits all six Type II pairs involving `B3` (`B3C1`, `B3C2`, `B3C4`, `B3C5`, `B3D1`, `B3D3`), even though the proof at `main.tex:627` explicitly cites `B3`.
   - **Formalization**: `theorem_trivial_omitted_B3` and `all_typeII_le_two_isTrivial` (`Combinatorics.lean`) prove `IsTrivialKnot` for all six omitted `B3` pairs as well as all `86` Type II ordered pairs with `≤ 2` crossings.

4. **Vertical symmetry pair in Lemma 2 (`main.tex:862`)**
   - **Compiled statement**: Item `(iv)` states that `D1D2` is vertically symmetrical to `D2D3`.
   - **Counterexample and formalization**: Vertical reflection exchanges `D1` with `D3` and fixes `D2`, so `D1D2` is vertically symmetrical to `D3D2` rather than `D2D3` (`not_verticallySymmetric_d1d2_d2d3 : ¬ IsVerticallySymmetric .D1 .D2 .D2 .D3` and repaired `lemma_vertical_symmetry` in `RemainingCases.lean`). Note that `D3D2` and `D2D3` are horizontal reverses and share the same 4-crossing figure-eight shadow.

5. **Omissions in Lemma 5 and Lemma 6 (trefoil-shadow and R1-reduction lemmas, `main.tex:915-941`)**
   - **Compiled statements**: Lemma 5 (`main.tex:916`) omits `C4D3` and `C5D1` (though the proof at `main.tex:921` cites `C5D1`), and Lemma 6 (`main.tex:928-934`) omits `C5E1 → C5D1` and `C4E2 → C4D3` (relying tacitly on vertical symmetry).
   - **Formalization**: `lemma_trefoil_shadow_diagrams`, `lemma_r1_reductions`, and `lemma_r1_trefoil_classification` (`RemainingCases.lean`) formalize all `16` trefoil-shadow diagrams and all `12` R1-to-trefoil diagrams uniformly.

6. **Knot-type distribution of the 4-crossing figure-eight shadow (Lemma 7 at `main.tex:977-979` and Theorem 4 at `main.tex:985-990`)**
   - **Compiled statements**:
     - Lemma 7 states: *"There are 16 cases of relative positions of crossings in Figure 59, and two of them are Knots in Figure 58, and the other sixteen cases are trivial knots, i.e., circles"* (summing to `18` rather than `16`, and referencing Figure 58 ("trefoil") instead of Figure 62 ("eightknot")).
     - Theorem 4 (`main.tex:985-990`) states that each of `D1D2`, `E1C2`, `E2C1`, `D1D3`, `E1C6`, `E2C3` has `14` crossing assignments yielding the trivial knot and `2` yielding the figure-eight knot (while omitting `D2D3`, `C4E1`, and `C5E2` from the 25-diagram list at `main.tex:636-638`).
   - **Counterexample and formalization**: Among the `16` crossing assignments on the figure-eight shadow (`figureEightPDCode.toPDCode`, `D1D2`, and all `18` pairs in `figureEightShadowPairs`), exactly **`2`** (the alternating assignments) yield the **figure-eight knot**, **`2`** (the constant all-over and all-under assignments) yield a **trefoil knot** via a Reidemeister III triangle move followed by a Reidemeister I cancellation, and **`12`** yield the **trivial knot** via Reidemeister II bigon cancellation.
     - Compiling witness: `withFigureEightShadow_isTrefoil_true` (`CanonicalKnots.lean`), `erratum_d1d2_trefoil_witness` (`RemainingCases.lean`, exhibiting a crossing assignment of `D1D2` that is `IsTrefoilKnot` and neither `IsTrivialKnot` nor `IsFigureEightKnot`, and proving `Nat.card {b // IsTrivialKnot (gluedPDCode .D1 .D2 b)} ≠ 14`).
     - Sharp classification: `lemmaforeightfig_classification` (`CanonicalKnots.lean`) and `theorem_figureEight_shadow_diagrams` (`RemainingCases.lean`), proving `2` figure-eight, `2` trefoil, and `12` trivial assignments across all `18` figure-eight-shadow diagrams (`D1D2`, `E1C2`, `E2C1`, `D1D3`, `E1C6`, `E2C3`, `D2D3`, `C4E1`, `C5E2`, and their horizontal reverses).

## Source & Attribution

- **Title**: *A Problem of Knot*
- **Author(s)**: Ryohei Miyadera, Hikaru Manabe, Aoi Murakami, Shoma Morimoto
- **Copyright**: Copyright © 2024 Ryohei Miyadera, Hikaru Manabe, Aoi Murakami, Shoma Morimoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02932 (`arXiv:2409.02932v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Diagrams and link/knot equivalences are modeled directly on `TauCeti.PDCode`, `TauCeti.OrientedPDCode`, `TauCeti.PerfectMatching`, `TauCeti.PDCode.ReidemeisterEquiv`, `TauCeti.PDCode.IsPlanar`, `TauCeti.rightHandedTrefoilPDCode`, `TauCeti.OrientedPDCode.figureEightPDCode`, and the low-crossing theorem `TauCeti.PDCode.reidemeisterEquiv_unknot_of_le_two` (in `PaperLib.KnotTheory.PDCode.LowCrossing`).
- **Scope note on statement repairs**: Every compiled claim is formalized faithfully; minor index/typographical omissions in the connectivity table and the knot-type count on the 4-crossing figure-eight shadow (`2` figure-eight knots, `2` trefoil knots, and `12` trivial knots rather than `2` figure-eight knots and `14` trivial knots) are repaired and documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Summary |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2409_02932/Defs.lean) | The 16 end types (`A1`–`E2`), `2 × 3` pairing matrices (`endMatching`, `endColumns`), `HasCommonColumn`, tangle matchings (`tangleRawFun`), and spherical gluing (`gluedPDCode`). |
| [Planarity.lean](Papers/arxiv_2409_02932/Planarity.lean) | Fast `ℕ` cycle-minimum and memoized monodromy-component algorithms proving spherical planarity (`isPlanar_gluedPDCode`), exact component counts (`gluedPDCode_componentCount_eq`), and `IsTypeI`/`IsTypeII` (Definition 1.2). |
| [ShadowIso.lean](Papers/arxiv_2409_02932/ShadowIso.lean) | Knot predicates (`IsTrivialKnot`, `IsTrefoilKnot`, `IsFigureEightKnot`) and their mutual separation, planar vertical reflection (`IsTangleVerticalReflection`, `IsVerticallySymmetric`, `verticalFlip`, `IsShadowReflectedIso` on `gluedPDCode`), and general `IsShadowIso` transfer (`reidemeisterEquiv_of_isShadowIso`, `reidemeisterEquiv_transport_overPair`). |
| [Combinatorics.lean](Papers/arxiv_2409_02932/Combinatorics.lean) | Yaglom's Problem 1 enumeration (`15`, `225`, `120`, `8/15`), Lemma 1, Theorem 1 and Figure 30 (`120` Type I, `136` Type II), Theorem 2, Theorem 3 (all `86` `≤ 2`-crossing Type II pairs), examples (`A1C5`, `A1D1`, `C3D3`, `C4C1A`–`C4C1D`), and the `25`-pair list. |
| [CanonicalKnots.lean](Papers/arxiv_2409_02932/CanonicalKnots.lean) | Complete classifications for `withTrefoilShadow` / `A1E2` (Lemma 4: `2` trefoils, `6` trivial) and `withFigureEightShadow` / `D1D2` (Lemma 7: `2` figure-eight, `2` trefoils via R3 + R1, `12` trivial via R2), plus generic shadow-isomorphism transfer lemmas. |
| [RemainingCases.lean](Papers/arxiv_2409_02932/RemainingCases.lean) | Lemma 2 (`7` vertical-symmetry pairs and induced `gluedPDCode` shadow-reflection isomorphisms), Lemma 3 (`A1E1`/`A2E2`/`E1A1`/`E2A2` R1 reductions), Lemma 5 (all `16` trefoil-shadow diagrams), Lemma 6 (all `12` R1-to-trefoil diagrams: `4` trefoils, `12` trivial), Theorem 4 (all `18` figure-eight-shadow diagrams), `full_256_classification`, and `erratum_d1d2_trefoil_witness`. |

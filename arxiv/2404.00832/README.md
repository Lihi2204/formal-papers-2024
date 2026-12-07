# Formalization of *A note on faces of convex sets* (`arXiv:2404.00832v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Stephan Weis, *A note on faces of convex sets*
(`arXiv:2404.00832v3`; *Journal of Convex Analysis* 32:3, 901–919, 2025; special issue
dedicated to R. Tyrrell Rockafellar on his 90th birthday), compiled from
`2024-09-29-JOCA-2620.tex`.

All definitions, propositions, lemmas, theorems, corollaries, remarks, open problems, and
examples from Sections 2–11 of the paper are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2404_00832.lean`](Papers/arxiv_2404_00832/): Root umbrella module re-exporting
  all submodules in `namespace Papers.arxiv_2404_00832`.
- [`Papers/arxiv_2404_00832/Defs.lean`](Papers/arxiv_2404_00832/Defs.lean): Section 2 and Section 4 core definitions
  (`IsExtreme`, `Set.IsConvexFace`, `faceGen`, `faceGenSet`, `algebraicInterior`,
  `IsAlgebraicallyOpen`, `rai`, `IsRelAlgebraicallyOpen`, `IsInternalPoint`, `radialSet`,
  `coneAt`, `symmetricConeAt`, `coneHull`), along with union/intersection closure lemmas for
  extreme sets and convex faces.
- [`Papers/arxiv_2404_00832/FinestLocallyConvex.lean`](Papers/arxiv_2404_00832/FinestLocallyConvex.lean): Section 3,
  characterizing the finest locally convex topology on affine subspaces (Proposition 3.1), the
  existence of complementary linear subspaces (Remark 3.2), and equality of relative interior
  and relative algebraic interior (Corollary 3.3).
- [`Papers/arxiv_2404_00832/FaceGenerated.lean`](Papers/arxiv_2404_00832/FaceGenerated.lean): Section 4, proving
  Alfsen's formula (Proposition 4.1), Corollary 4.2, Lemma 4.3, Borwein–Goebel's
  characterization of internal points (Proposition 4.4), Weis–Shirokov's theorem
  $x \in \mathrm{rai}(F_K(x))$ (Theorem 4.5), and Corollary 4.6.
- [`Papers/arxiv_2404_00832/FacePartition.lean`](Papers/arxiv_2404_00832/FacePartition.lean): Section 5, proving
  Lemmas 5.1 and 5.2, Corollaries 5.3, 5.4, 5.6, and 5.7, Remark 5.5, Proposition 5.8,
  Corollary 5.9, Open Problem 5.10 on faces of intersections, and the infinite-intersection
  counterexample (Example 5.11).
- [`Papers/arxiv_2404_00832/NovelFaces.lean`](Papers/arxiv_2404_00832/NovelFaces.lean): Section 6, proving
  Proposition 6.1, Corollaries 6.2, 6.3, 6.4, and 6.7, and Theorems 6.5, 6.6, and 6.8.
- [`Papers/arxiv_2404_00832/FaceGeneratorsAndDubins.lean`](Papers/arxiv_2404_00832/FaceGeneratorsAndDubins.lean): Sections 7
  and 8, proving Lemma 7.1, Theorem 7.2, Corollaries 7.3, 7.4, and 7.5, Dubins' d-extreme sets
  and d-faces, Theorem 8.1, and Corollaries 8.2, 8.3, and 8.4.
- [`Papers/arxiv_2404_00832/ProbabilityMeasures.lean`](Papers/arxiv_2404_00832/ProbabilityMeasures.lean): Section 9,
  proving Lemma 9.1 on faces of absolutely continuous measures, Theorem 9.2 characterizing
  $F_{\mathcal{P}}(\mu)$ via Radon–Nikodym bounds, and Dubins' Corollary 9.3 characterizing
  $\mathrm{rai}(F_{\mathcal{P}}(\mu))$.
- [`Papers/arxiv_2404_00832/ConvexCores.lean`](Papers/arxiv_2404_00832/ConvexCores.lean): Section 10, proving Csiszár
  and Matúš' theorem on convex cores of Borel probability measures on $\mathbb{R}^d$
  (Theorem 10.1) and its relative algebraic interior characterization (Corollary 10.2).
- [`Papers/arxiv_2404_00832/DiscreteMeasures.lean`](Papers/arxiv_2404_00832/DiscreteMeasures.lean): Section 11,
  characterizing faces and relative algebraic interiors on the probability simplex
  $\Delta_{\mathbb{N}^+} \subset \ell^1(\mathbb{N}^+, \mathbb{R})$ (Lemma 11.1), faces with
  empty relative algebraic interiors (Examples 11.2 and 11.3 and Lemma 11.4), and the norm
  closure and lattice isomorphism for norm-closed faces (Lemma 11.5).

## Formalization Notes

- **Integrability domain in Theorem 10.1**: In the paper, the mean
  $m(\nu) = \int_{\mathbb{R}^d} x\,d\nu(x)$ is defined only for Borel probability measures $\nu$
  whose coordinate functions are $\nu$-integrable. Accordingly, `convexCore_eq_image_probMean`
  makes this implicit domain explicit via the predicate `HasMean ν` (Bochner integrability of
  `id` with respect to `ν`).
- **Notation in Corollary 5.7**: Item 1 of Corollary 5.7 in the source writes $F(y)$ where the
  proof and remaining items refer to $F_K(y)$; `mem_rai_faceGen_tfae` formalizes
  $x \in \mathrm{rai}(F_K(y))$.
- **Carriers in Section 11**: Positive integers $\mathbb{N} = \{1, 2, \dots\}$ are indexed by
  `ℕ+`, and the probability simplex $\Delta_{\mathbb{N}^+}$ is formalized in the real Banach
  space `lp (fun _ : ℕ+ ↦ ℝ) 1` (isometrically identical on real probability mass functions to
  $\Delta_{\mathbb{N}} \subset \ell^1(\mathbb{N}, \mathbb{C})$).

## Source & Attribution

- **Title**: *A note on faces of convex sets*
- **Author(s)**: Stephan Weis
- **Copyright**: Copyright © 2024 Stephan Weis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00832 (`arXiv:2404.00832v3`); Journal of Convex Analysis 32:3, 901-919 (2025); special issue dedicated to R. Tyrrell Rockafellar on his 90th birthday
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

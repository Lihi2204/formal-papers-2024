# Homotopy Similarity of Maps. Maps of the Circle (`arXiv:2406.02526`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. S. Podkorytov, *Homotopy similarity of maps. Maps of the circle* (`arXiv:2406.02526`, `sim-1.tex`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Homotopy similarity of maps. Maps of the circle*
- **Author(s)**: S. S. Podkorytov
- **Copyright**: Copyright © 2026 S. S. Podkorytov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.02526 (`arXiv:2406.02526v3`); arXiv math.AT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate lemma, theorem, and corollary in Sections 1–12 of `sim-1.tex` is formalized in `namespace Papers.arxiv_2406_02526` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no assumed conjecture hypotheses. Cited topological and group-theoretic prerequisites—including alternating wedge-cube coherence, the Euclidean neighborhood retract property of finite Hausdorff CW complexes and open-cover coherent perturbation of ensembles, and Magnus's lower central preimage theorem for free nilpotent groups via Lyndon–Shirshov–Witt bases—are proved from first principles under standard Lean axioms.

## Module Overview

- **`Ensembles.lean`** (§§1–3): Ensembles of pointed continuous maps `Ensemble X Y x₀ y₀`, pointed finite subspaces `FinPointedSet r X x₀`, the coherence filtration `coherentSubgroup`, `r`-coherence and `r`-similarity (`IsCoherent`, `IsMapSimilar`, `IsHomotopySimilar`), functoriality under precomposition and postcomposition (Lemma 2.1 and Corollary 2.2), multiplicativity under binary wedge sums (Lemma 3.1), and `(r + 1)`-coherence of alternating sums over iterated wedge-sum projection cubes.
- **`AdmissibleCouple.lean`** (§4): Typeclass `AdmissibleCouple X x₀ Y y₀` with instantiation on reduced suspensions and pointed homeomorphism transport, the similarity filtration subgroups `similaritySubgroup` (Theorem 4.1), subgroup criteria `α ~_r β ↔ α⁻¹ * β ∈ [X, Y]^{(r+1)}` and `β * α⁻¹ ∈ [X, Y]^{(r+1)}` and normality (Theorem 4.2), and the N-series commutator bound `⁅M^p, M^q⁆ ≤ M^{p+q}` (Theorem 4.3).
- **`CulturedSets.lean`** (§§5–6): Filtered function algebras (`Culture`), cultural morphisms and cultural immersions, weighted polynomial coordinate cultures `ratWeightedCulture` and `intWeightedCulture` with polynomial characterizations and unique rational extension, the truncated free `ℚ`-algebra `TruncFreeAlg`, the unipotent jet group `JetGroup`, and cultural regularity of jet multiplication and exponentiation (Lemmas 6.1 and 6.2).
- **`LyndonShirshovWitt.lean`**, **`MagnusNilpotent.lean`**, **`FactorBases.lean`**, **`MalcevBasis.lean`** (§7): Lyndon–Shirshov–Witt Lie bases over `ℤ`, the free nilpotent group `FreeNilpotentGroup n r`, Magnus's lower central theorem `magnus_preimage_jetFiltration`, torsion-freeness and `ℤ`-bases of lower central factors, the adapted normal cyclic filtration `malcevFiltration`, Mal'cev basis `malcevBasisElem`, coordinate bijections `malcevTailCoord` and `malcevCoord`, linear independence of graded leading parts, and dual coordinate functionals.
- **`LowerCentralCongruences.lean`** (§7): Cultural immersion property of `malcevJetMap` (Lemma 7.1) and cultural regularity together with unique rational polynomial extensions of Mal'cev coordinate multiplication and exponentiation (Lemmas 7.2 and 7.3).
- **`SubgroupCongruences.lean`** (§§8–9): Subgroup step exponents `malcevSubgroupStepExp`, cultural realization of arbitrary subgroups of `FreeNilpotentGroup n r` as preimages of `d_1 ℤ × ⋯ × d_q ℤ` in `ℚ^q` (Lemma 8.1), and characterization of `g_1^{x_1} ⋯ g_n^{x_n} ∈ γ^{r+1} G` in any group `G` by rational polynomials of degree at most `r` and divisibility congruences (Theorem 9.1).
- **`ENR.lean`**, **`OpenCoverPerturbation.lean`** (§10 topological foundation): Proof that every finite CW complex in a Hausdorff space is a Euclidean neighborhood retract, and open-ball coherent homotopic perturbation of ensembles from compact metric spaces into Hausdorff CW complexes via stratified partition-lattice diagonal retractions.
- **`CircleEnsemble.lean`** (§10): Pointed homeomorphism `Circle ≃ₜ ReducedSuspension Bool false`, admissible couple structure on `(Circle, 1; Y, y₀)`, canonical group isomorphism `PointedHomotopySet Circle 1 Y y₀ ≃* FundamentalGroup Y y₀`, and decomposition of `r`-coherent-to-zero circle map ensembles into `π₁(Y, y₀)`-tuples with vanishing `≤ r`-coordinate projections (Lemma 10.1).
- **`ImmanentCulture.lean`** (§7 & §11): The immanent culture `immanentCulture G` of functions `G → ℚ` stratified by `groupFuncDegree` via the discrete Leibniz rule, together with group-tuple indicator factorizations and polynomial vanishing sums.
- **`CircleSimilarity.lean`** (§1 & §11): Tuple-ensemble descent into the lower central series (Lemma 11.1), equality `[S¹, Y]^{(r+1)} = γ^{r+1} π₁(Y, y₀)` on Hausdorff CW complexes (Theorem 11.2), indistinguishability of non-`r`-similar homotopy classes under invariants of order at most `r` (§1), and concrete non-abelian strict filtration witnesses on the figure-eight CW complex `S¹ ∨ S¹`.
- **`CircleInvariants.lean`** (§12): Integral group-ring augmentation ideal `augmentationIdeal`, tuple-product bound into `[G]^{r+1}` (Lemma 12.1), algebraic degree `groupFuncDegree` and homotopy-invariant order `homotopyInvariantOrder` / `circleInvariantOrder` in `WithBot ℕ∞`, equality `ord f = deg f` on Hausdorff CW complexes (Theorem 12.2), classical CW structure on `Circle`, and explicit degree-2 / order-2 witness `quadCircleInvariant`.

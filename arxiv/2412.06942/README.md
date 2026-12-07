# Hausdorff Reflection Preserves Shape (`arXiv:2412.06942v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hausdorff reflection preserves shape*
- **Author(s)**: Diego Mondéjar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.06942 (`arXiv:2412.06942v1`); arXiv math.GN (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Diego Mondéjar, *"Hausdorff reflection preserves shape"* (`arXiv:2412.06942v1`, 9 Dec 2024), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no imported megatheorems and no conditional or open-conjecture assumptions.

Every section, theorem, lemma, corollary, and mathematical example in `arXiv:2412.06942v1` is formalized on canonical topological, metric-ANR, and categorical carriers:

1. **Hausdorff Reflections and Mardešić's Shape Theory (Section 2)**:
   - General topological separation reflections (`TopologicalSpace.IsTopologicalReflection`), surjective reflections, and uniqueness of reflections up to a unique commuting homeomorphism (`Papers.arxiv_2412_06942.reflection_homeomorph_unique`).
   - Sharpe–Beattie–Marsden's three-stage relation hierarchy $R_1 \subseteq R_2 \subseteq R_3$ (`TopologicalSpace.nhdsInseparable`, `TopologicalSpace.nhdsChainSetoid`, `TopologicalSpace.hausdorffSetoid`), the Hausdorff quotient $X_H = X / R_3$ (`TopologicalSpace.HausdorffReflection`), and the categorical left-adjoint reflector `TopCat.hausdorffReflector : TopCat ⥤ TopCat.HausCat`.
   - **Theorem 1**: Mardešić's shape equivalence criterion characterizing continuous maps $f \colon X \to Y$ that induce isomorphisms in `TopCat.ShapeCat` via bijectivity of precomposition $[Y, P] \to [X, P]$ for all metrizable absolute neighborhood retracts $P$ (`Papers.arxiv_2412_06942.isIso_shapeFunctor_map_iff`).

2. **Cylinder Compatibility and Main Theorem (Section 3)**:
   - **Cylinder Lemma** ($(X \times I)_H \simeq_t X_H \times I$): for any topological space $X$ and $I = [0, 1]$, the product map $\mu_X \times \mathrm{id}_I \colon X \times I \to X_H \times I$ is a quotient map (`Papers.arxiv_2412_06942.isQuotientMap_hausdorffReflectionMk_prodMap_id`), and universal Hausdorff descent yields a canonical homeomorphism $(X \times I)_H \simeq_t X_H \times I$ (`Papers.arxiv_2412_06942.hausdorffReflectionProdUnitIntervalHomeomorph`).
   - **Theorem 2**: for every topological space $X$, the Hausdorff reflection $\mu_X \colon X \to X_H$ induces a bijection $[X_H, P] \to [X, P]$ on every Hausdorff space $P$ (`Papers.arxiv_2412_06942.bijective_compLeft_hausdorffReflectionMk`) and an isomorphism $X \cong X_H$ in Mardešić's shape category `TopCat.ShapeCat` (`Papers.arxiv_2412_06942.isIso_shapeFunctor_hausdorffReflectionMk`, `Papers.arxiv_2412_06942.hausdorffReflectionShapeIso`, `Papers.arxiv_2412_06942.nonempty_shapeIso_hausdorffReflection`).

3. **Non-Hausdorff Examples and Inverse Limits of Finite $T_0$ Spaces (Section 4)**:
   - **The punctured circle and line with two origins**: concentric circles $C_1, C_2 \subseteq \mathbb{C}$ modulo $e^{i\theta} \, R \, 2 e^{i\theta}$ for $\theta \in (0, 2\pi)$ (`Papers.arxiv_2412_06942.PuncturedCircle`), proof of non-Hausdorffness at the conflict pair $1$ and $2$ (`Papers.arxiv_2412_06942.not_t2Space_puncturedCircle`), Hausdorff reflection homeomorphism $\mathcal{C}_H \simeq_t S^1$ (`Papers.arxiv_2412_06942.puncturedCircleHausdorffReflectionHomeomorph`), shape isomorphism $\mathcal{C} \cong S^1$ (`Papers.arxiv_2412_06942.puncturedCircleShapeIsoCircle`), shape non-equivalence to a point (`Papers.arxiv_2412_06942.isEmpty_puncturedCircle_shapeIso_punit`), and the line with two origins benchmark (`Papers.arxiv_2412_06942.lineWithTwoOriginsShapeIsoReal`).
   - **Finite topological spaces**: equivalence between $T_1$ separation and discreteness on finite spaces (`Papers.arxiv_2412_06942.t1Space_iff_discreteTopology_of_finite`), discreteness of $X_H$ (`Papers.arxiv_2412_06942.discreteTopology_hausdorffReflection_of_finite`), shape equivalence of every finite space with a finite discrete space (`Papers.arxiv_2412_06942.exists_finite_discrete_shapeIso`), and McCord's four-point connected non-Hausdorff finite $T_0$ pseudocircle whose shape collapses to a point (`Papers.arxiv_2412_06942.McCordPseudocircle`, `Papers.arxiv_2412_06942.mcCordPseudocircleShapeIsoPUnit`).
   - **Inverse systems of finite spaces and Corollary 1**: Kopperman–Wilson / Kopperman–Tkachuk–Wilson finite-$T_0$ open-approximation inverse limit $L(X) = \varprojlim_S X / {\sim_S}$ (`TopologicalSpace.FiniteOpenApproxLimit`), homeomorphism $(L(X))_H \simeq_t X$ for compact Hausdorff $X$ (`Papers.arxiv_2412_06942.finiteOpenApproxLimitHausdorffReflectionHomeomorph`), and **Corollary 1** proving that every compact Hausdorff space has the same shape as the inverse limit of a directed inverse system of finite $T_0$ spaces (`Papers.arxiv_2412_06942.compactHausdorffShapeIsoFiniteOpenApproxLimit`, `Papers.arxiv_2412_06942.exists_directedInverseLimit_finite_t0_shapeIso`), with non-Hausdorff and non-trivial shape witnesses on `unitInterval` and `Circle`.

## Section-to-Module Mapping

| Source section (`arXiv:2412.06942v1`) | Lean module(s) |
|:--- |:--- |
| Section 2: topological reflections, Sharpe–Beattie–Marsden relations $R_1, R_2, R_3$, Hausdorff reflection $X_H = X / R_3$, Mardešić shape category, and Theorem 1 | `PaperLib/Topology/Separation/HausdorffReflection.lean`, `PaperLib/Topology/Shape/Basic.lean`, `Papers/arxiv_2412_06942/ShapePreservation.lean` |
| Section 3: cylinder compatibility lemma $(X \times I)_H \simeq_t X_H \times I$ and Theorem 2 | `Papers/arxiv_2412_06942/ShapePreservation.lean` |
| Section 4, "The punctured circle" (and line with two origins) | `Papers/arxiv_2412_06942/PuncturedCircle.lean`, `Papers/arxiv_2412_06942/ShapePreservation.lean` |
| Section 4, "Finite spaces", "Inverse systems of finite spaces", and Corollary 1 | `PaperLib/Topology/Separation/FiniteApproximation.lean`, `Papers/arxiv_2412_06942/FiniteApproximation.lean` |
| Umbrella re-export | `Papers/arxiv_2412_06942.lean` |

# Strong Law of Large Numbers for Random Sets in Banach Spaces (`arXiv:2410.04832v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All compiled mathematical claims in `arXiv:2410.04832v1` (`main.tex`) hold as stated and are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Strong Law of Large Numbers for Random Sets in Banach spaces*
- **Author(s)**: V. Kadets, O. Zavarzina
- **Copyright**: Copyright © 2024 V. Kadets, O. Zavarzina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04832 (`arXiv:2410.04832v1` / `arXiv:2410.04832v1`); DOI: https://doi.org/10.1007/s13398-025-01776-3; Rev. Real Acad. Cienc. Exactas Fis. Nat. Ser. A-Mat. Volume 119, article number 106 (2025) (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the complete mathematical content of V. Kadets and O. Zavarzina, *Strong Law of Large Numbers for Random Sets in Banach spaces* (`arXiv:2410.04832v1`, `main.tex`), all proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms and no external megatheorems:

- **Sections 1–2 (`RadstromDefs`, `BochnerMultifunction`, `RandomSetDefs`)**: Hausdorff metric and quotient cone $BC(X)$, the dual-unit-sphere Rådström isometric embedding $R : BC(X) \to C_b(S_{X^*}, \mathbb{R})$, Bochner integral and decoded simple-multifunction approximation for multifunctions, motivating non-convex atomic average, random sets, independence, identical distribution, non-cancellation witnesses, and equivalence of the three vector SLLN forms with Beck's $B$-convexity.
- **Section 3 (`FullFormCounterexample`)**: combinatorial shattering lemma, Auerbach's lemma, Rådström $\ell^1$ lower-bound construction, and pointwise as well as in-probability failure of the full form of random-set SLLN in every infinite-dimensional normed space (with an explicit $\ell^2(\mathbb{N}, \mathbb{R})$ witness).
- **Section 4 (`FiniteDimSLLN`)**: compact-envelope full SLLN via Blaschke compactness, convexity of $R(BC(W))$, countable dual-sphere separation, and the finite-dimensional full form of random-set SLLN (with a non-constant expectation witness in $\mathbb{R}^2$).
- **Section 5 (`ReducedFormSLLN`)**: countable Hausdorff-approximation chain, separable reduction lemma for Bochner-integrable multifunctions, countable total dual families, the zero-expectation singleton theorem, Borel-measurable `singletonPoint` selector, and equivalence between Beck's $B$-convexity and the reduced form of random-set SLLN.
- **Sections 6–7 (`IntermediateAndNonConvexSLLN`)**: full form of random-set SLLN in $B$-convex Banach spaces with expectations lying in a common finite-dimensional subspace, intermediate form for common expectation with finite-dimensional span, non-convex full form via Artstein–Kadets convexification, formal statements and structural relations for Open Problems 1–5, and an $\ell^2(\mathbb{N}, \mathbb{R})$ non-vacuity witness.

## Module Map

- `Papers/arxiv_2410_04832.lean` — root import module exporting all seven paper modules.
- `Papers/arxiv_2410_04832/RadstromDefs.lean` — quotient cone $BC(X)$ and Rådström embedding.
- `Papers/arxiv_2410_04832/BochnerMultifunction.lean` — Bochner integral for multifunctions and simple-multifunction characterization.
- `Papers/arxiv_2410_04832/RandomSetDefs.lean` — random sets, independence, identical distribution, and the three SLLN forms.
- `Papers/arxiv_2410_04832/FullFormCounterexample.lean` — infinite-dimensional failure of the full form of random-set SLLN.
- `Papers/arxiv_2410_04832/FiniteDimSLLN.lean` — compact-envelope and finite-dimensional full form of random-set SLLN.
- `Papers/arxiv_2410_04832/ReducedFormSLLN.lean` — separable reduction, zero-expectation singleton theorem, and reduced form of SLLN.
- `Papers/arxiv_2410_04832/IntermediateAndNonConvexSLLN.lean` — finite-dimensional-expectation, intermediate, and non-convex SLLN forms, Open Problems 1–5, and $\ell^2$ witness.

### Reusable `PaperLib` Foundations Used

- `PaperLib.Geometry.Convex.ClosedBoundedConvex` — complete Hausdorff metric cone `ClosedBoundedConvex V` and compact-envelope Blaschke selection.
- `PaperLib.Geometry.Convex.RadstromEmbedding` — dual-unit-ball and dual-unit-sphere Rådström embeddings and operator pushforwards.
- `PaperLib.Analysis.BanachLocalTheory.BConvex` — Beck's $B$-convexity, equivalence with Rademacher type $p > 1$, and the Artstein–Kadets convexification bound.
- `PaperLib.Analysis.BanachLocalTheory.Auerbach` — Auerbach systems and bounded projections onto finite-dimensional subspaces.
- `PaperLib.Probability.Independence.KolmogorovStrongLaw` — Kronecker's lemma and Kolmogorov's strong law of large numbers.
- `PaperLib.Probability.Independence.BanachStrongLaw` — Woyczyński type-$p$ and Beck $B$-convex strong laws of large numbers in Banach spaces.

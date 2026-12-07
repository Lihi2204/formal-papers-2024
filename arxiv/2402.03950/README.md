# Banach algebra mappings preserving the invertibility of linear pencils

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Francois Schulz, *Banach algebra mappings preserving the invertibility of linear pencils* (`arXiv:2402.03950`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Banach algebra mappings preserving the invertibility of linear pencils*
- **Author(s)**: Francois Schulz
- **Copyright**: Copyright © 2024 Francois Schulz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03950 (`arXiv:2402.03950v1`); DOI: https://doi.org/10.1016/j.laa.2024.03.017; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

Let $A$ and $B$ be complex unital Banach algebras (`NormedRing`, `NormedAlgebra ℂ`, `CompleteSpace`), and let $\varphi, \psi : A \to B$ be surjective mappings preserving the invertibility of linear pencils in both directions:
$$\lambda x + y \in G(A) \iff \lambda \varphi(x) + \psi(y) \in G(B) \qquad (x, y \in A,\; \lambda \in \mathbb{C}).$$
If $A$ is semisimple (`Ring.jacobson A = ⊥`) and its socle (`TauCeti.socle A A`) is essential (`TauCeti.IsEssential (TauCeti.socle A A)`), then there exist an invertible element $u \in B^\times$ and a unital $\mathbb{C}$-linear Jordan isomorphism $J : A \simeq_{\mathbb{C}} B$ ($J(1) = 1$, $J(x^2) = J(x)^2$) such that $\varphi(x) = \psi(x) = u J(x)$ for all $x \in A$.

As a consequence, for complex Banach spaces $X$ and $Y$ and surjective mappings $\varphi, \psi : \mathcal{L}(X) \to \mathcal{L}(Y)$ preserving linear pencil invertibility in both directions, either $\varphi(S) = \psi(S) = T S U$ for bounded invertible operators $T : X \simeq_L Y$ and $U : Y \simeq_L X$, or $\varphi(S) = \psi(S) = V S^* W$ for bounded invertible operators $V : X' \simeq_L Y$ and $W : Y \simeq_L X'$, where $X' = \mathrm{StrongDual}\,\mathbb{C}\,X$ and $S^*$ is the Banach-space dual operator.

All results in Sections 2 and 3—together with all cited Banach-algebra and ring-theoretic prerequisites (Vesentini's maximum principle, Liouville's spectral theorem, Zemánek's characterization of the Jacobson radical, Aupetit–Mouton spectral rank and trace theory, the Askes–Brits–Schulz unit-pencil rank formula, the Brešar–Fošner–Šemrl Jordan isomorphism theorem, Herstein's theorem on Jordan homomorphisms onto prime rings, and the Eidelheit–Sourour classification of operator-algebra Jordan isomorphisms)—are formally proved under standard Lean axioms.

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2402_03950` and are re-exported by `Papers/arxiv_2402_03950.lean`.

| Source Item (`main.tex`) | Module | Lean Declaration |
| --- | --- | --- |
| Eq. `\eqref{eqcond}` | `SoclePreservers.lean` | `PreservesLinearPencilInvertibility` |
| Prop. 2.1 | `InvertibilityVariation.lean` | `mem_jacobson_iff_forall_isUnit_add` |
| Prop. 2.2 | `InvertibilityVariation.lean` | `eq_of_forall_add_isUnit_iff` |
| Thm. 2.3 | `InvertibilityVariation.lean` | `eq_of_forall_isUnit_add_iff` |
| Thm. 2.4 | `InvertibilityVariation.lean` | `socleTrace_nondegenerate` |
| Prop. 2.5 | `InvertibilityVariation.lean` | `eq_of_forall_spectralRank_one_add_isUnit_iff` |
| Thm. 3.1 | `LinearPencilPreservers.lean` | `exists_unit_mul_jordanEquiv_of_preservesLinearPencilInvertibility` |
| Lem. 3.2 | `SoclePreservers.lean` | `injective_of_preservesLinearPencilInvertibility` |
| Lem. 3.3 | `SoclePreservers.lean` | `invert_properties_of_preservesLinearPencilInvertibility` |
| Lem. 3.4 | `SoclePreservers.lean` | `homogeneous_of_preservesLinearPencilInvertibility` |
| Thm. 3.5 | `SoclePreservers.lean` | `spectralRank_eq_iff_iSup_isUnit_add` |
| Lem. 3.6 | `SoclePreservers.lean` | `spectralRank_eq_of_preservesLinearPencilInvertibility` |
| Lem. 3.7 | `SoclePreservers.lean` | `socle_linear_bijective_of_preservesLinearPencilInvertibility` |
| Cor. 3.8 | `LinearPencilPreservers.lean` | `exists_operator_pencil_form_of_preservesLinearPencilInvertibility` |

Supporting reusable library modules used:

- `PaperLib.RingTheory.SimpleRing.JordanPrimeExt` — Herstein's theorem on Jordan homomorphisms onto prime rings.
- `PaperLib.Analysis.BanachAlgebra.SpectralVariation` — Vesentini maximum principle, Liouville spectral theorem, Gelfand–Mazur Schur lemma, finite Jacobson density, and Zemánek's radical characterization.
- `PaperLib.Analysis.BanachAlgebra.RieszIdempotent` — Banach-algebra Riesz idempotents, Peirce corner algebras, minimal idempotents, and semisimple socle characterizations.
- `PaperLib.Analysis.BanachAlgebra.SpectralRank` & `SpectralRankDensity` — Aupetit–Mouton spectral rank, socle characterization, openness/density of the maximal-rank set, and the Askes–Brits–Schulz unit-pencil rank formula.
- `PaperLib.Analysis.BanachAlgebra.SocleTrace` — Aupetit–Mouton trace functional on the socle, cyclicity, continuity of `u ↦ tr(u b)`, and trace non-degeneracy.
- `PaperLib.Analysis.BanachAlgebra.InvertibilityJordan` — Brešar–Fošner–Šemrl Jordan isomorphism theorem for two-sided invertibility-preserving linear bijections.
- `PaperLib.Analysis.BanachAlgebra.OperatorJordan` — Operator-algebra socle structure and Eidelheit–Sourour classification of Jordan isomorphisms on `X →L[ℂ] X`.

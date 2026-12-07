# Bounding Regularity of $\mathrm{FI}^m$-Modules (`arXiv:2407.20428v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Wee Liang Gan and Khoa Ta, *Bounding regularity of $\mathrm{FI}^m$-modules* (`arXiv:2407.20428v2`, compiled source `gt-v2_4.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bounding regularity of $FI^m$-modules*
- **Author(s)**: Wee Liang Gan, Khoa Ta
- **Copyright**: Copyright © 2025 Wee Liang Gan, Khoa Ta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20428v2 (`arXiv:2407.20428v2`); arXiv math.RT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every declaration in `Papers.arxiv_2407_20428` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The external results cited in the paper—the homological Grothendieck spectral sequence and its two-row long exact sequence (Weibel, Exercise 5.2.2), Li–Yu Lemma 2.3 and Theorem 1.3 (finite-$t_0$ case), and Church–Ellenberg Theorem A—are proved directly in Lean rather than axiomatized.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2407_20428`, exported through `Papers/arxiv_2407_20428.lean`.

## Module Map

| Module | Contents & Source Correspondence (`gt-v2_4.tex`) |
| --- | --- |
| `Papers/arxiv_2407_20428.lean` | Public umbrella exporting all submodules. |
| `Papers/arxiv_2407_20428/RhoBounds.lean` | Definition 1.5 (`rho`, `rhoPrime`, `rhoDoublePrime`), Lemma 4.3 (`add_rho_sub_le_rho`), Corollary 4.4 (`le_rho_self`), Lemma 4.5 (`rhoPrime_lt_rhoDoublePrime`), and explicit evaluations. |
| `Papers/arxiv_2407_20428/CategoryModules.lean` | Sections 1.1–1.2: $\mathscr{C}$-modules (`CMod`), principal projectives (`principalProj`), free covers and projective retracts, directed skeletal categories (`IsDirectedCat`), Example 1.1 (`IsEICat`, `isDirectedCat_of_skeletal_isEICat`), $\widetilde{V}$, $\mathrm{H}^{\mathscr{C}}_0$, and $\mathrm{H}^{\mathscr{C}}_i$. |
| `Papers/arxiv_2407_20428/AcyclicResolutions.lean` | Homological algebra infrastructure: projective horseshoe lemma, left-derived functor naturality, `IsFAcyclic`, and computation of left-derived functors from $F$-acyclic resolutions. |
| `Papers/arxiv_2407_20428/CartanEilenberg.lean` | Cartan–Eilenberg resolutions of chain complexes, bicomplex row filtration, and identification of the $E^1$-page and vertical differential. |
| `Papers/arxiv_2407_20428/GrothendieckSpectral.lean` | Homological Grothendieck spectral sequence (`grothendieckSpectralSequence`) on `CategoryTheory.SpectralSequence`, $E^2$-page identification, filtration convergence, Serre-class and exact-functor vanishing transfer, degree-1 edge epimorphism (`grothendieckEdgeEpi₁`), and the two-row long exact sequence (`twoRowIn`, `twoRowOut`, `twoRowDiff`). |
| `Papers/arxiv_2407_20428/ProductModules.lean` | Sections 2.1–2.2: product category $\mathscr{A} \times \mathscr{B}$, horizontal/vertical submodules (`horSubmod`, `verSubmod`), Lemma 2.1 (`tildeSubmodule_eq_horSubmodule_sup_verSubmodule`), Eq. (2.2) (`verCompHorHomologyZeroIso`, `horCompVerHomologyZeroIso`), restriction functors, Lemma 2.3 (`restrictRightPrincipalProjIso`, `restrictLeftPrincipalProjIso`), Lemma 2.4 (`restrictRightVerHomologyIso`, `restrictLeftHorHomologyIso`), and acyclicity of $\mathrm{H}^{\mathrm{hor}}_0(P)$ for $\mathrm{H}^{\mathrm{ver}}_0$ (and symmetrically). |
| `Papers/arxiv_2407_20428/FIMModules.lean` | Sections 1.3 & 3.1: categories `FI` and `FIM m`, equivalences `fimOneEquivFI`, `fimSuccEquivProd`, `fimPermEquiv`, degree (`fimDeg`), homological degree (`homDeg`), regularity (`fimReg`), Nakayama's lemma, generation/presentation degrees and Eq. (1.2) (`eq_relation_degree`), shift functors (`shiftFunctor`, `kerShift`, `cokerShift`, `totalShift`, `totalKer`, `totalCoker`), Li–Yu Lemma 2.3, Lemma 3.4 (`fimDeg_le_one_add_totalShift`), and Lemma 3.5 (`isPresentedInDegLE_totalCoker` and sharp $r - 1$ bound). |
| `Papers/arxiv_2407_20428/ProductSpectral.lean` | Section 2.3 & Lemma 3.1: Theorem 2.5 (`prodSpectralSeqI`, `prodSpectralSeqII`, page-2 isomorphisms, filtration convergence, pointwise vanishing transfer, `prodEdgeEpi₁`), equivalence transport and coordinate-permutation invariance (`fimPermPullback`, `fimRestrictRight`, `fimRestrictLeft`), and Lemma 3.1 (`homDeg_zero_fimRestrictRight_kerShift_le`, `homDeg_one_fimRestrictRight_kerShift_le`). |
| `Papers/arxiv_2407_20428/ShiftHomology.lean` | Sections 3.2–3.3: Lemma 3.6 (`leftDerivedCokerShiftOneIso`, `isZero_leftDerivedCokerShift_of_ge_two`), Lemma 3.7 (`shift_tildeSubmodule_eq`, `cHomologyZeroCompCokerShiftIso`), Theorem 3.10(i)–(ii) (`churchIn`/`Out`/`Diff`, `totalChurchIn`/`Out`/`Diff`, exactness and degree bounds), Corollary 3.11 (`fimReg_le_fimDeg_of_lt_top`), Li–Yu Theorem 1.3 (`isZero_cHomology_succ_of_isZero_one`), and Church–Ellenberg Theorem A (`fimReg_le_rho_one`). |
| `Papers/arxiv_2407_20428/MainResult.lean` | Section 4 & Section 1.4: Proposition 4.1 (`homDeg_le_of_restrict_fimReg`), Claim 4.2.1 (`claim_prop2_1`), Proposition 4.2 (`fimReg_le_of_restrictRight_fimReg`), Theorem 1.6 (`fimReg_le_rho`), Corollary 1.7 (`fimReg_le_rho_homDeg`, `fimReg_le_rho_homDeg_lt_top`), and a concrete non-zero, non-free intended-domain witness over $k = \mathbb{Z}$, $m = 2$ (`exists_nondegenerate_witness_fim2`). |

## Main Results

- **Theorem 1.6** (`Papers.arxiv_2407_20428.fimReg_le_rho`): For any commutative ring $k$, $m \ge 1$, $d, r \ge -1$, and $\mathrm{FI}^m$-module $V$ generated in degree $\le d$ and related in degree $\le r$, $\mathrm{reg}(V) \le \rho_m(d, r)$.
- **Corollary 1.7** (`Papers.arxiv_2407_20428.fimReg_le_rho_homDeg`, `Papers.arxiv_2407_20428.fimReg_le_rho_homDeg_lt_top`): For any $m \ge 1$ and $\mathrm{FI}^m$-module $V$ with $t_0(V) < \infty$ and $t_1(V) < \infty$, $\mathrm{reg}(V) \le \rho_m(t_0(V), t_1(V))$.
- **Theorem 2.5** (`Papers.arxiv_2407_20428.prodSpectralSeqI`, `Papers.arxiv_2407_20428.prodSpectralSeqII`): Convergent first-quadrant Grothendieck spectral sequences ${}^I E^2_{pq} = \mathrm{H}^{\mathrm{ver}}_p(\mathrm{H}^{\mathrm{hor}}_q(V)) \Rightarrow \mathrm{H}^{\mathscr{A} \times \mathscr{B}}_{p+q}(V)$ and ${}^{II} E^2_{pq} = \mathrm{H}^{\mathrm{hor}}_p(\mathrm{H}^{\mathrm{ver}}_q(V)) \Rightarrow \mathrm{H}^{\mathscr{A} \times \mathscr{B}}_{p+q}(V)$.
- **Theorem 3.10** (`Papers.arxiv_2407_20428.church_exact_mid`, `church_exact_out`, `church_exact_in`, `totalChurch_exact_mid`, `totalChurch_exact_out`, `totalChurch_exact_in`): Church's long exact sequence for $\mathrm{FI}^m$-modules, both coordinatewise and summed over $[m]$.
- **Corollary 3.11** (`Papers.arxiv_2407_20428.fimReg_le_fimDeg_of_lt_top`): Every finite-degree $\mathrm{FI}^m$-module satisfies $\mathrm{reg}(V) \le \deg(V)$.

## Formalization Notes

All theorems, propositions, lemmas, and corollaries in `gt-v2_4.tex` are formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no substantive statement deviations. External results invoked in the source paper—the homological Grothendieck spectral sequence and its two-row long exact sequence, Li–Yu Lemma 2.3 and Theorem 1.3, and Church–Ellenberg Theorem A—are proved internally within the development.

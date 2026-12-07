# Asymptotic Stability and Strict Passivity of Port-Hamiltonian Descriptor Systems via State Feedback

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and main theorems in **Delin Chu and Volker Mehrmann**, *Asymptotic Stability and Strict Passivity of Port-Hamiltonian Descriptor Systems via State Feedback* (`arXiv:2406.08994v3`).

## Source & Attribution

- **Title**: *Asymptotic Stability and Strict Passivity of Port-Hamiltonian Descriptor Systems via State Feedback*
- **Author(s)**: Delin Chu (Department of Mathematics, National University of Singapore), Volker Mehrmann (Institute of Mathematics, TU Berlin)
- **Copyright**: Copyright © 2024 Delin Chu, Volker Mehrmann (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2406.08994](https://arxiv.org/abs/2406.08994) (`arXiv:2406.08994v3`, submitted 2024-06-13; arXiv `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2406_08994.lean` and `Papers/arxiv_2406_08994/*.lean`), together with this `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2406.08994v3`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions.

- **Section 1**: Linear time-invariant port-Hamiltonian descriptor systems (`\eqref{genphdae}`, `\eqref{lmi-1}`), the quadratic Hamiltonian storage function $\mathcal{H}(x) = \frac{1}{2} x^\top E x$, pointwise and integrated power balance equations (, `\eqref{eq:powerBalanceEq}`), Willems' dissipation inequality (`\eqref{eq:dissIneq}`), proportional state feedback transformations $u = F x + v$ (`\eqref{clo-sys1}`, `\eqref{pa1}`), and Questions 1 and 2.
- **Section 2**: Complex regions $\mathbb{C}_-$, $\mathbb{C}_+$, and $\mathbb{C}_0$, polynomial matrix pencils $s E - A$, regularity, finite eigenvalues, Weierstrass canonical form and index at most one (determinant-degree, subspace, and rank characterizations), column-orthonormal right-nullspace and range basis matrices $\mathcal{S}_\infty(M)$ and $\mathcal{R}(M)$, and Lemmas 2.1, 2.2, and 2.3.
- **Section 3**: Feedthrough $S + N$ kernel and Moore–Penrose projector identities, explicit closed-form stabilizing state feedback construction and necessary and sufficient rank criteria for structure-preserving regularity, index at most one, and asymptotic stability (Theorem 3.1, , `\eqref{con1}`, `\eqref{con1-2}`), explicit closed-form strictly passive state feedback construction and necessary and sufficient Schur-complement criteria for strict passivity (Theorem 3.2, , `\eqref{con2}`), automatic regularity, index at most one, and asymptotic stability under strict passivity answering Question 2, and non-degenerate singular descriptor witnesses and sharpness benchmarks.

## Section-to-Module Mapping

| Paper Section (`arXiv:2406.08994v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2406_08994.lean` | Re-exports all five modules below |
| §1 (: pencil index) & §2 (: $\mathbb{C}_-$, $\mathbb{C}_+$, $\mathbb{C}_0$, $\mathcal{S}_\infty(M)$, $\mathcal{R}(M)$) | `Papers/arxiv_2406_08994/Preliminaries.lean` | `openLHP`, `openRHP`, `imagAxis`, `toComplexMatrix`, `pencilPoly`, `pencilEval`, `IsRegularPencil`, `IsFiniteEigenvalue`, `HasFiniteEigenvaluesInOpenLHP`, `HasPencilIndexAtMost`, `IsIndexAtMostOne`, `isRegularPencil_iff_exists_weierstrass`, `isIndexAtMostOne_iff_natDegree_det`, `isIndexAtMostOne_iff_sup_range_map_ker`, `rightNullBasis`, `rangeBasis`, `isIndexAtMostOne_iff_rank_fromCols_rightNullBasis` |
| §2 (: Lemmas , , ) | `Papers/arxiv_2406_08994/Section2Lemmas.lean` | `lemma1_finiteEigenvalues_in_openLHP_iff`, `lemma1_isUnit_sub_iff`, `lemma1_char`, `lemma2_finiteEigenvalues_in_openLHP`, `lemma3_regular_and_indexAtMostOne` |
| §1 (: `\eqref{genphdae}`, `\eqref{lmi-1}`, , `\eqref{clo-sys1}`, `\eqref{pa1}`) & §3 (feedthrough Moore–Penrose projectors) | `Papers/arxiv_2406_08994/PortHamiltonianSystem.lean` | `phStructureMatrix`, `phDissipationMatrix`, `IsPHDescriptorSystem`, `phStorageFun`, `IsPHDescriptorSolutionAt`, `IsPHDescriptorSolutionOn`, `hasDerivAt_phStorageFun_powerBalance`, `deriv_phStorageFun_powerBalance`, `phStorageFun_sub_eq_integral_powerBalance`, `phStorageFun_sub_le_integral_supply`, `closedLoopJ`, `closedLoopR`, `closedLoopG`, `closedLoopP`, `closedLoopW`, `IsClosedLoopPH`, `IsClosedLoopStrictlyPassive`, `isPHDescriptorSolutionAt_closedLoop_iff`, `range_sub_mul_feedback_le_of_closedLoopPH`, `exists_singular_phDescriptorSystem_strictlyPassive_fin_two` |
| §3 (: Theorem , `\eqref{con1}`, `\eqref{con1-2}`) | `Papers/arxiv_2406_08994/AsymptoticStability.lean` | `theorem1StabilizingFeedback`, `theorem1StabilizingFeedback_isClosedLoopPH`, `theorem1StabilizingFeedback_rank_closedLoopR`, `theorem1StabilizingFeedback_spec`, `theorem1_stabilization_iff` |
| §1 & §3 (: Theorem , `\eqref{con2}`, witnesses & sharpness) | `Papers/arxiv_2406_08994/StrictPassivity.lean` | `strictPassivitySchurMatrix`, `theorem2StrictlyPassiveFeedback`, `theorem2StrictlyPassiveFeedback_spec`, `theorem2_strictlyPassive_iff`, `IsClosedLoopStrictlyPassive.regular_indexAtMostOne_and_openLHP`, `question2_regular_indexAtMostOne_strictlyPassive_iff`, `exists_singular_indexTwo_phDescriptorSystem_stabilizable_and_sharp` |

See `## Formalization Notes` for formalization notes status (`None.`).

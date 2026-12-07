# Holomorphic Retracts in the Lie Ball and the Tetrablock (`arXiv:2406.18396v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gargi Ghosh and Włodzimierz Zwonek, *"Holomorphic retracts in the Lie ball
and the tetrablock"* (`arXiv:2406.18396v1`, `math.CV`), exported through `Papers/arxiv_2406_18396.lean`
in `namespace Papers.arxiv_2406_18396`.

All declarations and theorems in this formalization depend only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external `PaperLib` megatheorem axioms
and no conditional conjecture or preprint hypotheses.

## Source & Attribution

- **Title**: *Holomorphic retracts in the Lie ball and the tetrablock*
- **Author(s)**: Gargi Ghosh, Włodzimierz Zwonek
- **Copyright**: Copyright © 2024 Gargi Ghosh, Włodzimierz Zwonek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18396 (`arXiv:2406.18396v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_18396/Basic.lean` | Canonical domain carriers (`lieBall`, `symmMatrixTwoBall`, `tetrablock`, `royalVariety`, `tetrablockSymmetrizedSlice`) and invariant-geometry predicates (`IsHolomorphicRetraction`, `IsHolomorphicRetract`, `IsComplexSubmanifold`, `IsComplexGeodesic`, `IsLempertDomain`, `kobayashiIndicatrix`, `IsProperHolomorphicMultiplicity`). |
| `Papers/arxiv_2406_18396/LempertRetracts.lean` | Section 1.2: Cartan–Carathéodory–Kaup–Wu submanifold structure of retracts, tautness of bounded convex domains, Remark 1.3, Proposition 1.4, Proposition 1.5, and Proposition 1.6. |
| `Papers/arxiv_2406_18396/IndicatrixUniqueness.lean` | Sections 1.3–1.4: Proposition 1.7, Remark 1.8, Remark 1.9, Theorem 1.10, Remark 1.11, and extremal-dimension submanifold characterizations ($k = 0$ and $k = \dim_{\mathbb{C}} E$). |
| `Papers/arxiv_2406_18396/LiftingRetracts.lean` | Section 3: unbranched covering away from the critical locus, Proposition 3.1 (`lifting_holomorphic_retracts`), and Remark 3.2 (`IsHolomorphicRetract.isSimplyConnected`). |
| `Papers/arxiv_2406_18396/ComplexEllipsoids.lean` | Section 3, Example 3.3: complex ellipsoids $\mathcal{E}(p)$, properness and multiplicity $\prod_j p_j$ of the power map $\pi_p : \mathcal{E}(p) \to \mathbb{B}_n$, and lifting retracts omitting coordinate hyperplanes. |
| `Papers/arxiv_2406_18396/LieBallProperties.lean` | Section 2: Lie norm and convexity of $L_n$, slices $L_k \times \{0\}^{n-k}$, $L_2 \cong \mathbb{D}^2$, Remark 2.1, Subsection 2.1 Euclidean-ball retract in $L_{2n}$, transitive automorphisms of $L_3$, and Lempert property on $L_3$ and $R_{III}(2)$. |
| `Papers/arxiv_2406_18396/LieBallRetracts.lean` | Section 2 & Theorem 1.1: Remark 2.2 (and Eq. (2.2)) rank-$1$ linear retractions of $\mathbb{D}^2$, classification of $2$-dimensional linear retracts of $L_3$, Theorem 2.3, and Theorem 1.1. |
| `Papers/arxiv_2406_18396/TetrablockBasic.lean` | Sections 4.1–4.2: biholomorphism $\psi : L_3 \xrightarrow{\sim} R_{III}(2)$, the $2$-proper map $\Lambda : R_{III}(2) \to \mathbb{E}$, linear-fractional characterizations, star-convexity, Young's automorphisms, and Example 4.2 (Bassanelli's retracts omitting $\mathcal{J}(\Lambda)$). |
| `Papers/arxiv_2406_18396/TetrablockIndicatrix.lean` | Section 4.3: tautness of $\mathbb{E}$, Abouhajar–White–Young extremal discs and Kobayashi–Royden metric at $0$, Lemma 4.3, Lemma 4.4, Remark 4.5, and uniqueness of the linear retraction onto $V_t$ ($t \in [0, 1)$). |
| `Papers/arxiv_2406_18396/TetrablockSlices.lean` | Sections 4.1, 4.2 & 4.4: $2$-dimensional retracts of $R_{III}(2)$, canonical retracts $\mathcal{R} \cong \mathbb{D}^2$ and $N_1 \cong \mathbb{G}_2$, and second-order Schwarz exclusion of slope subspaces $V_t$ for $t \in [0, 1)$. |
| `Papers/arxiv_2406_18396/TetrablockRetracts.lean` | Sections 1.1, 4.2 & 4.4: lifting retracts of $\mathbb{E}$ omitting $\mathcal{R}$, exact uniqueness of $\mathcal{R}$ and $N_1$ at $0$, Theorem 4.1, $1$-dimensional retracts of $\mathbb{E}$, and Theorem 1.2 classifying all holomorphic retracts of $\mathbb{E}$. |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2406_18396` |
|:--- |:--- |
| **Theorem 1.1** (lines 369–372) | `lieBall_three_retract_classification`, `lieBall_three_two_dim_retract_eq_automorphism_image`, `lieBall_three_two_dim_retract_biholomorphic` |
| **Theorem 1.2** (second main theorem, lines 383–388) | `tetrablock_retract_classification`, `tetrablock_one_dim_retract_eq_geodesic` |
| **Remark 1.3** (lines 423–432) | `IsHolomorphicRetract.isWeaklyTotallyGeodesic_of_pos_dim`, `IsHolomorphicRetract.isExtensionSet` |
| **Proposition 1.4** (lines 434–438) | `IsHolomorphicRetract.exists_isComplexGeodesic_eq` |
| **Proposition 1.5** (lines 443–444) | `IsHolomorphicRetract.isLempertSubmanifold`, `IsHolomorphicRetract.isExtensionSet`, `IsHolomorphicRetract.submanifoldCaratheodory_and_lempert_eq`, `IsHolomorphicRetract.isTautSet` |
| **Proposition 1.6** (lines 447–452) | `eqOn_comp_retraction_of_unique_normalizedLeftInverse`, `eqOn_comp_retraction_of_unique_leftInverse` |
| **Proposition 1.7** (lines 473–474) | `IsHolomorphicRetraction.isLinearRetractionOn_fderiv_kobayashiIndicatrix`, `IsHolomorphicRetract.isLinearRetractOn_kobayashiIndicatrix`, `IsHolomorphicRetract.isLinearRetractOn_caratheodoryIndicatrix` |
| **Remark 1.8** (lines 475–476) | `kobayashiIndicatrix_zero_eq_self_of_balanced_convex`, `isBiholomorphicOn_linearRetraction_of_balanced_convex` |
| **Remark 1.9** (lines 479–489) | `retract_eq_geodesic_union_of_unique_geodesics` |
| **Theorem 1.10** (lines 498–504) | `uniqueness_of_retracts_of_fderiv_inv`, `uniqueness_of_retracts_of_fderiv_inv_of_isBounded` |
| **Remark 1.11** (lines 506–508) | `uniqueness_of_retracts_of_eq_tangentSpaceAt`, `uniqueness_of_retracts_of_eq_tangentSpaceAt_of_isBounded` |
| **Remark 2.1** (lines 523–525) | Formalized in `Papers/arxiv_2406_18396/LieBallProperties.lean` (vanishing of holomorphic graphs over $L_2$ in $L_3$) |
| **Remark 2.2** and **Eq. (2.2)** (lines 542–549) | `bidiscLinearRetraction`, `bidiscCircleLinearRetraction`, `bidisc_rank_one_linearRetraction_classification` |
| **Theorem 2.3** (lines 553–573) | `exists_lieBallLinearIso_twoSlice_of_isLinearRetractOn`, `lieBall_three_two_dim_retract_eq_automorphism_image`, `lieBall_three_two_dim_retract_biholomorphic` |
| **Subsection 2.1** (lines 596–604) | Formalized in `Papers/arxiv_2406_18396/LieBallProperties.lean` (Euclidean unit ball retract in $L_{2n}$) |
| **Proposition 3.1** (lines 615–626) | `exists_holomorphicRetraction_lift_of_mem_fiber`, `exists_fin_lifted_holomorphic_retracts`, `lifting_holomorphic_retracts` |
| **Remark 3.2** (lines 639–641) | `IsHolomorphicRetract.isSimplyConnected`, `IsHolomorphicRetract.isSimplyConnected_of_starConvex` |
| **Example 3.3** (lines 644–656) | `complexEllipsoid`, `ellipsoidProj`, `isProperHolomorphicMultiplicity_ellipsoidProj`, `ellipsoid_lifted_affine_retract`, `ellipsoid_two_one_lifted_disc_retract_witness` |
| **Subsection 4.1** (lines 662–666) | `isBiholomorphicOn_lieBallThreeToSymmMatrix`, `isProperHolomorphicMultiplicity_tetrablockMap`, `symmMatrixTwoBall_two_dim_retract_eq_automorphism_image`, `symmMatrixTwoBall_two_dim_retract_biholomorphic_bidisc` |
| **Theorem 4.1** (lines 672–683 & 822–835) | `tetrablock_two_dim_retract_biholomorphic`, `tetrablock_two_dim_retract_disjoint_royalVariety`, `tetrablock_two_dim_retract_inter_royalVariety`, `eq_royalVariety_of_tangentSpaceAt_zero`, `eq_tetrablockSymmetrizedSlice_of_tangentSpaceAt_zero`, `not_exists_retract_tangentSpaceAt_tetrablockSlopeSubspace_lt_one` |
| **Example 4.2** (lines 695–736) | `bassanelliAut`, `isBiholomorphicOn_bassanelliAut`, `disjoint_image_bassanelliAut_criticalSet` |
| **Lemma 4.3** (lines 751–770) | `tetrablock_estimate_one`, `tetrablock_estimate_two` |
| **Lemma 4.4** (lines 775–794) | `tetrablock_closedIndicatrix_linearRetract_subspace` |
| **Remark 4.5** (lines 808–819) | `isLinearRetractionOn_tetrablockPlaneRetraction`, `isLinearRetractionOn_tetrablockSlopeRetraction`, `tetrablock_indicatrix_linearRetract_up_to_linearAut`, `eq_tetrablockSlopeRetraction_of_lt_one` |

## Formalization Notes

- **Annulus fixed-point example (Section 1.2, `main.tex:417–419`)**: On the open annulus $A(0; 1/r, r)$ ($1 < r$), the holomorphic self-map $F(\lambda) = -\lambda$ has empty fixed-point set (which is disconnected under Lean's nonemptiness convention for `IsConnected`, formalized as `annulus_neg_fixedPointsOn_empty`), while the holomorphic involution $F(\lambda) = \lambda^{-1}$ has nonempty disconnected fixed-point set $\{-1, 1\}$ (formalized as `annulus_inv_fixedPointsOn_not_isPreconnected`). Both are formalized in `Papers/arxiv_2406_18396/LempertRetracts.lean` to illustrate that fixed-point sets of holomorphic self-maps need not be retracts.

## Notes on Remarks and Concluding Discussion

- **Remark 2.4 (`main.tex:592–594`)**: Remarks that combining Theorem 2.3 and Proposition 1.4 with
  Maciaszek's polynomial extension characterization in $L_3$ describes the polynomial extension
  sets of $L_3$; the general direction that every holomorphic retract is a norm-preserving bounded
  holomorphic extension set (`main.tex:428–432`) is formalized as
  `IsHolomorphicRetract.isExtensionSet`.
- **Subsection 4.5 (`main.tex:837–841`)**: Concluding qualitative discussion summarizing the
  classification theorems established in Sections 2 and 4 (`lieBall_three_retract_classification`
  and `tetrablock_retract_classification`).

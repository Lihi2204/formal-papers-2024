# Burns-Krantz Rigidity in Non-Smooth Domains (`arXiv:2409.10700`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Włodzimierz Zwonek, *Burns-Krantz rigidity in non-smooth domains*
(`arXiv:2409.10700`, Can. Math. Bull. 68 (2025), 1037–1046, DOI `10.4153/S0008439525000311`).

## Source & Attribution

- **Title**: *Burns-Krantz rigidity in non-smooth domains*
- **Author(s)**: Włodzimierz Zwonek
- **Copyright**: Copyright © 2024 Włodzimierz Zwonek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10700 (`arXiv:2409.10700v1`); DOI: https://doi.org/10.4153/S0008439525000311; Can. Math. Bull. 68 (2025) 1037–1046
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Theorem Coverage

Every mathematical definition, lemma, proposition, claim, theorem, and quantitative remark in
`main.tex` (compiled lines 1–636) is formalized and proved without
omission (`0` `sorry`s, `0` skipped claims; Section 5 consists solely of open problems and prose
discussion). All declarations reside in `namespace Papers.arxiv_2409_10700`.

| Module | Source correspondence | Main declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2409_10700.lean` | Paper umbrella | Public re-export of all seven paper submodules |
| `Papers/arxiv_2409_10700/DiscRigidity.lean` | Section 1: Burns–Krantz rigidity, complex geodesics, Proposition 1.1 & Remark 1.2 | `IsBurnsKrantzAt`, `HasBurnsKrantzRigidityAt`, `IsLeftInverse`, `IsLeftInverseUpToAut`, `IsComplexGeodesic`, `IsComplexGeodesic.kobayashiDistOn_eq`, `IsComplexGeodesic.lempertDistOn_eq`, `IsLipschitzAtBoundaryPt`, `unitDisc_burns_krantz`, `unitDisc_huang_lemma`, `IsLeftInverse.boundary_value_eq_one`, `proposition_invariance_left_inverse`, `proposition_invariance_left_inverse_upToAut`, `remark_eqOn_geodesic_of_boundary_preimage`, `exists_non_id_isBurnsKrantzAt_witness` |
| `Papers/arxiv_2409_10700/PolydiscLeftInverse.lean` | Section 2: Remark on unique left inverses & Part A of Theorem 2.2 | `polydisc_unique_left_inverse`, `polydisc_isComplexGeodesic_of_coord_id`, `polydisc_isLeftInverse_iff`, `polydisc_unique_left_inverse_at`, `exists_nonaut_geodesic_coord`, `polydisc_burns_krantz_boundary_coords` |
| `Papers/arxiv_2409_10700/Polydisc.lean` | Section 2: Smooth-boundary case, Claim & Theorem 2.2 | `polydisc_burns_krantz_smooth`, `polydisc_diagonal_extension_claim`, `theorem_burns_krantz_polydisc`, `bidisc_burns_krantz_witnesses`, `not_isBurnsKrantzAt_neg_bidisc` |
| `Papers/arxiv_2409_10700/SymmetrizedBidiscGeodesics.lean` | Section 3: Symmetrized bidisc, $\Psi_\omega$, and Remark 3.2 geodesics | `symmetrizedBidiscShilovBoundary`, `psi`, `mem_symmetrizedBidisc_iff_psi`, `not_continuousAt_psi_two_mul_sq`, `not_isLipschitzAtBoundaryPt_psi_two_mul_sq`, `royalGeodesic`, `royalGeodesic_isComplexGeodesic`, `psi_royalGeodesic_isLeftInverseUpToAut_iff`, `flatGeodesic`, `flatGeodesic_isComplexGeodesic`, `flatGeodesic_ne_two_one`, `psi_flatGeodesic_isBiholomorphicOn`, `geodesicFt`, `geodesicFt_deriv_one`, `psi_geodesicFt_deriv_zero_iff` |
| `Papers/arxiv_2409_10700/SymmetrizedBidiscShilov.lean` | Section 3: Intrinsic `Complex.shilovBoundary` bridge & geodesic boundary traces | `finTwoEquivProd`, `shilovBoundary_closure_symmetrizedBidisc`, `flatGeodesic_mem_shilov`, `geodesicFt_mem_shilov` |
| `Papers/arxiv_2409_10700/SymmetrizedBidisc.lean` | Section 3: Global left-inverse uniqueness for $f_t$ & Theorem 3.1 | `geodesicFt_isComplexGeodesic`, `psi_geodesicFt_isLeftInverseUpToAut_iff`, `geodesicFt_isLeftInverse_iff`, `symmetrizedBidisc_burns_krantz_at_one_add_ne_one`, `symmetrizedBidisc_burns_krantz_at_two_one`, `theorem_burns_krantz_symmetrized_bidisc`, `symmetrizedBidisc_shilov_witnesses` |
| `Papers/arxiv_2409_10700/BoundedSymmetricDomains.lean` | Section 4: Polydisc projection reduction (Remark 4.1) & matrix balls $D_I(n)$ (Remark 4.2) | `polydiscProj`, `polydiscSlice`, `IsPolydiscBoundaryProjected`, `polydiscProj_comp_eq_on_polydiscSlice`, `remark_bounded_symmetric_domain_burns_krantz_on_geodesic`, `remark_bounded_symmetric_domain_burns_krantz_at_origin`, `remark_bounded_symmetric_domain_burns_krantz`, `matrixTwoBall_diagProj_boundary`, `isPolydiscBoundaryProjected_matrixTwoHarishChandraDomain`, `matrixTwoBall_burns_krantz`, `matrixBall_diagProj_boundary_not_of_three_le`, `matrixBall_diagProj_boundary_iff`, `matrixDiagFirstCLE`, `isPolydiscBoundaryProjected_matrixBall_iff`, `matrixTwoBall_witnesses` |

## Formalization Notes

- **Zero errata in the source paper**: Every theorem, proposition, claim, and remark in `main.tex`
  (lines 1–636) holds as stated.
- **Boundary membership in `HasBurnsKrantzRigidityAt`**: `HasBurnsKrantzRigidityAt D p` conjoins
  `p ∈ frontier D` with `∀ F, IsBurnsKrantzAt D p F → Set.EqOn F id D`, preventing vacuous
  satisfaction at interior or exterior points where `IsBurnsKrantzAt D p F` is false. An explicit
  two-disc boundary example (`exists_non_id_isBurnsKrantzAt_witness`) witnesses a boundary point
  `p ∈ frontier D` where a non-identity map satisfies `IsBurnsKrantzAt D p F` and
  `¬ HasBurnsKrantzRigidityAt D p`.
- **Proposition 1.1 boundary value deduction**: In Proposition 1.1 (`main.tex`, line 280), if
  `f : 𝔻 → D` extends to `1` with `f(1) = p` and `G : D → 𝔻` is a left inverse to `f` extending to
  `p` with `G(p) = gp`, then `gp = 1` follows automatically along the radial approach `r → 1⁻`
  (`IsLeftInverse.boundary_value_eq_one`), so `proposition_invariance_left_inverse` does not assume
  `gp = 1` as an extra hypothesis.
- **Intrinsic Shilov boundary and invariant distances**: `IsComplexGeodesic` is connected directly
  to `PaperLib`'s `Complex.kobayashiDistOn` and `Complex.lempertDistOn`
  (`IsComplexGeodesic.kobayashiDistOn_eq`, `IsComplexGeodesic.lempertDistOn_eq`), and
  `symmetrizedBidiscShilovBoundary` is proved equal to `PaperLib`'s intrinsic analytic Shilov
  boundary `Complex.shilovBoundary` of `closure Complex.symmetrizedBidisc` via `finTwoEquivProd`
  (`shilovBoundary_closure_symmetrizedBidisc`).
- **Boundedness in Section 4, Remark 4.1**: In Remark 4.1 (`main.tex`, lines 486–499), boundedness
  of the ambient domain `D ⊂ ℂⁿ` (`Bornology.IsBounded D`, automatic for Harish-Chandra bounded
  symmetric domains) supplies the $H^\infty(\mathbb{D})$ radial-limit and Poisson-integral step
  showing the complementary coordinates $(F \circ f)_{r+1}, \dots, (F \circ f)_n$ vanish on
  $\mathbb{D}$.
- **Sharp `n ≤ 2` characterization in Remark 4.2**: Using the general diagonal-first coordinate
  equivalence `matrixDiagFirstCLE n : EuclideanSpace ℂ (Fin n × Fin n) ≃L[ℂ] (Fin (n * n) → ℂ)`,
  both the positive case (`n ≤ 2`) and the negative counterexample (`n ≥ 3`) are proved as a single
  equivalence `isPolydiscBoundaryProjected_matrixBall_iff` on `IsPolydiscBoundaryProjected`.

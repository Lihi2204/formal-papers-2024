# Formalization of `arXiv:2402.01474v3`: Eigenvalues of the Magnetic Dirichlet Laplacian on Disks in the Strong Field Limit

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Eigenvalues of the magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field limit*
- **Author(s)**: Matthias Baur, Timo Weidl
- **Copyright**: Copyright © 2024 Matthias Baur, Timo Weidl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01474 (`arXiv:2402.01474v3`, submitted 2024-02-02); DOI: https://doi.org/10.1007/s13324-024-01008-8; arXiv math.SP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Original language**: English (`sn-article.tex`, `arXiv:2402.01474v3`).
- **Formalization notes**: None (`## Formalization Notes`).
- **Paper coverage**: Every proved mathematical definition, lemma, proposition, theorem, corollary, and proof argument in `sn-article.tex` is formalized in `namespace Papers.arxiv_2402_01474`. Numerical eigenvalue and Kummer-root plots (Figures 1 and 2, with the unit-area disk domain `D_{1/√π}` from Figure 1 instantiated via `unitAreaDisk`) and the authors' explicit unproved future-work convergence-rate remark Eq. (9) (`sn-article.tex:381-385`) are noted as non-proved remarks/illustrations in the source paper.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2402_01474` and are re-exported by `Papers/arxiv_2402_01474.lean`:

| Module | Main Contents | Source Correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_01474/BranchAsymptotics.lean` | Open disk `diskDomain`, Kummer branches `diskBranch`, spatial-parameter root inversion (`lem_am_zm_roots`), lower bound and two-term strong-field expansion (`eigenvalue_asymptotics_disk`) | §2.1–2.2, §3 (`thm:eigenvalue_asymptotics_disk`, `lem:am_zm_roots`) |
| `Papers/arxiv_2402_01474/DiskBasis.lean` | Angular harmonic polynomials `angHarmonic`, Cartesian-smooth eigenfunctions `diskEigenfunRaw`, magnetic Sobolev lifting `diskEigenfunForm`, weak variational eigenvalue equation | §2.1 |
| `Papers/arxiv_2402_01474/DiskLowSpectrum.lean` | Explicit branch-line intersections (`magnetic_disk_lambda_explicit`), branch ordering (`diskBranch_lowest_lt_other`), Kummer negative-tail lemma (`kummer_M_delta_eps`), radius-uniform branch excess bounds | §4.1 (`cor:magnetic_disk_lambda_explicit`, `lem:kummer_M_delta_eps`) |
| `Papers/arxiv_2402_01474/KummerSturmLiouville.lean` | Weighted radial Sturm–Liouville Green's operator and `L²((0, R); r dr)` completeness of the Kummer radial eigenfunctions | §2.1 (radial completeness) |
| `Papers/arxiv_2402_01474/DiskCompleteness.lean` | Orthonormality via `kummerM_green_identity`, angular Fourier completeness, and full `L²(D_R; ℂ)` Hilbert eigenbasis `diskHilbertBasis` | §2.1 (disk eigenbasis completeness) |
| `Papers/arxiv_2402_01474/DiskSortedSpectrum.lean` | Finite sublevel sets, sorted Courant–Fischer eigenvalue identification (`cor_magnetic_disk_lambda_lowest`), Helffer–Persson Sundqvist asymptotic, single-disk Pólya bound (`magnetic_polya_disk`) | §2.2, §4.1 (`cor:magnetic_disk_lambda_lowest`) |
| `Papers/arxiv_2402_01474/PolyaSharpness.lean` | Domain inclusion (`prop_basics_domain_inclusion_principle`), finite disjoint disk unions (`magnetic_polya_disjoint_disks`), Vitali disk packing, general-domain sharpness (`thm_magnetic_polya_general_set`), infimum limit (`tendsto_iInf_eigenvalue_div_polya`), and Remark 1 equivalence (`thm_magnetic_polya_iff_tendsto_iInf`) | §2.2, §4.2–4.3 (`prop:basics_domain_inclusion_principle`, `thm:magnetic_polya_general_set`, `eq:lim_polya_excess_factor`) |
| `Papers/arxiv_2402_01474/RieszMeansSharpness.lean` | Cited magnetic spectral bounds Eqs. (4), (5), (7), sharpness of excess factors `R_γ` for `γ = 0`, `0 < γ < 1`, `γ ≥ 1` (`cor_magnetic_disk_trace`), and `unitAreaDisk` (`|D_{1/√π}| = 1`) non-vacuity witnesses | §1, §2.2, §4.4 (`cor:magnetic_disk_trace`, Fig. 1) |

## Supporting `PaperLib` Foundations

Paper-independent analytical prerequisites verified under standard Lean axioms:

- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSmoothness`, `KummerRoots`, `KummerParamRoots`, `Generalized2F2` — Kummer confluent hypergeometric regularity, Wronskian/Green identities, sorted spatial and parameter root inversions, and ${}_2F_2$ asymptotics.
- `PaperLib.Analysis.Spectral.MagneticDirichletForm`, `MagneticDirichletSymmetries`, `MagneticDirichletCompactness`, `MagneticDirichletSpectrum` — symmetric-gauge magnetic Dirichlet form domain, domain embedding, magnetic translation and field-reversal symmetries, diamagnetic Rellich compactness, Courant–Fischer variational spectrum, and disjoint-union spectral decomposition.
- `PaperLib.Analysis.Spectral.MagneticLandauModes`, `MagneticRieszMeans`, `MagneticWeylAsymptotics` — scaled Hermite Landau modes, Berezin–Li–Yau / Erdős–Loss–Vougalter `γ = 1` bound for all `B ∈ ℝ`, Aizenman–Lieb identity, Frank's Lemma 3.31, excess-factor bounds (`γ ≥ 0`), and magnetic Weyl Riesz-mean lower asymptotics (`γ > 0`).

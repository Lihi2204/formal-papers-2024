# The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a Symplectic Reduction

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2410_06930`) of Henrique Vitório's paper
*"The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a Symplectic
Reduction"*, `arXiv:2410.06930` (2026-06-24), from
`Spectralflow_Maslovreduction.tex`.

## Source & Attribution

- **Title**: *The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a Symplectic Reduction*
- **Author(s)**: Henrique Vitório
- **Copyright**: Copyright © 2026 Henrique Vitório (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06930 (`arXiv:2410.06930v3`, 2026-06-24); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

*(Provenance note: `arXiv:2410.06930` provides `SOURCE_LICENSE.txt` and compiled TeX/BibTeX sources without a separate `arxiv_metadata.json` file; metadata above matches `SOURCE_LICENSE.txt` and `Spectralflow_Maslovreduction.tex`.)*

## Scope

- **Compiled coverage**: Covers all formalizable definitions, lemmas, propositions, and theorems in Sections 1–4.3 (strictly through `\end{document}` at line 827 of `Spectralflow_Maslovreduction.tex`), including:
  - Section 2 (`lemmaperpperp`, `lemmaalgebraic`, `lemmadensity`),
  - Section 3 (`eq489`, Properties 1–5, `lemmakernel`),
  - Section 3.1 (`sectionproof`: `lemmaclosedpath`, `lemmanondegenerate`, path-connectedness of $\hat{\mathfrak{F}}_*(V) \cap GL(V)$, `lemmaW`, Equations `(307)`, essentially positive/negative spectral-flow branches, and **Theorem 1.1** `maintheorem` / `(2)`),
  - Section 4.1 (`lemmafredholmpair`, `thmmaslovfredholm`),
  - Section 4.2 (`sectionreduction`: symplectic reduction $(\mathds{W}/\mathds{W}^{\perp_\omega}, \overline{\omega})$, open locus $\mathcal{O}$, and `lemmareduction` + Claim),
  - Section 4.3 & Section 1 (`sectionproofreduction`, **Theorem 1.2** `thmreduction` / `(3)`), together with concrete separable infinite-dimensional non-vacuity witnesses on $\ell^2(\mathbb{N})$ and $\ell^2(\mathbb{N}) \oplus_2 \ell^2(\mathbb{N})$.
- **Upstream canonical carriers and cited background**:
  - Linear symplectic orthogonal complements and quotient reduction `TauCeti.SymplecticForm.ReducedSpace`, `IsIsotropic`, `IsCoisotropic`, `IsLagrangian` come from `TauCeti.Geometry.Symplectic.{LinearReduction, Lagrangian.Basic}`.
  - Hilbertable spaces, finite-dimensional Ballmann–Thorbergsson–Ziller inertia restriction (Equation `(1)`), Schur-complement spectral flow, Equation `(489)`, Properties 1–5 of Section 3, `ContinuousSymplecticForm`, `HilbertableLagrangianGrassmannian`, `FredholmLagrangianGrassmannian`, `lemmafredholmpair`, `SpectralFlow.maslovIndex`, and `thmmaslovfredholm` are imported from `PaperLib.Analysis.Spectral.SpectralFlow.{Hilbertable, FiniteDimInertia, SchurSpectralFlow, SpectralFlowHomotopy, SymplecticGrassmannian, FredholmPair, FredholmMaslov}`.
- **Expository remark outside formal theorems**: The Section 1 remark following Theorem 1.2 discussing the infinite-dimensional Hörmander index $\sigma_{\mathrm{Hör}}(\ell(a), \ell(b); L_0', L_0)$ (whose proof relies on an unproved sketch equality $\mu_{L_0'}(\ell, [a,b]) = \mu_{\overline{L}_0}(\overline{\ell}, [a,b])$) is unproved prose commentary in the source and is not asserted as a theorem here.
- **Statement repair in Theorem 1.2 Item 3**: Item 3 of Theorem 1.2 (`thmreduction`) writes $(\pi|_{E_t})^{-1}$ rather than $(\pi|_{\tilde{E}_t})^{-1}$ for $\tilde{E}_t = \ell(t) \cap (L_0 + \mathds{W}^{\perp_\omega})$. The formalization proves the repaired theorem `maslovIndex_sub_reduction_eq` using `reducedEndpointForm` (matching Section 4.3) and provides a compiling infinite-dimensional counterexample `maslov_reduction_literal_item3_counterexample` to the literal expression; see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source Section / Label | Modules & Key Declarations (`Papers.arxiv_2410_06930.*`) |
| :--- | :--- |
| Sec. 2 `lemmaperpperp` | [`Preliminaries.lean`](Papers/arxiv_2410_06930/Preliminaries.lean): `orthogonal_orthogonal_toBilinForm`, `_of_finiteDimensional`, `_of_isClosed_cofg` |
| Sec. 2 `lemmaalgebraic`, Sec. 3.1 `eq307` | [`Preliminaries.lean`](Papers/arxiv_2410_06930/Preliminaries.lean): `disjoint_and_orthogonal_orthogonal_inf`, `map_subtype_ker_restrictBilin_orthogonal`, `orthogonal_inf_inf_ker_eq`, `map_subtype_inf_ker_restrictBilin_orthogonal`, `inf_orthogonal_orthogonal_inf_eq`, `orthogonal_orthogonal_inf_inf_orthogonal_eq` |
| Sec. 2 `lemmadensity` | [`Preliminaries.lean`](Papers/arxiv_2410_06930/Preliminaries.lean): `isOpen_setOf_disjoint_orthogonal`, `dense_setOf_disjoint_orthogonal` |
| Sec. 3.1 `lemmaW` | [`Preliminaries.lean`](Papers/arxiv_2410_06930/Preliminaries.lean): `exists_le_isClosed_cofg_disjoint_orthogonal_pair` |
| Sec. 3.1 path-connectedness of $\hat{\mathfrak{F}}_*(V) \cap GL(V)$ | [`UnitaryRotations.lean`](Papers/arxiv_2410_06930/UnitaryRotations.lean), [`UnitaryConnected.lean`](Papers/arxiv_2410_06930/UnitaryConnected.lean): `exists_hilbertBasis_nat`, `cfc_retraction_to_symmetry`, `symmetry_unitary_conjugacy`, `rotSub_properties`, `exists_path_isSelfAdjoint_isInvertible_of_stronglyIndefinite` |
| Sec. 3 `lemmakernel`, Sec. 3.1 `lemmaclosedpath` | [`ClosedPathInvariance.lean`](Papers/arxiv_2410_06930/ClosedPathInvariance.lean): `bilinSpectralFlow_eq_zero_of_const_finrank_ker`, `spectralFlow_restrictBilin_eq_of_closed` |
| Sec. 3.1 `lemmanondegenerate` | [`ClosedPathReduction.lean`](Papers/arxiv_2410_06930/ClosedPathReduction.lean): `spectralFlow_sub_restrictBilin_eq_of_disjoint` |
| Sec. 3.1 essentially pos/neg & inertia bounds | [`SignReversalInertia.lean`](Papers/arxiv_2410_06930/SignReversalInertia.lean), [`EssentialInertia.lean`](Papers/arxiv_2410_06930/EssentialInertia.lean): `cfc_pos_neg_projections`, `spectralFlow_add_neg`, `negInertia_ne_top_forall_of_exists`, `negInertia_sub_restrictBilin_eq_of_ne_top`, `finrank_orthogonal_and_ker_restrict_orthogonal` |
| Sec. 1 & 3.1 Theorem 1.1 (`maintheorem` / `(2)`) | [`SpectralFlowRestriction.lean`](Papers/arxiv_2410_06930/SpectralFlowRestriction.lean): `spectralFlow_sub_restrictBilin_eq`, `lp_restriction_spectralFlow_witness` |
| Sec. 4.2 `sectionreduction`, `lemmareduction` + Claim | [`SymplecticReduction.lean`](Papers/arxiv_2410_06930/SymplecticReduction.lean), [`ReductionContinuity.lean`](Papers/arxiv_2410_06930/ReductionContinuity.lean): `reducedSymplecticForm`, `reductionDomain`, `isOpen_reductionDomain`, `sup_eq_top_of_disjoint_orthogonal`, `orthogonal_inf_subspace_eq_sup_orthogonal`, `reductionLag`, `liftLagrangianOfReduction`, `exists_isCompl_lagrangian_sup_orthogonal`, `graphBilinForm_reductionLag_congr`, `continuous_reductionLag`, `isFredholmPair_reductionLag` |
| Sec. 1 & 4.3 Theorem 1.2 (`thmreduction` / `(3)`), `sectionproofreduction` | [`MaslovReductionTheorem.lean`](Papers/arxiv_2410_06930/MaslovReductionTheorem.lean): `isClosed_sup_orthogonal`, `reductionProjCLM`, `reducedEndpointSubspace`, `reducedEndpointPreEquiv`, `reducedEndpointForm`, `graphBilinForm_ker_map`, `orthogonal_graphBilinForm_eq`, `graphBilinForm_eq_reducedEndpointForm`, `exists_chart_partition_sup_orthogonal`, `reductionPath`, `continuous_reductionPath`, `maslovIndex_sub_reduction_eq` |
| Sec. 1, 2 & 4.3 $\ell^2(\mathbb{N})$ & $\ell^2(\mathbb{N}) \oplus_2 \ell^2(\mathbb{N})$ witness models & Item 3 counterexample | [`LpModels.lean`](Papers/arxiv_2410_06930/LpModels.lean), [`MaslovReductionWitness.lean`](Papers/arxiv_2410_06930/MaslovReductionWitness.lean): `not_finiteDimensional_lp_two`, `lpZeroCoordHyperplane`, `lpIndefiniteFredholmBilin`, `lpCrossingPath`, `spectralFlow_lpCrossingPath`, `stdSymplecticForm`, `stdHorizontalLagrangian`, `lpCrossingLagrangian`, `maslovIndex_lpCrossingLagrangian`, `lpZeroFstHyperplane`, `isCoisotropic_lpZeroFstHyperplane`, `maslov_reduction_lp_witness`, `literalEndpointProjEquiv`, `literalItem3Form`, `literalItem3Form_eq_zero`, `maslov_reduction_literal_item3_counterexample` |

## Formalization Notes

Recorded relative to the compiled source `Spectralflow_Maslovreduction.tex` (`arXiv:2410.06930`, 2026-06-24, through `\end{document}` at line 827).

### 1. Theorem 1.2 (`thmreduction`), Item 3: Domain of the inverse projection in $\mathfrak{q}_t$ (`Section 1`, lines 319–323)

- **Source statement discrepancy**:
  In Section 1, Theorem 1.2 (`thmreduction`), Item 3 sets
  $$E_t = \pi\bigl(\ell(t) \cap (L_0 + \mathds{W}^{\perp_\omega})\bigr) \subseteq L_0$$
  and defines $\mathfrak{q}_t$ on $E_t$ by
  $$\mathfrak{q}_t[u, v] = \omega\Bigl[\bigl(\pi|_{E_t}\bigr)^{-1} u, v\Bigr] \qquad (u, v \in E_t).$$
  Because $\pi : L_0 + \mathds{W}^{\perp_\omega} \to L_0$ is the projection onto the summand $L_0$ along $\mathds{W}^{\perp_\omega}$ (so $\pi|_{L_0} = \mathrm{id}_{L_0}$), and $E_t \subseteq L_0$, the restriction $\pi|_{E_t} : E_t \to E_t$ is the identity map. Hence the literal expression $\omega[(\pi|_{E_t})^{-1} u, v] = \omega[u, v]$ evaluates two vectors of the Lagrangian subspace $L_0$ and therefore vanishes identically ($\mathfrak{q}_t^{\mathrm{lit}} = 0$).

- **Intended mathematical form (matching Section 4.3)**:
  In Section 4.3 (`sectionproofreduction`, lines 783–793), the local chart bilinear form $Q_t = \varphi_{L_0, L_i}(\ell(t))$ satisfies $V^{\perp_{Q_t}} = \pi(\ell(t) \cap (L_0 + \mathds{W}^{\perp_\omega})) = E_t$ and $Q_t|_{V^{\perp_{Q_t}}} = \mathfrak{q}_t$. Writing $\ell(t)$ as the graph of $T_t : L_0 \to L_i$ with $\mathds{W}^{\perp_\omega} \subseteq L_i$, each $u \in E_t$ lifts uniquely to $\tilde{u} = u + T_t u \in \tilde{E}_t := \ell(t) \cap (L_0 + \mathds{W}^{\perp_\omega})$ via the isomorphism $\pi|_{\tilde{E}_t} : \tilde{E}_t \xrightarrow{\sim} E_t$ (invertible because $\ell(t) \cap \mathds{W}^{\perp_\omega} = \{0\}$), and $Q_t[u, v] = \omega[T_t u, v] = \omega[u + T_t u, v] = \omega[(\pi|_{\tilde{E}_t})^{-1} u, v]$. Thus Theorem 1.2 Item 3 omits the tilde on $\tilde{E}_t = \ell(t) \cap (L_0 + \mathds{W}^{\perp_\omega})$ inside $(\pi|_{\tilde{E}_t})^{-1}$.

- **Compiling Lean counterexample (`MaslovReductionWitness.lean`)**:
  On the separable infinite-dimensional Hilbertable symplectic space $E = \ell^2(\mathbb{N}) \oplus_2 \ell^2(\mathbb{N})$ (`stdSymplecticForm`), with closed codimension-$1$ coisotropic hyperplane $\mathds{W} = \mathrm{lpZeroFstHyperplane} = \{(x_1, x_2) \mid x_1(0) = 0\}$ ($\mathds{W}^{\perp_\omega} = \mathbb{R}(0, e_0)$), horizontal Lagrangian $L_0 = \ell^2(\mathbb{N}) \times \{0\}$, and continuous Fredholm Lagrangian path $\ell(s) = \mathrm{lpCrossingLagrangian}\; 1\; s$ on $[-1, 1]$ (disjoint from $\mathds{W}^{\perp_\omega}$ at every $s$), `literalEndpointProjEquiv` and `literalItem3Form` formalize the literal Item 3 expression $\omega((\pi|_{E_t})^{-1} u, v)$:
  - `literalItem3Form_eq_zero` proves that the literal form vanishes identically for every configuration.
  - `maslov_reduction_literal_item3_counterexample` proves that on this configuration satisfying all standing and Theorem 1.2 hypotheses,
    $$\mu_{L_0}(\ell, [-1, 1]) - \mu_{\overline{L}_0}(\overline{\ell}, [-1, 1]) = 1 - 0 = 1,$$
    whereas the literal right-hand side of `(3)` evaluates to $0 - 0 + 0 - 0 - 0 + 0 = 0 \neq 1$.

- **Repaired formalization (`MaslovReductionTheorem.lean`, `MaslovReductionWitness.lean`)**:
  - `reducedEndpointPreEquiv` constructs $\pi|_{\tilde{E}_L} : L \cap (L_0 + \mathds{W}^{\perp_\omega}) \simeq_{\mathbb{R}} E_L$, and `reducedEndpointForm` defines $\mathfrak{q}_L[u, v] = \omega((\pi|_{\tilde{E}_L})^{-1} u, v)$.
  - `graphBilinForm_eq_reducedEndpointForm` verifies $Q_t|_{V^{\perp_{Q_t}}} = \mathfrak{q}_t$ from Section 4.3, `maslovIndex_sub_reduction_eq` proves the repaired Equation `(3)` unconditionally under standard Lean axioms, and `maslov_reduction_lp_witness` verifies the identity explicitly on the witness above ($1 - 0 = 1 - 0 + 0 - 0 - 0 + 0$).

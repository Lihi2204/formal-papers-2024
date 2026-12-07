# Formalization of *On Projective Delineability* (`arXiv:2411.13300v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *On Projective Delineability* by Lucas Michel, Jasper Nalbach,
Pierre Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, and
Matthew England (`arXiv:2411.13300v1`), proving every compiled definition, lemma, proposition,
theorem, corollary, example, and counterexample under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled source of
Lucas Michel, Jasper Nalbach, Pierre Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám,
James H. Davenport, and Matthew England, *On Projective Delineability* (`arXiv:2411.13300v1`),
together with mechanized counterexamples and adjusted formulations in `Papers/arxiv_2411_13300/`.

### 1. Degree drop in Lemma `lemma:key`, Item 2 (`proj-del.tex`, line 151)

- **Location**: `proj-del.tex`, line 151 (`Lemma \ref{lemma:key}`,
  item 2, in `arXiv:2411.13300v1`).
- **Published statement**: For a nonzero polynomial $P \in \mathbb{R}[\mathbf{x}; x_n]$ of degree
  $d_n = \deg_{x_n}(P)$ and $A \in \mathrm{GL}(2, \mathbb{R})$, the statement asserts
  $\mu_A(Z_{\mathbb{RP}^1}(A^* P)) = Z_{\mathbb{RP}^1}(P)$, where $A^* P = A^{* d_n} P$ and
  $Z_{\mathbb{RP}^1}(Q, S)$ is defined in Section 4 (`proj-del.tex`, line 10) using
  homogenization with respect to the polynomial's own degree $\deg_{x_n}(Q)$.
- **Issue**: When $H^{d_n}(P)(\mathbf{x}, (a_{11}, a_{21}))$ vanishes identically as a polynomial
  in $\mathbf{x}$, the transformed polynomial $A^{* d_n} P$ has strictly smaller degree
  $\deg_{x_n}(A^{* d_n} P) < d_n$ (see item 1 of the same lemma). Computing
  $Z_{\mathbb{RP}^1}(A^{* d_n} P)$ with respect to $\deg_{x_n}(A^{* d_n} P)$ rather than the fixed
  degree $d_n$ drops the root at $\infty$, so the literal equality fails.
- **Counterexample**: Take $n = 2$ ($m = 1$), $P(x_1, x_2) = x_2$ (so $P \neq 0$ and $d_n = 1$),
  and $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}(2, \mathbb{R})$. Then
  $A^{* 1} P(x_1, x_2) = 1$, which has degree $0$ in $x_2$. Therefore
  $Z_{\mathbb{RP}^1}(A^{* 1} P, \mathbb{R}) = \emptyset$, so
  $\mu_A(Z_{\mathbb{RP}^1}(A^{* 1} P, \mathbb{R})) = \emptyset$, whereas
  $(0, (0 : 1)) \in Z_{\mathbb{RP}^1}(P, \mathbb{R}) \neq \emptyset$.
  Formalized in [`Papers.arxiv_2411_13300.lemma_key_item2_literal_counterexample`](Papers/arxiv_2411_13300/LocalGlobal.lean).
- **Repairs**:
  1. Unconditionally, if the projective zero set of $A^{* d_n} P$ is taken with respect to the
     fixed degree $d_n$ (matching the proof via Lemma `lemma:linkMult`), the equality
     $\mu_A(Z_{\mathbb{RP}^1}^{d_n}(A^{* d_n} P, S)) = Z_{\mathbb{RP}^1}(P, S)$ holds for every
     $A \in \mathrm{GL}(2, \mathbb{R})$ and $S \subseteq \mathbb{R}^{n-1}$
     ([`liftMuA_image_zeroSetProjDeg`](Papers/arxiv_2411_13300/LocalGlobal.lean)).
  2. Using the paper's intrinsic notation $Z_{\mathbb{RP}^1}(\cdot, S)$, the literal equality
     $\mu_A(Z_{\mathbb{RP}^1}(A^{* d_n} P, S)) = Z_{\mathbb{RP}^1}(P, S)$ holds whenever
     $\deg_{x_n}(A^{* d_n} P) = d_n$
     ([`liftMuA_image_zeroSetProj_of_natDegree_eq`](Papers/arxiv_2411_13300/LocalGlobal.lean)). This degree-preservation
     condition is guaranteed by item 4 of Lemma `lemma:key` in every downstream application in the
     paper (Theorems `thrm:local`, `thrm:global`, and the final resultant theorem), so none of the
     paper's main theorems are affected.

## Source & Attribution

- **Title**: *On Projective Delineability*
- **Author(s)**: Lucas Michel, Jasper Nalbach, Pierre Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew England
- **Copyright**: Copyright © 2024 Lucas Michel, Jasper Nalbach, Pierre Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew England (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13300 (`arXiv:2411.13300v1`); DOI: https://doi.org/10.1109/SYNASC65383.2024.00015; Proceedings of the 26th International Symposium on Symbolic and Numeric Algorithms for Scientific Computing (SYNASC '24), pp. 9--16. IEEE, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Coverage**: 100% of compiled definitions, lemmas, propositions, theorems, corollaries, examples, remarks, and counterexamples in `arXiv:2411.13300v1` (Sections 2–6), including self-contained proofs of Proposition `prop:GKZ` (Gelfand–Kapranov–Zelevinsky covariance of fixed-degree resultants and discriminants) and McCallum's (1999) resultant sign-invariance theorem (`Theorem 2.2`).
- **Canonical carriers**: Built directly on Mathlib's `Projectivization ℝ (Fin 2 → ℝ)`, `MvPolynomial`, `Polynomial.resultant`, `IsCoveringMap`, and `SimplyConnectedSpace`, together with `TauCeti`'s analytic submanifolds (`TauCeti.IsAnalyticSubmanifold`, `TauCeti.AnalyticOnSubmanifold`), ambient vanishing order (`MvPolynomial.orderAt`), classical analytic delineability (`TauCeti.exists_analytic_delineation_of_orderAt_discr_eq`), and covering-space lifting (`IsCoveringMap.existsUnique_continuousMap_lifts_of_subsingleton_fundamentalGroup`).
- **Formalization notes**: One minor statement omission in `Lemma \ref{lemma:key}` item 2 (`proj-del.tex:151`) is documented with a verified counterexample and adjusted formulations in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2411_13300` and are re-exported by [`Papers/arxiv_2411_13300.lean`](Papers/arxiv_2411_13300/).

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`ProjectiveLine.lean`](Papers/arxiv_2411_13300/ProjectiveLine.lean) | Sec. 3.1 | $\mathbb{RP}^1$, $\infty$, $\iota$, $\varphi$, $\varphi^{-1}$, circle homeomorphism $\psi$, $\iota_A$, $\mu_A$, $\varphi_A$, $\varphi_A^{-1}$ with real-analytic chart transitions |
| [`BinaryForms.lean`](Papers/arxiv_2411_13300/BinaryForms.lean) | Sec. 3.2 | Binary forms $\mathbb{R}[x,y]_d$, $\iota^{*d}$, $H^d$, Remark `rem:restrUni`, $\iota_A^{*d}$, $H_A^d$, $A^{*d}$, $R_A$, Lemma `lemma:pullback` |
| [`ProjectiveRoots.lean`](Papers/arxiv_2411_13300/ProjectiveRoots.lean) | Sec. 3.3 | Projective roots, unique factorization (Lemma `lemma:factorization`), multiplicity invariance (Lemma `lemma:linkMult`) |
| [`ResultantDiscriminant.lean`](Papers/arxiv_2411_13300/ResultantDiscriminant.lean) | Sec. 3.3 | Fixed-degree discriminant $\mathrm{Disc}^p$, $\mathrm{GL}(2,\mathbb{R})$ covariance of $\mathrm{Res}^{p,q}$ and $\mathrm{Disc}^p$ (Proposition `prop:GKZ`), quartic discriminant formula |
| [`MultivariateOrder.lean`](Papers/arxiv_2411_13300/MultivariateOrder.lean) | Sec. 3.4 | Evaluation $E_{\mathbf{x}}$, multivariate extensions of projective operators and maps, ambient order invariance (Proposition `prop:order`), `projOrderAt` |
| [`Delineability.lean`](Papers/arxiv_2411_13300/Delineability.lean) | Sec. 2 & 4 | `IsDelineable`, `IsProjDelineable`, `IsProjDelineableOrderInvariant`, Remark `rem:etoile`, Proposition `prop:linkDelProjdel`, Corollary `cor:linkDelProjdel`, Example `ex:cub-hyp1`, all Section 4 counterexamples |
| [`LocalGlobal.lean`](Papers/arxiv_2411_13300/LocalGlobal.lean) | Sec. 5 & 6 | Lemma `lemma:key` (plus literal item-2 counterexample and repairs), Example `ex:cub-hyp2`, Theorem `thrm:local`, covering-space structure (`def:covering`, including trivial coverings), Theorem `thrm:global` (with analyticity of root sections), hyperbola witness |
| [`Counterexample.lean`](Papers/arxiv_2411_13300/Counterexample.lean) | Sec. 6 | Proposition `prop:counter` (quartic over the unit circle $S^1 \subset \mathbb{R}^2$ showing simple connectedness is necessary in Theorem `thrm:global`) |
| [`ResultantInvariance.lean`](Papers/arxiv_2411_13300/ResultantInvariance.lean) | Sec. 2 & 6 | McCallum (1999) Thm. 2.2, projective resultant vanishing invariance (Theorem 3), projective delineability of products, single-cell construction Example `ex:scc` |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2411.13300v1`) | Lean Declaration (`Papers.arxiv_2411_13300.*`) | Module |
|:--- |:--- |:--- |
| Definition `def:del` (`intro.tex:19-27`) | `IsDelineable`, `isDelineable_of_tauCetiDelineation` | `Delineability.lean` |
| Example `ex:scc` (`intro.tex:36-70`) | `example_scc` | `ResultantInvariance.lean` |
| Section `sec:projline` (`preliminaries.tex:4-26`) | `RP1`, `infty`, `iota`, `phi`, `phiInv`, `phiHomeomorph`, `psi`, `psiHomeomorph`, `iotaA`, `muA`, `phiA`, `phiAInv`, `phiAHomeomorph`, `analyticOnNhd_phiAInv_comp_phiA` | `ProjectiveLine.lean` |
| Definitions `def:binaryforms`, `def:pullback`, `def:pullbackgen` | `BinaryForm`, `PolyLe`, `pullback`, `homogenize`, `pullbackEquiv`, `rightComp`, `pullbackA`, `homogenizeA`, `actPoly` | `BinaryForms.lean` |
| Remark `rem:restrUni` (`preliminaries.tex:42-48`) | `natDegree_pullback_le_iff_coeff_eq_zero`, `eval_homogenize_of_ne_zero`, `remark_restrUni_degree_mismatch` | `BinaryForms.lean` |
| Lemma `lemma:pullback` (`preliminaries.tex:67-69`) | `pullbackA_def`, `homogenizeA_def`, `pullbackA_homogenizeA` | `BinaryForms.lean` |
| Lemma `lemma:factorization` (`preliminaries.tex:84-91`) | `binaryForm_factorization`, `binaryForm_factorization_unique` | `ProjectiveRoots.lean` |
| Lemma `lemma:linkMult` (`preliminaries.tex:102-104`) | `projRootMult_rightComp`, `projRootMultPoly_actPoly` | `ProjectiveRoots.lean` |
| Proposition `prop:GKZ` (`preliminaries.tex:120-126`) | `resultant_actPoly`, `resultant_actPoly_gl`, `discrDeg_actPoly`, `discrDeg_actPoly_gl` | `ResultantDiscriminant.lean` |
| Proposition `prop:order` (`preliminaries.tex:177-184`) | `orderAt_compLinear_gl`, `orderAt_compLinear_fin`, `orderAt_flattenForm_smul`, `orderAt_flattenPoly_eq_orderAt_homogenize` | `MultivariateOrder.lean` |
| Definition `def:projdel` (`proj-del.tex:6-27`) | `zeroSetReal`, `zeroSetProjDeg`, `zeroSetProj`, `IsProjDelineable`, `IsProjDelineableOrderInvariant` | `Delineability.lean` |
| Example `ex:cub-hyp1` (`proj-del.tex:31-32`) | `example_cub_hyp1` | `Delineability.lean` |
| Section 4 counterexamples (`proj-del.tex:34, 65, 79-81`) | `counterexample_del_not_projdel`, `counterexample_projdel_not_del`, `counterexample_sign_invariant_lc`, `counterexample_cor_disconnected` | `Delineability.lean` |
| Proposition `prop:linkDelProjdel` & Remark `rem:etoile` (`proj-del.tex:36-47`) | `HasConstInftyMult`, `remark_etoile`, `isProjDelineable_iff_isDelineable_of_hasConstInftyMult` | `Delineability.lean` |
| Corollary `cor:linkDelProjdel` (`proj-del.tex:67-73`) | `isProjDelineable_iff_isDelineable_of_leadingCoeff_ne_zero`, `isDelineable_of_isProjDelineable_of_leadingCoeff_eq_zero` | `Delineability.lean` |
| Theorem `thrm:local` (`proj-del.tex:90-92`) | `local_projDelineable`, `local_projDelineable_analytic` | `LocalGlobal.lean` |
| Example `ex:cub-hyp2` (`proj-del.tex:139-142`) | `example_cub_hyp2` | `LocalGlobal.lean` |
| Lemma `lemma:key` (`proj-del.tex:144-160`) | `lemma_key_item1`, `natDegree_actPoly_mv_le`, `coeff_actPoly_top_eq_eval_homogenize`, `lemma_key_item2_repaired`, `liftMuA_image_zeroSetProjDeg`, `liftMuA_image_zeroSetProj_of_natDegree_eq`, `lemma_key_item2_literal_counterexample`, `lemma_key_item3`, `lemma_key_item4` | `LocalGlobal.lean` |
| Definition `def:covering` & Remark (`proj-del.tex:209-216`) | `projZeroProj`, `local_covering_sheets_of_isProjDelineable`, `trivial_covering_sheets_of_isProjDelineable`, `isEvenlyCovered_projZeroProj_of_isProjDelineable`, `isCoveringMap_projZeroProj` | `LocalGlobal.lean` |
| Theorem `thrm:global` & Analyticity Remark (`proj-del.tex:219-233`) | `global_projDelineable`, `global_projDelineable_analytic`, `global_projDelineable_example_hyperbola` | `LocalGlobal.lean` |
| Proposition `prop:counter` (`proj-del.tex:235-242`) | `proposition_counterexample` | `Counterexample.lean` |
| Final Theorem (`proj-del.tex:275-277`) & product remark (`proj-del.tex:273`) | `theorem_resultant_projDelineable`, `projSection_vanishing_invariant`, `isProjDelineable_mul_of_resultant_orderInvariant` | `ResultantInvariance.lean` |

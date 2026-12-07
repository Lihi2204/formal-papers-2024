# $\eta$-Ricci Solitons on Kenmotsu 3-Manifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krishnendu De and Uday Chand De, *$\eta$-Ricci Solitons on Kenmotsu 3-Manifolds* (`arXiv:2411.14988`, *Analele Universității de Vest, Timișoara*, LVI (2018), 51–63), constructed from the compiled LaTeX source `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`463` compiled lines up to `\end{document}`).

## Formalization Notes

These notes record three mathematical discrepancies observed while formalizing the compiled LaTeX source `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`arXiv:2411.14988`, K. De and U. C. De, *$\eta$-Ricci Solitons on Kenmotsu 3-Manifolds*). Each item includes a verified counterexample in Lean 4 together with the amended statement.

### 1. Section 6, line 246 vs. Eqs. (6.4)–(6.6): Type-`(0, 4)` vs. Type-`(1, 3)` Tachibana Operator

- **Source statement** (`KK_eta_Ricci_soliton_sampleanmatuvt.tex`, lines 243–254, citing `\cite{dd3}`, R. Deszcz, *On conformally flat Riemannian manifolds satisfying certain curvature conditions*, *Tensor (N.S.)* 49 (1990), 134–145): After displaying $R \cdot R = Q(S, R)$, line 246 states *"Also every 3-dimensional Riemannian manifold satisfies the above equation identically \cite{dd3},"* and equations `(6.4)`–`(6.6)` then expand $Q(S, R)$ as the type-`(1, 3)` endomorphism derivation $((X \wedge_S Y) \cdot R)(U, V)W$.
- **Mathematical note**: In 3 dimensions, every Riemannian manifold satisfies Deszcz's identity identically when $Q(S, R_0)$ acts by the **type-`(0, 4)`** derivation on the covariant Riemann tensor $R_0(U, V, W, Z) = g(R(U, V)W, Z)$, because $R_0$ is determined by the Schouten tensor and $Q(S, R_0)$ is manifestly symmetric/skew-symmetric in the appropriate pairs. By contrast, when $S$ is not a scalar multiple of $g$, the endomorphism $X \wedge_S Y$ fails to be $g$-skew-adjoint, so the **type-`(1, 3)`** derivation $(X \wedge_S Y) \cdot R$ does not agree with the `(0, 4)` derivation after lowering the fourth index (`inner_endoDeriv13_eq_endoDeriv04_of_skew`) and does **not** hold identically on all 3-manifolds.
- **Lean verification**:
  - `Papers.arxiv_2411_14988.satisfiesDeszczRicciTachibana04_of_finrank_eq_three` (`PseudosymmetricCurvature.lean`) proves that every smooth 3-dimensional Riemannian manifold satisfies the type-`(0, 4)` identity `SatisfiesDeszczRicciTachibana04`, witnessed on the 3-dimensional Heisenberg manifold `TauCeti.Nil` by `nil_satisfiesDeszczRicciTachibana04`.
  - `Papers.arxiv_2411_14988.nil_not_satisfiesRicciTachibana13` (`PseudosymmetricCurvature.lean`) proves `¬ SatisfiesRicciTachibana13 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil`: evaluating `(6.6)` on `TauCeti.Nil` at $p = 1$ with $X = U = e_3$, $Y = e_1$, and $V = W = e_2$ yields $-(1/4) e_1$ on the left-hand side versus $-(1/2) e_1$ on the right-hand side.
  - Theorem 6.1 itself remains completely sound when the type-`(1, 3)` condition `(6.4)`–`(6.6)` (`SatisfiesRicciTachibana13`) is assumed as an explicit hypothesis (`Papers.arxiv_2411_14988.theorem_6_1`).

### 2. Section 7, line 350 (unnumbered display immediately preceding Eq. (7.6)): Sign of $\nabla_{e_2} e_2$

- **Source statement** (`KK_eta_Ricci_soliton_sampleanmatuvt.tex`, line 350, unnumbered display immediately preceding Eq. (7.6)): For the manifold $M = \{(x, y, z) \in \mathbb{R}^3 : z \neq 0\}$ with metric $g$ orthonormalizing $e_1 = z\,\partial/\partial x$, $e_2 = z\,\partial/\partial y$, $e_3 = -z\,\partial/\partial z$ (where $[e_1, e_2] = 0$, $[e_1, e_3] = e_1$, and $[e_2, e_3] = e_2$), line 350 states $\nabla_{e_2} e_2 = e_3$.
- **Mathematical note**: Applying Koszul's formula to $(e_2, e_2, e_3)$ gives
  $$2 g(\nabla_{e_2} e_2, e_3) = 2 g(e_2, [e_3, e_2]) = -2 g(e_2, e_2) = -2,$$
  while $g(\nabla_{e_2} e_2, e_1) = g(\nabla_{e_2} e_2, e_2) = 0$. Therefore $\nabla_{e_2} e_2 = -e_3$ (matching $\nabla_{e_1} e_1 = -e_3$, the Kenmotsu condition $\nabla_{e_2} \xi = e_2$, and the paper's own subsequent curvature formula $R(e_2, e_3) e_2 = e_3$).
- **Lean verification**:
  - `Papers.arxiv_2411_14988.covDeriv_e2_e2` (`KenmotsuExampleCurvature.lean`) proves `∇ e2 p (e2 p) = -e3 p` at every point `p : KenmotsuExampleManifold`.
  - `Papers.arxiv_2411_14988.covDeriv_e2_e2_ne_e3` (`KenmotsuExampleCurvature.lean`) proves `∇ e2 p (e2 p) ≠ e3 p` for all `p`.

### 3. Section 7, line 372: Soliton Parameters $(\lambda, \mu) = (-1, 3)$ vs. $(1, 1)$

- **Source statement** (`KK_eta_Ricci_soliton_sampleanmatuvt.tex`, line 372): After establishing $S(e_1, e_1) = S(e_2, e_2) = S(e_3, e_3) = -2$ (so $S = -2g$), line 372 states: *"In this case from (2.16), for $\lambda = -1$ and $\mu = 3$ the data $(g, \xi, \lambda, \mu)$ is an $\eta$-Ricci soliton on $(M, \phi, \xi, \eta, g)$."*
- **Mathematical note**: On this manifold, $(\pounds_\xi g)(X, Y) = 2(g(X, Y) - \eta(X)\eta(Y))$ and $S(X, Y) = -2 g(X, Y)$. Substituting into equation `(2.16)`,
  $$S(X, Y) = -(\lambda + 1) g(X, Y) - (\mu - 1) \eta(X)\eta(Y),$$
  requires $-(\lambda + 1) = -2$ and $-(\mu - 1) = 0$, so $(\lambda, \mu) = (1, 1)$ is the **unique** pair making $(g, \xi, \lambda, \mu)$ an $\eta$-Ricci soliton (consistent with Proposition 2.1 and Theorems 3.1, 4.1, 5.1, and 6.1, all of whose hypotheses hold on this example). Evaluating `(2.16)` at $(\lambda, \mu) = (-1, 3)$ yields $-2\eta(X)\eta(Y)$, which disagrees with $S(e_1, e_1) = -2$ on $X = Y = e_1$ (where $\eta(e_1) = 0$).
- **Lean verification**:
  - `Papers.arxiv_2411_14988.example_isEtaRicciSoliton_iff` (`KenmotsuExampleCurvature.lean`) proves `IsEtaRicciSoliton I3 (fun x u ↦ exampleStructure.η x u) exampleStructure.ξ lam mu ↔ lam = 1 ∧ mu = 1`.
  - `Papers.arxiv_2411_14988.example_not_isEtaRicciSoliton_neg_one_three` (`KenmotsuExampleCurvature.lean`) disproves `(λ, μ) = (-1, 3)`.
  - `Papers.arxiv_2411_14988.example_isProperEtaRicciSoliton_one_one` (`KenmotsuExampleCurvature.lean`) provides the repaired proper $\eta$-Ricci soliton witness `(λ, μ) = (1, 1)`.

## Source & Attribution

- **Title**: *$\eta$-Ricci Solitons on Kenmotsu 3-Manifolds*
- **Author(s)**: K. De, U. C. De
- **Copyright**: Copyright © 2024 K. De, U. C. De (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14988 (`arXiv:2411.14988v1`); Analele Universitatii de Vest, Timisoara, LVI (2018), 51-63
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, intermediate identity, Proposition 2.1, Theorems 3.1, 4.1, 5.1, and 6.1, Cartan's local space-form isometry to hyperbolic 3-space `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`, and the Section 7 explicit Kenmotsu 3-manifold example are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- Added hypotheses relative to the informal text:
  - `[T2Space M]` (standard Hausdorff manifold hypothesis alongside `[IsManifold I ∞ M]` and `[IsContMDiffRiemannianBundle I ∞ E ...]`).
  - `[I.Boundaryless]` for Cartan's hyperbolic local isometry theorem (`isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature`) and the local-isometry conclusions of Theorems 3.1, 4.1, and 5.1.
  - `[Nonempty M]` wherever scalars `λ, μ` or pointwise conditions are evaluated: Proposition 2.1 (`proposition_2_1_lam_add_mu`), `kenmotsu_etaRicciSoliton_hyperbolic_of_mu_eq_one`, Theorem 5.1 (`theorem_5_1` and `kenmotsu_etaRicciSoliton_mu_eq_one_of_isPhiRicciSymmetric`), and Theorem 6.1 (`theorem_6_1`).
  - Conversely, `ConnectedSpace M` is omitted throughout (strictly generalizing the source statements, and allowing direct application to the disconnected Section 7 manifold `KenmotsuExampleManifold = {(x, y, z) ∈ ℝ³ : z ≠ 0}`), and `proposition_2_1_lam_add_mu`, `theorem_3_1`, and `theorem_4_1` drop the unused `μ ≠ 0` hypothesis.
- In Sections 3 and 4, the paper's derivations assume an $\eta$-Ricci soliton with potential field `V = ξ` (`theorem_3_1`, `theorem_4_1`), while the stated theorems mention `(g, V, 1, 1)` for a potential field `V`. We formalize **both** the paper's `(g, ξ, λ, μ)` derivations and the stronger geometric theorems valid for any boundaryless 3-dimensional Kenmotsu manifold with Codazzi-type or cyclic-parallel Ricci tensor (`kenmotsu_three_hyperbolic_of_codazzi`, `kenmotsu_three_hyperbolic_of_cyclicParallel`) via the twice-contracted second Bianchi identity, from which the literal arbitrary-`V` versions (`theorem_3_1_general_V`, `theorem_4_1_general_V`) follow immediately. Similarly, `kenmotsu_three_hyperbolic_of_isPhiRicciSymmetric` establishes the soliton-free version of Theorem 5.1.
- Three mathematical discrepancies in `arXiv:2411.14988` (Deszcz's type-`(0, 4)` 3-manifold identity vs. type-`(1, 3)` equation `(6.6)` kept explicit in `theorem_6_1`, the sign of `∇_{e₂} e₂ = -e₃` in Section 7, and the soliton constants `(λ, μ) = (1, 1)` in Section 7) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2411_14988.lean](Papers/arxiv_2411_14988/) | Root umbrella module re-exporting all formalized modules of `arXiv:2411.14988`. |
| [Preliminaries.lean](Papers/arxiv_2411_14988/Preliminaries.lean) | `IsKenmotsuStructure`, `IsProperEtaRicciSoliton`, equations `(2.5)`–`(2.16)`, `(3.6)`, `(5.3)`, and Proposition 2.1 (`proposition_2_1_lam_add_mu`). |
| [HyperbolicLocalIsometry.lean](Papers/arxiv_2411_14988/HyperbolicLocalIsometry.lean) | `HyperbolicThreeSpace`, `IsLocallyIsometricToHyperbolicSpace`, and Cartan's local space-form theorem `isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature`. |
| [CodazziCyclicRicci.lean](Papers/arxiv_2411_14988/CodazziCyclicRicci.lean) | Sections 3 and 4: `IsCodazziRicciTensor`, `IsCyclicParallelRicciTensor`, `theorem_3_1`, `theorem_3_1_general_V`, `theorem_4_1`, `theorem_4_1_general_V`, and soliton-free strengthenings. |
| [PhiRicciSymmetric.lean](Papers/arxiv_2411_14988/PhiRicciSymmetric.lean) | Section 5: `covDerivRicciOperator`, `IsPhiRicciSymmetric`, `theorem_5_1`, and `kenmotsu_three_hyperbolic_of_isPhiRicciSymmetric`. |
| [PseudosymmetricCurvature.lean](Papers/arxiv_2411_14988/PseudosymmetricCurvature.lean) | Section 6: `SatisfiesRicciTachibana13`, `theorem_6_1`, 3D type-`(0, 4)` identity `satisfiesDeszczRicciTachibana04_of_finrank_eq_three`, and the `TauCeti.Nil` counterexample `nil_not_satisfiesRicciTachibana13`. |
| [KenmotsuExample.lean](Papers/arxiv_2411_14988/KenmotsuExample.lean) | Section 7 construction: open submanifold `KenmotsuExampleManifold = {(x, y, z) ∈ ℝ³ : z ≠ 0}`, hyperbolic conformal metric, Koszul formula on constant fields, orthonormal frame `{e₁, e₂, e₃}`, and almost contact metric structure `exampleStructure`. |
| [KenmotsuExampleCurvature.lean](Papers/arxiv_2411_14988/KenmotsuExampleCurvature.lean) | Section 7 computations: Lie brackets, all 9 covariant derivatives (with `covDeriv_e2_e2_ne_e3`), `isKenmotsuStructure_exampleStructure`, curvature tensor, `Ric = -2 g`, and exact soliton characterization `(λ, μ) = (1, 1)` (with `example_not_isEtaRicciSoliton_neg_one_three`). |
| [MainWitness.lean](Papers/arxiv_2411_14988/MainWitness.lean) | Joint non-vacuity (`example_joint_main_hypotheses`, `example_satisfies_main_theorems`) verifying all hypotheses and conclusions of Proposition 2.1 and Theorems 3.1, 4.1, 5.1, and 6.1 on `(KenmotsuExampleManifold, exampleStructure, exampleStructure.ξ, 1, 1)`. |

# Formalization of arXiv:2410.15478v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Left-invariant distributions and metric Hamiltonians on $\mathrm{SL}(n, \mathbb{R})$ induced by its Killing form* by Abraham Bobadilla Osses and Mauricio Godoy Molina (`arXiv:2410.15478v1`).

## Scope

All compiled definitions, propositions, lemmas, theorems, corollaries, and worked examples in `main.tex` (`arXiv:2410.15478v1`, lines 1–758) are formalized inside `namespace Papers.arxiv_2410_15478` with zero `sorry`s, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No `megatheorem` or conjecture axioms are used. Minor typos and imprecise side remarks in the source preprint are repaired and documented with explicit counterexample witnesses in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Left-invariant distributions and metric Hamiltonians on ${\rm SL}(n,{\mathbb R})$ induced by its Killing form*
- **Author(s)**: Abraham Bobadilla Osses, Mauricio Godoy Molina
- **Copyright**: Copyright © 2024 Abraham Bobadilla Osses, Mauricio Godoy Molina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15478 (`arXiv:2410.15478v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Section (`main.tex`) | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2410_15478.Preliminaries` | Section 2 (lines 79–141) | Simplicity of $\mathfrak{sl}(n, \mathbb{R})$ (`sl_isSimple`), Killing form $\kappa(X, Y) = 2n\,\mathrm{tr}(XY)$ (`killingForm_eq_two_mul_dim_mul_traceBilinForm`, `sl_isKilling`), $\mathrm{Ad}$-invariance (`ad_conj_traceBilinForm`), canonical isomorphism `groupLieAlgebraEquivSl`, left-invariant vector fields $V(x) = xv$, bi-invariant ambient metric `slAmbientMetric`, momentum functions `momentumFun`, negative index `subspaceIndex`. |
| `Papers.arxiv_2410_15478.BasisAndGram` | Section 3 part 1 (lines 142–303) | Ordered basis $\mathscr{B}$ (`basisB`), matrix $\mathcal{P}_m$ and inverse (`pMatrix`, `pMatrixInv`), Proposition 3.1 (`toMatrix_traceBilinForm_basisB`), Corollary 3.2 (`spectrum_gramMatrixB`, eigenspace bases and dimensions), Lemma 3.3 (`lie_matrixSingle_eq`), Theorem 3.4 (`lieSubalgebra_lieSpan_XY_eq_top`), Proposition 3.5 (`toMatrix_traceBilinForm_basisCI`). |
| `Papers.arxiv_2410_15478.Distribution` | Section 3 part 2 (lines 304–372) | Example 3.6 for $n = 2$ and $n = 3$ (`sl2_decomp_and_traceBilinForm_self`, `sl3_decomp_and_traceBilinForm_self`), step-2 bracket generation (`isStepBracketGenerating_subspaceCI`), left-invariant distribution `slDistribution`, global smooth frame `slDistributionFrame`, and Theorem 3.7 (`slDistribution_biInvariant_nondegenerate_and_index`, corank `corank_slDistribution`, index `slDistribution_subspaceIndex`). |
| `Papers.arxiv_2410_15478.HamiltonianDefs` | Section 4 shared definitions (lines 125–129, 373–479) | General frame metric Hamiltonian `frameMetricHamiltonian`, left-invariant frame fields `slVecFieldX`/`Y`/`Z`, column matrices `matPlus`/`matMinus`/`matZCol`, intrinsic Hamiltonians `slMetricHamiltonian`/`slMetricHamiltonianZ`, cotangent restriction `slCotangentRestrict`, coordinate Hamiltonians `coordHamiltonian`/`coordHamiltonianZ`, Fréchet partials `partialMatA`/`partialMatLambda`, and ODE system `coordHamiltonianSystem`. |
| `Papers.arxiv_2410_15478.MetricHamiltonian` | Subsection 4.1 part 1 (lines 377–450) | Column formulas and pushforwards, inverse Gram matrix `gramMatrixCIInv`, equivalence `slMetricHamiltonian_eq_frameMetricHamiltonian`, $C^\infty$ smoothness (`contMDiff_slMetricHamiltonian`), coordinate momenta, and Theorem 4.1 (`slMetricHamiltonian_slCotangentRestrict`, `slMetricHamiltonianZ_slCotangentRestrict`). |
| `Papers.arxiv_2410_15478.CommutingHamiltonians` | Subsection 4.2 (lines 466–557) | Smoothness and Fréchet partial derivatives of $\mathscr{H}_{\varnothing}$ and $\mathscr{H}_{\mathcal{I}}^Z$, common factors `factorFt` and `factorF`, vanishing of the $\star$ and $\diamond$ sums, and Theorem 4.3 in coordinate form (`coordPoissonBracket_coordHamiltonian_empty_coordHamiltonianZ`) and on the normed cotangent model (`poissonBracket_strongDualCotangent_coordHamiltonian_empty_coordHamiltonianZ`). |
| `Papers.arxiv_2410_15478.HamiltonianFlow` | Subsection 4.1 part 2 (lines 453–463) | Velocity factorization in $\mathscr{D}_{\mathcal{I}}$ (`partialMatLambda_coordHamiltonian_eq_mul`, `hamVelocity_mem_subspaceCI`), determinant conservation (`det_eq_one_of_coordHamiltonianSystem`), group lift `slLiftCurve`, and horizontality of trajectories solving Corollary 4.2 (`isHorizontalCurve_of_coordHamiltonianSystem`). |
| `Papers.arxiv_2410_15478.SL2Solutions` | Subsection 4.3 (lines 559–690) | Explicit $n = 2$ system `sl2HamiltonianSystem`, five conserved quantities `sl2Conserved1`–`sl2Conserved5`, momentum inversion `sl2ReconstructMomenta`, decoupled system `sl2DecoupledSystem`, hyperbolic and trigonometric horizontal families (`sl2HyperbolicCurve`, `sl2TrigCurve`), and constant-solution uniqueness when $C_2 = C_3 = 0$ (`eq_one_of_sl2HamiltonianSystem_conserved23_zero`). |
| `Papers.arxiv_2410_15478.CotangentSymplectic` | Section 4 intrinsic $T^*\mathrm{SL}(n, \mathbb{R})$ synthesis | Symplectic pullback bridge (`mpullback_liouvilleForm_slCotangentRestrictMap`, `mpullback_symplecticForm_slCotangentRestrictMap`), intrinsic `IsMIntegralCurve` lift (`isMIntegralCurve_slCotangentRestrict_of_coordHamiltonianSystem`) and converse horizontality (`isHorizontalCurve_proj_of_isMIntegralCurve_slMetricHamiltonian`), intrinsic Theorem 4.3 on `CotangentBundle.symplecticForm` (`poissonBracket_slMetricHamiltonian_empty_Z_eq_zero`, `poissonBracket_slMetricHamiltonian_empty_eq_zero`), and intrinsic $T^*\mathrm{SL}(2, \mathbb{R})$ lifts (`isMIntegralCurve_sl2HyperbolicCurve`, `isMIntegralCurve_sl2TrigCurve`). |

## Canonical Carriers Used

- `Matrix.SpecialLinearGroup (Fin n) ℝ` and its Lie-group manifold structure `TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup` (`𝓘(ℝ, Model (Fin n) ℝ)`).
- `LieAlgebra.SpecialLinear.sl (Fin n) ℝ`, `killingForm`, `traceBilinForm` (`PaperLib.Algebra.Lie.DynkinIndex`).
- `TauCeti.mulInvariantDistribution`, `Submodule.IsStepBracketGenerating` (`PaperLib.Geometry.SubRiemannian.CarnotAlgebra`), `Manifold.IsHorizontalCurve` (`PaperLib.Geometry.SubRiemannian.HorizontalDistribution`), `IsMIntegralCurve`.
- `TauCeti.CotangentBundle`, `TauCeti.CotangentBundle.liouvilleForm`, `TauCeti.CotangentBundle.symplecticForm`, `TauCeti.SmoothTwoForm.hamiltonianVectorField`, `TauCeti.SmoothTwoForm.poissonBracket`, and `TauCeti.strongDualCotangentSymplecticForm`.

## Verification

Verified with:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2410_15478`
- `lake exe axioms --module Papers.arxiv_2410_15478`

## Formalization Notes

The following minor inaccuracies and typographical discrepancies were encountered in the compiled LaTeX source `main.tex` (`arXiv:2410.15478v1`) during formalization. Each item is repairable without affecting the main theorems of the paper, and every discrepancy is accompanied by a verified counterexample witness and repaired statement under standard Lean axioms in `Papers/arxiv_2410_15478/`.

1. **Killing-form nondegeneracy vs. simplicity (`main.tex:83-87`, Subsection 2.1)**
   - *Source text*: States that for real Lie algebras, simplicity is equivalent to nondegeneracy of the Killing form $\kappa$.
   - *Discrepancy*: By Cartan's criterion, nondegeneracy of the Killing form characterizes *semisimplicity* rather than simplicity; a direct product of simple real Lie algebras has a nondegenerate Killing form while possessing nonzero proper ideals.
   - *Counterexample witness*: `Papers.arxiv_2410_15478.killingForm_sl2_prod_nondegenerate_and_not_isSimple` (`Preliminaries.lean`), showing that $\mathfrak{sl}(2, \mathbb{R}) \times \mathfrak{sl}(2, \mathbb{R})$ has a nondegenerate Killing form yet is not simple.
   - *Resolution*: Both simplicity (`Papers.arxiv_2410_15478.sl_isSimple`) and Killing-form nondegeneracy (`Papers.arxiv_2410_15478.sl_isKilling`) are proved directly for $\mathfrak{sl}(n, \mathbb{R})$ ($n \ge 2$).

2. **Intermediate sign in the proof of Proposition 3.1 (`main.tex:190`) and typo in Example 3.6 (`main.tex:339, 342`)**
   - *Source text*: Line 190 writes $e_k e_\ell = (E_{k,k} - E_{n,n})(E_{\ell,\ell} - E_{n,n})$ whereas Eq. (4) (line 150) defines $e_k = E_{n,n} - E_{k,k}$; lines 339 and 342 write $X_1 = e_1^1 = \begin{pmatrix}0&1&0\\1&0&0\\0&0&0\end{pmatrix}$ and $Y_1 = e_1^1 = \begin{pmatrix}0&1&0\\-1&0&0\\0&0&0\end{pmatrix}$ instead of $e_1^1 + e_1^2$ and $e_1^1 - e_1^2$.
   - *Resolution*: Since $(-u)(-v) = uv$, the product $e_k e_\ell$ and Proposition 3.1 (`Papers.arxiv_2410_15478.toMatrix_traceBilinForm_basisB`) are unaffected; the explicit $n = 3$ eigenvector matrices in `Papers.arxiv_2410_15478.sl3_eigenvectors_eq` (`Distribution.lean`) match the displayed matrices $e_1^1 \pm e_1^2$.

3. **Bi-invariance of the ambient metric vs. right-translation non-invariance of $\mathscr{D}_{\mathcal{I}}$ (`main.tex:364-367`, Theorem 3.7)**
   - *Source text*: States that the left-translation of $\mathscr{D}_{\mathcal{I}} \subset \mathfrak{g}$ defines a distribution on $G = \mathrm{SL}(n, \mathbb{R})$ on which $B$ defines a bi-invariant sub-pseudo-Riemannian metric.
   - *Discrepancy*: The ambient pseudo-Riemannian metric induced by $B$ on $\mathrm{SL}(n, \mathbb{R})$ is indeed bi-invariant (`Papers.arxiv_2410_15478.slAmbientMetric_biInvariant`), and its restriction to $\mathscr{D}_{\mathcal{I}}$ is left-invariant and nondegenerate at every point (`Papers.arxiv_2410_15478.slDistribution_nondegenerate`), but the distribution $\mathscr{D}_{\mathcal{I}}$ itself is not invariant under right translations.
   - *Counterexample witness*: `Papers.arxiv_2410_15478.exists_not_mem_slDistribution_mfderiv_mul_right` (`Distribution.lean`), constructing for every $n \ge 2$ and every $\mathcal{I} \subseteq \{1, \dots, n-2\}$ an explicit transvection $g \in \mathrm{SL}(n, \mathbb{R})$ and $v \in (\mathscr{D}_{\mathcal{I}})_1$ with $d(R_g)_1(v) \notin (\mathscr{D}_{\mathcal{I}})_g$.
   - *Resolution*: `Papers.arxiv_2410_15478.slDistribution_biInvariant_nondegenerate_and_index` proves the bi-invariance of the ambient metric `slAmbientMetric`, the left-invariant nondegeneracy of its restriction to `slDistribution`, the corank $n - 1 - \#\mathcal{I}$, and the index $n(n - 1)/2$.

4. **Sign conventions for $A^-_{p,q}$ and $A_\ell$ (`main.tex:402-406, 423, 432`, Subsection 4.1)**
   - *Source text*: Eq. (12) (line 404, defining $A_\ell$) writes $A(E_{\ell,\ell} - E_{n-1,n-1}) = A_\ell$ for $A Z_\ell$, whereas Corollary 3.2 (line 223) defines $Z_\ell = e_\ell - e_{n-1} = E_{n-1,n-1} - E_{\ell,\ell}$, so $A Z_\ell = -A_\ell$. Similarly, lines 402, 423, and 432 state the opposite column sign for $A^-_{p,q} = A(E_{p,q} - E_{q,p})$, whose $p$-th column is $-A_{\cdot,q}$ and whose $q$-th column is $+A_{\cdot,p}$.
   - *Counterexample witnesses*: `Papers.arxiv_2410_15478.mul_vecZ_three_zero_ne_matZCol` (at $n = 3$, $\ell = 0$, $A = I_3$) and `Papers.arxiv_2410_15478.matMinus_two_zero_one_witness` (at $n = 2$, $p = 0$, $q = 1$, $A = I_2$) in `MetricHamiltonian.lean`.
   - *Resolution*: Both sign flips cancel in the quadratic expressions $P_{\mathcal{Y}_r}^2$ and $P_{\mathcal{Z}_k} P_{\mathcal{Z}_\ell}$, so Theorem 4.1 (Eq. (13), line 415, the coordinate formula for $\mathscr{H}_{\mathcal{I}}$, `Papers.arxiv_2410_15478.slMetricHamiltonian_slCotangentRestrict`) holds verbatim.

5. **Initial-point carrier in Corollary 4.2 (`main.tex:456`, Subsection 4.1)**
   - *Source text*: Writes "starting from $(a_{i,j}^0) \in \mathfrak{g}$ with initial covector $\lambda = (\lambda_{i,j}^0) \in \mathfrak{g}^*$".
   - *Discrepancy*: The base curve evolves on $G = \mathrm{SL}(n, \mathbb{R})$ (not its Lie algebra $\mathfrak{g} = \mathfrak{sl}(n, \mathbb{R})$), with initial covector in $T_{a^0}^* G$ (represented in ambient matrix coordinates by $\Lambda_0 \in \mathbb{R}^{n \times n}$).
   - *Counterexample witness*: `Papers.arxiv_2410_15478.corollary42_line456_initial_point_erratum_witness` (`HamiltonianFlow.lean`), verifying for every $n \ge 2$ that $I_n \in \mathrm{SL}(n, \mathbb{R})$ has nonzero trace ($\notin \mathfrak{sl}(n, \mathbb{R})$) and $0 \in \mathfrak{sl}(n, \mathbb{R})$ has zero determinant ($\notin \mathrm{SL}(n, \mathbb{R})$).
   - *Resolution*: Corollary 4.2 is formalized for initial points $A_0 \in \mathrm{SL}(n, \mathbb{R})$ and $\Lambda_0 \in \mathbb{R}^{n \times n}$ in `Papers.arxiv_2410_15478.det_eq_one_of_coordHamiltonianSystem`, `Papers.arxiv_2410_15478.isHorizontalCurve_of_coordHamiltonianSystem`, and `Papers.arxiv_2410_15478.isMIntegralCurve_slCotangentRestrict_of_coordHamiltonianSystem`.

6. **Uncollapsed outer double sum in the partial derivatives of $\mathscr{H}_{\varnothing}$ (`main.tex:486, 489`, proof of Theorem 4.3)**
   - *Source text*: Eq. (16) and Eq. (17) retain the outer double sum $\frac{1}{2}\sum_{p \neq q}$ after differentiating $a_{i,p} a_{j,q}$ or $\lambda_{j,p} \lambda_{i,q}$ with respect to $a_{s,t}$ or $\lambda_{s,t}$.
   - *Discrepancy*: Differentiating produces Kronecker deltas $\delta_{p,t}$ and $\delta_{q,t}$ that collapse the double sum $\sum_{p \neq q}$ to a single sum over $q \neq t$: $\frac{\partial \mathscr{H}_{\varnothing}}{\partial a_{s,t}} = \sum_{q \neq t} \sum_i a_{i,q} \lambda_{s,q} \lambda_{i,t}$ and $\frac{\partial \mathscr{H}_{\varnothing}}{\partial \lambda_{s,t}} = \sum_{q \neq t} \sum_i a_{i,t} a_{s,q} \lambda_{i,q}$.
   - *Counterexample witnesses*: `Papers.arxiv_2410_15478.partialMatA_coordHamiltonian_empty_two_ne_literal` and `Papers.arxiv_2410_15478.partialMatLambda_coordHamiltonian_empty_two_ne_literal` (`CommutingHamiltonians.lean`), showing at $n = 2$, $a = \Lambda = \begin{pmatrix}1 & 1 \\ 0 & 1\end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$ that the literal double sums disagree with the true partial derivatives.
   - *Resolution*: With the collapsed single-sum formulas (`partialMatA_coordHamiltonian_empty`, `partialMatLambda_coordHamiltonian_empty`), the $s \leftrightarrow i$ cancellation holds and Theorem 4.3 (`coordPoissonBracket_coordHamiltonian_empty_coordHamiltonianZ`, `poissonBracket_slMetricHamiltonian_empty_Z_eq_zero`) is proved in full.

7. **Subscript typo in the $C_2 = C_3 = 0$ conservation step (`main.tex:667`, Subsection 4.3)**
   - *Source text*: Prints $a_{21} \dot{a}_{12} + a_{12} \dot{a}_{12} = 0$ in place of $a_{21} \dot{a}_{12} + a_{12} \dot{a}_{21} = 0$.
   - *Counterexample witness*: `Papers.arxiv_2410_15478.exists_sl2_c23_zero_literal_line667_false` (`SL2Solutions.lean`), showing that $a(t) = \begin{pmatrix}1 & e^{-t} \\ 0 & 1\end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$ solves the decoupled ODE system Eq. (27) with $(C_1, C_2, C_3, C_4) = (0, 0, 0, 1)$ and satisfies $a_{21}\dot{a}_{12} + a_{12}\dot{a}_{21} = 0$, while $a_{21}\dot{a}_{12} + a_{12}\dot{a}_{12} \neq 0$ at $t = 0$.
   - *Resolution*: Using the corrected identity $\frac{d}{dt}(a_{12} a_{21}) = 0$, uniqueness of the constant solution $a(t) = I_2$ under $a(0) = I_2$ and $C_2 = C_3 = 0$ is proved in `Papers.arxiv_2410_15478.eq_one_of_sl2DecoupledSystem_zero` and `Papers.arxiv_2410_15478.eq_one_of_sl2HamiltonianSystem_conserved23_zero`.

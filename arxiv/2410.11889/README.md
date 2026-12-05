# Preservation of dissipativity in dimensionality reduction (`arXiv:2410.11889v1`)

## Formalization Notes

### 1. Kernel Orthogonality and Uniqueness in Lemma 3 and Theorem 5

- **Source location**: Section 3.5, Lemma 3 (`main.tex`, lines 385–393) and the uniqueness assertion of Theorem 5 (`main.tex`, lines 429–436) in `arXiv:2410.11889v1`.
- **Statement in source**: Lemma 3 asserts that for any smooth projector field $\mathcal{P}_x : \mathbb{R}^n \to T_x M$ preserving dissipativity of all dissipative vector fields on $U$, the restriction $\mathcal{P}_x|_{\ker D_x H} : \ker D_x H \to T_x M \cap \ker D_x H$ is necessarily the orthogonal projector in the Shahshahani inner product $\langle \cdot \mid \cdot \rangle_x$.
- **Note**: The proof in `arXiv:2410.11889v1` applies Theorem 3 to the restricted space $U \cap (x_0 + \ker D_{x_0} H)$, where $x_0$ is a global minimizer of $H|_{x_0 + \ker D_{x_0} H}$. However, dissipativity of a vector field $Q$ on the ambient domain $U$ is defined via the ambient differential $D_x H(Q(x)) \le 0$ rather than the restricted differential on $x_0 + \ker D_{x_0} H$. When $\dim(T_{x_0} M \cap \ker D_{x_0} H) \ge 1$ and $\mathrm{codim}(T_{x_0} M) \ge 1$, a smoothly varying projector field $\mathcal{P}_x$ can couple the normal direction to $\ker D_x H$ while still satisfying $D_x H \circ \mathcal{P}_x = D_x H$ identically on $M \cap U$, thereby preserving dissipativity for every $C^1$ dissipative vector field on $U$ without acting orthogonally on $\ker D_{x_0} H$.
- **Counterexample (`lemma3_uniqueness_counterexample` in [UniversalProjector.lean](Papers/arxiv_2410_11889/UniversalProjector.lean))**: Let $U = \{(x_0, x_1, x_2) \in \mathbb{R}^3 \mid x_0 > 0\}$, $H(x) = \frac{1}{2}\|x\|^2$ (strongly convex on $U$, with Shahshahani inner product equal to the Euclidean inner product), and $F(p_0, p_1) = (p_0, p_1, 0)$ on $\{(p_0, p_1) \in \mathbb{R}^2 \mid p_0 > 0\}$. At $p_0 = (1, 0)$, $F(p_0) = (1, 0, 0)$ is transversal ($D_{F(p_0)} H(F(p_0)) = 1 \ne 0$), $\ker D_{F(p_0)} H = \mathrm{span}\{e_1, e_2\}$, and $W_0 = T_{F(p_0)} M \cap \ker D_{F(p_0)} H = \mathrm{span}\{e_1\}$. The smooth projector field
  $$\mathcal{P}_{F(p_0, p_1)}(v_0, v_1, v_2) = \left(v_0 - \frac{p_1}{p_0} v_2,\; v_1 + v_2,\; 0\right)$$
  is a $C^\infty$ linear projector onto $T_{F(p)} M$ satisfying $D_{F(p)} H(\mathcal{P}_{F(p)} Q) = p_0 Q_0 + p_1 Q_1 = D_{F(p)} H(Q)$ for all $Q \in \mathbb{R}^3$, hence preserves dissipativity of every $C^1$ dissipative vector field on $U$. Yet $\mathcal{P}_{F(p_0)}(e_2) = e_1 \ne 0 = \mathcal{P}_{F(p_0), W_0}^\perp(e_2)$.
- **Amended statement (`universalThermodynamicProj_linear_unique` and `universal_thermodynamic_projector_preserves_dissipativity` in [UniversalProjector.lean](Papers/arxiv_2410_11889/UniversalProjector.lean))**: Existence and exact dissipation-rate preservation ($D_x H(\mathcal{P}_x Q) = D_x H(Q)$) hold unconditionally for `universalThermodynamicProj`. Uniqueness holds when $\mathcal{P}_x|_{\ker D_x H}$ is additionally required to be symmetric/orthogonal in the Shahshahani inner product $\langle \cdot \mid \cdot \rangle_x$ (equivalently, to preserve dissipativity of vector fields tangent to and dissipative on $U \cap (x + \ker D_x H)$).

### 2. Quadratic-Rate Repair of Proposition 1(2) (Section 3.2)

- **Source location**: Section 3.2, Proposition 1(2) (`main.tex`, lines 183–185).
- **Statement in source**: Proposition 1(2) assumes $Q(x) = 0$ and $D_y(H_M)(Q(y)) < -\lambda \|x - y\|$ for $y \in M$, $\|x - y\| < \varepsilon$, and $\lambda > 0$.
- **Note**: At $y = x$, $D_x(H_M)(Q(x)) = 0$, so the strict inequality $< 0$ fails at $y = x$. More fundamentally, for any $C^1$ tangent vector field $Q$ on a submanifold $M$ of dimension $\ge 1$ (`Nontrivial P`) vanishing at a critical point $x = F(p_0)$ of $H_M = H \circ F$, both $D_y(H_M) = O(\|y - x\|)$ and $Q(y) = O(\|y - x\|)$, so $D_y(H_M)(Q(y)) = O(\|y - x\|^2)$ near $x$ and cannot satisfy a linear-rate bound $\le -\lambda \|y - x\|$ with $\lambda > 0$ on a neighborhood of $x$.
- **Formalization ([LinearAndExtension.lean](Papers/arxiv_2410_11889/LinearAndExtension.lean))**:
  - `extend_submanifold_dissipative_quadratic` repairs Proposition 1(2) to the genuine quadratic dissipation rate $D_{F(p)} H(D_p F(Q_{\mathrm{param}}(p))) \le -c \|p - p_0\|^2$ ($c > 0$) with explicit critical-point and non-degeneracy hypotheses `hcrit : fderiv ℝ (H ∘ F.map) p₀ = 0` and `hnondeg : ∀ u : P, u ≠ 0 → fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u ≠ 0`.
  - `extend_submanifold_dissipative_critical` retains the literal linear-rate condition $\le -\lambda \|F(p) - F(p_0)\|$ for completeness; as noted above, its hypotheses are vacuous whenever `Nontrivial P`.

### 3. Explicit $C^1$-Regularity Hypothesis for the Orthogonal Projector Field in Theorem 3 (Section 3.3)

- **Source location**: Section 3.3, Theorem 3 (`main.tex`, lines 236–240).
- **Note**: `StronglyConvexLyapunov` and `ImmersedAnsatzChart` assume $C^2$ regularity for $H$ and $F$. Because the Shahshahani orthogonal projector $\mathcal{P}_{F(p)}^\perp$ onto $T_{F(p)} M$ depends on $D^2_{F(p)} H$ and $D_p F$, $C^2$ regularity of $H$ and $F$ alone only guarantees continuity of $p \mapsto \mathcal{P}_{F(p)}^\perp$. To deduce the asymptotic bound $\|\mathcal{P}_p - \mathcal{P}_{F(p)}^\perp\| = O(\|F(p) - F(p^{\mathrm{eq}})\|)$ when $H$ is only assumed $C^2$, `projector_near_equilibrium_asymptotic` in [NearEquilibriumAnd1D.lean](Papers/arxiv_2410_11889/NearEquilibriumAnd1D.lean) includes the explicit hypothesis `horth_c1 : ContDiffAt ℝ 1 (fun p ↦ (orthProj p).toContinuousLinearMap) p_eq` (which is automatically satisfied when $H$ and $F$ are $C^3$).

## Source & Attribution

- **Title**: *Preservation of dissipativity in dimensionality reduction*
- **Author(s)**: Sergey V. Stasenko, Alexander N. Kirdin
- **Copyright**: Copyright © 2024 Sergey V. Stasenko, Alexander N. Kirdin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11889 (`arXiv:2410.11889v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all formal definitions, lemmas, propositions, theorems, and examples in Sections 2, 3, and 4 of `arXiv:2410.11889v1` (Sections 1 and 5 are narrative introduction and conclusion/outlook without formal mathematical statements). All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical objects are formulated on canonical Mathlib structures: real inner product spaces (`InnerProductSpace ℝ E`), finite-dimensional Euclidean coordinate spaces (`EuclideanSpace ℝ (Fin n)`), Fréchet derivatives (`fderiv ℝ`), smooth partitions of unity (`SmoothPartitionOfUnity`), open partial homeomorphisms (`OpenPartialHomeomorph`), Kullback–Leibler divergence (`InformationTheory.klDiv`), and acyclic connected simple graphs (`SimpleGraph.IsTree`).

### Scope Notes on Section 3.5 (Lemma 3 and Theorem 5 Uniqueness)

- **Existence and exact dissipation-rate preservation (Theorem 5)**: Formalized unconditionally (`universalThermodynamicProj`, `universalThermodynamicProj_on_orthSum`, `universal_thermodynamic_projector_preserves_dissipativity`), showing that at every transversal point $x \in M$ ($T_x M \not\subseteq \ker D_x H$), the universal thermodynamic projector $\mathcal{P}_x(Q) = Q_0 \oplus \frac{\zeta \nu_W}{\langle \nu_W \mid \nu \rangle_x}$ is a linear projector onto $T_x M$ preserving $D_x H(\mathcal{P}_x Q) = D_x H(Q)$ identically and therefore preserving dissipativity for every $C^1$ dissipative vector field on $U$.
- **Uniqueness condition (Lemma 3 and Theorem 5)**: Uniqueness holds when the restriction $\mathcal{P}_x|_{\ker D_x H}$ is additionally required to be symmetric/orthogonal in the Shahshahani inner product $\langle \cdot \mid \cdot \rangle_x$ (`universalThermodynamicProj_linear_unique`). Without this kernel-orthogonality condition, ambient dissipativity preservation (`PreservesDissipativityOnChart`) alone admits non-orthogonal smooth projector fields on $\ker D_x H$ (`lemma3_uniqueness_counterexample`; see Formalization Notes above).

## Section-to-Module Map

| Source Section (`arXiv:2410.11889v1`) | Lean Module | Key Declarations |
|---|---|---|
| Section 2: Lyapunov functions, Shahshahani metric, immersed ansatz charts, dissipativity | [Defs.lean](Papers/arxiv_2410_11889/Defs.lean) | `StronglyConvexLyapunov`, `shahshahaniInner`, `IsDissipativeOn`, `shahshahaniOrthoProj`, `ImmersedAnsatzChart`, `PreservesDissipativityOnChart` |
| Section 3.1: Linear submanifolds, linear vector fields, quadratic Lyapunov functions (Theorem 1) | [LinearAndExtension.lean](Papers/arxiv_2410_11889/LinearAndExtension.lean) | `quadraticLyapunov`, `quadraticLyapunov_dissipative_iff_adjoint`, `linear_projector_preserves_dissipativity_iff` |
| Section 3.2: Extension of dissipative vector fields (Theorem 2; Proposition 1) | [LinearAndExtension.lean](Papers/arxiv_2410_11889/LinearAndExtension.lean) | `extend_dissipative_vectorField`, `extend_submanifold_dissipative_strict`, `extend_submanifold_dissipative_quadratic`, `extend_submanifold_dissipative_critical` |
| Section 3.3: Near-equilibrium projectors (Theorem 3, asymptotic projector formula) | [NearEquilibriumAnd1D.lean](Papers/arxiv_2410_11889/NearEquilibriumAnd1D.lean) | `fderiv_sub_shahshahaniInner_bound`, `projector_eq_ortho_at_equilibrium`, `projector_near_equilibrium_asymptotic` |
| Section 3.4: One-dimensional submanifolds and coordinate projector (Theorem 4, 1D projector formula) | [NearEquilibriumAnd1D.lean](Papers/arxiv_2410_11889/NearEquilibriumAnd1D.lean) | `oneDimProjector`, `oneDim_projector_preserves_dissipativity_iff`, `oneDim_curve_projector_coord` |
| Section 3.5: Universal thermodynamic projector (Lemmas 1–2; Theorem 5) | [UniversalProjector.lean](Papers/arxiv_2410_11889/UniversalProjector.lean) | `shahshahaniGrad`, `shahshahaniUnitNormal`, `shahshahaniSubspaceUnitNormal`, `halfSpace_projection_eq`, `kernel_projection_eq`, `universalThermodynamicProj`, `universal_thermodynamic_projector_preserves_dissipativity`, `universalThermodynamicProj_linear_unique`, `lemma3_uniqueness_counterexample` |
| Section 3.6: Csiszár–Morimoto $f$-divergences, KL, centered KL, and Burg entropy | [DivergencesAndTrees.lean](Papers/arxiv_2410_11889/DivergencesAndTrees.lean) | `csiszarMorimotoDivergence`, `fderiv_csiszarMorimotoDivergence`, `shahshahaniInner_csiszarMorimotoDivergence`, `morimotoGrad`, `klDivergenceCoord`, `klDivergenceCoord_eq_toReal_klDiv`, `centeredKLDivergence`, `burgDivergence` |
| Section 4: Monotone trees, unique minimum node, and arc projectors | [DivergencesAndTrees.lean](Papers/arxiv_2410_11889/DivergencesAndTrees.lean) | `SmoothImmersedTree`, `IsMonotoneTree`, `monotoneTree_existsUnique_min_vertex`, `monotoneTreeArcProjector`, `monotoneTreeArcProjector_preserves_dissipativity`, `monotoneTreeArcProjector_symm`, `monotoneTree_descent_toward_min` |

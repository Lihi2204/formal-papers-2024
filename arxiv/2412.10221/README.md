# On the Product of Weak Asplund Locally Convex Spaces (`arXiv:2412.10221v1`)

## Formalization Notes

1. **Omitted continuity hypothesis on seminorms in Theorem 1.6 (`\label{theorem_eq1}`, `main.tex` lines 226–233)**:
   - **Compiled statement in `arXiv:2412.10221v1`**:
     > **Theorem 1.6.** *Let $E$ be a lcs.*
     > *(1) $E$ is GDS if and only if every seminorm on $E$ is Gâteaux differentiable on a dense subset of $E$.*
     > *(2) $E$ is FDS if and only if every seminorm on $E$ is Fréchet differentiable on a dense subset of $E$.*
     > *(3) Assume that $E$ is Baire. Then $E$ is WASP if and only if every seminorm on $E \times \mathbb{R}$ is Gâteaux differentiable on a dense $G_\delta$ subset of $E \times \mathbb{R}$.*
     > *(4) Assume that $E$ is Baire. Then $E$ is ASP if and only if every seminorm on $E \times \mathbb{R}$ is Fréchet differentiable on a dense $G_\delta$ subset of $E \times \mathbb{R}$.*
   - **Mathematical issue**: As stated without requiring the seminorm on $E$ or $E \times \mathbb{R}$ to be continuous (an assumption present in Eyland and Sharp, *Bull. Austral. Math. Soc.* **46** (1992), 127–138 via Minkowski gauges of open convex neighborhoods), the forward implications fail whenever $E$ has infinite algebraic dimension. Specifically, on the separable Hilbert space $E = \ell^2(\mathbb{N})$ (which is $\mathrm{ASP}$, hence $\mathrm{WASP}$, $\mathrm{FDS}$, and $\mathrm{GDS}$), extending the countable orthonormal family $\{e_n\}_{n \in \mathbb{N}}$ to a Hamel basis $\{b_\iota\}_{\iota \in I}$ of $E$ and setting
     $$p(x) = \sum_{\iota \in I} |c_\iota(x)| \qquad \left(x = \sum_{\iota \in I} c_\iota(x) b_\iota\right)$$
     defines a (discontinuous) seminorm on $E$ such that for every $x_0 \in E$, choosing $n \in \mathbb{N}$ outside the finite basis support of $x_0$ gives $p(x_0 + t e_n) = p(x_0) + |t|$ for all $t \in \mathbb{R}$. Consequently, $p$ has no two-sided directional derivative along $e_n$ at any $x_0 \in E$, so $p$ is nowhere Gâteaux differentiable and nowhere Fréchet differentiable on $E$, and $q(x, t) = p(x) + |t|$ is a discontinuous seminorm on $E \times \mathbb{R}$ that is nowhere Gâteaux or Fréchet differentiable on $E \times \mathbb{R}$.
   - **Formalization**:
     - Counterexample without continuity: `Papers.arxiv_2412_10221.exists_discontinuous_seminorm_nowhere_gateaux_lp2` in [`Papers/arxiv_2412_10221/Equivalence.lean`](Papers/arxiv_2412_10221/Equivalence.lean).
     - Corrected statements with the continuity hypothesis on seminorms on $E$ and $E \times \mathbb{R}$: `Papers.arxiv_2412_10221.theorem_eq1` in [`Papers/arxiv_2412_10221/Equivalence.lean`](Papers/arxiv_2412_10221/Equivalence.lean).

## Source & Attribution

- **Title**: *On the product of Weak Asplund locally convex spaces*
- **Author(s)**: Jerzy Kakol, Arkady Leiderman
- **Copyright**: Copyright © 2024 Jerzy Kakol, Arkady Leiderman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10221 (`arXiv:2412.10221v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition, proposition, theorem, remark, and open problem in Jerzy Kąkol and Arkady Leiderman, *"On the product of Weak Asplund locally convex spaces"* (`arXiv:2412.10221v1`). All declarations compile strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2412_10221.lean`](Papers/arxiv_2412_10221/): Root module re-exporting all submodules in `Papers.arxiv_2412_10221`.
- [`Papers/arxiv_2412_10221/SeminormCone.lean`](Papers/arxiv_2412_10221/SeminormCone.lean): Epigraph cone seminorm construction $q_h(x, t) = t \cdot (h(x/t) + 9/2)$ on $E \times \mathbb{R}$ and difference-quotient identities reducing Gâteaux and Fréchet differentiability of continuous convex functions on $E$ to continuous seminorms on $E \times \mathbb{R}$ (Section 1).
- [`Papers/arxiv_2412_10221/Equivalence.lean`](Papers/arxiv_2412_10221/Equivalence.lean): Fréchet and Gâteaux differentiability of convex functions on locally convex spaces (`IsConvexFrechetDifferentiableAt`, `IsConvexGateauxDifferentiableAt`), the four differentiability classes $\mathrm{ASP}$, $\mathrm{WASP}$, $\mathrm{FDS}$, and $\mathrm{GDS}$ (`IsAsplundLCS`, `IsWeakAsplundLCS`, `IsFrechetDiffLCS`, `IsGateauxDiffLCS`), Sharp's theorem for separable Baire topological vector spaces (`theorem_sharp`), Eyland–Sharp stability under $\mathbb{R}$-products (`eylandSharp_prod_real`), the Eyland–Sharp seminorm, asymptotic seminorm, and global continuous convex characterizations (`theorem_eq1`, `theorem_eq1_forward`, `theorem_eq1_gds_fds_of_prod_seminorm`, `prop_eq2`, `theorem_eq3`, `prop_eq4`), and the $\ell^2(\mathbb{N})$ discontinuous-seminorm counterexamples (`exists_discontinuous_seminorm_nowhere_gateaux_lp2`) (Section 1).
- [`Papers/arxiv_2412_10221/Products.lean`](Papers/arxiv_2412_10221/Products.lean):
  - **Section 2**: `prop_1` (binary products $E \times Y$ with $E$ separable Baire and $Y$ separable Fréchet are $\mathrm{WASP}$), `fact_1` (bounded convex functions on a vector space are constant), `fact_2` (open-cover gluing of dense $G_\delta$ subsets in Baire spaces), `theorem_1` ($E \times \prod_{\alpha \in A} F_\alpha$ is $\mathrm{WASP}$ for any family of separable Fréchet spaces), `theorem_2` ($\prod_{\alpha \in A} E_\alpha$ is $\mathrm{ASP}$ iff each Banach factor $E_\alpha$ is $\mathrm{ASP}$), `theorem_map` (Eyland–Sharp open-map factor theorem for Fréchet spaces), `SigmaProductLCS`, `prop_P1`, and `prop_P2` ($\Sigma$-product counterparts).
  - **Section 3**: Formal statements of Open Questions 3.1–3.3 and Eyland–Sharp Conjecture 4.0 (`ProblemProduct1`, `EylandSharpConjecture40`, `ProblemProduct2ASP`, `ProblemProduct2WASP`, `ProblemProduct3ASP`, `ProblemProduct3WASP`), proofs of the Baire and Fréchet positive cases (`problemProduct2_of_baireSpace`, `problemProduct3_of_frechet`), Remark 3.4's counterexample (`remark_lee_quotient_counterexample`: on $E = \mathbb{N} \to_0 \mathbb{R}$ with the finest locally convex topology, $E^*$ is separable while the $\ell^1$-quotient normed space $E_p$ has non-separable strong dual $(E_p)^*$), and `joint_intended_domain_nonvacuity` instantiating the main theorems on $E = \ell^1(\mathbb{N})$ and $Y = \Sigma_{t \in \mathbb{R}} \ell^2(\mathbb{N})$.

## Reusable Prerequisite Modules (`PaperLib`)

- `PaperLib.Topology.Baire.SigmaProduct`: Local-to-global residuality and dense-$G_\delta$ open-cover gluing, Hausdorff–Sierpiński dense-$G_\delta$ selection under open surjections, hereditarily Baire spaces, Moors's product Baire theorem for completely pseudometrizable spaces, and linear $\Sigma$-products.
- `PaperLib.Analysis.LocallyConvex.Asplund.Defs`: Bornological Fréchet and TVS Gâteaux differentiability, bound-covering continuous linear maps, `IsAsplundTVS`, `IsWeakAsplundTVS`, `IsFrechetDiffTVS`, `IsGateauxDiffTVS`, and Sharp's theorem.
- `PaperLib.Analysis.LocallyConvex.Asplund.AsymptoticSeminorms`: Eyland–Sharp asymptotic seminorms and global continuous convex characterizations on locally convex spaces.
- `PaperLib.Analysis.LocallyConvex.Asplund.BanachFactor`: Namioka–Phelps duality equivalence for Asplund Banach spaces and finite Asplund Banach products.
- `PaperLib.Analysis.LocallyConvex.Asplund.OpenSurjectionFactor`: Eyland–Sharp open-map factor theorem and arbitrary Cartesian products of Asplund Banach spaces.

# Formalization of `arXiv:2409.14895v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Ewa M. Bednarczuk, Giovanni Bruccola, Jean-Christophe Pesquet, and Krzysztof
Rutkowski, *Outer Approximation Scheme for Weakly Convex Constrained Optimization Problems*,
`arXiv:2409.14895v1` (`CopyWeakConv.tex`).

## Scope

All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and
application reformulations in the compiled source (Sections 1–8, Section 9.1, and Section 10.1)
are formalized and proved under standard Lean axioms.

Sections 9.2–9.3, 10.2, and 11 consist of numerical experiments (Gurobi solver timings, grid-search
outputs, LIBSVM Iris dataset classification tables and iteration plots) and prose conclusions;
the exact feasibility and objective value of the four-circle configuration  in
Section 9.2 are additionally verified in `CircularPacking.lean`.

Eight local discrepancies in the compiled source are documented with formal counterexamples and
sharp repairs under [Formalization Notes](#formalization-notes) below.

## Module Map

- [`Papers/arxiv_2409_14895.lean`](Papers/arxiv_2409_14895/) — Umbrella module importing all ten
  leaf modules.
- [`OuterApproximation.lean`](Papers/arxiv_2409_14895/OuterApproximation.lean) — Section 3: weakly convex extended-real
  constraint functions, `Φ_lsc`-subdifferentials, quadratic tangent minorants, outer approximation
  sets `O_k`, and the cutting-sphere geometric interpretation (Lemmas ,
  , , Definition ).
- [`Reformulation.lean`](Papers/arxiv_2409_14895/Reformulation.lean) — Sections 1–2: epigraphical and minimum-norm
  reformulation of general weakly convex constrained problems, inheritance of properness, lower
  semicontinuity, and weak convexity, intrinsic nonconvexity of the lifted objective constraint,
  and convex-relaxation exactness (Theorem , Remark ).
- [`CuttingSpheres.lean`](Papers/arxiv_2409_14895/CuttingSpheres.lean) — Sections 4–5: Cutting spheres Algorithm 1,
  well-definedness, optimality characterization and converse counterexample, subdifferential
  convergence, and global convergence of iterates and objective values (Assumption ,
  Algorithm , Lemmas , , Theorems
  , , Remark ).
- [`WarmRestart.lean`](Papers/arxiv_2409_14895/WarmRestart.lean) — Section 6.1: Cutting spheres with warm restarts
  (Algorithm ), restart-index example, well-definedness, invariants,
  monotonicity, finite termination under constant and harmonic restart thresholds, constraint-count
  bound counterexample and `|I| + 1 ≤ m̄` repair, and non-vacuity witness
  (Proposition  and the harmonic threshold remark).
- [`WarmRestartErrorBound.lean`](Papers/arxiv_2409_14895/WarmRestartErrorBound.lean) — Section 6.2: global error bounds,
  convexified feasible sets, direct Hahn–Banach proof of Proposition ,
  all-constraints repair, and violated-index counterexample.
- [`HiddenConvexity.lean`](Papers/arxiv_2409_14895/HiddenConvexity.lean) — Section 7.1: S-QCQP outer subproblems,
  dimension condition , Slater strict feasibility, repaired KKT global
  optimality characterization (Theorem ), and nonzero-multiplier counterexample.
- [`HiddenConvexityDual.lean`](Papers/arxiv_2409_14895/HiddenConvexityDual.lean) — Section 7.2: Lagrangian dual SDP with missing-factor-`1/2` counterexample, Shor SDP relaxation, strong duality and hidden convexity, sphere-polyhedron feasibility
  equivalence (Lemma ) with sign counterexample, and Remark
  .
- [`InexactCuttingSpheres.lean`](Papers/arxiv_2409_14895/InexactCuttingSpheres.lean) — Section 8: `ε`-solutions
  (Definition ), Subroutine , Inexact cutting spheres
  Algorithm , Assumption , Lemma
  , open-ball remark counterexample and dichotomy repair, Corollary
  , Propositions  and
  , and concrete non-vacuity witness.
- [`CircularPacking.lean`](Papers/arxiv_2409_14895/CircularPacking.lean) — Section 9.1: Circular Packing Problem `(CPP)`
  minimum-norm reformulation `(CPP.2)`, missing-square counterexample and repair, weak convexity
  of all constraints, and exact four-circle radius-1 configuration .
- [`NeymanPearson.lean`](Papers/arxiv_2409_14895/NeymanPearson.lean) — Section 10.1: Multiclass Neyman–Pearson
  Classification logistic loss derivatives and sharp weak-convexity modulus `1 / (6 √3)`,
  Remark  gradient/Hessian bounds, norm bound, and equivalence between
  `(NPC)` and `(NPC')`.

## Formalization Notes

The following eight compiled statements in `arXiv:2409.14895v1`
(`CopyWeakConv.tex`) do not hold literally as written under the
paper's standing assumptions. For each, we formalize a concrete counterexample and a sharp repair
under standard Lean axioms, and prove all downstream results on the repaired statements.

1. **Converse optimal-value implication in Lemma  (`CopyWeakConv.tex:718-741`, `arXiv:2409.14895v1`)**
   - **Note**: Lemma  states the equivalence
     $I(x_k) = \varnothing \iff J^* = \min_{x \in \mathcal{O}_{k-1}} J(x)$, asserting in the proof
     (line 738) that $J(x_k) \ge J^* \Rightarrow x_k \in \mathcal{A}$. While the forward
     implication $I(x_k) = \varnothing \Rightarrow J^* = \min_{x \in \mathcal{O}_{k-1}} J(x)$ holds
     and $I(x_k) = \varnothing \iff x_k \in S_{\mathcal{A}}$ holds, the converse fails because the
     nonconvex sphere-complement set $\mathcal{O}_{k-1}$ may admit an infeasible global minimizer
     $x_k \notin \mathcal{A}$ with the same objective value $J(x_k) = J^*$ as a feasible optimal
     solution.
   - **Formal counterexample**: `Papers.arxiv_2409_14895.counterexample_lem_alg1_converse`
     (`Papers/arxiv_2409_14895/CuttingSpheres.lean`).
   - **Repair**: Forward implication
     `Papers.arxiv_2409_14895.optVal_eq_sInf_alg1OuterSet_of_violatedSet_eq_empty` and exact
     equivalence `Papers.arxiv_2409_14895.violatedSet_eq_empty_iff_mem_solutionSet`
     (`I(x_k) = ∅ ↔ x_k ∈ S_A`), matching the prose statement at `CopyWeakConv.tex:717`.

2. **Violated-index restriction in the error-bound consequence (`CopyWeakConv.tex:1493-1499`, `arXiv:2409.14895v1`)**
   - **Note**: Following Proposition , line 1498 restricts the
     maximum in $\operatorname{dist}(x_k, \mathcal{A}) \le \tau \max_{i \in I(x_k)} (f_i(x_k) + \frac{\rho_i}{2} \|x_k\|^2)$
     to the violated index set $I(x_k) = \{i \mid f_i(x_k) > 0\}$. A constraint with $f_i(x_k) \le 0$
     can nevertheless satisfy $f_i(x_k) + \frac{\rho_i}{2} \|x_k\|^2 > 0$ and attain the maximum in
     Proposition , so restricting the maximum to $I(x_k)$ breaks the
     inequality for the constant $\tau$ from .
   - **Formal counterexample**: `Papers.arxiv_2409_14895.counterexample_error_bound_violated_only`
     (`Papers/arxiv_2409_14895/WarmRestartErrorBound.lean`).
   - **Repair**: Taking the maximum over all constraints $i \in I$ yields the valid inequality
     `Papers.arxiv_2409_14895.error_bound_all_constraints_repair`.

3. **Nonzero-multiplier condition in Theorem  (`CopyWeakConv.tex:1546-1573`, `arXiv:2409.14895v1`)**
   - **Note**: Condition  requires the multiplier vector to satisfy
     $\gamma \in \mathbb{R}_+^{m_k} \setminus \{0\}$. When an unconstrained global minimizer $x^*$
     of the strictly convex objective lies strictly inside the feasible set (e.g., $x^* = 0$ with
     $q_i(0) < 0$), complementary slackness forces $\gamma = 0$, so no nonzero multiplier exists
     even though $x^*$ is the unique global minimizer under Slater's condition and the dimension
     condition .
   - **Formal counterexample**: `Papers.arxiv_2409_14895.counterexample_sqcqpcharcter_gamma_ne_zero`
     (`Papers/arxiv_2409_14895/HiddenConvexity.lean`).
   - **Repair**: Allowing $\gamma \in \mathbb{R}_+^{m_k}$ (including $\gamma = 0$) yields the exact
     necessary and sufficient KKT characterization
     `Papers.arxiv_2409_14895.sqcqp_kkt_sufficient`,
     `Papers.arxiv_2409_14895.sqcqp_kkt_necessary`, and
     `Papers.arxiv_2409_14895.sqcqp_kkt_iff`.

4. **Missing factor $\frac{1}{2}$ in the Lagrangian dual SDP matrix (`CopyWeakConv.tex:1588-1599`, `arXiv:2409.14895v1`)**
   - **Note**: Equation  writes the off-diagonal blocks of each
     constraint matrix as $b_i$ and $b_i^\top$ rather than $\frac{1}{2} b_i$ and $\frac{1}{2} b_i^\top$.
     Because the quadratic form of the block matrix doubles the cross term, omitting $\frac{1}{2}$
     represents $2 b_i^\top x$ rather than $b_i^\top x$ in $q_i(x) = -a_i \|x\|^2 + b_i^\top x + c_i$.
   - **Formal counterexample**: `Papers.arxiv_2409_14895.counterexample_lagrangian_dual_eq_factor_half`
     (`Papers/arxiv_2409_14895/HiddenConvexityDual.lean`).
   - **Repair**: Using $\frac{1}{2} b_i$ in the off-diagonal blocks yields exact equivalence with
     $L(x, \gamma) \ge t$ for all $x \in \mathbb{R}^n$ in
     `Papers.arxiv_2409_14895.dualSdpMatrix_posSemidef_iff`.

5. **Sign of $c_{i,k}$ in Lemma  (`CopyWeakConv.tex:1673-1707`, `arXiv:2409.14895v1`)**
   - **Note**: For $-a_i \|x\|^2 + b_{i,k}^\top x + c_{i,k} \le 0$ on the sphere $\|x\|^2 = \alpha_k$,
     rearranging gives $b_{i,k}^\top x \le a_i \alpha_k - c_{i,k}$. Line 1696 writes
     $b_{i,k}^\top x \le a_i \alpha_k + c_{i,k}$ (and line 1704 writes $+a_i \|x\|^2$ instead of
     $-a_i \|x\|^2$), which defines a different polyhedron whenever $c_{i,k} \ne 0$.
   - **Formal counterexample**: `Papers.arxiv_2409_14895.counterexample_lem_from_out_to_feas_sign`
     (`Papers/arxiv_2409_14895/HiddenConvexityDual.lean`).
   - **Repair**: Using $b_{i,k}^\top x \le a_i \alpha_k - c_{i,k}$ gives the exact sphere-polyhedron
     equivalence `Papers.arxiv_2409_14895.mem_sqcqpSolutionSet_zero_iff_mem_sphere_inter_polyhedron`.

6. **Open-ball inclusion claim in the Remark after Lemma  (`CopyWeakConv.tex:1905-1913`, `arXiv:2409.14895v1`)**
   - **Note**: Line 1906 asserts that when $\mathcal{S}_{\alpha_k} \cap \mathcal{O}_k^{\alpha_k} = \varnothing$,
     the polyhedron $\mathcal{O}_k^{\alpha_k}$ lies inside the open ball $B(0, \sqrt{\alpha_k})$.
     By convexity, a nonempty polyhedron disjoint from the sphere $\mathcal{S}_{\alpha_k}$ lies
     either strictly inside the open ball $B(0, \sqrt{\alpha_k})$ or strictly outside the closed
     ball $\overline{B}(0, \sqrt{\alpha_k})$; the exterior branch can occur.
   - **Formal counterexample**: `Papers.arxiv_2409_14895.counterexample_rem_polytope_inside_ball`
     (`Papers/arxiv_2409_14895/InexactCuttingSpheres.lean`).
   - **Repair**: The sharp dichotomy is proved in
     `Papers.arxiv_2409_14895.polyhedronAt_subset_ball_or_outside_of_disjoint_sphere`, and the
     subsequent sphere-covering conclusion holds unconditionally in
     `Papers.arxiv_2409_14895.sphereAt_subset_iUnion_sqcqpConstr_pos_of_disjoint`.

7. **Missing square on $r$ in the Circular Packing reformulation (`CopyWeakConv.tex:2249` and `2294`, `arXiv:2409.14895v1`)**
   - **Note**: With $F(x, y) = \max_i (\|(x_i, y_i)\| + r_i)^2$, Section 9.1 writes $r \ge F(x, y)$
     (line 2249) and $r^* = F(x^*, y^*)$ (line 2294) rather than $r^2 \ge F(x, y)$ and
     $(r^*)^2 = F(x^*, y^*)$. Because $F$ is squared, the linear inequality $r \ge F(x, y)$ is not
     equivalent to the containment constraints $x_i^2 + y_i^2 \le (r - r_i)^2$ with $r \ge r_i$.
   - **Formal counterexample**: `Papers.arxiv_2409_14895.counterexample_cpp_missing_square`
     (`Papers/arxiv_2409_14895/CircularPacking.lean`).
   - **Repair**: The exact equivalence $r^2 \ge F(x, y)$ (for $r \ge 0$) and the resulting
     equivalence between `(CPP)` and `(prob: packing)` are proved in
     `Papers.arxiv_2409_14895.cpp_contain_iff_sq` and
     `Papers.arxiv_2409_14895.isMinOn_cpp_iff_mem_p0SolutionSet`.

8. **Constraint-count upper bound at restart steps in Proposition (v)(a) (`CopyWeakConv.tex:1251,1330-1333`, `arXiv:2409.14895v1`)**
   - **Note**: Algorithm  requires only $\overline{m} > 0$, and
     Proposition (v)(a) asserts that when the restart branch triggers
     (`J(x_{k-1}) > J(x_{r_{k-1}}) + \delta`), the number of constraints defining $\mathcal{O}_k$
     is at most $\overline{m}$. Because a restart step constructs $\mathcal{O}_k$ from $|I(x_{k-1})|$
     tangent minorants plus the level-set sphere constraint (total $|I(x_{k-1})| + 1$ constraints)
     without checking $|I(x_{k-1})| + 1 \le \overline{m}$, the bound fails whenever
     $0 < \overline{m} < |I| + 1$ (e.g., $|I| = 2$, $\overline{m} = 2$, where a restart step with
     both constraints violated creates $3 > 2$ constraints).
   - **Formal counterexample**:
     `Papers.arxiv_2409_14895.counterexample_prop_warmbis_constraintCount_le_mBar`
     (`Papers/arxiv_2409_14895/WarmRestart.lean`).
   - **Repair**: Requiring $|I| + 1 \le \overline{m}$ yields the exact constraint-count bound in
     `Papers.arxiv_2409_14895.IsWarmRestartRun.constraintCount_le_mBar`.

## Source & Attribution

- **Title**: *Outer Approximation Scheme for Weakly Convex Constrained Optimization Problems*
- **Author(s)**: Ewa M. Bednarczuk, Giovanni Bruccola, Jean-Christophe Pesquet, Krzysztof Rutkowski
- **Copyright**: Copyright © 2024 Ewa M. Bednarczuk, Giovanni Bruccola, Jean-Christophe Pesquet, Krzysztof Rutkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14895 (`arXiv:2409.14895v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

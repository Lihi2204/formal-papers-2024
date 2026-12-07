# Generic Continuity of the Perturbed Minima of Certain Parametric Optimization Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2410.09526v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero imported megatheorems, zero open-conjecture
hypotheses, and full coverage of all five sections of the preprint.

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing
Hristina Topalova and Nadia Zlateva, *"Generic continuity of the perturbed minima of certain
parametric optimization problems"*, `arXiv:2410.09526v2` (https://arxiv.org/abs/2410.09526),
together with compiling Lean 4 counterexamples on genuine carriers satisfying the standing
assumptions of the paper and the corresponding amended statements.

---

### 1. Origin-Only vs. Two-Point Cone Bound in Definition 1.1(iii) and Theorem 2.1 / Theorem 1.2

- **Compiled source location (`arXiv:2410.09526v2`)**:
  - `intro-a.tex`, Definition 1.1 (lines 55–79,
    specifically condition (iii) on lines 68–72) and Theorem 1.2 (lines 82–104).
  - `var.tex`, Theorem 2.1 (lines 8–15, and
    openness step in the proof on lines 64–71).
- **Note**:
  Definition 1.1 defines a perturbation space $(\mathcal{G}, \rho)$ on $P \times X$ for $f$ as a
  complete metric space of functions $g : P \times X \to \mathbb{R}$ forming a **convex cone** under
  standard pointwise addition and nonnegative scalar multiplication, equipped with a
  translation-invariant metric $\rho(g_1 + h, g_2 + h) = \rho(g_1, g_2)$, and states condition (iii)
  only relative to the origin:
  $$\|g_p\|_\infty \le c(p)\,\rho(g, 0) \quad \forall g \in \mathcal{G}.$$
  In the proof that the slice-diameter sets $M_n$ are open (`var.tex`, lines 64–71), given
  $g \in M_n$ and $g' \in B_\delta(g)$, the argument sets $h := g'_p - g_p$ and invokes
  Definition 1.1(iii) to claim $\|h\|_\infty \le c(p)\,\rho(g', g)$ (written $\rho(g'_p, g_p)$ on
  line 68). When $\mathcal{G}$ is an additive subgroup of functions (such as $BUC(X)$ in
  Corollary 1.3), $g' - g \in \mathcal{G}$ and translation invariance immediately gives
  $\|g'_p - g_p\|_\infty = \|(g' - g)_p\|_\infty \le c(p)\,\rho(g' - g, 0) = c(p)\,\rho(g', g)$.
  However, when $\mathcal{G}$ is a proper convex cone (not closed under subtraction), $g' - g$ need
  not belong to $\mathcal{G}$, and translation invariance on $\mathcal{G} \times \mathcal{G}$
  combined with $\|g_p\|_\infty \le c(p)\,\rho(g, 0)$ does not bound $\|g'_p - g_p\|_\infty$ by a
  multiple of $\rho(g', g)$. Under literal origin-only control, $M_n$ can fail to be open and the
  dense-$G_\delta$ strong-minimization conclusions of Theorem 2.1 and Theorem 1.2 can fail.
- **Lean 4 counterexample (`Papers/arxiv_2410_09526/Counterexample.lean`)**:
  On the separable complete metric parameter space $P = \mathrm{PUnit}$ (with countable dense subset
  $W = P$) and complete metric state space $X = \mathbb{Z}$, the extended-real objective
  `Papers.arxiv_2410_09526.counterexampleObj` (equal to $0$ on nonnegative integers and
  $+\infty$ on negative integers) is proper, bounded below, lower semicontinuous, and uniformly
  epi-continuous (`isProperBddBelow_counterexampleObj`, `lowerSemicontinuous_counterexampleObj`,
  `isUniformlyEpiContinuous_counterexampleObj`). The complete translation-invariant convex cone
  `Papers.arxiv_2410_09526.NonnegBoundedPair` of nonnegative bounded sequence pairs
  embeds injectively into functions $P \times X \to \mathbb{R}$ preserving zero, pointwise addition,
  and nonnegative scalar multiplication (`NonnegBoundedPair.eval_injective`), and satisfies every
  requirement of literal Definition 1.1 (`isWeakPerturbationSpace_nonnegBoundedPair`), including
  $\|g_p\|_\infty \le 1 \cdot \rho(g, 0)$ and small-diameter perturbations. Nevertheless,
  `Papers.arxiv_2410_09526.not_exists_dense_isGδ_strongMin_nonnegBoundedPair` proves
  that no dense $G_\delta$ subset of `NonnegBoundedPair` consists of perturbations for which
  $f_p + g_p$ attains a strong minimum on $\mathbb{Z}$ (counterexample to Theorem 2.1, and simultaneously
  Theorem 1.2 for $W = \mathrm{PUnit}$, under origin-only cone domination).
- **Amended statements**:
  - `Papers.arxiv_2410_09526.IsPerturbationSpace` (`Papers/arxiv_2410_09526/Foundations.lean`)
    states condition (iii) in two-point Lipschitz form
    $|g_1(p, x) - g_2(p, x)| \le c(p)\,\rho(g_1, g_2)$, which holds both for $BUC(X)$
    (`isPerturbationSpace_buc` in `MainResult.lean`) and for the Stečkin cone of bounded seminorm
    shifts (`isPerturbationSpace_stechkinEval` and `isPerturbationSpace_stechkinFunctionCone` in
    `StechkinPerturbation.lean`). Under `IsPerturbationSpace`, Theorem 2.1
    (`exists_dense_isGδ_isStrongMin` in `VariationalPrinciple.lean`) and Theorem 1.2
    (`exists_dense_isGδ_parametric_strongMin` in `MainResult.lean`) hold in full generality.
  - Moreover, whenever $\mathcal{G}$ is an additive group (`[AddCommGroup G]`), literal origin-only
    control (`Papers.arxiv_2410_09526.IsWeakPerturbationSpace`) upgrades automatically
    to `IsPerturbationSpace` (`IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup` in
    `Foundations.lean`), yielding the additive-group theorems
    `exists_dense_isGδ_isStrongMin_of_weak` (`VariationalPrinciple.lean`) and
    `exists_dense_isGδ_parametric_strongMin_of_weak` (`MainResult.lean`).

---

### 2. Inline Topological Interior Notation in Section 5 (`stech-a.tex`, line 19)

- **Compiled source location (`arXiv:2410.09526v2`)**:
  `stech-a.tex`, Section 5, line 19.
- **Note**:
  After observing that the cone $\mathcal{N}_0 \subset \mathcal{N}$ of equivalent norms on a Banach
  space $(E, \|\cdot\|)$ is both dense and open in the metric space $(\mathcal{N}, \rho)$ of bounded
  seminorms, the prose writes "${\cal N} = \overline{{\cal N}_0}$ and ${\cal N}_0 = {\cal N}^\circ$
  (the interior of ${\cal N}$)", where ${\cal N}_0 = {\cal N}_0^\circ$ (the interior of
  ${\cal N}_0$ in $(\mathcal{N}, \rho)$) is meant. Because $(\mathcal{N}, \rho)$ is the ambient
  topological space, its interior $\mathcal{N}^\circ$ is all of $\mathcal{N}$, whereas the zero
  seminorm belongs to $\mathcal{N} \setminus \mathcal{N}_0$ whenever $E \ne \{0\}$.
- **Lean 4 counterexample (`Papers/arxiv_2410_09526/StechkinPerturbation.lean`)**:
  `Papers.arxiv_2410_09526.equivNorms_ne_interior_univ` proves that for every nontrivial
  real normed space $E$ (with concrete Banach-space specialization
  `Papers.arxiv_2410_09526.equivNorms_real_ne_interior_univ` on $E = \mathbb{R}$),
  `equivNorms E ≠ interior (Set.univ : Set (BoundedSeminorm E))` since
  `(0 : BoundedSeminorm E) ∉ equivNorms E` (`zero_notMem_equivNorms` in `BoundedSeminorms.lean`).
- **Amended statements (`Papers/arxiv_2410_09526/BoundedSeminorms.lean`)**:
  `Papers.arxiv_2410_09526.isOpen_equivNorms` (`IsOpen (equivNorms E)`),
  `Papers.arxiv_2410_09526.closure_equivNorms` (`closure (equivNorms E) = Set.univ`),
  and `Papers.arxiv_2410_09526.interior_equivNorms`
  (`interior (equivNorms E) = equivNorms E`).

## Source & Attribution

- **Title**: *Generic continuity of the perturbed minima of certain parametric optimization problems*
- **Authors**: Hristina Topalova and Nadia Zlateva (Faculty of Mathematics and Informatics, Sofia
  University, Sofia, Bulgaria)
- **Copyright**: Copyright © 2024 Hristina Topalova and Nadia Zlateva, retained under the Creative
  Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2410.09526 (formalized version: `arXiv:2410.09526v2`, posted
  2024-10-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical
  URL https://creativecommons.org/licenses/by/4.0/, full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind,
  as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the Creative
  Commons Attribution 4.0 International Public License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2410_09526/*.lean`), together with `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:2410.09526v2` by translating and formalizing its
  mathematical definitions, theorems, examples, and proofs in Lean 4. No endorsement by, or
  affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and
examples of `arXiv:2410.09526v2` under standard Lean axioms:

1. **Parametric optimization and perturbation framework (Section 1, `intro-a.tex`)**:
   proper, bounded-below, lower semicontinuous extended-real objectives $f_p : X \to \mathbb{R} \cup \{+\infty\}$
   on metric spaces, $\varepsilon$-argmin sublevel sets $\Omega_f(\varepsilon)$, strong minima and
   their vanishing-diameter characterization on complete metric spaces, closed-ball infimal
   regularizations $(v)_\varepsilon$, uniform epi-continuity, the Banach space $BUC(X)$
   (`BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`), and perturbation spaces
   $(\mathcal{G}, \rho)$. As documented in `## Formalization Notes`, `IsPerturbationSpace` states
   condition (iii) on convex perturbation cones in two-point Lipschitz form
   $|g_1(p, x) - g_2(p, x)| \le c(p)\,\rho(g_1, g_2)$ (which is equivalent to the literal
   origin-only bound $\|g_p\|_\infty \le c(p)\,\rho(g, 0)$ whenever $\mathcal{G}$ is an additive
   group, and holds on the Stečkin seminorm-shift cone).
2. **Fixed-parameter variational principle (Section 2, `var.tex`)**:
   $\varepsilon$-argmin stability $\Omega_{f+g}(\varepsilon/3) \subseteq \Omega_f(\varepsilon)$ for
   $\|g\|_\infty < \varepsilon/3$ and Baire-category generic attainment of
   strong minima at any fixed parameter $p \in P$.
3. **Uniform epi-continuity and $G_\delta$ strong-minimum locus (Sections 3–4, `epic.tex`, `mpr.tex`)**:
   five-fold diameter stability of $\delta$-argmin sets, $G_\delta$ structure
   and closed-ball localization of the strong-minimum parameter locus,
   continuity of the value function $V(p) = \inf_{x \in X} f_p(x)$, the
   Heine–Cauchy sequential characterization of uniform epi-continuity, and preservation of uniform
   epi-continuity under $BUC(X)$-continuous perturbations.
4. **Generic parametric continuity, continuous $\varepsilon$-argmin selections, and counterexamples (Sections 1 & 4, `intro-a.tex`, `mpr.tex`)**:
   the main theorem producing a dense $G_\delta$ set $G \subseteq \mathcal{G}$
   and, for each $g \in G$, a dense $G_\delta$ superset $P_g \supseteq W$ of a prescribed countable
   dense set $W \subseteq P$ along which $f_p + g_p$ attains strong minima $x_{p,g}$ with
   continuous maps $p \mapsto x_{p,g}$, $p \mapsto f_p(x_{p,g})$, and $p \mapsto g_p(x_{p,g})$;
   countable and reciprocal sequential ($P = \mathbb{N} \cup \{\infty\}$) specializations; radial
   bump verification that $BUC(X)$ is a perturbation space yielding generic continuous selections
   $\varphi : V \to X$ into $\Omega_{f_p}(\varepsilon)$; and the piecewise
   counterexample on $P = X = [0, 1]$ precluding everywhere-continuous $\varepsilon$-argmin
   selections.
5. **Contribution to Stečkin theory on Banach spaces (Sections 1 & 5, `intro-a.tex`, `stech-a.tex`)**:
   the complete metric cone $(\mathcal{N}, \rho)$ of bounded seminorms (`BoundedSeminorm E`), the
   open dense cone $\mathcal{N}_0 \subseteq \mathcal{N}$ of equivalent norms (`equivNorms E`), the one-dimensional line-distance seminorm perturbation lemma, perturbation-space verification for bounded-seminorm shifts on
   $E \times M$, and the Stečkin-type generic well-posedness and continuity
   theorem for renormed metric projections onto nonempty closed convex bounded sets $M \subseteq E$
   containing any prescribed countable dense set $W \subseteq E$, instantiated
   explicitly on the infinite-dimensional separable Banach space $\ell^1(\mathbb{N})$
   (`lp (fun _ : ℕ ↦ ℝ) 1`).

## Section-to-Module Mapping

| Source Section / File (`arXiv:2410.09526v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`intro-a.tex`, lines 9–111): definitions, $\Omega_f(\varepsilon)$, uniform epi-continuity, $BUC(X)$, strong-minimum characterization (1.5) | `Papers.arxiv_2410_09526.Foundations` | `IsProperBddBelow`, `epsArgmin`, `IsStrongMin`, `exists_isStrongMin_iff_tendsto_ediam`, `ballInfReg`, `IsUniformlyEpiContinuous`, `IsPerturbationSpace`, `IsWeakPerturbationSpace` |
| Section 2 (`var.tex`): Lemma 2.2, slice sets $M_n$ (2.1), Theorem 2.1 | `Papers.arxiv_2410_09526.VariationalPrinciple` | `epsArgmin_add_subset_of_abs_le`, `epsArgmin_add_subset_of_ciSup_lt`, `perturbationSliceDiamSet`, `exists_dense_isGδ_isStrongMin` |
| Section 3 (`epic.tex`) & Section 4 (`mpr.tex`, lines 1–66): Lemma 3.2, Proposition 3.1, Proposition 4.1, Heine–Cauchy sequential equivalence, Proposition 4.2 | `Papers.arxiv_2410_09526.EpiContinuity` | `exists_ediam_epsArgmin_lt_mul_five`, `strongMinParamSet`, `isGδ_strongMinParamSet_and_subset_closedBall`, `IsUniformlyEpiContinuous.continuous_valueFun`, `isUniformlyEpiContinuous_iff_tendsto_nat`, `IsUniformlyEpiContinuous.add_bucMap` |
| Section 1 (`intro-a.tex`, lines 82–136) & Section 4 (`mpr.tex`, lines 68–125): Theorem 1.2, Corollary 1.3, countable & sequential $P = \mathbb{N} \cup \{\infty\}$ specializations | `Papers.arxiv_2410_09526.MainResult` | `exists_dense_isGδ_parametric_strongMin`, `ReciprocalNatTop`, `exists_dense_isGδ_seq_strongMin_tendsto`, `radialBumpBUC`, `isPerturbationSpace_buc`, `exists_dense_isGδ_continuous_epsArgmin_selection` |
| Section 1 (`intro-a.tex`) & Definition 1.1(iii) sharpness | `Papers.arxiv_2410_09526.Counterexample` | `vimeFun`, `vime_no_continuous_selection`, `NonnegBoundedPair`, `isWeakPerturbationSpace_nonnegBoundedPair`, `not_exists_dense_isGδ_strongMin_nonnegBoundedPair` |
| Section 1 (`intro-a.tex`, metric (1.6)) & Section 5 (`stech-a.tex`, lines 1–96): sphere infimum (5.1), Lemma 5.1, Lemma 5.2 | `Papers.arxiv_2410_09526.BoundedSeminorms` | `BoundedSeminorm`, `equivNorms`, `sphereInf`, `mem_equivNorms_iff_sphereInf_pos`, `ball_sphereInf_subset_equivNorms`, `isOpen_equivNorms`, `lineDistSeminorm`, `exists_boundedSeminorm_ediam_lt_of_pos_inf`, `lem_stech_key` |
| Section 1 (`intro-a.tex`, Proposition 1.5) & Section 5 (`stech-a.tex`, lines 19, 97–135): Stečkin cone & metric projection sets | `Papers.arxiv_2410_09526.StechkinPerturbation` | `stechkinEval`, `StechkinFunctionCone`, `isPerturbationSpace_stechkinEval`, `isPerturbationSpace_stechkinFunctionCone`, `metricDist`, `metricProjSet`, `equivNorms_ne_interior_univ` |
| Section 1 (`intro-a.tex`, Theorem 1.6) & Section 5 (`stech-a.tex`, lines 137–158): renormed metric projection & $\ell^1(\mathbb{N})$ benchmark | `Papers.arxiv_2410_09526.StechkinProjection` | `exists_equivNorm_dense_isGδ_wellPosed_metricProj`, `not_finiteDimensional_lpOneNat`, `lpOneShiftedBall`, `exists_lpOne_equivNorm_dense_isGδ_wellPosed_metricProj`, `exists_lpOne_countable_dense_and_equivNorm_wellPosed_metricProj` |

## Verification

Build and verify from the repository root:

```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2410_09526.Foundations \
  Papers.arxiv_2410_09526.VariationalPrinciple \
  Papers.arxiv_2410_09526.EpiContinuity \
  Papers.arxiv_2410_09526.MainResult \
  Papers.arxiv_2410_09526.Counterexample \
  Papers.arxiv_2410_09526.BoundedSeminorms \
  Papers.arxiv_2410_09526.StechkinPerturbation \
  Papers.arxiv_2410_09526.StechkinProjection
lake exe axioms \
  --module Papers.arxiv_2410_09526.Foundations \
  --module Papers.arxiv_2410_09526.VariationalPrinciple \
  --module Papers.arxiv_2410_09526.EpiContinuity \
  --module Papers.arxiv_2410_09526.MainResult \
  --module Papers.arxiv_2410_09526.Counterexample \
  --module Papers.arxiv_2410_09526.BoundedSeminorms \
  --module Papers.arxiv_2410_09526.StechkinPerturbation \
  --module Papers.arxiv_2410_09526.StechkinProjection
```

All declarations depend only on the standard Lean axioms (`propext`, `Classical.choice`, and
`Quot.sound`).

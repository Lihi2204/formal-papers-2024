# Lagrange Duality on DC Evenly Convex Optimization Problems via a Generalized Conjugation Scheme

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Maria Dolores Fajardo and José Vidal**, *Lagrange duality on DC evenly convex optimization problems via a generalized conjugation scheme* (`arXiv:2403.11248v1`).

## Formalization Notes

All definitions, intermediate lemmas, propositions, theorems, corollaries, remarks, and concrete
examples in Maria Dolores Fajardo and José Vidal, *Lagrange duality on DC evenly convex
optimization problems via a generalized conjugation scheme* (`arXiv:2403.11248v1`, posted
2024-03-17, `Lagrange_duality_DCproblems.tex`) are formalized faithfully. The following notes
document the precise scope of Theorem 6.2 (ii), three minor hypothesis/indexing clarifications,
and minor typographical slips in the source TeX:

1. **Theorem 6.2 (ii)**: The paper states (omitting the proof) that zero duality gap holds for
   $(P)$–$(\overline{D}_{FL})$ if and only if
   $\operatorname{e}'\operatorname{conv}(K'') \cap B = \operatorname{epi}(f - g + \delta_A)^c \cap B$.
   In fact, the converse direction of this literal biconditional fails even for proper closed
   convex (hence evenly convex) functions on $\mathbb{R}^2$ with $g = 0$: taking
   $f(x, y) = -\sqrt{xy}$ on $\mathbb{R}_+^2$ (and $+\infty$ outside $\mathbb{R}_+^2$), $g = 0$,
   and $h(x, y) = x$ yields $v(P) = 0$ and $v(\overline{D}_{FL}) = -\infty$, yet
   $\operatorname{e}'\operatorname{conv}(K'') \cap B = \operatorname{epi}(f - g + \delta_A)^c \cap B$.
   Accordingly, `Papers/arxiv_2403_11248/FenchelLagrangeDuality.lean` proves:
   - `exists_ePrimeConvexSetHull_inter_eq_not_zeroDualityGap`: the Lean-verified concrete
     counterexample above (in **standard Lean axioms**) showing that the literal converse of
     Theorem 6.2 (ii) is false;
   - `ePrimeConvexSetHull_fenchelLagrangeConjSet_inter_eq_of_zeroDualityGap`: the forward
     implication of the literal identity
     $\operatorname{e}'\operatorname{conv}(K'') \cap B = \operatorname{epi}(f - g + \delta_A)^c \cap B$
     from zero duality gap whenever $v(P_e) = v(P)$ (in particular, whenever $g$ is evenly
     convex) and the primal feasible set is nonempty; and
   - `hasCConjFenchelLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_inter_eq`: the repaired
     equivalence
     $v(\overline{D}_{FL}) = v(P) \iff \operatorname{e}'\operatorname{conv}(K'' \cap B) \cap B = \operatorname{epi}(f - g + \delta_A)^c \cap B$,
     proved in any real topological vector space under `(feasibleSet h).Nonempty` (together with
     `∃ x, f x ≠ ⊤` and `∃ x, g x ≠ ⊤`), without requiring $v(P_e) = v(P)$ or reflexivity.
2. **Primal feasibility guard `primalVal f g h ≠ ⊤` (Propositions 4.9, 4.10, 5.1 (ii)–(iii),
   Theorem 5.2, and Theorem 6.2 (iii))**: The geometric characterizations of zero duality gap and
   strong duality in these results fail at $v(P) = +\infty$: for example, when the primal problem
   is infeasible ($v(P) = v(\overline{D}_L) = +\infty$), $K' = B$ so
   $\operatorname{e}'\operatorname{conv}(K') = W \times \mathbb{R} \neq B = \operatorname{epi}(f - g + \delta_A)^c \cap B$
   (violating Proposition 4.9), and $v(P) = v(\overline{D}_L) = +\infty$ can be unattained
   (e.g., $f = \delta_{\{0\}}$, $g = 0$, $h = 1$ on $\mathbb{R}$) while
   $K' = B = \operatorname{epi}(f - g + \delta_A)^c \cap B$ still holds (violating Proposition
   4.10). The formalized statements therefore make the implicit feasibility assumption
   `hP_top : primalVal f g h ≠ ⊤` explicit in Propositions 4.9, 4.10, 5.1 (ii)–(iii), Theorem 5.2,
   and Theorem 6.2 (iii).
3. **Feasibility guard and dual-domain indexing in Theorem 6.2**: Theorem 6.2 (i)–(iii) are
   formalized under `(feasibleSet h).Nonempty` (in addition to `primalVal f g h ≠ ⊤` in part
   (iii)). Moreover, in the definition of $K''$ in Section 6 (where the middle union is printed
   over $\operatorname{dom}(\lambda h)$ while evaluating $(\lambda h)^c(-y^*, -v^*, \alpha)$),
   `fenchelLagrangeConjSet` formalizes the intended dual-domain condition
   $(-y^*, -v^*, \alpha) \in \operatorname{dom}(\lambda h)^c$ with $0 < \alpha$.
4. **Proper evenly convex minorant in Lemma 4.3**: The paper's proof of Lemma 4.3 invokes
   Theorem 2.3 (ii) ($\operatorname{econv} g = g^{cc'}$), which requires $g$ to admit a proper
   evenly convex minorant. Both `lagrangeLambdaSet_eq_epigraph` (Lemma 4.3 (i)) and
   `union_epigraph_subset_lagrangeConjSet` (Lemma 4.3 (ii)) include this hypothesis explicitly as
   `hminor`.
5. **Minor typographical slips**: In Example 2.2, the text prints
   $\operatorname{econv}(\operatorname{epi} f) = \{(x, x) : x \ge 0\} \setminus \{(0, 0)\}$
   instead of $\{(x, y) : 0 \le x \le y\} \setminus \{(0, 0)\}$;
   `evenlyConvexHull_epigraph_example22Fun` (`Papers/arxiv_2403_11248/Defs.lean`) establishes the
   exact epigraph hull. Proposition 5.1 (i) prints
   $\Omega' \subseteq \operatorname{epi}(f + g - \delta_A)^c \cap B$ with reversed signs on $g$
   and $\delta_A$ (written $\operatorname{epi}(f - g + \delta_A)^c \cap B$ in parts (ii)–(iii)),
   formalized as the intended inclusion in `standardLagrangeRaySet_subset_epigraph`
   (`Papers/arxiv_2403_11248/StandardLagrangeDuality.lean`). In Example 6.1, the optimal value
   $v(\overline{D}_{FL}) = 0$ is printed as $v(\overline{D}_L)$ rather than
   $v(\overline{D}_{FL})$, formalized by `cConjFenchelLagrangeDualVal_example31`
   (`Papers/arxiv_2403_11248/FenchelLagrangeDuality.lean`). In Lemma 4.5, the first term of the
   displayed inequality prints $g^c(u^*, v^*, \alpha)$ instead of $g^c(u^*, v^*, \gamma)$,
   formalized with the intended variable $\gamma$ in `mem_lagrangeConjSet_zero_iff`
   (`Papers/arxiv_2403_11248/ConjugateLagrangeDuality.lean`).

## Source & Attribution

- **Title**: *Lagrange duality on DC evenly convex optimization problems via a generalized conjugation scheme*
- **Author(s)**: Maria Dolores Fajardo (University of Alicante) and José Vidal (University of Alcalá)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.11248 (`arXiv:2403.11248v1`); arXiv math.OC (2024), posted 2024-03-17
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, intermediate lemmas, propositions, theorems, corollaries, and concrete counterexamples across Sections 2–6 of `arXiv:2403.11248v1` are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions.

- **Reusable evenly convex analysis (`PaperLib.Analysis.Convex.EvenlyConvex.*`)**:
  - Evenly convex sets, evenly convex functions, and their hull operators (`PaperLib.Analysis.Convex.EvenlyConvex.Sets`).
  - Generalized $c$- and $c'$-couplings, $c$- and $c'$-conjugates, $e'$-convex functions and sets, $e'$-convex hulls, $c$-subdifferentials, and the Martínez-Legaz evenly convex Fenchel–Moreau biconjugation theorem (`PaperLib.Analysis.Convex.EvenlyConvex.Conjugate`).
- **Paper-specific DC Lagrange and Fenchel–Lagrange duality (`Papers.arxiv_2403_11248.*`)**:
  - **Section 2–3 (`Defs.lean`)**: Primal DC problem $(P)$ with arbitrary inequality constraint family $\{h_t\}_{t \in T}$ and finitely supported nonnegative multipliers $\lambda \in \mathbb{R}_+^{(T)}$, standard Lagrange dual $(D_L)$ with unconditional weak duality $v(D_L) \le v(P)$, $c$-conjugate Lagrange dual $(\overline{D}_L)$ and its equivalence with $(D_L)$ when $g$ is proper and evenly convex, Example 2.2 (an evenly convex epigraph hull that is not the epigraph of any function), and Example 3.1 ($v(D_L) = v(P) = -1 < 0 = v(\overline{D}_L)$ when $g$ is convex and proper but not evenly convex).
  - **Section 4 (`ConjugateLagrangeDuality.lean`)**: Weak duality for $(P)$–$(\overline{D}_L)$ when $g$ admits a proper evenly convex minorant and coincides with $\operatorname{econv} g$ at a primal solution (Proposition 4.1) or has nonempty $c$-subdifferential at a primal solution (Corollary 4.2); auxiliary dual-epigraph sets $K$, $\Lambda$, $K'$, and $B$ (Lemmas 4.3–4.7 and Remark 1); and exact $e'$-convex geometric characterizations of weak duality, zero duality gap, and strong duality for $(P)$–$(\overline{D}_L)$ (Propositions 4.8–4.10).
  - **Section 5 (`StandardLagrangeDuality.lean`)**: Auxiliary sets $\Omega$ and $\Omega'$, geometric characterizations of zero duality gap and strong duality for $(P)$–$(D_L)$ (Proposition 5.1), and the comparison theorem characterizing strong duality for $(P)$–$(D_L)$ in terms of strong duality for $(P)$–$(\overline{D}_L)$ and $\Omega' = K'$ under $\operatorname{epi}(f - g + \delta_A)^c \cap B = \Lambda \cap B$ (Theorem 5.2).
  - **Section 6 (`FenchelLagrangeDuality.lean`)**: Standard and $c$-conjugate Fenchel–Lagrange duals $(D_{FL})$ and $(\overline{D}_{FL})$, weak duality for $(P)$–$(D_{FL})$, equivalence of $(D_{FL})$ and $(\overline{D}_{FL})$ under even convexity of $g$, Example 6.1 ($v(\overline{D}_{FL}) = 0 > -1 = v(P)$ without even convexity of $g$), auxiliary dual-epigraph set $K''$, characterizations of weak duality, zero duality gap, and strong duality for $(P)$–$(\overline{D}_{FL})$ (Theorem 6.2), and the Lean-verified counterexample to the literal converse of Theorem 6.2 (ii).

## Section-to-Module Mapping

| Paper Section (`arXiv:2403.11248v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Preliminaries (Definition 2.1, Theorem 2.3, Definition 2.4) | `PaperLib/Analysis/Convex/EvenlyConvex/Sets.lean`, `PaperLib/Analysis/Convex/EvenlyConvex/Conjugate.lean` | `EvenlyConvex.IsEvenlyConvex`, `EvenlyConvex.evenlyConvexHull`, `EvenlyConvex.IsEvenlyConvexFun`, `EvenlyConvex.evenlyConvexFunHull`, `EvenlyConvex.cCoupling`, `EvenlyConvex.cConj`, `EvenlyConvex.cPrimeConj`, `EvenlyConvex.IsEPrimeConvexSet`, `EvenlyConvex.ePrimeConvexSetHull`, `EvenlyConvex.cSubdiff` |
| §2 Example 2.2 & §3 Dual problems ($(P)$, $(D_L)$, $(\overline{D}_L)$, Example 3.1) | `Papers/arxiv_2403_11248/Defs.lean` | `feasibleSet`, `lagrangeTerm`, `primalObj`, `primalVal`, `lagrangeDualInner`, `lagrangeDualVal`, `cConjLagrangeInner`, `cConjLagrangeDualVal`, `lagrangeDualVal_le_primalVal`, `lagrangeDualVal_eq_cConjLagrangeDualVal`, `not_exists_epigraph_eq_evenlyConvexHull_example22Fun`, `not_hasCConjLagrangeWeakDuality_example31` |
| §4 Duality results for $(P)$–$(\overline{D}_L)$ (Propositions 4.1, 4.8–4.10, Corollary 4.2, Lemmas 4.3–4.7, Remark 1) | `Papers/arxiv_2403_11248/ConjugateLagrangeDuality.lean` | `cConjLagrangeDualVal_le_primalVal_of_hasPrimalSolution`, `cConjLagrangeDualVal_le_primalVal_of_nonempty_cSubdiff`, `lagrangeConjSet`, `lagrangeLambdaSet`, `lagrangeConjRaySet`, `rayHalfSpaceB`, `lagrangeLambdaSet_eq_epigraph`, `union_epigraph_subset_lagrangeConjSet`, `hasCConjLagrangeWeakDuality_iff_subset`, `hasCConjLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq`, `hasCConjLagrangeStrongDuality_iff_eq` |
| §5 Zero duality gap and strong duality for $(P)$–$(D_L)$ (Proposition 5.1, Theorem 5.2) | `Papers/arxiv_2403_11248/StandardLagrangeDuality.lean` | `standardLagrangeOmega`, `standardLagrangeRaySet`, `standardLagrangeRaySet_subset_epigraph`, `hasLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq`, `hasLagrangeStrongDuality_iff_eq`, `hasLagrangeStrongDuality_of_hasCConjLagrangeStrongDuality_of_raySet_eq`, `hasLagrangeStrongDuality_iff_hasCConjLagrangeStrongDuality_and_raySet_eq` |
| §6 Fenchel–Lagrange duality ($(D_{FL})$, $(\overline{D}_{FL})$, Example 6.1, Theorem 6.2) | `Papers/arxiv_2403_11248/FenchelLagrangeDuality.lean` | `fenchelLagrangeInner`, `fenchelLagrangeDualVal`, `cConjFenchelLagrangeInner`, `cConjFenchelLagrangeDualVal`, `fenchelLagrangeDualVal_le_primalVal`, `fenchelLagrangeDualVal_eq_cConjFenchelLagrangeDualVal`, `not_hasCConjFenchelLagrangeWeakDuality_example31`, `fenchelLagrangeConjSet`, `hasCConjFenchelLagrangeWeakDuality_iff_subset`, `ePrimeConvexSetHull_fenchelLagrangeConjSet_inter_eq_of_zeroDualityGap`, `hasCConjFenchelLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_inter_eq`, `hasCConjFenchelLagrangeStrongDuality_iff_inter_eq`, `exists_ePrimeConvexSetHull_inter_eq_not_zeroDualityGap` |

See `## Formalization Notes` for notes on Theorem 6.2 (ii), hypothesis clarifications, and minor typographical slips.

# Projections in an Order Unit Space and Orthogonality (`arXiv:2410.07623v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anil Kumar Karn, *"Projections in an order unit space and orthogonality"* (`arXiv:2410.07623v2`, `arXiv math.FA (2025)`).

## Formalization Notes

All four items below concern active compiled text in `OUP-ortho.tex` (`arXiv:2410.07623v2`, `arXiv math.FA (2025)`). Each discrepancy is accompanied by a formally verified counterexample on a genuine order unit space in [`Counterexamples.lean`](Papers/arxiv_2410_07623/Counterexamples.lean) and an amended statement proved in [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) or [`AdjunctionProjections.lean`](Papers/arxiv_2410_07623/AdjunctionProjections.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing Order Bound $u \le e$ in Theorem 1.3, Lemma 4.1, and the Unnumbered Remark after Theorem 1.3

- **Source Location**: `OUP-ortho.tex`, Section 1, Theorem 1.3 (lines 94–96) and the unnumbered parenthetical remark following Theorem 1.3 (lines 101–102); Section 4, Lemma 4.1 (lines 224–226) and the proof of Theorem 1.3 (line 231).
- **Note**: Definition 1.1 (line 74) defines the order unit property (OUP) for arbitrary $u \in V^+$ ($0 \le u$). However, Lemma 4.1, Theorem 1.3, and the unnumbered remark following Theorem 1.3 assume only $u \in V^+$ (or $u \in V^+ \setminus \{0, e\}$) without requiring $u \le e$ (equivalently $u \in V_1^+$, i.e. $\|u\| \le 1$). In the proof of Lemma 4.1 (line 231), the inequality $e + ((e - u) \pm \|v\|^{-1} v) \ge e \pm \|v\|^{-1} v$ implicitly assumes $e - u \ge 0$.
- **Counterexample (`erratum_oup_missing_le_unit` in [`Counterexamples.lean`](Papers/arxiv_2410_07623/Counterexamples.lean))**: In $(V, e) = (\mathbb{R}, 1)$, let $u = 2$. Then $u \in V^+ \setminus \{0, e\}$ and $u$ has the OUP in $\mathbb{R}$ (since $-\lambda \cdot 2 \le v \le \lambda \cdot 2$ holds trivially for every $v \in \mathbb{R}$ when $\lambda = |v| \ge 0$, giving $-|v| \cdot 2 \le v \le |v| \cdot 2$). Yet:
  1. $\|u\| = 2 \ne 1$, giving a counterexample to Theorem 1.3;
  2. for $v = 1 \in [-2, 2]$, $\|\|v\|(e - u) + v\| = \|1 \cdot (-1) + 1\| = 0 \ne 1 = \|v\|$, giving a counterexample to Lemma 4.1;
  3. $u \notin V_1^+$, so $u$ is not an extreme point of $V_1^+$, giving a counterexample to the unnumbered remark following Theorem 1.3.
- **Amended Formalization**: Adding the hypothesis $u \le e$ (`u ∈ unitPos V`) yields `lemma_oupl`, `thm_oup`, and `mem_extremePoints_unitPos_of_hasOUP` in [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean).

---

### 2. Missing Completeness Hypothesis for Norm-Closedness of $[u] = V_u + V_{e - u}$ in Remark 4.2

- **Source Location**: `OUP-ortho.tex`, Section 4, Remark 4.2 (lines 258–266).
- **Note**: For an order projection $u \in S_V$, Remark 4.2 asserts that $[u] := V_u + V_{e - u}$ is a closed order unit subspace of $V$ without assuming that $V$ is norm-complete (an order unit space need not be complete in general; see also line 300, where $X$ is an arbitrary real normed linear space). While $V_u$ and $V_{e - u}$ are always norm-closed in $V$ and $[u]$ is always linearly isometrically isomorphic to $V_u \oplus_\infty V_{e - u}$, their direct sum $[u]$ need not be closed in $V$ when $V$ is incomplete.
- **Counterexample (`erratum_orderIdealSum_not_closed_without_completeSpace` in [`Counterexamples.lean`](Papers/arxiv_2410_07623/Counterexamples.lean))**: Let $V \subseteq \ell_\infty(\mathbb{N}) \oplus_\infty \ell_\infty(\mathbb{N})$ (`erratum2Subspace`) be the subspace of pairs $(f, g)$ for which there exist $c_1, c_2, a \in \mathbb{R}$ and $N \in \mathbb{N}$ such that $f(n) = c_1 + a / (n + 1)$ and $g(n) = c_2 + a / (n + 1)$ for all $n \ge N$, equipped with order unit $e = ((1), (1))$. Then $(V, e)$ is an order unit space and $u = ((1), (0)) \in S_V$ is an order projection in $V$ with $[u] = \{(f, g) \in V : f \text{ and } g \text{ are eventually constant}\}$. The sequence $z_n = 1 / (n + 1)$ gives $(z, z) \in V \setminus [u]$ as the norm limit of the finitely supported truncations $(z^{(K)}, z^{(K)}) \in [u]$, so $[u]$ is not closed in $V$.
- **Amended Formalization**: `remark_orderIdeal_isClosed` and `remark_orderIdealSum_equiv` hold for arbitrary order unit spaces $(V, e)$, and `remark_orderIdealSum_isClosed` establishes norm-closedness of $[u]$ under `[CompleteSpace V]` in [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean).

---

### 3. Converse in Remark 4.4 for Order Projections

- **Source Location**: `OUP-ortho.tex`, Section 4, Remark 4.4 (lines 294–296).
- **Note**: Let $u, v, w \in S_V$ satisfy $u = v + w$ with $u$ an order projection in $V$. Remark 4.4 states that $v$ and $w$ are order projections in $V$ if and only if $v \perp_\infty^e w$. The forward implication ($\Rightarrow$) holds by Proposition 4.3 applied to $u = v + w$ and $e - v = (e - u) + w$. However, the converse ($\Leftarrow$) fails in general order unit spaces: while $v \perp_\infty^e w$ implies by Proposition 4.3 that $v$ and $w$ have the OUP, their complements $e - v$ and $e - w$ need not have the OUP.
- **Counterexample (`erratum_remark_sum_converse_false` in [`Counterexamples.lean`](Papers/arxiv_2410_07623/Counterexamples.lean))**: Let $V \subseteq \ell_\infty^6$ (`erratum3Subspace`) be the $4$-dimensional subspace spanned by
  $$v = \bigl(1, 0, \tfrac{1}{2}, \tfrac{1}{2}, 0, 0\bigr), \quad
    w = \bigl(0, 1, \tfrac{1}{2}, \tfrac{1}{2}, 0, 0\bigr), \quad
    q = (0, 0, 0, 0, 1, 1), \quad
    h = \bigl(0, 0, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, -\tfrac{1}{2}\bigr),$$
  with order unit $e = v + w + q = (1, 1, 1, 1, 1, 1)$ and $u = v + w = (1, 1, 1, 1, 0, 0)$. Then $(V, e)$ is an order unit space, $u, v, w \in S_V$, $u$ is an order projection in $V$, and $v \perp_\infty^e w$ (as $[-v, v] \cap V = \mathbb{R} v$ and $[-w, w] \cap V = \mathbb{R} w$). Nevertheless, $h \in [-(e - v), e - v]$ has $\|h\| = \frac{1}{2}$ while $h_2 = \frac{1}{2} > \frac{1}{4} = \|h\| (e - v)_2$, so $e - v$ (and symmetrically $e - w$) does not have the OUP.
- **Amended Formalization**: `remark_sum_projections_mp` proves the valid forward implication in [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean).

---

### 4. Coordinate Order and `"order unit"` Typo in Proposition 5.4 and Remark 5.5

- **Source Location**: `OUP-ortho.tex`, Section 5, Proposition 5.4 (line 329) and Remark 5.5 (lines 350–352).
- **Note**:
  1. In Proposition 5.4 and Remark 5.5, the element of $\widetilde{X} = \mathbb{R} \oplus_1 X$ is written as $(x, \frac{1}{2})$ rather than $(\frac{1}{2}, x)$ (compare Lemma 5.1, Proposition 5.2, Remark 5.3, and line 332 inside the proof of Proposition 5.4, all of which write $(\frac{1}{2}, x)$).
  2. Remark 5.5 states that in Proposition 5.4, the phrase $(x, \frac{1}{2})$ has the OUP'' can be replaced by $(x, \frac{1}{2})$ is an order unit''. In fact, for $\|x\| = \frac{1}{2}$, $(\frac{1}{2}, x)$ is never an order unit of $\widetilde{X}$; the intended replacement is $(\frac{1}{2}, x)$ is an order projection'' (following Remark 5.3 at lines 325–327).
- **Counterexample (`erratum_remark_adjunction_not_order_unit` in [`Counterexamples.lean`](Papers/arxiv_2410_07623/Counterexamples.lean))**: In $\widetilde{\mathbb{R}} = \mathbb{R} \oplus_1 \mathbb{R}$ (`AdjunctionSpace ℝ`), $x = \frac{1}{2}$ satisfies $\|x\| = \frac{1}{2}$ and $u = (\frac{1}{2}, \frac{1}{2})$ has the OUP, yet for $v = (0, -1) \in \widetilde{\mathbb{R}}$ there is no $r \in \mathbb{R}$ with $v \le r u$, because $v \le r u$ requires $|\frac{r}{2} + 1| \le \frac{r}{2}$.
- **Amended Formalization**: `prop_strict` and `remark_strict_order_projection` formalize the characterization for $(\frac{1}{2}, x)$ having the OUP and being an order projection in [`AdjunctionProjections.lean`](Papers/arxiv_2410_07623/AdjunctionProjections.lean).

## Source & Attribution

- **Title**: *Projections in an order unit space and orthogonality*
- **Author(s)**: Anil Kumar Karn
- **Copyright**: Copyright © 2025 Anil Kumar Karn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07623v2 (`arXiv:2410.07623v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and remarks from `arXiv:2410.07623v2` are formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Four unguarded statements in the preprint (missing $u \le e$ in Theorem 1.3, Lemma 4.1, and the unnumbered remark following Theorem 1.3; missing completeness of $V$ for norm-closedness of $[u]$ in Remark 4.2; false converse of Remark 4.4 for order projections; and a typographical slip in Proposition 5.4 / Remark 5.5) are documented with compiling counterexamples in [`Counterexamples.lean`](Papers/arxiv_2410_07623/Counterexamples.lean) and proved in amended form in [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) and [`AdjunctionProjections.lean`](Papers/arxiv_2410_07623/AdjunctionProjections.lean); see `## Formalization Notes` for details.

## Module & Theorem Correspondence

| Source Reference (`OUP-ortho.tex`) | Statement Summary | Lean 4 Declaration(s) | Module | Carriers & Hypotheses | Status & Proof | Discrepancies / Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 1, Def. 1.1 | Order unit property (OUP) of $u \in V^+$ | `OrderUnitSpace.HasOrderUnitProperty` | [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) | Order unit space $(V, e)$, $u \in V^+$ | Defined (exact) | Exact definition of OUP |
| Sec. 1, Thm. 1.3 | $u$ has OUP $\iff u \in S_V$ and $(e - u) \perp_\infty [-u, u]$ | `thm_oup` | [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) | Order unit space $(V, e)$, $0 \le u \le e$, $u \notin \{0, e\}$ | Proved (repaired) | Restores missing $u \le e$; Step 2 proved directly without external ref. |
| Sec. 1, Unnumbered remarks after Thm. 1.3 | OUP elements in $V_1^+ \setminus \{0, e\}$ lie in $S_V$; OUP elements in $V_1^+$ are extreme points of $V_1^+$ | `mem_unitOrderSphere_of_hasOUP`, `mem_extremePoints_unitPos_of_hasOUP` | [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) | Order unit space $(V, e)$, $u \in V_1^+$ | Proved (repaired) | Restores missing $u \in V_1^+$ ($u \le e$) on extreme-point claim |
| Sec. 1, Cor. 1.4 | Order projection equivalence $u \perp_\infty^e (e - u)$ on $S_V$ | `IsOrderProjection`, `cor_poud` | [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) | Order unit space $(V, e)$, $u \in S_V$ | Proved (exact) | Full 3-way `List.TFAE` equivalence |
| Sec. 2, Def. 2.1 & Prop. 2.2 | $x \perp_1 y \iff \\|x \pm y\\| = \\|x\\| + \\|y\\|$ | `OrderUnitSpace.IsOneOrthogonal`, `prop_orth1` | [`NormedOrthogonality.lean`](Papers/arxiv_2410_07623/NormedOrthogonality.lean) | Real normed space $X$, $x, y \in X$ | Proved (exact) | Full equivalence |
| Sec. 2, Lem. 2.3 | Duality between $1$- and $\infty$-orthogonality for normalized $x \pm y$ | `lemma_pd`, `lemma_pd_one`, `lemma_pd_two` | [`NormedOrthogonality.lean`](Papers/arxiv_2410_07623/NormedOrthogonality.lean) | Real normed space $X$, $x, y \in X \setminus \{0\}$ | Proved (exact) | Both directions proved |
| Sec. 2, Prop. 2.4 | $x \perp_\infty y \iff \\|\\|x\\|^{-1} x \pm \\|y\\|^{-1} y\\| = 1$ | `prop_oinfty` | [`NormedOrthogonality.lean`](Papers/arxiv_2410_07623/NormedOrthogonality.lean) | Real normed space $X$, $x, y \in X \setminus \{0\}$ | Proved (exact) | Full equivalence |
| Sec. 3, Def. 3.1 & Thm. 3.2 | $u \perp_\infty^a v \implies u \perp_\infty^e v$ in any absolute order unit space | `ExtInftyOrthogonal`, `OrderUnitSpace.AbsInftyOrthogonal`, `OrderUnitSpace.IsAbsoluteOrderUnitSpace`, `thm_e_eq_a`, `thm_e_eq_a_iff` | [`NormedOrthogonality.lean`](Papers/arxiv_2410_07623/NormedOrthogonality.lean) | Absolute order unit space $(V, e, \|\cdot\|)$, $u, v \in V^+$ | Proved (exact) | Proves both implication and equivalence |
| Sec. 3, Cor. 3.3 | $a \perp_\infty^e b \iff a \perp_\infty^a b \iff a b = 0$ in any $\mathrm{C}^*$-algebra | `cor_cstar_ortho`, `cor_unital_cstar_ortho`, `cor_cstar_ext_iff_abs`, `cor_cstar_abs_iff_mul_eq_zero`, `cor_cstar_ext_iff_mul_eq_zero` | [`NormedOrthogonality.lean`](Papers/arxiv_2410_07623/NormedOrthogonality.lean) | Non-unital and unital $\mathrm{C}^*$-algebra $A$, $a, b \in A^+$ | Proved (exact) | Proved directly via continuous functional calculus without external oracle |
| Sec. 4, Lem. 4.1 | OUP equivalence $\\|\\|v\\|(e - u) \pm v\\| = \\|v\\|$ on $[-u, u]$ | `lemma_oupl` | [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) | Order unit space $(V, e)$, $0 \le u \le e$ | Proved (repaired) | Restores missing $u \le e$; counterexample `erratum_oup_missing_le_unit` |
| Sec. 4, Rem. 4.2 | Order ideals $V_u, V_{e-u}$ as closed order unit subspaces; $[u] \cong V_u \oplus_\infty V_{e-u}$ | `orderIdealSum`, `remark_orderIdeal_isOrderUnitSpace`, `remark_orderIdeal_isClosed`, `remark_orderIdeal_orderConvex`, `remark_orderIdealSum_isOrderUnitSpace`, `remark_orderIdealSum_orth`, `remark_orderIdealSum_equiv`, `remark_orderIdealSum_isClosed` | [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) | Order unit space $(V, e)$, $u$ order projection (plus `[CompleteSpace V]` for closedness of $[u]$) | Proved (repaired) | Restores `[CompleteSpace V]` for norm-closedness of $[u]$; counterexample `erratum_orderIdealSum_not_closed_without_completeSpace` |
| Sec. 4, Prop. 4.3 | For $u = v + w$ in $S_V$ with $u$ OUP, $v, w$ have OUP $\iff v \perp_\infty^e w$ | `prop_sum` | [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) | Order unit space $(V, e)$, $u, v, w \in S_V$, $u = v + w$, $u$ OUP | Proved (exact) | Full equivalence |
| Sec. 4, Rem. 4.4 | For $u = v + w$ in $S_V$ with $u$ an order projection, $v, w$ order projections $\implies v \perp_\infty^e w$ | `remark_sum_projections_mp` | [`OrderUnitProjections.lean`](Papers/arxiv_2410_07623/OrderUnitProjections.lean) | Order unit space $(V, e)$, $u, v, w \in S_V$, $u = v + w$, $u$ order projection | Proved (forward implication) | Converse fails in general; counterexample `erratum_remark_sum_converse_false` |
| Sec. 5, Lem. 5.1 | $S_{\widetilde{X}} = \{(\frac{1}{2}, x) : \\|x\\| = \frac{1}{2}\}$ in $\widetilde{X} = \mathbb{R} \oplus_1 X$ | `OrderUnitSpace.AdjunctionSpace`, `mem_adjunctionSpace_unitOrderSphere_iff`, `lemma_adjunction_sphere` | [`AdjunctionProjections.lean`](Papers/arxiv_2410_07623/AdjunctionProjections.lean) | Real normed space $X$ | Proved (exact) | Full set equality |
| Sec. 5, Prop. 5.2 & Rem. 5.3 | $(\frac{1}{2}, x)$ has OUP $\iff \widetilde{X}_{(\frac{1}{2}, x)} = \mathbb{R}(\frac{1}{2}, x)$; order projection characterization | `prop_aoup`, `remark_adjunction_projection`, `remark_adjunction_projection_iff_orderIdeal` | [`AdjunctionProjections.lean`](Papers/arxiv_2410_07623/AdjunctionProjections.lean) | Real normed space $X$, $\\|x\\| = \frac{1}{2}$ | Proved (exact) | Full equivalences |
| Sec. 5, Prop. 5.4 & Rem. 5.5 | $(\frac{1}{2}, x)$ has OUP (equivalently, is an order projection) for all $\\|x\\| = \frac{1}{2}$ $\iff X$ is strictly convex | `prop_strict`, `remark_strict_order_projection` | [`AdjunctionProjections.lean`](Papers/arxiv_2410_07623/AdjunctionProjections.lean) | Real normed space $X$ | Proved (repaired) | Fixes coordinate typo $(x, \frac{1}{2}) \mapsto (\frac{1}{2}, x)$ and `"order unit"` $\mapsto$ `"order projection"`; counterexample `erratum_remark_adjunction_not_order_unit` |

## Non-Vacuity & Counterexamples

[`Witnesses.lean`](Papers/arxiv_2410_07623/Witnesses.lean) establishes joint consistency and non-vacuity of the main typeclasses and hypotheses on concrete order unit spaces—including $(\mathbb{R}, 1)$, the self-adjoint part of $M_2(\mathbb{C}) = \mathcal{B}(\mathbb{C}^2)$ with unital $\mathrm{C}^*$-order and absolute value $|a| = a^+ + a^-$, $\mathbb{R} \oplus_\infty \mathbb{R}$, and $\widetilde{\mathbb{R}} = \mathbb{R} \oplus_1 \mathbb{R}$—and [`Counterexamples.lean`](Papers/arxiv_2410_07623/Counterexamples.lean) provides formal counterexamples to the four unguarded statements cataloged in `## Formalization Notes`.

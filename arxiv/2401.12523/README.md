# On Polynomial Automorphisms of Nagata Type

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On polynomial automorphisms of Nagata type* by Jorge A. C. Huarcaya and
Joe Palacios (`arXiv:2401.12523v2`, submitted 2025-10-18).

## Formalization Notes

All items below refer to the compiled source `article.tex`
(`arXiv:2401.12523v2`, submitted 2025-10-18, stopped at `\end{document}` on line 695).

### 1. Section 2, Corollary 2 (`article.tex`, lines 345–359): Parameter specialization can drop weighted degree

#### Source Statement and Discrepancy

In Section 2 (lines 345–349), Corollary 2 states that if $p_s(t_1, t_2) \in K[t_1, t_2, s]$ is a
polynomial deformation of $p(t_1, t_2) \in K[t_1, t_2]$ (meaning $H(t_1, t_2, 0) = p(t_1, t_2)$
and $p_s(t_1, t_2) = H(t_1, t_2, s)$), and if $(f, g, h)$ and $(f_s, g_s, h_s)$ are the
corresponding Nagata automorphisms for $\varphi = p(xz+y^2, z)$ and $\varphi_s = p_s(xz+y^2, z)$,
then
$$\mathcal{L}_\infty(f_s, g_s, h_s) \leq \mathcal{L}_\infty(f, g, h).$$

The proof in lines 351–352 infers $\mathrm{supp}(p) \subseteq \mathrm{supp}(p_s)$ with respect to
$(t_1, t_2)$ and hence $d_v(p) \leq d_v(p_s)$ for $v = (2, 1)$. While that support inclusion holds
in the ring $K[s][t_1, t_2]$ with indeterminate $s$, it need not hold after specializing $s$ to a
point $s_0 \in K^n$ (the specialization required for $(f_{s_0}, g_{s_0}, h_{s_0})$ to define a
polynomial automorphism $K^3 \to K^3$ with a real Łojasiewicz exponent $\mathcal{L}_\infty$), because
coefficients in $K[s]$ can vanish at $s_0 \neq 0$ and reduce $d_v(p_{s_0})$.

#### Verified Counterexamples

Two counterexamples satisfying every hypothesis of Corollary 2 over any nontrivially normed field
$K$ (in particular $K = \mathbb{R}$ or $K = \mathbb{C}$) are proved in
`Papers/arxiv_2401_12523/Lojasiewicz.lean`:

1. **Linear deformation** (`cor2CounterexampleH`, `cor2_counterexample_at_one`):
   Take $H(t_1, t_2, s) = (1 - s) t_1 \in K[t_1, t_2, s]$, deforming $p(t_1, t_2) = t_1$.
   At $s = 0$, $\varphi = xz + y^2$ has degree $2$, so $\mathcal{L}_\infty(f, g, h) = 1/5$.
   At $s = 1$, $p_1 = 0$ and $(f_1, g_1, h_1) = (x, y, z)$, so
   $\mathcal{L}_\infty(f_1, g_1, h_1) = 1 > 1/5 = \mathcal{L}_\infty(f, g, h)$.
2. **Nonzero-$\varphi_1$ deformation** (`cor2CounterexampleAltH`, `cor2_counterexampleAlt_at_one`):
   Take $H(t_1, t_2, s) = (1 - s) t_1^2 + t_2 \in K[t_1, t_2, s]$, deforming
   $p(t_1, t_2) = t_1^2 + t_2$. At $s = 0$, $d_{(2,1)}(p) = 4$ and
   $\mathcal{L}_\infty(f, g, h) = 1/9$. At $s = 1$, $p_1(t_1, t_2) = t_2$ ($\varphi_1 = z \neq 0$),
   $d_{(2,1)}(p_1) = 1$, and $\mathcal{L}_\infty(f_1, g_1, h_1) = 1/3 > 1/9 = \mathcal{L}_\infty(f, g, h)$.

#### Amended Statements

Two adjusted formulations are proved in `Papers/arxiv_2401_12523/Lojasiewicz.lean`:

1. **Explicit non-drop hypothesis**
   (`lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_weightedTotalDegree_le`):
   Whenever $d_{(2,1)}(p) \leq d_{(2,1)}(p_s)$ (in particular, whenever $\mathrm{supp}(p)
   \subseteq \mathrm{supp}(p_s)$ at the specialized parameter $s$, proved in
   `lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_support_subset`), one has
   $\mathcal{L}_\infty(f_s, g_s, h_s) \leq \mathcal{L}_\infty(f, g, h)$.
2. **Local upper semicontinuity near $s = 0$**
   (`exists_isOpen_zero_mem_lojasiewiczInfExponent_le`,
   `eventually_lojasiewiczInfExponent_nagataMap_polyDeformEval_le`):
   For every polynomial deformation $H$ of $p$, there exists an open neighborhood $U \subseteq K^n$
   of $0$ (defined by nonvanishing of a coefficient of maximal $(2,1)$-weight when $p \neq 0$) on
   which $\mathcal{L}_\infty(f_s, g_s, h_s) \leq \mathcal{L}_\infty(f, g, h)$ holds for all $s \in U$.

## Source & Attribution

- **Title**: *On polynomial automorphisms of Nagata type*
- **Author(s)**: Jorge A. C. Huarcaya, Joe Palacios
- **Copyright**: Copyright © 2025 Jorge A. C. Huarcaya, Joe Palacios (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12523 (`arXiv:2401.12523v2`); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Sections 1–4** of `article.tex` (up to `\end{document}` at line 695) are formalized under
  `namespace Papers.arxiv_2401_12523`.
- **Proofs (under standard Lean axioms)**: All results in `NagataMap.lean`, `LinearPDE.lean`, `Lojasiewicz.lean`
  (including Płoski's formula $\mathcal{L}_\infty(F) = 1 / \deg(F^{-1})$ for polynomial
  automorphisms over any nontrivially normed field in nonzero dimension), and the weighted-degree /
  initial-form results in `WeightedAndWild.lean` are proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Imported external pillar**: The wildness results in `WeightedAndWild.lean`
  (`not_mem_tameSubgroup_of_pderiv_weightInitialForm`,
  `not_mem_tameSubgroup_nagataAlgEquiv_of_pderiv_ne_zero`,
  `not_mem_tameSubgroup_nagataAlgEquiv_X_zero_pow`, `classicalNagataAlgEquiv_not_mem_tameSubgroup`,
  `not_mem_tameSubgroup_nagataAlgEquiv_exwwPoly`) depend on the Shestakov–Umirbaev wildness
  criterion `MvPolynomial.not_mem_tameSubgroup_of_weightInitialForm` (Shestakov–Umirbaev 2004,
  Theorem 4 and Corollary 8) in
  `PaperLib.AlgebraicGeometry.AffineSurfaceFibration.WildAutomorphism`.
- **Amended result**: The unguarded specialization claim in Section 2 Corollary 2 admits
  counterexamples at parameter values where the weighted degree drops (e.g., $s = 1$ for
  $H(t_1, t_2, s) = (1 - s) t_1$); sharp global and local upper-semicontinuity repairs are proved
  in `Lojasiewicz.lean` and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source location (`article.tex`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1, Eq. (1); Section 2, Definition 1 (Eq. (2)), Lemma 1, Remark 1, Proposition 1, Proposition 2 (Eq. (3)) | Nagata polynomial maps, classical and Bass specializations, map Milnor number $\mu = 1$, non-automorphism examples ($\varphi = x, y$), Jacobian determinant PDE condition, explicit polynomial inverse | [`Papers/arxiv_2401_12523/NagataMap.lean`](Papers/arxiv_2401_12523/NagataMap.lean) |
| Section 3, Theorem 1 (Eq. (7)), Corollary 3, Lemma 3 (Eq. (8)), Eq. (9), Lemma 4, Proposition 4; Section 4 (proofs of Theorem 1 and Corollary 3) | Homogeneous component invariance, $z$-coefficient recurrence, general polynomial solution $\varphi = p(xz+y^2, z)$ of $-2y\varphi_x + z\varphi_y = 0$, parity splitting, Jacobian conjecture equivalence for Nagata maps | [`Papers/arxiv_2401_12523/LinearPDE.lean`](Papers/arxiv_2401_12523/LinearPDE.lean) |
| Section 2, Definition 2, Proposition 3, Lemma 2 (Eqs. (4)–(5)), Example 1, Corollary 1, Examples 2–3; Section 1, Eq. (1) (wildness) | Weighted degree $d_v$ and initial form $h^v$, inverse degree $2\deg\varphi + 1$, wildness criterion, $\overline{p(xz+y^2, z)} = p^{(2,1)}(xz+y^2, z)$, wild Nagata families | [`Papers/arxiv_2401_12523/WeightedAndWild.lean`](Papers/arxiv_2401_12523/WeightedAndWild.lean) |
| Section 2, Eq. (6), polynomial deformations, Corollary 2 | Global Łojasiewicz exponent $\mathcal{L}_\infty(f,g,h) = (2\deg\varphi+1)^{-1}$, parameter specialization counterexamples, weighted-degree non-drop and open-neighborhood semicontinuity repairs | [`Papers/arxiv_2401_12523/Lojasiewicz.lean`](Papers/arxiv_2401_12523/Lojasiewicz.lean) |

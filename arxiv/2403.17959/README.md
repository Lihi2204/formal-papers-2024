# Rational Diophantine Sextuples with Strong Pair (`arXiv:2403.17959v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rational Diophantine sextuples with strong pair* by Andrej Dujella, Matija Kazalicki, and Vinko Petričević (`arXiv:2403.17959v1`).

## Overview

A rational Diophantine $m$-tuple is a set of $m$ distinct nonzero rational numbers $\{a_1, \dots, a_m\}$ such that $a_i a_j + 1$ is a rational square for all $1 \le i < j \le m$; an element $a$ is *strong* if $a^2 + 1$ is also a rational square. Using the induced elliptic curves $E_{a,b,c} : y^2 = (x + ab)(x + ac)(x + bc)$, regularity polynomials $r_4$ and $r_5$, an affine genus-$1$ curve $C : p(u, v) = 0$ birationally equivalent to the rank-$1$ elliptic curve $E : y^2 + xy + y = x^3 - 33x + 68$, and degree-$1$ isogenies $\phi_W : E_{a,b,c} \to E_{a',b',c'}$, the paper constructs three parametric families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ of special rational Diophantine triples containing a strong pair and proves that every valid triple in these families extends to a rational Diophantine sextuple in infinitely many ways, yielding infinitely many rational Diophantine sextuples with a strong pair.

All definitions, propositions, theorems, remarks, classification claims, family transitions, and numerical examples in `main.tex` are formalized (the unproved background remarks on the exact Mordell–Weil rank of $E(\mathbb{Q})$ at `main.tex:134` beyond the proved order $6$ of $[-1, 10]$ and infinite order of $[11/4, -25/8]$, and on Faltings finiteness for the genus-$2$ curve in Remark 2 at `main.tex:331`, are not used in the proofs and are not separately formalized). Eight minor source discrepancies identified during formalization (all repairable without affecting the main theorems) are documented with formal counterexamples and corrected statements in [Formalization Notes](#formalization-notes).

## Formalization Notes

Source: Andrej Dujella, Matija Kazalicki, and Vinko Petričević, *Rational Diophantine sextuples with strong pair*, `arXiv:2403.17959v1` (`main.tex`).

All items below are minor, repairable discrepancies in the compiled source that do not affect the truth of the paper's main theorems (Theorems 1 and 2). Every counterexample and amended statement below is formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Remark 1 — automorphism claim for $(u, v) \mapsto (-u, 1/v)$ (`main.tex:157-159`)**
   - **Printed statement:** Remark 1 states that both $(u, v) \mapsto (v, u)$ and $(u, v) \mapsto (-u, 1/v)$ are automorphisms of the curve $C : p(u, v) = 0$.
   - **Discrepancy:** While $(u, v) \mapsto (v, u)$ preserves $C$, the map $(u, v) \mapsto (-u, 1/v)$ satisfies $p(-u, 1/v) v^4 = -s_1(u, v)$ rather than preserving $p(u, v) = 0$. At $(0, 3) \in C(\mathbb{Q})$, $p(0, 1/3) \ne 0$, and at the non-degenerate point $(-128/119, 135/169) \in C(\mathbb{Q})$, $p(128/119, 169/135) \ne 0$.
   - **Formal counterexamples & repair:** `Papers.arxiv_2403_17959.counterexample_remark1_not_automorphism_simple`, `Papers.arxiv_2403_17959.counterexample_remark1_not_automorphism`, `Papers.arxiv_2403_17959.curvePoly_neg_inv_eq_neg_S1`, `Papers.arxiv_2403_17959.curvePoly_swap`, and `Papers.arxiv_2403_17959.curvePoly_neg_inv_both` (showing $(u, v) \mapsto (-1/u, -1/v)$ is an automorphism of $C$, and $\mathcal{F}_2(v, u) = -\mathcal{F}_3(u, v)$ already transfers all properties directly between $\mathcal{F}_2$ and $\mathcal{F}_3$ on $C$).

2. **Section 2 — missing $+1$ in the $x$-coordinate of $R$ (`main.tex:177`)**
   - **Printed statement:** $S = 2R$ where $R = [rs + rt + st, (r + s)(r + t)(s + t)]$.
   - **Discrepancy:** For the triple $\{1, 3, 8\}$ with $(r, s, t) = (2, 3, 5)$, the point $[rs + rt + st, (r + s)(r + t)(s + t)] = [31, 280]$ does not lie on $E_{1,3,8} : y^2 = (x + 3)(x + 8)(x + 24)$. The correct point is $R = [rs + rt + st + 1, (r + s)(r + t)(s + t)]$, which lies on $E_{a,b,c}$ and satisfies $2R = S$.
   - **Formal counterexample & repair:** `Papers.arxiv_2403_17959.counterexample_pointR_printed_xCoord`, `Papers.arxiv_2403_17959.pointR`, and `Papers.arxiv_2403_17959.two_smul_pointR`.

3. **Section 4 — omitted $(ab + 1)^2$ factor in $r_5(a, a, b, b, c)$ (`main.tex:241`)**
   - **Printed statement:** $r_5(a, a, b, b, c) = (abc)^2 - 2 a c^2 b - 4 a c + c^2 - 4 c b - 4$.
   - **Discrepancy:** Evaluating both sides at $(a, b, c) = (1, 1, 0)$ gives $r_5(1, 1, 1, 1, 0) = -16 \ne -4$. The exact identity is $r_5(a, a, b, b, c) = (ab + 1)^2 ((abc)^2 - 2 a c^2 b - 4 a c + c^2 - 4 c b - 4)$. Since $ab + 1 \ne 0$ for special triples, the vanishing locus is unaffected.
   - **Formal counterexample & repair:** `Papers.arxiv_2403_17959.counterexample_r5_aa_bb_c_printed_formula` and `Papers.arxiv_2403_17959.r5_aa_bb_c_eq`.

4. **Section 4 — missing factor of $4$ in $p(u, v) + t(u, v)$ (`main.tex:274`)**
   - **Printed statement:** $p(u, v) + t(u, v) = (uv + 1)^2 (uv - u - v - 1)^2$.
   - **Discrepancy:** At $(u, v) = (0, 0)$, $p(0, 0) + t(0, 0) = 4 \ne 1$. The exact identity is $p(u, v) + t(u, v) = 4 (uv + 1)^2 (uv - u - v - 1)^2$, so $t(u, v)$ is still a perfect square whenever $p(u, v) = 0$.
   - **Formal counterexample & repair:** `Papers.arxiv_2403_17959.counterexample_p_add_t_missing_four` and `Papers.arxiv_2403_17959.curvePoly_add_tPoly`.

5. **Section 4 — sign discrepancy in the birational map $\alpha : C \to \mathcal{D}$ (`main.tex:303`)**
   - **Printed statement:** $\alpha : C \to \mathcal{D}$ is defined by $(u, v) \mapsto \bigl(\frac{-1 + uv}{u + v}, -v\bigr)$.
   - **Discrepancy:** For $(0, 3) \in C(\mathbb{Q})$ and $(-128/119, 135/169) \in C(\mathbb{Q})$, the printed image does not satisfy $t_3(u', v') = 0$. The correct birational map is $\alpha(u, v) = \bigl(\frac{-1 - uv}{u - v}, -v\bigr)$, which satisfies $t_3(\alpha(u, v)) (u - v)^4 = (v^2 + 1)^2 p(u, v)$ and recovers $-\mathcal{F}_2(u, v)$ after swapping $(u, v)$ (while $(u, v) \mapsto \bigl(\frac{u - v}{uv + 1}, u\bigr)$ maps $C$ onto $t_2 = 0$ and recovers $\mathcal{F}_2(u, v)$ directly).
   - **Formal counterexample & repair:** `Papers.arxiv_2403_17959.counterexample_alphaMap_printed`, `Papers.arxiv_2403_17959.alphaMap`, `Papers.arxiv_2403_17959.curveD_alpha_correspondence`, and `Papers.arxiv_2403_17959.curveT2_beta_correspondence`.

6. **Section 5 — Proposition `prop: phi` hypothesis $6W \ne \mathcal{O}$ in the converse (`main.tex:327-329`)**
   - **Printed statement:** Proposition `prop: phi` requires $6W \ne \mathcal{O}$ and asserts that every rational Diophantine triple $\{a', b', c'\}$ with $S(a', b', c') = 0$ and $E_{a',b',c'} \cong E_{a,b,c}$ is obtained from such a point $W$.
   - **Discrepancy:** For the rational Diophantine triple $\{-7/4, -12/7, 15/28\}$, we have $S(a, b, c) = 0$, $c_4 \ne 0$, $c_6 \ne 0$ (so $\operatorname{Aut}(E_{a,b,c}) = \{\pm 1\}$), and $2P = \pm S$, hence $6P = \mathcal{O}$. Every isomorphism $E_{a,b,c} \to E_{a,b,c}$ maps $P$ to $\pm P$, so the triple $\{a', b', c'\} = \{a, b, c\}$ itself is only induced by $W = \pm P$, which fails $6W \ne \mathcal{O}$. The exact condition used in the text's proof (`main.tex:316`) is $W \ne \pm S$ and $2W \ne \mathcal{O}$, under which both the forward construction and the converse hold unconditionally.
   - **Formal counterexample & repair:** `Papers.arxiv_2403_17959.counterexample_prop_phi_six_smul`, `Papers.arxiv_2403_17959.prop_phi_forward`, `Papers.arxiv_2403_17959.prop_phi_forward_of_six_smul_ne_zero`, and `Papers.arxiv_2403_17959.prop_phi_converse`.

7. **Sections 5–6 — coordinate ordering convention for $b'$ vs $c'$ under $\phi_{W_1}$ (`main.tex:334` vs `main.tex:355-369`)**
   - **Printed statement:** Line 334 fixes the ordering $\phi_W([-ab, 0]) = [-a'b', 0]$, $\phi_W([-ac, 0]) = [-a'c', 0]$, $\phi_W([-bc, 0]) = [-b'c', 0]$, while lines 355–366 compute $\phi_{W_1}([-ab, 0]) = [-a(a-c)/(ac+1), 0]$, $\phi_{W_1}([-ac, 0]) = [-a(a-b)/(ab+1), 0]$, and assert $b' = x(\phi_{W_1}(B + T_3)) / (a'b'c')$.
   - **Discrepancy:** Under the line-334 convention, the images in lines 361–363 force $a' = a$, $b' = (a - c)/(ac + 1)$, and $c' = (a - b)/(ab + 1)$ (up to simultaneous sign), whereas $x(\phi_{W_1}(B + T_3))/(a'b'c') = (a - b)/(ab + 1) = c'$. On the Section 6 example $(30464/2223, 22815/5168, 361/7956)$, this gives $b' = 10881/1292 \ne 4807/31824 = x(\phi_{W_1}(B + T_3))/(a'b'c') = c'$. Swapping $b'$ and $c'$ (so $\phi_{W_1}([-ab, 0]) = [-a'c', 0]$ and $\phi_{W_1}([-ac, 0]) = [-a'b', 0]$) gives $(a', b', c') = (a, (a-b)/(ab+1), (a-c)/(ac+1))$, satisfying both $a'^2 = a^2$, $b' = x(\phi_{W_1}(B + T_3))/(a'b'c')$, and agreement with $\mathcal{F}_2$.
   - **Formal counterexample & repair:** `Papers.arxiv_2403_17959.counterexample_sec6_line334_ordering`, `Papers.arxiv_2403_17959.prop_sec6_W1_phiTriple`, `Papers.arxiv_2403_17959.prop_sec6_W1_swapped`, and `Papers.arxiv_2403_17959.prop_sec6_W1_special_and_regular`.

8. **Section 6 Example — parameter $(u_0, v_0) = (-119/128, -135/169)$ lies on $s_1 = 0$ rather than $C$ (`main.tex:390`)**
   - **Printed statement:** The Section 6 Example states that $(u_0, v_0) = (-119/128, -135/169)$ is a rational point on the curve $C : p(u, v) = 0$.
   - **Discrepancy:** While $\mathcal{F}_1(u_0, v_0)$, $\mathcal{F}_2(u_0, v_0)$, and $\mathcal{F}_3(u_0, v_0)$ equal the three printed triples, we have $p(-119/128, -135/169) = 79514590977/3041632256 \ne 0$; instead, $(u_0, v_0)$ satisfies the isomorphic curve equation $s_1(u_0, v_0) = 0$ from Section 4. Applying $\sigma(u, v) = (1/u, -v)$ yields $(-128/119, 135/169) \in C(\mathbb{Q})$, which produces the negated triples $-\mathcal{F}_i(u_0, v_0)$.
   - **Formal counterexample & repair:** `Papers.arxiv_2403_17959.counterexample_example_point_not_on_C` and `Papers.arxiv_2403_17959.example_section6_points_and_isomorphisms`.

## Source & Attribution

- **Title**: *Rational Diophantine sextuples with strong pair*
- **Author(s)**: Andrej Dujella, Matija Kazalicki, Vinko Petričević
- **Copyright**: Copyright © 2024 Andrej Dujella, Matija Kazalicki, Vinko Petričević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17959 (`arXiv:2403.17959v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2403_17959.lean` | Root umbrella re-exporting all seven submodules. |
| `Papers/arxiv_2403_17959/Defs.lean` | Rational Diophantine tuples, strong elements/pairs, special triples, $S(a,b,c)$, regularity polynomials $r_4, r_5$, curve $C : p(u,v) = 0$, elliptic curve $E$, families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$, and induced curve $E_{a,b,c}$ with points $P, T_1, T_2, T_3, S, R, A, B, W_1, W_2$. |
| `Papers/arxiv_2403_17959/InducedCurve.lean` | $2$-descent square lemmas on $E_{a,b,c}$, $2R = S$, $\operatorname{ord}(S) = 3 \iff S(a,b,c) = 0$, the DKMS sextuple construction (`dkms_sextuple_of_infiniteOrder`, `infinite_sextuple_extensions_of_infiniteOrder`), and infinite order of $P$ when $r_4(a,b,c,0) \ne 0$. |
| `Papers/arxiv_2403_17959/Regularity.lean` | Symmetry of $r_4, r_5$ and Proposition `prop:regularity` (`prop_regularity_a`, `prop_regularity_a_B`, `prop_regularity_b`). |
| `Papers/arxiv_2403_17959/CurveAndFamilies.lean` | Lutz–Nagell proof that $[-1, 10]$ has order $6$ and $[11/4, -25/8]$ has infinite order on $E(\mathbb{Q})$, birational maps between $E$ and $C$, infinitude of $C(\mathbb{Q})$, Remark `rem:1` and counterexample, square identities for $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$, and $r_4(a,b,c,0) \ne 0$ on all three families. |
| `Papers/arxiv_2403_17959/CurveIsomorphism.lean` | Section 5 isomorphism $\phi_W$ (`phiVariableChange`, `phiTriple`, `phiAddEquiv`, `phiIsogeny`), forward and converse Proposition `prop: phi` (`prop_phi_forward`, `prop_phi_forward_of_six_smul_ne_zero`, `prop_phi_converse`), counterexample to the $6W \ne \mathcal{O}$ converse (`counterexample_prop_phi_six_smul`), and Remark 2 (`remark2_hyperelliptic_equation`, `remark2_pointP_induces_id`). |
| `Papers/arxiv_2403_17959/MainTheorems.lean` | Theorem 1 (`theorem_1`, `theorem_1_F1`, `theorem_1_F2`, `theorem_1_F3`, `theorem_1_nonvacuous`), Theorem 2 (`theorem_2`, `theorem_2_infinitely_many_base_triples`), Section 2 question (`answer_section2_question`), Section 4 factorizations, corrected map $\alpha : C \to \mathcal{D}$, and classification of $r_5$- and $r_4$-regular special triples. |
| `Papers/arxiv_2403_17959/FamilyIsomorphisms.lean` | Section 6 Proposition `prop:imrn` (`prop_imrn`), coordinates of $W_1, W_2$, Proposition on $a'^2 = a^2$ and $x(\phi_{W_1}(B + T_3))/(a'b'c')$ (`prop_sec6_W1_phiTriple`, `prop_sec6_W1_swapped`, `prop_sec6_W1_special_and_regular`), all six transitions among $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$, and the Sections 3 and 6 numerical examples. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2403_17959.*`) |
|---|---|
| §1 Curve $C$, elliptic curve $E$, points $[-1, 10]$ and $[11/4, -25/8]$ (L126–135) | `curvePoly`, `baseEllipticCurve`, `addOrderOf_baseTorsionPoint`, `not_isOfFinAddOrder_baseFreePoint`, `infinite_curveC_points` |
| §1 Theorem `thm:1` (L153–155) | `theorem_1`, `theorem_1_F1`, `theorem_1_F2`, `theorem_1_F3`, `theorem_1_nonvacuous` |
| §1 Remark `rem:1` (L157–159) | `remark1_F2_swap`, `remark1_F3_neg_inv`, `curvePoly_swap`, `curvePoly_neg_inv_both`, `counterexample_remark1_not_automorphism` |
| §1 Theorem 2 (L162–164) | `theorem_2`, `theorem_2_infinitely_many_base_triples` |
| §2 $E_{a,b,c}$, $2R = S$, $\operatorname{ord}(S)=3 \iff S(a,b,c)=0$, DKMS sextuples (L168–185) | `inducedCurve`, `two_smul_pointR`, `addOrderOf_pointS_eq_three_iff`, `dkms_sextuple_of_infiniteOrder`, `infinite_sextuple_extensions_of_infiniteOrder` |
| §2 Question (L187–190) | `answer_section2_question` |
| §3 Definition of regular quadruple / quintuple (L209–214) | `r4`, `r5`, `IsRegularQuadruple`, `IsRegularQuintuple`, `r4_comm_*`, `r5_comm_*` |
| §3 Proposition `prop:regularity` (L224–231) | `prop_regularity_a`, `prop_regularity_a_B`, `prop_regularity_b` |
| §4 Proof of Theorem 1 & classifications (L239–308) | `familyF1_isSpecialTriple`, `familyF2_isSpecialTriple`, `familyF3_isSpecialTriple`, `curveD_alpha_correspondence`, `classification_r5_special_triple`, `classification_r4_special_triple` |
| §5 Proposition `prop: phi` (L327–329) | `prop_phi_forward`, `prop_phi_forward_of_six_smul_ne_zero`, `prop_phi_converse`, `counterexample_prop_phi_six_smul` |
| §5 Remark 2 (L330–332) | `remark2_hyperelliptic_equation`, `remark2_pointP_induces_id` |
| §6 Proposition `prop:imrn` (L341–348) | `prop_imrn`, `one_sub_xCoord_pointW1`, `one_sub_xCoord_pointW2` |
| §6 Proposition on $W_1$ (L355–369) | `prop_sec6_W1_phiTriple`, `prop_sec6_W1_swapped`, `prop_sec6_W1_special_and_regular`, `counterexample_sec6_line334_ordering` |
| §6 Proposition on $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ transitions (L381–385) | `familyF1_W1_to_familyF2`, `familyF1_W2_to_familyF3`, `familyF2_W1_to_familyF1`, `familyF2_W2_to_familyF3`, `familyF3_W1_to_familyF1`, `familyF3_W2_to_familyF2` |
| §3 & §6 Numerical examples (L201–205, L388–399) | `example_triples_special_and_regular`, `example_section6_points_and_isomorphisms`, `counterexample_example_point_not_on_C` |

## Building

```bash
lake build
```

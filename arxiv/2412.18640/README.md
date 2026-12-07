# A Remark on the Number of Automorphisms of Finite Abelian Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marius Tărnăuceanu, *"A remark on the number of automorphisms of finite abelian groups"* (`arXiv:2412.18640v1`).

## Source & Attribution

- **Title**: *A remark on the number of automorphisms of finite abelian groups*
- **Author**: Marius Tărnăuceanu (Faculty of Mathematics, "Al. I. Cuza" University, Iași, Romania)
- **Copyright**: Copyright © 2024 Marius Tărnăuceanu, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: [https://arxiv.org/abs/2412.18640v1](https://arxiv.org/abs/2412.18640v1) (`arXiv:2412.18640v1`, `math.GR`, submitted December 23, 2024; manuscript dated November 1, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv-2412.18640/` and `Papers/arxiv-2412.18640.lean`) is an AI-generated Lean 4 formalization adapted from `arXiv:2412.18640v1`, translating the paper's definitions, lemmas, remarks, and main theorem into machine-verified Lean 4 definitions and proofs. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

For a finite group $G$, let
$$f(G) = \frac{|\mathrm{Aut}(G)|}{|G|} \in (0, \infty)$$
denote the ratio of the order of its automorphism group (`MulAut G`) to the order of $G$. Writing $Ab_0$ for the class of finite abelian groups and $Ab_0'$ for the class of finite abelian groups of odd order, the paper proves that the image $\mathrm{Im}(f) = \{f(G) \mid G \in Ab_0\}$ is dense in $[0, \infty)$, so every nonnegative real number is an accumulation point of $\mathrm{Im}(f)$.

Every definition, lemma, remark, and theorem of `arXiv:2412.18640v1` is formalized completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms:

1. **Finite subsequence sums of divergent null sequences** (`SubsumDensity.lean`): if $(x_n)_{n \ge 1}$ is a sequence of positive real numbers with $\lim_{n \to \infty} x_n = 0$ and $\sum_{n=1}^\infty x_n = \infty$, then the set of all finite subsequence sums of $(x_n)_{n \ge 1}$ has closure $[0, \infty)$ (`Real.closure_posSubsumSet_eq_Ici`, `Real.dense_posSubsumSet_Ici`).
2. **Automorphism-order ratio, coprime multiplicativity, and elementary abelian $2$-groups** (`AutOrderRatio.lean`): defines `Group.autOrderRatio`, `AddGroup.autOrderRatio`, `Group.autTotientRatio`, and the universe-polymorphic image sets `CommGroup.autOrderRatioSet` and `CommGroup.oddAutOrderRatioSet`; proves multiplicativity $f(G_1 \times G_2) = f(G_1) f(G_2)$ for groups of coprime orders (`Group.autOrderRatio_prod_of_coprime`) and pairwise-coprime finite products (`Group.autOrderRatio_pi_of_pairwise_coprime`), prime-order cyclic evaluations $f(C_p) = (p - 1) / p$, the explicit group isomorphism $\mathrm{Aut}(C_2^n) \simeq \mathrm{GL}_n(\mathbb{F}_2)$ (`Group.mulAutElemAbelianTwoEquivGL`), and the divergence $\lim_{n \to \infty} f(C_2^n) = \infty$ (`Group.tendsto_autOrderRatio_elemAbelianTwo_atTop`).
3. **Density on $[0, 1]$, odd-order restriction, and density on $[0, \infty)$** (`MainResults.lean`): proves the prime logarithmic comparison $\lim_{i \to \infty} \frac{\ln(p_i / (p_i - 1))}{1 / p_i} = 1$ and divergence of $\sum_{i \ge 1} \ln(p_i / (p_i - 1))$, deduces that $\mathrm{Im}(f) \cap [0, 1]$ and $\mathrm{Im}(f|_{Ab_0'}) \cap [0, 1]$ are both dense in $[0, 1]$ (`CommGroup.closure_autOrderRatioSet_inter_Icc`, `CommGroup.dense_autOrderRatioSet_inter_Icc`, `CommGroup.closure_oddAutOrderRatioSet_inter_Icc`, `CommGroup.dense_oddAutOrderRatioSet_inter_Icc`), and combines elementary abelian $2$-groups $C_2^n$ with odd-order finite abelian groups via coprime direct products to establish density of $\mathrm{Im}(f)$ in $[0, \infty)$ and the accumulation-point property at every $a \in [0, \infty)$ (`CommGroup.closure_autOrderRatioSet`, `CommGroup.dense_autOrderRatioSet_Ici`, `CommGroup.exists_autOrderRatio_mem_Ioo`, `CommGroup.accPt_autOrderRatioSet`).

The closing open problem in Section 1 asks whether every rational number in $[0, \infty) \cap \mathbb{Q}$ belongs to $\mathrm{Im}(f)$. At $a = 0$, positivity $f(G) > 0$ excludes $0$ from $\mathrm{Im}(f)$ while $0 \in \overline{\mathrm{Im}(f)}$ (`CommGroup.zero_mem_closure_diff_autOrderRatioSet`); for $a \in (0, \infty) \cap \mathbb{Q}$, the question remains open and is not assumed by any theorem in the paper.

## Section-to-Module Mapping

| Source location (`arXiv:2412.18640v1`) | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Abstract & Section 1 (pp. 1–2) | $f(G) = \lvert\mathrm{Aut}(G)\rvert / \lvert G\rvert$, $f'(G) = \lvert\mathrm{Aut}(G)\rvert / \varphi(\lvert G\rvert)$, image sets $\mathrm{Im}(f)$ and $\mathrm{Im}(f\rvert_{Ab_0'})$ | `Papers/arxiv-2412.18640/AutOrderRatio.lean` | `Group.autOrderRatio`, `AddGroup.autOrderRatio`, `Group.autTotientRatio`, `CommGroup.autOrderRatioSet`, `CommGroup.oddAutOrderRatioSet` |
| Section 1, Theorem 1.1 & accumulation points (p. 1, proved p. 3) | $\mathrm{Im}(f)$ is dense in $[0, \infty)$ and every $a \in [0, \infty)$ is an accumulation point of $\mathrm{Im}(f)$ | `Papers/arxiv-2412.18640/MainResults.lean` | `CommGroup.closure_autOrderRatioSet`, `CommGroup.dense_autOrderRatioSet_Ici`, `CommGroup.exists_autOrderRatio_mem_Ioo`, `CommGroup.accPt_autOrderRatioSet` |
| Section 1, Lemma 1.2 (p. 2) | Finite subsequence sums of a positive null sequence with divergent series are dense in $[0, \infty)$ | `Papers/arxiv-2412.18640/SubsumDensity.lean` | `Real.posSubsumSet`, `Real.closure_posSubsumSet_eq_Ici`, `Real.dense_posSubsumSet_Ici`, `Real.closure_subsumSet_eq_Ici` |
| Section 1, Multiplicativity (p. 2) | $f(G_1 \times G_2) = f(G_1) f(G_2)$ for coprime orders | `Papers/arxiv-2412.18640/AutOrderRatio.lean` | `Group.autOrderRatio_prod_of_coprime`, `Group.autOrderRatio_pi_of_pairwise_coprime` |
| Section 2, Lemma 2.1 & odd-order remark (pp. 2–3) | Prime Euler-factor subproducts; density of $\mathrm{Im}(f) \cap [0, 1]$ and $\mathrm{Im}(f\rvert_{Ab_0'}) \cap [0, 1]$ in $[0, 1]$ | `Papers/arxiv-2412.18640/MainResults.lean` | `Nat.primeLogRatioSeq`, `Nat.tendsto_primeLogRatioSeq_div_one_div_nth_prime`, `CommGroup.closure_autOrderRatioSet_inter_Icc`, `CommGroup.dense_autOrderRatioSet_inter_Icc`, `CommGroup.closure_oddAutOrderRatioSet_inter_Icc`, `CommGroup.dense_oddAutOrderRatioSet_inter_Icc` |
| Section 2, Proof of Theorem 1.1 (p. 3) | $\mathrm{Aut}(C_2^n) \cong \mathrm{GL}_n(2)$ of order $\prod_{k=0}^{n-1}(2^n - 2^k)$ and $\lim_{n \to \infty} f(C_2^n) = \infty$ | `Papers/arxiv-2412.18640/AutOrderRatio.lean` | `Group.mulAutElemAbelianTwoEquivGL`, `Group.card_mulAut_elemAbelianTwo`, `Group.autOrderRatio_elemAbelianTwo`, `Group.tendsto_autOrderRatio_elemAbelianTwo_atTop` |

Umbrella module: `Papers/arxiv-2412.18640.lean`. See `## Formalization Notes` for formalization notes (`None.`).

## Formalization Notes

None.

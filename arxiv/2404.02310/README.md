# Lean 4 Formalization of *Perspicacious $l_p$ norm parameters* (`arXiv:2404.02310v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, zero-`sorry` Lean 4 formalization of **arXiv:2404.02310v1**, *"Perspicacious $l_p$ norm parameters"*, by Christopher O'Neill, Vadim Ponomarenko, and Eric Ren.

## Source & Attribution

- **Source paper**: Christopher O'Neill, Vadim Ponomarenko, and Eric Ren, *"Perspicacious $l_p$ norm parameters"*, `arXiv:2404.02310v1` (2024), <https://arxiv.org/abs/2404.02310>.
- **Copyright**: Original paper copyright (c) 2024 Christopher O'Neill, Vadim Ponomarenko, and Eric Ren.
- **Source license**: Licensed under the **Creative Commons Attribution 4.0 International (CC BY 4.0)** license (<https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties of any kind (see Section 5 of the CC BY 4.0 legal code for the disclaimer of warranties and limitation of liability).
- **Adaptation & modifications**: This formalization (`Papers/arxiv_2404_02310/`) is an adapted work (AI-generated Lean 4 formalization) derived from `arXiv:2404.02310v1`, released under the **Apache License 2.0** (see [`LICENSE`](LICENSE) and [`formalization.yaml`](formalization.yaml)). Modifications: all mathematical definitions, propositions, lemmas, corollaries, examples, remarks, and proofs were translated and adapted into Lean 4 on top of `Mathlib`, `TauCeti`, and `PaperLib` canonical numerical-semigroup and $\ell_p$-space carriers; no endorsement by the original authors is implied.

## Overview

For a numerical semigroup $S = \langle a_1, a_2 \rangle \subseteq \mathbb{N}$ of embedding dimension $2$ ($1 < a_1 < a_2$, $\gcd(a_1, a_2) = 1$) and an $\ell_t$-norm parameter $t \in [1, \infty]$, each element $x \in S$ has factorization set $Z(x) = \{(m, n) \in \mathbb{N}^2 : m a_1 + n a_2 = x\}$, $t$-length set $\mathscr{L}_t(x) = \{\|(m, n)\|_t : (m, n) \in Z(x)\}$, and $t$-Delta set $\Delta_t(x)$ of consecutive differences in $\mathscr{L}_t(x)$, with $\Delta_t(S) = \bigcup_{x \in S} \Delta_t(x) \subseteq [0, a_2]$. A norm parameter $t \in (1, \infty)$ is called *dull* if $\Delta_t(S)$ is dense in $[0, a_2]$ and *perspicacious* ($t \in \mathcal{P}$) otherwise.

Through the homogeneous scaling profile $\mu(r, t) = \left\|\left(\frac{1 - r}{a_1}, \frac{r}{a_2}\right)\right\|_t$, the unique non-endpoint level-set crossing $r_0(t) = \min\{r \in [0, 1] : \mu_t(r) = \frac{1}{a_2}\}$, and the slope parameter $P(t) = \mu_t'(r_0(t))$, the paper proves:

1. **Main Theorem (Theorem 1)**: $\mathcal{P} \subseteq r_0^{-1}(\mathbb{Q})$ is countable, yet dense in some ray $(T, \infty)$ via the edge-case subset $\mathcal{T} = \{t \in (1, \infty) : |P(t)| > \frac{1}{a_2},\; r_0(t) \in \mathbb{Q}\} \subseteq \mathcal{P}$.
2. **Fermat's Last Theorem Corollary (Corollary 3)**: every rational $t \in (2, \infty) \cap \mathbb{Q}$ has irrational $r_0(t)$ and is therefore dull.
3. **Concrete Irrational Perspicacious Parameter (Example 1)**: for $S = \langle 2, 7 \rangle$, $t = \log_{7/9}(1/2) \notin \mathbb{Q}$ satisfies $r_0(t) = \frac{7}{9}$, $P(t) = -\frac{45}{196} < -\frac{1}{7}$, $t \in \mathcal{P}$, and explicit non-accumulation of gaps outside the discrete lattice $\Lambda$.

## Module Layout

| File | Lines | Contents |
| :--- | ---: | :--- |
| `Papers/arxiv_2404_02310/Defs.lean` | 352 | Canonical numerical-semigroup and `WithLp` $\ell_t$-length/Delta definitions, $\langle 6, 9, 20 \rangle$ intro examples, $\mu$, $\mu_{t_0}$, $r_0$, $P(t)$, `IsDull`, `IsPerspicacious`, $\mathcal{P}$, $\mathcal{T}$ |
| `Papers/arxiv_2404_02310/SemigroupBridge.lean` | 636 | Equivalence between intrinsic `AddSubmonoid.factorizations`, `AddSubmonoid.tupleFactorizations`, and `pairFactorizations`; $\mu_t$ scaling; $\Delta_t(\langle a_1, a_2 \rangle) \subseteq [0, a_2]$ |
| `Papers/arxiv_2404_02310/MuProps.lean` | 1,091 | **Lemma 1** and **Lemma 2** (`approx_compact_Ioo` and `approx_global_ge_two`) |
| `Papers/arxiv_2404_02310/R0Props.lean` | 373 | Global minimizer `rMin`, **Lemma 3**, closed-form identity for $P(t)$, and $|P(t)| > \frac{1}{a_2} \iff t > 2$ |
| `Papers/arxiv_2404_02310/Density.lean` | 892 | Inhomogeneous 1D Kronecker lemma, **Proposition 1**, and **Proposition 2** |
| `Papers/arxiv_2404_02310/SparseInterval.lean` | 1,333 | Quantitative straddling-gap lattice isolation and **Proposition 3** |
| `Papers/arxiv_2404_02310/EdgeCases.lean` | 733 | **Lemma 4**, **Lemma 5**, **Corollary 1**, **Lemma 6**, **Corollary 2**, and **Proposition 4** |
| `Papers/arxiv_2404_02310/MainTheorem.lean` | 166 | **Theorem 1** (both coordinate and intrinsic `embeddingDimension = 2` forms) and **Remark 1** ($t = 2$ and $\mathcal{T} = r_0^{-1}(\mathbb{Q}) \cap (2, \infty)$) |
| `Papers/arxiv_2404_02310/FermatCorollary.lean` | 404 | Morgan's rational-exponent FLT reduction via polynomial GCD on $\mathbb{Q}[X]$ and complex two-circle root-norm uniqueness; **Corollary 3** |
| `Papers/arxiv_2404_02310/Examples.lean` | 311 | **Example 1**: general $r_0(\log_{a_2/(a_1+a_2)}(1/2)) = \frac{a_2}{a_1+a_2}$, exact $P(t_0)$, and complete analysis of $S = \langle 2, 7 \rangle$ |
| `Papers/arxiv_2404_02310/Counterexamples.lean` | 383 | Standard-axiom counterexamples documenting the 3 local statement discrepancies in Lemmas 1, 2, and Proposition 4 |

## Theorem & Definition Correspondence

| Paper Item | TeX Location | Module | Lean 4 Declaration(s) |
| :--- | :--- | :--- | :--- |
| Section 1 intro examples on $\langle 6, 9, 20 \rangle$ | `paper.tex:L34-L42` | `Defs.lean` | `Papers.arxiv_2404_02310.mem_tupleFactorizations_sixty_example_left`, `Papers.arxiv_2404_02310.mem_tupleFactorizations_sixty_example_right`, `Papers.arxiv_2404_02310.tupleFactLpNorm` |
| Section 1 definitions ($\mathscr{L}_t$, $\Delta_t$, dull, perspicacious, $\mathcal{P}$) | `paper.tex:L34-L45` | `Defs.lean`, `SemigroupBridge.lean` | `Papers.arxiv_2404_02310.tLengthSet`, `Papers.arxiv_2404_02310.tDeltaSetAt`, `Papers.arxiv_2404_02310.tDeltaSet`, `Papers.arxiv_2404_02310.IsDull`, `Papers.arxiv_2404_02310.IsPerspicacious`, `Papers.arxiv_2404_02310.perspicaciousSet`, `Papers.arxiv_2404_02310.tDeltaSet_twoGenSemigroup_subset_Icc` |
| Definition ($\mu$ and $\mu_{t_0}$) | `paper.tex:L54-L60` | `Defs.lean`, `SemigroupBridge.lean` | `Papers.arxiv_2404_02310.mu`, `Papers.arxiv_2404_02310.muAt`, `Papers.arxiv_2404_02310.image_Icc_mul_muAt_eq` |
| Lemma 1 | `paper.tex:L63-L76` (`muprops`) | `MuProps.lean` | `Papers.arxiv_2404_02310.lemma_1_muprops`, `Papers.arxiv_2404_02310.muprops_endpoints`, `Papers.arxiv_2404_02310.contDiffOn_Ioo_muAt`, `Papers.arxiv_2404_02310.tendsto_deriv_muAt_nhdsGT_zero`, `Papers.arxiv_2404_02310.tendsto_deriv_muAt_nhdsLT_one`, `Papers.arxiv_2404_02310.strictMonoOn_deriv_muAt_Ioo`, `Papers.arxiv_2404_02310.continuousOn_mu_Icc_top` |
| Lemma 2 | `paper.tex:L103-L107` (`approx`) | `MuProps.lean` | `Papers.arxiv_2404_02310.approx_compact_Ioo`, `Papers.arxiv_2404_02310.approx_global_ge_two` |
| Definition ($r_0(t)$ and $P(t)$) | `paper.tex:L123-L125`, `L152-L154` | `Defs.lean`, `R0Props.lean` | `Papers.arxiv_2404_02310.r0`, `Papers.arxiv_2404_02310.r0Real`, `Papers.arxiv_2404_02310.slopeParam`, `Papers.arxiv_2404_02310.slopeParam_eq` |
| Lemma 3 | `paper.tex:L129-L138` (`r0`) | `R0Props.lean` | `Papers.arxiv_2404_02310.lemma_3_r0`, `Papers.arxiv_2404_02310.isLeast_r0`, `Papers.arxiv_2404_02310.r0Real_mem_Ioo` |
| Proposition 1 | `paper.tex:L174-L176` (`denselow`) | `Density.lean` | `Papers.arxiv_2404_02310.proposition_1_denselow` |
| Proposition 2 | `paper.tex:L211-L213` (`densehigh`) | `Density.lean` | `Papers.arxiv_2404_02310.proposition_2_densehigh` |
| Proposition 3 | `paper.tex:L235-L237` (`edgecase`) | `SparseInterval.lean` | `Papers.arxiv_2404_02310.proposition_3_edgecase`, `Papers.arxiv_2404_02310.disjoint_tDeltaSetAt_Ioo_of_quad_bound`, `Papers.arxiv_2404_02310.notMem_closure_tDeltaSet_of_notMem_gapLattice` |
| Lemma 4 | `paper.tex:L274-L276` (`decrease`) | `EdgeCases.lean` | `Papers.arxiv_2404_02310.lemma_4_decrease`, `Papers.arxiv_2404_02310.strictAntiOn_r0Real_Ici` |
| Lemma 5 | `paper.tex:L282-L287` (`IVT`) | `EdgeCases.lean` | `Papers.arxiv_2404_02310.lemma_5_IVT`, `Papers.arxiv_2404_02310.r0_one`, `Papers.arxiv_2404_02310.r0_top`, `Papers.arxiv_2404_02310.image_r0Real_Ioi` |
| Corollary 1 | `paper.tex:L301-L308` (`r0cor`) | `EdgeCases.lean` | `Papers.arxiv_2404_02310.corollary_1_r0cor`, `Papers.arxiv_2404_02310.countable_r0RatPreimage_and_edgeCaseSet`, `Papers.arxiv_2404_02310.continuousOn_r0_Icc`, `Papers.arxiv_2404_02310.dense_r0RatPreimage_ray` |
| Lemma 6 | `paper.tex:L386-L388` (`limlemma`) | `EdgeCases.lean` | `Papers.arxiv_2404_02310.lemma_6_limlemma` |
| Corollary 2 | `paper.tex:L402-L404` (`limcor`) | `EdgeCases.lean` | `Papers.arxiv_2404_02310.corollary_2_limcor` |
| Proposition 4 | `paper.tex:L412-L414` (`bigTprop`) | `EdgeCases.lean` | `Papers.arxiv_2404_02310.proposition_4_bigTprop` |
| Theorem 1 | `paper.tex:L428-L430` (`main`) | `MainTheorem.lean` | `Papers.arxiv_2404_02310.theorem_1_main`, `Papers.arxiv_2404_02310.theorem_1_main_embeddingDimension_two` |
| Corollary 3 | `paper.tex:L440-L442` (`FLT`) | `FermatCorollary.lean` | `Papers.arxiv_2404_02310.corollary_3_FLT`, `Papers.arxiv_2404_02310.corollary_3_FLT_of_flt`, `Papers.arxiv_2404_02310.isDull_three`, `Papers.arxiv_2404_02310.isDull_four` |
| Example 1 | `paper.tex:L450-L458` | `Examples.lean` | `Papers.arxiv_2404_02310.example_1_r0Real_logb_half`, `Papers.arxiv_2404_02310.example_1_slopeParam_logb_half`, `Papers.arxiv_2404_02310.example_1_two_seven_irrational`, `Papers.arxiv_2404_02310.example_1_two_seven` |
| Remark 1 | `paper.tex:L460-L470` | `MainTheorem.lean`, `R0Props.lean` | `Papers.arxiv_2404_02310.remark_1_r0Real_two`, `Papers.arxiv_2404_02310.remark_1_abs_slopeParam_two`, `Papers.arxiv_2404_02310.remark_1_two_notMem_edgeCaseSet`, `Papers.arxiv_2404_02310.remark_1_edgeCaseSet_eq`, `Papers.arxiv_2404_02310.one_div_lt_abs_slopeParam_iff_two_lt` |

## Formalization Notes

### Canonical Semigroup & Factorization Carriers

Factorizations and $\ell_t$-lengths are formalized on the canonical `TauCeti` / `PaperLib` numerical-semigroup carriers (`AddSubmonoid.IsNumericalSemigroup`, `AddSubmonoid.minimalGenerators`, `AddSubmonoid.embeddingDimension`, `AddSubmonoid.factorizations`, and `AddSubmonoid.tupleFactorizations` from `PaperLib.NumberTheory.NumericalSemigroup.Factorization`) combined with `Mathlib`'s `WithLp t` $\ell_p$ norms. `SemigroupBridge.lean` proves exact set-level agreement between the intrinsic minimal-generator length/Delta sets (`tLengthSet`, `tDeltaSetAt`, `tDeltaSet`), tuple-based length/Delta sets, and the 2-generator coordinate representation (`pairFactorizations`, `pairLpNorm`) whenever $1 < a_1 < a_2$ and $\gcd(a_1, a_2) = 1$.

### Lemma 1 Smoothness Domain (`paper.tex:L67-L70`)

Lemma 1(2) in `paper.tex:L67` writes that for all $t_0 \in [1, \infty]$, $\mu_{t_0}$ is smooth on $[0, 1]$, while lines 68–69 state one-sided limits $\lim_{r \to 0^+} \mu_{t_0}'(r) = -\frac{1}{a_1}$ and $\lim_{r \to 1^-} \mu_{t_0}'(r) = \frac{1}{a_2}$. At $t_0 = \infty$, $\mu_\infty(r) = \max\left(\frac{1 - r}{a_1}, \frac{r}{a_2}\right)$ has an interior corner at $r_c = \frac{a_2}{a_1 + a_2} \in (0, 1)$ (`Papers.arxiv_2404_02310.counterexample_muprops_top_not_differentiableAt`), and for $t_0 \in (1, 2)$, $\mu_{t_0}''(r)$ blows up at $r \in \{0, 1\}$ (`Papers.arxiv_2404_02310.counterexample_approx_three_halves_boundary`). Accordingly, `MuProps.lean` proves $C^\infty$ smoothness on $(0, 1)$ for all finite $t \in [1, \infty)$ (`contDiffOn_Ioo_muAt`), two-sided $C^1$ differentiability on $[0, 1]$ for all $t \in (1, \infty)$ (`hasDerivAt_muAt_of_mem_Icc`, `continuousOn_deriv_muAt_Icc`), and strict monotonicity of $\mu_t'$ on $[0, 1]$ (`strictMonoOn_deriv_muAt_Icc`).

### Lemma 2 Sign and Interior Compact Subintervals (`paper.tex:L103-L107`)

In Lemma 2 (`paper.tex:L104-L105`), the hypothesis specifies $(m, n) + (-\delta / a_1, \delta / a_2) \in Z(x)$ and line 112 of the proof evaluates $\|(m, n) + (-\delta / a_1, \delta / a_2)\|_t = x \mu_t((n a_2 + \delta) / x)$, whereas the displayed inequality prints $+\delta \mu_t'(n a_2 / x)$ paired with the sign-flipped perturbation $+(\delta / a_1, -\delta / a_2)$ in the second norm (`Papers.arxiv_2404_02310.counterexample_approx_sign_typo`). In addition, for $1 < t < 2$, $|\mu_t''(r)|$ is unbounded near $r \in \{0, 1\}$ (`Papers.arxiv_2404_02310.counterexample_approx_three_halves_boundary`), whereas all downstream applications for $1 < t < 2$ (Propositions 1 and 2) evaluate $n a_2 / x$ on compact subintervals $[u, v] \subset (0, 1)$, and Proposition 3 holds only when $|P(t)| > \frac{1}{a_2} \iff t > 2$. `MuProps.lean` therefore proves both `approx_compact_Ioo` (for all $t > 1$ on any $[u, v] \subset (0, 1)$) and `approx_global_ge_two` (globally on $[0, 1]$ for all $t \ge 2$).

### Proposition 4 Derivative Prime (`paper.tex:L412-L414`)

Line 413 of Proposition 4 prints $|\mu_t(r_0(t))| > \frac{1}{a_2}$ without the derivative prime; by definition of $r_0(t)$, $\mu_t(r_0(t)) = \frac{1}{a_2}$ identically for all $t \ge 1$ (`Papers.arxiv_2404_02310.counterexample_bigTprop_missing_deriv_prime`), while both the preceding sentence (`paper.tex:L384`) and proof (`paper.tex:L420-L421`) establish $|\mu_t'(r_0(t))| = |P(t)| > \frac{1}{a_2}$. `Papers.arxiv_2404_02310.proposition_4_bigTprop` formalizes the intended derivative inequality and density of $\mathcal{T}$ in $(T, \infty)$.

### Exact Rational Slope in Example 1 and Remark 1 (`paper.tex:L450-L470`)

Using the identity $u^t + v^t = \left(\frac{1}{a_2}\right)^t$ at $r_0(t)$, `R0Props.lean` proves the closed-form formula $P(t) = -\frac{1}{a_2}\frac{1 - r_0(t)^{t - 1}}{1 - r_0(t)}$ (`slopeParam_eq`), which immediately resolves the equivalence $|P(t)| > \frac{1}{a_2} \iff t > 2$ (`one_div_lt_abs_slopeParam_iff_two_lt`) and $\mathcal{T} = r_0^{-1}(\mathbb{Q}) \cap (2, \infty)$ (`remark_1_edgeCaseSet_eq`) noted in Remark 1 (`paper.tex:L465`). In Example 1 (`paper.tex:L455-L457`), this closed form shows that for $S = \langle 2, 7 \rangle$ and $t = \log_{7/9}(1/2)$, $P(t) = -\frac{45}{196}$ is an exact rational number, and with $|P(t)|$ in the straddling-gap lattice $\Lambda = \{\frac{\lambda_1 |P(t)|}{9} + \frac{\lambda_2}{7} : \lambda_1, \lambda_2 \in \mathbb{N}\} \subseteq \frac{1}{196}\mathbb{Z}$, the midpoint $d = \frac{805}{392}$ has exact distance $\frac{1}{392} = 4 \varepsilon$ ($\varepsilon = \frac{1}{1568}$) from $\Lambda$ (`example_1_two_seven`).

### Axioms & Megatheorem Usage

Every theorem, lemma, proposition, example, remark, and counterexample in this formalization — including the conditional Corollary 3 (`corollary_3_FLT_of_flt`) and unconditional exponent cases $t = 3, 4$ (`isDull_three`, `isDull_four`) — uses only the standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with the sole exception of the unconditional `corollary_3_FLT`, which invokes `PaperLib`'s `fermatLastTheorem` megatheorem corollary (see `status.axioms` in [`formalization.yaml`](formalization.yaml)).

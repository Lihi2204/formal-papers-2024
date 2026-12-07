# Formalization of `arXiv:2408.03686v1` — *On Collectively $\sigma$-Levi Sets of Operators*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Eduard Emelyanov, *On collectively $\sigma$-Levi sets of operators* (`arXiv:2408.03686v1`, 2024-08-07), exported via `Papers/arxiv_2408_03686.lean`. Every definition, lemma, proposition, theorem, corollary, example, and counterexample remark in Sections 1–3 of `arXiv:2408.03686v1` is formalized on genuine Banach-lattice and vector-lattice carriers in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry` declarations, and zero imported megatheorems or conditional conjecture hypotheses.

## Formalization Notes

- **Source paper**: Eduard Emelyanov, *On collectively $\sigma$-Levi sets of operators*, [`arXiv:2408.03686v1`](https://arxiv.org/abs/2408.03686v1) (`2024-08-07`, `main.tex`).

Two minor statement-versus-proof discrepancies in `arXiv:2408.03686v1` were identified during formalization. In both cases, the proof in the preprint makes clear the intended mathematical statement, which holds unconditionally once the hypotheses used in the proof are made explicit. Each item below records the exact location in `arXiv:2408.03686v1`, a brief mathematical explanation, compiling counterexamples on genuine Banach-lattice and vector-lattice carriers (`Papers/arxiv_2408_03686/Errata.lean`), and the sharp amended theorems proved in the formalization.

---

### Item 1: Continuity and Archimedean Codomain Hypotheses in Lemma 1 `ii)`

1. **Source location (`arXiv:2408.03686v1`)**: Section 1, Lemma 1 `ii)` (`\label{prop2}`, `main.tex`, lines 146, 152, and 164–188).
   - Lines 67–69 denote by $\mathrm{L}(E, F)$ and $\mathrm{L}_{\mathrm{FR}}(E, F)$ the spaces of linear and finite-rank operators from $E$ to $F$.
   - Line 146 assumes that $E$ is a normed lattice and $F$ is an arbitrary real vector lattice, and line 152 states $\mathrm{L}_{\mathrm{FR}}(E, F) \subseteq \mathrm{L}^\sigma_{\mathrm{Levi}}(E, F)$.
   - In the proof (lines 165–186), an operator $T \in \mathrm{L}_{\mathrm{FR}}(E, F)$ is written as $T = \sum_{k=1}^n f_k \otimes y_k$ with $f_1, \dots, f_n \in E'$ (the norm-continuous dual of $E$), decomposed via $f_k^+, f_k^- \in E'$, and passed to the order limit using $f_k^\pm(x_m) \to a_k, b_k \implies (f_k^\pm(x_m) y_k)_m \xrightarrow{\mathrm{o}} a_k y_k, b_k y_k$ in $F$.

2. **Mathematical explanation**:
   Two assumptions used in the proof are omitted from the statement of Lemma 1 `ii)`:
   - **Norm continuity of the coordinate functionals ($f_k \in E'$)**: On any infinite-dimensional Banach lattice $E$ (such as $c_0 = C_0(\mathbb{N}, \mathbb{R})$), extending the coordinate functional $e_k \mapsto 1$ on $\mathrm{span}\{e_k : k \in \mathbb{N}\}$ along a Hamel basis produces a discontinuous algebraic rank-one linear operator $T : c_0 \to \mathbb{R}$. Along the increasing sequence $x_n = \sum_{k=0}^{n-1} e_k \in (B_{c_0})_+$, one has $T(x_n) = n$, which is unbounded in $\mathbb{R}$ and therefore not order-Cauchy.
   - **Archimedean property of the codomain vector lattice $F$**: Even when $E = \mathbb{R}$ (so every linear functional on $E$ is continuous) and $T = \mathrm{id}_{\mathbb{R}} \otimes y_0$ has rank one, scalar convergence $r_m \to a$ in $\mathbb{R}$ implies $r_m y_0 \xrightarrow{\mathrm{o}} a y_0$ in $F$ only when $F$ is Archimedean. For $F = \mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$ (a non-Archimedean real vector lattice) and $T(r) = (r, 0)$, the increasing sequence $x_n = 1 - \frac{1}{n+1} \in (B_{\mathbb{R}})_+$ has $|T(x_{2n+1}) - T(x_n)| = \bigl(\frac{1}{n+1} - \frac{1}{2n+2}, 0\bigr) \ge (0, 1) > (0, 0)$ for every $n \in \mathbb{N}$, so $(T(x_n))_n$ is not order-Cauchy in $F$. Note that whenever $F$ is a normed lattice (as in Examples 2 and 3 of the paper), $F$ is automatically Archimedean (`Papers.arxiv_2408_03686.isArchimedeanLatticeGroup_of_hasSolidNorm`).

3. **Compiling Lean counterexamples** (`Papers/arxiv_2408_03686/Errata.lean`):
   - Discontinuous rank-one functional on $c_0 \to \mathbb{R}$:
     - `Papers.arxiv_2408_03686.discontinuousRankOneC0 : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ`
     - `Papers.arxiv_2408_03686.isFiniteRank_discontinuousRankOneC0`
     - `Papers.arxiv_2408_03686.not_isQuasiSigmaLeviLM_discontinuousRankOneC0`
     - `Papers.arxiv_2408_03686.not_isSigmaLeviLM_discontinuousRankOneC0`
   - Continuous rank-one operator $\mathbb{R} \to \mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$:
     - `Papers.arxiv_2408_03686.lexRankOneLM : ℝ →ₗ[ℝ] ℝ ×ₗ ℝ`
     - `Papers.arxiv_2408_03686.isFiniteRank_lexRankOneLM`
     - `Papers.arxiv_2408_03686.not_isQuasiSigmaLeviLM_lexRankOneLM`
     - `Papers.arxiv_2408_03686.not_isSigmaLeviLM_lexRankOneLM`

4. **Sharp amended theorems** (`Papers/arxiv_2408_03686/SigmaLeviOperators.lean`):
   - `Papers.arxiv_2408_03686.isSigmaLeviLM_of_fin_dual_sum`: for any normed lattice $E$ and any Archimedean real vector lattice $F$, every operator $T : E \to_{\mathrm{l}} F$ representable as $\sum_{k=1}^n f_k \otimes y_k$ with $f_k \in E'$ and $y_k \in F$ belongs to $\mathrm{L}^\sigma_{\mathrm{Levi}}(E, F)$.
   - `Papers.arxiv_2408_03686.isSigmaLevi_of_isFiniteRank`: for any normed lattices $E$ and $F$, every continuous finite-rank operator $T : E \to_L F$ belongs to $\mathrm{L}^\sigma_{\mathrm{Levi}}(E, F)$.

---

### Item 2: Fixed vs. Varying $\ell^1$-Weights in the Multi-Family Statement of Theorem 1

1. **Source location (`arXiv:2408.03686v1`)**: Section 2, Theorem 1 (`\label{elem BL prop}`, `main.tex`, lines 335–381).
   - Lines 336–345 assume that $E$ is a Banach lattice, $(p_{i, n})_n$ are sequences in $B_E$ with $p_{i, n} \downarrow 0$ for each $i \in \mathbb{N}$, and $\mathcal{A}_i \subseteq E^{\mathbb{N}}$ are nonempty subsets satisfying $|a_{i, n}| \le p_{i, n}$ for all $i, n$ and $(a_{i, n})_n \in \mathcal{A}_i$, and write
     $$\sum_{i=1}^\infty \alpha_i \mathcal{A}_i = \left\{\left(\sum_{i=1}^\infty \alpha_i a_{i, n}\right)_n : (a_{i, n})_n \in \mathcal{A}_i \text{ and } \sum_{i=1}^\infty |\alpha_i| \le 1\right\}$$
     as a collectively order-null set.
   - Lines 346–353 then state the single-family consequence: for every $M > 0$ and every collectively order-null $\mathcal{A} \subseteq E^{\mathbb{N}}$, the set $\bigl\{\bigl(\sum_{i=1}^\infty \alpha_i a_{i, n}\bigr)_n : (a_{i, n})_n \in \mathcal{A} \text{ and } \sum_{i=1}^\infty |\alpha_i| \le M\bigr\}$ is collectively order-null.

2. **Mathematical explanation**:
   In the notation $\sum_{i=1}^\infty \alpha_i \mathcal{A}_i$ on line 342 and in the proof on lines 357–377, the summable scalar sequence $(\alpha_i)_{i=1}^\infty$ is fixed, and the regulating sequence $p_n := \sum_{i=1}^\infty |\alpha_i| p_{i, n} \downarrow 0$ constructed on line 365 depends on $(\alpha_i)$. On the right-hand side of lines 343–345, however, $(\alpha_i)$ is written inside the set comprehension as varying over all sequences with $\sum_{i=1}^\infty |\alpha_i| \le 1$.

   When the regulators $(p_{i, n})_n$ depend on $i$ without a common upper regulator, allowing $(\alpha_i)$ to vary over $\sum_{i=1}^\infty |\alpha_i| \le 1$ need not produce a collectively order-null set: on the Banach lattice $E = \mathbb{R}$, set $p_{i, n} = 1$ for $n \le i$ and $p_{i, n} = 0$ for $n > i$, and let $\mathcal{A}_i = \{(p_{i, n})_n\}$. Then $\|p_{i, n}\| \le 1$ and $p_{i, n} \downarrow 0$ for every $i$, yet choosing the $k$-th standard unit sequence $\alpha^{(k)}_i = \delta_{i, k}$ (which satisfies $\sum_{i=1}^\infty |\alpha^{(k)}_i| = 1$) places $(p_{k, n})_n$ inside the comprehension for every $k$. Any uniform regulator $q_n \downarrow 0$ would have to satisfy $q_k \ge p_{k, k} = 1$ for all $k$, which is impossible.

   By contrast, the single-family second part of Theorem 1 (lines 346–353, which is the form applied in Theorem 2 `\label{prop2iii-CLS}`) has a single regulator $p_n \downarrow 0$ for $\mathcal{A}$, so $M p_n \downarrow 0$ regulates all choices of $(\alpha_i)$ with $\sum_{i=1}^\infty |\alpha_i| \le M$ simultaneously and holds unconditionally.

3. **Compiling Lean counterexamples** (`Papers/arxiv_2408_03686/Errata.lean`):
   - `Papers.arxiv_2408_03686.varyingWeightRegulator`, `Papers.arxiv_2408_03686.norm_varyingWeightRegulator_le_one`, `Papers.arxiv_2408_03686.tendstoDown_varyingWeightRegulator`
   - `Papers.arxiv_2408_03686.varyingWeightSingletonFamily`, `Papers.arxiv_2408_03686.varyingWeightSingletonFamily_nonempty_and_bounded`
   - `Papers.arxiv_2408_03686.varyingWeightSeriesSet`
   - `Papers.arxiv_2408_03686.not_collOrderNull_varyingWeightSeriesSet : ¬ CollOrderNull varyingWeightSeriesSet`
   - `Papers.arxiv_2408_03686.not_collOrderConvergent_varyingWeightSeriesSet : ¬ CollOrderConvergent varyingWeightSeriesSet`

4. **Sharp repaired and unconditional theorems** (`Papers/arxiv_2408_03686/BanachLatticeSeries.lean`):
   - Fixed-weight multi-family series (`lines 357–377`): `Papers.arxiv_2408_03686.tendstoDown_tsum_abs_smul` and `Papers.arxiv_2408_03686.collOrderNull_tsum_fixed_weights`.
   - Varying-weight multi-family series under a common regulator $p_n \downarrow 0$: `Papers.arxiv_2408_03686.collOrderNull_tsum_of_uniform`.
   - Unconditional single-family varying-weight series (`lines 346–353`): `Papers.arxiv_2408_03686.collOrderNull_tsum_of_collOrderNull`.

## Source & Attribution

- **Title**: *On collectively $\sigma$-Levi sets of operators*
- **Author(s)**: Eduard Emelyanov
- **Source**: [https://arxiv.org/abs/2408.03686](https://arxiv.org/abs/2408.03686) (formalized version: [`arXiv:2408.03686v1`](https://arxiv.org/abs/2408.03686v1), 2024-08-07)
- **Copyright**: Copyright © 2024 Eduard Emelyanov (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2408_03686.lean` and `Papers/arxiv_2408_03686/*.lean`) and accompanying `README.md` is an AI-generated formalization adapted from the source preprint: mathematical definitions, examples, lemmas, propositions, corollaries, and theorems were translated and formalized in Lean 4 (with statement-versus-proof notes recorded in `## Formalization Notes`). No endorsement by, or affiliation with, the original author or copyright holders is implied.

## Mathematical Scope and Highlights

1. **Sequential and collective order convergence on vector and Banach lattices**:
   - Reusable Dedekind $\sigma$-completeness (`Order.IsDedekindSigmaComplete`), sequential order convergence (`VectorLattice.SeqOrderConverges`), sequential order-Cauchy sequences (`VectorLattice.IsSeqOrderCauchy`), and sequential order completeness (`VectorLattice.IsSeqOrderComplete`) are developed in `PaperLib/Order/CompleteLattice/DedekindSigmaComplete.lean`.
   - Section 2 (`OrderConvergence.lean`, `BanachLatticeSeries.lean`) formalizes collective order convergence (`Papers.arxiv_2408_03686.CollOrderConverges`), collective order-null sets (`Papers.arxiv_2408_03686.CollOrderNull`), Proposition 1 `i)`–`vii)`, the solid-hull, scalar-orbit, and Kronecker-delta remarks, Theorem 1 on $\ell^1$-weighted series in Banach lattices, collective order-Cauchy sets (`Papers.arxiv_2408_03686.IsCollOrderCauchy`), sequential collective order completeness (`Papers.arxiv_2408_03686.IsSeqCollOrderComplete`), and the four-way equivalence of Proposition 2 (`Papers.arxiv_2408_03686.isSeqOrderComplete_tfae`).
2. **$\sigma$-Levi, quasi-$\mathrm{c}$-$\sigma$-Levi, and quasi-$\sigma$-Levi operators and sets**:
   - Section 1 (`SigmaLeviOperators.lean`, `ContinuousAndSequenceExamples.lean`, `OperatorCounterexamples.lean`) formalizes Definition 1, the normed-lattice order bridges (reusing the Riesz–Kantorovich dual-lattice decomposition `OrderedDual` / `StrongDual.posPart` from `PaperLib/Analysis/Normed/BanachLattice/OrderedDual.lean`), Lemma 1 `i)`–`iii)`, Example 1 on $C([0, 1], \mathbb{R}) \oplus L^1([0, 1])$ and $c = \mathrm{ConvergentSeq}\ \mathbb{R}$, Example 2 on compact diagonal operators $c \to c_0$ (including non-closedness of $\mathrm{L}^\sigma_{\mathrm{Levi}}(c, c_0)$ and the counterexample to `[AlEG2022, Proposition 3.5]`), and the Hahn–Banach / Banach-limit construction on $\ell^\infty(\mathbb{N})$ witnessing that $\mathrm{L}^\sigma_{\mathrm{Levi}}(\ell^\infty)$ is not a vector space.
   - Section 3 (`CollectiveSigmaLevi.lean`, `ContinuousAndSequenceExamples.lean`, `OperatorCounterexamples.lean`) formalizes Definition 4, singleton equivalences, Proposition 3 `i)`–`ii)`, the collectively compact coordinate-functional counterexample on $c_0$, Theorem 2 and Corollary 1 on operator-norm $\ell^1$-series closure, Example 3 on failure of domination for $\sigma$-Levi operators on $c$, and Definition 5 and Theorem 3 on collective domination in $\mathrm{L}_+(E, F)$.
3. **Formalization notes (`## Formalization Notes`)**:
   - Two minor statement-versus-proof discrepancies in `arXiv:2408.03686v1` (continuity and Archimedean hypotheses in Lemma 1 `ii)` and fixed vs. varying weights in the multi-family part of Theorem 1) are documented in `## Formalization Notes` alongside compiling counterexamples in `Papers/arxiv_2408_03686/Errata.lean` and sharp amended theorems.

## Section-to-Module Mapping

| Module | Paper Section(s) & Formalized Results |
|:--- |:--- |
| `PaperLib/Order/CompleteLattice/DedekindSigmaComplete.lean` | Section 1 (`lines 71–81`) & Section 3 (`lines 577–579`): `Order.IsDedekindSigmaComplete`, `VectorLattice.SeqOrderConverges`, `VectorLattice.IsSeqOrderCauchy`, `VectorLattice.IsSeqOrderComplete`, and Dedekind $\sigma$-complete sequential completeness |
| `Papers/arxiv_2408_03686/BanachLattices.lean` | Foundational Banach-lattice instances and sequence/function carriers in `namespace Papers.arxiv_2408_03686`: `posUnitBall`, scoped instances on `ContinuousMap`, `Prod`, `lp`, and `SequenceSpace.ConvergentSeq ℝ`, `c0PrefixSum`, `cOddCumSum`, `cEvenPrefixSum`, and `ContinuousPlusL1` |
| `Papers/arxiv_2408_03686/OrderConvergence.lean` | Section 2: Definition 2, Proposition 1 (`\label{elem prop}` `i)`–`vii)`), solid-hull / scalar-orbit / Kronecker-delta remarks (`lines 317–329`), Definition 3, and Proposition 2 |
| `Papers/arxiv_2408_03686/BanachLatticeSeries.lean` | Section 2: Theorem 1 (`\label{elem BL prop}`, `lines 335–381`) — fixed-weight, uniform-regulator, and single-family $\ell^1$-series of collectively order-null sets in Banach lattices |
| `Papers/arxiv_2408_03686/SigmaLeviOperators.lean` | Section 1: normed-lattice convergence bridges (using `OrderedDual` / `StrongDual.posPart`), Definition 1, hierarchy inclusions (`lines 110–111`), and Lemma 1 (`\label{prop2}` `i)`–`iii)`) |
| `Papers/arxiv_2408_03686/CollectiveSigmaLevi.lean` | Section 3: Definition 4, singleton equivalences (`lines 470–476`), Proposition 3 (`\label{prop2-CLS}` `i)`–`ii)`), Theorem 2, Corollary 1, Definition 5, and Theorem 3 |
| `Papers/arxiv_2408_03686/ContinuousAndSequenceExamples.lean` | Section 1 & Section 3: Example 1 (`\label{quasi KB yet not KB}` on $C[0, 1] \oplus L^1[0, 1]$ and $c$), Example 2 (`\label{Example1 c_0}` on $c \to c_0$, `[AlEG2022, Prop. 3.5]`, and non-closedness of $\mathrm{L}^\sigma_{\mathrm{Levi}}(c, c_0)$), and Example 3 (`\label{domination for sigma Levi fails}` on $c$) |
| `Papers/arxiv_2408_03686/OperatorCounterexamples.lean` | Section 1 (`lines 246–247`, `[E2024, Example 8]` on $\ell^\infty(\mathbb{N})$) & Section 3 (`lines 521–531` collectively compact coordinate functionals on $c_0$, plus infinite-dimensional intended-domain witnesses) |
| `Papers/arxiv_2408_03686/Errata.lean` | Compiling counterexamples for the two statement-versus-proof discrepancies recorded in `## Formalization Notes` (`discontinuousRankOneC0`, `lexRankOneLM`, and `varyingWeightSeriesSet`) |

## Verification

```bash
lake build --no-ansi -q PaperLib.Order.CompleteLattice.DedekindSigmaComplete 'Papers.arxiv_2408_03686'
lake exe runLinter --no-build PaperLib.Order.CompleteLattice.DedekindSigmaComplete 'Papers.arxiv_2408_03686'
lake exe module-system PaperLib.Order.CompleteLattice.DedekindSigmaComplete 'Papers.arxiv_2408_03686'
lake exe axioms --module PaperLib.Order.CompleteLattice.DedekindSigmaComplete
lake exe axioms --module 'Papers.arxiv_2408_03686'
```

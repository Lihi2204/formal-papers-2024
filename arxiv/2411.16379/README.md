# Formalization of `arXiv:2411.16379`

Lean 4 formalization of Chris Parker and Martin van Beek, *"Lifting polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to $\mathbb{Z}/p^s\mathbb{Z}$"* (`arXiv:2411.16379v2`, `LiftingRepresentations.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`); note that four literal claims in the preprint (Proposition 4.5, Proposition 4.6 on $\Lambda(p^r)$, Theorem 1.1, and Corollary 1.2) are false under their standing hypotheses and are unconditionally refuted below and in [Formalization Notes](#formalization-notes) alongside their sharp repaired classifications.

All sound definitions, lifting machinery (Theorem 2.4, Corollary 2.5, Corollary 2.6), submodule/quotient decompositions, algebraic non-lifting obstructions, and explicit $\mathbb{Z}_p$-lattice constructions in the paper are formalized unconditionally inside `namespace Papers.arxiv_2411_16379`. Each of the four refuted literal claims is disproved by a `0-sorry` theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and accompanied by its sharp repaired classification; see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Lifting polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to $\mathbb{Z}/p^s\mathbb{Z}$*
- **Author(s)**: Chris Parker, Martin van Beek
- **Copyright**: Copyright © 2025 Chris Parker, Martin van Beek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16379v2 (`arXiv:2411.16379v2`); arXiv math.RT (2025), 2025-11-21
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the formalization refutes the literal statements of the following four compiled claims in `LiftingRepresentations.tex` (`arXiv:2411.16379v2`) and establishes their corrected versions (see [Formalization Notes](#formalization-notes) for mathematical details and repaired statements):

1. **Proposition 4.5** (`LiftingRepresentations.tex:494`, `arXiv:2411.16379v2`): Literally asserts that $V_p(p^r)$ lifts to $\mathbb{Z}/p^2\mathbb{Z}$ if and only if $p^r = 2$. Disproved by `Papers.arxiv_2411_16379.prop_noplift_literal_false` (witnessed at $p = 3, r = 1$ via `liftsModPow_polyRepFp_prime`; the representation $V_2(4)$ at $(p, r) = (2, 2)$ also lifts via `liftsModPow_polyRepFp_two_two_two`). The sharp classification $r = 1 \lor (p, r) = (2, 2)$ is proved in `Papers.arxiv_2411_16379.polyRepFp_prime_deg_lifting_iff`.
   Downstream results not formalized (depend on refuted Proposition 4.5): the unamended negative exclusion of $V_p(p)$ (odd $p$) and $V_2(4)$ in Proposition 4.6, Theorem 1.1, and Corollary 1.2. Replaced by `lambdaRepFp_lifting_iff`, `mainTheorem_poly_lifting_iff`, `mainTheorem_corrected`, and `h2_dualTensor_polyRepFp_ne_zero` / `h2_dualTensor_lambdaRepFp_ne_zero`.
2. **Proposition 4.6** ($\Lambda(p^r)$ lifting proposition, `LiftingRepresentations.tex:559`, `arXiv:2411.16379v2`): Literally asserts that $\Lambda(p^r)$ lifts to $\mathbb{Z}/p^2\mathbb{Z}$ if and only if $p^r = 2$. Disproved by `Papers.arxiv_2411_16379.prop_lambda_literal_false` (at $p = 3, r = 1$ via `liftsModPow_lambdaRepFp_prime`; also fails at $(p, r) = (2, 2)$ via `liftsModPow_lambdaRepFp_two_two`). The sharp classification $r = 1 \lor (p, r) = (2, 2)$ is proved in `Papers.arxiv_2411_16379.lambdaRepFp_lifting_iff`.
   Downstream results not formalized (depend on refuted Proposition 4.6): the unamended $\Lambda(p^r)$ exclusion in Theorem 1.1 and Corollary 1.2. Replaced by `mainTheorem_corrected` and `h2_dualTensor_lambdaRepFp_ne_zero`.
3. **Theorem 1.1** (`LiftingRepresentations.tex:207`, `arXiv:2411.16379v2`): Literally asserts that for $1 \le i \le p$, $V_i(p^r)$ or $\Lambda(p^r)$ lifts to $\mathbb{Z}/p^2\mathbb{Z}$ if and only if $r = 1$ and either $p = 2$ with $V \in \{V_1(2), V_2(2)\}$ or $p$ is odd with $V \in \{V_{p-2}(p), V_{p-1}(p)\}$. Disproved by `Papers.arxiv_2411_16379.theorem_mt_literal_false` (witnessed by $V_3(3)$ at $p = 3, r = 1, i = 3$). The complete corrected classification (incorporating $V_p(p)$ and $\Lambda(p)$ for all odd $p$, and $V_2(4)$ and $\Lambda(4)$) is proved in `Papers.arxiv_2411_16379.mainTheorem_poly_lifting_iff` and `Papers.arxiv_2411_16379.mainTheorem_corrected`.
   Downstream results not formalized (depend on refuted Theorem 1.1): the literal universal non-vanishing assertion of Corollary 1.2.
4. **Corollary 1.2** (`LiftingRepresentations.tex:222`, `arXiv:2411.16379v2`): Literally asserts that $H^2(G, V \otimes_{\mathbb{F}_p} V^*) \ne 0$ and $\mathrm{Ext}^2_{\mathbb{F}_p G}(V, V) \ne 0$ unless $V \in \{V_{p-2}(p), V_{p-1}(p), V_2(2)\}$. Disproved by `Papers.arxiv_2411_16379.corollary_mt_literal_false` (witnessed by $V_5(5)$ at $p = 5, r = 1, i = 5$, where `groupCohomology_dualTensor_polyRep_five_eq_zero` and `ext2_polyRep_five_eq_zero` prove $H^2(\mathrm{SL}_2(5), V_5(5) \otimes V_5(5)^*) = 0$ and $\mathrm{Ext}^2_{\mathbb{F}_5 \mathrm{SL}_2(5)}(V_5(5), V_5(5)) = 0$). The sound non-vanishing half for all non-lifting $V_i(p^r)$ and $\Lambda(p^r)$ is proved in `Papers.arxiv_2411_16379.h2_dualTensor_polyRepFp_ne_zero` and `Papers.arxiv_2411_16379.h2_dualTensor_lambdaRepFp_ne_zero`.
   Downstream results not formalized (depend on refuted Corollary 1.2): None.

## Module Map

- `Papers/arxiv_2411_16379.lean`: Root re-export module importing all 19 paper leaves.
- `Papers/arxiv_2411_16379/Defs.lean`: Core definitions (`SL2`, `IsoRep`, `QuotientModP`, `LiftsMatrixModPow`, `LiftsSubgroupModPow`, `LiftsModPow`, `LiftsToPadicInt`, `LiftsToPadic`, `PolySpace`, `polyRep`, `polyRepFp`, `lambdaRep`, `lambdaRepFp`, `pascalMatrix`).
- `Papers/arxiv_2411_16379/GreenLiftingAux.lean`: $\mathrm{Ext}^2_{\mathbb{F}_p G}(V, V) \leftrightarrow H^2(G, \mathrm{End}(V)) \leftrightarrow H^2(G, V \otimes V^*)$ bridges, projective vanishing, and inductive $\mathrm{GL}_d(\mathbb{Z}/p^s\mathbb{Z}) \to \mathrm{GL}_d(\mathbb{Z}/p^{s+1}\mathbb{Z})$ lifting step.
- `Papers/arxiv_2411_16379/GreenLifting.lean`: Green's lifting theorem (Theorem 2.4) and lifting of finitely generated projective modules (Corollary 2.5).
- `Papers/arxiv_2411_16379/GreenLiftingCorAux.lean` & `GreenLiftingCor.lean`: Green correspondence lifting criterion for TI Sylow $p$-subgroups (Corollary 2.6) and Sylow-projective lifting helper.
- `Papers/arxiv_2411_16379/Pascal.lean`: $pW \cong W/pW$ (Lemma 2.3), Pascal matrix power identities (Lemma 2.7) with sharp repair to part (2), and mod-$p^2$ block-matrix identities.
- `Papers/arxiv_2411_16379/PolynomialModule.lean` & `PolynomialSteinberg.lean`: Monomial and $\mathbb{F}_p$-bases of $V_n(p^r)$, Borel generators $\alpha, \gamma$, faithfulness/center kernel, and projectivity of the Steinberg module $V_{p-1}(p)$.
- `Papers/arxiv_2411_16379/PolynomialStructure.lean`: Self-duality of $V_n(p^r)$ ($0 \le n < p$), trace-dual isomorphism, $\Lambda(2) \cong V_2(2) \cong V_1(2) \oplus V_0(2)$, and $U = \langle x^p, y^p \rangle \le V_p(p^r)$.
- `Papers/arxiv_2411_16379/BlockAnalysisBase.lean` & `BlockAnalysis.lean`: Mod-$p^2$ reduction, Frobenius mode-$0$ projection $\pi_0$, Borel lift extraction (`BorelLiftData`), and master block/commutator equations `(4.1.2)` and `(4.1.3)`.
- `Papers/arxiv_2411_16379/SL2Sylow.lean`: TI Sylow $p$-subgroup $S \le B = N_{\mathrm{SL}_2(p^r)}(S)$, Teichmüller unit lifts, and direct-product lattice lifting.
- `Papers/arxiv_2411_16379/CharTwoAndGeneric.lean`: Lifting characterization of $V_1(2^r)$ (Theorem 4.1) and generic non-lifting for $1 \le n \le p - 3$ (Proposition 4.2).
- `Papers/arxiv_2411_16379/OddPrimeSubTwoLift.lean` & `HarderAndSteinberg.lean`: Explicit Borel $\mathbb{Z}_p$-lattice lift for $V_{p-2}(p)$, and full lifting classifications for $V_{p-2}(p^r)$ (Proposition 4.3) and $V_{p-1}(p^r)$ (Proposition 4.4).
- `Papers/arxiv_2411_16379/PrimeDegLifting.lean` & `PrimeDegNonLift.lean`: Positive $\mathbb{Z}_p$-lifts of $V_p(p)$ (for every prime $p$) and $V_2(4)$ (via Eisenstein $2$-adic integers $\mathbb{Z}_2[\omega]$), non-lifting of $V_p(p^r)$ for $r \ge 2, (p, r) \ne (2, 2)$, and complete classification `polyRepFp_prime_deg_lifting_iff`.
- `Papers/arxiv_2411_16379/LambdaLifting.lean`: Duality invariance of lifting, submodule/quotient structure of $\Lambda(p^r)$, complete classification `lambdaRepFp_lifting_iff`, and refutations `prop_noplift_literal_false` and `prop_lambda_literal_false`.
- `Papers/arxiv_2411_16379/MainTheorem.lean`: Corrected Theorem 1.1 (`mainTheorem_poly_lifting_iff`, `mainTheorem_corrected`), refutations `theorem_mt_literal_false` and `corollary_mt_literal_false` (via $H^2(\mathrm{SL}_2(5), \mathrm{End}(V_5(5))) = 0$), homological non-vanishing for non-lifting modules, and joint non-vacuity witness `standing_hypotheses_nonvacuous`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2411_16379
lake exe axioms --module Papers.arxiv_2411_16379
```

## Formalization Notes

Statement discrepancies identified in Chris Parker and Martin van Beek, *"Lifting polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to $\mathbb{Z}/p^s\mathbb{Z}$"* (`arXiv:2411.16379v2`, `LiftingRepresentations.tex`), together with standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`) refutations, sharp repairs, and joint non-vacuity checks in `Papers.arxiv_2411_16379`.

### Refuted Claims and Repaired Classifications

1. **Proposition 4.5 (`LiftingRepresentations.tex:494–555`, `arXiv:2411.16379v2`)**
   - *Statement discrepancy*: The literal statement asserts that for any prime $p$ and $r \ge 1$, $V_p(p^r)$ lifts to $\mathbb{Z}/p^2\mathbb{Z}$ if and only if $p^r = 2$. In fact, $V_p(p)$ lifts to $\mathbb{Z}_p$, $\mathbb{Q}_p$, and $\mathbb{Z}/p^s\mathbb{Z}$ ($s \ge 1$) for **every** prime $p$ (including all odd primes), because over the Borel subgroup $B \le \mathrm{SL}_2(p)$ it splits as $(\det_{1,1} \otimes V_{p-1}(p)|_B) \oplus L_1$ (`polyRepFp_prime_res_borel_iso`); moreover, $V_2(4)$ at $(p, r) = (2, 2)$ lifts via an explicit rank-$3$ lattice over $\mathbb{Z}_2[\omega]$ ($\omega^2 + \omega + 1 = 0$) invariant under $B(\mathbb{F}_4)$ and extended to $\mathrm{SL}_2(4)$ by Green correspondence (Corollary 2.6).
   - *Refutation and sharp repair*: Literal claim disproved by `Papers.arxiv_2411_16379.prop_noplift_literal_false` (witnessed at $p = 3, r = 1$). Explicit positive lifts proved in `liftsToPadicInt_polyRepFp_prime` and `liftsToPadicInt_polyRepFp_two_two_two` (`PrimeDegLifting.lean`); non-lifting for all remaining $r \ge 2$ proved in `not_liftsModPow_two_polyRepFp_prime_deg` (`PrimeDegNonLift.lean`); exact equivalence $r = 1 \lor (p, r) = (2, 2)$ proved in `polyRepFp_prime_deg_lifting_iff`.

2. **Proposition 4.6 ($\Lambda(p^r)$ Lifting Proposition, `LiftingRepresentations.tex:559–566`, `arXiv:2411.16379v2`)**
   - *Statement discrepancy*: Following Proposition 4.5, literally asserts that $\Lambda(p^r) = V_p(p^r)^*$ lifts to $\mathbb{Z}/p^2\mathbb{Z}$ if and only if $p^r = 2$. By duality invariance of liftability (`liftsModPow_dual_iff`, `liftsToPadicInt_dual_iff`), $\Lambda(p^r)$ lifts under the exact same conditions as $V_p(p^r)$.
   - *Refutation and sharp repair*: Literal claim disproved by `Papers.arxiv_2411_16379.prop_lambda_literal_false` (witnessed at $p = 3, r = 1$; also fails at $(p, r) = (2, 2)$). Sharp equivalence $r = 1 \lor (p, r) = (2, 2)$ proved in `Papers.arxiv_2411_16379.lambdaRepFp_lifting_iff` (`LambdaLifting.lean`).

3. **Theorem 1.1 (`LiftingRepresentations.tex:207–214`, `arXiv:2411.16379v2`)**
   - *Statement discrepancy*: Literally asserts that among $V_i(p^r)$ ($1 \le i \le p$) and $\Lambda(p^r)$, only $\{V_1(2), V_2(2)\}$ for $p = 2, r = 1$ and $\{V_{p-2}(p), V_{p-1}(p)\}$ for odd $p, r = 1$ lift to $\mathbb{Z}/p^2\mathbb{Z}$, omitting $V_p(p)$ (for odd $p$), $\Lambda(p)$ (for all primes $p$), $V_2(4)$, and $\Lambda(4)$.
   - *Refutation and sharp repair*: Literal claim disproved by `Papers.arxiv_2411_16379.theorem_mt_literal_false` (witnessed at $p = 3, r = 1, i = 3$, using $\dim_{\mathbb{F}_3} V_3(3) = 4 \notin \{2, 3\}$). Sharp classifications proved in `Papers.arxiv_2411_16379.mainTheorem_poly_lifting_iff` and `Papers.arxiv_2411_16379.mainTheorem_corrected` (`MainTheorem.lean`).

4. **Corollary 1.2 (`LiftingRepresentations.tex:222–224`, `arXiv:2411.16379v2`)**
   - *Statement discrepancy*: Literally asserts that $H^2(\mathrm{SL}_2(p^r), V \otimes_{\mathbb{F}_p} V^*) \ne 0$ and $\mathrm{Ext}^2_{\mathbb{F}_p \mathrm{SL}_2(p^r)}(V, V) \ne 0$ unless $V \in \{V_{p-2}(p), V_{p-1}(p), V_2(2)\}$. For $p = 5, r = 1, i = 5$, $V_5(5)$ has $\dim_{\mathbb{F}_5} V_5(5) = 6 \notin \{4, 5\}$ and $5 \ne 2$, yet $H^2(\mathrm{SL}_2(5), V_5(5) \otimes V_5(5)^*) = 0$ and $\mathrm{Ext}^2_{\mathbb{F}_5 \mathrm{SL}_2(5)}(V_5(5), V_5(5)) = 0$: over $B \le \mathrm{SL}_2(5)$ ($5 \nmid [\mathrm{SL}_2(5) : B]$), $\mathrm{End}(V_5(5))|_B$ splits into three projective summands and the trivial module $\mathbb{F}_5$, and conjugation by $\mathrm{diag}(2, 3) \in B$ inverts $S \cong C_5$, killing $H^2(B, \mathbb{F}_5)$.
   - *Refutation and sharp repair*: Literal claims disproved by `Papers.arxiv_2411_16379.corollary_mt_literal_false` via `groupCohomology_dualTensor_polyRep_five_eq_zero` and `ext2_polyRep_five_eq_zero`. The sound non-vanishing half for all non-lifting $V_i(p^r)$ and $\Lambda(p^r)$ is proved in `h2_dualTensor_polyRepFp_ne_zero` and `h2_dualTensor_lambdaRepFp_ne_zero` (`MainTheorem.lean`).

### Local Statement and Proof-Step Discrepancies

5. **Order of composition in Definition 2.1 (`LiftingRepresentations.tex:241`)**: Written as $\theta = \widehat{\theta} \circ \pi_s$, which swaps the domain and codomain of $\pi_s : \mathrm{GL}_n(\mathbb{Z}/p^s\mathbb{Z}) \to \mathrm{GL}_n(\mathbb{F}_p)$; the well-typed condition is $\pi_s \circ \widehat{\theta} = \theta$ (`LiftsMatrixModPow` in `Defs.lean`).
6. **Subdiagonal vanishing bound in Lemma 2.7(2) (`LiftingRepresentations.tex:290`)**: States $(a_0^{\ell - 1})_{j, 2} = 0$ for $j \le \ell + 1$ (1-indexed), which fails at $j = \ell + 1$ since $(a_0^{\ell - 1})_{\ell + 1, 2} = \ell! \ne 0$ (e.g. $n = 3, \ell = 1, j = 2$). Counterexample proved in `pascal_pasc2_counterexample` and sharp bound $j < \ell + 1$ proved in `pascal_pasc2_sharp` (`Pascal.lean`), matching Lemma 2.7(3) (`LiftingRepresentations.tex:291`).
7. **Equation `(4.4.4)` and Magma verification in Proposition 4.4 (`LiftingRepresentations.tex:464, 487`)**: Line 464 misstates the coefficient of $Q_{1, p-1}$ in $[b, b^c]_{2, p-1}$ as $C^{2 - 2(p-1)} - C^2$, and line 487 defers $(p, r) = (3, 2)$ to external computation. `HarderAndSteinberg.lean` bypasses `(4.4.4)` and proves non-lifting uniformly for all odd $p$ and $r \ge 2$ directly from `orderP_row1` and `pi0_commutator`.
8. **Equations `(4.5.2)` and lines 518, 530, 548 in Proposition 4.5 (`LiftingRepresentations.tex:518–555`)**: Lines 518, 530, 542 (`(4.5.2)`), and 548 contain sign/exponent misprints in the block-commutator elimination, and line 551 asserts non-lifting of $V_2(4)$ via Magma. `PrimeDegNonLift.lean` proves non-lifting directly from `orderP_row1` and `pi0_commutator` for all $r \ge 2$ with $(p, r) \ne (2, 2)$, while `PrimeDegLifting.lean` constructs the explicit lift for $V_2(4)$.

### Non-Vacuity

All standing and local hypotheses across the positive lifting cases, negative non-lifting cases, and the $V_5(5)$ cohomological counterexample are jointly inhabited by `Papers.arxiv_2411_16379.standing_hypotheses_nonvacuous` (`MainTheorem.lean`).

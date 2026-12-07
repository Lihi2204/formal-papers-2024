# Formalization of `arXiv:2402.10489`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three mathematical statement discrepancies identified when formalizing `main.tex` (`arXiv:2402.10489v1`, submitted 2024-02-16). Each item has a compiling counterexample on genuine matrix carriers in [Errata.lean](Papers/arxiv_2402_10489/Errata.lean) and a repaired counterpart in the main formalization.

### 1. Sign of the Classical Gramian Feedback Law (`main.tex`, Section 2, line 177)

- **Source statement**: For a controllable system $\dot{x} = A x + B u$ and sufficiently large $\rho > 0$ such that $-\rho I - A$ is Hurwitz stable with controllability Gramian $W = \int_0^\infty e^{(-\rho I - A)t} B \overline{B}^\top e^{(-\rho I - \overline{A}^\top)t} \, dt$ solving $(-\rho I - A)W + W(-\rho I - \overline{A}^\top) = -B\overline{B}^\top$, line 177 states that the feedback law $u = \frac{1}{2} \overline{B}^\top W^{-1} x$ asymptotically exponentially stabilizes the system.
- **Note**: With $K_+ = +\frac{1}{2} \overline{B}^\top W^{-1}$, substituting into the Lyapunov identity gives $(A + B K_+) W + W (A + B K_+)^\ast = -2\rho W + 2 B B^\ast$, where $+2 B B^\ast$ reinforces rather than cancels $+B B^\ast$. The stabilizing gain requires a minus sign: $K = -\frac{1}{2} \overline{B}^\top W^{-1}$, yielding $(A + B K) W + W (A + B K)^\ast = -2\rho W$.
- **Counterexample (`erratum_line177_positive_gramian_gain_unstable` in `Errata.lean`)**: For $N = M = 1$, $A = (0)$, $B = (1)$, and $\rho = 1$, $(A, B)$ is controllable, $-\rho I - A = (-1)$ is Hurwitz, $W = \int_0^\infty e^{-2t} \, dt = \frac{1}{2}$, and $K_+ = +\frac{1}{2} (1)(2) = +1$. The closed-loop system $\dot{x} = (A + B K_+) x = x$ has solution $x(t) = e^t$, which fails to decay exponentially.
- **Formalization**: Amended in `gramianFeedbackGain` and `gramianFeedbackGain_stabilizes` in [GramianStabilization.lean](Papers/arxiv_2402_10489/GramianStabilization.lean).

### 2. Strict vs. Non-Strict Eigenvalue Bound (`main.tex`, Abstract, line 147)

- **Source statement**: The abstract (line 147) states that for $K$ defined in Theorem 2, the closed-loop matrix $A + B K$ has all eigenvalues with real part strictly less than $-\gamma_1$.
- **Note**: From the closed-loop identity $(A + B K) C = -\sum_{k=1}^N \gamma_k B_k = -\gamma_1 C - \sum_{k=2}^N (\gamma_k - \gamma_1) B_k$ and positive definiteness of $C$, all eigenvalues of $A + B K$ are real and satisfy $\lambda \le -\gamma_1$ (hence $\operatorname{Re}(\lambda) \le -\gamma_1 < 0$), matching the decay rate $-\gamma_1$ in Theorem 2 (line 183). However, whenever $M < N$ (for instance $M = 1$ and any $N \ge 2$, or $N = M = 1$), $\sum_{k=2}^N (\gamma_k - \gamma_1) B_k$ has rank at most $(N - 1)M$, so when $M = 1$ it is rank-deficient and $-\gamma_1$ is an exact eigenvalue of $A + B K$.
- **Counterexample (`exists_charpoly_root_eq_neg_first_shift_of_fin_two_single_input` and `erratum_abstract_strict_eigenvalue_bound_false` in `Errata.lean`)**: Every controllable `2 × 2` single-input pair `(A, B)` has $-\gamma_1$ as a root of `(A + B * K).charpoly`, witnessed explicitly on `(witnessA₂, witnessB₂, witnessγ₂)`.
- **Formalization**: The exact spectral statement (`z.im = 0 ∧ z.re ≤ -γ 0`) is proved in `poleShiftingGain_eigenvalue_real_and_le` in [PoleShiftingStabilization.lean](Papers/arxiv_2402_10489/PoleShiftingStabilization.lean).

### 3. Middle Block Factor in Equation (5) and Fourth Multiplier `E₄` (`main.tex`, Section 2, lines 243–249)

- **Source statement**: In the $N = 3$ rank proof of Lemma 3, equation (5) (line 243) writes the product $M_2 E_3$ as $[(A^2 + (\gamma_2 + \gamma_3)A)B \mid (\gamma_1 - \gamma_2)AB \mid B]$, and lines 245–247 write the subsequent right multiplier $E_4$ with second row $(-\frac{\gamma_2+\gamma_3}{\gamma_1-\gamma_2} I,\ \frac{1}{\gamma_1-\gamma_2} I,\ O)$.
- **Note**: Because the $(2, 2)$ block entry of $E_3$ (line 241) is already $\frac{1}{\gamma_1 - \gamma_2} I$, multiplying the middle column $(\gamma_1 - \gamma_2)(A + \gamma_3 I) B$ of $M_2$ by $E_3$ cancels $(\gamma_1 - \gamma_2)$ and leaves middle block $A B$ rather than $(\gamma_1 - \gamma_2) A B$. Consequently, applying the printed $E_4$ to the actual product $M_2 E_3$ rescales the middle column by $\frac{1}{\gamma_1 - \gamma_2}$ and does not cancel $(\gamma_2 + \gamma_3) A B$ when $\gamma_1 - \gamma_2 \ne 1$. The intended fourth right-multiplier is $E_4^{\mathrm{rep}}$ with second block row $(-(\gamma_2 + \gamma_3)I,\ I,\ O)$.
- **Counterexample (`erratum_lines243_249_f3_and_E4_printed` in `Errata.lean`)**: On the controllable `3 × 3` nilpotent-shift pair with $\gamma = (1, 2, 3)$, $M_2 E_3 \ne [(A^2 + (\gamma_2+\gamma_3)A)B \mid (\gamma_1-\gamma_2)AB \mid B]$ and $(M_2 E_3) E_4^{\mathrm{printed}} \ne [A^2 B \mid A B \mid B]$.
- **Formalization**: Amended in `mul_elemOpE3_eq`, `rankEq_f3_repaired`, `elemOpE4Repaired`, and `rankEq_f4_repaired` in [ElementaryRankChain.lean](Papers/arxiv_2402_10489/ElementaryRankChain.lean).

## Source & Attribution

- **Title**: *A simple pole-shifting gain matrix $K$ which avoids solving Lyapunov equations*
- **Author(s)**: Ionut Munteanu
- **Copyright**: Copyright © 2024 Ionut Munteanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10489 (`arXiv:2402.10489v1`, submitted 2024-02-16); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository provides a complete formalization of the mathematical definitions, lemmas, and main theorem in `main.tex` (`arXiv:2402.10489v1`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

All declarations live in `namespace Papers.arxiv_2402_10489`, stated over finite index types `n m : Type*` on canonical `Matrix` / `EuclideanSpace` / `PaperLib` controllability carriers (`Matrix.IsControllable`, `Matrix.controllabilityMatrix`, `Matrix.controllabilityRank`).

Three mathematical statement discrepancies in `main.tex` are documented with compiling counterexamples in `## Formalization Notes` and [Errata.lean](Papers/arxiv_2402_10489/Errata.lean):
1. The classical Gramian feedback law in Section 2 (line 177) is repaired from $+\frac{1}{2}\overline{B}^\top W^{-1}$ to $-\frac{1}{2}\overline{B}^\top W^{-1}$.
2. The eigenvalue real-part bound in the abstract (line 147) is repaired from strict $< -\gamma_1$ to non-strict $\le -\gamma_1$ (all eigenvalues are real and $\le -\gamma_1$).
3. In the $N = 3$ elementary-operation chain (lines 243–249), the middle block of $M_2 E_3$ is $A B$ (not $(\gamma_1 - \gamma_2) A B$), and the fourth elimination matrix `elemOpE4Repaired` is adjusted accordingly.

Additionally, two minor typesetting conventions in `main.tex` are normalized uniformly: the input space in the definition of controllability (line 170) is $L^2(0, T; \mathbb{C}^M)$ rather than $L^2(0, T; \mathbb{C}^N)$ so that $B u(t)$ is well-typed for $B \in \mathbb{C}^{N \times M}$, and the $(3,1)$ block entry of $E_3$ (line 241) includes the identity block $I_M$.

## Module & Theorem Inventory

- [ComplexODE.lean](Papers/arxiv_2402_10489/ComplexODE.lean): `linearVariationOfConstantsC`, continuity, Fubini integral characterization (`integralEq_linearVariationOfConstantsC`), and Picard uniqueness (`eq_linearVariationOfConstantsC_of_integralEq`, `eq_exp_smul_mulVecC_of_hasDerivAt_zero`).
- [ComplexLyapunov.lean](Papers/arxiv_2402_10489/ComplexLyapunov.lean): `euclideanNorm`, `AsymptoticallyExponentiallyStabilizesWithRate`, `IsHurwitzComplex`, $L^2$-operator exponential decay (`IsHurwitzComplex.exists_l2_opNorm_exp_smul_le`), and quadratic Lyapunov stabilization (`asymptoticallyExponentiallyStabilizesWithRate_of_lyapunov`).
- [ControllabilityEquivalence.lean](Papers/arxiv_2402_10489/ControllabilityEquivalence.lean): `IsControlledTrajectory`, finite-time controllability (`IsControllableInTime`, Section 2 Definition 1, lines 169–171), `continuousGramianC`, and full equivalence with Kalman controllability (`isControllableInTime_iff_isControllable`, `isControllableInTime_iff_controllabilityRank_eq_card`, lines 173–174).
- [GramianStabilization.lean](Papers/arxiv_2402_10489/GramianStabilization.lean): `infiniteGramianC`, continuous Lyapunov equation (`IsHurwitzComplex.mul_infiniteGramianC_add_mul_conjTranspose`, lines 175–178), shifted-pair full Kalman rank (`controllabilityRank_neg_smul_one_sub_eq_card_iff`, line 174), repaired Gramian feedback law `gramianFeedbackGain_stabilizes` (line 177), and `isExponentiallyStabilizable_of_isControllableInTime` (line 172).
- [ResolventGramian.lean](Papers/arxiv_2402_10489/ResolventGramian.lean): `resolventColumnBlock`, `gramResolventBlock`, `gramResolventSum`, Lagrange interpolation rank equivalence (`range_resolventColumnBlock_eq_controllabilitySubspace`), Lemma 3 (`lemma_resolvent_sum_posDef`, `lemma_resolvent_sum_isUnit`, lines 207–209), and shift existence (`exists_strictMono_pos_isUnit_add_smul`).
- [ElementaryRankChain.lean](Papers/arxiv_2402_10489/ElementaryRankChain.lean): resolvent difference identity (`resolvent_sub_resolvent_mul`, line 228) and explicit $N = 3$ elementary-operation rank chain (`rankEq_f1`, `rankEq_f2`, `rankEq_f3_repaired`, `rankEq_f4_repaired`, `resolventColumnBlock_rank_fin_three_via_elementary`, lines 229–251).
- [PoleShiftingStabilization.lean](Papers/arxiv_2402_10489/PoleShiftingStabilization.lean): `poleShiftingGain`, closed-loop factorization (2) (`add_mul_poleShiftingGain_eq`, lines 192–195), Theorem 2 (`theorem_poleShiftingGain_stabilizes`, lines 181–184; general `K ≥ |n|` version `poleShiftingGain_stabilizes_of_card_le`), prescribed-rate existence (`exists_poleShiftingGain_stabilizes_with_rate`), repaired spectral bound (`poleShiftingGain_eigenvalue_real_and_le`, abstract line 147), and non-vacuous $2 \times 2$ complex witness (`theorem_poleShiftingGain_stabilizes_witness`).
- [Errata.lean](Papers/arxiv_2402_10489/Errata.lean): compiling counterexamples for the three statement discrepancies listed in `## Formalization Notes`.

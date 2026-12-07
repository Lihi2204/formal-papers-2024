# What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Julien Béguinot and Olivier Rioul, *What can Information Guess? Guessing
Advantage vs. Rényi Entropy for Small Leakages* (`arXiv:2401.17057v1`).

## Source & Attribution

- **Title**: *What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages*
- **Authors**: Julien Béguinot, Olivier Rioul (LTCI, Télécom Paris, Institut Polytechnique de Paris,
  France)
- **Copyright**: Copyright © 2024 Julien Béguinot and Olivier Rioul, retained under the Creative
  Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2401.17057 (`arXiv:2401.17057v1`, submitted 2024-01-30;
  arXiv cs.IT)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  canonical URL: https://creativecommons.org/licenses/by/4.0/ ; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 on an "as-is"
  basis, without warranties or representations of any kind, as set forth in Section 5 of the
  CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2401_17057.lean` and
  `Papers/arxiv_2401_17057/*.lean` together with `Papers/arxiv_2401_17057/README.md` and
  `Papers/arxiv_2401_17057/formalization.yaml` are an AI-generated mathematical formalization
  adapted from the source preprint `arXiv:2401.17057v1`, translating and formalizing its
  definitions, lemmas, theorems, corollaries, examples, and proofs into Lean 4. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, theorem, corollary, and example across Sections I–III of
`arXiv:2401.17057v1` (`main.tex`) is formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
external megatheorems, and zero open-conjecture hypotheses. Minor adjustments to the source text
(the inequality direction in Equation (17), line 409; Example 1's $\alpha \to 1$ limiting
coefficient, line 566; and the subscript omission in Equation (1), line 179) are verified with
explicit counterexamples and sharp repaired theorems as documented under `## Formalization Notes`.

All entropies are expressed in nats (`Real.log`, so $\log e = \ln e = 1$), matching
`PaperLib.InformationTheory.Entropy.Shannon` and `PaperLib.InformationTheory.Renyi.Entropy`.
Figures 1–4 in the source (`Motivation_Figure-crop.pdf`, `M=256-rho=1-illustration-crop.pdf`,
`M=256-rho=1.5-illustration-crop.pdf`, `Simulation-HW-crop.pdf`,
`Random-Probing-Model-M=32-alpha=1-crop.pdf`, and `Random-Probing-Model-M=32-alpha=0.5-crop.pdf`)
are numerical/illustrative plots; all analytical theorems and concrete channel models depicted in
them are formalized directly.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| Sections I & II: Unconditional Notations & Rearrangement | `Papers.arxiv_2401_17057.Defs` | $M$-ary secret distributions (`PMF (Fin M)`), Hölder conjugate $\alpha' = \alpha / (\alpha - 1)$, $\alpha$-norm $K_\alpha(X) = \|p_X\|_\alpha$ (Eq. (3)), Shannon/Rényi/min-entropies bridged to `PaperLib`, $\rho$-guessing entropy $G_\rho(X)$, decreasing-rearrangement theorem, and uniform guessing moments $G_\rho(M)$ |
| Sections I & II: Conditional Entropies & Advantages | `Papers.arxiv_2401_17057.Conditional` | Measurable posteriors `IsMeasurablePosterior`, Arimoto conditional Rényi norm $K_\alpha(X|Y)$ (Eq. (4)) and entropy $H_\alpha(X|Y)$, conditional guessing entropy $G_\rho(X|Y)$, guessing advantage $\Delta G_\rho(X; Y)$ (Eq. (1)), information advantage $\Delta H_\alpha(X; Y)$ (Eq. (2)), maximal leakage $I_\infty(K; Y)$, and Markov kernel disintegration (`hasCondDistrib_jointMeasure`) |
| Sections III-A & III-B: $G(X|Y)$ and $G_\rho(X|Y)$ vs. $H(X|Y)$ | `Papers.arxiv_2401_17057.ShannonBounds` | Classical Gibbs cross-entropy inequality (Eq. (7)), truncated and generalized geometric PMFs (`truncGeomPMF`, `genGeomPMF`), Theorem 1 (Eqs. (5)–(6) via `Real.coth`), Theorem 2 (Eq. (11)), uniform/Dirac limits, and full entropy-range attainability |
| Section III-C (Lemma 1): Generalized Rényi Gibbs Inequality | `Papers.arxiv_2401_17057.RenyiGibbs` | Escort distribution `escortPMF`, generalized Gibbs inequalities for Rényi entropies and $K_\alpha$-norms (Lemma 1, Eq. (15), Eq. (16), and sharp repaired Eq. (17)), and `erratumPMF` counterexamples to the swapped sign in line 409 |
| Section III-C (Theorem 3): $G_\rho(X|Y)$ vs. $H_\alpha(X|Y)$ | `Papers.arxiv_2401_17057.RenyiBounds` | Optimal parametric distributions (`subRenyiOptPMF`, `superRenyiOptPMF`), Theorem 3 (Eqs. (13)–(14)), uniform and Dirac limits, and full entropy-range attainability |
| Section III-C (Corollary 1): Small-Leakage Asymptotics | `Papers.arxiv_2401_17057.SmallLeakage` | Taylor expansions (Eq. (21)), small-leakage ratio limits, universal first-order upper bound (Corollary 1, Eq. (20)) across $0 < \alpha < 1$, $\alpha = 1$, and $\alpha > 1$, and sharpness |
| Section III-C (Example 1): Binary Functions & Inverses | `Papers.arxiv_2401_17057.BinaryFunctions` | Bernoulli PMF `bernoulliPMF`, binary Rényi norm $k_\alpha$ and entropy $h_\alpha$, convexity/concavity and strict monotonicity on $[0, 1/2]$, and restricted convex inverses `binaryRenyiNormInv` / `binaryRenyiEntropyInv` |
| Section III-C (Example 1): Binary Bounds & $\alpha \to 1$ Limit | `Papers.arxiv_2401_17057.BinaryBounds` | Explicit binary bounds (Equation (22)), first-order upper bound (Equation (23)), first-order lower bound (Equation (24)), exact $\alpha \to 1$ limit $(2^\rho - 1)/(2 \log 2)$ refuting line 566, and sharp repaired $\alpha = 1$ bound attained by `binaryErasurePosterior` |
| Section III-C (Example 2): Guessing vs. Min-Entropy | `Papers.arxiv_2401_17057.MinEntropyBounds` | Explicit min-entropy bounds (Equation (25) and $\rho = 1$ simplifications) and small maximal-leakage linear bounds (Equation (26)) |
| Sections III-D & III-E: Hamming Weight & Random Probing Models | `Papers.arxiv_2401_17057.LeakageModels` | Additive-Gaussian Hamming weight channel $Y = w_H(K) + N$ (Bayes posterior, disintegration, Theorem 1 and Theorem 3 instantiations) and concrete random probing channel $Y = (Z, f_Z(K))$ with Theorem 4 (Eqs. (27)–(28)) and $\alpha = 1/2$ exact identity |

## Formalization Notes

1. **Inequality direction in Equation (17) (`main.tex:406-409`, `arXiv:2401.17057v1`)**:
   - After establishing Lemma 1 (Equation (15), line 395),
     $H_\alpha(X) \le -\alpha' \log \mathbb{E}_X q_\alpha^{1/\alpha'}(X)$, Equation (17) rewrites it in
     terms of $K_\alpha(X) = \|p_X\|_\alpha = \exp\bigl(\tfrac{1-\alpha}{\alpha} H_\alpha(X)\bigr)$
     as $K_\alpha(X) \lessgtr \mathbb{E}_X q_\alpha^{1/\alpha'}(X) = \frac{\mathbb{E}_X q^{\alpha-1}(X)}{\|q\|_\alpha^{\alpha-1}}$,
     with line 409 stating that $\lessgtr$ denotes $\ge$ for $0 < \alpha < 1$ and $\le$ for
     $\alpha > 1$.
   - Because $\frac{1-\alpha}{\alpha} > 0$ for $0 < \alpha < 1$ and $\frac{1-\alpha}{\alpha} < 0$ for
     $\alpha > 1$, exponentiating reverses the sign of Equation (15) when $\alpha > 1$ and
     preserves it when $0 < \alpha < 1$: the true directions are $\le$ for $0 < \alpha < 1$ and
     $\ge$ for $\alpha > 1$ (matching Footnote 1 on line 433, so Theorem 3 is unaffected).
   - **Refutations on canonical carriers** (`Papers/arxiv_2401_17057/RenyiGibbs.lean`): taking $M = 2$,
     nonincreasing strictly positive $p_0 = (3/4, 1/4)$ (`Papers.arxiv_2401_17057.erratumPMF`), and
     uniform $q_0 = (1/2, 1/2)$ (`PMF.uniformFintype (Fin 2)`):
     - `Papers.arxiv_2401_17057.not_renyiGibbs_norm_ge_of_lt_one_counterexample` refutes $\ge$ at
       $\alpha = 1/2 \in (0, 1)$.
     - `Papers.arxiv_2401_17057.not_renyiGibbs_norm_le_of_one_lt_counterexample` refutes $\le$ at
       $\alpha = 2 > 1$.
     - `Papers.arxiv_2401_17057.nonvacuity_renyiGibbs` verifies all standing and support hypotheses
       on $(p_0, q_0)$.
   - **Repaired theorems**:
     - `Papers.arxiv_2401_17057.renyiGibbs_norm_le_of_lt_one`,
       `Papers.arxiv_2401_17057.renyiGibbs_norm_le_of_lt_one_of_support`, and
       `Papers.arxiv_2401_17057.renyiGibbs_norm_eq_iff_of_lt_one_of_support` ($0 < \alpha < 1$,
       with sharp support condition `p.support ⊆ q.support`).
     - `Papers.arxiv_2401_17057.renyiGibbs_norm_ge_of_one_lt` and
       `Papers.arxiv_2401_17057.renyiGibbs_norm_eq_iff_of_one_lt` ($\alpha > 1$).

2. **Limiting $\alpha \to 1$ coefficient in Example 1 (`main.tex:565-567`, `arXiv:2401.17057v1`)**:
   - In Example 1, Equation (24) (`main.tex:561-564`) states the valid first-order lower bound for
     $\alpha \ne 1$:
     $\Delta G_\rho(X; Y) \gtrsim \frac{2^\rho - 1}{2} \frac{1-\alpha}{\alpha} \frac{2^{(1-\alpha)/\alpha}}{2^{(1-\alpha)/\alpha} - 1} \frac{\Delta H_\alpha(X; Y)}{\log e}$.
     Lines 565–567 then state *"which reads $\Delta G_\rho(X; Y) \gtrsim \frac{2^\rho - 1}{2} \frac{\Delta H(X; Y)}{\log e}$ in the limiting case $\alpha \to 1$."*
   - Taking $r = \frac{1-\alpha}{\alpha} \to 0$, one has $\lim_{r \to 0} \frac{r \cdot 2^r}{2^r - 1} = \frac{1}{\ln 2}$,
     so the limiting coefficient of $\Delta H(X; Y)$ is $\frac{2^\rho - 1}{2 \log 2}$ (in arbitrary
     logarithm base, replacing $\log e$ by $\log 2$).
   - **Lean verification and repair** (`Papers/arxiv_2401_17057/BinaryBounds.lean`):
     - `Papers.arxiv_2401_17057.tendsto_binaryLowerCoeff_one` proves convergence of
       `Papers.arxiv_2401_17057.binaryLowerCoeff α ρ` to `(2 ^ ρ - 1) / (2 * Real.log 2)`.
     - `Papers.arxiv_2401_17057.not_tendsto_binaryLowerCoeff_one_log_e` refutes convergence to
       `(2 ^ ρ - 1) / (2 * Real.log (Real.exp 1))` for all $\rho > 0$.
     - `Papers.arxiv_2401_17057.binary_shannon_guessingAdvantage_lower_bound` proves the sharp
       repaired $\alpha = 1$ bound
       `((2 ^ ρ - 1) / 2) * (infoAdvantage 1 ν p / Real.log 2) ≤ guessingAdvantage ρ ν p`, and
       `Papers.arxiv_2401_17057.binary_erasure_attains_sharp_shannon_bound` proves exact equality
       attainment; the looser `log e` inequality also holds and is recorded in
       `Papers.arxiv_2401_17057.binary_shannon_guessingAdvantage_lower_bound_log_e`.

3. **Subscript omission in Equation (1) (`main.tex:179`, `arXiv:2401.17057v1`)**:
   - Equation (1) writes $\Delta G_\rho(X; Y) \triangleq G_\rho(M) - G(X|Y)$, omitting the order
     subscript $\rho$ on the conditional guessing entropy; `Papers.arxiv_2401_17057.guessingAdvantage`
     formalizes $G_\rho(M) - G_\rho(X|Y)$ as used throughout the paper.

4. **Support convention in Lemma 1 (Equation (15), `main.tex:395`, `arXiv:2401.17057v1`)**:
   - Lemma 1 (`Papers.arxiv_2401_17057.renyiEntropy_le_escort_gibbs_of_support`,
     `Papers.arxiv_2401_17057.renyiEntropy_eq_escort_gibbs_iff_of_support`,
     `Papers.arxiv_2401_17057.renyiEntropy_le_escort_gibbs_of_one_lt`) makes explicit the paper's
     implicit extended-real support convention (`p.support ⊆ q.support` for $0 < \alpha < 1$, and
     nonempty support overlap for $\alpha > 1$) so that `Real.log 0 = 0` artifacts in Lean are
     avoided.

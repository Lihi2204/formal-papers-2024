# The Concept of Statistical Evidence: Historical Roots and Current Developments (`arXiv:2406.05843`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: `Evansarticle.tex` (Michael Evans, *The Concept of Statistical Evidence: Historical Roots and Current Developments*, `arXiv:2406.05843`, source dated `2024-06-09`).

### 1. Statement Discrepancy: Almost-Sure Finiteness of $S_\alpha$ Under $H_0$

- **Source location**: Section 3.1, lines 394–397 of `Evansarticle.tex`:
  > Assuming stopping time $S_{\alpha}=\inf\{n:N_{\psi_{0}}(x_{1},\ldots,x_{n})\geq1/\alpha\}$ is finite with probability 1 when $H_{0}$ holds, then by Ville's inequality $P(N_{\psi_{0}}(x_{1},\ldots,x_{S_{\alpha}})\geq1/\alpha)\leq\alpha.$
- **Note**: For any significance threshold $\alpha \in (0, 1)$ (as specified at lines 361 and 403), the hypothesis that $S_\alpha < \infty$ holds with probability $1$ under $H_0$ cannot be satisfied by any nonnegative supermartingale / e-process with initial value $1$. Whenever $S_\alpha(\omega) < \infty$, well-ordering of $\mathbb{N}$ gives $N_{\psi_0}(x_1, \dots, x_{S_\alpha}) \ge 1/\alpha$, so $P_{H_0}(S_\alpha < \infty) = 1$ would force $P_{H_0}(\exists n,\, N_{\psi_0}(x_1, \dots, x_n) \ge 1/\alpha) = 1 > \alpha$, contradicting Ville's inequality. Thus the conditional implication is vacuously true for $\alpha \in (0, 1)$ (and non-vacuous only when $\alpha \ge 1$, where $S_\alpha = 0$). In sequential testing with e-processes, Ville's inequality applies directly on the event $\{S_\alpha < \infty\}$ without assuming $P_{H_0}(S_\alpha < \infty) = 1$, giving Type I error bound $P_{H_0}(S_\alpha < \infty) \le \alpha$.
- **Lean refutation on genuine probability models**:
  - `Papers.arxiv_2406_05843.not_ae_ne_top_seqFirstHit_of_lt_one` (`Papers/arxiv_2406_05843/EValuesAndSequential.lean`): proves `¬ (∀ᵐ ω ∂P, seqFirstHit N X α ω ≠ ⊤)` for every `α ∈ (0, 1)` and any independent sequence of e-variables.
  - `Papers.arxiv_2406_05843.not_ae_ne_top_seqFirstHit_locationNormal` (`Papers/arxiv_2406_05843/EValuesAndSequential.lean`): concrete instantiation on sequential location-normal batches `iidNormalBatchStream k μ₀ σ₀`.
- **Sharp amended statements**:
  - `Papers.arxiv_2406_05843.measureReal_exists_one_div_le_seqProdEVar` (`Papers/arxiv_2406_05843/EValuesAndSequential.lean`): proves `P.real {ω | ∃ n, 1 / α ≤ seqProdEVar N X n ω} ≤ α` unconditionally for all `0 < α`.
  - `Papers.arxiv_2406_05843.measureReal_indicator_stoppedValue_one_div_le_seqFirstHit` (`Papers/arxiv_2406_05843/EValuesAndSequential.lean`): proves `P.real {ω | seqFirstHit N X α ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue (seqProdEVar N X) (seqFirstHit N X α) ω} ≤ α` unconditionally for all `0 < α`.
  - `Papers.arxiv_2406_05843.measureReal_exists_le_one_div_le_seqProdEVar` (`Papers/arxiv_2406_05843/EValuesAndSequential.lean`): proves the bounded-horizon stopped bound via the everywhere-finite stopping time `min (seqFirstHit N X α) m`.

### 2. Routine Formalization Notes

Minor typographical slips (such as referring to Example 2 as "Example 3" at line 288, omitting the exponent caret in `(\bar{x}-\psi)2` at line 599, omitting a subscript in `s^2/(n+k)` at line 666, and spelling `nornal` at lines 1013 and 1062) and routine nondegeneracy/positivity or supremum-attainment conditions (such as `0 < P(A | C) < 1` in Bayes factor comparisons at lines 893–904 and attainment by `ψ_*` at line 1097) are handled quietly in the corresponding Lean module docstrings and theorem hypotheses.

## Source & Attribution

- **Title**: *The Concept of Statistical Evidence: Historical Roots and Current Developments*
- **Author**: Michael Evans (Department of Statistical Sciences, University of Toronto)
- **Source**: <https://arxiv.org/abs/2406.05843v1> (`arXiv:2406.05843v1`, source dated `2024-06-09`, TeX file `Evansarticle.tex` revised `2024-06-07`)
- **Copyright**: Copyright © 2024 Michael Evans (retained under the source license; no separate copyright notice is embedded in `Evansarticle.tex`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties (Section 5 of CC BY 4.0).
- **Modification / Adaptation Notice**: This Lean 4 formalization, along with `README.md`, is an AI-generated adaptation derived from the source preprint.
- **Non-Endorsement**: Neither Michael Evans nor arXiv endorses or sponsors this adapted formalization.

## Mathematical Scope

This formalization covers all formalizable mathematical definitions, propositions, identities, inequalities, asymptotic limits, and concrete examples (Examples 1–9) in Sections 3–3.4.1 of `Evansarticle.tex`, proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical measure-theoretic probability spaces, `PMF` models, Gaussian/folded-normal laws, and martingale/e-process infrastructure.

- **Non-theorem narrative sections**: Sections 1 (Introduction), 2 (The Background), 4 (Conclusions), and 5 (References) contain historical/philosophical commentary and bibliography with zero formal mathematical theorems.
- **Section 3.2 scope**: Birnbaum's inference-base relations `(L)`, `(S)`, `(C)`, the equivalence-closure theorems of Birnbaum (1962), Evans–Fraser–Monette (1986), and Evans (2013), and the stable-ancillary theory citing Evans & Frangakis (2023) are formalized in the discrete setting using `PMF` on countable/arbitrary sample spaces.
- **Source note (`## Formalization Notes`)**: One statement discrepancy at lines 394–397 concerning almost-sure finiteness of the first-hitting time $S_\alpha$ under $H_0$ is documented with formal refutation theorems and unconditional replacements in `## Formalization Notes`.

## Module Overview

Root umbrella: [`Papers/arxiv_2406_05843.lean`](Papers/arxiv_2406_05843/) (imports all modules below).

| Module | Source Location (`Evansarticle.tex`) | Mathematical Contents |
|:--- |:--- |:--- |
| [`PValuesAndConfidence.lean`](Papers/arxiv_2406_05843/PValuesAndConfidence.lean) | Sec. 3 intro, Sec. 3.1 (ll. 200–353), Examples 1–2 | Parametric `pValue`, `Uniform(0, 1)` calibration for atomless null laws, universal coverage of `confidenceRegion`, two-stage sampling inflation, location normal model, and large-`n` concentration vs. scientific significance |
| [`EValuesAndSequential.lean`](Papers/arxiv_2406_05843/EValuesAndSequential.lean) | Sec. 3.1 (ll. 354–420), Example 3 | `IsNullEVariable`, Markov rejection bounds, uniform-to-e power calibrator `pToECalibrator`, Example 3 (`locationNormalEVar`), sequential product `seqProdEVar` as a test supermartingale and e-process, optional stopping, Ville's inequality, and `H₀` hitting-time finiteness refutation |
| [`BirnbaumPrinciples.lean`](Papers/arxiv_2406_05843/BirnbaumPrinciples.lean) | Sec. 3.2 (ll. 421–511) | `DiscreteInferenceBase`, `RelL`, minimal sufficiency and `RelS`, ancillarity and `RelC`, non-transitivity of `RelC` and `RelS ∪ RelC`, equivalence closures `EqvGen RelC ↔ RelL` and `EqvGen (RelS ⊔ RelC) ↔ RelL`, and Birnbaum (1977) `(α, β)` error probabilities |
| [`StableAncillaries.lean`](Papers/arxiv_2406_05843/StableAncillaries.lean) | Sec. 3.2 (ll. 456–457, 477–483) | `IsStableAncillary`, joint-ancillarity equivalence, closure under pairing, existence of maximal stable ancillaries on arbitrary discrete `PMF` models, stable conditionality `RelCStable` and its equivalence characterization via maximal stable ancillaries, separation of `EqvGen RelCStable` from `RelL`, nonexistence of a unique maximal ancillary on `basuModel`, and 6-point separation witness |
| [`LikelihoodMethods.lean`](Papers/arxiv_2406_05843/LikelihoodMethods.lean) | Sec. 3.3 (ll. 513–694), Examples 4–5 | `likelihood`, `relLikelihood`, `profileLikelihood`, `integratedLikelihood`, Tonelli normalization of `integratedModel`, Example 4 (`ψ = |μ|` location normal, folded-normal density, non-proportionality, two-point integrated likelihood), and Example 5 (scale normal prediction MLEs and marginalization) |
| [`RelativeBeliefAndBayesFactor.lean`](Papers/arxiv_2406_05843/RelativeBeliefAndBayesFactor.lean) | Sec. 3.4 (ll. 695–1000), Examples 6–7 | Principle of Evidence, `relBeliefEvent` vs. `bayesFactorEvent`, Example 7 (finite uniform counting), Bayesian disintegration, marginalization (`post`) and Savage–Dickey (`rb1`), `plausibleRegion`, `credibleRegion`, `evidenceStrength`, mixture-prior and shrinking-neighborhood Bayes factor limits, Pereira–Stern `pereiraSternEv` counterexample, and Example 6 (conjugate normal-normal posterior) |
| [`JeffreysLindleyAndBiases.lean`](Papers/arxiv_2406_05843/JeffreysLindleyAndBiases.lean) | Sec. 3.4.1 (ll. 1001–1116), Examples 8–9 | Example 8 (Jeffreys–Lindley divergence of `normalLocRB` and limit of `normalLocStrength` to the two-sided p-value), `biasAgainstH`/`biasInFavorH`/`biasAgainstE`/`biasInFavorE`, `bayesianConfidence`, frequentist coverage lower bound and Fubini duality, and Example 9 (normal location bias limits as `τ₀ → ∞` and `n → ∞`) |

## Verification

All modules build cleanly with `lake build` and pass `lake exe runLinter --no-build`, `lake exe axioms --module`, and `lake exe module-system` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

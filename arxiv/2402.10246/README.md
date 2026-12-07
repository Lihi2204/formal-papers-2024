# A Random-Player Game and Derangement Numbers (`arXiv:2402.10246v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, recurrence, analytical derivation, algebraic derivation,
and main result in Yehonatan Fridman's preprint *A Random-Player Game and Derangement Numbers*
(`arXiv:2402.10246v4`). All declarations are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external assumptions.

## Source & Attribution

- **Title**: A Random-Player Game and Derangement Numbers
- **Author**: Yehonatan Fridman (Ben-Gurion University, NRCN, Israel)
- **Copyright**: Copyright © 2024 Yehonatan Fridman (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2402.10246v4 (`arXiv:2402.10246v4`, dated 2024-02-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without warranties
  of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2402_10246/` (and
  umbrella `Papers/arxiv_2402_10246.lean`) together with `README.md` are an
  AI-generated formalization adapted from `arXiv:2402.10246v4`, translating and formalizing the
  paper's mathematical definitions, equations, and proofs in Lean 4. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Mathematical Summary

Starting from a pile of $n$ elements, a random player $\mathfrak{R}$ and a deterministic player
$\mathfrak{D}$ take alternating turns with $\mathfrak{R}$ moving first. When $\mathfrak{R}$ faces a
pile of $m \ge 1$ elements, $\mathfrak{R}$ removes $k \in \{1, \dots, m\}$ elements chosen uniformly
at random and independently across turns; when $\mathfrak{D}$ faces a nonempty pile, $\mathfrak{D}$
removes $1$ element. The player whose move empties the pile wins (with the convention $R_0 = 0$ and
$D_0 = 1$ at $n = 0$).

We construct the turn-by-turn game as a homogeneous discrete-time Markov chain on
`PileGamePlayer × ℕ` with path law `Papers.arxiv_2402_10246.pileGameLaw n`, define $R_n$
(`Papers.arxiv_2402_10246.randomWinProb`) and $D_n$
(`Papers.arxiv_2402_10246.deterministicWinProb`) directly as path-space event probabilities, and
prove:

1. **Game dynamics, partition identity, and conditioning recurrences** (Sections 1–2, Equations
   `(1)`–`(2)`): history-independent conditional transition probabilities with respect to
   `MeasureTheory.Filtration.piLE`, almost-sure termination within $n$ steps, equivalence of
   terminal absorption and pile-clearing events, $D_n + R_n = 1$, base values $R_0 = 0$, $R_1 = 1$,
   $R_2 = 1 / 2$, first-step conditioning
   $$R_n = \frac{1}{n} \sum_{k=1}^{n-2} R_{n-k-1} + \frac{1}{n}
     = \frac{1}{n}\left(\sum_{k=0}^{n-2} R_k + 1\right) \qquad (n \ge 2),$$
   and the second-order linear recurrence
   $$R_n = \frac{1}{n}\bigl(R_{n-2} + (n - 1) R_{n-1}\bigr) \qquad (n \ge 2).$$
2. **Ordinary generating function, derangement law, and asymptotic limit** (Abstract, Section 2
   Equations `(3)`–`(10)`, Section 3): on $|x| < 1$, the generating function
   $\mathcal{R}(x) = \sum_{n=0}^{\infty} R_n x^n$ (`Papers.arxiv_2402_10246.randomWinGenFun`)
   satisfies the differential equation $(x - 1)\mathcal{R}'(x) = -1 - x\mathcal{R}(x)$, solved via
   the integrating factor $e^x (x - 1)$ as
   $$\mathcal{R}(x) = \frac{e^{-x} - 1}{x - 1} = \mathcal{F}(x)\mathcal{G}(x)
     = \sum_{k=0}^{\infty} \left(1 - \sum_{l=0}^{k} \frac{(-1)^l}{l!}\right) x^k.$$
   Coefficient extraction yields
   $$R_n = 1 - \sum_{k=0}^{n} \frac{(-1)^k}{k!}, \qquad
     D_n = \sum_{k=0}^{n} \frac{(-1)^k}{k!} = \frac{d_n}{n!},$$
   identifying $D_n$ with the probability of drawing a fixed-point-free permutation under the
   uniform measure `Equiv.Perm.uniformMeasure` on a finite set of cardinality $n$, and establishing
   $$\lim_{n \to \infty} D_n = e^{-1}, \qquad \lim_{n \to \infty} R_n = 1 - e^{-1}.$$
3. **Alternative first-difference derivation** (Section 2.1, Equations `(11)`–`(14)`): defining
   $a_n := R_n - R_{n-1}$ (`Papers.arxiv_2402_10246.randomWinDiff`) gives $a_1 = 1$,
   $a_n = -\frac{1}{n} a_{n-1}$ for $n \ge 2$, $a_n = \frac{(-1)^{n+1}}{n!}$ for $n \ge 1$, and an
   independent telescoping proof of the alternating-sum formulas for $R_n$ and $D_n$.

## Section-to-Module Mapping

| Paper Section / Equations (`arXiv:2402.10246v4`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Game Definition) & Section 2 base cases, Eqs. `(1)`–`(2)` | `Papers/arxiv_2402_10246/Game.lean` | `Papers.arxiv_2402_10246.PileGamePlayer`, `Papers.arxiv_2402_10246.pileGameStepPMF`, `Papers.arxiv_2402_10246.pileGameKernel`, `Papers.arxiv_2402_10246.pileGameLaw`, `Papers.arxiv_2402_10246.pileGameLaw_inter_step_random`, `Papers.arxiv_2402_10246.randomWinProb`, `Papers.arxiv_2402_10246.deterministicWinProb`, `Papers.arxiv_2402_10246.deterministicWinProb_add_randomWinProb`, `Papers.arxiv_2402_10246.randomWinProb_eq_cond_sum`, `Papers.arxiv_2402_10246.randomWinProb_rec` |
| Abstract, Section 2 Eqs. `(3)`–`(10)`, derangements & limit, Section 3 | `Papers/arxiv_2402_10246/GeneratingFunction.lean` | `Papers.arxiv_2402_10246.randomWinGenFun`, `Papers.arxiv_2402_10246.sub_one_mul_deriv_randomWinGenFun`, `Papers.arxiv_2402_10246.randomWinGenFun_eq_div`, `Papers.arxiv_2402_10246.randomWinGenFun_eq_cauchy_tsum`, `Papers.arxiv_2402_10246.randomWinProb_eq_one_sub_altSum`, `Papers.arxiv_2402_10246.deterministicWinProb_eq_numDerangements_div_factorial`, `Papers.arxiv_2402_10246.deterministicWinProb_card_eq_uniformMeasure_derangements`, `Papers.arxiv_2402_10246.tendsto_deterministicWinProb_atTop` |
| Section 2.1 (Alternative Solution), Eqs. `(11)`–`(14)` & small-$n$ checks | `Papers/arxiv_2402_10246/AlternativeSolution.lean` | `Papers.arxiv_2402_10246.randomWinDiff`, `Papers.arxiv_2402_10246.randomWinDiff_rec`, `Papers.arxiv_2402_10246.randomWinDiff_eq_neg_one_pow_div_factorial`, `Papers.arxiv_2402_10246.randomWinProb_eq_zero_add_sum_randomWinDiff`, `Papers.arxiv_2402_10246.randomWinProb_eq_one_sub_altSum_of_diff`, `Papers.arxiv_2402_10246.exists_pileGameLaw_three_benchmark` |
| Paper umbrella | `Papers/arxiv_2402_10246.lean` | Re-exports `Game`, `GeneratingFunction`, and `AlternativeSolution` |

# Bootstrap Percolation on a Generalized Hamming Cube (`arXiv:2412.20982v4`)

Formalization of Fengxing Zhu, *"Bootstrap percolation on a generalized Hamming cube"*
(`arXiv:2412.20982v4`, `main.tex`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s. All definitions, lemmas, and theorems in Sections 1–5 (including Theorem `\label{thm:r=2}`,
all seven parts of Theorem `\label{thm:max-set}` in Equations `(1)–(7)`, and Lemma
`\label{lemma: lower bound}`) hold as stated and are formalized in full, while two families of
asymptotic statements in `arXiv:2412.20982v4` require repair:

1. The four asymptotic lower bounds in Theorem `\label{thm: min-set}` (`main.tex:254–264`,
   Equations `(8)–(11)`, proved at `main.tex:1324–1334`; originally Corollary `(25)–(28)` in
   `v1`) do not hold as published; formal disproofs, unbounded counterexample families, and proved
   sharp repairs `(8')–(11')` are formalized and detailed below.
2. In Theorem `\label{thm: r=3}` (`main.tex:219–231`) and the two Section 4.2 critical-window /
   Poisson convergence lemmas (`main.tex:1084–1089`, `1123–1125`), `main.tex` misplaces
   $\binom{2k}{k}$ into the denominator, writing Poisson mean $\frac{c^3}{6\binom{2k}{k}(2k)!k!}$
   instead of the value $\frac{c^3\binom{2k}{k}}{6(2k)!k!} = \frac{c^3}{6(k!)^3}$ implied by the
   paper's triple count; formal disproofs of the published `v4` denominator statements and sharp
   proofs of the repaired statements are formalized in `CritProbThreeLimit.lean`.

## Source & Attribution

- **Title**: *Bootstrap percolation on a generalized Hamming cube*
- **Author(s)**: Fengxing Zhu
- **Copyright**: Copyright © 2026 Fengxing Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20982 (`arXiv:2412.20982v4`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Canonical shared carriers**: Uses `SimpleGraph.hypercubeGraph`, `SimpleGraph.graphPower`,
  `SimpleGraph.neighborBootstrapStep` / `IsNeighborPercolating` / `neighborPercolationNum`,
  `Subcube`, `TauCeti.hammingBall` / `hammingSphere` / `sphere_packing_bound`,
  `ProbabilityTheory.bernoulliHomMeasure` / `setBer` / `poissonMeasure` / `TendstoInDistribution`,
  and `ProbabilityTheory.factorialMoment` / `jansonMean` / `jansonDelta`.
- **Non-vacuity**:
  - `Papers.arxiv_2412_20982.nonvacuity_crit_seq_two` and
    `Papers.arxiv_2412_20982.nonvacuity_crit_seq_three` construct explicit `unitInterval`
    probability sequences matching the critical scalings $c 2^{-n/2} n^{-k}$ and
    $c 2^{-n/3} n^{-k}$ for all sufficiently large $n$.
  - `Papers.arxiv_2412_20982.nonvacuity_lemma_lower_bound` exhibits an explicit non-degenerate
    ($2 \le n'$, $2 \le r < 2^n$) standing-hypothesis witness for Lemma
    `\label{lemma: lower bound}`.
  - `Papers.arxiv_2412_20982.nonvacuity_repaired_corollary_part25` through
    `Papers.arxiv_2412_20982.nonvacuity_repaired_corollary_part28` exhibit explicit
    standing-hypothesis witnesses with $2 \le r < 2^n$ for all four repaired lower bounds.
- **Section 6 (Discussion and open problems)**: `main.tex:1364–1395` poses two open research
  questions for future work (large-$r$ lower bounds on $m(Q_{n,k}, r)$ via Bollobás weak saturation
  and Eq. `(31)`, and $r \ge 4$ critical probabilities); all definitions, lemmas, theorems, and
  remarks of the paper appear in Sections 1–5.

## Formalization Notes

### 1. Theorem `\label{thm: min-set}`, Equations `(8)–(11)` (`main.tex:254–264`, `1324–1334`, `arXiv:2412.20982v4`)

The four asymptotic lower bounds in Theorem `\label{thm: min-set}` (`main.tex:254–264`, Equations
`(8)–(11)`, proved at `main.tex:1324–1334`; originally Corollary `(25)–(28)` in `v1`) fail as
published under their stated hypotheses due to missing upper bounds on $r$ (needed so $n' \le n$),
a spurious factor of $2$ in `(8)`, $\exp(\cdot)$ written in place of $2^{\cdot}$ in `(10)–(11)`,
constant/floor inaccuracies, and Vandermonde over-simplification when $n' = \Theta(n)$ (note that
`v4` restored the missing exponent `^\ell` inside $2^{\sqrt{2cr^\ell}}$ in `(8)`, but all four
bounds remain false as stated):

1. **Theorem `\label{thm: min-set}`, Equation `(8)` (`\label{eq:k=2}`, `main.tex:258`, `1325`)**:
   - *Published `v4` claim*: For sufficiently large $n$ and $0 < \delta, \ell, c < 1$, if $k = 2$ and
     $$r \ge n^{\frac{2}{2-\ell}} \left(\frac{\sqrt{2c}}{2(1-c)}\right)^{\frac{2}{2-\ell}},$$
     then $m(Q_{n,2}, r) \ge \delta 2^{\sqrt{2cr^\ell}}$.
   - *Discrepancies*:
     1. No upper bound on $r$ (specifically $r \le (n^2/(2c))^{1/\ell}$, ensuring $n' \le n$) is imposed; taking $r = n^5 < 2^n$ falsifies `v4` Equation `(8)` (`Papers.arxiv_2412_20982.counterexample_cor25_with_pow_l` and `Papers.arxiv_2412_20982.disproof_thm_min_set_part8`).
     2. In the proof (`main.tex:1325`), replacing $\sqrt{2cr^\ell} + \frac{(1-c)r^{1-\ell/2}}{\sqrt{2c}}$ by $\frac{2(1-c)r^{1-\ell/2}}{\sqrt{2c}}$ goes in the wrong direction when absorbing $n'$ into a lower bound on $r$, introducing a spurious factor of $2$ in the denominator of $\frac{\sqrt{2c}}{2(1-c)}$; enforcing $n' n \le (1-c)r$ directly for all $n' \le \sqrt{2cr^\ell}$ requires $r \ge \left(\frac{\sqrt{2c}}{1-c}\, n\right)^{\frac{2}{2-\ell}}$ and floor rounding in $n'$.
   - *Counterexample & disproof*: `Papers.arxiv_2412_20982.counterexample_cor25_with_pow_l` ([CorollaryDisproofs.lean](Papers/arxiv_2412_20982/CorollaryDisproofs.lean)) and `Papers.arxiv_2412_20982.disproof_thm_min_set_part8` ([CorollaryDisproofs.lean](Papers/arxiv_2412_20982/CorollaryDisproofs.lean)). For any $N$, taking $n = \max(N, 23)$, $r = n^5$ ($2 \le r < 2^n$), and $c = \ell = \delta = \frac{1}{2}$ satisfies the published threshold of `(8)`, yet $m(Q_{n,2}, r) \le 2^n < \frac{1}{2}\, 2^{n^{5/4}} = \delta 2^{\sqrt{2cr^\ell}}$.
   - *Repaired statement (`(8')`)*: `Papers.arxiv_2412_20982.repaired_corollary_part25` ([MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean)) proves
     $$m(Q_{n,2}, r) \ge \delta \, 2^{\lfloor \sqrt{2cr^\ell + 1/4} - 1/2 \rfloor}$$
     for $\left(\frac{\sqrt{2c}}{1-c}\, n\right)^{\frac{2}{2-\ell}} \le r \le \left(\frac{n^2}{2c}\right)^{1/\ell}$ (non-vacuity verified in `Papers.arxiv_2412_20982.nonvacuity_repaired_corollary_part25`).

2. **Theorem `\label{thm: min-set}`, Equation `(9)` (`\label{eq: k=2,l=1}`, `main.tex:259`, `1327`)**:
   - *Published `v4` claim*: For sufficiently large $n$ and $0 < \delta, c < 1$, if $k = 2$ and
     $$r \ge \frac{n^2}{\left(\sqrt{2c} + \frac{1-c}{\sqrt{2c}}\right)^2},$$
     then $m(Q_{n,2}, r) \ge \delta 2^{\sqrt{2cr}}$.
   - *Discrepancies*:
     1. No upper bound $r \le \frac{n^2}{2c}$ (needed for $n' \le n$) is stated.
     2. Dropping the floor $\lfloor \sqrt{2cr + 1/4} - 1/2 \rfloor$ loses up to $1$ in $n'$, requiring $(n+2)^2$ in place of $n^2$ in the lower threshold so $(n - n')n' \le (1-c)r$ holds cleanly across floor rounding.
   - *Counterexample & disproof*: `Papers.arxiv_2412_20982.counterexample_cor26` ([MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean)) and `Papers.arxiv_2412_20982.disproof_thm_min_set_part9` ([CorollaryDisproofs.lean](Papers/arxiv_2412_20982/CorollaryDisproofs.lean)). For any $N$, taking $n = \max(N, 17)$, $r = n^4$ ($2 \le r < 2^n$), and $c = \delta = \frac{1}{2}$ satisfies the published threshold while $m(Q_{n,2}, r) \le 2^n < \frac{1}{2}\, 2^{n^2} = \delta 2^{\sqrt{2cr}}$.
   - *Repaired statement (`(9')`)*: `Papers.arxiv_2412_20982.repaired_corollary_part26` ([MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean)) imposes
     $$\frac{(n+2)^2}{\left(\sqrt{2c} + \frac{1-c}{\sqrt{2c}}\right)^2} \le r \le \frac{n^2}{2c}$$
     and proves $m(Q_{n,2}, r) \ge \delta \, 2^{\lfloor \sqrt{2cr + 1/4} - 1/2 \rfloor}$ (non-vacuity verified in `Papers.arxiv_2412_20982.nonvacuity_repaired_corollary_part26`).

3. **Theorem `\label{thm: min-set}`, Equation `(10)` (`\label{eq: k>=3,l<1}`, `main.tex:260`, `1329–1330`)**:
   - *Published `v4` claim*: For sufficiently large $n$, $k \ge 3$, and $0 < \delta, \ell, c < 1$, if
     $$r \ge n^{\frac{k(k-1)}{k-\ell}} \left(\frac{e}{k-1}\right)^{\frac{(k-1)k}{k-\ell}} \left(\frac{c}{2}\right)^{\frac{k}{k(k-\ell)}\frac{1}{1-c}},$$
     then $m(Q_{n,k}, r) \ge \delta \exp\!\left(r^{\ell/k}\frac{k}{e}\left(\frac{c}{k}\right)^{1/k}\right)$.
   - *Discrepancies*:
     1. Uses base $e$ ($\exp(\cdot)$) rather than base $2$ ($2^{\lfloor \cdot \rfloor}$), inflating the bound past $2^n$ even for $r < 2^n$.
     2. Lacks the upper bound $r \le ((en/k)^k / c)^{1/\ell}$ needed for $n' \le n$ and drops floor rounding $\lfloor (k/e) (c r^\ell)^{1/k} \rfloor$.
     3. Inside the exponent, writes $(c/k)^{1/k}$ (while `main.tex:1329` writes $(c/2)^{1/k}$), whereas $\sum_{i=1}^k \binom{n'}{i} \le (en'/k)^k$ gives the sharper factor $c^{1/k}$.
     4. In the lower threshold, places $1/(1-c)$ as an exponent on $(c/2)$ instead of a linear denominator factor $(1-c)$, drops $k/e$, and relies on the insufficient estimate $2\binom{n-n'}{k-1}n' \le (1-c)r$ (`main.tex:1330`), which undercounts $\sum_{i=1}^{k-1}\sum_{j=1}^{k-i}\binom{n'}{j}\binom{n-n'}{i}$ when $n' = \Theta(n)$; replacing $(e/(k-1))^{k-1}$ by $4$ via the uniform bound $\le 4 n' n^{k-1}$ (`sum_choose_vandermonde_bound`) yields a valid threshold with constant $4 k c^{1/k} / (e(1-c))$.
   - *Counterexample & disproof*: `Papers.arxiv_2412_20982.counterexample_cor27` ([MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean)) and `Papers.arxiv_2412_20982.disproof_thm_min_set_part10` ([CorollaryDisproofs.lean](Papers/arxiv_2412_20982/CorollaryDisproofs.lean)). For any $N$, taking $m = N + 22$, $n = 6m + 1$, $r = 2^{6m}$ ($2 \le r < 2^n$), $k = 3$, and $c = \ell = \delta = \frac{1}{2}$ satisfies the published threshold while $\frac{1}{2}\exp\!\left(r^{1/6}\frac{3}{e}(1/6)^{1/3}\right) > 2^n \ge m(Q_{n,3}, r)$.
   - *Repaired statement (`(10')`)*: `Papers.arxiv_2412_20982.repaired_corollary_part27` ([MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean)) proves
     $$m(Q_{n,k}, r) \ge \delta \, 2^{\lfloor (k/e) (c r^\ell)^{1/k} \rfloor}$$
     for
     $$\left(\frac{4 k c^{1/k}}{e (1-c)}\, n^{k-1}\right)^{\frac{k}{k-\ell}} \le r \le \left(\frac{(e n / k)^k}{c}\right)^{1/\ell}$$
     (non-vacuity verified in `Papers.arxiv_2412_20982.nonvacuity_repaired_corollary_part27`).

4. **Theorem `\label{thm: min-set}`, Equation `(11)` (`\label{eq: k>=3}`, `main.tex:261`, `1332`)**:
   - *Published `v4` claim*: For sufficiently large $n$, $k \ge 3$, and $0 < \delta, c < 1$, if
     $$r \ge n^k \left(\frac{2}{1-c}\left(\frac{e}{k-1}\right)^{k-1}\left(\frac{c}{2}\right)^{1/k}\frac{k}{e}\right)^{\frac{k}{k-1}},$$
     then $m(Q_{n,k}, r) \ge \delta \exp\!\left(r^{1/k}\frac{k}{e}\left(\frac{c}{2}\right)^{1/k}\right)$.
   - *Discrepancies*:
     1. Uses base $e$ ($\exp(\cdot)$) rather than base $2$ ($2^{\lfloor \cdot \rfloor}$) and drops floor rounding.
     2. Writes $(c/2)^{1/k}$ in the exponent whereas $\sum_{i=1}^k \binom{n'}{i} \le (en'/k)^k$ yields the sharper factor $c^{1/k}$.
     3. Lacks the upper bound $r \le (en/k)^k / c$ needed for $n' \le n$; furthermore, the published lower threshold already exceeds $(en/k)^k / c$ (for instance, at $k = 3$ and $c = 1/2$, the published threshold is $\approx 11.64\, n^3 > 1.49\, n^3 \approx (en/3)^3/(1/2)$), leaving no range where $n' \le n$ without restricting to an upper near-full subcube band $((1-\eta)en/k)^k/c \le r \le (en/k)^k/c$ where $n - n' \le 2\eta n$ keeps the Vandermonde sum at most $4(n - n')n^{k-1} \le (1-c)r$ (`sum_choose_vandermonde_near_full`).
   - *Counterexample & disproof*: `Papers.arxiv_2412_20982.counterexample_cor28` ([MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean)) and `Papers.arxiv_2412_20982.disproof_thm_min_set_part11` ([CorollaryDisproofs.lean](Papers/arxiv_2412_20982/CorollaryDisproofs.lean)). For any $N$, taking $n = \max(N, 20)$, $r = 12 n^3$ ($2 \le r < 2^n$), $k = 3$, and $c = \delta = \frac{1}{2}$ satisfies the published threshold while $m(Q_{n,3}, r) \le 2^n < \frac{1}{2}\exp\!\left(r^{1/3}\frac{3}{e}(1/4)^{1/3}\right)$.
   - *Repaired statement (`(11')`)*: `Papers.arxiv_2412_20982.repaired_corollary_part28` ([MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean)) proves
     $$m(Q_{n,k}, r) \ge \delta \, 2^{\lfloor (k/e) (c r)^{1/k} \rfloor}$$
     on the valid upper band $\left((1-\eta)\frac{en}{k}\right)^k / c \le r \le (en/k)^k / c$, where $\eta = \min\!\left(\frac{1}{2k}, \frac{1-c}{16c}\left(\frac{e}{k}\right)^k\right)$ (asymptotic non-vacuity verified in `Papers.arxiv_2412_20982.nonvacuity_repaired_corollary_part28`).

### 2. Theorem `\label{thm: r=3}` and Section 4.2 Critical-Window / Poisson Limits (`main.tex:219–231`, `1084–1174`, `arXiv:2412.20982v4`)

- *Published `v4` claim*: At $r = 3$, $k \ge 2$, and $p = c 2^{-n/3} n^{-k}$ ($c > 0$), Theorem `\label{thm: r=3}` (`main.tex:227`, `230`) and the two Section 4.2 lemmas (`main.tex:1084–1089`, `1123–1125`) assert that the percolation probability converges to $1 - \exp\!\left(-\frac{c^3}{6\binom{2k}{k}(2k)!k!}\right)$ and the number of close infected unordered triples converges in distribution to $\mathrm{Poisson}\!\left(\frac{c^3}{6\binom{2k}{k}(2k)!k!}\right)$.
- *Discrepancy*: The paper's own asymptotic count of unordered triples $(x, y, z)$ with pairwise Hamming distance $\le 2k$ (`main.tex:1099`, `1148`) is $\frac{1}{6} 2^n \binom{n}{2k}\binom{2k}{k}\binom{n-2k}{k}(1+o(1))$, where $\binom{n}{2k}\binom{2k}{k}\binom{n-2k}{k} = \frac{n^{3k}}{(2k)! k!} \binom{2k}{k} (1 + o(1))$ has $\binom{2k}{k}$ in the **numerator**, not the denominator (`Papers.arxiv_2412_20982.tendsto_card_goodTriples_div`, `Papers.arxiv_2412_20982.critThreeMean_eq`). Multiplying by $p^3 = c^3 2^{-n} n^{-3k}$ therefore yields the exact limiting mean
  $$\frac{c^3 \binom{2k}{k}}{6 (2k)! k!} = \frac{c^3}{6 (k!)^3},$$
  which strictly differs from $\frac{c^3}{6\binom{2k}{k}(2k)!k!}$ for all $k \ge 2$, $c > 0$ (`Papers.arxiv_2412_20982.critThreeMean_ne_published`).
- *Refutations & sharp repairs*: `CritProbThreeLimit.lean` proves formal standard-Lean-axiom refutations of the published `v4` statements (`Papers.arxiv_2412_20982.disproof_lemma_r_eq_3_crit_published`, `Papers.arxiv_2412_20982.disproof_lemma_r_eq_3_poisson_published`, `Papers.arxiv_2412_20982.disproof_thm_r_eq_3_published`) together with complete proofs of the sharp repaired statements (`Papers.arxiv_2412_20982.lemma_percolationProb_three_crit_repaired`, `Papers.arxiv_2412_20982.lemma_goodTripleCount_poisson_repaired`, `Papers.arxiv_2412_20982.thm_r_eq_3_repaired`).

### 3. Minor Notation and Internal Proof Corrections

- In `\eqref{eq:p2k}` (`main.tex:704`), $p_c(Q_{n,k}, 3)$ is printed as a clear display typo for $p_c(Q_{n,2}, 3)$, matching the lemma heading `\label{thm:k=2}` and the subsequent Remark (`main.tex:760–763`).
- Several small proof-level typographical slips in `main.tex`—specifically the infection order in `\label{lemma:triangle}` Case 9 (`main.tex:693–698`), coordinate/distance typos in `\label{lemmaV2}` Cases 2.1–3.2.7 (`main.tex:813–1022`), and dropping distance-$1$ neighbors / layer indices in the small-$r$ argument of `\label{thm:max-set}` (`\eqref{eq:8-n}`, `main.tex:1209–1236`)—are repaired inside our Lean proofs without affecting those theorem statements.
- Equations `(1)` (`\label{eq:2-6}`, $3 \le n$) and `(6)` (`\label{eq:>15}`, $r < 2^n$) include the natural graph-order threshold bounds needed so $r$ does not exceed $|V(Q_{n,2})| = 2^n$ (and note `v4` lowered the threshold in `(6)` from $r > 15$ to $r \ge 7$, formalized in `lt_neighborPercolationNum_qnk_two`).

## Refuted Key Results

- Theorem 4, Equation 8 (main.tex:258), `arXiv:2412.20982v4`: refuted by `Papers.arxiv_2412_20982.disproof_thm_min_set_part8` and `Papers.arxiv_2412_20982.counterexample_cor25_with_pow_l`; sharp repair `(8')` proved in `Papers.arxiv_2412_20982.repaired_corollary_part25`.
- Theorem 4, Equation 9 (main.tex:259), `arXiv:2412.20982v4`: refuted by `Papers.arxiv_2412_20982.disproof_thm_min_set_part9` and `Papers.arxiv_2412_20982.counterexample_cor26`; sharp repair `(9')` proved in `Papers.arxiv_2412_20982.repaired_corollary_part26`.
- Theorem 4, Equation 10 (main.tex:260), `arXiv:2412.20982v4`: refuted by `Papers.arxiv_2412_20982.disproof_thm_min_set_part10` and `Papers.arxiv_2412_20982.counterexample_cor27`; sharp repair `(10')` proved in `Papers.arxiv_2412_20982.repaired_corollary_part27`.
- Theorem 4, Equation 11 (main.tex:261), `arXiv:2412.20982v4`: refuted by `Papers.arxiv_2412_20982.disproof_thm_min_set_part11` and `Papers.arxiv_2412_20982.counterexample_cor28`; sharp repair `(11')` proved in `Papers.arxiv_2412_20982.repaired_corollary_part28`.
- Theorem 2 (main.tex:219), `arXiv:2412.20982v4`: published formula with $\binom{2k}{k}$ in the denominator refuted by `Papers.arxiv_2412_20982.disproof_thm_r_eq_3_published`; sharp repair with mean $\frac{c^3}{6(k!)^3}$ proved in `Papers.arxiv_2412_20982.thm_r_eq_3_repaired`.
- Section 4.2 critical-window limit Lemma (main.tex:1084), `arXiv:2412.20982v4`: published denominator formula refuted by `Papers.arxiv_2412_20982.disproof_lemma_r_eq_3_crit_published`; sharp repair proved in `Papers.arxiv_2412_20982.lemma_percolationProb_three_crit_repaired`.
- Section 4.2 Poisson limit Lemma (main.tex:1123), `arXiv:2412.20982v4`: published denominator formula refuted by `Papers.arxiv_2412_20982.disproof_lemma_r_eq_3_poisson_published`; sharp repair proved in `Papers.arxiv_2412_20982.lemma_goodTripleCount_poisson_repaired`.

Every definition, lemma, and theorem in Sections 1–5 (including Theorem 1 `\label{thm:r=2}`, Theorem 3 `\label{thm:max-set}`, and Lemma `\label{lemma: lower bound}`) is formalized in full alongside the refutations and sharp repairs documented in `## Formalization Notes`; no downstream results are omitted.

## Module Map

| Module | Contents |
| --- | --- |
| [Papers/arxiv_2412_20982.lean](Papers/arxiv_2412_20982/) | Public root re-export module |
| [Defs.lean](Papers/arxiv_2412_20982/Defs.lean) | $Q_{n,k}$ (`qnkGraph`), bootstrap dynamics, random model (`percolationProb`, `critProb`), symmetries, obstructions, `\label{lemma:subcube}` |
| [ProbTools.lean](Papers/arxiv_2412_20982/ProbTools.lean) | FKG, Janson, factorial moments, and Poisson criteria |
| [CritProbTwo.lean](Papers/arxiv_2412_20982/CritProbTwo.lean) | `\label{lemma15}`, 2-neighbor structural lemma, and `\label{lemma:r=2}` |
| [CritProbTwoLimit.lean](Papers/arxiv_2412_20982/CritProbTwoLimit.lean) | Critical-window limit, Poisson convergence, 0-1 laws, and full `\label{thm:r=2}` |
| [TriangleCases.lean](Papers/arxiv_2412_20982/TriangleCases.lean) | `\label{lemma:triangle}` ($k = 2$) and `\label{lemmaV2}` ($k \ge 3$) |
| [CritProbThree.lean](Papers/arxiv_2412_20982/CritProbThree.lean) | `\label{thm:k=2}`, Remark, and unnumbered $r \ge 4$ obstruction lemma |
| [CritProbThreeLimit.lean](Papers/arxiv_2412_20982/CritProbThreeLimit.lean) | Repaired critical-window limit, Poisson convergence, 0-1 laws, and `v4` denominator refutations |
| [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) | `\label{lemma3}` and `\label{thm:max-set}` (Equations `(1)–(7)`, `\label{eq:2-6}`–`\label{eq:>3}`) |
| [MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean) | `\label{lemma: lower bound}`, repaired `(8')–(11')`, and counterexamples to `(9)–(11)` |
| [CorollaryDisproofs.lean](Papers/arxiv_2412_20982/CorollaryDisproofs.lean) | Formal negations `disproof_thm_min_set_part8`–`11`, `counterexample_cor25_with_pow_l`, and non-vacuity witnesses |

## Statement Inventory

| Source Item (`main.tex`, `arXiv:2412.20982v4`) | Lean Declaration (`Papers.arxiv_2412_20982`) | Module |
| --- | --- | --- |
| Graph $Q_{n,k}$, $r$-process, $p_c(Q_{n,k}, r)$ (Sec. 1, L152–200) | `qnkGraph`, `percolationEvent`, `percolationProb`, `critProb` | [Defs.lean](Papers/arxiv_2412_20982/Defs.lean) |
| Theorem `\label{thm:r=2}` (L204–216) | `thm_r_eq_2` | [CritProbTwoLimit.lean](Papers/arxiv_2412_20982/CritProbTwoLimit.lean) |
| Theorem `\label{thm: r=3}` (L219–231; repaired + published disproof) | `thm_r_eq_3_repaired`, `disproof_thm_r_eq_3_published` | [CritProbThreeLimit.lean](Papers/arxiv_2412_20982/CritProbThreeLimit.lean) |
| Lemma `\label{lemma:subcube}` (L301–314) | `percolate_of_subcube`, `percolate_of_prefix_subcube` | [Defs.lean](Papers/arxiv_2412_20982/Defs.lean) |
| Lemma `\label{lemma15}` (L319–324) | `second_moment_asymptotic` | [CritProbTwo.lean](Papers/arxiv_2412_20982/CritProbTwo.lean) |
| Lemma `\label{lemma: FKG}` (L343–346) | `lemma_fkg_upper`, `lemma_fkg_lower`, `lemma_fkg_biInter_lower` | [ProbTools.lean](Papers/arxiv_2412_20982/ProbTools.lean) |
| Lemma `\label{lemma: Janson}` (L350–362) | `lemma_janson`, `lemma_janson_bernoulliHomMeasure` | [ProbTools.lean](Papers/arxiv_2412_20982/ProbTools.lean) |
| Theorem `\label{thm:random graphs}` & Remark `\label{rmk:random graphs}` (L367–396) | `thm_random_graphs_poisson`, `rmk_random_graphs_factorial`, `factorialMoment_sum_indicator_eq_inj`, `tendsto_probReal_eq_poissonMeasure_of_factorialMoment` | [ProbTools.lean](Papers/arxiv_2412_20982/ProbTools.lean) |
| Structural lemma + Lemma `\label{lemma:r=2}` (L407–501) | `isNeighborPercolating_two_iff_exists_dist_le`, `lemma_critProb_two` | [CritProbTwo.lean](Papers/arxiv_2412_20982/CritProbTwo.lean) |
| Critical-window & Poisson lemmas ($r = 2$, L504–590) | `lemma_percolationProb_two_crit`, `lemma_goodPairCount_poisson`, `percolationProb_two_tendsto_one_of_supercrit`, `percolationProb_two_tendsto_zero_of_subcrit` | [CritProbTwoLimit.lean](Papers/arxiv_2412_20982/CritProbTwoLimit.lean) |
| Lemma `\label{lemma:triangle}` (L602–698) | `isNeighborPercolating_three_k_two_iff` | [TriangleCases.lean](Papers/arxiv_2412_20982/TriangleCases.lean) |
| Lemma `\label{thm:k=2}` & Remark (L703–763) | `thm_critProb_three_k_two` | [CritProbThree.lean](Papers/arxiv_2412_20982/CritProbThree.lean) |
| Lemma `\label{lemmaV2}` (L767–1022) | `isNeighborPercolating_three_iff` | [TriangleCases.lean](Papers/arxiv_2412_20982/TriangleCases.lean) |
| Lemma `\label{thm: k>=2}` (L1026–1081) | `thm_critProb_three_ge_three`, `thm_critProb_three` | [CritProbThree.lean](Papers/arxiv_2412_20982/CritProbThree.lean) |
| Critical-window & Poisson lemmas ($r = 3$, L1084–1174; repaired + disproofs) | `lemma_percolationProb_three_crit_repaired`, `lemma_goodTripleCount_poisson_repaired`, `percolationProb_three_tendsto_one_of_supercrit`, `percolationProb_three_tendsto_zero_of_subcrit`, `disproof_lemma_r_eq_3_crit_published`, `disproof_lemma_r_eq_3_poisson_published` | [CritProbThreeLimit.lean](Papers/arxiv_2412_20982/CritProbThreeLimit.lean) |
| Unnumbered Lemma ($r \ge 4$, L1178–1197) | `exists_good_tuple_not_isNeighborPercolating_of_four_le` | [CritProbThree.lean](Papers/arxiv_2412_20982/CritProbThree.lean) |
| Theorem `\label{thm:max-set}` Eq. `(1)` (`\label{eq:2-6}`, L243) | `neighborPercolationNum_qnk_two_eq_of_le_six` | [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) |
| Theorem `\label{thm:max-set}` Eq. `(2)` (`\label{eq:8-n}`, L244, L1203–1223) | `neighborPercolationNum_qnk_two_le_choose` | [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) |
| Theorem `\label{thm:max-set}` Eq. `(3)` (`\label{eq:>n}`, L245, L1225–1236) | `neighborPercolationNum_qnk_two_le_choose_succ` | [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) |
| Theorem `\label{thm:max-set}` Eq. `(4)` (`\label{eq: r=cn}`, L246, L1238–1250) | `neighborPercolationNum_le_sum_choose_of_le`, `neighborPercolationNum_le_sum_choose_of_mul` | [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) |
| Theorem `\label{thm:max-set}` Eq. `(5)` (`\label{eq: r less}`, L247, L1250) | `neighborPercolationNum_le_sum_choose_of_le_div` | [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) |
| Theorem `\label{thm:max-set}` Eq. `(6)` (`\label{eq:>15}`, $r \ge 7$, L248, L1282–1286) | `lt_neighborPercolationNum_qnk_two` | [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) |
| Theorem `\label{thm:max-set}` Eq. `(7)` (`\label{eq:>3}`, L249, L1288–1292) | `neighborPercolationNum_eq_of_three_le_of_le`, `eventually_neighborPercolationNum_eq_of_three_le` | [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) |
| Theorem `\label{thm:max-set}` (combined, L241–252) | `thm_max_set` | [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) |
| Lemma `\label{lemma3}` (L1254–1266) | `neighborPercolationNum_eq_of_le_two_mul` | [MinPercolatingUpper.lean](Papers/arxiv_2412_20982/MinPercolatingUpper.lean) |
| Lemma `\label{lemma: lower bound}` (L1296–1320) | `theorem_lower_bound_of_le`, `lemma_lower_bound`, `nonvacuity_lemma_lower_bound` | [MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean), [CorollaryDisproofs.lean](Papers/arxiv_2412_20982/CorollaryDisproofs.lean) |
| Theorem `\label{thm: min-set}` Eq. `(8)–(11)` repaired (`(8')–(11')`, L254–264, L1324–1334) | `repaired_corollary_part25`–`repaired_corollary_part28`, `nonvacuity_repaired_corollary_part25`–`nonvacuity_repaired_corollary_part28` | [MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean), [CorollaryDisproofs.lean](Papers/arxiv_2412_20982/CorollaryDisproofs.lean) |
| Theorem `\label{thm: min-set}` Eq. `(8)–(11)` counterexamples & refutations | `counterexample_cor25_with_pow_l`, `counterexample_cor26`, `counterexample_cor27`, `counterexample_cor28`, `disproof_thm_min_set_part8`–`disproof_thm_min_set_part11` | [MinPercolatingLower.lean](Papers/arxiv_2412_20982/MinPercolatingLower.lean), [CorollaryDisproofs.lean](Papers/arxiv_2412_20982/CorollaryDisproofs.lean) |

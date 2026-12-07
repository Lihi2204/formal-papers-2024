# Traveling Waves in Bistable Reaction-Diffusion Cellular Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Špale and Petr Stehlík, *Traveling waves in Bistable
Reaction-Diffusion Cellular Automata* (`arXiv:2412.17441v1`).

## Formalization Notes

All references below are to the compiled LaTeX source
`paper.tex` (Daniel Špale and Petr Stehlík, *Traveling waves in
Bistable Reaction-Diffusion Cellular Automata*, `arXiv:2412.17441v1`, submitted 2024-12-23).
Each item records a mathematical discrepancy in the compiled statement, a compiling Lean
counterexample on the paper's actual cellular automaton carriers satisfying all standing
assumptions, and the sharp amended theorem formalized in `Papers/arxiv-2412.17441/`.

---

### 1. Lemma 5.3 (lines 977–994) — Missing parity/flux inequality in Part 1 and asymmetric hypothesis in Part 2

#### Part 1 (`1 < a < K/2`, `h_\delta(K, 0) = a`)

- **Compiled source**: `paper.tex`, lines 978–979 and 986 (`arXiv:2412.17441v1`). The statement
  assumes `1 < a < K/2` and `h_\delta(K, 0) = a`, and the proof (line 986) asserts that
  `h_\delta(K, 0) = a` implies `h_\delta(K, a) > \lfloor a/2 \rfloor`.
- **Note**: When `K = 2a + 1` and `a` is even (i.e., `K = 4m + 1` and `a = 2m` for
  `m \ge 1`), we have `K - a = 2m + 1`, so `h_\delta(K, 0) = \min(\delta, 2m) = a` for all
  `\delta \ge a`, while `h_\delta(K, a) = \min(\delta, m) = m = \lfloor a/2 \rfloor`. Consequently,
  the middle entry `a - \lfloor a/2 \rfloor + h_\delta(K, a)` of `F(w)` equals `a` rather than
  exceeding `a`, so `F(w)` becomes a pinned profile instead of advancing after a second step.
- **Lean counterexample**: `Papers.arxiv_2412_17441.lemma_sufHigherOrder_left_counterexample` in
  `Papers/arxiv_2412_17441/HigherOrder.lean` shows that for `a = 2`, `K = 5`, and `\delta = 2`
  (satisfying `2 \le a \le K - 2`, `1 < a < K/2`, `IsBistableReaction 2 5 (maximalReaction 2 5)`,
  and `diffFlux 2 5 0 = 2`), the profile `w = (..., 0, 0, 2, 3, 5, 5, ...)` is not a
  `(-1, 2)`-traveling wave.
- **Formalized statement**: `Papers.arxiv_2412_17441.sufHigherOrder_left_repaired` (and its equivalent
  parity form `Papers.arxiv_2412_17441.sufHigherOrder_left_of_not_even_boundary`) restores the
  hypothesis `\lfloor a/2 \rfloor < h_\delta(K, a)` (equivalently `\neg (K = 2a + 1 \land \mathrm{Even}\ a)`,
  proven equivalent in `Papers.arxiv_2412_17441.diffFlux_gt_half_iff`).

#### Part 2 (`K/2 < a < K - 1`, `h_\delta(K, 0) = a`)

- **Compiled source**: `paper.tex`, lines 981–982 (`arXiv:2412.17441v1`). The statement assumes
  `K/2 < a < K - 1` and `h_\delta(K, 0) = a`.
- **Note**: Because `h_\delta(K, 0) = \min(\delta, \lfloor K/2 \rfloor) \le K/2 < a`, the
  stated hypothesis `h_\delta(K, 0) = a` cannot be satisfied for any `\delta`, `a`, `K` with
  `K/2 < a`. By complement duality (`a \leftrightarrow K - a`), the intended symmetric condition is
  `h_\delta(K, 0) = K - a`; even under `h_\delta(K, 0) = K - a`, the dual boundary case
  `K = 4m + 1`, `a = 2m + 1` fails unless `\lfloor (K - a)/2 \rfloor < h_\delta(a, 0)` holds.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_17441.lemma_sufHigherOrder_right_hyp_vacuous` proves
    `K < 2 * a \to diffFlux \delta K 0 \ne a` for all `\delta`.
  - `Papers.arxiv_2412_17441.lemma_sufHigherOrder_right_counterexample` shows that for `a = 3`,
    `K = 5`, and `\delta = 2` (satisfying `K/2 < a < K - 1` and `diffFlux 2 5 0 = K - a`), the
    profile `w = (..., 0, 0, 2, 3, 5, 5, ...)` is not a `(1, 2)`-traveling wave.
- **Formalized statement**: `Papers.arxiv_2412_17441.sufHigherOrder_right_repaired` (and
  `Papers.arxiv_2412_17441.sufHigherOrder_right_of_not_even_boundary`) proves existence of the
  `(1, 2)`-traveling wave under `h_\delta(K, 0) = K - a` and
  `\lfloor (K - a)/2 \rfloor < h_\delta(a, 0)` (equivalently
  `\neg (2a = K + 1 \land \mathrm{Even}\ (K - a))`).

---

### 2. Corollary 5.4 (line 1012) — Asymmetric condition `\delta = a` in Case 3(a)

- **Compiled source**: `paper.tex`, lines 1010–1014 (`arXiv:2412.17441v1`). Case 3 assumes
  `a \notin \{\lfloor K/2 \rfloor, \lceil K/2 \rceil\}` and asserts in Case 3(a) that if
  `\delta = a`, then a higher-order `(\pm 1, 2)`-traveling wave exists.
- **Note**: Unlike Cases 1, 2(a), 2(b), and 3(b) — which use `\min\{a - 1, K - a - 1\}`,
  `\min\{a, K - a\}`, and `\min\{a + 1, K - a + 1\}` — Case 3(a) writes `\delta = a` instead of
  `\delta = \min\{a, K - a\}`. When `a > K/2`, `\delta = a` falls in Case 3(b) (`\delta \ge K - a + 1`),
  where moving right traveling waves exist and no `(\pm 1, 2)`-traveling wave need exist at all,
  while the parameter value `\delta = K - a` is omitted.
- **Lean counterexample**: `Papers.arxiv_2412_17441.charMaximal_case3a_counterexample` in
  `Papers/arxiv_2412_17441/HigherOrder.lean` proves that for `a = 6`, `K = 8`, and `\delta = 6`
  (satisfying `2 \le a \le K - 2`, `a \notin \{\lfloor 8/2 \rfloor, \lceil 8/2 \rceil\} = \{4\}`,
  and `\delta = a`), no monotone wave profile `w` of any core length `N` forms a `(-1, 2)`- or
  `(1, 2)`-traveling wave for `maximalReaction 6 8`.
- **Formalized statement**: `Papers.arxiv_2412_17441.char_maximalReaction` replaces `\delta = a` in
  Case 3(a) with `\delta = \min\{a, K - a\}`, yielding a complete classification over all
  `2 \le a \le K - 2` and `\delta \ge 1`.

---

### 3. Theorem 6.1 (lines 1107–1130) — Missing nonnegativity condition in Part 1 and odd-`K` middle thresholds in Part 2

#### Part 1 (`\lambda < \underline{\lambda}` without `0 \le \lambda`)

- **Compiled source**: `paper.tex`, lines 1085–1091 and 1110 (`arXiv:2412.17441v1`). Eq. (6.1)
  introduces `\lambda \in \mathbb{R}` and states that it satisfies Eq. (2.4), and Theorem 6.1(1)
  asserts that there exists `\underline{\lambda} > 0` such that no moving traveling wave exists
  for all `\lambda < \underline{\lambda}` and all `\delta > 0`.
- **Note**: Eq. (6.1) satisfies the bistable reaction axioms Eq. (2.4) on `[0, K]` if and only if
  `\lambda > 0` (`Papers.arxiv_2412_17441.isBistableReaction_truncatedPolyReaction_iff`). For
  negative `\lambda`, moving traveling waves can exist even when all values of Eq. (6.1) on
  `[0, K]` remain inside `[0, K]`.
- **Lean counterexample**: `Papers.arxiv_2412_17441.counterexample_truncatedPoly_part1_neg_lambda`
  in `Papers/arxiv_2412_17441/TruncatedPoly.lean` shows that for `a = 6`, `K = 8`,
  `\lambda = -1/8` (which is `< \underline{\lambda}` for every `\underline{\lambda} > 0`), and
  `\delta = 4`, every value of `truncatedPolyInt 6 8 (-1/8)` on `[0, 8]` lies in `[0, 8]`, and
  `w = (..., 0, 0, 4, 4, 8, 8, ...)` is a moving left traveling wave (`c = -1`).
- **Formalized statement**: `Papers.arxiv_2412_17441.truncatedPoly_no_moving_of_small_lambda` proves
  nonexistence of moving traveling waves for all `0 \le \lambda < \underline{\lambda}` (hence in
  particular for all bistable `0 < \lambda < \underline{\lambda}`) and all `\delta`.

#### Part 2 (`a \ne K/2` when `K` is odd)

- **Compiled source**: `paper.tex`, lines 1111, 1125–1130, and 1148 (`arXiv:2412.17441v1`).
  Theorem 6.1(2) (and the second qualitative conclusion on line 1148) asserts that whenever
  `a \ne K/2`, there exist `\overline{\lambda} > 0` and `\overline{\delta} > 0` such that a moving
  traveling wave exists for all `\lambda > \overline{\lambda}` and all `\delta > \overline{\delta}`.
- **Note**: When `K` is odd and `a \in \{\lfloor K/2 \rfloor, \lceil K/2 \rceil\}`, the
  condition `a \ne K/2` holds in `\mathbb{R}`, yet both integer intervals `(a, K/2] \cap \mathbb{Z}`
  and `[K/2, a) \cap \mathbb{Z}` are empty. By Theorems 3.6 and 3.7, no moving traveling wave can
  exist for any bistable reaction (in particular for `truncatedPolyReaction a K \lambda` with any
  `\lambda > 0`) and any `\delta`. In the proof on line 1125, the choice `p = a + 1` satisfies
  `p \le K/2` only when `2(a + 1) \le K`.
- **Lean counterexample**: `Papers.arxiv_2412_17441.counterexample_truncatedPoly_part2_odd_K` in
  `Papers/arxiv_2412_17441/TruncatedPoly.lean` (and the general lemma
  `Papers.arxiv_2412_17441.truncatedPoly_no_moving_of_odd_middle`) shows that for `a = 2` and `K = 5`
  (satisfying `2 \le a \le K - 2` and `(2 : \mathbb{R}) \ne 5/2`), no moving traveling wave exists
  for any `\lambda > 0` and any `\delta`, giving a counterexample to the existence of `\overline{\lambda} > 0` and
  `\overline{\delta} > 0`.
- **Formalized statement**: `Papers.arxiv_2412_17441.truncatedPoly_exists_moving_of_large_lambda` (and
  `Papers.arxiv_2412_17441.truncatedPoly_uniform_large_lambda_exists_moving`) replaces `a \ne K/2`
  with the sharp hypothesis `a \notin \{\lfloor K/2 \rfloor, \lceil K/2 \rceil\}` (in natural
  division, `a \ne K / 2 \land a \ne (K + 1) / 2`).

---

### 4. Minor notation and proof-level remarks

- **Section 2, Eq. (2.2)**: The codomain of `h_\delta` is written as `\mathbb{N}_0`, whereas its
  piecewise definition takes signed integer values in `[-\delta, \delta] \cap \mathbb{Z}`; the
  formalization defines `diffFlux` with codomain `ℤ`.
- **Section 3, Eq. (3.1)–(3.4)**: The text after Eq. (3.1) writes `c \in \mathbb{N}`, while
  Eq. (3.4) and the subsequent classification into left (`c < 0`), right (`c > 0`), and pinned
  (`c = 0`) waves use `c \in \mathbb{Z}`; the formalization types the wave speed as `c : ℤ`.
- **Section 3, Lemma 3.3 proof**: The final displayed line repeats `f(\tilde{w}_{N-n+1})` in both
  flux terms instead of `f(\tilde{w}_{N-n-1})` and `f(\tilde{w}_{N-n+1})`; the lemma statement is
  unaffected.
- **Section 3, Theorem 3.6 proof**: The final estimate for `w_{n+1} \le K` assumes
  `h_\delta(f(w_n), f(w_{n-1})) = 0` and `h_\delta(f(w_n + 1), f(w_n)) = 0`, which can fail (for
  instance in Example 3.8); `w_{n+1} \le K` already holds by choosing `w_{n+1} \in [w_n, K]_\mathbb{Z}`,
  so the theorem statement holds as written.
- **Section 5, Example 5.2**: The opening prose and caption write `(1, 2)`-wave, while the
  computation and closing text identify `c = -1`, `m = 2`, and `\gamma = -1/2`; the formalization
  proves `c = -1`, `m = 2`, and `\gamma = -1/2`.
- **Section 5, Example 5.5**: Line 1061 writes `\delta \ge \{a, K - a\}` omitting `\min`; the
  matching condition from Corollary 5.4 Case 2(a) is `\delta \ge \min\{a, K - a\}`.

## Source & Attribution

- **Title**: Traveling waves in Bistable Reaction-Diffusion Cellular Automata
- **Author(s)**: Daniel Špale, Petr Stehlík
- **Copyright**: Copyright © 2024 Daniel Špale, Petr Stehlík (retained by the authors under the
  source license)
- **Source**: [https://arxiv.org/abs/2412.17441](https://arxiv.org/abs/2412.17441)
  (`arXiv:2412.17441v1`, submitted 2024-12-23; compiled source in
  `paper.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind (see
  Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2412.17441.lean`,
  `Papers/arxiv_2412_17441/*.lean`, `README.md`, and
  `## Formalization Notes`) is an AI-generated adapted work translating the definitions,
  statements, examples, and proofs of the preprint into Lean 4, including sharp repairs and
  counterexamples for boundary and symmetry discrepancies noted in `## Formalization Notes`. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formal mathematical definitions, lemmas, theorems, corollaries, examples,
  remarks, and analytical conclusions in Sections 2–6 of `paper.tex`
  are formalized on genuine two-sided cellular automaton carriers (`ℤ → ℕ`, built over
  `PaperLib.Dynamics.CellularAutomaton.Basic`'s `Dynamics.twoSidedCA`). The empirical 50-trial
  random-initial-condition numerical simulation plots shown in Figure 7 (Section 6) are numerical
  illustrations rather than formal statements and are not formalized.
- **Statement discrepancies**: Three mathematical discrepancies in Sections 5 and 6 of
  `arXiv:2412.17441v1` (Lemma 5.3, Corollary 5.4 Case 3(a), and Theorem 6.1) are documented in
  `## Formalization Notes` with compiling Lean counterexamples and sharp amended theorems.

## Module Structure

All declarations live in namespace `Papers.arxiv_2412_17441` and are re-exported by
`Papers/arxiv_2412_17441.lean`:

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_17441/Basic.lean` | Section 2, Section 3 & 5 defs | Signed diffusion flux `diffFlux`, local diffusion `localDiffusion`, radius-`1` diffusion CA `diffusionCA`, bistable reaction predicate `IsBistableReaction`, reaction-diffusion CA `rdcaMap` (continuity, shift commutation, `[0, K]` invariance), `dualReaction`, `maximalReaction`, `IsWaveProfile`, `waveCore`, `IsWaveEquation`, traveling wave predicates, and `IsHigherOrderWave` / `higherOrderSpeed`. |
| `Papers/arxiv_2412_17441/MovingWaves.lean` | Section 3 | Nonexistence of fast waves (Lemma 3.1), complement duality (Lemma 3.2), spatial reversal (Lemma 3.3), radial wave expansion (Example 3.4), necessary bounds on `w 1` (Lemma 3.5), constructive iff characterizations for left and right traveling waves (Theorems 3.6 and 3.7), and the 4-wave multiplicity example (Example 3.8). |
| `Papers/arxiv_2412_17441/PinnedWaves.lean` | Section 4 | Nonexistence example at `K = 7, a = 3, δ = 3` (Example 4.1), pinned wave existence and moving-wave nonexistence for `δ = 1` (Lemma 4.2), telescoping-sum characterization (Lemma 4.3), core boundary estimates (Corollary 4.4), strict monotonicity of pinned cores (Lemma 4.5), core-length bound `N ≤ 2δ + 2` (Corollary 4.6), and sharpness at `δ = 1`. |
| `Papers/arxiv_2412_17441/HigherOrder.lean` | Section 5 | Complement duality for iterated RDCA maps and higher-order waves, the `(-1, 2)`-wave example at `K = 7, a = 3, δ ≥ 3` (Example 5.2), repaired sufficient conditions and counterexamples for `(±1, 2)`-waves (Lemma 5.3), repaired 3-regime classification and counterexample for `maximalReaction` (Corollary 5.4), and the `K = 7, 8, 9` regime witnesses (Example 5.5). |
| `Papers/arxiv_2412_17441/TruncatedPoly.lean` | Section 6 | Truncated polynomial reaction Eq. (6.1), monotonicity for `0 ≤ λ`, exact bistability iff `0 < λ`, amended threshold theorems and counterexamples for small and large `λ` (Theorem 6.1), and the four qualitative parameter-space conclusions (including the `K = 20, λ = 1/50` gap witness). |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2412_17441'
lake exe module-system PaperLib Papers
```

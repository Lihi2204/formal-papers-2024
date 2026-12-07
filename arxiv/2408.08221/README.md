# Intersection Problems and a Correlation Inequality for Integer Sequences (`arXiv:2408.08221`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Frankl and Andrey Kupavskii, *Intersection Problems and a
Correlation Inequality for Integer Sequences*, `arXiv:2408.08221`.

## Formalization Notes

Source paper: Peter Frankl and Andrey Kupavskii, *Intersection Problems and a Correlation
Inequality for Integer Sequences*, `arXiv:2408.08221`
(https://arxiv.org/abs/2408.08221; DOI: https://doi.org/10.1137/24m168550x;
*SIAM Journal on Discrete Mathematics*).

The notes below record three statement and proof-step discrepancies in the compiled source
`main.tex` (`arXiv:2408.08221`), together with compiling
counterexamples on the paper's intended combinatorial carriers in
`Papers/arxiv_2408_08221/ErrataProofs.lean` and the amended formulations proved under standard
Lean axioms.

---

### 1. Section 3 (`s = 2` Claim Proof, `main.tex` lines 198–200): `X₁ ∩ X₂ ≠ ∅` vs. `X₁ ∩ X₂ = ∅`

- **Compiled location**: `main.tex`, lines 198–200 (inside the
  proof of the Section 3 Claim `\lim_{n \to \infty} p(n, 2, (t_1, t_2)) = 1 / 4`, lines 192–201).
- **Note**: Line 198 introduces coordinate subsets $X_1, X_2 \subset [n]$ with
  printed condition $X_1 \cap X_2 \ne \emptyset$ and $|X_1| = n_1$, $|X_2| = n_2$, and line 200
  asserts that for fixed $t_i \ge 1$ and $n_i \to \infty$,
  $|\mathcal{K}(X_1, X_2, \vec{t})| = (\frac{1}{2} + o(1))^2 2^n$. As printed with
  $X_1 \cap X_2 \ne \emptyset$, choosing $X_1 = X_2 = [n]$ satisfies $X_1 \cap X_2 = [n] \ne
  \emptyset$ with $n_1 = n_2 = n \to \infty$, yet every sequence $y \in 2^{[n]}$ would need strictly
  more than $n / 2$ coordinates equal to $1$ and strictly more than $n / 2$ coordinates equal to
  $2$, so $\mathcal{K}([n], [n], \vec{t}) = \emptyset$. The intended condition (matching line 209)
  is disjointness $X_1 \cap X_2 = \emptyset$.
- **Compiling counterexample**:
  `Papers.arxiv_2408_08221.exists_counterexample_kFamily_nonempty_inter`
  (`Papers/arxiv_2408_08221/ErrataProofs.lean`).
- **Formalized statement**: `Papers.arxiv_2408_08221.tendsto_card_franklBinaryFamily_div_two_pow`
  (`Papers/arxiv_2408_08221/CaseTwo.lean`) proves the asymptotic formula
  $|\mathcal{K}(X_1, X_2, \vec{t})| / 2^n \to 1 / 4$ as $|X_1|, |X_2| \to \infty$ under
  `Disjoint X₁ X₂` ($X_1 \cap X_2 = \emptyset$), and
  `Papers.arxiv_2408_08221.tendsto_pMax_two_atTop` proves the Claim
  $\lim_{n \to \infty} p(n, 2, (t_1, t_2)) = 1 / 4$ unchanged.

---

### 2. Section 4 (`\mathcal{L}(X)` Concentration Remark, `main.tex` lines 218–220): Finite-Sample Exponent Domain

- **Compiled location**: `main.tex`, lines 218–220.
- **Note**: For $s \ge 3$ and $X \subset [n]$ with $|X| \equiv t \pmod 2$, the
  text states that for $|X| > (\frac{1}{s} + \epsilon) n$ with constant $\epsilon > 0$,
  $|\mathcal{L}(X)| / s^n \to 0$ as $n \to \infty$, and adds that this ratio is at most
  $e^{-2 \epsilon^2 n / s^2}$. While the asymptotic vanishing $|\mathcal{L}(X)| / s^n \to 0$ holds
  unconditionally, the finite-sample bound $e^{-2 \epsilon^2 n / s^2}$ compares the empirical count
  of letter $1$ on $X$ against threshold $\frac{1}{2}|X|$ (mean $\frac{1}{s}|X|$, deviation
  $\frac{s - 2}{2 s}|X|$) rather than a deviation proportional to $\epsilon n / s$. When $\epsilon$
  is close to $1 - \frac{1}{s}$ (for example $s = 3$, $n = 101$, $t = 1$, $X = [101]$, and
  $\epsilon = \frac{33}{50}$, where $(\frac{1}{3} + \frac{33}{50}) \cdot 101 < 101$), we have
  $e^{-2 \epsilon^2 n / s^2} < e^{-9}$, whereas $|\mathcal{L}(X)| / 3^{101} \ge
  \binom{101}{51} 2^{50} / 3^{101} > e^{-9}$.
- **Compiling counterexample**:
  `Papers.arxiv_2408_08221.exists_counterexample_lFamily_chernoff`
  (`Papers/arxiv_2408_08221/ErrataProofs.lean`).
- **Amended formulations**: `Papers/arxiv_2408_08221/WeightedGeneral.lean` proves:
  1. the unconditional Hoeffding bound
     `Papers.arxiv_2408_08221.card_lFamily_div_pow_le_exp`:
     $|\mathcal{L}(X)| / s^n \le \exp(-|X|(s - 2)^2 / (2 s^2))$;
  2. the unconditional asymptotic limit
     `Papers.arxiv_2408_08221.tendsto_card_lFamily_div_pow_zero`:
     $|\mathcal{L}(X_n)| / s^n \to 0$ whenever $|X_n| > (\frac{1}{s} + \epsilon) n$ eventually; and
  3. the sharp conditional bound
     `Papers.arxiv_2408_08221.card_lFamily_div_pow_le_exp_eps` (under
     $2 \epsilon^2 n \le |X|(s - 2)^2 / 2$) together with the explicit $\epsilon$-range corollary
     `Papers.arxiv_2408_08221.card_lFamily_div_pow_le_exp_eps_of_le` (under
     $0 \le \epsilon \le \frac{s - 2}{2\sqrt{s}}$ and $|X| \ge (\frac{1}{s} + \epsilon) n$).

---

### 3. Section 4 (`\label{thmmain2}`, `main.tex` lines 252–255): Clamped Ahlswede–Khachatrian Shift Index and Linear Sufficient Condition

- **Compiled location**: `main.tex`, Theorem `\label{thmmain2}`,
  lines 252–255.
- **Note**: Theorem `\label{thmmain2}` assumes $n \ge s \ge 3$, nonnegative
  integers $t_1, \ldots, t_s$, and
  $$\sum_{i=1}^s \Bigl(t_i + 2\Bigl\lceil \frac{t_i - s + 1}{s - 2}\Bigr\rceil\Bigr) \le n
    \quad\text{(which is implied by }\sum_{i=1}^s t_i \le \frac{s - 2}{s} n + s\text{)},$$
  and concludes $|\mathcal{G}| / s^n = \prod_{i=1}^s w(n, t_i, 1 / s)$ for a maximum-size
  $(t_1, \ldots, t_s)$-intersecting family $\mathcal{G} \subset [s]^n$. Two boundary issues arise in
  the printed condition:
  1. **Unclamped negative ceilings for small $t_i$**: When $t_i \le s - 1$, the optimal
     $(1 / s)$-biased Ahlswede–Khachatrian shift index is $r_i = 0$, whereas the unclamped integer
     ceiling $\lceil (t_i - s + 1) / (s - 2) \rceil$ can be negative and cancel positive block
     lengths of other coordinates. At $s = 3$, $n = 6$, $t = (3, 1, 1)$, both the unclamped ceiling
     sum ($3 \le 6$) and the parenthetical linear inequality ($5 \le 5$) hold, yet
     $\prod_{i=1}^3 w(6, t_i, 1 / 3) = \frac{11}{243} \cdot \frac{1}{3} \cdot \frac{1}{3} =
     \frac{11}{3^7}$, which cannot equal $|\mathcal{G}| / 3^6$ for any integer $|\mathcal{G}|$
     because $3 \nmid 11$ (here the clamped block-length sum is $5 + 1 + 1 = 7 > 6$).
  2. **Additive $+ s$ term in the parenthetical linear bound**: Even when $t_i \ge s$ for every
     $i \in [s]$ (so all ceilings are positive), each ceiling rounding adds up to
     $2 \cdot \frac{s - 3}{s - 2}$ rather than $-1$. At $s = 5$, $n = 34$, $t = (5, 5, 5, 5, 5)$,
     we have $\sum_{i=1}^5 t_i = 25 \le \frac{3}{5} \cdot 34 + 5 = 25.4$, yet both the clamped and
     unclamped block-length sums equal $5 \cdot (5 + 2 \cdot 1) = 35 > 34$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2408_08221.exists_counterexample_thmmain2_unclamped_ceil`
    (`Papers/arxiv_2408_08221/ErrataProofs.lean`);
  - `Papers.arxiv_2408_08221.exists_counterexample_thmmain2_parenthetical_large_t`
    (`Papers/arxiv_2408_08221/ErrataProofs.lean`).
- **Amended formulations**: Using the nonnegatively clamped optimal shift index
  $r_i = \mathrm{akShiftIdx}(s, t_i) = \max\bigl(0, \lceil \frac{t_i - s + 1}{s - 2} \rceil\bigr)$
  (`Finset.akShiftIdx` in `PaperLib/Combinatorics/SetFamily/WeightedIntersection/Defs.lean`),
  `Papers/arxiv_2408_08221/WeightedGeneral.lean` proves:
  1. `Papers.arxiv_2408_08221.pMax_eq_prod_weightedTInterMax` and
     `Papers.arxiv_2408_08221.card_div_pow_eq_prod_weightedTInterMax_of_max` under the clamped
     block-fit condition $\sum_{i=1}^s (t_i + 2\,\mathrm{akShiftIdx}(s, t_i)) \le n$; and
  2. `Papers.arxiv_2408_08221.sum_add_two_mul_akShiftIdx_le_of_sum_le`,
     `Papers.arxiv_2408_08221.pMax_eq_prod_weightedTInterMax_of_sum_le`, and
     `Papers.arxiv_2408_08221.card_div_pow_eq_prod_weightedTInterMax_of_sum_le` under the
     corrected linear sufficient condition $\sum_{i=1}^s t_i \le \frac{s - 2}{s} n$.

## Source & Attribution

- **Title**: *Intersection Problems and a Correlation Inequality for Integer Sequences*
- **Author(s)**: Peter Frankl, Andrey Kupavskii
- **Copyright**: Copyright © 2025 Peter Frankl, Andrey Kupavskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08221 (`arXiv:2408.08221v1`); DOI: https://doi.org/10.1137/24m168550x; SIAM Journal on Discrete Mathematics (Rank #105)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open Conjecture**: Frankl's (1977) binary $(t_1, t_2)$-intersecting sequence conjecture
  (Section 3) is formalized as the `Prop` predicate
  `Finset.FranklBinarySequenceConjectureAt` / `Finset.FranklBinarySequenceConjecture` in
  `PaperLib/Combinatorics/SetFamily/SequenceIntersection.lean`. Conditional consequences pass
  `Finset.FranklBinarySequenceConjectureAt n t₁ t₂` as an explicit hypothesis binder, while the
  maximizer parity/sum structure (`#Xᵢ ≡ tᵢ (mod 2)`, `#X₁ + #X₂ ∈ {n, n - 1}`), the asymptotic
  limit $\lim_{n \to \infty} p(n, 2, (t_1, t_2)) = 1 / 4$, the small-codimension cases
  $q = n - t_1 - t_2 \in \{0, 1\}$, the $(1, 1)$ case, and the Katona equivalence for $(t, 0)$
  and $(0, t)$ are proved under standard Lean axioms. Brief historical literature remarks in
  Section 3 mentioning $\min\{t_1, t_2\} = 1$, $q \in \{2, 3\}$, and $n > (q + 1)^3$ / $q = 4$
  are prose survey notes outside the paper's proved claims.
- **Statement Discrepancies**: Three minor boundary/typo discrepancies in `main.tex` (the printed
  $X_1 \cap X_2 \ne \emptyset$ condition on line 198 where disjointness $X_1 \cap X_2 = \emptyset$
  is intended; the finite-sample exponent domain in the Section 4 $\mathcal{L}(X)$ concentration
  remark on line 220; and nonnegatively clamped Ahlswede–Khachatrian shift indices
  $r_i = \max(0, \lceil (t_i - s + 1)/(s - 2)\rceil)$ together with the linear sufficient
  condition $\sum_i t_i \le \frac{s - 2}{s} n$ in Theorem `\label{thmmain2}`) are documented in
  `## Formalization Notes` alongside compiling counterexamples in `ErrataProofs.lean` and sharp
  amended theorems in `CaseTwo.lean` and `WeightedGeneral.lean`.

## Module Map

All paper-specific declarations reside inside `namespace Papers.arxiv_2408_08221` and are
exported through [`Papers/arxiv_2408_08221.lean`](Papers/arxiv_2408_08221/):

| Module | Contents (`main.tex`) |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2408_08221/Defs.lean) | Tuple meet (`wordMeet`), coordinate match/letter sets, $t$-intersecting and $\vec{t}$-intersecting families (`IsTupleTIntersecting`, `IsTupleIntersecting`, `IsWordTIntersecting`), $n$-partite bridges, and $<_P$ / $P$-completeness (`WordLtP`, `IsPComplete`) (lines 74–84, 109–113, 126–130). |
| [`Correlation.lean`](Papers/arxiv_2408_08221/Correlation.lean) | $P$-complete closures (`pCompleteClosure`), the correlation inequality for $P$- and $Q$-complete families (`\label{thm2}`, `\eqref{eq5}`), Kleitman–Harris specialization, extremal density `pMax`, and the Splitting Lemma (`\eqref{eq6}`) (lines 131–182). |
| [`ClassicalBounds.lean`](Papers/arxiv_2408_08221/ClassicalBounds.lean) | Deza–Frankl (`\label{thmold1}`, `\eqref{eq1}`), Frankl–Füredi (`\label{thmold2}`, `\eqref{eq2}`), Daykin–Lovász / Seymour (`\label{thmold3}`, `\eqref{eq3}`), and single-letter density `pMax_single_eq_inv_pow` (lines 86–108, 184). |
| [`MainTheorem.lean`](Papers/arxiv_2408_08221/MainTheorem.lean) | Sub-alphabet extremal theorem $|\mathcal{F}| \le s^{n - \sum_i t_i}$ (`\label{thmmain}`, `\eqref{eq4}`), iterated suffix splitting chain, disjoint-block coordinate-fixing construction, and sharpness (lines 117–122, 184–186). |
| [`CaseTwo.lean`](Papers/arxiv_2408_08221/CaseTwo.lean) | Binary case $s = 2$: $\lim_{n \to \infty} p(n, 2, (t_1, t_2)) = 1 / 4$, Frankl's binary sequence conjecture bridge, maximizer parity/sum structure, $q \in \{0, 1\}$ and $(1, 1)$ evaluations, and Katona equivalence for $(t, 0)$ and $(0, t)$ (lines 189–214). |
| [`WeightedGeneral.lean`](Papers/arxiv_2408_08221/WeightedGeneral.lean) | General case $s \ge 3$: construction $\mathcal{L}(X)$ (`lFamily`) and Hoeffding concentration, coordinate projection $\mathcal{P}_i(\mathcal{G})$ (`letterSupportFamily`), Filmus's weighted $t$-intersection bound, and the repaired exact weighted product theorem (lines 215–264). |
| [`ErrataProofs.lean`](Papers/arxiv_2408_08221/ErrataProofs.lean) | Compiling counterexamples on genuine sequence carriers for the three discrepancies documented in `## Formalization Notes`. |

### Supporting `PaperLib` Modules Added

- `PaperLib/Combinatorics/SetFamily/WeightedIntersection/Defs.lean`: Ahlswede–Khachatrian shift
  families `Finset.akFamily`, exact-support $p$-biased measures `Finset.akMeasure`, discrete
  weighted extremal maximum `Finset.weightedTInterMax`, and optimal $(1 / s)$-biased shift index
  `Finset.akShiftIdx`.
- `PaperLib/Combinatorics/SetFamily/WeightedIntersection/Basic.lean`: Proof of Filmus's
  weighted complete $t$-intersection theorem
  (`Finset.pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting`) under standard Lean axioms.
- `PaperLib/Combinatorics/SetFamily/SequenceIntersection.lean`: Frankl's binary $(t_1, t_2)$
  sequence construction `Finset.franklBinaryFamily`, extremal maximum `Finset.franklBinaryMax`,
  open conjecture predicates `Finset.FranklBinarySequenceConjectureAt` and
  `Finset.FranklBinarySequenceConjecture`, and base cases $q \in \{0, 1\}$ and $(1, 1)$.

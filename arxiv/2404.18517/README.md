# Distributions of Statistics on Separable Permutations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang**, *Distributions of statistics on separable permutations* (`arXiv:2404.18517v1`).

## Formalization Notes

Source: Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang, *Distributions of statistics on separable permutations*, `arXiv:2404.18517v1` (`main.tex`).

### 1. Argument Ordering of $E$ in the Reducible Term of Theorem 9

- **Source location**: `arXiv:2404.18517v1`, Section 1.3, Theorem 9 (`main.tex` lines 317–320).
- **Note**: Theorem 9 writes the four-statistic generating function on reducible separable permutations as $E(t, x, y, v)\,S(t, x, u, v)$, and correspondingly writes $S(t, x, y, u, v) = x y u v t + E(t, x, y, u)\,S(t, y, u, v) + E(t, x, y, v)\,S(t, x, u, v)$.
  In Section 2.6 (`main.tex` line 563), this reducible summand is derived as $S(t, x, u, v)\,I(t, x, y, v)$, where $I(t, x, y, v) = I(t, 1, 1, x, y, 1, v)$ records $(\mathrm{lmax}, \mathrm{rmax}, \mathrm{rmin})$ with variables $(x, y, v)$ on irreducible separable permutations.
  By Theorem 8 (`main.tex` line 310), $E(t, z_1, z_2, z_3)$ gives the irreducible distribution of the ordered triple $(\mathrm{rmax}, \mathrm{rmin}, \mathrm{lmax})$, so substituting $(z_1, z_2, z_3) = (y, v, x)$ gives $I(t, x, y, v) = E(t, y, v, x) = E(t, y, x, v)$ rather than $E(t, x, y, v)$ (since $E(t, z_1, z_2, z_3)$ in Section 1.3 has $z_1^2 z_2 z_3$ in its numerator and is not symmetric between $z_1$ and $z_2$).
  At length $n = 3$, the paper's own series expansions (`main.tex` lines 571 and 582) yield $[t^3](S - I) = x^3 y u v^3 + x^2 y u^2 v^2 + x^2 y^2 u v^2$ (coming from $123, 213, 132$), which evaluates to $16$ at $(x, y, u, v) = (2, 1, 1, 1)$, whereas $[t^3]\bigl(E(t, x, y, v)\,S(t, x, u, v)\bigr) = x^3 y u v^3 + x^2 y u^2 v^2 + x^3 y u v^2$, which evaluates to $20$ at $(2, 1, 1, 1)$.
- **Counterexample in Lean**: `Papers.arxiv_2404_18517.fourRecord_unadjusted_reducible_discrepancy` and `Papers.arxiv_2404_18517.fourRecord_unadjusted_total_discrepancy` in `Papers/arxiv_2404_18517/HigherExtrema.lean`.
- **Amended statement in Lean**: `Papers.arxiv_2404_18517.redFourRecordSeries_eq`, `Papers.arxiv_2404_18517.redFourRecordSeries_eq_swap`, `Papers.arxiv_2404_18517.sepFourRecordSeries_eq`, and `Papers.arxiv_2404_18517.sepFourRecordSeries_eq_field` in `Papers/arxiv_2404_18517/HigherExtrema.lean` (while the irreducible formula $I(t, x, y, u, v) = x y u v t + E(t, x, y, u)\,S(t, y, u, v)$ holds as stated in `Papers.arxiv_2404_18517.irrFourRecordSeries_eq`).

### 2. Length-$1$ Boundary Term $\mp z t$ in Table 1

- **Source location**: `arXiv:2404.18517v1`, Section 1.3, Table 1 (`main.tex` lines 255–268), referenced by Theorem 5.
- **Note**: By definition (`main.tex` line 63), the unique permutation $1$ of length $1$ is irreducible and there are zero reducible permutations of length $1$.
  For $\mathrm{stat} \in \{\mathrm{rmax}, \mathrm{lmin}\}$, the irreducible and reducible generating series are $\frac{S^2(t, z)}{1 + S(t, z)} + z t$ and $\frac{S(t, z)}{1 + S(t, z)} - z t$, matching Table 1.
  Passing to $\mathrm{stat} \in \{\mathrm{lmax}, \mathrm{rmin}\}$ under reversal or complement applies the shift transformation of Section 2 ($I \mapsto I - z t$ for reducible and $R \mapsto R + z t$ for irreducible), giving $\frac{S^2(t, z)}{1 + S(t, z)}$ on reducible separable permutations and $\frac{S(t, z)}{1 + S(t, z)}$ on irreducible separable permutations.
  This matches entry $(n, k) = (1, 1) \mapsto 1$ in Table 5 (`main.tex` line 634).
  Table 1 records the unshifted expressions $\frac{S^2(t, z)}{1 + S(t, z)} + z t$ and $\frac{S(t, z)}{1 + S(t, z)} - z t$ for $\{\mathrm{lmax}, \mathrm{rmin}\}$ as well, which have $t^1$-coefficients $z \ne 0$ (reducible) and $0 \ne z$ (irreducible), while agreeing with the true series for all $n \ge 2$.
- **Counterexample in Lean**: `Papers.arxiv_2404_18517.table1_reducible_lmax_discrepancy_rat`, `Papers.arxiv_2404_18517.table1_reducible_lmax_discrepancy`, `Papers.arxiv_2404_18517.table1_irreducible_lmax_discrepancy_rat`, and `Papers.arxiv_2404_18517.table1_irreducible_lmax_discrepancy` in `Papers/arxiv_2404_18517/ExtremaDistributions.lean`.
- **Amended statement in Lean**: `Papers.arxiv_2404_18517.statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_invOfUnit`, `Papers.arxiv_2404_18517.statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_inv`, `Papers.arxiv_2404_18517.statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_invOfUnit`, and `Papers.arxiv_2404_18517.statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_inv`, together with $n \ge 2$ coefficient agreement `Papers.arxiv_2404_18517.coeff_statTupleGenSeries_redSeparable_singleton_lmax_rmin_eq_table1` and `Papers.arxiv_2404_18517.coeff_statTupleGenSeries_irrSeparable_singleton_lmax_rmin_eq_table1`, in `Papers/arxiv_2404_18517/ExtremaDistributions.lean`.

### 3. Length-$1$ Boundary Term $\mp t z_1 z_2$ in Table 2

- **Source location**: `arXiv:2404.18517v1`, Section 1.3, Table 2 (`main.tex` lines 325–338), referenced by Theorem 7.
- **Note**: For $(\mathrm{rmax}, \mathrm{lmin})$, the irreducible and reducible generating series match Table 2 verbatim.
  Applying the reversal shift transformation of Section 2 to pass to $(\mathrm{lmax}, \mathrm{rmin})$ subtracts $t z_1 z_2$ on reducible separable permutations and adds $t z_1 z_2$ on irreducible separable permutations, giving $\frac{S(t, z_1) I(t, z_2) + t z_1 z_2}{1 - S(t, z_1) I(t, z_2) - t z_1 z_2} - S(t, z_1) I(t, z_2) - t z_1 z_2$ (reducible) and $S(t, z_1) I(t, z_2) + t z_1 z_2$ (irreducible).
  Table 2 omits $\mp t z_1 z_2$ in its $(\mathrm{lmax}, \mathrm{rmin})$ entries, which differ at the $t^1$-coefficient ($z_1 z_2 \ne 0$ vs $0$ on reducible, and $0 \ne z_1 z_2$ on irreducible) and agree for all $n \ge 2$.
- **Counterexample in Lean**: `Papers.arxiv_2404_18517.table2_reducible_lmax_rmin_discrepancy_rat`, `Papers.arxiv_2404_18517.table2_reducible_lmax_rmin_discrepancy`, `Papers.arxiv_2404_18517.table2_irreducible_lmax_rmin_discrepancy_rat`, and `Papers.arxiv_2404_18517.table2_irreducible_lmax_rmin_discrepancy` in `Papers/arxiv_2404_18517/ExtremaDistributions.lean`.
- **Amended statement in Lean**: `Papers.arxiv_2404_18517.statTupleGenSeries_redSeparable_lmax_rmin_eq_invOfUnit`, `Papers.arxiv_2404_18517.statTupleGenSeries_redSeparable_lmax_rmin_eq_inv`, and `Papers.arxiv_2404_18517.statTupleGenSeries_irrSeparable_lmax_rmin_eq`, together with $n \ge 2$ coefficient agreement `Papers.arxiv_2404_18517.coeff_statTupleGenSeries_redSeparable_lmax_rmin_eq_table2` and `Papers.arxiv_2404_18517.coeff_statTupleGenSeries_irrSeparable_lmax_rmin_eq_table2`, in `Papers/arxiv_2404_18517/ExtremaDistributions.lean`.

### 4. Implicit Separability Hypothesis in Remark 2

- **Source location**: `arXiv:2404.18517v1`, Section 1.2, Remark 2 (`main.tex` lines 226–231).
- **Note**: Remark 2 states that if $\pi$ is a permutation of length at least $2$, then $\pi$ is irreducible if and only if $\pi^{-1}$ is irreducible, $r(\pi)$ is reducible, and $c(\pi)$ is reducible. While the equivalence with irreducibility of $\pi^{-1}$ holds for all permutations, the equivalences with reducibility of $r(\pi)$ and $c(\pi)$ require $\pi$ to be separable (which is the class to which Remark 2 is applied in Section 2); for unrestricted permutations of length $\ge 4$, simple permutations such as $\pi = 2413$ satisfy that $\pi = 2413$, $r(\pi) = 3142$, and $c(\pi) = 3142$ are all irreducible.
- **Counterexample in Lean**: `Papers.arxiv_2404_18517.exists_size_ge_two_isSumIrreducible_and_reverse_complement_isSumIrreducible` (witnessed by `PatternPerm.perm2413`) in `Papers/arxiv_2404_18517/FunctionalEquations.lean`.
- **Amended statement in Lean**: `PatternPerm.isSumIrreducible_inv_iff` (all nonempty permutations) and `Papers.arxiv_2404_18517.isSumIrreducible_iff_inv_and_reverse_and_complement_of_isSeparablePerm` (`PatternPerm.isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm`, `PatternPerm.isSumIrreducible_iff_complement_isSumReducible_of_isSeparablePerm` on separable permutations of length $\ge 2$) in `Papers/arxiv_2404_18517/FunctionalEquations.lean`.

### Minor Notational Notes

- In Theorem 8 (`main.tex` lines 308 and 312), the displayed formulas in variables $(t, z_1, z_2, z_3)$ retain the Section 2.5 monomial `xyut` in place of $z_1 z_2 z_3 t$; `HigherExtrema.lean` writes $z_1 z_2 z_3 t$.
- In Table 4 (`main.tex` line 598), the combined irreducible/reducible table prints a single $n = 1$ row `[1]` corresponding to the irreducible count $|\{1\}| = 1$, while the reducible count at $n = 1$ is $0$ (`PatternPerm.redSepStatCount_one`), and both halves coincide for all $n \ge 2$.
- In Table 5 (`main.tex` line 634), the combined irreducible/reducible table likewise prints a single $n = 1$ row `[1]` corresponding to the irreducible count $|\{1\}| = 1$, while the reducible count at $n = 1$ is $0$ (`PatternPerm.redSepStatCount_one`), and both halves coincide for all $n \ge 2$.

## Source & Attribution

- **Title**: Distributions of statistics on separable permutations
- **Authors**: Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang
- **Copyright**: Copyright © 2024 Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2404.18517v1 (`arXiv:2404.18517v1`, submitted 2024-04-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2404_18517/` (and `Papers/arxiv_2404_18517.lean`), together with `README.md`, are an AI-generated formalization adapted from `arXiv:2404.18517v1` by translating and proving its mathematical definitions, functional equations, generating-series theorems, and conjectures in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

- **Proved results (Sections 1–2)**: Every lemma, remark, theorem, generating-function equation, table formula, and initial power-series expansion in Sections 1 and 2 of `arXiv:2404.18517v1` is proved under standard Lean axioms over canonical formal power series (`PowerSeries`, `MvPowerSeries`, and `LaurentSeries`) on nonempty finite permutations (`PatternPerm` and `Equiv.Perm (Fin n)`). Four minor statement and boundary discrepancies in `arXiv:2404.18517v1` are accompanied by compiling counterexamples and sharp amended theorems; see the [Formalization Notes](#formalization-notes) section above.
- **Open conjectures (Section 3)**: Conjectures 1, 2, and 3 are open unimodality conjectures posed by the authors. They are formalized as `Prop` predicates (`PatternPerm.SeparableRecordUnimodalConjecture`, `PatternPerm.IrreducibleSeparableRmaxUnimodalConjecture`, and `PatternPerm.ReducibleSeparableRmaxUnimodalConjecture`) using `IsModeOfFin`, proved unconditionally for all $n \le 8$ alongside exact verification of Tables 3–5, and linked by a conditional tail reduction from Conjecture 3 to Conjecture 1.

## Section-to-Module Mapping

| Paper section (`arXiv:2404.18517v1`) | Lean module(s) | Key formalized content |
|:--- |:--- |:--- |
| Section 1.1 (lines 65–175) | `PaperLib.Combinatorics.PermutationPattern.SkewSum`, `Papers.arxiv_2404_18517.{PowerSeriesSqrt,ExtremaDistributions,Unimodality}` | Direct sum $\oplus$, skew sum $\ominus$, sum/skew-irreducibility, Bose–Buss–Lubiw equivalence with $\{2413, 3142\}$-avoidance, West's large and little Schröder enumerations and radical generating series for $S(t)$ and $I(t)$, example `2165743` |
| Section 1.2, Lemma 1 (lines 176–225) | `PaperLib.Combinatorics.PermutationPattern.{RecordStatistics,SeparableRecord}`, `Papers.arxiv_2404_18517.FunctionalEquations` | Statistics `asc`, `des`, `lmax`, `rmax`, `lmin`, `rmin`, dihedral and inversion symmetries, and the four equidistribution orbits on all and separable permutations |
| Section 1.2, Remark 2 (lines 226–233) | `PaperLib.Combinatorics.PermutationPattern.SeparableRecord`, `Papers.arxiv_2404_18517.FunctionalEquations` | Sum-irreducibility symmetries under inverse, reverse, and complement on separable permutations, plus the non-separable witness `2413` |
| Section 1.3 & Section 2, Theorem 3 (lines 234–240, 340–378) | `Papers.arxiv_2404_18517.FunctionalEquations` | Seven-variable generating series in `PowerSeries R` and `MvPowerSeries (Fin 7) R`, and the master functional equations for $S$ and $I$ |
| Section 2, Theorem 10 (lines 380–396) | `Papers.arxiv_2404_18517.FunctionalEquations` | Both reducible factorizations of $S - I$ via first and last sum-irreducible splits |
| Section 2, Theorem 11 (lines 398–401) | `Papers.arxiv_2404_18517.FunctionalEquations` | Reversal and complement $\mp z_1 \cdots z_m t$ generating-series shift formulas |
| Section 2.1, Theorem 4 (lines 241–246, 402–414) | `Papers.arxiv_2404_18517.FunctionalEquations` | Joint ascent-descent cubic equation for $S(t, p, q)$, rational irreducible formula for $I(t, p, q)$, and Fu–Lin–Zeng descent specialization |
| Section 2.2, Theorem 5 (lines 248–253, 415–429) | `Papers.arxiv_2404_18517.{PowerSeriesSqrt,ExtremaDistributions}` | Nested-radical closed form for $S(t, z)$ in `PowerSeries` and `LaurentSeries` |
| Section 1.3, Table 1 (lines 255–268) | `Papers.arxiv_2404_18517.ExtremaDistributions` | Single-statistic irreducible and reducible distributions, $n \ge 2$ agreement, and $n = 1$ discrepancy witnesses |
| Section 2.3, Theorem 6 (lines 285–289, 430–457) | `Papers.arxiv_2404_18517.ExtremaDistributions` | Paired record distributions in set (2) on all, irreducible, and reducible separable permutations, with initial series expansions |
| Section 2.4, Theorem 7 (lines 291–293, 460–484) | `Papers.arxiv_2404_18517.ExtremaDistributions` | Total paired record distributions for $(\mathrm{rmax}, \mathrm{lmin})$ and $(\mathrm{lmax}, \mathrm{rmin})$, with initial series expansions |
| Section 1.3, Table 2 (lines 325–338) | `Papers.arxiv_2404_18517.ExtremaDistributions` | Irreducible and reducible distributions for $(\mathrm{rmax}, \mathrm{lmin})$ and $(\mathrm{lmax}, \mathrm{rmin})$, $n \ge 2$ agreement, and $n = 1$ discrepancy witnesses |
| Section 2.5, Theorem 8 (lines 295–315, 486–550) | `Papers.arxiv_2404_18517.HigherExtrema` | Auxiliary series $E(t, z_1, z_2, z_3)$ and $A(z_2, z_3)$, three-statistic rational closed forms across all four triples, and initial series expansions |
| Section 2.6, Theorem 9 (lines 317–320, 552–588) | `Papers.arxiv_2404_18517.HigherExtrema` | Four-statistic closed forms for $I$, $R$, and $S$, initial series expansions, and $n = 3$ discrepancy witnesses |
| Section 3, Table 3 (lines 501–527) | `Papers.arxiv_2404_18517.Unimodality` | Combinatorial DP recurrences and exact record count table on separable permutations through $n = 8$ |
| Section 3, Table 4 (lines 592–618) | `Papers.arxiv_2404_18517.Unimodality` | Exact record count table for $\{\mathrm{rmax}, \mathrm{lmin}\}$ (irreducible) and $\{\mathrm{lmax}, \mathrm{rmin}\}$ (reducible) through $n = 8$ |
| Section 3, Table 5 (lines 628–654) | `Papers.arxiv_2404_18517.Unimodality` | Exact record count table for $\{\mathrm{rmax}, \mathrm{lmin}\}$ (reducible) and $\{\mathrm{lmax}, \mathrm{rmin}\}$ (irreducible) through $n = 8$ |
| Section 3, Conjecture 1 (lines 620–621) | `PaperLib.Combinatorics.PermutationPattern.SeparableRecord`, `Papers.arxiv_2404_18517.Unimodality` | Canonical `Prop` definition `PatternPerm.SeparableRecordUnimodalConjecture` and unconditional verification for $3 \le n \le 8$ |
| Section 3, Conjecture 2 (lines 623–624) | `PaperLib.Combinatorics.PermutationPattern.SeparableRecord`, `Papers.arxiv_2404_18517.Unimodality` | Canonical `Prop` definition `PatternPerm.IrreducibleSeparableRmaxUnimodalConjecture`, $n = 4$ plateau, and unconditional verification for $5 \le n \le 8$ |
| Section 3, Conjecture 3 (lines 625–627) | `PaperLib.Combinatorics.PermutationPattern.SeparableRecord`, `Papers.arxiv_2404_18517.Unimodality` | Canonical `Prop` definition `PatternPerm.ReducibleSeparableRmaxUnimodalConjecture`, unconditional verification for $1 \le n \le 8$, and conditional reduction ($k \ge 2$) under Conjecture 1 |

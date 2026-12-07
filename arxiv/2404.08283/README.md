# Farey Fractions with Equal Numerators and the Rank of Unit Fractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2404.08283v1`:

> Rogelio Tomás García, *"Farey fractions with equal numerators and the rank of unit fractions"*,
> `arXiv:2404.08283v1` (2024-04-12; published in *Integers* 24 (2024), #A63).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
Rogelio Tomás García, *"Farey fractions with equal numerators and the rank of unit fractions"*,
`arXiv:2404.08283v1` (2024-04-12).

### 1. Boundary Hypotheses $h > 2$ and $k > 1$ in Section 4, Corollary 4.1

- **Source location**: `main.tex` (`arXiv:2404.08283v1`),
  Section 4, Corollary 4.1, lines 330–345.
- **Statement in `arXiv:2404.08283v1`**: For integers $h, n, k$ with $0 < h < n$,
  $0 < k < 2 n / h - 1$, and $k$ odd,
  $$\mathcal{N}_n^{2 / k}(h) = n \frac{\varphi(h)}{h} - \frac{k}{2}\varphi(h) -
    \sum_{d \mid h} \mu(d)\left\{\frac{n}{d}\right\}.$$
- **Mathematical note**: The proof derives the intermediate expression for
  $\mathcal{N}_n^{2 / (2 k_0 - 1)}(h)$ from Theorem 2.2 together with the
  midpoint count $\varphi(h) / 2$ of Lemma 2.1 (lines 69–71), and then rewrites
  $2 k_0 - 1$ as an odd integer $k$. In Lemma 2.1, however, the midpoint formula assumes both
  $k_0 > 1$ (which translates under $k = 2 k_0 - 1$ to $k > 1$, matching $k > 2$ in the following
  corollary on line 347) and $h > 2$:
  1. When $k = 1$, the threshold $2 / k = 2$ exceeds $1$, so $F_n^{2 / 1} = F_n$. On $F_5$ at
     $(n, h, k) = (5, 3, 1)$ (where $0 < 3 < 5$, $0 < 1 < 7 / 3$, and $1$ is odd),
     $\mathcal{N}_5^{2 / 1}(3) = \mathcal{N}_5(3) = 2$, whereas the displayed RHS evaluates to $3$.
  2. When $k > 1$ is odd and $h \in \{1, 2\}$, $\varphi(h) = 1$ is odd, so the term
     $\frac{k}{2}\varphi(h)$ is a half-integer whereas $\sum_{d \mid h} \mu(d)\{n / d\}$ and
     $n \frac{\varphi(h)}{h}$ sum to an integer:
     - At $(n, h, k) = (5, 1, 3)$ ($0 < 1 < 5$, $0 < 3 < 9$, $3$ odd), $F_5^{2 / 3}$ contains the
       four unit fractions $1 / 5, 1 / 4, 1 / 3, 1 / 2$, giving $\mathcal{N}_5^{2 / 3}(1) = 4$,
       while the displayed RHS evaluates to $7 / 2$.
     - At $(n, h, k) = (5, 2, 3)$ ($0 < 2 < 5$, $0 < 3 < 4$, $3$ odd), $F_5^{2 / 3}$ contains the
       single numerator-$2$ fraction $2 / 5$ (since $< 2 / 3$ is strict), giving
       $\mathcal{N}_5^{2 / 3}(2) = 1$, while the displayed RHS evaluates to $3 / 2$.
- **Lean counterexamples and amended statements** (`Papers/arxiv_2404_08283/DoubleUnitRank.lean`,
  in `namespace Papers.arxiv_2404_08283`):
  - Compiling counterexamples on `Rat.posFareyFinset 5`:
    - `Rat.counterexample_fareyLtNumCount_two_div_h_one` (`(n, h, k) = (5, 1, 3)`)
    - `Rat.counterexample_fareyLtNumCount_two_div_h_two` (`(n, h, k) = (5, 2, 3)`)
    - `Rat.counterexample_fareyLtNumCount_two_div_k_one` (`(n, h, k) = (5, 3, 1)`)
  - Amended statements proved under standard Lean axioms:
    - `Rat.cast_fareyLtNumCount_two_div`: proves the exact displayed RHS under $2 < h < n$,
      $1 < k < 2 n / h - 1$, and $k$ odd.
    - `Rat.cast_fareyLtNumCount_two_div_of_mul_le`: proves the sharp all-$h$ identity valid for all
      $h > 0$, odd $k > 1$, and $h k \le 2 n$,
      $$\mathcal{N}_n^{2 / k}(h) = n \frac{\varphi(h)}{h} - \frac{k}{2}\varphi(h) -
        \sum_{d \mid h} \mu(d)\left\{\frac{n}{d}\right\} +
        \frac{1}{2}\delta_{1, h} - \frac{1}{2}\delta_{2, h}.$$
  - **Downstream impact**: None. In the subsequent corollary for $I_n(2 / k)$ (lines 347–355), the
    hypothesis $n \ge k > 2$ guarantees $\lfloor 2 n / k \rfloor \ge 2$, so summing
    $\mathcal{N}_n^{2 / k}(j)$ over $1 \le j \le \lfloor 2 n / k \rfloor$ includes both $j = 1$
    ($+1 / 2$) and $j = 2$ ($-1 / 2$), which cancel identically. Both parts of the $I_n(2 / k)$
    corollary (`Rat.cast_fareyRank_two_div` and `Rat.cast_fareyRank_two_div_add_lcm`) therefore
    hold exactly as written in `arXiv:2404.08283v1`.

### 2. Positive-Step Requirement $p > 0$ in Section 3, Corollary 3.2

- **Source location**: `main.tex` (`arXiv:2404.08283v1`), Section 3, Corollary 3.2, lines 301–316.
- **Statement in `arXiv:2404.08283v1`**: For $n = c k$, $n' = c k'$, and
  $k' = k + p\,\mathrm{lcm}(1, 2, \dots, c)$ with $c > 0$ and $p \ge 0$, the corollary states three
  identities:
  1. $I_{c k'}(1 / k') = I_{c k}(1 / k) + (k' - k)\bigl(c \sum_{j=1}^c \frac{\varphi(j)}{j} - \Phi(c)\bigr)$,
  2. $I_{c k'}(1 / k') - I_{c k}(1 / k) = I_{c (k' - k)}(1 / (k' - k))$,
  3. $\frac{I_{c (k' - k)}(1 / (k' - k))}{k' - k} = c \sum_{j=1}^c \frac{\varphi(j)}{j} - \Phi(c)$.
- **Mathematical note**: The first (linear shift) identity holds for all $p \ge 0$
  (`Rat.cast_fareyRank_mul_one_div_add_lcm`). When $p = 0$, however, $k' = k$ and $k' - k = 0$, so
  $1 / (k' - k) = 1 / 0$ falls outside the paper's standing $k > 0$ convention for $F_n^{1 / k}$ and
  the third identity divides by zero. The Lean formalizations of the difference and ratio identities
  (`Rat.intCast_fareyRank_mul_one_div_sub_eq`, `Rat.fareyRank_mul_one_div_sub_eq`, and
  `Rat.cast_fareyRank_mul_one_div_div_eq` in `Papers/arxiv_2404_08283/UnitFractionRank.lean`) make
  the implicit positive-step restriction $0 < p$ explicit so that $k' - k > 0$ is guaranteed.

## Source & Attribution

- **Title**: *Farey fractions with equal numerators and the rank of unit fractions*
- **Author**: Rogelio Tomás García (Rogelio Tomas Garcia, CERN)
- **Copyright**: Copyright © 2024 Rogelio Tomás García (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2404.08283v1 (formalized version: `arXiv:2404.08283v1`, submitted
  2024-04-12; journal version: *Integers* 24 (2024), #A63,
  https://math.colgate.edu/~integers/y63/y63.pdf; DOI: `10.5281/zenodo.12685697`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without warranties
  of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International
  Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2404_08283/`, the
  umbrella file `Papers/arxiv_2404_08283.lean`, and the accompanying `README.md`
  files constitute an AI-generated formalization adapted from `arXiv:2404.08283v1` by translating
  its mathematical definitions, statements, and proofs into Lean 4. No endorsement by or
  affiliation with the original author is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, and worked example of `arXiv:2404.08283v1` is
formalized on canonical rational, integer, and natural-number types (`ℚ`, `ℤ`, `ℕ`, `Finset ℚ`)
inside `namespace Papers.arxiv_2404_08283` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external
megatheorems.

Following the paper's standing convention, the positive Farey sequence of order $n \in \mathbb{N}$
excludes $0 / 1$:
$$F_n = \{r \in \mathbb{Q} : 0 < r \le 1,\; r.\mathrm{den} \le n\}, \qquad
  F_n^x = \{\alpha \in F_n : \alpha < x\}.$$
For $h \in \mathbb{N}$, $\mathcal{N}_n(h)$ and $\mathcal{N}_n^x(h)$ count the reduced fractions in
$F_n$ and $F_n^x$ with numerator $h$, and $I_n(x) = |F_n^x|$ denotes the rank of $x$ in $F_n$.

Two minor specification clarifications are documented in `## Formalization Notes`: retaining
Lemma 2.1's hypotheses $h > 2$ and $k > 1$ in Section 4, Corollary 4.1 yields the paper's displayed
formula for $\mathcal{N}_n^{2 / k}(h)$ (`Rat.cast_fareyLtNumCount_two_div`), while the sharp
all-$h$ formula valid for all $h > 0$, odd $k > 1$, and $h k \le 2 n$ carries the boundary terms
$+\frac{1}{2}\delta_{1, h} - \frac{1}{2}\delta_{2, h}$
(`Rat.cast_fareyLtNumCount_two_div_of_mul_le`). Because $+1 / 2$ at $j = 1$ and $-1 / 2$ at $j = 2$
cancel whenever $\lfloor 2 n / k \rfloor \ge 2$, the subsequent rank formulas for $I_n(2 / k)$ hold
unchanged. Likewise, the difference and ratio identities of Section 3, Corollary 3.2 clarify the
implicit positive-step requirement $p > 0$ so that $k' - k > 0$.

## Section-to-Module Mapping

All declarations below live in `namespace Papers.arxiv_2404_08283`.

| Paper section (`arXiv:2404.08283v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2404_08283.lean` | Re-exports all four modules |
| Section 1 — Introduction (Eq. (1)) | `Papers/arxiv_2404_08283/Defs.lean` | `Rat.posFareyFinset`, `Rat.posFareyLtFinset`, `Rat.fareyNumCount`, `Rat.fareyLtNumCount`, `Rat.fareyRank`, `Rat.floorModTwo`, `Rat.sum_Icc_fareyNumCount_eq_half_add_sum_moebius`, `Rat.sum_Icc_fareyNumCount_eq_half_add_tsum_moebius` |
| Section 2 — Equal numerators | `Papers/arxiv_2404_08283/EqualNumerators.lean` | `Rat.fareyRecipShiftEquiv`, `Rat.card_posFareyFinset_Ioc_unit_filter_num_eq`, `Rat.cast_card_posFareyFinset_Ioc_two_div_filter_num_eq`, `Rat.cast_fareyNumCount`, `Rat.intCast_fareyNumCount_prime_pow`, `Rat.fareyNumCount_add_mul`, `Rat.cast_fareyNumCount_two_mul`, `Rat.sum_Icc_cast_fareyNumCount`, `Rat.cast_fareyLtNumCount_one_div`, `Rat.sum_Icc_fareyNumCount_eq_sum_totient`, `Rat.sum_Icc_mul_fareyNumCount_eq_half` |
| Section 3 — Rank of unit fractions | `Papers/arxiv_2404_08283/UnitFractionRank.lean` | `Rat.cast_fareyRank_one_div`, `Rat.cast_fareyRank_one_div_of_lcm_dvd`, `Rat.cast_fareyRank_mul_one_div_add_lcm`, `Rat.intCast_fareyRank_mul_one_div_sub_eq`, `Rat.fareyRank_mul_one_div_sub_eq`, `Rat.cast_fareyRank_mul_one_div_div_eq` |
| Section 4 — Rank of $2 / k$ | `Papers/arxiv_2404_08283/DoubleUnitRank.lean` | `Rat.cast_fareyLtNumCount_two_div_two_mul_sub_one`, `Rat.cast_fareyLtNumCount_two_div`, `Rat.cast_fareyLtNumCount_two_div_of_mul_le`, `Rat.cast_fareyRank_two_div`, `Rat.cast_fareyRank_two_div_add_lcm`, `Rat.exists_intended_domain_farey_two_div_witness` |

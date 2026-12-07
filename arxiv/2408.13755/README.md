# Formalization of `arXiv:2408.13755`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Elementary Proof of the Inverse Erd\H{o}s-Heilbronn Problem*
- **Author(s)**: Shengning Zhang
- **Copyright**: Copyright © 2024 Shengning Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13755 (`arXiv:2408.13755v1`, submitted 2024-08-25); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization (in `namespace Papers.arxiv_2408_13755`) covers all compiled definitions, lemmas (Lemmas 1–6), theorems (Theorems 1–7), the unified integer characterization, and non-vacuity/sharpness witnesses from Shengning Zhang's paper (`main.tex`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or sorrys.

- **Reused upstream results**:
  - Restricted sumsets `Finset.restrictedAdd` and the Alon–Nathanson–Ruzsa lower bound `ZMod.erdos_heilbronn_two` from `PaperLib.Combinatorics.Additive.ErdosHeilbronn`.
  - The Cauchy–Davenport theorem `ZMod.cauchy_davenport` from Mathlib (`Mathlib.Combinatorics.Additive.CauchyDavenport`).
- **Formalization note and repair (Theorem 6)**: Section 5, Theorem 6 (`main.tex`, lines 363–366) omits the requirement that `A` be an arithmetic progression with common difference `d` (used in `main.tex`, line 370). The literal statement is formally refuted in `Papers.arxiv_2408_13755.not_forall_longestGapLength_ge_card_of_isCriticalPair` (and even with `IsStandardSet A` added, in `not_forall_longestGapLength_ge_card_of_isStandardSet`) via a counterexample in `ZMod 11`, and proved in sharply repaired form as `longestGapLength_ge_card_of_isCriticalPair`, enabling the full proof of Theorem 7 (`isStandardPair_of_isCriticalPair_of_isStandardSet`). See [Formalization Notes](#formalization-notes).
- **Non-theorem sections in the source**: Section 1 (`main.tex`, lines 88–93) cites Károlyi's general inverse Erdős–Heilbronn theorem in `ℤ/pℤ` (established via the polynomial method) as background motivation; Zhang's paper establishes the full integer classification (Theorems 1–4) and partial elementary modular results (Theorems 5–7). Section 6 (`main.tex`, lines 454–468) consists of informal concluding discussion and open heuristic remarks (comparing Theorem 7 with Jayasuriya–Reich–Wheeler and suggesting a Vosper-style analogue), containing no theorem statements.

## Module Structure

| Module | Content | Source correspondence |
| :--- | :--- | :--- |
| [`Papers.arxiv_2408_13755`](Papers/arxiv_2408_13755/) | Root export umbrella | Full paper |
| [`Defs.lean`](Papers/arxiv_2408_13755/Defs.lean) | Restricted sumset API, `IsCriticalPair`, `IsStandardSet`, `IsStandardPair`, `IsAddGenerator`, `IsGap`, `longestGapLength`, direct integer sumset bounds, and concrete witnesses | Section 2; Section 4, Lemmas 1–2 |
| [`IntSmall.lean`](Papers/arxiv_2408_13755/IntSmall.lean) | Inverse Erdős–Heilbronn classification in `ℤ` for `2 ≤ #A ≤ 4` and concrete witnesses | Section 3, Theorems 1–3 |
| [`IntInverse.lean`](Papers/arxiv_2408_13755/IntInverse.lean) | Deletion/induction lemmas in `ℤ`, classification for `5 ≤ #A`, unified `ℤ` theorem, and integer witnesses | Section 4, Lemmas 3–6 and Theorem 4 |
| [`ModPrimeGap.lean`](Papers/arxiv_2408_13755/ModPrimeGap.lean) | Counterexamples and refutations of literal Theorem 6, plus the repaired longest-gap bound and explicit gap witness | Section 5, Theorem 6 |
| [`ModPrimeStandard.lean`](Papers/arxiv_2408_13755/ModPrimeStandard.lean) | Standard-pair theorem in `ℤ/pℤ` (`#A + #B ≤ p`, `5 ≤ #A`, `IsStandardSet A`) and `ZMod 13` modular-wraparound witness | Section 5, Theorem 7 |
| [`ModPrimeLift.lean`](Papers/arxiv_2408_13755/ModPrimeLift.lean) | Integer-lifting classification in `ℤ/pℤ` under `a_m + b_n < p` and finite-field/composite witnesses | Section 5, Theorem 5 |

## Verification

Verified on a single frozen commit under Lean `v4.36.0`:

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system Papers.arxiv_2408_13755`
- All declarations depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

- **Source paper**: Shengning Zhang, *On the Elementary Proof of the Inverse Erdős-Heilbronn Problem*, `arXiv:2408.13755v1` (`main.tex`).

### Theorem 6 (Omitted Progression-Step Assumption on `A`)

- **Compiled location**: Section 5, Theorem 6 (`main.tex`, lines 363–366) and proof line 1 (`main.tex`, line 370).
- **Statement discrepancy**: Theorem 6 states that for nonempty subsets $A, B \subseteq \mathbb{Z}/p\mathbb{Z}$ ($p$ prime) with $p \ge |A| + |B|$, $|A| \ge 5$, $(A, B)$ a critical pair, and $d$ an arbitrary additive generator of $\mathbb{Z}/p\mathbb{Z}$, the longest gap length in $B$ with respect to $d$ is at least $|A|$. However, the first sentence of the proof (`main.tex`, line 370) assumes $A = \{\tau + id : i = 0, 1, \dots, |A|-1\}$ has common difference $d$. Without this hypothesis matching the progression step of $A$ to the generator $d$, the inequality fails—even if $A$ is assumed to be a standard arithmetic progression for some other step.
- **Concrete counterexample and formal refutations (`Papers/arxiv_2408_13755/ModPrimeGap.lean`)**:
  - `Papers.arxiv_2408_13755.exists_counterexample_longestGapLength_lt_card`: in $\mathbb{Z}/11\mathbb{Z}$ ($p = 11$ prime), take $A = B = \{0, 1, 2, 3, 4\}$ and $d = 2$. Then $|A| + |B| = 10 \le 11$, $|A| = 5$, $(A, B)$ is a critical pair ($|A \widehat{+} B| = |\{1, 2, 3, 4, 5, 6, 7\}| = 7$), `IsStandardSet A` holds (with step $1$), and $d = 2$ is an additive generator of $\mathbb{Z}/11\mathbb{Z}$, yet the multiples of $2$ omit at most $3$ consecutive residue classes modulo $11$, giving $\mathrm{longestGapLength}(B, 2) = 3 < 5 = |A|$.
  - `Papers.arxiv_2408_13755.not_forall_longestGapLength_ge_card_of_isCriticalPair`: formal refutation under standard Lean axioms of the literal universal statement of Theorem 6.
  - `Papers.arxiv_2408_13755.not_forall_longestGapLength_ge_card_of_isStandardSet`: sharper refutation showing that assuming `IsStandardSet A` still does not repair Theorem 6 unless the step of $A$ equals $d$.
- **Sharp repair and downstream restoration**:
  - `Papers.arxiv_2408_13755.longestGapLength_ge_card_of_isCriticalPair` (with explicit gap existence `Papers.arxiv_2408_13755.exists_isGap_card_le_of_isCriticalPair`) adds the exact arithmetic-progression hypothesis from `main.tex:370`, namely `∃ τ : ZMod p, A = (Finset.range #A).image (fun i ↦ τ + i • d)`.
  - Under this repaired form, Theorem 7 (`main.tex`, lines 419–452), formalized as `Papers.arxiv_2408_13755.isStandardPair_of_isCriticalPair_of_isStandardSet` in `Papers/arxiv_2408_13755/ModPrimeStandard.lean`, holds unconditionally under all stated assumptions because `IsStandardSet A` supplies both $\tau$ and $d \ne 0$.

### Minor Typographical Note in Lemma 3

- **Compiled location**: Section 4, Lemma 3 (`main.tex`, line 253).
- **Note**: In the statement of Lemma 3, the removed element of $B = \{b_1, \dots, b_n\}$ is written $a_n$ instead of $b_n$; in the proof of Lemma 4 (`main.tex`, lines 303 and 308), this element is written $b_n$. `Papers.arxiv_2408_13755.max_eq_and_erase_isCriticalPair_of_subset` uses `B.max' hB_ne` ($b_n$).

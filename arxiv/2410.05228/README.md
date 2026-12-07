# Cournot's Principle for Measure-Theoretic Probability (`arXiv:2410.05228v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bruno Galvan, *Cournot's principle for measure-theoretic probability* (`arXiv:2410.05228v4`, `math.PR`, submitted `2024-10-07`, revised `2025-01-27`).

## Formalization Notes

Source: Bruno Galvan, *Cournot's principle for measure-theoretic probability*, `arXiv:2410.05228v4` (submitted `2024-10-07`, revised `2025-01-27`).

All uniqueness theorems in Section 2.1 (Theorem 1, Corollary 1) and Section 5 (Proposition 1), together with the definitions and axioms of Sections 3 and 4, hold as stated. Below we record one statement discrepancy in the numerical threshold example of Section 2.3, accompanied by compiling Lean counterexamples on discrete and continuous probability spaces and the amended threshold statement.

### 1. Upper Inclusion Threshold for Vague Typicality (Section 2.3, `arXiv:2410.05228v4`)

- **Source location**: Section 2.3 ("Vague sets"), lines 306–321 (`arXiv:2410.05228v4`).
- **Note**: In lines 296–313, typical events are defined by $P(A) \approx 1$, meaning $1 - \varepsilon \le P(A) \le 1$ with $0 \le \varepsilon \ll 1$, and exact instances have the form $\{A \in \mathcal{A} : P(A) \ge \delta\}$ or $\{A \in \mathcal{A} : P(A) > \delta\}$. Lines 306–313 then state:
  $$\varepsilon \ll 1 \implies \varepsilon \le \tfrac{2}{3}, \quad\text{and}\quad \varepsilon \le 10^{-30} \implies \varepsilon \ll 1,$$
  and deduce from this that every instance $\mathcal{T}$ satisfies
  $$\mathcal{T}(P, 1 - 10^{-30}) \subseteq \mathcal{T} \subseteq \mathcal{T}(P, \tfrac{2}{3})$$
  and property (c) (that $\mathcal{T}$ contains no disjoint events). However, since typicality requires $P(A) \ge 1 - \varepsilon$ rather than $P(A) \ge \varepsilon$, the implication $\varepsilon \le 2/3$ yields $1 - \varepsilon \ge 1/3$ instead of $2/3$. Thus $\varepsilon \le 2/3$ only implies $\mathcal{T} \subseteq \mathcal{T}(P, 1/3)$, which admits disjoint events whenever $P$ has an event of probability $1/2$.
- **Formalized statement**: Replacing $\varepsilon \le \frac{2}{3}$ with $\varepsilon \le \frac{1}{3}$ (matching $1 - \varepsilon \ge \frac{2}{3}$) yields $\mathcal{T}(P, 1 - 10^{-30}) \subseteq \mathcal{T} \subseteq \mathcal{T}(P, \frac{2}{3})$, from which properties (a)–(c) — and in particular property (c), since $\frac{2}{3} > \frac{1}{2}$ — follow as intended.
- **Lean verification (`Papers/arxiv_2410_05228/Errata.lean`)**:
  - `Papers.arxiv_2410_05228.typicalEvents_one_sub_subset_one_third` proves $\varepsilon \le 2/3 \implies \mathcal{T}(P, 1 - \varepsilon) \subseteq \mathcal{T}(P, 1/3)$.
  - `Papers.arxiv_2410_05228.exists_disjoint_of_eps_two_thirds_balanced` shows that for any probability measure $P$ admitting a measurable event $A$ with $P(A) = 1/2$, taking $\varepsilon = 2/3$ and $\mathcal{T} = \mathcal{T}(P, 1 - \varepsilon)$ satisfies $\varepsilon \le 2/3$ and $\mathcal{T}(P, 1 - 10^{-30}) \subseteq \mathcal{T}$, yet violates $\mathcal{T} \subseteq \mathcal{T}(P, 2/3)$ and contains distinct disjoint events ($A$ and $A^c$).
  - `Papers.arxiv_2410_05228.bernoulli_half_vague_one_third_counterexample` and `Papers.arxiv_2410_05228.gaussian_vague_one_third_counterexample` instantiate this counterexample concretely on the fair coin `bernoulliMeasure true false (1 / 2)` (with disjoint events `{true}` and `{false}`) and the continuous non-atomic normal distribution `gaussianReal 0 1` (with disjoint events `Set.Iic 0` and `(Set.Iic 0)ᶜ`).
  - `Papers.arxiv_2410_05228.typicalEvents_one_sub_subset_two_thirds_of_le`, `Papers.arxiv_2410_05228.strictTypicalEvents_one_sub_subset_two_thirds_of_le`, and `Papers.arxiv_2410_05228.vagueTypicalInstance_repaired_properties` prove that under the amended bound $\varepsilon \le 1/3$, every instance in $\mathcal{T}(P, 1 - 10^{-30}) \subseteq \mathcal{T} \subseteq \mathcal{T}(P, 2/3)$ satisfies properties (a)–(c), inhabited concretely by `Papers.arxiv_2410_05228.bernoulli_half_repaired_vague_witness` and `Papers.arxiv_2410_05228.gaussian_repaired_vague_witness`.

## Source & Attribution

- **Title**: Cournot's principle for measure-theoretic probability
- **Author**: Bruno Galvan (Trento, Italy)
- **Source**: `arXiv:2410.05228v4` ([https://arxiv.org/abs/2410.05228v4](https://arxiv.org/abs/2410.05228v4)), submitted `2024-10-07`, revised `2025-01-27` (v2)
- **Copyright**: Copyright © 2024 Bruno Galvan (retained by the author under the license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2410_05228.lean`, `Papers/arxiv_2410_05228/*.lean`, and `README.md`) is an AI-generated adaptation translating and proving the mathematical definitions, theorems, and examples from the source paper in Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by Bruno Galvan or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Mathematical coverage**: Formalizes all mathematical definitions and results in `arXiv:2410.05228v4` (Sections 2.1, 2.3, 3, 4, and 5): product $\sigma$-algebras generated by measurable rectangles (`pi_measurableSpace_eq_generateFrom_rectangles`), typical event classes $\mathcal{T}(P, \delta)$ (`typicalEvents`), strict and vague typicality instances (`strictTypicalEvents`, `IsThresholdTypicalSet`, `IsVagueTypicalInstance`), empirical relative frequencies $f_n$ and frequency events $S_n[I]$ (`relFreq`, `relFreqSet`), Chebyshev's weak law of large numbers, Theorem 1 (`eq_of_typicalEvents_subset_of_not_disjoint`), Corollary 1 and the uniqueness remark (`eq_of_typicalEvents_eq`, `eq_of_typicalEvents_eq_same`), practically certain event families (`IsPracticallyCertainFamily`), Cournot's principle (`CournotGoverns`), Proposition 1 (`eq_of_cournotGoverns`), threshold lower bounds, single-trial non-uniqueness illustrating the role of the product rule, and concrete discrete (`bernoulliMeasure`) and continuous non-atomic (`gaussianReal`) witnesses including Situations 2 and 3.
- **Empirical / philosophical sections**: Section 1 (historical survey), Section 2.2 (informal empirical description of random experiments), Section 3 Definition 1 (operational procedure for practical certainty), and Section 6 (summary) describe empirical and philosophical context; mathematically, the paper represents an experiment's practically certain events through properties `(a)`–`(c)` across $n$-fold products ($1 \le n$, matching $f_n = \frac{1}{n}\sum_{i=1}^n \chi_A$), captured by `IsPracticallyCertainFamily`.
- **Formalization notes**: One statement discrepancy in Section 2.3 ($\varepsilon \le 2/3$ vs $\mathcal{T} \subseteq \mathcal{T}(P, 2/3)$, with counterexamples and the $\varepsilon \le 1/3$ repair) is documented in `## Formalization Notes` and proved in `Papers/arxiv_2410_05228/Errata.lean`.

## Section-to-Module Mapping

| Source Section | Paper Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2410_05228` | Re-exports `Defs`, `Uniqueness`, `Errata` |
| Section 2.1 (Formalism: $\mathcal{A}^n$, Eq. (1) $\mathcal{T}(P^n, \delta)$, $f_n$, $S_n[I]$) | Section 2.1, Eq. (1) (lines 238–262) | `Papers.arxiv_2410_05228.Defs` | `pi_measurableSpace_eq_generateFrom_rectangles`, `typicalEvents`, `relFreq`, `relFreqSet`, `measurable_relFreq`, `disjoint_relFreqSet` |
| Section 2.3 (Vague typicality instances and properties (a)–(c)) | Section 2.3 (lines 284–322) | `Papers.arxiv_2410_05228.Defs`, `Papers.arxiv_2410_05228.Errata` | `strictTypicalEvents`, `IsThresholdTypicalSet`, `IsVagueTypicalInstance`, `exists_disjoint_of_eps_two_thirds_balanced`, `vagueTypicalInstance_repaired_properties`, `not_subset_typicalEvents_one_sub_pow_forty` |
| Section 3 (Practically certain events, properties (a)–(c)) | Section 3 (lines 323–347) | `Papers.arxiv_2410_05228.Defs` | `IsPracticallyCertainFamily`, `isPracticallyCertainFamily_typicalEvents`, `isPracticallyCertainFamily_strictTypicalEvents`, `isPracticallyCertainFamily_univ` |
| Section 4 (Cournot's principle, product rule, threshold bounds) | Section 4, Eq. (2) (lines 348–377) | `Papers.arxiv_2410_05228.Defs`, `Papers.arxiv_2410_05228.Uniqueness` | `CournotGoverns`, `pos_of_typicalEvents_subset_of_not_disjoint`, `half_lt_of_balanced_of_typicalEvents_subset`, `not_le_real_and_le_one_sub_of_cournot_threshold`, `exists_ne_typicalEvents_union_not_disjoint_single` |
| Section 2.1 Theorem 1, Corollary 1 & Section 5 (Situations 1–3) | Section 2.1 Theorem 1 & Corollary 1 (lines 251–278); Section 5, Proposition 1 & Eq. (3) (lines 379–404) | `Papers.arxiv_2410_05228.Uniqueness` | `measureReal_pi_relFreq_deviation_le`, `tendsto_measureReal_pi_relFreqSet_Ioo`, `eq_of_typicalEvents_subset_of_not_disjoint`, `eq_of_typicalEvents_eq`, `eq_of_typicalEvents_eq_same`, `eq_of_cournotGoverns`, `cournotGoverns_bernoulli_half`, `cournotGoverns_gaussianReal`, `exists_two_practicallyCertainFamilies_same_measure`, `exists_practicallyCertainFamily_no_governing_measure` |

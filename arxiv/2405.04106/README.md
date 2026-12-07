# Counting core sets in matrix rings over finite fields (`arXiv:2405.04106`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Roswitha Rissner and Nicholas J. Werner, *"Counting core sets in matrix rings over finite fields"* (`arXiv:2405.04106`, DOI `10.1016/j.laa.2025.04.006`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations reside inside `namespace Papers.arxiv_2405_04106` and are re-exported by [Papers/arxiv_2405_04106.lean](Papers/arxiv_2405_04106/). Every compiled definition, lemma, proposition, theorem, corollary, table, diagram (`Figure \ref{F_2 bubble figure}`), and example in the source paper is proved in full, with two minor statement discrepancies logged, disproved, and sharply repaired in [Formalization Notes](#formalization-notes) (`Corollary \ref{SQD cor}` at `section-SQD.tex:359-363` and `Example \ref{M_2(3) example}` at `section-examples.tex:498`).

## Source & Attribution

- **Title**: *Counting core sets in matrix rings over finite fields*
- **Author(s)**: Roswitha Rissner, Nicholas J. Werner
- **Copyright**: Copyright © 2025 Roswitha Rissner, Nicholas J. Werner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04106 (`arXiv:2405.04106v2`); DOI: https://doi.org/10.1016/j.laa.2025.04.006; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axioms**: Every theorem and disproof in this formalization uses strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Cited background results**: Results cited from Werner (2022), Dummit–Foote, and Horn–Johnson that are needed in the paper's proofs are proved directly from `Mathlib`, `TauCeti`, and `PaperLib` (including `PaperLib.FieldTheory.Finite.IrreducibleCount` for monic irreducible quadratic polynomial counts).
- **Statement discrepancies**: Two compiled statements have minor discrepancies repaired in full under standard Lean axioms (see [Formalization Notes](#formalization-notes)):
  1. `Corollary \ref{SQD cor}` (`section-SQD.tex:359-363`) omits the nonemptiness hypothesis on `S`; `sqd_cor_disproof` refutes the literal statement over `F_2` (`13 ≠ 12`), and `natCard_nonempty_singular_diff_subsets_isSQD` proves the sharp nonempty count.
  2. `Example \ref{M_2(3) example}` (`section-examples.tex:498`) omits the `S_0 = ∅` summand `129824` from its final total `59211324`; `m2_3_mix_example_disproof` refutes that literal count and `m2_3_mix_natCard_core_not_purelyCore` proves the exact combined total `129824 + 59211324 = 59341148`.
- **Proof-text note**: In the proof display of `Theorem \ref{Asymptotic main thm}` (`section-asymptotics.tex:135`), the exponent in `c_3` is typeset as `2^{q+1}-1`; `purelyCoreC3` uses `2 ^ (q - 1) - 1`, matching `Theorem \ref{SQR thm}` and `Table \ref{Noncore table}`, and `natCard_isPurelyCore_eq_purelyCoreTotalFormula` proves the exact closed form for purely core sets. The ancillary script in `anc/compute_core_sets-v.1.1.py` is outside the formal TeX theorem scope.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [Papers/arxiv_2405_04106.lean](Papers/arxiv_2405_04106/) | Public umbrella module re-exporting all 16 submodules |
| [Defs.lean](Papers/arxiv_2405_04106/Defs.lean) | `nullIdeal`, `IsCore`, `scalarPoly`, `phiPoly`, `Fact \ref{fact:Phi}`, `Lemma \ref{lem:deg 1}`, `minpolyClass`, `IsLin`/`IsIRR`/`IsSQR`/`IsSQD`, `IsPurelyCore`, `lModule` (`Definition \ref{def:L-modules}`) |
| [Similarity.lean](Papers/arxiv_2405_04106/Similarity.lean) | Conjugation invariance of `minpoly`, equality with `charpoly` off scalar matrices, `GL_2(F)` similarity orbits, `Example \ref{ex:easy SQD}` |
| [SingleClass.lean](Papers/arxiv_2405_04106/SingleClass.lean) | `Proposition \ref{Single class prop}` (core criteria in LIN, IRR, SQR, and SQD classes) and `Proposition \ref{Purely core non-SQD prop}` |
| [ClassSizes.lean](Papers/arxiv_2405_04106/ClassSizes.lean) | `Lemma \ref{Counting polynomial types lem}`, `Proposition \ref{Class sizes prop}`, and `Theorem \ref{theorem:IRR}` |
| [SQR.lean](Papers/arxiv_2405_04106/SQR.lean) | `Definition \ref{SQR subclasses}`, `Proposition \ref{SQR prop}`, `Theorem \ref{SQR thm}`, and `Corollary \ref{SQR cor}` |
| [LModules.lean](Papers/arxiv_2405_04106/LModules.lean) | `Definition \ref{Bubble def}` (`bubbleSet`), `Definition \ref{L_v def}` (`lModuleVec`), `Lemma \ref{L-module lem 1}`, `Lemma \ref{L-module lem 2}`, and `[Werner 2022, Lemma 6.3(1),(2)]` |
| [SQDBubbles.lean](Papers/arxiv_2405_04106/SQDBubbles.lean) | `Lemma \ref{Bset lem}` (parts 1–5) and `Proposition \ref{Bset prop}` (parts 1–4) |
| [SQD.lean](Papers/arxiv_2405_04106/SQD.lean) | `Theorem \ref{theorem:SQD}`, `natCard_nonempty_singular_diff_subsets_isSQD`, `natCard_singular_diff_subsets_isSQD`, and `sqd_cor_disproof` |
| [SQDExampleF2.lean](Papers/arxiv_2405_04106/SQDExampleF2.lean) | `Example \ref{F_2 bubble set ex}` and `Figure \ref{F_2 bubble figure}` for `C(X(X + 1)) ⊆ M_2(F_2)` |
| [LModuleTheory.lean](Papers/arxiv_2405_04106/LModuleTheory.lean) | `[Werner 2022, Lemma 6.3(3), Proposition 6.4(2), Theorem 6.6]` and `Lemma \ref{L-module lem 3}` parts `(1)` and `(3)` |
| [LModuleCounts.lean](Papers/arxiv_2405_04106/LModuleCounts.lean) | `Lemma \ref{L-module lem 3}` parts `(2)` and `(4)`, bijection between minimal left ideals and `B`-sets, and fixed-`L_0` subset counts |
| [AsymptoticLemmas.lean](Papers/arxiv_2405_04106/AsymptoticLemmas.lean) | `Lemma \ref{1/2^x lem}` and `Lemma \ref{Asymptotic lem}` parts `(2)`–`(3)` |
| [AsymptoticLimits.lean](Papers/arxiv_2405_04106/AsymptoticLimits.lean) | Closed-form counts `purelyCoreC1`–`purelyCoreC4`, `purelyCoreTotalFormula`, `purelyCore_exponent_sum`, and convergence limits |
| [Asymptotics.lean](Papers/arxiv_2405_04106/Asymptotics.lean) | `Lemma \ref{Asymptotic lem}` part `(1)`, `natCard_isPurelyCore_eq_purelyCoreTotalFormula`, `Theorem \ref{Asymptotic thm}`, and `Theorem \ref{Asymptotic main thm}` |
| [ExamplesM22.lean](Papers/arxiv_2405_04106/ExamplesM22.lean) | `Table \ref{M_2(2) class table}` and `Example \ref{M_2(2) example}` (`10400` purely core + `2052` core non-purely-core = `12452`) |
| [ExamplesM23.lean](Papers/arxiv_2405_04106/ExamplesM23.lean) | `Example \ref{M_2(3) SQD example}`, `Example \ref{M_2(3) example}`, `m2_3_mix_example_disproof`, and repaired total `59341148` |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2405_04106'
```

## Formalization Notes

Source formalized: Roswitha Rissner and Nicholas J. Werner, *"Counting core sets in matrix rings over finite fields"*, `arXiv:2405.04106` (DOI `10.1016/j.laa.2025.04.006`).

Two minor discrepancies in the compiled source TeX are disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and sharply repaired with all downstream results proved in full:

### 1. Omitted nonemptiness condition in `Corollary \ref{SQD cor}`

- **Source location**: `Corollary \ref{SQD cor}` (`section-SQD.tex:359-363`, `arXiv:2405.04106`).
- **Source statement**: "Let $m$ be an SQD polynomial. Then, $\mathcal{C}(m)$ contains $(q+1)(2^{q+1}-q-2)$ subsets $S$ with the property that $A-B$ is singular for all $A$, $B \in S$."
- **Discrepancy**: Unlike the parallel statement `Corollary \ref{SQR cor}` (`section-SQR.tex:85-89`), which explicitly states *non-empty subsets*, `Corollary \ref{SQD cor}` omits the nonemptiness requirement. Since the empty set `∅` vacuously satisfies `∀ A ∈ ∅, ∀ B ∈ ∅, det (A - B) = 0`, the literal count of such subsets of an SQD class `C(m)` over `F_q` is `(q + 1) * (2 ^ (q + 1) - q - 2) + 1`, not `(q + 1) * (2 ^ (q + 1) - q - 2)`. For example, over `F_2` with `m = X * (X - 1)`, there are `13` such subsets (`∅` together with the `12` noncore subsets) rather than `12`.
- **Disproof and repair**:
  - `Papers.arxiv_2405_04106.sqd_cor_disproof` (`SQD.lean`) disproves the literal unguarded statement over `ZMod 2` with `m = (X - C 0) * (X - C 1)` under standard Lean axioms.
  - `Papers.arxiv_2405_04106.natCard_singular_diff_subsets_isSQD` (`SQD.lean`) proves the exact unguarded count `(q + 1) * (2 ^ (q + 1) - q - 2) + 1` for every finite field `F` and SQD polynomial `m`.
  - `Papers.arxiv_2405_04106.natCard_nonempty_singular_diff_subsets_isSQD` (`SQD.lean`) proves the sharp repaired statement requiring `S.Nonempty`.

### 2. Omitted `S_0 = ∅` summand in `Example \ref{M_2(3) example}`

- **Source location**: `Example \ref{M_2(3) example}` (`section-examples.tex:498`, `arXiv:2405.04106`; cf. `section-examples.tex:364-368`).
- **Source statement**: Concluding display at `section-examples.tex:495-500` gives `243 * (4051 * 16 + 16 + 44 * 4051 + 16^2 + 12 * 7 * 4)` (`= 59211324`) as the total number of core, non-purely-core subsets of `C = C(x^2) ∪ C(x(x - 1)) ∪ C((x - 1)(x - 2))` in `M_2(F_3)`.
- **Discrepancy**: Earlier in the same example (`section-examples.tex:364-368`), the authors explicitly observe that when `S_0 = S ∩ C(x^2) = ∅`, the remaining intersection `T_1 ∪ T_2` can be any core, non-purely-core subset of `C(x(x - 1)) ∪ C((x - 1)(x - 2))`, contributing `2 * 4051 * 16 + 12 * 4^2 = 129824` possibilities (by `Example \ref{M_2(3) SQD example}`). The concluding expression at `section-examples.tex:498` counts only the `243` nonempty choices of `S_0` and omits this `S_0 = ∅` summand. Thus the true number of core, non-purely-core subsets of `C` is `129824 + 59211324 = 59341148` rather than `59211324`.
- **Disproof and repair**:
  - `Papers.arxiv_2405_04106.m2_3_mix_example_disproof` (`ExamplesM23.lean`) proves that `Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S } ≠ 243 * (4051 * 16 + 16 + 44 * 4051 + 16 ^ 2 + 12 * 7 * 4)` under standard Lean axioms.
  - `Papers.arxiv_2405_04106.m2_3_mix_natCard_core_not_purelyCore_empty` and `Papers.arxiv_2405_04106.m2_3_mix_natCard_core_not_purelyCore_nonempty` (`ExamplesM23.lean`) prove the `S_0 = ∅` (`129824`) and `S_0.Nonempty` (`59211324`) counts separately, and `Papers.arxiv_2405_04106.m2_3_mix_natCard_core_not_purelyCore` proves the exact combined total `129824 + 59211324 = 59341148`.

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06411.BlockCriterion
public import Papers.arxiv_2405_06411.ContractingDichotomy
public import Papers.arxiv_2405_06411.Counterexample
public import Papers.arxiv_2405_06411.Defs
public import Papers.arxiv_2405_06411.ErgodicCriterion
public import Papers.arxiv_2405_06411.Examples
public import Papers.arxiv_2405_06411.Recurrence
public import Papers.arxiv_2405_06411.Scenarios
public import Papers.arxiv_2405_06411.UsualMixing

/-!
# Mixing and Ergodicity of Compositions of Inner Functions (`arXiv:2405.06411`)

Formalization in Lean 4, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), of Gustavo Rodrigues Ferreira and Artur Nicolau, *Mixing and
ergodicity of compositions of inner functions* (`arXiv:2405.06411`,
`DOI: 10.3934/dcds.2024157`).

## Module overview

- `Papers.«arxiv-2405.06411».Defs`: non-autonomous compositions `G_n`, block compositions `G_m^n`,
  Berend–Bergelson ergodicity (`IsErgodicSeq`) and mixing (`IsMixingSeq`), usual mixing
  (`IsUsualMixingSeq`), recurrence (`IsRecurrentSeq`), and boundary radial extensions
  `innerBoundarySeq` (`\label{def:mixergod}`, `\label{notation}`).
- `Papers.«arxiv-2405.06411».ErgodicCriterion`: Löwner's lemma (`lowner_harmonicMeasure_eq`,
  `\label{lem:innerharmonic}`), F. & M. Riesz orthogonal projection (`\label{eq:riesz}`), the
  Cauchy-kernel inner product identity (`\label{lem:cauchy}`), trigonometric polynomial $L^2$
  approximation, and the spectral ergodicity criterion Theorem 1.2 (`\label{thm:ergodic}`).
- `Papers.«arxiv-2405.06411».ContractingDichotomy`: Schwarz-lemma contraction criterion
  Theorem A(a) (`isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv`) and Montel/Vitali
  unimodular limit classification Theorem A(b) (`\label{thm:limits}`).
- `Papers.«arxiv-2405.06411».BlockCriterion`: Cesàro equivalence Lemma 4.2 (`\label{lem:cessums}`),
  necessary and sufficient block conditions Theorem 4.1 (`\label{thm:necsuf}`), and sufficient
  tail-product criteria Corollary 1.4 (`\label{cor:mix}`).
- `Papers.«arxiv-2405.06411».Scenarios`: sharp characterizations for positive derivatives at `0` and
  for non-contracting sequences in Theorem 1.3(i)–(iii) (`\label{thm:easieriff}`).
- `Papers.«arxiv-2405.06411».UsualMixing`: absolutely continuous mixing Lemma 5.1
  (`tendsto_measure_preimage_of_isUsualMixingSeq`, `\label{lem:acmixing}`) and the equivalence of
  usual mixing with contractibility in Theorem 5.2 (`\label{thm:mixusual}`).
- `Papers.«arxiv-2405.06411».Recurrence`: non-autonomous Poincaré recurrence and almost-sure
  topological transitivity from ergodic subsequences in Theorem 1.6 (`\label{prop:rec}`).
- `Papers.«arxiv-2405.06411».Counterexample`: explicit contracting, non-ergodic degree-`2`
  Blaschke product sequence satisfying the necessary Cesàro condition in Proposition 6.1
  (`counterexampleSeq`, `\label{thm:counterexample}`).
- `Papers.«arxiv-2405.06411».Examples`: mixing subsequences, uniform-density mixing, van der
  Corput and Robbins ergodicity criteria in Corollary 6.2 (`\label{cor:examples}`), and the
  subsequence mixing dichotomy Corollary 1.5 (`\label{cor:mix1}`).

## Formalization notes

- In `arXiv:2405.06411` (`main.tex`, Corollary 6.2(iii)(a), line 504), the hypothesis on the
  limiting argument $\theta = \lim_{n \to \infty} \arg g_n'(0)$ (measured in radians) is stated as
  $\theta \in \mathbb{R} \setminus \mathbb{Q}$ instead of $\theta / (2\pi) \in \mathbb{R}
  \setminus \mathbb{Q}$. See `README.md#formalization-notes` and
  `Papers.«arxiv-2405.06411».counterexample_cor_examples_iii_a_radian_literal`.
-/

@[expose] public section

namespace Papers.arxiv_2405_06411

end Papers.arxiv_2405_06411

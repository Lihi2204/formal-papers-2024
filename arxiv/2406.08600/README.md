# A Refinement of the McCreight–Meyer Union Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthew Fox and Chaitanya Karamchedu, *A Refinement of the
McCreight-Meyer Union Theorem*, *Archive for Mathematical Logic* (2026), `arXiv:2406.08600`,
DOI `10.1007/s00153-026-01036-0`.

Every theorem, proposition, lemma, observation, corollary, definition, and table entry of
`arXiv:2406.08600` is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` declarations and zero custom axioms. Fortnow's
open Conjecture A is formalized as a `Prop` definition (`Papers.arxiv_2406_08600.FortnowConjecture`)
and is not assumed by any theorem. Four minor hypothesis clarifications in Sections 3 and 5 are
documented in [Formalization Notes](#formalization-notes) together with verified counterexamples
and repaired proofs preserving every downstream result.

## Source & Attribution

- **Title**: *A Refinement of the McCreight-Meyer Union Theorem*
- **Author(s)**: Matthew Fox, Chaitanya Karamchedu
- **Copyright**: Copyright © 2026 Matthew Fox, Chaitanya Karamchedu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08600 (`arXiv:2406.08600v1`); DOI: https://doi.org/10.1007/s00153-026-01036-0
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Fortnow's open Conjecture A
  (`A_Refinement_of_MM_Union_Theorem.tex:151–154`, restated at `306–309`) is recorded solely as the
  `Prop` definition `Papers.arxiv_2406_08600.FortnowConjecture` (with explicit unfolding
  `Papers.arxiv_2406_08600.fortnowConjecture_iff`) and is neither proved nor assumed anywhere in
  the development.

## Module Overview

### Shared `PaperLib` Modules (`namespace PaperLib.Computability`)

- `PaperLib.Computability.Complexity.WordBlumMeasure`: acceptable Gödel numberings of partial
  computable word functions `List α →. List α` (`AcceptableNumbering`, `stdWordNumbering`), Blum
  complexity measures and language classes over finite alphabets (`WordBlumMeasure`,
  `WordBlumMeasure.complexityClass`, `wordCharFun`, `WordBlumMeasure.langClass`), and the canonical
  fuel-based Blum complexity measure (`stdWordFuelMeasure`).
- `PaperLib.Computability.Complexity.UnionTheorem`: computable non-decreasing tail-minimum
  envelopes (`exists_computable_monotone_tailMin`, `exists_computable_fin_min`), abstract
  McCreight–Meyer priority-queue diagonalization (`exists_computable_diagonal_union_bound`,
  `exists_computable_monotone_diagonal_union_bound`), non-decreasing single- and finite-family
  union theorems for upstream `Cslib.BlumComplexity.BlumMeasure`
  (`blumMeasure_union_theorem_monotone`, `blumMeasure_finite_union_theorem_monotone`), and the
  corresponding word-based and language-based union theorems for `WordBlumMeasure`
  (`WordBlumMeasure.union_theorem`, `WordBlumMeasure.union_theorem_monotone`,
  `WordBlumMeasure.finite_union_theorem_monotone`,
  `WordBlumMeasure.finite_langClass_union_theorem_monotone`).

### Paper Modules (`namespace Papers.arxiv_2406_08600`)

- `Papers/arxiv_2406_08600.lean`: top-level entry point re-exporting all seven paper submodules.
- `Papers/arxiv_2406_08600/AcceptableCollection.lean`: logarithmic-overhead binary and `(k + 1)`-ary
  word pairings over arbitrary non-unary finite alphabets (`WordPairing`, `stdWordPairing`,
  `decodeStdPair?`, `decodeStdTupleList?`, Equation (1)), Definition 2.1 (`IsMonotoneFuncSeq`,
  `IsPreAcceptableCollection`, `IsAcceptableCollection`), acceptability of `logCollection`,
  `polylogCollection`, `polyCollection`, and `quasipolyCollection`, and non-acceptability of
  `expCollection` (`not_isAcceptableCollection_expCollection`).
- `Papers/arxiv_2406_08600/BlumUnion.lean`: Definition 2.2 (`blumClass`, `charFun`, `blumLangClass`),
  Theorem 2.1 (`mccreight_meyer_union_theorem` and the standard two-condition form
  `mccreight_meyer_union_theorem_standard`), Proposition 2.3 (`finite_blum_union_theorem`),
  Proposition 5.3 (`finite_blum_lang_union_theorem`), and Conjecture A (`IsPartrecBlumList`,
  `FortnowConjecture`, `fortnowConjecture_iff`).
- `Papers/arxiv_2406_08600/Operators.lean`: alternating and witness-counting complexity class
  operators and witness-independent Blum classes (Definitions 3.1, 3.3, 3.4, 3.5, and 3.7, plus
  complement `Π_k` counterparts), Observations 3.1 and 3.2, all witness criteria and reductions in
  Section 3.2 and Table 1, Lemmas 5.1, 5.2, 5.4, and 5.5, and **Theorem A** (`main_union_theorem`).
- `Papers/arxiv_2406_08600/OnLocusUnion.lean`: direct simultaneous priority-queue diagonalization
  proving **Theorem A** for partial on-locus-only verifier classes (`main_union_theorem_onLocus`,
  using only conditions (a)–(d)) and a single combined bound satisfying both total/off-locus and
  partial/on-locus formulations simultaneously (`main_union_theorem_combined`).
- `Papers/arxiv_2406_08600/Counterexamples.lean`: joint standing-hypothesis non-vacuity
  (`standing_hypotheses_nonvacuous`) and verified counterexamples accompanying the four items in
  [Formalization Notes](#formalization-notes).
- `Papers/arxiv_2406_08600/TuringBlum.lean`: genuine multi-tape Turing-machine acceptable numbering
  (`tmWordNumbering`) and Blum deterministic time and space measures (`tmTimeMeasure`,
  `tmSpaceMeasure`) constructed on upstream `Turing.MultiTapeTM.Universal.Desc`, together with
  primitive recursive bounded-space (`haltsInSpaceBool`) and nondeterministic all-branches runtime
  (`ntmRunsInTimeBool`) deciders.
- `Papers/arxiv_2406_08600/ComplexityCorollaries.lean`: Definitions 3.2 and 3.6 and all Table 1
  Turing-machine Blum complexity classes, timed counterparts (`cslibRTIME`, `cslibUTIME`,
  `cslibSigmaTIME`, `cslibPiTIME`) for upstream `Cslib.Complexity` classes, **Corollary 2.2**
  (`corollary_2_2`), **Corollary 2.4** (`corollary_2_4`), **Corollary A** (`corollary_A` and
  `corollary_A_tmBlum`) exhibiting one computable non-decreasing bound `t` that simultaneously
  collapses both Fox–Karamchedu's Turing-machine Blum classes and upstream `Cslib.Complexity`
  classes (`P`/`DTIME`, `NP`/`NTIME`, `coNP`, `PP`/`PPTIME`, `BPP`/`BPTIME`, `RP`/`cslibRTIME`,
  `coRP`, `UP`/`cslibUTIME`, `coUP`, `PSPACE`/`DSPACE`, `SharpP`/`SharpTIME`, `ParityP`/`ParityTIME`,
  `ModP k`/`ModTIME k`, `coModP k`, `SigmaP k`/`cslibSigmaTIME k`, `PiP k`/`cslibPiTIME k`, and
  `AP`/`ATIME`), inclusions `P_encBits_subset_tmP` and `P_encBits_subset_tmPSPACE`, and concrete
  intended-domain non-vacuity (`corollary_A_nonvacuous`).

## Source-to-Lean Correspondence

Line numbers refer to `A_Refinement_of_MM_Union_Theorem.tex`.

| Source Item (`A_Refinement_of_MM_Union_Theorem.tex`) | Lean Declaration(s) (in `Papers.arxiv_2406_08600` unless noted) |
| :--- | :--- |
| Conjecture A (lines 151–154, restated 306–309) | `IsPartrecBlumList`, `FortnowConjecture`, `fortnowConjecture_iff` *(open conjecture stated as `Prop`)* |
| §2 Pairing function & Eq. (1) (lines 186–195) | `WordPairing`, `WordPairing.encodeSingle`, `WordPairing.encodeTuple`, `WordPairing.length_encodeTuple_le`, `stdWordPairing`, `decodeStdPair?`, `decodeStdTupleList?` |
| Definition 2.1: Acceptable collection (lines 200–213) | `IsMonotoneFuncSeq`, `IsPreAcceptableCollection`, `IsAcceptableCollection`, `isAcceptableCollection_iff` |
| §2.1 Examples `log`, `polylog`, `poly`, `qpoly`, non-example `exp` (line 215) | `logCollection`, `isAcceptableCollection_logCollection`, `polylogCollection`, `isAcceptableCollection_polylogCollection`, `polyCollection`, `isAcceptableCollection_polyCollection`, `quasipolyCollection`, `isAcceptableCollection_quasipolyCollection`, `expCollection`, `not_isAcceptableCollection_expCollection` |
| Definition 2.2 & Blum language class (lines 220–245) | `PaperLib.Computability.AcceptableNumbering`, `PaperLib.Computability.WordBlumMeasure`, `blumClass`, `charFun`, `blumLangClass`, `tmWordNumbering`, `tmTimeMeasure`, `tmSpaceMeasure` |
| Theorem 2.1 & standard (a)–(b) remark (lines 252–262) | `mccreight_meyer_union_theorem`, `mccreight_meyer_union_theorem_standard`, `PaperLib.Computability.blumMeasure_union_theorem_monotone`, `PaperLib.Computability.WordBlumMeasure.union_theorem_monotone` |
| Corollary 2.2 (lines 266–274) | `corollary_2_2` |
| Proposition 2.3 (lines 278–286) | `finite_blum_union_theorem`, `PaperLib.Computability.blumMeasure_finite_union_theorem_monotone`, `PaperLib.Computability.WordBlumMeasure.finite_union_theorem_monotone` |
| Corollary 2.4 (lines 294–302) | `corollary_2_4` |
| Definition 3.1 & `Π_k^f` (lines 319–326, 365) | `altQuant`, `sigmaOpFixed`, `sigmaOp`, `piOpFixed`, `piOp`, `mem_piOp_iff_compl_mem_sigmaOp` |
| Observation 3.1 (lines 330–333) | `sigmaOp_mono`, `piOp_mono` |
| Definition 3.2: `Σ_k TIME(t)` & `Π_k TIME(t)` (lines 337–346, 365) | `tmSigmaTIME`, `tmPiTIME`, `cslibSigmaTIME`, `cslibPiTIME`, `mem_SigmaP_iff_exists_mem_cslibSigmaTIME`, `mem_PiP_iff_exists_mem_cslibPiTIME` |
| Definition 3.3: `Σ_k L_Φ^f(t)` & `Π_k L_Φ^f(t)` (lines 352–361, 365) | `sigmaBlumClass`, `piBlumClass`, `sigmaBlumClassOnLocus`, `piBlumClassOnLocus` |
| Definition 3.4: Witness criterion (lines 371–373) | `ComputableRel`, `WitnessCriterion` (and total computability of `=`, `≠`, `<`, `>`, `≤`, `≥`, `≡_k`, `≢_k`) |
| Witness set & Definition 3.5: `W_ω^f · L` (lines 376–389) | `witnessSet`, `progWitnessCount`, `witnessOpFixed`, `witnessOp` |
| Observation 3.2 (lines 398–401) | `witnessOp_mono` |
| Table 1 & §3.2 witness criteria (lines 391–395, 403–445) | `idCriterion`, `bpCriterion`, `ppCriterion`, `ppStrictCriterion`, `existsCriterion`, `forallCriterion`, `rpCriterion`, `rpTwoThirdsCriterion`, `coRpCriterion`, `upCriterion`, `coUpCriterion`, `parityCriterion`, `coParityCriterion`, `modCriterion`, `coModCriterion`, `witnessOp_existsCriterion_eq_sigmaOp_one`, `witnessOp_forallCriterion_eq_piOp_one`, `witnessBlumClass_modCriterion_two` |
| Definition 3.6: `BPTIME(t)` & Table 1 TM classes (lines 449–461) | `tmBPTIME`, `tmDTIME`, `tmDSPACE`, `tmNTIME`, `tmCoNTIME`, `tmPTIME`, `tmRTIME`, `tmCoRTIME`, `tmUTIME`, `tmCoUTIME`, `tmParityTIME`, `tmCoParityTIME`, `tmModTIME`, `tmCoModTIME`, `cslibRTIME`, `cslibUTIME` |
| Definition 3.7: `W_ω L_Φ^f(t)` (lines 467–479) | `witnessBlumClass`, `witnessBlumClassOnLocus` |
| Theorem A (lines 487–495) | `main_union_theorem`, `main_union_theorem_onLocus`, `main_union_theorem_combined` |
| Corollary A (lines 501–521) | `corollary_A`, `corollary_A_tmBlum`, `corollary_A_nonvacuous` |
| Lemma 5.1 (lines 530–537) | `subset_lemma_fixed`, `pi_subset_lemma_fixed`, `subset_lemma` |
| Lemma 5.2 (lines 577–584) | `operator_iUnion_lemma`, `piOp_iUnion` |
| Proposition 5.3 (lines 599–607) | `finite_blum_lang_union_theorem` |
| Lemma 5.4 (lines 609–617) | `main_lemma_one` |
| Lemma 5.5 (lines 629–637) | `main_lemma_two` |

## Formalization Notes

All four items below record routine hypothesis clarifications in Sections 3 and 5 of
`arXiv:2406.08600` that make the Section 5 proofs go through verbatim and preserve every headline
theorem and corollary without omitting any result. All accompanying counterexamples and the joint
standing-hypothesis witness `Papers.arxiv_2406_08600.standing_hypotheses_nonvacuous` are proved in
`Papers/arxiv_2406_08600/Counterexamples.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Witness-length domain in condition (i) of Definitions 3.2, 3.3, 3.6, and 3.7**
   (`A_Refinement_of_MM_Union_Theorem.tex:340, 355, 452, 470`, used in Lemma 5.1 at lines
   `530–537` and `551–553`, `arXiv:2406.08600`): The proof of Lemma 5.1 substitutes `|w_i| = f_i(|x|)`
   when passing from line 551 to line 552, so condition (i) imposes the witness-independent cost
   bound `Φ(e, ⟨x, w_1, ..., w_k⟩) ≤ t(|⟨x⟩|)` on witness tuples satisfying `|w_r| = f_r(|x|)` rather
   than over arbitrary unbounded strings `w_r ∈ Σ*`. If condition (i) is quantified over all
   unrestricted `w_r ∈ Σ*`, there exists a genuine Blum measure (for example `stdWordFuelMeasure`,
   where computing on `⟨x, w⟩` costs at least the length of `⟨x, w⟩`) for which the first inclusion
   of Lemma 5.1 fails even for `k = 1`, `f = poly`, and `L = ∅`
   (`Papers.arxiv_2406_08600.not_subsetlem_unrestricted_witness`). Formalizing condition (i) on
   valid-length witness tuples `|w_r| = f_r(|x|)` matches line 552 of the paper and standard
   alternating/probabilistic Turing-machine semantics.

2. **Almost-everywhere (cofinite) cost bounds in Definitions 3.2, 3.3, 3.6, and 3.7**
   (`A_Refinement_of_MM_Union_Theorem.tex:340, 355, 452, 470`, used in Lemma 5.1 at lines
   `530–537` and Lemma 5.5 at lines `629–637`, `arXiv:2406.08600`): In keeping with the paper's
   preliminaries convention (line 184) and Definition 2.2 (`C_Φ(t) = {φ_e | Φ(e, x) ≤ t(|x|) a.e.}`,
   line 235), condition (i) in Definitions 3.2, 3.3, 3.6, and 3.7 and the inequalities in the proofs
   of Lemmas 5.1 and 5.5 hold for all but finitely many inputs `x` (equivalently, all sufficiently
   large `|x|`). If condition (i) were instead required for *every* `x ∈ Σ*` without finite
   exceptions, both Lemma 5.1(i) (`Papers.arxiv_2406_08600.not_subsetlem_everywhere_bound`) and
   Lemma 5.5(ii) (`Papers.arxiv_2406_08600.not_mainlemtwo_everywhere_bound`) fail on `f = poly`
   because `poly_i(0) = 0` for all `i ≥ 1`. (In Definition 3.6 line 452 and Definition 3.7 line 470,
   the typographical `t(⟨x⟩)` is likewise formalized as `t(|⟨x⟩|)`, as explicitly noted in lines 463
   and 481.)

3. **Total `{0, 1}`-valued verifiers and off-locus cost bounds in Definitions 3.3 and 3.7**
   (`A_Refinement_of_MM_Union_Theorem.tex:352–361, 467–479`, used in Lemma 5.1 at lines `560–572`,
   Lemma 5.4 at lines `609–617`, and Lemma 5.5 at lines `643–655`, `arXiv:2406.08600`): The second
   containments of Lemma 5.1 (line 568) and Lemma 5.5 (line 651) pass from a verifier `φ_e` for
   `Σ_k L_Φ^f(t)` to the language `L' = {z ∈ Σ* | φ_e(z) = 1} ∈ L_Φ(t)`, which requires `φ_e` to
   compute the total `{0, 1}`-valued characteristic function `χ_{L'}` on all `z ∈ Σ*` within cofinite
   Blum cost `Φ(e, z) ≤ t(|z|)`. For an abstract Blum measure `Φ` (unlike Turing-machine time or
   space, where non-tuple strings can be rejected cheaply), imposing a bound only on valid tuple
   encodings `⟨x, y_1, ..., y_k⟩` allows `Φ(e, z)` to grow arbitrarily fast—or diverge—on off-locus
   strings `z`, falsifying the second containment of Lemma 5.1 as well as Lemmas 5.4 and 5.5 on
   `f = poly` (`Papers.arxiv_2406_08600.not_subsetlem_and_mainlems_without_offLocus`). We formalize
   both variants: `sigmaBlumClass` / `witnessBlumClass` include total `{0, 1}` evaluation and
   cofinite `Φ(e, z) ≤ t(|z|)` so Lemmas 5.1, 5.4, 5.5, and Theorem A
   (`Papers.arxiv_2406_08600.main_union_theorem`) follow by the paper's exact operator argument,
   while `sigmaBlumClassOnLocus` / `witnessBlumClassOnLocus` impose only partial `{0, 1}` evaluation
   and the on-locus bound (i), for which Theorem A also holds unconditionally by direct simultaneous
   diagonalization (`Papers.arxiv_2406_08600.main_union_theorem_onLocus`), with a single bound `t`
   working for both definitions simultaneously
   (`Papers.arxiv_2406_08600.main_union_theorem_combined`).

4. **Dependence of `g, h ∈ f` on witness-length indices in Lemma 5.1**
   (`A_Refinement_of_MM_Union_Theorem.tex:530–537` and proof at `541–558`, `arXiv:2406.08600`): In
   the proof of Lemma 5.1, given `f ∈ f` and `L ∈ Σ_k^f · L_Φ(f)` witnessed by length bounds
   `f_1, ..., f_k ∈ f`, property (e) produces `g ∈ f` depending on `(f, f_1, ..., f_k)`. Because a
   single class `Σ_k^f · L_Φ(f)` varies `(f_1, ..., f_k)` over all of `f`, no single `g ∈ f` can
   contain the entire class `Σ_k^f · L_Φ(f)` simultaneously (proved for `f = poly` and `k = 1` in
   `Papers.arxiv_2406_08600.not_subsetlem_uniform_bound`). Stating Lemma 5.1 either with fixed
   witness-length indices (`Papers.arxiv_2406_08600.subset_lemma_fixed`,
   `Papers.arxiv_2406_08600.pi_subset_lemma_fixed`) or elementwise per language `L`
   (`Papers.arxiv_2406_08600.subset_lemma`) matches lines 541–558 verbatim and suffices directly
   for Lemma 5.4 (`Papers.arxiv_2406_08600.main_lemma_one`), Lemma 5.5
   (`Papers.arxiv_2406_08600.main_lemma_two`), and Theorem A
   (`Papers.arxiv_2406_08600.main_union_theorem`).

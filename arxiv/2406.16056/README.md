# Logics of Polyhedral Reachability (`arXiv:2406.16056`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package is a Lean 4 formalization of *Logics of polyhedral reachability* by Nick Bezhanishvili,
Laura Bussi, Vincenzo Ciancia, David Fernández-Duque, and David Gabelaia (`arXiv:2406.16056`). Every
compiled definition, lemma, proposition, and theorem of the source paper is formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no
external `megatheorem` axioms, reusing canonical `Mathlib` and `TauCeti` carriers for upper-set
Alexandroff topologies, continuous paths, intrinsic interiors, and geometric simplicial complexes.

## Source & Attribution

- **Title**: *Logics of polyhedral reachability*
- **Author(s)**: Nick Bezhanishvili, Laura Bussi, Vincenzo Ciancia, David Fernández-Duque, David Gabelaia
- **Copyright**: Copyright © 2024 Nick Bezhanishvili, Laura Bussi, Vincenzo Ciancia, David Fernández-Duque, David Gabelaia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16056 (`arXiv:2406.16056v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2406_16056.lean`](Papers/arxiv_2406_16056/) — top-level re-export umbrella.
- [`Syntax.lean`](Papers/arxiv_2406_16056/Syntax.lean) — language `ℒ_γ` (`Formula`), derived connectives, subformulas,
  classical tautologies, Hilbert systems `ALR` and `PLR`, Lemma `lem:diamU`, and derived `Grz`
  witness schemas.
- [`Semantics.lean`](Papers/arxiv_2406_16056/Semantics.lean) — topological and Alexandroff semantics (via
  `Topology.WithUpperSet` and `Path`), up-down paths (`UpDownPath`), Lemma `lemmUDR`, and soundness
  of `ALR` and `PLR` (Proposition `prop:sound`).
- [`Polyhedra.lean`](Papers/arxiv_2406_16056/Polyhedra.lean) — geometric simplicial complexes in
  `EuclideanSpace ℝ (Fin n)`, relative interiors (`simplexRelInterior`), Simplicial Partition Lemma,
  polyhedral models (`PolyhedralModel`), carrier map `ς` (`faceMap`), Kripke companion
  (`kripkeCompanion`), Lemma `lemmUDS`, and Lemma `lemmPoltoK`.
- [`Nerve.lean`](Papers/arxiv_2406_16056/Nerve.lean) — nerve poset `N(W)` (`NerveChain`), geometric realization
  (Theorem `theoNerve`), up-down morphisms (`IsUpDownMorphism`), Lemmas `lemmPmorphPreserve` and
  `lemmNerveMorph`, and finite-poset/polyhedral equivalence (Theorem `theoKripkePoly`).
- [`CanonicalFiltration.lean`](Papers/arxiv_2406_16056/CanonicalFiltration.lean) — `Λ`-consistency, Lindenbaum's lemma,
  maximal theories (`Theory`), canonical model (`canonicalModel`), Lemma `l:diam-witnessing`,
  adequate sets and Lemma `l:adequate-finite`, filtration `ℳ_Δ`, Lemma `sound`, characteristic
  formulas (`charWorld`, `charReach`), Lemma `l:compl`, Lemma `lem:quotient`, and Alexandroff
  completeness with FMP for `ALR` (`alr_complete_tfae`).
- [`PolyhedralCompleteness.lean`](Papers/arxiv_2406_16056/PolyhedralCompleteness.lean) — cut models (`CutWorld`,
  `cutModel`), repaired Grzegorczyk closure (`grzAdequateClosure`), Lemma `lem:diamGrz`,
  `lem_boxGrz`, Lemma `lem:path`, Lemma `lem:cutmodel`, Proposition `propGrz`, the Main Theorem on
  polyhedral completeness of `PLR` (`plr_complete_tfae`), the triangle example, and joint
  non-vacuity witnesses.

## Main Results

All public declarations live in `namespace Papers.arxiv_2406_16056`.

| Paper item (`main.tex`) | Lean declaration |
| :--- | :--- |
| Simplicial Partition Lemma (`main.tex:276-278`) | `simplicial_partition` |
| Lemma `lemmUDR` (`main.tex:381-392`) | `AlexandroffModel.reachRel_tfae` |
| Triangle Example (`main.tex:420-425`) | `triangleComplex`, `triangle_faceMap_examples` |
| Lemma `lemmUDS` (`main.tex:428-440`) | `PolyhedralModel.continuous_faceMap`, `PolyhedralModel.traversedFaces_iff_exists_upDownPath` |
| Lemma `lemmPoltoK` (`main.tex:456-459`) | `PolyhedralModel.sat_iff_kripkeCompanion` |
| Theorem `theoNerve` (`main.tex:477-479`) | `exists_polyhedralModel_nerve` |
| Lemma `lemmPmorphPreserve` (`main.tex:500-502`) | `IsUpDownMorphism.eval_eq_preimage` |
| Lemma `lemmNerveMorph` (`main.tex:513-515`) | `nerveModel_isUpDownMorphism_maxElem` |
| Theorem `theoKripkePoly` (`main.tex:526-528`) | `satisfiable_finitePoset_iff_polyhedral`, `valid_finitePoset_iff_polyhedral` |
| Proposition `prop:sound` (`main.tex:577-579`) | `alr_sound`, `plr_sound` |
| Lemma `lem:diamU` (`main.tex:648-650`) | `Provable.reach_imp_diamond` |
| Lemma `l:diam-witnessing` (`main.tex:668-670`) | `Theory.diamond_mem_iff` |
| Lemma `l:adequate-finite` (`main.tex:676-678`) | `smallestAdequate_finite` |
| Lemma `sound` (`main.tex:712-714`) | `filtrated_sound` |
| Characteristic Formula Lemma (`main.tex:738-748`) | `charReach_provable` |
| Lemma `l:compl` (`main.tex:771-773`) | `filtrated_compl` |
| Lemma `lem:quotient` (`main.tex:796-798`) | `filtratedModel_sat_iff` |
| Theorem (`ALR` completeness & FMP, `main.tex:803-805`) | `alr_complete_tfae` |
| Lemma `lem:diamGrz` (`main.tex:857-859`) | `lem_diamGrz`, `lem_boxGrz` |
| Lemma `lem:path` (`main.tex:865-867`) | `lem_path` |
| Lemma `lem:cutmodel` (`main.tex:880-883`) | `lem_cutmodel` |
| Proposition `propGrz` (`main.tex:918-920`) | `plr_complete_finitePoset` |
| Main Theorem (`PLR` polyhedral completeness, `main.tex:930-942`) | `plr_complete_tfae` |

## Formalization Notes

During formalization of `arXiv:2406.16056` (`main.tex`), three
localized discrepancies in intermediate statements were identified, verified by compiling
counterexamples under standard Lean axioms, and sharply repaired so that all downstream theorems
and the main completeness results hold without modification:

1. **Lemma `lemmUDS` (`main.tex:428-440`)**: Item (2) literally writes
   $N = \{\sigma_1, \ldots, \sigma_n\}$ (including the terminal endpoint $\sigma_n = \varsigma(y)$
   rather than only the strict interior faces $\{\sigma_1, \ldots, \sigma_{n-1}\}$) and item (1)
   states "traversing all the elements of $N$" rather than equality with the exact set of faces
   traversed on $(0, 1)$. On the 1-simplex complex `unitIntervalComplex` with edge $e = \{0, (1)\}$,
   endpoints $x = 0$, $y = (1)$, and $N = \{e\}$, there exists a continuous path $\pi$ from $x$ to
   $y$ whose traversed face set equals $N$ (and in particular contains $N$), yet no up-down path
   $(\sigma_0, \ldots, \sigma_n)$ from $\varsigma(x)$ to $\varsigma(y)$ satisfies
   $\{\sigma_1, \ldots, \sigma_n\} = N$ because $\sigma_n = \varsigma(y) = \{(1)\} \notin N$. This
   is formalized in `Papers.arxiv_2406_16056.lemmUDS_literal_counterexample`. The sharp repaired
   statement (`Papers.arxiv_2406_16056.PolyhedralModel.traversedFaces_iff_exists_upDownPath`)
   equates the exact set of faces traversed on $(0, 1)$ with the strict interior
   $\{\sigma_1, \ldots, \sigma_{2j-1}\}$ of an up-down path from $\varsigma(x)$ to $\varsigma(y)$,
   which directly yields Lemma `lemmPoltoK`.

2. **Up-down morphism atomic condition `(atom)` (`main.tex:487`)**: The definition of up-down
   morphism literally states only the forward inclusion $w \in \llbracket p \rrbracket \Rightarrow
   f(w) \in \llbracket p \rrbracket'$. Under this one-directional condition alone, Lemma
   `lemmPmorphPreserve` ($\llbracket \varphi \rrbracket = f^{-1}(\llbracket \varphi \rrbracket')$,
   `main.tex:500-502`) does not hold: on a one-point poset with empty valuation mapped to a
   one-point poset with universal valuation, all three literal clauses hold yet
   $\llbracket p \rrbracket = \emptyset \neq \{()\} = f^{-1}(\llbracket p \rrbracket')$. This is
   formalized in `Papers.arxiv_2406_16056.upDownMorphism_literal_counterexample`. Using the
   standard biconditional atomic clause $w \in \llbracket p \rrbracket \Leftrightarrow
   f(w) \in \llbracket p \rrbracket'$ in `Papers.arxiv_2406_16056.IsUpDownMorphism` restores
   Lemma `lemmPmorphPreserve` and Lemma `lemmNerveMorph` (the nerve map $\max$ satisfies both
   directions by definition of the nerve valuation).

3. **Grzegorczyk filtration closure $\Sigma_1$ (`main.tex:817`) and Lemma `lem:path`
   (`main.tex:865-876`)**: Under the paper's primitive $\Box$-grammar (`main.tex:305`, with
   $\Diamond \varphi := \neg \Box \neg \varphi$), the literal definition
   $\Sigma_1 = \Sigma \cup \{\Diamond(\neg \varphi \land \Diamond \varphi) \mid
   \Diamond \varphi \in \Sigma\} \cup \{\Diamond(\varphi \land \neg \psi) \mid
   \gamma(\varphi, \psi) \in \Sigma\}$ omits the box-form Grzegorczyk witnesses
   $\Box(\varphi \to \Box \varphi)$ for $\Box \varphi \in \Sigma$, as well as the iterated
   Grzegorczyk witnesses $\Diamond(\neg(\varphi \land \neg \psi) \land
   \Diamond(\varphi \land \neg \psi))$ needed in the same-cluster case of Lemma `lem:path`.
   In particular, for $\varphi = \Box p$ and $\Sigma = \mathrm{smallestAdequate}(\{\Box p\})$,
   $\Sigma$ contains no $\Diamond$- or $\gamma$-formulas, so the literal closure
   `literalGrzClosure Σ` introduces no new $\Box$-formulas and Lemma `lem:cutmodel` fails at the
   `PLR`-theory of the bottom world of the two-point poset $(0 < 1, \llbracket p \rrbracket = \{0\})$,
   as formalized in `Papers.arxiv_2406_16056.cutModel_literal_sigma1_counterexample`. Closing
   $\Sigma$ additionally under $\{\Box(\varphi \to \Box \varphi) \mid \Box \varphi \in \Sigma\}$
   and $\{\Diamond(\neg(\varphi \land \neg \psi) \land \Diamond(\varphi \land \neg \psi)) \mid
   \gamma(\varphi, \psi) \in \Sigma\}$ before taking the smallest adequate set
   (`Papers.arxiv_2406_16056.grzAdequateClosure`) preserves finiteness and proves Lemmas
   `lem:diamGrz`, `lem_boxGrz`, `lem:path` (including all same-cluster cases), `lem:cutmodel`,
   Proposition `propGrz`, and the Main Theorem (`plr_complete_tfae`) in full.

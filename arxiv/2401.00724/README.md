# Formalization of "A Note on Matching Variables to Equations" (`arXiv:2401.00724`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Attila Joó, *"A Note on Matching Variables to Equations"*
(`arXiv:2401.00724`), proving all theorems, observations, corollaries, and cited infinite-matroid
prerequisites (Aharoni–Pouzet bijective base exchange for finitary matroids and Afzali
Borujeni–Bowler / Bruhn–Diestel thin-sum cofinitary matroids) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

1. **Quantifier domain typo in Corollary**
   (`A_note_on_matching_variables_to_equations.tex:252`,
   `arXiv:2401.00724`):

   - **Compiled statement**: Given a cofinitary matroid $M$, an independent set $J$, and a base
     $B$, the statement asks for an injection $f : J \to B$ such that $(B \setminus \{f(x)\})
     \cup \{x\}$ is a base "for each $x \in B$."
   - **Note**: Because the domain of $f$ is $J$ rather than $B$, the expression $f(x)$ is
     not in scope when $x \in B \setminus J$, and in general $B \not\subseteq J$ (even for
     nonempty infinite cofinitary non-finitary matroids, witnessed by
     `Papers.arxiv_2401_00724.cor_reduced_dual_of_AP_base_not_subset_indep` on
     `(unifOn Set.univ 1)✶` on `ℕ`).
   - **Resolution**: Both the proof on lines 254–256 (extending $J$ to a base $B_0 \supseteq J$,
     applying `\label{thm: dual of AP}` + `\label{obs: reform}` to $(B_0, B)$, and restricting
     the resulting bijection $B_0 \to B$ to $J$) and the paper's application on line 269 ("for
     each $j \in J$") establish the intended statement with quantifier `for each x ∈ J`. We
     formalize the amended theorem in `Papers.arxiv_2401_00724.cor_reduced_dual_of_AP`, and
     all downstream results (`Papers.arxiv_2401_00724.thm_main`) go through verbatim.

## Source & Attribution

- **Title**: *A Note on Matching Variables to Equations*
- **Author(s)**: Attila Joó
- **Copyright**: Copyright © 2024 Attila Joó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00724 (`arXiv:2401.00724v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Dependencies

- **Axioms**: Every declaration in `Papers.arxiv_2401_00724` and its `PaperLib` prerequisites
  depends solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero external megatheorems and zero open conjectures.
- **Source Repair**: Corollary 3.3 prints `x ∈ B` for the
  domain of `f : J → B`; the formalization proves the intended `x ∈ J` statement together with
  a separation witness showing `¬ (B ⊆ J)` in general (see `## Formalization Notes`).

## Module Map

### Paper-Independent `PaperLib` Modules

- `PaperLib/Combinatorics/Matroid/FinitaryBaseExchange.lean`:
  Aharoni–Pouzet Bijective Base Exchange Theorem (`Matroid.IsBase.exists_sdiff_exchange_equiv_of_finitary`,
  `Matroid.IsBase.exists_exchange_equiv_of_finitary`,
  `Matroid.IsBase.exists_reverse_exchange_equiv_of_finitary`), base exchange graph
  (`Matroid.baseExchangeGraph`), finite bottom degrees, $\mu$-admissibility via transfinite
  induction, and an infinite disjoint-sum witness on `ℕ`.
- `PaperLib/Combinatorics/Matroid/ThinSum.lean`:
  Thin families (`Matroid.IsThinOn`), thin linear independence (`Matroid.ThinIndep`),
  quotient-dual vector matroid (`Matroid.thinDualMatroid`), cofinitary thin-sum matroids
  (`Matroid.thinSumMatroid`, `Matroid.instCofinitaryThinSumMatroid`,
  `Matroid.thinSumMatroid_indep_iff`), and a cofinitary non-finitary witness over `ℚ` on `ℕ`.

### Paper Formalization Modules (`Papers.arxiv_2401_00724`)

- `Papers/arxiv_2401_00724/CofinitaryExchange.lean`:
  `thm_AP_base_exch`, `thm_dual_of_AP`, `obs_reform`, `cor_reduced_dual_of_AP`,
  `cor_reduced_dual_of_AP_base_not_subset_indep`, and `thm_dual_of_AP_infinite_witness`.
- `Papers/arxiv_2401_00724/Matching.lean`:
  `thm_thin_cofin`, `thm_main`, `thm_main_curry`, and `thm_main_infinite_witness`.
- `Papers/arxiv_2401_00724.lean`:
  Root re-export module for `Papers.arxiv_2401_00724`.

## Source Correspondence

| Source Item (`A_note_on_matching_variables_to_equations.tex`) | Lean Declaration | Notes |
| --- | --- | --- |
| Theorem (`\label{thm: main}`, L117–122, L259–275) | `Papers.arxiv_2401_00724.thm_main` (+ `thm_main_curry`, `thm_main_infinite_witness`) | Arbitrary universes `I`, `J`, field `F`; proved via thin-sum matroids on `I ⊕ J` |
| Theorem (`\label{thm: AP Base exch}`, L181–185) | `Papers.arxiv_2401_00724.thm_AP_base_exch` / `Matroid.IsBase.exists_exchange_equiv_of_finitary` | Cited Aharoni–Pouzet (1991, Thm. 2.1); proved under standard Lean axioms |
| Thin family & independence (L192–196) | `Matroid.IsThinOn`, `Matroid.ThinIndep` | Defined in `PaperLib/Combinatorics/Matroid/ThinSum.lean` |
| Theorem (`\label{thm: thin cofin}`, L197–199) | `Papers.arxiv_2401_00724.thm_thin_cofin` / `Matroid.thinSumMatroid_indep_iff` | Cited Afzali Borujeni–Bowler (2015, Cor. 3.4); proved via quotient vector matroids |
| Theorem (`\label{thm: dual of AP}`, L204–231) | `Papers.arxiv_2401_00724.thm_dual_of_AP` (+ `thm_dual_of_AP_infinite_witness`) | WLOG contraction/deletion reduction + dualization to `M✶` |
| Observation (`\label{obs: reform}`, L233–248) | `Papers.arxiv_2401_00724.obs_reform` | Equivalence of forward and reverse base-exchange forms |
| Corollary (`\label{cor: reduced dual of AP}`, L249–256) | `Papers.arxiv_2401_00724.cor_reduced_dual_of_AP` (+ `cor_reduced_dual_of_AP_base_not_subset_indep`) | Domain typo `x ∈ B` repaired to `x ∈ J` (see `## Formalization Notes`) |

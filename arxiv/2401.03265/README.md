# Finite Hilbert systems for Weak Kleene logics (`arXiv:2401.03265`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Finite Hilbert systems for Weak Kleene logics*
- **Authors**: Vitor Greati, Sérgio Marcelino, and Umberto Rivieccio
- **Identifiers**: `arXiv:2401.03265` (staged `2024-01-06`), DOI `10.1007/s11225-023-10079-w`
- **Source entrypoint**: `templateArxiv.tex`
- **Lean umbrella**: `Papers.arxiv_2401_03265` ([`Papers/arxiv_2401_03265.lean`](Papers/arxiv_2401_03265/))

## Formalization Notes

Formalized source: Vitor Greati, Sérgio Marcelino, and Umberto Rivieccio, *Finite Hilbert systems
for Weak Kleene logics*, `arXiv:2401.03265` (staged `2024-01-06`, Springer DOI
`10.1007/s11225-023-10079-w`), compiled via `templateArxiv.tex`.

None.

Every compiled definition, inference-rule schema, lemma, proposition, corollary, theorem, example,
and remark in Sections 2–5 holds under its stated hypotheses and the paper's standing assumption
that schematic meta-variables ($p, q, r, s \in P$) are pairwise distinct elements of a variable
supply $P$.

## Source & Attribution

- **Title**: *Finite Hilbert systems for Weak Kleene logics*
- **Author(s)**: Vitor Greati, Sérgio Marcelino, Umberto Rivieccio
- **Copyright**: Copyright © 2024 Vitor Greati, Sérgio Marcelino, Umberto Rivieccio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03265 (`arXiv:2401.03265v2`); DOI: https://doi.org/10.1007/s11225-023-10079-w
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered material**: Every formalizable compiled mathematical definition, rule schema, lemma,
  proposition, corollary, theorem, example, and remark in Sections 2–5 of `templateArxiv.tex`
  (`preliminaries.tex`, `hilbert-style-systems-intro.tex`, `pwk.tex`, and `bk.tex`). Sections 1
  (`introduction.tex`) and 6 (`final_remarks.tex`) contain introductory and concluding prose with
  no formal statements; commented draft fragments and unused templates in the source folder are
  outside compiled scope.
- **Variable-type generality**: Each Hilbert calculus is parameterized over an arbitrary
  propositional variable type `P` rather than a fixed countable atom type. Where the paper chooses
  distinct atoms $p, q, r, s \in P$, the formalization states the corresponding pairwise distinctness
  hypotheses (`p ≠ q` for $\mathsf{R}_{\mathbf{CL}}$, $\mathsf{R}_{\mathbf{PWK}}$,
  $\mathsf{R}_{\mathbf{BK}}$, $\mathsf{R}_{\mathbf{BK}\star}$; pairwise distinct `p, q, r` for
  $\mathcal{H}_{\mathbf{CL}}$, $\mathcal{H}_{\mathbf{PWK}}$; pairwise distinct `p, q, r, s` for
  $\mathcal{H}_{\mathbf{BK}}$), and jointly instantiates them on finite carriers `Fin 3`
  (`WeakKleene.hPwk_fin3_witness`) and `Fin 4` (`WeakKleene.hBk_fin4_witness`).

## Module Structure and Source Correspondence

| Module | Paper Section | Source Items Covered | Key Lean Declarations (`WeakKleene.*`) |
|:--- |:--- |:--- |:--- |
| [`Semantics.lean`](Papers/arxiv_2401_03265/Semantics.lean) | §2 (`preliminaries.tex`) | $\Sigma_{\land\lor\neg}$, $\mathbf{B}$, $\mathbf{B}_{\mathbf{u}}$, $\mathbb{M}_{\mathbf{CL}}$, $\mathbb{M}_{\mathbf{PWK}}$, $\mathbb{M}_{\mathbf{BK}}$, `the:infectious_value_propagates`, `the:pwkcltheorem`, `the:bkcltheorem` | `sigInfec`, `clMat`, `WeakKleeneVal`, `pwkMat`, `bkMat`, `infectious_value_propagates`, `infectious_value_propagates_kAry`, `pwk_eq_left_variable_inclusion_cl`, `bk_eq_right_variable_inclusion_cl` |
| [`Examples.lean`](Papers/arxiv_2401_03265/Examples.lean) | §3 (`hilbert-style-systems-intro.tex`) | `example:proofs-in-cl-setfmla`, $\mathsf{R}_{\mathbf{CL}}$, `ex:derivations-classical`, `fig:proofs-in-cl-setset`, `fact:axiomat-monadic-matrices`, `fact:bk-pwk-monadic` | `hCl`, `hCl_id_seq`, `hCl_id_provable`, `rCl`, `rClFig2ImpRefl`, `rClFig2Demorgan`, `rCl_isAnalytic_and_complete`, `axiomat_monadic_matrices`, `thetaPwkBk`, `pwkMat_and_bkMat_monadic`, `caleiroMarcelino_pwkMat_and_bkMat` |
| [`PwkSetSet.lean`](Papers/arxiv_2401_03265/PwkSetSet.lean) | §4 (`pwk.tex`) | 20-schema $\mathsf{R}_{\mathbf{PWK}}$, soundness, $\{p, \neg p\}$-analyticity, completeness | `rPwkRule1`–`rPwkRule20`, `rPwk`, `rPwk_isFinitary`, `rPwk_finite_schemas`, `rPwk_soundForMatrix`, `rPwk_isThetaAnalytic_and_complete`, `rPwk_isThetaAnalytic`, `rPwk_setSetProvable_eq_pwkMat` |
| [`PwkAxioms.lean`](Papers/arxiv_2401_03265/PwkAxioms.lean) | §4 (`pwk.tex`) | `fact:setfmla-from-setset`, `fact:pwk-satisf-disj`, 23-schema $\mathcal{H}_{\mathbf{PWK}}$, completeness | `setfmla_from_setset`, `pwk_hasDisjProp`, `hPwkRule1`–`hPwkRule23`, `hPwk`, `hPwk_sound`, `hPwk_setFmlaProvable_eq_pwkMat`, `hPwk_fin3_witness` |
| [`BkSetSet.lean`](Papers/arxiv_2401_03265/BkSetSet.lean) | §5 (`bk.tex`) | 20-schema $\mathsf{R}_{\mathbf{BK}}$, soundness, $\{p, \neg p\}$-analyticity, completeness, matrix & calculus dualization remark | `rBkRule1`–`rBkRule20`, `rBk`, `rBk_soundForMatrix`, `rBk_isThetaAnalytic_and_complete`, `dualTerm`, `dualMat`, `bkMat_setSetRel_iff_pwkMat_dual`, `dualizeSetSetCalculus`, `rPwk_dualize_eq_rBk` |
| [`BkStarSetSet.lean`](Papers/arxiv_2401_03265/BkStarSetSet.lean) | §5 (`bk.tex`) | `fact:no-disj-no-ded-theo`, $\mathsf{R}_{\mathbf{BK}\star}$, equivalence with $\mathsf{R}_{\mathbf{BK}}$, `ex:demorgan`, non-analyticity remark | `bk_not_hasDisjProp`, `bk_not_hasDedProp`, `bk_no_disj_no_ded`, `rBkStar`, `rBkStar_setSetProvable_eq_rBk`, `rBkStar_setSetProvable_eq_bkMat`, `rBkStar_demorgan_provable`, `not_rBkStar_isThetaAnalytic` |
| [`BkLifting.lean`](Papers/arxiv_2401_03265/BkLifting.lean) | §5 (`bk.tex`) | `def:lifted`, `def:containment_condition`, `def:bksetfmla` (47-schema $\mathcal{H}_{\mathbf{BK}}$), `lem:soundness`, `prop:basic_deriv_rules_bk`, `lem:liftedderivableor`, `coro:liftderivableimp`, `coro:lift_derivable_rules`, `prop:dedtheclassphi` | `orLiftRule`, `impLiftRule`, `SatisfiesContainmentCondition`, `hBk`, `hBk_schemas_eq_containmentFilter`, `hBk_soundForMatrix`, `hBk_derive_rule25`–`hBk_derive_rule28`, `hBk_orLift_erase_oneStar`, `hBk_impLift_erase_oneStar`, `hBk_lift_derivable_without_oneStar`, `hBk_dedthe_without_oneStar` |
| [`BkAxioms.lean`](Papers/arxiv_2401_03265/BkAxioms.lean) | §5 (`bk.tex`) | Derived rules $\mathbf{BK}_{29}$–$\mathbf{BK}_{30}$, `prop:negdedthe`, `prop:dedthewithexppsi`, `lem:disjunction`, completeness of $\mathcal{H}_{\mathbf{BK}}$ | `hBk_derive_rule29`, `hBk_derive_rule30`, `hBk_neg_dedthe`, `hBk_dedthe_with_explosion`, `hBk_disjunction`, `hBk_setFmlaProvable_eq_bkMat`, `hBk_fin4_witness` |

## Highlighted Results

1. **Variable-Inclusion Characterization (§2)**:
   `WeakKleene.pwk_eq_left_variable_inclusion_cl` and `WeakKleene.bk_eq_right_variable_inclusion_cl`
   prove that $\mathbf{PWK}$ and $\mathbf{BK}$ coincide with the left and right variable inclusion
   companions of classical logic (`clMat`), via infectious propagation of $\mathbf{u}$
   (`WeakKleene.infectious_value_propagates`).
2. **Finite Analytic $\textsc{Set-Set}$ Systems (§3–§5)**:
   $\mathbb{M}_{\mathbf{PWK}}$ and $\mathbb{M}_{\mathbf{BK}}$ are monadic with separator set
   $\Theta = \{p, \neg p\}$ (`WeakKleene.pwkMat_and_bkMat_monadic`). The finite 20-schema calculi
   `WeakKleene.rPwk` and `WeakKleene.rBk` are both $\{p, \neg p\}$-analytic and complete for
   $\rhd_{\mathbf{PWK}}$ and $\rhd_{\mathbf{BK}}$ (`WeakKleene.rPwk_isThetaAnalytic_and_complete`,
   `WeakKleene.rBk_isThetaAnalytic_and_complete`), and literally dual to each other
   (`WeakKleene.rPwk_dualize_eq_rBk`).
3. **Finite Single-Conclusion System for $\mathbf{PWK}$ (§4)**:
   Since $\vdash_{\mathbf{PWK}}$ satisfies the Shoesmith–Smiley disjunction condition `(disj)`
   (`WeakKleene.pwk_hasDisjProp`), disjunction lifting yields the 23-schema finite $\textsc{Set-Fmla}$
   axiomatization `WeakKleene.hPwk` (`WeakKleene.hPwk_setFmlaProvable_eq_pwkMat`).
4. **Finite Single-Conclusion System for $\mathbf{BK}$ (§5)**:
   Because no binary formula satisfies `(disj)` or `(ded)` in $\vdash_{\mathbf{BK}}$
   (`WeakKleene.bk_no_disj_no_ded`), the paper first transforms $\mathsf{R}_{\mathbf{BK}}$ into the
   semi-single-conclusion calculus $\mathsf{R}_{\mathbf{BK}\star}$ (which preserves completeness
   while losing $\{p, \neg p\}$-analyticity: `WeakKleene.not_rBkStar_isThetaAnalytic`), then
   replaces the single remaining branching rule $\mathbf{BK}^{\rhd}_{20}$ using the 47-schema
   containment-lifted calculus `WeakKleene.hBk` (`hBkRule1Star`, the 23 base rules, and their
   $\lor$-lifts). Contextual deduction without explosion (`hBk_dedthe_without_oneStar`), negation
   deduction (`hBk_neg_dedthe`), explosion elimination (`hBk_dedthe_with_explosion`), and the
   contextual disjunction rule (`hBk_disjunction`) establish completeness:
   `WeakKleene.hBk_setFmlaProvable_eq_bkMat`.

# Formalization of *An excursion into Dialectica and Differentiation*

Lean 4 formalization of Davide Barbarossa, *An excursion into Dialectica and Differentiation*
(`arXiv:2410.22494`). All definitions and proofs are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An excursion into Dialectica and Differentiation*
- **Author(s)**: Davide Barbarossa
- **Copyright**: Copyright © 2024 Davide Barbarossa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22494 (`arXiv:2410.22494`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

Every compiled definition, lemma, proposition, theorem, corollary, remark, and example in
`main.tex` (Sections 2–4 and Appendix A) is formalized in
`namespace Papers.arxiv_2410_22494` using canonical upstream carriers:
`CategoryTheory.Dial`, `CategoryTheory.Cokleisli`, `CategoryTheory.Limits.IsPullback`,
`CategoryTheory.MonoidalClosed`, `CategoryTheory.SymmetricCategory`,
`CategoryTheory.CartesianReverseDerivativeCategory`,
`PaperLib.CategoryTheory.TangentCategory.ReverseTangentCategory`,
`PaperLib.CategoryTheory.TangentCategory.DualDifferentialBundle`, `CategoryTheory.EuclideanCat`, and
`PaperLib.CategoryTheory.FinHilbCat`. Section 5 (*Future work questions*) contains open-ended discussion
and questions rather than theorem statements.

One side-condition discrepancy encountered during formalization — in Theorem 2.6(2) and
Corollary 2.7 (`main.tex:450-552`) — is formally analyzed via concrete counterexamples in
`RelCat.{0}` and repaired with a minimal sharp hypothesis (`BowtieFstIrrel`); see
`## Formalization Notes` below.

## Formalization Notes

### Theorem 2.6(2) and Corollary 2.7 (`main.tex:450-552`, `arXiv:2410.22494`)

In the proof of Theorem 2.6(2) (Case $M = P Q$, `main.tex:513-544`), the paper
applies the additive rule $(+)$ of Figure 3 (`main.tex:398-425`) to decompose
the counter relation into two terms required to share the same first component
$\mathrm{prom}\,h ; f_{\vec a^j}^j$ (`main.tex:523-526`):

1. At `main.tex:528-530`, the induction hypothesis IH2 on $P$ yields first component
   $\mathrm{restr}(\mathrm{prom}\,h ; p_{\vec a^j}^j,\, q(\vec a))$ (fixing $Q$'s argument to the
   constant $q(\vec a)$ while varying $x_j$ in $P$), which is implicitly identified with
   $\mathrm{prom}\,h ; f_{\vec a^j}^j$.
2. At `main.tex:543`, rule $(\mathsf{bind})$ yields first component
   $\mathrm{prom}(\mathrm{prom}\,h ; q_{\vec a^j}^j) ; \mathrm{uncurry}(p(\vec a))$ (fixing
   $P$'s function to the constant $p(\vec a)$ while varying $x_j$ in $Q$), and the proof asserts
   that this equals $\mathrm{prom}\,h ; f_{\vec a^j}^j$.

Both first-component equalities fail whenever $x_j$ occurs free in both $P$ and $Q$, and in fact
the literal statements of Theorem 2.6(2) and Corollary 2.7 fail without an additional first-component
condition on the ground counter relation $\bowtie_\alpha^A$:

- **Proof-step counterexamples** (`Papers/arxiv_2410_22494/LogicalRelations.lean`): in the
  relational model `CategoryTheory.RelCat.{0}` with ground object `PUnit`,
  $M = x (x y)$ in context $\Gamma = [\alpha \to \alpha, \alpha]$, variable $x_j = x$, and
  $h = d_{\alpha \to \alpha}$,
  `Papers.arxiv_2410_22494.app_proof_step1_counterexample` and
  `Papers.arxiv_2410_22494.app_proof_step2_counterexample` disprove both asserted equalities.
- **Statement counterexample** (`Papers/arxiv_2410_22494/DiffLambdaEquiv.lean`):
  `Papers.arxiv_2410_22494.main_logical_relations_counterexample` constructs in
  `CategoryTheory.RelCat.{0}` over `Unit`, using the bilinear term $M = z\,y\,y$ in
  $\Gamma = [\alpha \to \alpha \to \alpha, \alpha]$ and $j = y$, ground relations satisfying all
  standing rules of `GroundRules` (Figure 3), a related substitution, and a related continuation
  for which both Corollary 2.7 (`dial_rev_cor`) and Theorem 2.6(2)
  (`main_logical_relations_counter`) fail.
- **Sharp repair**: adding the minimal ground-level first-component irrelevance hypothesis
  `Papers.arxiv_2410_22494.BowtieFstIrrel` (which in the presence of rule $(0)$ and `add_zero`
  is equivalent to allowing distinct first components in rule $(+)$, and holds whenever
  $\bowtie_\alpha^A$ is lifted from a binary syntactic relation $\bowtie^{\partial\lambda}$
  independently of $f$) repairs the application case and recovers Theorem 2.6
  (`main_logical_relations`, `main_logical_relations_witness`, `main_logical_relations_counter`),
  Corollary 2.7 (`dial_rev_cor`), Remark 2.8 (`dial_rev_single_var`), and the forward direction of
  Proposition 2.10 (`kpTheorem410_of_main`, `kpTheorem410_witness_of_main`,
  `kpTheorem410_counter_cor_of_main`, `kpTheorem410_counter_of_main`), with concrete non-vacuous
  instantiations on `RelCat.{0}` (`rel_main_logical_relations_witness`, `rel_pm_to_me_witness`).
  In the reverse direction of Proposition 2.10, `main_witness_of_kpTheorem410`,
  `dial_rev_cor_of_kpTheorem410`, and `main_counter_of_kpTheorem410` recover Theorem 2.6(1),
  Corollary 2.7, and full Theorem 2.6(2) directly from `FullComplete`, `PMToMeGroundRules`
  (rules `(1)`, `(3)`, `(4)` of Figure 4), `KPTheorem410`, and the standing `GroundRules`
  without requiring `BowtieFstIrrel`.

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2410_22494.lean` | Umbrella export importing all 9 modules |
| `Papers/arxiv_2410_22494/Lenses.lean` | Dependent lenses `Lens`, simple lenses `ELens`, De Paiva's `Dial`, extended Dialectica `EDial`, Props 4.3, 4.4, A.1, Lem A.2 |
| `Papers/arxiv_2410_22494/ReverseDiffLenses.lean` | CRDC and reverse tangent embeddings into `ELens`/`Lens` (Props 3.7, 3.8, Cor 4.5(2)) with `EuclideanCat` and `FinHilbCat` witnesses |
| `Papers/arxiv_2410_22494/Syntax.lean` | `STLC` and $\mathbf{P}$ syntax, equational theories, syntactic categories `STLCCat`/`PCat`, and `Multiset` model |
| `Papers/arxiv_2410_22494/DialecticaTransform.lean` | Figure 1 Dialectica transformation (`WType`, `CType`, `dialW`, `dialC`), Prop 4.7 (`dialToELens`), Cor 4.8 (`dialToEDial`) |
| `Papers/arxiv_2410_22494/DiffLinearCat.lean` | `CMonEnriched`, `ClassicalDiLLCategory`, promotion, deriving transformation, coKleisli finite products |
| `Papers/arxiv_2410_22494/DiffLinearLenses.lean` | Pushforward, restriction, context operations, Lem 2.5 (chain rule), Prop 3.5 (`dillToELens`), Cor 4.5(1) |
| `Papers/arxiv_2410_22494/RelModel.lean` | Concrete `RelCat` model of `ClassicalDiLLCategory` and Fig. 5 ($x \mapsto x^3$) counterexample |
| `Papers/arxiv_2410_22494/LogicalRelations.lean` | Def 2.3, Lem 2.4, proof-step counterexamples, `BowtieFstIrrel`, Thm 2.6, Cor 2.7, Rmk 2.8, `RelCat.{0}` instantiation |
| `Papers/arxiv_2410_22494/DiffLambdaEquiv.lean` | `ST∂λC` syntax/semantics, Prop 2.10 (comparison with Kerjean–Pédrot Theorem 4.10), `main_logical_relations_counterexample`, `RelCat.{0}` instantiation |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2410_22494.*`) | Module |
| :--- | :--- | :--- |
| Fig. 1 (`fig:Pdial`), `STLC` & $\mathbf{P}$ | `SType`, `STerm`, `SEqv`, `PType`, `PTerm`, `PEqv`, `WType`, `CType`, `STerm.dialW`, `STerm.dialC` | `Syntax.lean`, `DialecticaTransform.lean` |
| Sec. 2.2 Notes (DiLL categories) | `CMonEnriched`, `ClassicalDiLLCategory`, `prom`, `derivingTrans`, `coKlProdIso` | `DiffLinearCat.lean` |
| Def. 2.3 (`def:log_rels`) | `simRel`, `bowtieRel` | `LogicalRelations.lean` |
| Lem. 2.4 (`lm:lift`) | `GroundRules`, `simRel_eqv`, `bowtieRel_eqv`, `bowtieRel_zero`, `bowtieRel_add`, `bowtieRel_bind`, `bowtieRel_eval`, `bowtieRel_d` | `LogicalRelations.lean` |
| Lem. 2.5 (`lm:chain_rule`) | `pushforwardAt_fixOthers_evalApp` | `DiffLinearLenses.lean` |
| Thm. 2.6 (`th:main`) | `main_logical_relations`, `main_logical_relations_witness`, `main_logical_relations_counter` (under `BowtieFstIrrel`; counterexamples `app_proof_step1_counterexample`, `app_proof_step2_counterexample`, `main_logical_relations_counterexample`) | `LogicalRelations.lean`, `DiffLambdaEquiv.lean` |
| Cor. 2.7 (`cor:dial_rev`) | `dial_rev_cor` | `LogicalRelations.lean` |
| Rmk. 2.8 (`rmk:dial_rev`) | `dial_rev_single_var` | `LogicalRelations.lean` |
| Prop. 2.10 (`prop:Pm_to_me`) | `pm_to_me_lift`, `pm_to_me_rule1`–`pm_to_me_rule4`, `kpTheorem410_of_main`, `kpTheorem410_witness_of_main`, `kpTheorem410_counter_cor_of_main`, `kpTheorem410_counter_of_main`, `main_witness_of_kpTheorem410`, `dial_rev_cor_of_kpTheorem410`, `main_counter_of_kpTheorem410` | `DiffLambdaEquiv.lean` |
| Fig. 5 (`fig:tom`, $x \mapsto x^3$) | `powellFigDerivation`, `powellDialecticaWitness`, `powellDialBwd_ne_powellRevDiff` | `RelModel.lean` |
| Def. 3.2 (`def:lenses`) | `Lens`, `Lens.instCategory` | `Lenses.lean` |
| Def. 3.3 (`def:ELens`) | `ELens`, `ELens.instCategory`, `ELens.toLens` | `Lenses.lean` |
| Prop. 3.5 (`prop:difcat_to_lenses`) | `dillToELens` | `DiffLinearLenses.lean` |
| Prop. 3.7 (`prop:revdifcat_to_lenses`) | `revDiffToELens` | `ReverseDiffLenses.lean` |
| Prop. 3.8 (`prop:revtangcat_to_lenses`) | `DualDiffBun.toLens`, `revTangBundle`, `revTangToLens`, `finHilb_revTangToLens_iso_revDiffToELens` (over `PaperLib.CategoryTheory.TangentCategory.ReverseTangentCategory`) | `ReverseDiffLenses.lean` |
| Def. 4.1 (`def:dial_cat`) | `CategoryTheory.Dial` (reused from Mathlib) | `Lenses.lean` |
| Prop. 4.3 (`prop:G`) | `ELens.toDial` | `Lenses.lean` |
| Prop. 4.4 (`prop:Giso`) | `EDial`, `ELens.toEDial`, `EDial.toELens`, `ELens.equivEDial`, `EDial.toDial` | `Lenses.lean` |
| Cor. 4.5 (`cor:no_subsets`) | `dillToDial_eq_comp`, `revDiffToDial_eq_comp` | `DiffLinearLenses.lean`, `ReverseDiffLenses.lean` |
| Prop. 4.7 (`prop:dial_to_ElensP`) | `dialToELens`, `dial_lens_isPullback` | `DialecticaTransform.lean` |
| Cor. 4.8 (`cor:dial=functor`) | `dialToEDial`, `dialToEDial_map_F_comp_ret` | `DialecticaTransform.lean` |
| Prop. A.1 (`prop:lens_well_def`) | `Lens.instCategory`, `isPullback_lensComp` | `Lenses.lean` |
| Lem. A.2 (`lm:tec_lm`) | `isPullback_prod_map_comp` | `Lenses.lean` |

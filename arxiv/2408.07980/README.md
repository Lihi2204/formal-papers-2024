# Efficiently Grounding FOL Using Bit Vectors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, bit vector representation, grounding
transformations, and worked examples from Lucas Van Laer, Simon Vandevelde, and Joost Vennekens,
*"Efficiently grounding FOL using bit vectors"* (`arXiv:2408.07980`, 2024).

## Source & Attribution

- **Title**: *Efficiently grounding FOL using bit vectors*
- **Author(s)**: Lucas Van Laer, Simon Vandevelde, Joost Vennekens
- **Copyright**: Copyright © 2024 Lucas Van Laer, Simon Vandevelde, Joost Vennekens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07980 (`arXiv:2408.07980v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, algorithm, proposition, bit vector operation,
grounding reduction, and worked example in Sections 2–5 of `main.tex`
is formalized and proved unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2408_07980`. Section 7 (*Evaluation*, Table 1, Figures 1–2) reports
empirical runtime benchmarks of the Rust grounder SLI and contains no mathematical claims to
formalize.

## Module Structure

| Module | Source section | Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2408_07980.lean`](Papers/arxiv_2408_07980/) | Umbrella | Public re-export of all five formalization modules |
| [`TypedFO.lean`](Papers/arxiv_2408_07980/TypedFO.lean) | Section 2 (`main.tex:120-154`) | Typed first-order signatures/structures, variable layouts, typed quantifiers, Model Expansion (`MX`), and grounding equivalence |
| [`SatisfyingSets.lean`](Papers/arxiv_2408_07980/SatisfyingSets.lean) | Section 3 (`main.tex:155-260`) | Satisfying sets `[\phi :: \vec{x}]_S`, naive enumeration (`alg:naive`), and Propositions 1–4 (`prop:satsetops`, `prop:varadd`, `prop:varswap`, `prop:quant`) |
| [`BitVectorImpl.lean`](Papers/arxiv_2408_07980/BitVectorImpl.lean) | Section 4 (`main.tex:360-673`) | Lexicographical tuple indexing, `BitVec` representation, bitwise connectives, variable insertion/replication, variable swap/2D transpose, slicewise quantifier collapse, and term value vectors |
| [`Grounding.lean`](Papers/arxiv_2408_07980/Grounding.lean) | Section 5 (`main.tex:674-698`) | Guarded bit-vector grounding, capture-avoiding `2^m`-way quantification splitting, and end-to-end quantifier-free grounding theorems |
| [`Examples.lean`](Papers/arxiv_2408_07980/Examples.lean) | Examples 1–3 & §4 matrices | Worked Examples 1–3, Section 4 bit matrix computations, and a multi-sorted joint non-vacuity witness |

## Claim-to-Declaration Map

All Lean identifiers below live in `namespace Papers.arxiv_2408_07980`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2 (`130-137`): Typed FO vocabulary, partitioning types, variable typing, tuple domains | `TypeSignature`, `TypeSignature.typeInterp`, `IsTypedStructure`, `IsTypedStructure.pairwise_disjoint_typeInterp`, `IsTypedStructure.iUnion_typeInterp`, `IsTypedStructure.card_domain_eq_sum`, `LayoutCovers`, `tupleDomain`, `tupleFinset`, `card_tupleFinset`, `typedAll`, `typedEx`, `typedAlls`, `typedExs` |
| §2 (`138-154`): Model Expansion `MX(\phi, S_0)` and grounding over `L_1[[D]]` | `modelExpansions`, `mem_modelExpansions_iff`, `IsGroundingFor`, `isGroundingFor_iff`, `IsGroundingFor.congr` |
| §3 (`157-164`): Satisfying set `[\phi :: \vec{x}]_S` | `satSet`, `mem_satSet_iff`, `mem_satSet_iff_realize` |
| Algorithm 1 (`alg:naive`, `168-190`): Naive enumeration & `O(k^n)` size bound | `decidableBoundedFormulaRealize`, `naiveSatSet`, `coe_naiveSatSet`, `card_tupleFinset_le`, `card_naiveSatSet_le` |
| Proposition 1 (`prop:satsetops`, `199-211`): Boolean connectives and atoms | `satSet_inf`, `satSet_sup`, `satSet_not`, `satSet_rel`, `satSet_equal`, `satSet_imp` |
| Example 1 (`213-227`): `[P(x, y) \land \neg Q(x, y) :: (x, y)]_S = \{(b, a)\}` | `ex1_isTypedStructure`, `ex1_satSet_P`, `ex1_satSet_notQ`, `ex1_satSet_F` |
| Proposition 2 (`prop:varadd`, `234-239`): Inserting a fresh variable into a layout | `insertLayout`, `satSet_insertLayout`, `satSet_insertLayout_eq_image` |
| Proposition 3 (`prop:varswap`, `241-247`): Swapping/permuting layout variables | `swapLayout`, `permLayout`, `satSet_swapLayout`, `satSet_permLayout`, `mem_satSet_align_iff` |
| Proposition 4 (`prop:quant`, `253-260`): Universal and existential quantifier elimination | `removeLayout`, `satSet_typedAll`, `satSet_typedEx`, `satSet_typedEx_eq_proj` |
| §4 (`365-371`): Lexicographical tuple ordering, width `\prod m_i`, `BitVec` encoding, bitwise ops | `lexPiEquiv`, `lexPiEquiv_lt_iff`, `TypeOrdering`, `TypeOrdering.ofLinearOrder`, `TypeOrdering.layoutWidth`, `TypeOrdering.tupleDomainEquiv`, `TypeOrdering.lexTupleDomainEquiv`, `RepresentsSatSet`, `bvOfSatSet`, `representsSatSet_bvOfSatSet`, `RepresentsSatSet.and`, `RepresentsSatSet.or`, `RepresentsSatSet.not`, `bvOfSatSet_inf`, `bvOfSatSet_sup`, `bvOfSatSet_not` |
| Example 2 (`393-403`): `[p(x) \lor q(x) :: (x)]_S` bitwise OR | `ex2_bv_p`, `ex2_bv_q`, `ex2_bv_porq` |
| §4 (`405-450`): Variable insertion via bit vector replication & `q(x) :: (x, y)` matrix | `bvAddVar`, `representsSatSet_bvAddVar`, `bvAddVar_last_eq_replicate`, `ex2_bv_q_xy` |
| §4 (`452-564`): Variable swap via 2D matrix transpose & `[(p(y) \land q(x)) :: (y, x)]_S` | `bvSwapVars`, `representsSatSet_bvSwapVars`, `bvSwapVars_finTwo_transpose`, `ex2_bv_q_yx`, `ex2_bv_py_yx`, `ex2_bv_py_and_qx` |
| §4 (`638-665`): Quantifier collapse via slicewise AND/OR fold & `(\forall y\, F) :: (x)` | `bvAll`, `bvEx`, `representsSatSet_bvAll`, `representsSatSet_bvEx`, `bvAllSliceFold`, `bvExSliceFold`, `bvAll_last_eq_sliceFold`, `bvEx_last_eq_sliceFold`, `ex2_bv_forall_elim` |
| §4 (`670-673`): Term value vectors and pointwise function/relation/equality evaluation | `termVec`, `termVec_func`, `bvRel`, `representsSatSet_bvRel`, `bvEqual`, `representsSatSet_bvEqual` |
| §5 (`680-681`): Guarded grounding of `\forall \vec{x}\, \gamma \Rightarrow \psi` and `\exists \vec{x}\, \gamma \land \psi` | `groundInst`, `activeTuples`, `groundForallBv`, `groundExistsBv`, `isGroundingFor_groundForallBv`, `isGroundingFor_groundExistsBv`, `groundForallBv_isQF`, `groundExistsBv_isQF` |
| §5 (`683-684`): `2^m`-way quantification splitting for mixed interpreted/uninterpreted formulas | `slotLang`, `substSlots`, `substSlotsBool`, `signConj`, `satSet_signConj_partition`, `bvSignConj`, `representsSatSet_bvSignConj`, `quantSplit_forall`, `quantSplit_exists`, `allBoolAssignments`, `length_allBoolAssignments`, `splitGroundForallBv`, `splitGroundExistsBv`, `isGroundingFor_splitGroundForallBv`, `isGroundingFor_splitGroundExistsBv`, `splitGroundForallBv_isQF`, `splitGroundExistsBv_isQF` |
| Example 3 (`686-695`): Splitting & grounding `\forall x: P(x) \lor Q(x)` | `ex3_isGroundingFor` |
| Multi-sorted joint non-vacuity witness | `multiType_joint_nonvacuity` |

## Upstream Libraries Used

- **Mathlib** (`Mathlib.ModelTheory.{Basic,Syntax,Semantics,Complexity,LanguageMap}`):
  `FirstOrder.Language`, `Structure`, `Language.sum`, `Language.sumStructure`,
  `Language.withConstants`, `Language.withConstantsSelfStructure`, `LHom.sumInl`/`sumInr`,
  `BoundedFormula`, `Formula`, `Sentence`, `BoundedFormula.IsQF`, `BoundedFormula.liftAt`.
- **Mathlib** (`Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Order.PiLex`, `Mathlib.Data.Finset.Sort`):
  `finPiFinEquiv`, `Pi.Lex`, `Finset.orderIsoOfFin`.
- **Lean core**: `BitVec` (including bitwise operations and `BitVec.replicate`).
- **CSLib Frontier** (`CslibFrontier.Foundations.Data.BitString.BitVec`):
  `Cslib.BitString.equivBitVec` and `Cslib.BitString.getElem_equivBitVec` for constructing
  `BitVec W` values from predicates on `Fin W`.

## Notes on Conventions

- In Proposition 4 (`main.tex:257-258`), the source typesets `[\phi :: \vec{x}]_S` on the right-hand
  side for `\phi = \forall x_i : \psi` (and `\exists x_i : \psi`); the formalization proves the
  intended recursive identity in terms of `[\psi :: \vec{x}]_S` (`satSet_typedAll`,
  `satSet_typedEx`).
- Section 4's bit matrix displays depict the first variable along the horizontal axis and the
  second along the vertical axis; `TypeOrdering.tupleDomainEquiv` matches this row-major convention
  so that appending a new variable at the end of a layout replicates the bit vector contiguously
  (`bvAddVar_last_eq_replicate`) and eliminating the last variable folds contiguous slices
  (`bvAll_last_eq_sliceFold`, `bvEx_last_eq_sliceFold`), while `TypeOrdering.lexTupleDomainEquiv`
  additionally provides the strictly order-preserving big-endian lexicographical equivalence
  (`lexPiEquiv_lt_iff`).
- Grounded formulas are produced in `L_1.withConstants D` (`L_1[[D]]`) and proved quantifier-free
  (`BoundedFormula.IsQF`) whenever the uninterpreted body `\psi` is quantifier-free.

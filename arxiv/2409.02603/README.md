# Formalising Inductive and Coinductive Containers (`arXiv:2409.02603`)

Lean 4 formalization of Stefania Damato, Thorsten Altenkirch, and Axel Ljungström,
*Formalising Inductive and Coinductive Containers* (`arXiv:2409.02603`, ITP 2025 camera-ready
version, July 2025).

## Source & Attribution

- **Title**: *Formalising Inductive and Coinductive Containers*
- **Author(s)**: Stefania Damato, Thorsten Altenkirch, Axel Ljungström
- **Copyright**: Stefania Damato, Thorsten Altenkirch, and Axel Ljungström
- **Source**: https://arxiv.org/abs/2409.02603 (`arXiv:2409.02603`; ITP 2025 camera-ready revision, July 2025; arXiv cs.LO, math.LO)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every theorem, proposition, lemma, construction, and example from `arXiv:2409.02603` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
canonical Mathlib types (`PFunctor`, `MvPFunctor`, `WType`, `PFunctor.M`, `Stream'`, `ENat`,
`CategoryTheory.Endofunctor.Algebra`, `CategoryTheory.Endofunctor.Coalgebra`, and
`CategoryTheory.Limits.{IsInitial, IsTerminal}`).

In the source paper, constructions are carried out in UIP-free Cubical Agda using native path
abstraction, `PathP`, and `hcomp`. In Lean 4, propositional equality `Eq` satisfies proof
irrelevance (`Subsingleton.elim`) and coinduction on `PFunctor.M` is provided by `PFunctor.M.bisim`
(wrapped in `MRel` and `mCoind`). The formalization reproduces the paper's full proof architecture—
including `FixedPoint`, `Pos`, `PhiRetraction`, generalized `Pos` induction `posIndFun`,
catamorphism uniqueness for `W`-types, and `mCoind`/`fstEq`/`fstEqPos`/`sndEq` anamorphism
uniqueness for `M`-types—inside `namespace Papers.arxiv_2409_02603`.

## Formalization Notes

- **UIP and 1-categorical `Type` vs. UIP-free wild categories (Theorems 4.1–4.2)**: The source
  paper works in UIP-free Cubical Agda and generalizes the preservation of initial algebras and
  terminal coalgebras by container functors from the category of sets to the wild category of
  types. Because Lean 4's propositional equality `Eq : Prop` inherently satisfies uniqueness of
  identity proofs (`Subsingleton.elim`), Theorems 4.1 and 4.2 in this formalization
  (`leastFp_isInitialAlg` / `leastFp_isInitial` and `greatestFp_isTerminalCoalg` /
  `greatestFp_isTerminal`) establish the 1-categorical / set-level theorems in `Type` rather than
  the paper's UIP-free wild-category generalization.
- **Lemma 4.5 (`fstEqPos_eq_children`) and its role in `sndEq`**: In UIP-free Cubical Agda,
  Lemma 4.5 supplies the path-coherence witness needed to transport positions across child
  equalities in the anamorphism uniqueness proof (Lemma 4.4). In Lean 4, both dependent
  child-equality witnesses (`fstEqPos` and `fstEq_children`) are proved and equated in
  `fstEqPos_eq_children`, but because `Eq : Prop` satisfies UIP, `fstEqPos_eq_children` collapses
  trivially to `Subsingleton.elim` + `proof_irrel_heq` (consistent with the paper's own remark
  that Lemma 4.5 is trivial under UIP). Likewise, `sndEq` handles child-transport coherence
  directly via `pos_transport_child` (using `Eq` proof irrelevance) and therefore bypasses
  `fstEqPos_eq_children`.
- **Coinduction on `PFunctor.M`**: Coinductive reasoning on `PFunctor.M` is mediated through
  `MRel` and `mCoind` (proved from Mathlib's `PFunctor.M.bisim`) under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), rather than Cubical Agda's native path types and
  guarded coinduction.

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2.1 (Streams & bisimilarity) | [`Background.lean`](Papers/arxiv_2409_02603/Background.lean) | `natIsEven`, `streamFrom`, `StreamBisim`, `streamBisim_iff`, `streamEq_iff_bisim`, `streamEqEquivBisim` |
| Section 2.2 (`W`-types, `M`-types, `M`-coinduction, `ℕ`, `ℕ∞`) | [`Background.lean`](Papers/arxiv_2409_02603/Background.lean) | `MRel`, `mCoind`, `mRel_prop_iff_dest`, `natPFunctor`, `wNatEquivNat`, `enatPred`, `conatZero`, `conatOne`, `conatInfty`, `mNatEquivENat` |
| Section 2.3 (Indexed & split containers, algebras, coalgebras) | [`Containers.lean`](Papers/arxiv_2409_02603/Containers.lean) | `IndexedContainer`, `toPFunctor`, `ofPFunctor`, `ofMvPFunctor`, `listPFunctor`, `listPFunctorEquivList`, `SplitObj`, `splitMap`, `splitPFunctor`, `splitFunctor`, `listParamPos0`, `listParamPos1`, `listSplitEquiv`, `PFunctorAlg`, `PFunctorCoalg`, `wType_isInitialAlg`, `wType_isInitial`, `mType_isTerminalCoalg`, `mType_isTerminal` |
| Section 3.1 (Fixed points, distributivity, `Pos`, `PosM`) | [`FixedPointPos.lean`](Papers/arxiv_2409_02603/FixedPointPos.lean) | `FixedPoint`, `FixedPoint.xi₀`, `FixedPoint.xi₁`, `wAlg`, `mAlg`, `splitObjPUnitEquiv`, `splitFixedPointDistribEquiv`, `Pos`, `Pos.height`, `posStepEquiv`, `posContainer`, `posUnfoldEquiv`, `posFixedPointEquiv`, `PosM`, `posMEquivPos`, `posMConatZeroEquiv`, `posMConatOneEquiv`, `posMConatInftyEquiv` |
| Section 3.2 (Generalised `Pos` induction) | [`FixedPointPos.lean`](Papers/arxiv_2409_02603/FixedPointPos.lean) | `posInd`, `PhiRetraction`, `IsPhiRetraction`, `posIndFun`, `posIndFun_here`, `posIndFun_child` |
| Section 4 (Least fixed point theorem) | [`LeastFixedPoint.lean`](Papers/arxiv_2409_02603/LeastFixedPoint.lean) | `leastFpPUnitEquiv`, `intoRepack`, `into`, `into_eq_posFixedPointEquiv`, `leastFpAlg`, `leastFpEndofunctorAlg`, `foldAux`, `fold`, `fold_comm`, `foldHom`, `fold_unique`, `foldHom_unique`, `leastFp_isInitialAlg`, `leastFp_isInitial`, `leastFp_lambek_isIso`, `leastFp_lambekEquiv` |
| Section 4 (Greatest fixed point theorem) | [`GreatestFixedPoint.lean`](Papers/arxiv_2409_02603/GreatestFixedPoint.lean) | `greatestFpPUnitEquiv`, `out`, `greatestFpCoalg`, `greatestFpEndofunctorCoalg`, `corecTree`, `corecTree_isRetraction`, `corecPos`, `corecMap`, `corecMap_comm`, `corecMapHom`, `coalgHom_comm₁`–`coalgHom_comm₄`, `CorecEqRel`, `isBisimCorecEqRel`, `fstEq`, `fstEqPos`, `fstEqPos_eq_children`, `sndEq`, `corecMap_unique`, `corecMapHom_unique`, `greatestFp_isTerminalCoalg`, `greatestFp_isTerminal`, `greatestFp_lambek_isIso`, `greatestFp_lambekEquiv` |
| Sections 2.3 & 4 (Concrete list, colist/`Cofin`, and binary-tree instances) | [`Examples.lean`](Papers/arxiv_2409_02603/Examples.lean) | `redListContainer`, `listSigFunctor`, `listSigFunctorIsoSplit`, `leastFpListEquivListPFunctor`, `leastFpListEquivList`, `listLeastFp_isInitialAlg`, `listEndofunctorAlg_isInitial`, `Cofin`, `cofinEquivSubtype`, `cofinZeroEquiv`, `cofinNatCastEquiv`, `cofinTopEquiv`, `mListEquivENat`, `posMListEquivCofin`, `greatestFpColistEquiv`, `colistGreatestFp_isTerminalCoalg`, `binTreeParamPos`, `binTreeRecPos`, `binTree_isInitialAlg`, `binTree_isTerminalCoalg`, `sampleBinTree_sum`, `altBinTree_root_label` |

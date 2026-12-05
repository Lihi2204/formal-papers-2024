module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safak Alpay, Svetlana Gorokhova, "On
   limited and almost limited operators between Banach lattices", arXiv:2402.09123,
   https://arxiv.org/abs/2402.09123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import PaperLib.Analysis.Normed.BanachLattice.Operators.PhillipsLemma
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2402_09123.ContinuousUnitInterval

import PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness
import PaperLib.Analysis.Normed.BanachLattice.Operators.DualBall
import PaperLib.Analysis.Normed.BanachLattice.Operators.Duality
import PaperLib.Analysis.Normed.BanachLattice.Operators.GelfandPhillips
import PaperLib.Analysis.Normed.BanachLattice.Operators.PropertyD
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2402_09123.DyadicRademacher
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Section 1: Introduction and Preliminaries

This module formalizes all definitions, lemmas, assertions, examples, and remarks from Section 1
of Alpay and Gorokhova (`arXiv:2402.09123`), together with a genuine-carrier counterexample
refuting the weak-null equivalence stated in Definition 1.10(e), under standard Lean axioms.

## Main declarations

- Lemma 1.1: `Papers.arxiv_2402_09123.dual_orderContinuous_tfae`.
- Definition 1.2 & remarks: `Papers.arxiv_2402_09123.isLimitedSet_iff_paper`,
  `Papers.arxiv_2402_09123.isDunfordPettisSet_iff_paper`,
  `Papers.arxiv_2402_09123.isLWeaklyCompactSet_iff_paper`,
  `Papers.arxiv_2402_09123.isAlmostOrderBoundedSet_iff_paper`,
  `Papers.arxiv_2402_09123.isLimitedSet_closedBall_of_finiteDimensional`,
  `Papers.arxiv_2402_09123.finiteDimensional_of_isLimitedSet_closedBall_of_hasGelfandPhillips`,
  `Papers.arxiv_2402_09123.not_isLimitedSet_closedBall_c0`,
  `Papers.arxiv_2402_09123.closedBall_c0_isLimitedSet_linfty`,
  `Papers.arxiv_2402_09123.isLWeaklyCompactSet_subset_orderContinuousPart`.
- Lemma 1.3: `Papers.arxiv_2402_09123.isCompact_closure_of_approx`,
  `Papers.arxiv_2402_09123.isCompact_closure_toWeakSpace_of_approx`,
  `Papers.arxiv_2402_09123.isLimitedSet_of_approx`,
  `Papers.arxiv_2402_09123.isAlmostLimitedSet_of_approx`.
- Definitions 1.4–1.5 & remarks: `Papers.arxiv_2402_09123.hasDunfordPettisProperty_iff_paper`,
  `Papers.arxiv_2402_09123.hasGelfandPhillipsProperty_iff_paper`,
  `Papers.arxiv_2402_09123.separable_hasGelfandPhillipsProperty`,
  `Papers.arxiv_2402_09123.reflexive_hasGelfandPhillipsProperty`,
  `Papers.arxiv_2402_09123.isAlmostLimitedSet_closedBall_linfty`,
  `Papers.arxiv_2402_09123.not_isAlmostLimitedSet_closedBall_c0`, and characterizations of
  `(DDw*P)`, `(PSP)`, `(DDSP)`, `(d)`, `(PGP)`, and `(DGP)`.
- Assertions 1.6–1.7 & remarks: `Papers.arxiv_2402_09123.bidual_isKBSpace_of_dgp_of_ddws`,
  `Papers.arxiv_2402_09123.ddws_of_bidual_isKBSpace`,
  `Papers.arxiv_2402_09123.hasWeakStarSeqContinuousLatticeOps_implies_propertyD`,
  `Papers.arxiv_2402_09123.sigmaDedekindComplete_hasPropertyD`,
  `Papers.arxiv_2402_09123.lp_hasPropertyD`,
  `Papers.arxiv_2402_09123.linfty_measure_hasPropertyD`,
  `Papers.arxiv_2402_09123.linfty_seq_hasPropertyD`,
  `Papers.arxiv_2402_09123.not_hasPropertyD_continuous_unitInterval`,
  `Papers.arxiv_2402_09123.ddsp_implies_dpsp`,
  `Papers.arxiv_2402_09123.ddsp_and_propertyD_iff_dpsp_and_propertyD`,
  `Papers.arxiv_2402_09123.pgp_and_propertyD_implies_dgp`.
- Example 1.8: `Papers.arxiv_2402_09123.example_1_8_continuous_unitInterval`.
- Definition 1.9 & remarks: `Papers.arxiv_2402_09123.id_c0_isAlmostMWeaklyCompact`,
  `Papers.arxiv_2402_09123.c0ToLinfty_isLimited_not_isCompact`,
  `Papers.arxiv_2402_09123.not_isLimitedSet_symmIcc_c`.
- Definition 1.10, remark, & erratum counterexample:
  `Papers.arxiv_2402_09123.isSemiCompactOperator_iff_isLWeaklyCompactOperator`,
  `Papers.arxiv_2402_09123.isLimitedlyLWeaklyCompactOperator_iff_dualMap_weakStarNull`,
  `Papers.arxiv_2402_09123.id_c0_isLimitedlyLWeaklyCompact`,
  `Papers.arxiv_2402_09123.exists_counterexample_def_1_10_e`.

## Source correspondence

- `Limited_aLimited_13feb2025_arX.tex`, Section 1 (lines 47–343): Lemma 1.1, Definition 1.2,
  Lemma 1.3, Definitions 1.4–1.5, Assertions 1.6–1.7, Example 1.8, Definitions 1.9–1.10.

## Formalization Notes

- Definition 1.10(e): the parenthetical equivalence claiming
  `T ∈ l-Lwc(X, F)` iff `T* f_n →[w] 0` for every disjoint bounded `(f_n)` in `F*` is false
  (`exists_counterexample_def_1_10_e`); the true equivalence requires weak*-null convergence
  `T* f_n →[w*] 0` (`isLimitedlyLWeaklyCompactOperator_iff_dualMap_weakStarNull`).
-/

public section

namespace Papers.arxiv_2402_09123

open BanachLattice Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open PaperLib.BanachLattice
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise ZeroAtInfty

/-! ### 1. Lemma 1.1: Order Continuity of Dual Norms -/

/-- **Lemma 1.1**: for a real Banach lattice `E`, order continuity of
the norm on `OrderedDual E`, `OrderedDual E` being a KB-space, and weak nullity of every bounded
disjoint sequence in `E` are equivalent. -/
theorem dual_orderContinuous_tfae (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] :
    List.TFAE
      [HasOrderContinuousNorm (OrderedDual E),
       IsKBSpace (OrderedDual E),
       ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) → IsDisjointSeq x →
         Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0)] := by
  tfae_have 1 ↔ 2 := hasOrderContinuousNorm_orderedDual_iff_isKBSpace
  tfae_have 1 ↔ 3 :=
    hasOrderContinuousNorm_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace
  tfae_finish

/-! ### 2. Definition 1.2 and Remarks: Distinguished Subset Classes -/

section SubsetClasses

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Definition 1.2(a)**: `C ⊆ X` is limited iff it is norm-bounded and every weak*-null
sequence in `StrongDual ℝ X` converges uniformly to `0` on `C`. -/
theorem isLimitedSet_iff_paper {C : Set X} :
    IsLimitedSet C ↔ Bornology.IsBounded C ∧ ∀ f : ℕ → StrongDual ℝ X,
      (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ C, |f n x| ≤ ε :=
  isLimitedSet_iff

/-- **Definition 1.2(b)**: `C ⊆ X` is a Dunford–Pettis set iff it is norm-bounded and every
weakly null sequence in `StrongDual ℝ X` converges uniformly to `0` on `C`. -/
theorem isDunfordPettisSet_iff_paper {C : Set X} :
    IsDunfordPettisSet C ↔ Bornology.IsBounded C ∧ ∀ f : ℕ → StrongDual ℝ X,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (f n)) atTop (𝓝 0) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ C, |f n x| ≤ ε :=
  isDunfordPettisSet_iff

end SubsetClasses

/-- **Definition 1.2(c)**: `C ⊆ E` is L-weakly compact iff it is norm-bounded and every disjoint
sequence in `solidHull C` is norm-null. -/
theorem isLWeaklyCompactSet_iff_paper {E : Type*} [NormedAddCommGroup E] [Lattice E] {C : Set E} :
    IsLWeaklyCompactSet C ↔ Bornology.IsBounded C ∧ ∀ d : ℕ → E,
      (∀ n, d n ∈ solidHull C) → IsDisjointSeq d → Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) :=
  isLWeaklyCompactSet_iff

/-- **Definition 1.2(d)**: `C ⊆ E` is almost order bounded iff it is norm-bounded and for every
`ε > 0` there exists `0 ≤ u` with `C ⊆ Set.Icc (-u) u + Metric.closedBall 0 ε`. -/
theorem isAlmostOrderBoundedSet_iff_paper {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] {C : Set E} :
    IsAlmostOrderBoundedSet C ↔ Bornology.IsBounded C ∧
      ∀ ε > 0, ∃ u : E, 0 ≤ u ∧ C ⊆ Set.Icc (-u) u + Metric.closedBall 0 ε :=
  ⟨fun h ↦ ⟨h.isBounded, isAlmostOrderBoundedSet_iff.mp h⟩,
    fun ⟨_, h⟩ ↦ isAlmostOrderBoundedSet_iff.mpr h⟩

/-- In a finite-dimensional real normed space, the closed unit ball is limited. -/
theorem isLimitedSet_closedBall_of_finiteDimensional (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    IsLimitedSet (Metric.closedBall (0 : X) 1) :=
  (isCompact_closedBall (0 : X) 1).isLimitedSet

/-- In any Gelfand–Phillips space (including separable, reflexive, and order-continuous Banach
lattices), limitedness of the closed unit ball implies finite-dimensionality. -/
theorem finiteDimensional_of_isLimitedSet_closedBall_of_hasGelfandPhillips
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [HasGelfandPhillipsProperty X]
    (hlim : IsLimitedSet (Metric.closedBall (0 : X) 1)) : FiniteDimensional ℝ X := by
  have hcpt : IsCompact (Metric.closedBall (0 : X) 1) := by
    simpa only [isClosed_closedBall.closure_eq] using hlim.isCompact_closure
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hcpt

/-- The closed unit ball of `c₀ = C₀(ℕ, ℝ)` is not limited in `C₀(ℕ, ℝ)`. -/
theorem not_isLimitedSet_closedBall_c0 :
    ¬ IsLimitedSet (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := fun hlim ↦
  not_isAlmostLimitedSet_closedBall_c0 hlim.isAlmostLimitedSet

/-- Remark to Definition 1.2 (Phillips's lemma): the canonical image of `B_{c₀}` in
`ℓ^∞ = (ℕ →ᵇ ℝ)` is limited. -/
theorem closedBall_c0_isLimitedSet_linfty :
    IsLimitedSet ((c0ToLinfty : C₀(ℕ, ℝ) → (ℕ →ᵇ ℝ)) '' Metric.closedBall 0 1) :=
  isLimitedOperator_c0ToLinfty

/-- Remark to Definition 1.2: every L-weakly compact subset `A ⊆ E` is contained in the
order-continuous part `orderContinuousPart E`. -/
theorem isLWeaklyCompactSet_subset_orderContinuousPart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [CompleteSpace E] {A : Set E} (hA : IsLWeaklyCompactSet A) :
    A ⊆ (orderContinuousPart E : Set E) :=
  hA.subset_orderContinuousPart

/-! ### 3. Lemma 1.3: Grothendieck $\varepsilon$-Approximation -/

/-- **Lemma 1.3(i)**: a subset of a Banach space approximated within every `ε > 0` by a
relatively norm-compact set is relatively norm-compact. -/
theorem isCompact_closure_of_approx {X : Type*} [SeminormedAddCommGroup X] [CompleteSpace X]
    {C : Set X}
    (h : ∀ ε > 0, ∃ Cε : Set X, IsCompact (closure Cε) ∧ C ⊆ Cε + Metric.closedBall 0 ε) :
    IsCompact (closure C) :=
  isCompact_closure_of_forall_subset_add_closedBall h

/-- **Lemma 1.3(ii)**: a subset of a Banach space approximated within every `ε > 0` by a
relatively weakly compact set is relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_of_approx {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {C : Set X}
    (h : ∀ ε > 0, ∃ Cε : Set X,
      IsCompact (closure (toWeakSpace ℝ X '' Cε)) ∧ C ⊆ Cε + Metric.closedBall 0 ε) :
    IsCompact (closure (toWeakSpace ℝ X '' C)) :=
  isCompact_closure_toWeakSpace_of_forall_subset_add_closedBall h

/-- **Lemma 1.3(iii)**: a subset of a Banach space approximated within every `ε > 0` by a limited
set is limited. -/
theorem isLimitedSet_of_approx {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {C : Set X}
    (h : ∀ ε > 0, ∃ Cε : Set X, IsLimitedSet Cε ∧ C ⊆ Cε + Metric.closedBall 0 ε) :
    IsLimitedSet C :=
  isLimitedSet_of_forall_subset_add_closedBall h

/-- **Lemma 1.3(iv)**: a subset of a Banach lattice approximated within every `ε > 0` by an
almost limited set is almost limited. -/
theorem isAlmostLimitedSet_of_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    {C : Set E}
    (h : ∀ ε > 0, ∃ Cε : Set E, IsAlmostLimitedSet Cε ∧ C ⊆ Cε + Metric.closedBall 0 ε) :
    IsAlmostLimitedSet C :=
  isAlmostLimitedSet_of_forall_subset_add_closedBall h

/-! ### 4. Definitions 1.4 and 1.5: Schur, Grothendieck, and Sequential Lattice Properties -/

section SpaceProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Definition 1.4(a)**: `X` has the Dunford–Pettis property `(DPP)` iff `f_n(x_n) → 0` for
every weakly null `(x_n)` in `X` and every weakly null `(f_n)` in `StrongDual ℝ X`. -/
theorem hasDunfordPettisProperty_iff_paper :
    TauCeti.HasDunfordPettisProperty ℝ X ↔
      ∀ ⦃x : ℕ → X⦄ ⦃f : ℕ → StrongDual ℝ X⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (f n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ f n (x n)) atTop (𝓝 0) :=
  TauCeti.hasDunfordPettisProperty_iff

/-- **Definition 1.4(b)**: `X` has the Gelfand–Phillips property `(GPP)` iff every limited subset
of `X` is relatively norm-compact. -/
theorem hasGelfandPhillipsProperty_iff_paper :
    HasGelfandPhillipsProperty X ↔ ∀ ⦃A : Set X⦄, IsLimitedSet A → IsCompact (closure A) :=
  hasGelfandPhillipsProperty_iff X

/-- Remark to Definition 1.4: every separable real Banach space has `(GPP)`. -/
theorem separable_hasGelfandPhillipsProperty [SeparableSpace X] [CompleteSpace X] :
    HasGelfandPhillipsProperty X :=
  hasGelfandPhillipsProperty_of_separableSpace

/-- Remark to Definition 1.4: every reflexive real Banach space has `(GPP)`. -/
theorem reflexive_hasGelfandPhillipsProperty
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    HasGelfandPhillipsProperty X :=
  hasGelfandPhillipsProperty_of_surjective_inclusionInDoubleDual hrefl

end SpaceProperties

/-- Remark to Definition 1.4: the closed unit ball of `ℓ^∞ = (ℕ →ᵇ ℝ)` is almost limited. -/
theorem isAlmostLimitedSet_closedBall_linfty :
    IsAlmostLimitedSet (Metric.closedBall (0 : ℕ →ᵇ ℝ) 1) :=
  isAlmostLimitedSet_closedBall_bcf_nat

/-- Remark to Definition 1.4: the closed unit ball of `c₀ = C₀(ℕ, ℝ)` is not almost limited. -/
theorem not_isAlmostLimitedSet_closedBall_c0 :
    ¬ IsAlmostLimitedSet (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) :=
  BanachLattice.not_isAlmostLimitedSet_closedBall_c0

/-- **Definition 1.5(a)**: `E ∈ (DDw*P)` iff every disjoint bounded sequence in `OrderedDual E`
is weak*-null. -/
theorem hasDualDisjointWeakStarProperty_iff_paper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] :
    HasDualDisjointWeakStarProperty E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → Bornology.IsBounded (Set.range f) →
        OrderedDual.IsWeakStarNullSeq f :=
  hasDualDisjointWeakStarProperty_iff E

/-- **Definition 1.5(b)**: `E ∈ (PSP)` iff every nonnegative weakly null sequence in `E` is
norm-null. -/
theorem hasPositiveSchurProperty_iff_paper {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [LE E] :
    HasPositiveSchurProperty E ↔
      ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) → Tendsto x atTop (𝓝 0) :=
  hasPositiveSchurProperty_iff E

/-- **Definition 1.5(c)**: `E ∈ (DDSP)` iff every disjoint weak*-null sequence in
`OrderedDual E` is norm-null. -/
theorem hasDualDisjointSchurProperty_iff_paper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] :
    HasDualDisjointSchurProperty E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
        Tendsto f atTop (𝓝 0) :=
  hasDualDisjointSchurProperty_iff E

/-- **Definition 1.5(d)**: `E ∈ (d)` iff for every disjoint weak*-null sequence `(f_n)` in
`OrderedDual E`, `(|f_n|)` is also weak*-null. -/
theorem hasPropertyD_iff_paper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] :
    HasPropertyD E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
        OrderedDual.IsWeakStarNullSeq (fun n ↦ |f n|) :=
  hasPropertyD_iff E

/-- **Definition 1.5(e)**: `E ∈ (PGP)` iff every nonnegative weak*-null sequence in
`OrderedDual E` is weakly null. -/
theorem hasPositiveGrothendieckProperty_iff_paper {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] :
    HasPositiveGrothendieckProperty E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
        OrderedDual.IsWeakNullSeq f :=
  hasPositiveGrothendieckProperty_iff E

/-- **Definition 1.5(f)**: `E ∈ (DGP)` iff every disjoint weak*-null sequence in `OrderedDual E`
is weakly null. -/
theorem hasDisjointGrothendieckProperty_iff_paper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] :
    HasDisjointGrothendieckProperty E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
        OrderedDual.IsWeakNullSeq f :=
  hasDisjointGrothendieckProperty_iff E

/-! ### 5. Assertions 1.6 and 1.7, and Example 1.8 -/

section Assertions1617

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- **Assertion 1.6 (first implication)**: if `E ∈ (DGP) ∩ (DDw*P)`, then the
bidual `OrderedDual (OrderedDual E)` is a KB-space. -/
theorem bidual_isKBSpace_of_dgp_of_ddws [hDGP : HasDisjointGrothendieckProperty E]
    [hDDw : HasDualDisjointWeakStarProperty E] :
    IsKBSpace (OrderedDual (OrderedDual E)) := by
  rw [isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace]
  intro f hf_bdd hf_disj
  have hf_ws : OrderedDual.IsWeakStarNullSeq f :=
    hDDw.isWeakStarNullSeq_of_isDisjointSeq_isBounded hf_disj hf_bdd
  exact hDGP.isWeakNullSeq_of_isDisjointSeq_isWeakStarNullSeq hf_disj hf_ws

/-- **Assertion 1.6 (second implication)**: if the bidual
`OrderedDual (OrderedDual E)` is a KB-space, then `E ∈ (DDw*P)`. -/
theorem ddws_of_bidual_isKBSpace (hKB : IsKBSpace (OrderedDual (OrderedDual E))) :
    HasDualDisjointWeakStarProperty E := by
  have hall := isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace.mp hKB
  refine ⟨fun f hf_disj hf_bdd ↦ ?_⟩
  exact OrderedDual.IsWeakNullSeq.isWeakStarNullSeq (hall f hf_bdd hf_disj)

/-- Remark to Assertion 1.6: sequential weak*-continuity of dual lattice operations implies
property `(d)`. -/
theorem hasWeakStarSeqContinuousLatticeOps_implies_propertyD
    [HasWeakStarSeqContinuousLatticeOps E] : HasPropertyD E :=
  inferInstance

/-- Remark to Assertion 1.6: every Dedekind `σ`-complete Banach lattice has property `(d)`. -/
theorem sigmaDedekindComplete_hasPropertyD [CompleteSpace E]
    (hσ : ∀ (S : Set E), S.Countable → S.Nonempty → BddAbove S → ∃ s : E, IsLUB S s) :
    HasPropertyD E :=
  hasPropertyD_of_countable_isLUB hσ

end Assertions1617

/-- Remark to Assertion 1.6: `MeasureTheory.Lp ℝ p μ` has property `(d)` for `1 ≤ p < ∞`. -/
theorem lp_hasPropertyD {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) : HasPropertyD (MeasureTheory.Lp ℝ p μ) :=
  @instHasPropertyDOfHasOrderContinuousNorm _ _ _ _ _ _ _ _
    (MeasureTheory.Lp.hasOrderContinuousNorm hp)

private lemma linfty_measure_countable_isLUB {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Set (MeasureTheory.Lp ℝ ∞ μ)) (hS_cnt : S.Countable) (hS_ne : S.Nonempty)
    (hS_bdd : BddAbove S) : ∃ s : MeasureTheory.Lp ℝ ∞ μ, IsLUB S s := by
  obtain ⟨b, hb⟩ := hS_bdd
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨seq, hseq⟩ := hS_cnt.exists_surjective hS_ne
  have hne (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let f : ℕ → MeasureTheory.Lp ℝ ∞ μ := fun n ↦
    (Finset.range (n + 1)).sup' (hne n) fun k ↦ (seq k : MeasureTheory.Lp ℝ ∞ μ)
  have hf_mono : Monotone f := fun m n hmn ↦
    Finset.sup'_le (hne m) _ fun k hk ↦
      Finset.le_sup' (fun j ↦ (seq j : MeasureTheory.Lp ℝ ∞ μ))
        (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk)
          (Nat.add_le_add_right hmn 1)))
  have hf_le_b (n : ℕ) : f n ≤ b :=
    Finset.sup'_le (hne n) _ fun k _ ↦ hb (seq k).2
  have hae_mono : ∀ᵐ x ∂μ, ∀ m n : ℕ, m ≤ n → (f m : α → ℝ) x ≤ (f n : α → ℝ) x := by
    refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ ?_
    by_cases hmn : m ≤ n
    · filter_upwards [(MeasureTheory.Lp.coeFn_le (f := f m) (g := f n)).mpr (hf_mono hmn)]
        with x hx _ using hx
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hmn
  have hae_le_b : ∀ᵐ x ∂μ, ∀ n : ℕ, (f n : α → ℝ) x ≤ (b : α → ℝ) x :=
    ae_all_iff.mpr fun n ↦ (MeasureTheory.Lp.coeFn_le (f := f n) (g := b)).mpr (hf_le_b n)
  have hae_norm (h : MeasureTheory.Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, ‖(h : α → ℝ) x‖ ≤ ‖h‖ := by
    have h1 : ∀ᵐ x ∂μ, ‖(h : α → ℝ) x‖ₑ ≤ eLpNormEssSup (h : α → ℝ) μ := ae_le_eLpNormEssSup
    have h2 : eLpNormEssSup (h : α → ℝ) μ = ENNReal.ofReal ‖h‖ := by
      rw [← eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable h),
        MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top h)]
    filter_upwards [h1] with x hx
    rw [h2, ← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg h)).mp hx
  let g : α → ℝ := fun x ↦ ⨆ n : ℕ, (f n : α → ℝ) x
  have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (f n : α → ℝ) x) atTop (𝓝 (g x)) := by
    filter_upwards [hae_mono, hae_le_b] with x hxm hxb
    exact tendsto_atTop_ciSup (fun _ _ h ↦ hxm _ _ h) ⟨(b : α → ℝ) x, by
      rintro _ ⟨n, rfl⟩; exact hxb n⟩
  have hg_meas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ MeasureTheory.Lp.aestronglyMeasurable (f n))
      hae_lim
  have hg_bound : ∀ᵐ x ∂μ, ‖g x‖ ≤ max ‖f 0‖ ‖b‖ := by
    filter_upwards [hae_mono, hae_le_b, hae_norm (f 0), hae_norm b] with x hxm hxb h0 hb0
    have hbdd_x : BddAbove (Set.range fun n : ℕ ↦ (f n : α → ℝ) x) :=
      ⟨(b : α → ℝ) x, by rintro _ ⟨n, rfl⟩; exact hxb n⟩
    have hlo : (f 0 : α → ℝ) x ≤ g x := le_ciSup hbdd_x 0
    have hhi : g x ≤ (b : α → ℝ) x := ciSup_le fun n ↦ hxb n
    rw [Real.norm_eq_abs] at h0 hb0 ⊢
    rw [abs_le] at h0 hb0 ⊢
    exact ⟨(neg_le_neg (le_max_left ‖f 0‖ ‖b‖)).trans (h0.1.trans hlo),
      hhi.trans (hb0.2.trans (le_max_right ‖f 0‖ ‖b‖))⟩
  have hg_mem : MemLp g ∞ μ := by
    rw [memLp_iff, eLpNorm_exponent_top hg_meas]
    exact (eLpNormEssSup_le_of_ae_bound hg_bound).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_mem.toLp g, ⟨fun y hy ↦ ?_, fun u hu ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := hseq ⟨y, hy⟩
    have hyk : y ≤ f k := by
      have heq : (seq k : MeasureTheory.Lp ℝ ∞ μ) = y := congrArg Subtype.val hk
      exact heq ▸ Finset.le_sup' (fun j ↦ (seq j : MeasureTheory.Lp ℝ ∞ μ))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hfk_le_g : (f k : α → ℝ) ≤ᵐ[μ] g := by
      filter_upwards [hae_le_b] with x hxb
      exact le_ciSup ⟨(b : α → ℝ) x, by rintro _ ⟨n, rfl⟩; exact hxb n⟩ k
    have hfk_le_s : f k ≤ hg_mem.toLp g :=
      (MeasureTheory.Lp.coeFn_le (f := f k) (g := hg_mem.toLp g)).mp
        (hfk_le_g.trans_eq hg_mem.coeFn_toLp.symm)
    exact hyk.trans hfk_le_s
  · have hfn_le_u (n : ℕ) : f n ≤ u :=
      Finset.sup'_le (hne n) _ fun k _ ↦ hu (seq k).2
    have hae_le_u : ∀ᵐ x ∂μ, ∀ n : ℕ, (f n : α → ℝ) x ≤ (u : α → ℝ) x :=
      ae_all_iff.mpr fun n ↦ (MeasureTheory.Lp.coeFn_le (f := f n) (g := u)).mpr (hfn_le_u n)
    have hg_le_u : g ≤ᵐ[μ] (u : α → ℝ) := by
      filter_upwards [hae_le_u] with x hxu
      exact ciSup_le fun n ↦ hxu n
    exact (MeasureTheory.Lp.coeFn_le (f := hg_mem.toLp g) (g := u)).mp
      (hg_mem.coeFn_toLp.trans_le hg_le_u)

/-- Remark to Assertion 1.6: `MeasureTheory.Lp ℝ ∞ μ` (including `L^∞[0, 1]`) is Dedekind
`σ`-complete and hence has property `(d)`. -/
theorem linfty_measure_hasPropertyD {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    HasPropertyD (MeasureTheory.Lp ℝ ∞ μ) :=
  sigmaDedekindComplete_hasPropertyD linfty_measure_countable_isLUB

/-- Remark to Assertion 1.6: `ℓ^∞ = (ℕ →ᵇ ℝ)` is Dedekind `σ`-complete and hence has
property `(d)`. -/
theorem linfty_seq_hasPropertyD : HasPropertyD (ℕ →ᵇ ℝ) := by
  refine sigmaDedekindComplete_hasPropertyD fun S hS_cnt hS_ne ⟨b, hb⟩ ↦ ?_
  obtain ⟨y₀, hy₀⟩ := hS_ne
  have : Nonempty S := ⟨⟨y₀, hy₀⟩⟩
  let M : ℝ := max ‖y₀‖ ‖b‖
  let gFun : ℕ → ℝ := fun k ↦ ⨆ f : S, f.1 k
  have hg_bounds (k : ℕ) : y₀ k ≤ gFun k ∧ gFun k ≤ b k := by
    have hbdd_k : BddAbove (Set.range fun f : S ↦ f.1 k) :=
      ⟨b k, by rintro _ ⟨⟨f', hf'⟩, rfl⟩; exact hb hf' k⟩
    exact ⟨le_ciSup hbdd_k ⟨y₀, hy₀⟩, ciSup_le fun f ↦ hb f.2 k⟩
  have hg_abs (k : ℕ) : |gFun k| ≤ M := by
    rw [abs_le]
    have h0 := (Real.norm_eq_abs (y₀ k)).symm.trans_le (y₀.norm_coe_le_norm k)
    have hb0 := (Real.norm_eq_abs (b k)).symm.trans_le (b.norm_coe_le_norm k)
    rw [abs_le] at h0 hb0
    exact ⟨(neg_le_neg (le_max_left ‖y₀‖ ‖b‖)).trans (h0.1.trans (hg_bounds k).1),
      (hg_bounds k).2.trans (hb0.2.trans (le_max_right ‖y₀‖ ‖b‖))⟩
  let g : ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨gFun, continuous_of_discreteTopology⟩ (2 * M) fun k j ↦ by
      rw [ContinuousMap.coe_mk, Real.dist_eq]
      exact (abs_sub (gFun k) (gFun j)).trans (by linarith [hg_abs k, hg_abs j])
  refine ⟨g, ⟨fun f hf k ↦ ?_, fun u hu k ↦ ?_⟩⟩
  · change f k ≤ gFun k
    exact le_ciSup (f := fun g : S ↦ g.1 k)
      ⟨b k, by rintro _ ⟨⟨f', hf'⟩, rfl⟩; exact hb hf' k⟩ ⟨f, hf⟩
  · change gFun k ≤ u k
    exact ciSup_le fun f ↦ hu f.2 k

/-- Remark to Assertion 1.6: `C([0, 1], ℝ)` does not have property `(d)`. -/
theorem not_hasPropertyD_continuous_unitInterval :
    ¬ HasPropertyD C(Set.Icc (0 : ℝ) 1, ℝ) :=
  not_hasPropertyD_continuousMap_unitInterval

/-- **Assertion 1.7(i)**: `(DDSP)` implies `(DPSP)`. -/
theorem ddsp_implies_dpsp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasDualDisjointSchurProperty E] :
    HasDualPositiveSchurProperty E :=
  inferInstance

/-- **Assertion 1.7(ii)**: `(DDSP) ∩ (d) = (DPSP) ∩ (d)`. -/
theorem ddsp_and_propertyD_iff_dpsp_and_propertyD {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [CompleteSpace E] :
    HasDualDisjointSchurProperty E ∧ HasPropertyD E ↔
      HasDualPositiveSchurProperty E ∧ HasPropertyD E :=
  hasDualDisjointSchurProperty_and_hasPropertyD_iff

/-- Remark to Assertion 1.7: `(PGP) ∩ (d) ⊆ (DGP) ∩ (d)`. -/
theorem pgp_and_propertyD_implies_dgp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasPositiveGrothendieckProperty E] [HasPropertyD E] :
    HasDisjointGrothendieckProperty E :=
  hasDisjointGrothendieckProperty_of_hasPositiveGrothendieckProperty

/-- **Example 1.8**: `C([0, 1], ℝ)` has `(DPSP)` and `(PGP)`, yet
its dyadic Rademacher dual sequence `dyadicRademacherDual` is disjoint, weak*-null, of norm `1`,
and not relatively weakly compact, whence `C([0, 1], ℝ)` fails `(DDSP)`, `(d)`, and `(DGP)`. -/
theorem example_1_8_continuous_unitInterval :
    HasDualPositiveSchurProperty C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      HasPositiveGrothendieckProperty C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      IsDisjointSeq dyadicRademacherDual ∧
      OrderedDual.IsWeakStarNullSeq dyadicRademacherDual ∧
      (∀ n : ℕ, ‖dyadicRademacherDual n‖ = 1) ∧
      ¬ HasDualDisjointSchurProperty C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      ¬ HasPropertyD C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      ¬ IsCompact (closure (toWeakSpace ℝ (OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ)) ''
          Set.range dyadicRademacherDual)) ∧
      ¬ HasDisjointGrothendieckProperty C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨hasDualPositiveSchurProperty_continuousMap_unitInterval,
   hasPositiveGrothendieckProperty_continuousMap_unitInterval,
   isDisjointSeq_dyadicRademacherDual,
   isWeakStarNullSeq_dyadicRademacherDual,
   norm_dyadicRademacherDual,
   not_hasDualDisjointSchurProperty_continuousMap_unitInterval,
   not_hasPropertyD_continuousMap_unitInterval,
   not_isCompact_closure_toWeakSpace_range_dyadicRademacherDual,
   not_hasDisjointGrothendieckProperty_continuousMap_unitInterval⟩

/-! ### 6. Definition 1.9 and Remarks: `DP`, `Lim`, and `aMwc` Operators -/

section Def19

variable {X Y E : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

/-- **Definition 1.9(a)**: `T : X →L[ℝ] Y` is Dunford–Pettis iff it carries weakly null
sequences to norm-null sequences. -/
theorem isDunfordPettis_iff_paper {T : X →L[ℝ] Y} :
    T.IsDunfordPettis ↔
      ∀ ⦃x : ℕ → X⦄, Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) :=
  ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero

/-- **Definition 1.9(b)**: `T : X →L[ℝ] Y` is limited iff `T '' Metric.closedBall 0 1` is
limited in `Y`. -/
theorem isLimitedOperator_iff_paper {T : X →L[ℝ] Y} :
    T.IsLimitedOperator ↔ IsLimitedSet ((T : X → Y) '' Metric.closedBall 0 1) :=
  ContinuousLinearMap.isLimitedOperator_iff

/-- **Definition 1.9(c)**: `T : E →L[ℝ] Y` is almost M-weakly compact iff `g_n(T x_n) → 0` for
every weakly convergent sequence `(g_n)` in `StrongDual ℝ Y` and every disjoint norm-bounded
sequence `(x_n)` in `E`. -/
theorem isAlmostMWeaklyCompactOperator_iff_paper {T : E →L[ℝ] Y} :
    T.IsAlmostMWeaklyCompactOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (Set.range x) →
        ∀ ⦃g : ℕ → StrongDual ℝ Y⦄ ⦃g₀ : StrongDual ℝ Y⦄,
          Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (g n)) atTop
            (𝓝 (toWeakSpace ℝ (StrongDual ℝ Y) g₀)) →
            Tendsto (fun n ↦ g n (T (x n))) atTop (𝓝 0) :=
  ContinuousLinearMap.isAlmostMWeaklyCompactOperator_iff

end Def19

private lemma hasAMNorm_c0 : HasAMNorm C₀(ℕ, ℝ) where
  norm_sup_eq_max x y hx hy := by
    refine le_antisymm ?_ ?_
    · refine (ZeroAtInftyContinuousMap.norm_le (le_max_iff.mpr (Or.inl (norm_nonneg x)))).mpr
        fun k ↦ ?_
      have hxk : 0 ≤ x k := by simpa using ZeroAtInftyContinuousMap.le_def.mp hx k
      have hsup : (x ⊔ y) k = max (x k) (y k) := rfl
      rw [hsup, Real.norm_eq_abs, abs_of_nonneg (le_max_iff.mpr (Or.inl hxk))]
      have hkx : x k ≤ ‖x‖ :=
        (le_abs_self (x k)).trans ((Real.norm_eq_abs (x k)).symm.trans_le (x.norm_coe_le_norm k))
      have hky : y k ≤ ‖y‖ :=
        (le_abs_self (y k)).trans ((Real.norm_eq_abs (y k)).symm.trans_le (y.norm_coe_le_norm k))
      exact max_le_max hkx hky
    · exact max_le (norm_le_norm_of_nonneg_of_le hx le_sup_left)
        (norm_le_norm_of_nonneg_of_le hy le_sup_right)

/-- Remark to Definition 1.9: the identity operator on `c₀ = C₀(ℕ, ℝ)` is almost M-weakly
compact. -/
theorem id_c0_isAlmostMWeaklyCompact :
    (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).IsAlmostMWeaklyCompactOperator := by
  have hOC_dual : HasOrderContinuousNorm (OrderedDual C₀(ℕ, ℝ)) :=
    @OrderedDual.hasOrderContinuousNorm_of_hasAMNorm C₀(ℕ, ℝ) _ _ _ _ _ _ hasAMNorm_c0
  intro x hx_disj hx_bdd g g₀ hg_weak
  let E : StrongDual ℝ C₀(ℕ, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hE_weak : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (E (g n))) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (E g₀))) :=
    ((WeakSpace.map E).continuous.tendsto
      (toWeakSpace ℝ (StrongDual ℝ C₀(ℕ, ℝ)) g₀)).comp hg_weak
  have hE_norm : Tendsto (fun n ↦ E (g n)) atTop (𝓝 (E g₀)) :=
    lp.tendsto_of_tendsto_toWeakSpace_one hE_weak
  have hg_norm : Tendsto g atTop (𝓝 g₀) := by
    have hcomp := ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).continuous.tendsto (E g₀)).comp
      hE_norm
    simpa only [E, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using hcomp
  have hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ C₀(ℕ, ℝ) (x n)) atTop (𝓝 0) :=
    @tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual
      C₀(ℕ, ℝ) _ _ _ _ _ _ hOC_dual x hx_bdd hx_disj
  have hg₀_x : Tendsto (fun n ↦ g₀ (x n)) atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ C₀(ℕ, ℝ)) = toWeakSpace ℝ C₀(ℕ, ℝ) 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx_weak
    simpa using hx_weak g₀
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  have hdiff_lim : Tendsto (fun n ↦ (g n - g₀) (x n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg_norm).mul_const (max C 0))
    rw [Real.norm_eq_abs]
    exact ((g n - g₀).le_opNorm (x n)).trans
      (mul_le_mul_of_nonneg_left ((hC _ (mem_range_self n)).trans (le_max_left C 0))
        (norm_nonneg _))
  have hsum : (fun n ↦ g n (x n)) = fun n ↦ (g n - g₀) (x n) + g₀ (x n) := by
    ext n; simp [sub_apply]
  simpa [hsum] using hdiff_lim.add hg₀_x

/-- Remark to Definition 1.9: the canonical inclusion `c0ToLinfty : C₀(ℕ, ℝ) →L[ℝ] (ℕ →ᵇ ℝ)` is
limited, yet not compact. -/
theorem c0ToLinfty_isLimited_not_isCompact :
    c0ToLinfty.IsLimitedOperator ∧ ¬ IsCompactOperator c0ToLinfty := by
  refine ⟨isLimitedOperator_c0ToLinfty, fun hcpt ↦ ?_⟩
  let e : ℕ → C₀(ℕ, ℝ) := fun n ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)
  have he_norm (n : ℕ) : ‖e n‖ ≤ 1 := by
    rw [ZeroAtInftyContinuousMap.norm_single]; norm_num
  obtain ⟨m, n, hmn, hdist⟩ :=
    hcpt.exists_dist_lt_of_norm_le he_norm (by norm_num : (0 : ℝ) < 1 / 2)
  have hge1 : 1 ≤ dist (c0ToLinfty (e m)) (c0ToLinfty (e n)) := by
    rw [dist_eq_norm, ← ContinuousLinearMap.map_sub, norm_c0ToLinfty_apply]
    have h1 := ZeroAtInftyContinuousMap.norm_coe_le_norm (e m - e n) m
    have heval : (e m - e n) m = 1 := by
      simp [e, ZeroAtInftyContinuousMap.single_apply, hmn.ne]
    rwa [heval, norm_one] at h1
  have hdist' : dist (c0ToLinfty (e m)) (c0ToLinfty (e n)) < 1 / 2 := hdist
  linarith

/-- Remark to Definition 1.9: the symmetric order interval `[-1, 1]` in `c = C(OnePoint ℕ, ℝ)` is
not limited. -/
theorem not_isLimitedSet_symmIcc_c :
    ¬ IsLimitedSet (Set.Icc (-1 : C(OnePoint ℕ, ℝ)) 1) := by
  intro hlim
  let evalPt : OnePoint ℕ → StrongDual ℝ C(OnePoint ℕ, ℝ) := fun p ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦ f p
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by simpa [one_mul] using f.norm_coe_le_norm p
  let φ : ℕ → StrongDual ℝ C(OnePoint ℕ, ℝ) :=
    fun n ↦ evalPt (n : OnePoint ℕ) - evalPt OnePoint.infty
  have hφ_ws : ∀ f : C(OnePoint ℕ, ℝ), Tendsto (fun n ↦ φ n f) atTop (𝓝 0) := fun f ↦ by
    have hf := (OnePoint.continuous_iff_from_nat (f : OnePoint ℕ → ℝ)).mp f.continuous
    simpa [φ, evalPt, sub_self] using hf.sub_const (f OnePoint.infty)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.2 φ hφ_ws (1 / 2) (by norm_num))
  have hx_lim : Tendsto (fun k : ℕ ↦ if k = N then (1 : ℝ) else 0) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := N + 1) fun k hk ↦ by
      have hne : k ≠ N := by omega
      simp [hne]
  let x : C(OnePoint ℕ, ℝ) :=
    OnePoint.continuousMapMkNat (fun k : ℕ ↦ if k = N then (1 : ℝ) else 0) 0 hx_lim
  have hx_Icc : x ∈ Set.Icc (-1 : C(OnePoint ℕ, ℝ)) 1 := by
    have hpt : ∀ p : OnePoint ℕ, -1 ≤ x p ∧ x p ≤ 1 := OnePoint.forall.mpr
      ⟨by change (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; norm_num,
        fun k ↦ by
          change (-1 : ℝ) ≤ (if k = N then (1 : ℝ) else 0) ∧
            (if k = N then (1 : ℝ) else 0) ≤ 1
          split_ifs <;> norm_num⟩
    exact ⟨fun p ↦ (hpt p).1, fun p ↦ (hpt p).2⟩
  have hle := hN N le_rfl x hx_Icc
  have heval : φ N x = 1 := by
    dsimp only [φ, evalPt]
    rw [sub_apply, LinearMap.mkContinuous_apply, LinearMap.mkContinuous_apply]
    change x (N : OnePoint ℕ) - x OnePoint.infty = 1
    change (if N = N then (1 : ℝ) else 0) - (0 : ℝ) = 1
    simp
  rw [heval, abs_one] at hle
  linarith

/-! ### 7. Definition 1.10, Remark, and Erratum Counterexample for Definition 1.10(e) -/

/-- **Definition 1.10(a)**: `T : E →L[ℝ] Y` is AM-compact iff `T '' Set.Icc (-u) u` is relatively
norm-compact for every `0 ≤ u`. -/
theorem isAMCompactOperator_iff_paper {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : E →L[ℝ] Y} :
    T.IsAMCompactOperator ↔
      ∀ ⦃u : E⦄, 0 ≤ u → IsCompact (closure ((T : E → Y) '' Set.Icc (-u) u)) :=
  ContinuousLinearMap.isAMCompactOperator_iff_symm

/-- **Definition 1.10(b)**: `T : X →L[ℝ] F` is semi-compact iff it maps bounded subsets of `X` to
almost order bounded subsets of `F`. -/
theorem isSemiCompactOperator_iff_forall_isBounded {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [PosSMulMono ℝ F] {T : X →L[ℝ] F} :
    T.IsSemiCompactOperator ↔
      ∀ ⦃A : Set X⦄, Bornology.IsBounded A → IsAlmostOrderBoundedSet ((T : X → F) '' A) := by
  refine ⟨fun hT A hA ε hε ↦ ?_, fun h ↦ h isBounded_closedBall⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
  let R : ℝ := max C 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨u, hu0, huB⟩ := hT (ε / R) (div_pos hε hR)
  refine ⟨R • u, smul_nonneg hR.le hu0, ?_⟩
  rintro _ ⟨x, hxA, rfl⟩
  have hx_ball : R⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR, mul_one]
    exact (hC x hxA).trans (le_max_left C 1)
  obtain ⟨y, hyIcc, w, hwBall, hyw⟩ := huB ⟨R⁻¹ • x, hx_ball, rfl⟩
  refine ⟨R • y, ⟨?_, ?_⟩, R • w, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · rw [← smul_neg]
    exact smul_le_smul_of_nonneg_left hyIcc.1 hR.le
  · exact smul_le_smul_of_nonneg_left hyIcc.2 hR.le
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hwBall) hR.le).trans_eq
      (mul_div_cancel₀ _ hR.ne')
  · dsimp only at hyw ⊢
    rw [← smul_add, hyw, map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- **Definition 1.10(c)**: `T : X →L[ℝ] F` is L-weakly compact iff it maps bounded subsets of `X`
to L-weakly compact subsets of `F`. -/
theorem isLWeaklyCompactOperator_iff_forall_isBounded {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] {T : X →L[ℝ] F} :
    T.IsLWeaklyCompactOperator ↔
      ∀ ⦃A : Set X⦄, Bornology.IsBounded A → IsLWeaklyCompactSet ((T : X → F) '' A) := by
  refine ⟨fun hT A hA ↦ ?_, fun h ↦ h isBounded_closedBall⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
  let R : ℝ := max C 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hsub : (T : X → F) '' A ⊆ (R • ·) '' ((T : X → F) '' Metric.closedBall 0 1) := by
    rintro _ ⟨x, hxA, rfl⟩
    refine ⟨T (R⁻¹ • x), ⟨R⁻¹ • x, ?_, rfl⟩, by simp [smul_smul, mul_inv_cancel₀ hR.ne']⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR, mul_one]
    exact (hC x hxA).trans (le_max_left C 1)
  refine IsLWeaklyCompactSet.subset ⟨?_, fun d hd hdisj ↦ ?_⟩ hsub
  · obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (T.lipschitzWith.isBounded_image isBounded_closedBall)
    refine isBounded_iff_forall_norm_le.mpr ⟨R * max B 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left ((hB y hy).trans (le_max_left B 0)) hR.le
  · let d' : ℕ → F := fun n ↦ R⁻¹ • d n
    have hd'_mem (n : ℕ) : d' n ∈ solidHull ((T : X → F) '' Metric.closedBall 0 1) := by
      obtain ⟨_, ⟨z, hz, rfl⟩, hdz⟩ := hd n
      refine ⟨z, hz, ?_⟩
      dsimp [d']
      rw [abs_smul_real, abs_of_pos (inv_pos.mpr hR)]
      have hle := smul_le_smul_of_nonneg_left hdz (inv_nonneg.mpr hR.le)
      rwa [abs_smul_real, abs_of_pos hR, inv_smul_smul₀ hR.ne'] at hle
    have hd'_disj : IsDisjointSeq d' := fun m n hmn ↦ by
      dsimp [d']
      rw [abs_smul_real, abs_smul_real, abs_of_pos (inv_pos.mpr hR)]
      have hmap := ((OrderIso.smulRight (β := F) (inv_pos.mpr hR)).map_inf |d m| |d n|).symm
      simpa only [OrderIso.smulRight_apply, hdisj hmn, smul_zero] using hmap
    have heq (n : ℕ) : ‖d n‖ = R * ‖d' n‖ := by
      dsimp [d']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_inv_cancel_left₀ hR.ne']
    simpa [heq] using (hT.2 d' hd'_mem hd'_disj).const_mul R

/-- **Definition 1.10(d)**: sequential characterization of almost L-weakly compact operators
into a Banach lattice `F`. -/
theorem isAlmostLWeaklyCompactOperator_iff_paper {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {T : X →L[ℝ] F} :
    T.IsAlmostLWeaklyCompactOperator ↔
      (∀ x : X, T x ∈ orderContinuousPart F) ∧
      ∀ (x : ℕ → X) (f : ℕ → OrderedDual F),
        Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0) →
        IsDisjointSeq f → Bornology.IsBounded (Set.range f) →
        Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) (T (x n))) atTop (𝓝 0) :=
  ContinuousLinearMap.isAlmostLWeaklyCompactOperator_iff_weakNull_disjoint

/-- **Definition 1.10(e) (corrected equivalence)**: on a Banach space `X`, `T : X →L[ℝ] F` is
limitedly L-weakly compact iff `T* f_n` is **weak*-null** (not necessarily weakly null) for every
disjoint bounded sequence `(f_n)` in `OrderedDual F`. -/
theorem isLimitedlyLWeaklyCompactOperator_iff_dualMap_weakStarNull {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [CompleteSpace F] {T : X →L[ℝ] F} :
    T.IsLimitedlyLWeaklyCompactOperator ↔
      ∀ f : ℕ → OrderedDual F, IsDisjointSeq f → Bornology.IsBounded (Set.range f) →
        OrderedDual.IsWeakStarNullSeq (fun n ↦ OrderedDual.dualMap T (f n)) :=
  ContinuousLinearMap.isLimitedlyLWeaklyCompactOperator_iff_dualMap_weakStarNull

/-- Remark to Definition 1.10: when `F` has order-continuous norm, semi-compact and L-weakly
compact operators into `F` coincide. -/
theorem isSemiCompactOperator_iff_isLWeaklyCompactOperator {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F]
    [CompleteSpace F] {T : X →L[ℝ] F} :
    T.IsSemiCompactOperator ↔ T.IsLWeaklyCompactOperator :=
  ContinuousLinearMap.isSemiCompactOperator_iff_isLWeaklyCompactOperator

/-- Coordinate evaluation functionals `e_n : C₀(ℕ, ℝ) → ℝ` viewed in `OrderedDual C₀(ℕ, ℝ)`. -/
noncomputable def c0CoordDual (n : ℕ) : OrderedDual C₀(ℕ, ℝ) :=
  OrderedDual.toOrderedDual (ZeroAtInftyContinuousMap.evalCLM ℝ n)

/-- Evaluation of `c0CoordDual n` at `x : C₀(ℕ, ℝ)` is `x n`. -/
@[simp]
theorem ofOrderedDual_c0CoordDual_apply (n : ℕ) (x : C₀(ℕ, ℝ)) :
    OrderedDual.ofOrderedDual (c0CoordDual n) x = x n := by
  simp [c0CoordDual, ZeroAtInftyContinuousMap.evalCLM_apply]

/-- Every coordinate evaluation functional `c0CoordDual n` has norm `1`. -/
theorem norm_c0CoordDual (n : ℕ) : ‖c0CoordDual n‖ = 1 := by
  rw [c0CoordDual, OrderedDual.norm_toOrderedDual]
  have heq : ‖ZeroAtInftyContinuousMap.evalCLM ℝ n‖ =
      ‖(ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm (ZeroAtInftyContinuousMap.evalCLM ℝ n)‖ :=
    ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm.norm_map _).symm
  rw [heq, ZeroAtInftyContinuousMap.dualEquiv_symm_evalCLM,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one]

/-- The coordinate evaluation sequence `c0CoordDual` is pairwise disjoint in
`OrderedDual C₀(ℕ, ℝ)`. -/
theorem isDisjointSeq_c0CoordDual : IsDisjointSeq c0CoordDual := by
  intro m n hmn
  have hnonneg (k : ℕ) : 0 ≤ c0CoordDual k :=
    OrderedDual.nonneg_iff.mpr fun x hx ↦ by
      simpa using ZeroAtInftyContinuousMap.le_def.mp hx k
  change |c0CoordDual m| ⊓ |c0CoordDual n| = 0
  rw [abs_of_nonneg (hnonneg m), abs_of_nonneg (hnonneg n)]
  refine le_antisymm (fun u hu ↦ ?_) (le_inf (hnonneg m) (hnonneg n))
  let y : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single m (u m)
  have hy0 : 0 ≤ y := ZeroAtInftyContinuousMap.le_def.mpr fun k ↦ by
    change 0 ≤ y k
    rw [ZeroAtInftyContinuousMap.single_apply]
    split_ifs with hkm
    · subst hkm; simpa using ZeroAtInftyContinuousMap.le_def.mp hu k
    · exact le_rfl
  have huy0 : 0 ≤ u - y := ZeroAtInftyContinuousMap.le_def.mpr fun k ↦ by
    change 0 ≤ u k - y k
    rw [ZeroAtInftyContinuousMap.single_apply]
    split_ifs with hkm
    · subst hkm; simp
    · simpa using ZeroAtInftyContinuousMap.le_def.mp hu k
  have h1 : OrderedDual.ofOrderedDual (c0CoordDual m ⊓ c0CoordDual n) y ≤
      OrderedDual.ofOrderedDual (c0CoordDual n) y :=
    (inf_le_right : c0CoordDual m ⊓ c0CoordDual n ≤ c0CoordDual n) y hy0
  have h2 : OrderedDual.ofOrderedDual (c0CoordDual m ⊓ c0CoordDual n) (u - y) ≤
      OrderedDual.ofOrderedDual (c0CoordDual m) (u - y) :=
    (inf_le_left : c0CoordDual m ⊓ c0CoordDual n ≤ c0CoordDual m) (u - y) huy0
  have hyn : OrderedDual.ofOrderedDual (c0CoordDual n) y = 0 := by
    simp [y, ZeroAtInftyContinuousMap.single_apply, hmn.symm]
  have huym : OrderedDual.ofOrderedDual (c0CoordDual m) (u - y) = 0 := by
    simp [y]
  calc OrderedDual.ofOrderedDual (c0CoordDual m ⊓ c0CoordDual n) u
      = OrderedDual.ofOrderedDual (c0CoordDual m ⊓ c0CoordDual n) y +
          OrderedDual.ofOrderedDual (c0CoordDual m ⊓ c0CoordDual n) (u - y) := by
        conv_lhs => rw [← add_sub_cancel y u]
        exact map_add _ y (u - y)
    _ ≤ 0 + 0 := add_le_add (h1.trans_eq hyn) (h2.trans_eq huym)
    _ = 0 := add_zero 0

/-- The range of `c0CoordDual` is norm-bounded (in fact inside the unit sphere). -/
theorem isBounded_range_c0CoordDual : Bornology.IsBounded (Set.range c0CoordDual) :=
  isBounded_iff_forall_norm_le.mpr ⟨1, by
    rintro _ ⟨n, rfl⟩; exact (norm_c0CoordDual n).le⟩

/-- The sequence `c0CoordDual` is not weakly null in `OrderedDual C₀(ℕ, ℝ)` (by the Schur
property of `ℓ¹ ≃ₗᵢ StrongDual ℝ C₀(ℕ, ℝ)`). -/
theorem not_isWeakNullSeq_c0CoordDual : ¬ OrderedDual.IsWeakNullSeq c0CoordDual := by
  intro hweak
  rw [OrderedDual.isWeakNullSeq_iff_ofOrderedDual] at hweak
  let E : StrongDual ℝ C₀(ℕ, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hE_weak :
      Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
        (E (OrderedDual.ofOrderedDual (c0CoordDual n)))) atTop (𝓝 0) := by
    have hm :=
      ((WeakSpace.map E).continuous.tendsto (0 : WeakSpace ℝ (StrongDual ℝ C₀(ℕ, ℝ)))).comp
        hweak
    rwa [map_zero] at hm
  have hE_norm :
      Tendsto (fun n ↦ E (OrderedDual.ofOrderedDual (c0CoordDual n))) atTop (𝓝 0) :=
    lp.tendsto_of_tendsto_toWeakSpace_one hE_weak
  have hnorm :
      Tendsto (fun n ↦ ‖E (OrderedDual.ofOrderedDual (c0CoordDual n))‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hE_norm
  have hconst (n : ℕ) : ‖E (OrderedDual.ofOrderedDual (c0CoordDual n))‖ = 1 := by
    have hmap : ‖E (OrderedDual.ofOrderedDual (c0CoordDual n))‖ =
        ‖OrderedDual.ofOrderedDual (c0CoordDual n)‖ :=
      (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm.norm_map _
    rw [hmap, OrderedDual.norm_ofOrderedDual, norm_c0CoordDual]
  simp only [hconst] at hnorm
  exact absurd (tendsto_nhds_unique hnorm tendsto_const_nhds) zero_ne_one

/-- The identity operator on `c₀ = C₀(ℕ, ℝ)` is limitedly L-weakly compact (since `C₀(ℕ, ℝ)` has
order-continuous norm, every limited subset is almost limited and hence L-weakly compact). -/
theorem id_c0_isLimitedlyLWeaklyCompact :
    (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).IsLimitedlyLWeaklyCompactOperator := by
  have : HasOrderContinuousNorm C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.hasOrderContinuousNorm_nat
  intro A hA
  simpa using hA.isAlmostLimitedSet.isLWeaklyCompactSet_of_hasOrderContinuousNorm

/-- **Erratum counterexample for Definition 1.10(e)**: the identity operator on `C₀(ℕ, ℝ)` is
limitedly L-weakly compact, yet the disjoint bounded sequence `c0CoordDual` in
`OrderedDual C₀(ℕ, ℝ)` satisfies `dualMap id (c0CoordDual n) = c0CoordDual n`, which is not
weakly null. -/
theorem exists_counterexample_def_1_10_e :
    ∃ (X F : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : Lattice F) (_ : IsOrderedAddMonoid F)
      (_ : PosSMulMono ℝ F) (_ : HasSolidNorm F) (_ : CompleteSpace F) (T : X →L[ℝ] F)
      (f : ℕ → OrderedDual F),
      T.IsLimitedlyLWeaklyCompactOperator ∧ IsDisjointSeq f ∧
        Bornology.IsBounded (Set.range f) ∧
        ¬ OrderedDual.IsWeakNullSeq (fun n ↦ OrderedDual.dualMap T (f n)) := by
  refine ⟨C₀(ℕ, ℝ), C₀(ℕ, ℝ), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ContinuousLinearMap.id ℝ C₀(ℕ, ℝ), c0CoordDual, id_c0_isLimitedlyLWeaklyCompact,
    isDisjointSeq_c0CoordDual, isBounded_range_c0CoordDual, ?_⟩
  have hid : (fun n ↦ OrderedDual.dualMap (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) (c0CoordDual n)) =
      c0CoordDual := by
    ext n x
    rw [OrderedDual.dualMap_apply, ContinuousLinearMap.id_apply]
  simpa only [hid] using not_isWeakNullSeq_c0CoordDual

end Papers.arxiv_2402_09123

end

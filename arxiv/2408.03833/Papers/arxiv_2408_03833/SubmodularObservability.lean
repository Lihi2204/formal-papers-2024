module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad H. Kazma, Ahmad F. Taha,
   "Multilinear Extensions in Submodular Optimization for Optimal Sensor Scheduling in Nonlinear
   Networks", arXiv:2408.03833, https://arxiv.org/abs/2408.03833. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SubmodularMetrics
public import PaperLib.Optimization.Combinatorial.GreedyApproximation
public import PaperLib.Optimization.Combinatorial.MultilinearCalculus
public import PaperLib.Optimization.Combinatorial.MultilinearExtension
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Submodular
public import PaperLib.Optimization.Submodular.MatroidPipageRounding
public import PaperLib.Optimization.Submodular.Subsampling
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2408_03833.NonlinearObservability

import PaperLib.Optimization.Submodular.PiecewiseContinuousGreedy

/-!
# Submodular Observability Metrics and SNS Guarantees

This module formalizes Sections 3 and 4 of Kazma and Taha (`arXiv:2408.03833`) under
standard Lean axioms:

1. **Modularity, supermodularity, submodularity, and SNS optimization**: supermodular and modular
   set functions (`Optimization.PseudoBoolean.IsSupermodular`, `IsModularSetFn`,
   `isModularSetFn_iff_submodular_and_supermodular`), matrix modularity `IsModularMatrixFn`, SNS
   feasibility (`snsFeasible`, `snsExactFeasible`, `snsOptValue`), Nemhauser–Wolsey–Fisher
   `(1 - 1/e)` greedy bound, multilinear continuous relaxation equivalence, general matroid and
   cardinality-constrained deterministic pipage rounding, and piecewise-differentiable continuous
   greedy guarantees.
2. **Variational Gramian modularity and observability metric submodularity**:
   modularity and Loewner monotonicity of `paramVarObsGramian`, modularity of `varObsTraceFn`,
   submodularity and Grassmann derived-function proof of `varObsRankFn`, regularized polymatroid
   `varObsRegLogDetFn`, subset positive-definite diminishing returns, global `EReal` submodularity
   `varObsLogDetERealFn`, and greedy / piecewise-differentiable continuous-greedy `(1 - 1/e)`
   bounds.
-/

public section

namespace Papers.arxiv_2408_03833

open Filter Matrix PaperLib PaperLib.Optimization.Submodular Topology
open scoped MatrixOrder

/-! ### 1. Supermodularity, Modularity, and Cardinality-Constrained SNS -/

section SetFunctions

/-- Lattice supermodularity, reusing
`Optimization.PseudoBoolean.IsSupermodular`. -/
abbrev IsSupermodular := @Optimization.PseudoBoolean.IsSupermodular

/-- Characterization of `IsSupermodular`. -/
theorem isSupermodular_iff {L K : Type*} [Add K] [LE K] [Lattice L] (f : L → K) :
    IsSupermodular f ↔ ∀ a b : L, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b) := Iff.rfl

/-- Negation converts supermodularity to submodularity in an ordered abelian group. -/
theorem isSupermodular_iff_isSubmodular_neg {L K : Type*} [Lattice L] [AddCommGroup K]
    [PartialOrder K] [IsOrderedAddMonoid K] (f : L → K) :
    IsSupermodular f ↔ TauCeti.IsSubmodular (fun a ↦ -f a) :=
  Optimization.PseudoBoolean.isSubmodular_neg_iff.symm

/-- Supermodularity is equivalent to monotone increasing marginal returns. -/
theorem isSupermodular_iff_marginalReturn_monotone {E K : Type*} [DecidableEq E] [AddCommGroup K]
    [PartialOrder K] [IsOrderedAddMonoid K] {f : Finset E → K} :
    IsSupermodular f ↔
      ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃e : E⦄, e ∉ T →
        marginalReturn f e S ≤ marginalReturn f e T := by
  rw [isSupermodular_iff_isSubmodular_neg, isSubmodular_iff_marginalReturn_antitone]
  refine forall₃_congr fun S T _ ↦ forall₂_congr fun e _ ↦ ?_
  simp only [marginalReturn_neg, neg_le_neg_iff]

/-- Modular set function `f S = w₀ + ∑ s ∈ S, w s`. -/
def IsModularSetFn {E K : Type*} [AddCommMonoid K] (f : Finset E → K) : Prop :=
  ∃ w₀ : K, ∃ w : E → K, ∀ S : Finset E, f S = w₀ + ∑ s ∈ S, w s

/-- Characterization of `IsModularSetFn`. -/
theorem isModularSetFn_iff {E K : Type*} [AddCommMonoid K] (f : Finset E → K) :
    IsModularSetFn f ↔ ∃ w₀ : K, ∃ w : E → K, ∀ S : Finset E, f S = w₀ + ∑ s ∈ S, w s :=
  Iff.rfl

/-- Over an abelian group, `IsModularSetFn f` is equivalent to `Optimization.IsLinearSetFn f`. -/
theorem isModularSetFn_iff_isLinearSetFn {E K : Type*} [DecidableEq E] [AddCommGroup K]
    (f : Finset E → K) :
    IsModularSetFn f ↔ Optimization.IsLinearSetFn f := by
  rw [Optimization.isLinearSetFn_iff_eq_const_add_sum]
  refine ⟨fun ⟨w₀, w, hw⟩ S ↦ ?_, fun h ↦ ⟨f ∅, fun e ↦ marginalReturn f e ∅, h⟩⟩
  have hw0 : f ∅ = w₀ := by simpa using hw ∅
  have hwe : ∀ e, marginalReturn f e ∅ = w e := fun e ↦ by
    simp [marginalReturn_def, hw {e}, hw0]
  simp only [hw0, hwe, hw S]

/-- Modular valuation identity `f (S ∪ T) + f (S ∩ T) = f S + f T`. -/
theorem IsModularSetFn.map_union_add_map_inter {E K : Type*} [DecidableEq E] [AddCommMonoid K]
    {f : Finset E → K} (hf : IsModularSetFn f) (S T : Finset E) :
    f (S ∪ T) + f (S ∩ T) = f S + f T := by
  rcases hf with ⟨w₀, w, hw⟩
  rw [hw (S ∪ T), hw (S ∩ T), hw S, hw T]
  calc
    (w₀ + ∑ s ∈ S ∪ T, w s) + (w₀ + ∑ s ∈ S ∩ T, w s)
        = (w₀ + w₀) + (∑ s ∈ S ∪ T, w s + ∑ s ∈ S ∩ T, w s) := by ac_rfl
    _ = (w₀ + w₀) + (∑ s ∈ S, w s + ∑ s ∈ T, w s) := by rw [Finset.sum_union_inter]
    _ = (w₀ + ∑ s ∈ S, w s) + (w₀ + ∑ s ∈ T, w s) := by ac_rfl

/-- Every modular set function is submodular. -/
theorem IsModularSetFn.isSubmodular {E K : Type*} [DecidableEq E] [AddCommMonoid K] [Preorder K]
    {f : Finset E → K} (hf : IsModularSetFn f) : TauCeti.IsSubmodular f :=
  (TauCeti.isSubmodular_def _).mpr fun S T ↦ le_of_eq (hf.map_union_add_map_inter S T)

/-- Every modular set function is supermodular. -/
theorem IsModularSetFn.isSupermodular {E K : Type*} [DecidableEq E] [AddCommMonoid K] [Preorder K]
    {f : Finset E → K} (hf : IsModularSetFn f) : IsSupermodular f :=
  fun S T ↦ le_of_eq (hf.map_union_add_map_inter S T).symm

/-- A set function is modular if and only if it is both submodular and supermodular. -/
theorem isModularSetFn_iff_submodular_and_supermodular {E K : Type*} [DecidableEq E]
    [AddCommGroup K] [PartialOrder K] {f : Finset E → K} :
    IsModularSetFn f ↔ TauCeti.IsSubmodular f ∧ IsSupermodular f := by
  refine ⟨fun hf ↦ ⟨hf.isSubmodular, hf.isSupermodular⟩, fun ⟨hsub, hsup⟩ ↦ ?_⟩
  rw [isModularSetFn_iff_isLinearSetFn, Optimization.isLinearSetFn_iff_eq_const_add_sum]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h1 : f (insert a S) + f ∅ ≤ f {a} + f S := by
      simpa [Finset.singleton_inter_of_notMem ha] using hsub.apply {a} S
    have h2 : f {a} + f S ≤ f (insert a S) + f ∅ := by
      simpa [Finset.singleton_inter_of_notMem ha] using hsup {a} S
    have heq : f (insert a S) + f ∅ = f {a} + f S := le_antisymm h1 h2
    have hstep : f (insert a S) = marginalReturn f a ∅ + f S := by
      change f (insert a S) = (f {a} - f ∅) + f S
      rw [eq_sub_of_add_eq heq]
      abel
    rw [hstep, ih, Finset.sum_insert ha]
    abel

/-- Matrix-valued modularity: `F S = F ∅ + ∑ j ∈ S, M j`. -/
def IsModularMatrixFn {V n R : Type*} [AddCommMonoid R] (M : V → Matrix n n R)
    (F : Finset V → Matrix n n R) : Prop :=
  ∀ S : Finset V, F S = F ∅ + ∑ j ∈ S, M j

/-- Characterization of `IsModularMatrixFn`. -/
theorem isModularMatrixFn_iff {V n R : Type*} [AddCommMonoid R] (M : V → Matrix n n R)
    (F : Finset V → Matrix n n R) :
    IsModularMatrixFn M F ↔ ∀ S : Finset V, F S = F ∅ + ∑ j ∈ S, M j := Iff.rfl

/-- Union-intersection identity `F (S ∪ T) + F (S ∩ T) = F S + F T` for modular matrix maps. -/
theorem IsModularMatrixFn.map_union_add_map_inter {V n R : Type*} [DecidableEq V]
    [AddCommMonoid R] {M : V → Matrix n n R} {F : Finset V → Matrix n n R}
    (hF : IsModularMatrixFn M F) (S T : Finset V) :
    F (S ∪ T) + F (S ∩ T) = F S + F T := by
  have h := (isModularMatrixFn_iff M F).mp hF
  rw [h (S ∪ T), h (S ∩ T), h S, h T]
  calc
    (F ∅ + ∑ j ∈ S ∪ T, M j) + (F ∅ + ∑ j ∈ S ∩ T, M j)
        = (F ∅ + F ∅) + (∑ j ∈ S ∪ T, M j + ∑ j ∈ S ∩ T, M j) := by ac_rfl
    _ = (F ∅ + F ∅) + (∑ j ∈ S, M j + ∑ j ∈ T, M j) := by rw [Finset.sum_union_inter]
    _ = (F ∅ + ∑ j ∈ S, M j) + (F ∅ + ∑ j ∈ T, M j) := by ac_rfl

/-- The trace of a modular matrix function is a modular set function. -/
theorem IsModularMatrixFn.trace_isModularSetFn {V n R : Type*} [Fintype n] [CommSemiring R]
    {M : V → Matrix n n R} {F : Finset V → Matrix n n R} (hF : IsModularMatrixFn M F) :
    IsModularSetFn (fun S ↦ (F S).trace) := by
  refine ⟨(F ∅).trace, fun j ↦ (M j).trace, fun S ↦ ?_⟩
  dsimp only
  rw [(isModularMatrixFn_iff M F).mp hF S, trace_add, trace_sum]

end SetFunctions

section SnsOptimization

/-- Downward-closed cardinality-constrained SNS feasible sets `{S ⊆ U | S.card ≤ r}`. -/
def snsFeasible {V : Type*} (U : Finset V) (r : ℕ) : Set (Finset V) :=
  {S : Finset V | S ⊆ U ∧ S.card ≤ r}

/-- Definitional formula for `snsFeasible`. -/
theorem snsFeasible_def {V : Type*} (U : Finset V) (r : ℕ) :
    snsFeasible U r = {S : Finset V | S ⊆ U ∧ S.card ≤ r} := by rfl

/-- Membership characterization for `snsFeasible`. -/
@[simp]
theorem mem_snsFeasible_iff {V : Type*} (S U : Finset V) (r : ℕ) :
    S ∈ snsFeasible U r ↔ S ⊆ U ∧ S.card ≤ r := by exact Iff.rfl

/-- Exact-cardinality SNS feasible sets `{S ⊆ U | S.card = r}`. -/
def snsExactFeasible {V : Type*} (U : Finset V) (r : ℕ) : Set (Finset V) :=
  {S : Finset V | S ⊆ U ∧ S.card = r}

/-- Definitional formula for `snsExactFeasible`. -/
theorem snsExactFeasible_def {V : Type*} (U : Finset V) (r : ℕ) :
    snsExactFeasible U r = {S : Finset V | S ⊆ U ∧ S.card = r} := by rfl

/-- Membership characterization for `snsExactFeasible`. -/
@[simp]
theorem mem_snsExactFeasible_iff {V : Type*} (S U : Finset V) (r : ℕ) :
    S ∈ snsExactFeasible U r ↔ S ⊆ U ∧ S.card = r := by exact Iff.rfl

/-- Exact-cardinality feasible sets are contained in `snsFeasible U r`. -/
theorem snsExactFeasible_subset_snsFeasible {V : Type*} (U : Finset V) (r : ℕ) :
    snsExactFeasible U r ⊆ snsFeasible U r :=
  fun _ hS ↦ ⟨hS.1, le_of_eq hS.2⟩

/-- `snsFeasible U r` is always nonempty (`∅` is feasible). -/
theorem snsFeasible_nonempty {V : Type*} (U : Finset V) (r : ℕ) :
    (snsFeasible U r).Nonempty :=
  ⟨∅, Finset.empty_subset U, Nat.zero_le r⟩

/-- `snsFeasible U r` is finite. -/
theorem finite_snsFeasible {V : Type*} (U : Finset V) (r : ℕ) :
    (snsFeasible U r).Finite :=
  (U.powerset.finite_toSet).subset fun _ hS ↦ Finset.mem_powerset.mpr hS.1

/-- Any `S ∈ snsFeasible U r` extends to an exact-cardinality set `T ∈ snsExactFeasible U r`
when `r ≤ U.card`. -/
theorem exists_snsExactFeasible_superset {V : Type*} {U S : Finset V} {r : ℕ}
    (hS : S ∈ snsFeasible U r) (hr : r ≤ U.card) :
    ∃ T ∈ snsExactFeasible U r, S ⊆ T := by
  classical
  obtain ⟨hSU, hScard⟩ := hS
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hScard
  induction k generalizing S with
  | zero => exact ⟨S, ⟨hSU, by omega⟩, Finset.Subset.refl S⟩
  | succ k ih =>
    have hssub : S ⊂ U := ssubset_of_subset_of_ne hSU fun heq ↦ by subst heq; omega
    obtain ⟨e, heU, heS⟩ := Finset.exists_of_ssubset hssub
    have hcard_ins : (insert e S).card = S.card + 1 := Finset.card_insert_of_notMem heS
    obtain ⟨T, hT, hsubT⟩ := ih (Finset.insert_subset_iff.mpr ⟨heU, hSU⟩) (by omega) (by omega)
    exact ⟨T, hT, (Finset.subset_insert e S).trans hsubT⟩

/-- When `r ≤ U.card`, `Optimization.greedyCardSet f U r` attains exact cardinality `r`. -/
theorem card_greedyCardSet_eq {V : Type*} [DecidableEq V] (f : Finset V → ℝ) (U : Finset V)
    {r : ℕ} (hr : r ≤ U.card) : (Optimization.greedyCardSet f U r).card = r := by
  have hseq : ∀ k ≤ U.card, (Optimization.greedyCardSeq f U k).card = k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hcard := ih (Nat.le_of_succ_le hk)
      have hne : (U \ Optimization.greedyCardSeq f U k).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hUsub
        have := Finset.card_le_card hUsub
        omega
      rw [Optimization.greedyCardSeq_succ,
        Optimization.card_greedyCardStep_eq_of_sdiff_nonempty f hne, hcard]
  exact hseq r hr

/-- Optimal SNS objective
$f^* = \sup_{\mathcal{S} \subseteq U,\, |\mathcal{S}| \le r} f(\mathcal{S})$. -/
noncomputable def snsOptValue {V : Type*} (f : Finset V → ℝ) (U : Finset V) (r : ℕ) : ℝ :=
  sSup (f '' snsFeasible U r)

/-- Definitional formula for `snsOptValue`. -/
theorem snsOptValue_def {V : Type*} (f : Finset V → ℝ) (U : Finset V) (r : ℕ) :
    snsOptValue f U r = sSup (f '' snsFeasible U r) := by rfl

/-- The image of `snsFeasible U r` under `f` is bounded above. -/
theorem bddAbove_image_snsFeasible {V : Type*} (f : Finset V → ℝ) (U : Finset V) (r : ℕ) :
    BddAbove (f '' snsFeasible U r) :=
  ((finite_snsFeasible U r).image f).bddAbove

/-- Every feasible subset has value at most `snsOptValue f U r`. -/
theorem le_snsOptValue {V : Type*} (f : Finset V → ℝ) {U S : Finset V} {r : ℕ}
    (hS : S ∈ snsFeasible U r) : f S ≤ snsOptValue f U r :=
  le_csSup (bddAbove_image_snsFeasible f U r) ⟨S, hS, rfl⟩

/-- Attainment of `snsOptValue f U r` by a feasible subset. -/
theorem exists_opt_snsFeasible {V : Type*} (f : Finset V → ℝ) (U : Finset V) (r : ℕ) :
    ∃ S ∈ snsFeasible U r, f S = snsOptValue f U r := by
  let fam : Finset (Finset V) := U.powerset.filter (fun S ↦ S.card ≤ r)
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), Nat.zero_le r⟩⟩
  obtain ⟨S, hSfam, hmax⟩ := Finset.exists_max_image fam f hne
  have hS : S ∈ snsFeasible U r := by
    rw [Finset.mem_filter, Finset.mem_powerset] at hSfam; exact hSfam
  have hle : snsOptValue f U r ≤ f S := by
    refine csSup_le ((snsFeasible_nonempty U r).image f) ?_
    rintro _ ⟨T, hT, rfl⟩
    exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT.1, hT.2⟩)
  exact ⟨S, hS, le_antisymm (le_snsOptValue f hS) hle⟩

/-- For monotone `f` and `r ≤ U.card`, the exact-cardinality supremum equals `snsOptValue`. -/
theorem snsOptValue_eq_sSup_snsExactFeasible {V : Type*} {f : Finset V → ℝ}
    (hf : Monotone f) (U : Finset V) {r : ℕ} (hr : r ≤ U.card) :
    snsOptValue f U r = sSup (f '' snsExactFeasible U r) := by
  classical
  obtain ⟨S, hS, hSeq⟩ := exists_opt_snsFeasible f U r
  obtain ⟨T, hT, hST⟩ := exists_snsExactFeasible_superset hS hr
  have hne : (f '' snsExactFeasible U r).Nonempty := ⟨f T, T, hT, rfl⟩
  have hbdd : BddAbove (f '' snsExactFeasible U r) := (bddAbove_image_snsFeasible f U r).mono
    (Set.image_mono (snsExactFeasible_subset_snsFeasible U r))
  refine le_antisymm ?_ (csSup_le_csSup (bddAbove_image_snsFeasible f U r) hne
    (Set.image_mono (snsExactFeasible_subset_snsFeasible U r)))
  exact hSeq.symm.trans_le ((hf hST).trans (le_csSup hbdd ⟨T, hT, rfl⟩))

/-- **Nemhauser–Wolsey–Fisher (1978) Theorem for SNS**. -/
theorem nemhauser_wolsey_fisher_sns {V : Type*} [DecidableEq V] {f : Finset V → ℝ}
    (hf : IsPolymatroidFn f) (U : Finset V) (r : ℕ) :
    (1 - Real.exp (-1)) * (snsOptValue f U r - f ∅) ≤
      f (Optimization.greedyCardSet f U r) - f ∅ := by
  obtain ⟨O, ⟨hOU, hOr⟩, hOeq⟩ := exists_opt_snsFeasible f U r
  rw [← hOeq]
  exact hf.le_greedyCardSet_of_card_le hOU hOr

/-- Normalized form of `nemhauser_wolsey_fisher_sns` (`f ∅ = 0`). -/
theorem nemhauser_wolsey_fisher_sns_mul {V : Type*} [DecidableEq V] {f : Finset V → ℝ}
    (hf : IsPolymatroidFn f) (U : Finset V) (r : ℕ) :
    (1 - Real.exp (-1)) * snsOptValue f U r ≤ f (Optimization.greedyCardSet f U r) := by
  have h := nemhauser_wolsey_fisher_sns hf U r
  rwa [hf.map_empty, sub_zero, sub_zero] at h

end SnsOptimization

section MultilinearRelaxation

/-- Fractional feasible set `{x ∈ [0, 1]^V | ∑ v, x v ≤ r}` for the continuous SNS relaxation. -/
def snsRelaxedFeasible (V : Type*) [Fintype V] (r : ℕ) : Set (V → ℝ) :=
  {x : V → ℝ | (∀ v, x v ∈ Set.Icc 0 1) ∧ ∑ v : V, x v ≤ (r : ℝ)}

/-- Definitional formula for `snsRelaxedFeasible`. -/
theorem snsRelaxedFeasible_def (V : Type*) [Fintype V] (r : ℕ) :
    snsRelaxedFeasible V r =
      {x : V → ℝ | (∀ v, x v ∈ Set.Icc 0 1) ∧ ∑ v : V, x v ≤ (r : ℝ)} := by rfl

/-- Membership characterization for `snsRelaxedFeasible`. -/
@[simp]
theorem mem_snsRelaxedFeasible_iff {V : Type*} [Fintype V] (x : V → ℝ) (r : ℕ) :
    x ∈ snsRelaxedFeasible V r ↔ (∀ v, x v ∈ Set.Icc 0 1) ∧ ∑ v : V, x v ≤ (r : ℝ) := by
  exact Iff.rfl

/-- Indicator vectors of feasible sensor sets lie in `snsRelaxedFeasible V r`. -/
theorem indicator_mem_snsRelaxedFeasible {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {r : ℕ} (hS : S ∈ snsFeasible Finset.univ r) :
    (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ∈ snsRelaxedFeasible V r := by
  refine ⟨fun v ↦ by by_cases hv : v ∈ S <;> simp [hv], ?_⟩
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Nat.cast_le.mpr hS.2

/-- Bernoulli expectation and derivative characterizations of the multilinear extension. -/
theorem multilinear_sns_calculus {V : Type*} [Fintype V] [DecidableEq V] (f : Finset V → ℝ)
    (x : V → ℝ) (s a b : V) (hab : a ≠ b) :
    Optimization.multilinearExtension f x =
        ∑ S : Finset V, Optimization.bernoulliSetDist x S * f S ∧
      Optimization.multilinearPartialDeriv f s x =
        ∑ S : Finset V, Optimization.bernoulliSetDist x S *
          (f (insert s S) - f (S.erase s)) ∧
      Optimization.multilinearSecondPartialDeriv f a b x =
        ∑ S : Finset V, Optimization.bernoulliSetDist x S *
          (f (insert a (insert b S)) - f (insert b (S.erase a)) -
            f (insert a (S.erase b)) + f ((S.erase a).erase b)) ∧
      (Monotone f ↔ ∀ y : V → ℝ, (∀ e, y e ∈ Set.Icc 0 1) →
        ∀ e, 0 ≤ Optimization.multilinearPartialDeriv f e y) ∧
      (TauCeti.IsSubmodular f ↔ ∀ y : V → ℝ, (∀ e, y e ∈ Set.Icc 0 1) →
        ∀ u v : V, u ≠ v → Optimization.multilinearSecondPartialDeriv f u v y ≤ 0) :=
  ⟨Optimization.multilinearExtension_eq_expectation f x,
   Optimization.multilinearPartialDeriv_eq_expectation f s x,
   Optimization.multilinearSecondPartialDeriv_eq_expectation f hab x,
   Optimization.monotone_iff_forall_multilinearPartialDeriv_nonneg,
   Optimization.isSubmodular_iff_forall_multilinearSecondPartialDeriv_nonpos⟩

/-- **Lemma — General matroid base-polyhedron pipage rounding**:
for any finite matroid `M`, submodular `f`, and
`x ∈ basePolyhedron (fun S : Finset V ↦ (M.finsetRk S : ℝ))`, deterministic matroid
pipage rounding `matroidPipageRound f M x` terminates in at most `Fintype.card V` swap steps
with a matroid base `B` satisfying `F(x) ≤ f B`. -/
theorem pipage_rounding_matroid_base_guarantee {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matroid V) {f : Finset V → ℝ} (hf : TauCeti.IsSubmodular f)
    {x : V → ℝ} (hx : x ∈ basePolyhedron (fun S : Finset V ↦ (M.finsetRk S : ℝ))) :
    M.IsBase (matroidPipageRound f M x : Set V) ∧
      Optimization.multilinearExtension f x ≤ f (matroidPipageRound f M x) :=
  matroidPipageRound_isBase_and_le M hf hx

/-- **Lemma — General matroid independent-set polytope pipage
rounding**: for any finite matroid `M`, monotone submodular `f` (without requiring `f ∅ = 0`),
and `x` in the matroid independent-set polytope `polymatroid (fun S ↦ (M.finsetRk S : ℝ))`,
deterministic pipage rounding `matroidPipageRoundPolytope f M x` returns a base (hence
independent set) satisfying `F(x) ≤ f (matroidPipageRoundPolytope f M x)`. -/
theorem pipage_rounding_matroid_guarantee {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matroid V) {f : Finset V → ℝ} (hmono : Monotone f) (hf : TauCeti.IsSubmodular f)
    {x : V → ℝ} (hx : x ∈ polymatroid (fun S : Finset V ↦ (M.finsetRk S : ℝ))) :
    M.IsBase (matroidPipageRoundPolytope f M x : Set V) ∧
      M.Indep (matroidPipageRoundPolytope f M x : Set V) ∧
      Optimization.multilinearExtension f x ≤ f (matroidPipageRoundPolytope f M x) :=
  matroidPipageRoundPolytope_isBase_and_le M hmono hf hx

/-- **Lemma — Exact-cardinality deterministic pipage rounding**. -/
theorem pipage_rounding_exact_sns_guarantee {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℝ} (hf : TauCeti.IsSubmodular f) {x : V → ℝ}
    (hx : ∀ v, x v ∈ Set.Icc 0 1) {r : ℕ} (hr : ∑ v : V, x v = (r : ℝ)) :
    matroidPipageRound f (Matroid.unifOn Set.univ r) x ∈ snsExactFeasible Finset.univ r ∧
      Optimization.multilinearExtension f x ≤
        f (matroidPipageRound f (Matroid.unifOn Set.univ r) x) := by
  obtain ⟨hcard, hval⟩ := cardExactPipageRound_card_eq_and_le hf hx hr
  exact ⟨⟨Finset.subset_univ _, hcard⟩, hval⟩

/-- **Lemma — Downward-closed deterministic pipage rounding**. -/
theorem pipage_rounding_sns_guarantee {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℝ} (hmono : Monotone f) (hf : TauCeti.IsSubmodular f) {r : ℕ} {x : V → ℝ}
    (hx : x ∈ snsRelaxedFeasible V r) :
    cardPipageRound f r x ∈ snsFeasible Finset.univ r ∧
      Optimization.multilinearExtension f x ≤ f (cardPipageRound f r x) := by
  obtain ⟨hcard, hval⟩ := cardPipageRound_card_le_and_le hmono hf hx.1 hx.2
  exact ⟨⟨Finset.subset_univ _, hcard⟩, hval⟩

/-- Equality between the discrete SNS optimum and the continuous multilinear relaxation optimum. -/
theorem snsOptValue_eq_sSup_multilinearExtension {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℝ} (hmono : Monotone f) (hf : TauCeti.IsSubmodular f) (r : ℕ) :
    sSup (Optimization.multilinearExtension f '' snsRelaxedFeasible V r) =
      snsOptValue f Finset.univ r := by
  obtain ⟨Sopt, hSopt, hSopt_eq⟩ := exists_opt_snsFeasible f Finset.univ r
  have hne : (Optimization.multilinearExtension f '' snsRelaxedFeasible V r).Nonempty :=
    ⟨Optimization.multilinearExtension f 0, 0,
      ⟨fun _ ↦ Set.left_mem_Icc.mpr zero_le_one, by simp⟩, rfl⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have ⟨hS, hle⟩ := pipage_rounding_sns_guarantee hmono hf hx
    exact hle.trans (le_snsOptValue f hS)
  · have hbdd : BddAbove (Optimization.multilinearExtension f '' snsRelaxedFeasible V r) := by
      refine ⟨snsOptValue f Finset.univ r, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have ⟨hS, hle⟩ := pipage_rounding_sns_guarantee hmono hf hx
      exact hle.trans (le_snsOptValue f hS)
    rw [← hSopt_eq, ← Optimization.multilinearExtension_indicator f Sopt]
    exact le_csSup hbdd ⟨_, indicator_mem_snsRelaxedFeasible hSopt, rfl⟩

/-- **Theorem — Piecewise-Differentiable Continuous Greedy +
Deterministic Pipage Rounding SNS Guarantee**: from a continuous trajectory `x` on `[0, 1]`
starting at `0` that is differentiable outside a finite switching set `B` with feasible greedy
velocity `v t ∈ snsRelaxedFeasible V r`, both the fractional endpoint `F(x 1)` and the
deterministic pipage-rounded discrete set `cardPipageRound f r (x 1)` achieve `(1 - 1/e)` of
`snsOptValue f Finset.univ r`. -/
theorem continuous_greedy_sns_guarantee {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℝ} (hf : IsPolymatroidFn f) {r : ℕ}
    {B : Set ℝ} (hB : B.Finite) {x v : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = 0)
    (hv_feas : ∀ t ∈ Set.Ioo 0 1 \ B, v t ∈ snsRelaxedFeasible V r)
    (hx_deriv : ∀ t ∈ Set.Ioo 0 1 \ B, HasDerivAt x (v t) t)
    (hgreedy : ∀ t ∈ Set.Ioo 0 1 \ B, ∀ O ∈ snsFeasible Finset.univ r,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) ≤
        ∑ s : V, v t s * Optimization.multilinearPartialDeriv f s (x t)) :
    (1 - Real.exp (-1)) * (snsOptValue f Finset.univ r - f ∅) ≤
        Optimization.multilinearExtension f (x 1) - f ∅ ∧
      x 1 ∈ snsRelaxedFeasible V r ∧
      cardPipageRound f r (x 1) ∈ snsFeasible Finset.univ r ∧
      Optimization.multilinearExtension f (x 1) ≤ f (cardPipageRound f r (x 1)) ∧
      (1 - Real.exp (-1)) * (snsOptValue f Finset.univ r - f ∅) ≤
        f (cardPipageRound f r (x 1)) - f ∅ := by
  obtain ⟨O, hO, hOeq⟩ := exists_opt_snsFeasible f Finset.univ r
  have ⟨hx_box, hbound⟩ := continuousGreedy_piecewise_ode_approx hf.monotone hf.submodular
    (snsFeasible Finset.univ r) hB hx_cont hx0 (fun t ht ↦ (hv_feas t ht).1) hx_deriv hgreedy
  have hfrac : (1 - Real.exp (-1)) * (snsOptValue f Finset.univ r - f ∅) ≤
      Optimization.multilinearExtension f (x 1) - f ∅ := by
    rw [← hOeq]
    exact hbound O hO
  have hsum1 : ∑ s : V, x 1 s ≤ (r : ℝ) := by
    simpa only [mul_one] using
      sum_le_of_hasDerivAt_sum_le_diff_finite hB hx_cont hx0 hx_deriv
        (fun t ht ↦ (hv_feas t ht).2) (Set.right_mem_Icc.mpr zero_le_one)
  have hx1_feas : x 1 ∈ snsRelaxedFeasible V r :=
    ⟨hx_box 1 (Set.right_mem_Icc.mpr zero_le_one), hsum1⟩
  have ⟨hS, hround⟩ := pipage_rounding_sns_guarantee hf.monotone hf.submodular hx1_feas
  exact ⟨hfrac, hx1_feas, hS, hround, hfrac.trans (sub_le_sub_right hround (f ∅))⟩

/-- Convenience specialization of `continuous_greedy_sns_guarantee` for piecewise-constant
indicator velocities `fun s ↦ if s ∈ I t then 1 else 0` outside a finite switching set `B`. -/
theorem continuous_greedy_sns_guarantee_of_piecewise_set {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℝ} (hf : IsPolymatroidFn f) {r : ℕ}
    {B : Set ℝ} (hB : B.Finite) {x : ℝ → V → ℝ} {I : ℝ → Finset V}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = 0)
    (hI_feas : ∀ t ∈ Set.Ioo 0 1 \ B, I t ∈ snsFeasible Finset.univ r)
    (hx_deriv : ∀ t ∈ Set.Ioo 0 1 \ B, HasDerivAt x (fun s ↦ if s ∈ I t then 1 else 0) t)
    (hgreedy : ∀ t ∈ Set.Ioo 0 1 \ B, ∀ O ∈ snsFeasible Finset.univ r,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) ≤
        ∑ s ∈ I t, Optimization.multilinearPartialDeriv f s (x t)) :
    (1 - Real.exp (-1)) * (snsOptValue f Finset.univ r - f ∅) ≤
        Optimization.multilinearExtension f (x 1) - f ∅ ∧
      x 1 ∈ snsRelaxedFeasible V r ∧
      cardPipageRound f r (x 1) ∈ snsFeasible Finset.univ r ∧
      Optimization.multilinearExtension f (x 1) ≤ f (cardPipageRound f r (x 1)) ∧
      (1 - Real.exp (-1)) * (snsOptValue f Finset.univ r - f ∅) ≤
        f (cardPipageRound f r (x 1)) - f ∅ := by
  refine continuous_greedy_sns_guarantee hf hB hx_cont hx0
    (fun t ht ↦ indicator_mem_snsRelaxedFeasible (hI_feas t ht)) hx_deriv fun t ht O hO ↦ ?_
  have hsum : (∑ s : V, (if s ∈ I t then (1 : ℝ) else 0) *
      Optimization.multilinearPartialDeriv f s (x t)) =
      ∑ s ∈ I t, Optimization.multilinearPartialDeriv f s (x t) := by
    simp
  rw [hsum]
  exact hgreedy t ht O hO

end MultilinearRelaxation

/-! ### 2. Variational Gramian Modularity and Observability Metrics -/

section VariationalMetrics

/-- Modularity of `paramVarObsGramian`:
$V_o(\mathcal{S}) = V_o(\emptyset) + \sum_{j \in \mathcal{S}} V_o(\{j\})$. -/
theorem paramVarObsGramian_modular {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (S : Finset V) :
    paramVarObsGramian fTilde c x₀ N S =
      paramVarObsGramian fTilde c x₀ N ∅ +
        ∑ j ∈ S, paramVarObsGramian fTilde c x₀ N {j} := by
  rw [paramVarObsGramian_empty, zero_add, paramVarObsGramian_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [paramVarObsGramian_def, Finset.sum_singleton]

/-- Single-sensor evaluation of `paramVarObsGramian`. -/
@[simp]
theorem paramVarObsGramian_singleton {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (j : V) :
    paramVarObsGramian fTilde c x₀ N {j} = sensorGramianAtom fTilde c x₀ N j := by
  rw [paramVarObsGramian_def, Finset.sum_singleton]

/-- `paramVarObsGramian` is a modular matrix function. -/
theorem isModularMatrixFn_paramVarObsGramian {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ) (N : ℕ) :
    IsModularMatrixFn (fun j ↦ paramVarObsGramian fTilde c x₀ N {j})
      (paramVarObsGramian fTilde c x₀ N) :=
  paramVarObsGramian_modular fTilde c x₀ N

/-- Union-intersection modularity of `paramVarObsGramian`. -/
theorem paramVarObsGramian_union_add_inter {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (S T : Finset V) :
    paramVarObsGramian fTilde c x₀ N (S ∪ T) + paramVarObsGramian fTilde c x₀ N (S ∩ T) =
      paramVarObsGramian fTilde c x₀ N S + paramVarObsGramian fTilde c x₀ N T :=
  (isModularMatrixFn_paramVarObsGramian fTilde c x₀ N).map_union_add_map_inter S T

/-- Loewner monotonicity of `paramVarObsGramian` (`S ⊆ T → V_o(S) ≤ V_o(T)`). -/
theorem paramVarObsGramian_monotone_loewner {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    Monotone (paramVarObsGramian fTilde c x₀ N) := by
  classical
  intro S T hST
  rw [Matrix.le_iff]
  have hdiff : paramVarObsGramian fTilde c x₀ N T - paramVarObsGramian fTilde c x₀ N S =
      ∑ j ∈ T \ S, sensorGramianAtom fTilde c x₀ N j := by
    rw [paramVarObsGramian_def, paramVarObsGramian_def]
    have hsplit : ∑ j ∈ T, sensorGramianAtom fTilde c x₀ N j =
        (∑ j ∈ S, sensorGramianAtom fTilde c x₀ N j) +
          ∑ j ∈ T \ S, sensorGramianAtom fTilde c x₀ N j := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
    rw [hsplit, add_sub_cancel_left]
  rw [hdiff]
  exact Matrix.posSemidef_sum_of_posSemidef fun j _ ↦ posSemidef_sensorGramianAtom fTilde c x₀ N j

/-- Trace observability metric $f(\mathcal{S}) = \mathrm{trace}(V_o(\mathcal{S}))$. -/
noncomputable def varObsTraceFn {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (S : Finset V) : ℝ :=
  (paramVarObsGramian fTilde c x₀ N S).trace

/-- Definitional formula for `varObsTraceFn`. -/
theorem varObsTraceFn_def {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    varObsTraceFn fTilde c x₀ N = fun S ↦ (paramVarObsGramian fTilde c x₀ N S).trace := by rfl

/-- Pointwise evaluation of `varObsTraceFn`. -/
@[simp, grind =]
theorem varObsTraceFn_apply {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (S : Finset V) :
    varObsTraceFn fTilde c x₀ N S = (paramVarObsGramian fTilde c x₀ N S).trace := by rfl

/-- Normalization `varObsTraceFn ... ∅ = 0`. -/
theorem varObsTraceFn_empty {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    varObsTraceFn fTilde c x₀ N ∅ = 0 := by simp [varObsTraceFn_apply]

/-- `varObsTraceFn` is a modular set function. -/
theorem isModularSetFn_varObsTraceFn {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    IsModularSetFn (varObsTraceFn fTilde c x₀ N) := by
  refine ⟨0, fun j ↦ (sensorGramianAtom fTilde c x₀ N j).trace, fun S ↦ ?_⟩
  simp [varObsTraceFn_apply, paramVarObsGramian_def, trace_sum]

/-- `varObsTraceFn` is a polymatroid rank function. -/
theorem isPolymatroidFn_varObsTraceFn {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    IsPolymatroidFn (varObsTraceFn fTilde c x₀ N) := by
  simpa only [varObsTraceFn_def, paramVarObsGramian_def] using
    Matrix.isPolymatroidFn_trace_sum_of_posSemidef (posSemidef_sensorGramianAtom fTilde c x₀ N)

/-- `varObsTraceFn` is monotone increasing. -/
theorem monotone_varObsTraceFn {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    Monotone (varObsTraceFn fTilde c x₀ N) := by
  classical
  exact (isPolymatroidFn_varObsTraceFn fTilde c x₀ N).monotone

/-- `varObsTraceFn` is submodular. -/
theorem isSubmodular_varObsTraceFn {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    TauCeti.IsSubmodular (varObsTraceFn fTilde c x₀ N) :=
  (isModularSetFn_varObsTraceFn fTilde c x₀ N).isSubmodular

/-- `varObsTraceFn` is supermodular. -/
theorem isSupermodular_varObsTraceFn {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    IsSupermodular (varObsTraceFn fTilde c x₀ N) :=
  (isModularSetFn_varObsTraceFn fTilde c x₀ N).isSupermodular

/-- Greedy `(1 - 1/e)` guarantee for `varObsTraceFn`. -/
theorem greedy_varObsTraceFn_approx {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (U : Finset V) (r : ℕ) :
    (1 - Real.exp (-1)) * snsOptValue (varObsTraceFn fTilde c x₀ N) U r ≤
      varObsTraceFn fTilde c x₀ N
        (Optimization.greedyCardSet (varObsTraceFn fTilde c x₀ N) U r) :=
  nemhauser_wolsey_fisher_sns_mul (isPolymatroidFn_varObsTraceFn fTilde c x₀ N) U r

/-- Continuous greedy + deterministic pipage rounding `(1 - 1/e)` guarantee for
`varObsTraceFn`. -/
theorem continuous_greedy_varObsTraceFn_approx {V : Type*} [Fintype V] [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N r : ℕ) {B : Set ℝ} (hB : B.Finite) {x v : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = 0)
    (hv_feas : ∀ t ∈ Set.Ioo 0 1 \ B, v t ∈ snsRelaxedFeasible V r)
    (hx_deriv : ∀ t ∈ Set.Ioo 0 1 \ B, HasDerivAt x (v t) t)
    (hgreedy : ∀ t ∈ Set.Ioo 0 1 \ B, ∀ O ∈ snsFeasible Finset.univ r,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv (varObsTraceFn fTilde c x₀ N) s (x t) ≤
        ∑ s : V, v t s *
          Optimization.multilinearPartialDeriv (varObsTraceFn fTilde c x₀ N) s (x t)) :
    (1 - Real.exp (-1)) * snsOptValue (varObsTraceFn fTilde c x₀ N) Finset.univ r ≤
        Optimization.multilinearExtension (varObsTraceFn fTilde c x₀ N) (x 1) ∧
      x 1 ∈ snsRelaxedFeasible V r ∧
      cardPipageRound (varObsTraceFn fTilde c x₀ N) r (x 1) ∈ snsFeasible Finset.univ r ∧
      Optimization.multilinearExtension (varObsTraceFn fTilde c x₀ N) (x 1) ≤
        varObsTraceFn fTilde c x₀ N
          (cardPipageRound (varObsTraceFn fTilde c x₀ N) r (x 1)) ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsTraceFn fTilde c x₀ N) Finset.univ r ≤
        varObsTraceFn fTilde c x₀ N
          (cardPipageRound (varObsTraceFn fTilde c x₀ N) r (x 1)) := by
  have h := continuous_greedy_sns_guarantee (isPolymatroidFn_varObsTraceFn fTilde c x₀ N)
    hB hx_cont hx0 hv_feas hx_deriv hgreedy
  simpa only [varObsTraceFn_empty, sub_zero] using h

/-- Rank observability metric $f(\mathcal{S}) = \mathrm{rank}(V_o(\mathcal{S}))$. -/
noncomputable def varObsRankFn {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (S : Finset V) : ℝ :=
  ((paramVarObsGramian fTilde c x₀ N S).rank : ℝ)

/-- Definitional formula for `varObsRankFn`. -/
theorem varObsRankFn_def {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    varObsRankFn fTilde c x₀ N = fun S ↦ ((paramVarObsGramian fTilde c x₀ N S).rank : ℝ) := by
  rfl

/-- Pointwise evaluation of `varObsRankFn`. -/
@[simp, grind =]
theorem varObsRankFn_apply {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (S : Finset V) :
    varObsRankFn fTilde c x₀ N S = ((paramVarObsGramian fTilde c x₀ N S).rank : ℝ) := by rfl

/-- Normalization `varObsRankFn ... ∅ = 0`. -/
theorem varObsRankFn_empty {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    varObsRankFn fTilde c x₀ N ∅ = 0 := by simp [varObsRankFn_apply]

/-- Grassmann marginal-return formula for `varObsRankFn`:
$f_s(\mathcal{S}) = \mathrm{rank}(V_{o, s}) - \dim(\mathrm{im}\, V_o(\mathcal{S}) \cap
\mathrm{im}\, V_{o, s})$ for `s ∉ S`. -/
theorem varObsRankFn_marginalReturn_eq {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) {S : Finset V} {s : V} (hs : s ∉ S) :
    marginalReturn (varObsRankFn fTilde c x₀ N) s S =
      ((sensorGramianAtom fTilde c x₀ N s).rank : ℝ) -
        (Module.finrank ℝ ↥(LinearMap.range (paramVarObsGramian fTilde c x₀ N S).mulVecLin ⊓
          LinearMap.range (sensorGramianAtom fTilde c x₀ N s).mulVecLin) : ℝ) := by
  rw [marginalReturn_def, varObsRankFn_apply, varObsRankFn_apply]
  have hins : paramVarObsGramian fTilde c x₀ N (insert s S) =
      paramVarObsGramian fTilde c x₀ N S + sensorGramianAtom fTilde c x₀ N s := by
    rw [paramVarObsGramian_def, paramVarObsGramian_def, Finset.sum_insert hs, add_comm]
  rw [hins]
  exact (posSemidef_paramVarObsGramian fTilde c x₀ N S).rank_add_sub_rank_eq_sub_finrank_inf_range
    (posSemidef_sensorGramianAtom fTilde c x₀ N s)

/-- Antitonicity of `S ↦ marginalReturn (varObsRankFn ...) s S`. -/
theorem varObsRankFn_marginalReturn_antitone {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) {S T : Finset V} (hST : S ⊆ T) {s : V} (hs : s ∉ T) :
    marginalReturn (varObsRankFn fTilde c x₀ N) s T ≤
      marginalReturn (varObsRankFn fTilde c x₀ N) s S := by
  rw [varObsRankFn_marginalReturn_eq fTilde c x₀ N hs,
    varObsRankFn_marginalReturn_eq fTilde c x₀ N fun h ↦ hs (hST h)]
  have hrange : LinearMap.range (paramVarObsGramian fTilde c x₀ N S).mulVecLin ≤
      LinearMap.range (paramVarObsGramian fTilde c x₀ N T).mulVecLin := by
    rw [paramVarObsGramian_def, paramVarObsGramian_def,
      PosSemidef.range_mulVecLin_sum fun j _ ↦ posSemidef_sensorGramianAtom fTilde c x₀ N j,
      PosSemidef.range_mulVecLin_sum fun j _ ↦ posSemidef_sensorGramianAtom fTilde c x₀ N j]
    exact iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hST hj) le_rfl
  exact sub_le_sub_left (Nat.cast_le.mpr (Submodule.finrank_mono (inf_le_inf_right _ hrange))) _

/-- `varObsRankFn` is a polymatroid rank function (normalized, monotone increasing, and
submodular). -/
theorem isPolymatroidFn_varObsRankFn {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    IsPolymatroidFn (varObsRankFn fTilde c x₀ N) := by
  simpa only [varObsRankFn_def, paramVarObsGramian_def] using
    Matrix.isPolymatroidFn_cast_rank_sum_of_posSemidef (posSemidef_sensorGramianAtom fTilde c x₀ N)

/-- `varObsRankFn` is monotone increasing. -/
theorem monotone_varObsRankFn {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    Monotone (varObsRankFn fTilde c x₀ N) := by
  classical
  exact (isPolymatroidFn_varObsRankFn fTilde c x₀ N).monotone

/-- `varObsRankFn` is submodular. -/
theorem isSubmodular_varObsRankFn {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    TauCeti.IsSubmodular (varObsRankFn fTilde c x₀ N) :=
  (isPolymatroidFn_varObsRankFn fTilde c x₀ N).submodular

/-- Greedy `(1 - 1/e)` guarantee for `varObsRankFn`. -/
theorem greedy_varObsRankFn_approx {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (U : Finset V) (r : ℕ) :
    (1 - Real.exp (-1)) * snsOptValue (varObsRankFn fTilde c x₀ N) U r ≤
      varObsRankFn fTilde c x₀ N
        (Optimization.greedyCardSet (varObsRankFn fTilde c x₀ N) U r) :=
  nemhauser_wolsey_fisher_sns_mul (isPolymatroidFn_varObsRankFn fTilde c x₀ N) U r

/-- Continuous greedy + deterministic pipage rounding `(1 - 1/e)` guarantee for
`varObsRankFn`. -/
theorem continuous_greedy_varObsRankFn_approx {V : Type*} [Fintype V] [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N r : ℕ) {B : Set ℝ} (hB : B.Finite) {x v : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = 0)
    (hv_feas : ∀ t ∈ Set.Ioo 0 1 \ B, v t ∈ snsRelaxedFeasible V r)
    (hx_deriv : ∀ t ∈ Set.Ioo 0 1 \ B, HasDerivAt x (v t) t)
    (hgreedy : ∀ t ∈ Set.Ioo 0 1 \ B, ∀ O ∈ snsFeasible Finset.univ r,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv (varObsRankFn fTilde c x₀ N) s (x t) ≤
        ∑ s : V, v t s *
          Optimization.multilinearPartialDeriv (varObsRankFn fTilde c x₀ N) s (x t)) :
    (1 - Real.exp (-1)) * snsOptValue (varObsRankFn fTilde c x₀ N) Finset.univ r ≤
        Optimization.multilinearExtension (varObsRankFn fTilde c x₀ N) (x 1) ∧
      x 1 ∈ snsRelaxedFeasible V r ∧
      cardPipageRound (varObsRankFn fTilde c x₀ N) r (x 1) ∈ snsFeasible Finset.univ r ∧
      Optimization.multilinearExtension (varObsRankFn fTilde c x₀ N) (x 1) ≤
        varObsRankFn fTilde c x₀ N
          (cardPipageRound (varObsRankFn fTilde c x₀ N) r (x 1)) ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsRankFn fTilde c x₀ N) Finset.univ r ≤
        varObsRankFn fTilde c x₀ N
          (cardPipageRound (varObsRankFn fTilde c x₀ N) r (x 1)) := by
  have h := continuous_greedy_sns_guarantee (isPolymatroidFn_varObsRankFn fTilde c x₀ N)
    hB hx_cont hx0 hv_feas hx_deriv hgreedy
  simpa only [varObsRankFn_empty, sub_zero] using h

/-- Regularized normalized real log-determinant metric
$f_{A_0}(\mathcal{S}) = \log\det(A_0 + V_o(\mathcal{S})) - \log\det(A_0)$. -/
noncomputable def varObsRegLogDetFn {V : Type*} {nx : ℕ}
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ) (N : ℕ) (S : Finset V) : ℝ :=
  Real.log (A₀ + paramVarObsGramian fTilde c x₀ N S).det - Real.log A₀.det

/-- Definitional formula for `varObsRegLogDetFn`. -/
theorem varObsRegLogDetFn_def {V : Type*} {nx : ℕ}
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ) (N : ℕ) :
    varObsRegLogDetFn A₀ fTilde c x₀ N =
      fun S ↦ Real.log (A₀ + paramVarObsGramian fTilde c x₀ N S).det - Real.log A₀.det := by
  rfl

/-- Pointwise evaluation of `varObsRegLogDetFn`. -/
@[simp, grind =]
theorem varObsRegLogDetFn_apply {V : Type*} {nx : ℕ}
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ) (N : ℕ) (S : Finset V) :
    varObsRegLogDetFn A₀ fTilde c x₀ N S =
      Real.log (A₀ + paramVarObsGramian fTilde c x₀ N S).det - Real.log A₀.det := by rfl

/-- Normalization `varObsRegLogDetFn A₀ ... ∅ = 0`. -/
theorem varObsRegLogDetFn_empty {V : Type*} {nx : ℕ}
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ) (N : ℕ) :
    varObsRegLogDetFn A₀ fTilde c x₀ N ∅ = 0 := by simp [varObsRegLogDetFn_apply]

/-- `varObsRegLogDetFn` is a polymatroid rank function whenever `A₀.PosDef`. -/
theorem isPolymatroidFn_varObsRegLogDetFn {V : Type*} [DecidableEq V] {nx : ℕ}
    {A₀ : Matrix (Fin nx) (Fin nx) ℝ} (hA₀ : A₀.PosDef) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ) (N : ℕ) :
    IsPolymatroidFn (varObsRegLogDetFn A₀ fTilde c x₀ N) := by
  simpa only [varObsRegLogDetFn_def, paramVarObsGramian_def] using
    Matrix.isPolymatroidFn_log_det_add_sum_sub hA₀ (posSemidef_sensorGramianAtom fTilde c x₀ N)

/-- `varObsRegLogDetFn` is monotone increasing whenever `A₀.PosDef`. -/
theorem monotone_varObsRegLogDetFn {V : Type*} {nx : ℕ}
    {A₀ : Matrix (Fin nx) (Fin nx) ℝ} (hA₀ : A₀.PosDef)
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    Monotone (varObsRegLogDetFn A₀ fTilde c x₀ N) := by
  classical
  exact (isPolymatroidFn_varObsRegLogDetFn hA₀ fTilde c x₀ N).monotone

/-- `varObsRegLogDetFn` is submodular whenever `A₀.PosDef`. -/
theorem isSubmodular_varObsRegLogDetFn {V : Type*} [DecidableEq V] {nx : ℕ}
    {A₀ : Matrix (Fin nx) (Fin nx) ℝ} (hA₀ : A₀.PosDef)
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    TauCeti.IsSubmodular (varObsRegLogDetFn A₀ fTilde c x₀ N) :=
  (isPolymatroidFn_varObsRegLogDetFn hA₀ fTilde c x₀ N).submodular

/-- Greedy `(1 - 1/e)` guarantee for `varObsRegLogDetFn` when `A₀.PosDef`. -/
theorem greedy_varObsRegLogDetFn_approx {V : Type*} [DecidableEq V] {nx : ℕ}
    {A₀ : Matrix (Fin nx) (Fin nx) ℝ} (hA₀ : A₀.PosDef) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ) (N : ℕ) (U : Finset V) (r : ℕ) :
    (1 - Real.exp (-1)) * snsOptValue (varObsRegLogDetFn A₀ fTilde c x₀ N) U r ≤
      varObsRegLogDetFn A₀ fTilde c x₀ N
        (Optimization.greedyCardSet (varObsRegLogDetFn A₀ fTilde c x₀ N) U r) :=
  nemhauser_wolsey_fisher_sns_mul (isPolymatroidFn_varObsRegLogDetFn hA₀ fTilde c x₀ N) U r

/-- Continuous greedy + deterministic pipage rounding `(1 - 1/e)` guarantee for
`varObsRegLogDetFn`. -/
theorem continuous_greedy_varObsRegLogDetFn_approx {V : Type*} [Fintype V] [DecidableEq V]
    {nx : ℕ} {A₀ : Matrix (Fin nx) (Fin nx) ℝ} (hA₀ : A₀.PosDef)
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N r : ℕ) {B : Set ℝ} (hB : B.Finite) {x v : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = 0)
    (hv_feas : ∀ t ∈ Set.Ioo 0 1 \ B, v t ∈ snsRelaxedFeasible V r)
    (hx_deriv : ∀ t ∈ Set.Ioo 0 1 \ B, HasDerivAt x (v t) t)
    (hgreedy : ∀ t ∈ Set.Ioo 0 1 \ B, ∀ O ∈ snsFeasible Finset.univ r,
      ∑ s ∈ O, Optimization.multilinearPartialDeriv (varObsRegLogDetFn A₀ fTilde c x₀ N) s (x t) ≤
        ∑ s : V, v t s *
          Optimization.multilinearPartialDeriv (varObsRegLogDetFn A₀ fTilde c x₀ N) s (x t)) :
    (1 - Real.exp (-1)) * snsOptValue (varObsRegLogDetFn A₀ fTilde c x₀ N) Finset.univ r ≤
        Optimization.multilinearExtension (varObsRegLogDetFn A₀ fTilde c x₀ N) (x 1) ∧
      x 1 ∈ snsRelaxedFeasible V r ∧
      cardPipageRound (varObsRegLogDetFn A₀ fTilde c x₀ N) r (x 1) ∈ snsFeasible Finset.univ r ∧
      Optimization.multilinearExtension (varObsRegLogDetFn A₀ fTilde c x₀ N) (x 1) ≤
        varObsRegLogDetFn A₀ fTilde c x₀ N
          (cardPipageRound (varObsRegLogDetFn A₀ fTilde c x₀ N) r (x 1)) ∧
      (1 - Real.exp (-1)) * snsOptValue (varObsRegLogDetFn A₀ fTilde c x₀ N) Finset.univ r ≤
        varObsRegLogDetFn A₀ fTilde c x₀ N
          (cardPipageRound (varObsRegLogDetFn A₀ fTilde c x₀ N) r (x 1)) := by
  have h := continuous_greedy_sns_guarantee (isPolymatroidFn_varObsRegLogDetFn hA₀ fTilde c x₀ N)
    hB hx_cont hx0 hv_feas hx_deriv hgreedy
  simpa only [varObsRegLogDetFn_empty, sub_zero] using h

/-- Unregularized subset monotonicity on positive-definite variational Gramians. -/
theorem varObsLogDetFn_le_of_posDef_subset {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) {A B : Finset V} (hAB : A ⊆ B)
    (hApd : (paramVarObsGramian fTilde c x₀ N A).PosDef) :
    Real.log (paramVarObsGramian fTilde c x₀ N A).det ≤
      Real.log (paramVarObsGramian fTilde c x₀ N B).det :=
  Matrix.log_det_sum_le_of_posDef_subset (posSemidef_sensorGramianAtom fTilde c x₀ N) hAB hApd

/-- Unregularized diminishing returns on positive-definite variational Gramians. -/
theorem varObsLogDetFn_marginalReturn_le_of_posDef {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) {A B : Finset V} (hAB : A ⊆ B) {s : V} (hs : s ∉ B)
    (hApd : (paramVarObsGramian fTilde c x₀ N A).PosDef) :
    Real.log (paramVarObsGramian fTilde c x₀ N (insert s B)).det -
        Real.log (paramVarObsGramian fTilde c x₀ N B).det ≤
      Real.log (paramVarObsGramian fTilde c x₀ N (insert s A)).det -
        Real.log (paramVarObsGramian fTilde c x₀ N A).det :=
  Matrix.log_det_sum_marginalReturn_le_of_posDef
    (posSemidef_sensorGramianAtom fTilde c x₀ N) hAB hs hApd

/-- Extended-real log-determinant metric `logDetEReal (V_o(S))` in `EReal`. -/
noncomputable def varObsLogDetERealFn {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (S : Finset V) : EReal :=
  Matrix.logDetEReal (paramVarObsGramian fTilde c x₀ N S)

/-- Definitional formula for `varObsLogDetERealFn`. -/
theorem varObsLogDetERealFn_def {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    varObsLogDetERealFn fTilde c x₀ N =
      fun S ↦ Matrix.logDetEReal (paramVarObsGramian fTilde c x₀ N S) := by rfl

/-- Pointwise evaluation of `varObsLogDetERealFn`. -/
@[simp, grind =]
theorem varObsLogDetERealFn_apply {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) (S : Finset V) :
    varObsLogDetERealFn fTilde c x₀ N S =
      Matrix.logDetEReal (paramVarObsGramian fTilde c x₀ N S) := by rfl

/-- On positive-definite subsets, `varObsLogDetERealFn` equals `(Real.log det : EReal)`. -/
theorem varObsLogDetERealFn_of_posDef {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) {S : Finset V} (hS : (paramVarObsGramian fTilde c x₀ N S).PosDef) :
    varObsLogDetERealFn fTilde c x₀ N S =
      ((Real.log (paramVarObsGramian fTilde c x₀ N S).det : ℝ) : EReal) :=
  Matrix.logDetEReal_of_posDef hS

/-- On rank-deficient subsets, `varObsLogDetERealFn` evaluates to `⊥`. -/
theorem varObsLogDetERealFn_of_not_posDef {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) {S : Finset V} (hS : ¬ (paramVarObsGramian fTilde c x₀ N S).PosDef) :
    varObsLogDetERealFn fTilde c x₀ N S = ⊥ :=
  Matrix.logDetEReal_of_not_posDef hS

/-- Global monotonicity of `varObsLogDetERealFn` in `EReal`. -/
theorem monotone_varObsLogDetERealFn {V : Type*} {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    Monotone (varObsLogDetERealFn fTilde c x₀ N) := by
  simpa only [varObsLogDetERealFn_def, paramVarObsGramian_def] using
    Matrix.monotone_logDetEReal_sum_of_posSemidef (posSemidef_sensorGramianAtom fTilde c x₀ N)

/-- Global submodularity of `varObsLogDetERealFn` in `EReal`. -/
theorem isSubmodular_varObsLogDetERealFn {V : Type*} [DecidableEq V] {nx : ℕ}
    (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)) (c : V → (Fin nx → ℝ)) (x₀ : Fin nx → ℝ)
    (N : ℕ) :
    TauCeti.IsSubmodular (varObsLogDetERealFn fTilde c x₀ N) := by
  simpa only [varObsLogDetERealFn_def, paramVarObsGramian_def] using
    Matrix.isSubmodular_logDetEReal_sum_of_posSemidef (posSemidef_sensorGramianAtom fTilde c x₀ N)

end VariationalMetrics

end Papers.arxiv_2408_03833

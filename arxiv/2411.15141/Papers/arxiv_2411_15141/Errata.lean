module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruba Prakash Biswas, Priti Sharma, Sandip
   Jana, Jens Schwaiger, "Comparability of Metrics and Norms in terms of Basis of Exponential
   Vector Space", arXiv:2411.15141, https://arxiv.org/abs/2411.15141. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2411_15141.Defs
public import Papers.arxiv_2411_15141.EVSProperties
public import Papers.arxiv_2411_15141.MetricComparability
public import Papers.arxiv_2411_15141.MetricNormCarriers
public import Papers.arxiv_2411_15141.MetricNormEVS
public import Papers.arxiv_2411_15141.NormComparability
public import Papers.arxiv_2411_15141.OrderlyBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Source Counterexamples and Non-Vacuity Witnesses

Formalizes counterexamples to two edge-case omissions in Section 4 of `arXiv:2411.15141` when
`X = X₀` (i.e. `nonPrimitiveSet X = ∅`), together with non-vacuity witnesses for the main
repaired and intended-domain theorems under standard Lean axioms.

## Main declarations

- `not_topologicalEVS_no_basis_or_uncountable_all`, `exists_topologicalEVS_unique_basis`:
  refutes the literal unguarded statement of `main.tex:487` ("either has no basis or has
  uncountably many bases") using `ℝ` ordered by equality, whose non-primitive set is empty and
  admits the unique basis `∅`.
- `not_feasibleSet_empty_implies_no_basis_all`, `exists_feasibleSet_empty_with_isEVSBasis`:
  refutes the literal unguarded second sentence of `rm:basefeas` (`main.tex:519`, "`Q(X) = ∅`
  implies `X \ X₀` has no basis") on the same degenerate space.
- `nonvacuity_topologicalEVS_with_basis`, `nonvacuity_metricOrZero_real`,
  `nonvacuity_normOrZero_fin2`, `nonvacuity_normOrZero_seq_nat`: explicit genuine-carrier
  non-vacuity witnesses showing joint satisfiability of the hypotheses of the main theorems.

## Source correspondence

- `main.tex` (lines 487–489, 518–520): Section 4 uncountability
  theorem for bases of a topological evs and Remark `rm:basefeas`.
-/

public section

namespace Papers.arxiv_2411_15141

open Topology
open scoped Cardinal NNReal

attribute [local simp] ExponentialVectorSpace.one_smul ExponentialVectorSpace.smul_eq_zero_iff
attribute [local instance] TopologicalEVS.continuousAdd TopologicalEVS.continuousSMul
section SourceErrataCounterexamples

@[ext]
private structure EqOrderReal where
  val : ℝ

private instance : Zero EqOrderReal where
  zero := ⟨0⟩

private instance : Add EqOrderReal where
  add x y := ⟨x.val + y.val⟩

private instance : SMul ℝ EqOrderReal where
  smul α x := ⟨α * x.val⟩

@[simp] private lemma eqOrderReal_zero_val : (0 : EqOrderReal).val = 0 := rfl
@[simp] private lemma eqOrderReal_add_val (x y : EqOrderReal) :
    (x + y).val = x.val + y.val := rfl
@[simp] private lemma eqOrderReal_smul_val (α : ℝ) (x : EqOrderReal) :
    (α • x).val = α * x.val := rfl

private instance : AddCommMonoid EqOrderReal where
  add_assoc a b c := EqOrderReal.ext (add_assoc a.val b.val c.val)
  zero_add a := EqOrderReal.ext (zero_add a.val)
  add_zero a := EqOrderReal.ext (add_zero a.val)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm a b := EqOrderReal.ext (add_comm a.val b.val)

private instance : PartialOrder EqOrderReal where
  le x y := x.val = y.val
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 _ := EqOrderReal.ext h1

private instance : ExponentialVectorSpace ℝ EqOrderReal where
  add_le_add_right h z := congrArg (· + z.val) h
  smul_le_smul h α := congrArg (α * ·) h
  smul_add α x y := EqOrderReal.ext (mul_add α x.val y.val)
  mul_smul α β x := EqOrderReal.ext (mul_assoc α β x.val)
  add_smul_le α β x := add_mul α β x.val
  one_smul x := EqOrderReal.ext (one_mul x.val)
  smul_eq_zero_iff α x := by
    constructor
    · intro h
      rcases mul_eq_zero.mp (congrArg EqOrderReal.val h) with hα | hx
      · exact Or.inl hα
      · exact Or.inr (EqOrderReal.ext hx)
    · rintro (rfl | rfl) <;> ext <;> simp
  add_neg_one_smul_eq_zero_iff x := by
    rw [mem_primitiveSpace]
    exact ⟨fun _ _ hy => EqOrderReal.ext hy, fun _ => by ext; simp⟩
  exists_primitive_le x := ⟨x, mem_primitiveSpace.mpr fun _ hy => EqOrderReal.ext hy, rfl⟩

private instance : TopologicalSpace EqOrderReal :=
  TopologicalSpace.induced EqOrderReal.val inferInstance

private lemma eqOrderReal_isInducing : IsInducing EqOrderReal.val :=
  ⟨rfl⟩

private instance : TopologicalEVS ℝ EqOrderReal where
  continuousAdd :=
    ⟨eqOrderReal_isInducing.continuous_iff.mpr
      ((eqOrderReal_isInducing.continuous.comp continuous_fst).add
        (eqOrderReal_isInducing.continuous.comp continuous_snd))⟩
  continuousSMul :=
    ⟨eqOrderReal_isInducing.continuous_iff.mpr
      (continuous_fst.mul (eqOrderReal_isInducing.continuous.comp continuous_snd))⟩
  orderClosedTopology :=
    ⟨isClosed_eq (eqOrderReal_isInducing.continuous.comp continuous_fst)
      (eqOrderReal_isInducing.continuous.comp continuous_snd)⟩

private lemma eqOrderReal_primitiveSpace_eq_univ :
    primitiveSpace EqOrderReal = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, mem_primitiveSpace]
  intro y hy
  exact EqOrderReal.ext hy

private lemma eqOrderReal_nonPrimitiveSet_eq_empty :
    nonPrimitiveSet EqOrderReal = ∅ := by
  ext x
  simp [mem_nonPrimitiveSet, eqOrderReal_primitiveSpace_eq_univ]

private lemma eqOrderReal_isEVSBasis_iff {B : Set EqOrderReal} :
    IsEVSBasis ℝ B ↔ B = ∅ := by
  constructor
  · intro hB
    have hsub : B ⊆ nonPrimitiveSet EqOrderReal :=
      (setOrderlyIndependent_iff.mp (isEVSBasis_iff.mp hB).1).1
    rw [eqOrderReal_nonPrimitiveSet_eq_empty, Set.subset_empty_iff] at hsub
    exact hsub
  · rintro rfl
    refine isEVSBasis_iff.mpr
      ⟨setOrderlyIndependent_iff.mpr ⟨Set.empty_subset _, Set.pairwise_empty _⟩,
       isGenerator_iff.mpr ⟨Set.empty_subset _, ?_⟩⟩
    rw [eqOrderReal_nonPrimitiveSet_eq_empty]
    simp

private lemma eqOrderReal_feasibleSet_eq_empty :
    feasibleSet ℝ EqOrderReal = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_feasibleSet]
  intro hx
  have hmem := hx.1
  rw [eqOrderReal_nonPrimitiveSet_eq_empty] at hmem
  exact hmem

/-- A topological evs with `X = X₀` admits the unique basis `∅` (`B = ∅`, cardinality `1`). -/
theorem exists_topologicalEVS_unique_basis :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ExponentialVectorSpace ℝ X)
      (_ : TopologicalEVS ℝ X),
      (∃ B : Set X, IsEVSBasis ℝ B) ∧
      #{B : Set X | IsEVSBasis ℝ B} = 1 ∧
      Set.Countable {B : Set X | IsEVSBasis ℝ B} := by
  have hset : {B : Set EqOrderReal | IsEVSBasis ℝ B} = {∅} := by
    ext B
    rw [Set.mem_ofPred_eq, eqOrderReal_isEVSBasis_iff, Set.mem_singleton_iff]
  refine ⟨EqOrderReal, inferInstance, inferInstance, inferInstance,
    ⟨∅, eqOrderReal_isEVSBasis_iff.mpr rfl⟩, ?_, ?_⟩
  · rw [hset, Cardinal.mk_singleton]
  · rw [hset]
    exact Set.countable_singleton ∅

/-- Disproof of the literal unguarded statement of `main.tex:487` (`arXiv:2411.15141`): without
requiring `X \ X₀ ≠ ∅`, a topological evs can have a unique (hence countable) basis `∅`. -/
theorem not_topologicalEVS_no_basis_or_uncountable_all :
    ¬ ∀ (X : Type) [TopologicalSpace X] [ExponentialVectorSpace ℝ X] [TopologicalEVS ℝ X],
      (¬ ∃ B : Set X, IsEVSBasis ℝ B) ∨ ¬ Set.Countable {B : Set X | IsEVSBasis ℝ B} := by
  intro hall
  rcases exists_topologicalEVS_unique_basis with ⟨X, _, _, _, hex, _, hcnt⟩
  rcases hall X with hno | hunc
  · exact hno hex
  · exact hunc hcnt

/-- Witness that `Q(X) = ∅` does not prevent `X \ X₀ = ∅` from having a basis when `X = X₀`. -/
theorem exists_feasibleSet_empty_with_isEVSBasis :
    ∃ (X : Type) (_ : ExponentialVectorSpace ℝ X),
      feasibleSet ℝ X = ∅ ∧ ∃ B : Set X, IsEVSBasis ℝ B :=
  ⟨EqOrderReal, inferInstance, eqOrderReal_feasibleSet_eq_empty,
    ⟨∅, eqOrderReal_isEVSBasis_iff.mpr rfl⟩⟩

/-- Disproof of the literal unguarded second sentence of Remark `rm:basefeas` (`main.tex:519`):
without `X \ X₀ ≠ ∅`, `Q(X) = ∅` does not imply that `X \ X₀` has no basis. -/
theorem not_feasibleSet_empty_implies_no_basis_all :
    ¬ ∀ (X : Type) [ExponentialVectorSpace ℝ X],
      feasibleSet ℝ X = ∅ → ¬ ∃ B : Set X, IsEVSBasis ℝ B := by
  intro hall
  rcases exists_feasibleSet_empty_with_isEVSBasis with ⟨X, _, hemp, hex⟩
  exact hall X hemp hex

end SourceErrataCounterexamples

section NonVacuityWitnesses

/-- Non-vacuity witness for `topologicalEVS_no_basis_or_uncountable_bases`: `[0, ∞) × ℝ` is a
topological evs over `ℝ` with nonempty non-primitive set and a singleton basis, hence continuum-many
bases. -/
theorem nonvacuity_topologicalEVS_with_basis :
    (nonPrimitiveSet (NNRealProdVec ℝ ℝ)).Nonempty ∧
    (∃ B : Set (NNRealProdVec ℝ ℝ), IsEVSBasis ℝ B) ∧
    Cardinal.continuum ≤ #{B : Set (NNRealProdVec ℝ ℝ) | IsEVSBasis ℝ B} := by
  let b₀ : NNRealProdVec ℝ ℝ := ⟨1, 0⟩
  have hb₀_np : b₀ ∈ nonPrimitiveSet (NNRealProdVec ℝ ℝ) := by
    rw [mem_nonPrimitiveSet, NNRealProdVec.primitiveSpace_eq]
    simp [b₀]
  have hB : IsEVSBasis ℝ ({b₀} : Set (NNRealProdVec ℝ ℝ)) := by
    refine isEVSBasis_iff.mpr
      ⟨setOrderlyIndependent_iff.mpr
        ⟨Set.singleton_subset_iff.mpr hb₀_np, Set.pairwise_singleton _ _⟩,
       IsGenerator.of_forall_exists_testingSet (Set.singleton_subset_iff.mpr hb₀_np) fun x hx => ?_⟩
    rw [mem_nonPrimitiveSet, NNRealProdVec.primitiveSpace_eq] at hx
    have hxfst_pos : (0 : ℝ) < (x.fst : ℝ) := lt_of_le_of_ne x.fst.2 (by
      intro h0
      apply hx
      exact NNReal.eq h0.symm)
    refine ⟨b₀, Set.mem_singleton b₀, mem_testingSet.mpr
      ⟨(x.fst : ℝ), hxfst_pos.ne', ⟨0, x.snd⟩, ?_, ?_⟩⟩
    · rw [NNRealProdVec.primitiveSpace_eq]
      rfl
    · rw [NNRealProdVec.le_iff]
      refine ⟨?_, ?_⟩
      · change ‖(x.fst : ℝ)‖₊ * (1 : ℝ≥0) + 0 ≤ x.fst
        exact NNReal.coe_le_coe.mp (by simp)
      · change (x.fst : ℝ) • (0 : ℝ) + x.snd = x.snd
        simp
  have hcard :=
    (topologicalEVS_no_basis_or_uncountable_bases ℝ (NNRealProdVec ℝ ℝ)
      ⟨b₀, hb₀_np⟩ ⟨{b₀}, hB⟩).1
  exact ⟨⟨b₀, hb₀_np⟩, ⟨{b₀}, hB⟩, hcard⟩

/-- Non-vacuity witness for the metric comparability theory on `MetricOrZero ℝ`. -/
theorem nonvacuity_metricOrZero_real :
    Infinite ℝ ∧
    (nonPrimitiveSet (MetricOrZero ℝ)).Nonempty ∧
    (∃ d : MetricOrZero ℝ, d ≠ 0 ∧ d.pairSpread = 0) ∧
    OrderlyIndependent ℝ (MetricOrZero.discrete ℝ) (MetricOrZero.ofMetricSpace (X := ℝ)) := by
  have hρ_ne : (MetricOrZero.ofMetricSpace (X := ℝ)) ≠ 0 := MetricOrZero.ofMetricSpace_ne_zero
  have hρ_np : MetricOrZero.ofMetricSpace (X := ℝ) ∈ nonPrimitiveSet (MetricOrZero ℝ) := by
    rw [mem_nonPrimitiveSet, metricOrZero_primitiveSpace, Set.mem_singleton_iff]
    exact hρ_ne
  exact ⟨inferInstance, ⟨_, hρ_np⟩, exists_shrinking_metric_of_infinite (X := ℝ),
    orderlyIndependent_discrete_usual_real ℝ⟩

/-- Non-vacuity witness for finite-dimensional norm comparability on `NormOrZero ℝ (Fin 2 → ℝ)`. -/
theorem nonvacuity_normOrZero_fin2 :
    FiniteDimensional ℝ (Fin 2 → ℝ) ∧
    Nontrivial (Fin 2 → ℝ) ∧
    (nonPrimitiveSet (NormOrZero ℝ (Fin 2 → ℝ))).Nonempty ∧
    (∃ B : Set (NormOrZero ℝ (Fin 2 → ℝ)), IsEVSBasis ℝ B) ∧
    evsNonPrimitiveDim ℝ (NormOrZero ℝ (Fin 2 → ℝ)) = 1 := by
  let f₀ : NormOrZero ℝ (Fin 2 → ℝ) := NormOrZero.ofNormedAddCommGroup
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    let v : Fin 2 → ℝ := fun _ => 1
    have hnorm : f₀ v = 0 := by rw [h0, NormOrZero.zero_apply]
    rw [NormOrZero.ofNormedAddCommGroup_apply] at hnorm
    have hv0 : v = 0 := norm_eq_zero.mp hnorm
    exact one_ne_zero (congrFun hv0 0)
  have hf₀_np : f₀ ∈ nonPrimitiveSet (NormOrZero ℝ (Fin 2 → ℝ)) := by
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff]
    exact hf₀_ne
  rcases exists_isEVSBasis_normOrZero_of_finiteDimensional (𝕜 := ℝ) (X := Fin 2 → ℝ) with
    ⟨_, ⟨B, hB⟩, hdim⟩
  exact ⟨inferInstance, inferInstance, ⟨f₀, hf₀_np⟩, ⟨B, hB⟩, hdim⟩

/-- Non-vacuity witness for infinite-dimensional norm comparability on `NormOrZero ℝ (ℕ → ℝ)`. -/
theorem nonvacuity_normOrZero_seq_nat :
    ¬ FiniteDimensional ℝ (ℕ → ℝ) ∧
    Nontrivial (ℕ → ℝ) ∧
    feasibleSet ℝ (NormOrZero ℝ (ℕ → ℝ)) = ∅ ∧
    (¬ ∃ B : Set (NormOrZero ℝ (ℕ → ℝ)), IsEVSBasis ℝ B) ∧
    (∃ 𝒜 : Set (NormOrZero ℝ (ℕ → ℝ)),
      (∀ f ∈ 𝒜, f ≠ 0) ∧
      #𝒜 = 2 ^ Module.rank ℝ (ℕ → ℝ) * 𝔠 ∧
      𝒜.Pairwise TotallyNonEquivalent) := by
  have hinf : ¬ FiniteDimensional ℝ (ℕ → ℝ) := by
    intro hfin
    have hlin : LinearIndependent ℝ (fun n m : ℕ => if m = n then (1 : ℝ) else 0) :=
      linearIndependent_iff'.mpr fun s g hsum i hi => by
        have hev := congrFun hsum i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Pi.zero_apply] at hev
        rw [Finset.sum_ite_eq, ite_eq_left hi] at hev
        exact hev
    have hle : (ℵ₀ : Cardinal) ≤ Module.rank ℝ (ℕ → ℝ) := by
      simpa using hlin.cardinal_le_rank
    exact not_lt_of_ge hle (Module.rank_lt_aleph0 ℝ (ℕ → ℝ))
  exact ⟨hinf, inferInstance,
    feasibleSet_normOrZero_eq_empty_of_not_finiteDimensional hinf,
    not_exists_isEVSBasis_normOrZero_of_not_finiteDimensional hinf,
    exists_pairwise_totallyNonEquivalent_norms ℝ (ℕ → ℝ) hinf⟩

end NonVacuityWitnesses

end Papers.arxiv_2411_15141
end

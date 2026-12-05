module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gukyeong Bang, "The submodularity of the
   covolume function in global function fields", arXiv:2403.19453,
   https://arxiv.org/abs/2403.19453. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldLocal
public import Mathlib.Analysis.Normed.Field.ProperSpace
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import TauCeti.MeasureTheory.Group.LocalFieldScaling

import Mathlib.RingTheory.DedekindDomain.Basic
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.Consequences.StrongApproximation
import TauCeti.FieldTheory.FunctionField.Repartition.IndexOfSpecialty

/-!
# Foundations for Submodularity of Covolume in Global Function Fields

Foundations for global function field lattices, exterior-power max-norms, relative determinants,
and algebraic/Haar covolumes, proved under standard Lean axioms.

## Main declarations

- `IsSubmodularOn`, `IsSubmodularNonnegOn`, `IsSubmodularNNRealOn`, `IsSubmodularSubspace`:
  submodularity predicates on subspace families.
- `residueCard`, `instNontriviallyNormedFieldCompletion`, `instIsUltrametricDistCompletion`,
  `norm_completion_of_ne_zero`, `affineRing`, `isDedekindDomain_affineRing`,
  `affineRing_inf_completionIntegers`, `finrank_quotient_affinePlusIntegers_eq_genus`,
  `exists_finset_decomp_completion`: normalized ultrametric completion, affine ring `R_ν`, and
  genus cokernel.
- `norm_exteriorPower_eq_sup`, `norm_ιMulti_eq_iSup_plucker`, `IsRBasis`, `IsLatticeIn`,
  `IsFullLattice`, `IsRationalSubspace`, `relDet`, `relDet_eq_norm_ιMulti`, `covolume`,
  `latticeCovolume`, `haarVol`, `haarCovolume`, `toReal_haarCovolume_stdLattice`,
  `toReal_haarCovolume_eq`: exterior norms, lattices, relative determinants, and covolumes.

## Source correspondence

Formalizes Section 1 definitions, remarks, and covolume identities of Gukyeong Bang, *The
submodularity of the covolume function in global function fields* (`arXiv:2403.19453`): Def. 1.1,
Def. 1.2, Rem. 1.3, and the cited function-field lemmas `[BPP, Lemmas 14.3–14.4]`.

## Formalization Notes

None.
-/
public section
noncomputable section
open scoped BigOperators ENNReal NNReal Pointwise Topology ValuativeRel WithZero
open MeasureTheory Set TauCeti TauCeti.AlgebraicGeometry
namespace Papers.arxiv_2403_19453
/-! ### 1. Submodularity predicates on vector subspaces -/
section Submodularity
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- `φ : Submodule K V → ℝ` is submodular on `P` if `φ (W₁ ⊔ W₂) + φ (W₁ ⊓ W₂) ≤ φ W₁ + φ W₂`
whenever `W₁, W₂, W₁ ⊔ W₂, W₁ ⊓ W₂ ∈ P`. -/
def IsSubmodularOn (P : Set (Submodule K V)) (φ : Submodule K V → ℝ) : Prop :=
  ∀ ⦃W₁⦄, W₁ ∈ P → ∀ ⦃W₂⦄, W₂ ∈ P → W₁ ⊔ W₂ ∈ P → W₁ ⊓ W₂ ∈ P →
    φ (W₁ ⊔ W₂) + φ (W₁ ⊓ W₂) ≤ φ W₁ + φ W₂
theorem isSubmodularOn_def (P : Set (Submodule K V)) (φ : Submodule K V → ℝ) :
    IsSubmodularOn P φ ↔ ∀ ⦃W₁⦄, W₁ ∈ P → ∀ ⦃W₂⦄, W₂ ∈ P → W₁ ⊔ W₂ ∈ P → W₁ ⊓ W₂ ∈ P →
      φ (W₁ ⊔ W₂) + φ (W₁ ⊓ W₂) ≤ φ W₁ + φ W₂ := Iff.rfl
/-- `φ` is nonnegative and submodular on `P`. -/
def IsSubmodularNonnegOn (P : Set (Submodule K V)) (φ : Submodule K V → ℝ) : Prop :=
  (∀ W ∈ P, 0 ≤ φ W) ∧ IsSubmodularOn P φ
theorem isSubmodularNonnegOn_def (P : Set (Submodule K V)) (φ : Submodule K V → ℝ) :
    IsSubmodularNonnegOn P φ ↔ (∀ W ∈ P, 0 ≤ φ W) ∧ IsSubmodularOn P φ := Iff.rfl
/-- Submodularity for an `ℝ≥0`-valued function on `P`. -/
def IsSubmodularNNRealOn (P : Set (Submodule K V)) (φ : Submodule K V → ℝ≥0) : Prop :=
  ∀ ⦃W₁⦄, W₁ ∈ P → ∀ ⦃W₂⦄, W₂ ∈ P → W₁ ⊔ W₂ ∈ P → W₁ ⊓ W₂ ∈ P →
    φ (W₁ ⊔ W₂) + φ (W₁ ⊓ W₂) ≤ φ W₁ + φ W₂
theorem isSubmodularNNRealOn_iff (P : Set (Submodule K V)) (φ : Submodule K V → ℝ≥0) :
    IsSubmodularNNRealOn P φ ↔ IsSubmodularNonnegOn P (fun W ↦ (φ W : ℝ)) :=
  ⟨fun h ↦ ⟨fun W _ ↦ (φ W).coe_nonneg, fun _ h₁ _ h₂ hs hi ↦ by exact_mod_cast h h₁ h₂ hs hi⟩,
    fun h _ h₁ _ h₂ hs hi ↦ by exact_mod_cast h.2 h₁ h₂ hs hi⟩
/-- Submodularity on all subspaces of `V`. -/
def IsSubmodularSubspace (φ : Submodule K V → ℝ) : Prop := IsSubmodularOn Set.univ φ
theorem isSubmodularSubspace_iff (φ : Submodule K V → ℝ) : IsSubmodularSubspace φ ↔
    ∀ W₁ W₂ : Submodule K V, φ (W₁ ⊔ W₂) + φ (W₁ ⊓ W₂) ≤ φ W₁ + φ W₂ :=
  ⟨fun h W₁ W₂ ↦ h (Set.mem_univ W₁) (Set.mem_univ W₂) (Set.mem_univ _) (Set.mem_univ _),
    fun h _ _ _ _ _ _ ↦ h _ _⟩
end Submodularity
/-! ### 2. Normalized ultrametric norm on `ν.Completion` -/
section CompletionNorm
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
/-- The cardinality of the residue field `ν.ResidueField`. -/
def residueCard (ν : Place k K) : ℕ := Nat.card ν.ResidueField
/-- In a function field `K/k`, the residue field cardinality at `ν` equals `|k|^(deg ν)`. -/
theorem residueCard_eq_pow_degree (hK : IsFunctionField k K) (ν : Place k K) :
    residueCard ν = Nat.card k ^ ν.degree := by
  have _ := ν.finiteDimensional_residueField hK
  rw [residueCard, ν.degree_eq_finrank]; exact Module.natCard_eq_pow_finrank
/-- For finite `k`, the residue field of any place `ν` has at least `2` elements. -/
theorem two_le_residueCard [Finite k] (hK : IsFunctionField k K) (ν : Place k K) :
    2 ≤ residueCard ν := by
  rw [residueCard_eq_pow_degree hK ν]
  exact (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card k)).trans
    (Nat.le_self_pow (Nat.ne_of_gt (ν.one_le_degree_of_isFunctionField hK)) _)
/-- The valuation `Valued.v` on `ν.Completion` is rank-one discrete. -/
scoped instance instIsRankOneDiscreteCompletion (ν : Place k K) :
    (Valued.v : Valuation ν.Completion ℤᵐ⁰).IsRankOneDiscrete := by
  have _ : Nontrivial (Valued.v : Valuation ν.Completion ℤᵐ⁰).valueGroup :=
    Valuation.nontrivial_valueGroup_of_surjective _
      (TauCeti.FunctionField.valuation_surjective_completion ν)
  exact Valuation.IsRankOneDiscrete.mk' _
/-- Normalization base `max |k_ν| 2` for the completion norm (equals `|k_ν|` when `k` is finite). -/
@[expose] def completionNormBase (ν : Place k K) : ℝ≥0 := max (residueCard ν : ℝ≥0) 2
theorem one_lt_completionNormBase (ν : Place k K) : 1 < completionNormBase ν :=
  lt_of_lt_of_le (by norm_num : (1 : ℝ≥0) < 2) (le_max_right _ _)
theorem completionNormBase_ne_zero (ν : Place k K) : completionNormBase ν ≠ 0 :=
  (zero_lt_one.trans (one_lt_completionNormBase ν)).ne'
theorem completionNormBase_eq_residueCard [Finite k] (hK : IsFunctionField k K) (ν : Place k K) :
    completionNormBase ν = (residueCard ν : ℝ≥0) :=
  max_eq_left (by exact_mod_cast two_le_residueCard hK ν)
/-- Rank-one valuation structure on `ν.Completion` normalized by `completionNormBase ν`. -/
scoped instance instRankOneCompletion (ν : Place k K) :
    (Valued.v : Valuation ν.Completion ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne _ (one_lt_completionNormBase ν)
/-- The nontrivially normed field structure on `ν.Completion` with `‖x‖ = q_ν ^ (-ord_ν(x))`. -/
scoped instance instNontriviallyNormedFieldCompletion (ν : Place k K) :
    NontriviallyNormedField ν.Completion := Valued.toNontriviallyNormedField ν.Completion ℤᵐ⁰
/-- The normalized norm on `ν.Completion` satisfies the ultrametric triangle inequality. -/
scoped instance instIsUltrametricDistCompletion (ν : Place k K) :
    IsUltrametricDist ν.Completion := Valued.instIsUltrametricDist _ _
@[simp] theorem norm_completion_zero (ν : Place k K) : ‖(0 : ν.Completion)‖ = 0 := norm_zero
theorem norm_completion_of_ne_zero_base (ν : Place k K) {x : ν.Completion} (hx : x ≠ 0) :
    ‖x‖ = (completionNormBase ν : ℝ) ^ (-ν.completionPlace.ord x) := by
  have hvx : Valued.v x ≠ 0 := (Valued.v : Valuation ν.Completion ℤᵐ⁰).ne_zero_iff.mpr hx
  have hhom : (Valuation.RankOne.hom (Valued.v : Valuation ν.Completion ℤᵐ⁰))
      (Valued.v.restrict x) = (WithZeroMulInt.toNNReal (completionNormBase_ne_zero ν))
        (Valued.v x) := by
    change (WithZeroMulInt.toNNReal (completionNormBase_ne_zero ν))
      ((Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt _) (Valued.v.restrict x)) = _
    rw [Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
      (TauCeti.FunctionField.valuation_surjective_completion ν) x]
  have hdef : ‖x‖ = ((WithZeroMulInt.toNNReal (completionNormBase_ne_zero ν)) (Valued.v x) : ℝ) :=
    by rw [Valued.toNormedField.norm_def, hhom]
  rw [hdef, WithZeroMulInt.toNNReal_neg_apply _ hvx]
  have hord : Valued.v x = WithZero.exp (-ν.completionPlace.ord x) := by
    rw [← ν.completionPlace_valuation]; exact ν.completionPlace.valuation_eq_exp_neg_ord hx
  rw [hord, WithZero.log_exp]; norm_cast
/-- For a finite constant field `k`, `‖x‖ = |k_ν|^(-ord_ν(x))` for every nonzero `x ∈ K_ν`. -/
theorem norm_completion_of_ne_zero [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    {x : ν.Completion} (hx : x ≠ 0) :
    ‖x‖ = (residueCard ν : ℝ) ^ (-ν.completionPlace.ord x) := by
  rw [norm_completion_of_ne_zero_base ν hx, completionNormBase_eq_residueCard hK ν]; norm_cast
/-- For finite `k` and nonzero `x ∈ K`, `‖ι_ν(x)‖ = |k_ν|^(-ord_ν(x))`. -/
theorem norm_completionEmbedding_of_ne_zero [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    {x : K} (hx : x ≠ 0) : ‖ν.completionEmbedding x‖ = (residueCard ν : ℝ) ^ (-ν.ord x) := by
  rw [norm_completion_of_ne_zero hK ν (by simp [hx]), ν.ord_completionEmbedding]
/-- A uniformizer of `K_ν` has norm `|k_ν|⁻¹` when `k` is finite. -/
theorem norm_uniformizer [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    {π : ν.Completion} (hπ : ν.completionPlace.valuation.IsUniformizer π) :
    ‖π‖ = (residueCard ν : ℝ)⁻¹ := by
  rw [Place.isUniformizer_iff_ord_eq_one] at hπ
  have hne : π ≠ 0 := by rintro rfl; simp at hπ
  rw [norm_completion_of_ne_zero hK ν hne, hπ, zpow_neg_one]
theorem mem_completionIntegers_iff_norm_le_one (ν : Place k K) (x : ν.Completion) :
    x ∈ ν.completionPlace.integers ↔ ‖x‖ ≤ 1 := by
  rw [Place.mem_integers_iff, Place.completionPlace_valuation,
    ← Valued.toNormedField.norm_le_one_iff]
theorem norm_lt_one_iff_mem_maximalIdeal (ν : Place k K) (x : ν.completionPlace.integers) :
    ‖(x : ν.Completion)‖ < 1 ↔ x ∈ IsLocalRing.maximalIdeal ν.completionPlace.integers := by
  rw [Valued.toNormedField.norm_lt_one_iff, ← ν.completionPlace_valuation,
    Place.mem_maximalIdeal_iff_valuation_lt_one]
theorem norm_lt_one_iff_ord_pos (ν : Place k K) {x : ν.Completion} (hx : x ≠ 0) :
    ‖x‖ < 1 ↔ 0 < ν.completionPlace.ord x := by
  rw [Valued.toNormedField.norm_lt_one_iff, ← ν.completionPlace_valuation,
    ν.completionPlace.valuation_lt_one_iff_ord_pos hx]
/-- Every nonzero element of `K_ν` has norm equal to an integer power of `|k_ν|`. -/
theorem exists_int_norm_eq_zpow [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    {x : ν.Completion} (hx : x ≠ 0) : ∃ m : ℤ, ‖x‖ = (residueCard ν : ℝ) ^ m :=
  ⟨-ν.completionPlace.ord x, norm_completion_of_ne_zero hK ν hx⟩
theorem one_lt_norm_iff_ord_neg (ν : Place k K) {x : ν.Completion} (hx : x ≠ 0) :
    1 < ‖x‖ ↔ ν.completionPlace.ord x < 0 := by
  rw [Valued.toNormedField.one_lt_norm_iff, ← ν.completionPlace_valuation,
    ν.completionPlace.valuation_eq_exp_neg_ord hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
/-- For a finite constant field `k`, the completion `K_ν` is a proper metric space. -/
theorem properSpace_completion [Finite k] (hK : IsFunctionField k K) (ν : Place k K) :
    ProperSpace ν.Completion := by
  have _ := TauCeti.FunctionField.isNonarchimedeanLocalField_completion hK ν
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace ν.Completion
/-- For a finite constant field `k`, the completion `K_ν` is locally compact. -/
theorem locallyCompactSpace_completion [Finite k] (hK : IsFunctionField k K) (ν : Place k K) :
    LocallyCompactSpace ν.Completion := by have _ := properSpace_completion hK ν; infer_instance
/-- For a finite constant field `k`, `K_ν^n` is a proper metric space. -/
theorem properSpace_pi_completion [Finite k] (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ) :
    ProperSpace (Fin n → ν.Completion) := by have _ := properSpace_completion hK ν; infer_instance
/-- For a finite constant field `k`, `K_ν^n` is locally compact. -/
theorem locallyCompactSpace_pi_completion [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    (n : ℕ) : LocallyCompactSpace (Fin n → ν.Completion) := by
  have _ := properSpace_pi_completion hK ν n; infer_instance
end CompletionNorm
/-! ### 3. Affine coordinate ring `R_ν` and the genus cokernel -/
section AffineRing
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
/-- The affine coordinate ring `R_ν ⊆ K_ν`, the image under `ν.completionEmbedding` of functions
regular outside `ν`. -/
def affineRing (ν : Place k K) : Subalgebra k ν.Completion :=
  (TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))).map ν.completionEmbedding
theorem mem_affineRing_iff (ν : Place k K) {x : ν.Completion} :
    x ∈ affineRing ν ↔ ∃ f ∈ TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K)),
      ν.completionEmbedding f = x := Subalgebra.mem_map
/-- `k`-algebra isomorphism identifying `affineRing ν` with `holomorphyRing ({ν}ᶜ)`. -/
def affineRingEquivHolomorphyRing (ν : Place k K) :
    ↥(affineRing ν) ≃ₐ[k] ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) :=
  (Subalgebra.equivMapOfInjective (TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K)))
    ν.completionEmbedding ν.completionEmbedding.injective).symm
@[simp] theorem completionEmbedding_affineRingEquivHolomorphyRing (ν : Place k K)
    (x : ↥(affineRing ν)) : ν.completionEmbedding (affineRingEquivHolomorphyRing ν x : K) =
      (x : ν.Completion) := congrArg Subtype.val
  ((Subalgebra.equivMapOfInjective (TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K)))
    ν.completionEmbedding ν.completionEmbedding.injective).apply_symm_apply x)
/-- `R_ν` is a Dedekind domain. -/
theorem isDedekindDomain_affineRing (hK : IsFunctionField k K) (ν : Place k K) :
    IsDedekindDomain ↥(affineRing ν) := by
  have _ : IsDedekindDomain ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) :=
    TauCeti.isDedekindDomain_holomorphyRing_compl hK (Set.finite_singleton ν)
  let e := (affineRingEquivHolomorphyRing ν).toRingEquiv
  have _ : IsNoetherianRing ↥(affineRing ν) := isNoetherianRing_of_ringEquiv _ e.symm
  have _ : Ring.DimensionLEOne ↥(affineRing ν) := Ring.DimensionLEOne.of_ringEquiv e
  have _ : IsIntegrallyClosed ↥(affineRing ν) := IsIntegrallyClosed.of_equiv e.symm
  have _ : IsDedekindRing ↥(affineRing ν) := ⟨⟩; exact ⟨⟩
/-- Every element of `K` embeds into `K_ν` as a ratio of two elements of `R_ν`. -/
theorem exists_div_affineRing_eq (hK : IsFunctionField k K) (ν : Place k K) (z : K) :
    ∃ a b : ↥(affineRing ν), b ≠ 0 ∧
      ν.completionEmbedding z = (a : ν.Completion) / (b : ν.Completion) := by
  have _ : IsFractionRing ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) K :=
    TauCeti.isFractionRing_holomorphyRing hK ⟨ν, not_not.mpr rfl⟩
  obtain ⟨a₀, b₀, hb₀, hdiv⟩ := IsFractionRing.div_surjective
    (↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K)))) z
  let e := (affineRingEquivHolomorphyRing ν).symm
  refine ⟨e a₀, e b₀, fun h0 ↦ nonZeroDivisors.ne_zero hb₀ (e.injective (by simpa using h0)), ?_⟩
  change ν.completionEmbedding z = ν.completionEmbedding (a₀ : K) / ν.completionEmbedding (b₀ : K)
  rw [← map_div₀ ν.completionEmbedding]; exact (congrArg ν.completionEmbedding hdiv).symm
/-- Any nonzero function regular outside `ν` has nonpositive order at `ν`. -/
theorem ord_nonpos_of_mem_affineRing (hK : IsFunctionField k K) (ν : Place k K)
    {f : K} (hf : f ∈ TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) (hf0 : f ≠ 0) :
    ν.ord f ≤ 0 := by
  classical
  have hdeg := Divisor.degree_principal hK (Units.mk0 f hf0)
  rw [Divisor.degree_eq_sum_support] at hdeg
  have hnonneg : ∀ P : Place k K, P ≠ ν →
      0 ≤ (Divisor.principal hK (Units.mk0 f hf0)) P * (P.degree : ℤ) := fun P hP ↦ by
    change 0 ≤ (Divisor.principal hK (Units.mk0 f hf0)).coeff P * (P.degree : ℤ)
    rw [Divisor.coeff_principal, Units.val_mk0]
    exact mul_nonneg ((Place.mem_integers_iff_ord_nonneg _).mp
      (TauCeti.mem_holomorphyRing_iff.mp hf P hP)) (Int.natCast_nonneg _)
  by_cases hmem : ν ∈ (Divisor.principal hK (Units.mk0 f hf0)).support
  · rw [← Finset.add_sum_erase _ _ hmem] at hdeg
    have hcoeff : (Divisor.principal hK (Units.mk0 f hf0)) ν = ν.ord f := by
      change (Divisor.principal hK (Units.mk0 f hf0)).coeff ν = ν.ord f
      rw [Divisor.coeff_principal, Units.val_mk0]
    rw [hcoeff] at hdeg
    have hsum : 0 ≤ ∑ P ∈ (Divisor.principal hK (Units.mk0 f hf0)).support.erase ν,
        (Divisor.principal hK (Units.mk0 f hf0)) P * (P.degree : ℤ) :=
      Finset.sum_nonneg fun P hP ↦ hnonneg P (Finset.ne_of_mem_erase hP)
    exact nonpos_of_mul_nonpos_left (by linarith)
      (by exact_mod_cast ν.one_le_degree_of_isFunctionField hK : (0 : ℤ) < (ν.degree : ℤ))
  · rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal, Units.val_mk0, not_not] at hmem
    exact hmem.le

/-- Every nonzero element of `R_ν` has norm at least `1` in `K_ν`. -/
theorem one_le_norm_of_mem_affineRing (hK : IsFunctionField k K) (ν : Place k K)
    {x : ν.Completion} (hx : x ∈ affineRing ν) (hx0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨f, hf, rfl⟩ := (mem_affineRing_iff ν).mp hx
  have hf0 : f ≠ 0 := fun h ↦ hx0 (by simp [h])
  rw [norm_completion_of_ne_zero_base ν hx0, ν.ord_completionEmbedding]
  exact one_le_zpow₀ (mod_cast (one_lt_completionNormBase ν).le)
    (neg_nonneg.mpr (ord_nonpos_of_mem_affineRing hK ν hf hf0))

/-- Every unit of `R_ν` has norm `1` in `K_ν`. -/
theorem norm_unit_affineRing (hK : IsFunctionField k K) (ν : Place k K)
    (u : (↥(affineRing ν))ˣ) : ‖((u : ↥(affineRing ν)) : ν.Completion)‖ = 1 := by
  have h1 : 1 ≤ ‖((u : ↥(affineRing ν)) : ν.Completion)‖ :=
    one_le_norm_of_mem_affineRing hK ν u.1.2 (fun h ↦ u.ne_zero (Subtype.ext h))
  have h2 : 1 ≤ ‖(((u⁻¹ : (↥(affineRing ν))ˣ) : ↥(affineRing ν)) : ν.Completion)‖ :=
    one_le_norm_of_mem_affineRing hK ν (u⁻¹).1.2 (fun h ↦ (u⁻¹).ne_zero (Subtype.ext h))
  have hmul : ((u : ↥(affineRing ν)) : ν.Completion) *
      (((u⁻¹ : (↥(affineRing ν))ˣ) : ↥(affineRing ν)) : ν.Completion) = 1 := by
    exact_mod_cast congrArg Subtype.val u.mul_inv
  have hprod : ‖((u : ↥(affineRing ν)) : ν.Completion)‖ *
      ‖(((u⁻¹ : (↥(affineRing ν))ˣ) : ↥(affineRing ν)) : ν.Completion)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  nlinarith

/-- Over an exact constant field, `R_ν ∩ 𝒪_ν = k`. -/
theorem affineRing_inf_completionIntegers (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) :
    (affineRing ν).toSubring ⊓ ν.completionPlace.integers.toSubring =
      (⊥ : Subalgebra k ν.Completion).toSubring := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · intro x ⟨hxR, hxO⟩; obtain ⟨f, hfR, rfl⟩ := (mem_affineRing_iff ν).mp hxR
    have hfν : f ∈ ν.integers := by
      rw [Place.mem_integers_iff, ← ν.valuation_completionEmbedding, ← ν.completionPlace_valuation]
      exact (Place.mem_integers_iff _).mp ((ValuationSubring.mem_toSubring _ _).mp hxO)
    have hfuniv : f ∈ TauCeti.holomorphyRing (Set.univ : Set (Place k K)) := by
      rw [TauCeti.mem_holomorphyRing_iff]; intro P _; by_cases hP : P = ν
      · exact hP ▸ hfν
      · exact TauCeti.mem_holomorphyRing_iff.mp hfR P hP
    rw [TauCeti.holomorphyRing_univ hK, algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hex]
      at hfuniv
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hfuniv
    rw [Subalgebra.mem_toSubring, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  · intro x hx; obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp (Subalgebra.mem_toSubring.mp hx)
    exact (affineRing ν).algebraMap_mem c
  · intro x hx; obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp (Subalgebra.mem_toSubring.mp hx)
    exact (ValuationSubring.mem_toSubring _ _).mpr (ν.completionPlace.algebraMap_mem_integers c)

/-- `R_ν` is a discrete subring of `K_ν`. -/
theorem discreteTopology_affineRing (hK : IsFunctionField k K) (ν : Place k K) :
    DiscreteTopology ↥(affineRing ν) := by
  rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_induced_iff]
  refine ⟨Metric.ball (0 : ν.Completion) 1, Metric.isOpen_ball, ?_⟩; ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
    Subtype.ext_iff]
  refine ⟨fun hlt ↦ ?_, fun h0 ↦ by simp [h0]⟩
  by_contra hx0; exact (one_le_norm_of_mem_affineRing hK ν hx hx0).not_gt hlt

/-- The valuation ring `𝒪_ν ⊆ K_ν` as a `k`-submodule of `K_ν`. -/
@[expose] def completionIntegersSubmodule (ν : Place k K) : Submodule k ν.Completion :=
  ν.completionPlace.filtration 0

@[simp] theorem mem_completionIntegersSubmodule_iff (ν : Place k K) {x : ν.Completion} :
    x ∈ completionIntegersSubmodule ν ↔ x ∈ ν.completionPlace.integers :=
  ν.completionPlace.mem_filtration_zero_iff

private noncomputable def completionModAffinePlusIntegersEquiv (ν : Place k K) :
    (K ⧸ (Subalgebra.toSubmodule (TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) ⊔
        ν.filtration 0)) ≃ₗ[k]
      (ν.Completion ⧸
        (Subalgebra.toSubmodule (affineRing ν) ⊔ completionIntegersSubmodule ν)) := by
  let S₀ : Submodule k K :=
    Subalgebra.toSubmodule (TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) ⊔ ν.filtration 0
  let S₁ : Submodule k ν.Completion :=
    Subalgebra.toSubmodule (affineRing ν) ⊔ completionIntegersSubmodule ν
  let f : K →ₗ[k] ν.Completion ⧸ S₁ := S₁.mkQ.comp ν.completionEmbedding.toLinearMap
  have hsurj : Function.Surjective f := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S₁ q
    obtain ⟨y, hy⟩ := ν.exists_sub_completionEmbedding_mem_filtration x 0
    refine ⟨y, ?_⟩; change S₁.mkQ (ν.completionEmbedding y) = S₁.mkQ x
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.mem_sup_right ?_
    change ν.completionEmbedding y - x ∈ ν.completionPlace.filtration 0
    rw [← neg_sub]; exact (ν.completionPlace.filtration 0).neg_mem hy
  have hker : LinearMap.ker f = S₀ := by
    ext y; rw [LinearMap.mem_ker]; change S₁.mkQ (ν.completionEmbedding y) = 0 ↔ y ∈ S₀
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup, Submodule.mem_sup]
    refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ?_, fun ⟨r, hr, z, hz, hyz⟩ ↦ ?_⟩
    · obtain ⟨r, hr, rfl⟩ := (mem_affineRing_iff ν).mp ha; refine ⟨r, hr, y - r, ?_, by ring⟩
      rw [Place.mem_filtration_zero_iff, Place.mem_integers_iff,
        ← ν.valuation_completionEmbedding, ← ν.completionPlace_valuation, map_sub,
        show ν.completionEmbedding y - ν.completionEmbedding r = b by rw [← hab]; ring]
      exact (Place.mem_integers_iff _).mp ((mem_completionIntegersSubmodule_iff ν).mp hb)
    · refine ⟨ν.completionEmbedding r, (mem_affineRing_iff ν).mpr ⟨r, hr, rfl⟩,
        ν.completionEmbedding z, ?_, by rw [← map_add, hyz]⟩
      rw [mem_completionIntegersSubmodule_iff, Place.mem_integers_iff,
        Place.completionPlace_valuation, ν.valuation_completionEmbedding]
      exact (Place.mem_integers_iff _).mp (ν.mem_filtration_zero_iff.mp hz)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hsurj)

private noncomputable def fieldModHolomorphyPlusFiltrationHom (ν : Place k K) :
    (K ⧸ (Subalgebra.toSubmodule (TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) ⊔
        ν.filtration 0)) →ₗ[k]
      (↥(TauCeti.repartitionSpace k K) ⧸
        (TauCeti.adeleFiltration (0 : Divisor k K) ⊔
          TauCeti.diagonalRepartitions k K).submoduleOf (TauCeti.repartitionSpace k K)) := by
  let S₀ : Submodule k K :=
    Subalgebra.toSubmodule (TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) ⊔ ν.filtration 0
  let R₀ : Submodule k ↥(TauCeti.repartitionSpace k K) :=
    (TauCeti.adeleFiltration (0 : Divisor k K) ⊔
      TauCeti.diagonalRepartitions k K).submoduleOf (TauCeti.repartitionSpace k K)
  refine S₀.liftQ (R₀.mkQ.comp (TauCeti.singleRepartition ν)) fun y hy ↦ ?_
  rw [LinearMap.mem_ker]; change R₀.mkQ (TauCeti.singleRepartition ν y) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change ((TauCeti.singleRepartition ν y : ↥(TauCeti.repartitionSpace k K)) : Place k K → K) ∈
    TauCeti.adeleFiltration (0 : Divisor k K) ⊔ TauCeti.diagonalRepartitions k K
  rw [TauCeti.mem_adeleFiltration_sup_diagonalRepartitions_iff]
  obtain ⟨r, hr, z, hz, hyz⟩ := Submodule.mem_sup.mp hy
  refine ⟨r, TauCeti.mem_adeleFiltration_zero_iff.mpr fun P ↦ ?_⟩
  by_cases hP : P = ν
  · subst hP; rw [TauCeti.singleRepartition_self, show y - r = z by rw [← hyz]; ring]
    exact P.mem_filtration_zero_iff.mp hz
  · rw [TauCeti.singleRepartition_of_ne hP, zero_sub]
    exact P.integers.neg_mem (x := r) (TauCeti.mem_holomorphyRing_iff.mp hr P hP)

private lemma fieldModHolomorphyPlusFiltrationHom_injective (ν : Place k K) :
    Function.Injective (fieldModHolomorphyPlusFiltrationHom ν) := by
  unfold fieldModHolomorphyPlusFiltrationHom; rw [← LinearMap.ker_eq_bot]
  refine Submodule.ker_liftQ_eq_bot _ _ _ fun y hy ↦ ?_; rw [LinearMap.mem_ker] at hy
  change ((TauCeti.adeleFiltration (0 : Divisor k K) ⊔
      TauCeti.diagonalRepartitions k K).submoduleOf (TauCeti.repartitionSpace k K)).mkQ
    (TauCeti.singleRepartition ν y) = 0 at hy
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  change ((TauCeti.singleRepartition ν y : ↥(TauCeti.repartitionSpace k K)) : Place k K → K) ∈
    TauCeti.adeleFiltration (0 : Divisor k K) ⊔ TauCeti.diagonalRepartitions k K at hy
  obtain ⟨r, hr⟩ := TauCeti.mem_adeleFiltration_sup_diagonalRepartitions_iff.mp hy
  rw [TauCeti.mem_adeleFiltration_zero_iff] at hr
  refine Submodule.mem_sup.mpr ⟨r, TauCeti.mem_holomorphyRing_iff.mpr fun P hP ↦ ?_,
    y - r, ν.mem_filtration_zero_iff.mpr ?_, by ring⟩
  · have hhr := hr P; rw [TauCeti.singleRepartition_of_ne hP, zero_sub] at hhr
    simpa using P.integers.neg_mem (x := -r) hhr
  · simpa only [TauCeti.singleRepartition_self] using hr ν

private lemma fieldModHolomorphyPlusFiltrationHom_surjective (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) :
    Function.Surjective (fieldModHolomorphyPlusFiltrationHom ν) := by
  classical
  intro q
  let R₀ : Submodule k ↥(TauCeti.repartitionSpace k K) :=
    (TauCeti.adeleFiltration (0 : Divisor k K) ⊔
      TauCeti.diagonalRepartitions k K).submoduleOf (TauCeti.repartitionSpace k K)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective R₀ q
  have hfin : {P : Place k K | ¬ P.valuation (a.1 P) ≤ 1}.Finite :=
    TauCeti.mem_repartitionSpace_iff_finite.mp a.2
  let s : Finset (Place k K) := hfin.toFinset.erase ν
  have hsS : (↑s : Set (Place k K)) ⊆ ({ν}ᶜ : Set (Place k K)) := fun P hP ↦
    (Finset.mem_erase.mp (Finset.mem_coe.mp hP)).1
  have hS_ne : ({ν}ᶜ : Set (Place k K)) ≠ Set.univ := fun h ↦
    (h.symm ▸ Set.mem_univ ν : ν ∈ ({ν}ᶜ : Set (Place k K))) rfl
  obtain ⟨x, hx_s, hx_out⟩ := Place.exists_forall_mem_valuation_sub_le_and_forall_mem_integers
    hK hex hS_ne hsS (fun P ↦ a.1 P) (fun _ ↦ 0)
  refine ⟨Submodule.Quotient.mk (a.1 ν - x), ?_⟩
  change R₀.mkQ (TauCeti.singleRepartition ν (a.1 ν - x)) = R₀.mkQ a
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change ((TauCeti.singleRepartition ν (a.1 ν - x) - a : ↥(TauCeti.repartitionSpace k K)) :
      Place k K → K) ∈
    TauCeti.adeleFiltration (0 : Divisor k K) ⊔ TauCeti.diagonalRepartitions k K
  rw [TauCeti.mem_adeleFiltration_sup_diagonalRepartitions_iff]
  refine ⟨-x, TauCeti.mem_adeleFiltration_zero_iff.mpr fun P ↦ ?_⟩
  rw [Submodule.coe_sub, Pi.sub_apply, sub_neg_eq_add]; by_cases hP : P = ν
  · subst hP; rw [TauCeti.singleRepartition_self]; simp
  · rw [TauCeti.singleRepartition_of_ne hP, zero_sub, neg_add_eq_sub, Place.mem_integers_iff]
    by_cases hPs : P ∈ s
    · simpa only [neg_zero, WithZero.exp_zero] using hx_s P hPs
    · have haP : P.valuation (a.1 P) ≤ 1 := by
        by_contra hnot; exact hPs (Finset.mem_erase.mpr ⟨hP, hfin.mem_toFinset.mpr hnot⟩)
      have hxP : P.valuation x ≤ 1 := (Place.mem_integers_iff _).mp (hx_out P hP hPs)
      rw [← neg_sub, Valuation.map_neg, sub_eq_add_neg]
      exact (P.valuation.map_add (a.1 P) (-x)).trans (max_le haP (by simpa using hxP))

/-- `K_ν / (R_ν + 𝒪_ν)` is finite-dimensional over `k`, without requiring `k` to be exact. -/
theorem finiteDimensional_quotient_affinePlusIntegers (hK : IsFunctionField k K) (ν : Place k K) :
    FiniteDimensional k (ν.Completion ⧸
      (Subalgebra.toSubmodule (affineRing ν) ⊔ completionIntegersSubmodule ν)) := by
  have _ := TauCeti.finiteDimensional_quotient_repartitionSpace hK (0 : Divisor k K)
  exact FiniteDimensional.of_injective
    ((fieldModHolomorphyPlusFiltrationHom ν).comp
      (completionModAffinePlusIntegersEquiv ν).symm.toLinearMap)
    ((fieldModHolomorphyPlusFiltrationHom_injective ν).comp
      (completionModAffinePlusIntegersEquiv ν).symm.injective)

/-- Over an exact constant field, `dim_k (K_ν / (R_ν + 𝒪_ν)) = g(K)`. -/
theorem finrank_quotient_affinePlusIntegers_eq_genus (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) : Module.finrank k (ν.Completion ⧸
      (Subalgebra.toSubmodule (affineRing ν) ⊔ completionIntegersSubmodule ν)) =
    TauCeti.genus k K := by
  let e1 := (completionModAffinePlusIntegersEquiv ν).symm
  let e2 := LinearEquiv.ofBijective (fieldModHolomorphyPlusFiltrationHom ν)
    ⟨fieldModHolomorphyPlusFiltrationHom_injective ν,
      fieldModHolomorphyPlusFiltrationHom_surjective hK hex ν⟩
  rw [(e1.trans e2).finrank_eq]; exact TauCeti.finrank_quotient_repartitionSpace_zero hK hex

/-- Over a finite constant field, every `y ∈ K_ν` decomposes as `y = y_h + y_R + y_O` with
`y_h` in a finite set `H`, `y_R ∈ R_ν`, and `y_O ∈ 𝒪_ν`. -/
theorem exists_finset_decomp_completion [Finite k] (hK : IsFunctionField k K) (ν : Place k K) :
    ∃ H : Finset ν.Completion, ∀ y : ν.Completion,
      ∃ y_h ∈ H, ∃ y_R ∈ affineRing ν, ∃ y_O ∈ ν.completionPlace.integers,
        y = y_h + y_R + y_O := by
  classical
  let S : Submodule k ν.Completion :=
    Subalgebra.toSubmodule (affineRing ν) ⊔ completionIntegersSubmodule ν
  have _ : FiniteDimensional k (ν.Completion ⧸ S) :=
    finiteDimensional_quotient_affinePlusIntegers hK ν
  have _ : Finite (ν.Completion ⧸ S) := Module.finite_of_finite k
  let _ : Fintype (ν.Completion ⧸ S) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (Quotient.out : (ν.Completion ⧸ S) → ν.Completion), fun y ↦ ?_⟩
  let q : ν.Completion ⧸ S := Submodule.Quotient.mk y
  have hyq : y - q.out ∈ S := (Submodule.Quotient.eq (p := S)).mp (Quotient.out_eq q).symm
  obtain ⟨y_R, hy_R, y_O, hy_O, hsum⟩ := Submodule.mem_sup.mp hyq
  refine ⟨q.out, Finset.mem_image_of_mem _ (Finset.mem_univ q), y_R, hy_R, y_O,
    (mem_completionIntegersSubmodule_iff ν).mp hy_O, ?_⟩
  rw [show y = q.out + (y - q.out) by ring, ← hsum]; ring

end AffineRing

/-! ### 4. Exterior algebra and exterior power max-norms on `K_ν^n` -/

section ExteriorNorm

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The standard basis of `Fin n → K_ν`. -/
@[expose] def stdBasis (ν : Place k K) (n : ℕ) :
    Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion) := Pi.basisFun ν.Completion (Fin n)
@[simp] theorem stdBasis_apply (ν : Place k K) (n : ℕ) (i : Fin n) :
    stdBasis ν n i = Pi.single i 1 := by ext j; simp [stdBasis, Pi.basisFun_apply]
/-- The induced basis `{e_I}` of `⋀^i (K_ν^n)` indexed by `Set.powersetCard (Fin n) i`. -/
@[expose] def stdExteriorBasis (ν : Place k K) (n i : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) i) ν.Completion
      (⋀[ν.Completion]^i (Fin n → ν.Completion)) := (stdBasis ν n).exteriorPower i
/-- The induced basis `{e_I}` of `ExteriorAlgebra K_ν (K_ν^n)` indexed by `Finset (Fin n)`. -/
@[expose] def stdExteriorAlgBasis (ν : Place k K) (n : ℕ) :
    Module.Basis (Finset (Fin n)) ν.Completion
      (ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) := (stdBasis ν n).ExteriorAlgebra

/-- Max-norm on `ExteriorAlgebra K_ν (K_ν^n)` with respect to the standard exterior basis. -/
scoped instance instNormedAddCommGroupExteriorAlgebra (ν : Place k K) (n : ℕ) :
    NormedAddCommGroup (ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) :=
  NormedAddCommGroup.induced _ _ (stdExteriorAlgBasis ν n).equivFun.toAddMonoidHom
    (stdExteriorAlgBasis ν n).equivFun.injective

/-- Normed space structure on `ExteriorAlgebra K_ν (K_ν^n)` over `K_ν`. -/
scoped instance instNormedSpaceExteriorAlgebra (ν : Place k K) (n : ℕ) :
    NormedSpace ν.Completion (ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) :=
  NormedSpace.induced ν.Completion _ _ (stdExteriorAlgBasis ν n).equivFun

/-- The max-norm on `ExteriorAlgebra K_ν (K_ν^n)` is ultrametric. -/
scoped instance instIsUltrametricDistExteriorAlgebra (ν : Place k K) (n : ℕ) :
    IsUltrametricDist (ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ ?_
  change ‖(stdExteriorAlgBasis ν n).equivFun (x + y)‖ ≤
    max ‖(stdExteriorAlgBasis ν n).equivFun x‖ ‖(stdExteriorAlgBasis ν n).equivFun y‖
  rw [map_add]; exact IsUltrametricDist.isNonarchimedean_norm _ _

/-- Any submodule of an ultrametric normed space is ultrametric. -/
scoped instance instIsUltrametricDistSubmodule {𝕜 E : Type*} [Ring 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsUltrametricDist E] (s : Submodule 𝕜 E) :
    IsUltrametricDist s :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦
    IsUltrametricDist.isNonarchimedean_norm (x : E) (y : E)

/-- The norm on `ExteriorAlgebra K_ν (K_ν^n)` is the supremum of standard exterior coordinates. -/
theorem norm_exteriorAlgebra_eq (ν : Place k K) (n : ℕ)
    (x : ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) :
    ‖x‖ = ⨆ s : Finset (Fin n), ‖(stdExteriorAlgBasis ν n).repr x s‖ := by
  change ‖(stdExteriorAlgBasis ν n).equivFun x‖ = _
  have h : ‖(stdExteriorAlgBasis ν n).equivFun x‖ =
      ⨆ s : Finset (Fin n), ‖((stdExteriorAlgBasis ν n).equivFun x) s‖ :=
    le_antisymm
      (by obtain ⟨⟨s, hs⟩, -⟩ := IsGreatest.pi_norm ((stdExteriorAlgBasis ν n).equivFun x)
          rw [← hs]; exact le_ciSup (Finite.bddAbove_range fun t : Finset (Fin n) ↦
            ‖((stdExteriorAlgBasis ν n).equivFun x) t‖) s)
      (ciSup_le fun s ↦ norm_le_pi_norm ((stdExteriorAlgBasis ν n).equivFun x) s)
  simpa [Module.Basis.equivFun_apply] using h

private lemma repr_stdExteriorAlgBasis_coe_exteriorPower (ν : Place k K) (n i : ℕ)
    (v : ⋀[ν.Completion]^i (Fin n → ν.Completion)) (t : Finset (Fin n)) :
    (stdExteriorAlgBasis ν n).repr (v : ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) t =
      if ht : t.card = i then (stdExteriorBasis ν n i).repr v ⟨t, ht⟩ else 0 := by
  have hv : (v : ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) =
      ∑ s : Set.powersetCard (Fin n) i,
        (stdExteriorBasis ν n i).repr v s • (stdExteriorAlgBasis ν n) s.1 := by
    conv_lhs => rw [← (stdExteriorBasis ν n i).sum_repr v]
    push_cast; refine Finset.sum_congr rfl fun s _ ↦ ?_
    change _ = ((stdExteriorBasis ν n i).repr v s •
      ((stdBasis ν n).ExteriorAlgebra s.1 : ExteriorAlgebra ν.Completion (Fin n → ν.Completion)))
    rw [ExteriorAlgebra.basis_eq_coe_basis (stdBasis ν n) s]; rfl
  rw [hv, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.applyAddHom_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with ht
  · rw [Finset.sum_eq_single (⟨t, ht⟩ : Set.powersetCard (Fin n) i)]
    · simp
    · intro s _ hne; simp [show s.1 ≠ t from fun h ↦ hne (Subtype.ext h)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · exact Finset.sum_eq_zero fun s _ ↦ by simp [show s.1 ≠ t from fun h ↦ ht (h ▸ s.2)]

/-- The induced norm on `⋀^i (K_ν^n)` equals the supremum of standard `i`-exterior coordinates. -/
theorem norm_exteriorPower_eq_sup (ν : Place k K) (n i : ℕ)
    (v : ⋀[ν.Completion]^i (Fin n → ν.Completion)) :
    ‖v‖ = ⨆ s : Set.powersetCard (Fin n) i, ‖(stdExteriorBasis ν n i).repr v s‖ := by
  have hv : ‖v‖ = ‖(v : ExteriorAlgebra ν.Completion (Fin n → ν.Completion))‖ := rfl
  rw [hv, norm_exteriorAlgebra_eq]
  rcases isEmpty_or_nonempty (Set.powersetCard (Fin n) i) with hempty | hne
  · have hzero : ∀ t : Finset (Fin n),
        (stdExteriorAlgBasis ν n).repr
          (v : ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) t = 0 := fun t ↦ by
      rw [repr_stdExteriorAlgBasis_coe_exteriorPower]; split_ifs with ht
      · exact False.elim (hempty.false ⟨t, ht⟩)
      · rfl
    simp [hzero]
  · refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun s ↦ ?_)
    · rw [repr_stdExteriorAlgBasis_coe_exteriorPower]; split_ifs with ht
      · exact le_ciSup (Finite.bddAbove_range fun s : Set.powersetCard (Fin n) i ↦
          ‖(stdExteriorBasis ν n i).repr v s‖) ⟨t, ht⟩
      · simpa only [norm_zero] using Real.iSup_nonneg fun s ↦ norm_nonneg _
    · have h1 : ‖(stdExteriorBasis ν n i).repr v s‖ = ‖(stdExteriorAlgBasis ν n).repr
          (v : ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) s.1‖ := by
        rw [repr_stdExteriorAlgBasis_coe_exteriorPower]; simp
      rw [h1]; exact le_ciSup (Finite.bddAbove_range fun t : Finset (Fin n) ↦
        ‖(stdExteriorAlgBasis ν n).repr
          (v : ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) t‖) s.1

/-- The norm of `w_0 ∧ ⋯ ∧ w_{i-1}` in `⋀^i (K_ν^n)` equals `sup_I ‖plucker w I‖`. -/
theorem norm_ιMulti_eq_iSup_plucker (ν : Place k K) {n i : ℕ}
    (w : Fin i → Fin n → ν.Completion) : ‖exteriorPower.ιMulti ν.Completion i w‖ =
      ⨆ s : Set.powersetCard (Fin n) i, ‖TauCeti.plucker w s‖ := by
  rw [norm_exteriorPower_eq_sup]
  exact iSup_congr fun s ↦ by rw [stdExteriorBasis, stdBasis, TauCeti.plucker_eq_repr_ιMulti]

@[simp] theorem norm_ιMulti_zero (ν : Place k K) {n : ℕ} (w : Fin 0 → Fin n → ν.Completion) :
    ‖exteriorPower.ιMulti ν.Completion 0 w‖ = 1 := by
  rw [norm_ιMulti_eq_iSup_plucker]
  have _ : Nonempty (Set.powersetCard (Fin n) 0) := ⟨⟨∅, Finset.card_empty⟩⟩
  simp

@[simp] theorem norm_ιMulti_one (ν : Place k K) {n : ℕ} (w : Fin 1 → Fin n → ν.Completion) :
    ‖exteriorPower.ιMulti ν.Completion 1 w‖ = ‖w 0‖ := by
  rw [norm_ιMulti_eq_iSup_plucker]; cases n with
  | zero =>
    have hempty : IsEmpty (Set.powersetCard (Fin 0) 1) :=
      ⟨fun s ↦ by have := Finset.card_le_univ s.1; simp at this⟩
    rw [show w 0 = 0 from Subsingleton.elim _ _, norm_zero, Real.iSup_of_isEmpty]
  | succ m =>
    let e := Set.powersetCard.ofSingleton (α := Fin (m + 1))
    have hpi : ‖w 0‖ = ⨆ j : Fin (m + 1), ‖w 0 j‖ := by
      refine le_antisymm ?_ (ciSup_le fun j ↦ norm_le_pi_norm (w 0) j)
      obtain ⟨⟨j, hj⟩, -⟩ := IsGreatest.pi_norm (w 0)
      rw [← hj]; exact le_ciSup (Finite.bddAbove_range fun t : Fin (m + 1) ↦ ‖w 0 t‖) j
    rw [hpi, ← e.iSup_comp]; exact iSup_congr fun j ↦ by simp [e]

@[simp] theorem norm_ιMulti_top (ν : Place k K) {n : ℕ} (w : Fin n → Fin n → ν.Completion) :
    ‖exteriorPower.ιMulti ν.Completion n w‖ = ‖(Matrix.of w).det‖ := by
  rw [norm_ιMulti_eq_iSup_plucker]
  let s₀ : Set.powersetCard (Fin n) n := ⟨Finset.univ, Finset.card_fin n⟩
  have huniq : ∀ s : Set.powersetCard (Fin n) n, s = s₀ := fun s ↦
    Subtype.ext (Finset.eq_univ_of_card s.1 (by simp))
  have hord_emb : Finset.orderEmbOfFin Finset.univ (Finset.card_fin n) = RelEmbedding.refl _ :=
    (Finset.orderEmbOfFin_unique' (Finset.card_fin n) fun i ↦ Finset.mem_univ i).symm
  have hord : ∀ j : Fin n, Set.powersetCard.ofFinEmbEquiv.symm s₀ j = j := fun j ↦ by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact congrFun (congrArg DFunLike.coe hord_emb) j
  have hpl : TauCeti.plucker w s₀ = (Matrix.of w).det := by
    rw [TauCeti.plucker_apply]; congr 1; ext i j; simp [hord j]
  have _ : Nonempty (Set.powersetCard (Fin n) n) := ⟨s₀⟩
  have hconst : ∀ s : Set.powersetCard (Fin n) n, ‖TauCeti.plucker w s‖ = ‖(Matrix.of w).det‖ :=
    fun s ↦ by rw [huniq s, hpl]
  simp_rw [hconst]; exact ciSup_const

/-- Applying a linear change of basis `A` scales the exterior-power norm by `‖det A‖`. -/
theorem norm_ιMulti_smul_matrix (ν : Place k K) {n i : ℕ}
    (A : Matrix (Fin i) (Fin i) ν.Completion) (w : Fin i → Fin n → ν.Completion) :
    ‖exteriorPower.ιMulti ν.Completion i (fun j ↦ ∑ l, A j l • w l)‖ =
      ‖A.det‖ * ‖exteriorPower.ιMulti ν.Completion i w‖ := by
  rw [norm_ιMulti_eq_iSup_plucker, norm_ιMulti_eq_iSup_plucker]
  rcases isEmpty_or_nonempty (Set.powersetCard (Fin n) i) with hempty | hne
  · simp
  · simp_rw [TauCeti.plucker_sum_smul, norm_mul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg A.det) _).symm

end ExteriorNorm

/-! ### 5. Lattices, rational subspaces, relative determinant, and covolume -/

section LatticeAndCovolume

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `w : Fin m → Fin n → K_ν` is an `R_ν`-basis of `Δ` if it is `K_ν`-linearly independent
and spans `Δ` over `R_ν`. -/
def IsRBasis (ν : Place k K) {n m : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (w : Fin m → Fin n → ν.Completion) : Prop :=
  LinearIndependent ν.Completion w ∧ Submodule.span ↥(affineRing ν) (Set.range w) = Δ
theorem isRBasis_iff (ν : Place k K) {n m : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) (w : Fin m → Fin n → ν.Completion) :
    IsRBasis ν Δ w ↔ LinearIndependent ν.Completion w ∧
      Submodule.span ↥(affineRing ν) (Set.range w) = Δ := Iff.rfl

/-- Set-indexed version of `IsRBasis`. -/
def IsRBasisSet (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (β : Set (Fin n → ν.Completion)) : Prop :=
  LinearIndependent ν.Completion ((↑) : β → Fin n → ν.Completion) ∧
    Submodule.span ↥(affineRing ν) β = Δ

theorem isRBasisSet_iff_exists_isRBasis (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) (β : Set (Fin n → ν.Completion)) :
    IsRBasisSet ν Δ β ↔ ∃ m : ℕ, ∃ w : Fin m → Fin n → ν.Completion,
      IsRBasis ν Δ w ∧ Set.range w = β := by
  constructor
  · rintro ⟨hli, hspan⟩
    have _ : Finite β := Cardinal.lt_aleph0_iff_finite.mp
      (hli.cardinal_le_rank.trans_lt (Module.rank_lt_aleph0 ν.Completion _))
    let _ : Fintype β := Fintype.ofFinite β; let e := Fintype.equivFin β
    have hrg : Set.range (fun i ↦ (e.symm i : Fin n → ν.Completion)) = β := by
      ext x; exact ⟨by rintro ⟨i, rfl⟩; exact (e.symm i).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
    exact ⟨Fintype.card β, fun i ↦ (e.symm i : Fin n → ν.Completion),
      ⟨hli.comp e.symm e.symm.injective, hrg.symm ▸ hspan⟩, hrg⟩
  · rintro ⟨m, w, ⟨hli, hspan⟩, rfl⟩; refine ⟨?_, hspan⟩
    let e : Set.range w ≃ Fin m := (Equiv.ofInjective w hli.injective).symm
    have hfun : ((↑) : Set.range w → Fin n → ν.Completion) = w ∘ e := by
      ext ⟨x, hx⟩ j; exact (congrFun (congrArg Subtype.val
        ((Equiv.ofInjective w hli.injective).apply_symm_apply ⟨x, hx⟩)) j).symm
    rw [hfun]; exact hli.comp e e.injective

theorem IsRBasis.linearIndependent_affineRing {ν : Place k K} {n m : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} {w : Fin m → Fin n → ν.Completion}
    (hw : IsRBasis ν Δ w) : LinearIndependent ↥(affineRing ν) w :=
  hw.1.restrict_scalars' ↥(affineRing ν)
theorem IsRBasis.mem_sublattice {ν : Place k K} {n m : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} {w : Fin m → Fin n → ν.Completion}
    (hw : IsRBasis ν Δ w) (i : Fin m) : w i ∈ Δ :=
  hw.2 ▸ Submodule.subset_span (Set.mem_range_self i)
/-- The `R_ν`-basis of `Δ` bundled as a `Module.Basis (Fin m) ↥(affineRing ν) Δ`. -/
noncomputable def IsRBasis.basis {ν : Place k K} {n m : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} {w : Fin m → Fin n → ν.Completion}
    (hw : IsRBasis ν Δ w) : Module.Basis (Fin m) ↥(affineRing ν) Δ :=
  let v : Fin m → Δ := fun i ↦ ⟨w i, hw.mem_sublattice i⟩
  Module.Basis.mk
    (LinearIndependent.of_comp (v := v) Δ.subtype (by exact hw.linearIndependent_affineRing))
    (by rw [← Submodule.map_le_map_iff_of_injective Δ.subtype_injective, Submodule.map_top,
          Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
        change Δ ≤ Submodule.span ↥(affineRing ν) (Set.range w); exact hw.2.ge)
/-- The rank of an `R_ν`-submodule `Δ ⊆ K_ν^n` is `dim_{K_ν} span_{K_ν}(Δ)`. -/
def latticeRank (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : ℕ :=
  Module.finrank ν.Completion (Submodule.span ν.Completion (Δ : Set (Fin n → ν.Completion)))
theorem latticeRank_eq (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : latticeRank ν Δ =
      Module.finrank ν.Completion (Submodule.span ν.Completion
        (Δ : Set (Fin n → ν.Completion))) := by rfl
theorem IsRBasis.span_eq {ν : Place k K} {n m : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} {w : Fin m → Fin n → ν.Completion}
    (hw : IsRBasis ν Δ w) : Submodule.span ν.Completion (Δ : Set (Fin n → ν.Completion)) =
      Submodule.span ν.Completion (Set.range w) := by
  refine le_antisymm ?_ (Submodule.span_mono (fun _ ⟨i, hi⟩ ↦ hi ▸ hw.mem_sublattice i))
  rw [Submodule.span_le]
  exact fun _ hx ↦ Submodule.span_subset_span ↥(affineRing ν) ν.Completion _ (hw.2.symm ▸ hx)
theorem IsRBasis.card_eq_latticeRank {ν : Place k K} {n m : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} {w : Fin m → Fin n → ν.Completion}
    (hw : IsRBasis ν Δ w) : m = latticeRank ν Δ := by
  rw [latticeRank, hw.span_eq, finrank_span_eq_card hw.1, Fintype.card_fin]
/-- Any `R_ν`-module in `K_ν^n` admitting an `R_ν`-basis is discrete in `K_ν^n`. -/
theorem IsRBasis.discreteTopology (hK : IsFunctionField k K) {ν : Place k K} {n m : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} {w : Fin m → Fin n → ν.Completion}
    (hw : IsRBasis ν Δ w) : DiscreteTopology Δ := by
  let φ : (Fin m → ν.Completion) →ₗ[ν.Completion] (Fin n → ν.Completion) :=
    Fintype.linearCombination ν.Completion w
  have hker : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro c₁ c₂ hc
    have hc' : ∑ i, (c₁ i - c₂ i) • w i = 0 := by simpa [φ, Fintype.linearCombination_apply,
      sub_smul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc
    ext i; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hw.1 (c₁ - c₂) hc' i)
  obtain ⟨C, hC_pos, hC⟩ := φ.exists_antilipschitzWith hker
  have hC0 : (0 : ℝ) < (C : ℝ) := hC_pos
  rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_induced_iff]
  refine ⟨Metric.ball (0 : Fin n → ν.Completion) (1 / C), Metric.isOpen_ball, ?_⟩; ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
    Subtype.ext_iff]
  refine ⟨fun hlt ↦ ?_, fun h0 ↦ by simp [h0, hC0]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hw.2.symm ▸ hx)
  have hφ : (∑ i : Fin m, c i • w i) = φ (fun i ↦ (c i : ν.Completion)) := by
    simp only [φ, Fintype.linearCombination_apply]; rfl
  by_contra hne
  have hc0 : (fun i : Fin m ↦ (c i : ν.Completion)) ≠ 0 := fun h ↦
    hne (by rw [hφ, h, map_zero]; rfl)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
  have hnorm_c : 1 ≤ ‖fun i : Fin m ↦ (c i : ν.Completion)‖ :=
    (one_le_norm_of_mem_affineRing hK ν (c i₀).2 hi₀).trans
      (norm_le_pi_norm (fun i : Fin m ↦ (c i : ν.Completion)) i₀)
  have hanti := hC.le_mul_dist (fun i : Fin m ↦ (c i : ν.Completion)) 0
  simp only [map_zero, dist_zero_right, ← hφ] at hanti
  have hlt' : (C : ℝ) * ‖∑ i : Fin m, c i • w i‖ < 1 := by rwa [lt_div_iff₀' hC0] at hlt
  linarith
/-- `Δ` is a lattice in `V ⊆ K_ν^n` if `Δ` is discrete, `Δ ⊆ V`, `Δ` has an `R_ν`-basis, and
`rk(Δ) = dim(V)`. -/
def IsLatticeIn (ν : Place k K) {n : ℕ} (V : Submodule ν.Completion (Fin n → ν.Completion))
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : Prop :=
  DiscreteTopology Δ ∧ (Δ : Set (Fin n → ν.Completion)) ⊆ V ∧
    (∃ m : ℕ, ∃ w : Fin m → Fin n → ν.Completion, IsRBasis ν Δ w) ∧
      latticeRank ν Δ = Module.finrank ν.Completion V
theorem isLatticeIn_iff (ν : Place k K) {n : ℕ} (V : Submodule ν.Completion (Fin n → ν.Completion))
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : IsLatticeIn ν V Δ ↔
      DiscreteTopology Δ ∧ (Δ : Set (Fin n → ν.Completion)) ⊆ V ∧
        (∃ m : ℕ, ∃ w : Fin m → Fin n → ν.Completion, IsRBasis ν Δ w) ∧
          latticeRank ν Δ = Module.finrank ν.Completion V := Iff.rfl
/-- An `R_ν`-submodule of `V` admitting an `R_ν`-basis of size `dim V` is a lattice in `V`. -/
theorem isLatticeIn_of_isRBasis (hK : IsFunctionField k K) {ν : Place k K} {n m : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} {w : Fin m → Fin n → ν.Completion}
    (hw : IsRBasis ν Δ w) (hsub : (Δ : Set (Fin n → ν.Completion)) ⊆ V)
    (hrk : m = Module.finrank ν.Completion V) : IsLatticeIn ν V Δ :=
  ⟨hw.discreteTopology hK, hsub, ⟨m, w, hw⟩, hw.card_eq_latticeRank.symm.trans hrk⟩
theorem IsLatticeIn.span_eq {ν : Place k K} {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsLatticeIn ν V Δ) :
    Submodule.span ν.Completion (Δ : Set (Fin n → ν.Completion)) = V :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr hΔ.2.1) hΔ.2.2.2
/-- A full lattice in `K_ν^n` is a lattice in `⊤`. -/
def IsFullLattice (ν : Place k K) (n : ℕ)
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : Prop := IsLatticeIn ν ⊤ Δ
theorem isFullLattice_iff (ν : Place k K) (n : ℕ)
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    IsFullLattice ν n Δ ↔ IsLatticeIn ν ⊤ Δ := Iff.rfl
/-- The standard lattice `R_ν^n ⊆ K_ν^n`. -/
def stdLattice (ν : Place k K) (n : ℕ) : Submodule ↥(affineRing ν) (Fin n → ν.Completion) :=
  Submodule.span ↥(affineRing ν) (Set.range (stdBasis ν n))
theorem mem_stdLattice_iff (ν : Place k K) (n : ℕ) (x : Fin n → ν.Completion) :
    x ∈ stdLattice ν n ↔ ∀ i : Fin n, x i ∈ affineRing ν := by
  rw [stdLattice, Submodule.mem_span_range_iff_exists_fun]; constructor
  · rintro ⟨c, rfl⟩ i
    have hi : (∑ j : Fin n, c j • stdBasis ν n j) i = (c i : ν.Completion) := by
      simp [stdBasis, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply, Subalgebra.smul_def]
    rw [hi]; exact (c i).2
  · intro hx; refine ⟨fun i ↦ ⟨x i, hx i⟩, ?_⟩; ext i
    simp [stdBasis, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply, Subalgebra.smul_def]
theorem isRBasis_stdBasis (ν : Place k K) (n : ℕ) :
    IsRBasis ν (stdLattice ν n) (stdBasis ν n) := ⟨(stdBasis ν n).linearIndependent, rfl⟩
/-- The standard lattice `R_ν^n` is a full lattice in `K_ν^n`. -/
theorem isFullLattice_std (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ) :
    IsFullLattice ν n (stdLattice ν n) := isLatticeIn_of_isRBasis hK (isRBasis_stdBasis ν n)
  (Set.subset_univ _) (by rw [finrank_top, Module.finrank_fin_fun])
/-- A `K_ν`-subspace `W ⊆ K_ν^n` is `Δ`-rational if `W ∩ Δ` is a lattice in `W`. -/
def IsRationalSubspace (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (W : Submodule ν.Completion (Fin n → ν.Completion)) : Prop :=
  IsLatticeIn ν W (Δ ⊓ W.restrictScalars ↥(affineRing ν))
theorem isRationalSubspace_iff (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (W : Submodule ν.Completion (Fin n → ν.Completion)) :
    IsRationalSubspace ν Δ W ↔ IsLatticeIn ν W (Δ ⊓ W.restrictScalars ↥(affineRing ν)) := Iff.rfl
theorem coe_sublatticeInter (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (W : Submodule ν.Completion (Fin n → ν.Completion)) :
    ((Δ ⊓ W.restrictScalars ↥(affineRing ν) :
        Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : Set (Fin n → ν.Completion)) =
      (Δ : Set (Fin n → ν.Completion)) ∩ (W : Set (Fin n → ν.Completion)) := rfl

/-- The zero subspace `⊥` is `Δ`-rational for every `R_ν`-submodule `Δ`. -/
theorem isRationalSubspace_bot (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : IsRationalSubspace ν Δ ⊥ := by
  have h0 : Δ ⊓ (⊥ : Submodule ν.Completion (Fin n → ν.Completion)).restrictScalars
      ↥(affineRing ν) = ⊥ := by ext x; simp
  rw [IsRationalSubspace, h0]
  exact ⟨inferInstance, by simp, ⟨0, Fin.elim0, linearIndependent_empty_type, by simp⟩,
    by rw [latticeRank]; simp⟩

theorem isRationalSubspace_top_iff (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    IsRationalSubspace ν Δ ⊤ ↔ IsFullLattice ν n Δ := by
  have htop : (⊤ : Submodule ν.Completion (Fin n → ν.Completion)).restrictScalars
      ↥(affineRing ν) = ⊤ := rfl
  simp only [IsRationalSubspace, IsFullLattice, htop, inf_top_eq]

/-- The relative determinant `d_Δ(W) = ‖w_1 ∧ ⋯ ∧ w_i‖` of an `R_ν`-basis of `Δ ∩ W` (`1` when
`Δ ∩ W` has no `R_ν`-basis). -/
def relDet (ν : Place k K) {n : ℕ} (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (W : Submodule ν.Completion (Fin n → ν.Completion)) : ℝ := by
  classical
  exact if h : ∃ (m : ℕ) (w : Fin m → Fin n → ν.Completion),
      IsRBasis ν (Δ ⊓ W.restrictScalars ↥(affineRing ν)) w
    then ‖exteriorPower.ιMulti ν.Completion h.choose h.choose_spec.choose‖ else 1

/-- Well-definedness of `relDet`: `d_Δ(W) = ‖w_0 ∧ ⋯ ∧ w_{m-1}‖` for any `R_ν`-basis `w` of
`Δ ∩ W`. -/
theorem relDet_eq_norm_ιMulti (hK : IsFunctionField k K) (ν : Place k K) {n m : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    {W : Submodule ν.Completion (Fin n → ν.Completion)} {w : Fin m → Fin n → ν.Completion}
    (hw : IsRBasis ν (Δ ⊓ W.restrictScalars ↥(affineRing ν)) w) :
    relDet ν Δ W = ‖exteriorPower.ιMulti ν.Completion m w‖ := by
  classical
  unfold relDet; split_ifs with hex
  · set m' := hex.choose; set w' := hex.choose_spec.choose
    have hw' : IsRBasis ν (Δ ⊓ W.restrictScalars ↥(affineRing ν)) w' := hex.choose_spec.choose_spec
    have hm : m' = m := hw'.card_eq_latticeRank.trans hw.card_eq_latticeRank.symm
    subst hm
    have hcoeff1 : ∀ j : Fin m', ∃ Arow : Fin m' → ↥(affineRing ν),
        w' j = ∑ l : Fin m', Arow l • w l := fun j ↦
      let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hw.2 ▸ hw'.mem_sublattice j)
      ⟨c, hc.symm⟩
    have hcoeff2 : ∀ l : Fin m', ∃ Brow : Fin m' → ↥(affineRing ν),
        w l = ∑ t : Fin m', Brow t • w' t := fun l ↦
      let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hw'.2 ▸ hw.mem_sublattice l)
      ⟨c, hc.symm⟩
    choose A hA using hcoeff1; choose B hB using hcoeff2
    let MA : Matrix (Fin m') (Fin m') ↥(affineRing ν) := Matrix.of A
    let MB : Matrix (Fin m') (Fin m') ↥(affineRing ν) := Matrix.of B
    have hprod : MA * MB = 1 := by
      refine Matrix.ext fun j t ↦ ?_
      have hsum : w' j = ∑ s : Fin m', (∑ l : Fin m', A j l * B l s : ↥(affineRing ν)) • w' s := by
        calc w' j = ∑ l : Fin m', A j l • ∑ s : Fin m', B l s • w' s := by simp_rw [hA j, hB]
          _ = ∑ s : Fin m', (∑ l : Fin m', A j l * B l s) • w' s := by
            simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; simp_rw [Finset.sum_smul]
      have hli : ∑ s : Fin m', ((∑ l : Fin m', A j l * B l s : ↥(affineRing ν)) -
            if j = s then 1 else 0) • w' s = 0 := by
        simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← hsum, sub_self]
      have hzero := linearIndependent_iff'.mp hw'.linearIndependent_affineRing Finset.univ _
        (by simpa using hli) t (Finset.mem_univ t)
      simpa [MA, MB, Matrix.mul_apply, Matrix.one_apply, eq_comm] using sub_eq_zero.mp hzero
    let u : (↥(affineRing ν))ˣ :=
      Units.mkOfMulEqOne MA.det MB.det (by rw [← Matrix.det_mul, hprod, Matrix.det_one])
    let MA_K := MA.map (algebraMap ↥(affineRing ν) ν.Completion)
    have hdetK : MA_K.det = ((u : ↥(affineRing ν)) : ν.Completion) := by
      change (RingHom.mapMatrix (algebraMap ↥(affineRing ν) ν.Completion) MA).det = _
      rw [← RingHom.map_det]; rfl
    change ‖exteriorPower.ιMulti ν.Completion m' w'‖ = _
    rw [show w' = fun j ↦ ∑ l, MA_K j l • w l from funext hA, norm_ιMulti_smul_matrix, hdetK,
      norm_unit_affineRing hK ν u, one_mul]
  · exact absurd ⟨m, w, hw⟩ hex

@[simp] theorem relDet_bot (hK : IsFunctionField k K) (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : relDet ν Δ ⊥ = 1 := by
  have hw : IsRBasis ν (Δ ⊓ (⊥ : Submodule ν.Completion (Fin n → ν.Completion)).restrictScalars
      ↥(affineRing ν)) Fin.elim0 :=
    ⟨linearIndependent_empty_type, by rw [show Δ ⊓ (⊥ : Submodule ν.Completion
      (Fin n → ν.Completion)).restrictScalars ↥(affineRing ν) = ⊥ from by ext; simp]; simp⟩
  rw [relDet_eq_norm_ιMulti hK ν hw, norm_ιMulti_zero]

/-- The relative determinant `relDet ν Δ W` is strictly positive. -/
theorem relDet_pos (ν : Place k K) {n : ℕ} (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (W : Submodule ν.Completion (Fin n → ν.Completion)) : 0 < relDet ν Δ W := by
  classical
  unfold relDet; split_ifs with hex
  · have hw : IsRBasis ν (Δ ⊓ W.restrictScalars ↥(affineRing ν)) hex.choose_spec.choose :=
      hex.choose_spec.choose_spec
    obtain ⟨s, hs⟩ := Function.ne_iff.mp ((TauCeti.plucker_ne_zero_iff _).mpr hw.1)
    rw [norm_ιMulti_eq_iSup_plucker]
    exact lt_of_lt_of_le (norm_pos_iff.mpr hs) (le_ciSup (Finite.bddAbove_range fun
      t : Set.powersetCard (Fin n) hex.choose ↦ ‖TauCeti.plucker hex.choose_spec.choose t‖) s)
  · exact zero_lt_one

theorem relDet_nonneg (ν : Place k K) {n : ℕ} (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (W : Submodule ν.Completion (Fin n → ν.Completion)) : 0 ≤ relDet ν Δ W :=
  (relDet_pos ν Δ W).le

@[simp] theorem relDet_inf_self (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (W : Submodule ν.Completion (Fin n → ν.Completion)) :
    relDet ν (Δ ⊓ W.restrictScalars ↥(affineRing ν)) W = relDet ν Δ W := by
  classical
  have heq : (Δ ⊓ W.restrictScalars ↥(affineRing ν)) ⊓ W.restrictScalars ↥(affineRing ν) =
      Δ ⊓ W.restrictScalars ↥(affineRing ν) := by rw [inf_assoc, inf_idem]
  exact congrArg (fun S ↦ if h : ∃ (m : ℕ) (w : Fin m → Fin n → ν.Completion), IsRBasis ν S w
    then ‖exteriorPower.ιMulti ν.Completion h.choose h.choose_spec.choose‖ else 1) heq

/-- The algebraic covolume `Covol_V(Λ) = q^((g - 1) dim V) d_Λ(V)` for `q = |k|` and
`g = TauCeti.genus k K`. -/
def covolume (ν : Place k K) {n : ℕ} (V : Submodule ν.Completion (Fin n → ν.Completion))
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : ℝ :=
  (Nat.card k : ℝ) ^ (((TauCeti.genus k K : ℤ) - 1) * (Module.finrank ν.Completion V : ℤ)) *
    relDet ν Λ V
theorem covolume_eq (ν : Place k K) {n : ℕ} (V : Submodule ν.Completion (Fin n → ν.Completion))
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : covolume ν V Λ =
      (Nat.card k : ℝ) ^ (((TauCeti.genus k K : ℤ) - 1) * (Module.finrank ν.Completion V : ℤ)) *
        relDet ν Λ V := by rfl
/-- Intrinsic covolume `Covol(Λ) = Covol_{span(Λ)}(Λ)` of a lattice `Λ`. -/
def latticeCovolume (ν : Place k K) {n : ℕ}
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : ℝ :=
  covolume ν (Submodule.span ν.Completion (Λ : Set (Fin n → ν.Completion))) Λ
theorem latticeCovolume_eq (ν : Place k K) {n : ℕ}
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    latticeCovolume ν Λ = covolume ν (Submodule.span ν.Completion (Λ : Set _)) Λ := by rfl
theorem covolume_eq_latticeCovolume {ν : Place k K} {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    (hΛ : IsLatticeIn ν V Λ) : covolume ν V Λ = latticeCovolume ν Λ := by
  rw [latticeCovolume, hΛ.span_eq]

/-- For finite `k`, the algebraic covolume `covolume ν V Λ` is strictly positive. -/
theorem covolume_pos [Finite k] (ν : Place k K) {n : ℕ}
    (V : Submodule ν.Completion (Fin n → ν.Completion))
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : 0 < covolume ν V Λ :=
  mul_pos (zpow_pos (by exact_mod_cast Nat.card_pos (α := k)) _) (relDet_pos ν Λ V)
/-- Full covolume factors as `covolume ν ⊤ (stdLattice ν n) * relDet ν Δ ⊤ = covolume ν ⊤ Δ`. -/
theorem covolume_std_mul_eq (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ)
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    covolume ν ⊤ (stdLattice ν n) * relDet ν Δ ⊤ = covolume ν ⊤ Δ := by
  have hrb : IsRBasis ν (stdLattice ν n ⊓ (⊤ : Submodule ν.Completion
      (Fin n → ν.Completion)).restrictScalars ↥(affineRing ν)) (stdBasis ν n) := by
    rw [show (⊤ : Submodule ν.Completion (Fin n → ν.Completion)).restrictScalars
      ↥(affineRing ν) = ⊤ from rfl, inf_top_eq]; exact isRBasis_stdBasis ν n
  rw [covolume, covolume, relDet_eq_norm_ιMulti hK ν hrb]
  have h1 : ‖exteriorPower.ιMulti ν.Completion n (stdBasis ν n)‖ = 1 := by
    rw [norm_ιMulti_top]
    have hmat : Matrix.of (stdBasis ν n) = 1 := by
      ext i j; simp [stdBasis, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hmat, Matrix.det_one, norm_one]
  rw [h1, mul_one]

private def integerBoxPositiveCompacts [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    (n : ℕ) : TopologicalSpace.PositiveCompacts (Fin n → ν.Completion) :=
  let _ := TauCeti.FunctionField.isNonarchimedeanLocalField_completion hK ν
  ⟨⟨TauCeti.integerBox ν.Completion (Fin n), TauCeti.isCompact_integerBox⟩, by
    rw [(TauCeti.isOpen_integerBox (K := ν.Completion) (ι := Fin n)).interior_eq]
    exact ⟨0, TauCeti.mem_integerBox.mpr fun _ ↦ zero_mem _⟩⟩

/-- The Haar measure on `K_ν^n` normalized so that `vol(𝒪_ν^n) = 1`. -/
def haarVol [Finite k] (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ)
    [MeasurableSpace (Fin n → ν.Completion)] [BorelSpace (Fin n → ν.Completion)] :
    Measure (Fin n → ν.Completion) :=
  MeasureTheory.Measure.addHaarMeasure (integerBoxPositiveCompacts hK ν n)

/-- `haarVol hK ν n` is an additive Haar measure on `K_ν^n`. -/
instance haarVol_isAddHaarMeasure [Finite k] (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ)
    [MeasurableSpace (Fin n → ν.Completion)] [BorelSpace (Fin n → ν.Completion)] :
    (haarVol hK ν n).IsAddHaarMeasure :=
  MeasureTheory.Measure.isAddHaarMeasure_addHaarMeasure _

@[simp] theorem haarVol_integerBox [Finite k] (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ)
    [MeasurableSpace (Fin n → ν.Completion)] [BorelSpace (Fin n → ν.Completion)] :
    haarVol hK ν n (TauCeti.integerBox ν.Completion (Fin n)) = 1 :=
  MeasureTheory.Measure.addHaarMeasure_self

/-- The Haar covolume of an `R_ν`-submodule `Δ ⊆ K_ν^n` with respect to `haarVol`. -/
@[expose] def haarCovolume [Finite k] (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ)
    [MeasurableSpace (Fin n → ν.Completion)] [BorelSpace (Fin n → ν.Completion)]
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : ℝ≥0∞ :=
  MeasureTheory.addCovolume Δ.toAddSubgroup (Fin n → ν.Completion) (haarVol hK ν n)

private def maxIdealBox [Finite k] (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ) :
    Set (Fin n → ν.Completion) :=
  let _ := TauCeti.FunctionField.isNonarchimedeanLocalField_completion hK ν
  Set.univ.pi fun _ : Fin n ↦ ((↑) : 𝒪[ν.Completion] → ν.Completion) ''
    ((IsLocalRing.maximalIdeal 𝒪[ν.Completion] ^ (1 : ℕ) : Ideal 𝒪[ν.Completion]) :
      Set 𝒪[ν.Completion])

private lemma mem_maxIdealBox_iff_forall_mem_filtration [Finite k] (hK : IsFunctionField k K)
    {ν : Place k K} {n : ℕ} (x : Fin n → ν.Completion) :
    x ∈ maxIdealBox hK ν n ↔ ∀ i : Fin n, x i ∈ ν.completionPlace.filtration 1 := by
  let _ := TauCeti.FunctionField.isNonarchimedeanLocalField_completion hK ν
  simp only [maxIdealBox, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_image,
    SetLike.mem_coe, pow_one]
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, hae⟩
    let e := TauCeti.FunctionField.integerEquivCompletionIntegers ν
    have ha'_max : e a ∈ IsLocalRing.maximalIdeal ν.completionPlace.integers := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
      exact (IsLocalRing.mem_maximalIdeal _).mp ha (by simpa [e] using hu.map e.symm.toRingHom)
    have hcoe : ((e a : ν.completionPlace.integers) : ν.Completion) = x i := by
      simpa [e] using hae
    rw [← hcoe]; exact (ν.completionPlace.mem_maximalIdeal_pow_iff_coe_mem_filtration 1 (e a)).mp
      (by simpa only [pow_one] using ha'_max)
  · intro hx
    have hx_lt : ν.completionPlace.valuation (x i) < 1 :=
      (ν.completionPlace.mem_filtration_one_iff).mp hx
    have hx_int : x i ∈ 𝒪[ν.Completion] :=
      (TauCeti.FunctionField.integer_eq_completionIntegers ν).ge
        ((ValuationSubring.mem_toSubring _ _).mpr ((Place.mem_integers_iff _).mpr hx_lt.le))
    let e := TauCeti.FunctionField.integerEquivCompletionIntegers ν
    have hx_lt' : ν.completionPlace.valuation
        ((e ⟨x i, hx_int⟩ : ν.completionPlace.integers) : ν.Completion) < 1 := by
      simpa [e] using hx_lt
    refine ⟨⟨x i, hx_int⟩, ?_, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
    exact (IsLocalRing.mem_maximalIdeal _).mp
      ((Place.mem_maximalIdeal_iff_valuation_lt_one ν.completionPlace).mpr hx_lt')
      (hu.map e.toRingHom)

private lemma isOpen_maxIdealBox [Finite k] (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ) :
    IsOpen (maxIdealBox hK ν n) := by
  have heq : maxIdealBox hK ν n = Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ν.Completion) 1 := by
    ext x; rw [mem_maxIdealBox_iff_forall_mem_filtration]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_ball, dist_zero_right]
    refine forall_congr' fun i ↦ ?_
    rw [ν.completionPlace.mem_filtration_one_iff, ν.completionPlace_valuation,
      ← Valued.toNormedField.norm_lt_one_iff]
  rw [heq]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball

private lemma natCard_quotient_affinePlusMaxIdeal (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) : Nat.card (ν.Completion ⧸
      (Subalgebra.toSubmodule (affineRing ν) ⊔ ν.completionPlace.filtration 1)) =
    Nat.card k ^ (TauCeti.genus k K + ν.degree - 1) := by
  let R : Submodule k ν.Completion := Subalgebra.toSubmodule (affineRing ν)
  let m : Submodule k ν.Completion := ν.completionPlace.filtration 1
  let O : Submodule k ν.Completion := ν.completionPlace.filtration 0
  have hmO : m ≤ O := ν.completionPlace.filtration_antitone (by norm_num)
  let e1 : ((ν.Completion ⧸ (R ⊔ m)) ⧸ (R ⊔ O).map (R ⊔ m).mkQ) ≃ₗ[k] (ν.Completion ⧸ (R ⊔ O)) :=
    Submodule.quotientQuotientEquivQuotient (R ⊔ m) (R ⊔ O) (sup_le_sup_left hmO R)
  have _ : FiniteDimensional k (ν.Completion ⧸ (R ⊔ O)) :=
    finiteDimensional_quotient_affinePlusIntegers hK ν
  let f : O →ₗ[k] (R ⊔ O).map (R ⊔ m).mkQ :=
    { toFun := fun o ↦ ⟨(R ⊔ m).mkQ (o : ν.Completion),
        Submodule.mem_map_of_mem (Submodule.mem_sup_right o.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (R ⊔ m).mkQ _ _)
      map_smul' := fun c x ↦ Subtype.ext ((R ⊔ m).mkQ.map_smul c (x : ν.Completion)) }
  have hfsurj : Function.Surjective f := fun ⟨_, hq⟩ ↦ by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hq
    obtain ⟨r, hr, o, ho, rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨⟨o, ho⟩, Subtype.ext ?_⟩; change (R ⊔ m).mkQ o = (R ⊔ m).mkQ (r + o)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      show o - (r + o) = -r by ring]; exact Submodule.mem_sup_left (R.neg_mem hr)
  let K0 : Submodule k ν.Completion := (⊥ : Subalgebra k ν.Completion).toSubmodule
  have hRO : R ⊓ O = K0 := by
    ext x; simpa [R, O, K0, Place.mem_filtration_zero_iff] using
      SetLike.ext_iff.mp (affineRing_inf_completionIntegers hK hex ν) x
  have hfker : LinearMap.ker f = (K0 ⊔ m).submoduleOf O := by
    ext ⟨o, ho⟩; rw [LinearMap.mem_ker, Subtype.ext_iff]
    change (R ⊔ m).mkQ o = 0 ↔ (⟨o, ho⟩ : O) ∈ (K0 ⊔ m).submoduleOf O
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; change _ ↔ o ∈ K0 ⊔ m
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨r, hr, z, hz, hsum⟩ := Submodule.mem_sup.mp h
      exact Submodule.mem_sup.mpr ⟨r, hRO ▸ ⟨hr, (show r = o - z by rw [← hsum]; ring) ▸
        O.sub_mem ho (hmO hz)⟩, z, hz, hsum⟩
    · obtain ⟨c, hc, z, hz, hsum⟩ := Submodule.mem_sup.mp h
      exact Submodule.mem_sup.mpr ⟨c, (hRO ▸ hc).1, z, hz, hsum⟩
  let e2 : (O ⧸ (K0 ⊔ m).submoduleOf O) ≃ₗ[k] (R ⊔ O).map (R ⊔ m).mkQ :=
    (Submodule.quotEquivOfEq _ _ hfker.symm).trans (LinearMap.quotKerEquivOfSurjective f hfsurj)
  have _ := ν.finiteDimensional_residueField hK
  have _ : FiniteDimensional k ν.completionPlace.ResidueField :=
    ν.residueFieldEquivCompletion.toLinearEquiv.finiteDimensional
  let Krng := LinearMap.range (Algebra.linearMap k ν.completionPlace.ResidueField)
  let res : O →ₗ[k] ν.completionPlace.ResidueField :=
    ν.completionPlace.filtrationResidue (a := 0) (s := (1 : ν.Completion)) ν.completionPlace.ord_one
  have h1O : (1 : ν.Completion) ∈ O :=
    (ν.completionPlace.mem_filtration_zero_iff).mpr ν.completionPlace.integers.one_mem
  have hres1 : res ⟨1, h1O⟩ = 1 := by
    rw [Place.filtrationResidue_apply]; simp only [mul_one]; exact map_one (IsLocalRing.residue _)
  have hc_mem : ∀ c₀ : k, algebraMap k ν.Completion c₀ ∈ O := fun c₀ ↦
    (ν.completionPlace.mem_filtration_zero_iff).mpr (ν.completionPlace.algebraMap_mem_integers c₀)
  have hres_alg : ∀ c₀ : k, res ⟨algebraMap k ν.Completion c₀, hc_mem c₀⟩ =
      algebraMap k ν.completionPlace.ResidueField c₀ := fun c₀ ↦ by
    have hsm : (⟨algebraMap k ν.Completion c₀, hc_mem c₀⟩ : O) = c₀ • ⟨1, h1O⟩ := by
      ext; simp [Algebra.smul_def]
    rw [hsm, map_smul, hres1, Algebra.smul_def, mul_one]
  let g : O →ₗ[k] (ν.completionPlace.ResidueField ⧸ Krng) := Krng.mkQ.comp res
  have hgsurj : Function.Surjective g := (Submodule.mkQ_surjective Krng).comp
    (ν.completionPlace.filtrationResidue_surjective ν.completionPlace.ord_one one_ne_zero)
  have hgker : LinearMap.ker g = (K0 ⊔ m).submoduleOf O := by
    ext ⟨o, ho⟩; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    change (∃ c₀ : k, algebraMap k ν.completionPlace.ResidueField c₀ = res ⟨o, ho⟩) ↔
      (⟨o, ho⟩ : O) ∈ (K0 ⊔ m).submoduleOf O
    change _ ↔ o ∈ K0 ⊔ m; refine ⟨fun ⟨c₀, hc₀⟩ ↦ ?_, fun ho_mem ↦ ?_⟩
    · have h0 : res (⟨o, ho⟩ - ⟨algebraMap k ν.Completion c₀, hc_mem c₀⟩) = 0 := by
        rw [map_sub, hres_alg, hc₀, sub_self]
      have hm_mem : o - algebraMap k ν.Completion c₀ ∈ m := by
        simpa [m] using (ν.completionPlace.filtrationResidue_eq_zero_iff
          ν.completionPlace.ord_one one_ne_zero _).mp h0
      exact Submodule.mem_sup.mpr ⟨algebraMap k ν.Completion c₀,
        Subalgebra.algebraMap_mem (⊥ : Subalgebra k ν.Completion) c₀, _, hm_mem, by ring⟩
    · obtain ⟨c, hcK, z, hz, hcz⟩ := Submodule.mem_sup.mp ho_mem
      obtain ⟨c₀, rfl⟩ := Algebra.mem_bot.mp hcK
      have h0 : res (⟨o, ho⟩ - ⟨algebraMap k ν.Completion c₀, hc_mem c₀⟩) = 0 :=
        (ν.completionPlace.filtrationResidue_eq_zero_iff ν.completionPlace.ord_one one_ne_zero
          _).mpr (by change o - algebraMap k ν.Completion c₀ ∈ m
                     rw [show o - algebraMap k ν.Completion c₀ = z by rw [← hcz]; ring]; exact hz)
      rw [map_sub, hres_alg, sub_eq_zero] at h0; exact ⟨c₀, h0.symm⟩
  let e3 : (O ⧸ (K0 ⊔ m).submoduleOf O) ≃ₗ[k] (ν.completionPlace.ResidueField ⧸ Krng) :=
    (Submodule.quotEquivOfEq _ _ hgker.symm).trans (LinearMap.quotKerEquivOfSurjective g hgsurj)
  have hfin_Krng : Module.finrank k Krng = 1 := by
    simpa using LinearMap.finrank_range_of_inj
      (show Function.Injective (Algebra.linearMap k ν.completionPlace.ResidueField) from
        (algebraMap k ν.completionPlace.ResidueField).injective)
  have hfin_e3 : Module.finrank k (O ⧸ (K0 ⊔ m).submoduleOf O) = ν.degree - 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank Krng
    rw [← e3.finrank_eq, hfin_Krng, ← ν.completionPlace.degree_eq_finrank,
      ν.degree_completionPlace] at hsum; omega
  have _ : FiniteDimensional k ((R ⊔ O).map (R ⊔ m).mkQ) := (e3.symm.trans e2).finiteDimensional
  have _ : FiniteDimensional k ((ν.Completion ⧸ (R ⊔ m)) ⧸ (R ⊔ O).map (R ⊔ m).mkQ) :=
    e1.symm.finiteDimensional
  have _ : FiniteDimensional k (ν.Completion ⧸ (R ⊔ m)) :=
    Module.Finite.of_submodule_quotient ((R ⊔ O).map (R ⊔ m).mkQ)
  have hsum_all := Submodule.finrank_quotient_add_finrank ((R ⊔ O).map (R ⊔ m).mkQ)
  rw [e1.finrank_eq, ← e2.finrank_eq, hfin_e3, show Module.finrank k (ν.Completion ⧸ (R ⊔ O)) =
    TauCeti.genus k K from finrank_quotient_affinePlusIntegers_eq_genus hK hex ν] at hsum_all
  have hdeg_pos : 1 ≤ ν.degree := ν.one_le_degree_of_isFunctionField hK
  have hfin_top : Module.finrank k (ν.Completion ⧸ (R ⊔ m)) = TauCeti.genus k K + ν.degree - 1 := by
    omega
  rw [← hfin_top]; exact Module.natCard_eq_pow_finrank

private def stdFundamentalDomain [Finite k] (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ) :
    Set (Fin n → ν.Completion) := ⋃ q : Fin n → (ν.Completion ⧸
      (Subalgebra.toSubmodule (affineRing ν) ⊔ ν.completionPlace.filtration 1)),
    (fun i ↦ Quotient.out (q i)) +ᵥ maxIdealBox hK ν n

private lemma isOpen_stdFundamentalDomain [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    (n : ℕ) : IsOpen (stdFundamentalDomain hK ν n) :=
  isOpen_iUnion fun _ ↦ (isOpen_maxIdealBox hK ν n).vadd _

private lemma existsUnique_vadd_stdFundamentalDomain [Finite k] (hK : IsFunctionField k K)
    (ν : Place k K) (n : ℕ) (x : Fin n → ν.Completion) :
    ∃! r : (stdLattice ν n).toAddSubgroup, r +ᵥ x ∈ stdFundamentalDomain hK ν n := by
  let S : Submodule k ν.Completion :=
    Subalgebra.toSubmodule (affineRing ν) ⊔ ν.completionPlace.filtration 1
  have hcoord : ∀ i : Fin n, ∃ r_i ∈ affineRing ν, ∃ m_i ∈ ν.completionPlace.filtration 1,
      (Submodule.Quotient.mk (x i) : ν.Completion ⧸ S).out + r_i + m_i = x i := fun i ↦ by
    obtain ⟨r_i, hr_i, m_i, hm_i, hsum⟩ := Submodule.mem_sup.mp
      ((Submodule.Quotient.eq (p := S)).mp (Quotient.out_eq (Submodule.Quotient.mk (x i))).symm)
    exact ⟨r_i, hr_i, m_i, hm_i, by rw [add_assoc, hsum]; exact add_sub_cancel _ _⟩
  choose r hr m hm hsum using hcoord
  let r₀ : (stdLattice ν n).toAddSubgroup := ⟨-r, neg_mem ((mem_stdLattice_iff ν n r).mpr hr)⟩
  refine ⟨r₀, ?_, fun r' hr' ↦ ?_⟩
  · simp only [AddSubgroup.vadd_def, vadd_eq_add, stdFundamentalDomain, Set.mem_iUnion]
    refine ⟨fun i ↦ Submodule.Quotient.mk (x i), m,
      (mem_maxIdealBox_iff_forall_mem_filtration hK m).mpr hm, ?_⟩
    ext i; change (Submodule.Quotient.mk (x i) : ν.Completion ⧸ S).out + m i = -r i + x i
    conv_rhs => rw [← hsum i]
    ring
  · simp only [AddSubgroup.vadd_def, vadd_eq_add, stdFundamentalDomain, Set.mem_iUnion] at hr'
    obtain ⟨q', m', hm', heq⟩ := hr'
    have hq_eq : q' = fun i ↦ Submodule.Quotient.mk (x i) := by
      funext i; have hi1 := hsum i
      have hi2 : (q' i).out + m' i = (r' : Fin n → ν.Completion) i + x i := congrFun heq i
      have hdiff : (q' i).out - (Submodule.Quotient.mk (x i) : ν.Completion ⧸ S).out =
          ((r' : Fin n → ν.Completion) i + r i) + (m i - m' i) := by
        generalize (Submodule.Quotient.mk (x i) : ν.Completion ⧸ S).out = q₀ at hi1 ⊢
        calc (q' i).out - q₀ = ((q' i).out + m' i) - q₀ - m' i := by ring
          _ = ((r' : Fin n → ν.Completion) i + x i) - q₀ - m' i := by rw [hi2]
          _ = ((r' : Fin n → ν.Completion) i + r i) + (m i - m' i) := by rw [← hi1]; ring
      have hS : (q' i).out - (Submodule.Quotient.mk (x i) : ν.Completion ⧸ S).out ∈ S := by
        rw [hdiff]; exact S.add_mem (Submodule.mem_sup_left ((affineRing ν).add_mem
          ((mem_stdLattice_iff ν n _).mp r'.2 i) (hr i))) (Submodule.mem_sup_right
            ((ν.completionPlace.filtration 1).sub_mem (hm i)
              ((mem_maxIdealBox_iff_forall_mem_filtration hK m').mp hm' i)))
      rw [← Quotient.out_eq (q' i),
        ← Quotient.out_eq (Submodule.Quotient.mk (x i) : ν.Completion ⧸ S)]
      exact (Submodule.Quotient.eq (p := S)).mpr hS
    subst hq_eq; ext i; have hi1 := hsum i
    have hi2 : (Submodule.Quotient.mk (x i) : ν.Completion ⧸ S).out + m' i =
        (r' : Fin n → ν.Completion) i + x i := congrFun heq i
    have hi : (r₀ : Fin n → ν.Completion) i - (r' : Fin n → ν.Completion) i = m i - m' i := by
      change -r i - (r' : Fin n → ν.Completion) i = m i - m' i
      generalize (Submodule.Quotient.mk (x i) : ν.Completion ⧸ S).out = q₀ at hi1 hi2
      calc -r i - (r' : Fin n → ν.Completion) i
          = (q₀ + m i - x i) - (q₀ + m' i - x i) := by rw [hi2, ← hi1]; ring
        _ = m i - m' i := by ring
    have hlt : ‖(r₀ : Fin n → ν.Completion) i - (r' : Fin n → ν.Completion) i‖ < 1 := by
      rw [hi, Valued.toNormedField.norm_lt_one_iff, ← ν.completionPlace_valuation]
      exact (ν.completionPlace.mem_filtration_one_iff).mp ((ν.completionPlace.filtration 1).sub_mem
        (hm i) ((mem_maxIdealBox_iff_forall_mem_filtration hK m').mp hm' i))
    have hmem : (r₀ : Fin n → ν.Completion) i - (r' : Fin n → ν.Completion) i ∈ affineRing ν :=
      (affineRing ν).sub_mem ((mem_stdLattice_iff ν n _).mp r₀.2 i)
        ((mem_stdLattice_iff ν n _).mp r'.2 i)
    have hzero : (r₀ : Fin n → ν.Completion) i - (r' : Fin n → ν.Completion) i = 0 := by
      by_contra hne; exact (one_le_norm_of_mem_affineRing hK ν hmem hne).not_gt hlt
    exact (sub_eq_zero.mp hzero).symm

private lemma isAddFundamentalDomain_stdFundamentalDomain [Finite k] (hK : IsFunctionField k K)
    (ν : Place k K) (n : ℕ) [MeasurableSpace (Fin n → ν.Completion)]
    [BorelSpace (Fin n → ν.Completion)] : MeasureTheory.IsAddFundamentalDomain
      (stdLattice ν n).toAddSubgroup (stdFundamentalDomain hK ν n) (haarVol hK ν n) :=
  MeasureTheory.IsAddFundamentalDomain.mk'
    (isOpen_stdFundamentalDomain hK ν n).measurableSet.nullMeasurableSet
    (existsUnique_vadd_stdFundamentalDomain hK ν n)

private lemma haarVol_stdFundamentalDomain [Finite k] (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (n : ℕ)
    [MeasurableSpace (Fin n → ν.Completion)] [BorelSpace (Fin n → ν.Completion)] :
    haarVol hK ν n (stdFundamentalDomain hK ν n) =
      (Nat.card k : ℝ≥0∞) ^ (n * (TauCeti.genus k K + ν.degree - 1)) /
        (Nat.card k : ℝ≥0∞) ^ (n * ν.degree) := by
  let _ := TauCeti.FunctionField.isNonarchimedeanLocalField_completion hK ν
  let S : Submodule k ν.Completion :=
    Subalgebra.toSubmodule (affineRing ν) ⊔ ν.completionPlace.filtration 1
  have hQ_pos : 0 < Nat.card (ν.Completion ⧸ S) := by
    rw [natCard_quotient_affinePlusMaxIdeal hK hex ν]; exact pow_pos Nat.card_pos _
  have _ : Finite (ν.Completion ⧸ S) := Nat.finite_of_card_ne_zero hQ_pos.ne'
  let _ : Fintype (Fin n → (ν.Completion ⧸ S)) := Fintype.ofFinite _
  have hdisj : Pairwise fun q₁ q₂ : Fin n → (ν.Completion ⧸ S) ↦
      Disjoint ((fun i ↦ (q₁ i).out) +ᵥ maxIdealBox hK ν n)
        ((fun i ↦ (q₂ i).out) +ᵥ maxIdealBox hK ν n) := by
    intro q₁ q₂ hne; rw [Set.disjoint_left]; rintro x ⟨m₁, hm₁, h1⟩ ⟨m₂, hm₂, h2⟩
    apply hne; funext i
    have hi : (q₁ i).out - (q₂ i).out = m₂ i - m₁ i := by
      have hi' : (q₁ i).out + m₁ i = (q₂ i).out + m₂ i := congrFun (h1.trans h2.symm) i
      calc (q₁ i).out - (q₂ i).out = ((q₁ i).out + m₁ i) - (q₂ i).out - m₁ i := by ring
        _ = ((q₂ i).out + m₂ i) - (q₂ i).out - m₁ i := by rw [hi']
        _ = m₂ i - m₁ i := by ring
    have hS : (q₁ i).out - (q₂ i).out ∈ S := by
      rw [hi]; exact Submodule.mem_sup_right ((ν.completionPlace.filtration 1).sub_mem
        ((mem_maxIdealBox_iff_forall_mem_filtration hK m₂).mp hm₂ i)
        ((mem_maxIdealBox_iff_forall_mem_filtration hK m₁).mp hm₁ i))
    rw [← Quotient.out_eq (q₁ i), ← Quotient.out_eq (q₂ i)]
    exact (Submodule.Quotient.eq (p := S)).mpr hS
  rw [stdFundamentalDomain, MeasureTheory.measure_iUnion hdisj
    fun _ ↦ ((isOpen_maxIdealBox hK ν n).vadd _).measurableSet]
  have hbox : haarVol hK ν n (maxIdealBox hK ν n) = 1 / (Nat.card 𝓀[ν.Completion] : ℝ≥0∞) ^ n := by
    simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, haarVol_integerBox,
      maxIdealBox] using MeasureTheory.Measure.measure_univ_pi_image_maximalIdeal_pow
        (haarVol hK ν n) (fun _ : Fin n ↦ 1)
  simp_rw [MeasureTheory.measure_vadd, hbox, tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hcard_Q : Fintype.card (Fin n → (ν.Completion ⧸ S)) =
      Nat.card k ^ (n * (TauCeti.genus k K + ν.degree - 1)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin,
      natCard_quotient_affinePlusMaxIdeal hK hex ν, ← pow_mul, mul_comm]
  rw [hcard_Q, TauCeti.FunctionField.natCard_residueField_completion hK ν, Nat.cast_pow,
    Nat.cast_pow, ← pow_mul, mul_comm ν.degree n, mul_one_div]

/-- The Haar covolume of `R_ν^n` in `K_ν^n` is `q ^ ((g - 1) n)`. -/
theorem toReal_haarCovolume_stdLattice [Finite k] (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (n : ℕ)
    [MeasurableSpace (Fin n → ν.Completion)] [BorelSpace (Fin n → ν.Completion)] :
    (haarCovolume hK ν n (stdLattice ν n)).toReal =
      (Nat.card k : ℝ) ^ (((TauCeti.genus k K : ℤ) - 1) * (n : ℤ)) := by
  have _ := properSpace_pi_completion hK ν n
  have _ : DiscreteTopology (stdLattice ν n) := (isRBasis_stdBasis ν n).discreteTopology hK
  have _ : Countable (stdLattice ν n).toAddSubgroup :=
    (TopologicalSpace.separableSpace_iff_countable (α := stdLattice ν n)).mp inferInstance
  unfold haarCovolume
  rw [(isAddFundamentalDomain_stdFundamentalDomain hK ν n).covolume_eq_volume (haarVol hK ν n),
    haarVol_stdFundamentalDomain hK hex ν n, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_natCast]
  have hdeg : 1 ≤ ν.degree := ν.one_le_degree_of_isFunctionField hK
  have hk0 : (Nat.card k : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hk0]; congr 1
  have hcast : ((TauCeti.genus k K + ν.degree - 1 : ℕ) : ℤ) =
      (TauCeti.genus k K : ℤ) + (ν.degree : ℤ) - 1 := by omega
  rw [Nat.cast_mul, Nat.cast_mul, hcast]; ring

/-- For any full lattice `Δ ⊆ K_ν^n`, `Covol_n(Δ) = Covol_n(R_ν^n) * d_Δ(K_ν^n)`. -/
theorem toReal_haarCovolume_eq [Finite k] (hK : IsFunctionField k K) (ν : Place k K) (n : ℕ)
    [MeasurableSpace (Fin n → ν.Completion)] [BorelSpace (Fin n → ν.Completion)]
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ) :
    (haarCovolume hK ν n Δ).toReal =
      (haarCovolume hK ν n (stdLattice ν n)).toReal * relDet ν Δ ⊤ := by
  let _ := TauCeti.FunctionField.isNonarchimedeanLocalField_completion hK ν
  have _ := properSpace_pi_completion hK ν n; have _ : DiscreteTopology Δ := hΔ.1
  have _ : Countable Δ.toAddSubgroup :=
    (TopologicalSpace.separableSpace_iff_countable (α := Δ)).mp inferInstance
  have _ : DiscreteTopology (stdLattice ν n) := (isRBasis_stdBasis ν n).discreteTopology hK
  have _ : Countable (stdLattice ν n).toAddSubgroup :=
    (TopologicalSpace.separableSpace_iff_countable (α := stdLattice ν n)).mp inferInstance
  obtain ⟨m, w₀, hw₀⟩ := hΔ.2.2.1
  have hm : m = n := by rw [hw₀.card_eq_latticeRank, hΔ.2.2.2, finrank_top, Module.finrank_fin_fun]
  subst hm
  let M : Matrix (Fin m) (Fin m) ν.Completion := (Matrix.of w₀).transpose
  have hM_mulVec : ∀ c : Fin m → ν.Completion, M.mulVec c = ∑ j : Fin m, c j • w₀ j := fun c ↦ by
    ext i; simp [M, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, mul_comm]
  have hMdet_ne : M.det ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hc0 (funext fun j ↦ Fintype.linearIndependent_iff.mp hw₀.1 c (by rw [← hM_mulVec, hMc]) j)
  have hM_image : M.mulVec '' (stdLattice ν m : Set (Fin m → ν.Completion)) =
      (Δ : Set (Fin m → ν.Completion)) := by
    ext x; simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨fun ⟨c, hc, hcx⟩ ↦ hcx ▸ by
        rw [hM_mulVec, ← hw₀.2, Submodule.mem_span_range_iff_exists_fun]
        exact ⟨fun j ↦ ⟨c j, (mem_stdLattice_iff ν m c).mp hc j⟩, rfl⟩,
      fun hx ↦ let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hw₀.2.symm ▸ hx)
        ⟨fun j ↦ (c j : ν.Completion), (mem_stdLattice_iff ν m _).mpr fun j ↦ (c j).2,
          hc ▸ hM_mulVec _⟩⟩
  let linM : (Fin m → ν.Completion) →ₗ[ν.Completion] (Fin m → ν.Completion) :=
    { toFun := M.mulVec, map_add' := M.mulVec_add, map_smul' := M.mulVec_smul }
  have hdet_u : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet_ne
  have hbij : Function.Bijective linM :=
    ⟨fun a b hab ↦ by
      have h := congrArg M⁻¹.mulVec hab
      change M⁻¹.mulVec (M.mulVec a) = M⁻¹.mulVec (M.mulVec b) at h
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_u] using h,
     fun y ↦ ⟨M⁻¹.mulVec y, by
      change M.mulVec (M⁻¹.mulVec y) = y
      simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_u]⟩⟩
  let eM : (Fin m → ν.Completion) ≃ₜ (Fin m → ν.Completion) :=
    (LinearEquiv.ofBijective linM hbij).toContinuousLinearEquiv.toHomeomorph
  have hF_fund : MeasureTheory.IsAddFundamentalDomain Δ.toAddSubgroup
      (M.mulVec '' stdFundamentalDomain hK ν m) (haarVol hK ν m) := by
    refine MeasureTheory.IsAddFundamentalDomain.mk'
      (eM.isOpenMap _ (isOpen_stdFundamentalDomain hK ν m)).measurableSet.nullMeasurableSet
      fun x ↦ ?_
    obtain ⟨r₀, hr₀, huniq⟩ := existsUnique_vadd_stdFundamentalDomain hK ν m (eM.symm x)
    refine ⟨⟨M.mulVec r₀, SetLike.mem_coe.mp (hM_image ▸
        Set.mem_image_of_mem _ r₀.2)⟩, ⟨(r₀ : Fin m → ν.Completion) + eM.symm x, hr₀, ?_⟩,
      fun r' hr' ↦ ?_⟩
    · change M.mulVec ((r₀ : Fin m → ν.Completion) + eM.symm x) =
        M.mulVec (r₀ : Fin m → ν.Completion) + x
      rw [Matrix.mulVec_add, show M.mulVec (eM.symm x) = x from eM.apply_symm_apply x]
    · obtain ⟨y, hy, hy_eq⟩ := hr'
      obtain ⟨r₀', hr₀', hr₀'_eq⟩ := hM_image.symm ▸ SetLike.mem_coe.mpr r'.2
      have hy_val : r₀' + eM.symm x = y := eM.injective (by
        change M.mulVec (r₀' + eM.symm x) = M.mulVec y
        rw [Matrix.mulVec_add, hr₀'_eq, show M.mulVec (eM.symm x) = x from eM.apply_symm_apply x]
        exact hy_eq.symm)
      ext i; have : r₀' = (r₀ : Fin m → ν.Completion) := congrArg Subtype.val
        (huniq ⟨r₀', hr₀'⟩ (by simpa [AddSubgroup.vadd_def, vadd_eq_add, hy_val] using hy))
      change (r' : Fin m → ν.Completion) i = M.mulVec (r₀ : Fin m → ν.Completion) i
      rw [← hr₀'_eq, this]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[ν.Completion]
  have hϖ_ne : (ϖ : ν.Completion) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  let e_v : 𝒪[ν.Completion] ≃+* Valued.v.valuationSubring := RingEquiv.subringCongr (by
    ext x; rw [Valuation.mem_integer_iff, ValuationSubring.mem_toSubring,
      Valuation.mem_valuationSubring_iff]
    exact (Valuation.vle_one_iff (ValuativeRel.valuation ν.Completion)).symm.trans
      (Valuation.vle_one_iff (Valued.v : Valuation ν.Completion ℤᵐ⁰)))
  have hϖ_ord : ν.completionPlace.ord (ϖ : ν.Completion) = 1 := by
    have h1 := Valuation.isUniformizer_of_maximalIdeal_eq_span Valued.v (hϖ.map e_v).maximalIdeal_eq
    have hgen := Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (TauCeti.FunctionField.valuation_surjective_completion ν)
    have hcoe : ((e_v ϖ : Valued.v.valuationSubring) : ν.Completion) = (ϖ : ν.Completion) := rfl
    rw [Valuation.IsUniformizer, hcoe, hgen, ← ν.completionPlace_valuation,
      ν.completionPlace.valuation_eq_exp_neg_ord hϖ_ne] at h1
    have := WithZero.exp_inj.mp h1; omega
  have hϖ_norm : ‖(ϖ : ν.Completion)‖ = (Nat.card 𝓀[ν.Completion] : ℝ)⁻¹ := by
    rw [norm_completion_of_ne_zero hK ν hϖ_ne, hϖ_ord, zpow_neg_one, residueCard_eq_pow_degree hK ν,
      TauCeti.FunctionField.natCard_residueField_completion hK ν]
  let k₀ : ℕ := Finset.univ.sup fun p : Fin m × Fin m ↦ (-ν.completionPlace.ord (M p.1 p.2)).toNat
  have hA_mem : ∀ i j : Fin m, (ϖ : ν.Completion) ^ k₀ * M i j ∈ 𝒪[ν.Completion] := fun i j ↦ by
    refine (TauCeti.FunctionField.integer_eq_completionIntegers ν).ge
      ((ValuationSubring.mem_toSubring _ _).mpr ?_)
    rcases eq_or_ne (M i j) 0 with hij0 | hij0
    · simp [hij0]
    · exact (ν.completionPlace.mem_integers_iff_ord_nonneg).mpr (by
        rw [ν.completionPlace.ord_mul (pow_ne_zero k₀ hϖ_ne) hij0, ν.completionPlace.ord_pow,
          hϖ_ord, mul_one]; have hle : (-ν.completionPlace.ord (M i j)).toNat ≤ k₀ :=
          Finset.le_sup (f := fun p : Fin m × Fin m ↦ (-ν.completionPlace.ord (M p.1 p.2)).toNat)
            (Finset.mem_univ (i, j)); omega)
  let A : Matrix (Fin m) (Fin m) 𝒪[ν.Completion] := Matrix.of fun i j ↦ ⟨_, hA_mem i j⟩
  have hA_map : A.map (algebraMap 𝒪[ν.Completion] ν.Completion) = (ϖ : ν.Completion) ^ k₀ • M := rfl
  have hA_det_coe : ((A.det : 𝒪[ν.Completion]) : ν.Completion) =
      ((ϖ : ν.Completion) ^ k₀) ^ m * M.det := by
    change algebraMap 𝒪[ν.Completion] ν.Completion A.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA_map, Matrix.det_smul, Fintype.card_fin]
  have hA_det_ne : A.det ≠ 0 := fun h0 ↦ mul_ne_zero (pow_ne_zero m (pow_ne_zero k₀ hϖ_ne))
    hMdet_ne (by simpa [hA_det_coe] using congrArg ((↑) : 𝒪[ν.Completion] → ν.Completion) h0)
  obtain ⟨m₀, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hA_det_ne hϖ
  let D : Matrix (Fin m) (Fin m) 𝒪[ν.Completion] := Matrix.diagonal fun _ ↦ ϖ ^ k₀
  have hD_det : Associated D.det (ϖ ^ (m * k₀)) := by
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      mul_comm]
  have hD_mat : D.map (algebraMap 𝒪[ν.Completion] ν.Completion) =
      Matrix.diagonal fun _ ↦ (ϖ : ν.Completion) ^ k₀ := by
    ext i j; simp only [D, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [Algebra.algebraMap_ofSubsemiring_apply]
  have hD_map : (D.map (algebraMap 𝒪[ν.Completion] ν.Completion)).mulVec ''
      (M.mulVec '' stdFundamentalDomain hK ν m) = (A.map (algebraMap 𝒪[ν.Completion]
        ν.Completion)).mulVec '' stdFundamentalDomain hK ν m := by
    rw [← Set.image_comp]; congr 1; funext x; ext i
    simp [hD_mat, hA_map, Matrix.mulVec_diagonal, Matrix.smul_mulVec]
  have hvol_D := MeasureTheory.Measure.addHaar_image_mulVec (haarVol hK ν m) hϖ hD_det
    (M.mulVec '' stdFundamentalDomain hK ν m)
  rw [hD_map, MeasureTheory.Measure.addHaar_image_mulVec (haarVol hK ν m) hϖ ⟨u, hu⟩
    (stdFundamentalDomain hK ν m)] at hvol_D
  have hvol_eq : haarVol hK ν m (M.mulVec '' stdFundamentalDomain hK ν m) =
      ((Nat.card 𝓀[ν.Completion] : ℝ≥0∞) ^ (m * k₀) / (Nat.card 𝓀[ν.Completion] : ℝ≥0∞) ^ m₀) *
        haarVol hK ν m (stdFundamentalDomain hK ν m) := by
    have hq_pos : (0 : ℝ≥0∞) < (Nat.card 𝓀[ν.Completion] : ℝ≥0∞) := by
      exact_mod_cast Nat.card_pos (α := 𝓀[ν.Completion])
    have hmul := congrArg ((Nat.card 𝓀[ν.Completion] : ℝ≥0∞) ^ (m * k₀) * ·) hvol_D
    simp only [one_div, ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hq_pos.ne')
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)), one_mul] at hmul
    rw [← hmul, div_eq_mul_inv]
  unfold haarCovolume
  rw [hF_fund.covolume_eq_volume (haarVol hK ν m), (isAddFundamentalDomain_stdFundamentalDomain hK
    ν m).covolume_eq_volume (haarVol hK ν m), hvol_eq, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, mul_comm]; congr 1
  have hw_top : IsRBasis ν (Δ ⊓ (⊤ : Submodule ν.Completion _).restrictScalars
      ↥(affineRing ν)) w₀ := by rw [show (⊤ : Submodule ν.Completion
        (Fin m → ν.Completion)).restrictScalars ↥(affineRing ν) = ⊤ from rfl, inf_top_eq]; exact hw₀
  rw [relDet_eq_norm_ιMulti hK ν hw_top, norm_ιMulti_top, ← Matrix.det_transpose]
  have hu_norm : ‖((u : 𝒪[ν.Completion]) : ν.Completion)‖ = 1 := by
    rw [Valued.toNormedField.norm_eq_one_iff, ← ν.completionPlace_valuation]
    simpa [TauCeti.FunctionField.coe_integerEquivCompletionIntegers] using
      (ν.completionPlace.isUnit_iff_valuation_eq_one).mp ((Units.map
        (TauCeti.FunctionField.integerEquivCompletionIntegers ν).toRingHom.toMonoidHom u).isUnit)
  have hdet_norm : ‖(ϖ : ν.Completion)‖ ^ (m * k₀) * ‖M.det‖ = ‖(ϖ : ν.Completion)‖ ^ m₀ := by
    have h2 : ((A.det : 𝒪[ν.Completion]) : ν.Completion) *
        ((u : 𝒪[ν.Completion]) : ν.Completion) = (ϖ : ν.Completion) ^ m₀ := by
      simpa using congrArg ((↑) : 𝒪[ν.Completion] → ν.Completion) hu
    rw [hA_det_coe, ← pow_mul, mul_comm k₀ m] at h2
    simpa [norm_mul, norm_pow, hu_norm] using congrArg norm h2
  rw [hϖ_norm, inv_pow, inv_pow] at hdet_norm
  have hqR0 : (Nat.card 𝓀[ν.Completion] : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  symm; field_simp [hqR0] at hdet_norm ⊢; linarith

end LatticeAndCovolume

end Papers.arxiv_2403_19453

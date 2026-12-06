module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Qu, Lingchen Kong, Linglong Kong,
   Bei Jiang, "Fast Online $L_0$ Elastic Net Subspace Clustering via A Novel Dictionary Update
   Strategy", arXiv:2412.07335, https://arxiv.org/abs/2412.07335, DOI:
   https://doi.org/10.1016/j.patcog.2025.112829. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SimplexMixture.Zangwill
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.DFinsupp
import TauCeti.LinearAlgebra.Dimension.DirectSum
import Mathlib.Tactic

/-!
# Support Points and Convex-Concave Procedure Convergence

This module formalizes the support-point dictionary update theory from Section 3.3 of
Qu, Kong, Kong, and Jiang (`arXiv:2412.07335`):

- **Energy-distance support-point objective**: `energyDistObj` and `energyDistObj_continuous`.
- **Subspace sample-complexity bounds**: `linear_span_indepSubspaces_card_ge`,
  `affine_span_indepSubspaces_card_ge`, `affine_span_disjoint_affineSubspaces_card_ge`, and
  `erratum7_linear_subspaces_three_points_counterexample`.
- **Quadratic norm majorizer**: `majorizerQuad`, `norm_le_majorizerQuad`, `majorizerQuad_self`,
  `majorizerQuad_eq_iff`, and `erratum8_majorizerQuad_zero_counterexample`.
- **CCP quadratic surrogate and closed-form update**: `ccpSurrogateQuad`, `ccpSupportUpdate`,
  `ccpSupportIter`, `IsNonCoincident`, `energyDistObj_le_ccpSurrogateQuad`,
  `energyDistObj_ccpSupportUpdate_lt`, `continuousOn_ccpSupportUpdate`, and
  `erratum9_coincidence_zero_div_counterexample`.
- **Zangwill fixed-point convergence and saddle counterexample**:
  `ccpSupportIter_clusterPt_fixedPoint` via
  `Optimization.SimplexMixture.zangwill_clusterPt_of_continuousOn` and
  `erratum10_saddle_point_counterexample`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_07335

open scoped BigOperators InnerProductSpace Matrix
open Filter Topology AffineSubspace

/-! ### Energy-Distance Support-Point Objective -/

/-- The energy-distance objective minimized by `m` support points `D` for a dataset `Z` of `n`
points in `ℝ^p`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def energyDistObj {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D : Fin m → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (2 / ((m : ℝ) * (n : ℝ))) * ∑ i, ∑ l, ‖Z l - D i‖ -
    (1 / ((m : ℝ) ^ 2)) * ∑ i, ∑ j, ‖D i - D j‖

theorem energyDistObj_def {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p)) :
    energyDistObj (m := m) Z = fun D ↦ (2 / ((m : ℝ) * (n : ℝ))) * ∑ i, ∑ l, ‖Z l - D i‖ -
      (1 / ((m : ℝ) ^ 2)) * ∑ i, ∑ j, ‖D i - D j‖ := rfl

@[simp] theorem energyDistObj_apply {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D : Fin m → EuclideanSpace ℝ (Fin p)) :
    energyDistObj Z D = (2 / ((m : ℝ) * (n : ℝ))) * ∑ i, ∑ l, ‖Z l - D i‖ -
      (1 / ((m : ℝ) ^ 2)) * ∑ i, ∑ j, ‖D i - D j‖ := rfl

/-- The energy-distance objective `energyDistObj Z` is continuous in the support points `D`. -/
theorem energyDistObj_continuous {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p)) :
    Continuous (energyDistObj (m := m) Z) := by
  unfold energyDistObj
  fun_prop

/-! ### Subspace Sample-Complexity Lower Bounds -/

private lemma finrank_le_of_le_of_finite {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s t : Submodule ℝ V} (hst : s ≤ t) [Module.Finite ℝ t] :
    Module.finrank ℝ s ≤ Module.finrank ℝ t := by
  rw [← (Submodule.comapSubtypeEquivOfLe hst).finrank_eq]
  exact Submodule.finrank_le (s.comap t.subtype)

private lemma finrank_iSup_eq_sum_of_iSupIndep {ι : Type*} [Fintype ι]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : ι → Submodule ℝ V} [∀ i, Module.Finite ℝ (S i)] (hS : iSupIndep S) :
    Module.finrank ℝ ↥(⨆ i, S i) = ∑ i, Module.finrank ℝ (S i) :=
  TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hS

private lemma finrank_span_singleton_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x : V} (hx : x ≠ 0) : Module.finrank ℝ (Submodule.span ℝ {x}) = 1 := by
  rw [← (LinearEquiv.toSpanNonzeroSingleton ℝ V x hx).finrank_eq, Module.finrank_self]

/-- For independent linear subspaces `S : ι → Submodule ℝ V`, any finite set `P` whose linear
span contains `⨆ i, S i` has cardinality at least `∑ i, Module.finrank ℝ (S i)`. -/
theorem linear_span_indepSubspaces_card_ge {ι : Type*} [Fintype ι]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : ι → Submodule ℝ V} (hS : iSupIndep S)
    {P : Finset V} (hspan : (⨆ i, S i) ≤ Submodule.span ℝ (P : Set V)) :
    ∑ i, Module.finrank ℝ (S i) ≤ P.card := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (P : Set V)) :=
    FiniteDimensional.span_of_finite ℝ P.finite_toSet
  have : ∀ i, Module.Finite ℝ (S i) := fun i ↦
    Submodule.finiteDimensional_of_le ((le_iSup S i).trans hspan)
  have hle1 := finrank_le_of_le_of_finite hspan
  rw [finrank_iSup_eq_sum_of_iSupIndep hS] at hle1
  exact hle1.trans (finrank_span_finset_le_card P)

/-- For `1 ≤ c` and independent linear subspaces `S : Fin c → Submodule ℝ V`, any finite set `P`
contained in `⋃ i, (S i : Set V)` whose affine span contains `⋃ i, (S i : Set V)` has
cardinality at least `1 + ∑ i, Module.finrank ℝ (S i)`. -/
theorem affine_span_indepSubspaces_card_ge {c : ℕ} (hc : 1 ≤ c)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Fin c → Submodule ℝ V} (hS : iSupIndep S)
    {P : Finset V} (_hP_sub : (P : Set V) ⊆ ⋃ i, (S i : Set V))
    (hspan : ⋃ i, (S i : Set V) ⊆ affineSpan ℝ (P : Set V)) :
    1 + ∑ i, Module.finrank ℝ (S i) ≤ P.card := by
  let i₀ : Fin c := ⟨0, hc⟩
  have h0_mem : (0 : V) ∈ affineSpan ℝ (P : Set V) :=
    hspan (Set.mem_iUnion.mpr ⟨i₀, (S i₀).zero_mem⟩)
  have hP_ne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [Finset.coe_empty, span_empty, ← mem_coe, bot_coe] at h0_mem
    exact h0_mem
  have hsub_dir : (⨆ i, S i) ≤ vectorSpan ℝ (P : Set V) := by
    refine iSup_le fun i x hx ↦ ?_
    rw [← direction_affineSpan ℝ (P : Set V), ← sub_zero x, ← vsub_eq_sub]
    exact vsub_mem_direction (hspan (Set.mem_iUnion.mpr ⟨i, hx⟩)) h0_mem
  have : Nonempty P := Finset.nonempty_coe_sort.mpr hP_ne
  have : FiniteDimensional ℝ (vectorSpan ℝ (P : Set V)) :=
    finiteDimensional_vectorSpan_of_finite ℝ P.finite_toSet
  have : ∀ i, Module.Finite ℝ (S i) := fun i ↦
    Submodule.finiteDimensional_of_le ((le_iSup S i).trans hsub_dir)
  have hle1 := finrank_le_of_le_of_finite hsub_dir
  have hle2 : Module.finrank ℝ (vectorSpan ℝ (P : Set V)) + 1 ≤ P.card := by
    have h := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : P → V)
    have heq : Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : P → V))) =
        Module.finrank ℝ (vectorSpan ℝ (P : Set V)) :=
      (LinearEquiv.ofEq _ _ (by rw [Subtype.range_val])).finrank_eq
    simpa [heq] using h
  rw [finrank_iSup_eq_sum_of_iSupIndep hS] at hle1
  omega

/-- For `c` affinely independent nonempty affine subspaces `A : Fin c → AffineSubspace ℝ V`
(whose basepoints `p` are affinely independent with `vectorSpan ℝ (Set.range p)` disjoint from
`⨆ i, (A i).direction`, which implies the `A i` are pairwise disjoint), any finite set `P` whose
affine span contains `⋃ i, (A i : Set V)` has cardinality at least
`∑ i, (Module.finrank ℝ (A i).direction + 1)`. -/
theorem affine_span_disjoint_affineSubspaces_card_ge {c : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Fin c → AffineSubspace ℝ V}
    {p : Fin c → V} (hp_mem : ∀ i, p i ∈ A i)
    (hp_indep : AffineIndependent ℝ p)
    (hdir_indep : iSupIndep (fun i ↦ (A i).direction))
    (hdisj : Disjoint (vectorSpan ℝ (Set.range p)) (⨆ i, (A i).direction))
    {P : Finset V} (_hP_sub : (P : Set V) ⊆ ⋃ i, (A i : Set V))
    (hspan : ∀ i, (A i : Set V) ⊆ affineSpan ℝ (P : Set V)) :
    ∑ i, (Module.finrank ℝ (A i).direction + 1) ≤ P.card := by
  by_cases hc : c = 0
  · subst hc; simp
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc
  let i₀ : Fin c := ⟨0, hc1⟩
  have hp0_mem : p i₀ ∈ affineSpan ℝ (P : Set V) := hspan i₀ (hp_mem i₀)
  have hP_ne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [Finset.coe_empty, span_empty, ← mem_coe, bot_coe] at hp0_mem
    exact hp0_mem
  have hvec_le : vectorSpan ℝ (Set.range p) ≤ (affineSpan ℝ (P : Set V)).direction := by
    rw [AffineSubspace.direction_eq_vectorSpan]
    refine vectorSpan_mono ℝ ?_
    rintro _ ⟨i, rfl⟩
    exact hspan i (hp_mem i)
  have hdir_le : (⨆ i, (A i).direction) ≤ (affineSpan ℝ (P : Set V)).direction := by
    refine iSup_le fun i v hv ↦ ?_
    simpa using vsub_mem_direction
      (hspan i (vadd_mem_of_mem_direction hv (hp_mem i))) (hspan i (hp_mem i))
  have hsup_le :
      vectorSpan ℝ (Set.range p) ⊔ (⨆ i, (A i).direction) ≤ vectorSpan ℝ (P : Set V) := by
    rw [← direction_affineSpan ℝ (P : Set V)]
    exact sup_le hvec_le hdir_le
  have : Nonempty P := Finset.nonempty_coe_sort.mpr hP_ne
  have : Nonempty (Fin c) := ⟨i₀⟩
  have : FiniteDimensional ℝ (vectorSpan ℝ (P : Set V)) :=
    finiteDimensional_vectorSpan_of_finite ℝ P.finite_toSet
  have : FiniteDimensional ℝ ↥(vectorSpan ℝ (Set.range p) ⊔ (⨆ i, (A i).direction)) :=
    Submodule.finiteDimensional_of_le hsup_le
  have : FiniteDimensional ℝ (vectorSpan ℝ (Set.range p)) :=
    Submodule.finiteDimensional_of_le (le_sup_left.trans hsup_le)
  have : FiniteDimensional ℝ ↥(⨆ i, (A i).direction) :=
    Submodule.finiteDimensional_of_le (le_sup_right.trans hsup_le)
  have : ∀ i, Module.Finite ℝ (A i).direction := fun i ↦
    Submodule.finiteDimensional_of_le (le_iSup (fun j ↦ (A j).direction) i)
  have hrank_sup := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (Set.range p)) (⨆ i, (A i).direction)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hrank_sup
  have hrank_p := hp_indep.finrank_vectorSpan_add_one
  simp only [Fintype.card_fin] at hrank_p
  have hrank_dir := finrank_iSup_eq_sum_of_iSupIndep hdir_indep
  have hle1 := finrank_le_of_le_of_finite hsup_le
  have hle2 : Module.finrank ℝ (vectorSpan ℝ (P : Set V)) + 1 ≤ P.card := by
    have h := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : P → V)
    have heq : Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : P → V))) =
        Module.finrank ℝ (vectorSpan ℝ (P : Set V)) :=
      (LinearEquiv.ofEq _ _ (by rw [Subtype.range_val])).finrank_eq
    simpa [heq] using h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  omega

/-- Erratum 7 counterexample to Proposition 3.1: two independent 1D linear
subspaces in `ℝ²` share the origin `0`, so the 3-point set `{0, e₀, e₁}` suffices to affinely
span their union, strictly below `∑ i, (dim S_i + 1) = 4`. -/
theorem erratum7_linear_subspaces_three_points_counterexample :
    ∃ (S : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (P : Finset (EuclideanSpace ℝ (Fin 2))),
      iSupIndep S ∧
      (∀ i, Module.finrank ℝ (S i) = 1) ∧
      (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ i, (S i : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (⋃ i, (S i : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
        affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      P.card < ∑ i, (Module.finrank ℝ (S i) + 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let S : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ![Submodule.span ℝ {e₀}, Submodule.span ℝ {e₁}]
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁}
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀] at this
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [e₁] at this
  refine ⟨S, P, ?_, ?_, ?_, ?_, ?_⟩
  · apply (iSupIndep_pair (show (0 : Fin 2) ≠ 1 by decide) (fun k ↦ by fin_cases k <;> simp)).mpr
    rw [Submodule.disjoint_def]
    rintro x hx0 hx1
    rcases Submodule.mem_span_singleton.mp hx0 with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨b, hb⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb
    simp [e₀, e₁] at h0; simp [h0]
  · intro i; fin_cases i
    · exact finrank_span_singleton_of_ne_zero he₀_ne
    · exact finrank_span_singleton_of_ne_zero he₁_ne
  · intro x hx
    simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Set.mem_iUnion.mpr ⟨0, (S 0).zero_mem⟩
    · exact Set.mem_iUnion.mpr ⟨0, Submodule.subset_span (Set.mem_singleton e₀)⟩
    · exact Set.mem_iUnion.mpr ⟨1, Submodule.subset_span (Set.mem_singleton e₁)⟩
  · intro x _
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_affineSpan ℝ _ (by simp [P])
    have hdir0 : e₀ ∈ (affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))).direction := by
      simpa using vsub_mem_direction (subset_affineSpan ℝ _ (by simp [P])) h0
    have hdir1 : e₁ ∈ (affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))).direction := by
      simpa using vsub_mem_direction (subset_affineSpan ℝ _ (by simp [P])) h0
    have hx_dir : x ∈ (affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))).direction := by
      have hx_eq : x = x 0 • e₀ + x 1 • e₁ := by ext k; fin_cases k <;> simp [e₀, e₁]
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hdir0) (Submodule.smul_mem _ _ hdir1)
    simpa using vadd_mem_of_mem_direction hx_dir h0
  · have he01 : e₀ ≠ e₁ := fun h ↦ by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀, e₁] at this
    have hcard : P.card = 3 := by simp [P, he₀_ne.symm, he₁_ne.symm, he01]
    have hS0 : Module.finrank ℝ (S 0) = 1 := finrank_span_singleton_of_ne_zero he₀_ne
    have hS1 : Module.finrank ℝ (S 1) = 1 := finrank_span_singleton_of_ne_zero he₁_ne
    have hsum : ∑ i, (Module.finrank ℝ (S i) + 1) = 4 := by
      rw [Fin.sum_univ_two, hS0, hS1]
    omega

/-! ### Quadratic Norm Majorizer (Lemma 3.3) -/

/-- The quadratic majorizer `Q(d | d') = ‖d‖² / (2 ‖d'‖) + ‖d'‖ / 2` from Lemma 3.3. -/
@[expose, nolint defsWithUnderscore]
noncomputable def majorizerQuad {V : Type*} [SeminormedAddCommGroup V] (d d' : V) : ℝ :=
  ‖d‖ ^ 2 / (2 * ‖d'‖) + ‖d'‖ / 2

theorem majorizerQuad_def {V : Type*} [SeminormedAddCommGroup V] (d : V) :
    majorizerQuad d = fun d' ↦ ‖d‖ ^ 2 / (2 * ‖d'‖) + ‖d'‖ / 2 := rfl

@[simp] theorem majorizerQuad_apply {V : Type*} [SeminormedAddCommGroup V] (d d' : V) :
    majorizerQuad d d' = ‖d‖ ^ 2 / (2 * ‖d'‖) + ‖d'‖ / 2 := rfl

/-- Lemma 3.3: for `d' ≠ 0`, `majorizerQuad d d'` majorizes `‖d‖`. -/
theorem norm_le_majorizerQuad {V : Type*} [NormedAddCommGroup V] (d : V) {d' : V}
    (hd' : d' ≠ 0) : ‖d‖ ≤ majorizerQuad d d' := by
  have hpos : 0 < ‖d'‖ := norm_pos_iff.mpr hd'
  have hsq : 0 ≤ (‖d‖ - ‖d'‖) ^ 2 := sq_nonneg _
  rw [majorizerQuad_apply, ← sub_nonneg]
  have heq : ‖d‖ ^ 2 / (2 * ‖d'‖) + ‖d'‖ / 2 - ‖d‖ =
      (‖d‖ - ‖d'‖) ^ 2 / (2 * ‖d'‖) := by
    field_simp; ring
  rw [heq]
  exact div_nonneg hsq (by positivity)

/-- At `d = d'` with `d' ≠ 0`, `majorizerQuad d' d' = ‖d'‖`. -/
theorem majorizerQuad_self {V : Type*} [NormedAddCommGroup V] {d' : V} (hd' : d' ≠ 0) :
    majorizerQuad d' d' = ‖d'‖ := by
  have hne : ‖d'‖ ≠ 0 := norm_ne_zero_iff.mpr hd'
  unfold majorizerQuad; field_simp; ring

/-- Equality `majorizerQuad d d' = ‖d‖` for `d' ≠ 0` holds if and only if `‖d‖ = ‖d'‖`. -/
theorem majorizerQuad_eq_iff {V : Type*} [NormedAddCommGroup V] (d : V) {d' : V}
    (hd' : d' ≠ 0) : majorizerQuad d d' = ‖d‖ ↔ ‖d‖ = ‖d'‖ := by
  have hpos : 0 < ‖d'‖ := norm_pos_iff.mpr hd'
  have hne : ‖d'‖ ≠ 0 := ne_of_gt hpos
  unfold majorizerQuad
  constructor
  · intro h
    have h1 : ‖d‖ ^ 2 + ‖d'‖ ^ 2 = 2 * ‖d'‖ * ‖d‖ := by field_simp at h; linarith
    nlinarith [sq_nonneg (‖d‖ - ‖d'‖)]
  · intro h; rw [h]; field_simp; ring

/-- Erratum 8 counterexample to Lemma 3.3: at `d' = 0`, `majorizerQuad d 0`
evaluates to `0`, failing to majorize `‖d‖` for any `d ≠ 0`. -/
theorem erratum8_majorizerQuad_zero_counterexample :
    ∃ d : EuclideanSpace ℝ (Fin 1), ¬ (‖d‖ ≤ majorizerQuad d 0) := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩; simp [majorizerQuad]

/-! ### CCP Quadratic Surrogate and Closed-Form Update -/

/-- The quadratic majorization-minimization surrogate for `energyDistObj Z` expanded at `D'`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ccpSurrogateQuad {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D' D : Fin m → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (2 / ((m : ℝ) * (n : ℝ))) * ∑ i, ∑ l, majorizerQuad (Z l - D i) (Z l - D' i) -
    (1 / ((m : ℝ) ^ 2)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
      (‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖)

theorem ccpSurrogateQuad_def {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D' : Fin m → EuclideanSpace ℝ (Fin p)) :
    ccpSurrogateQuad (m := m) Z D' = fun D ↦
      (2 / ((m : ℝ) * (n : ℝ))) * ∑ i, ∑ l, majorizerQuad (Z l - D i) (Z l - D' i) -
        (1 / ((m : ℝ) ^ 2)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          (‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖) := rfl

@[simp] theorem ccpSurrogateQuad_apply {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D' D : Fin m → EuclideanSpace ℝ (Fin p)) :
    ccpSurrogateQuad Z D' D =
      (2 / ((m : ℝ) * (n : ℝ))) * ∑ i, ∑ l, majorizerQuad (Z l - D i) (Z l - D' i) -
        (1 / ((m : ℝ) ^ 2)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          (‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖) := rfl

/-- Closed-form CCP update for the support points. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ccpSupportUpdate {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D' : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) : EuclideanSpace ℝ (Fin p) :=
  (∑ l, ‖D' i - Z l‖⁻¹)⁻¹ •
    (((n : ℝ) / (m : ℝ)) • ∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j) +
      ∑ l, ‖D' i - Z l‖⁻¹ • Z l)

theorem ccpSupportUpdate_def {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D' : Fin m → EuclideanSpace ℝ (Fin p)) :
    ccpSupportUpdate Z D' = fun i ↦
      (∑ l, ‖D' i - Z l‖⁻¹)⁻¹ •
        (((n : ℝ) / (m : ℝ)) • ∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j) +
          ∑ l, ‖D' i - Z l‖⁻¹ • Z l) := rfl

@[simp] theorem ccpSupportUpdate_apply {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D' : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    ccpSupportUpdate Z D' i =
      (∑ l, ‖D' i - Z l‖⁻¹)⁻¹ •
        (((n : ℝ) / (m : ℝ)) • ∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j) +
          ∑ l, ‖D' i - Z l‖⁻¹ • Z l) := rfl

/-- Algorithm 2: iterative CCP support-point sequence starting from `D₀`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ccpSupportIter {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D₀ : Fin m → EuclideanSpace ℝ (Fin p)) : ℕ → Fin m → EuclideanSpace ℝ (Fin p)
  | 0 => D₀
  | k + 1 => ccpSupportUpdate Z (ccpSupportIter Z D₀ k)

@[simp] theorem ccpSupportIter_zero {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D₀ : Fin m → EuclideanSpace ℝ (Fin p)) :
    ccpSupportIter Z D₀ 0 = D₀ := rfl

@[simp] theorem ccpSupportIter_succ {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D₀ : Fin m → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    ccpSupportIter Z D₀ (k + 1) = ccpSupportUpdate Z (ccpSupportIter Z D₀ k) := rfl

/-- Non-coincidence predicate ensuring all denominators `‖D' i - Z l‖` and `‖D' i - D' j‖`
(`i ≠ j`) are strictly positive. -/
@[nolint defsWithUnderscore]
def IsNonCoincident {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D' : Fin m → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ i l, D' i ≠ Z l) ∧ (∀ i j, i ≠ j → D' i ≠ D' j)

@[simp] theorem isNonCoincident_iff {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    (D' : Fin m → EuclideanSpace ℝ (Fin p)) :
    IsNonCoincident Z D' ↔ (∀ i l, D' i ≠ Z l) ∧ (∀ i j, i ≠ j → D' i ≠ D' j) := Iff.rfl

/-- At `D = D'` under `IsNonCoincident Z D'`, the quadratic surrogate equals
`energyDistObj Z D'`. -/
theorem ccpSurrogateQuad_self {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    {D' : Fin m → EuclideanSpace ℝ (Fin p)} (hnc : IsNonCoincident Z D') :
    ccpSurrogateQuad Z D' D' = energyDistObj Z D' := by
  unfold ccpSurrogateQuad energyDistObj
  have h1 : ∀ i l, majorizerQuad (Z l - D' i) (Z l - D' i) = ‖Z l - D' i‖ := fun i l ↦
    majorizerQuad_self (sub_ne_zero.mpr (hnc.1 i l).symm)
  have h2 : ∀ i, ∑ j ∈ Finset.univ.erase i,
      (‖D' i - D' j‖ + 2 * inner ℝ (D' i - D' i) (D' i - D' j) / ‖D' i - D' j‖) =
        ∑ j, ‖D' i - D' j‖ := fun i ↦ by
    simp only [sub_self, inner_zero_left, mul_zero, zero_div, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
  simp only [h1, h2]

private lemma linear_term_symm_eq {p m : ℕ} (D' D : Fin m → EuclideanSpace ℝ (Fin p)) :
    ∑ i, ∑ j ∈ Finset.univ.erase i,
      (‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖) =
    ∑ i, ∑ j ∈ Finset.univ.erase i,
      inner ℝ (D i - D j) (D' i - D' j) / ‖D' i - D' j‖ := by
  have hsplit : ∀ i j : Fin m,
      ‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖ =
        (‖D' i - D' j‖ + inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖) +
          inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖ := fun i j ↦ by ring
  have hrhs : ∀ i j : Fin m,
      inner ℝ (D i - D j) (D' i - D' j) / ‖D' i - D' j‖ =
        inner ℝ (D' i - D j) (D' i - D' j) / ‖D' i - D' j‖ +
          inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖ := fun i j ↦ by
    have : D i - D j = (D' i - D j) + (D i - D' i) := by abel
    rw [this, inner_add_left, add_div]
  simp_rw [hsplit, hrhs, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', ← Finset.sum_add_distrib]
  apply Finset.sum_nbij (fun x : Σ _ : Fin m, Fin m ↦ (⟨x.2, x.1⟩ : Σ _ : Fin m, Fin m))
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hx ⊢
    exact ⟨hx.1.symm, trivial⟩
  · intro x₁ _ x₂ _ h; cases x₁; cases x₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rw [h.1, h.2]
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hy
    refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and]
    exact ⟨hy.1.symm, trivial⟩
  · intro ⟨i, j⟩ _
    have hself : ‖D' j - D' i‖ =
        inner ℝ (D' j - D' i) (D' j - D' i) / ‖D' j - D' i‖ := by
      rw [real_inner_self_eq_norm_sq]
      by_cases hn : ‖D' j - D' i‖ = 0
      · simp [hn]
      · rw [sq, mul_div_cancel_right₀ _ hn]
    have hsub_vec : D' j - D i = (D' j - D' i) - (D i - D' i) := by abel
    have hinner : inner ℝ (D i - D' i) (D' i - D' j) = -inner ℝ (D i - D' i) (D' j - D' i) := by
      rw [← inner_neg_right, neg_sub]
    calc ‖D' i - D' j‖ + inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖
        = ‖D' j - D' i‖ - inner ℝ (D i - D' i) (D' j - D' i) / ‖D' j - D' i‖ := by
          rw [norm_sub_rev (D' i) (D' j), hinner]; ring
      _ = (inner ℝ (D' j - D' i) (D' j - D' i) - inner ℝ (D i - D' i) (D' j - D' i)) /
            ‖D' j - D' i‖ := by
          rw [sub_div, ← hself]
      _ = inner ℝ (D' j - D i) (D' j - D' i) / ‖D' j - D' i‖ := by
          rw [← inner_sub_left, ← hsub_vec]

/-- Under `IsNonCoincident Z D'`, `ccpSurrogateQuad Z D' D` majorizes `energyDistObj Z D` for all
`D`. -/
theorem energyDistObj_le_ccpSurrogateQuad {p m n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin p))
    {D' : Fin m → EuclideanSpace ℝ (Fin p)} (hnc : IsNonCoincident Z D')
    (D : Fin m → EuclideanSpace ℝ (Fin p)) :
    energyDistObj Z D ≤ ccpSurrogateQuad Z D' D := by
  unfold energyDistObj ccpSurrogateQuad
  have hfirst : ∑ i, ∑ l, ‖Z l - D i‖ ≤ ∑ i, ∑ l, majorizerQuad (Z l - D i) (Z l - D' i) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦
      norm_le_majorizerQuad (Z l - D i) (sub_ne_zero.mpr (hnc.1 i l).symm)
  have hsecond : ∑ i, ∑ j ∈ Finset.univ.erase i,
      (‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖) ≤
      ∑ i, ∑ j, ‖D i - D j‖ := by
    rw [linear_term_symm_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have herase : ∑ j, ‖D i - D j‖ = ∑ j ∈ Finset.univ.erase i, ‖D i - D j‖ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
    rw [herase]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hnc.2 i j hij)))]
    exact real_inner_le_norm (D i - D j) (D' i - D' j)
  linarith [mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2 / ((m : ℝ) * (n : ℝ))),
    mul_le_mul_of_nonneg_left hsecond (by positivity : 0 ≤ 1 / ((m : ℝ) ^ 2))]

private lemma ccpSurrogateQuad_sub_ccpSupportUpdate {p m n : ℕ} (hn : 1 ≤ n)
    (Z : Fin n → EuclideanSpace ℝ (Fin p))
    {D' : Fin m → EuclideanSpace ℝ (Fin p)} (hnc : IsNonCoincident Z D')
    (D : Fin m → EuclideanSpace ℝ (Fin p)) :
    ccpSurrogateQuad Z D' D - ccpSurrogateQuad Z D' (ccpSupportUpdate Z D') =
      (1 / ((m : ℝ) * (n : ℝ))) *
        ∑ i, (∑ l, ‖D' i - Z l‖⁻¹) * ‖D i - ccpSupportUpdate Z D' i‖ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  unfold ccpSurrogateQuad
  have hrewrite :
      (2 / ((m : ℝ) * (n : ℝ))) * ∑ i, ∑ l, majorizerQuad (Z l - D i) (Z l - D' i) -
        (1 / ((m : ℝ) ^ 2)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          (‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖) -
      ((2 / ((m : ℝ) * (n : ℝ))) *
          ∑ i, ∑ l, majorizerQuad (Z l - ccpSupportUpdate Z D' i) (Z l - D' i) -
        (1 / ((m : ℝ) ^ 2)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          (‖D' i - D' j‖ +
            2 * inner ℝ (ccpSupportUpdate Z D' i - D' i) (D' i - D' j) / ‖D' i - D' j‖)) =
      ∑ i, ((2 / ((m : ℝ) * (n : ℝ))) *
          (∑ l, majorizerQuad (Z l - D i) (Z l - D' i) -
            ∑ l, majorizerQuad (Z l - ccpSupportUpdate Z D' i) (Z l - D' i)) -
        (1 / ((m : ℝ) ^ 2)) *
          (∑ j ∈ Finset.univ.erase i,
              (‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖) -
            ∑ j ∈ Finset.univ.erase i,
              (‖D' i - D' j‖ +
                2 * inner ℝ (ccpSupportUpdate Z D' i - D' i) (D' i - D' j) / ‖D' i - D' j‖))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun (i : Fin m) _ ↦ ?_
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hrewrite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let q : ℝ := ∑ l, ‖D' i - Z l‖⁻¹
  let u : EuclideanSpace ℝ (Fin p) := ccpSupportUpdate Z D' i
  have hq_ne : q ≠ 0 := ne_of_gt (Finset.sum_pos
    (fun l _ ↦ inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hnc.1 i l)))) Finset.univ_nonempty)
  have hqu : q • u =
      ((n : ℝ) / (m : ℝ)) • ∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j) +
        ∑ l, ‖D' i - Z l‖⁻¹ • Z l := by
    simp only [q, u, ccpSupportUpdate]; rw [smul_smul, mul_inv_cancel₀ hq_ne, one_smul]
  have hquad_term : ∀ x : EuclideanSpace ℝ (Fin p),
      ∑ l, ‖Z l - x‖ ^ 2 / (2 * ‖Z l - D' i‖) =
        (1 / 2) * (q * ‖x‖ ^ 2 - 2 * inner ℝ x (∑ l, ‖D' i - Z l‖⁻¹ • Z l) +
          ∑ l, ‖D' i - Z l‖⁻¹ * ‖Z l‖ ^ 2) := fun x ↦ by
    have hterm : ∀ l : Fin n, ‖Z l - x‖ ^ 2 / (2 * ‖Z l - D' i‖) =
        (1 / 2) * (‖D' i - Z l‖⁻¹ * ‖x‖ ^ 2 - 2 * inner ℝ x (‖D' i - Z l‖⁻¹ • Z l) +
          ‖D' i - Z l‖⁻¹ * ‖Z l‖ ^ 2) := fun l ↦ by
      have hsq : ‖Z l - x‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x (Z l) + ‖Z l‖ ^ 2 := by
        rw [norm_sub_rev, norm_sub_sq_real]
      rw [hsq, norm_sub_rev (Z l) (D' i), inner_smul_right]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum]
  have hmaj_diff : ∑ l, majorizerQuad (Z l - D i) (Z l - D' i) -
      ∑ l, majorizerQuad (Z l - u) (Z l - D' i) =
      (1 / 2) * (q * ‖D i‖ ^ 2 - q * ‖u‖ ^ 2 -
        2 * inner ℝ (D i - u) (∑ l, ‖D' i - Z l‖⁻¹ • Z l)) := by
    simp only [majorizerQuad, Finset.sum_add_distrib]
    have hlin : inner ℝ (D i - u) (∑ l, ‖D' i - Z l‖⁻¹ • Z l) =
        inner ℝ (D i) (∑ l, ‖D' i - Z l‖⁻¹ • Z l) -
          inner ℝ u (∑ l, ‖D' i - Z l‖⁻¹ • Z l) := inner_sub_left _ _ _
    linarith [hquad_term (D i), hquad_term u]
  have hlin_diff :
      ∑ j ∈ Finset.univ.erase i,
          (‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖) -
        ∑ j ∈ Finset.univ.erase i,
          (‖D' i - D' j‖ + 2 * inner ℝ (u - D' i) (D' i - D' j) / ‖D' i - D' j‖) =
        2 * inner ℝ (D i - u) (∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j)) := by
    rw [← Finset.sum_sub_distrib, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right]
    have hsub_in : inner ℝ (D i - D' i) (D' i - D' j) - inner ℝ (u - D' i) (D' i - D' j) =
        inner ℝ (D i - u) (D' i - D' j) := by rw [← inner_sub_left, sub_sub_sub_cancel_right]
    calc (‖D' i - D' j‖ + 2 * inner ℝ (D i - D' i) (D' i - D' j) / ‖D' i - D' j‖) -
          (‖D' i - D' j‖ + 2 * inner ℝ (u - D' i) (D' i - D' j) / ‖D' i - D' j‖)
        = 2 * (inner ℝ (D i - D' i) (D' i - D' j) - inner ℝ (u - D' i) (D' i - D' j)) /
            ‖D' i - D' j‖ := by ring
      _ = 2 * (‖D' i - D' j‖⁻¹ * inner ℝ (D i - u) (D' i - D' j)) := by rw [hsub_in]; ring
  have hcomb :
      inner ℝ (D i - u) (∑ l, ‖D' i - Z l‖⁻¹ • Z l) +
        ((n : ℝ) / (m : ℝ)) *
          inner ℝ (D i - u) (∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j)) =
        q * inner ℝ (D i - u) u := by
    have hr : inner ℝ (D i - u) (q • u) =
        ((n : ℝ) / (m : ℝ)) *
          inner ℝ (D i - u) (∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j)) +
          inner ℝ (D i - u) (∑ l, ‖D' i - Z l‖⁻¹ • Z l) := by
      rw [hqu, inner_add_right, inner_smul_right]
    rw [inner_smul_right] at hr; linarith
  by_cases hm : (m : ℝ) = 0
  · simp [hm]
  · rw [hmaj_diff, hlin_diff]
    have hfactor :
        (2 / ((m : ℝ) * (n : ℝ))) *
            ((1 / 2) * (q * ‖D i‖ ^ 2 - q * ‖u‖ ^ 2 -
              2 * inner ℝ (D i - u) (∑ l, ‖D' i - Z l‖⁻¹ • Z l))) -
          (1 / ((m : ℝ) ^ 2)) *
            (2 * inner ℝ (D i - u)
              (∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j))) =
          (1 / ((m : ℝ) * (n : ℝ))) *
            (q * ‖D i‖ ^ 2 - q * ‖u‖ ^ 2 -
              2 * (inner ℝ (D i - u) (∑ l, ‖D' i - Z l‖⁻¹ • Z l) +
                ((n : ℝ) / (m : ℝ)) *
                  inner ℝ (D i - u)
                    (∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j)))) := by
      field_simp; ring
    rw [hfactor, hcomb, inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real]; ring

/-- `ccpSupportUpdate Z D'` is the global minimizer of `ccpSurrogateQuad Z D'`. -/
theorem ccpSurrogateQuad_ccpSupportUpdate_le {p m n : ℕ} (hn : 1 ≤ n)
    (Z : Fin n → EuclideanSpace ℝ (Fin p))
    {D' : Fin m → EuclideanSpace ℝ (Fin p)} (hnc : IsNonCoincident Z D')
    (D : Fin m → EuclideanSpace ℝ (Fin p)) :
    ccpSurrogateQuad Z D' (ccpSupportUpdate Z D') ≤ ccpSurrogateQuad Z D' D := by
  have hdiff := ccpSurrogateQuad_sub_ccpSupportUpdate hn Z hnc D
  have hnonneg : 0 ≤ (1 / ((m : ℝ) * (n : ℝ))) *
      ∑ i, (∑ l, ‖D' i - Z l‖⁻¹) * ‖D i - ccpSupportUpdate Z D' i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Finset.sum_nonneg fun l _ ↦ inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _))
  linarith

/-- Each CCP step non-strictly decreases `energyDistObj Z` under `IsNonCoincident Z D'`. -/
theorem energyDistObj_ccpSupportUpdate_le {p m n : ℕ} (hn : 1 ≤ n)
    (Z : Fin n → EuclideanSpace ℝ (Fin p))
    {D' : Fin m → EuclideanSpace ℝ (Fin p)} (hnc : IsNonCoincident Z D') :
    energyDistObj Z (ccpSupportUpdate Z D') ≤ energyDistObj Z D' := by
  calc energyDistObj Z (ccpSupportUpdate Z D')
      ≤ ccpSurrogateQuad Z D' (ccpSupportUpdate Z D') := energyDistObj_le_ccpSurrogateQuad Z hnc _
    _ ≤ ccpSurrogateQuad Z D' D' := ccpSurrogateQuad_ccpSupportUpdate_le hn Z hnc D'
    _ = energyDistObj Z D' := ccpSurrogateQuad_self Z hnc

/-- Strict descent of `energyDistObj Z` whenever `1 ≤ n`, `IsNonCoincident Z D'`, and `D'` is not
a fixed point of `ccpSupportUpdate Z`. -/
theorem energyDistObj_ccpSupportUpdate_lt {p m n : ℕ} (hn : 1 ≤ n)
    (Z : Fin n → EuclideanSpace ℝ (Fin p))
    {D' : Fin m → EuclideanSpace ℝ (Fin p)} (hnc : IsNonCoincident Z D')
    (hne : ccpSupportUpdate Z D' ≠ D') :
    energyDistObj Z (ccpSupportUpdate Z D') < energyDistObj Z D' := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ccpSupportUpdate Z D' i₀ ≠ D' i₀ := Function.ne_iff.mp hne
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i₀)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hq_pos : 0 < ∑ l, ‖D' i₀ - Z l‖⁻¹ := Finset.sum_pos
    (fun l _ ↦ inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hnc.1 i₀ l)))) Finset.univ_nonempty
  have hterm_pos : 0 < (∑ l, ‖D' i₀ - Z l‖⁻¹) * ‖D' i₀ - ccpSupportUpdate Z D' i₀‖ ^ 2 :=
    mul_pos hq_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi₀.symm)))
  have hsum_pos : 0 < ∑ i, (∑ l, ‖D' i - Z l‖⁻¹) * ‖D' i - ccpSupportUpdate Z D' i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg
      (Finset.sum_nonneg fun l _ ↦ inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  have hdiff := ccpSurrogateQuad_sub_ccpSupportUpdate hn Z hnc D'
  have hpos_prod : 0 < (1 / ((m : ℝ) * (n : ℝ))) *
      ∑ i, (∑ l, ‖D' i - Z l‖⁻¹) * ‖D' i - ccpSupportUpdate Z D' i‖ ^ 2 :=
    mul_pos (by positivity) hsum_pos
  calc energyDistObj Z (ccpSupportUpdate Z D')
      ≤ ccpSurrogateQuad Z D' (ccpSupportUpdate Z D') := energyDistObj_le_ccpSurrogateQuad Z hnc _
    _ < ccpSurrogateQuad Z D' D' := by linarith
    _ = energyDistObj Z D' := ccpSurrogateQuad_self Z hnc

private lemma continuousOn_sum {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M) (t : Set X)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For `1 ≤ n`, `ccpSupportUpdate Z` is continuous on the non-coincidence locus
`{D' | IsNonCoincident Z D'}`. -/
theorem continuousOn_ccpSupportUpdate {p m n : ℕ} (hn : 1 ≤ n)
    (Z : Fin n → EuclideanSpace ℝ (Fin p)) :
    ContinuousOn (ccpSupportUpdate (m := m) Z)
      {D' : Fin m → EuclideanSpace ℝ (Fin p) | IsNonCoincident Z D'} := by
  have hnonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine continuousOn_pi.mpr fun i ↦ ?_
  unfold ccpSupportUpdate
  refine ContinuousOn.smul
    (f := fun D' : Fin m → EuclideanSpace ℝ (Fin p) ↦ (∑ l, ‖D' i - Z l‖⁻¹)⁻¹)
    (g := fun D' : Fin m → EuclideanSpace ℝ (Fin p) ↦
      ((n : ℝ) / (m : ℝ)) • ∑ j ∈ Finset.univ.erase i, ‖D' i - D' j‖⁻¹ • (D' i - D' j) +
        ∑ l, ‖D' i - Z l‖⁻¹ • Z l) ?_ ?_
  · refine ContinuousOn.inv₀ ?_ ?_
    · apply continuousOn_sum
      intro l _
      exact ContinuousOn.inv₀
        ((continuous_apply i).sub continuous_const).norm.continuousOn
        (fun D' hD' ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hD'.1 i l)))
    · intro D' hD'
      exact ne_of_gt (Finset.sum_pos
        (fun l _ ↦ inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hD'.1 i l))))
        Finset.univ_nonempty)
  · refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.const_smul ?_ ((n : ℝ) / (m : ℝ))
      apply continuousOn_sum
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact ContinuousOn.smul
        (f := fun D' : Fin m → EuclideanSpace ℝ (Fin p) ↦ ‖D' i - D' j‖⁻¹)
        (g := fun D' : Fin m → EuclideanSpace ℝ (Fin p) ↦ D' i - D' j)
        (ContinuousOn.inv₀
          ((continuous_apply i).sub (continuous_apply j)).norm.continuousOn
          (fun D' hD' ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hD'.2 i j hij))))
        ((continuous_apply i).sub (continuous_apply j)).continuousOn
    · apply continuousOn_sum
      intro l _
      exact ContinuousOn.smul
        (f := fun D' : Fin m → EuclideanSpace ℝ (Fin p) ↦ ‖D' i - Z l‖⁻¹)
        (g := fun _ : Fin m → EuclideanSpace ℝ (Fin p) ↦ Z l)
        (ContinuousOn.inv₀
          ((continuous_apply i).sub continuous_const).norm.continuousOn
          (fun D' hD' ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hD'.1 i l))))
        continuousOn_const

/-- Erratum 9 counterexample to Algorithm 2 / Eq. (24): initializing `D'` from `Z`
(or with duplicate atoms) causes zero denominators `‖d'_i - z_l‖ = 0` or `‖d'_i - d'_j‖ = 0`,
collapsing the update to `0` and strictly increasing `energyDistObj`. -/
theorem erratum9_coincidence_zero_div_counterexample :
    ∃ (Z : Fin 1 → EuclideanSpace ℝ (Fin 1)) (D' : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      ¬ IsNonCoincident Z D' ∧
      energyDistObj Z D' < energyDistObj Z (ccpSupportUpdate Z D') := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let Z : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let D' : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  refine ⟨Z, D', fun hnc ↦ hnc.1 0 0 rfl, ?_⟩
  have hupd : ccpSupportUpdate Z D' = 0 := by ext i k; simp [ccpSupportUpdate, Z, D']
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [hupd]; simp [energyDistObj, Z, D', he₀]

/-! ### Zangwill Fixed-Point Convergence and Saddle Counterexample (Theorem 3.2) -/

/-- Theorem 3.2 (repaired stationary-point form): on any compact subset
`K ⊆ {D' | IsNonCoincident Z D'}` invariant under `ccpSupportUpdate Z`, every accumulation point
of the Algorithm 2 sequence `ccpSupportIter Z D₀` is a fixed point of `ccpSupportUpdate Z`. -/
theorem ccpSupportIter_clusterPt_fixedPoint {p m n : ℕ} (hn : 1 ≤ n)
    (Z : Fin n → EuclideanSpace ℝ (Fin p))
    {K : Set (Fin m → EuclideanSpace ℝ (Fin p))} (hK : IsCompact K)
    (hK_noncoinc : K ⊆ {D' | IsNonCoincident Z D'})
    (hK_inv : ∀ D' ∈ K, ccpSupportUpdate Z D' ∈ K)
    {D₀ : Fin m → EuclideanSpace ℝ (Fin p)} (hD₀ : D₀ ∈ K)
    {DStar : Fin m → EuclideanSpace ℝ (Fin p)}
    (hcluster : MapClusterPt DStar atTop (ccpSupportIter Z D₀)) :
    ccpSupportUpdate Z DStar = DStar := by
  have hx_mem_all : ∀ k : ℕ, ccpSupportIter Z D₀ k ∈ K := fun k ↦ by
    induction k with | zero => exact hD₀ | succ k ih => exact hK_inv _ ih
  have hx_mem : ∀ᶠ k in atTop, ccpSupportIter Z D₀ k ∈ K := Filter.Eventually.of_forall hx_mem_all
  have hz_mem : DStar ∈ K := hK.isClosed.mem_of_mapClusterPt hcluster hx_mem
  have hf_mono : Monotone ((fun D' ↦ -energyDistObj Z D') ∘ ccpSupportIter Z D₀) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    simp only [Function.comp_apply, ccpSupportIter_succ, neg_le_neg_iff]
    exact energyDistObj_ccpSupportUpdate_le hn Z (hK_noncoinc (hx_mem_all k))
  exact PaperLib.Optimization.SimplexMixture.zangwill_clusterPt_of_continuousOn
    (Ω := {D' | ccpSupportUpdate Z D' = D'}) hK (ccpSupportUpdate Z)
    (fun D' ↦ -energyDistObj Z D')
    ((continuousOn_ccpSupportUpdate hn Z).mono hK_noncoinc)
    (energyDistObj_continuous (m := m) Z).neg.continuousOn
    (fun D' hD' hnot ↦ neg_lt_neg (energyDistObj_ccpSupportUpdate_lt hn Z (hK_noncoinc hD') hnot))
    hx_mem (Filter.Eventually.of_forall fun _ ↦ rfl) hf_mono hz_mem hcluster

private lemma norm_sub_vec2 {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    ‖(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂]‖ = r := by
  have hnorm_sq : ‖(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂]‖ ^ 2 = r ^ 2 := by
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] using hsq
  nlinarith [norm_nonneg ((!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂])]

private lemma saddle_point_algebra_ineq {s a b c ε : ℝ}
    (hs_pos : 0 < s) (hs_sq : s ^ 2 = 3)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (ha_sq : a ^ 2 = (1 - ε) ^ 2 + 1 / 3)
    (hb_sq : b ^ 2 = (1 + ε) ^ 2 + 1 / 3)
    (hc_sq : c ^ 2 = ε ^ 2 + 1 / 3) :
    a + b - c < s := by
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_le : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hc_lower : 1 / s + (s / 3) * ε ^ 2 < c := by
    have hsq_lt : (1 / s + (s / 3) * ε ^ 2) ^ 2 < c ^ 2 := by
      rw [hc_sq, show (1 / s + (s / 3) * ε ^ 2) ^ 2 =
        1 / s ^ 2 + (2 / 3) * ε ^ 2 + (s ^ 2 / 9) * (ε ^ 2) ^ 2 by
          field_simp; ring, hs_sq]
      nlinarith
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hs_pos]
  have hab_upper : a * b < 4 / 3 - (1 / 4) * ε ^ 2 := by
    have hsq_lt : (a * b) ^ 2 < (4 / 3 - (1 / 4) * ε ^ 2) ^ 2 := by
      rw [show (a * b) ^ 2 = a ^ 2 * b ^ 2 by ring, ha_sq, hb_sq]; nlinarith
    nlinarith
  have hsc : 2 + 2 * ε ^ 2 < 2 * s * c := by
    have h1 := mul_lt_mul_of_pos_left hc_lower (by positivity : (0 : ℝ) < 2 * s)
    rw [show 2 * s * (1 / s + (s / 3) * ε ^ 2) = 2 + (2 / 3) * s ^ 2 * ε ^ 2 by field_simp,
      hs_sq] at h1
    linarith
  have hlhs_sq : (a + b) ^ 2 < 16 / 3 + (3 / 2) * ε ^ 2 := by
    nlinarith [show (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) by ring, ha_sq, hb_sq]
  have hrhs_sq : 16 / 3 + 3 * ε ^ 2 < (s + c) ^ 2 := by
    nlinarith [show (s + c) ^ 2 = s ^ 2 + c ^ 2 + 2 * s * c by ring, hs_sq, hc_sq]
  nlinarith

/-- Erratum 10 counterexample to Theorem 3.2: for `Z = ((-1, 0), (1, 0))`,
`D* = ((0, -1/√3), (0, 1/√3))` is a non-coincident exact fixed point of `ccpSupportUpdate Z` (hence
an accumulation point of the constant orbit), yet `¬ IsLocalMin (energyDistObj Z) D*` because
every small horizontal perturbation `D(ε) = ((-ε, -1/√3), (ε, 1/√3))` strictly decreases
`energyDistObj Z`. -/
theorem erratum10_saddle_point_counterexample :
    ∃ (Z : Fin 2 → EuclideanSpace ℝ (Fin 2)) (DStar : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (D_eps : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsNonCoincident Z DStar ∧
      ccpSupportUpdate Z DStar = DStar ∧
      MapClusterPt DStar atTop (ccpSupportIter Z DStar) ∧
      (∀ ε, 0 < ε → ε ≤ 1 / 2 → energyDistObj Z (D_eps ε) < energyDistObj Z DStar) ∧
      ¬ IsLocalMin (energyDistObj Z) DStar := by
  let s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2s_nn : 0 ≤ 2 / s := by positivity
  let Z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[-1, 0], !₂[1, 0]]
  let DStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, -1 / s], !₂[0, 1 / s]]
  let D_eps : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun ε ↦ ![!₂[-ε, -1 / s], !₂[ε, 1 / s]]
  have hnorm_DStar_Z : ∀ i l : Fin 2, ‖DStar i - Z l‖ = 2 / s := fun i l ↦ by
    fin_cases i <;> fin_cases l <;>
      exact norm_sub_vec2 h2s_nn (by field_simp; linarith [hs_sq])
  have hnorm_DStar_01 : ‖DStar 0 - DStar 1‖ = 2 / s :=
    norm_sub_vec2 h2s_nn (by field_simp; norm_num)
  have hnorm_DStar_10 : ‖DStar 1 - DStar 0‖ = 2 / s := by rw [norm_sub_rev, hnorm_DStar_01]
  have hnc : IsNonCoincident Z DStar := by
    have hpos : (0 : ℝ) < 2 / s := div_pos (by norm_num) hs_pos
    refine ⟨fun i l h ↦ ?_, fun i j hij h ↦ ?_⟩
    · have := hnorm_DStar_Z i l; rw [h, sub_self, norm_zero] at this; linarith
    · fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
      · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        simp [DStar] at h0; field_simp at h0; linarith
      · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        simp [DStar] at h0; field_simp at h0; linarith
  have hfix : ccpSupportUpdate Z DStar = DStar := by
    ext i k
    simp only [ccpSupportUpdate, Fin.sum_univ_two, hnorm_DStar_Z]
    fin_cases i
    · dsimp
      have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [he, Finset.sum_singleton, hnorm_DStar_01]
      fin_cases k <;> simp [Z, DStar]; field_simp; nlinarith [hs_sq]
    · dsimp
      have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [he, Finset.sum_singleton, hnorm_DStar_10]
      fin_cases k <;> simp [Z, DStar]; field_simp; nlinarith [hs_sq]
  have hiter : ∀ k : ℕ, ccpSupportIter Z DStar k = DStar := fun k ↦ by
    induction k with | zero => rfl | succ k ih => simp [ih, hfix]
  have hcluster : MapClusterPt DStar atTop (ccpSupportIter Z DStar) :=
    (tendsto_const_nhds (x := DStar)).congr (fun k ↦ (hiter k).symm) |>.mapClusterPt
  have hnorm_Z_DStar : ∀ l i : Fin 2, ‖Z l - DStar i‖ = 2 / s := fun l i ↦ by
    rw [norm_sub_rev]; exact hnorm_DStar_Z i l
  have hval_DStar : energyDistObj Z DStar = s := by
    simp only [energyDistObj, Fin.sum_univ_two, hnorm_Z_DStar, hnorm_DStar_01, hnorm_DStar_10,
      sub_self, norm_zero]
    field_simp; ring_nf; nlinarith [hs_sq]
  have hstrict_eps : ∀ ε, 0 < ε → ε ≤ 1 / 2 →
      energyDistObj Z (D_eps ε) < energyDistObj Z DStar := by
    intro ε hε0 hε1
    let a : ℝ := Real.sqrt ((1 - ε) ^ 2 + 1 / 3)
    let b : ℝ := Real.sqrt ((1 + ε) ^ 2 + 1 / 3)
    let c : ℝ := Real.sqrt (ε ^ 2 + 1 / 3)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have ha_sq : a ^ 2 = (1 - ε) ^ 2 + 1 / 3 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = (1 + ε) ^ 2 + 1 / 3 := Real.sq_sqrt (by positivity)
    have hc_sq : c ^ 2 = ε ^ 2 + 1 / 3 := Real.sq_sqrt (by positivity)
    have hn00 : ‖Z 0 - D_eps ε 0‖ = a :=
      norm_sub_vec2 (le_of_lt ha_pos) (by rw [ha_sq]; field_simp; nlinarith [hs_sq])
    have hn01 : ‖Z 1 - D_eps ε 0‖ = b :=
      norm_sub_vec2 (le_of_lt hb_pos) (by rw [hb_sq]; field_simp; nlinarith [hs_sq])
    have hn10 : ‖Z 0 - D_eps ε 1‖ = b :=
      norm_sub_vec2 (le_of_lt hb_pos) (by rw [hb_sq]; field_simp; nlinarith [hs_sq])
    have hn11 : ‖Z 1 - D_eps ε 1‖ = a :=
      norm_sub_vec2 (le_of_lt ha_pos) (by rw [ha_sq]; field_simp; nlinarith [hs_sq])
    have hnd01 : ‖D_eps ε 0 - D_eps ε 1‖ = 2 * c := by
      refine norm_sub_vec2 (by positivity) ?_
      rw [show (2 * c) ^ 2 = 4 * c ^ 2 by ring, hc_sq]; field_simp; nlinarith [hs_sq]
    have hval_eps : energyDistObj Z (D_eps ε) = a + b - c := by
      simp only [energyDistObj, Fin.sum_univ_two, hn00, hn01, hn10, hn11, hnd01,
        norm_sub_rev (D_eps ε 1) (D_eps ε 0), sub_self, norm_zero]; ring
    rw [hval_eps, hval_DStar]
    exact saddle_point_algebra_ineq hs_pos hs_sq hε0 hε1 ha_pos hb_pos hc_pos ha_sq hb_sq hc_sq
  refine ⟨Z, DStar, D_eps, hnc, hfix, hcluster, hstrict_eps, ?_⟩
  rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
  rintro ⟨U, hU_nhds, hU_min⟩
  rcases Metric.mem_nhds_iff.mp hU_nhds with ⟨δ, hδ_pos, hball⟩
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hdist : dist (D_eps ε) DStar < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro i; fin_cases i
    · dsimp; simp only [D_eps, DStar, Matrix.cons_val_zero]
      rw [dist_eq_norm, norm_sub_vec2 (le_of_lt hε_pos) (by ring)]; exact hε_lt_δ
    · dsimp; simp only [D_eps, DStar, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [dist_eq_norm, norm_sub_vec2 (le_of_lt hε_pos) (by ring)]; exact hε_lt_δ
  linarith [hstrict_eps ε hε_pos (min_le_left _ _), hU_min (D_eps ε) (hball hdist)]

end Papers.arxiv_2412_07335

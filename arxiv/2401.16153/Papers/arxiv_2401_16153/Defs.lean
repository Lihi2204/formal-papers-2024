module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Karagulyan, "On the best constants
   in Khintchine type inequalities for martingales", arXiv:2401.16153,
   https://arxiv.org/abs/2401.16153, DOI: https://doi.org/10.1090/proc/17420. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Core Definitions for Discrete Martingale Differences and Square Functions

This file defines the canonical probability space `[0, 1)` (`UnitIco` with Lebesgue measure
`unitIcoMeasure`), discrete partition filtrations (`DiscretePartitionFiltration`), discrete
martingale-difference systems (`DiscreteMDSystem`), the bridge to Mathlib's
`MeasureTheory.Martingale`, the Chang-Wilson-Wolff square function (`eCwwSquareFn` / `cwwSquareFn`)
and classical square function (`classicalSquareFn`), `k`-dyadic filtrations, and the best
Khintchine-type constant `A_const`.

References: Karagulyan, *On the best constants in Khintchine type inequalities for martingales*,
arXiv:2401.16153, Sections 1.1, 1.3, and 2.
-/

namespace Papers.arxiv_2401_16153

universe u

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

public section

/-! ### The canonical probability space `[0, 1)` -/

/-- The half-open unit interval `[0, 1)` as a subtype of `ℝ`. -/
abbrev UnitIco : Type := Set.Ico (0 : ℝ) 1

/-- Lebesgue measure on `[0, 1)` realized as a probability measure on `UnitIco`. -/
noncomputable def unitIcoMeasure : Measure UnitIco :=
  Measure.comap (Subtype.val : UnitIco → ℝ) volume

/-- Unfolding lemma for `unitIcoMeasure`. -/
lemma unitIcoMeasure_def :
    unitIcoMeasure = Measure.comap (Subtype.val : UnitIco → ℝ) volume := by rfl

/-- The subtype coercion `UnitIco → ℝ` is a measurable embedding. -/
lemma measurableEmbedding_unitIco_val :
    MeasurableEmbedding (Subtype.val : UnitIco → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ico

/-- Measure of a measurable subset of `UnitIco` equals the Lebesgue measure of its image. -/
lemma unitIcoMeasure_apply {s : Set UnitIco} (hs : MeasurableSet s) :
    unitIcoMeasure s = volume (Subtype.val '' s) := by
  rw [unitIcoMeasure_def]
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ measurableEmbedding_unitIco_val.measurableSet_image.mpr ht) volume hs

/-- Measure of the preimage of a measurable subset of `ℝ` under `Subtype.val : UnitIco → ℝ`. -/
lemma unitIcoMeasure_preimage {s : Set ℝ} (hs : MeasurableSet s) :
    unitIcoMeasure (Subtype.val ⁻¹' s) = volume (s ∩ Set.Ico (0 : ℝ) 1) := by
  rw [unitIcoMeasure_apply (hs.preimage measurable_subtype_coe), Subtype.image_preimage_coe,
    Set.inter_comm]

/-- Pushing `unitIcoMeasure` forward to `ℝ` gives `volume.restrict (Ico 0 1)`. -/
lemma map_val_unitIcoMeasure :
    unitIcoMeasure.map (Subtype.val : UnitIco → ℝ) = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, Measure.restrict_apply hs,
    unitIcoMeasure_preimage hs]

/-- Measure of a subinterval `[a, b) ⊆ [0, 1)` inside `UnitIco`. -/
lemma unitIcoMeasure_preimage_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitIcoMeasure (Subtype.val ⁻¹' Set.Ico a b) = ENNReal.ofReal (b - a) := by
  rw [unitIcoMeasure_preimage measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Ico ha hb), Real.volume_Ico]

/-- `unitIcoMeasure` is a probability measure on `UnitIco`. -/
instance instIsProbabilityMeasureUnitIcoMeasure : IsProbabilityMeasure unitIcoMeasure := by
  refine ⟨?_⟩
  have h : (Set.univ : Set UnitIco) = Subtype.val ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext x; simp
  rw [h, unitIcoMeasure_preimage_Ico le_rfl le_rfl]
  simp

/-- Integration against `unitIcoMeasure` equals integration on `Ico 0 1`. -/
lemma integral_unitIcoMeasure (f : ℝ → ℝ) :
    ∫ x : UnitIco, f x.1 ∂unitIcoMeasure = ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  rw [← map_val_unitIcoMeasure, measurableEmbedding_unitIco_val.integral_map]

/-- Set integration against `unitIcoMeasure` over a preimage set. -/
lemma setIntegral_unitIcoMeasure {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in (Subtype.val ⁻¹' s), f x.1 ∂unitIcoMeasure =
      ∫ x in (s ∩ Set.Ico (0 : ℝ) 1), f x := by
  rw [← integral_indicator (hs.preimage measurable_subtype_coe),
    ← integral_indicator (hs.inter measurableSet_Ico)]
  have h1 : (fun x : UnitIco ↦ (Subtype.val ⁻¹' s).indicator (fun y : UnitIco ↦ f y.1) x) =
      (fun x : UnitIco ↦ (s ∩ Set.Ico (0 : ℝ) 1).indicator f x.1) := by
    ext x
    by_cases hx : x.1 ∈ s <;> simp [hx, x.2]
  rw [h1, integral_unitIcoMeasure, ← integral_indicator measurableSet_Ico]
  congr 1
  ext x
  by_cases hA : x ∈ Set.Ico (0 : ℝ) 1 <;> by_cases hB : x ∈ s <;> simp [hA, hB]

/-- Lebesgue integral against `unitIcoMeasure` equals Lebesgue integral on `Ico 0 1`. -/
lemma lintegral_unitIcoMeasure (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : UnitIco, f x.1 ∂unitIcoMeasure = ∫⁻ x in Set.Ico (0 : ℝ) 1, f x := by
  rw [← map_val_unitIcoMeasure, measurableEmbedding_unitIco_val.lintegral_map]

/-- `eLpNorm` of a function composed with `Subtype.val : UnitIco → ℝ`. -/
lemma eLpNorm_comp_val_unitIcoMeasure {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1))) (p : ℝ≥0∞) :
    eLpNorm (fun x : UnitIco ↦ f x.1) p unitIcoMeasure =
      eLpNorm f p (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  rw [← map_val_unitIcoMeasure] at hf ⊢
  exact (eLpNorm_map_measure hf measurable_subtype_coe.aemeasurable).symm

/-! ### Discrete Partition Filtrations (Section 1.1) -/

/-- A discrete filtration of length `n` on `(X, μ)` generated by a refining sequence of
countable partitions of `X` into nonempty measurable sets, with `atoms 0 = {univ}`. -/
structure DiscretePartitionFiltration {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (n : ℕ) where
  /-- The partition at level `k`, for `0 ≤ k ≤ n`. -/
  atoms : Fin (n + 1) → Set (Set X)
  /-- The level-0 partition is the trivial partition `{X}`. -/
  atoms_zero : atoms 0 = {Set.univ}
  /-- Each partition is finite or countable. -/
  countable : ∀ k, (atoms k).Countable
  /-- Every atom in every partition is nonempty. -/
  nonempty : ∀ k, ∀ A ∈ atoms k, A.Nonempty
  /-- Every atom in every partition is measurable. -/
  measurable : ∀ k, ∀ A ∈ atoms k, MeasurableSet A
  /-- Atoms at a fixed level are pairwise disjoint. -/
  pairwiseDisjoint : ∀ k, (atoms k).PairwiseDisjoint id
  /-- Atoms at each level cover `X`. -/
  sUnion_eq_univ : ∀ k, ⋃₀ atoms k = Set.univ
  /-- Each atom at level `k + 1` is contained in a parent atom at level `k`. -/
  refines : ∀ k : Fin n, ∀ B ∈ atoms k.succ, ∃ A ∈ atoms k.castSucc, B ⊆ A

namespace DiscretePartitionFiltration

variable {X : Type u} [mX : MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Every point `x : X` belongs to a unique atom of `F.atoms k`. -/
lemma existsUnique_atom (F : DiscretePartitionFiltration μ n) (k : Fin (n + 1)) (x : X) :
    ∃! A, A ∈ F.atoms k ∧ x ∈ A := by
  have hx : x ∈ ⋃₀ F.atoms k := by rw [F.sUnion_eq_univ k]; trivial
  rcases Set.mem_sUnion.mp hx with ⟨A, hA, hxA⟩
  refine ⟨A, ⟨hA, hxA⟩, ?_⟩
  rintro B ⟨hB, hxB⟩
  by_contra hne
  exact Set.disjoint_left.mp (F.pairwiseDisjoint k hB hA hne) hxB hxA

/-- The unique atom `V_k(x) ∈ F.atoms k` containing `x`. -/
noncomputable def atomAt (F : DiscretePartitionFiltration μ n) (k : Fin (n + 1)) (x : X) :
    Set X :=
  (F.existsUnique_atom k x).choose

/-- `F.atomAt k x` belongs to `F.atoms k`. -/
lemma atomAt_mem (F : DiscretePartitionFiltration μ n) (k : Fin (n + 1)) (x : X) :
    F.atomAt k x ∈ F.atoms k :=
  (F.existsUnique_atom k x).choose_spec.1.1

/-- `x` belongs to `F.atomAt k x`. -/
lemma mem_atomAt (F : DiscretePartitionFiltration μ n) (k : Fin (n + 1)) (x : X) :
    x ∈ F.atomAt k x :=
  (F.existsUnique_atom k x).choose_spec.1.2

/-- If `x ∈ A ∈ F.atoms k`, then `F.atomAt k x = A`. -/
lemma atomAt_eq_of_mem (F : DiscretePartitionFiltration μ n) (k : Fin (n + 1))
    {A : Set X} (hA : A ∈ F.atoms k) {x : X} (hx : x ∈ A) :
    F.atomAt k x = A :=
  ((F.existsUnique_atom k x).choose_spec.2 A ⟨hA, hx⟩).symm

/-- At level `0`, `F.atomAt 0 x = univ`. -/
lemma atomAt_zero (F : DiscretePartitionFiltration μ n) (x : X) :
    F.atomAt 0 x = Set.univ := by
  apply F.atomAt_eq_of_mem 0
  · rw [F.atoms_zero]; exact Set.mem_singleton _
  · trivial

/-- Every level-`(k + 1)` atom containing `x` is contained in the level-`k` atom containing `x`. -/
lemma atomAt_succ_subset (F : DiscretePartitionFiltration μ n) (k : Fin n) (x : X) :
    F.atomAt k.succ x ⊆ F.atomAt k.castSucc x := by
  rcases F.refines k (F.atomAt k.succ x) (F.atomAt_mem k.succ x) with ⟨A, hA, hsub⟩
  have hxA : x ∈ A := hsub (F.mem_atomAt k.succ x)
  rwa [F.atomAt_eq_of_mem k.castSucc hA hxA]

/-- Monotonicity of `atomAt` in the filtration level. -/
lemma atomAt_mono (F : DiscretePartitionFiltration μ n) {i j : Fin (n + 1)} (hij : i ≤ j)
    (x : X) : F.atomAt j x ⊆ F.atomAt i x := by
  induction h : j.1 - i.1 generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; exact Subset.rfl
  | succ m ih =>
    let j' : Fin n := ⟨j.1 - 1, by omega⟩
    have hj_eq : j = j'.succ := Fin.ext (by simp [j']; omega)
    have hij' : i ≤ j'.castSucc := by
      change i.1 ≤ j'.1; simp [j']; omega
    have hsub1 : F.atomAt j x ⊆ F.atomAt j'.castSucc x := by
      rw [hj_eq]; exact F.atomAt_succ_subset j' x
    have hsub2 : F.atomAt j'.castSucc x ⊆ F.atomAt i x :=
      ih hij' (by simp [j']; omega)
    exact hsub1.trans hsub2

/-- Every atom at level `i` is the union of its sub-atoms at any finer level `j ≥ i`. -/
lemma atom_eq_sUnion_subatoms (F : DiscretePartitionFiltration μ n) {i j : Fin (n + 1)}
    (hij : i ≤ j) {A : Set X} (hA : A ∈ F.atoms i) :
    A = ⋃₀ {B ∈ F.atoms j | B ⊆ A} := by
  ext x
  constructor
  · intro hxA
    refine Set.mem_sUnion.mpr
      ⟨F.atomAt j x, ⟨F.atomAt_mem j x, ?_⟩, F.mem_atomAt j x⟩
    have h1 := F.atomAt_mono hij x
    rwa [F.atomAt_eq_of_mem i hA hxA] at h1
  · rintro ⟨B, ⟨_, hBA⟩, hxB⟩
    exact hBA hxB

/-- Every atom at level `k` is the union of its child atoms at level `k + 1`. -/
lemma atom_eq_sUnion_children (F : DiscretePartitionFiltration μ n) (k : Fin n)
    {A : Set X} (hA : A ∈ F.atoms k.castSucc) :
    A = ⋃₀ {B ∈ F.atoms k.succ | B ⊆ A} :=
  F.atom_eq_sUnion_subatoms (Fin.castSucc_le_succ k) hA

/-- The Mathlib `Filtration` generated by the discrete partitions `F.atoms k`. -/
def toFiltration (F : DiscretePartitionFiltration μ n) :
    Filtration (Fin (n + 1)) mX where
  seq k := MeasurableSpace.generateFrom (F.atoms k)
  mono' i j hij := by
    refine MeasurableSpace.generateFrom_le ?_
    intro A hA
    rw [F.atom_eq_sUnion_subatoms hij hA]
    have hcnt : {B ∈ F.atoms j | B ⊆ A}.Countable :=
      (F.countable j).mono (fun _ h ↦ h.1)
    exact MeasurableSet.sUnion hcnt
      (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom hB.1)
  le' k := MeasurableSpace.generateFrom_le (fun A hA ↦ F.measurable k A hA)

/-- A set is measurable with respect to `F.toFiltration k` iff it is a union of level-`k`
atoms. -/
lemma measurableSet_toFiltration_iff_sUnion
    (F : DiscretePartitionFiltration μ n) (k : Fin (n + 1)) {s : Set X} :
    MeasurableSet[F.toFiltration k] s ↔ ∃ C ⊆ F.atoms k, s = ⋃₀ C := by
  constructor
  · intro hs
    induction hs with
    | basic t ht =>
      exact ⟨{t}, Set.singleton_subset_iff.mpr ht, (Set.sUnion_singleton t).symm⟩
    | empty => exact ⟨∅, Set.empty_subset _, Set.sUnion_empty.symm⟩
    | compl t _ ih =>
      rcases ih with ⟨C, hC, rfl⟩
      refine ⟨F.atoms k \ C, Set.sdiff_subset, ?_⟩
      ext x
      constructor
      · intro hx
        refine Set.mem_sUnion.mpr
          ⟨F.atomAt k x, ⟨F.atomAt_mem k x, ?_⟩, F.mem_atomAt k x⟩
        intro hmem
        exact hx (Set.mem_sUnion.mpr ⟨F.atomAt k x, hmem, F.mem_atomAt k x⟩)
      · rintro ⟨A, ⟨hAk, hAnC⟩, hxA⟩ hmem
        rcases Set.mem_sUnion.mp hmem with ⟨B, hBC, hxB⟩
        have hAB : A = B := by
          by_contra hne
          exact Set.disjoint_left.mp (F.pairwiseDisjoint k hAk (hC hBC) hne) hxA hxB
        exact hAnC (hAB ▸ hBC)
    | iUnion f _ ih =>
      choose C hC hf using ih
      refine ⟨⋃ i, C i, Set.iUnion_subset hC, ?_⟩
      rw [Set.sUnion_iUnion]
      exact Set.iUnion_congr hf
  · rintro ⟨C, hC, rfl⟩
    exact MeasurableSet.sUnion ((F.countable k).mono hC)
      (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom (hC hA))

/-- A function constant on every atom of `F.atoms k` is measurable with respect to
`F.toFiltration k`. -/
lemma measurable_toFiltration_of_const_on_atom
    (F : DiscretePartitionFiltration μ n) (k : Fin (n + 1)) {f : X → ℝ}
    (hf : ∀ A ∈ F.atoms k, ∃ c : ℝ, ∀ x ∈ A, f x = c) :
    Measurable[F.toFiltration k] f := by
  intro s _
  rw [F.measurableSet_toFiltration_iff_sUnion k]
  refine ⟨{A ∈ F.atoms k | ∃ x ∈ A, f x ∈ s}, fun _ h ↦ h.1, ?_⟩
  ext x
  constructor
  · intro hfx
    exact Set.mem_sUnion.mpr
      ⟨F.atomAt k x, ⟨F.atomAt_mem k x, x, F.mem_atomAt k x, hfx⟩, F.mem_atomAt k x⟩
  · rintro ⟨A, ⟨hAk, y, hyA, hfy⟩, hxA⟩
    rcases hf A hAk with ⟨c, hc⟩
    rw [Set.mem_preimage, hc x hxA, ← hc y hyA]
    exact hfy

/-- A discrete partition filtration is `k`-dyadic if for every level `j < k`, every atom
`V ∈ F.atoms j` splits into two disjoint children `V₁, V₂ ∈ F.atoms (j + 1)` of measure
`μ V / 2` each (Sections 1.1 and 2). -/
def IsKDyadic (F : DiscretePartitionFiltration μ n) (k : ℕ) : Prop :=
  ∀ j : Fin n, j.1 < k → ∀ V ∈ F.atoms j.castSucc,
    ∃ V₁ V₂, V₁ ∈ F.atoms j.succ ∧ V₂ ∈ F.atoms j.succ ∧
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = V ∧ μ V₁ = μ V / 2 ∧ μ V₂ = μ V / 2

/-- Characterization of `IsKDyadic`. -/
lemma isKDyadic_iff (F : DiscretePartitionFiltration μ n) (k : ℕ) :
    F.IsKDyadic k ↔
      ∀ j : Fin n, j.1 < k → ∀ V ∈ F.atoms j.castSucc,
        ∃ V₁ V₂, V₁ ∈ F.atoms j.succ ∧ V₂ ∈ F.atoms j.succ ∧
          Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = V ∧ μ V₁ = μ V / 2 ∧ μ V₂ = μ V / 2 := Iff.rfl

/-- Every discrete partition filtration is `0`-dyadic. -/
lemma isKDyadic_zero (F : DiscretePartitionFiltration μ n) : F.IsKDyadic 0 := by
  intro j hj; omega

/-- `k`-dyadic implies `k'`-dyadic for `k' ≤ k`. -/
lemma IsKDyadic.mono {F : DiscretePartitionFiltration μ n} {k₁ k₂ : ℕ}
    (h : F.IsKDyadic k₂) (hk : k₁ ≤ k₂) : F.IsKDyadic k₁ :=
  fun j hj ↦ h j (lt_of_lt_of_le hj hk)

/-- A discrete partition filtration is dyadic if it is `n`-dyadic. -/
def IsDyadic (F : DiscretePartitionFiltration μ n) : Prop :=
  F.IsKDyadic n

/-- Characterization of `IsDyadic`. -/
lemma isDyadic_iff (F : DiscretePartitionFiltration μ n) :
    F.IsDyadic ↔ F.IsKDyadic n := Iff.rfl

/-- In a `k`-dyadic filtration on a probability space, every atom at level `j ≤ k` has
measure `2⁻ʲ`. -/
lemma IsKDyadic.measure_atom_eq_inv_two_pow [IsProbabilityMeasure μ]
    {F : DiscretePartitionFiltration μ n} {k : ℕ} (hF : F.IsKDyadic k)
    (j : Fin (n + 1)) (hj : j.1 ≤ k) {A : Set X} (hA : A ∈ F.atoms j) :
    μ A = (2 : ℝ≥0∞)⁻¹ ^ j.1 := by
  revert A hj hA
  refine Fin.induction ?_ ?_ j
  · intro _ A hA
    rw [F.atoms_zero, Set.mem_singleton_iff] at hA
    subst hA
    simp [measure_univ]
  · intro m ih hms A hA
    rcases F.refines m A hA with ⟨V, hV, hAV⟩
    rcases hF m (by simpa using hms) V hV with ⟨V₁, V₂, hV₁, hV₂, _, hunion, hμ₁, hμ₂⟩
    have hV_meas : μ V = (2 : ℝ≥0∞)⁻¹ ^ m.1 := ih (by simp at hms ⊢; omega) hV
    rcases F.nonempty m.succ A hA with ⟨x, hxA⟩
    have hxV : x ∈ V := hAV hxA
    rw [← hunion] at hxV
    rcases hxV with hx₁ | hx₂
    · have hEq : A = V₁ := by
        by_contra hne
        exact Set.disjoint_left.mp (F.pairwiseDisjoint m.succ hA hV₁ hne) hxA hx₁
      rw [hEq, hμ₁, hV_meas, Fin.val_succ, pow_succ, ENNReal.div_eq_inv_mul, mul_comm]
    · have hEq : A = V₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (F.pairwiseDisjoint m.succ hA hV₂ hne) hxA hx₂
      rw [hEq, hμ₂, hV_meas, Fin.val_succ, pow_succ, ENNReal.div_eq_inv_mul, mul_comm]

/-- In a `k`-dyadic filtration on a probability space, every atom at level `j ≤ k` has
positive measure. -/
lemma IsKDyadic.measure_atom_pos [IsProbabilityMeasure μ]
    {F : DiscretePartitionFiltration μ n} {k : ℕ} (hF : F.IsKDyadic k)
    (j : Fin (n + 1)) (hj : j.1 ≤ k) {A : Set X} (hA : A ∈ F.atoms j) :
    0 < μ A := by
  rw [hF.measure_atom_eq_inv_two_pow j hj hA]
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _

end DiscretePartitionFiltration

/-! ### Discrete Martingale-Difference Systems (Sections 1.1 and 2) -/

/-- A discrete martingale-difference system (MD-system) `d = {d_1, ..., d_n | D_1, ..., D_n}`
on a measure space `(X, μ)`: each `d_k` is constant on atoms of `D_k`, integrable, and has
zero integral over every parent atom `V ∈ D_{k-1}` (equation `(1.2)`). -/
structure DiscreteMDSystem {X : Type u} [MeasurableSpace X] (μ : Measure X) (n : ℕ) where
  /-- The underlying discrete partition filtration `D_0, ..., D_n`. -/
  filt : DiscretePartitionFiltration μ n
  /-- The martingale-difference sequence `d_1, ..., d_n` (0-indexed as `Fin n`). -/
  diff : Fin n → X → ℝ
  /-- `d_k` is constant on every atom of `D_k`. -/
  const_on_atom : ∀ k : Fin n, ∀ B ∈ filt.atoms k.succ, ∃ c : ℝ, ∀ x ∈ B, diff k x = c
  /-- Each `d_k` is integrable with respect to `μ`. -/
  integrable : ∀ k : Fin n, Integrable (diff k) μ
  /-- Martingale-difference property: `∫_V d_k = 0` for every `V ∈ D_{k-1}`. -/
  integral_zero : ∀ k : Fin n, ∀ V ∈ filt.atoms k.castSucc, ∫ x in V, diff k x ∂μ = 0

namespace DiscreteMDSystem

variable {X : Type u} [mX : MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Each `d_k` is measurable with respect to `d.filt.toFiltration k.succ`. -/
lemma measurable_diff_toFiltration (d : DiscreteMDSystem μ n) (k : Fin n) :
    Measurable[d.filt.toFiltration k.succ] (d.diff k) :=
  d.filt.measurable_toFiltration_of_const_on_atom k.succ (d.const_on_atom k)

/-- Each `d_k` is measurable on `X`. -/
lemma measurable_diff (d : DiscreteMDSystem μ n) (k : Fin n) : Measurable (d.diff k) :=
  (d.measurable_diff_toFiltration k).mono (d.filt.toFiltration.le k.succ) le_rfl

/-- Each `d_k` is strongly measurable on `X`. -/
lemma stronglyMeasurable_diff (d : DiscreteMDSystem μ n) (k : Fin n) :
    StronglyMeasurable (d.diff k) :=
  (d.measurable_diff k).stronglyMeasurable

/-- The total martingale sum `∑_{k=1}^n d_k`. -/
def sumDiff (d : DiscreteMDSystem μ n) (x : X) : ℝ :=
  ∑ k : Fin n, d.diff k x

/-- Unfolding lemma for `sumDiff`. -/
@[simp]
lemma sumDiff_apply (d : DiscreteMDSystem μ n) (x : X) :
    d.sumDiff x = ∑ k : Fin n, d.diff k x := by rfl

/-- `sumDiff` is measurable. -/
lemma measurable_sumDiff (d : DiscreteMDSystem μ n) : Measurable d.sumDiff :=
  Finset.measurable_sum _ (fun k _ ↦ d.measurable_diff k)

/-- `sumDiff` is integrable. -/
lemma integrable_sumDiff (d : DiscreteMDSystem μ n) : Integrable d.sumDiff μ := by
  have h : ∀ s : Finset (Fin n), Integrable (fun x ↦ ∑ k ∈ s, d.diff k x) μ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact (d.integrable a).add ih
  exact h Finset.univ

/-- The `k`-th partial sum `f_k = ∑_{j < k} d_j` for `0 ≤ k ≤ n`. -/
def partialSum (d : DiscreteMDSystem μ n) (k : Fin (n + 1)) (x : X) : ℝ :=
  ∑ j : Fin n with j.1 < k.1, d.diff j x

/-- Unfolding lemma for `partialSum`. -/
@[simp]
lemma partialSum_apply (d : DiscreteMDSystem μ n) (k : Fin (n + 1)) (x : X) :
    d.partialSum k x = ∑ j : Fin n with j.1 < k.1, d.diff j x := by rfl

/-- The `0`-th partial sum is `0`. -/
lemma partialSum_zero (d : DiscreteMDSystem μ n) (x : X) : d.partialSum 0 x = 0 := by
  simp [partialSum_apply]

/-- The `n`-th partial sum equals `sumDiff`. -/
lemma partialSum_last (d : DiscreteMDSystem μ n) (x : X) :
    d.partialSum (Fin.last n) x = d.sumDiff x := by
  simp only [partialSum_apply, sumDiff_apply, Fin.val_last]
  congr 1
  ext j
  simp

/-- The integral of `d_j` over any `F_i`-measurable set vanishes whenever `i ≤ j`. -/
lemma setIntegral_diff_eq_zero_of_le (d : DiscreteMDSystem μ n) {i : Fin (n + 1)}
    {j : Fin n} (hij : i.1 ≤ j.1) {s : Set X} (hs : MeasurableSet[d.filt.toFiltration i] s) :
    ∫ x in s, d.diff j x ∂μ = 0 := by
  have hsj : MeasurableSet[d.filt.toFiltration j.castSucc] s :=
    d.filt.toFiltration.mono (show i ≤ j.castSucc from hij) s hs
  rcases (d.filt.measurableSet_toFiltration_iff_sUnion j.castSucc).mp hsj with ⟨C, hC, rfl⟩
  have hcnt : C.Countable := (d.filt.countable j.castSucc).mono hC
  have hmeas : ∀ A ∈ C, MeasurableSet A := fun A hA ↦ d.filt.measurable j.castSucc A (hC hA)
  have hdisj : C.PairwiseDisjoint id := (d.filt.pairwiseDisjoint j.castSucc).subset hC
  have : Countable C := hcnt.to_subtype
  have hsU : ⋃₀ C = ⋃ A : C, (A : Set X) := Set.sUnion_eq_iUnion
  rw [hsU, integral_iUnion (s := fun A : C ↦ (A : Set X))
    (fun A ↦ hmeas A.1 A.2)
    (fun A B hAB ↦ hdisj A.2 B.2 (Subtype.coe_ne_coe.mpr hAB))
    (d.integrable j).integrableOn]
  simp [d.integral_zero j _ (hC _)]

omit mX in
private lemma stronglyMeasurable_finset_sum_fun {m : MeasurableSpace X} {ι : Type*}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact stronglyMeasurable_const
  | cons a s ha ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    simp_rw [Finset.sum_cons]
    exact h1.add h2

private lemma integrable_finset_sum_fun {ι : Type*} {ν : Measure X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

private lemma integral_finset_sum_fun {ι : Type*} {ν : Measure X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, (∑ i ∈ s, f i x) ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) ν :=
      integrable_finset_sum_fun s (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    simp only [Finset.sum_cons]
    rw [integral_add h1 h2, ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))]

/-- Bridge to Mathlib's `MeasureTheory.Martingale`: the partial sums `d.partialSum` form a
martingale with respect to `d.filt.toFiltration` and `μ`. -/
theorem martingale_partialSum [IsProbabilityMeasure μ] (d : DiscreteMDSystem μ n) :
    Martingale d.partialSum d.filt.toFiltration μ := by
  refine ⟨?_, ?_⟩
  · intro k
    refine stronglyMeasurable_finset_sum_fun _ (fun j hj ↦ ?_)
    have hjk : j.succ ≤ k := by
      rw [Finset.mem_filter] at hj
      exact Nat.succ_le_of_lt hj.2
    exact ((d.measurable_diff_toFiltration j).mono
      (d.filt.toFiltration.mono hjk) le_rfl).stronglyMeasurable
  · intro i j hij
    have hle := d.filt.toFiltration.le i
    have : SigmaFinite (μ.trim hle) := inferInstance
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle
      (integrable_finset_sum_fun _ (fun m _ ↦ d.integrable m))
      (fun s _ _ ↦ (integrable_finset_sum_fun _ (fun m _ ↦ d.integrable m)).integrableOn)
      ?_ ?_).symm
    · intro s hs _
      change ∫ x in s, (∑ m : Fin n with m.1 < i.1, d.diff m x) ∂μ =
        ∫ x in s, (∑ m : Fin n with m.1 < j.1, d.diff m x) ∂μ
      rw [integral_finset_sum_fun _ (fun m _ ↦ (d.integrable m).integrableOn),
        integral_finset_sum_fun _ (fun m _ ↦ (d.integrable m).integrableOn)]
      have hsub : (Finset.univ.filter fun m : Fin n ↦ m.1 < i.1) ⊆
          (Finset.univ.filter fun m : Fin n ↦ m.1 < j.1) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact lt_of_lt_of_le hm hij
      rw [← Finset.sum_subset hsub]
      intro m _ hmi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmi
      exact d.setIntegral_diff_eq_zero_of_le hmi hs
    · exact (stronglyMeasurable_finset_sum_fun _ (fun m hm ↦ by
        rw [Finset.mem_filter] at hm
        have hmi : m.succ ≤ i := Nat.succ_le_of_lt hm.2
        exact ((d.measurable_diff_toFiltration m).mono
          (d.filt.toFiltration.mono hmi) le_rfl).stronglyMeasurable)).aestronglyMeasurable

/-! ### Square functions (Equations `(1.3)` and `(1.4)`) -/

/-- The `k`-th Chang-Wilson-Wolff step envelope
`D_k(x) = ∑_{V ∈ D_{k-1}} ‖1_V d_k‖_∞ · 1_V(x)` in `ℝ≥0∞`. -/
noncomputable def eStepMax (d : DiscreteMDSystem μ n) (k : Fin n) (x : X) : ℝ≥0∞ :=
  eLpNorm ((d.filt.atomAt k.castSucc x).indicator (d.diff k)) ∞ μ

/-- Unfolding lemma for `eStepMax`. -/
lemma eStepMax_def (d : DiscreteMDSystem μ n) (k : Fin n) (x : X) :
    d.eStepMax k x = eLpNorm ((d.filt.atomAt k.castSucc x).indicator (d.diff k)) ∞ μ := by rfl

/-- On any atom `V ∈ D_{k-1}`, `eStepMax d k x` is constant and equals `‖1_V d_k‖_∞`. -/
lemma eStepMax_eq_of_mem (d : DiscreteMDSystem μ n) (k : Fin n) {V : Set X}
    (hV : V ∈ d.filt.atoms k.castSucc) {x : X} (hx : x ∈ V) :
    d.eStepMax k x = eLpNorm (V.indicator (d.diff k)) ∞ μ := by
  rw [eStepMax_def, d.filt.atomAt_eq_of_mem k.castSucc hV hx]

/-- `eStepMax d k` is measurable. -/
lemma measurable_eStepMax (d : DiscreteMDSystem μ n) (k : Fin n) :
    Measurable (d.eStepMax k) := by
  have hm : Measurable[d.filt.toFiltration k.castSucc] (d.eStepMax k) := by
    intro s _
    rw [d.filt.measurableSet_toFiltration_iff_sUnion k.castSucc]
    refine ⟨{V ∈ d.filt.atoms k.castSucc | eLpNorm (V.indicator (d.diff k)) ∞ μ ∈ s},
      fun _ h ↦ h.1, ?_⟩
    ext x
    constructor
    · intro hx
      refine Set.mem_sUnion.mpr ⟨d.filt.atomAt k.castSucc x, ⟨d.filt.atomAt_mem k.castSucc x, ?_⟩,
        d.filt.mem_atomAt k.castSucc x⟩
      rwa [← d.eStepMax_eq_of_mem k (d.filt.atomAt_mem k.castSucc x)
        (d.filt.mem_atomAt k.castSucc x)]
    · rintro ⟨V, ⟨hV, hVs⟩, hxV⟩
      rw [Set.mem_preimage, d.eStepMax_eq_of_mem k hV hxV]
      exact hVs
  exact hm.mono (d.filt.toFiltration.le k.castSucc) le_rfl

/-- The Chang-Wilson-Wolff square function `S_CWW(d)(x) = (∑_{k=1}^n D_k(x)^2)^{1/2}` in `ℝ≥0∞`
(equation `(1.3)`). -/
noncomputable def eCwwSquareFn (d : DiscreteMDSystem μ n) (x : X) : ℝ≥0∞ :=
  (∑ k : Fin n, (d.eStepMax k x) ^ 2) ^ (1 / 2 : ℝ)

/-- Unfolding lemma for `eCwwSquareFn`. -/
lemma eCwwSquareFn_def (d : DiscreteMDSystem μ n) (x : X) :
    d.eCwwSquareFn x = (∑ k : Fin n, (d.eStepMax k x) ^ 2) ^ (1 / 2 : ℝ) := by rfl

/-- Real-valued Chang-Wilson-Wolff square function `S_CWW(d)(x)`. -/
noncomputable def cwwSquareFn (d : DiscreteMDSystem μ n) (x : X) : ℝ :=
  (d.eCwwSquareFn x).toReal

/-- Unfolding lemma for `cwwSquareFn`. -/
lemma cwwSquareFn_def (d : DiscreteMDSystem μ n) (x : X) :
    d.cwwSquareFn x = (d.eCwwSquareFn x).toReal := by rfl

/-- The classical martingale square function `S(d)(x) = (∑_{k=1}^n |d_k(x)|^2)^{1/2}`
(equation `(1.4)`). -/
noncomputable def classicalSquareFn (d : DiscreteMDSystem μ n) (x : X) : ℝ :=
  Real.sqrt (∑ k : Fin n, (d.diff k x) ^ 2)

/-- Unfolding lemma for `classicalSquareFn`. -/
lemma classicalSquareFn_def (d : DiscreteMDSystem μ n) (x : X) :
    d.classicalSquareFn x = Real.sqrt (∑ k : Fin n, (d.diff k x) ^ 2) := by rfl

/-- The `L^∞` norm `‖S_CWW(d)‖_∞` in `ℝ≥0∞`. -/
noncomputable def eSquareFnSup (d : DiscreteMDSystem μ n) : ℝ≥0∞ :=
  essSup d.eCwwSquareFn μ

/-- Unfolding lemma for `eSquareFnSup`. -/
lemma eSquareFnSup_def (d : DiscreteMDSystem μ n) :
    d.eSquareFnSup = essSup d.eCwwSquareFn μ := by rfl

/-- The real-valued `L^∞` norm `‖S_CWW(d)‖_∞`. -/
noncomputable def squareFnSup (d : DiscreteMDSystem μ n) : ℝ :=
  d.eSquareFnSup.toReal

/-- Unfolding lemma for `squareFnSup`. -/
lemma squareFnSup_def (d : DiscreteMDSystem μ n) :
    d.squareFnSup = d.eSquareFnSup.toReal := by rfl

/-- Pointwise a.e. bound `|d_k(x)| ≤ D_k(x)` in `ℝ≥0∞`. -/
lemma abs_diff_le_eStepMax_ae (d : DiscreteMDSystem μ n) (k : Fin n) :
    ∀ᵐ x ∂μ, ENNReal.ofReal |d.diff k x| ≤ d.eStepMax k x := by
  have hcnt : (d.filt.atoms k.castSucc).Countable := d.filt.countable k.castSucc
  have : Countable (d.filt.atoms k.castSucc) := hcnt.to_subtype
  have hall : ∀ V : d.filt.atoms k.castSucc,
      ∀ᵐ x ∂μ, x ∈ V.1 → ENNReal.ofReal |d.diff k x| ≤ d.eStepMax k x := by
    intro V
    have hsm : AEStronglyMeasurable (V.1.indicator (d.diff k)) μ :=
      ((d.stronglyMeasurable_diff k).indicator
        (d.filt.measurable k.castSucc V.1 V.2)).aestronglyMeasurable
    filter_upwards [ae_le_eLpNormEssSup (f := V.1.indicator (d.diff k)) (μ := μ)] with x hx hxV
    rw [d.eStepMax_eq_of_mem k V.2 hxV, eLpNorm_exponent_top hsm]
    simpa [Set.indicator_of_mem hxV, Real.eNorm_eq_ofReal_abs] using hx
  filter_upwards [ae_all_iff.mpr hall] with x hx
  exact hx ⟨d.filt.atomAt k.castSucc x, d.filt.atomAt_mem k.castSucc x⟩
    (d.filt.mem_atomAt k.castSucc x)

/-- Pointwise a.e. comparison `S(d)(x) ≤ S_CWW(d)(x)` (Section 1.1). -/
lemma classicalSquareFn_le_cwwSquareFn_ae (d : DiscreteMDSystem μ n) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (d.classicalSquareFn x) ≤ d.eCwwSquareFn x := by
  filter_upwards [ae_all_iff.mpr (fun k ↦ d.abs_diff_le_eStepMax_ae k)] with x hx
  rw [classicalSquareFn_def, eCwwSquareFn_def, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun k _ ↦ sq_nonneg _)) (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  have hsq : ENNReal.ofReal (d.diff k x ^ 2) = (ENNReal.ofReal |d.diff k x|) ^ 2 := by
    rw [sq, sq, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self]
  rw [hsq]
  exact pow_le_pow_left' (hx k) 2

/-- For a dyadic MD-system on a probability space, `D_k(x) = |d_k(x)|` everywhere. -/
lemma eStepMax_eq_abs_diff_of_dyadic [IsProbabilityMeasure μ] (d : DiscreteMDSystem μ n)
    (hdyad : d.filt.IsDyadic) (k : Fin n) (x : X) :
    d.eStepMax k x = ENNReal.ofReal |d.diff k x| := by
  set V := d.filt.atomAt k.castSucc x
  have hV : V ∈ d.filt.atoms k.castSucc := d.filt.atomAt_mem k.castSucc x
  have hxV : x ∈ V := d.filt.mem_atomAt k.castSucc x
  rcases hdyad k k.2 V hV with ⟨V₁, V₂, hV₁, hV₂, hdisj, hunion, hμ₁, hμ₂⟩
  rcases d.const_on_atom k V₁ hV₁ with ⟨c₁, hc₁⟩
  rcases d.const_on_atom k V₂ hV₂ with ⟨c₂, hc₂⟩
  have hμ₁_pos : 0 < μ V₁ := hdyad.measure_atom_pos k.succ (by omega) hV₁
  have hsum_zero : c₁ + c₂ = 0 := by
    have h0 := d.integral_zero k V hV
    rw [← hunion, setIntegral_union hdisj (d.filt.measurable k.succ V₂ hV₂)
      (d.integrable k).integrableOn (d.integrable k).integrableOn,
      setIntegral_congr_fun (d.filt.measurable k.succ V₁ hV₁) hc₁,
      setIntegral_congr_fun (d.filt.measurable k.succ V₂ hV₂) hc₂,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Measure.real_def, Measure.real_def, hμ₁, hμ₂] at h0
    have hpos : 0 < (μ V / 2).toReal := by
      refine ENNReal.toReal_pos ?_ (ENNReal.div_ne_top (measure_ne_top μ V) (by norm_num))
      rw [← hμ₁]; exact hμ₁_pos.ne'
    have hmul : (μ V / 2).toReal * (c₁ + c₂) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
  have habs_eq : |c₁| = |c₂| := by
    have : c₂ = -c₁ := by linarith
    rw [this, abs_neg]
  have hconst_abs : ∀ y ∈ V, |d.diff k y| = |c₁| := by
    intro y hy
    rw [← hunion] at hy
    rcases hy with hy₁ | hy₂
    · rw [hc₁ y hy₁]
    · rw [hc₂ y hy₂, habs_eq]
  have hsm : AEStronglyMeasurable (V.indicator (d.diff k)) μ :=
    ((d.stronglyMeasurable_diff k).indicator
      (d.filt.measurable k.castSucc V hV)).aestronglyMeasurable
  rw [d.eStepMax_eq_of_mem k hV hxV, eLpNorm_exponent_top hsm, hconst_abs x hxV]
  apply le_antisymm
  · refine eLpNormEssSup_le_of_ae_bound (C := |c₁|) ?_
    filter_upwards with y
    by_cases hy : y ∈ V
    · simp [Set.indicator_of_mem hy, hconst_abs y hy]
    · simp [Set.indicator_of_notMem hy, abs_nonneg]
  · refine le_of_forall_lt_imp_le_of_dense (fun a ha ↦ ?_)
    by_contra hlt
    push Not at hlt
    have hae : ∀ᵐ y ∂μ, ‖V.indicator (d.diff k) y‖ₑ ≤ eLpNormEssSup (V.indicator (d.diff k)) μ :=
      ae_le_eLpNormEssSup
    have hzero : μ {y | ¬ ‖V.indicator (d.diff k) y‖ₑ ≤
        eLpNormEssSup (V.indicator (d.diff k)) μ} = 0 := hae
    have hsub : V₁ ⊆ {y | ¬ ‖V.indicator (d.diff k) y‖ₑ ≤
        eLpNormEssSup (V.indicator (d.diff k)) μ} := by
      intro y hy₁
      have hyV : y ∈ V := hunion ▸ Or.inl hy₁
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hyV, Real.eNorm_eq_ofReal_abs,
        hc₁ y hy₁, not_le]
      exact lt_trans hlt ha
    have : μ V₁ ≤ 0 := hzero ▸ measure_mono hsub
    exact hμ₁_pos.not_ge this

/-- For a dyadic MD-system on a probability space, `S_CWW(d)(x) = S(d)(x)` everywhere. -/
lemma cwwSquareFn_eq_classicalSquareFn_of_dyadic [IsProbabilityMeasure μ]
    (d : DiscreteMDSystem μ n) (hdyad : d.filt.IsDyadic) (x : X) :
    d.cwwSquareFn x = d.classicalSquareFn x := by
  rw [cwwSquareFn_def, eCwwSquareFn_def, classicalSquareFn_def, Real.sqrt_eq_rpow]
  have hterm : ∀ k : Fin n, (d.eStepMax k x) ^ 2 = ENNReal.ofReal (d.diff k x ^ 2) := by
    intro k
    rw [d.eStepMax_eq_abs_diff_of_dyadic hdyad k x, sq, ← ENNReal.ofReal_mul (abs_nonneg _),
      abs_mul_abs_self, sq]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun k _ ↦ sq_nonneg _)) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (Finset.sum_nonneg (fun k _ ↦ sq_nonneg _)) _)]

/-- Pointwise bound `D_k(x) ≤ S_CWW(d)(x)`. -/
lemma eStepMax_le_eCwwSquareFn (d : DiscreteMDSystem μ n) (k : Fin n) (x : X) :
    d.eStepMax k x ≤ d.eCwwSquareFn x := by
  rw [eCwwSquareFn_def]
  have h1 : (d.eStepMax k x) ^ 2 ≤ ∑ j : Fin n, (d.eStepMax j x) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ (d.eStepMax j x) ^ 2) (fun _ _ ↦ zero_le)
      (Finset.mem_univ k)
  have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h2
  simpa using h2

/-- Pointwise a.e. bound `|d_k(x)| ≤ ‖S_CWW(d)‖_∞` when `‖S_CWW(d)‖_∞ < ∞`. -/
lemma abs_diff_le_squareFnSup_ae (d : DiscreteMDSystem μ n) (hfin : d.eSquareFnSup ≠ ∞)
    (k : Fin n) : ∀ᵐ x ∂μ, |d.diff k x| ≤ d.squareFnSup := by
  filter_upwards [d.abs_diff_le_eStepMax_ae k, ae_le_essSup (f := d.eCwwSquareFn) (μ := μ)] with
    x hx1 hx2
  have hle : ENNReal.ofReal |d.diff k x| ≤ ENNReal.ofReal d.squareFnSup := by
    rw [squareFnSup_def, ENNReal.ofReal_toReal hfin]
    exact hx1.trans ((d.eStepMax_le_eCwwSquareFn k x).trans hx2)
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

/-- Pointwise a.e. bound `|∑ d_k(x)| ≤ n * ‖S_CWW(d)‖_∞` when `‖S_CWW(d)‖_∞ < ∞`. -/
lemma abs_sumDiff_le_mul_squareFnSup_ae (d : DiscreteMDSystem μ n) (hfin : d.eSquareFnSup ≠ ∞) :
    ∀ᵐ x ∂μ, |d.sumDiff x| ≤ (n : ℝ) * d.squareFnSup := by
  filter_upwards [ae_all_iff.mpr (fun k ↦ d.abs_diff_le_squareFnSup_ae hfin k)] with x hx
  rw [sumDiff_apply]
  calc |∑ k : Fin n, d.diff k x|
      ≤ ∑ k : Fin n, |d.diff k x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, d.squareFnSup := Finset.sum_le_sum (fun k _ ↦ hx k)
    _ = (n : ℝ) * d.squareFnSup := by simp

/-- The `L^p` norm `‖∑_{k=1}^n d_k‖_p` of a discrete MD-system. -/
noncomputable def lpNorm (d : DiscreteMDSystem μ n) (p : ℝ) : ℝ :=
  (eLpNorm d.sumDiff (ENNReal.ofReal p) μ).toReal

/-- Unfolding lemma for `lpNorm`. -/
lemma lpNorm_def (d : DiscreteMDSystem μ n) (p : ℝ) :
    d.lpNorm p = (eLpNorm d.sumDiff (ENNReal.ofReal p) μ).toReal := by rfl

/-- `lpNorm` is always nonnegative. -/
lemma lpNorm_nonneg (d : DiscreteMDSystem μ n) (p : ℝ) : 0 ≤ d.lpNorm p :=
  ENNReal.toReal_nonneg

/-- `eLpNorm` of `sumDiff` is bounded by `n * ‖S_CWW(d)‖_∞` on a probability space. -/
lemma eLpNorm_sumDiff_le_mul_eSquareFnSup [IsProbabilityMeasure μ] (d : DiscreteMDSystem μ n)
    (hfin : d.eSquareFnSup ≠ ∞) {p : ℝ} (hp : 0 < p) :
    eLpNorm d.sumDiff (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ((n : ℝ) * d.squareFnSup) := by
  have hnn : 0 ≤ (n : ℝ) * d.squareFnSup := mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
  have hsm : AEStronglyMeasurable d.sumDiff μ := d.measurable_sumDiff.aestronglyMeasurable
  calc eLpNorm d.sumDiff (ENNReal.ofReal p) μ
      ≤ eLpNorm (fun _ : X ↦ (n : ℝ) * d.squareFnSup) (ENNReal.ofReal p) μ := by
        refine eLpNorm_mono_ae hsm ?_
        filter_upwards [d.abs_sumDiff_le_mul_squareFnSup_ae hfin] with x hx
        rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
        exact hx
    _ = ENNReal.ofReal ((n : ℝ) * d.squareFnSup) := by
        rw [eLpNorm_const ((n : ℝ) * d.squareFnSup) (ENNReal.ofReal_pos.mpr hp).ne'
          (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one,
          Real.eNorm_eq_ofReal hnn]

/-- A discrete MD-system is non-trivial if `0 < ‖S_CWW(d)‖_∞ < ∞`. -/
def Nontrivial (d : DiscreteMDSystem μ n) : Prop :=
  0 < d.eSquareFnSup ∧ d.eSquareFnSup ≠ ∞

/-- Characterization of `Nontrivial`. -/
lemma nontrivial_iff (d : DiscreteMDSystem μ n) :
    d.Nontrivial ↔ 0 < d.eSquareFnSup ∧ d.eSquareFnSup ≠ ∞ := Iff.rfl

/-- For a non-trivial MD-system, `0 < d.squareFnSup`. -/
lemma Nontrivial.squareFnSup_pos {d : DiscreteMDSystem μ n} (hd : d.Nontrivial) :
    0 < d.squareFnSup :=
  ENNReal.toReal_pos hd.1.ne' hd.2

/-- The Khintchine ratio `U(d) = ‖∑ d_k‖_p / ‖S_CWW(d)‖_∞` (equation `(2.2)`). -/
noncomputable def ratio (p : ℝ) (d : DiscreteMDSystem μ n) : ℝ :=
  d.lpNorm p / d.squareFnSup

/-- Unfolding lemma for `ratio`. -/
lemma ratio_def (p : ℝ) (d : DiscreteMDSystem μ n) :
    d.ratio p = d.lpNorm p / d.squareFnSup := by rfl

/-- `ratio` is always nonnegative. -/
lemma ratio_nonneg (p : ℝ) (d : DiscreteMDSystem μ n) : 0 ≤ d.ratio p :=
  div_nonneg (d.lpNorm_nonneg p) ENNReal.toReal_nonneg

/-- Uniform upper bound `U(d) ≤ n` for any non-trivial MD-system of length `n`. -/
lemma ratio_le_length [IsProbabilityMeasure μ] {d : DiscreteMDSystem μ n}
    (hd : d.Nontrivial) {p : ℝ} (hp : 0 < p) :
    d.ratio p ≤ (n : ℝ) := by
  rw [ratio_def, div_le_iff₀ hd.squareFnSup_pos, lpNorm_def]
  have h := d.eLpNorm_sumDiff_le_mul_eSquareFnSup hd.2 hp
  have hnn : 0 ≤ (n : ℝ) * d.squareFnSup := mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hnn] at htoReal

/-- When `d.eSquareFnSup = 0`, `d.sumDiff = 0` a.e. -/
lemma sumDiff_ae_eq_zero_of_eSquareFnSup_eq_zero (d : DiscreteMDSystem μ n)
    (h0 : d.eSquareFnSup = 0) : d.sumDiff =ᵐ[μ] 0 := by
  have hfin : d.eSquareFnSup ≠ ∞ := by rw [h0]; exact ENNReal.zero_ne_top
  filter_upwards [d.abs_sumDiff_le_mul_squareFnSup_ae hfin] with x hx
  have hs0 : d.squareFnSup = 0 := by rw [squareFnSup_def, h0]; simp
  rw [hs0, mul_zero] at hx
  exact abs_nonpos_iff.mp hx

end DiscreteMDSystem

/-! ### Best Khintchine Constants `A_{p,n}` (Section 1.3 & Section 2) -/

/-- The supremum `A_{p,n}(P)` of `U(d)` over all non-trivial length-`n` discrete MD-systems
on probability spaces in universe `u` satisfying a predicate `P`. -/
noncomputable def A_const_prop (n : ℕ)
    (P : ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X}, DiscreteMDSystem μ n → Prop)
    (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
    (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
    P d ∧ d.Nontrivial ∧ r = d.ratio p}

/-- Unfolding lemma for `A_const_prop`. -/
lemma A_const_prop_def (n : ℕ)
    (P : ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X}, DiscreteMDSystem μ n → Prop)
    (p : ℝ) :
    A_const_prop.{u} n P p =
      sSup {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
        P d ∧ d.Nontrivial ∧ r = d.ratio p} := by rfl

/-- The unrestricted best constant `A_{p,n}` over all non-trivial discrete MD-systems of
length `n` on probability spaces in universe `u` (equation `(1.10)`). -/
noncomputable def A_const (p : ℝ) (n : ℕ) : ℝ :=
  A_const_prop.{u} n (fun _ ↦ True) p

/-- Unfolding lemma for `A_const`. -/
lemma A_const_def (p : ℝ) (n : ℕ) :
    A_const.{u} p n = sSup {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
      d.Nontrivial ∧ r = d.ratio p} := by
  unfold A_const A_const_prop
  congr 1; ext r; simp

/-- The set of ratios in `A_const_prop` is bounded above by `n` for any `p > 0`. -/
lemma bddAbove_ratios_prop (n : ℕ)
    (P : ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X}, DiscreteMDSystem μ n → Prop)
    {p : ℝ} (hp : 0 < p) :
    BddAbove {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
      P d ∧ d.Nontrivial ∧ r = d.ratio p} := by
  refine ⟨(n : ℝ), ?_⟩
  rintro r ⟨X, _, μ, _, d, _, hd, rfl⟩
  exact d.ratio_le_length hd hp

/-- Every non-trivial MD-system satisfies `U(d) ≤ A_{p,n}` for `p > 0`. -/
lemma ratio_le_A_const {X : Type u} [mX : MeasurableSpace X] {μ : Measure X}
    [hμ : IsProbabilityMeasure μ] {n : ℕ} {d : DiscreteMDSystem μ n} (hd : d.Nontrivial)
    {p : ℝ} (hp : 0 < p) :
    d.ratio p ≤ A_const.{u} p n := by
  rw [A_const_def]
  have hbdd : BddAbove {r : ℝ | ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y)
      (_ : IsProbabilityMeasure ν) (d' : DiscreteMDSystem ν n),
      d'.Nontrivial ∧ r = d'.ratio p} := by
    refine ⟨(n : ℝ), ?_⟩
    rintro r ⟨_, _, _, _, d', hd', rfl⟩
    exact d'.ratio_le_length hd' hp
  exact le_csSup hbdd ⟨X, mX, μ, hμ, d, hd, rfl⟩

/-- Clamp an index in `Fin (n + 2)` to `Fin (n + 1)` by capping at `Fin.last n`. -/
private def clampFin {n : ℕ} (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.1 ≤ n then ⟨k.1, Nat.lt_succ_of_le h⟩ else Fin.last n

/-- Pad a length-`n` discrete partition filtration by repeating the finest partition once. -/
def DiscretePartitionFiltration.padLast {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (F : DiscretePartitionFiltration μ n) : DiscretePartitionFiltration μ (n + 1) where
  atoms k := F.atoms (clampFin k)
  atoms_zero := by
    have : clampFin (0 : Fin (n + 2)) = 0 := by ext; simp [clampFin]
    rw [this, F.atoms_zero]
  countable k := F.countable (clampFin k)
  nonempty k := F.nonempty (clampFin k)
  measurable k := F.measurable (clampFin k)
  pairwiseDisjoint k := F.pairwiseDisjoint (clampFin k)
  sUnion_eq_univ k := F.sUnion_eq_univ (clampFin k)
  refines k B hB := by
    by_cases hk : k.1 < n
    · have h1 : clampFin k.succ = (⟨k.1, hk⟩ : Fin n).succ := by
        ext; simp [clampFin, show k.1 + 1 ≤ n by omega]
      have h2 : clampFin k.castSucc = (⟨k.1, hk⟩ : Fin n).castSucc := by
        ext; simp [clampFin, Nat.le_of_lt hk]
      rw [h1] at hB
      rw [h2]
      exact F.refines ⟨k.1, hk⟩ B hB
    · have hk_eq : k.1 = n := by omega
      have h1 : clampFin k.succ = Fin.last n := by
        ext; simp [clampFin, show ¬ k.1 + 1 ≤ n by omega]
      have h2 : clampFin k.castSucc = Fin.last n := by
        ext; simp [clampFin, hk_eq]
      rw [h1] at hB
      rw [h2]
      exact ⟨B, hB, Subset.rfl⟩

/-- Pad a length-`n` discrete MD-system with a trailing zero difference to obtain a
length-`(n + 1)` discrete MD-system with the same sum and square function. -/
def DiscreteMDSystem.padZero {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (d : DiscreteMDSystem μ n) : DiscreteMDSystem μ (n + 1) where
  filt := d.filt.padLast
  diff k := if h : k.1 < n then d.diff ⟨k.1, h⟩ else 0
  const_on_atom k B hB := by
    by_cases hk : k.1 < n
    · have h1 : clampFin k.succ = (⟨k.1, hk⟩ : Fin n).succ := by
        ext; simp [clampFin, show k.1 + 1 ≤ n by omega]
      simp only [hk, ↓reduceDIte]
      exact d.const_on_atom ⟨k.1, hk⟩ B
        (by simpa [DiscretePartitionFiltration.padLast, h1] using hB)
    · simp only [hk, ↓reduceDIte]
      exact ⟨0, fun _ _ ↦ rfl⟩
  integrable k := by
    by_cases hk : k.1 < n
    · simpa [hk] using d.integrable ⟨k.1, hk⟩
    · simp [hk]
  integral_zero k V hV := by
    by_cases hk : k.1 < n
    · have h2 : clampFin k.castSucc = (⟨k.1, hk⟩ : Fin n).castSucc := by
        ext; simp [clampFin, Nat.le_of_lt hk]
      simp only [hk, ↓reduceDIte]
      exact d.integral_zero ⟨k.1, hk⟩ V
        (by simpa [DiscretePartitionFiltration.padLast, h2] using hV)
    · simp [hk]

/-- Padding with zero preserves `sumDiff`. -/
lemma DiscreteMDSystem.sumDiff_padZero {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (d : DiscreteMDSystem μ n) (x : X) : d.padZero.sumDiff x = d.sumDiff x := by
  simp only [sumDiff_apply, Fin.sum_univ_castSucc, padZero]
  simp

/-- Padding with zero preserves `eCwwSquareFn`. -/
lemma DiscreteMDSystem.eCwwSquareFn_padZero {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (d : DiscreteMDSystem μ n) (x : X) :
    d.padZero.eCwwSquareFn x = d.eCwwSquareFn x := by
  simp only [eCwwSquareFn_def, Fin.sum_univ_castSucc]
  congr 1
  have hlast : d.padZero.eStepMax (Fin.last n) x = 0 := by
    rw [eStepMax_def]
    have hzero : (d.padZero.filt.atomAt (Fin.last n).castSucc x).indicator
        (d.padZero.diff (Fin.last n)) = 0 := by
      ext y; simp [padZero]
    rw [hzero, eLpNorm_zero]
  rw [hlast, zero_pow (by norm_num), add_zero]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  congr 1
  have hatom : d.padZero.filt.atomAt k.castSucc.castSucc x = d.filt.atomAt k.castSucc x := by
    apply d.padZero.filt.atomAt_eq_of_mem k.castSucc.castSucc
    · have h2 : clampFin k.castSucc.castSucc = k.castSucc := by
        ext; simp [clampFin, Nat.le_of_lt k.2]
      simpa [padZero, DiscretePartitionFiltration.padLast, h2] using d.filt.atomAt_mem k.castSucc x
    · exact d.filt.mem_atomAt k.castSucc x
  rw [eStepMax_def, eStepMax_def, hatom]
  have hdiff : d.padZero.diff k.castSucc = d.diff k := by
    ext y; simp [padZero, k.2]
  rw [hdiff]

/-- Padding with zero preserves `eSquareFnSup` and `ratio`. -/
lemma DiscreteMDSystem.ratio_padZero {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (d : DiscreteMDSystem μ n) (p : ℝ) :
    d.padZero.eSquareFnSup = d.eSquareFnSup ∧ d.padZero.ratio p = d.ratio p := by
  have hS : d.padZero.eSquareFnSup = d.eSquareFnSup := by
    simp only [eSquareFnSup_def]
    congr 1; ext x; exact d.eCwwSquareFn_padZero x
  have hsum : d.padZero.sumDiff = d.sumDiff := funext d.sumDiff_padZero
  refine ⟨hS, ?_⟩
  simp only [ratio_def, lpNorm_def, squareFnSup_def, hS, hsum]

/-- Monotonicity of `A_{p,n}` in `n`: `A_{p,n} ≤ A_{p,n+1}` (Section 1.3). -/
theorem A_const_le_succ {p : ℝ} (hp : 0 < p) (n : ℕ) :
    A_const.{u} p n ≤ A_const.{u} p (n + 1) := by
  rw [A_const_def, A_const_def]
  set S₁ : Set ℝ := {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
      d.Nontrivial ∧ r = d.ratio p}
  set S₂ : Set ℝ := {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ (n + 1)),
      d.Nontrivial ∧ r = d.ratio p}
  have hbdd₂ : BddAbove S₂ := by
    refine ⟨((n + 1 : ℕ) : ℝ), ?_⟩
    rintro r ⟨_, _, _, _, d, hd, rfl⟩
    exact d.ratio_le_length hd hp
  by_cases hne₁ : S₁.Nonempty
  · refine csSup_le_csSup hbdd₂ hne₁ ?_
    rintro r ⟨X, mX, μ, hμ, d, hd, rfl⟩
    have hpad := d.ratio_padZero p
    exact ⟨X, mX, μ, hμ, d.padZero, ⟨hpad.1.symm ▸ hd.1, hpad.1.symm ▸ hd.2⟩, hpad.2.symm⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Real.sSup_empty]
    by_cases hne₂ : S₂.Nonempty
    · rcases hne₂ with ⟨r, hr⟩
      have hnonneg : 0 ≤ r := by
        rcases hr with ⟨_, _, _, _, d, _, rfl⟩
        exact d.ratio_nonneg p
      exact le_trans hnonneg (le_csSup hbdd₂ hr)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne₂, Real.sSup_empty]

end

end Papers.arxiv_2401_16153

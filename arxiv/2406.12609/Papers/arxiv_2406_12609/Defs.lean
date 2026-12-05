module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Szewczak, Tomasz Weiss, Lyubomyr
   Zdomskyy, "Small Hurewicz and Menger sets which have large continuous images",
   arXiv:2406.12609, https://arxiv.org/abs/2406.12609, DOI:
   https://doi.org/10.1016/j.apal.2026.103746. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import PaperLib.SetTheory.Descriptive.TotallyImperfect
public import PaperLib.Topology.SelectionPrinciples.Basic
public import PaperLib.Topology.SelectionPrinciples.Covers
public import PaperLib.Topology.SelectionPrinciples.QuasiNormal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Topology.Instances.CantorSpace
public import TauCeti.Topology.MetricSpace.Polish.Pi
public import TauCeti.Topology.Perfect

import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Baire.Perfect

/-!
# Foundational Definitions and Cardinal Invariants for Small Hurewicz and Menger Sets

This module develops the topological, measure-theoretic, cardinal-invariant, covering, and
smallness definitions for Piotr Szewczak, Tomasz Weiss, and Lyubomyr Zdomskyy,
*"Small Hurewicz and Menger sets which have large continuous images"* (`arXiv:2406.12609`),
proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2406_12609.cantorXor`, `Papers.arxiv_2406_12609.cantorTranslate`,
  `Papers.arxiv_2406_12609.verticalSlice`: coordinatewise binary addition on `ℕ → Bool`,
  coset translates in Cantor space, and vertical fibers of subsets of product spaces.
- `Papers.arxiv_2406_12609.IsFsigma`,
  `Papers.arxiv_2406_12609.nonempty_homeomorph_cantorSpace_iff_nonempty_perfect`:
  $F_\sigma$-sets and Brouwer's characterization of nonempty perfect subsets in compact totally
  disconnected metrizable spaces.
- `Papers.arxiv_2406_12609.cantorMeasure`: the fair Bernoulli / Haar probability measure on
  `ℕ → Bool`, with outer, inner-compact, and Borel regularity instances and word-cylinder mass.
- `Papers.arxiv_2406_12609.dominatingNumber`, `Papers.arxiv_2406_12609.covNull`,
  `Papers.arxiv_2406_12609.cofNull`, `Papers.arxiv_2406_12609.nonFsigmaNull`,
  `Papers.arxiv_2406_12609.covMeager`, `Papers.arxiv_2406_12609.cofMeager`:
  the cardinal invariants $\mathfrak{d}$, $\mathrm{cov}(\mathcal{N})$, $\mathrm{cof}(\mathcal{N})$,
  the $F_\sigma$-null uniformity number, $\mathrm{cov}(\mathcal{M})$, and
  $\mathrm{cof}(\mathcal{M})$, together with bounds between $\aleph_1$ and $\mathfrak{c}$ and
  intersection lemmas below $\mathrm{cov}(\mathcal{N})$ and $\mathrm{cov}(\mathcal{M})$.
- `Papers.arxiv_2406_12609.IsMengerSet`, `Papers.arxiv_2406_12609.IsHurewiczSet`,
  `Papers.arxiv_2406_12609.IsS1GammaO`, `Papers.arxiv_2406_12609.IsS1GammaGamma`,
  `Papers.arxiv_2406_12609.IsUkGammaGamma`, `Papers.arxiv_2406_12609.IsUidGammaGamma`,
  `Papers.arxiv_2406_12609.IsGroupableCover`, `Papers.arxiv_2406_12609.IsSfinOmegaO`,
  `Papers.arxiv_2406_12609.IsSfinOmegaOgp`: combinatorial covering and selection properties.
- `Papers.arxiv_2406_12609.IsLambdaPrimeSet`, `Papers.arxiv_2406_12609.IsPerfectlyMeager`,
  `Papers.arxiv_2406_12609.IsPMT`, `Papers.arxiv_2406_12609.IsCountablyPerfectlyMeager`,
  `Papers.arxiv_2406_12609.IsUniversallyMeager`, `Papers.arxiv_2406_12609.IsEverywhereMeager`:
  smallness notions on topological spaces and Cantor space, with positive and negative benchmark
  witnesses.

## Source correspondence

- Section 1 (`SmallHM_final.tex`, lines 54–118): Menger, Hurewicz, totally imperfect,
  $\mathsf{S}_1(\Gamma, \mathcal{O})$, $\mathfrak{b}$, $\mathfrak{d}$, $\mathrm{cof}(\mathcal{M})$,
  perfectly meager, Cantor group addition $\oplus$, and perfectly meager in the transitive sense
  (PMT).
- Section 2 (`SmallHM_final.tex`, lines 123–156, 219, 329, 385): $\mathrm{cov}(\mathcal{N})$,
  $\lambda'$-sets, vertical fibers $A|_x$, Cantor Lebesgue measure $\mu$, and the $F_\sigma$-null
  critical cardinality.
- Section 3 (`SmallHM_final.tex`, lines 389, 458): $\mathrm{cov}(\mathcal{M})$ and intersections
  of fewer than $\mathrm{cov}(\mathcal{M})$ residual sets.
- Section 4 (`SmallHM_final.tex`, lines 506–519, 547): universally meager, everywhere meager,
  countably perfectly meager, and $\mathrm{cof}(\mathcal{N})$.
- Section 5 (`SmallHM_final.tex`, lines 567–583): groupable covers,
  $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O})$,
  $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O}^{\mathrm{gp}})$,
  $\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$, $\mathsf{U}_k(\Gamma, \Gamma)$, and
  $\mathsf{S}_1(\Gamma, \Gamma)$.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Cardinal ENNReal Topology

namespace Papers.arxiv_2406_12609

/-! ### 1. Cantor group structure and vertical fibers -/

/-- Coordinatewise addition modulo $2$ (`xor`) on Cantor space `ℕ → Bool`. -/
def cantorXor (x y : ℕ → Bool) : ℕ → Bool := fun n ↦ xor (x n) (y n)

/-- Definitional unfolding of `cantorXor`. -/
theorem cantorXor_def (x y : ℕ → Bool) : cantorXor x y = fun n ↦ xor (x n) (y n) := rfl

/-- Coordinatewise evaluation of `cantorXor`. -/
@[simp, grind =] theorem cantorXor_apply (x y : ℕ → Bool) (n : ℕ) :
    cantorXor x y n = xor (x n) (y n) := rfl

/-- `cantorXor` is commutative. -/
theorem cantorXor_comm (x y : ℕ → Bool) : cantorXor x y = cantorXor y x :=
  funext fun n ↦ Bool.xor_comm (x n) (y n)

/-- `cantorXor` is associative. -/
theorem cantorXor_assoc (x y z : ℕ → Bool) :
    cantorXor (cantorXor x y) z = cantorXor x (cantorXor y z) :=
  funext fun n ↦ Bool.xor_assoc (x n) (y n) (z n)

/-- Every element of `ℕ → Bool` is involutive under `cantorXor`. -/
@[simp, grind =] theorem cantorXor_self (x : ℕ → Bool) : cantorXor x x = fun _ ↦ false :=
  funext fun n ↦ Bool.xor_self (x n)

/-- Left identity `(fun _ ↦ false)` for `cantorXor`. -/
@[simp, grind =] theorem cantorXor_false_left (x : ℕ → Bool) :
    cantorXor (fun _ ↦ false) x = x := by ext n; simp [cantorXor]

/-- Right identity `(fun _ ↦ false)` for `cantorXor`. -/
@[simp, grind =] theorem cantorXor_false_right (x : ℕ → Bool) :
    cantorXor x (fun _ ↦ false) = x := by ext n; simp [cantorXor]

/-- Left cancellation `cantorXor x (cantorXor x y) = y`. -/
@[simp, grind =] theorem cantorXor_cancel_left (x y : ℕ → Bool) :
    cantorXor x (cantorXor x y) = y := by
  ext n; simp only [cantorXor_apply]; cases x n <;> cases y n <;> rfl

/-- Right cancellation `cantorXor (cantorXor x y) y = x`. -/
@[simp, grind =] theorem cantorXor_cancel_right (x y : ℕ → Bool) :
    cantorXor (cantorXor x y) y = x := by
  ext n; simp only [cantorXor_apply]; cases x n <;> cases y n <;> rfl

/-- `cantorXor` is jointly continuous on `(ℕ → Bool) × (ℕ → Bool)`. -/
@[fun_prop] theorem continuous_cantorXor :
    Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ cantorXor p.1 p.2) := by
  refine continuous_pi fun n ↦ ?_
  have hc : Continuous (fun q : Bool × Bool ↦ xor q.1 q.2) := continuous_of_discreteTopology
  have hp : Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.1 n, p.2 n)) :=
    ((continuous_apply n).comp continuous_fst).prodMk ((continuous_apply n).comp continuous_snd)
  exact hc.comp hp

/-- Left translation by `t` on Cantor space `ℕ → Bool` as an involutive homeomorphism. -/
def cantorXorHomeomorph (t : ℕ → Bool) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := cantorXor t
  invFun := cantorXor t
  left_inv := cantorXor_cancel_left t
  right_inv := cantorXor_cancel_left t
  continuous_toFun := continuous_cantorXor.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_cantorXor.comp (continuous_const.prodMk continuous_id)

/-- Translation `t ⊕ A` of a subset `A ⊆ (ℕ → Bool)` by `t : ℕ → Bool`. -/
def cantorTranslate (t : ℕ → Bool) (A : Set (ℕ → Bool)) : Set (ℕ → Bool) := cantorXor t '' A

/-- Definitional unfolding of `cantorTranslate`. -/
theorem cantorTranslate_def (t : ℕ → Bool) (A : Set (ℕ → Bool)) :
    cantorTranslate t A = cantorXor t '' A := rfl

/-- Because `cantorXor t` is an involution, `cantorTranslate t A` coincides with the preimage
`cantorXor t ⁻¹' A`. -/
theorem cantorTranslate_eq_preimage (t : ℕ → Bool) (A : Set (ℕ → Bool)) :
    cantorTranslate t A = cantorXor t ⁻¹' A := by
  ext y; simp only [cantorTranslate, mem_image, mem_preimage]
  exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ (cantorXor_cancel_left t a).symm ▸ ha,
    fun hy ↦ ⟨cantorXor t y, hy, cantorXor_cancel_left t y⟩⟩

/-- Membership characterization for `cantorTranslate`. -/
@[simp, grind =] theorem mem_cantorTranslate_iff {t y : ℕ → Bool} {A : Set (ℕ → Bool)} :
    y ∈ cantorTranslate t A ↔ cantorXor t y ∈ A := by
  rw [cantorTranslate_eq_preimage, mem_preimage]

/-- Existential membership characterization for `cantorTranslate`. -/
theorem mem_cantorTranslate_iff_exists {t y : ℕ → Bool} {A : Set (ℕ → Bool)} :
    y ∈ cantorTranslate t A ↔ ∃ a ∈ A, cantorXor t a = y := Iff.rfl

/-- Translating by the zero sequence `fun _ ↦ false` is the identity on sets. -/
@[simp] theorem cantorTranslate_false (A : Set (ℕ → Bool)) :
    cantorTranslate (fun _ ↦ false) A = A := by ext y; simp

/-- Composition law for `cantorTranslate`. -/
theorem cantorTranslate_cantorTranslate (s t : ℕ → Bool) (A : Set (ℕ → Bool)) :
    cantorTranslate s (cantorTranslate t A) = cantorTranslate (cantorXor s t) A := by
  ext y; simp [cantorXor_assoc, cantorXor_comm s t]

/-- Compactness is preserved under `cantorTranslate`. -/
@[simp] theorem isCompact_cantorTranslate_iff {t : ℕ → Bool} {A : Set (ℕ → Bool)} :
    IsCompact (cantorTranslate t A) ↔ IsCompact A := (cantorXorHomeomorph t).isCompact_image

/-- Perfectness is preserved under `cantorTranslate`. -/
@[simp] theorem perfect_cantorTranslate_iff {t : ℕ → Bool} {A : Set (ℕ → Bool)} :
    Perfect (cantorTranslate t A) ↔ Perfect A := (cantorXorHomeomorph t).perfect_image

/-- Nonemptiness is preserved under `cantorTranslate`. -/
@[simp] theorem nonempty_cantorTranslate_iff {t : ℕ → Bool} {A : Set (ℕ → Bool)} :
    (cantorTranslate t A).Nonempty ↔ A.Nonempty := image_nonempty

/-- Vertical fiber $A|_x = \{y \in Y \mid (x, y) \in A\}$ of a subset $A \subseteq X \times Y$
at $x \in X$. -/
def verticalSlice {X Y : Type*} (A : Set (X × Y)) (x : X) : Set Y := {y : Y | (x, y) ∈ A}

/-- Definitional unfolding of `verticalSlice`. -/
theorem verticalSlice_def {X Y : Type*} (A : Set (X × Y)) (x : X) :
    verticalSlice A x = {y : Y | (x, y) ∈ A} := rfl

/-- Membership in `verticalSlice A x`. -/
@[simp, grind =] theorem mem_verticalSlice_iff {X Y : Type*} {A : Set (X × Y)} {x : X} {y : Y} :
    y ∈ verticalSlice A x ↔ (x, y) ∈ A := Iff.rfl

/-- `verticalSlice A x` is the preimage of `A` under `Prod.mk x`. -/
theorem verticalSlice_eq_preimage {X Y : Type*} (A : Set (X × Y)) (x : X) :
    verticalSlice A x = Prod.mk x ⁻¹' A := rfl

@[simp] theorem verticalSlice_univ {X Y : Type*} (x : X) :
    verticalSlice (Set.univ : Set (X × Y)) x = Set.univ := rfl
@[simp] theorem verticalSlice_empty {X Y : Type*} (x : X) :
    verticalSlice (∅ : Set (X × Y)) x = ∅ := rfl
@[simp] theorem verticalSlice_compl {X Y : Type*} (A : Set (X × Y)) (x : X) :
    verticalSlice Aᶜ x = (verticalSlice A x)ᶜ := rfl
@[simp] theorem verticalSlice_inter {X Y : Type*} (A B : Set (X × Y)) (x : X) :
    verticalSlice (A ∩ B) x = verticalSlice A x ∩ verticalSlice B x := rfl
@[simp] theorem verticalSlice_union {X Y : Type*} (A B : Set (X × Y)) (x : X) :
    verticalSlice (A ∪ B) x = verticalSlice A x ∪ verticalSlice B x := rfl
@[simp] theorem verticalSlice_sdiff {X Y : Type*} (A B : Set (X × Y)) (x : X) :
    verticalSlice (A \ B) x = verticalSlice A x \ verticalSlice B x := rfl
@[simp] theorem verticalSlice_iInter {X Y ι : Type*} (A : ι → Set (X × Y)) (x : X) :
    verticalSlice (⋂ i, A i) x = ⋂ i, verticalSlice (A i) x := preimage_iInter
@[simp] theorem verticalSlice_iUnion {X Y ι : Type*} (A : ι → Set (X × Y)) (x : X) :
    verticalSlice (⋃ i, A i) x = ⋃ i, verticalSlice (A i) x := preimage_iUnion

/-- Every vertical slice of an open set in a product space is open. -/
theorem isOpen_verticalSlice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (X × Y)} (hA : IsOpen A) (x : X) : IsOpen (verticalSlice A x) :=
  hA.preimage (continuous_const.prodMk continuous_id)

/-- Every vertical slice of a closed set in a product space is closed. -/
theorem isClosed_verticalSlice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (X × Y)} (hA : IsClosed A) (x : X) : IsClosed (verticalSlice A x) :=
  hA.preimage (continuous_const.prodMk continuous_id)

/-- Every vertical slice of a $G_\delta$-set in a product space is $G_\delta$. -/
theorem isGδ_verticalSlice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (X × Y)} (hA : IsGδ A) (x : X) : IsGδ (verticalSlice A x) :=
  hA.preimage (continuous_const.prodMk continuous_id)

/-- Every vertical slice of a measurable set in a product measurable space is measurable. -/
theorem measurableSet_verticalSlice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A : Set (X × Y)} (hA : MeasurableSet A) (x : X) : MeasurableSet (verticalSlice A x) :=
  measurable_prodMk_left hA

/-! ### 2. Borel $F_\sigma$ sets and Cantor perfect sets -/

/-- A subset $F$ of a topological space $X$ is an **$F_\sigma$-set** if it is a countable union of
closed subsets of $X$. -/
def IsFsigma {X : Type*} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ F = ⋃ n, C n

/-- Definitional unfolding of `IsFsigma`. -/
theorem isFsigma_def {X : Type*} [TopologicalSpace X] (F : Set X) :
    IsFsigma F = (∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ F = ⋃ n, C n) := rfl

/-- Characterization of `IsFsigma`. -/
@[grind =] theorem isFsigma_iff {X : Type*} [TopologicalSpace X] {F : Set X} :
    IsFsigma F ↔ ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ F = ⋃ n, C n := Iff.rfl

/-- A set is $F_\sigma$ if and only if its complement is $G_\delta$. -/
theorem isFsigma_iff_isGδ_compl {X : Type*} [TopologicalSpace X] {F : Set X} :
    IsFsigma F ↔ IsGδ Fᶜ := by
  rw [isFsigma_iff, isGδ_iff_eq_iInter_nat]
  refine ⟨fun ⟨C, hC, hEq⟩ ↦
    ⟨fun n ↦ (C n)ᶜ, fun n ↦ (hC n).isOpen_compl, by rw [hEq, compl_iUnion]⟩,
    fun ⟨U, hU, hEq⟩ ↦ ⟨fun n ↦ (U n)ᶜ, fun n ↦ isClosed_compl_iff.mpr (hU n), ?_⟩⟩
  rw [← compl_compl F, hEq, compl_iInter]

/-- In a compact Hausdorff space, $F_\sigma$-sets coincide with $\sigma$-compact sets. -/
theorem isFsigma_iff_isSigmaCompact {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : Set X} : IsFsigma F ↔ IsSigmaCompact F :=
  ⟨fun ⟨C, hC, hEq⟩ ↦ ⟨C, fun n ↦ (hC n).isCompact, hEq.symm⟩,
    fun ⟨K, hK, hEq⟩ ↦ ⟨K, fun n ↦ (hK n).isClosed, hEq.symm⟩⟩

/-- Every closed set is $F_\sigma$. -/
theorem isFsigma_of_isClosed {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F) :
    IsFsigma F := ⟨fun _ ↦ F, fun _ ↦ hF, (iUnion_const F).symm⟩

/-- In a $T_1$ space, every countable set is $F_\sigma$. -/
theorem isFsigma_of_countable {X : Type*} [TopologicalSpace X] [T1Space X] {A : Set X}
    (hA : A.Countable) : IsFsigma A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact isFsigma_of_isClosed isClosed_empty
  · obtain ⟨f, rfl⟩ := hA.exists_eq_range hne
    exact ⟨fun n ↦ {f n}, fun _ ↦ isClosed_singleton, (iUnion_singleton_eq_range f).symm⟩

/-- Binary union of $F_\sigma$-sets is $F_\sigma$. -/
theorem IsFsigma.union {X : Type*} [TopologicalSpace X] {F₁ F₂ : Set X}
    (h₁ : IsFsigma F₁) (h₂ : IsFsigma F₂) : IsFsigma (F₁ ∪ F₂) := by
  rw [isFsigma_iff_isGδ_compl, compl_union]
  exact (isFsigma_iff_isGδ_compl.mp h₁).inter (isFsigma_iff_isGδ_compl.mp h₂)

/-- Countable union of $F_\sigma$-sets is $F_\sigma$. -/
theorem IsFsigma.iUnion {X ι : Type*} [TopologicalSpace X] [Countable ι] {F : ι → Set X}
    (hF : ∀ i, IsFsigma (F i)) : IsFsigma (⋃ i, F i) := by
  rw [isFsigma_iff_isGδ_compl, compl_iUnion]
  exact IsGδ.iInter fun i ↦ isFsigma_iff_isGδ_compl.mp (hF i)

/-- Intersection of an $F_\sigma$-set with a closed set is $F_\sigma$. -/
theorem IsFsigma.inter_isClosed {X : Type*} [TopologicalSpace X] {F C : Set X}
    (hF : IsFsigma F) (hC : IsClosed C) : IsFsigma (F ∩ C) := by
  obtain ⟨K, hK, rfl⟩ := hF; exact ⟨fun n ↦ K n ∩ C, fun n ↦ (hK n).inter hC, iUnion_inter C K⟩

/-- Preimage of an $F_\sigma$-set under a continuous map is $F_\sigma$. -/
theorem IsFsigma.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {F : Set Y} (hf : Continuous f) (hF : IsFsigma F) : IsFsigma (f ⁻¹' F) := by
  obtain ⟨C, hC, rfl⟩ := hF; exact ⟨fun n ↦ f ⁻¹' C n, fun n ↦ (hC n).preimage hf, preimage_iUnion⟩

/-- Every $F_\sigma$-set is Borel measurable. -/
theorem IsFsigma.measurableSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {F : Set X} (hF : IsFsigma F) : MeasurableSet F := by
  obtain ⟨C, hC, rfl⟩ := hF; exact MeasurableSet.iUnion fun n ↦ (hC n).measurableSet

/-- Every vertical slice of an $F_\sigma$-set in a product space is $F_\sigma$. -/
theorem IsFsigma.verticalSlice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Set (X × Y)} (hF : IsFsigma F) (x : X) : IsFsigma (verticalSlice F x) :=
  hF.preimage (continuous_const.prodMk continuous_id)

/-- In a compact totally disconnected metrizable space `E` (such as `ℕ → Bool` or
`(ℕ → Bool) × (ℕ → Bool)`), a subset `P` is homeomorphic to Cantor space `ℕ → Bool` if and only if
`P` is nonempty and perfect. -/
theorem nonempty_homeomorph_cantorSpace_iff_nonempty_perfect {E : Type*} [TopologicalSpace E]
    [MetrizableSpace E] [CompactSpace E] [TotallyDisconnectedSpace E] {P : Set E} :
    Nonempty (P ≃ₜ (ℕ → Bool)) ↔ P.Nonempty ∧ Perfect P := by
  rw [← Descriptive.isCantorSet_iff_nonempty_homeomorph_cantorSpace, Descriptive.isCantorSet_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.1⟩, fun ⟨hne, hP⟩ ↦
    ⟨hne, hP.closed.isCompact, hP, isTotallyDisconnected_of_totallyDisconnectedSpace P⟩⟩

/-! ### 3. Haar / Bernoulli probability measure on Cantor space -/

private lemma exists_wordCylinder_subset_of_mem_open {O : Set (ℕ → Bool)} (hO : IsOpen O)
    {x : ℕ → Bool} (hx : x ∈ O) : ∃ m : ℕ, PiNat.wordCylinder (PiNat.res x m).reverse ⊆ O := by
  obtain ⟨V, ⟨z, m, rfl⟩, hxV, hVO⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open hx hO
  refine ⟨m, ?_⟩
  rw [PiNat.wordCylinder_reverse_res, (PiNat.mem_cylinder_iff_eq.mp hxV)]
  exact hVO

/-- Fair `(1 / 2, 1 / 2)` coin probability measure on `Bool`. -/
noncomputable def cantorCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
/-- Definitional unfolding of `cantorCoinMeasure`. -/
theorem cantorCoinMeasure_def :
    cantorCoinMeasure = (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false) := rfl
/-- Mass `1 / 2` of each singleton `{b}` under `cantorCoinMeasure`. -/
@[simp] theorem cantorCoinMeasure_singleton (b : Bool) : cantorCoinMeasure {b} = 1 / 2 := by
  rw [cantorCoinMeasure_def, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]; cases b <;> simp
instance : IsProbabilityMeasure cantorCoinMeasure where
  measure_univ := by
    rw [cantorCoinMeasure_def, smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ true), Measure.dirac_apply_of_mem (mem_univ false),
      one_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
/-- The standard fair Bernoulli / Haar probability measure on Cantor space `ℕ → Bool`. -/
noncomputable def cantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ cantorCoinMeasure
/-- Definitional unfolding of `cantorMeasure`. -/
theorem cantorMeasure_def : cantorMeasure = Measure.infinitePi fun _ : ℕ ↦ cantorCoinMeasure := rfl
instance : IsProbabilityMeasure cantorMeasure := by rw [cantorMeasure_def]; infer_instance
instance : Measure.Regular cantorMeasure := inferInstance
instance : Measure.OuterRegular cantorMeasure := inferInstance
instance : Measure.InnerRegularCompactLTTop cantorMeasure := inferInstance

/-- Total mass `1` of Cantor space under `cantorMeasure`. -/
theorem cantorMeasure_univ : cantorMeasure Set.univ = 1 := measure_univ

/-- Every word cylinder of length `w.length` in `ℕ → Bool` has `cantorMeasure` equal to
`(1 / 2) ^ w.length`. -/
theorem cantorMeasure_wordCylinder (w : List Bool) :
    cantorMeasure (PiNat.wordCylinder w) = (1 / 2 : ℝ≥0∞) ^ w.length := by
  have heq : PiNat.wordCylinder w = Set.pi (↑(Finset.range w.length) : Set ℕ)
      (fun i ↦ if h : i < w.length then ({w[i]} : Set Bool) else Set.univ) := by
    ext y; simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun hy i hi ↦ by simp [hi, hy i hi], fun hy i hi ↦ by simpa [hi] using hy i hi⟩
  rw [heq, cantorMeasure_def, Measure.infinitePi_pi _ (fun i hi ↦ by
    simp only [Finset.mem_range.mp hi, ↓reduceDIte]; exact measurableSet_singleton _)]
  have hprod : (∏ i ∈ Finset.range w.length, cantorCoinMeasure
      (if h : i < w.length then ({w[i]} : Set Bool) else Set.univ)) =
      ∏ _i ∈ Finset.range w.length, (1 / 2 : ℝ≥0∞) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
  rw [hprod, Finset.prod_const, Finset.card_range]

/-- Every singleton in `ℕ → Bool` has `cantorMeasure` zero. -/
@[simp] theorem cantorMeasure_singleton (x : ℕ → Bool) : cantorMeasure {x} = 0 := by
  have hle : ∀ n : ℕ, cantorMeasure {x} ≤ (1 / 2 : ℝ≥0∞) ^ n := fun n ↦ by
    have hmem : {x} ⊆ PiNat.wordCylinder (PiNat.res x n).reverse := by
      rw [PiNat.wordCylinder_reverse_res]
      exact singleton_subset_iff.mpr (PiNat.self_mem_cylinder x n)
    calc cantorMeasure {x} ≤ cantorMeasure (PiNat.wordCylinder (PiNat.res x n).reverse) :=
          measure_mono hmem
      _ = (1 / 2 : ℝ≥0∞) ^ (PiNat.res x n).reverse.length := cantorMeasure_wordCylinder _
      _ = (1 / 2 : ℝ≥0∞) ^ n := by simp
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Eventually.of_forall hle))

/-- Every countable subset of `ℕ → Bool` has `cantorMeasure` zero. -/
theorem cantorMeasure_countable {A : Set (ℕ → Bool)} (hA : A.Countable) : cantorMeasure A = 0 := by
  rw [← biUnion_of_singleton A]; exact (measure_biUnion_null_iff hA).mpr fun x _ ↦ by simp

/-- A subset of `ℕ → Bool` has outer `cantorMeasure` zero if and only if it is contained in a Borel
measurable set of `cantorMeasure` zero. -/
theorem cantorMeasure_eq_zero_iff_exists_measurableSet_superset {A : Set (ℕ → Bool)} :
    cantorMeasure A = 0 ↔ ∃ B : Set (ℕ → Bool), MeasurableSet B ∧ cantorMeasure B = 0 ∧ A ⊆ B :=
  ⟨fun h ↦ ⟨toMeasurable cantorMeasure A, measurableSet_toMeasurable cantorMeasure A,
    by rw [measure_toMeasurable, h], subset_toMeasurable cantorMeasure A⟩,
    fun ⟨_, _, hB, hAB⟩ ↦ measure_mono_null hAB hB⟩

/-- For a null-measurable subset `A ⊆ (ℕ → Bool)`, `Aᶜ` has `cantorMeasure` zero if and only if
`A` has `cantorMeasure` one. -/
theorem cantorMeasure_compl_eq_zero_iff {A : Set (ℕ → Bool)}
    (hA : NullMeasurableSet A cantorMeasure) :
    cantorMeasure Aᶜ = 0 ↔ cantorMeasure A = 1 := prob_compl_eq_zero_iff₀ hA

private lemma measurePreserving_cantorXor (t : ℕ → Bool) :
    MeasurePreserving (cantorXor t) cantorMeasure cantorMeasure := by
  have hm : Measurable (cantorXor t) := (cantorXorHomeomorph t).continuous.measurable
  refine ⟨hm, ?_⟩
  rw [cantorMeasure_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ cantorCoinMeasure) fun s E hE ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ ↦ hE i)]
  have hpre : cantorXor t ⁻¹' Set.pi (↑s : Set ℕ) E =
      Set.pi (↑s : Set ℕ) (fun i ↦ (xor (t i)) ⁻¹' E i) := by ext x; simp [Set.mem_pi, cantorXor]
  rw [hpre, Measure.infinitePi_pi _ (fun i _ ↦ measurable_of_countable (xor (t i)) (hE i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hS : E i = ∅ ∨ E i = {true} ∨ E i = {false} ∨ E i = Set.univ := by
    by_cases ht : true ∈ E i <;> by_cases hf : false ∈ E i
    · exact Or.inr (Or.inr (Or.inr (by ext c; cases c <;> simp [ht, hf])))
    · exact Or.inr (Or.inl (by ext c; cases c <;> simp [ht, hf]))
    · exact Or.inr (Or.inr (Or.inl (by ext c; cases c <;> simp [ht, hf])))
    · exact Or.inl (by ext c; cases c <;> simp [ht, hf])
  rcases hS with h | h | h | h <;> rw [h] <;> cases t i
  · simp
  · simp
  · rw [show (xor false) ⁻¹' ({true} : Set Bool) = {true} by ext c; cases c <;> simp]
  · rw [show (xor true) ⁻¹' ({true} : Set Bool) = {false} by ext c; cases c <;> simp]; simp
  · rw [show (xor false) ⁻¹' ({false} : Set Bool) = {false} by ext c; cases c <;> simp]
  · rw [show (xor true) ⁻¹' ({false} : Set Bool) = {true} by ext c; cases c <;> simp]; simp
  · rw [preimage_univ]
  · rw [preimage_univ]

private lemma cantorMeasure_cantorTranslate (t : ℕ → Bool) (A : Set (ℕ → Bool)) :
    cantorMeasure (cantorTranslate t A) = cantorMeasure A := by
  let e : (ℕ → Bool) ≃ᵐ (ℕ → Bool) := (cantorXorHomeomorph t).toMeasurableEquiv
  have h1 : (Measure.map e cantorMeasure) A = cantorMeasure (cantorTranslate t A) := by
    rw [MeasurableEquiv.map_apply, cantorTranslate_eq_preimage]; rfl
  exact h1.symm.trans (congr_arg (fun μ ↦ μ A) (measurePreserving_cantorXor t).map_eq)

/-! ### 4. Cardinal invariants and intersection lemmas -/

private lemma mk_cantorSpace_eq_continuum : #(ℕ → Bool) = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_aleph0,
    Cardinal.lift_id', Cardinal.two_power_aleph0]

private lemma mk_baireSpace_eq_continuum : #(ℕ → ℕ) = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_denumerable ℕ,
    Cardinal.power_self_eq le_rfl, Cardinal.two_power_aleph0]

private lemma card_isFsigma_le_continuum (X : Type) [TopologicalSpace X]
    [SecondCountableTopology X] : #{F : Set X | IsFsigma F} ≤ 𝔠 := by
  let φ : (ℕ → {C : Set X | IsClosed C}) → {F : Set X | IsFsigma F} :=
    fun C ↦ ⟨⋃ n, (C n).1, ⟨fun n ↦ (C n).1, fun n ↦ (C n).2, rfl⟩⟩
  have hφ : Surjective φ := fun ⟨_, C, hC, rfl⟩ ↦ ⟨fun n ↦ ⟨C n, hC n⟩, Subtype.ext rfl⟩
  calc
    #{F : Set X | IsFsigma F} ≤ #(ℕ → {C : Set X | IsClosed C}) := Cardinal.mk_le_of_surjective hφ
    _ = #{C : Set X | IsClosed C} ^ ℵ₀ := by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right (Descriptive.card_isClosed_le_continuum X)
    _ = 𝔠 := Cardinal.continuum_power_aleph0

private lemma card_isGδ_le_continuum (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :
    #{G : Set X | IsGδ G} ≤ 𝔠 := by
  let e : {G : Set X | IsGδ G} ≃ {F : Set X | IsFsigma F} :=
    { toFun := fun G ↦ ⟨G.1ᶜ, isFsigma_iff_isGδ_compl.mpr (by rw [compl_compl]; exact G.2)⟩
      invFun := fun F ↦ ⟨F.1ᶜ, isFsigma_iff_isGδ_compl.mp F.2⟩
      left_inv := fun G ↦ Subtype.ext (compl_compl G.1)
      right_inv := fun F ↦ Subtype.ext (compl_compl F.1) }
  rw [Cardinal.mk_congr e]; exact card_isFsigma_le_continuum X

/-- The **dominating number** $\mathfrak{d}$ on Baire space `ℕ → ℕ`: the minimum cardinality of a
dominating family of sequences in `ℕ → ℕ`. -/
noncomputable def dominatingNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ ℱ : Set (ℕ → ℕ), Topology.IsDominatingSeq ℱ ∧ #ℱ = κ}

/-- Definitional unfolding of `dominatingNumber`. -/
theorem dominatingNumber_def :
    dominatingNumber =
      sInf {κ : Cardinal.{0} | ∃ ℱ : Set (ℕ → ℕ), Topology.IsDominatingSeq ℱ ∧ #ℱ = κ} := rfl

/-- Any dominating family `ℱ ⊆ (ℕ → ℕ)` bounds `dominatingNumber ≤ #ℱ`. -/
theorem dominatingNumber_le_of_isDominatingSeq {ℱ : Set (ℕ → ℕ)}
    (hℱ : Topology.IsDominatingSeq ℱ) : dominatingNumber ≤ #ℱ := by
  rw [dominatingNumber_def]; exact csInf_le' ⟨ℱ, hℱ, rfl⟩

/-- Any family `ℱ ⊆ (ℕ → ℕ)` of cardinality `< dominatingNumber` is non-dominating. -/
theorem not_isDominatingSeq_of_card_lt_dominatingNumber {ℱ : Set (ℕ → ℕ)}
    (hcard : #ℱ < dominatingNumber) : ¬ Topology.IsDominatingSeq ℱ :=
  fun hℱ ↦ hcard.not_ge (dominatingNumber_le_of_isDominatingSeq hℱ)

/-- Attainment of `dominatingNumber` by a dominating family in `ℕ → ℕ`. -/
theorem exists_isDominatingSeq_card_eq :
    ∃ ℱ : Set (ℕ → ℕ), Topology.IsDominatingSeq ℱ ∧ #ℱ = dominatingNumber := by
  have hne : {κ : Cardinal.{0} | ∃ ℱ : Set (ℕ → ℕ), Topology.IsDominatingSeq ℱ ∧ #ℱ = κ}.Nonempty :=
    ⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, Topology.isDominatingSeq_univ_nat, rfl⟩
  rw [dominatingNumber_def]; exact csInf_mem hne

/-- Characterization of lower bounds on `dominatingNumber`. -/
theorem le_dominatingNumber_iff {κ : Cardinal.{0}} :
    κ ≤ dominatingNumber ↔ ∀ ℱ : Set (ℕ → ℕ), Topology.IsDominatingSeq ℱ → κ ≤ #ℱ := by
  refine ⟨fun h ℱ hℱ ↦ h.trans (dominatingNumber_le_of_isDominatingSeq hℱ), fun h ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isDominatingSeq_card_eq; exact hcard ▸ h ℱ hℱ

/-- The bounding number $\mathfrak{b}$ is at most the dominating number $\mathfrak{d}$. -/
theorem boundingNumber_le_dominatingNumber : Cardinal.boundingNumber ≤ dominatingNumber :=
  le_dominatingNumber_iff.mpr fun _ hℱ ↦
    Cardinal.boundingNumber_le_of_not_isEventuallyBoundedSeq fun hb ↦ hb.not_isDominatingSeq hℱ

/-- Countable diagonalization lower bound $\aleph_1 \le \mathfrak{d}$. -/
theorem aleph_one_le_dominatingNumber : Cardinal.aleph 1 ≤ dominatingNumber :=
  Cardinal.aleph_one_le_boundingNumber.trans boundingNumber_le_dominatingNumber

/-- Continuum upper bound $\mathfrak{d} \le \mathfrak{c}$. -/
theorem dominatingNumber_le_continuum : dominatingNumber ≤ 𝔠 := by
  calc
    dominatingNumber ≤ #(Set.univ : Set (ℕ → ℕ)) :=
      dominatingNumber_le_of_isDominatingSeq Topology.isDominatingSeq_univ_nat
    _ = #(ℕ → ℕ) := Cardinal.mk_univ
    _ = 𝔠 := mk_baireSpace_eq_continuum

/-- The **covering number of the null ideal** $\mathrm{cov}(\mathcal{N})$ on `ℕ → Bool`: the
minimum cardinality of a family of `cantorMeasure`-null sets covering `ℕ → Bool`. -/
noncomputable def covNull : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} |
    ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ N ∈ 𝒜, cantorMeasure N = 0) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ}

/-- Definitional unfolding of `covNull`. -/
theorem covNull_def :
    covNull = sInf {κ : Cardinal.{0} |
      ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ N ∈ 𝒜, cantorMeasure N = 0) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ} :=
  rfl

/-- Any covering family of `cantorMeasure`-null sets bounds `covNull ≤ #𝒜`. -/
theorem covNull_le_of_sUnion_eq_univ {𝒜 : Set (Set (ℕ → Bool))}
    (hnull : ∀ N ∈ 𝒜, cantorMeasure N = 0) (hcov : ⋃₀ 𝒜 = Set.univ) : covNull ≤ #𝒜 := by
  rw [covNull_def]; exact csInf_le' ⟨𝒜, hnull, hcov, rfl⟩

/-- Attainment of `covNull` by a covering family of `cantorMeasure`-null sets. -/
theorem exists_covNull_family :
    ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ N ∈ 𝒜, cantorMeasure N = 0) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = covNull := by
  let S : Set (Set (ℕ → Bool)) := range fun x : ℕ → Bool ↦ ({x} : Set (ℕ → Bool))
  have hne : {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ N ∈ 𝒜, cantorMeasure N = 0) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ}.Nonempty :=
    ⟨#S, S, by rintro _ ⟨x, rfl⟩; exact cantorMeasure_singleton x, by ext x; simp [S], rfl⟩
  rw [covNull_def]; exact csInf_mem hne

/-- Countable additivity lower bound $\aleph_1 \le \mathrm{cov}(\mathcal{N})$. -/
theorem aleph_one_le_covNull : Cardinal.aleph 1 ≤ covNull := by
  obtain ⟨𝒜, hnull, hcov, hcard⟩ := exists_covNull_family
  rw [← hcard, Cardinal.aleph_one_le_iff]; by_contra hle
  have hcnt : 𝒜.Countable := Cardinal.le_aleph0_iff_set_countable.mp (not_lt.mp hle)
  have hzero : cantorMeasure (⋃₀ 𝒜) = 0 := (measure_sUnion_null_iff hcnt).mpr hnull
  rw [hcov, cantorMeasure_univ] at hzero; exact one_ne_zero hzero

/-- Continuum upper bound $\mathrm{cov}(\mathcal{N}) \le \mathfrak{c}$. -/
theorem covNull_le_continuum : covNull ≤ 𝔠 := by
  let S : Set (Set (ℕ → Bool)) := range fun x : ℕ → Bool ↦ ({x} : Set (ℕ → Bool))
  calc
    covNull ≤ #S := covNull_le_of_sUnion_eq_univ
      (by rintro _ ⟨x, rfl⟩; exact cantorMeasure_singleton x) (by ext x; simp [S])
    _ ≤ #(ℕ → Bool) := Cardinal.mk_range_le
    _ = 𝔠 := mk_cantorSpace_eq_continuum

private lemma exists_countable_translates_compl_null {B₀ : Set (ℕ → Bool)}
    (hB₀_meas : MeasurableSet B₀) (hB₀_pos : cantorMeasure B₀ ≠ 0) :
    ∃ t : ℕ → (ℕ → Bool), cantorMeasure (⋃ n : ℕ, cantorTranslate (t n) B₀)ᶜ = 0 := by
  classical
  let pad : List Bool → ℕ → Bool := fun w ↦ PiNat.prependWord w (fun _ ↦ false)
  obtain ⟨t, hD_eq⟩ := (countable_range pad).exists_eq_range ⟨pad [], ⟨[], rfl⟩⟩
  let U : Set (ℕ → Bool) := ⋃ n : ℕ, cantorTranslate (t n) B₀
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun n ↦ by
    rw [cantorTranslate_eq_preimage]
    exact (cantorXorHomeomorph (t n)).continuous.measurable hB₀_meas
  have hU_pos : cantorMeasure U ≠ 0 := by
    have hBU : cantorTranslate (t 0) B₀ ⊆ U :=
      subset_iUnion (fun n ↦ cantorTranslate (t n) B₀) 0
    rw [← cantorMeasure_cantorTranslate (t 0) B₀] at hB₀_pos
    exact fun h0 ↦ hB₀_pos (measure_mono_null hBU h0)
  have ht_mem : ∀ j : ℕ, ∃ w : List Bool, pad w = t j := fun j ↦ by
    have hmem : t j ∈ range t := mem_range_self j; rw [← hD_eq] at hmem; exact hmem
  have hD_closed : ∀ j n : ℕ, ∃ m : ℕ, cantorXor (t j) (t n) = t m := by
    intro j n; rcases ht_mem j with ⟨wj, hwj⟩; rcases ht_mem n with ⟨wn, hwn⟩
    let L := max wj.length wn.length
    let w : List Bool := List.ofFn fun i : Fin L ↦ cantorXor (t j) (t n) i
    have hmem : pad w = cantorXor (t j) (t n) := by
      ext i; have hlen : w.length = L := List.length_ofFn
      rcases lt_or_ge i L with hi | hi
      · change PiNat.prependWord w (fun _ ↦ false) i = _
        rw [PiNat.prependWord_apply_of_lt (hlen ▸ hi)]; simp [w]
      · change PiNat.prependWord w (fun _ ↦ false) i = _
        rw [PiNat.prependWord_apply_of_le (hlen ▸ hi)]
        have htj : t j i = false := by
          rw [← hwj]; exact PiNat.prependWord_apply_of_le (le_trans (le_max_left _ _) hi)
        have htn : t n i = false := by
          rw [← hwn]; exact PiNat.prependWord_apply_of_le (le_trans (le_max_right _ _) hi)
        simp [cantorXor, htj, htn]
    have hrt : cantorXor (t j) (t n) ∈ range t := by rw [← hD_eq, ← hmem]; exact ⟨w, rfl⟩
    rcases hrt with ⟨m, hm⟩; exact ⟨m, hm.symm⟩
  have hU_inv : ∀ w : List Bool, cantorTranslate (pad w) U = U := by
    intro w; have hrt : pad w ∈ range t := by rw [← hD_eq]; exact ⟨w, rfl⟩
    rcases hrt with ⟨j, hj⟩; rw [← hj]; ext x; simp only [U, mem_cantorTranslate_iff, mem_iUnion]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hD_closed n j; exact ⟨m, by rwa [← hm, cantorXor_assoc]⟩
    · obtain ⟨m, hm⟩ := hD_closed n j
      exact ⟨m, by rwa [← hm, cantorXor_assoc, cantorXor_cancel_left]⟩
  have hcyl_indep : ∀ w : List Bool,
      cantorMeasure (U ∩ PiNat.wordCylinder w) =
        cantorMeasure U * cantorMeasure (PiNat.wordCylinder w) := by
    intro w; let n := w.length
    have htrans_cyl : ∀ v : Fin n → Bool,
        cantorMeasure (U ∩ PiNat.wordCylinder (List.ofFn v)) =
          cantorMeasure (U ∩ PiNat.wordCylinder w) := by
      intro v
      let u : List Bool := List.ofFn fun i : Fin n ↦ xor (v i) w[i]
      let s : ℕ → Bool := pad u
      have hsU : cantorTranslate s U = U := hU_inv u
      have hs_lt : ∀ (i : ℕ) (hi : i < n), s i = xor (v ⟨i, hi⟩) w[i] := fun i hi ↦ by
        change PiNat.prependWord u (fun _ ↦ false) i = xor (v ⟨i, hi⟩) w[i]
        rw [PiNat.prependWord_apply_of_lt (by simpa [u] using hi)]; simp [u]
      have hsW : cantorTranslate s (PiNat.wordCylinder w) = PiNat.wordCylinder (List.ofFn v) := by
        ext y; simp only [mem_cantorTranslate_iff, PiNat.mem_wordCylinder_iff, List.length_ofFn]
        refine ⟨fun hy i hi ↦ ?_, fun hy i hi ↦ ?_⟩
        · have hwi := hy i hi; rw [cantorXor_apply, hs_lt i hi] at hwi
          simp only [List.getElem_ofFn]
          have hxor : ∀ a b c : Bool, xor (xor a b) c = b → c = a := by decide
          exact hxor (v ⟨i, hi⟩) w[i] (y i) hwi
        · have hvi := hy i hi; simp only [List.getElem_ofFn] at hvi
          rw [cantorXor_apply, hs_lt i hi, hvi]; cases v ⟨i, hi⟩ <;> cases w[i] <;> rfl
      calc
        cantorMeasure (U ∩ PiNat.wordCylinder (List.ofFn v))
          = cantorMeasure (cantorTranslate s U ∩ cantorTranslate s (PiNat.wordCylinder w)) := by
              rw [hsU, hsW]
        _ = cantorMeasure (cantorTranslate s (U ∩ PiNat.wordCylinder w)) := by
              rw [cantorTranslate_eq_preimage, cantorTranslate_eq_preimage,
                cantorTranslate_eq_preimage, preimage_inter]
        _ = cantorMeasure (U ∩ PiNat.wordCylinder w) := cantorMeasure_cantorTranslate s _
    have hunion : (⋃ v : Fin n → Bool, U ∩ PiNat.wordCylinder (List.ofFn v)) = U := by
      ext x; simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨fun i ↦ x i, hx, ?_⟩⟩
      rw [PiNat.mem_wordCylinder_iff]; intro i hi; simp
    have hdisj : Pairwise (Disjoint on fun v : Fin n → Bool ↦
        U ∩ PiNat.wordCylinder (List.ofFn v)) := by
      intro v₁ v₂ hne; refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (funext fun i ↦ ?_)
      have h₁ := PiNat.mem_wordCylinder_iff.mp hx₁.2 i.1 (by simp)
      have h₂ := PiNat.mem_wordCylinder_iff.mp hx₂.2 i.1 (by simp)
      simpa using h₁.symm.trans h₂
    have hsum : cantorMeasure U =
        ∑ v : Fin n → Bool, cantorMeasure (U ∩ PiNat.wordCylinder (List.ofFn v)) := by
      conv_lhs => rw [← hunion]
      rw [measure_iUnion hdisj (fun _ ↦ hU_meas.inter (PiNat.measurableSet_wordCylinder _)),
        tsum_fintype]
    rw [Finset.sum_congr rfl (fun v _ ↦ htrans_cyl v), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat] at hsum
    have hcancel : ((2 : ℝ≥0∞) ^ n) * ((1 / 2 : ℝ≥0∞) ^ n) = 1 := by
      rw [← mul_pow, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    calc
      cantorMeasure (U ∩ PiNat.wordCylinder w)
        = cantorMeasure (U ∩ PiNat.wordCylinder w) * (((2 : ℝ≥0∞) ^ n) * ((1 / 2 : ℝ≥0∞) ^ n)) := by
            rw [hcancel, mul_one]
      _ = ((2 : ℝ≥0∞) ^ n * cantorMeasure (U ∩ PiNat.wordCylinder w)) * ((1 / 2 : ℝ≥0∞) ^ n) := by
            ring
      _ = cantorMeasure U * cantorMeasure (PiNat.wordCylinder w) := by
            rw [← hsum, cantorMeasure_wordCylinder]
  have hU_one : cantorMeasure U = 1 := by
    by_contra hne1
    obtain ⟨O, hUO, hOo, hμO⟩ := exists_isOpen_lt_of_lt U 1 (lt_of_le_of_ne prob_le_one hne1)
    let maxCyl : Set (List Bool) :=
      {w : List Bool | PiNat.wordCylinder w ⊆ O ∧
        ∀ v : List Bool, v <+: w → v ≠ w → ¬ PiNat.wordCylinder v ⊆ O}
    have hO_eq : O = ⋃ w ∈ maxCyl, PiNat.wordCylinder w := by
      refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ hw ↦ hw.1)
      have hex := exists_wordCylinder_subset_of_mem_open hOo hx
      let k₀ := Nat.find hex; let w₀ := (PiNat.res x k₀).reverse
      have hx_mem : x ∈ PiNat.wordCylinder w₀ := by
        rw [PiNat.wordCylinder_reverse_res]; exact PiNat.self_mem_cylinder x k₀
      refine mem_iUnion₂.mpr ⟨w₀, ⟨Nat.find_spec hex, fun v hv hne hvO ↦ ?_⟩, hx_mem⟩
      have hwlen : w₀.length = k₀ := by simp [w₀]
      have hvlen : v.length < k₀ := lt_of_le_of_ne (hv.length_le.trans_eq hwlen) fun heq ↦
        hne (hv.eq_of_length (heq.trans hwlen.symm))
      have hv_eq : v = (PiNat.res x v.length).reverse := by
        have hcyl : PiNat.wordCylinder v = PiNat.wordCylinder (PiNat.res x v.length).reverse := by
          rw [PiNat.wordCylinder_reverse_res,
            ← PiNat.cylinder_eq_wordCylinder (hv.wordCylinder_subset hx_mem)]
        exact (PiNat.wordCylinder_subset_wordCylinder_iff.mp hcyl.symm.subset).eq_of_length
          (by simp)
      exact Nat.find_min hex hvlen (hv_eq ▸ hvO)
    have hdisj_max : maxCyl.Pairwise (Disjoint on PiNat.wordCylinder) := by
      intro w₁ hw₁ w₂ hw₂ hne; rw [Function.onFun, PiNat.disjoint_wordCylinder_iff]
      rintro (h12 | h21)
      · exact hw₂.2 w₁ h12 hne hw₁.1
      · exact hw₁.2 w₂ h21 hne.symm hw₂.1
    have hcnt_max : maxCyl.Countable := countable_univ.mono (subset_univ _)
    have hUO_meas : cantorMeasure (U ∩ O) = cantorMeasure U * cantorMeasure O := by
      rw [hO_eq, inter_iUnion₂,
        measure_biUnion hcnt_max (fun w₁ hw₁ w₂ hw₂ hne ↦
          (hdisj_max hw₁ hw₂ hne).mono inter_subset_right inter_subset_right)
          (fun w _ ↦ hU_meas.inter (PiNat.measurableSet_wordCylinder w)),
        measure_biUnion hcnt_max hdisj_max (fun w _ ↦ PiNat.measurableSet_wordCylinder w)]
      exact (tsum_congr fun p : maxCyl ↦ hcyl_indep p.1).trans ENNReal.tsum_mul_left
    rw [inter_eq_left.mpr hUO] at hUO_meas
    have hlt_mul : cantorMeasure U * cantorMeasure O < cantorMeasure U * 1 :=
      ENNReal.mul_lt_mul_right hU_pos (measure_ne_top _ _) hμO
    rw [mul_one] at hlt_mul; exact hlt_mul.ne hUO_meas.symm
  exact ⟨t, (cantorMeasure_compl_eq_zero_iff hU_meas.nullMeasurableSet).mpr hU_one⟩

/-- The intersection of fewer than $\mathrm{cov}(\mathcal{N})$ null-measurable subsets of
`ℕ → Bool` of `cantorMeasure` $1$ with any null-measurable subset $B \subseteq 2^\omega$ of
positive `cantorMeasure` is nonempty. -/
theorem nonempty_iInter_inter_of_card_lt_covNull {I : Type} (hI : #I < covNull)
    {F : I → Set (ℕ → Bool)} (hF_meas : ∀ i, NullMeasurableSet (F i) cantorMeasure)
    (hF_one : ∀ i, cantorMeasure (F i) = 1) {B : Set (ℕ → Bool)}
    (hB_meas : NullMeasurableSet B cantorMeasure) (hB : cantorMeasure B ≠ 0) :
    ((⋂ i, F i) ∩ B).Nonempty := by
  have hcov_inf : ℵ₀ < covNull := Cardinal.aleph_one_le_iff.mp aleph_one_le_covNull
  obtain ⟨B₀, hB₀_sub, hB₀_meas, hB₀_ae⟩ := hB_meas.exists_measurable_subset_ae_eq
  obtain ⟨t, ht_null⟩ := exists_countable_translates_compl_null hB₀_meas (measure_congr hB₀_ae ▸ hB)
  by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
  have hB₀_cov : B₀ ⊆ ⋃ i : I, (F i)ᶜ := fun x hx ↦ by
    by_contra hall; rw [mem_iUnion, not_exists] at hall
    exact eq_empty_iff_forall_notMem.mp hempty x
      ⟨mem_iInter.mpr fun i ↦ not_not.mp (hall i), hB₀_sub hx⟩
  let U : Set (ℕ → Bool) := ⋃ n : ℕ, cantorTranslate (t n) B₀
  let 𝒜 : Set (Set (ℕ → Bool)) :=
    insert Uᶜ (range fun p : ℕ × I ↦ cantorTranslate (t p.1) (F p.2)ᶜ)
  have hcov_univ : ⋃₀ 𝒜 = Set.univ := by
    ext x; simp only [𝒜, sUnion_insert, sUnion_range, mem_union, mem_compl_iff, mem_iUnion,
      Prod.exists, mem_univ, iff_true]
    by_cases hxU : x ∈ U
    · rcases mem_iUnion.mp hxU with ⟨n, hn⟩
      rcases mem_iUnion.mp (hB₀_cov (mem_cantorTranslate_iff.mp hn)) with ⟨i, hi⟩
      exact Or.inr ⟨n, i, mem_cantorTranslate_iff.mpr hi⟩
    · exact Or.inl hxU
  have hnull_𝒜 : ∀ N ∈ 𝒜, cantorMeasure N = 0 := by
    intro N hN; rcases mem_insert_iff.mp hN with rfl | ⟨⟨n, i⟩, rfl⟩
    · exact ht_null
    · rw [cantorMeasure_cantorTranslate]
      exact (cantorMeasure_compl_eq_zero_iff (hF_meas i)).mpr (hF_one i)
  have hcard_𝒜 : #𝒜 < covNull := by
    have hle : #𝒜 ≤ 1 + #(ℕ × I) := by
      calc
        #𝒜 ≤ #(range fun p : ℕ × I ↦ cantorTranslate (t p.1) (F p.2)ᶜ) + 1 :=
          Cardinal.mk_insert_le
        _ = 1 + #(range fun p : ℕ × I ↦ cantorTranslate (t p.1) (F p.2)ᶜ) := add_comm _ _
        _ ≤ 1 + #(ℕ × I) := add_le_add le_rfl Cardinal.mk_range_le
    have hprod_lt : #(ℕ × I) < covNull := by
      rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id]
      rcases lt_or_ge #I ℵ₀ with hI_fin | hI_inf
      · rcases eq_or_ne #I 0 with h0 | hne0
        · rw [h0, mul_zero]; exact lt_of_le_of_lt (zero_le : (0 : Cardinal) ≤ ℵ₀) hcov_inf
        · rwa [Cardinal.mul_eq_left le_rfl hI_fin.le hne0]
      · rwa [Cardinal.mul_eq_right hI_inf hI_inf Cardinal.aleph0_ne_zero]
    exact hle.trans_lt
      (Cardinal.add_lt_of_lt hcov_inf.le (Cardinal.one_lt_aleph0.trans hcov_inf) hprod_lt)
  exact hcard_𝒜.not_ge (covNull_le_of_sUnion_eq_univ hnull_𝒜 hcov_univ)

/-- Convenience specialization of `nonempty_iInter_inter_of_card_lt_covNull` when `B` is Borel
measurable. -/
theorem nonempty_iInter_inter_of_card_lt_covNull_of_measurableSet {I : Type} (hI : #I < covNull)
    {F : I → Set (ℕ → Bool)} (hF_meas : ∀ i, NullMeasurableSet (F i) cantorMeasure)
    (hF_one : ∀ i, cantorMeasure (F i) = 1) {B : Set (ℕ → Bool)} (hB_meas : MeasurableSet B)
    (hB : cantorMeasure B ≠ 0) : ((⋂ i, F i) ∩ B).Nonempty :=
  nonempty_iInter_inter_of_card_lt_covNull hI hF_meas hF_one hB_meas.nullMeasurableSet hB

/-- The intersection of fewer than $\mathrm{cov}(\mathcal{N})$ null-measurable subsets of
`ℕ → Bool` of `cantorMeasure` $1$ is nonempty. -/
theorem nonempty_iInter_of_card_lt_covNull {I : Type} (hI : #I < covNull)
    {F : I → Set (ℕ → Bool)} (hF_meas : ∀ i, NullMeasurableSet (F i) cantorMeasure)
    (hF_one : ∀ i, cantorMeasure (F i) = 1) : (⋂ i, F i).Nonempty := by
  simpa using nonempty_iInter_inter_of_card_lt_covNull_of_measurableSet hI hF_meas hF_one
    MeasurableSet.univ (by simp)

/-- The **cofinality of the null ideal** $\mathrm{cof}(\mathcal{N})$ on `ℕ → Bool`: the minimum
cardinality of a cofinal family of `cantorMeasure`-null sets. -/
noncomputable def cofNull : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
    (∀ N ∈ 𝒜, cantorMeasure N = 0) ∧
    (∀ M : Set (ℕ → Bool), cantorMeasure M = 0 → ∃ N ∈ 𝒜, M ⊆ N) ∧ #𝒜 = κ}

/-- Definitional unfolding of `cofNull`. -/
theorem cofNull_def :
    cofNull = sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ N ∈ 𝒜, cantorMeasure N = 0) ∧
      (∀ M : Set (ℕ → Bool), cantorMeasure M = 0 → ∃ N ∈ 𝒜, M ⊆ N) ∧ #𝒜 = κ} := rfl

/-- Any cofinal family of `cantorMeasure`-null sets bounds `cofNull ≤ #𝒜`. -/
theorem cofNull_le_of_cofinal {𝒜 : Set (Set (ℕ → Bool))}
    (hnull : ∀ N ∈ 𝒜, cantorMeasure N = 0)
    (hcof : ∀ M : Set (ℕ → Bool), cantorMeasure M = 0 → ∃ N ∈ 𝒜, M ⊆ N) : cofNull ≤ #𝒜 := by
  rw [cofNull_def]; exact csInf_le' ⟨𝒜, hnull, hcof, rfl⟩

/-- Attainment of `cofNull` by a cofinal family of `cantorMeasure`-null sets. -/
theorem exists_cofNull_family :
    ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ N ∈ 𝒜, cantorMeasure N = 0) ∧
      (∀ M : Set (ℕ → Bool), cantorMeasure M = 0 → ∃ N ∈ 𝒜, M ⊆ N) ∧ #𝒜 = cofNull := by
  let S : Set (Set (ℕ → Bool)) := {N : Set (ℕ → Bool) | cantorMeasure N = 0}
  have hne : {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ N ∈ 𝒜, cantorMeasure N = 0) ∧
      (∀ M : Set (ℕ → Bool), cantorMeasure M = 0 → ∃ N ∈ 𝒜, M ⊆ N) ∧ #𝒜 = κ}.Nonempty :=
    ⟨#S, S, fun _ hN ↦ hN, fun M hM ↦ ⟨M, hM, Subset.rfl⟩, rfl⟩
  rw [cofNull_def]; exact csInf_mem hne

/-- Every cofinal family of null sets covers Cantor space: $\mathrm{cov}(\mathcal{N}) \le
\mathrm{cof}(\mathcal{N})$. -/
theorem covNull_le_cofNull : covNull ≤ cofNull := by
  obtain ⟨𝒜, hnull, hcof, hcard⟩ := exists_cofNull_family; rw [← hcard]
  refine covNull_le_of_sUnion_eq_univ hnull (eq_univ_iff_forall.mpr fun x ↦ ?_)
  obtain ⟨N, hN𝒜, hxN⟩ := hcof {x} (cantorMeasure_singleton x)
  exact mem_sUnion.mpr ⟨N, hN𝒜, hxN rfl⟩

/-- Countable lower bound $\aleph_1 \le \mathrm{cof}(\mathcal{N})$. -/
theorem aleph_one_le_cofNull : Cardinal.aleph 1 ≤ cofNull :=
  aleph_one_le_covNull.trans covNull_le_cofNull

/-- Continuum upper bound $\mathrm{cof}(\mathcal{N}) \le \mathfrak{c}$ via $G_\delta$ measure-zero
envelopes. -/
theorem cofNull_le_continuum : cofNull ≤ 𝔠 := by
  let 𝒜 : Set (Set (ℕ → Bool)) := {G : Set (ℕ → Bool) | IsGδ G ∧ cantorMeasure G = 0}
  have hcof : ∀ M : Set (ℕ → Bool), cantorMeasure M = 0 → ∃ G ∈ 𝒜, M ⊆ G := fun M hM ↦ by
    choose U hMU hUo hμU using fun n : ℕ ↦
      exists_isOpen_lt_of_lt M ((1 / 2 : ℝ≥0∞) ^ n) (by
        rw [hM]; exact ENNReal.pow_pos (by norm_num) n)
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    refine ⟨⋂ n, U n, ⟨IsGδ.iInter_of_isOpen hUo, ?_⟩, subset_iInter hMU⟩
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend
      (Eventually.of_forall fun n ↦ (measure_mono (iInter_subset U n)).trans (hμU n).le))
  calc
    cofNull ≤ #𝒜 := cofNull_le_of_cofinal (fun _ hG ↦ hG.2) hcof
    _ ≤ #{G : Set (ℕ → Bool) | IsGδ G} := Cardinal.mk_le_mk_of_subset fun _ hG ↦ hG.1
    _ ≤ 𝔠 := card_isGδ_le_continuum (ℕ → Bool)

/-- The **$F_\sigma$-null uniformity number**: the minimum cardinality of a subset of `ℕ → Bool`
that cannot be covered by an $F_\sigma$-set of `cantorMeasure` zero. -/
noncomputable def nonFsigmaNull : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ Y : Set (ℕ → Bool),
    (¬ ∃ F : Set (ℕ → Bool), IsFsigma F ∧ cantorMeasure F = 0 ∧ Y ⊆ F) ∧ #Y = κ}

/-- Definitional unfolding of `nonFsigmaNull`. -/
theorem nonFsigmaNull_def :
    nonFsigmaNull = sInf {κ : Cardinal.{0} | ∃ Y : Set (ℕ → Bool),
      (¬ ∃ F : Set (ℕ → Bool), IsFsigma F ∧ cantorMeasure F = 0 ∧ Y ⊆ F) ∧ #Y = κ} := rfl

private lemma nonFsigmaNull_set_nonempty :
    {κ : Cardinal.{0} | ∃ Y : Set (ℕ → Bool),
      (¬ ∃ F : Set (ℕ → Bool), IsFsigma F ∧ cantorMeasure F = 0 ∧ Y ⊆ F) ∧ #Y = κ}.Nonempty := by
  refine ⟨#(Set.univ : Set (ℕ → Bool)), Set.univ, ?_, rfl⟩
  rintro ⟨F, -, hF0, hunivF⟩
  have h1 : cantorMeasure F = 1 :=
    le_antisymm prob_le_one (cantorMeasure_univ ▸ measure_mono hunivF)
  exact one_ne_zero (h1.symm.trans hF0)

/-- Every subset $Y \subseteq 2^\omega$ of cardinality strictly less than `nonFsigmaNull` can be
covered by an $F_\sigma$-set of `cantorMeasure` zero. -/
theorem exists_isFsigma_measure_zero_superset_of_card_lt_nonFsigmaNull {Y : Set (ℕ → Bool)}
    (hY : #Y < nonFsigmaNull) :
    ∃ F : Set (ℕ → Bool), IsFsigma F ∧ cantorMeasure F = 0 ∧ Y ⊆ F := by
  by_contra hno; rw [nonFsigmaNull_def] at hY; exact hY.not_ge (csInf_le' ⟨Y, hno, rfl⟩)

/-- Every $F_\sigma$-subset of `ℕ → Bool` of `cantorMeasure` zero is meager in `ℕ → Bool`. -/
theorem IsFsigma.isMeagre_of_cantorMeasure_eq_zero {F : Set (ℕ → Bool)} (hF : IsFsigma F)
    (hnull : cantorMeasure F = 0) : IsMeagre F := by
  obtain ⟨C, hC, rfl⟩ := hF
  refine isMeagre_iUnion fun n ↦ ((hC n).isNowhereDense_iff.mpr ?_).isMeagre
  rw [eq_empty_iff_forall_notMem]; intro x hx
  obtain ⟨m, hm⟩ := exists_wordCylinder_subset_of_mem_open isOpen_interior hx
  have hsub : PiNat.wordCylinder (PiNat.res x m).reverse ⊆ ⋃ k, C k :=
    hm.trans (interior_subset.trans (subset_iUnion C n))
  have hpos : cantorMeasure (PiNat.wordCylinder (PiNat.res x m).reverse) ≠ 0 := by
    rw [cantorMeasure_wordCylinder]; exact pow_ne_zero _ (by norm_num)
  exact hpos (measure_mono_null hsub hnull)

/-- Countable lower bound $\aleph_1 \le \mathrm{non}(\mathcal{E})$. -/
theorem aleph_one_le_nonFsigmaNull : Cardinal.aleph 1 ≤ nonFsigmaNull := by
  obtain ⟨Y, hY, hcard⟩ :
      ∃ Y : Set (ℕ → Bool),
        (¬ ∃ F : Set (ℕ → Bool), IsFsigma F ∧ cantorMeasure F = 0 ∧ Y ⊆ F) ∧
        #Y = nonFsigmaNull := by
    rw [nonFsigmaNull_def]; exact csInf_mem nonFsigmaNull_set_nonempty
  rw [← hcard, Cardinal.aleph_one_le_iff]; by_contra hle
  have hcnt : Y.Countable := Cardinal.le_aleph0_iff_set_countable.mp (not_lt.mp hle)
  exact hY ⟨Y, isFsigma_of_countable hcnt, cantorMeasure_countable hcnt, Subset.rfl⟩

/-- Continuum upper bound `nonFsigmaNull ≤ 𝔠`. -/
theorem nonFsigmaNull_le_continuum : nonFsigmaNull ≤ 𝔠 := by
  have hle : nonFsigmaNull ≤ #(Set.univ : Set (ℕ → Bool)) := by
    rw [nonFsigmaNull_def]; refine csInf_le' ⟨Set.univ, ?_, rfl⟩
    rintro ⟨F, -, hF0, hunivF⟩
    have h1 : cantorMeasure F = 1 :=
      le_antisymm prob_le_one (cantorMeasure_univ ▸ measure_mono hunivF)
    exact one_ne_zero (h1.symm.trans hF0)
  exact hle.trans_eq (Cardinal.mk_univ.trans mk_cantorSpace_eq_continuum)

/-- The **covering number of the meager ideal** $\mathrm{cov}(\mathcal{M})$ on `ℕ → Bool`: the
minimum cardinality of a family of meager subsets covering `ℕ → Bool`. -/
noncomputable def covMeager : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} |
    ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ M ∈ 𝒜, IsMeagre M) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ}

/-- Definitional unfolding of `covMeager`. -/
theorem covMeager_def :
    covMeager = sInf {κ : Cardinal.{0} |
      ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ M ∈ 𝒜, IsMeagre M) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ} := rfl

/-- Any covering family of meager sets in `ℕ → Bool` bounds `covMeager ≤ #𝒜`. -/
theorem covMeager_le_of_sUnion_eq_univ {𝒜 : Set (Set (ℕ → Bool))}
    (hmeag : ∀ M ∈ 𝒜, IsMeagre M) (hcov : ⋃₀ 𝒜 = Set.univ) : covMeager ≤ #𝒜 := by
  rw [covMeager_def]; exact csInf_le' ⟨𝒜, hmeag, hcov, rfl⟩

/-- Attainment of `covMeager` by a covering family of meager sets in `ℕ → Bool`. -/
theorem exists_covMeager_family :
    ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ M ∈ 𝒜, IsMeagre M) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = covMeager := by
  let S : Set (Set (ℕ → Bool)) := range fun x : ℕ → Bool ↦ ({x} : Set (ℕ → Bool))
  have hne : {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ M ∈ 𝒜, IsMeagre M) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ}.Nonempty :=
    ⟨#S, S, by rintro _ ⟨x, rfl⟩; exact (countable_singleton x).isMeagre,
      by ext x; simp [S], rfl⟩
  rw [covMeager_def]; exact csInf_mem hne

/-- Baire category lower bound $\aleph_1 \le \mathrm{cov}(\mathcal{M})$. -/
theorem aleph_one_le_covMeager : Cardinal.aleph 1 ≤ covMeager := by
  obtain ⟨𝒜, hmeag, hcov, hcard⟩ := exists_covMeager_family
  rw [← hcard, Cardinal.aleph_one_le_iff]; by_contra hle
  have hcnt : 𝒜.Countable := Cardinal.le_aleph0_iff_set_countable.mp (not_lt.mp hle)
  have huniv_meag : IsMeagre (Set.univ : Set (ℕ → Bool)) := by
    rw [← hcov, sUnion_eq_biUnion]; exact isMeagre_biUnion hcnt hmeag
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty huniv_meag

/-- Continuum upper bound $\mathrm{cov}(\mathcal{M}) \le \mathfrak{c}$. -/
theorem covMeager_le_continuum : covMeager ≤ 𝔠 := by
  let S : Set (Set (ℕ → Bool)) := range fun x : ℕ → Bool ↦ ({x} : Set (ℕ → Bool))
  calc
    covMeager ≤ #S := covMeager_le_of_sUnion_eq_univ
      (by rintro _ ⟨x, rfl⟩; exact (countable_singleton x).isMeagre) (by ext x; simp [S])
    _ ≤ #(ℕ → Bool) := Cardinal.mk_range_le
    _ = 𝔠 := mk_cantorSpace_eq_continuum

/-- The intersection of fewer than $\mathrm{cov}(\mathcal{M})$ residual subsets of `ℕ → Bool` is
nonempty. -/
theorem nonempty_iInter_of_card_lt_covMeager {I : Type} (hI : #I < covMeager)
    {F : I → Set (ℕ → Bool)} (hF : ∀ i, F i ∈ residual (ℕ → Bool)) :
    (⋂ i, F i).Nonempty := by
  by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
  let 𝒜 : Set (Set (ℕ → Bool)) := range fun i : I ↦ (F i)ᶜ
  have hcov : ⋃₀ 𝒜 = Set.univ := by rw [sUnion_range, ← compl_iInter, hempty, compl_empty]
  have hmeag : ∀ M ∈ 𝒜, IsMeagre M := by
    rintro _ ⟨i, rfl⟩; change (F i)ᶜᶜ ∈ residual (ℕ → Bool); simpa using hF i
  exact hI.not_ge ((covMeager_le_of_sUnion_eq_univ hmeag hcov).trans Cardinal.mk_range_le)

/-- The intersection of fewer than $\mathrm{cov}(\mathcal{M})$ residual subsets of `ℕ → Bool` with
any subset $U \subseteq 2^\omega$ having nonempty interior is nonempty. -/
theorem nonempty_iInter_inter_of_interior_nonempty_of_card_lt_covMeager {I : Type}
    (hI : #I < covMeager) {F : I → Set (ℕ → Bool)} (hF : ∀ i, F i ∈ residual (ℕ → Bool))
    {U : Set (ℕ → Bool)} (hU : (interior U).Nonempty) :
    ((⋂ i, F i) ∩ U).Nonempty := by
  rcases hU with ⟨x₀, hx₀⟩
  obtain ⟨m, hm⟩ := exists_wordCylinder_subset_of_mem_open isOpen_interior hx₀
  let w : List Bool := (PiNat.res x₀ m).reverse
  have hpull : ∀ i : I, PiNat.prependWord w ⁻¹' F i ∈ residual (ℕ → Bool) := fun i ↦
    tendsto_residual_of_isOpenMap (PiNat.continuous_prependWord w)
      (PiNat.isOpenEmbedding_prependWord w).isOpenMap (hF i)
  obtain ⟨z, hz⟩ := nonempty_iInter_of_card_lt_covMeager hI hpull
  exact ⟨PiNat.prependWord w z, mem_iInter.mpr fun i ↦ mem_iInter.mp hz i,
    (hm.trans interior_subset) (PiNat.prependWord_mem_wordCylinder w z)⟩

/-- The intersection of fewer than $\mathrm{cov}(\mathcal{M})$ residual subsets of `ℕ → Bool` with
any non-meager Baire-measurable subset $U \subseteq 2^\omega$ is nonempty. -/
theorem nonempty_iInter_inter_of_card_lt_covMeager {I : Type} (hI : #I < covMeager)
    {F : I → Set (ℕ → Bool)} (hF : ∀ i, F i ∈ residual (ℕ → Bool))
    {U : Set (ℕ → Bool)} (hU_bm : BaireMeasurableSet U) (hU : ¬ IsMeagre U) :
    ((⋂ i, F i) ∩ U).Nonempty := by
  obtain ⟨V, hVo, hUV⟩ := hU_bm.residualEq_isOpen
  have hV_ne : V.Nonempty := by
    by_contra hVe; rw [not_nonempty_iff_eq_empty] at hVe; subst hVe
    exact hU (by
      change Uᶜ ∈ residual (ℕ → Bool)
      filter_upwards [hUV] with x (hx : x ∈ U ↔ x ∈ (∅ : Set (ℕ → Bool))); simp [hx])
  have hdiff_meag : IsMeagre (V \ U) := by
    change (V \ U)ᶜ ∈ residual (ℕ → Bool)
    filter_upwards [hUV] with x (hx : x ∈ U ↔ x ∈ V); simp [Set.mem_sdiff, hx]
  let F' : Option I → Set (ℕ → Bool) := fun o ↦
    match o with | none => (V \ U)ᶜ | some i => F i
  have hF'_res : ∀ o : Option I, F' o ∈ residual (ℕ → Bool) := fun o ↦ by
    cases o with | none => exact hdiff_meag | some i => exact hF i
  have hcard_opt : #(Option I) < covMeager := by
    have hcov_inf : ℵ₀ < covMeager := Cardinal.aleph_one_le_iff.mp aleph_one_le_covMeager
    rw [Cardinal.mk_option]
    exact Cardinal.add_lt_of_lt hcov_inf.le hI (Cardinal.one_lt_aleph0.trans hcov_inf)
  obtain ⟨x, hxF', hxV⟩ := nonempty_iInter_inter_of_interior_nonempty_of_card_lt_covMeager
    hcard_opt hF'_res (U := V) (by rwa [hVo.interior_eq])
  exact ⟨x, mem_iInter.mpr fun i ↦ mem_iInter.mp hxF' (some i),
    by_contra fun hx_notU ↦ mem_iInter.mp hxF' none ⟨hxV, hx_notU⟩⟩

/-- The **cofinality of the meager ideal** $\mathrm{cof}(\mathcal{M})$ on `ℕ → Bool`: the minimum
cardinality of a cofinal family of meager sets in `ℕ → Bool`. -/
noncomputable def cofMeager : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
    (∀ M ∈ 𝒜, IsMeagre M) ∧
    (∀ A : Set (ℕ → Bool), IsMeagre A → ∃ M ∈ 𝒜, A ⊆ M) ∧ #𝒜 = κ}

/-- Definitional unfolding of `cofMeager`. -/
theorem cofMeager_def :
    cofMeager = sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ M ∈ 𝒜, IsMeagre M) ∧
      (∀ A : Set (ℕ → Bool), IsMeagre A → ∃ M ∈ 𝒜, A ⊆ M) ∧ #𝒜 = κ} := rfl

/-- Attainment of `cofMeager` by a cofinal family of meager sets in `ℕ → Bool`. -/
theorem exists_cofMeager_family :
    ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ M ∈ 𝒜, IsMeagre M) ∧
      (∀ A : Set (ℕ → Bool), IsMeagre A → ∃ M ∈ 𝒜, A ⊆ M) ∧ #𝒜 = cofMeager := by
  let S : Set (Set (ℕ → Bool)) := {M : Set (ℕ → Bool) | IsMeagre M}
  have hne : {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ M ∈ 𝒜, IsMeagre M) ∧
      (∀ A : Set (ℕ → Bool), IsMeagre A → ∃ M ∈ 𝒜, A ⊆ M) ∧ #𝒜 = κ}.Nonempty :=
    ⟨#S, S, fun _ hM ↦ hM, fun A hA ↦ ⟨A, hA, Subset.rfl⟩, rfl⟩
  rw [cofMeager_def]; exact csInf_mem hne

/-- Every cofinal family of meager sets covers Cantor space: $\mathrm{cov}(\mathcal{M}) \le
\mathrm{cof}(\mathcal{M})$. -/
theorem covMeager_le_cofMeager : covMeager ≤ cofMeager := by
  obtain ⟨𝒜, hmeag, hcof, hcard⟩ := exists_cofMeager_family; rw [← hcard]
  refine covMeager_le_of_sUnion_eq_univ hmeag (eq_univ_iff_forall.mpr fun x ↦ ?_)
  obtain ⟨M, hM𝒜, hxM⟩ := hcof {x} (countable_singleton x).isMeagre
  exact mem_sUnion.mpr ⟨M, hM𝒜, hxM rfl⟩

/-- Baire category lower bound $\aleph_1 \le \mathrm{cof}(\mathcal{M})$. -/
theorem aleph_one_le_cofMeager : Cardinal.aleph 1 ≤ cofMeager :=
  aleph_one_le_covMeager.trans covMeager_le_cofMeager

/-- Continuum upper bound $\mathrm{cof}(\mathcal{M}) \le \mathfrak{c}$ via $F_\sigma$ meager
envelopes. -/
theorem cofMeager_le_continuum : cofMeager ≤ 𝔠 := by
  let 𝒜 : Set (Set (ℕ → Bool)) := {F : Set (ℕ → Bool) | IsFsigma F ∧ IsMeagre F}
  have hcof : ∀ A : Set (ℕ → Bool), IsMeagre A → ∃ F ∈ 𝒜, A ⊆ F := fun A hA ↦ by
    obtain ⟨t, ht_sub, ht_Gδ, ht_dense⟩ := mem_residual.mp hA
    refine ⟨tᶜ, ⟨isFsigma_iff_isGδ_compl.mpr (by rw [compl_compl]; exact ht_Gδ), ?_⟩,
      subset_compl_comm.mp ht_sub⟩
    change tᶜᶜ ∈ residual (ℕ → Bool); simpa using residual_of_dense_Gδ ht_Gδ ht_dense
  have hle : cofMeager ≤ #𝒜 := by
    rw [cofMeager_def]; exact csInf_le' ⟨𝒜, fun _ hF ↦ hF.2, hcof, rfl⟩
  calc
    cofMeager ≤ #𝒜 := hle
    _ ≤ #{F : Set (ℕ → Bool) | IsFsigma F} := Cardinal.mk_le_mk_of_subset fun _ hF ↦ hF.1
    _ ≤ 𝔠 := card_isFsigma_le_continuum (ℕ → Bool)

/-! ### 5. Covering and selection predicates on subsets -/

section CoveringPredicates

variable {E : Type*} [TopologicalSpace E]

private lemma ambientOpenLift_iff {X : Set E} {P : (ℕ → Set X) → Prop}
    (hP_congr : ∀ {A B : ℕ → Set X}, (∀ n, A n = B n) → P A → P B) :
    (∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ (𝒰 n) = Set.univ) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ P (fun n ↦ ⋃₀ (ℱ n))) ↔
    (∀ 𝒰 : ℕ → Set (Set E), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ X ⊆ ⋃₀ (𝒰 n)) →
      ∃ ℱ : ℕ → Set (Set E), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧
        P (fun n ↦ ((↑) : X → E) ⁻¹' ⋃₀ (ℱ n))) := by
  classical
  refine ⟨fun hX 𝒰 h𝒰 ↦ ?_, fun hAmb 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨𝒢, h𝒢, hP⟩ := hX (fun n ↦ (fun U ↦ ((↑) : X → E) ⁻¹' U) '' 𝒰 n) fun n ↦
      ⟨by rintro _ ⟨U, hU, rfl⟩; exact ((h𝒰 n).1 U hU).preimage continuous_subtype_val,
       eq_univ_iff_forall.mpr fun x ↦
         let ⟨U, hU, hxU⟩ := mem_sUnion.mp ((h𝒰 n).2 x.2)
         mem_sUnion.mpr ⟨((↑) : X → E) ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩⟩
    have hex_l : ∀ n (V : 𝒢 n), ∃ U ∈ 𝒰 n, ((↑) : X → E) ⁻¹' U = V.1 := fun n V ↦ (h𝒢 n).1 V.2
    choose liftU hlift_mem hlift_eq using hex_l
    refine ⟨fun n ↦ range (liftU n), fun n ↦ ⟨by rintro _ ⟨V, rfl⟩; exact hlift_mem n V, ?_⟩,
      hP_congr (fun n ↦ ?_) hP⟩
    · have : Finite (𝒢 n) := (h𝒢 n).2.to_subtype; exact finite_range (liftU n)
    · ext x; simp only [mem_sUnion, mem_preimage, mem_range, Subtype.exists]
      refine ⟨fun ⟨V, hV, hxV⟩ ↦ ⟨liftU n ⟨V, hV⟩, ⟨V, hV, rfl⟩, ?_⟩,
        fun ⟨_, ⟨V, hV, rfl⟩, hxU⟩ ↦ ⟨V, hV, ?_⟩⟩
      · change x ∈ ((↑) : X → E) ⁻¹' liftU n ⟨V, hV⟩
        rw [hlift_eq n ⟨V, hV⟩]; exact hxV
      · have heq : ((↑) : X → E) ⁻¹' liftU n ⟨V, hV⟩ = V := hlift_eq n ⟨V, hV⟩
        rw [← heq]; exact hxU
  · choose ambW hamb_open hamb_eq using fun n (U : 𝒰 n) ↦
      isOpen_induced_iff.mp ((h𝒰 n).1 U.1 U.2)
    obtain ⟨𝒢, h𝒢, hP⟩ := hAmb (fun n ↦ range (ambW n)) fun n ↦
      ⟨by rintro _ ⟨U, rfl⟩; exact hamb_open n U, fun x hx ↦ by
        rcases mem_sUnion.mp ((h𝒰 n).2.symm ▸ mem_univ (⟨x, hx⟩ : X)) with ⟨U, hU, hxU⟩
        refine mem_sUnion.mpr ⟨ambW n ⟨U, hU⟩, mem_range_self _, ?_⟩
        change (⟨x, hx⟩ : X) ∈ ((↑) : X → E) ⁻¹' ambW n ⟨U, hU⟩
        rw [hamb_eq n ⟨U, hU⟩]; exact hxU⟩
    refine ⟨fun n ↦ (fun W ↦ ((↑) : X → E) ⁻¹' W) '' 𝒢 n,
      fun n ↦ ⟨?_, (h𝒢 n).2.image _⟩, hP_congr (fun n ↦ ?_) hP⟩
    · rintro _ ⟨W, hW, rfl⟩; rcases (h𝒢 n).1 hW with ⟨U, rfl⟩
      change ((↑) : X → E) ⁻¹' ambW n U ∈ 𝒰 n; rw [hamb_eq n U]; exact U.2
    · ext x; simp

/-- A subset $X \subseteq E$ has the **Menger property** if for every sequence $(\mathcal{U}_n)$ of
open covers of $X$ (in its subspace topology), there exist finite subfamilies
$\mathcal{F}_n \subseteq \mathcal{U}_n$ such that $\bigcup_{n \in \mathbb{N}} \bigcup \mathcal{F}_n
= X$. -/
def IsMengerSet (X : Set E) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ (𝒰 n) = Set.univ) →
    ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ (⋃ n, ⋃₀ (ℱ n)) = Set.univ

theorem isMengerSet_def (X : Set E) :
    IsMengerSet X = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ (𝒰 n) = Set.univ) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ (⋃ n, ⋃₀ (ℱ n)) = Set.univ) :=
  rfl

@[grind =] theorem isMengerSet_iff {X : Set E} :
    IsMengerSet X ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ (𝒰 n) = Set.univ) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ (⋃ n, ⋃₀ (ℱ n)) = Set.univ :=
  Iff.rfl

/-- Characterization of `IsMengerSet X` via sequences of open families in the ambient space `E`
covering `X`. -/
theorem isMengerSet_iff_ambient {X : Set E} :
    IsMengerSet X ↔ ∀ 𝒰 : ℕ → Set (Set E),
      (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ X ⊆ ⋃₀ (𝒰 n)) →
      ∃ ℱ : ℕ → Set (Set E), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ X ⊆ ⋃ n, ⋃₀ (ℱ n) := by
  refine (ambientOpenLift_iff (P := fun A ↦ (⋃ n, A n) = Set.univ)
    (fun hEq h ↦ by simp_rw [← hEq]; exact h)).trans ?_
  simp only [← preimage_iUnion, eq_univ_iff_forall, Subtype.forall, mem_preimage, subset_def]

/-- A subset $X \subseteq E$ has the **Hurewicz property** if for every sequence $(\mathcal{U}_n)$
of open covers of $X$ (in its subspace topology), there exist finite subfamilies
$\mathcal{F}_n \subseteq \mathcal{U}_n$ such that every $x \in X$ belongs to
$\bigcup \mathcal{F}_n$ for all but finitely many $n$. -/
def IsHurewiczSet (X : Set E) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ (𝒰 n) = Set.univ) →
    ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧
      ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n)

theorem isHurewiczSet_def (X : Set E) :
    IsHurewiczSet X = (∀ 𝒰 : ℕ → Set (Set X),
      (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ (𝒰 n) = Set.univ) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧
        ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n)) := rfl

@[grind =] theorem isHurewiczSet_iff {X : Set E} :
    IsHurewiczSet X ↔ ∀ 𝒰 : ℕ → Set (Set X),
      (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ (𝒰 n) = Set.univ) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧
        ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n) := Iff.rfl

/-- Cofinite-set formulation of `IsHurewiczSet`, matching `{n | x ∉ ⋃₀ (ℱ n)}.Finite`. -/
theorem isHurewiczSet_iff_cofinite {X : Set E} :
    IsHurewiczSet X ↔ ∀ 𝒰 : ℕ → Set (Set X),
      (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ (𝒰 n) = Set.univ) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧
        ∀ x : X, {n : ℕ | x ∉ ⋃₀ (ℱ n)}.Finite := by
  have hev : ∀ P : ℕ → Prop, (∀ᶠ n in atTop, P n) ↔ {n : ℕ | ¬ P n}.Finite := fun P ↦ by
    rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  simp_rw [isHurewiczSet_iff, hev]

/-- Characterization of `IsHurewiczSet X` via sequences of open families in the ambient space `E`
covering `X`. -/
theorem isHurewiczSet_iff_ambient {X : Set E} :
    IsHurewiczSet X ↔ ∀ 𝒰 : ℕ → Set (Set E),
      (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ X ⊆ ⋃₀ (𝒰 n)) →
      ∃ ℱ : ℕ → Set (Set E), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧
        ∀ x ∈ X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n) := by
  refine (ambientOpenLift_iff (P := fun A ↦ ∀ x : X, ∀ᶠ n in atTop, x ∈ A n)
    (fun hEq h x ↦ (h x).mono fun n hn ↦ hEq n ▸ hn)).trans ?_
  simp only [Subtype.forall, mem_preimage]

/-- Selection property $\mathsf{S}_1(\Gamma, \mathcal{O})$ on $X \subseteq E$: for every sequence
$(\mathcal{U}_n)$ of open $\gamma$-covers of $X$, there exist $U_n \in \mathcal{U}_n$ whose union
covers $X$. -/
def IsS1GammaO (X : Set E) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
    ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ (⋃ n, U n) = Set.univ

theorem isS1GammaO_def (X : Set E) :
    IsS1GammaO X = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ (⋃ n, U n) = Set.univ) := rfl

@[grind =] theorem isS1GammaO_iff {X : Set E} :
    IsS1GammaO X ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ (⋃ n, U n) = Set.univ := Iff.rfl

/-- Bridge between `IsS1GammaO X` and `Topology.HasSingleSelection` on open $\gamma$-covers and
proper open covers of $X$. -/
theorem isS1GammaO_iff_hasSingleSelection {X : Set E} :
    IsS1GammaO X ↔ Topology.HasSingleSelection (Topology.gammaOpenCovers X)
      (Topology.properOpenCovers X) := by
  rw [Topology.hasSingleSelection_iff]
  refine ⟨fun h 𝒰 h𝒰 ↦ ?_, fun h 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨U, hU, hcov⟩ := h 𝒰 h𝒰
    refine ⟨U, hU, Topology.mem_properOpenCovers_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩; exact (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 n)).1 _ (hU n)
    · refine Topology.isProperCover_iff.mpr ⟨by simpa [sUnion_range] using hcov, fun ⟨n, hn⟩ ↦ ?_⟩
      exact (Topology.isProperCover_iff.mp
        (Topology.isGammaCover_iff.mp (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 n)).2).1).2
        (hn ▸ hU n)
  · obtain ⟨U, hU, hrng⟩ := h 𝒰 h𝒰
    exact ⟨U, hU, by
      simpa [sUnion_range] using
        (Topology.isProperCover_iff.mp (Topology.mem_properOpenCovers_iff.mp hrng).2).1⟩

/-- Selection property $\mathsf{S}_1(\Gamma, \Gamma)$ on $X \subseteq E$: for every sequence
$(\mathcal{U}_n)$ of open $\gamma$-covers of $X$, there exist $U_n \in \mathcal{U}_n$ such that
every $x \in X$ belongs to $U_n$ for all but finitely many $n$. -/
def IsS1GammaGamma (X : Set E) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
    ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ ∀ x : X, ∀ᶠ n in atTop, x ∈ U n

theorem isS1GammaGamma_def (X : Set E) :
    IsS1GammaGamma X = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ ∀ x : X, ∀ᶠ n in atTop, x ∈ U n) := rfl

@[grind =] theorem isS1GammaGamma_iff {X : Set E} :
    IsS1GammaGamma X ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ ∀ x : X, ∀ᶠ n in atTop, x ∈ U n := Iff.rfl

/-- Selection property $\mathsf{U}_k(\Gamma, \Gamma)$ on $X \subseteq E$: for every sequence
$(\mathcal{U}_n)$ of open $\gamma$-covers of $X$, there exist finite subsets
$\mathcal{F}_n \subseteq \mathcal{U}_n$ with $|\mathcal{F}_n| = k$ such that every $x \in X$
belongs to $\bigcup \mathcal{F}_n$ for all but finitely many $n$. -/
def IsUkGammaGamma (k : ℕ) (X : Set E) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
    ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite ∧ (ℱ n).ncard = k) ∧
      ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n)

theorem isUkGammaGamma_def (k : ℕ) (X : Set E) :
    IsUkGammaGamma k X = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite ∧ (ℱ n).ncard = k) ∧
        ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n)) := rfl

@[grind =] theorem isUkGammaGamma_iff {k : ℕ} {X : Set E} :
    IsUkGammaGamma k X ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite ∧ (ℱ n).ncard = k) ∧
        ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n) := Iff.rfl

/-- Selection property $\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$ on $X \subseteq E$: for every
sequence $(\mathcal{U}_n)$ of open $\gamma$-covers of $X$, there exist finite subsets
$\mathcal{F}_n \subseteq \mathcal{U}_n$ with $|\mathcal{F}_n| = n$ such that every $x \in X$
belongs to $\bigcup \mathcal{F}_n$ for all but finitely many $n$. -/
def IsUidGammaGamma (X : Set E) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
    ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite ∧ (ℱ n).ncard = n) ∧
      ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n)

theorem isUidGammaGamma_def (X : Set E) :
    IsUidGammaGamma X = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite ∧ (ℱ n).ncard = n) ∧
        ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n)) := rfl

@[grind =] theorem isUidGammaGamma_iff {X : Set E} :
    IsUidGammaGamma X ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite ∧ (ℱ n).ncard = n) ∧
        ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n) := Iff.rfl

/-- A countable proper cover $\mathcal{W}$ of $Y$ is **groupable** if it admits a partition into
pairwise disjoint finite families $(\mathcal{F}_n)_{n \in \mathbb{N}}$ such that every $x \in Y$
belongs to $\bigcup \mathcal{F}_n$ for all but finitely many $n$. -/
def IsGroupableCover {Y : Type*} (𝒲 : Set (Set Y)) : Prop :=
  𝒲.Countable ∧ Set.univ ∉ 𝒲 ∧ ∃ ℱ : ℕ → Set (Set Y),
    (∀ n, (ℱ n).Finite) ∧ Pairwise (Disjoint on ℱ) ∧ (⋃ n, ℱ n) = 𝒲 ∧
    ∀ x : Y, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n)

theorem isGroupableCover_def {Y : Type*} (𝒲 : Set (Set Y)) :
    IsGroupableCover 𝒲 = (𝒲.Countable ∧ Set.univ ∉ 𝒲 ∧ ∃ ℱ : ℕ → Set (Set Y),
      (∀ n, (ℱ n).Finite) ∧ Pairwise (Disjoint on ℱ) ∧ (⋃ n, ℱ n) = 𝒲 ∧
      ∀ x : Y, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n)) := rfl

@[grind =] theorem isGroupableCover_iff {Y : Type*} {𝒲 : Set (Set Y)} :
    IsGroupableCover 𝒲 ↔ 𝒲.Countable ∧ Set.univ ∉ 𝒲 ∧ ∃ ℱ : ℕ → Set (Set Y),
      (∀ n, (ℱ n).Finite) ∧ Pairwise (Disjoint on ℱ) ∧ (⋃ n, ℱ n) = 𝒲 ∧
      ∀ x : Y, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n) := Iff.rfl

/-- Selection property $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O})$ on $X \subseteq E$: for
every sequence $(\mathcal{U}_n)$ of open $\omega$-covers of $X$, there exist finite subsets
$\mathcal{F}_n \subseteq \mathcal{U}_n$ whose union covers $X$. -/
def IsSfinOmegaO (X : Set E) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.omegaOpenCovers X) →
    ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ (⋃ n, ⋃₀ (ℱ n)) = Set.univ

theorem isSfinOmegaO_def (X : Set E) :
    IsSfinOmegaO X = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.omegaOpenCovers X) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ (⋃ n, ⋃₀ (ℱ n)) = Set.univ) :=
  rfl

@[grind =] theorem isSfinOmegaO_iff {X : Set E} :
    IsSfinOmegaO X ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.omegaOpenCovers X) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ (⋃ n, ⋃₀ (ℱ n)) = Set.univ :=
  Iff.rfl

/-- Selection property $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O}^{\mathrm{gp}})$ on
$X \subseteq E$: for every sequence $(\mathcal{U}_n)$ of open $\omega$-covers of $X$, there exist
finite subsets $\mathcal{F}_n \subseteq \mathcal{U}_n$ such that $\bigcup_{n \in \mathbb{N}}
\mathcal{F}_n$ is a groupable cover of $X$. -/
def IsSfinOmegaOgp (X : Set E) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.omegaOpenCovers X) →
    ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ IsGroupableCover (⋃ n, ℱ n)

theorem isSfinOmegaOgp_def (X : Set E) :
    IsSfinOmegaOgp X = (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.omegaOpenCovers X) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ IsGroupableCover (⋃ n, ℱ n)) :=
  rfl

@[grind =] theorem isSfinOmegaOgp_iff {X : Set E} :
    IsSfinOmegaOgp X ↔ ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ Topology.omegaOpenCovers X) →
      ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ IsGroupableCover (⋃ n, ℱ n) :=
  Iff.rfl

end CoveringPredicates

/-! ### 6. Smallness predicates and benchmark witnesses -/

/-- A subset $X$ of a topological space $E$ is a **$\lambda'$-set** if every countable subset
$A \subseteq E$ is a $G_\delta$-subset in the relative topology of $X \cup A$. -/
def IsLambdaPrimeSet {E : Type*} [TopologicalSpace E] (X : Set E) : Prop :=
  ∀ A : Set E, A.Countable → IsGδ (((↑) : ↑(X ∪ A) → E) ⁻¹' A)

theorem isLambdaPrimeSet_def {E : Type*} [TopologicalSpace E] (X : Set E) :
    IsLambdaPrimeSet X = (∀ A : Set E, A.Countable → IsGδ (((↑) : ↑(X ∪ A) → E) ⁻¹' A)) := rfl

@[grind =] theorem isLambdaPrimeSet_iff {E : Type*} [TopologicalSpace E] {X : Set E} :
    IsLambdaPrimeSet X ↔ ∀ A : Set E, A.Countable → IsGδ (((↑) : ↑(X ∪ A) → E) ⁻¹' A) := Iff.rfl

/-- A subset $X$ of a topological space $E$ is **perfectly meager** if for every nonempty perfect
subset $P \subseteq E$, the intersection $X \cap P$ is meager in the relative topology of $P$. -/
def IsPerfectlyMeager {E : Type*} [TopologicalSpace E] (X : Set E) : Prop :=
  ∀ P : Set E, P.Nonempty → Perfect P → IsMeagre (((↑) : P → E) ⁻¹' X)

theorem isPerfectlyMeager_def {E : Type*} [TopologicalSpace E] (X : Set E) :
    IsPerfectlyMeager X = (∀ P : Set E, P.Nonempty → Perfect P → IsMeagre (((↑) : P → E) ⁻¹' X)) :=
  rfl

@[grind =] theorem isPerfectlyMeager_iff {E : Type*} [TopologicalSpace E] {X : Set E} :
    IsPerfectlyMeager X ↔ ∀ P : Set E, P.Nonempty → Perfect P → IsMeagre (((↑) : P → E) ⁻¹' X) :=
  Iff.rfl

/-- A subset $X \subseteq 2^\omega$ is **perfectly meager in the transitive sense** (**PMT**) if
for every nonempty perfect subset $P \subseteq 2^\omega$, there exists a $\sigma$-compact subset
$F \subseteq 2^\omega$ containing $X$ such that $F \cap (t \oplus P)$ is meager in the relative
topology of $t \oplus P$ for all $t \in 2^\omega$. -/
def IsPMT (X : Set (ℕ → Bool)) : Prop :=
  ∀ P : Set (ℕ → Bool), P.Nonempty → Perfect P →
    ∃ F : Set (ℕ → Bool), IsSigmaCompact F ∧ X ⊆ F ∧
      ∀ t : ℕ → Bool, IsMeagre (((↑) : cantorTranslate t P → ℕ → Bool) ⁻¹' F)

theorem isPMT_def (X : Set (ℕ → Bool)) :
    IsPMT X = (∀ P : Set (ℕ → Bool), P.Nonempty → Perfect P →
      ∃ F : Set (ℕ → Bool), IsSigmaCompact F ∧ X ⊆ F ∧
        ∀ t : ℕ → Bool, IsMeagre (((↑) : cantorTranslate t P → ℕ → Bool) ⁻¹' F)) := rfl

@[grind =] theorem isPMT_iff {X : Set (ℕ → Bool)} :
    IsPMT X ↔ ∀ P : Set (ℕ → Bool), P.Nonempty → Perfect P →
      ∃ F : Set (ℕ → Bool), IsSigmaCompact F ∧ X ⊆ F ∧
        ∀ t : ℕ → Bool, IsMeagre (((↑) : cantorTranslate t P → ℕ → Bool) ⁻¹' F) := Iff.rfl

/-- A subset $X$ of a topological space $E$ is **countably perfectly meager** if for every sequence
$(P_n)_{n \in \mathbb{N}}$ of nonempty perfect subsets of $E$, there exists an $F_\sigma$-subset
$F \subseteq E$ containing $X$ such that $P_n \cap F$ is meager in the relative topology of $P_n$
for all $n \in \mathbb{N}$. -/
def IsCountablyPerfectlyMeager {E : Type*} [TopologicalSpace E] (X : Set E) : Prop :=
  ∀ P : ℕ → Set E, (∀ n, (P n).Nonempty ∧ Perfect (P n)) →
    ∃ F : Set E, IsFsigma F ∧ X ⊆ F ∧ ∀ n : ℕ, IsMeagre (((↑) : P n → E) ⁻¹' F)

theorem isCountablyPerfectlyMeager_def {E : Type*} [TopologicalSpace E] (X : Set E) :
    IsCountablyPerfectlyMeager X = (∀ P : ℕ → Set E, (∀ n, (P n).Nonempty ∧ Perfect (P n)) →
      ∃ F : Set E, IsFsigma F ∧ X ⊆ F ∧ ∀ n : ℕ, IsMeagre (((↑) : P n → E) ⁻¹' F)) := rfl

@[grind =] theorem isCountablyPerfectlyMeager_iff {E : Type*} [TopologicalSpace E] {X : Set E} :
    IsCountablyPerfectlyMeager X ↔ ∀ P : ℕ → Set E, (∀ n, (P n).Nonempty ∧ Perfect (P n)) →
      ∃ F : Set E, IsFsigma F ∧ X ⊆ F ∧ ∀ n : ℕ, IsMeagre (((↑) : P n → E) ⁻¹' F) := Iff.rfl

/-- A subset $A$ of a measurable space $E$ is **universally meager** (Zakrzewski's
Borel-isomorphism characterization) if for every perfect Polish Borel space $Y$ and every Borel
isomorphism $e : E \simeq_{\mathrm{m}} Y$, the image $e[A]$ is meager in $Y$. -/
def IsUniversallyMeager {E : Type*} [MeasurableSpace E] (A : Set E) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [PolishSpace Y] [PerfectSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (e : E ≃ᵐ Y), IsMeagre (e '' A)

theorem isUniversallyMeager_def {E : Type*} [MeasurableSpace E] (A : Set E) :
    IsUniversallyMeager A =
      (∀ (Y : Type) [TopologicalSpace Y] [PolishSpace Y] [PerfectSpace Y] [MeasurableSpace Y]
        [BorelSpace Y] (e : E ≃ᵐ Y), IsMeagre (e '' A)) := rfl

@[grind =] theorem isUniversallyMeager_iff {E : Type*} [MeasurableSpace E] {A : Set E} :
    IsUniversallyMeager A ↔
      ∀ (Y : Type) [TopologicalSpace Y] [PolishSpace Y] [PerfectSpace Y] [MeasurableSpace Y]
        [BorelSpace Y] (e : E ≃ᵐ Y), IsMeagre (e '' A) := Iff.rfl

/-- A subset $X \subseteq 2^\omega$ is **everywhere meager** (Kraszewski) if for every infinite
subset $a \subseteq \mathbb{N}$, the coordinate restriction image
$\{x \upharpoonright a \mid x \in X\} \subseteq 2^a$ is meager in $2^a$. -/
def IsEverywhereMeager (X : Set (ℕ → Bool)) : Prop :=
  ∀ a : Set ℕ, a.Infinite → IsMeagre ((fun (x : ℕ → Bool) (i : a) ↦ x i.1) '' X)

theorem isEverywhereMeager_def (X : Set (ℕ → Bool)) :
    IsEverywhereMeager X =
      (∀ a : Set ℕ, a.Infinite → IsMeagre ((fun (x : ℕ → Bool) (i : a) ↦ x i.1) '' X)) := rfl

@[grind =] theorem isEverywhereMeager_iff {X : Set (ℕ → Bool)} :
    IsEverywhereMeager X ↔
      ∀ a : Set ℕ, a.Infinite → IsMeagre ((fun (x : ℕ → Bool) (i : a) ↦ x i.1) '' X) := Iff.rfl

private lemma perfectSpace_subtype_of_perfect {E : Type*} [TopologicalSpace E] {P : Set E}
    (hP : Perfect P) : PerfectSpace P := by
  refine perfectSpace_iff_forall_not_isolated.mpr fun ⟨x, hx⟩ ↦ neBot_iff.mpr fun hbot ↦ ?_
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp
    ((isOpen_singleton_iff_punctured_nhds (⟨x, hx⟩ : P)).mpr hbot)
  have hxU : x ∈ U := by
    change (⟨x, hx⟩ : P) ∈ ((↑) : P → E) ⁻¹' U; rw [hUeq]; rfl
  obtain ⟨y, ⟨hyU, hyP⟩, hyx⟩ := preperfect_iff_nhds.mp hP.acc x hx U (hU.mem_nhds hxU)
  have hmem : (⟨y, hyP⟩ : P) ∈ ({⟨x, hx⟩} : Set P) := by
    rw [← hUeq]; exact hyU
  rw [mem_singleton_iff, Subtype.ext_iff] at hmem
  exact hyx hmem

/-- The empty subset of any topological space is Hurewicz. -/
theorem isHurewiczSet_empty {E : Type*} [TopologicalSpace E] : IsHurewiczSet (∅ : Set E) :=
  fun _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, finite_empty⟩, fun x ↦ False.elim x.2⟩

/-- Every compact subset of a topological space is Hurewicz. -/
theorem isHurewiczSet_of_isCompact {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) : IsHurewiczSet K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro 𝒰 h𝒰
  have hex : ∀ n : ℕ, ∃ t : Set (Set K), t ⊆ 𝒰 n ∧ t.Finite ∧ ⋃₀ t = Set.univ := fun n ↦ by
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := isCompact_univ.elim_finite_subcover_image
      (fun U hU ↦ (h𝒰 n).1 U hU) (by rw [← sUnion_eq_biUnion, (h𝒰 n).2])
    exact ⟨t, ht_sub, ht_fin, eq_univ_of_univ_subset (by rwa [← sUnion_eq_biUnion] at ht_cov)⟩
  choose t ht_sub ht_fin ht_cov using hex
  exact ⟨t, fun n ↦ ⟨ht_sub n, ht_fin n⟩, fun _ ↦ Eventually.of_forall fun n ↦ by
    rw [ht_cov n]; trivial⟩

/-- Full Cantor space `Set.univ : Set (ℕ → Bool)` is Hurewicz. -/
theorem isHurewiczSet_univ_cantor : IsHurewiczSet (Set.univ : Set (ℕ → Bool)) :=
  isHurewiczSet_of_isCompact isCompact_univ

/-- Every countable subset of `ℕ → Bool` is perfectly meager in the transitive sense (`IsPMT`). -/
theorem isPMT_countable {X : Set (ℕ → Bool)} (hX : X.Countable) : IsPMT X := fun P _ hP ↦
  ⟨X, isFsigma_iff_isSigmaCompact.mp (isFsigma_of_countable hX), Subset.rfl, fun t ↦ by
    have : PerfectSpace (cantorTranslate t P) :=
      perfectSpace_subtype_of_perfect (perfect_cantorTranslate_iff.mpr hP)
    exact (hX.preimage Subtype.val_injective).isMeagre⟩

/-- Full Cantor space `Set.univ : Set (ℕ → Bool)` is not PMT. -/
theorem not_isPMT_univ : ¬ IsPMT (Set.univ : Set (ℕ → Bool)) := fun h ↦ by
  obtain ⟨F, _, hunivF, hmeag⟩ := h Set.univ univ_nonempty (PerfectSpace.univ_perfect (ℕ → Bool))
  have hm := hmeag (fun _ ↦ false)
  rw [eq_univ_of_univ_subset hunivF, preimage_univ, cantorTranslate_false] at hm
  have : CompactSpace (Set.univ : Set (ℕ → Bool)) := isCompact_iff_compactSpace.mp isCompact_univ
  exact not_isMeagre_of_isOpen isOpen_univ ⟨⟨fun _ ↦ false, trivial⟩, trivial⟩ hm

/-- Every countable subset of a measurable space `E` is universally meager. -/
theorem isUniversallyMeager_countable {E : Type*} [MeasurableSpace E]
    {A : Set E} (hA : A.Countable) : IsUniversallyMeager A :=
  fun _ _ _ _ _ _ e ↦ (hA.image e).isMeagre

/-- Full Cantor space `Set.univ : Set (ℕ → Bool)` is not universally meager. -/
theorem not_isUniversallyMeager_univ : ¬ IsUniversallyMeager (Set.univ : Set (ℕ → Bool)) :=
  fun h ↦ by
    have hm := h (ℕ → Bool) (MeasurableEquiv.refl (ℕ → Bool))
    rw [show (MeasurableEquiv.refl (ℕ → Bool) '' Set.univ) = Set.univ by ext x; simp] at hm
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hm

/-- Every countable subset of `ℕ → Bool` is everywhere meager. -/
theorem isEverywhereMeager_countable {X : Set (ℕ → Bool)} (hX : X.Countable) :
    IsEverywhereMeager X := fun a ha ↦ by
  have : Infinite a := ha.to_subtype; exact (hX.image _).isMeagre

/-- Full Cantor space `Set.univ : Set (ℕ → Bool)` is not everywhere meager. -/
theorem not_isEverywhereMeager_univ : ¬ IsEverywhereMeager (Set.univ : Set (ℕ → Bool)) :=
  fun h ↦ by
    let u : Set ℕ := Set.univ; have hm := h u infinite_univ
    have hsurj : Surjective (fun (x : ℕ → Bool) (i : u) ↦ x i.1) := fun y ↦
      ⟨fun n ↦ y ⟨n, trivial⟩, funext fun ⟨_, _⟩ ↦ rfl⟩
    rw [image_univ, hsurj.range_eq] at hm; exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hm

end Papers.arxiv_2406_12609

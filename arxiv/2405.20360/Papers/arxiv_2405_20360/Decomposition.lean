module

public import Papers.arxiv_2405_20360.Duality

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Decomposable Measure Spaces and Global Function Representation of $L_{\infty\infty}$

This module formalizes the $\sigma$-finite partition conditions and the global function
representation theorem for measure germs on decomposable (not necessarily $\sigma$-finite) measure
spaces, upgrading the germ duality $(L_1(\mu))^* \simeq L_{\infty\infty}(\mu)$ to the classical
isometric identification $(L_1(\mu))^* \simeq L^\infty(\mu)$ via piecewise gluing along the
partition.

Given a measure space $(\Omega, \mu)$ and an indexed family $S : \iota \to \mathrm{Set}\,\Omega$:
1. We define the $\sigma$-finite partition property (`MeasureTheory.IsSigmaFinitePartition`),
   Dunford–Schwartz's countable finite-measure intersection property
   (`MeasureTheory.HasCountableFiniteMeasureIntersections`), local determination of null measurable
   sets (`MeasureTheory.HasNullDetermination`), and local determination of measurability
   (`MeasureTheory.HasLocalMeasurability`).
2. Given pairwise disjoint $\sigma$-finite measurable sets $\{S_\alpha\}_{\alpha \in \iota}$
   covering $\Omega$, every $\omega \in \Omega$ belongs to $S_\alpha$ for a unique index $\alpha$
   (`MeasureTheory.existsUnique_mem_of_iUnion_eq_univ`), allowing any measure germ $G = (g_A)$ to
   be glued piecewise via $g(\omega) = g_{S_\alpha}(\omega)$ on $S_\alpha$
   (`MeasureTheory.MeasureGerm.glueOnPartition`).
3. Under local measurability, the glued function $g$ is globally measurable
   (`MeasureTheory.MeasureGerm.measurable_glueOnPartition`). Assuming in addition local null
   determination, $g$ represents $G$ on every $\sigma$-finite measurable set
   (`MeasureTheory.MeasureGerm.isRepresentedBy_glueOnPartition`), every germ and every element of
   $L_{\infty\infty}(\mu)$ is representable by a single measurable function
   (`MeasureTheory.MeasureGerm.isRepresentable_of_partition`,
   `MeasureTheory.LInftyInfty.isRepresentable_of_partition`), equivalent germs glue to
   $\mu$-almost-everywhere equal functions
   (`MeasureTheory.MeasureGerm.glueOnPartition_ae_eq_of_equiv`), and the real truncation of $g$
   belongs to $L^\infty(\mu)$ with exact norm $\|G\|$
   (`MeasureTheory.MeasureGerm.memLp_toReal_glueOnPartition`,
   `MeasureTheory.MeasureGerm.eLpNorm_toReal_glueOnPartition`,
   `MeasureTheory.MeasureGerm.norm_toLp_toReal_glueOnPartition`).
4. Consequently, `MeasureTheory.LInftyInfty.ofLpTop` upgrades to a linear isometric isomorphism
   `MeasureTheory.LInftyInfty.equivLpTopOfPartition` between $L^\infty(\mu)$ and
   $L_{\infty\infty}(\mu)$, whose composition with `MeasureTheory.LInftyInfty.dualOneEquiv` yields
   the linear isometric isomorphism `MeasureTheory.dualOneEquivLpTopOfPartition` between
   $L^\infty(\mu)$ and $(L_1(\mu))^*$ acting by $f \mapsto \int g f \, d\mu$
   (`MeasureTheory.existsUnique_lp_top_representing_dual_of_partition`). Both explicit 1-to-1
   hypothesis signatures and dot-notation predicate interfaces in `IsSigmaFinitePartition` are
   provided.
5. Finally, we construct a concrete non-$\sigma$-finite measure space—`MeasureTheory.DiscreteReal`
   ($\mathbb{R}$ equipped with the discrete $\sigma$-algebra $\top$) carrying counting measure and
   the singleton partition $x \mapsto \{x\}$—and prove that it is genuinely non-$\sigma$-finite
   while simultaneously satisfying all four partition conditions, nontriviality of $L^1$ and
   $L_{\infty\infty}$, global representability of all germs, and the isometric duality
   $L^\infty(\mu) \simeq (L_1(\mu))^*$.

## Main declarations

- `MeasureTheory.IsSigmaFinitePartition`, `MeasureTheory.HasCountableFiniteMeasureIntersections`,
  `MeasureTheory.HasNullDetermination`, `MeasureTheory.HasLocalMeasurability`: predicates for
  $\sigma$-finite partitions and local null/measurability determination.
- `MeasureTheory.existsUnique_mem_of_iUnion_eq_univ`, `MeasureTheory.partitionIndex`,
  `MeasureTheory.MeasureGerm.glueOnPartition`: unique partition index and piecewise gluing of a
  measure germ along a $\sigma$-finite partition.
- `MeasureTheory.MeasureGerm.measurable_glueOnPartition`,
  `MeasureTheory.MeasureGerm.isRepresentedBy_glueOnPartition`,
  `MeasureTheory.MeasureGerm.isRepresentable_of_partition`,
  `MeasureTheory.LInftyInfty.isRepresentable_of_partition`,
  `MeasureTheory.MeasureGerm.glueOnPartition_ae_eq_of_equiv`: measurability, germ representation,
  and almost-everywhere invariance under germ equivalence.
- `MeasureTheory.MeasureGerm.memLp_toReal_glueOnPartition`,
  `MeasureTheory.MeasureGerm.eLpNorm_toReal_glueOnPartition`,
  `MeasureTheory.MeasureGerm.norm_toLp_toReal_glueOnPartition`,
  `MeasureTheory.LInftyInfty.equivLpTopOfPartition`,
  `MeasureTheory.dualOneEquivLpTopOfPartition`,
  `MeasureTheory.existsUnique_lp_top_representing_dual_of_partition`: norm-preserving $L^\infty$
  gluing and linear isometric equivalences $L^\infty(\mu) \simeq L_{\infty\infty}(\mu)$ and
  $L^\infty(\mu) \simeq (L_1(\mu))^*$.
- `MeasureTheory.DiscreteReal`, `MeasureTheory.not_sigmaFinite_count_discreteReal`,
  `MeasureTheory.discreteReal_count_partition_witness`: concrete non-$\sigma$-finite counting
  measure space satisfying all partition hypotheses simultaneously.

## Source correspondence

Formalizes lines 18–26 and 100–111 of Alok Goswami and B. V. Rao,
*"A Note on the Dual of $L_1$ for general measure spaces"*, `arXiv:2405.20360v1`
(`main.tex`):

- Lines 18–26 (Dunford–Schwartz's remark on disjoint unions $\{\Omega_\alpha\}$ of $\sigma$-finite
  sets, countable intersections with finite-measure measurable sets, and local null determination):
  `MeasureTheory.IsSigmaFinitePartition`, `MeasureTheory.HasCountableFiniteMeasureIntersections`,
  `MeasureTheory.HasNullDetermination`.
- Lines 100–108 (local null condition $(*)$ and local measurability condition $(**)$ on a disjoint
  $\sigma$-finite decomposition $\{\Omega_\alpha\}$ of $\Omega$):
  `MeasureTheory.HasNullDetermination`, `MeasureTheory.HasLocalMeasurability`.
- Lines 109–111 (piecewise definition $g = g_{\Omega_\alpha}$ on $\Omega_\alpha$, global
  measurability from $(**)$, representation of every germ from $(*)$ and $(**)$, equivalence of
  glued functions for equivalent germs, and resulting $(L_1)^* \simeq L_\infty$ duality):
  `MeasureTheory.MeasureGerm.glueOnPartition`,
  `MeasureTheory.MeasureGerm.measurable_glueOnPartition`,
  `MeasureTheory.MeasureGerm.isRepresentedBy_glueOnPartition`,
  `MeasureTheory.MeasureGerm.isRepresentable_of_partition`,
  `MeasureTheory.LInftyInfty.isRepresentable_of_partition`,
  `MeasureTheory.MeasureGerm.glueOnPartition_ae_eq_of_equiv`,
  `MeasureTheory.LInftyInfty.equivLpTopOfPartition`,
  `MeasureTheory.dualOneEquivLpTopOfPartition`,
  `MeasureTheory.existsUnique_lp_top_representing_dual_of_partition`.

-/

@[expose] public noncomputable section

open Filter Function Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_20360

open MeasureTheory

/-! ### 1. Partition and Local Determination Predicates -/

section PartitionPredicates

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- An indexed family `S : ι → Set Ω` is a σ-finite partition of `(Ω, μ)` if each piece `S α` is a
σ-finite measurable set, the pieces are pairwise disjoint, and their union covers `Ω`. -/
def IsSigmaFinitePartition (μ : Measure Ω) (S : ι → Set Ω) : Prop :=
  (∀ α, IsSigmaFiniteSet μ (S α)) ∧ Pairwise (Disjoint on S) ∧ ⋃ α, S α = Set.univ

/-- Unfolding equation for `MeasureTheory.IsSigmaFinitePartition`. -/
theorem isSigmaFinitePartition_def (μ : Measure Ω) (S : ι → Set Ω) :
    IsSigmaFinitePartition μ S =
      ((∀ α, IsSigmaFiniteSet μ (S α)) ∧ Pairwise (Disjoint on S) ∧ ⋃ α, S α = Set.univ) :=
  rfl

@[simp, grind =]
theorem isSigmaFinitePartition_iff {μ : Measure Ω} {S : ι → Set Ω} :
    IsSigmaFinitePartition μ S ↔
      (∀ α, IsSigmaFiniteSet μ (S α)) ∧ Pairwise (Disjoint on S) ∧ ⋃ α, S α = Set.univ :=
  Iff.rfl

/-- Every piece `S α` of a σ-finite partition is a σ-finite measurable set. -/
theorem IsSigmaFinitePartition.isSigmaFiniteSet {μ : Measure Ω} {S : ι → Set Ω}
    (h : IsSigmaFinitePartition μ S) (α : ι) : IsSigmaFiniteSet μ (S α) :=
  h.1 α

/-- Every piece `S α` of a σ-finite partition is measurable. -/
theorem IsSigmaFinitePartition.measurableSet {μ : Measure Ω} {S : ι → Set Ω}
    (h : IsSigmaFinitePartition μ S) (α : ι) : MeasurableSet (S α) :=
  (h.isSigmaFiniteSet α).measurableSet

/-- Pieces of a σ-finite partition are pairwise disjoint. -/
theorem IsSigmaFinitePartition.pairwise_disjoint {μ : Measure Ω} {S : ι → Set Ω}
    (h : IsSigmaFinitePartition μ S) : Pairwise (Disjoint on S) :=
  h.2.1

/-- Pieces of a σ-finite partition cover `Set.univ`. -/
theorem IsSigmaFinitePartition.iUnion_eq_univ {μ : Measure Ω} {S : ι → Set Ω}
    (h : IsSigmaFinitePartition μ S) : ⋃ α, S α = Set.univ :=
  h.2.2

/-- Bundled `SigmaFiniteSets μ` element corresponding to index `α` of a σ-finite partition. -/
def IsSigmaFinitePartition.piece {μ : Measure Ω} {S : ι → Set Ω}
    (h : IsSigmaFinitePartition μ S) (α : ι) : SigmaFiniteSets μ :=
  ⟨S α, h.isSigmaFiniteSet α⟩

@[simp, norm_cast, grind =]
theorem IsSigmaFinitePartition.coe_piece {μ : Measure Ω} {S : ι → Set Ω}
    (h : IsSigmaFinitePartition μ S) (α : ι) :
    ((h.piece α : SigmaFiniteSets μ) : Set Ω) = S α :=
  rfl

/-- A family `S : ι → Set Ω` has countable finite-measure intersections with respect to `μ` if
every measurable set `A` of finite `μ`-measure meets `S α` for at most countably many `α`. -/
def HasCountableFiniteMeasureIntersections (μ : Measure Ω) (S : ι → Set Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → μ A < ∞ → {α : ι | (A ∩ S α).Nonempty}.Countable

/-- Unfolding equation for `MeasureTheory.HasCountableFiniteMeasureIntersections`. -/
theorem hasCountableFiniteMeasureIntersections_def (μ : Measure Ω) (S : ι → Set Ω) :
    HasCountableFiniteMeasureIntersections μ S =
      (∀ A : Set Ω, MeasurableSet A → μ A < ∞ → {α : ι | (A ∩ S α).Nonempty}.Countable) :=
  rfl

@[simp, grind =]
theorem hasCountableFiniteMeasureIntersections_iff {μ : Measure Ω} {S : ι → Set Ω} :
    HasCountableFiniteMeasureIntersections μ S ↔
      ∀ A : Set Ω, MeasurableSet A → μ A < ∞ → {α : ι | (A ∩ S α).Nonempty}.Countable :=
  Iff.rfl

/-- Under `HasCountableFiniteMeasureIntersections μ S`, every σ-finite measurable set `A` meets at
most countably many sets `S α`. -/
theorem HasCountableFiniteMeasureIntersections.countable_of_isSigmaFiniteSet
    {μ : Measure Ω} {S : ι → Set Ω} (hcnt : HasCountableFiniteMeasureIntersections μ S)
    {A : Set Ω} (hA : IsSigmaFiniteSet μ A) :
    {α : ι | (A ∩ S α).Nonempty}.Countable := by
  rcases (isSigmaFiniteSet_def μ A).mp hA with ⟨-, B, hBm, hBfin, rfl⟩
  have hsub : {α : ι | ((⋃ n, B n) ∩ S α).Nonempty} ⊆
      ⋃ n, {α : ι | (B n ∩ S α).Nonempty} := by
    rintro α ⟨ω, hωU, hωS⟩
    rcases mem_iUnion.mp hωU with ⟨n, hωn⟩
    exact mem_iUnion.mpr ⟨n, ω, hωn, hωS⟩
  exact (countable_iUnion fun n ↦ hcnt (B n) (hBm n) (hBfin n)).mono hsub

/-- A family `S : ι → Set Ω` determines `μ`-null measurable sets if every measurable set `A`
satisfying `μ (A ∩ S α) = 0` for all `α` satisfies `μ A = 0`. -/
def HasNullDetermination (μ : Measure Ω) (S : ι → Set Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0

/-- Unfolding equation for `MeasureTheory.HasNullDetermination`. -/
theorem hasNullDetermination_def (μ : Measure Ω) (S : ι → Set Ω) :
    HasNullDetermination μ S =
      (∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0) :=
  rfl

@[simp, grind =]
theorem hasNullDetermination_iff {μ : Measure Ω} {S : ι → Set Ω} :
    HasNullDetermination μ S ↔
      ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0 :=
  Iff.rfl

/-- Under `HasNullDetermination μ S`, a measurable set `A` has measure zero if and only if every
slice `A ∩ S α` has measure zero. -/
theorem HasNullDetermination.measure_eq_zero_iff {μ : Measure Ω} {S : ι → Set Ω}
    (hnull : HasNullDetermination μ S) {A : Set Ω} (hA : MeasurableSet A) :
    μ A = 0 ↔ ∀ α, μ (A ∩ S α) = 0 :=
  ⟨fun h0 _ ↦ measure_mono_null inter_subset_left h0, hnull A hA⟩

/-- A family `S : ι → Set Ω` determines measurability locally if every subset `A ⊆ Ω` whose
intersections `A ∩ S α` are all measurable is itself measurable. -/
def HasLocalMeasurability (S : ι → Set Ω) : Prop :=
  ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A

/-- Unfolding equation for `MeasureTheory.HasLocalMeasurability`. -/
theorem hasLocalMeasurability_def (S : ι → Set Ω) :
    HasLocalMeasurability S =
      (∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A) :=
  rfl

@[simp, grind =]
theorem hasLocalMeasurability_iff {S : ι → Set Ω} :
    HasLocalMeasurability S ↔
      ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A :=
  Iff.rfl

/-- When each `S α` is measurable and `HasLocalMeasurability S` holds, a subset `A ⊆ Ω` is
measurable if and only if `A ∩ S α` is measurable for every `α`. -/
theorem HasLocalMeasurability.measurableSet_iff {S : ι → Set Ω}
    (hloc : HasLocalMeasurability S) (hSm : ∀ α, MeasurableSet (S α)) (A : Set Ω) :
    MeasurableSet A ↔ ∀ α, MeasurableSet (A ∩ S α) :=
  ⟨fun hA α ↦ hA.inter (hSm α), hloc A⟩

end PartitionPredicates

/-! ### 2. Unique Partition Index and Piecewise Gluing of Measure Germs -/

section PartitionIndex

variable {Ω ι : Type*} {S : ι → Set Ω}

/-- If `S : ι → Set Ω` consists of pairwise disjoint sets whose union is `Set.univ`, then every
point `ω : Ω` belongs to `S α` for a unique index `α : ι`. -/
theorem existsUnique_mem_of_iUnion_eq_univ
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ) (ω : Ω) :
    ∃! α : ι, ω ∈ S α := by
  have hmem : ω ∈ ⋃ α, S α := hcov.symm ▸ mem_univ ω
  rcases mem_iUnion.mp hmem with ⟨α, hα⟩
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hdisj (Ne.symm hne)) hα hβ

/-- Unique index `α : ι` such that `ω ∈ S α` for a pairwise disjoint cover `S` of `Ω`. -/
def partitionIndex (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ) (ω : Ω) : ι :=
  (existsUnique_mem_of_iUnion_eq_univ hdisj hcov ω).choose

/-- Every `ω : Ω` belongs to `S (partitionIndex hdisj hcov ω)`. -/
theorem mem_of_partitionIndex (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (ω : Ω) : ω ∈ S (partitionIndex hdisj hcov ω) :=
  (existsUnique_mem_of_iUnion_eq_univ hdisj hcov ω).choose_spec.1

/-- Characterization `partitionIndex hdisj hcov ω = α ↔ ω ∈ S α`. -/
@[simp]
theorem partitionIndex_eq_iff (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    {ω : Ω} {α : ι} : partitionIndex hdisj hcov ω = α ↔ ω ∈ S α := by
  refine ⟨fun h ↦ h ▸ mem_of_partitionIndex hdisj hcov ω, fun hα ↦ ?_⟩
  exact ((existsUnique_mem_of_iUnion_eq_univ hdisj hcov ω).choose_spec.2 α hα).symm

/-- If `ω ∈ S α`, then `partitionIndex hdisj hcov ω = α`. -/
theorem partitionIndex_of_mem (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    {α : ι} {ω : Ω} (hω : ω ∈ S α) : partitionIndex hdisj hcov ω = α :=
  (partitionIndex_eq_iff hdisj hcov).mpr hω

end PartitionIndex

section PiecewiseGluing

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : ι → Set Ω}

namespace MeasureGerm

/-- Piecewise global function `Ω → EReal` obtained from a measure germ `G` along a pairwise
disjoint σ-finite cover `S` of `Ω` by setting `g(ω) = G.fn ⟨S α, hS α⟩ ⟨ω, hω⟩` for `ω ∈ S α`. -/
def glueOnPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (G : MeasureGerm μ) (ω : Ω) : EReal :=
  G.fn ⟨S (partitionIndex hdisj hcov ω), hS (partitionIndex hdisj hcov ω)⟩
    ⟨ω, mem_of_partitionIndex hdisj hcov ω⟩

/-- Unfolding equation for `MeasureGerm.glueOnPartition`. -/
theorem glueOnPartition_def (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (G : MeasureGerm μ) (ω : Ω) :
    glueOnPartition hS hdisj hcov G ω =
      G.fn ⟨S (partitionIndex hdisj hcov ω), hS (partitionIndex hdisj hcov ω)⟩
        ⟨ω, mem_of_partitionIndex hdisj hcov ω⟩ :=
  rfl

/-- On each partition piece `S α`, `MeasureGerm.glueOnPartition` agrees pointwise with the slice
`G.fn ⟨S α, hS α⟩`. -/
theorem glueOnPartition_apply_of_mem (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (G : MeasureGerm μ) {α : ι} {ω : Ω} (hω : ω ∈ S α) :
    glueOnPartition hS hdisj hcov G ω = G.fn ⟨S α, hS α⟩ ⟨ω, hω⟩ := by
  let eval (β : ι) (hβ : ω ∈ S β) : EReal := G.fn ⟨S β, hS β⟩ ⟨ω, hβ⟩
  change eval (partitionIndex hdisj hcov ω) (mem_of_partitionIndex hdisj hcov ω) = eval α hω
  have hEq : partitionIndex hdisj hcov ω = α := partitionIndex_of_mem hdisj hcov hω
  revert hEq
  generalize partitionIndex hdisj hcov ω = β, mem_of_partitionIndex hdisj hcov ω = hβ
  rintro rfl
  rfl

@[simp, grind =]
theorem glueOnPartition_coe (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (G : MeasureGerm μ) {α : ι} (x : ↥(S α)) :
    glueOnPartition hS hdisj hcov G (x : Ω) = G.fn ⟨S α, hS α⟩ x :=
  glueOnPartition_apply_of_mem hS hdisj hcov G x.2

/-- Gluing `MeasureGerm.ofLpTop g` along any σ-finite partition recovers `(g · : EReal)`
everywhere on `Ω`. -/
@[simp, grind =]
theorem glueOnPartition_ofLpTop (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (g : Lp ℝ ∞ μ) (ω : Ω) :
    glueOnPartition hS hdisj hcov (ofLpTop g) ω = ((g ω : ℝ) : EReal) := by
  rw [glueOnPartition_def, ofLpTop_fn]

/-- If measurability is locally determined along `S` (`∀ A, (∀ α, MeasurableSet (A ∩ S α)) →
MeasurableSet A`), then `MeasureGerm.glueOnPartition hS hdisj hcov G` is globally measurable. -/
theorem measurable_glueOnPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    Measurable (glueOnPartition hS hdisj hcov G) := by
  intro U hU
  refine hmeas_loc _ fun α ↦ ?_
  let SA : SigmaFiniteSets μ := ⟨S α, hS α⟩
  have hEq : glueOnPartition hS hdisj hcov G ⁻¹' U ∩ S α =
      (Subtype.val : ↥SA → Ω) '' (G.fn SA ⁻¹' U) := by
    ext ω
    simp only [SA, mem_inter_iff, mem_preimage, mem_image, Subtype.exists]
    refine ⟨fun ⟨hUω, hωS⟩ ↦ ⟨ω, hωS, ?_, rfl⟩, ?_⟩
    · rwa [← glueOnPartition_apply_of_mem hS hdisj hcov G hωS]
    · rintro ⟨_, hωS, hfn, rfl⟩
      exact ⟨by rwa [glueOnPartition_apply_of_mem hS hdisj hcov G hωS], hωS⟩
  rw [hEq]
  exact (MeasurableEmbedding.subtype_coe (hS α).measurableSet).measurableSet_image.mpr
    (G.measurable_fn SA hU)

/-- Under local null determination and local measurability along a σ-finite partition `S`,
`MeasureGerm.glueOnPartition hS hdisj hcov G` globally represents `G` on every σ-finite set. -/
theorem isRepresentedBy_glueOnPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    G.IsRepresentedBy (glueOnPartition hS hdisj hcov G) := by
  let g := glueOnPartition hS hdisj hcov G
  have hgm : Measurable g := measurable_glueOnPartition hS hdisj hcov hmeas_loc G
  rw [isRepresentedBy_def]
  refine ⟨hgm, fun A ↦ ?_⟩
  rw [EventuallyEq, ae_iff, A.subMeasure_apply]
  let D : Set ↥A := {x : ↥A | g x.1 ≠ G.fn A x}
  have hDm : MeasurableSet D :=
    (measurableSet_eq_fun (hgm.comp measurable_subtype_coe) (G.measurable_fn A)).compl
  have hEm : MeasurableSet ((Subtype.val : ↥A → Ω) '' D) :=
    (MeasurableEmbedding.subtype_coe A.measurableSet_coe).measurableSet_image.mpr hDm
  refine hnull _ hEm fun α ↦ ?_
  let SA : SigmaFiniteSets μ := ⟨S α, hS α⟩
  have hcons : (A ⊓ SA).subMeasure
      {z : ↥(A ⊓ SA) | G.fn A ⟨z.1, (SigmaFiniteSets.mem_inf.mp z.2).1⟩ ≠
        G.fn SA ⟨z.1, (SigmaFiniteSets.mem_inf.mp z.2).2⟩} = 0 :=
    ae_iff.mp (G.consistent A SA)
  rw [(A ⊓ SA).subMeasure_apply] at hcons
  refine measure_mono_null (fun ω hω ↦ ?_) hcons
  rcases hω with ⟨⟨x, hxD, rfl⟩, hxS⟩
  refine ⟨⟨x.1, SigmaFiniteSets.mem_inf.mpr ⟨x.2, hxS⟩⟩, ?_, rfl⟩
  intro hEq
  apply hxD
  dsimp only [SA] at hEq
  rw [glueOnPartition_apply_of_mem hS hdisj hcov G hxS]
  exact hEq.symm

/-- Under local null determination and local measurability along a σ-finite partition `S`, every
measure germ `G : MeasureGerm μ` is representable by a single measurable function on `Ω`. -/
theorem isRepresentable_of_partition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    G.IsRepresentable :=
  isRepresentable_def.mpr
    ⟨glueOnPartition hS hdisj hcov G,
      isRepresentedBy_glueOnPartition hS hdisj hcov hnull hmeas_loc G⟩

end MeasureGerm

/-- Under local null determination along a family of σ-finite sets `S`, any two measurable
functions into a space with measurable equality that agree almost everywhere on each `S α` agree
`μ`-almost everywhere on `Ω`. -/
private lemma ae_eq_of_forall_subMeasure_ae_eq {β : Type*} [MeasurableSpace β] [MeasurableEq β]
    (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    {f₁ f₂ : Ω → β} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hloc : ∀ α, (fun x : ↥(⟨S α, hS α⟩ : SigmaFiniteSets μ) ↦ f₁ x.1) =ᵐ[(⟨S α, hS α⟩ :
        SigmaFiniteSets μ).subMeasure]
      fun x : ↥(⟨S α, hS α⟩ : SigmaFiniteSets μ) ↦ f₂ x.1) :
    f₁ =ᵐ[μ] f₂ := by
  rw [EventuallyEq, ae_iff]
  have hm : MeasurableSet {ω : Ω | f₁ ω ≠ f₂ ω} := (measurableSet_eq_fun hf₁ hf₂).compl
  refine hnull _ hm fun α ↦ ?_
  let SA : SigmaFiniteSets μ := ⟨S α, hS α⟩
  have hα : SA.subMeasure {x : ↥SA | f₁ x.1 ≠ f₂ x.1} = 0 := ae_iff.mp (hloc α)
  rw [SA.subMeasure_apply] at hα
  refine measure_mono_null (fun ω hω ↦ ?_) hα
  exact ⟨⟨ω, hω.2⟩, hω.1, rfl⟩

namespace MeasureGerm

/-- Under local null determination and local measurability along a σ-finite partition `S`,
equivalent germs glue to `μ`-almost-everywhere equal functions on `Ω`. -/
theorem glueOnPartition_ae_eq_of_equiv (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    {G H : MeasureGerm μ} (hGH : G ≈ H) :
    glueOnPartition hS hdisj hcov G =ᵐ[μ] glueOnPartition hS hdisj hcov H := by
  refine ae_eq_of_forall_subMeasure_ae_eq hS hnull
    (measurable_glueOnPartition hS hdisj hcov hmeas_loc G)
    (measurable_glueOnPartition hS hdisj hcov hmeas_loc H) fun α ↦ ?_
  have hG : (fun x : ↥(⟨S α, hS α⟩ : SigmaFiniteSets μ) ↦ glueOnPartition hS hdisj hcov G x.1) =
      G.fn ⟨S α, hS α⟩ := funext fun x ↦ glueOnPartition_apply_of_mem hS hdisj hcov G x.2
  have hH : (fun x : ↥(⟨S α, hS α⟩ : SigmaFiniteSets μ) ↦ glueOnPartition hS hdisj hcov H x.1) =
      H.fn ⟨S α, hS α⟩ := funext fun x ↦ glueOnPartition_apply_of_mem hS hdisj hcov H x.2
  rw [hG, hH]
  exact hGH ⟨S α, hS α⟩

/-- Under local null determination and local measurability along a σ-finite partition `S`, two
germs are equivalent (`G ≈ H`) if and only if their glued functions agree `μ`-almost everywhere. -/
theorem glueOnPartition_ae_eq_iff_equiv (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    {G H : MeasureGerm μ} :
    glueOnPartition hS hdisj hcov G =ᵐ[μ] glueOnPartition hS hdisj hcov H ↔ G ≈ H := by
  refine ⟨fun hae A ↦ ?_, glueOnPartition_ae_eq_of_equiv hS hdisj hcov hnull hmeas_loc⟩
  have hG := (isRepresentedBy_def.mp
    (isRepresentedBy_glueOnPartition hS hdisj hcov hnull hmeas_loc G)).2 A
  have hH := (isRepresentedBy_def.mp
    (isRepresentedBy_glueOnPartition hS hdisj hcov hnull hmeas_loc H)).2 A
  have haeA : (fun x : ↥A ↦ glueOnPartition hS hdisj hcov G x.1) =ᵐ[A.subMeasure]
      fun x : ↥A ↦ glueOnPartition hS hdisj hcov H x.1 :=
    A.ae_subMeasure_of_ae hae
  exact hG.symm.trans (haeA.trans hH)

/-- Under local null determination along a σ-finite family `S`, any two global measurable
representatives of the same germ `G` agree `μ`-almost everywhere on `Ω`. -/
theorem isRepresentedBy_ae_eq (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    {G : MeasureGerm μ} {g₁ g₂ : Ω → EReal}
    (hg₁ : G.IsRepresentedBy g₁) (hg₂ : G.IsRepresentedBy g₂) :
    g₁ =ᵐ[μ] g₂ := by
  rw [isRepresentedBy_def] at hg₁ hg₂
  exact ae_eq_of_forall_subMeasure_ae_eq hS hnull hg₁.1 hg₂.1 fun α ↦
    (hg₁.2 ⟨S α, hS α⟩).trans (hg₂.2 ⟨S α, hS α⟩).symm

end MeasureGerm

namespace LInftyInfty

/-- Under local null determination and local measurability along a σ-finite partition `S`, every
germ class `x : LInftyInfty μ` is representable by a single measurable function on `Ω`. -/
theorem isRepresentable_of_partition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (x : LInftyInfty μ) :
    x.IsRepresentable :=
  ind (MeasureGerm.isRepresentable_of_partition hS hdisj hcov hnull hmeas_loc) x

end LInftyInfty

end PiecewiseGluing

/-! ### 3. Exact $L^\infty(\mu)$ Norm and Isometric Duality $(L_1(\mu))^* \simeq L^\infty(\mu)$ -/

section LpTopEquivalence

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : ι → Set Ω}

namespace MeasureGerm

/-- Under local null determination and local measurability along a σ-finite partition `S`, the
extended `L∞(μ)` norm of `(glueOnPartition hS hdisj hcov G ·).toReal` equals `G.eNorm`. -/
theorem eLpNorm_toReal_glueOnPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    eLpNorm (fun ω ↦ (glueOnPartition hS hdisj hcov G ω).toReal) ∞ μ = G.eNorm := by
  let gR : Ω → ℝ := fun ω ↦ (glueOnPartition hS hdisj hcov G ω).toReal
  have hgRm : Measurable gR := (measurable_glueOnPartition hS hdisj hcov hmeas_loc G).ereal_toReal
  apply le_antisymm
  · rw [eLpNorm_exponent_top hgRm.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    rw [ae_iff]
    have hBm : MeasurableSet {ω : Ω | ¬ ‖gR ω‖ₑ ≤ G.eNorm} :=
      (measurableSet_le hgRm.eNorm measurable_const).compl
    refine hnull _ hBm fun α ↦ ?_
    let SA : SigmaFiniteSets μ := ⟨S α, hS α⟩
    have hsl : ∀ᵐ x ∂SA.subMeasure, ‖(G.fn SA x).toReal‖ₑ ≤ G.eNorm := by
      have h1 : ∀ᵐ x ∂SA.subMeasure,
          ‖(G.fn SA x).toReal‖ₑ ≤ eLpNorm (fun y : ↥SA ↦ (G.fn SA y).toReal) ∞ SA.subMeasure := by
        rw [eLpNorm_exponent_top (G.measurable_fn SA).ereal_toReal.aestronglyMeasurable]
        exact ae_le_eLpNormEssSup
      rw [G.eLpNorm_toReal_eq_eSliceNorm SA] at h1
      exact h1.mono fun _ hx ↦ hx.trans (G.eSliceNorm_le_eNorm SA)
    rw [ae_iff, SA.subMeasure_apply] at hsl
    refine measure_mono_null (fun ω hω ↦ ?_) hsl
    refine ⟨⟨ω, hω.2⟩, ?_, rfl⟩
    intro hle
    apply hω.1
    simpa only [SA, gR, glueOnPartition_apply_of_mem hS hdisj hcov G hω.2] using hle
  · rw [G.eNorm_def]
    refine iSup_le fun A ↦ ?_
    have hrep := (isRepresentedBy_def.mp
      (isRepresentedBy_glueOnPartition hS hdisj hcov hnull hmeas_loc G)).2 A
    have hcongr : (fun x : ↥A ↦ (G.fn A x).toReal) =ᵐ[A.subMeasure] fun x : ↥A ↦ gR x.1 :=
      (hrep.fun_comp EReal.toReal).symm
    have hgRA : AEStronglyMeasurable (fun x : ↥A ↦ gR x.1) A.subMeasure :=
      (hgRm.comp measurable_subtype_coe).aestronglyMeasurable
    rw [← G.eLpNorm_toReal_eq_eSliceNorm A, eLpNorm_congr_ae hcongr,
      eLpNorm_exponent_top hgRA, eLpNorm_exponent_top hgRm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (A.ae_subMeasure_of_ae ae_le_eLpNormEssSup)

/-- Under local null determination and local measurability along a σ-finite partition `S`, the
real truncation `ω ↦ (glueOnPartition hS hdisj hcov G ω).toReal` belongs to `MemLp · ∞ μ`. -/
theorem memLp_toReal_glueOnPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    MemLp (fun ω ↦ (glueOnPartition hS hdisj hcov G ω).toReal) ∞ μ :=
  memLp_iff.mpr
    ((eLpNorm_toReal_glueOnPartition hS hdisj hcov hnull hmeas_loc G).trans_lt G.eNorm_lt_top)

/-- The `Lp ℝ ∞ μ` norm of `(glueOnPartition hS hdisj hcov G ·).toReal` equals the germ norm
`‖G‖`. -/
theorem norm_toLp_toReal_glueOnPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    ‖(memLp_toReal_glueOnPartition hS hdisj hcov hnull hmeas_loc G).toLp
        (fun ω ↦ (glueOnPartition hS hdisj hcov G ω).toReal)‖ = ‖G‖ := by
  rw [Lp.norm_toLp, eLpNorm_toReal_glueOnPartition hS hdisj hcov hnull hmeas_loc G,
    G.norm_eq_eNorm_toReal]

/-- Global `Lp ℝ ∞ μ` element glued from a measure germ `G` along a σ-finite partition `S`
satisfying local null determination and local measurability. -/
def toLpTopOfPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) : Lp ℝ ∞ μ :=
  (memLp_toReal_glueOnPartition hS hdisj hcov hnull hmeas_loc G).toLp
    (fun ω ↦ (glueOnPartition hS hdisj hcov G ω).toReal)

/-- Unfolding equation for `MeasureGerm.toLpTopOfPartition`. -/
theorem toLpTopOfPartition_def (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    G.toLpTopOfPartition hS hdisj hcov hnull hmeas_loc =
      (memLp_toReal_glueOnPartition hS hdisj hcov hnull hmeas_loc G).toLp
        (fun ω ↦ (glueOnPartition hS hdisj hcov G ω).toReal) :=
  rfl

/-- Almost-everywhere evaluation of `MeasureGerm.toLpTopOfPartition`. -/
theorem coeFn_toLpTopOfPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    (G.toLpTopOfPartition hS hdisj hcov hnull hmeas_loc : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ (glueOnPartition hS hdisj hcov G ω).toReal :=
  (memLp_toReal_glueOnPartition hS hdisj hcov hnull hmeas_loc G).coeFn_toLp

/-- `MeasureGerm.toLpTopOfPartition` preserves norms: `‖G.toLpTopOfPartition ...‖ = ‖G‖`. -/
@[simp]
theorem norm_toLpTopOfPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    ‖G.toLpTopOfPartition hS hdisj hcov hnull hmeas_loc‖ = ‖G‖ :=
  norm_toLp_toReal_glueOnPartition hS hdisj hcov hnull hmeas_loc G

/-- Equivalent germs induce the same element of `Lp ℝ ∞ μ` under `toLpTopOfPartition`. -/
theorem toLpTopOfPartition_congr_equiv (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    {G H : MeasureGerm μ} (hGH : G ≈ H) :
    G.toLpTopOfPartition hS hdisj hcov hnull hmeas_loc =
      H.toLpTopOfPartition hS hdisj hcov hnull hmeas_loc :=
  MemLp.toLp_congr _ _
    ((glueOnPartition_ae_eq_of_equiv hS hdisj hcov hnull hmeas_loc hGH).fun_comp EReal.toReal)

/-- Gluing `MeasureGerm.ofLpTop g` via `toLpTopOfPartition` recovers `g : Lp ℝ ∞ μ`. -/
@[simp, grind =]
theorem toLpTopOfPartition_ofLpTop (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (g : Lp ℝ ∞ μ) :
    (ofLpTop g).toLpTopOfPartition hS hdisj hcov hnull hmeas_loc = g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpTopOfPartition hS hdisj hcov hnull hmeas_loc (ofLpTop g)] with ω hω
  rw [hω, glueOnPartition_ofLpTop, EReal.toReal_coe]

/-- Sending `G.toLpTopOfPartition` back via `MeasureGerm.ofLpTop` yields a germ equivalent (`≈`)
to `G`. -/
theorem ofLpTop_toLpTopOfPartition_equiv (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    ofLpTop (G.toLpTopOfPartition hS hdisj hcov hnull hmeas_loc) ≈ G := by
  intro A
  have hu := A.ae_subMeasure_of_ae (coeFn_toLpTopOfPartition hS hdisj hcov hnull hmeas_loc G)
  have hrep := (isRepresentedBy_def.mp
    (isRepresentedBy_glueOnPartition hS hdisj hcov hnull hmeas_loc G)).2 A
  filter_upwards [hu, hrep, G.ae_coe_toReal A] with x hx₁ hx₂ hx₃
  rw [ofLpTop_fn, hx₁, hx₂]
  exact hx₃

end MeasureGerm

namespace LInftyInfty

/-- Under local null determination and local measurability along a σ-finite partition `S`,
`LInftyInfty.ofLpTop : Lp ℝ ∞ μ →L[ℝ] LInftyInfty μ` is an isometry. -/
theorem norm_ofLpTop_eq_of_partition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (g : Lp ℝ ∞ μ) :
    ‖ofLpTop g‖ = ‖g‖ := by
  rw [ofLpTop_eq_mk, norm_mk,
    ← MeasureGerm.norm_toLpTopOfPartition hS hdisj hcov hnull hmeas_loc (MeasureGerm.ofLpTop g),
    MeasureGerm.toLpTopOfPartition_ofLpTop]

/-- Linear isometric isomorphism `Lp ℝ ∞ μ ≃ₗᵢ[ℝ] LInftyInfty μ` upgrading `LInftyInfty.ofLpTop`
whenever `(Ω, μ)` admits a σ-finite partition `S` satisfying local null determination and local
measurability. -/
def equivLpTopOfPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A) :
    Lp ℝ ∞ μ ≃ₗᵢ[ℝ] LInftyInfty μ where
  toLinearEquiv :=
    { toLinearMap := ofLpTop.toLinearMap
      invFun := fun x ↦ Quotient.liftOn' x
        (MeasureGerm.toLpTopOfPartition hS hdisj hcov hnull hmeas_loc)
        fun _ _ hGH ↦ MeasureGerm.toLpTopOfPartition_congr_equiv hS hdisj hcov hnull hmeas_loc hGH
      left_inv := MeasureGerm.toLpTopOfPartition_ofLpTop hS hdisj hcov hnull hmeas_loc
      right_inv := ind fun G ↦ sound
        (MeasureGerm.ofLpTop_toLpTopOfPartition_equiv hS hdisj hcov hnull hmeas_loc G) }
  norm_map' := norm_ofLpTop_eq_of_partition hS hdisj hcov hnull hmeas_loc

@[simp]
theorem coe_equivLpTopOfPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A) :
    ⇑(equivLpTopOfPartition hS hdisj hcov hnull hmeas_loc) = ⇑(ofLpTop (μ := μ)) :=
  rfl

/-- Evaluation of `LInftyInfty.equivLpTopOfPartition` agrees with `LInftyInfty.ofLpTop`. -/
theorem equivLpTopOfPartition_apply (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (g : Lp ℝ ∞ μ) :
    equivLpTopOfPartition hS hdisj hcov hnull hmeas_loc g = ofLpTop g :=
  rfl

@[simp, grind =]
theorem equivLpTopOfPartition_symm_mk (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (G : MeasureGerm μ) :
    (equivLpTopOfPartition hS hdisj hcov hnull hmeas_loc).symm (mk G) =
      G.toLpTopOfPartition hS hdisj hcov hnull hmeas_loc :=
  rfl

end LInftyInfty

/-- Linear isometric isomorphism `Lp ℝ ∞ μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ)` given by integration
`g ↦ (f ↦ ∫ ω, g ω * f ω ∂μ)` whenever `(Ω, μ)` admits a σ-finite partition `S` satisfying local
null determination and local measurability. -/
def dualOneEquivLpTopOfPartition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A) :
    Lp ℝ ∞ μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ) :=
  (LInftyInfty.equivLpTopOfPartition hS hdisj hcov hnull hmeas_loc).trans
    (LInftyInfty.dualOneEquiv μ)

/-- Unfolding equation for `MeasureTheory.dualOneEquivLpTopOfPartition`. -/
theorem dualOneEquivLpTopOfPartition_def (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A) :
    dualOneEquivLpTopOfPartition hS hdisj hcov hnull hmeas_loc =
      (LInftyInfty.equivLpTopOfPartition hS hdisj hcov hnull hmeas_loc).trans
        (LInftyInfty.dualOneEquiv μ) :=
  rfl

/-- Evaluating `dualOneEquivLpTopOfPartition` at `g : Lp ℝ ∞ μ` and `f : Lp ℝ 1 μ` computes the
Bochner integral `∫ ω, g ω * f ω ∂μ`. -/
@[simp, grind =]
theorem dualOneEquivLpTopOfPartition_apply (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (g : Lp ℝ ∞ μ) (f : Lp ℝ 1 μ) :
    dualOneEquivLpTopOfPartition hS hdisj hcov hnull hmeas_loc g f =
      ∫ ω, (g : Ω → ℝ) ω * (f : Ω → ℝ) ω ∂μ := by
  rw [dualOneEquivLpTopOfPartition_def, LinearIsometryEquiv.trans_apply,
    LInftyInfty.equivLpTopOfPartition_apply, LInftyInfty.dualOneEquiv_apply,
    LInftyInfty.toDual_ofLpTop_apply]

/-- Evaluating the inverse `(dualOneEquivLpTopOfPartition ...).symm T` against any `f : Lp ℝ 1 μ`
recovers `T f`. -/
@[simp]
theorem integral_dualOneEquivLpTopOfPartition_symm_mul (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (T : StrongDual ℝ (Lp ℝ 1 μ)) (f : Lp ℝ 1 μ) :
    ∫ ω, ((dualOneEquivLpTopOfPartition hS hdisj hcov hnull hmeas_loc).symm T : Ω → ℝ) ω *
        (f : Ω → ℝ) ω ∂μ = T f := by
  rw [← dualOneEquivLpTopOfPartition_apply hS hdisj hcov hnull hmeas_loc,
    LinearIsometryEquiv.apply_symm_apply]

/-- Repaired Dunford–Schwartz representation theorem: if `(Ω, μ)` admits a pairwise disjoint
σ-finite cover `S` satisfying local null determination and local measurability, then every
continuous linear functional `T` on `Lp ℝ 1 μ` is represented by a unique `g : Lp ℝ ∞ μ`
satisfying `T f = ∫ ω, g ω * f ω ∂μ` for all `f : Lp ℝ 1 μ`, and `‖T‖ = ‖g‖`. -/
theorem existsUnique_lp_top_representing_dual_of_partition (hS : ∀ α, IsSigmaFiniteSet μ (S α))
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ α, S α = Set.univ)
    (hnull : ∀ A : Set Ω, MeasurableSet A → (∀ α, μ (A ∩ S α) = 0) → μ A = 0)
    (hmeas_loc : ∀ A : Set Ω, (∀ α, MeasurableSet (A ∩ S α)) → MeasurableSet A)
    (T : StrongDual ℝ (Lp ℝ 1 μ)) :
    ∃! g : Lp ℝ ∞ μ, (∀ f : Lp ℝ 1 μ, T f = ∫ ω, g ω * f ω ∂μ) ∧ ‖T‖ = ‖g‖ := by
  let e := dualOneEquivLpTopOfPartition hS hdisj hcov hnull hmeas_loc
  refine ⟨e.symm T,
    ⟨fun f ↦
      (integral_dualOneEquivLpTopOfPartition_symm_mul hS hdisj hcov hnull hmeas_loc T f).symm,
      (e.symm.norm_map T).symm⟩, ?_⟩
  rintro g ⟨hg, -⟩
  apply e.injective
  ext f
  rw [dualOneEquivLpTopOfPartition_apply, ← hg f, e.apply_symm_apply]

/-! ### 4. Ergonomic Predicate Interface (`IsSigmaFinitePartition`) -/

namespace IsSigmaFinitePartition

/-- Every point `ω : Ω` belongs to a unique piece `S α` of a σ-finite partition. -/
theorem existsUnique_mem (hpart : IsSigmaFinitePartition μ S) (ω : Ω) :
    ∃! α : ι, ω ∈ S α :=
  existsUnique_mem_of_iUnion_eq_univ hpart.pairwise_disjoint hpart.iUnion_eq_univ ω

/-- Piecewise global function `Ω → EReal` glued from a measure germ `G` along a σ-finite partition
`hpart : IsSigmaFinitePartition μ S`. -/
def glueOnPartition (hpart : IsSigmaFinitePartition μ S) (G : MeasureGerm μ) : Ω → EReal :=
  MeasureGerm.glueOnPartition hpart.isSigmaFiniteSet hpart.pairwise_disjoint hpart.iUnion_eq_univ G

/-- Unfolding equation for `IsSigmaFinitePartition.glueOnPartition`. -/
theorem glueOnPartition_def (hpart : IsSigmaFinitePartition μ S) (G : MeasureGerm μ) :
    hpart.glueOnPartition G =
      MeasureGerm.glueOnPartition hpart.isSigmaFiniteSet hpart.pairwise_disjoint
        hpart.iUnion_eq_univ G :=
  rfl

/-- Pointwise evaluation of `hpart.glueOnPartition G` on `S α`. -/
theorem glueOnPartition_apply_of_mem (hpart : IsSigmaFinitePartition μ S) (G : MeasureGerm μ)
    {α : ι} {ω : Ω} (hω : ω ∈ S α) :
    hpart.glueOnPartition G ω = G.fn (hpart.piece α) ⟨ω, hω⟩ :=
  MeasureGerm.glueOnPartition_apply_of_mem hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ G hω

@[simp, grind =]
theorem glueOnPartition_coe (hpart : IsSigmaFinitePartition μ S) (G : MeasureGerm μ)
    {α : ι} (x : ↥(S α)) :
    hpart.glueOnPartition G (x : Ω) = G.fn (hpart.piece α) x :=
  hpart.glueOnPartition_apply_of_mem G x.2

/-- Global measurability of `hpart.glueOnPartition G` under `HasLocalMeasurability S`. -/
theorem measurable_glueOnPartition (hpart : IsSigmaFinitePartition μ S)
    (hmeas_loc : HasLocalMeasurability S) (G : MeasureGerm μ) :
    Measurable (hpart.glueOnPartition G) :=
  MeasureGerm.measurable_glueOnPartition hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hmeas_loc G

/-- Global germ representation `G.IsRepresentedBy (hpart.glueOnPartition G)` under
`HasNullDetermination μ S` and `HasLocalMeasurability S`. -/
theorem isRepresentedBy_glueOnPartition (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S) (G : MeasureGerm μ) :
    G.IsRepresentedBy (hpart.glueOnPartition G) :=
  MeasureGerm.isRepresentedBy_glueOnPartition hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hnull hmeas_loc G

/-- Every `G : MeasureGerm μ` is representable under `IsSigmaFinitePartition μ S`,
`HasNullDetermination μ S`, and `HasLocalMeasurability S`. -/
theorem isRepresentable (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S) (G : MeasureGerm μ) :
    G.IsRepresentable :=
  MeasureGerm.isRepresentable_of_partition hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hnull hmeas_loc G

/-- Every `x : LInftyInfty μ` is representable under `IsSigmaFinitePartition μ S`,
`HasNullDetermination μ S`, and `HasLocalMeasurability S`. -/
theorem isRepresentable_lInftyInfty (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S) (x : LInftyInfty μ) :
    x.IsRepresentable :=
  LInftyInfty.isRepresentable_of_partition hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hnull hmeas_loc x

/-- Equivalent germs glue to `μ`-almost-everywhere equal functions along `hpart`. -/
theorem glueOnPartition_ae_eq_of_equiv (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S)
    {G H : MeasureGerm μ} (hGH : G ≈ H) :
    hpart.glueOnPartition G =ᵐ[μ] hpart.glueOnPartition H :=
  MeasureGerm.glueOnPartition_ae_eq_of_equiv hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hnull hmeas_loc hGH

/-- `MemLp` membership in `L∞(μ)` of `(hpart.glueOnPartition G ·).toReal`. -/
theorem memLp_toReal_glueOnPartition (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S) (G : MeasureGerm μ) :
    MemLp (fun ω ↦ (hpart.glueOnPartition G ω).toReal) ∞ μ :=
  MeasureGerm.memLp_toReal_glueOnPartition hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hnull hmeas_loc G

/-- Exact `eLpNorm` identity `eLpNorm (hpart.glueOnPartition G ·).toReal ∞ μ = G.eNorm`. -/
theorem eLpNorm_toReal_glueOnPartition (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S) (G : MeasureGerm μ) :
    eLpNorm (fun ω ↦ (hpart.glueOnPartition G ω).toReal) ∞ μ = G.eNorm :=
  MeasureGerm.eLpNorm_toReal_glueOnPartition hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hnull hmeas_loc G

/-- Linear isometric isomorphism `Lp ℝ ∞ μ ≃ₗᵢ[ℝ] LInftyInfty μ` attached to a σ-finite partition
satisfying `HasNullDetermination μ S` and `HasLocalMeasurability S`. -/
def equivLpTop (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S) :
    Lp ℝ ∞ μ ≃ₗᵢ[ℝ] LInftyInfty μ :=
  LInftyInfty.equivLpTopOfPartition hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hnull hmeas_loc

@[simp]
theorem coe_equivLpTop (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S) :
    ⇑(hpart.equivLpTop hnull hmeas_loc) = ⇑(LInftyInfty.ofLpTop (μ := μ)) :=
  rfl

/-- Linear isometric isomorphism `Lp ℝ ∞ μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ)` attached to a σ-finite
partition satisfying `HasNullDetermination μ S` and `HasLocalMeasurability S`. -/
def dualOneEquivLpTop (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S) :
    Lp ℝ ∞ μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ) :=
  dualOneEquivLpTopOfPartition hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hnull hmeas_loc

@[simp, grind =]
theorem dualOneEquivLpTop_apply (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S)
    (g : Lp ℝ ∞ μ) (f : Lp ℝ 1 μ) :
    hpart.dualOneEquivLpTop hnull hmeas_loc g f = ∫ ω, (g : Ω → ℝ) ω * (f : Ω → ℝ) ω ∂μ :=
  dualOneEquivLpTopOfPartition_apply hpart.isSigmaFiniteSet hpart.pairwise_disjoint
    hpart.iUnion_eq_univ hnull hmeas_loc g f

/-- Existence and uniqueness of the norm-preserving `Lp ℝ ∞ μ` representative of any continuous
linear functional `T : StrongDual ℝ (Lp ℝ 1 μ)` under `IsSigmaFinitePartition μ S`,
`HasNullDetermination μ S`, and `HasLocalMeasurability S`. -/
theorem existsUnique_lp_top_representing_dual (hpart : IsSigmaFinitePartition μ S)
    (hnull : HasNullDetermination μ S) (hmeas_loc : HasLocalMeasurability S)
    (T : StrongDual ℝ (Lp ℝ 1 μ)) :
    ∃! g : Lp ℝ ∞ μ, (∀ f : Lp ℝ 1 μ, T f = ∫ ω, g ω * f ω ∂μ) ∧ ‖T‖ = ‖g‖ :=
  existsUnique_lp_top_representing_dual_of_partition hpart.isSigmaFiniteSet
    hpart.pairwise_disjoint hpart.iUnion_eq_univ hnull hmeas_loc T

end IsSigmaFinitePartition

end LpTopEquivalence

/-! ### 5. Concrete Non-$\sigma$-Finite Inhabitation Witness (`DiscreteReal`, Counting Measure) -/

section DiscreteRealWitness

/-- Copy of `ℝ` equipped with the discrete σ-algebra `⊤`, used with counting measure as a
canonical uncountable, genuinely non-σ-finite measure space satisfying all hypotheses of the
σ-finite partition representation theorem. -/
def DiscreteReal : Type := ℝ

namespace DiscreteReal

/-- Canonical bijection between `DiscreteReal` and `ℝ`. -/
def equivReal : DiscreteReal ≃ ℝ := Equiv.refl ℝ

/-- Discrete σ-algebra `⊤` on `DiscreteReal` in which every subset is measurable. -/
instance instMeasurableSpace : MeasurableSpace DiscreteReal := ⊤

/-- Every singleton subset of `DiscreteReal` is measurable. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass DiscreteReal :=
  ⟨fun _ ↦ trivial⟩

/-- `DiscreteReal` is inhabited by `0`. -/
instance instInhabited : Inhabited DiscreteReal := ⟨equivReal.symm 0⟩

end DiscreteReal

/-- Counting measure on `DiscreteReal` is not `SigmaFinite` because `DiscreteReal` is uncountable
and finite counting measure sets are finite. -/
theorem not_sigmaFinite_count_discreteReal :
    ¬ SigmaFinite (Measure.count : Measure DiscreteReal) := by
  intro hsf
  let μ : Measure DiscreteReal := Measure.count
  have hcnt : (Set.univ : Set DiscreteReal).Countable := by
    rw [← iUnion_spanningSets μ]
    refine countable_iUnion fun n ↦ ?_
    have hfin : (spanningSets μ n).Finite :=
      Measure.count_apply_lt_top.mp (measure_spanningSets_lt_top μ n)
    exact hfin.countable
  have hreal : (Set.univ : Set ℝ).Countable := by
    have himg := hcnt.image DiscreteReal.equivReal
    rwa [image_univ, DiscreteReal.equivReal.range_eq_univ] at himg
  exact not_countable_univ hreal

/-- The singleton family `x ↦ {x}` is a σ-finite partition of `(DiscreteReal, Measure.count)`. -/
theorem isSigmaFinitePartition_singleton_discreteReal :
    IsSigmaFinitePartition (Measure.count : Measure DiscreteReal)
      (fun x : DiscreteReal ↦ ({x} : Set DiscreteReal)) := by
  refine ⟨fun x ↦ IsSigmaFiniteSet.of_measure_lt_top (measurableSet_singleton x) ?_,
    fun x y hxy ↦ Set.disjoint_singleton.mpr hxy, ?_⟩
  · simp
  · ext y
    simp

/-- Every finite-measure subset of `(DiscreteReal, Measure.count)` meets at most countably many
(in fact finitely many) singletons `{x}`. -/
theorem hasCountableFiniteMeasureIntersections_singleton_discreteReal :
    HasCountableFiniteMeasureIntersections (Measure.count : Measure DiscreteReal)
      (fun x : DiscreteReal ↦ ({x} : Set DiscreteReal)) := by
  intro A _ hfin
  have hAfin : A.Finite := Measure.count_apply_lt_top.mp hfin
  refine hAfin.countable.mono fun x hx ↦ ?_
  rcases hx with ⟨y, hyA, hyx⟩
  rwa [mem_singleton_iff.mp hyx] at hyA

/-- Counting measure on `DiscreteReal` satisfies local null determination along singletons `{x}`. -/
theorem hasNullDetermination_singleton_discreteReal :
    HasNullDetermination (Measure.count : Measure DiscreteReal)
      (fun x : DiscreteReal ↦ ({x} : Set DiscreteReal)) := by
  intro A _ h0
  have hemp : A = ∅ := eq_empty_of_forall_notMem fun x hxA ↦ by
    have h1 : A ∩ {x} = ∅ := Measure.count_eq_zero_iff.mp (h0 x)
    exact notMem_empty x (h1 ▸ ⟨hxA, rfl⟩)
  simp [hemp]

/-- The discrete σ-algebra `⊤` on `DiscreteReal` satisfies local measurability along singletons
`{x}`. -/
theorem hasLocalMeasurability_singleton_discreteReal :
    HasLocalMeasurability (fun x : DiscreteReal ↦ ({x} : Set DiscreteReal)) :=
  fun _ _ ↦ trivial

private lemma count_singleton_ne_top_discreteReal (x₀ : DiscreteReal) :
    (Measure.count : Measure DiscreteReal) {x₀} ≠ ∞ := by
  simp

private lemma integral_indicator_singleton_count_discreteReal (x₀ : DiscreteReal) :
    let μ : Measure DiscreteReal := Measure.count
    let g₀ : Lp ℝ ∞ μ :=
      indicatorConstLp ∞ (measurableSet_singleton x₀) (count_singleton_ne_top_discreteReal x₀) 1
    let f₀ : Lp ℝ 1 μ :=
      indicatorConstLp 1 (measurableSet_singleton x₀) (count_singleton_ne_top_discreteReal x₀) 1
    LInftyInfty.toDual (LInftyInfty.ofLpTop g₀) f₀ = 1 := by
  intro μ g₀ f₀
  rw [LInftyInfty.toDual_ofLpTop_apply]
  have hcongr : (fun ω : DiscreteReal ↦ (g₀ : DiscreteReal → ℝ) ω * (f₀ : DiscreteReal → ℝ) ω) =ᵐ[μ]
      ({x₀} : Set DiscreteReal).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [indicatorConstLp_coeFn (p := ∞) (μ := μ)
        (hs := measurableSet_singleton x₀) (hμs := count_singleton_ne_top_discreteReal x₀)
        (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (μ := μ)
        (hs := measurableSet_singleton x₀) (hμs := count_singleton_ne_top_discreteReal x₀)
        (c := (1 : ℝ))] with ω hg hf
    dsimp only [g₀, f₀]
    rw [hg, hf]
    by_cases hω : ω ∈ ({x₀} : Set DiscreteReal)
    · simp [hω]
    · simp [hω]
  rw [integral_congr_ae hcongr, integral_indicator (measurableSet_singleton x₀), setIntegral_const,
    smul_eq_mul, mul_one, count_real_singleton]

/-- `Lp ℝ 1 (Measure.count : Measure DiscreteReal)` is nontrivial. -/
instance instNontrivialLpOneDiscreteRealCount :
    Nontrivial (Lp ℝ 1 (Measure.count : Measure DiscreteReal)) := by
  let x₀ : DiscreteReal := default
  let μ : Measure DiscreteReal := Measure.count
  let f₀ : Lp ℝ 1 μ :=
    indicatorConstLp 1 (measurableSet_singleton x₀) (count_singleton_ne_top_discreteReal x₀) 1
  refine ⟨⟨f₀, 0, fun hf0 ↦ ?_⟩⟩
  have h1 := integral_indicator_singleton_count_discreteReal x₀
  dsimp only [μ] at h1
  rw [show indicatorConstLp 1 (measurableSet_singleton x₀)
    (count_singleton_ne_top_discreteReal x₀) (1 : ℝ) = f₀ from rfl, hf0, map_zero] at h1
  exact zero_ne_one h1

/-- `LInftyInfty (Measure.count : Measure DiscreteReal)` is nontrivial. -/
instance instNontrivialLInftyInftyDiscreteRealCount :
    Nontrivial (LInftyInfty (Measure.count : Measure DiscreteReal)) := by
  let x₀ : DiscreteReal := default
  let μ : Measure DiscreteReal := Measure.count
  let g₀ : Lp ℝ ∞ μ :=
    indicatorConstLp ∞ (measurableSet_singleton x₀) (count_singleton_ne_top_discreteReal x₀) 1
  refine ⟨⟨LInftyInfty.ofLpTop g₀, 0, fun hg0 ↦ ?_⟩⟩
  have h1 := integral_indicator_singleton_count_discreteReal x₀
  dsimp only [μ] at h1
  rw [show indicatorConstLp ∞ (measurableSet_singleton x₀)
    (count_singleton_ne_top_discreteReal x₀) (1 : ℝ) = g₀ from rfl, hg0, map_zero,
    zero_apply] at h1
  exact zero_ne_one h1

/-- `Lp ℝ ∞ (Measure.count : Measure DiscreteReal)` is nontrivial. -/
instance instNontrivialLpTopDiscreteRealCount :
    Nontrivial (Lp ℝ ∞ (Measure.count : Measure DiscreteReal)) := by
  let x₀ : DiscreteReal := default
  let μ : Measure DiscreteReal := Measure.count
  let g₀ : Lp ℝ ∞ μ :=
    indicatorConstLp ∞ (measurableSet_singleton x₀) (count_singleton_ne_top_discreteReal x₀) 1
  refine ⟨⟨g₀, 0, fun hg0 ↦ ?_⟩⟩
  have h1 := integral_indicator_singleton_count_discreteReal x₀
  dsimp only [μ] at h1
  rw [show indicatorConstLp ∞ (measurableSet_singleton x₀)
    (count_singleton_ne_top_discreteReal x₀) (1 : ℝ) = g₀ from rfl, hg0, map_zero, map_zero,
    zero_apply] at h1
  exact zero_ne_one h1

/-- Every measure germ on the non-σ-finite space `(DiscreteReal, Measure.count)` is representable
by a single measurable function. -/
theorem isRepresentable_discreteReal_count
    (G : MeasureGerm (Measure.count : Measure DiscreteReal)) :
    G.IsRepresentable :=
  isSigmaFinitePartition_singleton_discreteReal.isRepresentable
    hasNullDetermination_singleton_discreteReal hasLocalMeasurability_singleton_discreteReal G

/-- Linear isometric isomorphism between `Lp ℝ ∞ Measure.count` and `LInftyInfty Measure.count` on
`DiscreteReal`. -/
def equivLpTopDiscreteRealCount :
    Lp ℝ ∞ (Measure.count : Measure DiscreteReal) ≃ₗᵢ[ℝ]
      LInftyInfty (Measure.count : Measure DiscreteReal) :=
  isSigmaFinitePartition_singleton_discreteReal.equivLpTop
    hasNullDetermination_singleton_discreteReal hasLocalMeasurability_singleton_discreteReal

/-- Linear isometric isomorphism between `Lp ℝ ∞ Measure.count` and
`StrongDual ℝ (Lp ℝ 1 Measure.count)` on the non-σ-finite space `DiscreteReal`. -/
def dualOneEquivLpTopDiscreteRealCount :
    Lp ℝ ∞ (Measure.count : Measure DiscreteReal) ≃ₗᵢ[ℝ]
      StrongDual ℝ (Lp ℝ 1 (Measure.count : Measure DiscreteReal)) :=
  isSigmaFinitePartition_singleton_discreteReal.dualOneEquivLpTop
    hasNullDetermination_singleton_discreteReal hasLocalMeasurability_singleton_discreteReal

@[simp, grind =]
theorem dualOneEquivLpTopDiscreteRealCount_apply
    (g : Lp ℝ ∞ (Measure.count : Measure DiscreteReal))
    (f : Lp ℝ 1 (Measure.count : Measure DiscreteReal)) :
    dualOneEquivLpTopDiscreteRealCount g f =
      ∫ ω, (g : DiscreteReal → ℝ) ω * (f : DiscreteReal → ℝ) ω
        ∂(Measure.count : Measure DiscreteReal) :=
  isSigmaFinitePartition_singleton_discreteReal.dualOneEquivLpTop_apply
    hasNullDetermination_singleton_discreteReal hasLocalMeasurability_singleton_discreteReal g f

/-- Joint intended-domain non-vacuity witness on `(DiscreteReal, Measure.count)`: the space is
genuinely non-σ-finite, its singleton family satisfies `IsSigmaFinitePartition`,
`HasCountableFiniteMeasureIntersections`, `HasNullDetermination`, and `HasLocalMeasurability`,
both `Lp ℝ 1 Measure.count` and `LInftyInfty Measure.count` are nontrivial, every measure germ is
representable by a global measurable function, and `Lp ℝ ∞ Measure.count` is linearly isometrically
isomorphic to `StrongDual ℝ (Lp ℝ 1 Measure.count)`. -/
theorem discreteReal_count_partition_witness :
    let μ : Measure DiscreteReal := Measure.count
    let S : DiscreteReal → Set DiscreteReal := fun x ↦ {x}
    ¬ SigmaFinite μ ∧
      IsSigmaFinitePartition μ S ∧
      HasCountableFiniteMeasureIntersections μ S ∧
      HasNullDetermination μ S ∧
      HasLocalMeasurability S ∧
      Nontrivial (Lp ℝ 1 μ) ∧
      Nontrivial (LInftyInfty μ) ∧
      (∀ G : MeasureGerm μ, G.IsRepresentable) ∧
      Nonempty (Lp ℝ ∞ μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ)) :=
  ⟨not_sigmaFinite_count_discreteReal,
    isSigmaFinitePartition_singleton_discreteReal,
    hasCountableFiniteMeasureIntersections_singleton_discreteReal,
    hasNullDetermination_singleton_discreteReal,
    hasLocalMeasurability_singleton_discreteReal,
    inferInstance,
    inferInstance,
    isRepresentable_discreteReal_count,
    ⟨dualOneEquivLpTopDiscreteRealCount⟩⟩

end DiscreteRealWitness

end Papers.arxiv_2405_20360

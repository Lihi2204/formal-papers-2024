module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Spaces of metrics are
   Baire", arXiv:2402.04565, https://arxiv.org/abs/2402.04565. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.ZeroDimBaire.Ultrametric
public import Papers.arxiv_2402_04565.ContinuousPseudometric

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Spaces of R-Valued Continuous Pseudo-Ultrametrics and Ultraparacompactness

This module formalizes the non-Archimedean function-space foundations of Yoshito Ishiki's paper
*Spaces of metrics are Baire* (`arXiv:2402.04565`):

- `IsRangeSet` and `IsCharacteristicRangeSet`: range sets $R \subseteq [0, \infty)$ containing $0$
  and characteristic range sets ($\forall z > 0, \exists r \in R \setminus \{0\}, r < z$,
  equivalently $\inf(R \setminus \{0\}) = 0$).
- `UltraparacompactSpace`: topological spaces in which every open covering admits a
  pairwise-disjoint open refinement, together with the deduction of ultraparacompactness for
  every pseudo-ultrametric space.
- `UltraContinuousPseudometric X R`: the space $\mathrm{UCPM}(X, R)$ of $R$-valued continuous
  pseudo-ultrametrics on $X$, equipped with open balls $U(x, r; d)$ and the non-Archimedean
  supremum extended ultrametric $\mathcal{UD}_X^R$.
- `completeSpace_ultraContinuousPseudometric` and `baireSpace_ultraContinuousPseudometric`:
  completeness and Baireness of $(\mathrm{UCPM}(X, R), \mathcal{UD}_X^R)$ for every topological
  space $X$ and every range set $R$.
- `ultraCompatibleMetricSet`, `ultraCompleteMetricSet`, `IsRUltrametrizable`,
  `ultraLebesgueNumberSet`, `ultraUniformIdSet`, and
  `ultraUniformIdSet_subset_ultraCompatibleMetricSet`: the subspaces $\mathrm{UMet}(X; R)$ and
  $\mathrm{UComp}(X; R)$, $R$-valued ultrametrizability, the loci $\mathrm{UL}(\mathcal{C}; R)$
  and $\mathrm{UI}(w; R)$, and the inclusion $\mathrm{UI}(w; R) \subseteq \mathrm{UMet}(X; R)$
  for $w \in \mathrm{Met}(X)$.

## Main declarations

- `Papers.arxiv_2402_04565.IsRangeSet`,
  `Papers.arxiv_2402_04565.IsCharacteristicRangeSet`,
  `Papers.arxiv_2402_04565.isCharacteristicRangeSet_iff_sInf_eq_zero`: range sets and
  characteristic range sets.
- `Papers.arxiv_2402_04565.UltraparacompactSpace`,
  `Papers.arxiv_2402_04565.ultraparacompactSpace_of_isUltrametricDist`: ultraparacompact
  spaces and ultraparacompactness of pseudo-ultrametric spaces.
- `Papers.arxiv_2402_04565.UltraContinuousPseudometric`,
  `Papers.arxiv_2402_04565.UltraContinuousPseudometric.ultraSupEDist`,
  `Papers.arxiv_2402_04565.UltraContinuousPseudometric.ultraSupEDist_triangle_max`,
  `Papers.arxiv_2402_04565.UltraContinuousPseudometric.instEMetricSpace`: $R$-valued continuous
  pseudo-ultrametrics and the extended ultrametric $\mathcal{UD}_X^R$.
- `Papers.arxiv_2402_04565.completeSpace_ultraContinuousPseudometric`,
  `Papers.arxiv_2402_04565.baireSpace_ultraContinuousPseudometric`: completeness and Baireness
  of $(\mathrm{UCPM}(X, R), \mathcal{UD}_X^R)$.
- `Papers.arxiv_2402_04565.ultraCompatibleMetricSet`,
  `Papers.arxiv_2402_04565.ultraCompleteMetricSet`,
  `Papers.arxiv_2402_04565.IsRUltrametrizable`,
  `Papers.arxiv_2402_04565.ultraLebesgueNumberSet`,
  `Papers.arxiv_2402_04565.ultraUniformIdSet`,
  `Papers.arxiv_2402_04565.ultraUniformIdSet_subset_ultraCompatibleMetricSet`: subspaces,
  loci, and topology generation.

## Source correspondence

- Source preprint: `smbaire.tex` (`arXiv:2402.04565`).
- Section 1.3: range sets, characteristic range sets, $\mathrm{UCPM}(X, R)$,
  $\mathrm{UMet}(X; R)$, $\mathcal{UD}_X^R$, $\mathrm{UL}(\mathcal{C}; R)$, $\mathrm{UI}(w; R)$,
  $\mathrm{UComp}(X; R)$.
- Section 2: ultraparacompact spaces.
- Lemma 2.4 (`\label{lem:daiji}`, Non-Archimedean part):
  `Papers.arxiv_2402_04565.completeSpace_ultraContinuousPseudometric`,
  `Papers.arxiv_2402_04565.baireSpace_ultraContinuousPseudometric`.
- Lemma 2.6:
  `Papers.arxiv_2402_04565.ultraUniformIdSet_subset_ultraCompatibleMetricSet`.

## Formalization Notes

None for the definitions and lemmas in this module.
-/

@[expose] public section

namespace Papers.arxiv_2402_04565

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal

universe u

section RangeSetsAndUltraparacompact

/-- A subset `R ⊆ ℝ` is a *range set* if `R ⊆ [0, ∞)` and `0 ∈ R`. -/
def IsRangeSet (R : Set ℝ) : Prop :=
  R ⊆ Ici 0 ∧ (0 : ℝ) ∈ R

/-- Definitional unfolding of `IsRangeSet`. -/
lemma isRangeSet_def (R : Set ℝ) : IsRangeSet R = (R ⊆ Ici 0 ∧ (0 : ℝ) ∈ R) :=
  rfl

/-- Characterization of `IsRangeSet`. -/
@[simp, grind =]
lemma isRangeSet_iff {R : Set ℝ} : IsRangeSet R ↔ R ⊆ Ici 0 ∧ (0 : ℝ) ∈ R :=
  Iff.rfl

/-- Nonnegativity of elements in a range set. -/
lemma IsRangeSet.nonneg {R : Set ℝ} (hR : IsRangeSet R) {r : ℝ} (hr : r ∈ R) : 0 ≤ r :=
  hR.1 hr

/-- Zero belongs to every range set. -/
lemma IsRangeSet.zero_mem {R : Set ℝ} (hR : IsRangeSet R) : (0 : ℝ) ∈ R :=
  hR.2

/-- A range set `R` is *characteristic* if for every `z > 0`, there exists `r ∈ R` with
`0 < r < z`. -/
def IsCharacteristicRangeSet (R : Set ℝ) : Prop :=
  IsRangeSet R ∧ ∀ z : ℝ, 0 < z → ∃ r ∈ R, 0 < r ∧ r < z

/-- Definitional unfolding of `IsCharacteristicRangeSet`. -/
lemma isCharacteristicRangeSet_def (R : Set ℝ) :
    IsCharacteristicRangeSet R = (IsRangeSet R ∧ ∀ z : ℝ, 0 < z → ∃ r ∈ R, 0 < r ∧ r < z) :=
  rfl

/-- Characterization of `IsCharacteristicRangeSet`. -/
@[simp, grind =]
lemma isCharacteristicRangeSet_iff {R : Set ℝ} :
    IsCharacteristicRangeSet R ↔ IsRangeSet R ∧ ∀ z : ℝ, 0 < z → ∃ r ∈ R, 0 < r ∧ r < z :=
  Iff.rfl

/-- A range set `R` is characteristic if and only if `R \ {0}` is nonempty and `sInf (R \ {0}) = 0`.
-/
theorem isCharacteristicRangeSet_iff_sInf_eq_zero {R : Set ℝ} (hR : IsRangeSet R) :
    IsCharacteristicRangeSet R ↔ (R \ {0}).Nonempty ∧ sInf (R \ {0}) = 0 := by
  have hbdd : BddBelow (R \ {0}) := ⟨0, fun r hr ↦ hR.nonneg hr.1⟩
  refine ⟨fun hchar ↦ ?_, fun ⟨hne, hinf⟩ ↦ ⟨hR, fun z hz ↦ ?_⟩⟩
  · obtain ⟨r₁, hr₁, hr₁_pos, _⟩ := hchar.2 1 zero_lt_one
    have hne : (R \ {0}).Nonempty := ⟨r₁, hr₁, hr₁_pos.ne'⟩
    refine ⟨hne, le_antisymm ?_ (le_csInf hne fun r hr ↦ hR.nonneg hr.1)⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r, hr, _, hr_lt⟩ := hchar.2 ε hε
    have hr_diff : r ∈ R \ {0} := ⟨hr, ne_of_gt ‹0 < r›⟩
    exact (csInf_le hbdd hr_diff).trans (by linarith)
  · have hlt : sInf (R \ {0}) < z := by rwa [hinf]
    obtain ⟨r, ⟨hr, hr0⟩, hrz⟩ := exists_lt_of_csInf_lt hne hlt
    have hr_pos : 0 < r := lt_of_le_of_ne (hR.nonneg hr) (Ne.symm hr0)
    exact ⟨r, hr, hr_pos, hrz⟩

/-- A topological space `X` is *ultraparacompact* if every open covering of `X` admits a
pairwise-disjoint open refinement covering `X`. -/
class UltraparacompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_precise_pairwiseDisjoint_open_refinement :
    ∀ {I : Type*} (C : I → Set X), (∀ i, IsOpen (C i)) → (⋃ i, C i = univ) →
      ∃ O : I → Set X, (∀ i, IsOpen (O i)) ∧ Pairwise (Disjoint on O) ∧
        (⋃ i, O i = univ) ∧ ∀ i, O i ⊆ C i

/-- Any topological space in which every open covering by subsets admits a pairwise-disjoint
open refinement is ultraparacompact. -/
theorem ultraparacompactSpace_of_exists_pairwiseDisjoint_open_refinement
    {X : Type*} [TopologicalSpace X]
    (h : ∀ (𝒞 : Set (Set X)), (∀ U ∈ 𝒞, IsOpen U) → ⋃₀ 𝒞 = univ →
      ∃ 𝒪 : Set (Set X), (∀ U ∈ 𝒪, IsOpen U) ∧ 𝒪.PairwiseDisjoint id ∧
        ⋃₀ 𝒪 = univ ∧ ∀ U ∈ 𝒪, ∃ V ∈ 𝒞, U ⊆ V) :
    UltraparacompactSpace X where
  exists_precise_pairwiseDisjoint_open_refinement C hCo hCu := by
    classical
    obtain ⟨𝒪, h𝒪o, h𝒪disj, h𝒪u, h𝒪sub⟩ := h (range C)
      (by rintro _ ⟨i, rfl⟩; exact hCo i) (by rw [sUnion_range]; exact hCu)
    have hidx : ∀ U : 𝒪, ∃ i, U.1 ⊆ C i := by
      rintro ⟨U, hU⟩
      obtain ⟨V, ⟨i, rfl⟩, hUV⟩ := h𝒪sub U hU
      exact ⟨i, hUV⟩
    choose f hf using hidx
    let O : _ → Set X := fun i ↦ ⋃ (U : 𝒪) (_ : f U = i), U.1
    refine ⟨O, fun i ↦ isOpen_iUnion fun U ↦ isOpen_iUnion fun _ ↦ h𝒪o U.1 U.2, ?_, ?_, ?_⟩
    · intro i₁ i₂ hne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨U₁, hU₁⟩ := mem_iUnion.mp hx₁
      obtain ⟨hfU₁, hxU₁⟩ := mem_iUnion.mp hU₁
      obtain ⟨U₂, hU₂⟩ := mem_iUnion.mp hx₂
      obtain ⟨hfU₂, hxU₂⟩ := mem_iUnion.mp hU₂
      have hU_eq : U₁ = U₂ := by
        by_contra hUne
        have hval_ne : U₁.1 ≠ U₂.1 := fun heq ↦ hUne (Subtype.ext heq)
        exact Set.disjoint_left.mp (h𝒪disj U₁.2 U₂.2 hval_ne) hxU₁ hxU₂
      exact hne (hfU₁.symm.trans (hU_eq ▸ hfU₂))
    · ext x
      simp only [O, mem_iUnion, mem_univ, iff_true]
      obtain ⟨U, hU𝒪, hxU⟩ := mem_sUnion.mp (h𝒪u ▸ mem_univ x)
      exact ⟨f ⟨U, hU𝒪⟩, ⟨U, hU𝒪⟩, rfl, hxU⟩
    · intro i x hx
      obtain ⟨U, hU⟩ := mem_iUnion.mp hx
      obtain ⟨hfU, hxU⟩ := mem_iUnion.mp hU
      exact hfU ▸ hf U hxU

/-- Every ultranormal paracompact space is ultraparacompact. -/
theorem ultraparacompactSpace_of_ultranormal_paracompact (X : Type*) [TopologicalSpace X]
    [UltranormalSpace X] [ParacompactSpace X] :
    UltraparacompactSpace X where
  exists_precise_pairwiseDisjoint_open_refinement C hCo hCu := by
    obtain ⟨O, hOcl, hOdisj, hOu, hOsub⟩ :=
      UltranormalSpace.exists_precise_pairwiseDisjoint_isClopen_refinement C hCo hCu
    exact ⟨O, fun i ↦ (hOcl i).isOpen, hOdisj, hOu, hOsub⟩

/-- Every pseudo-ultrametric space is ultraparacompact. -/
theorem ultraparacompactSpace_of_isUltrametricDist (X : Type*) [PseudoMetricSpace X]
    [IsUltrametricDist X] :
    UltraparacompactSpace X := by
  have _ : UltranormalSpace X := UltranormalSpace.of_isUltrametricDist X
  exact ultraparacompactSpace_of_ultranormal_paracompact X

end RangeSetsAndUltraparacompact

section UltraContinuousPseudometricDefs

/-- An `R`-valued continuous pseudo-ultrametric on a topological space `X`, corresponding to an
element of `UCPM(X, R)`. -/
@[ext]
structure UltraContinuousPseudometric (X : Type*) [TopologicalSpace X] (R : Set ℝ) where
  /-- Underlying distance function `dist : X → X → ℝ`. -/
  dist : X → X → ℝ
  /-- Distance from a point to itself vanishes. -/
  dist_self : ∀ x, dist x x = 0
  /-- Symmetry of `dist`. -/
  dist_comm : ∀ x y, dist x y = dist y x
  /-- Strong (ultrametric) triangle inequality for `dist`. -/
  dist_triangle_max : ∀ x y z, dist x z ≤ max (dist x y) (dist y z)
  /-- Joint continuity of `dist` on `X × X`. -/
  continuous_dist : Continuous fun p : X × X ↦ dist p.1 p.2
  /-- All pairwise distances belong to `R`. -/
  mem_range : ∀ x y, dist x y ∈ R

namespace UltraContinuousPseudometric

variable {X : Type*} [TopologicalSpace X] {R : Set ℝ}

/-- Coercion from `UltraContinuousPseudometric X R` to distance functions `X → X → ℝ`. -/
instance instCoeFun : CoeFun (UltraContinuousPseudometric X R) (fun _ ↦ X → X → ℝ) where
  coe d := d.dist

/-- Evaluation of an `UltraContinuousPseudometric.mk` constructor via function coercion. -/
@[simp]
lemma coe_mk (dist : X → X → ℝ) (h1 h2 h3 h4 h5) (x y : X) :
    (⟨dist, h1, h2, h3, h4, h5⟩ : UltraContinuousPseudometric X R) x y = dist x y :=
  rfl

/-- Pointwise extensionality for `UltraContinuousPseudometric X R`. -/
lemma ext_iff' {d e : UltraContinuousPseudometric X R} : d = e ↔ ∀ x y, d x y = e x y :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ UltraContinuousPseudometric.ext (funext₂ h)⟩

/-- Distance from a point to itself vanishes. -/
@[simp]
lemma dist_self' (d : UltraContinuousPseudometric X R) (x : X) : d x x = 0 :=
  d.dist_self x

/-- Symmetry of an `R`-valued continuous pseudo-ultrametric. -/
lemma dist_comm' (d : UltraContinuousPseudometric X R) (x y : X) : d x y = d y x :=
  d.dist_comm x y

/-- Nonnegativity of an `R`-valued continuous pseudo-ultrametric. -/
lemma dist_nonneg (d : UltraContinuousPseudometric X R) (x y : X) : 0 ≤ d x y := by
  have h := d.dist_triangle_max x y x
  rw [d.dist_self x, d.dist_comm y x, max_self] at h
  exact h

/-- Ordinary triangle inequality deduced from the strong triangle inequality. -/
lemma dist_triangle (d : UltraContinuousPseudometric X R) (x y z : X) :
    d x z ≤ d x y + d y z :=
  (d.dist_triangle_max x y z).trans
    (max_le_add_of_nonneg (d.dist_nonneg x y) (d.dist_nonneg y z))

/-- Forgetful map from `UltraContinuousPseudometric X R` to `ContinuousPseudometric X`. -/
def toContinuousPseudometric (d : UltraContinuousPseudometric X R) : ContinuousPseudometric X where
  dist := d.dist
  dist_self := d.dist_self
  dist_comm := d.dist_comm
  dist_triangle := d.dist_triangle
  continuous_dist := d.continuous_dist

/-- Pointwise evaluation of `toContinuousPseudometric`. -/
@[simp]
lemma toContinuousPseudometric_apply (d : UltraContinuousPseudometric X R) (x y : X) :
    d.toContinuousPseudometric x y = d x y :=
  rfl

/-- Injectivity of `toContinuousPseudometric`. -/
lemma toContinuousPseudometric_injective :
    Function.Injective (toContinuousPseudometric (X := X) (R := R)) :=
  fun _ _ h ↦ ext_iff'.mpr (ContinuousPseudometric.ext_iff'.mp h)

/-- The `PseudoMetricSpace X` structure induced by `d : UltraContinuousPseudometric X R`. -/
@[instance_reducible]
noncomputable def toPseudoMetricSpace (d : UltraContinuousPseudometric X R) :
    PseudoMetricSpace X :=
  d.toContinuousPseudometric.toPseudoMetricSpace

/-- The pseudometric space induced by `d` satisfies `IsUltrametricDist`. -/
lemma isUltrametricDist (d : UltraContinuousPseudometric X R) :
    @IsUltrametricDist X d.toPseudoMetricSpace.toDist :=
  @IsUltrametricDist.mk X d.toPseudoMetricSpace.toDist d.dist_triangle_max

/-- The open ball `U(x, r; d) = {p ∈ X | d x p < r}` centered at `x` with radius `r`. -/
def openBall (d : UltraContinuousPseudometric X R) (x : X) (r : ℝ) : Set X :=
  {p : X | d x p < r}

/-- Definitional unfolding of `UltraContinuousPseudometric.openBall`. -/
lemma openBall_def (d : UltraContinuousPseudometric X R) (x : X) (r : ℝ) :
    d.openBall x r = {p : X | d x p < r} :=
  rfl

/-- Membership characterization for `UltraContinuousPseudometric.openBall`. -/
@[simp, grind =]
lemma mem_openBall_iff (d : UltraContinuousPseudometric X R) (x p : X) (r : ℝ) :
    p ∈ d.openBall x r ↔ d x p < r :=
  Iff.rfl

/-- `d.openBall x r` coincides with `d.toContinuousPseudometric.openBall x r`. -/
lemma openBall_eq (d : UltraContinuousPseudometric X R) (x : X) (r : ℝ) :
    d.openBall x r = d.toContinuousPseudometric.openBall x r :=
  rfl

/-- The set of `ℝ≥0∞` values `ENNReal.ofReal ε` (`ε ∈ insert 0 R`, `0 ≤ ε`) dominating the
non-Archimedean discrepancy between `d` and `e`. -/
def ultraDiffSet (d e : UltraContinuousPseudometric X R) : Set ℝ≥0∞ :=
  {u : ℝ≥0∞ | ∃ ε ∈ insert (0 : ℝ) R, 0 ≤ ε ∧ ENNReal.ofReal ε = u ∧
    ∀ x y : X, d x y ≤ max (e x y) ε ∧ e x y ≤ max (d x y) ε}

/-- When `R` is a range set, `ultraDiffSet d e` is parameterized directly by `ε ∈ R`. -/
theorem ultraDiffSet_eq_of_isRangeSet (hR : IsRangeSet R)
    (d e : UltraContinuousPseudometric X R) :
    ultraDiffSet d e =
      {u : ℝ≥0∞ | ∃ ε ∈ R, ENNReal.ofReal ε = u ∧
        ∀ x y : X, d x y ≤ max (e x y) ε ∧ e x y ≤ max (d x y) ε} := by
  ext u
  simp only [ultraDiffSet, mem_ofPred_eq, mem_insert_iff]
  refine ⟨fun ⟨ε, hε, _, hu, hle⟩ ↦ ?_, fun ⟨ε, hε, hu, hle⟩ ↦ ?_⟩
  · rcases hε with rfl | hεR
    · exact ⟨0, hR.zero_mem, hu, hle⟩
    · exact ⟨ε, hεR, hu, hle⟩
  · exact ⟨ε, Or.inr hε, hR.nonneg hε, hu, hle⟩

/-- The non-Archimedean supremum extended ultrametric `UD_X^R(d, e)` in `ℝ≥0∞`. -/
noncomputable def ultraSupEDist (d e : UltraContinuousPseudometric X R) : ℝ≥0∞ :=
  sInf (ultraDiffSet d e)

/-- Definitional unfolding of `UltraContinuousPseudometric.ultraSupEDist`. -/
lemma ultraSupEDist_def (d e : UltraContinuousPseudometric X R) :
    ultraSupEDist d e = sInf (ultraDiffSet d e) :=
  rfl

/-- Self-distance vanishes for `ultraSupEDist`. -/
theorem ultraSupEDist_self (d : UltraContinuousPseudometric X R) : ultraSupEDist d d = 0 := by
  refine le_antisymm ?_ zero_le
  refine sInf_le ⟨0, mem_insert 0 R, le_rfl, ENNReal.ofReal_zero, fun x y ↦ ?_⟩
  exact ⟨le_max_left _ _, le_max_left _ _⟩

/-- Symmetry of `ultraSupEDist`. -/
theorem ultraSupEDist_comm (d e : UltraContinuousPseudometric X R) :
    ultraSupEDist d e = ultraSupEDist e d := by
  have heq : ultraDiffSet d e = ultraDiffSet e d := by
    ext u
    simp only [ultraDiffSet, mem_ofPred_eq]
    exact exists_congr fun ε ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ and_comm
  simp only [ultraSupEDist, heq]

/-- Strong (ultrametric) triangle inequality for `ultraSupEDist`. -/
theorem ultraSupEDist_triangle_max (d e f : UltraContinuousPseudometric X R) :
    ultraSupEDist d f ≤ max (ultraSupEDist d e) (ultraSupEDist e f) := by
  by_contra! hlt
  have h1 : ultraSupEDist d e < ultraSupEDist d f := (le_max_left _ _).trans_lt hlt
  have h2 : ultraSupEDist e f < ultraSupEDist d f := (le_max_right _ _).trans_lt hlt
  obtain ⟨u₁, ⟨ε₁, hε₁_ins, hε₁_nonneg, rfl, hle₁⟩, hu₁_lt⟩ := sInf_lt_iff.mp h1
  obtain ⟨u₂, ⟨ε₂, hε₂_ins, hε₂_nonneg, rfl, hle₂⟩, hu₂_lt⟩ := sInf_lt_iff.mp h2
  let ε : ℝ := max ε₁ ε₂
  have hε_ins : ε ∈ insert (0 : ℝ) R := by
    dsimp only [ε]
    rcases le_total ε₁ ε₂ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hε_nonneg : 0 ≤ ε := le_max_of_le_left hε₁_nonneg
  have hu_mem : ENNReal.ofReal ε ∈ ultraDiffSet d f := by
    refine ⟨ε, hε_ins, hε_nonneg, rfl, fun x y ↦ ⟨?_, ?_⟩⟩
    · calc
        d x y ≤ max (e x y) ε₁ := (hle₁ x y).1
        _ ≤ max (max (f x y) ε₂) ε₁ := max_le_max_right ε₁ (hle₂ x y).1
        _ ≤ max (f x y) ε := max_le (max_le (le_max_left _ _)
          ((le_max_right ε₁ ε₂).trans (le_max_right _ _)))
          ((le_max_left ε₁ ε₂).trans (le_max_right _ _))
    · calc
        f x y ≤ max (e x y) ε₂ := (hle₂ x y).2
        _ ≤ max (max (d x y) ε₁) ε₂ := max_le_max_right ε₂ (hle₁ x y).2
        _ ≤ max (d x y) ε := max_le (max_le (le_max_left _ _)
          ((le_max_left ε₁ ε₂).trans (le_max_right _ _)))
          ((le_max_right ε₁ ε₂).trans (le_max_right _ _))
  have hu_le : ultraSupEDist d f ≤ ENNReal.ofReal ε := sInf_le hu_mem
  have hu_lt : ENNReal.ofReal ε < ultraSupEDist d f := by
    dsimp only [ε]
    rcases le_total ε₁ ε₂ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact hu_le.not_gt hu_lt

/-- Definiteness of `ultraSupEDist`. -/
theorem eq_of_ultraSupEDist_eq_zero {d e : UltraContinuousPseudometric X R}
    (h : ultraSupEDist d e = 0) : d = e := by
  rw [ext_iff']
  intro x y
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    have hd_pos : 0 < d x y := (e.dist_nonneg x y).trans_lt hgt
    have h0_lt : ultraSupEDist d e < ENNReal.ofReal (d x y) := by
      rw [h]
      exact ENNReal.ofReal_pos.mpr hd_pos
    obtain ⟨u, ⟨ε, _, hε0, rfl, hle⟩, hu_lt⟩ := sInf_lt_iff.mp h0_lt
    have hε_lt : ε < d x y := (ENNReal.ofReal_lt_ofReal_iff hd_pos).mp hu_lt
    exact (hle x y).1.not_gt (max_lt hgt hε_lt)
  · by_contra! hgt
    have he_pos : 0 < e x y := (d.dist_nonneg x y).trans_lt hgt
    have h0_lt : ultraSupEDist d e < ENNReal.ofReal (e x y) := by
      rw [h]
      exact ENNReal.ofReal_pos.mpr he_pos
    obtain ⟨u, ⟨ε, _, hε0, rfl, hle⟩, hu_lt⟩ := sInf_lt_iff.mp h0_lt
    have hε_lt : ε < e x y := (ENNReal.ofReal_lt_ofReal_iff he_pos).mp hu_lt
    exact (hle x y).2.not_gt (max_lt hgt hε_lt)

/-- Extended metric space structure on `UltraContinuousPseudometric X R` induced by
`ultraSupEDist`. -/
noncomputable instance instEMetricSpace : EMetricSpace (UltraContinuousPseudometric X R) where
  edist := ultraSupEDist
  edist_self := ultraSupEDist_self
  edist_comm := ultraSupEDist_comm
  edist_triangle d e f :=
    (ultraSupEDist_triangle_max d e f).trans
      (max_le_add_of_nonneg zero_le zero_le)
  eq_of_edist_eq_zero h := eq_of_ultraSupEDist_eq_zero h

/-- The extended distance on `UltraContinuousPseudometric X R` equals `ultraSupEDist`. -/
@[simp]
lemma edist_eq_ultraSupEDist (d e : UltraContinuousPseudometric X R) :
    edist d e = ultraSupEDist d e :=
  rfl

/-- Witness extraction from `edist d e < ENNReal.ofReal δ`. -/
theorem exists_lt_of_edist_lt {d e : UltraContinuousPseudometric X R} {δ : ℝ}
    (h : edist d e < ENNReal.ofReal δ) :
    ∃ ε ∈ insert (0 : ℝ) R, 0 ≤ ε ∧ ε < δ ∧
      ∀ x y : X, d x y ≤ max (e x y) ε ∧ e x y ≤ max (d x y) ε := by
  have hδ_pos : 0 < δ := by
    by_contra! hle
    rw [ENNReal.ofReal_of_nonpos hle] at h
    exact not_lt_zero h
  obtain ⟨u, ⟨ε, hε_ins, hε0, rfl, hle⟩, hu_lt⟩ := sInf_lt_iff.mp h
  exact ⟨ε, hε_ins, hε0, (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hu_lt, hle⟩

/-- Witness extraction when `R` is a range set. -/
theorem exists_mem_range_lt_of_edist_lt (hR : IsRangeSet R)
    {d e : UltraContinuousPseudometric X R} {δ : ℝ} (h : edist d e < ENNReal.ofReal δ) :
    ∃ ε ∈ R, ε < δ ∧ ∀ x y : X, d x y ≤ max (e x y) ε ∧ e x y ≤ max (d x y) ε := by
  obtain ⟨ε, hε_ins, _, hεδ, hle⟩ := exists_lt_of_edist_lt h
  rcases hε_ins with rfl | hεR
  · exact ⟨0, hR.zero_mem, hεδ, hle⟩
  · exact ⟨ε, hεR, hεδ, hle⟩

/-- Upper bound `edist d e ≤ ENNReal.ofReal ε` from an admissible `ε ∈ R`. -/
theorem edist_le_ofReal_of_mem {d e : UltraContinuousPseudometric X R} {ε : ℝ}
    (hεR : ε ∈ R) (hε0 : 0 ≤ ε)
    (hle : ∀ x y : X, d x y ≤ max (e x y) ε ∧ e x y ≤ max (d x y) ε) :
    edist d e ≤ ENNReal.ofReal ε :=
  sInf_le ⟨ε, Or.inr hεR, hε0, rfl, hle⟩

/-- The Archimedean supremum distance is bounded above by the non-Archimedean supremum distance:
`D_X(d, e) ≤ UD_X^R(d, e)`. -/
theorem edist_toContinuousPseudometric_le (d e : UltraContinuousPseudometric X R) :
    edist d.toContinuousPseudometric e.toContinuousPseudometric ≤ edist d e := by
  refine le_sInf ?_
  rintro u ⟨ε, _, hε0, rfl, hle⟩
  refine (ContinuousPseudometric.edist_le_ofReal_iff hε0).mpr fun x y ↦ ?_
  have h1 : d x y ≤ e x y + ε :=
    (hle x y).1.trans (max_le_add_of_nonneg (e.dist_nonneg x y) hε0)
  have h2 : e x y ≤ d x y + ε :=
    (hle x y).2.trans (max_le_add_of_nonneg (d.dist_nonneg x y) hε0)
  change |d x y - e x y| ≤ ε
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Truncation `min (d x y) c` (`c ∈ R`, `0 ≤ c`) of an `R`-valued continuous pseudo-ultrametric.
-/
def trunc (d : UltraContinuousPseudometric X R) {c : ℝ} (hcR : c ∈ R) (hc0 : 0 ≤ c) :
    UltraContinuousPseudometric X R where
  dist x y := min (d x y) c
  dist_self x := by simp [hc0]
  dist_comm x y := by rw [d.dist_comm x y]
  dist_triangle_max x y z := by
    rcases le_total (d x y) c with h1 | h1 <;> rcases le_total (d y z) c with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      exact (min_le_left _ _).trans (d.dist_triangle_max x y z)
    · rw [min_eq_left h1, min_eq_right h2]
      exact (min_le_right _ _).trans (le_max_right _ _)
    · rw [min_eq_right h1, min_eq_left h2]
      exact (min_le_right _ _).trans (le_max_left _ _)
    · rw [min_eq_right h1, min_eq_right h2]
      exact (min_le_right _ _).trans (le_max_left _ _)
  continuous_dist := d.continuous_dist.min continuous_const
  mem_range x y := by
    rcases le_total (d x y) c with h | h
    · rw [min_eq_left h]
      exact d.mem_range x y
    · rw [min_eq_right h]
      exact hcR

/-- Pointwise evaluation of `UltraContinuousPseudometric.trunc`. -/
@[simp]
lemma trunc_apply (d : UltraContinuousPseudometric X R) {c : ℝ} (hcR : c ∈ R) (hc0 : 0 ≤ c)
    (x y : X) :
    d.trunc hcR hc0 x y = min (d x y) c :=
  rfl

/-- Pointwise maximum `max (d x y) (e x y)` of two `R`-valued continuous pseudo-ultrametrics. -/
def supDist (d e : UltraContinuousPseudometric X R) : UltraContinuousPseudometric X R where
  dist x y := max (d x y) (e x y)
  dist_self x := by simp
  dist_comm x y := by rw [d.dist_comm x y, e.dist_comm x y]
  dist_triangle_max x y z := by
    refine max_le ?_ ?_
    · exact (d.dist_triangle_max x y z).trans
        (max_le_max (le_max_left _ _) (le_max_left _ _))
    · exact (e.dist_triangle_max x y z).trans
        (max_le_max (le_max_right _ _) (le_max_right _ _))
  continuous_dist := d.continuous_dist.max e.continuous_dist
  mem_range x y := by
    rcases le_total (d x y) (e x y) with h | h
    · rw [max_eq_right h]
      exact e.mem_range x y
    · rw [max_eq_left h]
      exact d.mem_range x y

/-- Pointwise evaluation of `UltraContinuousPseudometric.supDist`. -/
@[simp]
lemma supDist_apply (d e : UltraContinuousPseudometric X R) (x y : X) :
    d.supDist e x y = max (d x y) (e x y) :=
  rfl

/-- Predicate asserting that `d : UltraContinuousPseudometric X R` generates the topology of `X`.
-/
def GeneratesTopology (d : UltraContinuousPseudometric X R) : Prop :=
  d.toContinuousPseudometric.GeneratesTopology

/-- Definitional unfolding of `UltraContinuousPseudometric.GeneratesTopology`. -/
lemma generatesTopology_def (d : UltraContinuousPseudometric X R) :
    d.GeneratesTopology = d.toContinuousPseudometric.GeneratesTopology :=
  rfl

/-- Completeness of `(X, d)` induced by `d : UltraContinuousPseudometric X R`. -/
def IsComplete (d : UltraContinuousPseudometric X R) : Prop :=
  d.toContinuousPseudometric.IsComplete

/-- Definitional unfolding of `UltraContinuousPseudometric.IsComplete`. -/
lemma isComplete_def (d : UltraContinuousPseudometric X R) :
    d.IsComplete = d.toContinuousPseudometric.IsComplete :=
  rfl

end UltraContinuousPseudometric

end UltraContinuousPseudometricDefs

section CompletenessAndSubsets

/-- For any topological space `X` and any `R : Set ℝ`, `(UltraContinuousPseudometric X R,
ultraSupEDist)` is a complete extended metric space. -/
instance instCompleteSpaceUltraContinuousPseudometric (X : Type*) [TopologicalSpace X]
    (R : Set ℝ) :
    CompleteSpace (UltraContinuousPseudometric X R) := by
  have _ : CompleteSpace (ContinuousPseudometric X) := completeSpace_continuousPseudometric X
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_arch : CauchySeq (fun n ↦ (u n).toContinuousPseudometric) := by
    rw [EMetric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦
      (UltraContinuousPseudometric.edist_toContinuousPseudometric_le (u m) (u n)).trans_lt
        (hN m hm n hn)⟩
  obtain ⟨d₀, hd₀⟩ := cauchySeq_tendsto_of_complete hu_arch
  have hpt : ∀ x y : X, Tendsto (fun n ↦ u n x y) atTop (𝓝 (d₀ x y)) := by
    intro x y
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [EMetric.tendsto_nhds] at hd₀
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hd₀ (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact ContinuousPseudometric.abs_sub_lt_of_edist_lt (hN n hn) x y
  have hd₀_max : ∀ x y z : X, d₀ x z ≤ max (d₀ x y) (d₀ y z) := fun x y z ↦
    le_of_tendsto_of_tendsto' (hpt x z) ((hpt x y).max (hpt y z)) fun n ↦
      (u n).dist_triangle_max x y z
  have hd₀_range : ∀ x y : X, d₀ x y ∈ R := by
    intro x y
    rcases eq_or_lt_of_le (d₀.dist_nonneg x y) with h0 | hpos
    · rw [← h0, ← (u 0).dist_self x]
      exact (u 0).mem_range x x
    · set L : ℝ := d₀ x y
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hpt x y) (L / 2) (half_pos hpos)
      obtain ⟨N₂, hN₂⟩ := EMetric.cauchySeq_iff.mp hu (ENNReal.ofReal (L / 2))
        (ENNReal.ofReal_pos.mpr (half_pos hpos))
      let N : ℕ := max N₁ N₂
      have hconst : ∀ n ≥ N, u n x y = u N x y := by
        intro n hn
        have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
        have hN1 : N₁ ≤ N := le_max_left N₁ N₂
        have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
        have hN2 : N₂ ≤ N := le_max_right N₁ N₂
        have hgt_n : L / 2 < u n x y := by
          have habs := hN₁ n hn1
          rw [Real.dist_eq] at habs
          linarith [(abs_lt.mp habs).1]
        have hgt_N : L / 2 < u N x y := by
          have habs := hN₁ N hN1
          rw [Real.dist_eq] at habs
          linarith [(abs_lt.mp habs).1]
        obtain ⟨ε, _, _, hε_lt, hle⟩ :=
          UltraContinuousPseudometric.exists_lt_of_edist_lt (hN₂ n hn2 N hN2)
        have h1 : u n x y ≤ u N x y := by
          simpa [max_eq_left (hε_lt.trans hgt_N).le] using (hle x y).1
        have h2 : u N x y ≤ u n x y := by
          simpa [max_eq_left (hε_lt.trans hgt_n).le] using (hle x y).2
        exact le_antisymm h1 h2
      have hlim_const : Tendsto (fun n ↦ u n x y) atTop (𝓝 (u N x y)) :=
        tendsto_atTop_of_eventually_const hconst
      dsimp only [L]
      rw [tendsto_nhds_unique (hpt x y) hlim_const]
      exact (u N).mem_range x y
  let d : UltraContinuousPseudometric X R :=
    { dist := d₀.dist
      dist_self := d₀.dist_self
      dist_comm := d₀.dist_comm
      dist_triangle_max := hd₀_max
      continuous_dist := d₀.continuous_dist
      mem_range := hd₀_range }
  refine ⟨d, ?_⟩
  rw [EMetric.tendsto_nhds]
  intro η_e hη_e
  obtain ⟨η_nn, hη_pos, hη_lt⟩ := (ENNReal.lt_iff_exists_add_pos_lt (a := 0) (b := η_e)).mp hη_e
  rw [zero_add] at hη_lt
  let η : ℝ := η_nn
  by_cases h_small : ∃ ε₀ ∈ insert (0 : ℝ) R, 0 < ε₀ ∧ ε₀ < η
  · obtain ⟨ε₀, hε₀_ins, hε₀_pos, hε₀_lt⟩ := h_small
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu (ENNReal.ofReal ε₀)
      (ENNReal.ofReal_pos.mpr hε₀_pos)
    refine (eventually_ge_atTop N).mono fun n hn ↦ ?_
    have hbound : edist (u n) d ≤ ENNReal.ofReal ε₀ := by
      refine sInf_le ⟨ε₀, hε₀_ins, hε₀_pos.le, rfl, fun x y ↦ ?_⟩
      rcases eq_or_lt_of_le (d₀.dist_nonneg x y) with h0 | hpos
      · refine ⟨?_, ?_⟩
        · change u n x y ≤ max (d₀ x y) ε₀
          rw [← h0, max_eq_right hε₀_pos.le]
          obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hpt x y) ε₀ hε₀_pos
          let m : ℕ := max N M
          have hm_lt : u m x y < ε₀ := by
            have habs := hM m (le_max_right N M)
            rw [Real.dist_eq, ← h0, sub_zero, abs_of_nonneg ((u m).dist_nonneg x y)] at habs
            exact habs
          obtain ⟨ε', _, _, hε'_lt, hle'⟩ :=
            UltraContinuousPseudometric.exists_lt_of_edist_lt (hN n hn m (le_max_left N M))
          exact (hle' x y).1.trans (max_le hm_lt.le hε'_lt.le)
        · change d₀ x y ≤ max (u n x y) ε₀
          rw [← h0]
          exact le_max_of_le_right hε₀_pos.le
      · set L : ℝ := d₀ x y
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hpt x y) (L / 2) (half_pos hpos)
        obtain ⟨N₂, hN₂⟩ := EMetric.cauchySeq_iff.mp hu (ENNReal.ofReal (L / 2))
          (ENNReal.ofReal_pos.mpr (half_pos hpos))
        let m : ℕ := max N (max M N₂)
        have hdm : u m x y = d₀ x y := by
          have hm_ge : max M N₂ ≤ m := le_max_right N _
          have hconst : ∀ k ≥ max M N₂, u k x y = u (max M N₂) x y := by
            intro k hk
            have hgtk : L / 2 < u k x y := by
              have habs := hM k ((le_max_left M N₂).trans hk)
              rw [Real.dist_eq] at habs
              linarith [(abs_lt.mp habs).1]
            have hgt0 : L / 2 < u (max M N₂) x y := by
              have habs := hM (max M N₂) (le_max_left M N₂)
              rw [Real.dist_eq] at habs
              linarith [(abs_lt.mp habs).1]
            obtain ⟨ε', _, _, hε'_lt, hle'⟩ := UltraContinuousPseudometric.exists_lt_of_edist_lt
              (hN₂ k ((le_max_right M N₂).trans hk) (max M N₂) (le_max_right M N₂))
            exact le_antisymm
              (by simpa [max_eq_left (hε'_lt.trans hgt0).le] using (hle' x y).1)
              (by simpa [max_eq_left (hε'_lt.trans hgtk).le] using (hle' x y).2)
          have heq0 := tendsto_nhds_unique (hpt x y) (tendsto_atTop_of_eventually_const hconst)
          exact (hconst m hm_ge).trans heq0.symm
        obtain ⟨ε', _, _, hε'_lt, hle'⟩ :=
          UltraContinuousPseudometric.exists_lt_of_edist_lt (hN n hn m (le_max_left N _))
        refine ⟨?_, ?_⟩
        · change u n x y ≤ max (d₀ x y) ε₀
          rw [← hdm]
          exact (hle' x y).1.trans (max_le_max_left _ hε'_lt.le)
        · change d₀ x y ≤ max (u n x y) ε₀
          rw [← hdm]
          exact (hle' x y).2.trans (max_le_max_left _ hε'_lt.le)
    have hlt_η : ENNReal.ofReal ε₀ < η_e := by
      have hcast : (η_nn : ℝ≥0∞) = ENNReal.ofReal η := (ENNReal.ofReal_coe_nnreal).symm
      exact ((ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr hε₀_lt).trans (hcast ▸ hη_lt)
    exact hbound.trans_lt hlt_η
  · push Not at h_small
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
    have hconst : ∀ m ≥ N, u m = u N := by
      intro m hm
      obtain ⟨ε', hε'_ins, hε'0, hε'_lt, hle'⟩ :=
        UltraContinuousPseudometric.exists_lt_of_edist_lt (hN m hm N le_rfl)
      have hε'_eq : ε' = 0 :=
        le_antisymm (le_of_not_gt fun hpos ↦ (h_small ε' hε'_ins hpos).not_gt hε'_lt) hε'0
      rw [UltraContinuousPseudometric.ext_iff']
      intro x y
      have h1 : u m x y ≤ u N x y := by
        simpa [hε'_eq, max_eq_left ((u N).dist_nonneg x y)] using (hle' x y).1
      have h2 : u N x y ≤ u m x y := by
        simpa [hε'_eq, max_eq_left ((u m).dist_nonneg x y)] using (hle' x y).2
      exact le_antisymm h1 h2
    have hd_eq : d = u N := by
      rw [UltraContinuousPseudometric.ext_iff']
      intro x y
      exact tendsto_nhds_unique (hpt x y)
        (tendsto_atTop_of_eventually_const fun m hm ↦ by rw [hconst m hm])
    refine (eventually_ge_atTop N).mono fun n hn ↦ ?_
    rw [hconst n hn, hd_eq, edist_self]
    exact hη_e

/-- Named completeness theorem for `(UltraContinuousPseudometric X R, ultraSupEDist)`. -/
theorem completeSpace_ultraContinuousPseudometric (X : Type*) [TopologicalSpace X] (R : Set ℝ) :
    CompleteSpace (UltraContinuousPseudometric X R) :=
  inferInstance

/-- For any topological space `X` and any `R : Set ℝ`, `(UltraContinuousPseudometric X R,
ultraSupEDist)` is a Baire space. -/
theorem baireSpace_ultraContinuousPseudometric (X : Type*) [TopologicalSpace X] (R : Set ℝ) :
    BaireSpace (UltraContinuousPseudometric X R) :=
  BaireSpace.of_completelyPseudoMetrizable

section Subsets

variable (X : Type*) [TopologicalSpace X] (R : Set ℝ)

/-- The set `UMet(X; R) ⊆ UCPM(X, R)` of `R`-valued ultrametrics generating the topology of `X`.
-/
def ultraCompatibleMetricSet : Set (UltraContinuousPseudometric X R) :=
  {d | d.GeneratesTopology}

/-- Definitional unfolding of `ultraCompatibleMetricSet`. -/
lemma ultraCompatibleMetricSet_def :
    ultraCompatibleMetricSet X R = {d : UltraContinuousPseudometric X R | d.GeneratesTopology} :=
  rfl

/-- Membership characterization for `ultraCompatibleMetricSet`. -/
@[simp, grind =]
lemma mem_ultraCompatibleMetricSet_iff {d : UltraContinuousPseudometric X R} :
    d ∈ ultraCompatibleMetricSet X R ↔ d.GeneratesTopology :=
  Iff.rfl

/-- The set `UComp(X; R) ⊆ UCPM(X, R)` of complete `R`-valued compatible ultrametrics on `X`. -/
def ultraCompleteMetricSet : Set (UltraContinuousPseudometric X R) :=
  {d | d.GeneratesTopology ∧ d.IsComplete}

/-- Definitional unfolding of `ultraCompleteMetricSet`. -/
lemma ultraCompleteMetricSet_def :
    ultraCompleteMetricSet X R =
      {d : UltraContinuousPseudometric X R | d.GeneratesTopology ∧ d.IsComplete} :=
  rfl

/-- Membership characterization for `ultraCompleteMetricSet`. -/
@[simp, grind =]
lemma mem_ultraCompleteMetricSet_iff {d : UltraContinuousPseudometric X R} :
    d ∈ ultraCompleteMetricSet X R ↔ d.GeneratesTopology ∧ d.IsComplete :=
  Iff.rfl

/-- Every complete `R`-valued compatible ultrametric is an `R`-valued compatible ultrametric:
`UComp(X; R) ⊆ UMet(X; R)`. -/
lemma ultraCompleteMetricSet_subset_ultraCompatibleMetricSet :
    ultraCompleteMetricSet X R ⊆ ultraCompatibleMetricSet X R :=
  fun _ hd ↦ hd.1

/-- A topological space `X` is *`R`-valued ultrametrizable* if `UMet(X; R) ≠ ∅`. -/
def IsRUltrametrizable : Prop :=
  (ultraCompatibleMetricSet X R).Nonempty

/-- Definitional unfolding of `IsRUltrametrizable`. -/
lemma isRUltrametrizable_def :
    IsRUltrametrizable X R = (ultraCompatibleMetricSet X R).Nonempty :=
  rfl

/-- Membership characterization for `IsRUltrametrizable`. -/
@[simp, grind =]
lemma isRUltrametrizable_iff :
    IsRUltrametrizable X R ↔ (ultraCompatibleMetricSet X R).Nonempty :=
  Iff.rfl

/-- Every `R`-valued ultrametrizable space is metrizable. -/
theorem metrizableSpace_of_isRUltrametrizable (hX : IsRUltrametrizable X R) :
    MetrizableSpace X := by
  obtain ⟨d, hd⟩ := hX
  let m : PaperLib.TopologicalSpace.CompatibleMetric X :=
    { dist := d.dist
      dist_self := d.dist_self
      eq_of_dist_eq_zero := hd.1
      dist_comm := d.dist_comm
      dist_triangle := d.dist_triangle
      isOpen_iff := hd.2 }
  exact (PaperLib.TopologicalSpace.CompatibleMetric.nonempty_iff_metrizableSpace (X := X)).mp ⟨m⟩

/-- Every `R`-valued ultrametrizable space is ultraparacompact. -/
theorem ultraparacompactSpace_of_isRUltrametrizable {Y : Type u} [TopologicalSpace Y]
    {S : Set ℝ} (hY : IsRUltrametrizable Y S) :
    UltraparacompactSpace Y := by
  obtain ⟨d, hd⟩ := hY
  let m : MetricSpace Y :=
    MetricSpace.ofDistTopology d.dist d.dist_self d.dist_comm d.dist_triangle hd.2 hd.1
  have hultra : @IsUltrametricDist Y m.toDist := ⟨d.dist_triangle_max⟩
  exact @ultraparacompactSpace_of_isUltrametricDist Y m.toPseudoMetricSpace hultra

variable {X R}

/-- The set `UL(C; R) = UCPM(X, R) ∩ L(C)` of `R`-valued continuous pseudo-ultrametrics for which
`C` admits a positive Lebesgue number. -/
def ultraLebesgueNumberSet {I : Type*} (C : I → Set X) (R : Set ℝ) :
    Set (UltraContinuousPseudometric X R) :=
  {d | d.toContinuousPseudometric ∈ lebesgueNumberSet C}

/-- Definitional unfolding of `ultraLebesgueNumberSet`. -/
lemma ultraLebesgueNumberSet_def {I : Type*} (C : I → Set X) (R : Set ℝ) :
    ultraLebesgueNumberSet C R =
      {d : UltraContinuousPseudometric X R | d.toContinuousPseudometric ∈ lebesgueNumberSet C} :=
  rfl

/-- Membership characterization for `ultraLebesgueNumberSet`. -/
@[simp, grind =]
lemma mem_ultraLebesgueNumberSet_iff {I : Type*} {C : I → Set X}
    {d : UltraContinuousPseudometric X R} :
    d ∈ ultraLebesgueNumberSet C R ↔ ∃ r : ℝ, IsLebesgueNumber C d.toContinuousPseudometric r :=
  Iff.rfl

/-- The set `UI(w; R)` of `d ∈ UCPM(X, R)` such that `1_X : (X, d) → (X, w)` is uniformly
continuous. -/
def ultraUniformIdSet (w : ContinuousPseudometric X) (R : Set ℝ) :
    Set (UltraContinuousPseudometric X R) :=
  {d | d.toContinuousPseudometric ∈ uniformIdSet w}

/-- Definitional unfolding of `ultraUniformIdSet`. -/
lemma ultraUniformIdSet_def (w : ContinuousPseudometric X) (R : Set ℝ) :
    ultraUniformIdSet w R =
      {d : UltraContinuousPseudometric X R | d.toContinuousPseudometric ∈ uniformIdSet w} :=
  rfl

/-- Membership characterization for `ultraUniformIdSet`. -/
@[simp, grind =]
lemma mem_ultraUniformIdSet_iff {w : ContinuousPseudometric X}
    {d : UltraContinuousPseudometric X R} :
    d ∈ ultraUniformIdSet w R ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, d x y < δ → w x y < ε :=
  Iff.rfl

/-- If `w ∈ Met(X)` is a compatible metric on `X`, then `UI(w; R) ⊆ UMet(X; R)`. -/
theorem ultraUniformIdSet_subset_ultraCompatibleMetricSet {w : ContinuousPseudometric X}
    (hw : w ∈ compatibleMetricSet X) :
    ultraUniformIdSet w R ⊆ ultraCompatibleMetricSet X R :=
  fun _ hd ↦ uniformIdSet_subset_compatibleMetricSet hw hd

end Subsets

end CompletenessAndSubsets

end Papers.arxiv_2402_04565

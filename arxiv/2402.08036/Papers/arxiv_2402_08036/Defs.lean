module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Tsianna
   Dominguez, Mrinal Kanti Roychowdhury, "Conditional quantization for uniform distributions on
   line segments and regular polygons", arXiv:2402.08036, https://arxiv.org/abs/2402.08036.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Conditional Quantization: Core Definitions and Distortion Calculus

Foundational definitions and general distortion identities for conditional quantization of Borel
probability measures in metric spaces, specialized to `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2402_08036.minSqDist`: minimum squared distance from a point to a finite
  codebook `γ : Finset X`.
- `Papers.arxiv_2402_08036.setDistortion`, `Papers.arxiv_2402_08036.distortion`: localized
  distortion error $V(\mu; \{\gamma, A\}) = \int_A \min_{a \in \gamma} d(x, a)^2\,d\mu(x)$ and
  global distortion error.
- `Papers.arxiv_2402_08036.condQuantError`: the $n$th conditional quantization error
  $V_n(P, \beta) = \inf \{ \int \min_{a \in \alpha \cup \beta} d(x, a)^2\,dP(x) :
  \mathrm{card}(\alpha) \le n - \mathrm{card}(\beta) \}$.
- `Papers.arxiv_2402_08036.voronoiRegion`, `Papers.arxiv_2402_08036.IsCondOptimalSet`:
  Voronoi region $M(a \mid \gamma)$ and conditional optimal sets of $n$-points.
- `Papers.arxiv_2402_08036.HasCondQuantDim`, `Papers.arxiv_2402_08036.condQuantDim`,
  `Papers.arxiv_2402_08036.HasCondQuantCoeff`, `Papers.arxiv_2402_08036.condQuantCoeff`:
  conditional quantization dimension $D(P)$ and $\kappa$-dimensional conditional quantization
  coefficient.
- `Papers.arxiv_2402_08036.embedReal`, `Papers.arxiv_2402_08036.uniformIcc`: canonical
  embedding $\mathbb{R} \hookrightarrow \mathbb{R}^2$ and uniform probability measure on $[a, b]$.

## Source correspondence

Corresponds to `main.tex` (Sections 1 and 2):
- Definition `\label{defi0}` (`\eqref{eq0}`): `condQuantError`.
- Voronoi region and unlabelled Definition 1.2: `voronoiRegion`, `IsCondOptimalSet`.
- Conditional quantization dimension and $\kappa$-dimensional coefficient:
  `condQuantLim`, `condQuantDimSeq`, `HasCondQuantDim`, `condQuantDim`,
  `condQuantCoeffSeq`, `HasCondQuantCoeff`, `condQuantCoeff`.
- Squared Euclidean distance $\rho$ on $\mathbb{R} \times \mathbb{R}^2$ and
  $\mathbb{R} \times \mathbb{R}$: `embedReal`, `sq_dist_embedReal`, `sq_dist_embedReal_vec`.
- Notation `\label{eqMe1}`: `setDistortion`, `distortion`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_08036

section MinSqDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Minimum squared distance $\min_{a \in \gamma} d(x, a)^2$ from `x` to a finite set `γ`
(defaulting to `0` when `γ` is empty). -/
noncomputable def minSqDist (γ : Finset X) (x : X) : ℝ :=
  if h : γ.Nonempty then γ.inf' h (fun a ↦ dist x a ^ 2) else 0

/-- Definitional unfolding of `minSqDist`. -/
theorem minSqDist_def (γ : Finset X) (x : X) :
    minSqDist γ x = if h : γ.Nonempty then γ.inf' h (fun a ↦ dist x a ^ 2) else 0 := rfl

@[simp, grind =]
theorem minSqDist_of_nonempty {γ : Finset X} (hγ : γ.Nonempty) (x : X) :
    minSqDist γ x = γ.inf' hγ (fun a ↦ dist x a ^ 2) := by
  simp [minSqDist_def, hγ]

@[simp, grind =]
theorem minSqDist_empty (x : X) : minSqDist (∅ : Finset X) x = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h Finset.not_nonempty_empty

/-- `minSqDist` is everywhere nonnegative. -/
theorem minSqDist_nonneg (γ : Finset X) (x : X) : 0 ≤ minSqDist γ x := by
  by_cases hγ : γ.Nonempty
  · rw [minSqDist_of_nonempty hγ]
    exact Finset.le_inf' hγ _ fun _ _ ↦ sq_nonneg _
  · simp [minSqDist_def, hγ]

/-- Every element `a ∈ γ` upper-bounds `minSqDist γ x` by `dist x a ^ 2`. -/
theorem minSqDist_le {γ : Finset X} {a : X} (ha : a ∈ γ) (x : X) :
    minSqDist γ x ≤ dist x a ^ 2 := by
  have hγ : γ.Nonempty := ⟨a, ha⟩
  rw [minSqDist_of_nonempty hγ]
  exact Finset.inf'_le (fun b ↦ dist x b ^ 2) ha

/-- Characterization of lower bounds on `minSqDist γ x` for nonempty `γ`. -/
theorem le_minSqDist_iff {γ : Finset X} (hγ : γ.Nonempty) {x : X} {r : ℝ} :
    r ≤ minSqDist γ x ↔ ∀ a ∈ γ, r ≤ dist x a ^ 2 := by
  rw [minSqDist_of_nonempty hγ, Finset.le_inf'_iff]

/-- Characterization of strict upper bounds on `minSqDist γ x` for nonempty `γ`. -/
theorem minSqDist_lt_iff {γ : Finset X} (hγ : γ.Nonempty) {x : X} {r : ℝ} :
    minSqDist γ x < r ↔ ∃ a ∈ γ, dist x a ^ 2 < r := by
  rw [minSqDist_of_nonempty hγ, Finset.inf'_lt_iff]

/-- Every nonempty finite set `γ` attains its minimum squared distance at some `a ∈ γ`. -/
theorem exists_eq_minSqDist {γ : Finset X} (hγ : γ.Nonempty) (x : X) :
    ∃ a ∈ γ, minSqDist γ x = dist x a ^ 2 := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hγ (fun b ↦ dist x b ^ 2)
  exact ⟨a, ha, (minSqDist_of_nonempty hγ x).trans hmin⟩

/-- Adding points to a nonempty codebook can only decrease `minSqDist`. -/
theorem minSqDist_mono {γ₁ γ₂ : Finset X} (h₁ : γ₁.Nonempty) (hsub : γ₁ ⊆ γ₂) (x : X) :
    minSqDist γ₂ x ≤ minSqDist γ₁ x := by
  obtain ⟨a, ha, heq⟩ := exists_eq_minSqDist h₁ x
  rw [heq]
  exact minSqDist_le (hsub ha) x

/-- `minSqDist γ` is continuous on `X`. -/
theorem continuous_minSqDist (γ : Finset X) : Continuous (minSqDist γ) := by
  by_cases hγ : γ.Nonempty
  · induction hγ using Finset.Nonempty.cons_induction with
    | singleton a =>
      have h1 : minSqDist {a} = fun x : X ↦ dist x a ^ 2 := by
        ext x; simp
      rw [h1]
      exact (continuous_id.dist continuous_const).pow 2
    | cons a s ha hs ih =>
      have h1 : minSqDist (Finset.cons a s ha) =
          fun x : X ↦ min (dist x a ^ 2) (minSqDist s x) := by
        ext x
        rw [minSqDist_of_nonempty (Finset.cons_nonempty ha), Finset.inf'_cons,
          minSqDist_of_nonempty hs]
      rw [h1]
      exact ((continuous_id.dist continuous_const).pow 2).min ih
  · have hfn : minSqDist γ = fun _ ↦ (0 : ℝ) := funext fun x ↦ by simp [minSqDist_def, hγ]
    rw [hfn]
    exact continuous_const

/-- `minSqDist γ` is Borel-measurable on `X`. -/
theorem measurable_minSqDist [MeasurableSpace X] [OpensMeasurableSpace X] (γ : Finset X) :
    Measurable (minSqDist γ) :=
  (continuous_minSqDist γ).measurable

/-- `minSqDist` on the union of two nonempty finite sets is the minimum of the two `minSqDist`s. -/
theorem minSqDist_union_eq_min [DecidableEq X] {γ₁ γ₂ : Finset X}
    (h₁ : γ₁.Nonempty) (h₂ : γ₂.Nonempty) (x : X) :
    minSqDist (γ₁ ∪ γ₂) x = min (minSqDist γ₁ x) (minSqDist γ₂ x) := by
  have h12 : (γ₁ ∪ γ₂).Nonempty := h₁.mono Finset.subset_union_left
  apply le_antisymm
  · exact le_min (minSqDist_mono h₁ Finset.subset_union_left x)
      (minSqDist_mono h₂ Finset.subset_union_right x)
  · rw [le_minSqDist_iff h12]
    intro a ha
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · exact (min_le_left _ _).trans (minSqDist_le ha1 x)
    · exact (min_le_right _ _).trans (minSqDist_le ha2 x)

/-- Isometric maps preserve `minSqDist` under image of the codebook. -/
theorem minSqDist_image_isometry {Y : Type*} [PseudoMetricSpace Y] [DecidableEq Y]
    {f : X → Y} (hf : Isometry f) (γ : Finset X) (x : X) :
    minSqDist (γ.image f) (f x) = minSqDist γ x := by
  by_cases hγ : γ.Nonempty
  · have hγf : (γ.image f).Nonempty := hγ.image f
    apply le_antisymm
    · obtain ⟨a, ha, heq⟩ := exists_eq_minSqDist hγ x
      rw [heq, ← hf.dist_eq x a]
      exact minSqDist_le (Finset.mem_image_of_mem f ha) (f x)
    · obtain ⟨b, hb, heq⟩ := exists_eq_minSqDist hγf (f x)
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      rw [heq, hf.dist_eq x a]
      exact minSqDist_le ha x
  · rw [Finset.not_nonempty_iff_eq_empty] at hγ
    subst hγ
    simp

end MinSqDist

section Voronoi

variable {X : Type*} [PseudoMetricSpace X]

/-- Voronoi region $M(a \mid \gamma) = \{x \in X : d(x, a) = \min_{b \in \gamma} d(x, b)\}$
generated by `a ∈ γ`. -/
def voronoiRegion (γ : Finset X) (a : X) : Set X :=
  { x : X | a ∈ γ ∧ ∀ b ∈ γ, dist x a ≤ dist x b }

/-- Definitional unfolding of `voronoiRegion`. -/
theorem voronoiRegion_def (γ : Finset X) (a : X) :
    voronoiRegion γ a = { x : X | a ∈ γ ∧ ∀ b ∈ γ, dist x a ≤ dist x b } := rfl

@[simp, grind =]
theorem mem_voronoiRegion_iff (γ : Finset X) (a : X) (x : X) :
    x ∈ voronoiRegion γ a ↔ a ∈ γ ∧ ∀ b ∈ γ, dist x a ≤ dist x b := Iff.rfl

/-- For `a ∈ γ`, membership in `voronoiRegion γ a` is equivalent to
`dist x a ^ 2 = minSqDist γ x`. -/
theorem mem_voronoiRegion_iff_sq {γ : Finset X} {a : X} (ha : a ∈ γ) (x : X) :
    x ∈ voronoiRegion γ a ↔ dist x a ^ 2 = minSqDist γ x := by
  have hγ : γ.Nonempty := ⟨a, ha⟩
  rw [mem_voronoiRegion_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun heq ↦ ⟨ha, fun b hb ↦ ?_⟩⟩
  · apply le_antisymm _ (minSqDist_le ha x)
    rw [le_minSqDist_iff hγ]
    intro b hb
    exact sq_le_sq.mpr
      (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hmin b hb)
  · have hsq : dist x a ^ 2 ≤ dist x b ^ 2 := heq ▸ minSqDist_le hb x
    have habs : |dist x a| ≤ |dist x b| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at habs

/-- Every Voronoi region `voronoiRegion γ a` is closed. -/
theorem isClosed_voronoiRegion (γ : Finset X) (a : X) :
    IsClosed (voronoiRegion γ a) := by
  by_cases ha : a ∈ γ
  · have heq : voronoiRegion γ a = { x : X | dist x a ^ 2 = minSqDist γ x } := by
      ext x; exact mem_voronoiRegion_iff_sq ha x
    rw [heq]
    exact isClosed_eq ((continuous_id.dist continuous_const).pow 2) (continuous_minSqDist γ)
  · have heq : voronoiRegion γ a = ∅ := by ext x; simp [ha]
    rw [heq]
    exact isClosed_empty

/-- Every Voronoi region `voronoiRegion γ a` is Borel-measurable. -/
theorem measurableSet_voronoiRegion [MeasurableSpace X] [OpensMeasurableSpace X]
    (γ : Finset X) (a : X) :
    MeasurableSet (voronoiRegion γ a) :=
  (isClosed_voronoiRegion γ a).measurableSet

end Voronoi

section DistortionAndError

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- Localized distortion error
$V(\mu; \{\gamma, A\}) = \int_A \min_{a \in \gamma} d(x, a)^2\,d\mu(x)$
for a measure `μ`, finite codebook `γ`, and subset `A`. -/
noncomputable def setDistortion (μ : Measure X) (γ : Finset X) (A : Set X) : ℝ :=
  ∫ x in A, minSqDist γ x ∂μ

/-- Definitional unfolding of `setDistortion`. -/
theorem setDistortion_def (μ : Measure X) (γ : Finset X) (A : Set X) :
    setDistortion μ γ A = ∫ x in A, minSqDist γ x ∂μ := rfl

/-- `setDistortion` is nonnegative. -/
theorem setDistortion_nonneg (μ : Measure X) (γ : Finset X) (A : Set X) :
    0 ≤ setDistortion μ γ A :=
  integral_nonneg fun x ↦ minSqDist_nonneg γ x

/-- Enlarging a nonempty codebook can only decrease `setDistortion`. -/
theorem setDistortion_mono {μ : Measure X} {γ₁ γ₂ : Finset X} {A : Set X}
    (h₁ : γ₁.Nonempty) (hsub : γ₁ ⊆ γ₂)
    (hint₁ : IntegrableOn (minSqDist γ₁) A μ) (hint₂ : IntegrableOn (minSqDist γ₂) A μ) :
    setDistortion μ γ₂ A ≤ setDistortion μ γ₁ A :=
  setIntegral_mono hint₂ hint₁ fun x ↦ minSqDist_mono h₁ hsub x

/-- `setDistortion` is additive over null-measurable sets with `μ`-null intersection. -/
theorem setDistortion_union_of_ae_disjoint {μ : Measure X} (γ : Finset X) {A B : Set X}
    (hdisj : AEDisjoint μ A B) (hB : NullMeasurableSet B μ)
    (hintA : IntegrableOn (minSqDist γ) A μ) (hintB : IntegrableOn (minSqDist γ) B μ) :
    setDistortion μ γ (A ∪ B) = setDistortion μ γ A + setDistortion μ γ B :=
  setIntegral_union₀ hdisj hB hintA hintB

/-- `setDistortion` is additive over a finite family of measurable sets with pairwise disjoint
supports. -/
theorem setDistortion_biUnion_finset {ι : Type*} {μ : Measure X} (γ : Finset X)
    (I : Finset ι) (s : ι → Set X) (hs_meas : ∀ i ∈ I, MeasurableSet (s i))
    (hs_disj : (I : Set ι).Pairwise fun i j ↦ Disjoint (s i) (s j))
    (hs_int : ∀ i ∈ I, IntegrableOn (minSqDist γ) (s i) μ) :
    setDistortion μ γ (⋃ i ∈ I, s i) = ∑ i ∈ I, setDistortion μ γ (s i) :=
  integral_biUnion_finset I hs_meas hs_disj hs_int

/-- Global distortion error $\int \min_{a \in \gamma} d(x, a)^2\,d\mu(x)$. -/
noncomputable def distortion (μ : Measure X) (γ : Finset X) : ℝ :=
  ∫ x, minSqDist γ x ∂μ

/-- Definitional unfolding of `distortion`. -/
theorem distortion_def (μ : Measure X) (γ : Finset X) :
    distortion μ γ = ∫ x, minSqDist γ x ∂μ := rfl

/-- `distortion` equals `setDistortion` over `Set.univ`. -/
theorem distortion_eq_setDistortion_univ (μ : Measure X) (γ : Finset X) :
    distortion μ γ = setDistortion μ γ Set.univ := by
  rw [distortion_def, setDistortion_def, setIntegral_univ]

/-- If `A` has full measure under `μ`, then `distortion μ γ = setDistortion μ γ A`. -/
theorem distortion_eq_setDistortion_of_ae_mem {μ : Measure X} {A : Set X}
    (hA : ∀ᵐ x ∂μ, x ∈ A) (γ : Finset X) :
    distortion μ γ = setDistortion μ γ A :=
  integral_eq_setIntegral hA (minSqDist γ)

/-- `distortion` is nonnegative. -/
theorem distortion_nonneg (μ : Measure X) (γ : Finset X) :
    0 ≤ distortion μ γ :=
  integral_nonneg fun x ↦ minSqDist_nonneg γ x

/-- Enlarging a nonempty codebook can only decrease `distortion`. -/
theorem distortion_mono {μ : Measure X} {γ₁ γ₂ : Finset X}
    (h₁ : γ₁.Nonempty) (hsub : γ₁ ⊆ γ₂)
    (hint₁ : Integrable (minSqDist γ₁) μ) (hint₂ : Integrable (minSqDist γ₂) μ) :
    distortion μ γ₂ ≤ distortion μ γ₁ :=
  integral_mono hint₂ hint₁ fun x ↦ minSqDist_mono h₁ hsub x

/-- The $n$th conditional quantization error $V_n(P, \beta)$ for a measure `P` with respect to
the finite conditional set `β`. -/
noncomputable def condQuantError (P : Measure X) (β : Finset X) (n : ℕ) : ℝ :=
  sInf { d : ℝ | ∃ γ : Finset X, β ⊆ γ ∧ γ.card ≤ max n β.card ∧ d = distortion P γ }

/-- Definitional unfolding of `condQuantError`. -/
theorem condQuantError_def (P : Measure X) (β : Finset X) (n : ℕ) :
    condQuantError P β n =
      sInf { d : ℝ | ∃ γ : Finset X, β ⊆ γ ∧ γ.card ≤ max n β.card ∧ d = distortion P γ } := rfl

private theorem condQuantError_set_nonempty (P : Measure X) (β : Finset X) (n : ℕ) :
    { d : ℝ | ∃ γ : Finset X, β ⊆ γ ∧ γ.card ≤ max n β.card ∧ d = distortion P γ }.Nonempty :=
  ⟨distortion P β, β, Subset.rfl, le_max_right n β.card, rfl⟩

private theorem condQuantError_set_bddBelow (P : Measure X) (β : Finset X) (n : ℕ) :
    BddBelow { d : ℝ | ∃ γ : Finset X, β ⊆ γ ∧ γ.card ≤ max n β.card ∧ d = distortion P γ } :=
  ⟨0, by rintro _ ⟨γ, _, _, rfl⟩; exact distortion_nonneg P γ⟩

/-- `condQuantError` is nonnegative. -/
theorem condQuantError_nonneg (P : Measure X) (β : Finset X) (n : ℕ) :
    0 ≤ condQuantError P β n :=
  le_csInf (condQuantError_set_nonempty P β n) fun _ ⟨γ, _, _, hd⟩ ↦
    hd ▸ distortion_nonneg P γ

/-- When `β.card ≤ n`, `condQuantError P β n` equals the infimum of `distortion P γ` over all
finite supersets `γ ⊇ β` with `γ.card ≤ n`. -/
theorem condQuantError_eq_sInf_superset (P : Measure X) (β : Finset X) {n : ℕ}
    (hn : β.card ≤ n) :
    condQuantError P β n =
      sInf { d : ℝ | ∃ γ : Finset X, β ⊆ γ ∧ γ.card ≤ n ∧ d = distortion P γ } := by
  rw [condQuantError_def, Nat.max_eq_left hn]

/-- Equivalence with the union formulation `inf { distortion P (α ∪ β) : α.card ≤ n - β.card }`. -/
theorem condQuantError_eq_sInf_union [DecidableEq X] (P : Measure X) (β : Finset X) (n : ℕ) :
    condQuantError P β n =
      sInf { d : ℝ | ∃ α : Finset X, α.card ≤ n - β.card ∧ d = distortion P (α ∪ β) } := by
  rw [condQuantError_def]
  congr 1
  ext d
  constructor
  · rintro ⟨γ, hβ, hcard, rfl⟩
    refine ⟨γ \ β, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hβ]
      omega
    · rw [Finset.sdiff_union_of_subset hβ]
  · rintro ⟨α, hcard, rfl⟩
    refine ⟨α ∪ β, Finset.subset_union_right, ?_, rfl⟩
    calc (α ∪ β).card ≤ α.card + β.card := Finset.card_union_le α β
      _ ≤ (n - β.card) + β.card := Nat.add_le_add_right hcard _
      _ ≤ max n β.card := by omega

/-- Every admissible codebook `α ∪ β` with `α.card ≤ n - β.card` upper-bounds `condQuantError`. -/
theorem condQuantError_le_distortion [DecidableEq X] (P : Measure X) (β : Finset X) {n : ℕ}
    {α : Finset X} (hcard : α.card ≤ n - β.card) :
    condQuantError P β n ≤ distortion P (α ∪ β) := by
  rw [condQuantError_eq_sInf_union]
  refine csInf_le ⟨0, ?_⟩ ⟨α, hcard, rfl⟩
  rintro _ ⟨α', _, rfl⟩
  exact distortion_nonneg P (α' ∪ β)

/-- Every finite superset `γ ⊇ β` with `γ.card ≤ n` upper-bounds `condQuantError P β n`. -/
theorem condQuantError_le_distortion_of_subset (P : Measure X) (β : Finset X)
    {n : ℕ} (hn : β.card ≤ n) {γ : Finset X} (hβ : β ⊆ γ) (hcard : γ.card ≤ n) :
    condQuantError P β n ≤ distortion P γ := by
  rw [condQuantError_eq_sInf_superset P β hn]
  exact csInf_le ⟨0, by rintro _ ⟨γ', _, _, rfl⟩; exact distortion_nonneg P γ'⟩
    ⟨γ, hβ, hcard, rfl⟩

/-- `condQuantError P β n` is antitone in `n`. -/
theorem condQuantError_antitone (P : Measure X) (β : Finset X) {m n : ℕ}
    (hmn : m ≤ n) :
    condQuantError P β n ≤ condQuantError P β m := by
  refine le_csInf (condQuantError_set_nonempty P β m) ?_
  rintro _ ⟨γ, hβ, hcard, rfl⟩
  exact csInf_le (condQuantError_set_bddBelow P β n) ⟨γ, hβ, by omega, rfl⟩

/-- Adding a conditional set `β` can only increase the $n$th quantization error compared to
unconstrained $n$-point quantization (`β = ∅`). -/
theorem condQuantError_le_unconstrained (P : Measure X) (β : Finset X) {n : ℕ}
    (hn : β.card ≤ n) :
    condQuantError P ∅ n ≤ condQuantError P β n := by
  rw [condQuantError_eq_sInf_superset P ∅ (Nat.zero_le n),
    condQuantError_eq_sInf_superset P β hn]
  refine le_csInf ⟨distortion P β, β, Subset.rfl, hn, rfl⟩ ?_
  rintro _ ⟨γ, _, hcard, rfl⟩
  exact csInf_le ⟨0, by rintro _ ⟨γ', _, _, rfl⟩; exact distortion_nonneg P γ'⟩
    ⟨γ, Finset.empty_subset γ, hcard, rfl⟩

/-- Predicate that `γ : Finset X` is a conditional optimal set of $n$-points for `P` with respect
to the conditional set `β`. -/
def IsCondOptimalSet (P : Measure X) (β : Finset X) (n : ℕ) (γ : Finset X) :
    Prop :=
  β ⊆ γ ∧ γ.card ≤ n ∧ distortion P γ = condQuantError P β n ∧
    ∀ b ∈ β, 0 < P (voronoiRegion γ b)

/-- Definitional unfolding of `IsCondOptimalSet`. -/
theorem isCondOptimalSet_def (P : Measure X) (β : Finset X) (n : ℕ)
    (γ : Finset X) :
    IsCondOptimalSet P β n γ =
      (β ⊆ γ ∧ γ.card ≤ n ∧ distortion P γ = condQuantError P β n ∧
        ∀ b ∈ β, 0 < P (voronoiRegion γ b)) := rfl

@[simp, grind =]
theorem isCondOptimalSet_iff (P : Measure X) (β : Finset X) (n : ℕ)
    (γ : Finset X) :
    IsCondOptimalSet P β n γ ↔
      β ⊆ γ ∧ γ.card ≤ n ∧ distortion P γ = condQuantError P β n ∧
        ∀ b ∈ β, 0 < P (voronoiRegion γ b) := Iff.rfl

/-- Asymptotic limit $V_\infty(P, \beta) = \lim_{n \to \infty} V_n(P, \beta)$. -/
noncomputable def condQuantLim (P : Measure X) (β : Finset X) : ℝ :=
  Filter.limUnder Filter.atTop (condQuantError P β)

/-- Definitional unfolding of `condQuantLim`. -/
theorem condQuantLim_def (P : Measure X) (β : Finset X) :
    condQuantLim P β = Filter.limUnder Filter.atTop (condQuantError P β) := rfl

/-- If `condQuantError P β n → v`, then `condQuantLim P β = v`. -/
theorem condQuantLim_eq_of_tendsto {P : Measure X} {β : Finset X} {v : ℝ}
    (h : Tendsto (condQuantError P β) atTop (𝓝 v)) :
    condQuantLim P β = v :=
  h.limUnder_eq

/-- Sequence $\frac{2 \log n}{-\log (V_n(P, \beta) - V_\infty(P, \beta))}$ defining the conditional
quantization dimension. -/
noncomputable def condQuantDimSeq (P : Measure X) (β : Finset X) (n : ℕ) : ℝ :=
  2 * Real.log n / (-Real.log (condQuantError P β n - condQuantLim P β))

/-- Definitional unfolding of `condQuantDimSeq`. -/
theorem condQuantDimSeq_def (P : Measure X) (β : Finset X) (n : ℕ) :
    condQuantDimSeq P β n =
      2 * Real.log n / (-Real.log (condQuantError P β n - condQuantLim P β)) := rfl

/-- Predicate that the conditional quantization dimension of `P` with respect to `β` exists and
equals `d`. -/
def HasCondQuantDim (P : Measure X) (β : Finset X) (d : ℝ) : Prop :=
  Tendsto (condQuantDimSeq P β) atTop (𝓝 d)

/-- Definitional unfolding of `HasCondQuantDim`. -/
theorem hasCondQuantDim_def (P : Measure X) (β : Finset X) (d : ℝ) :
    HasCondQuantDim P β d = Tendsto (condQuantDimSeq P β) atTop (𝓝 d) := rfl

/-- The conditional quantization dimension $D(P)$ of `P` with respect to `β`. -/
noncomputable def condQuantDim (P : Measure X) (β : Finset X) : ℝ :=
  Filter.limUnder Filter.atTop (condQuantDimSeq P β)

/-- Definitional unfolding of `condQuantDim`. -/
theorem condQuantDim_def (P : Measure X) (β : Finset X) :
    condQuantDim P β = Filter.limUnder Filter.atTop (condQuantDimSeq P β) := rfl

/-- If `HasCondQuantDim P β d`, then `condQuantDim P β = d`. -/
theorem HasCondQuantDim.condQuantDim_eq {P : Measure X} {β : Finset X} {d : ℝ}
    (h : HasCondQuantDim P β d) : condQuantDim P β = d :=
  h.limUnder_eq

/-- Sequence $n^{2/\kappa} (V_n(P, \beta) - V_\infty(P, \beta))$ defining the $\kappa$-dimensional
conditional quantization coefficient. -/
noncomputable def condQuantCoeffSeq (P : Measure X) (β : Finset X) (κ : ℝ)
    (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2 / κ) * (condQuantError P β n - condQuantLim P β)

/-- Definitional unfolding of `condQuantCoeffSeq`. -/
theorem condQuantCoeffSeq_def (P : Measure X) (β : Finset X) (κ : ℝ) (n : ℕ) :
    condQuantCoeffSeq P β κ n =
      (n : ℝ) ^ (2 / κ) * (condQuantError P β n - condQuantLim P β) := rfl

/-- Predicate that the $\kappa$-dimensional conditional quantization coefficient of `P` with
respect to `β` exists and equals `c`. -/
def HasCondQuantCoeff (P : Measure X) (β : Finset X) (κ c : ℝ) : Prop :=
  Tendsto (condQuantCoeffSeq P β κ) atTop (𝓝 c)

/-- Definitional unfolding of `HasCondQuantCoeff`. -/
theorem hasCondQuantCoeff_def (P : Measure X) (β : Finset X) (κ c : ℝ) :
    HasCondQuantCoeff P β κ c = Tendsto (condQuantCoeffSeq P β κ) atTop (𝓝 c) := rfl

/-- The $\kappa$-dimensional conditional quantization coefficient of `P` with respect to `β`. -/
noncomputable def condQuantCoeff (P : Measure X) (β : Finset X) (κ : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (condQuantCoeffSeq P β κ)

/-- Definitional unfolding of `condQuantCoeff`. -/
theorem condQuantCoeff_def (P : Measure X) (β : Finset X) (κ : ℝ) :
    condQuantCoeff P β κ = Filter.limUnder Filter.atTop (condQuantCoeffSeq P β κ) := rfl

/-- If `HasCondQuantCoeff P β κ c`, then `condQuantCoeff P β κ = c`. -/
theorem HasCondQuantCoeff.condQuantCoeff_eq {P : Measure X} {β : Finset X}
    {κ c : ℝ} (h : HasCondQuantCoeff P β κ c) : condQuantCoeff P β κ = c :=
  h.limUnder_eq

end DistortionAndError

section RealAndPlane

/-- Canonical isometric embedding $x \mapsto (x, 0)$ of $\mathbb{R}$ into $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def embedReal (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, 0]

/-- Definitional unfolding of `embedReal`. -/
theorem embedReal_def (x : ℝ) :
    embedReal x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, 0] := rfl

@[simp, grind =]
theorem embedReal_apply_zero (x : ℝ) : embedReal x 0 = x := rfl

@[simp, grind =]
theorem embedReal_apply_one (x : ℝ) : embedReal x 1 = 0 := rfl

/-- `embedReal` is an isometry from `ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_embedReal : Isometry embedReal := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, embedReal_apply_zero, embedReal_apply_one, sub_self, Real.dist_eq,
    sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq_eq_abs (x - y)

/-- Squared Euclidean distance between `(x, 0)` and `(y, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem sq_dist_embedReal (x y : ℝ) :
    dist (embedReal x) (embedReal y) ^ 2 = (x - y) ^ 2 := by
  rw [isometry_embedReal.dist_eq, Real.dist_eq, sq_abs]

/-- Squared Euclidean distance between `(x, 0)` and `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem sq_dist_embedReal_vec (x a b : ℝ) :
    dist (embedReal x) ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]) ^ 2 =
      (x - a) ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

/-- The uniform probability distribution on the closed interval $[a, b] \subseteq \mathbb{R}$,
defined as Lebesgue measure conditioned on `Set.Icc a b`. -/
noncomputable def uniformIcc (a b : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc a b)

/-- Definitional unfolding of `uniformIcc`. -/
theorem uniformIcc_def (a b : ℝ) :
    uniformIcc a b = ProbabilityTheory.cond volume (Set.Icc a b) := rfl

/-- For `a < b`, `uniformIcc a b` is a probability measure. -/
theorem isProbabilityMeasure_uniformIcc {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIcc a b) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by simp [Real.volume_Icc, hab])
    (by simp [Real.volume_Icc])

/-- Set distortion for `uniformIcc a b` (`a < b`) on a subset `A ⊆ [a, b]`. -/
theorem setDistortion_uniformIcc {a b : ℝ} (hab : a < b) (γ : Finset ℝ) {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc a b) :
    setDistortion (uniformIcc a b) γ A = (b - a)⁻¹ * ∫ x in A, minSqDist γ x := by
  rw [setDistortion_def, uniformIcc_def, ProbabilityTheory.cond, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hA_sub, integral_smul_measure, Real.volume_Icc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]

/-- Global distortion for `uniformIcc a b` (`a < b`) equals
`(b - a)⁻¹ * ∫ x in a..b, minSqDist γ x`. -/
theorem distortion_uniformIcc {a b : ℝ} (hab : a < b) (γ : Finset ℝ) :
    distortion (uniformIcc a b) γ = (b - a)⁻¹ * ∫ x in a..b, minSqDist γ x := by
  rw [distortion_def, uniformIcc_def, ProbabilityTheory.cond, integral_smul_measure,
    Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
    smul_eq_mul, intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Every `minSqDist γ` is integrable with respect to `uniformIcc a b` when `a < b`. -/
theorem integrable_minSqDist_uniformIcc {a b : ℝ} (hab : a < b) (γ : Finset ℝ) :
    Integrable (minSqDist γ) (uniformIcc a b) := by
  rw [uniformIcc_def, ProbabilityTheory.cond]
  have hint : IntegrableOn (minSqDist γ) (Set.Icc a b) volume :=
    (continuous_minSqDist γ).integrableOn_Icc
  exact hint.smul_measure (by simp [Real.volume_Icc, hab])

end RealAndPlane

end Papers.arxiv_2402_08036

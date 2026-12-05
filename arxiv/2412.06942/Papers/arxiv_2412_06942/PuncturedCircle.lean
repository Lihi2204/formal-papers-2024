module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Mondéjar, "Hausdorff reflection
   preserves shape", arXiv:2412.06942, https://arxiv.org/abs/2412.06942v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_06942/README.md.
-/

public import PaperLib.Topology.Separation.HausdorffReflection
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2412_06942.ShapePreservation

/-!
# The Punctured Circle: Hausdorff Reflection and Shape Equivalence

This module formalizes the "punctured circle" example, constructing a compact, path-connected,
non-Hausdorff quotient of two concentric circles in the complex plane whose Hausdorff reflection is
homeomorphic to the unit circle $S^1$ and whose Mardešić shape type coincides with that of $S^1$,
proved under standard Lean axioms.

Specifically, let
$$C_1 = \{e^{i\theta} : \theta \in [0, 2\pi)\} \subseteq \mathbb{C}, \qquad
  C_2 = \{2 e^{i\theta} : \theta \in [0, 2\pi)\} \subseteq \mathbb{C},$$
and let $R$ be the concentric relation on $C_1 \cup C_2$ given by
$e^{i\theta} \, R \, 2 e^{i\theta}$ for every $\theta \in (0, 2\pi)$, identifying every pair of
concentric points except $1 \in C_1$ and $2 \in C_2$. The quotient space
$\mathcal{C} = (C_1 \cup C_2) / R$ fails the $T_2$ separation axiom because the images of $1$ and
$2$ are distinct yet cannot be separated by disjoint open neighborhoods. Identifying these two
conflict points yields the Hausdorff reflection $\mathcal{C}_H \simeq_t S^1$, and the canonical
radial collapse $\mathcal{C} \to S^1$ induces an isomorphism $\mathcal{C} \cong S^1$ in Mardešić's
shape category `TopCat.ShapeCat`. Consequently, shape invariants distinguish $\mathcal{C}$ from a
point (`IsEmpty` of shape isomorphisms to `PUnit`) and detect its nontrivial circle structure
despite the non-Hausdorff conflict pair.

## Main declarations

- `Papers.arxiv_2412_06942.innerCircleSet`, `Papers.arxiv_2412_06942.outerCircleSet`,
  `Papers.arxiv_2412_06942.mem_innerCircleSet_iff`,
  `Papers.arxiv_2412_06942.mem_outerCircleSet_iff`,
  `Papers.arxiv_2412_06942.disjoint_innerCircleSet_outerCircleSet`,
  `Papers.arxiv_2412_06942.isCompact_twoCirclesSet`:
  the concentric circles $C_1, C_2 \subseteq \mathbb{C}$, their norm characterizations
  $\|z\| = 1$ and $\|z\| = 2$, disjointness, and compactness of $C_1 \cup C_2$.
- `Papers.arxiv_2412_06942.TwoCircles`, `Papers.arxiv_2412_06942.ptOne`,
  `Papers.arxiv_2412_06942.ptTwo`, `Papers.arxiv_2412_06942.inlCircle`,
  `Papers.arxiv_2412_06942.inrCircle`, `Papers.arxiv_2412_06942.radialToCircle`,
  `Papers.arxiv_2412_06942.isOpenEmbedding_inlCircle`,
  `Papers.arxiv_2412_06942.isClosedEmbedding_inlCircle`,
  `Papers.arxiv_2412_06942.isOpenEmbedding_inrCircle`,
  `Papers.arxiv_2412_06942.isClosedEmbedding_inrCircle`:
  the subspace $C_1 \cup C_2 \subseteq \mathbb{C}$, its clopen circle embeddings, and the
  continuous radial projection onto `Circle`.
- `Papers.arxiv_2412_06942.concentricRel`,
  `Papers.arxiv_2412_06942.puncturedCircleSetoid`,
  `Papers.arxiv_2412_06942.puncturedCircleSetoid_r_iff`:
  the concentric relation $e^{i\theta} \, R \, 2 e^{i\theta}$ for $\theta \in (0, 2\pi)$ and the
  algebraic characterization of the equivalence relation it generates.
- `Papers.arxiv_2412_06942.PuncturedCircle`,
  `Papers.arxiv_2412_06942.puncturedCircleMk`,
  `Papers.arxiv_2412_06942.conflictOne`, `Papers.arxiv_2412_06942.conflictTwo`,
  `Papers.arxiv_2412_06942.conflictOne_ne_conflictTwo`,
  `Papers.arxiv_2412_06942.nhdsInseparable_conflictOne_conflictTwo`,
  `Papers.arxiv_2412_06942.not_t2Space_puncturedCircle`:
  the punctured circle $\mathcal{C} = (C_1 \cup C_2) / R$, compactness and path-connectedness,
  distinctness and neighborhood inseparability ($R_1$) of the conflict points $1$ and $2$, and
  non-Hausdorffness ($\neg T_2$).
- `Papers.arxiv_2412_06942.puncturedCircleToCircle`,
  `Papers.arxiv_2412_06942.isQuotientMap_puncturedCircleToCircle`,
  `Papers.arxiv_2412_06942.hausdorffSetoid_of_puncturedCircleToCircle_eq`,
  `Papers.arxiv_2412_06942.puncturedCircleHausdorffReflectionHomeomorph`:
  the quotient projection $\mathcal{C} \to S^1$ and the canonical homeomorphism
  $\mathcal{C}_H \simeq_t S^1$.
- `Papers.arxiv_2412_06942.puncturedCircleToCircle_isShapeIso`,
  `Papers.arxiv_2412_06942.puncturedCircleShapeIsoCircle`,
  `Papers.arxiv_2412_06942.isEmpty_puncturedCircle_shapeIso_punit`,
  `Papers.arxiv_2412_06942.instNontrivialShapeEndPuncturedCircle`:
  the Mardešić shape equivalence $\mathcal{C} \cong S^1$, shape non-equivalence to `PUnit`, and
  nontriviality of shape endomorphisms of $\mathcal{C}$.

## Source correspondence

- Source file: `Haudorff_reflection.tex` (`arXiv:2412.06942`,
  Section 4, paragraph "The punctured circle", line 250).
- Concentric circles $C_1, C_2$ and relation $R$: `innerCircleSet`, `outerCircleSet`,
  `TwoCircles`, `concentricRel`, `puncturedCircleSetoid`.
- Quotient $\mathcal{C} = (C_1 \cup C_2) / R$ and non-$T_2$ separation of $1$ and $2$:
  `PuncturedCircle`, `conflictOne`, `conflictTwo`, `conflictOne_ne_conflictTwo`,
  `nhdsInseparable_conflictOne_conflictTwo`, `not_t2Space_puncturedCircle`.
- Identification $\mathcal{C}_H \simeq_t S^1$ and shape equivalence $\mathcal{C} \cong S^1$:
  `puncturedCircleHausdorffReflectionHomeomorph`, `puncturedCircleToCircle_isShapeIso`,
  `puncturedCircleShapeIsoCircle`, `isEmpty_puncturedCircle_shapeIso_punit`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_06942

open CategoryTheory Set Topology

/-! ### 1. Concentric Circles $C_1, C_2 \subseteq \mathbb{C}$ and the Relation $R$ -/

/-- The inner unit circle $C_1 = \{e^{i\theta} : \theta \in [0, 2\pi)\} \subseteq \mathbb{C}$. -/
def innerCircleSet : Set ℂ :=
  {z : ℂ | ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), z = Complex.exp (θ * Complex.I)}

/-- Explicit equational unfolding of `innerCircleSet`. -/
lemma innerCircleSet_def :
    innerCircleSet =
      {z : ℂ | ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), z = Complex.exp (θ * Complex.I)} := by
  rfl

/-- The outer circle $C_2 = \{2 e^{i\theta} : \theta \in [0, 2\pi)\} \subseteq \mathbb{C}$ of
radius $2$. -/
def outerCircleSet : Set ℂ :=
  {z : ℂ | ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), z = 2 * Complex.exp (θ * Complex.I)}

/-- Explicit equational unfolding of `outerCircleSet`. -/
lemma outerCircleSet_def :
    outerCircleSet =
      {z : ℂ | ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), z = 2 * Complex.exp (θ * Complex.I)} := by
  rfl

/-- Every point of `Circle` is represented as `Circle.exp θ` for some `θ ∈ [0, 2π)`. -/
private lemma circle_exists_exp_Ico (u : Circle) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), Circle.exp θ = u := by
  refine ⟨Circle.angleDiff 1 u, ⟨Circle.angleDiff_nonneg 1 u, Circle.angleDiff_lt_two_pi 1 u⟩, ?_⟩
  simpa using Circle.exp_angleDiff_mul (x := 1) (y := u)

/-- A point `u : Circle` is distinct from `1` if and only if `u = Circle.exp θ` for some
`θ ∈ (0, 2π)`. -/
private lemma circle_ne_one_iff_exists_exp_Ioo {u : Circle} :
    u ≠ 1 ↔ ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), Circle.exp θ = u := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · refine ⟨Circle.angleDiff 1 u,
      ⟨Circle.angleDiff_pos hu.symm, Circle.angleDiff_lt_two_pi 1 u⟩, ?_⟩
    simpa using Circle.exp_angleDiff_mul (x := 1) (y := u)
  · rintro ⟨θ, ⟨h0, h2pi⟩, rfl⟩ heq
    have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
    have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos⟩
    have hθ_mem : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨h0.le, h2pi⟩
    have hθ0 : θ = 0 := hinj hθ_mem h0_mem (heq.trans Circle.exp_zero.symm)
    exact h0.ne' hθ0

/-- A complex number belongs to $C_1$ if and only if its norm is $1$. -/
@[simp, grind =]
theorem mem_innerCircleSet_iff {z : ℂ} : z ∈ innerCircleSet ↔ ‖z‖ = 1 := by
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨θ, _, rfl⟩
    exact Complex.norm_exp_ofReal_mul_I θ
  · let u : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨θ, hθ, hu⟩ := circle_exists_exp_Ico u
    exact ⟨θ, hθ, (congrArg Subtype.val hu).symm⟩

/-- Identification of $C_1$ with the metric unit sphere in $\mathbb{C}$. -/
theorem innerCircleSet_eq_sphere : innerCircleSet = Metric.sphere (0 : ℂ) 1 := by
  ext z
  rw [mem_innerCircleSet_iff, mem_sphere_zero_iff_norm]

/-- A complex number belongs to $C_2$ if and only if its norm is $2$. -/
@[simp, grind =]
theorem mem_outerCircleSet_iff {z : ℂ} : z ∈ outerCircleSet ↔ ‖z‖ = 2 := by
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨θ, _, rfl⟩
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp_ofReal_mul_I, mul_one]
  · have hz' : ‖z / 2‖ = 1 := by
      rw [norm_div, hz, Complex.norm_ofNat, div_self two_ne_zero]
    obtain ⟨θ, hθ, hdiv⟩ := mem_innerCircleSet_iff.mpr hz'
    refine ⟨θ, hθ, ?_⟩
    rw [← hdiv, mul_div_cancel₀ _ two_ne_zero]

/-- Identification of $C_2$ with the metric sphere of radius $2$ centered at $0 \in \mathbb{C}$. -/
theorem outerCircleSet_eq_sphere : outerCircleSet = Metric.sphere (0 : ℂ) 2 := by
  ext z
  rw [mem_outerCircleSet_iff, mem_sphere_zero_iff_norm]

/-- The concentric circles $C_1$ and $C_2$ are disjoint subsets of $\mathbb{C}$. -/
theorem disjoint_innerCircleSet_outerCircleSet : Disjoint innerCircleSet outerCircleSet := by
  rw [Set.disjoint_left]
  intro z h1 h2
  rw [mem_innerCircleSet_iff] at h1
  rw [mem_outerCircleSet_iff] at h2
  linarith

/-- The inner circle $C_1 \subseteq \mathbb{C}$ is compact. -/
theorem isCompact_innerCircleSet : IsCompact innerCircleSet :=
  innerCircleSet_eq_sphere ▸ isCompact_sphere (0 : ℂ) 1

/-- The outer circle $C_2 \subseteq \mathbb{C}$ is compact. -/
theorem isCompact_outerCircleSet : IsCompact outerCircleSet :=
  outerCircleSet_eq_sphere ▸ isCompact_sphere (0 : ℂ) 2

/-- The union $C_1 \cup C_2 \subseteq \mathbb{C}$ of the two concentric circles is compact. -/
theorem isCompact_twoCirclesSet : IsCompact (innerCircleSet ∪ outerCircleSet) :=
  isCompact_innerCircleSet.union isCompact_outerCircleSet

/-- Subspace carrier $C_1 \cup C_2 \subseteq \mathbb{C}$ of the two concentric circles of radii
$1$ and $2$. -/
abbrev TwoCircles : Type :=
  ↥(innerCircleSet ∪ outerCircleSet)

/-- `TwoCircles` is a compact topological space. -/
instance instCompactSpaceTwoCircles : CompactSpace TwoCircles :=
  isCompact_iff_compactSpace.mp isCompact_twoCirclesSet

/-- Every point of `TwoCircles` has complex norm equal to $1$ or $2$. -/
theorem norm_eq_one_or_two (z : TwoCircles) : ‖z.1‖ = 1 ∨ ‖z.1‖ = 2 := by
  rcases z.2 with h1 | h2
  · exact Or.inl (mem_innerCircleSet_iff.mp h1)
  · exact Or.inr (mem_outerCircleSet_iff.mp h2)

/-- Every point of `TwoCircles` is nonzero in $\mathbb{C}$. -/
theorem coe_ne_zero_of_twoCircles (z : TwoCircles) : z.1 ≠ 0 := by
  intro hz
  rcases norm_eq_one_or_two z with h1 | h2
  · simp [hz] at h1
  · simp [hz] at h2

/-- The complex norm of every point of `TwoCircles` is nonzero. -/
theorem norm_ne_zero_of_twoCircles (z : TwoCircles) : ‖z.1‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (coe_ne_zero_of_twoCircles z)

/-- The point $1 \in C_1 \subseteq C_1 \cup C_2$. -/
def ptOne : TwoCircles :=
  ⟨1, Or.inl (mem_innerCircleSet_iff.mpr norm_one)⟩

/-- Explicit equational unfolding of `ptOne`. -/
lemma ptOne_def : ptOne = ⟨1, Or.inl (mem_innerCircleSet_iff.mpr norm_one)⟩ := by
  rfl

@[simp, grind =]
theorem ptOne_coe : ptOne.1 = (1 : ℂ) := by
  rfl

/-- The point $2 \in C_2 \subseteq C_1 \cup C_2$. -/
def ptTwo : TwoCircles :=
  ⟨2, Or.inr (mem_outerCircleSet_iff.mpr (Complex.norm_ofNat 2))⟩

/-- Explicit equational unfolding of `ptTwo`. -/
lemma ptTwo_def : ptTwo = ⟨2, Or.inr (mem_outerCircleSet_iff.mpr (Complex.norm_ofNat 2))⟩ := by
  rfl

@[simp, grind =]
theorem ptTwo_coe : ptTwo.1 = (2 : ℂ) := by
  rfl

/-- `TwoCircles` is inhabited by `ptOne`. -/
instance instInhabitedTwoCircles : Inhabited TwoCircles :=
  ⟨ptOne⟩

/-- The points $1$ and $2$ in `TwoCircles` are distinct. -/
theorem ptOne_ne_ptTwo : ptOne ≠ ptTwo := by
  intro h
  have hc : (1 : ℂ) = 2 := congrArg Subtype.val h
  norm_num at hc

/-- Continuous inclusion $u \mapsto u$ of `Circle` onto the inner circle $C_1 \subseteq C_1 \cup
C_2$. -/
def inlCircle : C(Circle, TwoCircles) where
  toFun u := ⟨u.1, Or.inl (mem_innerCircleSet_iff.mpr u.norm_coe)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Explicit equational unfolding of `inlCircle` on points. -/
lemma inlCircle_def (u : Circle) :
    inlCircle u = ⟨u.1, Or.inl (mem_innerCircleSet_iff.mpr u.norm_coe)⟩ := by
  rfl

@[simp, grind =]
theorem inlCircle_coe (u : Circle) : (inlCircle u).1 = (u : ℂ) := by
  rfl

@[simp, grind =]
theorem inlCircle_one : inlCircle 1 = ptOne := by
  rfl

/-- Continuous inclusion $u \mapsto 2 u$ of `Circle` onto the outer circle $C_2 \subseteq C_1 \cup
C_2$. -/
def inrCircle : C(Circle, TwoCircles) where
  toFun u := ⟨2 * u.1, Or.inr (mem_outerCircleSet_iff.mpr (by
    rw [norm_mul, Complex.norm_ofNat, u.norm_coe, mul_one]))⟩
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- Explicit equational unfolding of `inrCircle` on points. -/
lemma inrCircle_def (u : Circle) :
    inrCircle u = ⟨2 * u.1, Or.inr (mem_outerCircleSet_iff.mpr (by
      rw [norm_mul, Complex.norm_ofNat, u.norm_coe, mul_one]))⟩ := by
  rfl

@[simp, grind =]
theorem inrCircle_coe (u : Circle) : (inrCircle u).1 = 2 * (u : ℂ) := by
  rfl

@[simp, grind =]
theorem inrCircle_one : inrCircle 1 = ptTwo := by
  ext
  change 2 * (1 : ℂ) = 2
  exact mul_one 2

/-- Continuous radial normalization $z \mapsto z / \|z\|$ from `TwoCircles` onto `Circle`. -/
def radialToCircle : C(TwoCircles, Circle) where
  toFun z := ⟨z.1 / (‖z.1‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_of_twoCircles z)])⟩
  continuous_toFun :=
    (continuous_subtype_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
      fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_of_twoCircles z)).subtype_mk _

/-- Explicit equational unfolding of the underlying complex value of `radialToCircle`. -/
lemma radialToCircle_coe (z : TwoCircles) :
    (radialToCircle z : ℂ) = z.1 / (‖z.1‖ : ℂ) := by
  rfl

@[simp, grind =]
theorem radialToCircle_inlCircle (u : Circle) : radialToCircle (inlCircle u) = u := by
  ext
  change (u : ℂ) / (‖(u : ℂ)‖ : ℂ) = u
  rw [u.norm_coe, Complex.ofReal_one, div_one]

@[simp, grind =]
theorem radialToCircle_inrCircle (u : Circle) : radialToCircle (inrCircle u) = u := by
  ext
  change (2 * (u : ℂ)) / (‖2 * (u : ℂ)‖ : ℂ) = u
  rw [norm_mul, Complex.norm_ofNat, u.norm_coe, mul_one, Complex.ofReal_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

@[simp, grind =]
theorem radialToCircle_ptOne : radialToCircle ptOne = 1 :=
  radialToCircle_inlCircle 1

@[simp, grind =]
theorem radialToCircle_ptTwo : radialToCircle ptTwo = 1 := by
  rw [← inrCircle_one, radialToCircle_inrCircle]

/-- Every element of `TwoCircles` is either `inlCircle (radialToCircle z)` or
`inrCircle (radialToCircle z)`. -/
theorem eq_inlCircle_or_eq_inrCircle (z : TwoCircles) :
    z = inlCircle (radialToCircle z) ∨ z = inrCircle (radialToCircle z) := by
  rcases norm_eq_one_or_two z with h1 | h2
  · left
    ext
    rw [inlCircle_coe, radialToCircle_coe, h1, Complex.ofReal_one, div_one]
  · right
    ext
    rw [inrCircle_coe, radialToCircle_coe, h2, Complex.ofReal_ofNat,
      mul_div_cancel₀ _ two_ne_zero]

/-- `inlCircle` is injective. -/
theorem injective_inlCircle : Function.Injective inlCircle :=
  Function.LeftInverse.injective radialToCircle_inlCircle

/-- `inrCircle` is injective. -/
theorem injective_inrCircle : Function.Injective inrCircle :=
  Function.LeftInverse.injective radialToCircle_inrCircle

/-- The range of `inlCircle` is the norm-$1$ locus in `TwoCircles`. -/
theorem range_inlCircle : Set.range inlCircle = {z : TwoCircles | ‖z.1‖ = 1} := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨radialToCircle z, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    exact u.norm_coe
  · ext
    rw [inlCircle_coe, radialToCircle_coe, hz, Complex.ofReal_one, div_one]

/-- The range of `inrCircle` is the norm-$2$ locus in `TwoCircles`. -/
theorem range_inrCircle : Set.range inrCircle = {z : TwoCircles | ‖z.1‖ = 2} := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨radialToCircle z, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    change ‖(inrCircle u).1‖ = 2
    rw [inrCircle_coe, norm_mul, Complex.norm_ofNat, u.norm_coe, mul_one]
  · ext
    rw [inrCircle_coe, radialToCircle_coe, hz, Complex.ofReal_ofNat,
      mul_div_cancel₀ _ two_ne_zero]

/-- The ranges of `inlCircle` and `inrCircle` are disjoint in `TwoCircles`. -/
theorem disjoint_range_inlCircle_range_inrCircle :
    Disjoint (Set.range inlCircle) (Set.range inrCircle) := by
  rw [range_inlCircle, range_inrCircle, Set.disjoint_left]
  intro z h1 h2
  change ‖z.1‖ = 1 at h1
  change ‖z.1‖ = 2 at h2
  linarith

/-- The ranges of `inlCircle` and `inrCircle` cover `TwoCircles`. -/
theorem range_inlCircle_union_range_inrCircle :
    Set.range inlCircle ∪ Set.range inrCircle = Set.univ := by
  ext z
  simp only [Set.mem_union, range_inlCircle, range_inrCircle, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  exact norm_eq_one_or_two z

private lemma range_inlCircle_eq_lt :
    Set.range inlCircle = {z : TwoCircles | ‖z.1‖ < (3 : ℝ) / 2} := by
  rw [range_inlCircle]
  ext z
  simp only [Set.mem_ofPred_eq]
  rcases norm_eq_one_or_two z with h1 | h2
  · rw [h1]
    norm_num
  · rw [h2]
    norm_num

private lemma range_inrCircle_eq_gt :
    Set.range inrCircle = {z : TwoCircles | (3 : ℝ) / 2 < ‖z.1‖} := by
  rw [range_inrCircle]
  ext z
  simp only [Set.mem_ofPred_eq]
  rcases norm_eq_one_or_two z with h1 | h2
  · rw [h1]
    norm_num
  · rw [h2]
    norm_num

/-- `inlCircle` is an open embedding of `Circle` into `TwoCircles`. -/
theorem isOpenEmbedding_inlCircle : IsOpenEmbedding inlCircle := by
  have hemb : IsEmbedding inlCircle :=
    Function.LeftInverse.isEmbedding radialToCircle_inlCircle radialToCircle.continuous
      inlCircle.continuous
  refine ⟨hemb, ?_⟩
  rw [range_inlCircle_eq_lt]
  exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

/-- `inlCircle` is a closed embedding of `Circle` into `TwoCircles`. -/
theorem isClosedEmbedding_inlCircle : IsClosedEmbedding inlCircle := by
  refine ⟨isOpenEmbedding_inlCircle.isEmbedding, ?_⟩
  rw [range_inlCircle]
  exact isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

/-- `inrCircle` is an open embedding of `Circle` into `TwoCircles`. -/
theorem isOpenEmbedding_inrCircle : IsOpenEmbedding inrCircle := by
  have hemb : IsEmbedding inrCircle :=
    Function.LeftInverse.isEmbedding radialToCircle_inrCircle radialToCircle.continuous
      inrCircle.continuous
  refine ⟨hemb, ?_⟩
  rw [range_inrCircle_eq_gt]
  exact isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)

/-- `inrCircle` is a closed embedding of `Circle` into `TwoCircles`. -/
theorem isClosedEmbedding_inrCircle : IsClosedEmbedding inrCircle := by
  refine ⟨isOpenEmbedding_inrCircle.isEmbedding, ?_⟩
  rw [range_inrCircle]
  exact isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

/-- Concentric identification relation $R$ on $C_1 \cup C_2$: $e^{i\theta} \, R \, 2 e^{i\theta}$
for every $\theta \in (0, 2\pi)$, identifying every pair of concentric points except $1$ and
$2$. -/
def concentricRel (a b : TwoCircles) : Prop :=
  ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
    a.1 = Complex.exp (θ * Complex.I) ∧ b.1 = 2 * Complex.exp (θ * Complex.I)

/-- Explicit equational unfolding of `concentricRel`. -/
lemma concentricRel_def (a b : TwoCircles) :
    concentricRel a b =
      (∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        a.1 = Complex.exp (θ * Complex.I) ∧ b.1 = 2 * Complex.exp (θ * Complex.I)) := by
  rfl

@[simp, grind =]
theorem concentricRel_iff {a b : TwoCircles} :
    concentricRel a b ↔
      ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        a.1 = Complex.exp (θ * Complex.I) ∧ b.1 = 2 * Complex.exp (θ * Complex.I) := by
  rfl

/-- Characterization of `concentricRel` via `Circle`: `concentricRel a b` holds iff `a = inlCircle
u` and `b = inrCircle u` for some `u : Circle` with `u ≠ 1`. -/
theorem concentricRel_iff_exists_circle {a b : TwoCircles} :
    concentricRel a b ↔ ∃ u : Circle, u ≠ 1 ∧ a = inlCircle u ∧ b = inrCircle u := by
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, hθ, ha, hb⟩
    refine ⟨Circle.exp θ, circle_ne_one_iff_exists_exp_Ioo.mpr ⟨θ, hθ, rfl⟩, ?_, ?_⟩
    · ext
      exact ha
    · ext
      exact hb
  · rintro ⟨u, hu, rfl, rfl⟩
    obtain ⟨θ, hθ, rfl⟩ := circle_ne_one_iff_exists_exp_Ioo.mp hu
    exact ⟨θ, hθ, rfl, rfl⟩

/-- Equivalence relation on `TwoCircles` generated by the concentric relation `concentricRel`. -/
@[instance_reducible]
def puncturedCircleSetoid : Setoid TwoCircles :=
  Relation.EqvGen.setoid concentricRel

/-- Explicit equational unfolding of `puncturedCircleSetoid`. -/
lemma puncturedCircleSetoid_def :
    puncturedCircleSetoid = Relation.EqvGen.setoid concentricRel := by
  rfl

/-- Exact algebraic characterization of the equivalence relation generated by `concentricRel`: two
points of $C_1 \cup C_2$ are identified if and only if they are equal or share the same radial
projection distinct from $1 \in S^1$. -/
theorem puncturedCircleSetoid_r_iff {a b : TwoCircles} :
    puncturedCircleSetoid.r a b ↔
      a = b ∨ (radialToCircle a = radialToCircle b ∧ radialToCircle a ≠ 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine Relation.EqvGen.rec
      (motive := fun x y _ ↦
        x = y ∨ (radialToCircle x = radialToCircle y ∧ radialToCircle x ≠ 1))
      (fun x y hxy ↦ ?_)
      (fun _ ↦ Or.inl rfl)
      (fun _ _ _ ih ↦ ?_)
      (fun _ _ _ _ _ ih₁ ih₂ ↦ ?_) h
    · obtain ⟨u, hu, rfl, rfl⟩ := concentricRel_iff_exists_circle.mp hxy
      exact Or.inr ⟨by simp, by simpa using hu⟩
    · rcases ih with rfl | ⟨hrad, hne⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hrad.symm, hrad ▸ hne⟩
    · rcases ih₁ with rfl | ⟨hrad₁, hne₁⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨hrad₂, _⟩
        · exact Or.inr ⟨hrad₁, hne₁⟩
        · exact Or.inr ⟨hrad₁.trans hrad₂, hne₁⟩
  · rcases h with rfl | ⟨hrad, hne⟩
    · exact puncturedCircleSetoid.refl a
    · let u : Circle := radialToCircle a
      have hrel : puncturedCircleSetoid.r (inlCircle u) (inrCircle u) :=
        Relation.EqvGen.rel _ _ (concentricRel_iff_exists_circle.mpr ⟨u, hne, rfl, rfl⟩)
      have ha : a = inlCircle u ∨ a = inrCircle u := eq_inlCircle_or_eq_inrCircle a
      have hb : b = inlCircle u ∨ b = inrCircle u := by
        simpa [u, hrad] using eq_inlCircle_or_eq_inrCircle b
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · exact hrel
      · exact puncturedCircleSetoid.symm hrel

/-! ### 2. The Punctured Circle $\mathcal{C} = (C_1 \cup C_2) / R$ and Non-Hausdorffness -/

/-- The *punctured circle* $\mathcal{C} = (C_1 \cup C_2) / R$, defined as the quotient of
`TwoCircles` by `puncturedCircleSetoid` equipped with the quotient topology. -/
@[expose]
def PuncturedCircle : Type :=
  Quotient puncturedCircleSetoid

/-- Quotient topology on `PuncturedCircle`. -/
instance instTopologicalSpacePuncturedCircle : TopologicalSpace PuncturedCircle :=
  inferInstanceAs (TopologicalSpace (Quotient puncturedCircleSetoid))

/-- Canonical bundled quotient projection $C_1 \cup C_2 \to \mathcal{C}$. -/
def puncturedCircleMk : C(TwoCircles, PuncturedCircle) :=
  ⟨Quotient.mk puncturedCircleSetoid, continuous_quotient_mk'⟩

/-- Explicit equational unfolding of `puncturedCircleMk` on points. -/
lemma puncturedCircleMk_def (z : TwoCircles) :
    puncturedCircleMk z = Quotient.mk puncturedCircleSetoid z := by
  rfl

@[simp, grind =]
theorem puncturedCircleMk_eq_iff {a b : TwoCircles} :
    puncturedCircleMk a = puncturedCircleMk b ↔ puncturedCircleSetoid.r a b := by
  exact Quotient.eq

/-- `puncturedCircleMk` is surjective. -/
theorem surjective_puncturedCircleMk : Function.Surjective puncturedCircleMk :=
  Quotient.mk_surjective

/-- `puncturedCircleMk` is a topological quotient map. -/
theorem isQuotientMap_puncturedCircleMk : Topology.IsQuotientMap puncturedCircleMk :=
  isQuotientMap_quotient_mk'

/-- Induction principle for `PuncturedCircle`. -/
@[elab_as_elim, induction_eliminator]
protected theorem PuncturedCircle.ind {motive : PuncturedCircle → Prop}
    (h : ∀ z : TwoCircles, motive (puncturedCircleMk z)) (p : PuncturedCircle) : motive p :=
  Quotient.ind h p

/-- Binary induction principle for `PuncturedCircle`. -/
@[elab_as_elim]
protected theorem PuncturedCircle.ind₂ {motive : PuncturedCircle → PuncturedCircle → Prop}
    (h : ∀ a b : TwoCircles, motive (puncturedCircleMk a) (puncturedCircleMk b))
    (p q : PuncturedCircle) : motive p q :=
  Quotient.ind₂ h p q

/-- `PuncturedCircle` is compact as a quotient of the compact space `TwoCircles`. -/
instance instCompactSpacePuncturedCircle : CompactSpace PuncturedCircle :=
  inferInstanceAs (CompactSpace (Quotient puncturedCircleSetoid))

/-- Continuous chart from `Circle` into `PuncturedCircle` parametrizing the inner branch. -/
def inlPuncturedCircle : C(Circle, PuncturedCircle) :=
  puncturedCircleMk.comp inlCircle

/-- Explicit equational unfolding of `inlPuncturedCircle`. -/
lemma inlPuncturedCircle_def : inlPuncturedCircle = puncturedCircleMk.comp inlCircle := by
  rfl

/-- Continuous chart from `Circle` into `PuncturedCircle` parametrizing the outer branch. -/
def inrPuncturedCircle : C(Circle, PuncturedCircle) :=
  puncturedCircleMk.comp inrCircle

/-- Explicit equational unfolding of `inrPuncturedCircle`. -/
lemma inrPuncturedCircle_def : inrPuncturedCircle = puncturedCircleMk.comp inrCircle := by
  rfl

/-- The inner and outer circle charts into `PuncturedCircle` agree away from $1 \in S^1$. -/
theorem inlPuncturedCircle_eq_inrPuncturedCircle_of_ne_one {u : Circle} (hu : u ≠ 1) :
    inlPuncturedCircle u = inrPuncturedCircle u := by
  change puncturedCircleMk (inlCircle u) = puncturedCircleMk (inrCircle u)
  rw [puncturedCircleMk_eq_iff, puncturedCircleSetoid_r_iff]
  exact Or.inr ⟨by simp, by simpa using hu⟩

/-- First conflict point $[1] \in \mathcal{C}$ of the punctured circle. -/
def conflictOne : PuncturedCircle :=
  puncturedCircleMk ptOne

/-- Explicit equational unfolding of `conflictOne`. -/
lemma conflictOne_def : conflictOne = puncturedCircleMk ptOne := by
  rfl

/-- Second conflict point $[2] \in \mathcal{C}$ of the punctured circle. -/
def conflictTwo : PuncturedCircle :=
  puncturedCircleMk ptTwo

/-- Explicit equational unfolding of `conflictTwo`. -/
lemma conflictTwo_def : conflictTwo = puncturedCircleMk ptTwo := by
  rfl

/-- `PuncturedCircle` is inhabited by `conflictOne`. -/
instance instInhabitedPuncturedCircle : Inhabited PuncturedCircle :=
  ⟨conflictOne⟩

@[simp, grind =]
theorem inlPuncturedCircle_one : inlPuncturedCircle 1 = conflictOne := by
  rfl

@[simp, grind =]
theorem inrPuncturedCircle_one : inrPuncturedCircle 1 = conflictTwo :=
  congrArg puncturedCircleMk inrCircle_one

/-- `PuncturedCircle` is path-connected: its inner and outer circle branches are each path-connected
and meet at the antipodal point $-1 \ne 1$. -/
instance instPathConnectedSpacePuncturedCircle : PathConnectedSpace PuncturedCircle := by
  have hneg_ne : (-1 : Circle) ≠ 1 := by
    simpa using Circle.neg_ne_self (1 : Circle)
  have hglue : inlPuncturedCircle (-1) = inrPuncturedCircle (-1) :=
    inlPuncturedCircle_eq_inrPuncturedCircle_of_ne_one hneg_ne
  have hbase : ∀ p : PuncturedCircle, Joined (inlPuncturedCircle (-1)) p := by
    intro p
    induction p with
    | h z =>
      rcases eq_inlCircle_or_eq_inrCircle z with hz | hz
      · rw [hz]
        exact (PathConnectedSpace.joined (-1) (radialToCircle z)).map
          inlPuncturedCircle.continuous
      · rw [hz]
        change Joined (inlPuncturedCircle (-1)) (inrPuncturedCircle (radialToCircle z))
        rw [hglue]
        exact (PathConnectedSpace.joined (-1) (radialToCircle z)).map
          inrPuncturedCircle.continuous
  exact {
    nonempty := inferInstance
    joined := fun p q ↦ (hbase p).symm.trans (hbase q)
  }

/-- `PuncturedCircle` is a connected topological space. -/
instance instConnectedSpacePuncturedCircle : ConnectedSpace PuncturedCircle :=
  inferInstance

/-- The two conflict points $[1]$ and $[2]$ are distinct elements of `PuncturedCircle`. -/
theorem conflictOne_ne_conflictTwo : conflictOne ≠ conflictTwo := by
  intro h
  rw [conflictOne_def, conflictTwo_def, puncturedCircleMk_eq_iff, puncturedCircleSetoid_r_iff] at h
  rcases h with h | ⟨_, hne⟩
  · exact ptOne_ne_ptTwo h
  · exact hne radialToCircle_ptOne

/-- The conflict points `conflictOne` and `conflictTwo` in `PuncturedCircle` are neighborhood
inseparable ($R_1$): every pair of open neighborhoods of $[1]$ and $[2]$ intersects nontrivially. -/
theorem nhdsInseparable_conflictOne_conflictTwo :
    TopologicalSpace.nhdsInseparable PuncturedCircle conflictOne conflictTwo := by
  rw [TopologicalSpace.nhdsInseparable_iff_forall_isOpen]
  intro U V hUo hVo h1U h2V
  let f₁ : C(ℝ, PuncturedCircle) := inlPuncturedCircle.comp Circle.exp
  let f₂ : C(ℝ, PuncturedCircle) := inrPuncturedCircle.comp Circle.exp
  have hW : IsOpen (f₁ ⁻¹' U ∩ f₂ ⁻¹' V) :=
    (hUo.preimage f₁.continuous).inter (hVo.preimage f₂.continuous)
  have h0W : (0 : ℝ) ∈ f₁ ⁻¹' U ∩ f₂ ⁻¹' V := by
    refine ⟨?_, ?_⟩
    · change inlPuncturedCircle (Circle.exp 0) ∈ U
      rwa [Circle.exp_zero, inlPuncturedCircle_one]
    · change inrPuncturedCircle (Circle.exp 0) ∈ V
      rwa [Circle.exp_zero, inrPuncturedCircle_one]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 h0W
  let θ : ℝ := min (ε / 2) Real.pi
  have hθ_pos : 0 < θ := lt_min (half_pos hε) Real.pi_pos
  have hθ_lt : θ < 2 * Real.pi :=
    (min_le_right (ε / 2) Real.pi).trans_lt (lt_two_mul_self Real.pi_pos)
  have hθ_ball : θ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact (min_le_left (ε / 2) Real.pi).trans_lt (half_lt_self hε)
  obtain ⟨hθU, hθV⟩ := hball hθ_ball
  have hne_one : Circle.exp θ ≠ 1 :=
    circle_ne_one_iff_exists_exp_Ioo.mpr ⟨θ, ⟨hθ_pos, hθ_lt⟩, rfl⟩
  have heq : f₁ θ = f₂ θ := inlPuncturedCircle_eq_inrPuncturedCircle_of_ne_one hne_one
  exact ⟨f₁ θ, hθU, heq.symm ▸ hθV⟩

/-- The punctured circle $\mathcal{C}$ is not Hausdorff (`¬ T2Space PuncturedCircle`). -/
theorem not_t2Space_puncturedCircle : ¬ T2Space PuncturedCircle := by
  intro hT2
  exact conflictOne_ne_conflictTwo
    ((TopologicalSpace.t2Space_iff_nhdsInseparable_eq PuncturedCircle).mp hT2
      conflictOne conflictTwo nhdsInseparable_conflictOne_conflictTwo)

/-! ### 3. Hausdorff Reflection and Shape Equivalence with $S^1$ -/

/-- `radialToCircle` is constant on `puncturedCircleSetoid` equivalence classes. -/
theorem radialToCircle_eq_of_puncturedCircleSetoid {a b : TwoCircles}
    (h : puncturedCircleSetoid.r a b) : radialToCircle a = radialToCircle b := by
  rcases puncturedCircleSetoid_r_iff.mp h with rfl | ⟨hrad, _⟩
  · rfl
  · exact hrad

/-- Canonical continuous collapse $\mathcal{C} \to S^1$ induced by radial projection, identifying
the two conflict points `conflictOne` and `conflictTwo` at $1 \in S^1$. -/
def puncturedCircleToCircle : C(PuncturedCircle, Circle) where
  toFun := Quotient.lift (s := puncturedCircleSetoid) radialToCircle
    fun _ _ ↦ radialToCircle_eq_of_puncturedCircleSetoid
  continuous_toFun := radialToCircle.continuous.quotient_lift
    fun _ _ ↦ radialToCircle_eq_of_puncturedCircleSetoid

/-- Explicit equational unfolding of `puncturedCircleToCircle`. -/
lemma puncturedCircleToCircle_def (p : PuncturedCircle) :
    puncturedCircleToCircle p =
      Quotient.lift (s := puncturedCircleSetoid) radialToCircle
        (fun _ _ ↦ radialToCircle_eq_of_puncturedCircleSetoid) p := by
  rfl

@[simp, grind =]
theorem puncturedCircleToCircle_mk (z : TwoCircles) :
    puncturedCircleToCircle (puncturedCircleMk z) = radialToCircle z := by
  rfl

@[simp, grind =]
theorem puncturedCircleToCircle_comp_mk :
    puncturedCircleToCircle.comp puncturedCircleMk = radialToCircle := by
  rfl

@[simp, grind =]
theorem puncturedCircleToCircle_inlPuncturedCircle (u : Circle) :
    puncturedCircleToCircle (inlPuncturedCircle u) = u :=
  radialToCircle_inlCircle u

@[simp, grind =]
theorem puncturedCircleToCircle_inrPuncturedCircle (u : Circle) :
    puncturedCircleToCircle (inrPuncturedCircle u) = u :=
  radialToCircle_inrCircle u

@[simp, grind =]
theorem puncturedCircleToCircle_comp_inlPuncturedCircle :
    puncturedCircleToCircle.comp inlPuncturedCircle = ContinuousMap.id Circle :=
  ContinuousMap.ext puncturedCircleToCircle_inlPuncturedCircle

@[simp, grind =]
theorem puncturedCircleToCircle_conflictOne : puncturedCircleToCircle conflictOne = 1 :=
  radialToCircle_ptOne

@[simp, grind =]
theorem puncturedCircleToCircle_conflictTwo : puncturedCircleToCircle conflictTwo = 1 :=
  radialToCircle_ptTwo

/-- `puncturedCircleToCircle` is a topological quotient map, admitting `inlPuncturedCircle` as a
continuous section. -/
theorem isQuotientMap_puncturedCircleToCircle : Topology.IsQuotientMap puncturedCircleToCircle :=
  Topology.IsQuotientMap.of_inverse inlPuncturedCircle.continuous
    puncturedCircleToCircle.continuous puncturedCircleToCircle_inlPuncturedCircle

/-- Away from $1 \in S^1$, `inlPuncturedCircle` inverts `puncturedCircleToCircle`. -/
theorem eq_inlPuncturedCircle_of_toCircle_ne_one {p : PuncturedCircle}
    (h : puncturedCircleToCircle p ≠ 1) :
    p = inlPuncturedCircle (puncturedCircleToCircle p) := by
  induction p with
  | h z =>
    rw [puncturedCircleToCircle_mk] at h ⊢
    rcases eq_inlCircle_or_eq_inrCircle z with hz | hz
    · exact congrArg puncturedCircleMk hz
    · exact (congrArg puncturedCircleMk hz).trans
        (inlPuncturedCircle_eq_inrPuncturedCircle_of_ne_one h).symm

/-- The fiber of `puncturedCircleToCircle` over $1 \in S^1$ consists solely of `conflictOne` and
`conflictTwo`. -/
theorem eq_conflictOne_or_eq_conflictTwo_of_toCircle_eq_one {p : PuncturedCircle}
    (h : puncturedCircleToCircle p = 1) :
    p = conflictOne ∨ p = conflictTwo := by
  induction p with
  | h z =>
    rw [puncturedCircleToCircle_mk] at h
    rcases eq_inlCircle_or_eq_inrCircle z with hz | hz
    · left
      rw [h] at hz
      exact congrArg puncturedCircleMk hz
    · right
      rw [h, inrCircle_one] at hz
      exact congrArg puncturedCircleMk hz

/-- Exact fiber characterization of `puncturedCircleToCircle`: two points of $\mathcal{C}$ map to
the same element of $S^1$ iff they are equal or form the unordered pair `{conflictOne,
conflictTwo}`. -/
theorem puncturedCircleToCircle_eq_iff {p q : PuncturedCircle} :
    puncturedCircleToCircle p = puncturedCircleToCircle q ↔
      p = q ∨ (p = conflictOne ∧ q = conflictTwo) ∨ (p = conflictTwo ∧ q = conflictOne) := by
  refine ⟨fun hpq ↦ ?_, ?_⟩
  · by_cases h1 : puncturedCircleToCircle p = 1
    · have hq1 : puncturedCircleToCircle q = 1 := hpq.symm.trans h1
      rcases eq_conflictOne_or_eq_conflictTwo_of_toCircle_eq_one h1 with rfl | rfl <;>
        rcases eq_conflictOne_or_eq_conflictTwo_of_toCircle_eq_one hq1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl
    · have hq1 : puncturedCircleToCircle q ≠ 1 := hpq ▸ h1
      exact Or.inl <| (eq_inlPuncturedCircle_of_toCircle_ne_one h1).trans <|
        (congrArg inlPuncturedCircle hpq).trans
          (eq_inlPuncturedCircle_of_toCircle_ne_one hq1).symm
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- Any two points of `PuncturedCircle` with the same image in `Circle` belong to the same
`hausdorffSetoid` equivalence class. -/
theorem hausdorffSetoid_of_puncturedCircleToCircle_eq {p q : PuncturedCircle}
    (h : puncturedCircleToCircle p = puncturedCircleToCircle q) :
    (TopologicalSpace.hausdorffSetoid PuncturedCircle).r p q := by
  rcases puncturedCircleToCircle_eq_iff.mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (TopologicalSpace.hausdorffSetoid PuncturedCircle).refl _
  · exact nhdsInseparable_conflictOne_conflictTwo.hausdorffSetoid
  · exact (TopologicalSpace.nhdsInseparable_symm
      nhdsInseparable_conflictOne_conflictTwo).hausdorffSetoid

/-- Two points of `PuncturedCircle` are identified in `hausdorffSetoid PuncturedCircle` if and only
if they have the same radial projection in `Circle`. -/
theorem hausdorffSetoid_puncturedCircle_r_iff {p q : PuncturedCircle} :
    (TopologicalSpace.hausdorffSetoid PuncturedCircle).r p q ↔
      puncturedCircleToCircle p = puncturedCircleToCircle q :=
  ⟨fun h ↦ TopologicalSpace.hausdorffSetoid_apply_eq h puncturedCircleToCircle,
    hausdorffSetoid_of_puncturedCircleToCircle_eq⟩

/-- The conflict points `conflictOne` and `conflictTwo` become equal in the Hausdorff reflection of
`PuncturedCircle`. -/
@[simp, grind =]
theorem hausdorffReflection_mk_conflictOne_eq_conflictTwo :
    TopologicalSpace.HausdorffReflection.mk PuncturedCircle conflictOne =
      TopologicalSpace.HausdorffReflection.mk PuncturedCircle conflictTwo :=
  TopologicalSpace.HausdorffReflection.mk_eq_mk_iff.mpr
    nhdsInseparable_conflictOne_conflictTwo.hausdorffSetoid

/-- Canonical homeomorphism $\mathcal{C}_H \simeq_t S^1$ identifying the Hausdorff reflection of the
punctured circle with `Circle` by collapsing the two conflict points. -/
def puncturedCircleHausdorffReflectionHomeomorph :
    TopologicalSpace.HausdorffReflection PuncturedCircle ≃ₜ Circle :=
  TopologicalSpace.HausdorffReflection.homeomorphOfQuotientMap
    isQuotientMap_puncturedCircleToCircle
    fun _ _ ↦ hausdorffSetoid_of_puncturedCircleToCircle_eq

@[simp, grind =]
theorem puncturedCircleHausdorffReflectionHomeomorph_mk (p : PuncturedCircle) :
    puncturedCircleHausdorffReflectionHomeomorph
        (TopologicalSpace.HausdorffReflection.mk PuncturedCircle p) =
      puncturedCircleToCircle p :=
  TopologicalSpace.HausdorffReflection.homeomorphOfQuotientMap_apply_mk
    isQuotientMap_puncturedCircleToCircle
    (fun _ _ ↦ hausdorffSetoid_of_puncturedCircleToCircle_eq) p

@[simp, grind =]
theorem puncturedCircleHausdorffReflectionHomeomorph_symm_apply (u : Circle) :
    puncturedCircleHausdorffReflectionHomeomorph.symm u =
      TopologicalSpace.HausdorffReflection.mk PuncturedCircle (inlPuncturedCircle u) := by
  have key :=
    TopologicalSpace.HausdorffReflection.homeomorphOfQuotientMap_symm_apply_apply_mk
      isQuotientMap_puncturedCircleToCircle
      (fun _ _ ↦ hausdorffSetoid_of_puncturedCircleToCircle_eq) (inlPuncturedCircle u)
  rwa [puncturedCircleToCircle_inlPuncturedCircle] at key

/-- Every continuous map from `PuncturedCircle` into a Hausdorff space `Z` factors through
`puncturedCircleToCircle` via precomposition with `inlPuncturedCircle`. -/
theorem comp_inlPuncturedCircle_comp_toCircle_eq {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (g : C(PuncturedCircle, Z)) :
    (g.comp inlPuncturedCircle).comp puncturedCircleToCircle = g := by
  ext p
  change g (inlPuncturedCircle (puncturedCircleToCircle p)) = g p
  by_cases h1 : puncturedCircleToCircle p = 1
  · rw [h1, inlPuncturedCircle_one]
    rcases eq_conflictOne_or_eq_conflictTwo_of_toCircle_eq_one h1 with rfl | rfl
    · rfl
    · exact TopologicalSpace.hausdorffSetoid_apply_eq
        nhdsInseparable_conflictOne_conflictTwo.hausdorffSetoid g
  · exact congrArg g (eq_inlPuncturedCircle_of_toCircle_ne_one h1).symm

/-- The radial collapse `puncturedCircleToCircle : C(PuncturedCircle, Circle)` induces an
isomorphism in Mardešić's shape category `TopCat.ShapeCat`, factoring as the Hausdorff reflection
quotient `HausdorffReflection.mk PuncturedCircle` followed by the homeomorphism
`puncturedCircleHausdorffReflectionHomeomorph`. -/
theorem puncturedCircleToCircle_isShapeIso :
    CategoryTheory.IsIso
      (TopCat.ShapeCat.functor.map (TopCat.ofHom puncturedCircleToCircle)) := by
  have hfac :
      TopCat.ofHom puncturedCircleToCircle =
        TopCat.ofHom (TopologicalSpace.HausdorffReflection.mk PuncturedCircle) ≫
          (TopCat.isoOfHomeo puncturedCircleHausdorffReflectionHomeomorph).hom :=
    TopCat.ext fun p ↦ (puncturedCircleHausdorffReflectionHomeomorph_mk p).symm
  rw [hfac, TopCat.ShapeCat.functor.map_comp]
  have := isIso_shapeFunctor_hausdorffReflectionMk PuncturedCircle
  exact CategoryTheory.IsIso.comp_isIso

/-- Canonical shape isomorphism $\mathcal{C} \cong S^1$ in Mardešić's shape category
`TopCat.ShapeCat`, obtained by composing `hausdorffReflectionShapeIso PuncturedCircle` with
`TopCat.ShapeCat.isoOfHomeomorph puncturedCircleHausdorffReflectionHomeomorph`. -/
noncomputable def puncturedCircleShapeIsoCircle :
    TopCat.ShapeCat.of (TopCat.of PuncturedCircle) ≅
      TopCat.ShapeCat.of (TopCat.of Circle) :=
  hausdorffReflectionShapeIso PuncturedCircle ≪≫
    TopCat.ShapeCat.isoOfHomeomorph puncturedCircleHausdorffReflectionHomeomorph

@[simp, grind =]
theorem puncturedCircleShapeIsoCircle_hom :
    puncturedCircleShapeIsoCircle.hom =
      TopCat.ShapeCat.functor.map (TopCat.ofHom puncturedCircleToCircle) := by
  have hfac :
      TopCat.ofHom puncturedCircleToCircle =
        TopCat.ofHom (TopologicalSpace.HausdorffReflection.mk PuncturedCircle) ≫
          TopCat.ofHom (puncturedCircleHausdorffReflectionHomeomorph : C(_, Circle)) :=
    TopCat.ext fun p ↦ (puncturedCircleHausdorffReflectionHomeomorph_mk p).symm
  rw [hfac, TopCat.ShapeCat.functor.map_comp]
  simp [puncturedCircleShapeIsoCircle]
  rfl

@[simp, grind =]
theorem puncturedCircleShapeIsoCircle_inv :
    puncturedCircleShapeIsoCircle.inv =
      TopCat.ShapeCat.functor.map (TopCat.ofHom inlPuncturedCircle) := by
  have heq_top : TopCat.ofHom inlPuncturedCircle ≫ TopCat.ofHom puncturedCircleToCircle =
      𝟙 (TopCat.of Circle) :=
    TopCat.ext puncturedCircleToCircle_inlPuncturedCircle
  have hmap : TopCat.ShapeCat.functor.map (TopCat.ofHom inlPuncturedCircle) ≫
      TopCat.ShapeCat.functor.map (TopCat.ofHom puncturedCircleToCircle) =
      𝟙 (TopCat.ShapeCat.functor.obj (TopCat.of Circle)) := by
    rw [← TopCat.ShapeCat.functor.map_comp, heq_top, TopCat.ShapeCat.functor.map_id]
  have hh := puncturedCircleShapeIsoCircle.inv_hom_id
  rw [puncturedCircleShapeIsoCircle_hom] at hh
  have := puncturedCircleToCircle_isShapeIso
  exact (cancel_mono (TopCat.ShapeCat.functor.map (TopCat.ofHom puncturedCircleToCircle))).mp
    (hh.trans hmap.symm)

/-- Specialization of `isIso_shapeFunctor_hausdorffReflectionMk` to `PuncturedCircle`. -/
theorem hausdorffReflectionMk_puncturedCircle_isShapeIso :
    CategoryTheory.IsIso
      (TopCat.ShapeCat.functor.map
        (TopCat.ofHom (TopologicalSpace.HausdorffReflection.mk PuncturedCircle))) :=
  isIso_shapeFunctor_hausdorffReflectionMk PuncturedCircle

/-- Shape detects the nontrivial circle structure of the non-Hausdorff punctured circle
$\mathcal{C}$: `PuncturedCircle` and the one-point space `PUnit` are not isomorphic in
`TopCat.ShapeCat`. -/
theorem isEmpty_puncturedCircle_shapeIso_punit :
    IsEmpty
      (TopCat.ShapeCat.of (TopCat.of PuncturedCircle) ≅
        TopCat.ShapeCat.of (TopCat.of PUnit.{1})) :=
  ⟨fun e ↦ TopCat.ShapeCat.isEmpty_circle_iso_punit.false
    (puncturedCircleShapeIsoCircle.symm ≪≫ e)⟩

/-- Shape endomorphisms of `PuncturedCircle` are nontrivial, transferring the Brouwer–Hopf degree
nontriviality of `Circle` across `puncturedCircleShapeIsoCircle`. -/
instance instNontrivialShapeEndPuncturedCircle :
    Nontrivial
      (TopCat.ShapeCat.of (TopCat.of PuncturedCircle) ⟶
        TopCat.ShapeCat.of (TopCat.of PuncturedCircle)) :=
  (CategoryTheory.Iso.homCongr
    puncturedCircleShapeIsoCircle puncturedCircleShapeIsoCircle).nontrivial

end Papers.arxiv_2412_06942

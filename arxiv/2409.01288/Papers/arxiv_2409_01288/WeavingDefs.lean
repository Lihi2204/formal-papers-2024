module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Bhandari, "A note on weaving fusion
   frames", arXiv:2409.01288, https://arxiv.org/abs/2409.01288. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01288.FusionFrame

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Weaving Frames, Weaving Fusion Frames, and Concrete Examples

Definitions of woven subspace/weight/vector families, weaving Hilbert frames, weaving fusion
Bessel sequences, weaving fusion frames, the union Bessel bound for two fusion Bessel sequences,
and concrete positive and negative Hilbert-basis examples in `ℓ²(ℕ)` / separable Hilbert spaces.

## Main declarations

- Woven families: `weaveSubspaces`, `weaveWeights`, `weaveVectors`.
- Weaving predicates: `IsWeavingFrame`, `IsWeavingFusionBessel`, `IsWeavingFusionFrame`,
  `IsFusionBesselFamily.weave_add_bound`.
- Concrete examples: `ex1V`, `ex1W`, `isWeavingFusionFrame_ex1`,
  `ex2V`, `ex2W`, `not_isWeavingFusionFrame_ex2`.

## Source correspondence

Corresponds to Section 2.3 (Equation (4), Examples 2.1–2.2, and Remark 2.3) of Animesh Bhandari,
"A note on weaving fusion frames" (`arXiv:2409.01288v1`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2409_01288

/-! ### Woven families of subspaces, weights, and vectors -/

section WovenSubspaces

variable {𝕜 H ι : Type*} [Semiring 𝕜] [AddCommMonoid H] [Module 𝕜 H]

/-- The woven family of subspaces selecting `V i` for `i ∈ σ` and `W i` for `i ∉ σ`. -/
def weaveSubspaces (V W : ι → Submodule 𝕜 H) (σ : Set ι) (i : ι) : Submodule 𝕜 H := by
  classical
  exact if i ∈ σ then V i else W i

@[simp, grind =]
theorem weaveSubspaces_apply_of_mem (V W : ι → Submodule 𝕜 H) {σ : Set ι} {i : ι} (hi : i ∈ σ) :
    weaveSubspaces V W σ i = V i := by
  classical
  simp [weaveSubspaces, hi]

@[simp, grind =]
theorem weaveSubspaces_apply_of_notMem (V W : ι → Submodule 𝕜 H) {σ : Set ι} {i : ι} (hi : i ∉ σ) :
    weaveSubspaces V W σ i = W i := by
  classical
  simp [weaveSubspaces, hi]

@[simp]
theorem weaveSubspaces_univ (V W : ι → Submodule 𝕜 H) :
    weaveSubspaces V W Set.univ = V := by
  ext i x; simp [weaveSubspaces]

@[simp]
theorem weaveSubspaces_empty (V W : ι → Submodule 𝕜 H) :
    weaveSubspaces V W ∅ = W := by
  ext i x; simp [weaveSubspaces]

end WovenSubspaces

section WovenWeightsAndVectors

variable {H ι : Type*}

/-- The woven family of real weights selecting `v i` for `i ∈ σ` and `w i` for `i ∉ σ`. -/
def weaveWeights (v w : ι → ℝ) (σ : Set ι) (i : ι) : ℝ := by
  classical
  exact if i ∈ σ then v i else w i

@[simp, grind =]
theorem weaveWeights_apply_of_mem (v w : ι → ℝ) {σ : Set ι} {i : ι} (hi : i ∈ σ) :
    weaveWeights v w σ i = v i := by
  classical
  simp [weaveWeights, hi]

@[simp, grind =]
theorem weaveWeights_apply_of_notMem (v w : ι → ℝ) {σ : Set ι} {i : ι} (hi : i ∉ σ) :
    weaveWeights v w σ i = w i := by
  classical
  simp [weaveWeights, hi]

@[simp]
theorem weaveWeights_univ (v w : ι → ℝ) :
    weaveWeights v w Set.univ = v := by
  ext i; simp [weaveWeights]

@[simp]
theorem weaveWeights_empty (v w : ι → ℝ) :
    weaveWeights v w ∅ = w := by
  ext i; simp [weaveWeights]

/-- The woven family of vectors selecting `f i` for `i ∈ σ` and `g i` for `i ∉ σ`. -/
def weaveVectors (f g : ι → H) (σ : Set ι) (i : ι) : H := by
  classical
  exact if i ∈ σ then f i else g i

@[simp, grind =]
theorem weaveVectors_apply_of_mem (f g : ι → H) {σ : Set ι} {i : ι} (hi : i ∈ σ) :
    weaveVectors f g σ i = f i := by
  classical
  simp [weaveVectors, hi]

@[simp, grind =]
theorem weaveVectors_apply_of_notMem (f g : ι → H) {σ : Set ι} {i : ι} (hi : i ∉ σ) :
    weaveVectors f g σ i = g i := by
  classical
  simp [weaveVectors, hi]

@[simp]
theorem weaveVectors_univ (f g : ι → H) :
    weaveVectors f g Set.univ = f := by
  ext i; simp [weaveVectors]

@[simp]
theorem weaveVectors_empty (f g : ι → H) :
    weaveVectors f g ∅ = g := by
  ext i; simp [weaveVectors]

end WovenWeightsAndVectors

section OrthogonalProjectionInstance

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Orthogonal projection instance on woven subspaces `weaveSubspaces V W σ i`. -/
scoped instance instHasOrthogonalProjectionWeaveSubspaces
    (V W : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    [∀ i, (W i).HasOrthogonalProjection] (σ : Set ι) (i : ι) :
    (weaveSubspaces V W σ i).HasOrthogonalProjection := by
  dsimp [weaveSubspaces]
  split_ifs <;> infer_instance

end OrthogonalProjectionInstance

/-! ### Weaving frames, weaving fusion Bessel sequences, and weaving fusion frames -/

section WeavingPredicates

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Two families `f, g : ι → H` are `(A, B)`-weaving frames for `H` if `0 < A ≤ B` and for every
subset `σ : Set ι`, the woven family `weaveVectors f g σ` is an `(A, B)`-Hilbert frame. -/
def IsWeavingFrame (f g : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ σ : Set ι, InnerProductSpace.IsHilbertFrame 𝕜 (weaveVectors f g σ) A B

variable (𝕜) in
/-- Definitional equation for `IsWeavingFrame`. -/
theorem isWeavingFrame_def (f g : ι → H) (A B : ℝ) : IsWeavingFrame 𝕜 f g A B =
    (0 < A ∧ A ≤ B ∧ ∀ σ : Set ι, InnerProductSpace.IsHilbertFrame 𝕜 (weaveVectors f g σ) A B) :=
  rfl

/-- Characterization of `IsWeavingFrame`. -/
@[simp, grind =]
theorem isWeavingFrame_iff {f g : ι → H} {A B : ℝ} : IsWeavingFrame 𝕜 f g A B ↔
    0 < A ∧ A ≤ B ∧ ∀ σ : Set ι, InnerProductSpace.IsHilbertFrame 𝕜 (weaveVectors f g σ) A B :=
  Iff.rfl

/-- Every weaving of an `(A, B)`-weaving frame is an `(A, B)`-Hilbert frame. -/
theorem IsWeavingFrame.isHilbertFrame {f g : ι → H} {A B : ℝ}
    (h : IsWeavingFrame 𝕜 f g A B) (σ : Set ι) :
    InnerProductSpace.IsHilbertFrame 𝕜 (weaveVectors f g σ) A B := h.2.2 σ

/-- The first family of an `(A, B)`-weaving frame is an `(A, B)`-Hilbert frame. -/
theorem IsWeavingFrame.left_isHilbertFrame {f g : ι → H} {A B : ℝ}
    (h : IsWeavingFrame 𝕜 f g A B) : InnerProductSpace.IsHilbertFrame 𝕜 f A B := by
  simpa using h.isHilbertFrame Set.univ

/-- The second family of an `(A, B)`-weaving frame is an `(A, B)`-Hilbert frame. -/
theorem IsWeavingFrame.right_isHilbertFrame {f g : ι → H} {A B : ℝ}
    (h : IsWeavingFrame 𝕜 f g A B) : InnerProductSpace.IsHilbertFrame 𝕜 g A B := by
  simpa using h.isHilbertFrame ∅

variable (𝕜) in
/-- Two weighted subspace families `(V, v)` and `(W, w)` are `B`-weaving fusion Bessel sequences
if `0 ≤ B` and for every `σ : Set ι`, the woven family `(weaveSubspaces V W σ, weaveWeights v w σ)`
is a `B`-fusion Bessel sequence. -/
def IsWeavingFusionBessel (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ σ : Set ι,
    IsFusionBesselFamily 𝕜 (weaveSubspaces V W σ) (weaveWeights v w σ) B

variable (𝕜) in
/-- Definitional equation for `IsWeavingFusionBessel`. -/
theorem isWeavingFusionBessel_def (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) (B : ℝ) : IsWeavingFusionBessel 𝕜 V v W w B =
    (0 ≤ B ∧ ∀ σ : Set ι,
      IsFusionBesselFamily 𝕜 (weaveSubspaces V W σ) (weaveWeights v w σ) B) := rfl

/-- Characterization of `IsWeavingFusionBessel`. -/
@[simp, grind =]
theorem isWeavingFusionBessel_iff {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : ι → ℝ} {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {B : ℝ} : IsWeavingFusionBessel 𝕜 V v W w B ↔
    0 ≤ B ∧ ∀ σ : Set ι,
      IsFusionBesselFamily 𝕜 (weaveSubspaces V W σ) (weaveWeights v w σ) B := Iff.rfl

/-- Nonnegativity of the weaving fusion Bessel bound. -/
theorem IsWeavingFusionBessel.nonneg {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : ι → ℝ} {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {B : ℝ} (h : IsWeavingFusionBessel 𝕜 V v W w B) : 0 ≤ B := h.1

/-- Every weaving of a `B`-weaving fusion Bessel pair is a `B`-fusion Bessel sequence. -/
theorem IsWeavingFusionBessel.isFusionBesselFamily {V : ι → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {B : ℝ}
    (h : IsWeavingFusionBessel 𝕜 V v W w B) (σ : Set ι) :
    IsFusionBesselFamily 𝕜 (weaveSubspaces V W σ) (weaveWeights v w σ) B := h.2 σ

/-- The first family of a `B`-weaving fusion Bessel pair is a `B`-fusion Bessel sequence. -/
theorem IsWeavingFusionBessel.left_isFusionBesselFamily {V : ι → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {B : ℝ}
    (h : IsWeavingFusionBessel 𝕜 V v W w B) : IsFusionBesselFamily 𝕜 V v B := by
  have h0 := h.isFusionBesselFamily Set.univ
  refine isFusionBesselFamily_iff.mpr ⟨h0.nonneg, fun f ↦ ?_⟩
  simpa using h0.2 f

/-- The second family of a `B`-weaving fusion Bessel pair is a `B`-fusion Bessel sequence. -/
theorem IsWeavingFusionBessel.right_isFusionBesselFamily {V : ι → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {B : ℝ}
    (h : IsWeavingFusionBessel 𝕜 V v W w B) : IsFusionBesselFamily 𝕜 W w B := by
  have h0 := h.isFusionBesselFamily ∅
  refine isFusionBesselFamily_iff.mpr ⟨h0.nonneg, fun f ↦ ?_⟩
  simpa using h0.2 f

/-- Any `B₁`-fusion Bessel sequence `(V, v)` and `B₂`-fusion Bessel sequence `(W, w)` form a
`(B₁ + B₂)`-weaving fusion Bessel pair. -/
theorem IsFusionBesselFamily.weave_add_bound {V : ι → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {B₁ : ℝ}
    (hV : IsFusionBesselFamily 𝕜 V v B₁) {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {B₂ : ℝ}
    (hW : IsFusionBesselFamily 𝕜 W w B₂) :
    IsWeavingFusionBessel 𝕜 V v W w (B₁ + B₂) := by
  refine isWeavingFusionBessel_iff.mpr ⟨add_nonneg hV.nonneg hW.nonneg, fun σ ↦ ?_⟩
  refine isFusionBesselFamily_iff.mpr ⟨add_nonneg hV.nonneg hW.nonneg, fun f ↦ ?_⟩
  have hdom : ∀ i : ι,
      weaveWeights v w σ i ^ 2 * ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2 ≤
        v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 + w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 :=
    fun i ↦ by
      by_cases hi : i ∈ σ
      · simp only [weaveWeights_apply_of_mem _ _ hi, weaveSubspaces_apply_of_mem _ _ hi]
        exact le_add_of_nonneg_right (by positivity)
      · simp only [weaveWeights_apply_of_notMem _ _ hi, weaveSubspaces_apply_of_notMem _ _ hi]
        exact le_add_of_nonneg_left (by positivity)
  have hsum_add := (hV.summable f).add (hW.summable f)
  have hsum := hsum_add.of_nonneg_of_le (fun _ ↦ by positivity) hdom
  refine ⟨hsum, ?_⟩
  calc ∑' i : ι, weaveWeights v w σ i ^ 2 * ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2
      ≤ ∑' i : ι, (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 +
          w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) := hsum.tsum_le_tsum hdom hsum_add
    _ = (∑' i : ι, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) +
          (∑' i : ι, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) :=
        (hV.summable f).tsum_add (hW.summable f)
    _ ≤ B₁ * ‖f‖ ^ 2 + B₂ * ‖f‖ ^ 2 := add_le_add (hV.tsum_le f) (hW.tsum_le f)
    _ = (B₁ + B₂) * ‖f‖ ^ 2 := by ring

variable (𝕜) in
/-- Two weighted subspace families `(V, v)` and `(W, w)` are `(A, B)`-weaving fusion frames for `H`
if `0 < A ≤ B` and for every `σ : Set ι`, the woven family `(weaveSubspaces V W σ,
weaveWeights v w σ)` is an `(A, B)`-fusion frame for `H`. -/
def IsWeavingFusionFrame (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ σ : Set ι,
    IsFusionFrame 𝕜 (weaveSubspaces V W σ) (weaveWeights v w σ) A B

variable (𝕜) in
/-- Definitional equation for `IsWeavingFusionFrame`. -/
theorem isWeavingFusionFrame_def (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (W : ι → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) (A B : ℝ) : IsWeavingFusionFrame 𝕜 V v W w A B =
    (0 < A ∧ A ≤ B ∧ ∀ σ : Set ι,
      IsFusionFrame 𝕜 (weaveSubspaces V W σ) (weaveWeights v w σ) A B) := rfl

/-- Characterization of `IsWeavingFusionFrame`. -/
@[simp, grind =]
theorem isWeavingFusionFrame_iff {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : ι → ℝ} {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {A B : ℝ} : IsWeavingFusionFrame 𝕜 V v W w A B ↔
    0 < A ∧ A ≤ B ∧ ∀ σ : Set ι,
      IsFusionFrame 𝕜 (weaveSubspaces V W σ) (weaveWeights v w σ) A B := Iff.rfl

/-- Positivity of the lower weaving fusion frame bound. -/
theorem IsWeavingFusionFrame.pos_lower {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : ι → ℝ} {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {A B : ℝ} (h : IsWeavingFusionFrame 𝕜 V v W w A B) : 0 < A := h.1

/-- Ordering `A ≤ B` of weaving fusion frame bounds. -/
theorem IsWeavingFusionFrame.lower_le_upper {V : ι → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {A B : ℝ}
    (h : IsWeavingFusionFrame 𝕜 V v W w A B) : A ≤ B := h.2.1

/-- Positivity of the upper weaving fusion frame bound. -/
theorem IsWeavingFusionFrame.pos_upper {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : ι → ℝ} {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {A B : ℝ} (h : IsWeavingFusionFrame 𝕜 V v W w A B) : 0 < B :=
  h.1.trans_le h.2.1

/-- Every weaving of an `(A, B)`-weaving fusion frame is an `(A, B)`-fusion frame. -/
theorem IsWeavingFusionFrame.isFusionFrame {V : ι → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {A B : ℝ}
    (h : IsWeavingFusionFrame 𝕜 V v W w A B) (σ : Set ι) :
    IsFusionFrame 𝕜 (weaveSubspaces V W σ) (weaveWeights v w σ) A B := h.2.2 σ

/-- The first family of an `(A, B)`-weaving fusion frame is an `(A, B)`-fusion frame. -/
theorem IsWeavingFusionFrame.left_isFusionFrame {V : ι → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {A B : ℝ}
    (h : IsWeavingFusionFrame 𝕜 V v W w A B) : IsFusionFrame 𝕜 V v A B := by
  have h0 := h.isFusionFrame Set.univ
  refine isFusionFrame_iff.mpr ⟨h0.pos_lower, h0.lower_le_upper, fun f ↦ ?_⟩
  simpa using h0.2.2 f

/-- The second family of an `(A, B)`-weaving fusion frame is an `(A, B)`-fusion frame. -/
theorem IsWeavingFusionFrame.right_isFusionFrame {V : ι → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {A B : ℝ}
    (h : IsWeavingFusionFrame 𝕜 V v W w A B) : IsFusionFrame 𝕜 W w A B := by
  have h0 := h.isFusionFrame ∅
  refine isFusionFrame_iff.mpr ⟨h0.pos_lower, h0.lower_le_upper, fun f ↦ ?_⟩
  simpa using h0.2.2 f

/-- Every `(A, B)`-weaving fusion frame is a `B`-weaving fusion Bessel pair. -/
theorem IsWeavingFusionFrame.isWeavingFusionBessel {V : ι → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {A B : ℝ}
    (h : IsWeavingFusionFrame 𝕜 V v W w A B) : IsWeavingFusionBessel 𝕜 V v W w B :=
  ⟨h.pos_upper.le, fun σ ↦ (h.isFusionFrame σ).isFusionBesselFamily⟩

end WeavingPredicates

/-! ### Concrete Hilbert-basis example and non-example (Section 2.3) -/

section ConcreteExamples

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma starProjection_span_singleton_of_unit {u : H} (hu : ‖u‖ = 1) (f : H) :
    have : (Submodule.span 𝕜 ({u} : Set H)).HasOrthogonalProjection :=
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({u} : Set H)) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
      inferInstance
    (Submodule.span 𝕜 ({u} : Set H)).starProjection f = ⟪u, f⟫_𝕜 • u := by
  have : (Submodule.span 𝕜 ({u} : Set H)).HasOrthogonalProjection :=
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({u} : Set H)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    inferInstance
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))) fun w hw ↦ ?_
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  have hu2 : ⟪u, u⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right, hu2, mul_one,
    ← inner_conj_symm u f, starRingEnd_self_apply]
  ring

omit [CompleteSpace H] in
private lemma starProjection_span_pair_of_orthonormal {u v : H}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_𝕜 = 0) (f : H) :
    have : (Submodule.span 𝕜 ({u, v} : Set H)).HasOrthogonalProjection :=
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({u, v} : Set H)) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
      inferInstance
    (Submodule.span 𝕜 ({u, v} : Set H)).starProjection f = ⟪u, f⟫_𝕜 • u + ⟪v, f⟫_𝕜 • v := by
  have : (Submodule.span 𝕜 ({u, v} : Set H)).HasOrthogonalProjection :=
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({u, v} : Set H)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    inferInstance
  have hmem : ⟪u, f⟫_𝕜 • u + ⟪v, f⟫_𝕜 • v ∈ Submodule.span 𝕜 ({u, v} : Set H) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  rw [Submodule.mem_span_pair] at hw
  rcases hw with ⟨a, b, rfl⟩
  have hu2 : ⟪u, u⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hv2 : ⟪v, v⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hvu : ⟪v, u⟫_𝕜 = 0 := inner_eq_zero_symm.mp huv
  simp only [inner_sub_left, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hu2, hv2, huv, hvu, mul_one, mul_zero, add_zero, zero_add, ← inner_conj_symm u f,
    ← inner_conj_symm v f, starRingEnd_self_apply]
  ring

omit [CompleteSpace H] in
private lemma norm_add_sq_of_inner_zero {x y : H} (hxy : ⟪x, y⟫_𝕜 = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  refine RCLike.ofReal_injective (K := 𝕜) ?_
  have hyx : ⟪y, x⟫_𝕜 = 0 := inner_eq_zero_symm.mp hxy
  rw [RCLike.ofReal_add, RCLike.ofReal_pow, RCLike.ofReal_pow, RCLike.ofReal_pow,
    ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
    inner_add_left, inner_add_right, inner_add_right, hxy, hyx, add_zero, zero_add]

/-- Subspace family `V_n = span {e_n}` for Example 2.1. -/
def ex1V (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) : Submodule 𝕜 H :=
  Submodule.span 𝕜 {e n}

/-- Subspace family `W_n = span {e_n, e_{n+1}}` for Example 2.1. -/
def ex1W (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) : Submodule 𝕜 H :=
  Submodule.span 𝕜 {e n, e (n + 1)}

omit [CompleteSpace H] in
/-- Example 2.1: for an orthonormal basis `{e_n}_{n ∈ ℕ}` of `H`, `{(span {e_n}, 1)}` and
`{(span {e_n, e_{n+1}}, 1)}` are `(1, 2)`-weaving fusion frames for `H`. -/
theorem isWeavingFusionFrame_ex1 (e : HilbertBasis ℕ 𝕜 H) :
    have : ∀ n, (ex1V e n).HasOrthogonalProjection := fun n ↦
      have : FiniteDimensional 𝕜 (ex1V e n) := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
      inferInstance
    have : ∀ n, (ex1W e n).HasOrthogonalProjection := fun n ↦
      have : FiniteDimensional 𝕜 (ex1W e n) := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
      inferInstance
    IsWeavingFusionFrame 𝕜 (ex1V e) (fun _ ↦ 1) (ex1W e) (fun _ ↦ 1) 1 2 := by
  have : ∀ n, (ex1V e n).HasOrthogonalProjection := fun n ↦
    have : FiniteDimensional 𝕜 (ex1V e n) := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    inferInstance
  have : ∀ n, (ex1W e n).HasOrthogonalProjection := fun n ↦
    have : FiniteDimensional 𝕜 (ex1W e n) := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    inferInstance
  refine isWeavingFusionFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun σ ↦ ?_⟩
  refine isFusionFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun f ↦ ?_⟩
  have hV_norm : ∀ n : ℕ, ‖(ex1V e n).starProjection f‖ ^ 2 = ‖⟪e n, f⟫_𝕜‖ ^ 2 := fun n ↦ by
    have hproj : (ex1V e n).starProjection f = ⟪e n, f⟫_𝕜 • e n :=
      starProjection_span_singleton_of_unit (𝕜 := 𝕜) (e.orthonormal.1 n) f
    rw [hproj, norm_smul, e.orthonormal.1 n, mul_one]
  have hW_norm : ∀ n : ℕ,
      ‖(ex1W e n).starProjection f‖ ^ 2 = ‖⟪e n, f⟫_𝕜‖ ^ 2 + ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2 := fun n ↦ by
    have horth : ⟪e n, e (n + 1)⟫_𝕜 = 0 := e.orthonormal.2 (Nat.ne_of_lt (Nat.lt_succ_self n))
    have hproj : (ex1W e n).starProjection f =
        ⟪e n, f⟫_𝕜 • e n + ⟪e (n + 1), f⟫_𝕜 • e (n + 1) :=
      starProjection_span_pair_of_orthonormal (𝕜 := 𝕜)
        (e.orthonormal.1 n) (e.orthonormal.1 (n + 1)) horth f
    rw [hproj]
    have horth_terms : ⟪⟪e n, f⟫_𝕜 • e n, ⟪e (n + 1), f⟫_𝕜 • e (n + 1)⟫_𝕜 = 0 := by
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    rw [norm_add_sq_of_inner_zero (𝕜 := 𝕜) horth_terms, norm_smul, norm_smul,
      e.orthonormal.1 n, e.orthonormal.1 (n + 1), mul_one, mul_one]
  have hp := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp e.isParsevalFrame)).2.2 f
  have hsum0 : Summable (fun n : ℕ ↦ ‖⟪e n, f⟫_𝕜‖ ^ 2) := hp.1
  have htsum0 : (∑' n : ℕ, ‖⟪e n, f⟫_𝕜‖ ^ 2) = ‖f‖ ^ 2 :=
    le_antisymm (by simpa using hp.2.2) (by simpa using hp.2.1)
  have hsum1 : Summable (fun n : ℕ ↦ ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2) :=
    hsum0.comp_injective (add_left_injective 1)
  have htsum1_le : (∑' n : ℕ, ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2) ≤ ‖f‖ ^ 2 := by
    rw [← htsum0]
    exact hsum1.tsum_le_of_sum_le fun s ↦ by
      simpa [Function.comp_def] using
        hsum0.sum_le_tsum (s.map ⟨(· + 1), add_left_injective 1⟩) fun _ _ ↦ sq_nonneg _
  have hlow_pt : ∀ n : ℕ,
      ‖⟪e n, f⟫_𝕜‖ ^ 2 ≤
        weaveWeights (fun _ ↦ 1) (fun _ ↦ 1) σ n ^ 2 *
          ‖(weaveSubspaces (ex1V e) (ex1W e) σ n).starProjection f‖ ^ 2 := fun n ↦ by
    by_cases hn : n ∈ σ
    · simp only [weaveWeights_apply_of_mem _ _ hn, weaveSubspaces_apply_of_mem _ _ hn, one_pow,
        one_mul, hV_norm]
      exact le_rfl
    · simp only [weaveWeights_apply_of_notMem _ _ hn, weaveSubspaces_apply_of_notMem _ _ hn,
        one_pow, one_mul, hW_norm]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hupp_pt : ∀ n : ℕ,
      weaveWeights (fun _ ↦ 1) (fun _ ↦ 1) σ n ^ 2 *
          ‖(weaveSubspaces (ex1V e) (ex1W e) σ n).starProjection f‖ ^ 2 ≤
        ‖⟪e n, f⟫_𝕜‖ ^ 2 + ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2 := fun n ↦ by
    by_cases hn : n ∈ σ
    · simp only [weaveWeights_apply_of_mem _ _ hn, weaveSubspaces_apply_of_mem _ _ hn, one_pow,
        one_mul, hV_norm]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · simp only [weaveWeights_apply_of_notMem _ _ hn, weaveSubspaces_apply_of_notMem _ _ hn,
        one_pow, one_mul, hW_norm]
      exact le_rfl
  have hsum_dom := hsum0.add hsum1
  have hsum := hsum_dom.of_nonneg_of_le (fun _ ↦ by positivity) hupp_pt
  refine ⟨hsum, ?_, ?_⟩
  · calc 1 * ‖f‖ ^ 2 = ∑' n : ℕ, ‖⟪e n, f⟫_𝕜‖ ^ 2 := by rw [one_mul, htsum0]
      _ ≤ ∑' n : ℕ, weaveWeights (fun _ ↦ 1) (fun _ ↦ 1) σ n ^ 2 *
            ‖(weaveSubspaces (ex1V e) (ex1W e) σ n).starProjection f‖ ^ 2 :=
          hsum0.tsum_le_tsum hlow_pt hsum
  · calc ∑' n : ℕ, weaveWeights (fun _ ↦ 1) (fun _ ↦ 1) σ n ^ 2 *
            ‖(weaveSubspaces (ex1V e) (ex1W e) σ n).starProjection f‖ ^ 2
        ≤ ∑' n : ℕ, (‖⟪e n, f⟫_𝕜‖ ^ 2 + ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2) :=
          hsum.tsum_le_tsum hupp_pt hsum_dom
      _ = (∑' n : ℕ, ‖⟪e n, f⟫_𝕜‖ ^ 2) + (∑' n : ℕ, ‖⟪e (n + 1), f⟫_𝕜‖ ^ 2) :=
          hsum0.tsum_add hsum1
      _ ≤ ‖f‖ ^ 2 + ‖f‖ ^ 2 := add_le_add htsum0.le htsum1_le
      _ = 2 * ‖f‖ ^ 2 := by ring

/-- Subspace family `V_n = span {e_n}` for Example 2.2. -/
def ex2V (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) : Submodule 𝕜 H :=
  Submodule.span 𝕜 {e n}

/-- Swapped subspace family `W_0 = span {e_1}`, `W_1 = span {e_0}`, `W_n = span {e_n}` (`n ≥ 2`)
for Example 2.2. -/
def ex2W (e : HilbertBasis ℕ 𝕜 H) : ℕ → Submodule 𝕜 H
  | 0 => Submodule.span 𝕜 {e 1}
  | 1 => Submodule.span 𝕜 {e 0}
  | n + 2 => Submodule.span 𝕜 {e (n + 2)}

omit [CompleteSpace H] in
/-- Example 2.2 (non-example): swapping the first two subspaces of an orthonormal basis yields
two fusion frames that are not weaving fusion frames for any bounds `A, B`. -/
theorem not_isWeavingFusionFrame_ex2 (e : HilbertBasis ℕ 𝕜 H) (A B : ℝ) :
    have : ∀ n, (ex2V e n).HasOrthogonalProjection := fun n ↦
      have : FiniteDimensional 𝕜 (ex2V e n) := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
      inferInstance
    have : ∀ n, (ex2W e n).HasOrthogonalProjection := fun n ↦ match n with
      | 0 => by
        dsimp [ex2W]
        have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({e 1} : Set H)) :=
          FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
        infer_instance
      | 1 => by
        dsimp [ex2W]
        have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({e 0} : Set H)) :=
          FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
        infer_instance
      | m + 2 => by
        dsimp [ex2W]
        have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({e (m + 2)} : Set H)) :=
          FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
        infer_instance
    ¬ IsWeavingFusionFrame 𝕜 (ex2V e) (fun _ ↦ 1) (ex2W e) (fun _ ↦ 1) A B := by
  have : ∀ n, (ex2V e n).HasOrthogonalProjection := fun n ↦
    have : FiniteDimensional 𝕜 (ex2V e n) := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    inferInstance
  have : ∀ n, (ex2W e n).HasOrthogonalProjection := fun n ↦ match n with
    | 0 => by
      dsimp [ex2W]
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({e 1} : Set H)) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
      infer_instance
    | 1 => by
      dsimp [ex2W]
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({e 0} : Set H)) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
      infer_instance
    | m + 2 => by
      dsimp [ex2W]
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({e (m + 2)} : Set H)) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
      infer_instance
  intro _ _ hw
  let σ : Set ℕ := ({1} : Set ℕ)ᶜ
  have hlow := ((hw.isFusionFrame σ).2.2 (e 1)).2.1
  have hterm : ∀ n : ℕ,
      weaveWeights (fun _ ↦ 1) (fun _ ↦ 1) σ n ^ 2 *
        ‖(weaveSubspaces (ex2V e) (ex2W e) σ n).starProjection (e 1)‖ ^ 2 = 0 := fun n ↦ by
    by_cases hn : n = 1
    · subst hn
      have hnot : (1 : ℕ) ∉ σ := by simp [σ]
      simp only [weaveWeights_apply_of_notMem _ _ hnot, weaveSubspaces_apply_of_notMem _ _ hnot]
      have hproj : (ex2W e 1).starProjection (e 1) = ⟪e 0, e 1⟫_𝕜 • e 0 :=
        starProjection_span_singleton_of_unit (𝕜 := 𝕜) (e.orthonormal.1 0) (e 1)
      rw [hproj, e.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), zero_smul, norm_zero]
      ring
    · have hmem : n ∈ σ := by simpa [σ] using hn
      simp only [weaveWeights_apply_of_mem _ _ hmem, weaveSubspaces_apply_of_mem _ _ hmem]
      have hproj : (ex2V e n).starProjection (e 1) = ⟪e n, e 1⟫_𝕜 • e n :=
        starProjection_span_singleton_of_unit (𝕜 := 𝕜) (e.orthonormal.1 n) (e 1)
      rw [hproj, e.orthonormal.2 hn, zero_smul, norm_zero]
      ring
  simp only [hterm, tsum_zero, e.orthonormal.1 1, one_pow, mul_one] at hlow
  linarith [hw.pos_lower]

end ConcreteExamples

end Papers.arxiv_2409_01288

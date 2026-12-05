module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Bhandari, "A note on weaving fusion
   frames", arXiv:2409.01288, https://arxiv.org/abs/2409.01288. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Fusion Frames, Hilbert Direct Sums, and Fusion Frame Operators

Foundational theory of weighted closed-subspace families, fusion Bessel sequences, fusion frames,
their associated `ℓ²` Hilbert direct sums, synthesis/analysis/fusion frame operators, reconstruction
formula, and operator characterizations in Hilbert spaces over `𝕜` (`[RCLike 𝕜]`).

## Main declarations

- Predicates: `IsFusionBesselFamily`, `IsFusionFrame`, `IsFusionBesselFamily.mono`,
  `IsFusionFrame.isFusionBesselFamily`,
  `IsFusionFrame.eq_zero_of_forall_smul_starProjection_eq_zero`.
- Hilbert direct sums: `FusionDirectSum`, `AmbientDirectSum`, `directSumIncl`,
  `directSumSubmodule`, `mem_orthogonal_directSumSubmodule_iff`.
- Operators & reconstruction: `IsFusionBesselFamily.analysisCLM`,
  `IsFusionBesselFamily.synthesisCLM`, `IsFusionBesselFamily.ambientSynthesisCLM`,
  `IsFusionBesselFamily.frameCLM`, `IsFusionFrame.frameEquiv`,
  `IsFusionFrame.hasSum_reconstruction`,
  `IsFusionBesselFamily.exists_isFusionFrame_iff_surjective_synthesisCLM`.

## Source correspondence

Corresponds to Section 2.2 (Equations (2)–(3)) of Animesh Bhandari, "A note on weaving fusion
frames" (`arXiv:2409.01288v1`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2409_01288

/-! ### Fusion Bessel sequences and fusion frames -/

section FusionDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A weighted family `(W, w)` of subspaces with orthogonal projections is a `B`-fusion Bessel
sequence if `0 ≤ B` and `∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 ≤ B * ‖f‖ ^ 2` for all
`f : H`. -/
def IsFusionBesselFamily (W : ι → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ f : H, Summable (fun i ↦ w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
    (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsFusionBesselFamily`. -/
theorem isFusionBesselFamily_def (W : ι → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) (B : ℝ) : IsFusionBesselFamily 𝕜 W w B =
    (0 ≤ B ∧ ∀ f : H, Summable (fun i ↦ w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
      (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2) := rfl

/-- Characterization of `IsFusionBesselFamily`. -/
@[simp, grind =]
theorem isFusionBesselFamily_iff {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {B : ℝ} : IsFusionBesselFamily 𝕜 W w B ↔
    0 ≤ B ∧ ∀ f : H, Summable (fun i ↦ w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
      (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- Nonnegativity of the fusion Bessel bound `B`. -/
theorem IsFusionBesselFamily.nonneg {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {B : ℝ} (hW : IsFusionBesselFamily 𝕜 W w B) : 0 ≤ B := hW.1

/-- Summability of weighted projection energies for a fusion Bessel sequence. -/
theorem IsFusionBesselFamily.summable {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {B : ℝ} (hW : IsFusionBesselFamily 𝕜 W w B) (f : H) :
    Summable (fun i ↦ w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) := (hW.2 f).1

/-- Upper bound on the sum of weighted projection energies for a fusion Bessel sequence. -/
theorem IsFusionBesselFamily.tsum_le {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {B : ℝ} (hW : IsFusionBesselFamily 𝕜 W w B) (f : H) :
    (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := (hW.2 f).2

/-- Monotonicity of the fusion Bessel bound `B`. -/
theorem IsFusionBesselFamily.mono {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {B B' : ℝ} (hW : IsFusionBesselFamily 𝕜 W w B) (hBB' : B ≤ B') :
    IsFusionBesselFamily 𝕜 W w B' :=
  ⟨hW.nonneg.trans hBB', fun f ↦
    ⟨hW.summable f, (hW.tsum_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

variable (𝕜) in
/-- A weighted family `(W, w)` of subspaces with orthogonal projections is an `(A, B)`-fusion
frame for `H` if `0 < A ≤ B` and `A * ‖f‖ ^ 2 ≤ ∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 ≤ B *
‖f‖ ^ 2` for all `f : H`. -/
def IsFusionFrame (W : ι → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : H, Summable (fun i ↦ w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
    A * ‖f‖ ^ 2 ≤ (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
      (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsFusionFrame`. -/
theorem isFusionFrame_def (W : ι → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) (A B : ℝ) : IsFusionFrame 𝕜 W w A B =
    (0 < A ∧ A ≤ B ∧ ∀ f : H, Summable (fun i ↦ w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
        (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2) := rfl

/-- Characterization of `IsFusionFrame`. -/
@[simp, grind =]
theorem isFusionFrame_iff {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {A B : ℝ} : IsFusionFrame 𝕜 W w A B ↔
    0 < A ∧ A ≤ B ∧ ∀ f : H, Summable (fun i ↦ w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
        (∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- Positivity of the lower fusion frame bound. -/
theorem IsFusionFrame.pos_lower {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {A B : ℝ} (hf : IsFusionFrame 𝕜 W w A B) : 0 < A := hf.1

/-- Ordering `A ≤ B` of fusion frame bounds. -/
theorem IsFusionFrame.lower_le_upper {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {A B : ℝ} (hf : IsFusionFrame 𝕜 W w A B) : A ≤ B := hf.2.1

/-- Positivity of the upper fusion frame bound. -/
theorem IsFusionFrame.pos_upper {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : ι → ℝ} {A B : ℝ} (hf : IsFusionFrame 𝕜 W w A B) : 0 < B := hf.1.trans_le hf.2.1

/-- Every `(A, B)`-fusion frame is a `B`-fusion Bessel sequence. -/
theorem IsFusionFrame.isFusionBesselFamily {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {A B : ℝ}
    (hf : IsFusionFrame 𝕜 W w A B) : IsFusionBesselFamily 𝕜 W w B :=
  ⟨hf.pos_upper.le, fun f ↦ ⟨(hf.2.2 f).1, (hf.2.2 f).2.2⟩⟩

/-- Completeness of a fusion frame: a vector whose weighted projections vanish at every index
must be zero. -/
theorem IsFusionFrame.eq_zero_of_forall_smul_starProjection_eq_zero {W : ι → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {A B : ℝ}
    (hf : IsFusionFrame 𝕜 W w A B) {f : H}
    (h0 : ∀ i : ι, (w i : 𝕜) • (W i).starProjection f = 0) : f = 0 := by
  have hterm : ∀ i : ι, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 = 0 := fun i ↦ by
    have hi := congrArg norm (h0 i)
    rw [norm_smul, norm_zero, RCLike.norm_ofReal, mul_eq_zero] at hi
    rcases hi with hwi | hpi
    · rw [abs_eq_zero.mp hwi]; ring
    · rw [hpi]; ring
  have hlow := (hf.2.2 f).2.1
  simp only [hterm, tsum_zero] at hlow
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hlow hf.pos_lower) (sq_nonneg _)))

end FusionDefs

/-! ### Associated `ℓ²` Hilbert direct sums -/

section DirectSums

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- The `ℓ²` Hilbert direct sum `𝓛_W^2 = (⨁_{i ∈ I} W_i)_{ℓ²}` of a family of subspaces. -/
abbrev FusionDirectSum (W : ι → Submodule 𝕜 H) : Type _ :=
  lp (fun i : ι ↦ W i) 2

/-- The ambient `ℓ²` Hilbert direct sum `𝓛_H^2 = (⨁_{i ∈ I} H)_{ℓ²}`. -/
abbrev AmbientDirectSum (ι E : Type*) [NormedAddCommGroup E] : Type _ :=
  lp (fun _ : ι ↦ E) 2

/-- Isometric embedding of `FusionDirectSum 𝕜 W` into `AmbientDirectSum ι H`. -/
def directSumIncl (W : ι → Submodule 𝕜 H) :
    FusionDirectSum 𝕜 W →ₗᵢ[𝕜] AmbientDirectSum ι H where
  toFun c := ⟨fun i ↦ (c i : H), memℓp_gen (by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
    simpa [AddSubgroupClass.coe_norm] using (lp.memℓp c).summable hpos)⟩
  map_add' c₁ c₂ := by ext i; rfl
  map_smul' a c := by ext i; rfl
  norm_map' c := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
    refine (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hpos.ne').mp ?_
    rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
    simp

@[simp, grind =]
theorem directSumIncl_apply (W : ι → Submodule 𝕜 H) (c : FusionDirectSum 𝕜 W) (i : ι) :
    (directSumIncl W c : ι → H) i = (c i : H) := rfl

variable (𝕜) in
/-- The closed submodule of `AmbientDirectSum ι H` consisting of sequences with `i`-th entry
in `W i` for all `i : ι`. -/
def directSumSubmodule (W : ι → Submodule 𝕜 H) : Submodule 𝕜 (AmbientDirectSum ι H) where
  carrier := {f | ∀ i : ι, f i ∈ W i}
  add_mem' hf hg i := (W i).add_mem (hf i) (hg i)
  zero_mem' i := (W i).zero_mem
  smul_mem' a _ hf i := (W i).smul_mem a (hf i)

/-- Membership characterization for `directSumSubmodule`. -/
@[simp, grind =]
theorem mem_directSumSubmodule_iff {W : ι → Submodule 𝕜 H} {f : AmbientDirectSum ι H} :
    f ∈ directSumSubmodule 𝕜 W ↔ ∀ i : ι, f i ∈ W i := Iff.rfl

/-- Range of `directSumIncl W` equals `directSumSubmodule 𝕜 W`. -/
theorem range_directSumIncl (W : ι → Submodule 𝕜 H) :
    LinearMap.range (directSumIncl W).toLinearMap = directSumSubmodule 𝕜 W := by
  ext f
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, mem_directSumSubmodule_iff]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨c, rfl⟩ i
    exact (c i).2
  · have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
    refine ⟨⟨fun i ↦ ⟨f i, hf i⟩, memℓp_gen (by simpa using (lp.memℓp f).summable hpos)⟩, ?_⟩
    ext i; rfl

/-- Orthogonal complement characterization in `AmbientDirectSum ι H`: a sequence `f` lies in
`(directSumSubmodule 𝕜 W)ᗮ` iff `f i ∈ (W i)ᗮ` for every `i : ι`. -/
theorem mem_orthogonal_directSumSubmodule_iff {W : ι → Submodule 𝕜 H}
    {f : AmbientDirectSum ι H} :
    f ∈ (directSumSubmodule 𝕜 W)ᗮ ↔ ∀ i : ι, f i ∈ (W i)ᗮ := by
  classical
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i y hy ↦ ?_, fun h g hg ↦ ?_⟩
  · have hmem : (lp.single 2 i y : AmbientDirectSum ι H) ∈ directSumSubmodule 𝕜 W := fun j ↦ by
      by_cases hij : j = i
      · subst hij; simpa using hy
      · simp [lp.single_apply, hij]
    have h0 := h (lp.single 2 i y) hmem
    simpa [lp.inner_single_left] using h0
  · change ∑' i : ι, ⟪g i, f i⟫_𝕜 = 0
    have h0 : ∀ i : ι, ⟪g i, f i⟫_𝕜 = 0 := fun i ↦ h i (g i) (hg i)
    simp [h0]

/-- Coordinatewise action of `directSumIncl W` on `lp.single 2 i y`. -/
theorem directSumIncl_single [DecidableEq ι] (W : ι → Submodule 𝕜 H) (i : ι) (y : W i) :
    directSumIncl W (lp.single 2 i y) = (lp.single 2 i (y : H) : AmbientDirectSum ι H) := by
  ext j
  by_cases hij : j = i
  · subst hij; simp
  · simp [lp.single_apply, hij]

/-- Orthogonal projection onto `directSumSubmodule 𝕜 W` acts coordinatewise by
`(W i).starProjection` when each `W i` is complete in `H`. -/
theorem starProjection_directSumSubmodule_apply (W : ι → Submodule 𝕜 H)
    [∀ i, CompleteSpace (W i)] (f : AmbientDirectSum ι H) (i : ι) :
    have : CompleteSpace (directSumSubmodule 𝕜 W) := by
      rw [← range_directSumIncl]
      exact (directSumIncl W).isometry.isUniformEmbedding.isComplete_range.completeSpace_coe
    ((directSumSubmodule 𝕜 W).starProjection f : ι → H) i = (W i).starProjection (f i) := by
  classical
  have : CompleteSpace (directSumSubmodule 𝕜 W) := by
    rw [← range_directSumIncl]
    exact (directSumIncl W).isometry.isUniformEmbedding.isComplete_range.completeSpace_coe
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
  let p : FusionDirectSum 𝕜 W := ⟨fun j ↦ (W j).orthogonalProjectionOnto (f j), memℓp_gen (by
    refine ((lp.memℓp f).summable hpos).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    have hle : ‖(W j).orthogonalProjectionOnto (f j)‖ ≤ ‖f j‖ :=
      (W j).norm_starProjection_apply_le (f j)
    rw [h2]
    simpa [Real.rpow_two] using pow_le_pow_left₀ (norm_nonneg _) hle 2)⟩
  have hp_mem : directSumIncl W p ∈ directSumSubmodule 𝕜 W := fun j ↦
    ((W j).orthogonalProjectionOnto (f j)).2
  have hp_orth : f - directSumIncl W p ∈ (directSumSubmodule 𝕜 W)ᗮ := by
    rw [mem_orthogonal_directSumSubmodule_iff]
    intro j
    exact (W j).sub_starProjection_mem_orthogonal (f j)
  have heq : (directSumSubmodule 𝕜 W).starProjection f = directSumIncl W p :=
    Submodule.eq_starProjection_of_mem_orthogonal hp_mem hp_orth
  exact congrArg (fun g : AmbientDirectSum ι H ↦ (g : ι → H) i) heq

end DirectSums

/-! ### Fusion analysis, synthesis, and fusion frame operators -/

section FusionOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Analysis

variable {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {B : ℝ}

/-- Bounded linear fusion analysis operator `T_W^* : H →L[𝕜] 𝓛_W^2` mapping `f` to
`(w_i P_{W_i} f)_{i ∈ I}`. -/
def IsFusionBesselFamily.analysisCLM (hW : IsFusionBesselFamily 𝕜 W w B) :
    H →L[𝕜] FusionDirectSum 𝕜 W :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ (w i : 𝕜) • (W i).orthogonalProjectionOnto f, memℓp_gen (by
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hnorm : ∀ i : ι,
            ‖(w i : 𝕜) • (W i).orthogonalProjectionOnto f‖ ^ (2 : ℝ≥0∞).toReal =
              w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 := fun i ↦ by
          rw [h2, Real.rpow_two, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
          rfl
        simp_rw [hnorm]
        exact hW.summable f)⟩
      map_add' := fun f g ↦ by
        ext i
        change (w i : 𝕜) • (W i).starProjection (f + g) =
          (w i : 𝕜) • (W i).starProjection f + (w i : 𝕜) • (W i).starProjection g
        simp [smul_add]
      map_smul' := fun a f ↦ by
        ext i
        change (w i : 𝕜) • (W i).starProjection (a • f) =
          a • ((w i : 𝕜) • (W i).starProjection f)
        simp [smul_comm a] }
    (√B) fun f ↦ by
      refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      rw [h2]
      change ∑' i : ι, ‖(w i : 𝕜) • (W i).orthogonalProjectionOnto f‖ ^ (2 : ℝ) ≤
        (√B * ‖f‖) ^ 2
      have hnorm : ∀ i : ι,
          ‖(w i : 𝕜) • (W i).orthogonalProjectionOnto f‖ ^ (2 : ℝ) =
            w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 := fun i ↦ by
        rw [Real.rpow_two, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
        rfl
      simp_rw [hnorm]
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt hW.nonneg]
      exact hW.tsum_le f

/-- Coordinate evaluation `(hW.analysisCLM f) i = (w i : 𝕜) • (W i).orthogonalProjectionOnto f`. -/
@[simp, grind =]
theorem IsFusionBesselFamily.analysisCLM_apply (hW : IsFusionBesselFamily 𝕜 W w B) (f : H) (i : ι) :
    (hW.analysisCLM f) i = (w i : 𝕜) • (W i).orthogonalProjectionOnto f := rfl

/-- Squared `ℓ²` norm of `hW.analysisCLM f`. -/
theorem IsFusionBesselFamily.norm_analysisCLM_apply_sq (hW : IsFusionBesselFamily 𝕜 W w B) (f : H) :
    ‖hW.analysisCLM f‖ ^ 2 = ∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (hW.analysisCLM f)
  rw [h2] at h
  have hnorm : ∀ i : ι,
      ‖(hW.analysisCLM f) i‖ ^ (2 : ℝ) = w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 := fun i ↦ by
    rw [hW.analysisCLM_apply, Real.rpow_two, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
    rfl
  simp_rw [hnorm] at h
  simpa [Real.rpow_two] using h

/-- Operator norm bound `‖hW.analysisCLM‖ ≤ √B`. -/
theorem IsFusionBesselFamily.norm_analysisCLM_le (hW : IsFusionBesselFamily 𝕜 W w B) :
    ‖hW.analysisCLM‖ ≤ √B :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _

end Analysis

section SynthesisAndFrame

variable [CompleteSpace H] {W : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (W i)]
  {w : ι → ℝ} {B : ℝ}

/-- Bounded linear fusion synthesis operator `T_W : 𝓛_W^2 →L[𝕜] H`, adjoint to `analysisCLM`. -/
def IsFusionBesselFamily.synthesisCLM (hW : IsFusionBesselFamily 𝕜 W w B) :
    FusionDirectSum 𝕜 W →L[𝕜] H :=
  hW.analysisCLM.adjoint

/-- Definitional equation for `IsFusionBesselFamily.synthesisCLM`. -/
theorem IsFusionBesselFamily.synthesisCLM_def (hW : IsFusionBesselFamily 𝕜 W w B) :
    hW.synthesisCLM = hW.analysisCLM.adjoint := rfl

/-- Adjointness relation `⟪hW.synthesisCLM c, f⟫_𝕜 = ⟪c, hW.analysisCLM f⟫_𝕜`. -/
theorem IsFusionBesselFamily.inner_synthesisCLM_left (hW : IsFusionBesselFamily 𝕜 W w B)
    (c : FusionDirectSum 𝕜 W) (f : H) :
    ⟪hW.synthesisCLM c, f⟫_𝕜 = ⟪c, hW.analysisCLM f⟫_𝕜 :=
  hW.analysisCLM.adjoint_inner_left f c

/-- The adjoint of `hW.synthesisCLM` is `hW.analysisCLM`. -/
@[simp]
theorem IsFusionBesselFamily.adjoint_synthesisCLM (hW : IsFusionBesselFamily 𝕜 W w B) :
    hW.synthesisCLM.adjoint = hW.analysisCLM :=
  hW.analysisCLM.adjoint_adjoint

/-- Synthesis of a singleton `lp.single 2 i y` equals `(w i : 𝕜) • (y : H)`. -/
@[simp, grind =]
theorem IsFusionBesselFamily.synthesisCLM_single [DecidableEq ι]
    (hW : IsFusionBesselFamily 𝕜 W w B) (i : ι) (y : W i) :
    hW.synthesisCLM (lp.single 2 i y) = (w i : 𝕜) • (y : H) :=
  ext_inner_right 𝕜 fun f ↦ by
    have h1 : ⟪lp.single 2 i y, hW.analysisCLM f⟫_𝕜 = ⟪y, (hW.analysisCLM f) i⟫_𝕜 :=
      lp.inner_single_left (𝕜 := 𝕜) (G := fun j : ι ↦ W j) i y (hW.analysisCLM f)
    rw [hW.inner_synthesisCLM_left, h1, hW.analysisCLM_apply]
    change ⟪y, (w i : 𝕜) • (W i).orthogonalProjectionOnto f⟫_𝕜 = ⟪(w i : 𝕜) • (y : H), f⟫_𝕜
    rw [inner_smul_right, inner_smul_left, RCLike.conj_ofReal]
    congr 1
    change ⟪(y : H), (W i).starProjection f⟫_𝕜 = ⟪(y : H), f⟫_𝕜
    have h0 := (W i).starProjection_inner_eq_zero f (y : H) y.2
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [← inner_conj_symm (y : H), ← inner_conj_symm (y : H) f, h0]

/-- Unconditional `HasSum` expansion `∑' i, (w i : 𝕜) • (c i : H) = hW.synthesisCLM c` in `H`. -/
theorem IsFusionBesselFamily.hasSum_synthesisCLM (hW : IsFusionBesselFamily 𝕜 W w B)
    (c : FusionDirectSum 𝕜 W) : HasSum (fun i ↦ (w i : 𝕜) • (c i : H)) (hW.synthesisCLM c) := by
  classical
  simpa using hW.synthesisCLM.hasSum
    (lp.hasSum_single (E := fun i : ι ↦ W i) (p := 2) (by norm_num) c)

/-- Operator norm bound `‖hW.synthesisCLM‖ ≤ √B`. -/
theorem IsFusionBesselFamily.norm_synthesisCLM_le (hW : IsFusionBesselFamily 𝕜 W w B) :
    ‖hW.synthesisCLM‖ ≤ √B := by
  rw [hW.synthesisCLM_def, LinearIsometryEquiv.norm_map]
  exact hW.norm_analysisCLM_le

/-- Isometric equivalence between `FusionDirectSum 𝕜 W` and `directSumSubmodule 𝕜 W`. -/
def directSumSubmoduleEquiv (W : ι → Submodule 𝕜 H) :
    FusionDirectSum 𝕜 W ≃ₗᵢ[𝕜] directSumSubmodule 𝕜 W where
  toFun c := ⟨directSumIncl W c, fun i ↦ (c i).2⟩
  invFun f := ⟨fun i ↦ ⟨f.1 i, f.2 i⟩, memℓp_gen (by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
    simpa using (lp.memℓp f.1).summable hpos)⟩
  left_inv c := by ext i; rfl
  right_inv f := by ext i; rfl
  map_add' c₁ c₂ := by ext i; rfl
  map_smul' a c := by ext i; rfl
  norm_map' c := (directSumIncl W).norm_map c

/-- Ambient fusion synthesis operator `T_W : 𝓛_H^2 →L[𝕜] H`, mapping `f` to
`∑' i, (w i : 𝕜) • (W i).starProjection (f i)`. -/
def IsFusionBesselFamily.ambientSynthesisCLM (hW : IsFusionBesselFamily 𝕜 W w B) :
    AmbientDirectSum ι H →L[𝕜] H :=
  have : CompleteSpace (directSumSubmodule 𝕜 W) := by
    rw [← range_directSumIncl]
    exact (directSumIncl W).isometry.isUniformEmbedding.isComplete_range.completeSpace_coe
  hW.synthesisCLM ∘L
    (directSumSubmoduleEquiv W).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (directSumSubmodule 𝕜 W).orthogonalProjectionOnto

/-- Unconditional `HasSum` expansion of `ambientSynthesisCLM` on `AmbientDirectSum ι H`. -/
theorem IsFusionBesselFamily.hasSum_ambientSynthesisCLM (hW : IsFusionBesselFamily 𝕜 W w B)
    (f : AmbientDirectSum ι H) :
    HasSum (fun i ↦ (w i : 𝕜) • (W i).starProjection (f i)) (hW.ambientSynthesisCLM f) := by
  have : CompleteSpace (directSumSubmodule 𝕜 W) := by
    rw [← range_directSumIncl]
    exact (directSumIncl W).isometry.isUniformEmbedding.isComplete_range.completeSpace_coe
  let c : FusionDirectSum 𝕜 W :=
    (directSumSubmoduleEquiv W).symm ((directSumSubmodule 𝕜 W).orthogonalProjectionOnto f)
  have hc_eq : ∀ i : ι, (c i : H) = (W i).starProjection (f i) := fun i ↦ by
    have h2 : directSumIncl W c = (directSumSubmodule 𝕜 W).starProjection f :=
      congrArg Subtype.val ((directSumSubmoduleEquiv W).apply_symm_apply _)
    have h1 := congrArg (fun g : AmbientDirectSum ι H ↦ (g : ι → H) i) h2
    exact h1.trans (starProjection_directSumSubmodule_apply W f i)
  simpa [IsFusionBesselFamily.ambientSynthesisCLM, c, hc_eq] using hW.hasSum_synthesisCLM c

/-- Bounded linear fusion frame operator `S_W := T_W ∘ T_W^* : H →L[𝕜] H`. -/
def IsFusionBesselFamily.frameCLM (hW : IsFusionBesselFamily 𝕜 W w B) : H →L[𝕜] H :=
  hW.synthesisCLM.comp hW.analysisCLM

/-- Definitional equation for `IsFusionBesselFamily.frameCLM`. -/
theorem IsFusionBesselFamily.frameCLM_def (hW : IsFusionBesselFamily 𝕜 W w B) :
    hW.frameCLM = hW.synthesisCLM.comp hW.analysisCLM := rfl

/-- Unconditional `HasSum` expansion `∑' i, (w i ^ 2 : 𝕜) • (W i).starProjection f = hW.frameCLM f`.
-/
theorem IsFusionBesselFamily.hasSum_frameCLM (hW : IsFusionBesselFamily 𝕜 W w B) (f : H) :
    HasSum (fun i ↦ ((w i ^ 2 : ℝ) : 𝕜) • (W i).starProjection f) (hW.frameCLM f) := by
  have h := hW.hasSum_synthesisCLM (hW.analysisCLM f)
  refine h.congr_fun fun i ↦ ?_
  rw [hW.analysisCLM_apply]
  change ((w i ^ 2 : ℝ) : 𝕜) • (W i).starProjection f =
    (w i : 𝕜) • ((w i : 𝕜) • (W i).starProjection f)
  rw [smul_smul, ← RCLike.ofReal_mul, sq]

/-- Sesquilinear identity `⟪hW.frameCLM f, g⟫_𝕜 = ⟪hW.analysisCLM f, hW.analysisCLM g⟫_𝕜`. -/
theorem IsFusionBesselFamily.inner_frameCLM_left (hW : IsFusionBesselFamily 𝕜 W w B) (f g : H) :
    ⟪hW.frameCLM f, g⟫_𝕜 = ⟪hW.analysisCLM f, hW.analysisCLM g⟫_𝕜 :=
  hW.inner_synthesisCLM_left (hW.analysisCLM f) g

/-- Real quadratic form identity `RCLike.re ⟪hW.frameCLM f, f⟫_𝕜 = ∑' i, w i ^ 2 * ‖P_{W_i} f‖ ^ 2`.
-/
theorem IsFusionBesselFamily.re_inner_frameCLM_self (hW : IsFusionBesselFamily 𝕜 W w B) (f : H) :
    RCLike.re ⟪hW.frameCLM f, f⟫_𝕜 = ∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 := by
  rw [hW.inner_frameCLM_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
    hW.norm_analysisCLM_apply_sq]

/-- Self-adjointness of `hW.frameCLM`. -/
theorem IsFusionBesselFamily.isSelfAdjoint_frameCLM (hW : IsFusionBesselFamily 𝕜 W w B) :
    IsSelfAdjoint hW.frameCLM :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self hW.analysisCLM).isSelfAdjoint

/-- Positivity of `hW.frameCLM`. -/
theorem IsFusionBesselFamily.isPositive_frameCLM (hW : IsFusionBesselFamily 𝕜 W w B) :
    hW.frameCLM.IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self hW.analysisCLM

/-- Operator norm bound `‖hW.frameCLM‖ ≤ B`. -/
theorem IsFusionBesselFamily.norm_frameCLM_le (hW : IsFusionBesselFamily 𝕜 W w B) :
    ‖hW.frameCLM‖ ≤ B := by
  calc ‖hW.frameCLM‖ = ‖hW.synthesisCLM.comp hW.analysisCLM‖ := rfl
    _ ≤ ‖hW.synthesisCLM‖ * ‖hW.analysisCLM‖ := opNorm_comp_le _ _
    _ ≤ √B * √B := mul_le_mul hW.norm_synthesisCLM_le hW.norm_analysisCLM_le
        (norm_nonneg hW.analysisCLM) (Real.sqrt_nonneg B)
    _ = B := Real.mul_self_sqrt hW.nonneg

/-- For an `(A, B)`-fusion frame, `S_W` is invertible as a continuous linear equivalence
`H ≃L[𝕜] H`. -/
def IsFusionFrame.frameEquiv {A B : ℝ} (hf : IsFusionFrame 𝕜 W w A B) : H ≃L[𝕜] H := by
  have hu : IsUnit hf.isFusionBesselFamily.frameCLM :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map hf.isFusionBesselFamily.frameCLM
      (c := ⟨A, hf.pos_lower.le⟩) (by exact_mod_cast hf.pos_lower) fun f ↦ by
      calc ‖f‖ ^ 2 * (⟨A, hf.pos_lower.le⟩ : ℝ≥0) = A * ‖f‖ ^ 2 := by simp [mul_comm]
        _ ≤ ∑' i, w i ^ 2 * ‖(W i).starProjection f‖ ^ 2 := (hf.2.2 f).2.1
        _ = RCLike.re ⟪hf.isFusionBesselFamily.frameCLM f, f⟫_𝕜 :=
            (hf.isFusionBesselFamily.re_inner_frameCLM_self f).symm
        _ ≤ ‖⟪hf.isFusionBesselFamily.frameCLM f, f⟫_𝕜‖ := RCLike.re_le_norm _
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  exact ContinuousLinearEquiv.ofBijective hf.isFusionBesselFamily.frameCLM
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp]
theorem IsFusionFrame.coe_frameEquiv {A B : ℝ} (hf : IsFusionFrame 𝕜 W w A B) :
    (hf.frameEquiv : H →L[𝕜] H) = hf.isFusionBesselFamily.frameCLM := by
  ext f; rfl

/-- Self-adjointness of `hf.frameEquiv.symm`. -/
theorem IsFusionFrame.isSelfAdjoint_frameEquiv_symm {A B : ℝ} (hf : IsFusionFrame 𝕜 W w A B) :
    IsSelfAdjoint (hf.frameEquiv.symm : H →L[𝕜] H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have hx : hf.isFusionBesselFamily.frameCLM (hf.frameEquiv.symm x) = x :=
    hf.frameEquiv.apply_symm_apply x
  have hy : hf.isFusionBesselFamily.frameCLM (hf.frameEquiv.symm y) = y :=
    hf.frameEquiv.apply_symm_apply y
  calc ⟪hf.frameEquiv.symm x, y⟫_𝕜
      = ⟪hf.frameEquiv.symm x, hf.isFusionBesselFamily.frameCLM (hf.frameEquiv.symm y)⟫_𝕜 := by
          rw [hy]
    _ = ⟪hf.isFusionBesselFamily.frameCLM (hf.frameEquiv.symm x), hf.frameEquiv.symm y⟫_𝕜 :=
          (hf.isFusionBesselFamily.isSelfAdjoint_frameCLM.isSymmetric _ _).symm
    _ = ⟪x, hf.frameEquiv.symm y⟫_𝕜 := by rw [hx]

/-- Fusion frame reconstruction formula (Equation (3)):
`f = ∑' i, w_i S_W⁻¹ (w_i P_{W_i} f)`. -/
theorem IsFusionFrame.hasSum_reconstruction {A B : ℝ} (hf : IsFusionFrame 𝕜 W w A B) (f : H) :
    HasSum (fun i ↦ (w i : 𝕜) • hf.frameEquiv.symm ((w i : 𝕜) • (W i).starProjection f)) f := by
  have h1 := (hf.frameEquiv.symm : H →L[𝕜] H).hasSum
    (hf.isFusionBesselFamily.hasSum_frameCLM f)
  have heq : (hf.frameEquiv.symm : H →L[𝕜] H) (hf.isFusionBesselFamily.frameCLM f) = f :=
    hf.frameEquiv.symm_apply_apply f
  rw [heq] at h1
  refine h1.congr_fun fun i ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe, sq, RCLike.ofReal_mul, ← smul_smul, ← map_smul]

/-- Lower fusion frame bound from bounded right-invertibility of `hW.synthesisCLM`. -/
theorem IsFusionBesselFamily.isFusionFrame_of_exists_synthesis_bound
    (hW : IsFusionBesselFamily 𝕜 W w B) {K : ℝ} (hK : 0 < K)
    (hsurj : ∀ f : H, ∃ c : FusionDirectSum 𝕜 W, hW.synthesisCLM c = f ∧ ‖c‖ ≤ K * ‖f‖) :
    IsFusionFrame 𝕜 W w (K⁻¹ ^ 2) (max (K⁻¹ ^ 2) B) := by
  have hW' := hW.mono (le_max_right (K⁻¹ ^ 2) B)
  refine isFusionFrame_iff.mpr ⟨by positivity, le_max_left _ _,
    fun f ↦ ⟨hW'.summable f, ?_, hW'.tsum_le f⟩⟩
  by_cases hf : f = 0
  · rw [hf, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact tsum_nonneg fun _ ↦ by positivity
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨c, hcf, hcnorm⟩ := hsurj f
  have hinner : ‖f‖ * ‖f‖ ≤ ‖f‖ * (K * ‖hW.analysisCLM f‖) := by
    calc ‖f‖ * ‖f‖ = ‖f‖ ^ 2 := (sq _).symm
      _ = RCLike.re ⟪f, f⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) f).symm
      _ = RCLike.re ⟪hW.synthesisCLM c, f⟫_𝕜 := by rw [hcf]
      _ = RCLike.re ⟪c, hW.analysisCLM f⟫_𝕜 := by rw [hW.inner_synthesisCLM_left]
      _ ≤ ‖c‖ * ‖hW.analysisCLM f‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (K * ‖f‖) * ‖hW.analysisCLM f‖ := mul_le_mul_of_nonneg_right hcnorm (norm_nonneg _)
      _ = ‖f‖ * (K * ‖hW.analysisCLM f‖) := by ring
  have hnorm_le : K⁻¹ * ‖f‖ ≤ ‖hW.analysisCLM f‖ :=
    (inv_mul_le_iff₀ hK).mpr (le_of_mul_le_mul_left hinner hf_pos)
  rw [← hW.norm_analysisCLM_apply_sq]
  calc K⁻¹ ^ 2 * ‖f‖ ^ 2 = (K⁻¹ * ‖f‖) ^ 2 := by ring
    _ ≤ ‖hW.analysisCLM f‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm_le 2

/-- For a fusion Bessel sequence `(W, w)`, `(W, w)` is a fusion frame iff `hW.synthesisCLM` is
surjective. -/
theorem IsFusionBesselFamily.exists_isFusionFrame_iff_surjective_synthesisCLM
    (hW : IsFusionBesselFamily 𝕜 W w B) :
    (∃ A B' : ℝ, IsFusionFrame 𝕜 W w A B') ↔ Function.Surjective hW.synthesisCLM := by
  refine ⟨fun ⟨_, _, hf⟩ f ↦ ?_, fun hsurj ↦ ?_⟩
  · refine ⟨hf.isFusionBesselFamily.analysisCLM (hf.frameEquiv.symm f), ?_⟩
    have heq : hW.synthesisCLM = hf.isFusionBesselFamily.synthesisCLM := by
      ext c; exact (hW.hasSum_synthesisCLM c).unique (hf.isFusionBesselFamily.hasSum_synthesisCLM c)
    rw [heq]
    change hf.isFusionBesselFamily.frameCLM (hf.frameEquiv.symm f) = f
    rw [← hf.coe_frameEquiv, ContinuousLinearEquiv.coe_coe, hf.frameEquiv.apply_symm_apply]
  · obtain ⟨K, hK, hpre⟩ := hW.synthesisCLM.exists_preimage_norm_le hsurj
    exact ⟨K⁻¹ ^ 2, max (K⁻¹ ^ 2) B, hW.isFusionFrame_of_exists_synthesis_bound hK hpre⟩

end SynthesisAndFrame

end FusionOperators

end Papers.arxiv_2409_01288

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Bhandari, "A note on weaving fusion
   frames", arXiv:2409.01288, https://arxiv.org/abs/2409.01288. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01288.WeavingDefs

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Local Frame Equivalence, Frame-Operator Coercivity, and Operator Characterizations

Main operator-theoretic and local-frame characterizations of weaving fusion frames and weaving
fusion Bessel sequences in Hilbert spaces over `𝕜` (`[RCLike 𝕜]`):
- Equivalence between weaving fusion frames and weaving local frames `{v_i f_{ij}}` and
  `{w_i g_{ij}}` with uniform frame bounds;
- Equivalence between weaving fusion frames and a uniform lower norm bound
  `α * ‖f‖ ≤ ‖S_{V W_σ} f‖` on the weaving fusion frame operator;
- Four-way equivalence between weaving fusion Bessel sequences and boundedness of the weaving
  synthesis, analysis, and fusion frame operators;
- Equivalence between weaving fusion frames, bounded surjective weaving synthesis operators with
  a uniform right-inverse norm bound `K > 0`, and bounded injective closed-range weaving analysis
  operators with a uniform lower bound `α > 0`.

## Main declarations

- Local frames: `scaledLeft`, `scaledRight`, `weavingFusionFrame_iff_weavingFrame_local`,
  `weavingFusionFrame_of_isWeavingFrame_local`.
- Frame operator coercivity: `weavingFusionFrame_iff_forall_norm_frameCLM_ge`.
- Bessel operator characterization: `isWeavingFusionBessel_iff_operators`.
- Surjective synthesis & closed-range analysis characterization:
  `surjective_iff_injective_and_isClosed_range_adjoint`,
  `weavingFusionFrame_iff_surjective_synthesis_uniform`,
  `weavingFusionFrame_iff_analysis_closedRange_uniform`.

## Source correspondence

Corresponds to Theorem 3.1, Lemma 3.2 (Equation (5)), Proposition 3.3, and Theorem 3.4 in
Section 3 of Animesh Bhandari, "A note on weaving fusion frames" (`arXiv:2409.01288v1`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2409_01288

/-! ### Theorem 3.1: Equivalence with weaving local frames -/

section LocalFrames

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Weighted local frame vectors `v_i • f_{i,j}` indexed by `p : Σ i, J i`. -/
def scaledLeft {V : ι → Submodule 𝕜 H} (v : ι → ℝ) {J : ι → Type*}
    (f : ∀ i : ι, J i → V i) (p : Σ i : ι, J i) : H :=
  (v p.1 : 𝕜) • (f p.1 p.2 : H)

/-- Weighted local frame vectors `w_i • g_{i,j}` indexed by `p : Σ i, J i`. -/
def scaledRight {W : ι → Submodule 𝕜 H} (w : ι → ℝ) {J : ι → Type*}
    (g : ∀ i : ι, J i → W i) (p : Σ i : ι, J i) : H :=
  (w p.1 : 𝕜) • (g p.1 p.2 : H)

private lemma norm_inner_scaled_sq (U : Submodule 𝕜 H) [U.HasOrthogonalProjection]
    (u : ℝ) (y : U) (x : H) :
    ‖⟪(u : 𝕜) • (y : H), x⟫_𝕜‖ ^ 2 = u ^ 2 * ‖⟪y, U.orthogonalProjectionOnto x⟫_𝕜‖ ^ 2 := by
  have hproj : ⟪(y : H), x⟫_𝕜 = ⟪y, U.orthogonalProjectionOnto x⟫_𝕜 := by
    change ⟪(y : H), x⟫_𝕜 = ⟪(y : H), U.starProjection x⟫_𝕜
    have h0 := U.starProjection_inner_eq_zero x (y : H) y.2
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [← inner_conj_symm (y : H) x, ← inner_conj_symm (y : H) (U.starProjection x), h0]
  rw [inner_smul_left, RCLike.conj_ofReal, hproj, norm_mul, RCLike.norm_ofReal,
    mul_pow, sq_abs]

private lemma tsum_fiber_local_bounds {U : Submodule 𝕜 H} [U.HasOrthogonalProjection]
    {u A_low A_i B_i B_high : ℝ} {K : Type*} {h : K → U}
    (hh : InnerProductSpace.IsHilbertFrame 𝕜 h A_i B_i)
    (hAi : A_low ≤ A_i) (hBi : B_i ≤ B_high) (x : H) :
    Summable (fun j : K ↦ ‖⟪(u : 𝕜) • (h j : H), x⟫_𝕜‖ ^ 2) ∧
      A_low * (u ^ 2 * ‖U.starProjection x‖ ^ 2) ≤
        (∑' j : K, ‖⟪(u : 𝕜) • (h j : H), x⟫_𝕜‖ ^ 2) ∧
      (∑' j : K, ‖⟪(u : 𝕜) • (h j : H), x⟫_𝕜‖ ^ 2) ≤
        B_high * (u ^ 2 * ‖U.starProjection x‖ ^ 2) := by
  simp_rw [norm_inner_scaled_sq U u _ x]
  have hframe := (InnerProductSpace.isHilbertFrame_iff.mp hh).2.2 (U.orthogonalProjectionOnto x)
  have hsum : Summable (fun j : K ↦ u ^ 2 * ‖⟪h j, U.orthogonalProjectionOnto x⟫_𝕜‖ ^ 2) :=
    hframe.1.const_smul (u ^ 2)
  have htsum :
      (∑' j : K, u ^ 2 * ‖⟪h j, U.orthogonalProjectionOnto x⟫_𝕜‖ ^ 2) =
        u ^ 2 * ∑' j : K, ‖⟪h j, U.orthogonalProjectionOnto x⟫_𝕜‖ ^ 2 :=
    tsum_mul_left
  have hnorm_proj : ‖U.orthogonalProjectionOnto x‖ ^ 2 = ‖U.starProjection x‖ ^ 2 := rfl
  rw [hnorm_proj] at hframe
  refine ⟨hsum, ?_, ?_⟩
  · calc A_low * (u ^ 2 * ‖U.starProjection x‖ ^ 2)
        = u ^ 2 * (A_low * ‖U.starProjection x‖ ^ 2) := by ring
      _ ≤ u ^ 2 * (A_i * ‖U.starProjection x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hAi (sq_nonneg _)) (sq_nonneg u)
      _ ≤ u ^ 2 * ∑' j : K, ‖⟪h j, U.orthogonalProjectionOnto x⟫_𝕜‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hframe.2.1 (sq_nonneg u)
      _ = ∑' j : K, u ^ 2 * ‖⟪h j, U.orthogonalProjectionOnto x⟫_𝕜‖ ^ 2 := htsum.symm
  · calc ∑' j : K, u ^ 2 * ‖⟪h j, U.orthogonalProjectionOnto x⟫_𝕜‖ ^ 2
        = u ^ 2 * ∑' j : K, ‖⟪h j, U.orthogonalProjectionOnto x⟫_𝕜‖ ^ 2 := htsum
      _ ≤ u ^ 2 * (B_i * ‖U.starProjection x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hframe.2.2 (sq_nonneg u)
      _ ≤ u ^ 2 * (B_high * ‖U.starProjection x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hBi (sq_nonneg _)) (sq_nonneg u)
      _ = B_high * (u ^ 2 * ‖U.starProjection x‖ ^ 2) := by ring

/-- **Theorem 3.1**: Let `(V, v)` and `(W, w)` be two weighted families of subspaces with
orthogonal projections, and suppose `{f_{ij}}_{j ∈ J_i}` and `{g_{ij}}_{j ∈ J_i}` are local
frames for `V_i` and `W_i` with uniformly bounded positive frame bounds `0 < A ≤ A_i ≤ B_i ≤ B`
and `0 < C ≤ C_i ≤ D_i ≤ D`. Then `(V, v)` and `(W, w)` are weaving fusion frames for `H` iff
`{v_i f_{ij}}` and `{w_i g_{ij}}` are weaving frames for `H` (over subsets `{p | p.1 ∈ σ}`). -/
theorem weavingFusionFrame_iff_weavingFrame_local
    {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ)
    {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ)
    {J : ι → Type*} {f : ∀ i : ι, J i → V i} {g : ∀ i : ι, J i → W i}
    {A_i B_i C_i D_i : ι → ℝ} {A B C D : ℝ}
    (hf : ∀ i : ι, InnerProductSpace.IsHilbertFrame 𝕜 (f i) (A_i i) (B_i i))
    (hg : ∀ i : ι, InnerProductSpace.IsHilbertFrame 𝕜 (g i) (C_i i) (D_i i))
    (hA : 0 < A) (hA_le : ∀ i : ι, A ≤ A_i i) (hB_le : ∀ i : ι, B_i i ≤ B)
    (hC : 0 < C) (hC_le : ∀ i : ι, C ≤ C_i i) (hD_le : ∀ i : ι, D_i i ≤ D) :
    (∃ A' B' : ℝ, IsWeavingFusionFrame 𝕜 V v W w A' B') ↔
      (∃ A'' B'' : ℝ, 0 < A'' ∧ A'' ≤ B'' ∧ ∀ σ : Set ι,
        InnerProductSpace.IsHilbertFrame 𝕜
          (weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ}) A'' B'') := by
  let α : ℝ := min A C
  let β : ℝ := max B D
  have hα : 0 < α := lt_min hA hC
  let β' : ℝ := max β α
  have hαβ' : α ≤ β' := le_max_right β α
  have hfiber : ∀ (σ : Set ι) (x : H) (i : ι),
      Summable (fun j : J i ↦
        ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2) ∧
      α * (weaveWeights v w σ i ^ 2 * ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2) ≤
        (∑' j : J i,
          ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2) ∧
      (∑' j : J i,
          ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2) ≤
        β' * (weaveWeights v w σ i ^ 2 * ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2) := by
    intro σ x i
    by_cases hi : i ∈ σ
    · have hvec : ∀ j : J i,
          weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩ =
            (v i : 𝕜) • (f i j : H) := fun j ↦ by
        rw [weaveVectors_apply_of_mem _ _ (show (⟨i, j⟩ : Σ i, J i) ∈ {p | p.1 ∈ σ} from hi)]
        simp [scaledLeft]
      simp_rw [hvec, weaveWeights_apply_of_mem _ _ hi, weaveSubspaces_apply_of_mem _ _ hi]
      obtain ⟨hs, h1, h2⟩ := tsum_fiber_local_bounds (hf i) (hA_le i) (hB_le i) x
      refine ⟨hs, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right (min_le_left A C) (by positivity)).trans h1
      · exact h2.trans (mul_le_mul_of_nonneg_right
          ((le_max_left B D).trans (le_max_left β α)) (by positivity))
    · have hvec : ∀ j : J i,
          weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩ =
            (w i : 𝕜) • (g i j : H) := fun j ↦ by
        rw [weaveVectors_apply_of_notMem _ _ (show (⟨i, j⟩ : Σ i, J i) ∉ {p | p.1 ∈ σ} from hi)]
        simp [scaledRight]
      simp_rw [hvec, weaveWeights_apply_of_notMem _ _ hi, weaveSubspaces_apply_of_notMem _ _ hi]
      obtain ⟨hs, h1, h2⟩ := tsum_fiber_local_bounds (hg i) (hC_le i) (hD_le i) x
      refine ⟨hs, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right (min_le_right A C) (by positivity)).trans h1
      · exact h2.trans (mul_le_mul_of_nonneg_right
          ((le_max_right B D).trans (le_max_left β α)) (by positivity))
  refine ⟨?_, ?_⟩
  · rintro ⟨A', B', hw⟩
    refine ⟨α * A', β' * B', mul_pos hα hw.pos_lower,
      mul_le_mul hαβ' hw.lower_le_upper hw.pos_lower.le (hα.trans_le hαβ').le, fun σ ↦ ?_⟩
    refine InnerProductSpace.isHilbertFrame_iff.mpr
      ⟨mul_pos hα hw.pos_lower,
       mul_le_mul hαβ' hw.lower_le_upper hw.pos_lower.le (hα.trans_le hαβ').le, fun x ↦ ?_⟩
    have hff := (hw.isFusionFrame σ).2.2 x
    have hsum_inner : Summable (fun i : ι ↦ ∑' j : J i,
        ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2) :=
      (hff.1.const_smul β').of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        fun i ↦ (hfiber σ x i).2.2
    have hsum_sig : Summable (fun p : Σ i : ι, J i ↦
        ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} p, x⟫_𝕜‖ ^ 2) :=
      (summable_sigma_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun i ↦ (hfiber σ x i).1, hsum_inner⟩
    rw [hsum_sig.tsum_sigma' (fun i ↦ (hfiber σ x i).1)]
    refine ⟨hsum_sig, ?_, ?_⟩
    · calc α * A' * ‖x‖ ^ 2 = α * (A' * ‖x‖ ^ 2) := by ring
        _ ≤ α * ∑' i : ι, weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hff.2.1 hα.le
        _ = ∑' i : ι, α * (weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2) := tsum_mul_left.symm
        _ ≤ ∑' i : ι, ∑' j : J i,
              ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2 :=
            (hff.1.const_smul α).tsum_le_tsum (fun i ↦ (hfiber σ x i).2.1) hsum_inner
    · calc ∑' i : ι, ∑' j : J i,
            ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2
          ≤ ∑' i : ι, β' * (weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2) :=
            hsum_inner.tsum_le_tsum (fun i ↦ (hfiber σ x i).2.2) (hff.1.const_smul β')
        _ = β' * ∑' i : ι, weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2 := tsum_mul_left
        _ ≤ β' * (B' * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hff.2.2 (hα.trans_le hαβ').le
        _ = β' * B' * ‖x‖ ^ 2 := by ring
  · rintro ⟨A'', B'', hA'', hAB'', hw⟩
    have hB'' : 0 < B'' := hA''.trans_le hAB''
    have hβ' : 0 < β' := hα.trans_le hαβ'
    refine ⟨A'' / β', B'' / α, div_pos hA'' hβ',
      div_le_div₀ hB''.le hAB'' hα hαβ', fun σ ↦ ?_⟩
    refine isFusionFrame_iff.mpr ⟨div_pos hA'' hβ',
      div_le_div₀ hB''.le hAB'' hα hαβ', fun x ↦ ?_⟩
    have hfr := (InnerProductSpace.isHilbertFrame_iff.mp (hw σ)).2.2 x
    have hsum_inner : Summable (fun i : ι ↦ ∑' j : J i,
        ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2) :=
      hfr.1.sigma
    have hsum_ff : Summable (fun i : ι ↦
        weaveWeights v w σ i ^ 2 * ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2) := by
      have hdom : ∀ i : ι,
          weaveWeights v w σ i ^ 2 * ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2 ≤
            α⁻¹ * ∑' j : J i,
              ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2 :=
        fun i ↦ (le_inv_mul_iff₀ hα).mpr (hfiber σ x i).2.1
      exact (hsum_inner.const_smul α⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) hdom
    have htsum_sig :
        (∑' p : Σ i : ι, J i,
          ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} p, x⟫_𝕜‖ ^ 2) =
        ∑' i : ι, ∑' j : J i,
          ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2 :=
      hfr.1.tsum_sigma' (fun i ↦ (hfiber σ x i).1)
    refine ⟨hsum_ff, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hβ']
      calc A'' * ‖x‖ ^ 2
          ≤ ∑' i : ι, ∑' j : J i,
              ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2 :=
            htsum_sig ▸ hfr.2.1
        _ ≤ ∑' i : ι, β' * (weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2) :=
            hsum_inner.tsum_le_tsum (fun i ↦ (hfiber σ x i).2.2) (hsum_ff.const_smul β')
        _ = (∑' i : ι, weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2) * β' := by
            rw [tsum_mul_left, mul_comm]
    · rw [div_mul_eq_mul_div, le_div_iff₀ hα]
      calc (∑' i : ι, weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2) * α
          = ∑' i : ι, α * (weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2) := by
            rw [mul_comm, tsum_mul_left]
        _ ≤ ∑' i : ι, ∑' j : J i,
              ‖⟪weaveVectors (scaledLeft v f) (scaledRight w g) {p | p.1 ∈ σ} ⟨i, j⟩, x⟫_𝕜‖ ^ 2 :=
            (hsum_ff.const_smul α).tsum_le_tsum (fun i ↦ (hfiber σ x i).2.1) hsum_inner
        _ ≤ B'' * ‖x‖ ^ 2 := htsum_sig ▸ hfr.2.2

/-- Corollary of Theorem 3.1: if the weighted local families `{v_i f_{ij}}` and `{w_i g_{ij}}`
are weaving frames for `H`, then `(V, v)` and `(W, w)` are weaving fusion frames for `H`. -/
theorem weavingFusionFrame_of_isWeavingFrame_local
    {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ)
    {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ)
    {J : ι → Type*} {f : ∀ i : ι, J i → V i} {g : ∀ i : ι, J i → W i}
    {A_i B_i C_i D_i : ι → ℝ} {A B C D A'' B'' : ℝ}
    (hf : ∀ i : ι, InnerProductSpace.IsHilbertFrame 𝕜 (f i) (A_i i) (B_i i))
    (hg : ∀ i : ι, InnerProductSpace.IsHilbertFrame 𝕜 (g i) (C_i i) (D_i i))
    (hA : 0 < A) (hA_le : ∀ i : ι, A ≤ A_i i) (hB_le : ∀ i : ι, B_i i ≤ B)
    (hC : 0 < C) (hC_le : ∀ i : ι, C ≤ C_i i) (hD_le : ∀ i : ι, D_i i ≤ D)
    (hloc : IsWeavingFrame 𝕜 (scaledLeft v f) (scaledRight w g) A'' B'') :
    ∃ A' B' : ℝ, IsWeavingFusionFrame 𝕜 V v W w A' B' :=
  (weavingFusionFrame_iff_weavingFrame_local v w hf hg hA hA_le hB_le hC hC_le hD_le).mpr
    ⟨A'', B'', hloc.1, hloc.2.1, fun σ ↦ hloc.isHilbertFrame {p | p.1 ∈ σ}⟩

end LocalFrames

section WeaveCompleteSpace

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma completeSpace_of_hasOrthogonalProjection (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : CompleteSpace U := by
  have hcl : IsClosed (U : Set H) := by
    have heq : (U : Set H) = {x : H | U.starProjection x = x} := by
      ext x; exact U.starProjection_eq_self_iff.symm
    rw [heq]
    exact isClosed_eq U.starProjection.continuous continuous_id
  exact hcl.completeSpace_coe

/-- Completeness instance on woven subspaces `weaveSubspaces V W σ i` inside a Hilbert space. -/
scoped instance instCompleteSpaceWeaveSubspaces
    (V W : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    [∀ i, (W i).HasOrthogonalProjection] (σ : Set ι) (i : ι) :
    CompleteSpace (weaveSubspaces V W σ i) :=
  completeSpace_of_hasOrthogonalProjection (weaveSubspaces V W σ i)

end WeaveCompleteSpace

/-! ### Lemma 3.2: Characterization via uniform lower bound on `S_{V W_σ}` -/

section FrameOperatorCoercivity

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Lemma 3.2**: Two fusion frames `(V, v)` and `(W, w)` for `H` are weaving fusion frames iff
there exists `α > 0` independent of `σ : Set ι` and `f : H` such that
`α * ‖f‖ ≤ ‖S_{V W_σ} f‖` for all `σ : Set ι` and `f : H`. -/
theorem weavingFusionFrame_iff_forall_norm_frameCLM_ge
    {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {A B : ℝ}
    (hV : IsFusionFrame 𝕜 V v A B)
    {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ} {C D : ℝ}
    (hW : IsFusionFrame 𝕜 W w C D) :
    (∃ A' B' : ℝ, IsWeavingFusionFrame 𝕜 V v W w A' B') ↔
      (∃ α > 0, ∀ (σ : Set ι) (f : H),
        α * ‖f‖ ≤ ‖((hV.isFusionBesselFamily.weave_add_bound
          hW.isFusionBesselFamily).isFusionBesselFamily σ).frameCLM f‖) := by
  let hb := hV.isFusionBesselFamily.weave_add_bound hW.isFusionBesselFamily
  have hBD : 0 < B + D := add_pos hV.pos_upper hW.pos_upper
  refine ⟨?_, ?_⟩
  · rintro ⟨A', B', hw⟩
    refine ⟨A', hw.pos_lower, fun σ f ↦ ?_⟩
    by_cases hf0 : f = 0
    · simp [hf0]
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hlow := ((hw.isFusionFrame σ).2.2 f).2.1
    have hquad : A' * ‖f‖ ^ 2 ≤ ‖(hb.isFusionBesselFamily σ).frameCLM f‖ * ‖f‖ := by
      calc A' * ‖f‖ ^ 2
          ≤ ∑' i : ι, weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2 := hlow
        _ = RCLike.re ⟪(hb.isFusionBesselFamily σ).frameCLM f, f⟫_𝕜 :=
            ((hb.isFusionBesselFamily σ).re_inner_frameCLM_self f).symm
        _ ≤ ‖⟪(hb.isFusionBesselFamily σ).frameCLM f, f⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖(hb.isFusionBesselFamily σ).frameCLM f‖ * ‖f‖ := norm_inner_le_norm _ _
    have hmul : (A' * ‖f‖) * ‖f‖ ≤ ‖(hb.isFusionBesselFamily σ).frameCLM f‖ * ‖f‖ := by
      linarith [show (A' * ‖f‖) * ‖f‖ = A' * ‖f‖ ^ 2 by ring]
    exact le_of_mul_le_mul_right hmul hf_pos
  · rintro ⟨α, hα, hcoer⟩
    let A' : ℝ := α ^ 2 / (B + D)
    let B' : ℝ := max A' (B + D)
    have hA' : 0 < A' := div_pos (sq_pos_of_pos hα) hBD
    refine ⟨A', B', isWeavingFusionFrame_iff.mpr ⟨hA', le_max_left _ _, fun σ ↦ ?_⟩⟩
    have hσ := (hb.isFusionBesselFamily σ).mono (le_max_right A' (B + D))
    refine isFusionFrame_iff.mpr ⟨hA', le_max_left _ _, fun f ↦ ⟨hσ.summable f, ?_, hσ.tsum_le f⟩⟩
    have hS_sq : α ^ 2 * ‖f‖ ^ 2 ≤
        (B + D) * ∑' i : ι, weaveWeights v w σ i ^ 2 *
          ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2 := by
      calc α ^ 2 * ‖f‖ ^ 2 = (α * ‖f‖) ^ 2 := by ring
        _ ≤ ‖(hb.isFusionBesselFamily σ).frameCLM f‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hcoer σ f) 2
        _ = ‖(hb.isFusionBesselFamily σ).synthesisCLM
              ((hb.isFusionBesselFamily σ).analysisCLM f)‖ ^ 2 := rfl
        _ ≤ (‖(hb.isFusionBesselFamily σ).synthesisCLM‖ *
              ‖(hb.isFusionBesselFamily σ).analysisCLM f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              ((hb.isFusionBesselFamily σ).synthesisCLM.le_opNorm _) 2
        _ ≤ (√(B + D) * ‖(hb.isFusionBesselFamily σ).analysisCLM f‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (hb.isFusionBesselFamily σ).norm_synthesisCLM_le
                (norm_nonneg _)) 2
        _ = (B + D) * ‖(hb.isFusionBesselFamily σ).analysisCLM f‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hBD.le]
        _ = (B + D) * ∑' i : ι, weaveWeights v w σ i ^ 2 *
              ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2 := by
            rw [(hb.isFusionBesselFamily σ).norm_analysisCLM_apply_sq]
    dsimp [A']
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' hBD).mpr hS_sq

end FrameOperatorCoercivity

/-! ### Proposition 3.3: Operator characterizations of weaving fusion Bessel sequences -/

section BesselOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Proposition 3.3**: For two weighted subspace families `(V, v)` and `(W, w)` in a Hilbert
space `H`, the following are equivalent:
1. `(V, v)` and `(W, w)` are weaving fusion Bessel sequences for `H`;
2. For every `σ : Set ι`, the weaving synthesis operator on `𝓛_{V W_σ}^2` is bounded;
3. For every `σ : Set ι`, the weaving analysis operator into `𝓛_{V W_σ}^2` is bounded;
4. For every `σ : Set ι`, the weaving fusion frame operator on `H` is bounded. -/
theorem isWeavingFusionBessel_iff_operators
    {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ)
    {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ) :
    List.TFAE [
      ∃ B : ℝ, IsWeavingFusionBessel 𝕜 V v W w B,
      ∀ σ : Set ι, ∃ B_σ : ℝ, 0 ≤ B_σ ∧
        ∃ T : FusionDirectSum 𝕜 (weaveSubspaces V W σ) →L[𝕜] H,
          ‖T‖ ≤ √B_σ ∧ ∀ [DecidableEq ι] (i : ι) (y : weaveSubspaces V W σ i),
            T (lp.single 2 i y) = (weaveWeights v w σ i : 𝕜) • (y : H),
      ∀ σ : Set ι, ∃ B_σ : ℝ, 0 ≤ B_σ ∧
        ∃ T_star : H →L[𝕜] FusionDirectSum 𝕜 (weaveSubspaces V W σ),
          ‖T_star‖ ≤ √B_σ ∧ ∀ (f : H) (i : ι),
            T_star f i = (weaveWeights v w σ i : 𝕜) •
              (weaveSubspaces V W σ i).orthogonalProjectionOnto f,
      ∀ σ : Set ι, ∃ B_σ : ℝ, 0 ≤ B_σ ∧
        ∃ S : H →L[𝕜] H,
          ‖S‖ ≤ B_σ ∧ ∀ f : H,
            HasSum (fun i : ι ↦ ((weaveWeights v w σ i ^ 2 : ℝ) : 𝕜) •
              (weaveSubspaces V W σ i).starProjection f) (S f)
    ] := by
  classical
  tfae_have 1 → 2 := by
    rintro ⟨B, hB⟩ σ
    refine ⟨B, hB.nonneg, (hB.isFusionBesselFamily σ).synthesisCLM,
      (hB.isFusionBesselFamily σ).norm_synthesisCLM_le, fun i y ↦ ?_⟩
    exact (hB.isFusionBesselFamily σ).synthesisCLM_single i y
  tfae_have 2 → 3 := by
    rintro h2 σ
    obtain ⟨B_σ, hB_σ, T, hT_norm, hT_single⟩ := h2 σ
    refine ⟨B_σ, hB_σ, T.adjoint, ?_, fun f i ↦ ?_⟩
    · rw [LinearIsometryEquiv.norm_map]; exact hT_norm
    · refine ext_inner_left 𝕜 fun z : weaveSubspaces V W σ i ↦ ?_
      have hinner : ⟪lp.single 2 i z, T.adjoint f⟫_𝕜 = ⟪T (lp.single 2 i z), f⟫_𝕜 :=
        T.adjoint_inner_right (lp.single 2 i z) f
      rw [lp.inner_single_left] at hinner
      rw [hT_single i z] at hinner
      change ⟪(z : H), (T.adjoint f i : H)⟫_𝕜 = ⟪(weaveWeights v w σ i : 𝕜) • (z : H), f⟫_𝕜
        at hinner
      change ⟪(z : H), (T.adjoint f i : H)⟫_𝕜 =
        ⟪(z : H), (weaveWeights v w σ i : 𝕜) • (weaveSubspaces V W σ i).starProjection f⟫_𝕜
      rw [hinner, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
      congr 1
      have h0 := (weaveSubspaces V W σ i).starProjection_inner_eq_zero f (z : H) z.2
      rw [inner_sub_left, sub_eq_zero] at h0
      rw [← inner_conj_symm (z : H) f, h0, inner_conj_symm]
  tfae_have 3 → 4 := by
    rintro h3 σ
    obtain ⟨B_σ, hB_σ, T_star, hTs_norm, hTs_apply⟩ := h3 σ
    let S : H →L[𝕜] H := T_star.adjoint.comp T_star
    refine ⟨B_σ, hB_σ, S, ?_, fun f ↦ ?_⟩
    · calc ‖S‖ ≤ ‖T_star.adjoint‖ * ‖T_star‖ := opNorm_comp_le _ _
        _ = ‖T_star‖ * ‖T_star‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ √B_σ * √B_σ := mul_le_mul hTs_norm hTs_norm (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = B_σ := Real.mul_self_sqrt hB_σ
    · have hsingle_adj : ∀ (i : ι) (y : weaveSubspaces V W σ i),
          T_star.adjoint (lp.single 2 i y) = (weaveWeights v w σ i : 𝕜) • (y : H) := fun i y ↦
        ext_inner_right 𝕜 fun g ↦ by
          rw [T_star.adjoint_inner_left, lp.inner_single_left, hTs_apply]
          change ⟪y, (weaveWeights v w σ i : 𝕜) •
            (weaveSubspaces V W σ i).orthogonalProjectionOnto g⟫_𝕜 =
              ⟪(weaveWeights v w σ i : 𝕜) • (y : H), g⟫_𝕜
          rw [inner_smul_right, inner_smul_left, RCLike.conj_ofReal]
          congr 1
          change ⟪(y : H), (weaveSubspaces V W σ i).starProjection g⟫_𝕜 = ⟪(y : H), g⟫_𝕜
          have h0 := (weaveSubspaces V W σ i).starProjection_inner_eq_zero g (y : H) y.2
          rw [inner_sub_left, sub_eq_zero] at h0
          rw [← inner_conj_symm (y : H) g, h0, inner_conj_symm]
      have hhas := T_star.adjoint.hasSum
        (lp.hasSum_single (E := fun i : ι ↦ weaveSubspaces V W σ i) (p := 2) (by norm_num)
          (T_star f))
      refine hhas.congr_fun fun i ↦ ?_
      rw [hsingle_adj, hTs_apply]
      change ((weaveWeights v w σ i ^ 2 : ℝ) : 𝕜) • (weaveSubspaces V W σ i).starProjection f =
        (weaveWeights v w σ i : 𝕜) •
          ((weaveWeights v w σ i : 𝕜) • (weaveSubspaces V W σ i).starProjection f)
      rw [smul_smul, ← RCLike.ofReal_mul, sq]
  tfae_have 4 → 1 := by
    rintro h4
    have hsingle : ∀ σ : Set ι, ∃ B_σ : ℝ,
        IsFusionBesselFamily 𝕜 (weaveSubspaces V W σ) (weaveWeights v w σ) B_σ := by
      intro σ
      obtain ⟨B_σ, hB_σ, S, hS_norm, hS_sum⟩ := h4 σ
      refine ⟨B_σ, isFusionBesselFamily_iff.mpr ⟨hB_σ, fun f ↦ ?_⟩⟩
      have hinner_sum : HasSum (fun i : ι ↦
          ⟪((weaveWeights v w σ i ^ 2 : ℝ) : 𝕜) •
            (weaveSubspaces V W σ i).starProjection f, f⟫_𝕜) ⟪S f, f⟫_𝕜 :=
        (((continuous_id.inner continuous_const).tendsto (S f)).comp (hS_sum f)).congr
          fun s ↦ sum_inner s _ f
      have hterm : ∀ i : ι,
          RCLike.re ⟪((weaveWeights v w σ i ^ 2 : ℝ) : 𝕜) •
            (weaveSubspaces V W σ i).starProjection f, f⟫_𝕜 =
          weaveWeights v w σ i ^ 2 * ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2 := fun i ↦ by
        rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
        have hproj_norm :
            RCLike.re ⟪(weaveSubspaces V W σ i).starProjection f, f⟫_𝕜 =
              ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2 := by
          have h0 := (weaveSubspaces V W σ i).starProjection_inner_eq_zero f
            ((weaveSubspaces V W σ i).starProjection f)
            ((weaveSubspaces V W σ i).starProjection_apply_mem f)
          rw [inner_sub_left, sub_eq_zero] at h0
          rw [← inner_conj_symm ((weaveSubspaces V W σ i).starProjection f) f,
            RCLike.conj_re, h0, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
        rw [hproj_norm]
      have hre := (RCLike.reCLM.hasSum hinner_sum).congr_fun fun i ↦ (hterm i).symm
      refine ⟨hre.summable, ?_⟩
      calc ∑' i : ι, weaveWeights v w σ i ^ 2 * ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2
          = RCLike.re ⟪S f, f⟫_𝕜 := hre.tsum_eq
        _ ≤ ‖⟪S f, f⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖S f‖ * ‖f‖ := norm_inner_le_norm _ _
        _ ≤ (‖S‖ * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right (S.le_opNorm f) (norm_nonneg _)
        _ ≤ (B_σ * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)) (norm_nonneg _)
        _ = B_σ * ‖f‖ ^ 2 := by ring
    obtain ⟨B₁, hB₁⟩ := hsingle Set.univ
    obtain ⟨B₂, hB₂⟩ := hsingle ∅
    have hV : IsFusionBesselFamily 𝕜 V v B₁ := by
      refine isFusionBesselFamily_iff.mpr ⟨hB₁.nonneg, fun f ↦ ?_⟩
      simpa using hB₁.2 f
    have hW : IsFusionBesselFamily 𝕜 W w B₂ := by
      refine isFusionBesselFamily_iff.mpr ⟨hB₂.nonneg, fun f ↦ ?_⟩
      simpa using hB₂.2 f
    exact ⟨B₁ + B₂, hV.weave_add_bound hW⟩
  tfae_finish

end BesselOperators

/-! ### Theorem 3.4: Surjective synthesis and closed-range analysis characterizations -/

section FrameOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Banach closed-range adjoint duality on Hilbert spaces: a bounded linear operator `T` is
surjective iff its adjoint `T.adjoint` is injective and has closed range. -/
theorem surjective_iff_injective_and_isClosed_range_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) :
    Function.Surjective T ↔
      Function.Injective T.adjoint ∧ IsClosed (Set.range T.adjoint) := by
  refine ⟨fun hsurj ↦ ?_, fun ⟨hinj, hclosed⟩ ↦ ?_⟩
  · obtain ⟨K, hK, hpre⟩ := T.exists_preimage_norm_le hsurj
    have hlow : ∀ y : F, K⁻¹ * ‖y‖ ≤ ‖T.adjoint y‖ := fun y ↦ by
      by_cases hy : y = 0
      · simp [hy]
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      obtain ⟨x, hxy, hxnorm⟩ := hpre y
      have hinner : ‖y‖ * ‖y‖ ≤ ‖y‖ * (K * ‖T.adjoint y‖) := by
        calc ‖y‖ * ‖y‖ = ‖y‖ ^ 2 := (sq _).symm
          _ = RCLike.re ⟪y, y⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) y).symm
          _ = RCLike.re ⟪T x, y⟫_𝕜 := by rw [hxy]
          _ = RCLike.re ⟪x, T.adjoint y⟫_𝕜 := by rw [T.adjoint_inner_right]
          _ ≤ ‖x‖ * ‖T.adjoint y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ (K * ‖y‖) * ‖T.adjoint y‖ := mul_le_mul_of_nonneg_right hxnorm (norm_nonneg _)
          _ = ‖y‖ * (K * ‖T.adjoint y‖) := by ring
      exact (inv_mul_le_iff₀ hK).mpr (le_of_mul_le_mul_left hinner hy_pos)
    refine ⟨fun y₁ y₂ heq ↦ ?_, ?_⟩
    · have h0 : K⁻¹ * ‖y₁ - y₂‖ ≤ 0 := by
        simpa [map_sub, heq] using hlow (y₁ - y₂)
      exact sub_eq_zero.mp (norm_eq_zero.mp
        (le_antisymm (nonpos_of_mul_nonpos_right h0 (inv_pos.mpr hK)) (norm_nonneg _)))
    · rw [← isSeqClosed_iff_isClosed]
      intro u y hu hlim
      choose v hv using hu
      have hcauchy : CauchySeq v := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (K⁻¹ * ε)
          (mul_pos (inv_pos.mpr hK) hε)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        simp only [dist_eq_norm] at hN ⊢
        have h1 : K⁻¹ * ‖v m - v n‖ ≤ ‖u m - u n‖ := by
          simpa [hv m, hv n, map_sub] using hlow (v m - v n)
        have h2 := h1.trans_lt (hN m hm n hn)
        exact lt_of_mul_lt_mul_left h2 (inv_nonneg.mpr hK.le)
      obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hy_eq : T.adjoint y₀ = y := tendsto_nhds_unique
        ((T.adjoint.continuous.tendsto y₀).comp hy₀ |>.congr fun n ↦ hv n) hlim
      exact ⟨y₀, hy_eq⟩
  · have hclosed' : IsClosed (LinearMap.range (T.adjoint : F →ₗ[𝕜] E) : Set E) := hclosed
    have : CompleteSpace (LinearMap.range (T.adjoint : F →ₗ[𝕜] E)) := hclosed'.completeSpace_coe
    let R_map : F →L[𝕜] LinearMap.range (T.adjoint : F →ₗ[𝕜] E) :=
      T.adjoint.codRestrict (LinearMap.range (T.adjoint : F →ₗ[𝕜] E)) fun y ↦ ⟨y, rfl⟩
    have hR_bij : Function.Bijective R_map :=
      ⟨fun y₁ y₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
    let e : F ≃L[𝕜] LinearMap.range (T.adjoint : F →ₗ[𝕜] E) :=
      ContinuousLinearEquiv.ofBijective R_map
        (LinearMap.ker_eq_bot.mpr hR_bij.1) (LinearMap.range_eq_top.mpr hR_bij.2)
    have hlow : ∀ y : F,
        (‖(e.symm : LinearMap.range (T.adjoint : F →ₗ[𝕜] E) →L[𝕜] F)‖ + 1)⁻¹ * ‖y‖ ≤
          ‖T.adjoint y‖ := by
      intro y
      have hpos : 0 < ‖(e.symm : LinearMap.range (T.adjoint : F →ₗ[𝕜] E) →L[𝕜] F)‖ + 1 := by
        positivity
      rw [inv_mul_le_iff₀ hpos]
      calc ‖y‖ = ‖e.symm (e y)‖ := by rw [e.symm_apply_apply]
        _ ≤ ‖(e.symm : LinearMap.range (T.adjoint : F →ₗ[𝕜] E) →L[𝕜] F)‖ * ‖e y‖ :=
            (e.symm : LinearMap.range (T.adjoint : F →ₗ[𝕜] E) →L[𝕜] F).le_opNorm (e y)
        _ ≤ (‖(e.symm : LinearMap.range (T.adjoint : F →ₗ[𝕜] E) →L[𝕜] F)‖ + 1) *
              ‖T.adjoint y‖ := by
            have he_norm : ‖e y‖ = ‖T.adjoint y‖ := rfl
            rw [he_norm]
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    let c : ℝ := (‖(e.symm : LinearMap.range (T.adjoint : F →ₗ[𝕜] E) →L[𝕜] F)‖ + 1)⁻¹
    have hc : 0 < c := inv_pos.mpr (by positivity)
    have hu : IsUnit (T.comp T.adjoint) :=
      ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (T.comp T.adjoint)
        (c := ⟨c ^ 2, sq_nonneg c⟩) (by exact_mod_cast sq_pos_of_pos hc) fun y ↦ by
        calc ‖y‖ ^ 2 * (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = (c * ‖y‖) ^ 2 := by simp; ring
          _ ≤ ‖T.adjoint y‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hlow y) 2
          _ = RCLike.re ⟪(T.adjoint.adjoint.comp T.adjoint) y, y⟫_𝕜 :=
              T.adjoint.apply_norm_sq_eq_inner_adjoint_left y
          _ = RCLike.re ⟪(T.comp T.adjoint) y, y⟫_𝕜 := by rw [T.adjoint_adjoint]
          _ ≤ ‖⟪(T.comp T.adjoint) y, y⟫_𝕜‖ := RCLike.re_le_norm _
    have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
    intro y
    obtain ⟨z, hz⟩ := hbij.2 y
    exact ⟨T.adjoint z, hz⟩

/-- **Theorem 3.4 (uniform surjective synthesis characterization)**: Two weighted subspace families
`(V, v)` and `(W, w)` are weaving fusion frames for `H` iff they are weaving fusion Bessel
sequences whose weaving synthesis operators are uniformly surjective across all `σ : Set ι`. -/
theorem weavingFusionFrame_iff_surjective_synthesis_uniform
    {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ)
    {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ) :
    (∃ A B : ℝ, IsWeavingFusionFrame 𝕜 V v W w A B) ↔
      (∃ B : ℝ, ∃ hB : IsWeavingFusionBessel 𝕜 V v W w B, ∃ K > 0,
        ∀ (σ : Set ι) (f : H), ∃ c : FusionDirectSum 𝕜 (weaveSubspaces V W σ),
          (hB.isFusionBesselFamily σ).synthesisCLM c = f ∧ ‖c‖ ≤ K * ‖f‖) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hw⟩
    let hB := hw.isWeavingFusionBessel
    refine ⟨B, hB, √(A⁻¹), Real.sqrt_pos.mpr (inv_pos.mpr hw.pos_lower), fun σ f ↦ ?_⟩
    let hf := hw.isFusionFrame σ
    let c := hf.isFusionBesselFamily.analysisCLM (hf.frameEquiv.symm f)
    refine ⟨c, ?_, ?_⟩
    · have heq : (hB.isFusionBesselFamily σ).synthesisCLM =
          hf.isFusionBesselFamily.synthesisCLM := by
        ext d
        exact ((hB.isFusionBesselFamily σ).hasSum_synthesisCLM d).unique
          (hf.isFusionBesselFamily.hasSum_synthesisCLM d)
      rw [heq]
      change hf.isFusionBesselFamily.frameCLM (hf.frameEquiv.symm f) = f
      rw [← hf.coe_frameEquiv, ContinuousLinearEquiv.coe_coe, hf.frameEquiv.apply_symm_apply]
    · have hy_sq : A * ‖hf.frameEquiv.symm f‖ ^ 2 ≤
          ‖hf.isFusionBesselFamily.analysisCLM (hf.frameEquiv.symm f)‖ ^ 2 := by
        rw [hf.isFusionBesselFamily.norm_analysisCLM_apply_sq]
        exact (hf.2.2 _).2.1
      have hxy : hf.isFusionBesselFamily.frameCLM (hf.frameEquiv.symm f) = f :=
        hf.frameEquiv.apply_symm_apply f
      have hinner : ‖c‖ ^ 2 = RCLike.re ⟪f, hf.frameEquiv.symm f⟫_𝕜 := by
        have h1 := hf.isFusionBesselFamily.re_inner_frameCLM_self (hf.frameEquiv.symm f)
        rw [hxy, ← hf.isFusionBesselFamily.norm_analysisCLM_apply_sq] at h1
        exact h1.symm
      have hcs : ‖c‖ ^ 2 ≤ ‖f‖ * ‖hf.frameEquiv.symm f‖ := by
        rw [hinner]
        exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hy_bound : A * ‖hf.frameEquiv.symm f‖ ^ 2 ≤ ‖f‖ * ‖hf.frameEquiv.symm f‖ :=
        hy_sq.trans hcs
      have hy_le : ‖hf.frameEquiv.symm f‖ ≤ A⁻¹ * ‖f‖ := by
        by_cases hy0 : hf.frameEquiv.symm f = 0
        · simp only [hy0, norm_zero]
          exact mul_nonneg (inv_nonneg.mpr hw.pos_lower.le) (norm_nonneg f)
        have hmul : (A * ‖hf.frameEquiv.symm f‖) * ‖hf.frameEquiv.symm f‖ ≤
            ‖f‖ * ‖hf.frameEquiv.symm f‖ := by
          linarith [show A * ‖hf.frameEquiv.symm f‖ ^ 2 =
            (A * ‖hf.frameEquiv.symm f‖) * ‖hf.frameEquiv.symm f‖ by ring]
        exact (le_inv_mul_iff₀ hw.pos_lower).mpr
          (le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hy0))
      have hc_sq : ‖c‖ ^ 2 ≤ A⁻¹ * ‖f‖ ^ 2 := by
        calc ‖c‖ ^ 2 ≤ ‖f‖ * ‖hf.frameEquiv.symm f‖ := hcs
          _ ≤ ‖f‖ * (A⁻¹ * ‖f‖) := mul_le_mul_of_nonneg_left hy_le (norm_nonneg _)
          _ = A⁻¹ * ‖f‖ ^ 2 := by ring
      rw [← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_sq (norm_nonneg f),
        ← Real.sqrt_mul (inv_nonneg.mpr hw.pos_lower.le)]
      exact Real.sqrt_le_sqrt hc_sq
  · rintro ⟨B, hB, K, hK, hsurj⟩
    have hKinv : 0 < K⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hK)
    refine ⟨K⁻¹ ^ 2, max (K⁻¹ ^ 2) B, isWeavingFusionFrame_iff.mpr
      ⟨hKinv, le_max_left _ _, fun σ ↦
        (hB.isFusionBesselFamily σ).isFusionFrame_of_exists_synthesis_bound hK (hsurj σ)⟩⟩

/-- **Theorem 3.4 (uniform injective closed-range analysis characterization)**: Two weighted
subspace families `(V, v)` and `(W, w)` are weaving fusion frames for `H` iff they are weaving
fusion Bessel sequences whose weaving analysis operators satisfy a uniform lower norm bound
`α * ‖f‖ ≤ ‖T_{V W_σ}^* f‖` (hence are injective with closed range for every `σ : Set ι`). -/
theorem weavingFusionFrame_iff_analysis_closedRange_uniform
    {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ)
    {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ) :
    (∃ A B : ℝ, IsWeavingFusionFrame 𝕜 V v W w A B) ↔
      (∃ B : ℝ, ∃ hB : IsWeavingFusionBessel 𝕜 V v W w B, ∃ α > 0,
        (∀ (σ : Set ι) (f : H), α * ‖f‖ ≤ ‖(hB.isFusionBesselFamily σ).analysisCLM f‖) ∧
        (∀ σ : Set ι,
          Function.Injective (hB.isFusionBesselFamily σ).analysisCLM ∧
          IsClosed (Set.range (hB.isFusionBesselFamily σ).analysisCLM))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hw⟩
    let hB := hw.isWeavingFusionBessel
    have hlow : ∀ (σ : Set ι) (f : H),
        √A * ‖f‖ ≤ ‖(hB.isFusionBesselFamily σ).analysisCLM f‖ := by
      intro σ f
      have hsq : A * ‖f‖ ^ 2 ≤ ‖(hB.isFusionBesselFamily σ).analysisCLM f‖ ^ 2 := by
        rw [(hB.isFusionBesselFamily σ).norm_analysisCLM_apply_sq]
        exact ((hw.isFusionFrame σ).2.2 f).2.1
      rw [← Real.sqrt_sq (norm_nonneg f),
        ← Real.sqrt_sq (norm_nonneg ((hB.isFusionBesselFamily σ).analysisCLM f)),
        ← Real.sqrt_mul hw.pos_lower.le]
      exact Real.sqrt_le_sqrt hsq
    refine ⟨B, hB, √A, Real.sqrt_pos.mpr hw.pos_lower, hlow, fun σ ↦ ?_⟩
    have hsurj : Function.Surjective (hB.isFusionBesselFamily σ).synthesisCLM := by
      intro f
      obtain ⟨B', hB', K, _, hpre⟩ :=
        (weavingFusionFrame_iff_surjective_synthesis_uniform v w).mp ⟨A, B, hw⟩
      obtain ⟨c, hc, _⟩ := hpre σ f
      have heq : (hB.isFusionBesselFamily σ).synthesisCLM =
          (hB'.isFusionBesselFamily σ).synthesisCLM := by
        ext d
        exact ((hB.isFusionBesselFamily σ).hasSum_synthesisCLM d).unique
          ((hB'.isFusionBesselFamily σ).hasSum_synthesisCLM d)
      exact ⟨c, heq ▸ hc⟩
    simpa [(hB.isFusionBesselFamily σ).adjoint_synthesisCLM] using
      (surjective_iff_injective_and_isClosed_range_adjoint
        (hB.isFusionBesselFamily σ).synthesisCLM).mp hsurj
  · rintro ⟨B, hB, α, hα, hlow, _⟩
    refine ⟨α ^ 2, max (α ^ 2) B, isWeavingFusionFrame_iff.mpr
      ⟨sq_pos_of_pos hα, le_max_left _ _, fun σ ↦ ?_⟩⟩
    have hσ := (hB.isFusionBesselFamily σ).mono (le_max_right (α ^ 2) B)
    refine isFusionFrame_iff.mpr ⟨sq_pos_of_pos hα, le_max_left _ _, fun f ↦
      ⟨hσ.summable f, ?_, hσ.tsum_le f⟩⟩
    rw [← (hB.isFusionBesselFamily σ).norm_analysisCLM_apply_sq]
    calc α ^ 2 * ‖f‖ ^ 2 = (α * ‖f‖) ^ 2 := by ring
      _ ≤ ‖(hB.isFusionBesselFamily σ).analysisCLM f‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hlow σ f) 2

end FrameOperators

end Papers.arxiv_2409_01288

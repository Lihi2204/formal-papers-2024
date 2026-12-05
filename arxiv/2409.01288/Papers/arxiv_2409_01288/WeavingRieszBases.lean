module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Bhandari, "A note on weaving fusion
   frames", arXiv:2409.01288, https://arxiv.org/abs/2409.01288. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01288.LocalFramesAndOperators

/-!
# Orthogonal Complements of Woven Direct Sums and Weaving Fusion Riesz Bases

Orthogonal complement identities for woven Hilbert direct sums, definitions of weaving fusion
Riesz bases and orthonormal weaving fusion bases, bijective synthesis and analysis operator
characterizations, and the theorem that every `(A, B)`-weaving fusion Riesz basis is an
`(A, B)`-weaving fusion frame with identical bounds.

## Main declarations

- Orthogonal complements: `orthogonal_directSumSubmodule_weave`,
  `orthogonal_relative_directSumSubmodule_weave`.
- Weaving fusion Riesz bases & orthonormal weaving fusion bases:
  `IsWeavingFusionRieszBasis`, `IsOrthonormalWeavingFusionBasis`,
  `isOrthonormalWeavingFusionBasis_of_hasSum_starProjection`,
  `IsOrthonormalWeavingFusionBasis.isWeavingFusionRieszBasis`.
- Operator characterizations & frame corollary:
  `bijective_iff_bijective_adjoint`,
  `weavingFusionRieszBasis_iff_synthesis_bijective`,
  `weavingFusionRieszBasis_iff_analysis_bijective`,
  `ambientSynthesisCLM_range_and_ker_of_bijective`,
  `IsWeavingFusionRieszBasis.isWeavingFusionFrame`.

## Source correspondence

Corresponds to Lemma 3.5, the definitions of weaving fusion Riesz basis and orthonormal weaving
fusion basis (Equation (6)), and Theorem 3.6 in Section 3 of Animesh Bhandari, "A note on weaving
fusion frames" (`arXiv:2409.01288v1`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2409_01288

/-! ### Lemma 3.5: Orthogonal complements in woven `ℓ²` Hilbert direct sums -/

section OrthogonalDirectSums

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Lemma 3.5 (ambient `𝓛_H^2` form)**: For any two families `U, X : ι → Submodule 𝕜 H` and any
`σ : Set ι`, the orthogonal complement of `𝓛_{U X_σ}^2` in `𝓛_H^2` is
`(⨁_{i ∈ σ} U_iᗮ ⊕ ⨁_{i ∈ σᶜ} X_iᗮ)_{ℓ²}`. -/
theorem orthogonal_directSumSubmodule_weave (U X : ι → Submodule 𝕜 H) (σ : Set ι) :
    (directSumSubmodule 𝕜 (weaveSubspaces U X σ))ᗮ =
      directSumSubmodule 𝕜 (weaveSubspaces (fun i ↦ (U i)ᗮ) (fun i ↦ (X i)ᗮ) σ) := by
  ext f
  rw [mem_orthogonal_directSumSubmodule_iff, mem_directSumSubmodule_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ σ
  · simp [hi]
  · simp [hi]

/-- **Lemma 3.5 (relative form)**: If `U_i ≤ V_i` and `X_i ≤ W_i` for all `i : ι`, the relative
orthogonal complement of `𝓛_{U X_σ}^2` inside `𝓛_{V W_σ}^2` equals
`(⨁_{i ∈ σ} (U_iᗮ ⊓ V_i) ⊕ ⨁_{i ∈ σᶜ} (X_iᗮ ⊓ W_i))_{ℓ²}`. -/
theorem orthogonal_relative_directSumSubmodule_weave (U V X W : ι → Submodule 𝕜 H) (σ : Set ι) :
    (directSumSubmodule 𝕜 (weaveSubspaces U X σ))ᗮ ⊓
        directSumSubmodule 𝕜 (weaveSubspaces V W σ) =
      directSumSubmodule 𝕜
        (weaveSubspaces (fun i ↦ (U i)ᗮ ⊓ V i) (fun i ↦ (X i)ᗮ ⊓ W i) σ) := by
  ext f
  simp only [Submodule.mem_inf, mem_orthogonal_directSumSubmodule_iff, mem_directSumSubmodule_iff]
  refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hi1 := h1 i
    have hi2 := h2 i
    by_cases hi : i ∈ σ
    · simp only [weaveSubspaces_apply_of_mem _ _ hi] at hi1 hi2 ⊢
      exact ⟨hi1, hi2⟩
    · simp only [weaveSubspaces_apply_of_notMem _ _ hi] at hi1 hi2 ⊢
      exact ⟨hi1, hi2⟩
  · have hi' := h i
    by_cases hi : i ∈ σ
    · simp only [weaveSubspaces_apply_of_mem _ _ hi] at hi' ⊢
      exact hi'.1
    · simp only [weaveSubspaces_apply_of_notMem _ _ hi] at hi' ⊢
      exact hi'.1
  · have hi' := h i
    by_cases hi : i ∈ σ
    · simp only [weaveSubspaces_apply_of_mem _ _ hi] at hi' ⊢
      exact hi'.2
    · simp only [weaveSubspaces_apply_of_notMem _ _ hi] at hi' ⊢
      exact hi'.2

end OrthogonalDirectSums

/-! ### Weaving fusion Riesz bases and orthonormal weaving fusion bases -/

section WeavingRieszDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Two weighted subspace families `(V, v)` and `(W, w)` are `(A, B)`-weaving fusion Riesz bases
for `H` if `0 < A ≤ B` and for every `σ : Set ι`, the woven family `(U_σ, u_σ)` has dense linear
span in `H` and satisfies the two-sided Riesz synthesis bounds on all finite subsets `s : Finset ι`
and coefficient families `c : ∀ i : ι, weaveSubspaces V W σ i`. -/
def IsWeavingFusionRieszBasis (V : ι → Submodule 𝕜 H) (v : ι → ℝ)
    (W : ι → Submodule 𝕜 H) (w : ι → ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ σ : Set ι,
    Dense (Submodule.span 𝕜 (⋃ i : ι, (weaveSubspaces V W σ i : Set H)) : Set H) ∧
      ∀ (s : Finset ι) (c : ∀ i : ι, weaveSubspaces V W σ i),
        A * (∑ i ∈ s, ‖c i‖ ^ 2) ≤
          ‖∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (c i : H)‖ ^ 2 ∧
        ‖∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (c i : H)‖ ^ 2 ≤
          B * (∑ i ∈ s, ‖c i‖ ^ 2)

variable (𝕜) in
/-- Definitional equation for `IsWeavingFusionRieszBasis`. -/
theorem isWeavingFusionRieszBasis_def (V : ι → Submodule 𝕜 H) (v : ι → ℝ)
    (W : ι → Submodule 𝕜 H) (w : ι → ℝ) (A B : ℝ) :
    IsWeavingFusionRieszBasis 𝕜 V v W w A B =
      (0 < A ∧ A ≤ B ∧ ∀ σ : Set ι,
        Dense (Submodule.span 𝕜 (⋃ i : ι, (weaveSubspaces V W σ i : Set H)) : Set H) ∧
          ∀ (s : Finset ι) (c : ∀ i : ι, weaveSubspaces V W σ i),
            A * (∑ i ∈ s, ‖c i‖ ^ 2) ≤
              ‖∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (c i : H)‖ ^ 2 ∧
            ‖∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (c i : H)‖ ^ 2 ≤
              B * (∑ i ∈ s, ‖c i‖ ^ 2)) := rfl

/-- Characterization of `IsWeavingFusionRieszBasis`. -/
@[simp, grind =]
theorem isWeavingFusionRieszBasis_iff {V : ι → Submodule 𝕜 H} {v : ι → ℝ}
    {W : ι → Submodule 𝕜 H} {w : ι → ℝ} {A B : ℝ} :
    IsWeavingFusionRieszBasis 𝕜 V v W w A B ↔
      0 < A ∧ A ≤ B ∧ ∀ σ : Set ι,
        Dense (Submodule.span 𝕜 (⋃ i : ι, (weaveSubspaces V W σ i : Set H)) : Set H) ∧
          ∀ (s : Finset ι) (c : ∀ i : ι, weaveSubspaces V W σ i),
            A * (∑ i ∈ s, ‖c i‖ ^ 2) ≤
              ‖∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (c i : H)‖ ^ 2 ∧
            ‖∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (c i : H)‖ ^ 2 ≤
              B * (∑ i ∈ s, ‖c i‖ ^ 2) := Iff.rfl

/-- Positivity of the lower weaving fusion Riesz bound. -/
theorem IsWeavingFusionRieszBasis.pos_lower {V : ι → Submodule 𝕜 H} {v : ι → ℝ}
    {W : ι → Submodule 𝕜 H} {w : ι → ℝ} {A B : ℝ}
    (h : IsWeavingFusionRieszBasis 𝕜 V v W w A B) : 0 < A := h.1

/-- Ordering `A ≤ B` of weaving fusion Riesz bounds. -/
theorem IsWeavingFusionRieszBasis.lower_le_upper {V : ι → Submodule 𝕜 H} {v : ι → ℝ}
    {W : ι → Submodule 𝕜 H} {w : ι → ℝ} {A B : ℝ}
    (h : IsWeavingFusionRieszBasis 𝕜 V v W w A B) : A ≤ B := h.2.1

/-- Positivity of the upper weaving fusion Riesz bound. -/
theorem IsWeavingFusionRieszBasis.pos_upper {V : ι → Submodule 𝕜 H} {v : ι → ℝ}
    {W : ι → Submodule 𝕜 H} {w : ι → ℝ} {A B : ℝ}
    (h : IsWeavingFusionRieszBasis 𝕜 V v W w A B) : 0 < B := h.1.trans_le h.2.1

/-- Completeness of every woven subspace family in a weaving fusion Riesz basis. -/
theorem IsWeavingFusionRieszBasis.dense_span {V : ι → Submodule 𝕜 H} {v : ι → ℝ}
    {W : ι → Submodule 𝕜 H} {w : ι → ℝ} {A B : ℝ}
    (h : IsWeavingFusionRieszBasis 𝕜 V v W w A B) (σ : Set ι) :
    Dense (Submodule.span 𝕜 (⋃ i : ι, (weaveSubspaces V W σ i : Set H)) : Set H) :=
  (h.2.2 σ).1

variable (𝕜) in
/-- Two subspace families `V, W : ι → Submodule 𝕜 H` form an orthonormal weaving fusion basis for
`H` if for every `σ : Set ι`, the woven projections resolve the identity (`∑' i, P_{U_{σ,i}} f = f`)
and distinct woven subspaces are mutually orthogonal. -/
def IsOrthonormalWeavingFusionBasis (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (W : ι → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] : Prop :=
  ∀ σ : Set ι,
    (∀ f : H, HasSum (fun i : ι ↦ (weaveSubspaces V W σ i).starProjection f) f) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ x ∈ weaveSubspaces V W σ i, ∀ y ∈ weaveSubspaces V W σ j,
        ⟪x, y⟫_𝕜 = 0

/-- Resolution of the identity by orthogonal projections automatically implies pairwise
orthogonality of the subspaces, yielding an orthonormal weaving fusion basis. -/
theorem isOrthonormalWeavingFusionBasis_of_hasSum_starProjection
    {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    (hsum : ∀ (σ : Set ι) (f : H),
      HasSum (fun i : ι ↦ (weaveSubspaces V W σ i).starProjection f) f) :
    IsOrthonormalWeavingFusionBasis 𝕜 V W := by
  classical
  intro σ
  refine ⟨hsum σ, fun i j hij x hx y hy ↦ ?_⟩
  have hpi : (weaveSubspaces V W σ i).starProjection x = x :=
    (weaveSubspaces V W σ i).starProjection_eq_self_iff.mpr hx
  have hinner_sum : HasSum (fun k : ι ↦ ⟪(weaveSubspaces V W σ k).starProjection x, x⟫_𝕜)
      ⟪x, x⟫_𝕜 :=
    (((continuous_id.inner continuous_const).tendsto x).comp (hsum σ x)).congr
      fun s ↦ sum_inner s _ x
  have hterm_re : ∀ k : ι,
      RCLike.re ⟪(weaveSubspaces V W σ k).starProjection x, x⟫_𝕜 =
        ‖(weaveSubspaces V W σ k).starProjection x‖ ^ 2 := fun k ↦ by
    have h0 := (weaveSubspaces V W σ k).starProjection_inner_eq_zero x
      ((weaveSubspaces V W σ k).starProjection x)
      ((weaveSubspaces V W σ k).starProjection_apply_mem x)
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [← inner_conj_symm ((weaveSubspaces V W σ k).starProjection x) x,
      RCLike.conj_re, h0, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hre : HasSum (fun k : ι ↦ ‖(weaveSubspaces V W σ k).starProjection x‖ ^ 2) (‖x‖ ^ 2) := by
    have h1 := (RCLike.reCLM.hasSum hinner_sum).congr_fun fun k ↦ (hterm_re k).symm
    have hxx : RCLike.re ⟪x, x⟫_𝕜 = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    simpa [hxx] using h1
  have hnonneg : ∀ k : ι, 0 ≤ ‖(weaveSubspaces V W σ k).starProjection x‖ ^ 2 := fun _ ↦ sq_nonneg _
  have hj_le : ‖(weaveSubspaces V W σ i).starProjection x‖ ^ 2 +
      ‖(weaveSubspaces V W σ j).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hfin := hre.summable.sum_le_tsum ({i, j} : Finset ι) fun k _ ↦ hnonneg k
    rw [Finset.sum_pair hij, hre.tsum_eq] at hfin
    exact hfin
  rw [hpi] at hj_le
  have hpj0 : (weaveSubspaces V W σ j).starProjection x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have h0 := (weaveSubspaces V W σ j).starProjection_inner_eq_zero x y hy
  rw [hpj0, sub_zero] at h0
  exact h0

/-- Every orthonormal weaving fusion basis is a `(1, 1)`-weaving fusion Riesz basis with unit
weights `1`. -/
theorem IsOrthonormalWeavingFusionBasis.isWeavingFusionRieszBasis
    {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    (h : IsOrthonormalWeavingFusionBasis 𝕜 V W) :
    IsWeavingFusionRieszBasis 𝕜 V (fun _ ↦ 1) W (fun _ ↦ 1) 1 1 := by
  refine isWeavingFusionRieszBasis_iff.mpr ⟨zero_lt_one, le_rfl, fun σ ↦ ⟨?_, fun s c ↦ ?_⟩⟩
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    intro f _
    exact mem_closure_of_tendsto ((h σ).1 f)
      (Eventually.of_forall fun t ↦ Submodule.sum_mem _ fun i _ ↦
        Submodule.subset_span (Set.mem_iUnion.mpr
          ⟨i, (weaveSubspaces V W σ i).starProjection_apply_mem f⟩))
  · have horth : OrthogonalFamily 𝕜 (fun i : ι ↦ weaveSubspaces V W σ i)
        (fun i : ι ↦ (weaveSubspaces V W σ i).subtypeₗᵢ) :=
      fun i j hij (a : weaveSubspaces V W σ i) (b : weaveSubspaces V W σ j) ↦
        (h σ).2 hij a.1 a.2 b.1 b.2
    have hpyth : ‖∑ i ∈ s, (weaveSubspaces V W σ i).subtypeₗᵢ (c i)‖ ^ 2 =
        ∑ i ∈ s, ‖c i‖ ^ 2 := by
      simpa using horth.norm_sum c s
    have hsum_eq : ∑ i ∈ s, (weaveWeights (fun _ ↦ 1) (fun _ ↦ 1) σ i : 𝕜) • (c i : H) =
        ∑ i ∈ s, (weaveSubspaces V W σ i).subtypeₗᵢ (c i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hw1 : weaveWeights (fun _ ↦ 1) (fun _ ↦ 1) σ i = 1 := by
        by_cases hi : i ∈ σ <;> simp [hi]
      simp [hw1]
    rw [hsum_eq, hpyth]
    exact ⟨by simp, by simp⟩

end WeavingRieszDefs

/-! ### Theorem 3.6: Bijective synthesis/analysis operators and identical frame bounds -/

section WeavingRieszOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Bounded bijectivity duality on Hilbert spaces: `T : E →L[𝕜] F` is bijective iff its Hilbert
adjoint `T.adjoint : F →L[𝕜] E` is bijective. -/
theorem bijective_iff_bijective_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) :
    Function.Bijective T ↔ Function.Bijective T.adjoint := by
  have h1 : Function.Surjective T ↔
      Function.Injective T.adjoint ∧ IsClosed (Set.range T.adjoint) :=
    surjective_iff_injective_and_isClosed_range_adjoint T
  have h2 : Function.Surjective T.adjoint ↔
      Function.Injective T ∧ IsClosed (Set.range T) := by
    simpa [T.adjoint_adjoint] using surjective_iff_injective_and_isClosed_range_adjoint T.adjoint
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨(h1.mp hsurj).1, ?_⟩,
    fun ⟨hinj', hsurj'⟩ ↦ ⟨(h2.mp hsurj').1, ?_⟩⟩
  · have hclosed : IsClosed (Set.range T) := by
      rw [Set.range_eq_univ.mpr hsurj]
      exact isClosed_univ
    exact h2.mpr ⟨hinj, hclosed⟩
  · have hclosed' : IsClosed (Set.range T.adjoint) := by
      rw [Set.range_eq_univ.mpr hsurj']
      exact isClosed_univ
    exact h1.mpr ⟨hinj', hclosed'⟩

/-- Completeness of woven subspaces when `V i` and `W i` are closed in `H`. -/
theorem completeSpace_weave_of_closed
    {V : ι → Submodule 𝕜 H} (hV : ∀ i, IsClosed (V i : Set H))
    {W : ι → Submodule 𝕜 H} (hW : ∀ i, IsClosed (W i : Set H))
    (σ : Set ι) (i : ι) : CompleteSpace (weaveSubspaces V W σ i) := by
  have hcl : IsClosed ((weaveSubspaces V W σ i : Submodule 𝕜 H) : Set H) := by
    by_cases hi : i ∈ σ
    · rw [weaveSubspaces_apply_of_mem _ _ hi]; exact hV i
    · rw [weaveSubspaces_apply_of_notMem _ _ hi]; exact hW i
  exact hcl.completeSpace_coe

/-- **Theorem 3.6 (bijective synthesis characterization)**: For two weighted families `(V, v)` and
`(W, w)` of closed subspaces of a Hilbert space `H`, `(V, v)` and `(W, w)` are weaving fusion
Riesz bases for `H` iff they are weaving fusion Bessel sequences whose weaving synthesis operators
`T_{V W_σ} : 𝓛_{V W_σ}^2 →L[𝕜] H` are bijective with a uniform lower bound
`α * ‖c‖ ≤ ‖T_{V W_σ} c‖`. -/
theorem weavingFusionRieszBasis_iff_synthesis_bijective
    {V : ι → Submodule 𝕜 H} (hV : ∀ i, IsClosed (V i : Set H)) (v : ι → ℝ)
    {W : ι → Submodule 𝕜 H} (hW : ∀ i, IsClosed (W i : Set H)) (w : ι → ℝ) :
    (∃ A B : ℝ, IsWeavingFusionRieszBasis 𝕜 V v W w A B) ↔
      (∃ B : ℝ, ∃ hB : IsWeavingFusionBessel 𝕜 V v W w B, ∃ α > 0,
        ∀ σ : Set ι,
          have : ∀ i, CompleteSpace (weaveSubspaces V W σ i) :=
            completeSpace_weave_of_closed hV hW σ
          Function.Bijective ((hB.isFusionBesselFamily σ).synthesisCLM) ∧
          ∀ c : FusionDirectSum 𝕜 (weaveSubspaces V W σ),
            α * ‖c‖ ≤ ‖(hB.isFusionBesselFamily σ).synthesisCLM c‖) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hr⟩
    have hB_bessel : IsWeavingFusionBessel 𝕜 V v W w B := by
      refine isWeavingFusionBessel_iff.mpr ⟨hr.pos_upper.le, fun σ ↦ ?_⟩
      refine isFusionBesselFamily_iff.mpr ⟨hr.pos_upper.le, fun f ↦ ?_⟩
      have hfin : ∀ s : Finset ι,
          ∑ i ∈ s, weaveWeights v w σ i ^ 2 *
            ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := fun s ↦ by
        set S := ∑ i ∈ s, weaveWeights v w σ i ^ 2 *
            ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2
        by_cases hS : S = 0
        · rw [hS]; exact mul_nonneg hr.pos_upper.le (sq_nonneg _)
        have hS_pos : 0 < S := lt_of_le_of_ne
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (Ne.symm hS)
        let c : ∀ i : ι, weaveSubspaces V W σ i := fun i ↦
          (weaveWeights v w σ i : 𝕜) • (weaveSubspaces V W σ i).orthogonalProjectionOnto f
        have hcnorm : ∑ i ∈ s, ‖c i‖ ^ 2 = S := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [c, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
          rfl
        let vec : H := ∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (c i : H)
        have hinner : S ≤ ‖vec‖ * ‖f‖ := by
          have hS_eq : ((S : ℝ) : 𝕜) = ⟪vec, f⟫_𝕜 := by
            rw [sum_inner]
            have hterm_inner : ∀ i ∈ s,
                ⟪(weaveWeights v w σ i : 𝕜) • (c i : H), f⟫_𝕜 =
                  ((weaveWeights v w σ i ^ 2 *
                    ‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2 : ℝ) : 𝕜) := by
              intro i _
              change ⟪(weaveWeights v w σ i : 𝕜) •
                ((weaveWeights v w σ i : 𝕜) • (weaveSubspaces V W σ i).starProjection f), f⟫_𝕜 = _
              rw [smul_smul, inner_smul_left, map_mul, RCLike.conj_ofReal]
              have hproj : ⟪(weaveSubspaces V W σ i).starProjection f, f⟫_𝕜 =
                  ((‖(weaveSubspaces V W σ i).starProjection f‖ ^ 2 : ℝ) : 𝕜) := by
                have h0 := (weaveSubspaces V W σ i).starProjection_inner_eq_zero f
                  ((weaveSubspaces V W σ i).starProjection f)
                  ((weaveSubspaces V W σ i).starProjection_apply_mem f)
                rw [inner_sub_left, sub_eq_zero] at h0
                rw [← inner_conj_symm ((weaveSubspaces V W σ i).starProjection f) f, h0,
                  inner_self_eq_norm_sq_to_K]
                rw [map_pow, RCLike.conj_ofReal, ← RCLike.ofReal_pow]
              rw [hproj]
              push_cast
              ring
            rw [Finset.sum_congr rfl hterm_inner, ← RCLike.ofReal_sum]
          calc S = RCLike.re ((S : ℝ) : 𝕜) := (RCLike.ofReal_re S).symm
            _ = RCLike.re ⟪vec, f⟫_𝕜 := by rw [hS_eq]
            _ ≤ ‖⟪vec, f⟫_𝕜‖ := RCLike.re_le_norm _
            _ ≤ ‖vec‖ * ‖f‖ := norm_inner_le_norm _ _
        have hvec_sq : ‖vec‖ ^ 2 ≤ B * S := by
          rw [← hcnorm]
          exact ((hr.2.2 σ).2 s c).2
        have hS_sq : S ^ 2 ≤ (B * S) * ‖f‖ ^ 2 := by
          calc S ^ 2 ≤ (‖vec‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ hS_pos.le hinner 2
            _ = ‖vec‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
            _ ≤ (B * S) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hvec_sq (sq_nonneg _)
        have hS_mul : S * S ≤ (B * ‖f‖ ^ 2) * S := by linarith [show S ^ 2 = S * S by ring]
        exact le_of_mul_le_mul_right hS_mul hS_pos
      have hs := summable_of_sum_le (fun _ ↦ by positivity) hfin
      exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
    refine ⟨B, hB_bessel, √A, Real.sqrt_pos.mpr hr.pos_lower, fun σ ↦ ?_⟩
    have : ∀ i, CompleteSpace (weaveSubspaces V W σ i) :=
      completeSpace_weave_of_closed hV hW σ
    let T := (hB_bessel.isFusionBesselFamily σ).synthesisCLM
    have hlow_lp : ∀ c : FusionDirectSum 𝕜 (weaveSubspaces V W σ), √A * ‖c‖ ≤ ‖T c‖ := by
      intro c
      have hhas := lp.hasSum_single (E := fun i : ι ↦ weaveSubspaces V W σ i)
        (p := 2) (by norm_num) c
      have hsq_lim : Tendsto (fun s : Finset ι ↦
          A * ‖∑ i ∈ s, lp.single 2 i (c i)‖ ^ 2) atTop (𝓝 (A * ‖c‖ ^ 2)) :=
        ((continuous_const.mul (continuous_norm.pow 2)).tendsto c).comp hhas
      have hT_lim : Tendsto (fun s : Finset ι ↦
          ‖T (∑ i ∈ s, lp.single 2 i (c i))‖ ^ 2) atTop (𝓝 (‖T c‖ ^ 2)) :=
        (((continuous_norm.pow 2).comp T.continuous).tendsto c).comp hhas
      have hfin_le : ∀ s : Finset ι,
          A * ‖∑ i ∈ s, lp.single 2 i (c i)‖ ^ 2 ≤ ‖T (∑ i ∈ s, lp.single 2 i (c i))‖ ^ 2 := by
        intro s
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hnorm_sum : ‖∑ i ∈ s, lp.single 2 i (c i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
          have hn := lp.norm_sum_single (E := fun i : ι ↦ weaveSubspaces V W σ i)
            (p := 2) (by rw [h2]; positivity) (fun i ↦ c i) s
          rw [h2] at hn
          simpa [Real.rpow_two] using hn
        have hT_sum : T (∑ i ∈ s, lp.single 2 i (c i)) =
            ∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (c i : H) := by
          dsimp [T]
          rw [map_sum]
          simp_rw [(hB_bessel.isFusionBesselFamily σ).synthesisCLM_single]
        rw [hnorm_sum, hT_sum]
        exact ((hr.2.2 σ).2 s (fun i ↦ c i)).1
      have hsq : A * ‖c‖ ^ 2 ≤ ‖T c‖ ^ 2 := le_of_tendsto_of_tendsto hsq_lim hT_lim
        (Eventually.of_forall hfin_le)
      rw [← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_sq (norm_nonneg (T c)),
        ← Real.sqrt_mul hr.pos_lower.le]
      exact Real.sqrt_le_sqrt hsq
    have hinj : Function.Injective T := fun c₁ c₂ heq ↦ by
      have h0 : √A * ‖c₁ - c₂‖ ≤ 0 := by simpa [map_sub, heq] using hlow_lp (c₁ - c₂)
      exact sub_eq_zero.mp (norm_eq_zero.mp
        (le_antisymm (nonpos_of_mul_nonpos_right h0 (Real.sqrt_pos.mpr hr.pos_lower))
          (norm_nonneg _)))
    have hclosed : IsClosed (Set.range T) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u y hu hlim
      choose d hd using hu
      have hcauchy : CauchySeq d := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (√A * ε)
          (mul_pos (Real.sqrt_pos.mpr hr.pos_lower) hε)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        simp only [dist_eq_norm] at hN ⊢
        have h1 : √A * ‖d m - d n‖ ≤ ‖u m - u n‖ := by
          simpa [hd m, hd n, map_sub] using hlow_lp (d m - d n)
        exact lt_of_mul_lt_mul_left (h1.trans_lt (hN m hm n hn)) (Real.sqrt_nonneg A)
      obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hcauchy
      exact ⟨c₀, tendsto_nhds_unique
        ((T.continuous.tendsto c₀).comp hc₀ |>.congr fun n ↦ hd n) hlim⟩
    have hdense : Dense (LinearMap.range (T : FusionDirectSum 𝕜 (weaveSubspaces V W σ) →ₗ[𝕜] H) :
        Set H) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
      intro f _
      have hspan_le : Submodule.span 𝕜 (⋃ i : ι, (weaveSubspaces V W σ i : Set H)) ≤
          LinearMap.range (T : FusionDirectSum 𝕜 (weaveSubspaces V W σ) →ₗ[𝕜] H) := by
        rw [Submodule.span_le]
        rintro x ⟨_, ⟨i, rfl⟩, hx⟩
        by_cases hx0 : x = 0
        · subst hx0; exact Submodule.zero_mem _
        have hw_ne : weaveWeights v w σ i ≠ 0 := by
          intro hw0
          let c0 : ∀ k : ι, weaveSubspaces V W σ k := fun k ↦
            if hk : k = i then hk ▸ ⟨x, hx⟩ else 0
          have hd0 := ((hr.2.2 σ).2 ({i} : Finset ι) c0).1
          have hsum0 : ∑ k ∈ ({i} : Finset ι), (weaveWeights v w σ k : 𝕜) • (c0 k : H) = 0 := by
            simp [c0, hw0]
          rw [hsum0, norm_zero, zero_pow two_ne_zero] at hd0
          have hpos : 0 < A * ‖x‖ ^ 2 :=
            mul_pos hr.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hx0))
          have hle : A * ‖x‖ ^ 2 ≤ A * ∑ k ∈ ({i} : Finset ι), ‖c0 k‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hr.pos_lower.le
            simp [c0]
          linarith
        refine ⟨lp.single 2 i
          ((weaveWeights v w σ i : 𝕜)⁻¹ • (⟨x, hx⟩ : weaveSubspaces V W σ i)), ?_⟩
        change T (lp.single 2 i _) = x
        rw [(hB_bessel.isFusionBesselFamily σ).synthesisCLM_single]
        change (weaveWeights v w σ i : 𝕜) • ((weaveWeights v w σ i : 𝕜)⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hw_ne), one_smul]
      exact (Submodule.topologicalClosure_mono hspan_le) (hr.dense_span σ f)
    have hsurj : Function.Surjective T := by
      have hcl' : IsClosed
          (LinearMap.range (T : FusionDirectSum 𝕜 (weaveSubspaces V W σ) →ₗ[𝕜] H) : Set H) :=
        hclosed
      change Function.Surjective (T : FusionDirectSum 𝕜 (weaveSubspaces V W σ) →ₗ[𝕜] H)
      rw [← LinearMap.range_eq_top, ← hcl'.submodule_topologicalClosure_eq]
      exact Submodule.dense_iff_topologicalClosure_eq_top.mp hdense
    exact ⟨⟨hinj, hsurj⟩, hlow_lp⟩
  · rintro ⟨B, hB, α, hα, hbij⟩
    refine ⟨α ^ 2, max (α ^ 2) B, isWeavingFusionRieszBasis_iff.mpr
      ⟨sq_pos_of_pos hα, le_max_left _ _, fun σ ↦ ?_⟩⟩
    have : ∀ i, CompleteSpace (weaveSubspaces V W σ i) :=
      completeSpace_weave_of_closed hV hW σ
    let T := (hB.isFusionBesselFamily σ).synthesisCLM
    refine ⟨?_, fun s c ↦ ?_⟩
    · rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
      intro f _
      obtain ⟨d, rfl⟩ := (hbij σ).1.2 f
      exact mem_closure_of_tendsto ((hB.isFusionBesselFamily σ).hasSum_synthesisCLM d)
        (Eventually.of_forall fun t ↦ Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, (d i).2⟩)))
    · let d : FusionDirectSum 𝕜 (weaveSubspaces V W σ) :=
        ∑ i ∈ s, lp.single 2 i (c i)
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hd_norm : ‖d‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
        have hn := lp.norm_sum_single (E := fun i : ι ↦ weaveSubspaces V W σ i)
          (p := 2) (by rw [h2]; positivity) (fun i ↦ c i) s
        rw [h2] at hn
        simpa [d, Real.rpow_two] using hn
      have hTd : T d = ∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (c i : H) := by
        dsimp [T, d]
        rw [map_sum]
        simp_rw [(hB.isFusionBesselFamily σ).synthesisCLM_single]
      rw [← hd_norm, ← hTd]
      refine ⟨?_, ?_⟩
      · calc α ^ 2 * ‖d‖ ^ 2 = (α * ‖d‖) ^ 2 := by ring
          _ ≤ ‖T d‖ ^ 2 := pow_le_pow_left₀ (by positivity) ((hbij σ).2 d) 2
      · calc ‖T d‖ ^ 2 ≤ (‖T‖ * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm d) 2
          _ ≤ (√B * ‖d‖) ^ 2 := pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (hB.isFusionBesselFamily σ).norm_synthesisCLM_le
                (norm_nonneg _)) 2
          _ = B * ‖d‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.nonneg]
          _ ≤ max (α ^ 2) B * ‖d‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- **Theorem 3.6 (bijective analysis characterization)**: Two weighted families `(V, v)` and
`(W, w)` of closed subspaces of `H` are weaving fusion Riesz bases for `H` iff they are weaving
fusion Bessel sequences whose weaving analysis operators `T_{V W_σ}^* : H →L[𝕜] 𝓛_{V W_σ}^2` are
bijective with a uniform lower bound `α * ‖f‖ ≤ ‖T_{V W_σ}^* f‖`. -/
theorem weavingFusionRieszBasis_iff_analysis_bijective
    {V : ι → Submodule 𝕜 H} (hV : ∀ i, IsClosed (V i : Set H)) (v : ι → ℝ)
    {W : ι → Submodule 𝕜 H} (hW : ∀ i, IsClosed (W i : Set H)) (w : ι → ℝ) :
    (∃ A B : ℝ, IsWeavingFusionRieszBasis 𝕜 V v W w A B) ↔
      (∃ B : ℝ, ∃ hB : IsWeavingFusionBessel 𝕜 V v W w B, ∃ α > 0,
        ∀ σ : Set ι,
          have : ∀ i, CompleteSpace (weaveSubspaces V W σ i) :=
            completeSpace_weave_of_closed hV hW σ
          Function.Bijective ((hB.isFusionBesselFamily σ).analysisCLM) ∧
          ∀ f : H, α * ‖f‖ ≤ ‖(hB.isFusionBesselFamily σ).analysisCLM f‖) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hr⟩
    obtain ⟨B₀, hB₀, α, hα, hbij⟩ :=
      (weavingFusionRieszBasis_iff_synthesis_bijective hV v hW w).mp ⟨A, B, hr⟩
    refine ⟨B₀, hB₀, α, hα, fun σ ↦ ?_⟩
    have : ∀ i, CompleteSpace (weaveSubspaces V W σ i) :=
      completeSpace_weave_of_closed hV hW σ
    have hTs_bij : Function.Bijective (hB₀.isFusionBesselFamily σ).analysisCLM := by
      simpa [(hB₀.isFusionBesselFamily σ).adjoint_synthesisCLM] using
        (bijective_iff_bijective_adjoint (hB₀.isFusionBesselFamily σ).synthesisCLM).mp (hbij σ).1
    refine ⟨hTs_bij, fun f ↦ ?_⟩
    by_cases hf0 : f = 0
    · simp [hf0]
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    obtain ⟨c, hc⟩ := (hbij σ).1.2 f
    by_cases hc0 : c = 0
    · exfalso; apply hf0; rw [← hc, hc0, map_zero]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hinner : ‖f‖ ^ 2 ≤ ‖c‖ * ‖(hB₀.isFusionBesselFamily σ).analysisCLM f‖ := by
      calc ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) f).symm
        _ = RCLike.re ⟪(hB₀.isFusionBesselFamily σ).synthesisCLM c, f⟫_𝕜 := by rw [hc]
        _ = RCLike.re ⟪c, (hB₀.isFusionBesselFamily σ).analysisCLM f⟫_𝕜 :=
            congrArg RCLike.re ((hB₀.isFusionBesselFamily σ).inner_synthesisCLM_left c f)
        _ ≤ ‖c‖ * ‖(hB₀.isFusionBesselFamily σ).analysisCLM f‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : α * ‖f‖ * ‖c‖ ≤ ‖c‖ * ‖(hB₀.isFusionBesselFamily σ).analysisCLM f‖ := by
      calc α * ‖f‖ * ‖c‖ = (α * ‖c‖) * ‖f‖ := by ring
        _ ≤ ‖(hB₀.isFusionBesselFamily σ).synthesisCLM c‖ * ‖f‖ :=
            mul_le_mul_of_nonneg_right ((hbij σ).2 c) (norm_nonneg _)
        _ = ‖f‖ ^ 2 := by rw [hc]; ring
        _ ≤ ‖c‖ * ‖(hB₀.isFusionBesselFamily σ).analysisCLM f‖ := hinner
    exact le_of_mul_le_mul_left (by linarith) hc_pos
  · rintro ⟨B, hB, α, hα, hbij⟩
    refine (weavingFusionRieszBasis_iff_synthesis_bijective hV v hW w).mpr
      ⟨B, hB, α, hα, fun σ ↦ ?_⟩
    have : ∀ i, CompleteSpace (weaveSubspaces V W σ i) :=
      completeSpace_weave_of_closed hV hW σ
    have hT_bij : Function.Bijective (hB.isFusionBesselFamily σ).synthesisCLM := by
      refine (bijective_iff_bijective_adjoint
        (hB.isFusionBesselFamily σ).synthesisCLM).mpr ?_
      simpa [(hB.isFusionBesselFamily σ).adjoint_synthesisCLM] using (hbij σ).1
    refine ⟨hT_bij, fun c ↦ ?_⟩
    by_cases hc0 : c = 0
    · simp [hc0]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    obtain ⟨f, hf⟩ := (hbij σ).1.2 c
    by_cases hf0 : f = 0
    · exfalso; apply hc0; rw [← hf, hf0, map_zero]
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hinner : ‖c‖ ^ 2 ≤ ‖(hB.isFusionBesselFamily σ).synthesisCLM c‖ * ‖f‖ := by
      calc ‖c‖ ^ 2 = RCLike.re ⟪c, c⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) c).symm
        _ = RCLike.re ⟪c, (hB.isFusionBesselFamily σ).analysisCLM f⟫_𝕜 := by rw [hf]
        _ = RCLike.re ⟪(hB.isFusionBesselFamily σ).synthesisCLM c, f⟫_𝕜 :=
            congrArg RCLike.re ((hB.isFusionBesselFamily σ).inner_synthesisCLM_left c f).symm
        _ ≤ ‖(hB.isFusionBesselFamily σ).synthesisCLM c‖ * ‖f‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : α * ‖c‖ * ‖f‖ ≤ ‖(hB.isFusionBesselFamily σ).synthesisCLM c‖ * ‖f‖ := by
      calc α * ‖c‖ * ‖f‖ = (α * ‖f‖) * ‖c‖ := by ring
        _ ≤ ‖(hB.isFusionBesselFamily σ).analysisCLM f‖ * ‖c‖ :=
            mul_le_mul_of_nonneg_right ((hbij σ).2 f) (norm_nonneg _)
        _ = ‖c‖ ^ 2 := by rw [hf]; ring
        _ ≤ ‖(hB.isFusionBesselFamily σ).synthesisCLM c‖ * ‖f‖ := hinner
    exact le_of_mul_le_mul_right h2 hf_pos

/-- **Theorem 3.6 (ambient kernel and range characterization)**: When the woven synthesis
operator `T_{V W_σ} : 𝓛_{V W_σ}^2 →L[𝕜] H` is bijective, its ambient extension
`ambientSynthesisCLM : 𝓛_H^2 →L[𝕜] H` has range `⊤` (`H`) and kernel equal to
`(𝓛_{V W_σ}^2)ᗮ = (⨁_{i ∈ σ} V_iᗮ ⊕ ⨁_{i ∈ σᶜ} W_iᗮ)_{ℓ²}`. -/
theorem ambientSynthesisCLM_range_and_ker_of_bijective
    {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ)
    {W : ι → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ)
    {B : ℝ} (hB : IsWeavingFusionBessel 𝕜 V v W w B) (σ : Set ι)
    (hbij : Function.Bijective (hB.isFusionBesselFamily σ).synthesisCLM) :
    LinearMap.range
        ((hB.isFusionBesselFamily σ).ambientSynthesisCLM :
          AmbientDirectSum ι H →ₗ[𝕜] H) = ⊤ ∧
      LinearMap.ker
        ((hB.isFusionBesselFamily σ).ambientSynthesisCLM :
          AmbientDirectSum ι H →ₗ[𝕜] H) =
        directSumSubmodule 𝕜 (weaveSubspaces (fun i ↦ (V i)ᗮ) (fun i ↦ (W i)ᗮ) σ) := by
  have hU_comp : CompleteSpace (directSumSubmodule 𝕜 (weaveSubspaces V W σ)) := by
    rw [← range_directSumIncl]
    exact (directSumIncl _).isometry.isUniformEmbedding.isComplete_range.completeSpace_coe
  let U := directSumSubmodule 𝕜 (weaveSubspaces V W σ)
  let e := directSumSubmoduleEquiv (weaveSubspaces V W σ)
  refine ⟨?_, ?_⟩
  · rw [LinearMap.range_eq_top]
    intro f
    obtain ⟨c, hc⟩ := hbij.2 f
    refine ⟨(e c : AmbientDirectSum ι H), ?_⟩
    change (hB.isFusionBesselFamily σ).synthesisCLM
      (e.symm (U.orthogonalProjectionOnto (e c : AmbientDirectSum ι H))) = f
    have hproj : U.orthogonalProjectionOnto (e c : AmbientDirectSum ι H) = e c :=
      Subtype.ext (U.starProjection_eq_self_iff.mpr (e c).2)
    rw [hproj, e.symm_apply_apply]
    exact hc
  · rw [← orthogonal_directSumSubmodule_weave]
    ext x
    simp only [LinearMap.mem_ker]
    change (hB.isFusionBesselFamily σ).synthesisCLM
      (e.symm (U.orthogonalProjectionOnto x)) = 0 ↔ x ∈ Uᗮ
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hc0 : e.symm (U.orthogonalProjectionOnto x) = 0 :=
        hbij.1 (hx.trans (map_zero _).symm)
      have hp0 : U.starProjection x = 0 := by
        have h1 : U.orthogonalProjectionOnto x = 0 := by
          simpa using congrArg e hc0
        exact congrArg Subtype.val h1
      rw [Submodule.mem_orthogonal]
      intro u hu
      have h0 := U.starProjection_inner_eq_zero x u hu
      rw [hp0, sub_zero] at h0
      rw [← inner_conj_symm, h0, map_zero]
    · have hp0 : U.starProjection x = 0 :=
        U.eq_starProjection_of_mem_of_inner_eq_zero U.zero_mem (fun u hu ↦ by
          rw [sub_zero, ← inner_conj_symm, (Submodule.mem_orthogonal U x).mp hx u hu, map_zero])
      have hp0' : U.orthogonalProjectionOnto x = 0 := Subtype.ext hp0
      rw [hp0', map_zero, map_zero]

/-- **Theorem 3.6 (frame bound equality)**: Every `(A, B)`-weaving fusion Riesz basis is an
`(A, B)`-weaving fusion frame with the exact same bounds `A` and `B`. -/
theorem IsWeavingFusionRieszBasis.isWeavingFusionFrame
    {V : ι → Submodule 𝕜 H} (hV : ∀ i, IsClosed (V i : Set H)) {v : ι → ℝ}
    {W : ι → Submodule 𝕜 H} (hW : ∀ i, IsClosed (W i : Set H)) {w : ι → ℝ}
    {A B : ℝ} (hr : IsWeavingFusionRieszBasis 𝕜 V v W w A B) :
    IsWeavingFusionFrame 𝕜 V v W w A B := by
  classical
  obtain ⟨B₀, hB₀, α, hα, hbij⟩ :=
    (weavingFusionRieszBasis_iff_synthesis_bijective hV v hW w).mp ⟨A, B, hr⟩
  refine isWeavingFusionFrame_iff.mpr ⟨hr.pos_lower, hr.lower_le_upper, fun σ ↦ ?_⟩
  have : ∀ i, CompleteSpace (weaveSubspaces V W σ i) :=
    completeSpace_weave_of_closed hV hW σ
  let T := (hB₀.isFusionBesselFamily σ).synthesisCLM
  let T_star := (hB₀.isFusionBesselFamily σ).analysisCLM
  have hT_bij : Function.Bijective T := (hbij σ).1
  have hT_bounds : ∀ d : FusionDirectSum 𝕜 (weaveSubspaces V W σ),
      A * ‖d‖ ^ 2 ≤ ‖T d‖ ^ 2 ∧ ‖T d‖ ^ 2 ≤ B * ‖d‖ ^ 2 := by
    intro d
    have hhas := lp.hasSum_single (E := fun i : ι ↦ weaveSubspaces V W σ i)
      (p := 2) (by norm_num) d
    have hlow_lim : Tendsto (fun s : Finset ι ↦
        A * ‖∑ i ∈ s, lp.single 2 i (d i)‖ ^ 2) atTop (𝓝 (A * ‖d‖ ^ 2)) :=
      ((continuous_const.mul (continuous_norm.pow 2)).tendsto d).comp hhas
    have hupp_lim : Tendsto (fun s : Finset ι ↦
        B * ‖∑ i ∈ s, lp.single 2 i (d i)‖ ^ 2) atTop (𝓝 (B * ‖d‖ ^ 2)) :=
      ((continuous_const.mul (continuous_norm.pow 2)).tendsto d).comp hhas
    have hT_lim : Tendsto (fun s : Finset ι ↦
        ‖T (∑ i ∈ s, lp.single 2 i (d i))‖ ^ 2) atTop (𝓝 (‖T d‖ ^ 2)) :=
      (((continuous_norm.pow 2).comp T.continuous).tendsto d).comp hhas
    have hfin : ∀ s : Finset ι,
        A * ‖∑ i ∈ s, lp.single 2 i (d i)‖ ^ 2 ≤ ‖T (∑ i ∈ s, lp.single 2 i (d i))‖ ^ 2 ∧
        ‖T (∑ i ∈ s, lp.single 2 i (d i))‖ ^ 2 ≤ B * ‖∑ i ∈ s, lp.single 2 i (d i)‖ ^ 2 := by
      intro s
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hnorm_sum : ‖∑ i ∈ s, lp.single 2 i (d i)‖ ^ 2 = ∑ i ∈ s, ‖d i‖ ^ 2 := by
        have hn := lp.norm_sum_single (E := fun i : ι ↦ weaveSubspaces V W σ i)
          (p := 2) (by rw [h2]; positivity) (fun i ↦ d i) s
        rw [h2] at hn
        simpa [Real.rpow_two] using hn
      have hT_sum : T (∑ i ∈ s, lp.single 2 i (d i)) =
          ∑ i ∈ s, (weaveWeights v w σ i : 𝕜) • (d i : H) := by
        dsimp [T]
        rw [map_sum]
        simp_rw [(hB₀.isFusionBesselFamily σ).synthesisCLM_single]
      rw [hnorm_sum, hT_sum]
      exact (hr.2.2 σ).2 s (fun i ↦ d i)
    exact ⟨le_of_tendsto_of_tendsto hlow_lim hT_lim (Eventually.of_forall fun s ↦ (hfin s).1),
      le_of_tendsto_of_tendsto hT_lim hupp_lim (Eventually.of_forall fun s ↦ (hfin s).2)⟩
  refine isFusionFrame_iff.mpr ⟨hr.pos_lower, hr.lower_le_upper, fun f ↦ ?_⟩
  refine ⟨(hB₀.isFusionBesselFamily σ).summable f, ?_, ?_⟩
  · rw [← (hB₀.isFusionBesselFamily σ).norm_analysisCLM_apply_sq]
    change A * ‖f‖ ^ 2 ≤ ‖T_star f‖ ^ 2
    by_cases hf0 : f = 0
    · simp [hf0]
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    obtain ⟨d, hd⟩ := hT_bij.2 f
    by_cases hd0 : d = 0
    · exfalso; apply hf0; rw [← hd, hd0, map_zero]
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hinner : ‖f‖ ^ 2 ≤ ‖d‖ * ‖T_star f‖ := by
      calc ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) f).symm
        _ = RCLike.re ⟪T d, f⟫_𝕜 := by rw [hd]
        _ = RCLike.re ⟪d, T_star f⟫_𝕜 :=
            congrArg RCLike.re ((hB₀.isFusionBesselFamily σ).inner_synthesisCLM_left d f)
        _ ≤ ‖d‖ * ‖T_star f‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hlow_d : A * ‖d‖ ^ 2 ≤ ‖f‖ ^ 2 := by rw [← hd]; exact (hT_bounds d).1
    have h4 : A * ‖f‖ ^ 2 * ‖d‖ ^ 2 ≤ ‖d‖ ^ 2 * ‖T_star f‖ ^ 2 := by
      calc A * ‖f‖ ^ 2 * ‖d‖ ^ 2
          = (A * ‖d‖ ^ 2) * ‖f‖ ^ 2 := by ring
        _ ≤ ‖f‖ ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hlow_d (sq_nonneg _)
        _ = (‖f‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (‖d‖ * ‖T_star f‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hinner 2
        _ = ‖d‖ ^ 2 * ‖T_star f‖ ^ 2 := mul_pow _ _ 2
    exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hd_pos)
  · rw [← (hB₀.isFusionBesselFamily σ).norm_analysisCLM_apply_sq]
    change ‖T_star f‖ ^ 2 ≤ B * ‖f‖ ^ 2
    by_cases hTs0 : T_star f = 0
    · rw [hTs0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hr.pos_upper.le (sq_nonneg _)
    have hTs_pos : 0 < ‖T_star f‖ := norm_pos_iff.mpr hTs0
    have hinner : ‖T_star f‖ ^ 2 ≤ ‖T (T_star f)‖ * ‖f‖ := by
      calc ‖T_star f‖ ^ 2 = RCLike.re ⟪T_star f, T_star f⟫_𝕜 :=
            (inner_self_eq_norm_sq (𝕜 := 𝕜) _).symm
        _ = RCLike.re ⟪T (T_star f), f⟫_𝕜 :=
            congrArg RCLike.re
              ((hB₀.isFusionBesselFamily σ).inner_synthesisCLM_left (T_star f) f).symm
        _ ≤ ‖T (T_star f)‖ * ‖f‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hupp_Ts : ‖T (T_star f)‖ ^ 2 ≤ B * ‖T_star f‖ ^ 2 := (hT_bounds (T_star f)).2
    have h4 : ‖T_star f‖ ^ 2 * ‖T_star f‖ ^ 2 ≤ ‖T_star f‖ ^ 2 * (B * ‖f‖ ^ 2) := by
      calc ‖T_star f‖ ^ 2 * ‖T_star f‖ ^ 2
          = (‖T_star f‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (‖T (T_star f)‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hinner 2
        _ = ‖T (T_star f)‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (B * ‖T_star f‖ ^ 2) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hupp_Ts (sq_nonneg _)
        _ = ‖T_star f‖ ^ 2 * (B * ‖f‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left h4 (sq_pos_of_pos hTs_pos)

end WeavingRieszOperators

end Papers.arxiv_2409_01288

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "Continuous K-biframes in Hilbert spaces", arXiv:2402.16573,
   https://arxiv.org/abs/2402.16573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ContinuousFrame.Biframe
public import Papers.arxiv_2402_16573.Preliminaries
public import Papers.arxiv_2402_16573.BiframeOperator

/-!
# Operator-Theoretic Characterizations of Continuous K-Biframes

Formalization of the operator-theoretic characterizations of continuous $K$-biframes in
Karara and Rossafi, *Continuous $K$-biframes in Hilbert spaces* (`arXiv:2402.16573`,
Propositions 3.6 & 3.9 and Theorems 3.7, 3.8, 3.10, 3.11, 3.12, 3.13, and 3.14), stated over
`RCLike 𝕜` under standard Lean axioms.

## Main declarations
- Symmetry under swapping `(X, Y)`:
  `isContinuousKBiframeWithBounds_swap_iff_of_operator_eq`,
  `isContinuousKBiframeWithBounds_swap_iff`, `isContinuousKBiframe_swap_iff`.
- Loewner operator characterization `S_{X, Y} ≥ A K K^*`:
  `isContinuousKBiframeWithBounds_iff_norm_adjoint_le`,
  `isContinuousKBiframeWithBounds_iff_loewner`.
- Transformation under bounded and invertible operators:
  `isContinuousKBiframeWithBounds_map_clm`,
  `isContinuousKBiframe_map_isUnit_iff_of_range_eq`,
  `isContinuousKBiframe_map_isUnit_iff_of_commute`.
- Range-inclusion monotonicity via Douglas's theorem:
  `isContinuousKBiframeWithBounds_of_range_le`, `isContinuousKBiframe_of_range_le`.
- Invertibility of the continuous biframe operator on `ran(K)`:
  `norm_le_norm_pseudoInverse_mul_norm_adjoint`,
  `biframeOperator_lowerBound_on_range`, `biframeOperator_boundedBelow_on_range`,
  `biframeOperator_boundedBelow_on_range_complex`,
  `isUnit_compression_biframeOperator_range`.
- Surjectivity, subspace restriction, and invertibility criteria:
  `surjective_of_isContinuousKBiframe_comp`,
  `isContinuousKBiframeWithBounds_codRestrict_range`,
  `isContinuousKBiframe_codRestrict_range`,
  `isUnit_of_isContinuousKBiframe_comp_and_adjoint`,
  `isContinuousKBiframeWithBounds_of_coisometry`,
  `isContinuousKBiframe_of_coisometry`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2402_16573

open InnerProductSpace

/-! ### Symmetry under swapping `(X, Y)` -/

section SwapSymmetry

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]

private lemma integrable_swap_inner_mul {μ : Measure Ω} {X Y : Ω → H} {f g : H}
    (hInt : Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ) :
    Integrable (fun ω ↦ ⟪Y ω, g⟫_𝕜 * ⟪f, X ω⟫_𝕜) μ := by
  have heq : (fun ω ↦ ⟪Y ω, g⟫_𝕜 * ⟪f, X ω⟫_𝕜) =
      fun ω ↦ starRingEnd 𝕜 (⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) := by
    ext ω
    rw [mul_comm, map_mul, inner_conj_symm, inner_conj_symm]
  rw [heq]
  refine hInt.norm.mono' (RCLike.continuous_conj.comp_aestronglyMeasurable hInt.1)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [RCLike.norm_conj, le_rfl]

private lemma isContinuousKBiframeWithBounds_swap [CompleteSpace H]
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) :
    IsContinuousKBiframeWithBounds 𝕜 μ Y X K A B := by
  rw [isContinuousKBiframeWithBounds_iff]
  refine ⟨h.lower_pos, h.le, h.weaklyMeasurable_right, h.weaklyMeasurable_left, fun f ↦ ?_⟩
  have heq_fn : (fun ω ↦ ⟪Y ω, f⟫_𝕜 * ⟪f, X ω⟫_𝕜) =
      fun ω ↦ starRingEnd 𝕜 (⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜) := by
    ext ω
    rw [mul_comm, map_mul, inner_conj_symm, inner_conj_symm]
  have hint_eq : ∫ ω, ⟪Y ω, f⟫_𝕜 * ⟪f, X ω⟫_𝕜 ∂μ = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ := by
    rw [heq_fn, integral_conj, ← h.re_integral_eq f]
    exact RCLike.conj_ofReal _
  refine ⟨integrable_swap_inner_mul (h.integrable f), ?_, ?_, ?_⟩
  · rw [hint_eq]; exact h.re_integral_eq f
  · rw [hint_eq]; exact h.lower_bound f
  · rw [hint_eq]; exact h.upper_bound f

/-- Assuming off-diagonal integrability and symmetry `S_{X, Y} = S_{Y, X}` of the continuous
biframe operators, `(X, Y)` is a continuous `(A, B)`-`K`-biframe if and only if `(Y, X)` is. -/
theorem isContinuousKBiframeWithBounds_swap_iff_of_operator_eq [CompleteSpace H]
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}
    (hInt : ∀ f g : H, Integrable (fun ω ↦ ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜) μ)
    (hSymm : biframeOperator 𝕜 μ X Y = biframeOperator 𝕜 μ Y X) :
    IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B ↔
      IsContinuousKBiframeWithBounds 𝕜 μ Y X K A B := by
  have hIntYX : ∀ f g : H, Integrable (fun ω ↦ ⟪Y ω, f⟫_𝕜 * ⟪g, X ω⟫_𝕜) μ :=
    fun f g ↦ integrable_swap_inner_mul (hInt g f)
  have hint_eq : ∀ f : H,
      ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜 ∂μ = ∫ ω, ⟪Y ω, f⟫_𝕜 * ⟪f, X ω⟫_𝕜 ∂μ := fun f ↦ by
    rw [← inner_biframeOperator_right hInt f f, ← inner_biframeOperator_right hIntYX f f, hSymm]
  have hdir : ∀ {U V : Ω → H},
      (∀ f g : H, Integrable (fun ω ↦ ⟪V ω, f⟫_𝕜 * ⟪g, U ω⟫_𝕜) μ) →
      (∀ f : H, ∫ ω, ⟪U ω, f⟫_𝕜 * ⟪f, V ω⟫_𝕜 ∂μ = ∫ ω, ⟪V ω, f⟫_𝕜 * ⟪f, U ω⟫_𝕜 ∂μ) →
      IsContinuousKBiframeWithBounds 𝕜 μ U V K A B →
      IsContinuousKBiframeWithBounds 𝕜 μ V U K A B := by
    intro U V hIntVU heq hUV
    rw [isContinuousKBiframeWithBounds_iff]
    refine ⟨hUV.lower_pos, hUV.le, hUV.weaklyMeasurable_right, hUV.weaklyMeasurable_left,
      fun f ↦ ⟨hIntVU f f, ?_, ?_, ?_⟩⟩
    · rw [← heq f]; exact hUV.re_integral_eq f
    · rw [← heq f]; exact hUV.lower_bound f
    · rw [← heq f]; exact hUV.upper_bound f
  exact ⟨hdir hIntYX hint_eq, hdir hInt fun f ↦ (hint_eq f).symm⟩

/-- Unconditionally, `(X, Y)` is a continuous `(A, B)`-`K`-biframe if and only if `(Y, X)` is,
because the biframe integral is real-valued and conjugates under swapping `X` and `Y`. -/
theorem isContinuousKBiframeWithBounds_swap_iff [CompleteSpace H]
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ} :
    IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B ↔
      IsContinuousKBiframeWithBounds 𝕜 μ Y X K A B :=
  ⟨isContinuousKBiframeWithBounds_swap, isContinuousKBiframeWithBounds_swap⟩

/-- Unconditionally, `(X, Y)` is a continuous `K`-biframe if and only if `(Y, X)` is. -/
theorem isContinuousKBiframe_swap_iff [CompleteSpace H]
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} :
    IsContinuousKBiframe 𝕜 μ X Y K ↔ IsContinuousKBiframe 𝕜 μ Y X K := by
  simp only [isContinuousKBiframe_iff, isContinuousKBiframeWithBounds_swap_iff]

end SwapSymmetry

/-! ### Loewner characterization via `S_{X, Y}` -/

section LoewnerCharacterization

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

/-- Given a continuous biframe `(X, Y)` with upper bound `B` and constants `0 < A ≤ B`, `(X, Y)` is
a continuous `(A, B)`-`K`-biframe if and only if `A * ‖K.adjoint f‖ ^ 2 ≤ Re ⟪f, S_{X, Y} f⟫`
for all `f : H`. -/
theorem isContinuousKBiframeWithBounds_iff_norm_adjoint_le
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A₀ A B : ℝ}
    (hBif : IsContinuousBiframeWithBounds 𝕜 μ X Y A₀ B) (hA : 0 < A) (hAB : A ≤ B) :
    IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B ↔
      ∀ f : H, A * ‖K.adjoint f‖ ^ 2 ≤ RCLike.re ⟪f, biframeOperator 𝕜 μ X Y f⟫_𝕜 := by
  have hInt := IsContinuousBiframeWithBounds.integrable_offDiag hBif
  refine ⟨fun h f ↦ ?_, fun hLow ↦ ?_⟩
  · rw [inner_biframeOperator_right hInt f f]
    exact h.lower_bound f
  · rw [isContinuousKBiframeWithBounds_iff]
    refine ⟨hA, hAB, hBif.weaklyMeasurable_left, hBif.weaklyMeasurable_right, fun f ↦ ?_⟩
    refine ⟨hBif.integrable f, hBif.re_integral_eq f, ?_, hBif.upper_bound f⟩
    have h1 := hLow f
    rwa [inner_biframeOperator_right hInt f f] at h1

/-- Loewner operator characterization of continuous `K`-biframes: given a continuous biframe
`(X, Y)` with upper bound `B` and `0 < A ≤ B`, `(X, Y)` is a continuous `(A, B)`-`K`-biframe if
and only if `S_{X, Y} ≥ A K K^*` in the quadratic-form order. -/
theorem isContinuousKBiframeWithBounds_iff_loewner
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A₀ A B : ℝ}
    (hBif : IsContinuousBiframeWithBounds 𝕜 μ X Y A₀ B) (hA : 0 < A) (hAB : A ≤ B) :
    IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B ↔
      ∀ f : H,
        A * RCLike.re ⟪f, (K * K.adjoint) f⟫_𝕜 ≤ RCLike.re ⟪f, biframeOperator 𝕜 μ X Y f⟫_𝕜 := by
  have hid : ∀ f : H, RCLike.re ⟪f, (K * K.adjoint) f⟫_𝕜 = ‖K.adjoint f‖ ^ 2 := fun f ↦ by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [hid]
  exact isContinuousKBiframeWithBounds_iff_norm_adjoint_le hBif hA hAB

end LoewnerCharacterization

/-! ### Range-inclusion monotonicity via Douglas's theorem -/

section RangeInclusion

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

private lemma scaled_sq_le_of_sq_le {A c x y : ℝ} (hA : 0 < A) (hc1 : 1 ≤ c)
    (hxy : x ≤ c * y) : (A / c) * x ≤ A * y := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  calc
    (A / c) * x ≤ (A / c) * (c * y) := mul_le_mul_of_nonneg_left hxy (div_nonneg hA.le hc_pos.le)
    _ = A * y := by field_simp [hc_pos.ne']

/-- If `(X, Y)` is a continuous `(A, B)`-`K`-biframe and `LinearMap.range T ≤ LinearMap.range K`,
then there exists `c ≥ 1` such that `(X, Y)` is a continuous `(A / c ^ 2, B)`-`T`-biframe. -/
theorem isContinuousKBiframeWithBounds_of_range_le
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B)
    (hRange : LinearMap.range (T : H →ₗ[𝕜] H) ≤ LinearMap.range (K : H →ₗ[𝕜] H)) :
    ∃ c : ℝ, 1 ≤ c ∧ IsContinuousKBiframeWithBounds 𝕜 μ X Y T (A / c ^ 2) B := by
  obtain ⟨c₀, hc₀, hsq⟩ := (douglas_range_le_iff_adjoint_norm_sq T K).mp hRange
  set c : ℝ := max c₀ 1
  have hc1 : 1 ≤ c := le_max_right c₀ 1
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have hcsq1 : 1 ≤ c ^ 2 := by nlinarith
  have hcsq_pos : 0 < c ^ 2 := zero_lt_one.trans_le hcsq1
  refine ⟨c, hc1, ?_⟩
  rw [isContinuousKBiframeWithBounds_iff]
  refine ⟨div_pos h.lower_pos hcsq_pos, (div_le_self h.lower_pos.le hcsq1).trans h.le,
    h.weaklyMeasurable_left, h.weaklyMeasurable_right,
    fun f ↦ ⟨h.integrable f, h.re_integral_eq f, ?_, h.upper_bound f⟩⟩
  have hTc : ‖T.adjoint f‖ ^ 2 ≤ c ^ 2 * ‖K.adjoint f‖ ^ 2 := by
    have hcc : c₀ ^ 2 ≤ c ^ 2 := by nlinarith [le_max_left c₀ 1]
    exact (hsq f).trans (mul_le_mul_of_nonneg_right hcc (sq_nonneg ‖K.adjoint f‖))
  exact (scaled_sq_le_of_sq_le h.lower_pos hcsq1 hTc).trans (h.lower_bound f)

/-- If `(X, Y)` is a continuous `K`-biframe and `LinearMap.range T ≤ LinearMap.range K`, then
`(X, Y)` is a continuous `T`-biframe. -/
theorem isContinuousKBiframe_of_range_le
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H}
    (h : IsContinuousKBiframe 𝕜 μ X Y K)
    (hRange : LinearMap.range (T : H →ₗ[𝕜] H) ≤ LinearMap.range (K : H →ₗ[𝕜] H)) :
    IsContinuousKBiframe 𝕜 μ X Y T := by
  obtain ⟨A, B, hAB⟩ := h
  obtain ⟨c, _, hT⟩ := isContinuousKBiframeWithBounds_of_range_le hAB hRange
  exact ⟨A / c ^ 2, B, hT⟩

end RangeInclusion

/-! ### Action of invertible operators -/

section InvertibleAction

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

/-- Applying any bounded linear operator `T` to a continuous `(A, B)`-`K`-biframe `(X, Y)`
produces a continuous `(T * K)`-biframe `(T ∘ X, T ∘ Y)` with bounds `A` and
`max A (B * ‖T‖ ^ 2)`. -/
theorem isContinuousKBiframeWithBounds_map_clm
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}
    (T : H →L[𝕜] H) (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B) :
    IsContinuousKBiframeWithBounds 𝕜 μ (fun ω ↦ T (X ω)) (fun ω ↦ T (Y ω))
      (T * K) A (max A (B * ‖T‖ ^ 2)) := by
  rw [isContinuousKBiframeWithBounds_iff]
  refine ⟨h.lower_pos, le_max_left A (B * ‖T‖ ^ 2),
    h.weaklyMeasurable_left.comp_clm T, h.weaklyMeasurable_right.comp_clm T, fun f ↦ ?_⟩
  have hfn : (fun ω ↦ ⟪T (X ω), f⟫_𝕜 * ⟪f, T (Y ω)⟫_𝕜) =
      fun ω ↦ ⟪X ω, T.adjoint f⟫_𝕜 * ⟪T.adjoint f, Y ω⟫_𝕜 := by
    ext ω
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hint : ∫ ω, ⟪T (X ω), f⟫_𝕜 * ⟪f, T (Y ω)⟫_𝕜 ∂μ =
      ∫ ω, ⟪X ω, T.adjoint f⟫_𝕜 * ⟪T.adjoint f, Y ω⟫_𝕜 ∂μ := by rw [hfn]
  have hadj_mul : (T * K).adjoint f = K.adjoint (T.adjoint f) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply]
  refine ⟨by rw [hfn]; exact h.integrable (T.adjoint f),
    by rw [hint]; exact h.re_integral_eq (T.adjoint f),
    by rw [hint, hadj_mul]; exact h.lower_bound (T.adjoint f), ?_⟩
  rw [hint]
  have hnorm_adj : ‖T.adjoint f‖ ≤ ‖T‖ * ‖f‖ := by
    have h1 := ContinuousLinearMap.le_opNorm T.adjoint f
    rwa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T] at h1
  have hsq_le : ‖T.adjoint f‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_adj 2
  calc
    RCLike.re (∫ ω, ⟪X ω, T.adjoint f⟫_𝕜 * ⟪T.adjoint f, Y ω⟫_𝕜 ∂μ)
        ≤ B * ‖T.adjoint f‖ ^ 2 := h.upper_bound (T.adjoint f)
    _ ≤ B * (‖T‖ * ‖f‖) ^ 2 := mul_le_mul_of_nonneg_left hsq_le h.upper_pos.le
    _ = (B * ‖T‖ ^ 2) * ‖f‖ ^ 2 := by ring
    _ ≤ max A (B * ‖T‖ ^ 2) * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖f‖)

/-- When `T` is invertible and `LinearMap.range (T * K) = LinearMap.range K`, `(X, Y)` is a
continuous `K`-biframe if and only if `(T ∘ X, T ∘ Y)` is a continuous `K`-biframe. -/
theorem isContinuousKBiframe_map_isUnit_iff_of_range_eq
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H} (hT : IsUnit T)
    (hRange : LinearMap.range ((T * K : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      LinearMap.range (K : H →ₗ[𝕜] H)) :
    IsContinuousKBiframe 𝕜 μ X Y K ↔
      IsContinuousKBiframe 𝕜 μ (fun ω ↦ T (X ω)) (fun ω ↦ T (Y ω)) K := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨A, B, hAB⟩ := h
    exact isContinuousKBiframe_of_range_le
      ⟨A, max A (B * ‖T‖ ^ 2), isContinuousKBiframeWithBounds_map_clm T hAB⟩ hRange.ge
  · obtain ⟨A, B, hAB⟩ := h
    set u := hT.unit
    set Tinv : H →L[𝕜] H := (↑u⁻¹ : H →L[𝕜] H)
    have hinv_mul : ∀ v : H, Tinv (T v) = v := fun v ↦ by
      change (Tinv * (u : H →L[𝕜] H)) v = v
      rw [u.inv_mul, one_apply_eq_self]
    have hleft : (fun ω ↦ Tinv (T (X ω))) = X := funext fun ω ↦ hinv_mul (X ω)
    have hright : (fun ω ↦ Tinv (T (Y ω))) = Y := funext fun ω ↦ hinv_mul (Y ω)
    have hBack := isContinuousKBiframeWithBounds_map_clm Tinv hAB
    rw [hleft, hright] at hBack
    have hRangeInv : LinearMap.range (K : H →ₗ[𝕜] H) ≤
        LinearMap.range ((Tinv * K : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
      rintro _ ⟨x, rfl⟩
      have hTKx : (T * K : H →L[𝕜] H) x ∈ LinearMap.range (K : H →ₗ[𝕜] H) := by
        rw [← hRange]
        exact ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := hTKx
      have hz' : K z = T (K x) := hz
      refine ⟨z, ?_⟩
      change Tinv (K z) = K x
      rw [hz', hinv_mul (K x)]
    exact isContinuousKBiframe_of_range_le
      ⟨A, max A (B * ‖Tinv‖ ^ 2), hBack⟩ hRangeInv

/-- Corollary for commuting invertible operators: if `IsUnit T` and `T * K = K * T`, then `(X, Y)`
is a continuous `K`-biframe if and only if `(T ∘ X, T ∘ Y)` is a continuous `K`-biframe. -/
theorem isContinuousKBiframe_map_isUnit_iff_of_commute
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H}
    (hT : IsUnit T) (hComm : T * K = K * T) :
    IsContinuousKBiframe 𝕜 μ X Y K ↔
      IsContinuousKBiframe 𝕜 μ (fun ω ↦ T (X ω)) (fun ω ↦ T (Y ω)) K := by
  have hRange : LinearMap.range ((T * K : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      LinearMap.range (K : H →ₗ[𝕜] H) := by
    rw [hComm]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨T x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      set u := hT.unit
      refine ⟨(↑u⁻¹ : H →L[𝕜] H) x, ?_⟩
      change K (T ((↑u⁻¹ : H →L[𝕜] H) x)) = K x
      have hTTinv : T ((↑u⁻¹ : H →L[𝕜] H) x) = x := by
        change ((u : H →L[𝕜] H) * (↑u⁻¹ : H →L[𝕜] H)) x = x
        rw [u.mul_inv, one_apply_eq_self]
      rw [hTTinv]
  exact isContinuousKBiframe_map_isUnit_iff_of_range_eq hT hRange

end InvertibleAction

/-! ### Invertibility of `S_{X, Y}` on `ran(K)` -/

section RangeInvertibility

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

private lemma re_inner_le_norm_adjoint_mul_pseudoInverse
    (T : H →L[𝕜] H) (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H))
    (u v : H) (hv : v ∈ LinearMap.range (T : H →ₗ[𝕜] H)) :
    RCLike.re ⟪u, v⟫_𝕜 ≤ (‖pseudoInverse T hT‖ * ‖T.adjoint u‖) * ‖v‖ := by
  calc
    RCLike.re ⟪u, v⟫_𝕜 = RCLike.re ⟪u, T (pseudoInverse T hT v)⟫_𝕜 := by
      rw [mul_pseudoInverse_apply_of_mem_range T hT hv]
    _ = RCLike.re ⟪T.adjoint u, pseudoInverse T hT v⟫_𝕜 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
    _ ≤ ‖⟪T.adjoint u, pseudoInverse T hT v⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖T.adjoint u‖ * ‖pseudoInverse T hT v‖ := norm_inner_le_norm _ _
    _ ≤ ‖T.adjoint u‖ * (‖pseudoInverse T hT‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
    _ = (‖pseudoInverse T hT‖ * ‖T.adjoint u‖) * ‖v‖ := by ring

/-- If `K : H →L[𝕜] H` has closed range and `f ∈ LinearMap.range K`, then
`‖f‖ ≤ ‖pseudoInverse K hK‖ * ‖K.adjoint f‖`. -/
theorem norm_le_norm_pseudoInverse_mul_norm_adjoint
    (K : H →L[𝕜] H) (hK : IsClosed (LinearMap.range (K : H →ₗ[𝕜] H) : Set H))
    {f : H} (hf : f ∈ LinearMap.range (K : H →ₗ[𝕜] H)) :
    ‖f‖ ≤ ‖pseudoInverse K hK‖ * ‖K.adjoint f‖ := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have h1 := re_inner_le_norm_adjoint_mul_pseudoInverse K hK f f hf
    rw [inner_self_eq_norm_sq_to_K] at h1
    norm_cast at h1
    nlinarith

private lemma re_inner_biframeOperator_ge_on_range
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B)
    (hK : IsClosed (LinearMap.range (K : H →ₗ[𝕜] H) : Set H))
    {f : H} (hf : f ∈ LinearMap.range (K : H →ₗ[𝕜] H)) :
    (A / max (‖pseudoInverse K hK‖ ^ 2) 1) * ‖f‖ ^ 2 ≤
      RCLike.re ⟪f, biframeOperator 𝕜 μ X Y f⟫_𝕜 := by
  set C : ℝ := max (‖pseudoInverse K hK‖ ^ 2) 1
  have hfsq : ‖f‖ ^ 2 ≤ C * ‖K.adjoint f‖ ^ 2 := by
    have h1 : ‖f‖ ^ 2 ≤ ‖pseudoInverse K hK‖ ^ 2 * ‖K.adjoint f‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg f)
        (norm_le_norm_pseudoInverse_mul_norm_adjoint K hK hf) 2
      rwa [mul_pow] at h2
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) (sq_nonneg _))
  rw [inner_biframeOperator_right (IsContinuousKBiframeWithBounds.integrable_offDiag h) f f]
  exact (scaled_sq_le_of_sq_le h.lower_pos (le_max_right _ 1) hfsq).trans (h.lower_bound f)

/-- Lower coercivity of `S_{X, Y}` on `LinearMap.range K` for a continuous `(A, B)`-`K`-biframe
when `K` has closed range: `(A / C) * ‖f‖ ≤ ‖biframeOperator 𝕜 μ X Y f‖` for
`C = max (‖pseudoInverse K hK‖ ^ 2) 1` and all `f ∈ LinearMap.range K`. -/
theorem biframeOperator_lowerBound_on_range
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B)
    (hK : IsClosed (LinearMap.range (K : H →ₗ[𝕜] H) : Set H))
    {f : H} (hf : f ∈ LinearMap.range (K : H →ₗ[𝕜] H)) :
    (A / max (‖pseudoInverse K hK‖ ^ 2) 1) * ‖f‖ ≤ ‖biframeOperator 𝕜 μ X Y f‖ := by
  set C : ℝ := max (‖pseudoInverse K hK‖ ^ 2) 1
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hquad := re_inner_biframeOperator_ge_on_range h hK hf
    have hcs : RCLike.re ⟪f, biframeOperator 𝕜 μ X Y f⟫_𝕜 ≤
        ‖f‖ * ‖biframeOperator 𝕜 μ X Y f‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hprod : ((A / C) * ‖f‖) * ‖f‖ ≤ ‖biframeOperator 𝕜 μ X Y f‖ * ‖f‖ := by
      linarith [show ((A / C) * ‖f‖) * ‖f‖ = (A / C) * ‖f‖ ^ 2 by ring,
        show ‖biframeOperator 𝕜 μ X Y f‖ * ‖f‖ = ‖f‖ * ‖biframeOperator 𝕜 μ X Y f‖ by ring]
    exact le_of_mul_le_mul_right hprod hfn

private lemma norm_apply_le_of_isSelfAdjoint_of_re_inner_bounds
    {S : H →L[𝕜] H} (hSelf : IsSelfAdjoint S) {B : ℝ} (hB : 0 ≤ B)
    (hNonneg : ∀ u : H, 0 ≤ RCLike.re ⟪u, S u⟫_𝕜)
    (hUpper : ∀ u : H, RCLike.re ⟪u, S u⟫_𝕜 ≤ B * ‖u‖ ^ 2) (f : H) :
    ‖S f‖ ≤ B * ‖f‖ := by
  by_cases hSf : S f = 0
  · simp [hSf, mul_nonneg hB (norm_nonneg f)]
  · have hSfn : 0 < ‖S f‖ := norm_pos_iff.mpr hSf
    have hcs : ∀ u v : H,
        (RCLike.re ⟪u, S v⟫_𝕜) ^ 2 ≤ RCLike.re ⟪u, S u⟫_𝕜 * RCLike.re ⟪v, S v⟫_𝕜 := by
      intro u v
      have hsym : RCLike.re ⟪v, S u⟫_𝕜 = RCLike.re ⟪u, S v⟫_𝕜 := by
        have hadj : ⟪v, S u⟫_𝕜 = starRingEnd 𝕜 ⟪u, S v⟫_𝕜 := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hSelf.adjoint_eq, inner_conj_symm]
        rw [hadj, RCLike.conj_re]
      have hpoly : ∀ t : ℝ,
          0 ≤ RCLike.re ⟪u, S u⟫_𝕜 - 2 * RCLike.re ⟪u, S v⟫_𝕜 * t +
            RCLike.re ⟪v, S v⟫_𝕜 * t ^ 2 := by
        intro t
        have h1 := hNonneg (u - (t : 𝕜) • v)
        have hexp : ⟪u - (t : 𝕜) • v, S (u - (t : 𝕜) • v)⟫_𝕜 =
            ⟪u, S u⟫_𝕜 - (t : 𝕜) * ⟪u, S v⟫_𝕜 - (t : 𝕜) * ⟪v, S u⟫_𝕜 +
              ((t : 𝕜) * (t : 𝕜)) * ⟪v, S v⟫_𝕜 := by
          rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            RCLike.conj_ofReal]
          ring
        rw [hexp, map_add, map_sub, map_sub, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul,
          ← RCLike.ofReal_mul, RCLike.re_ofReal_mul, hsym] at h1
        linarith
      by_cases hv : RCLike.re ⟪v, S v⟫_𝕜 = 0
      · have hlin : ∀ t : ℝ, 0 ≤ RCLike.re ⟪u, S u⟫_𝕜 - 2 * RCLike.re ⟪u, S v⟫_𝕜 * t := fun t ↦ by
          have h := hpoly t; rw [hv, zero_mul, add_zero] at h; exact h
        have hzero : RCLike.re ⟪u, S v⟫_𝕜 = 0 := by
          by_contra hne
          have h := hlin ((RCLike.re ⟪u, S u⟫_𝕜 + 1) / (2 * RCLike.re ⟪u, S v⟫_𝕜))
          have hcancel : 2 * RCLike.re ⟪u, S v⟫_𝕜 *
              ((RCLike.re ⟪u, S u⟫_𝕜 + 1) / (2 * RCLike.re ⟪u, S v⟫_𝕜)) =
              RCLike.re ⟪u, S u⟫_𝕜 + 1 := by field_simp [hne]
          linarith
        rw [hzero]
        simp [mul_nonneg (hNonneg u) (hNonneg v)]
      · have hv_pos : 0 < RCLike.re ⟪v, S v⟫_𝕜 := lt_of_le_of_ne (hNonneg v) (Ne.symm hv)
        have hmin := hpoly (RCLike.re ⟪u, S v⟫_𝕜 / RCLike.re ⟪v, S v⟫_𝕜)
        have hcalc : RCLike.re ⟪v, S v⟫_𝕜 *
            (RCLike.re ⟪u, S u⟫_𝕜 -
              2 * RCLike.re ⟪u, S v⟫_𝕜 * (RCLike.re ⟪u, S v⟫_𝕜 / RCLike.re ⟪v, S v⟫_𝕜) +
              RCLike.re ⟪v, S v⟫_𝕜 * (RCLike.re ⟪u, S v⟫_𝕜 / RCLike.re ⟪v, S v⟫_𝕜) ^ 2) =
            RCLike.re ⟪v, S v⟫_𝕜 * RCLike.re ⟪u, S u⟫_𝕜 - (RCLike.re ⟪u, S v⟫_𝕜) ^ 2 := by
          field_simp [hv]; ring
        have hnonneg2 : 0 ≤ RCLike.re ⟪v, S v⟫_𝕜 * RCLike.re ⟪u, S u⟫_𝕜 -
            (RCLike.re ⟪u, S v⟫_𝕜) ^ 2 := by rw [← hcalc]; exact mul_nonneg hv_pos.le hmin
        nlinarith
    have hid : RCLike.re ⟪f, S (S f)⟫_𝕜 = ‖S f‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hSelf.adjoint_eq, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h4 : (‖S f‖ ^ 2) ^ 2 ≤ (B * ‖f‖) ^ 2 * ‖S f‖ ^ 2 := by
      have h1 := hcs f (S f)
      rw [hid] at h1
      calc
        (‖S f‖ ^ 2) ^ 2 ≤ RCLike.re ⟪f, S f⟫_𝕜 * RCLike.re ⟪S f, S (S f)⟫_𝕜 := h1
        _ ≤ (B * ‖f‖ ^ 2) * (B * ‖S f‖ ^ 2) :=
          mul_le_mul (hUpper f) (hUpper (S f)) (hNonneg (S f)) (mul_nonneg hB (sq_nonneg ‖f‖))
        _ = (B * ‖f‖) ^ 2 * ‖S f‖ ^ 2 := by ring
    have hsq_pos : 0 < ‖S f‖ ^ 2 := sq_pos_of_pos hSfn
    have hsq_le : ‖S f‖ ^ 2 ≤ (B * ‖f‖) ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq_le (mul_nonneg hB (norm_nonneg f))

/-- Two-sided norm bounds `(A / C) * ‖f‖ ≤ ‖S_{X, Y} f‖ ≤ B * ‖f‖` on `LinearMap.range K` for a
continuous `(A, B)`-`K`-biframe when `K` has closed range and `S_{X, Y}` is self-adjoint
(automatic over `ℂ`). -/
theorem biframeOperator_boundedBelow_on_range
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B)
    (hK : IsClosed (LinearMap.range (K : H →ₗ[𝕜] H) : Set H))
    (hSelf : IsSelfAdjoint (biframeOperator 𝕜 μ X Y))
    {f : H} (hf : f ∈ LinearMap.range (K : H →ₗ[𝕜] H)) :
    (A / max (‖pseudoInverse K hK‖ ^ 2) 1) * ‖f‖ ≤ ‖biframeOperator 𝕜 μ X Y f‖ ∧
      ‖biframeOperator 𝕜 μ X Y f‖ ≤ B * ‖f‖ := by
  refine ⟨biframeOperator_lowerBound_on_range h hK hf, ?_⟩
  have hInt := IsContinuousKBiframeWithBounds.integrable_offDiag h
  refine norm_apply_le_of_isSelfAdjoint_of_re_inner_bounds hSelf h.upper_pos.le
    (fun u ↦ ?_) (fun u ↦ ?_) f
  · rw [inner_biframeOperator_right hInt u u]
    exact (mul_nonneg h.lower_pos.le (sq_nonneg ‖K.adjoint u‖)).trans (h.lower_bound u)
  · rw [inner_biframeOperator_right hInt u u]
    exact h.upper_bound u

/-- Over `ℂ`, self-adjointness of `S_{X, Y}` holds automatically, yielding two-sided norm bounds
`(A / C) * ‖f‖ ≤ ‖S_{X, Y} f‖ ≤ B * ‖f‖` for all `f ∈ LinearMap.range K`. -/
theorem biframeOperator_boundedBelow_on_range_complex
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {μ : Measure Ω} {X Y : Ω → H'} {K : H' →L[ℂ] H'} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds ℂ μ X Y K A B)
    (hK : IsClosed (LinearMap.range (K : H' →ₗ[ℂ] H') : Set H'))
    {f : H'} (hf : f ∈ LinearMap.range (K : H' →ₗ[ℂ] H')) :
    (A / max (‖pseudoInverse K hK‖ ^ 2) 1) * ‖f‖ ≤ ‖biframeOperator ℂ μ X Y f‖ ∧
      ‖biframeOperator ℂ μ X Y f‖ ≤ B * ‖f‖ := by
  have hSelf : IsSelfAdjoint (biframeOperator ℂ μ X Y) := by
    have hSymm : ((biframeOperator ℂ μ X Y : H' →L[ℂ] H') : H' →ₗ[ℂ] H').IsSymmetric := by
      rw [LinearMap.isSymmetric_iff_inner_map_self_real]
      intro v
      change starRingEnd ℂ ⟪biframeOperator ℂ μ X Y v, v⟫_ℂ = ⟪biframeOperator ℂ μ X Y v, v⟫_ℂ
      have hR :=
        inner_biframeOperator_right (IsContinuousKBiframeWithBounds.integrable_offDiag h) v v
      calc
        starRingEnd ℂ ⟪biframeOperator ℂ μ X Y v, v⟫_ℂ
            = ⟪v, biframeOperator ℂ μ X Y v⟫_ℂ := inner_conj_symm _ _
        _ = ∫ ω, ⟪X ω, v⟫_ℂ * ⟪v, Y ω⟫_ℂ ∂μ := hR
        _ = ((RCLike.re (∫ ω, ⟪X ω, v⟫_ℂ * ⟪v, Y ω⟫_ℂ ∂μ) : ℝ) : ℂ) := (h.re_integral_eq v).symm
        _ = starRingEnd ℂ ((RCLike.re (∫ ω, ⟪X ω, v⟫_ℂ * ⟪v, Y ω⟫_ℂ ∂μ) : ℝ) : ℂ) :=
            (Complex.conj_ofReal _).symm
        _ = starRingEnd ℂ (∫ ω, ⟪X ω, v⟫_ℂ * ⟪v, Y ω⟫_ℂ ∂μ) :=
            congrArg (starRingEnd ℂ) (h.re_integral_eq v)
        _ = starRingEnd ℂ ⟪v, biframeOperator ℂ μ X Y v⟫_ℂ := congrArg (starRingEnd ℂ) hR.symm
        _ = ⟪biframeOperator ℂ μ X Y v, v⟫_ℂ := inner_conj_symm _ _
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    exact hSymm.clm_adjoint_eq
  exact biframeOperator_boundedBelow_on_range h hK hSelf hf

omit [CompleteSpace H] in
private lemma re_inner_compression_eq
    (M : Submodule 𝕜 H) [CompleteSpace M] (S : H →L[𝕜] H) (x : M) :
    ⟪x, (M.orthogonalProjectionOnto.comp (S.comp M.subtypeL)) x⟫_𝕜 = ⟪(x : H), S (x : H)⟫_𝕜 := by
  change ⟪(x : H), M.starProjection (S (x : H))⟫_𝕜 = ⟪(x : H), S (x : H)⟫_𝕜
  have horth : ⟪(x : H), S (x : H) - M.starProjection (S (x : H))⟫_𝕜 = 0 :=
    M.inner_right_of_mem_orthogonal x.2 (M.sub_starProjection_mem_orthogonal (S (x : H)))
  rw [inner_sub_right, sub_eq_zero] at horth
  exact horth.symm

/-- Invertibility of the compression `P_{ran(K)} ∘ S_{X, Y} ∘ ι_{ran(K)} : ran(K) →L[𝕜] ran(K)`
of the continuous biframe operator to the closed subspace `ran(K)`. -/
theorem isUnit_compression_biframeOperator_range
    {μ : Measure Ω} {X Y : Ω → H} {K : H →L[𝕜] H} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B)
    (hK : IsClosed (LinearMap.range (K : H →ₗ[𝕜] H) : Set H)) :
    let M := LinearMap.range (K : H →ₗ[𝕜] H)
    have : CompleteSpace M := hK.completeSpace_coe
    IsUnit (M.orthogonalProjectionOnto.comp ((biframeOperator 𝕜 μ X Y).comp M.subtypeL)) := by
  intro M _
  let S_M : M →L[𝕜] M :=
    M.orthogonalProjectionOnto.comp ((biframeOperator 𝕜 μ X Y).comp M.subtypeL)
  set C : ℝ := max (‖pseudoInverse K hK‖ ^ 2) 1
  have hAC_pos : 0 < A / C := div_pos h.lower_pos (zero_lt_one.trans_le (le_max_right _ 1))
  have hquad : ∀ x : M, (A / C) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, S_M x⟫_𝕜 := fun x ↦ by
    rw [re_inner_compression_eq M (biframeOperator 𝕜 μ X Y) x]
    exact re_inner_biframeOperator_ge_on_range h hK x.2
  have hcoerc : ∀ x : M, (A / C) * ‖x‖ ≤ ‖S_M x‖ := by
    intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hcs : RCLike.re ⟪x, S_M x⟫_𝕜 ≤ ‖x‖ * ‖S_M x‖ :=
        (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hprod : ((A / C) * ‖x‖) * ‖x‖ ≤ ‖S_M x‖ * ‖x‖ := by
        have hx := hquad x
        linarith [show ((A / C) * ‖x‖) * ‖x‖ = (A / C) * ‖x‖ ^ 2 by ring,
          show ‖S_M x‖ * ‖x‖ = ‖x‖ * ‖S_M x‖ by ring]
      exact le_of_mul_le_mul_right hprod hxn
  rw [S_M.isUnit_iff_bijective, S_M.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, ⟨(A / C)⁻¹, inv_nonneg.mpr hAC_pos.le⟩, ?_⟩
  · rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro g hg
    rw [Submodule.mem_bot]
    have hinner0 : ⟪g, S_M g⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' S_M.range.topologicalClosure g).mp hg (S_M g)
        (Submodule.le_topologicalClosure S_M.range ⟨g, rfl⟩)
    have hq := hquad g
    rw [hinner0, map_zero] at hq
    have hsq0 : ‖g‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hq hAC_pos) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · refine AddMonoidHomClass.antilipschitz_of_bound S_M fun x ↦ ?_
    calc
      ‖x‖ = (A / C)⁻¹ * ((A / C) * ‖x‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hAC_pos.ne', one_mul]
      _ ≤ (A / C)⁻¹ * ‖S_M x‖ :=
        mul_le_mul_of_nonneg_left (hcoerc x) (inv_nonneg.mpr hAC_pos.le)

end RangeInvertibility

/-! ### Surjectivity, subspace restriction, and invertibility criteria -/

section SurjectivityAndSubspace

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω]

private lemma injective_adjoint_of_denseRange {K : H →L[𝕜] H} (hK : DenseRange K) :
    Function.Injective K.adjoint := by
  intro f g hfg
  rw [← sub_eq_zero]
  have hadj0 : K.adjoint (f - g) = 0 := by rw [map_sub, sub_eq_zero]; exact hfg
  have horth_all : ∀ y : H, ⟪f - g, y⟫_𝕜 = 0 := fun y ↦ by
    refine hK.induction_on y
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun a ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj0, inner_zero_left]
  exact inner_self_eq_zero.mp (horth_all (f - g))

private lemma injective_adjoint_of_isContinuousKBiframe_comp
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H} (hK : DenseRange K)
    (hComp : IsContinuousKBiframe 𝕜 μ (fun ω ↦ T (X ω)) (fun ω ↦ T (Y ω)) K) :
    Function.Injective T.adjoint := by
  obtain ⟨A, B, h⟩ := hComp
  have hKadj := injective_adjoint_of_denseRange hK
  intro f g hfg
  rw [← sub_eq_zero]
  have hTadj0 : T.adjoint (f - g) = 0 := by rw [map_sub, sub_eq_zero]; exact hfg
  have hint0 : ∫ ω, ⟪T (X ω), f - g⟫_𝕜 * ⟪f - g, T (Y ω)⟫_𝕜 ∂μ = 0 := by
    have hfn : (fun ω ↦ ⟪T (X ω), f - g⟫_𝕜 * ⟪f - g, T (Y ω)⟫_𝕜) = fun _ ↦ (0 : 𝕜) := by
      ext ω
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_right,
        hTadj0, inner_zero_right, zero_mul]
    rw [hfn, integral_zero]
  have hlow := h.lower_bound (f - g)
  rw [hint0, map_zero] at hlow
  have hsq0 : ‖K.adjoint (f - g)‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hlow h.lower_pos) (sq_nonneg _)
  exact hKadj ((norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).trans (map_zero K.adjoint).symm)

/-- If `K` has dense range, `T` has closed range, and `(T ∘ X, T ∘ Y)` is a continuous
`K`-biframe, then `T` is surjective. -/
theorem surjective_of_isContinuousKBiframe_comp
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H}
    (hK : DenseRange K)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H))
    (hComp : IsContinuousKBiframe 𝕜 μ (fun ω ↦ T (X ω)) (fun ω ↦ T (Y ω)) K) :
    Function.Surjective T := by
  have hTadj := injective_adjoint_of_isContinuousKBiframe_comp hK hComp
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  have horth_bot : (LinearMap.range (T : H →ₗ[𝕜] H))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    have hadj0 : T.adjoint y = 0 := by
      refine ext_inner_right 𝕜 fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact (Submodule.mem_orthogonal' _ y).mp hy (T x) ⟨x, rfl⟩
    exact hTadj (hadj0.trans (map_zero T.adjoint).symm)
  have hrange_top : LinearMap.range (T : H →ₗ[𝕜] H) = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range (T : H →ₗ[𝕜] H)), horth_bot,
      Submodule.bot_orthogonal_eq_top]
  intro y
  have hy : y ∈ LinearMap.range (T : H →ₗ[𝕜] H) := by rw [hrange_top]; trivial
  exact hy

omit [CompleteSpace H] in
/-- Restriction of a bounded linear operator `K : H →L[𝕜] H` to a closed invariant submodule
`N : Submodule 𝕜 H`. -/
def codRestrictRangeCLM
    (K : H →L[𝕜] H) (N : Submodule 𝕜 H) (hInv : ∀ y ∈ N, K y ∈ N) : N →L[𝕜] N :=
  (K.comp N.subtypeL).codRestrict N fun y ↦ hInv y y.2

omit [CompleteSpace H] in
/-- Definitional equation for `codRestrictRangeCLM`. -/
theorem codRestrictRangeCLM_def
    (K : H →L[𝕜] H) (N : Submodule 𝕜 H) (hInv : ∀ y ∈ N, K y ∈ N) :
    codRestrictRangeCLM K N hInv = (K.comp N.subtypeL).codRestrict N fun y ↦ hInv y y.2 := rfl

omit [CompleteSpace H] in
/-- Coercion evaluation for `codRestrictRangeCLM`. -/
@[simp, grind =]
theorem codRestrictRangeCLM_apply
    (K : H →L[𝕜] H) (N : Submodule 𝕜 H) (hInv : ∀ y ∈ N, K y ∈ N) (y : N) :
    (codRestrictRangeCLM K N hInv y : H) = K (y : H) := rfl

/-- If `(X, Y)` is a continuous `(A, B)`-`K`-biframe and `T` has closed range and commutes with
`K`, then `(T ∘ X, T ∘ Y)` restricts to a continuous `K|_{ran(T)}`-biframe on `ran(T)` with
bounds `A / max (‖T⁺‖ ^ 2) 1` and `max (A / max (‖T⁺‖ ^ 2) 1) (B * ‖T‖ ^ 2)`. -/
theorem isContinuousKBiframeWithBounds_codRestrict_range
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H))
    (hComm : T * K = K * T) :
    let N := LinearMap.range (T : H →ₗ[𝕜] H)
    have : CompleteSpace N := hT.completeSpace_coe
    let hInv : ∀ y ∈ N, K y ∈ N := by
      rintro _ ⟨x, rfl⟩
      refine ⟨K x, ?_⟩
      change (T * K) x = (K * T) x
      rw [hComm]
    let K_N : N →L[𝕜] N := codRestrictRangeCLM K N hInv
    let C := max (‖pseudoInverse T hT‖ ^ 2) 1
    IsContinuousKBiframeWithBounds 𝕜 μ
      (fun ω ↦ (⟨T (X ω), LinearMap.mem_range_self _ _⟩ : N))
      (fun ω ↦ (⟨T (Y ω), LinearMap.mem_range_self _ _⟩ : N))
      K_N (A / C) (max (A / C) (B * ‖T‖ ^ 2)) := by
  intro N _ hInv K_N C
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right _ 1)
  have hAC_pos : 0 < A / C := div_pos h.lower_pos hC_pos
  have hadj_comm : K.adjoint * T.adjoint = T.adjoint * K.adjoint := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hComm]
  rw [isContinuousKBiframeWithBounds_iff]
  refine ⟨hAC_pos, le_max_left _ _, ?_, ?_, fun y ↦ ?_⟩
  · intro y
    have hinner : (fun ω ↦ ⟪y, (⟨T (X ω), LinearMap.mem_range_self _ _⟩ : N)⟫_𝕜) =
        fun ω ↦ ⟪T.adjoint (y : H), X ω⟫_𝕜 := by
      ext ω
      change ⟪(y : H), T (X ω)⟫_𝕜 = _
      exact (ContinuousLinearMap.adjoint_inner_left T (X ω) (y : H)).symm
    rw [hinner]
    exact h.weaklyMeasurable_left (T.adjoint (y : H))
  · intro y
    have hinner : (fun ω ↦ ⟪y, (⟨T (Y ω), LinearMap.mem_range_self _ _⟩ : N)⟫_𝕜) =
        fun ω ↦ ⟪T.adjoint (y : H), Y ω⟫_𝕜 := by
      ext ω
      change ⟪(y : H), T (Y ω)⟫_𝕜 = _
      exact (ContinuousLinearMap.adjoint_inner_left T (Y ω) (y : H)).symm
    rw [hinner]
    exact h.weaklyMeasurable_right (T.adjoint (y : H))
  · have hfn : (fun ω ↦
        ⟪(⟨T (X ω), LinearMap.mem_range_self _ _⟩ : N), y⟫_𝕜 *
          ⟪y, (⟨T (Y ω), LinearMap.mem_range_self _ _⟩ : N)⟫_𝕜) =
        fun ω ↦ ⟪X ω, T.adjoint (y : H)⟫_𝕜 * ⟪T.adjoint (y : H), Y ω⟫_𝕜 := by
      ext ω
      change ⟪T (X ω), (y : H)⟫_𝕜 * ⟪(y : H), T (Y ω)⟫_𝕜 = _
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    have hint : ∫ ω,
        ⟪(⟨T (X ω), LinearMap.mem_range_self _ _⟩ : N), y⟫_𝕜 *
          ⟪y, (⟨T (Y ω), LinearMap.mem_range_self _ _⟩ : N)⟫_𝕜 ∂μ =
        ∫ ω, ⟪X ω, T.adjoint (y : H)⟫_𝕜 * ⟪T.adjoint (y : H), Y ω⟫_𝕜 ∂μ := by rw [hfn]
    refine ⟨by rw [hfn]; exact h.integrable (T.adjoint (y : H)),
      by rw [hint]; exact h.re_integral_eq (T.adjoint (y : H)), ?_, ?_⟩
    · have hadj_norm :
          ‖K_N.adjoint y‖ ≤ ‖pseudoInverse T hT‖ * ‖K.adjoint (T.adjoint (y : H))‖ := by
        by_cases hy0 : K_N.adjoint y = 0
        · simp [hy0, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
        · have hyn : 0 < ‖K_N.adjoint y‖ := norm_pos_iff.mpr hy0
          have h1 := re_inner_le_norm_adjoint_mul_pseudoInverse T hT
            (K.adjoint (y : H)) (K_N.adjoint y : H) (K_N.adjoint y).2
          have h2 : RCLike.re ⟪K.adjoint (y : H), (K_N.adjoint y : H)⟫_𝕜 = ‖K_N.adjoint y‖ ^ 2 := by
            rw [ContinuousLinearMap.adjoint_inner_left]
            change RCLike.re ⟪y, K_N (K_N.adjoint y)⟫_𝕜 = _
            rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
            norm_cast
          have hcomm_apply : T.adjoint (K.adjoint (y : H)) = K.adjoint (T.adjoint (y : H)) :=
            (DFunLike.congr_fun hadj_comm (y : H)).symm
          have hcoe_norm : ‖(K_N.adjoint y : H)‖ = ‖K_N.adjoint y‖ := rfl
          rw [h2, hcomm_apply, hcoe_norm] at h1
          nlinarith
      have hadj_sq : ‖K_N.adjoint y‖ ^ 2 ≤ C * ‖K.adjoint (T.adjoint (y : H))‖ ^ 2 := by
        have h1 : ‖K_N.adjoint y‖ ^ 2 ≤
            ‖pseudoInverse T hT‖ ^ 2 * ‖K.adjoint (T.adjoint (y : H))‖ ^ 2 := by
          have h2 := pow_le_pow_left₀ (norm_nonneg _) hadj_norm 2
          rwa [mul_pow] at h2
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) (sq_nonneg _))
      rw [hint]
      exact (scaled_sq_le_of_sq_le h.lower_pos (le_max_right _ 1) hadj_sq).trans
        (h.lower_bound (T.adjoint (y : H)))
    · rw [hint]
      have hnorm_adj : ‖T.adjoint (y : H)‖ ≤ ‖T‖ * ‖y‖ := by
        have h1 := ContinuousLinearMap.le_opNorm T.adjoint (y : H)
        rwa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T] at h1
      have hsq_le : ‖T.adjoint (y : H)‖ ^ 2 ≤ (‖T‖ * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_adj 2
      calc
        RCLike.re (∫ ω, ⟪X ω, T.adjoint (y : H)⟫_𝕜 * ⟪T.adjoint (y : H), Y ω⟫_𝕜 ∂μ)
            ≤ B * ‖T.adjoint (y : H)‖ ^ 2 := h.upper_bound (T.adjoint (y : H))
        _ ≤ B * (‖T‖ * ‖y‖) ^ 2 := mul_le_mul_of_nonneg_left hsq_le h.upper_pos.le
        _ = (B * ‖T‖ ^ 2) * ‖y‖ ^ 2 := by ring
        _ ≤ max (A / C) (B * ‖T‖ ^ 2) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖y‖)

/-- Unquantified version: if `(X, Y)` is a continuous `K`-biframe and `T` has closed range and
commutes with `K`, then `(T ∘ X, T ∘ Y)` restricts to a continuous `K|_{ran(T)}`-biframe on
`ran(T)`. -/
theorem isContinuousKBiframe_codRestrict_range
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H}
    (h : IsContinuousKBiframe 𝕜 μ X Y K)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H))
    (hComm : T * K = K * T) :
    let N := LinearMap.range (T : H →ₗ[𝕜] H)
    have : CompleteSpace N := hT.completeSpace_coe
    let hInv : ∀ y ∈ N, K y ∈ N := by
      rintro _ ⟨x, rfl⟩
      refine ⟨K x, ?_⟩
      change (T * K) x = (K * T) x
      rw [hComm]
    IsContinuousKBiframe 𝕜 μ
      (fun ω ↦ (⟨T (X ω), LinearMap.mem_range_self _ _⟩ : N))
      (fun ω ↦ (⟨T (Y ω), LinearMap.mem_range_self _ _⟩ : N))
      (codRestrictRangeCLM K N hInv) := by
  obtain ⟨A, B, hAB⟩ := h
  exact ⟨_, _, isContinuousKBiframeWithBounds_codRestrict_range hAB hT hComm⟩

/-- If `K` has dense range, `T` has closed range, and both `(T ∘ X, T ∘ Y)` and
`(T.adjoint ∘ X, T.adjoint ∘ Y)` are continuous `K`-biframes, then `T` is invertible. -/
theorem isUnit_of_isContinuousKBiframe_comp_and_adjoint
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H}
    (hK : DenseRange K)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H))
    (hComp : IsContinuousKBiframe 𝕜 μ (fun ω ↦ T (X ω)) (fun ω ↦ T (Y ω)) K)
    (hAdjComp : IsContinuousKBiframe 𝕜 μ (fun ω ↦ T.adjoint (X ω)) (fun ω ↦ T.adjoint (Y ω)) K) :
    IsUnit T := by
  have hSurj : Function.Surjective T := surjective_of_isContinuousKBiframe_comp hK hT hComp
  have hInj : Function.Injective T := by
    rw [← ContinuousLinearMap.adjoint_adjoint T]
    exact injective_adjoint_of_isContinuousKBiframe_comp hK hAdjComp
  exact T.isUnit_iff_bijective.mpr ⟨hInj, hSurj⟩

/-- If `(X, Y)` is a continuous `(A, B)`-`K`-biframe and `T` is a co-isometry (`T * T.adjoint = 1`)
commuting with `K`, then `(T ∘ X, T ∘ Y)` is a continuous `(A, B)`-`K`-biframe. -/
theorem isContinuousKBiframeWithBounds_of_coisometry
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H} {A B : ℝ}
    (h : IsContinuousKBiframeWithBounds 𝕜 μ X Y K A B)
    (hCoiso : T * T.adjoint = 1) (hComm : T * K = K * T) :
    IsContinuousKBiframeWithBounds 𝕜 μ (fun ω ↦ T (X ω)) (fun ω ↦ T (Y ω)) K A B := by
  have hadj_norm_sq : ∀ v : H, ‖T.adjoint v‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
      ContinuousLinearMap.adjoint_inner_right]
    have hTT : T (T.adjoint v) = v := by
      change (T * T.adjoint) v = v
      rw [hCoiso, one_apply_eq_self]
    rw [hTT]
  have hadj_comm : K.adjoint * T.adjoint = T.adjoint * K.adjoint := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hComm]
  rw [isContinuousKBiframeWithBounds_iff]
  refine ⟨h.lower_pos, h.le,
    h.weaklyMeasurable_left.comp_clm T, h.weaklyMeasurable_right.comp_clm T, fun f ↦ ?_⟩
  have hfn : (fun ω ↦ ⟪T (X ω), f⟫_𝕜 * ⟪f, T (Y ω)⟫_𝕜) =
      fun ω ↦ ⟪X ω, T.adjoint f⟫_𝕜 * ⟪T.adjoint f, Y ω⟫_𝕜 := by
    ext ω
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hint : ∫ ω, ⟪T (X ω), f⟫_𝕜 * ⟪f, T (Y ω)⟫_𝕜 ∂μ =
      ∫ ω, ⟪X ω, T.adjoint f⟫_𝕜 * ⟪T.adjoint f, Y ω⟫_𝕜 ∂μ := by rw [hfn]
  refine ⟨by rw [hfn]; exact h.integrable (T.adjoint f),
    by rw [hint]; exact h.re_integral_eq (T.adjoint f), ?_, ?_⟩
  · rw [hint]
    have hcomm_f : K.adjoint (T.adjoint f) = T.adjoint (K.adjoint f) :=
      DFunLike.congr_fun hadj_comm f
    have hlow := h.lower_bound (T.adjoint f)
    rwa [hcomm_f, hadj_norm_sq] at hlow
  · rw [hint]
    have hup := h.upper_bound (T.adjoint f)
    rwa [hadj_norm_sq] at hup

/-- Unquantified version: if `(X, Y)` is a continuous `K`-biframe and `T` is a co-isometry
commuting with `K`, then `(T ∘ X, T ∘ Y)` is a continuous `K`-biframe. -/
theorem isContinuousKBiframe_of_coisometry
    {μ : Measure Ω} {X Y : Ω → H} {K T : H →L[𝕜] H}
    (h : IsContinuousKBiframe 𝕜 μ X Y K)
    (hCoiso : T * T.adjoint = 1) (hComm : T * K = K * T) :
    IsContinuousKBiframe 𝕜 μ (fun ω ↦ T (X ω)) (fun ω ↦ T (Y ω)) K := by
  obtain ⟨A, B, hAB⟩ := h
  exact ⟨A, B, isContinuousKBiframeWithBounds_of_coisometry hAB hCoiso hComm⟩

end SurjectivityAndSubspace

end Papers.arxiv_2402_16573

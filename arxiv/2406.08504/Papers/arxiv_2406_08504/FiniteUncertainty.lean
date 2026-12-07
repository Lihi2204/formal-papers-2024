module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Donoho-Stark-Elad-Bruckstein-Ricaud-Torr\'{e}sani Uncertainty Principle", arXiv:2406.08504,
   https://arxiv.org/abs/2406.08504v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import TauCeti.Analysis.InnerProductSpace.Frame

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Classical Finite-Dimensional Uncertainty Principles

Formalization of the classical finite-dimensional uncertainty principles presented in the
introductory section of K. Mahesh Krishna, *Noncommutative
Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle* (`arXiv:2406.08504v2`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`UNCERTAINTY.tex`, lines 105–136)

* Support cardinality (`\|h\|_0`, line 106):
  `l0Norm`, `l0Norm_def`, `l0Norm_eq_ncard_support`, `l0Norm_zero`, `l0Norm_pos_iff`,
  `l0Norm_eq_zero_iff`, `l0Norm_le_card`, `l0Norm_comp_equiv`, `l0Norm_toLp_two`.
* Analysis support and mutual coherence (`\theta_\tau`, `\max_{j,k} |\langle \tau_j, \omega_k
  \rangle|^2`, lines 117–119, 123, 128, 133):
  `support_inner_left_eq_analysisMap`, `l0Norm_inner_left_eq_analysisMap`,
  `isParseval_iff_sum_norm_inner_left_sq`, `maxInnerSq`, `maxInnerSq_def`, `maxInnerSq_apply`,
  `norm_inner_sq_le_maxInnerSq`, `maxInnerSq_eq_sup'`, `maxInnerSq_nonneg`, `maxInnerSq_comm`,
  `norm_sq_le_one_of_isParseval`, `maxInnerSq_le_one_of_isParseval`,
  `maxInnerSq_pos_of_isParseval`.
* Ricaud–Torrésani uncertainty principle for finite Parseval frames (`\label{RT}`, lines
  126–135): `parseval_sum_inner_smul`, `one_le_maxInnerSq_mul_l0Norm`,
  `ricaud_torresani_uncertainty`.
* Elad–Bruckstein uncertainty principle for orthonormal bases (`\label{EB}`, lines 116–125):
  `elad_bruckstein_uncertainty`, `elad_bruckstein_uncertainty_repr`,
  `maxInnerSq_pos_of_orthonormalBasis`.
* Unitary discrete Fourier transform and Donoho–Stark uncertainty principle (`\label{DS}`, lines
  106–116):
  `discreteFourierTransform`, `discreteFourierTransform_def`, `discreteFourierTransform_apply`,
  `discreteFourierTransform_eq_zmod_dft`, `l0Norm_eq_ncard_comp_finEquiv_symm`,
  `l0Norm_discreteFourierTransform_eq_ncard_zmod_dft`, `euclideanDFT`, `euclideanDFT_def`,
  `euclideanDFT_apply`, `ofLp_euclideanDFT`, `euclideanDFT_eq_conj_unitaryDFT`,
  `fourierOrthonormalBasis`, `fourierOrthonormalBasis_def`, `fourierOrthonormalBasis_repr`,
  `maxInnerSq_std_fourierOrthonormalBasis`, `donoho_stark_uncertainty_euclidean`,
  `donoho_stark_uncertainty`, `donoho_stark_uncertainty_nat`.
* Saturation and redundant Parseval-frame non-vacuity witnesses:
  `finFourEvenIndicator`, `finFourEvenIndicator_def`, `finFourEvenIndicator_apply`,
  `finFourEvenIndicator_ne_zero`, `donoho_stark_saturation_finFour`,
  `mercedesBenzParsevalFrame`, `mercedesBenzParsevalFrame_def`,
  `mercedesBenzParsevalFrame_apply`, `isParseval_mercedesBenzParsevalFrame`,
  `not_linearIndependent_mercedesBenzParsevalFrame`, `ricaud_torresani_mercedesBenz_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_08504

open scoped InnerProductSpace FourierTransform

/-! ### Finite Support Count (`ℓ₀` Norm) and Quadratic Mean Inequality -/

section SupportCount

/-- Number of nonzero entries `‖v‖₀ = |supp(v)|` of a finitely indexed vector `v : ι → α`. -/
noncomputable def l0Norm {ι α : Type*} [Fintype ι] [Zero α] (v : ι → α) : ℕ := by
  classical exact (Finset.univ.filter fun i ↦ v i ≠ 0).card

/-- Pointwise evaluation of `l0Norm` as `Set.ncard` of `Function.support`. -/
@[simp, grind =]
theorem l0Norm_eq_ncard_support {ι α : Type*} [Fintype ι] [Zero α] (v : ι → α) :
    l0Norm v = (Function.support v).ncard := by
  classical
  have hsupp : Function.support v = ↑(Finset.univ.filter fun i : ι ↦ v i ≠ 0) := by
    ext i; simp [Function.mem_support]
  rw [hsupp, Set.ncard_coe_finset]; rfl

/-- Function-level characterization of `l0Norm` via `Function.support`. -/
theorem l0Norm_def {ι α : Type*} [Fintype ι] [Zero α] :
    l0Norm (ι := ι) (α := α) = fun v ↦ (Function.support v).ncard := by
  ext v; exact l0Norm_eq_ncard_support v

/-- The zero vector has `ℓ₀` support count `0`. -/
theorem l0Norm_zero {ι α : Type*} [Fintype ι] [Zero α] : l0Norm (0 : ι → α) = 0 := by simp

/-- Strict positivity of `l0Norm v` is equivalent to `v ≠ 0`. -/
theorem l0Norm_pos_iff {ι α : Type*} [Fintype ι] [Zero α] {v : ι → α} :
    0 < l0Norm v ↔ v ≠ 0 := by
  rw [l0Norm_eq_ncard_support, Set.ncard_pos (Set.toFinite _), Function.support_nonempty_iff]

/-- `l0Norm v = 0` if and only if `v = 0`. -/
theorem l0Norm_eq_zero_iff {ι α : Type*} [Fintype ι] [Zero α] {v : ι → α} :
    l0Norm v = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ by by_contra hv; exact (l0Norm_pos_iff.mpr hv).ne' h0,
   fun hv ↦ hv ▸ l0Norm_zero⟩

/-- The support count of `v : ι → α` never exceeds `Fintype.card ι`. -/
theorem l0Norm_le_card {ι α : Type*} [Fintype ι] [Zero α] (v : ι → α) :
    l0Norm v ≤ Fintype.card ι := by
  rw [l0Norm_eq_ncard_support, Fintype.card_eq_nat_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Invariance of `l0Norm` under precomposition by an equivalence of finite index types. -/
theorem l0Norm_comp_equiv {ι κ α : Type*} [Fintype ι] [Fintype κ] [Zero α]
    (e : ι ≃ κ) (v : κ → α) : l0Norm (v ∘ e) = l0Norm v := by
  rw [l0Norm_eq_ncard_support, l0Norm_eq_ncard_support]
  have hsupp : Function.support (v ∘ e) = e.symm '' Function.support v := by
    ext i; simp [Function.mem_support]
  rw [hsupp, Set.ncard_image_of_injective _ e.symm.injective]

/-- Compatibility of `l0Norm` with `WithLp.ofLp` on `PiLp 2` (`EuclideanSpace`). -/
theorem l0Norm_toLp_two {ι α : Type*} [Fintype ι] [Zero α] (v : ι → α) :
    l0Norm (WithLp.ofLp (WithLp.toLp 2 v)) = l0Norm v := by rfl

private lemma mul_le_half_add_sq (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

end SupportCount

/-! ### Mutual Coherence and Analysis Support Bridges -/

section MutualCoherence

/-- The support of the left-slot coefficient vector `j ↦ ⟪h, τ j⟫_𝕜` equals the support of
`TauCeti.analysisMap 𝕜 τ h` (`j ↦ ⟪τ j, h⟫_𝕜`). -/
theorem support_inner_left_eq_analysisMap {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (τ : ι → H) (h : H) :
    (Function.support fun j ↦ ⟪h, τ j⟫_𝕜) = Function.support (TauCeti.analysisMap 𝕜 τ h) := by
  ext j; simp only [Function.mem_support, TauCeti.analysisMap_apply]
  rw [← inner_conj_symm h (τ j), map_ne_zero]

/-- Equality of `ℓ₀` support counts between `j ↦ ⟪h, τ j⟫_𝕜` and `TauCeti.analysisMap 𝕜 τ h`. -/
theorem l0Norm_inner_left_eq_analysisMap {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] (τ : ι → H) (h : H) :
    (Function.support fun j ↦ ⟪h, τ j⟫_𝕜).ncard = l0Norm (TauCeti.analysisMap 𝕜 τ h) := by
  rw [l0Norm_eq_ncard_support, support_inner_left_eq_analysisMap]

/-- Equivalence between `FiniteFrame.IsParseval 𝕜 τ` and
`∀ h, ∑ j, ‖⟪h, τ j⟫_𝕜‖ ^ 2 = ‖h‖ ^ 2`. -/
theorem isParseval_iff_sum_norm_inner_left_sq {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι] {τ : ι → H} :
    FiniteFrame.IsParseval 𝕜 τ ↔ ∀ h : H, ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 = ‖h‖ ^ 2 := by
  rw [FiniteFrame.isParseval_iff]; refine forall_congr' fun h ↦ ?_
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [norm_inner_symm]]

/-- Maximum squared inner product `sup_{(j, k)} ‖⟪τ j, ω k⟫_𝕜‖ ^ 2` between two finite families
`τ : ι → H` and `ω : κ → H`. -/
noncomputable def maxInnerSq (𝕜 : Type*) {H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] (τ : ι → H) (ω : κ → H) : ℝ := by
  classical exact sSup ↑((Finset.univ : Finset (ι × κ)).image fun p ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2)

/-- Pointwise evaluation formula for `maxInnerSq` as `sSup (Set.range ...)`. -/
@[simp, grind =]
theorem maxInnerSq_apply (𝕜 : Type*) {H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] (τ : ι → H) (ω : κ → H) :
    maxInnerSq 𝕜 τ ω = sSup (Set.range fun p : ι × κ ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2) := by
  classical
  change sSup (((Finset.univ : Finset (ι × κ)).image
    fun p ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2) : Set ℝ) = _
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- Function-level characterization for `maxInnerSq`. -/
theorem maxInnerSq_def (𝕜 : Type*) {H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] :
    maxInnerSq 𝕜 (H := H) (ι := ι) (κ := κ) =
      fun τ ω ↦ sSup (Set.range fun p : ι × κ ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2) := by
  ext τ ω; exact maxInnerSq_apply 𝕜 τ ω

/-- Every pairwise squared inner product `‖⟪τ j, ω k⟫_𝕜‖ ^ 2` is bounded by `maxInnerSq 𝕜 τ ω`. -/
theorem norm_inner_sq_le_maxInnerSq {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] (τ : ι → H) (ω : κ → H) (j : ι) (k : κ) :
    ‖⟪τ j, ω k⟫_𝕜‖ ^ 2 ≤ maxInnerSq 𝕜 τ ω := by
  rw [maxInnerSq_apply]; exact le_csSup (Set.toFinite _).bddAbove ⟨(j, k), rfl⟩

/-- On nonempty index types, `maxInnerSq 𝕜 τ ω` coincides with `Finset.univ.sup'`. -/
theorem maxInnerSq_eq_sup' {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (τ : ι → H) (ω : κ → H) :
    maxInnerSq 𝕜 τ ω =
      Finset.univ.sup' Finset.univ_nonempty (fun p : ι × κ ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2) := by
  rw [maxInnerSq_apply]; apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact Finset.le_sup' (fun q : ι × κ ↦ ‖⟪τ q.1, ω q.2⟫_𝕜‖ ^ 2) (Finset.mem_univ p)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦
      le_csSup (Set.toFinite _).bddAbove ⟨p, rfl⟩

/-- `maxInnerSq 𝕜 τ ω` is always nonnegative. -/
theorem maxInnerSq_nonneg {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] (τ : ι → H) (ω : κ → H) :
    0 ≤ maxInnerSq 𝕜 τ ω := by
  rw [maxInnerSq_apply]; exact Real.sSup_nonneg (by rintro _ ⟨p, rfl⟩; positivity)

/-- Symmetry of `maxInnerSq` in the two families `τ` and `ω`. -/
theorem maxInnerSq_comm {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] (τ : ι → H) (ω : κ → H) :
    maxInnerSq 𝕜 τ ω = maxInnerSq 𝕜 ω τ := by
  rw [maxInnerSq_apply, maxInnerSq_apply]; congr 1; ext r
  exact ⟨by rintro ⟨⟨j, k⟩, rfl⟩; exact ⟨⟨k, j⟩, by dsimp only; rw [norm_inner_symm]⟩,
    by rintro ⟨⟨k, j⟩, rfl⟩; exact ⟨⟨j, k⟩, by dsimp only; rw [norm_inner_symm]⟩⟩

/-- Every vector in a finite Parseval frame has norm squared at most `1`. -/
theorem norm_sq_le_one_of_isParseval {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] {τ : ι → H} (hτ : FiniteFrame.IsParseval 𝕜 τ) (j : ι) :
    ‖τ j‖ ^ 2 ≤ 1 := by
  classical
  have hsingle : ‖⟪τ j, τ j⟫_𝕜‖ ^ 2 ≤ ∑ i : ι, ‖⟪τ i, τ j⟫_𝕜‖ ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖⟪τ i, τ j⟫_𝕜‖) (Finset.mem_univ j)
  rw [hτ (τ j), inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg (τ j))] at hsingle
  nlinarith [sq_nonneg ‖τ j‖]

/-- For any two Parseval frames `τ` and `ω`, `maxInnerSq 𝕜 τ ω ≤ 1`. -/
theorem maxInnerSq_le_one_of_isParseval {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω) :
    maxInnerSq 𝕜 τ ω ≤ 1 := by
  rw [maxInnerSq_apply]; rcases isEmpty_or_nonempty (ι × κ) with hemp | hne
  · rw [Set.range_eq_empty_iff.mpr hemp, Real.sSup_empty]; norm_num
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨j, k⟩, rfl⟩; classical
    have hle : ‖⟪τ j, ω k⟫_𝕜‖ ^ 2 ≤ ∑ i : ι, ‖⟪τ i, ω k⟫_𝕜‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖⟪τ i, ω k⟫_𝕜‖) (Finset.mem_univ j)
    rw [hτ (ω k)] at hle; exact hle.trans (norm_sq_le_one_of_isParseval hω k)

end MutualCoherence

/-! ### Parseval Reconstruction and Ricaud–Torrésani Uncertainty Principle -/

section RicaudTorresani

private lemma symmetric_eq_zero_of_re_inner_self_eq_zero {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {T : H →ₗ[𝕜] H}
    (hSymm : T.IsSymmetric) (hRe : ∀ x : H, RCLike.re ⟪T x, x⟫_𝕜 = 0) : T = 0 := by
  ext x
  have hpol : ∀ u v : H, RCLike.re ⟪T u, v⟫_𝕜 = 0 := fun u v ↦ by
    have hsum := hRe (u + v)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add,
      hRe u, hRe v] at hsum
    have hvu : RCLike.re ⟪T v, u⟫_𝕜 = RCLike.re ⟪T u, v⟫_𝕜 := by
      rw [hSymm v u, ← RCLike.conj_re, inner_conj_symm]
    linarith
  have hself : RCLike.re ⟪T x, T x⟫_𝕜 = 0 := hpol x (T x)
  rw [inner_self_eq_norm_sq] at hself
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)

/-- Parseval frame reconstruction formula: for every finite Parseval frame `τ : ι → H`,
`∑ j, ⟪τ j, x⟫_𝕜 • τ j = x` holds for all `x : H` without completeness or finite dimension. -/
theorem parseval_sum_inner_smul {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] {τ : ι → H} (hτ : FiniteFrame.IsParseval 𝕜 τ) (x : H) :
    ∑ j : ι, ⟪τ j, x⟫_𝕜 • τ j = x := by
  let S : H →ₗ[𝕜] H := TauCeti.frameOperator 𝕜 τ - LinearMap.id
  have hSymm : S.IsSymmetric := fun u v ↦ by
    simp only [S, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right]
    rw [TauCeti.isSymmetric_frameOperator τ u v]
  have hRe : ∀ u : H, RCLike.re ⟪S u, u⟫_𝕜 = 0 := fun u ↦ by
    simp only [S, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, map_sub]
    rw [TauCeti.re_inner_frameOperator_apply_self, inner_self_eq_norm_sq, hτ u, sub_self]
  have hx := LinearMap.congr_fun (symmetric_eq_zero_of_re_inner_self_eq_zero hSymm hRe) x
  simpa [S, TauCeti.frameOperator_apply, sub_eq_zero] using hx

/-- Multiplicative lower bound `1 ≤ maxInnerSq 𝕜 τ ω * (‖θ_τ h‖₀ * ‖θ_ω h‖₀)` for any two
finite Parseval frames `τ` and `ω` and any nonzero vector `h : H`. -/
theorem one_le_maxInnerSq_mul_l0Norm {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω) {h : H} (hh : h ≠ 0) :
    1 ≤ maxInnerSq 𝕜 τ ω *
      ((l0Norm (TauCeti.analysisMap 𝕜 τ h) : ℝ) *
        (l0Norm (TauCeti.analysisMap 𝕜 ω h) : ℝ)) := by
  classical
  let Sτ : Finset ι := Finset.univ.filter fun j : ι ↦ ⟪τ j, h⟫_𝕜 ≠ 0
  let Sω : Finset κ := Finset.univ.filter fun k : κ ↦ ⟪ω k, h⟫_𝕜 ≠ 0
  have hcardτ : Sτ.card = l0Norm (TauCeti.analysisMap 𝕜 τ h) := by
    have hs : Function.support (TauCeti.analysisMap 𝕜 τ h) = (Sτ : Set ι) := by
      ext j; simp [Sτ, Function.mem_support, TauCeti.analysisMap_apply]
    rw [l0Norm_eq_ncard_support, hs, Set.ncard_coe_finset]
  have hcardω : Sω.card = l0Norm (TauCeti.analysisMap 𝕜 ω h) := by
    have hs : Function.support (TauCeti.analysisMap 𝕜 ω h) = (Sω : Set κ) := by
      ext k; simp [Sω, Function.mem_support, TauCeti.analysisMap_apply]
    rw [l0Norm_eq_ncard_support, hs, Set.ncard_coe_finset]
  have hsumτ : ∑ j ∈ Sτ, ‖⟪τ j, h⟫_𝕜‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [← hτ h]; refine Finset.sum_subset (Finset.subset_univ Sτ) fun j _ hj ↦ ?_
    simp only [Sτ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]
  have hsumω : ∑ k ∈ Sω, ‖⟪ω k, h⟫_𝕜‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [← hω h]; refine Finset.sum_subset (Finset.subset_univ Sω) fun k _ hk ↦ ?_
    simp only [Sω, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; simp [hk]
  have hrecω : ∑ k ∈ Sω, ⟪ω k, h⟫_𝕜 • ω k = h := by
    conv_rhs => rw [← parseval_sum_inner_smul hω h]
    refine Finset.sum_subset (Finset.subset_univ Sω) fun k _ hk ↦ ?_
    simp only [Sω, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; simp [hk]
  have hpt : ∀ j : ι, ‖⟪τ j, h⟫_𝕜‖ ^ 2 ≤ ‖h‖ ^ 2 * ((Sω.card : ℝ) * maxInnerSq 𝕜 τ ω) := by
    intro j
    have hexp : ⟪τ j, h⟫_𝕜 = ∑ k ∈ Sω, ⟪ω k, h⟫_𝕜 * ⟪τ j, ω k⟫_𝕜 := by
      conv_lhs => rw [← hrecω]
      rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ inner_smul_right _ _ _
    have hnorm : ‖⟪τ j, h⟫_𝕜‖ ≤ ∑ k ∈ Sω, ‖⟪ω k, h⟫_𝕜‖ * ‖⟪τ j, ω k⟫_𝕜‖ := by
      rw [hexp]; exact (norm_sum_le Sω _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sω
      (fun k ↦ ‖⟪ω k, h⟫_𝕜‖) (fun k ↦ ‖⟪τ j, ω k⟫_𝕜‖)
    have hcoh : ∑ k ∈ Sω, ‖⟪τ j, ω k⟫_𝕜‖ ^ 2 ≤ (Sω.card : ℝ) * maxInnerSq 𝕜 τ ω := by
      have hle := Finset.sum_le_card_nsmul Sω (fun k ↦ ‖⟪τ j, ω k⟫_𝕜‖ ^ 2) (maxInnerSq 𝕜 τ ω)
        (fun k _ ↦ norm_inner_sq_le_maxInnerSq τ ω j k)
      rwa [nsmul_eq_mul] at hle
    refine hsq.trans (hcs.trans ?_)
    rw [hsumω]; exact mul_le_mul_of_nonneg_left hcoh (sq_nonneg ‖h‖)
  have htot : ‖h‖ ^ 2 ≤ (Sτ.card : ℝ) * (‖h‖ ^ 2 * ((Sω.card : ℝ) * maxInnerSq 𝕜 τ ω)) := by
    conv_lhs => rw [← hsumτ]
    have hle := Finset.sum_le_card_nsmul Sτ (fun j ↦ ‖⟪τ j, h⟫_𝕜‖ ^ 2)
      (‖h‖ ^ 2 * ((Sω.card : ℝ) * maxInnerSq 𝕜 τ ω)) (fun j _ ↦ hpt j)
    rwa [nsmul_eq_mul] at hle
  rw [hcardτ, hcardω] at htot
  have hh_pos : 0 < ‖h‖ ^ 2 := pow_pos (norm_pos_iff.mpr hh) 2
  exact le_of_mul_le_mul_right (by nlinarith) hh_pos

/-- Non-degeneracy and unit upper bound for `maxInnerSq 𝕜 τ ω` when `τ` and `ω` are Parseval
frames on a space containing a nonzero vector `h`. -/
theorem maxInnerSq_pos_of_isParseval {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω) {h : H} (hh : h ≠ 0) :
    0 < maxInnerSq 𝕜 τ ω ∧ maxInnerSq 𝕜 τ ω ≤ 1 := by
  refine ⟨?_, maxInnerSq_le_one_of_isParseval hτ hω⟩
  have hone := one_le_maxInnerSq_mul_l0Norm hτ hω hh
  by_contra hle; push Not at hle
  linarith [mul_nonpos_of_nonpos_of_nonneg hle
    (mul_nonneg (Nat.cast_nonneg (l0Norm (TauCeti.analysisMap 𝕜 τ h)))
      (Nat.cast_nonneg (l0Norm (TauCeti.analysisMap 𝕜 ω h))))]

/-- Ricaud–Torrésani uncertainty principle: for any two finite Parseval frames `τ : ι → H` and
`ω : κ → H` and every nonzero `h : H`,
`(maxInnerSq 𝕜 τ ω)⁻¹ ≤ ‖θ_τ h‖₀ * ‖θ_ω h‖₀ ≤ ((‖θ_τ h‖₀ + ‖θ_ω h‖₀) / 2) ^ 2`. -/
theorem ricaud_torresani_uncertainty {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω) {h : H} (hh : h ≠ 0) :
    (maxInnerSq 𝕜 τ ω)⁻¹ ≤
        (l0Norm (TauCeti.analysisMap 𝕜 τ h) : ℝ) *
          (l0Norm (TauCeti.analysisMap 𝕜 ω h) : ℝ) ∧
      (l0Norm (TauCeti.analysisMap 𝕜 τ h) : ℝ) *
          (l0Norm (TauCeti.analysisMap 𝕜 ω h) : ℝ) ≤
        (((l0Norm (TauCeti.analysisMap 𝕜 τ h) : ℝ) +
          (l0Norm (TauCeti.analysisMap 𝕜 ω h) : ℝ)) / 2) ^ 2 :=
  ⟨(inv_le_iff_one_le_mul₀' (maxInnerSq_pos_of_isParseval hτ hω hh).1).mpr
    (one_le_maxInnerSq_mul_l0Norm hτ hω hh), mul_le_half_add_sq _ _⟩

end RicaudTorresani

/-! ### Elad–Bruckstein Uncertainty Principle for Orthonormal Bases -/

section EladBruckstein

variable {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype ι] [Fintype κ]

/-- Strict positivity and unit upper bound of `maxInnerSq 𝕜 τ ω` for orthonormal bases on a
space with a nonzero vector. -/
theorem maxInnerSq_pos_of_orthonormalBasis (τ : OrthonormalBasis ι 𝕜 H)
    (ω : OrthonormalBasis κ 𝕜 H) {h : H} (hh : h ≠ 0) :
    0 < maxInnerSq 𝕜 τ ω ∧ maxInnerSq 𝕜 τ ω ≤ 1 :=
  maxInnerSq_pos_of_isParseval (FiniteFrame.isParseval_orthonormalBasis τ)
    (FiniteFrame.isParseval_orthonormalBasis ω) hh

/-- Elad–Bruckstein uncertainty principle in analysis-operator form for finite orthonormal bases
`τ` and `ω` of `H` and nonzero `h : H`. -/
theorem elad_bruckstein_uncertainty (τ : OrthonormalBasis ι 𝕜 H)
    (ω : OrthonormalBasis κ 𝕜 H) {h : H} (hh : h ≠ 0) :
    (maxInnerSq 𝕜 τ ω)⁻¹ ≤
        (l0Norm (TauCeti.analysisMap 𝕜 τ h) : ℝ) *
          (l0Norm (TauCeti.analysisMap 𝕜 ω h) : ℝ) ∧
      (l0Norm (TauCeti.analysisMap 𝕜 τ h) : ℝ) *
          (l0Norm (TauCeti.analysisMap 𝕜 ω h) : ℝ) ≤
        (((l0Norm (TauCeti.analysisMap 𝕜 τ h) : ℝ) +
          (l0Norm (TauCeti.analysisMap 𝕜 ω h) : ℝ)) / 2) ^ 2 :=
  ricaud_torresani_uncertainty (FiniteFrame.isParseval_orthonormalBasis τ)
    (FiniteFrame.isParseval_orthonormalBasis ω) hh

/-- Elad–Bruckstein uncertainty principle in coordinate-representation (`OrthonormalBasis.repr`)
form. -/
theorem elad_bruckstein_uncertainty_repr (τ : OrthonormalBasis ι 𝕜 H)
    (ω : OrthonormalBasis κ 𝕜 H) {h : H} (hh : h ≠ 0) :
    (maxInnerSq 𝕜 τ ω)⁻¹ ≤ (l0Norm (τ.repr h) : ℝ) * (l0Norm (ω.repr h) : ℝ) ∧
      (l0Norm (τ.repr h) : ℝ) * (l0Norm (ω.repr h) : ℝ) ≤
        (((l0Norm (τ.repr h) : ℝ) + (l0Norm (ω.repr h) : ℝ)) / 2) ^ 2 := by
  have hτ : TauCeti.analysisMap 𝕜 τ h = τ.repr h := LinearMap.congr_fun τ.analysisMap_eq_repr h
  have hω : TauCeti.analysisMap 𝕜 ω h = ω.repr h := LinearMap.congr_fun ω.analysisMap_eq_repr h
  simpa only [hτ, hω] using elad_bruckstein_uncertainty τ ω hh

end EladBruckstein

/-! ### Unitary Discrete Fourier Transform and Donoho–Stark Uncertainty Principle -/

section DonohoStark

/-- Unitary discrete Fourier transform on `Fin d → ℂ`, sending `a` to
`k ↦ d⁻¹/² ∑ j : Fin d, a j * exp(-2π i j k / d)`. -/
noncomputable def discreteFourierTransform {d : ℕ} (a : Fin d → ℂ) : Fin d → ℂ :=
  fun k : Fin d ↦ (Real.sqrt d : ℂ)⁻¹ *
    ∑ j : Fin d, a j * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ))

/-- Function-level definitional equation for `discreteFourierTransform`. -/
theorem discreteFourierTransform_def {d : ℕ} (a : Fin d → ℂ) :
    discreteFourierTransform a = fun k : Fin d ↦ (Real.sqrt d : ℂ)⁻¹ *
      ∑ j : Fin d, a j *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) := by rfl

/-- Pointwise evaluation formula for `discreteFourierTransform`. -/
@[simp, grind =]
theorem discreteFourierTransform_apply {d : ℕ} (a : Fin d → ℂ) (k : Fin d) :
    discreteFourierTransform a k = (Real.sqrt d : ℂ)⁻¹ *
      ∑ j : Fin d, a j *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) := by rfl

private lemma finEquiv_apply_eq_natCast {d : ℕ} [NeZero d] (j : Fin d) :
    ZMod.finEquiv d j = ((j : ℕ) : ZMod d) := by
  rcases d with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) j)).symm

private lemma stdAddChar_neg_finEquiv_mul {d : ℕ} [NeZero d] (j k : Fin d) :
    ZMod.stdAddChar (-(ZMod.finEquiv d j * ZMod.finEquiv d k)) =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) := by
  rw [finEquiv_apply_eq_natCast, finEquiv_apply_eq_natCast]
  have hcast : (-(((j : ℕ) : ZMod d) * ((k : ℕ) : ZMod d)) : ZMod d) =
      (((-((j : ℕ) * (k : ℕ) : ℤ)) : ℤ) : ZMod d) := by push_cast; ring
  rw [hcast, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]; push_cast; congr 1; ring

/-- Bridge from `discreteFourierTransform` on `Fin d → ℂ` (`[NeZero d]`) to `ZMod.dft`. -/
theorem discreteFourierTransform_eq_zmod_dft {d : ℕ} [NeZero d] (a : Fin d → ℂ) (k : Fin d) :
    discreteFourierTransform a k =
      (Real.sqrt d : ℂ)⁻¹ * ZMod.dft (a ∘ (ZMod.finEquiv d).symm) (ZMod.finEquiv d k) := by
  rw [discreteFourierTransform_apply, ZMod.dft_apply]; congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv d).toEquiv _ _ fun j ↦ ?_
  change a j * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) =
    ZMod.stdAddChar (-(ZMod.finEquiv d j * ZMod.finEquiv d k)) *
      a ((ZMod.finEquiv d).symm (ZMod.finEquiv d j))
  rw [RingEquiv.symm_apply_apply, stdAddChar_neg_finEquiv_mul, mul_comm]

/-- Equality of support counts between `a : Fin d → α` and `a ∘ (ZMod.finEquiv d).symm`. -/
theorem l0Norm_eq_ncard_comp_finEquiv_symm {d : ℕ} [NeZero d] {α : Type*} [Zero α]
    (a : Fin d → α) : l0Norm a = (Function.support (a ∘ (ZMod.finEquiv d).symm)).ncard := by
  have heq : (a ∘ ⇑(ZMod.finEquiv d).symm) = a ∘ (ZMod.finEquiv d).symm.toEquiv := rfl
  rw [← l0Norm_eq_ncard_support (a ∘ ⇑(ZMod.finEquiv d).symm), heq,
    l0Norm_comp_equiv (ZMod.finEquiv d).symm.toEquiv a]

/-- Equality of Fourier support counts between `discreteFourierTransform a` and `ZMod.dft`. -/
theorem l0Norm_discreteFourierTransform_eq_ncard_zmod_dft {d : ℕ} [NeZero d] (a : Fin d → ℂ) :
    l0Norm (discreteFourierTransform a) =
      (Function.support (ZMod.dft (a ∘ (ZMod.finEquiv d).symm))).ncard := by
  have hsqrt : (Real.sqrt d : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne')
  have hsupp : Function.support (discreteFourierTransform a) =
      Function.support (ZMod.dft (a ∘ (ZMod.finEquiv d).symm) ∘ (ZMod.finEquiv d).toEquiv) := by
    ext k; simp only [Function.mem_support, discreteFourierTransform_eq_zmod_dft,
      Function.comp_apply]
    exact ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero hsqrt h⟩
  rw [l0Norm_eq_ncard_support, hsupp, ← l0Norm_eq_ncard_support,
    l0Norm_comp_equiv (ZMod.finEquiv d).toEquiv, l0Norm_eq_ncard_support]

private lemma toLp_discreteFourierTransform_eq_conj_unitaryDFT (d : ℕ) [NeZero d]
    (f : EuclideanSpace ℂ (Fin d)) :
    WithLp.toLp 2 (discreteFourierTransform (WithLp.ofLp f)) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ZMod.finEquiv d).toEquiv).symm
        (ZMod.unitaryDFT d
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ZMod.finEquiv d).toEquiv f)) := by
  ext k
  rw [PiLp.toLp_apply, discreteFourierTransform_eq_zmod_dft,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  have hrhs := congrFun (LinearIsometryEquiv.piLpCongrLeft_apply (p := 2) (𝕜 := ℂ) (E := ℂ)
    (ZMod.finEquiv d).toEquiv.symm
    (ZMod.unitaryDFT d
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ZMod.finEquiv d).toEquiv f))) k
  rw [hrhs, Equiv.piCongrLeft'_apply, Equiv.symm_symm, ZMod.unitaryDFT_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

/-- Unitary discrete Fourier transform as a linear isometric equivalence on
`EuclideanSpace ℂ (Fin d)` for every `d : ℕ`. -/
noncomputable def euclideanDFT (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun h := WithLp.toLp 2 (discreteFourierTransform (WithLp.ofLp h))
  invFun H := if hd : d = 0 then (0 : EuclideanSpace ℂ (Fin d)) else
    have : NeZero d := ⟨hd⟩
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ZMod.finEquiv d).toEquiv
    e.symm ((ZMod.unitaryDFT d).symm (e H))
  map_add' f g := by
    ext k; simp only [PiLp.add_apply, WithLp.ofLp_add, Pi.add_apply,
      discreteFourierTransform_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    ext k; simp only [PiLp.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
      discreteFourierTransform_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  left_inv f := by
    dsimp only; split_ifs with hd
    · subst hd; exact Subsingleton.elim _ _
    · have : NeZero d := ⟨hd⟩
      rw [toLp_discreteFourierTransform_eq_conj_unitaryDFT d f,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.symm_apply_apply]
  right_inv F := by
    dsimp only; split_ifs with hd
    · subst hd; exact Subsingleton.elim _ _
    · have : NeZero d := ⟨hd⟩
      rw [toLp_discreteFourierTransform_eq_conj_unitaryDFT d _,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.symm_apply_apply]
  norm_map' f := by
    change ‖(WithLp.toLp 2 (discreteFourierTransform f.ofLp) : EuclideanSpace ℂ (Fin d))‖ = ‖f‖
    rcases eq_or_ne d 0 with rfl | hd
    · have h0 : (WithLp.toLp 2 (discreteFourierTransform f.ofLp) :
          EuclideanSpace ℂ (Fin 0)) = f := Subsingleton.elim _ _
      rw [h0]
    · have : NeZero d := ⟨hd⟩
      rw [toLp_discreteFourierTransform_eq_conj_unitaryDFT d f,
        LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- Function-level definitional equation for `euclideanDFT`. -/
theorem euclideanDFT_def (d : ℕ) (h : EuclideanSpace ℂ (Fin d)) :
    euclideanDFT d h = WithLp.toLp 2 (discreteFourierTransform (WithLp.ofLp h)) := by rfl

/-- Pointwise evaluation of `euclideanDFT d h` agrees with `discreteFourierTransform`. -/
@[simp, grind =]
theorem euclideanDFT_apply (d : ℕ) (h : EuclideanSpace ℂ (Fin d)) (k : Fin d) :
    euclideanDFT d h k = discreteFourierTransform (WithLp.ofLp h) k := by rfl

/-- Underlying function of `euclideanDFT d h` is `discreteFourierTransform (WithLp.ofLp h)`. -/
@[simp]
theorem ofLp_euclideanDFT (d : ℕ) (h : EuclideanSpace ℂ (Fin d)) :
    WithLp.ofLp (euclideanDFT d h) = discreteFourierTransform (WithLp.ofLp h) := by rfl

/-- Bridge expressing `euclideanDFT d` (`[NeZero d]`) as the conjugation of `ZMod.unitaryDFT d`
by the coordinate isometry `Fin d ≃ ZMod d`. -/
theorem euclideanDFT_eq_conj_unitaryDFT (d : ℕ) [NeZero d] (h : EuclideanSpace ℂ (Fin d)) :
    euclideanDFT d h =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ZMod.finEquiv d).toEquiv).symm
        (ZMod.unitaryDFT d
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ZMod.finEquiv d).toEquiv h)) :=
  toLp_discreteFourierTransform_eq_conj_unitaryDFT d h

/-- The Fourier orthonormal basis on `EuclideanSpace ℂ (Fin d)` induced by
`(euclideanDFT d).symm`, whose coordinate representation is `euclideanDFT d`. -/
noncomputable def fourierOrthonormalBasis (d : ℕ) :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℂ).map (euclideanDFT d).symm

/-- Function-level definitional equation for `fourierOrthonormalBasis`. -/
theorem fourierOrthonormalBasis_def (d : ℕ) :
    fourierOrthonormalBasis d =
      (EuclideanSpace.basisFun (Fin d) ℂ).map (euclideanDFT d).symm := by rfl

/-- Coordinate representation of `h` in `fourierOrthonormalBasis d` equals `euclideanDFT d h`. -/
@[simp, grind =]
theorem fourierOrthonormalBasis_repr (d : ℕ) (h : EuclideanSpace ℂ (Fin d)) :
    (fourierOrthonormalBasis d).repr h = euclideanDFT d h := by
  ext k
  rw [OrthonormalBasis.repr_apply_apply, fourierOrthonormalBasis_def, OrthonormalBasis.map_apply,
    LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Mutual coherence between the standard orthonormal basis and `fourierOrthonormalBasis d`
equals `d⁻¹` for every `d` (`[NeZero d]`). -/
theorem maxInnerSq_std_fourierOrthonormalBasis (d : ℕ) [NeZero d] :
    maxInnerSq ℂ (EuclideanSpace.basisFun (Fin d) ℂ) (fourierOrthonormalBasis d) = (d : ℝ)⁻¹ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  have hpair : ∀ j k : Fin d,
      ‖⟪EuclideanSpace.basisFun (Fin d) ℂ j, fourierOrthonormalBasis d k⟫_ℂ‖ ^ 2 = (d : ℝ)⁻¹ := by
    intro j k
    have hin : ⟪EuclideanSpace.basisFun (Fin d) ℂ j, fourierOrthonormalBasis d k⟫_ℂ =
        starRingEnd ℂ (discreteFourierTransform (Pi.single j 1) k) := by
      rw [fourierOrthonormalBasis_def, OrthonormalBasis.map_apply,
        ← LinearIsometryEquiv.inner_map_eq_flip, ← inner_conj_symm]; congr 1
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
        euclideanDFT_apply, EuclideanSpace.basisFun_apply]; rfl
    have hdft : discreteFourierTransform (Pi.single j 1) k = (Real.sqrt d : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) := by
      rw [discreteFourierTransform_apply, Finset.sum_eq_single j]
      · simp
      · intro m _ hm; simp [Pi.single_eq_of_ne hm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hexp_norm :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ))‖ = 1 := by
      have him : -2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ) =
          ((-2 * Real.pi * (j : ℝ) * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [him, Complex.norm_exp_ofReal_mul_I]
    rw [hin, RCLike.norm_conj, hdft, norm_mul, hexp_norm, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg d), inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [maxInnerSq_eq_sup']; apply le_antisymm
  · exact Finset.sup'_le _ _ fun p _ ↦ (hpair p.1 p.2).le
  · obtain ⟨j⟩ := ‹Nonempty (Fin d)›
    exact (hpair j j).symm.trans_le (Finset.le_sup'
      (fun p : Fin d × Fin d ↦
        ‖⟪EuclideanSpace.basisFun (Fin d) ℂ p.1, fourierOrthonormalBasis d p.2⟫_ℂ‖ ^ 2)
      (Finset.mem_univ (j, j)))

/-- Donoho–Stark uncertainty principle on `EuclideanSpace ℂ (Fin d)` deduced directly from the
Elad–Bruckstein uncertainty principle applied to the standard and Fourier orthonormal bases. -/
theorem donoho_stark_uncertainty_euclidean {d : ℕ} {h : EuclideanSpace ℂ (Fin d)} (hh : h ≠ 0) :
    (d : ℝ) ≤ (l0Norm h : ℝ) * (l0Norm (euclideanDFT d h) : ℝ) ∧
      (l0Norm h : ℝ) * (l0Norm (euclideanDFT d h) : ℝ) ≤
        (((l0Norm h : ℝ) + (l0Norm (euclideanDFT d h) : ℝ)) / 2) ^ 2 := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact absurd (Subsingleton.elim h 0) hh
  · have : NeZero d := ⟨hd⟩
    have heb := elad_bruckstein_uncertainty_repr
      (EuclideanSpace.basisFun (Fin d) ℂ) (fourierOrthonormalBasis d) hh
    have hrepr : ((EuclideanSpace.basisFun (Fin d) ℂ).repr h).ofLp = h.ofLp := by
      ext k; exact EuclideanSpace.basisFun_repr (Fin d) ℂ h k
    rwa [maxInnerSq_std_fourierOrthonormalBasis d, inv_inv, fourierOrthonormalBasis_repr,
      hrepr] at heb

/-- Donoho–Stark uncertainty principle on `Fin d → ℂ` for every `d : ℕ` and nonzero `h`. -/
theorem donoho_stark_uncertainty {d : ℕ} {h : Fin d → ℂ} (hh : h ≠ 0) :
    (d : ℝ) ≤ (l0Norm h : ℝ) * (l0Norm (discreteFourierTransform h) : ℝ) ∧
      (l0Norm h : ℝ) * (l0Norm (discreteFourierTransform h) : ℝ) ≤
        (((l0Norm h : ℝ) + (l0Norm (discreteFourierTransform h) : ℝ)) / 2) ^ 2 :=
  donoho_stark_uncertainty_euclidean (h := WithLp.toLp 2 h) fun h0 ↦ hh (congrArg WithLp.ofLp h0)

/-- Natural-number multiplicative Donoho–Stark bound `d ≤ l0Norm h * l0Norm (widehat h)`,
bridged directly to `ZMod.donoho_stark_uncertainty` on `ZMod d → ℂ`. -/
theorem donoho_stark_uncertainty_nat {d : ℕ} {h : Fin d → ℂ} (hh : h ≠ 0) :
    d ≤ l0Norm h * l0Norm (discreteFourierTransform h) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact Nat.zero_le _
  · have : NeZero d := ⟨hd⟩
    have hf : h ∘ (ZMod.finEquiv d).symm ≠ 0 := fun h0 ↦
      hh (funext fun j ↦ by simpa using congrFun h0 (ZMod.finEquiv d j))
    rw [l0Norm_eq_ncard_comp_finEquiv_symm h,
      l0Norm_discreteFourierTransform_eq_ncard_zmod_dft h]
    exact ZMod.donoho_stark_uncertainty hf

end DonohoStark

/-! ### Concrete Saturation and Non-Basis Parseval Frame Witnesses -/

section Witnesses

/-- Even-index indicator `![1, 0, 1, 0]` on `Fin 4 → ℂ`, transported from
`ZMod.zmodFourEvenIndicator` to witness simultaneous saturation at `d = 4`. -/
def finFourEvenIndicator : Fin 4 → ℂ := ZMod.zmodFourEvenIndicator ∘ ZMod.finEquiv 4

/-- Function-level definitional equation for `finFourEvenIndicator`. -/
theorem finFourEvenIndicator_def :
    finFourEvenIndicator = ZMod.zmodFourEvenIndicator ∘ ZMod.finEquiv 4 := by rfl

/-- Pointwise evaluation of `finFourEvenIndicator`. -/
@[simp, grind =]
theorem finFourEvenIndicator_apply (j : Fin 4) :
    finFourEvenIndicator j = if (j : ℕ) = 0 ∨ (j : ℕ) = 2 then 1 else 0 := by
  rw [finFourEvenIndicator_def, Function.comp_apply, finEquiv_apply_eq_natCast,
    ZMod.zmodFourEvenIndicator_apply]
  refine if_congr ?_ rfl rfl; fin_cases j <;> decide

/-- `finFourEvenIndicator` is nonzero. -/
theorem finFourEvenIndicator_ne_zero : finFourEvenIndicator ≠ 0 := by
  intro h0; have h := congrFun h0 0; simp at h

/-- `finFourEvenIndicator` saturates both Donoho–Stark bounds
`(4 : ℝ) = 2 * 2 = ((2 + 2) / 2) ^ 2` at `d = 4`. -/
theorem donoho_stark_saturation_finFour :
    l0Norm finFourEvenIndicator = 2 ∧
      l0Norm (discreteFourierTransform finFourEvenIndicator) = 2 ∧
      (l0Norm finFourEvenIndicator : ℝ) *
          (l0Norm (discreteFourierTransform finFourEvenIndicator) : ℝ) = 4 ∧
      (((l0Norm finFourEvenIndicator : ℝ) +
          (l0Norm (discreteFourierTransform finFourEvenIndicator) : ℝ)) / 2) ^ 2 = 4 := by
  have hcomp : finFourEvenIndicator ∘ (ZMod.finEquiv 4).symm = ZMod.zmodFourEvenIndicator := by
    ext x; simp [finFourEvenIndicator_def]
  have hl0 : l0Norm finFourEvenIndicator = 2 := by
    rw [l0Norm_eq_ncard_comp_finEquiv_symm, hcomp]; exact ZMod.ncard_support_zmodFourEvenIndicator
  have hdft : l0Norm (discreteFourierTransform finFourEvenIndicator) = 2 := by
    rw [l0Norm_discreteFourierTransform_eq_ncard_zmod_dft, hcomp]
    exact ZMod.ncard_support_dft_zmodFourEvenIndicator
  refine ⟨hl0, hdft, ?_, ?_⟩ <;> (rw [hl0, hdft]; norm_num)

/-- Redundant three-vector Parseval frame in `EuclideanSpace ℂ (Fin 2)` obtained by scaling
`InnerProductSpace.mercedesBenzFrame` by `√(2 / 3)`. -/
noncomputable def mercedesBenzParsevalFrame (i : Fin 3) : EuclideanSpace ℂ (Fin 2) :=
  (Real.sqrt (2 / 3) : ℂ) • InnerProductSpace.mercedesBenzFrame i

/-- Function-level definitional equation for `mercedesBenzParsevalFrame`. -/
theorem mercedesBenzParsevalFrame_def : mercedesBenzParsevalFrame =
    fun i : Fin 3 ↦ (Real.sqrt (2 / 3) : ℂ) • InnerProductSpace.mercedesBenzFrame i := by rfl

/-- Pointwise evaluation formula for `mercedesBenzParsevalFrame`. -/
@[simp, grind =]
theorem mercedesBenzParsevalFrame_apply (i : Fin 3) :
    mercedesBenzParsevalFrame i =
      (Real.sqrt (2 / 3) : ℂ) • InnerProductSpace.mercedesBenzFrame i := by rfl

/-- `mercedesBenzParsevalFrame` is a Parseval frame on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isParseval_mercedesBenzParsevalFrame :
    FiniteFrame.IsParseval ℂ mercedesBenzParsevalFrame := by
  rw [FiniteFrame.isParseval_iff]; intro x
  have htight : FiniteFrame.IsTight ℂ (3 / 2) InnerProductSpace.mercedesBenzFrame :=
    FiniteFrame.isTight_iff_isTightFrame.mpr InnerProductSpace.isTightFrame_mercedesBenzFrame
  have hterm : ∀ i : Fin 3, ‖⟪mercedesBenzParsevalFrame i, x⟫_ℂ‖ ^ 2 =
      (2 / 3 : ℝ) * ‖⟪InnerProductSpace.mercedesBenzFrame i, x⟫_ℂ‖ ^ 2 := fun i ↦ by
    rw [mercedesBenzParsevalFrame_apply, inner_smul_left, norm_mul, RCLike.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
  simp_rw [hterm, ← Finset.mul_sum, htight.sum_norm_inner_sq x]; ring

/-- `mercedesBenzParsevalFrame` is linearly dependent (`3` vectors in dimension `2`), hence not
an orthonormal basis. -/
theorem not_linearIndependent_mercedesBenzParsevalFrame :
    ¬ LinearIndependent ℂ mercedesBenzParsevalFrame := fun hli ↦ by
  have hcard := hli.fintype_card_le_finrank
  simp [finrank_euclideanSpace, Fintype.card_fin] at hcard

/-- Non-vacuity witness for `ricaud_torresani_uncertainty` pairing the redundant 3-vector
`mercedesBenzParsevalFrame` with the 2-vector standard orthonormal basis on
`EuclideanSpace ℂ (Fin 2)` at `e₀ = EuclideanSpace.single 0 1 ≠ 0`. -/
theorem ricaud_torresani_mercedesBenz_witness :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    FiniteFrame.IsParseval ℂ mercedesBenzParsevalFrame ∧
      ¬ LinearIndependent ℂ mercedesBenzParsevalFrame ∧
      (0 < maxInnerSq ℂ mercedesBenzParsevalFrame (EuclideanSpace.basisFun (Fin 2) ℂ) ∧
        maxInnerSq ℂ mercedesBenzParsevalFrame (EuclideanSpace.basisFun (Fin 2) ℂ) ≤ 1) ∧
      (maxInnerSq ℂ mercedesBenzParsevalFrame (EuclideanSpace.basisFun (Fin 2) ℂ))⁻¹ ≤
        (l0Norm (TauCeti.analysisMap ℂ mercedesBenzParsevalFrame e₀) : ℝ) *
          (l0Norm (TauCeti.analysisMap ℂ (EuclideanSpace.basisFun (Fin 2) ℂ) e₀) : ℝ) := by
  intro e₀
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0; simp [e₀] at h
  have hω := FiniteFrame.isParseval_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℂ)
  exact ⟨isParseval_mercedesBenzParsevalFrame, not_linearIndependent_mercedesBenzParsevalFrame,
    maxInnerSq_pos_of_isParseval isParseval_mercedesBenzParsevalFrame hω he₀,
    (ricaud_torresani_uncertainty isParseval_mercedesBenzParsevalFrame hω he₀).1⟩

end Witnesses

end Papers.arxiv_2406_08504

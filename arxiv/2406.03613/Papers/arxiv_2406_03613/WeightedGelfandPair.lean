module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assèkè Y. Tissinam, Abudulaï Issa, Yaogan
   Mensah, "Weighted Gelfand pairs, weighted spherical Fourier transform and multipliers",
   arXiv:2406.03613, https://arxiv.org/abs/2406.03613. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03613.WeightedGroupAlgebra

import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# Weighted Gelfand Pairs and Bi-Invariant Convolution Algebras

This module formalizes Sections 2.2 and 3.1 of *Weighted Gelfand pairs, weighted spherical Fourier
transform and multipliers* (`arXiv:2406.03613`): left/right $K$-invariance, compatibility of the
averaging projection $f \mapsto f^\sharp$ with weighted convolution $\ast_\omega$, invariance of
$\ast_\omega$ under continuous involutive automorphisms $\theta$, the closed Banach algebra
$\mathcal{L}^1_\omega(K \setminus G / K)$ and density of $C_c(K \setminus G / K)$, the notion of
weighted Gelfand pair $(G, K, \omega)$ and its equivalence with the classical Gelfand pair
$(G, K)$ (hence automatic unimodularity of $G$), involutive-automorphism criteria for weighted
Gelfand pairs, and the weighted inversion identity for $\mathcal{M}_{\omega\check{\omega}}$.

## Main declarations

* `Papers.arxiv_2406_03613.IsLeftKInvariant`, `Papers.arxiv_2406_03613.IsRightKInvariant`:
  left and right $K$-invariance for functions on $G$, with equivalence to `TauCeti.IsBiInvariant`.
* `Papers.arxiv_2406_03613.biInvariantAverageCc_weightedConvCc_left`,
  `Papers.arxiv_2406_03613.biInvariantAverageCc_weightedConvCc_right`: identities
  $(h \ast_\omega f)^\sharp = h^\sharp \ast_\omega f$ and
  $(h \ast_\omega f)^\sharp = h \ast_\omega f^\sharp$ (for left $K$-invariant $h$).
* `Papers.arxiv_2406_03613.weightedConvCc_compAut`: automorphism invariance
  $f^\theta \ast_\omega h^\theta = (f \ast_\omega h)^\theta$ when $\theta$ is a continuous
  involutive automorphism preserving $\omega$.
* `Papers.arxiv_2406_03613.weightedBiInvariantSubalgebra`,
  `Papers.arxiv_2406_03613.WeightedBiInvariantL1`,
  `Papers.arxiv_2406_03613.WeightedBiInvariantL1.mulWeightBiInvariantLI`,
  `Papers.arxiv_2406_03613.dense_ccToWeightedL1_biInvariant`: the Banach convolution algebra
  $\mathcal{L}^1_\omega(K \setminus G / K)$ and density of $C_c(K \setminus G / K)$.
* `Papers.arxiv_2406_03613.IsWeightedGelfandPair`,
  `Papers.arxiv_2406_03613.isWeightedGelfandPair_iff_isClassicalGelfandPair`,
  `Papers.arxiv_2406_03613.IsWeightedGelfandPair.isUnimodularGroup`: weighted Gelfand pairs and
  equivalence with classical Gelfand pairs.
* `Papers.arxiv_2406_03613.compAut_eq_compInv_of_mem_doubleCoset`,
  `Papers.arxiv_2406_03613.isWeightedGelfandPair_of_involutive_aut`,
  `Papers.arxiv_2406_03613.integral_mulSymmWeight_eq_integral_inv`: involutive-automorphism
  criterion and $\mathcal{M}_{\omega\check{\omega}}$ inversion symmetry.

## Source correspondence

* `main.tex`: Section 2.2 (classical Gelfand pairs and
  `\label{re1}`), Section 3.1 (two unlabelled averaging theorems, Definition of weighted Gelfand
  pair, and $\omega \equiv 1$ remark).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

namespace Papers.arxiv_2406_03613

/-! ### 1. Left and Right `K`-Invariance and Projection Identities -/

section SubgroupInvariance

variable {G E : Type*} [Group G] (K : Subgroup G)

/-- A function `f : G → E` is *left `K`-invariant* if `f (k * x) = f x` for all `k ∈ K`, `x ∈ G`. -/
def IsLeftKInvariant (f : G → E) : Prop :=
  ∀ (x : G) (k : K), f ((k : G) * x) = f x

lemma isLeftKInvariant_def (f : G → E) :
    IsLeftKInvariant K f = (∀ (x : G) (k : K), f ((k : G) * x) = f x) := rfl

@[simp, grind =]
theorem isLeftKInvariant_iff {f : G → E} :
    IsLeftKInvariant K f ↔ ∀ (x : G) (k : K), f ((k : G) * x) = f x := Iff.rfl

theorem IsLeftKInvariant.apply {K : Subgroup G} {f : G → E} (hf : IsLeftKInvariant K f)
    (x : G) (k : K) : f ((k : G) * x) = f x := hf x k

/-- A function `f : G → E` is *right `K`-invariant* if `f (x * k) = f x` for all `k ∈ K`,
`x ∈ G`. -/
def IsRightKInvariant (f : G → E) : Prop :=
  ∀ (x : G) (k : K), f (x * (k : G)) = f x

lemma isRightKInvariant_def (f : G → E) :
    IsRightKInvariant K f = (∀ (x : G) (k : K), f (x * (k : G)) = f x) := rfl

@[simp, grind =]
theorem isRightKInvariant_iff {f : G → E} :
    IsRightKInvariant K f ↔ ∀ (x : G) (k : K), f (x * (k : G)) = f x := Iff.rfl

theorem IsRightKInvariant.apply {K : Subgroup G} {f : G → E} (hf : IsRightKInvariant K f)
    (x : G) (k : K) : f (x * (k : G)) = f x := hf x k

theorem isBiInvariant_iff_leftKInvariant_and_rightKInvariant {f : G → E} :
    TauCeti.IsBiInvariant K f ↔ IsLeftKInvariant K f ∧ IsRightKInvariant K f := by
  rw [TauCeti.isBiInvariant_iff, isLeftKInvariant_iff, isRightKInvariant_iff]
  refine ⟨fun h => ⟨fun x k => by simpa using h x k 1, fun x k => by simpa using h x 1 k⟩,
    fun ⟨hL, hR⟩ x k₁ k₂ => by rw [hR _ k₂, hL _ k₁]⟩

theorem IsLeftKInvariant.of_isBiInvariant {K : Subgroup G} {f : G → E}
    (hf : TauCeti.IsBiInvariant K f) : IsLeftKInvariant K f :=
  (isBiInvariant_iff_leftKInvariant_and_rightKInvariant K).mp hf |>.1

theorem IsRightKInvariant.of_isBiInvariant {K : Subgroup G} {f : G → E}
    (hf : TauCeti.IsBiInvariant K f) : IsRightKInvariant K f :=
  (isBiInvariant_iff_leftKInvariant_and_rightKInvariant K).mp hf |>.2

theorem IsLeftKInvariant.mulWeight [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Subgroup G} {ω : Weight G} (hω : ω.IsLeftInvariant K) {f : G → E}
    (hf : IsLeftKInvariant K f) : IsLeftKInvariant K (mulWeight ω f) := by
  intro x k
  simp only [mulWeight_apply, hω x k, hf.apply x k]

theorem isBiInvariant_mulWeight_iff [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Subgroup G} {ω : Weight G} (hω : ω.IsBiInvariant K) {f : G → E} :
    TauCeti.IsBiInvariant K (mulWeight ω f) ↔ TauCeti.IsBiInvariant K f := by
  rw [TauCeti.isBiInvariant_iff, TauCeti.isBiInvariant_iff]
  constructor
  · intro h x k₁ k₂
    have hx := h x k₁ k₂
    simp only [mulWeight_apply, Weight.isBiInvariant_iff.mp hω x k₁ k₂] at hx
    exact smul_right_injective E (ω.ne_zero x) hx
  · intro h x k₁ k₂
    simp only [mulWeight_apply, Weight.isBiInvariant_iff.mp hω x k₁ k₂, h x k₁ k₂]

theorem isBiInvariant_divWeight_iff [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Subgroup G} {ω : Weight G} (hω : ω.IsBiInvariant K) {f : G → E} :
    TauCeti.IsBiInvariant K (divWeight ω f) ↔ TauCeti.IsBiInvariant K f := by
  rw [← isBiInvariant_mulWeight_iff hω, mulWeight_divWeight]

theorem isBiInvariant_mulWeightCc_iff [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Subgroup G} {ω : Weight G} (hω : ω.IsBiInvariant K) {f : C_c(G, E)} :
    TauCeti.IsBiInvariant K (mulWeightCc ω f) ↔ TauCeti.IsBiInvariant K f := by
  simpa [TauCeti.isBiInvariant_iff, mulWeightCc_apply] using
    isBiInvariant_mulWeight_iff (E := E) hω (f := f)

theorem isBiInvariant_divWeightCc_iff [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Subgroup G} {ω : Weight G} (hω : ω.IsBiInvariant K) {f : C_c(G, E)} :
    TauCeti.IsBiInvariant K (divWeightCc ω f) ↔ TauCeti.IsBiInvariant K f := by
  simpa [TauCeti.isBiInvariant_iff, divWeightCc_apply] using
    isBiInvariant_divWeight_iff (E := E) hω (f := f)

end SubgroupInvariance

section ProjectionIdentities

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Averaging `biInvariantProjL1 μ K` preserves the Haar integral of elements of `GroupL1 μ`. -/
theorem integral_biInvariantProjL1 {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) [CompactSpace K] (f : GroupL1 μ) :
    ∫ x, (biInvariantProjL1 μ K f).toLp x ∂μ = ∫ x, f.toLp x ∂μ := by
  have hcL : Continuous fun g : GroupL1 μ => ∫ x, (biInvariantProjL1 μ K g).toLp x ∂μ :=
    continuous_integral.comp ((GroupL1.toLpLI μ).continuous.comp (biInvariantProjL1 μ K).continuous)
  have hcR : Continuous fun g : GroupL1 μ => ∫ x, g.toLp x ∂μ :=
    continuous_integral.comp (GroupL1.toLpLI μ).continuous
  refine congrArg (fun h => h f) <| (denseRange_ccToGroupL1 (μ := μ)).equalizer hcL hcR
    (funext fun φ => ?_)
  change ∫ x, (biInvariantProjL1 μ K (ccToGroupL1 μ φ)).toLp x ∂μ =
    ∫ x, (ccToGroupL1 μ φ).toLp x ∂μ
  rw [biInvariantProjL1_ccToGroupL1]
  have h1 := coeFn_ccToGroupL1 (μ := μ) (biInvariantAverageCc K φ)
  have h2 := coeFn_ccToGroupL1 (μ := μ) φ
  calc ∫ x, (ccToGroupL1 μ (biInvariantAverageCc K φ)).toLp x ∂μ
      = ∫ x, biInvariantAverageCc K φ x ∂μ := integral_congr_ae h1
    _ = ∫ x, φ x ∂μ := integral_biInvariantAverageCc K φ
    _ = ∫ x, (ccToGroupL1 μ φ).toLp x ∂μ := (integral_congr_ae h2).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma isCompact_subgroup_set (K : Subgroup G) [CompactSpace K] :
    IsCompact (K : Set G) :=
  isCompact_iff_compactSpace.mpr inferInstance

/-- Classical left projection law `(h * f)^♯ = h^♯ * f` for `f ∈ C_c(K \ G / K)` and
`h ∈ C_c(G)`. -/
theorem biInvariantAverageCc_haarConv_left {μ : Measure G} [μ.IsHaarMeasure]
    (K : Subgroup G) [CompactSpace K] {f : C_c(G, ℂ)} (hf : TauCeti.IsBiInvariant K f)
    (h : C_c(G, ℂ)) :
    biInvariantAverageCc K (MeasureTheory.haarConv μ h f) =
      MeasureTheory.haarConv μ (biInvariantAverageCc K h) f := by
  ext x
  rw [biInvariantAverageCc_apply, MeasureTheory.haarConv_apply]
  have hK : IsCompact (K : Set G) := isCompact_subgroup_set K
  have hL_pt (k₁ k₂ : K) :
      MeasureTheory.haarConv μ h f ((k₁ : G) * x * (k₂ : G)) =
        ∫ y, h y * f (y⁻¹ * (k₁ : G) * x) ∂μ := by
    rw [MeasureTheory.haarConv_apply]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [show y⁻¹ * ((k₁ : G) * x * (k₂ : G)) = (y⁻¹ * (k₁ : G) * x) * (k₂ : G) by group,
      hf.mul_right (y⁻¹ * (k₁ : G) * x) k₂]
  have hL_k2 (k₁ : K) :
      (∫ k₂ : K, MeasureTheory.haarConv μ h f ((k₁ : G) * x * (k₂ : G)) ∂haarProb K) =
        ∫ y, h y * f (y⁻¹ * (k₁ : G) * x) ∂μ := by
    simp_rw [hL_pt k₁]; simp
  simp_rw [hL_k2]
  have hR_inner (y : G) :
      biInvariantAverageCc K h y * f (y⁻¹ * x) =
        ∫ k₁ : K, (∫ k₂ : K, h ((k₁ : G) * y * (k₂ : G)) * f (y⁻¹ * x) ∂haarProb K)
          ∂haarProb K := by
    rw [biInvariantAverageCc_apply, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun k₁ => ?_)
    dsimp only; rw [← integral_mul_const]
  simp_rw [hR_inner]
  have hF2_cont : Continuous (uncurry fun y : G => fun k₁ : K =>
      ∫ k₂ : K, h ((k₁ : G) * y * (k₂ : G)) * f (y⁻¹ * x) ∂haarProb K) := by
    refine TauCeti.continuous_integral_of_compact_support (haarProb K) isCompact_univ ?_
      fun _ _ _ => trivial
    simp only [uncurry_def]; fun_prop
  have hF2_supp : HasCompactSupport (uncurry fun y : G => fun k₁ : K =>
      ∫ k₂ : K, h ((k₁ : G) * y * (k₂ : G)) * f (y⁻¹ * x) ∂haarProb K) := by
    refine (((hK.mul h.hasCompactSupport).mul hK).closure.prod isCompact_univ).closure_of_subset
      ?_
    rintro ⟨y, k₁⟩ hne
    have hne2 : ∃ k₂ : K, h ((k₁ : G) * y * (k₂ : G)) * f (y⁻¹ * x) ≠ 0 := by
      by_contra! hall; exact hne (by simp [hall])
    obtain ⟨k₂, hk₂⟩ := hne2
    refine ⟨subset_closure ?_, Set.mem_univ k₁⟩
    refine Set.mem_mul.mpr ⟨((k₁⁻¹ : K) : G) * ((k₁ : G) * y * (k₂ : G)),
      Set.mem_mul.mpr ⟨(k₁⁻¹ : K), k₁⁻¹.2, (k₁ : G) * y * (k₂ : G),
        subset_tsupport _ (left_ne_zero_of_mul hk₂), rfl⟩, (k₂⁻¹ : K), k₂⁻¹.2, ?_⟩
    simp only [Subgroup.coe_inv]; group
  rw [integral_integral_swap_of_hasCompactSupport hF2_cont hF2_supp]
  refine integral_congr_ae (.of_forall fun k₁ => ?_)
  dsimp only
  have hc2 : Continuous (uncurry fun y : G => fun k₂ : K =>
      h ((k₁ : G) * y * (k₂ : G)) * f (y⁻¹ * x)) := by
    simp only [uncurry_def]; fun_prop
  have hs2 : HasCompactSupport (uncurry fun y : G => fun k₂ : K =>
      h ((k₁ : G) * y * (k₂ : G)) * f (y⁻¹ * x)) := by
    refine (((hK.mul h.hasCompactSupport).mul hK).closure.prod isCompact_univ).closure_of_subset
      ?_
    rintro ⟨y, k₂⟩ hne
    refine ⟨subset_closure ?_, Set.mem_univ k₂⟩
    refine Set.mem_mul.mpr ⟨((k₁⁻¹ : K) : G) * ((k₁ : G) * y * (k₂ : G)),
      Set.mem_mul.mpr ⟨(k₁⁻¹ : K), k₁⁻¹.2, (k₁ : G) * y * (k₂ : G),
        subset_tsupport _ (left_ne_zero_of_mul hne), rfl⟩, (k₂⁻¹ : K), k₂⁻¹.2, ?_⟩
    simp only [Subgroup.coe_inv]; group
  rw [integral_integral_swap_of_hasCompactSupport hc2 hs2]
  have hcov (k₂ : K) :
      (∫ y, h ((k₁ : G) * y * (k₂ : G)) * f (y⁻¹ * x) ∂μ) =
        ∫ y, h y * f (y⁻¹ * (k₁ : G) * x) ∂μ := by
    have hpt :
        (fun y : G => h ((k₁ : G) * y * (k₂ : G)) * f (y⁻¹ * x)) =
          fun y : G =>
            h ((k₁ : G) * y * (k₂ : G)) * f (((k₁ : G) * y * (k₂ : G))⁻¹ * (k₁ : G) * x) := by
      ext y; congr 1
      rw [show ((k₁ : G) * y * (k₂ : G))⁻¹ * (k₁ : G) * x = (k₂⁻¹ : K) * (y⁻¹ * x) by
        simp only [Subgroup.coe_inv]; group]
      exact (hf.mul_left (y⁻¹ * x) k₂⁻¹).symm
    rw [hpt]
    have hl := integral_mul_left_eq_self (μ := μ)
      (fun z : G => h (z * (k₂ : G)) * f ((z * (k₂ : G))⁻¹ * (k₁ : G) * x)) (k₁ : G)
    rw [hl]
    have hr := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μ)
      (f := fun z : G => h z * f (z⁻¹ * (k₁ : G) * x))
      (by fun_prop) (h.hasCompactSupport.mul_right) (k₂ : G)
    rw [modularCharacter_eq_one_of_mem_compact K k₂, NNReal.coe_one, one_smul] at hr
    exact hr
  simp_rw [hcov]; simp

private lemma mulWeightCc_biInvariantAverageCc_left {K : Subgroup G} [CompactSpace K]
    {ω : Weight G} (hω : ω.IsBiInvariant K) (φ : C_c(G, ℂ)) :
    mulWeightCc ω (biInvariantAverageCc K φ) = biInvariantAverageCc K (mulWeightCc ω φ) := by
  ext x
  rw [mulWeightCc_apply, biInvariantAverageCc_apply, biInvariantAverageCc_apply,
    Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun k₁ => ?_)
  change (ω x : ℂ) * ∫ k₂ : K, φ ((k₁ : G) * x * (k₂ : G)) ∂haarProb K = _
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun k₂ => ?_)
  change (ω x : ℂ) * φ ((k₁ : G) * x * (k₂ : G)) = mulWeightCc ω φ ((k₁ : G) * x * (k₂ : G))
  rw [mulWeightCc_apply, Complex.real_smul, hω.mul_right ((k₁ : G) * x) k₂, hω.mul_left x k₁]

/-- **Section 3.1 projection law (general `h`, bi-invariant `f`)**: for a `K`-bi-invariant weight
`ω`, `f ∈ C_c(K \ G / K)`, and `h ∈ C_c(G)`, `(h ∗_ω f)^♯ = h^♯ ∗_ω f`. -/
theorem biInvariantAverageCc_weightedConvCc_left {μ : Measure G} [μ.IsHaarMeasure]
    (K : Subgroup G) [CompactSpace K] {ω : Weight G} (hω : ω.IsBiInvariant K)
    {f : C_c(G, ℂ)} (hf : TauCeti.IsBiInvariant K f) (h : C_c(G, ℂ)) :
    biInvariantAverageCc K (weightedConvCc μ ω h f) =
      weightedConvCc μ ω (biInvariantAverageCc K h) f := by
  apply (mulWeightCcEquiv (𝕜 := ℂ) ω).injective
  simp only [mulWeightCcEquiv_apply, mulWeightCc_biInvariantAverageCc_left hω,
    mulWeightCc_weightedConvCc]
  exact biInvariantAverageCc_haarConv_left (μ := μ) K
    ((isBiInvariant_mulWeightCc_iff (E := ℂ) hω).mpr hf) (mulWeightCc ω h)

/-- Classical `L¹` projection law `biInvariantProjL1 μ K (h * f) = biInvariantProjL1 μ K h * f`
for `f ∈ biInvariantSubalgebra μ K` and `h ∈ GroupL1 μ`. -/
theorem biInvariantProjL1_mul_left {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) [CompactSpace K] {f : GroupL1 μ} (hf : f ∈ biInvariantSubalgebra μ K)
    (h : GroupL1 μ) :
    biInvariantProjL1 μ K (h * f) = biInvariantProjL1 μ K h * f := by
  let fbi : BiInvariantL1 μ K := ⟨f, hf⟩
  have h1 : ∀ ψ : C_c(G, ℂ), TauCeti.IsBiInvariant K ψ →
      ∀ φ : C_c(G, ℂ),
        biInvariantProjL1 μ K (ccToGroupL1 μ φ * ccToGroupL1 μ ψ) =
          biInvariantProjL1 μ K (ccToGroupL1 μ φ) * ccToGroupL1 μ ψ := by
    intro ψ hψ φ
    rw [← ccToGroupL1_haarConv, biInvariantProjL1_ccToGroupL1, biInvariantProjL1_ccToGroupL1,
      ← ccToGroupL1_haarConv, biInvariantAverageCc_haarConv_left K hψ φ]
  have h2 : ∀ ψ : C_c(G, ℂ), TauCeti.IsBiInvariant K ψ →
      biInvariantProjL1 μ K (h * ccToGroupL1 μ ψ) =
        biInvariantProjL1 μ K h * ccToGroupL1 μ ψ := by
    intro ψ hψ
    have hcL : Continuous fun g : GroupL1 μ => biInvariantProjL1 μ K (g * ccToGroupL1 μ ψ) :=
      (biInvariantProjL1 μ K).continuous.comp (continuous_id.mul continuous_const)
    have hcR : Continuous fun g : GroupL1 μ => biInvariantProjL1 μ K g * ccToGroupL1 μ ψ :=
      ((biInvariantProjL1 μ K).continuous).mul continuous_const
    exact congrArg (fun k => k h) <|
      (denseRange_ccToGroupL1 (μ := μ)).equalizer hcL hcR (funext fun φ => h1 ψ hψ φ)
  have hcL : Continuous fun g : BiInvariantL1 μ K => biInvariantProjL1 μ K (h * g.toGroupL1) :=
    (biInvariantProjL1 μ K).continuous.comp
      (continuous_const.mul
        (Isometry.of_dist_eq (f := BiInvariantL1.toGroupL1) fun _ _ => rfl).continuous)
  have hcR : Continuous fun g : BiInvariantL1 μ K => biInvariantProjL1 μ K h * g.toGroupL1 :=
    continuous_const.mul
      (Isometry.of_dist_eq (f := BiInvariantL1.toGroupL1) fun _ _ => rfl).continuous
  have hS := dense_ccToGroupL1_biInvariant (μ := μ) K
  have heq : ∀ g ∈ {g : BiInvariantL1 μ K |
      ∃ ψ : C_c(G, ℂ), TauCeti.IsBiInvariant K ψ ∧ g.toGroupL1 = ccToGroupL1 μ ψ},
      biInvariantProjL1 μ K (h * g.toGroupL1) = biInvariantProjL1 μ K h * g.toGroupL1 := by
    rintro g ⟨ψ, hψ, hg⟩; rw [hg]; exact h2 ψ hψ
  exact congrFun (Continuous.ext_on hS hcL hcR heq) fbi

/-- Weighted `L¹` projection law
`biInvariantProjWeightedL1 K (h * f) = biInvariantProjWeightedL1 K h * f` for `K`-bi-invariant `f`
in `WeightedL1 μ ω` and `h ∈ WeightedL1 μ ω`. -/
theorem biInvariantProjWeightedL1_mul_left {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {ω : Weight G} (K : Subgroup G) [CompactSpace K] {f : WeightedL1 μ ω}
    (hf : WeightedL1.mulWeightGroupL1 μ ω f ∈ biInvariantSubalgebra μ K)
    (h : WeightedL1 μ ω) :
    WeightedL1.biInvariantProjWeightedL1 K (h * f) =
      WeightedL1.biInvariantProjWeightedL1 K h * f := by
  apply (WeightedL1.mulWeightGroupL1 μ ω).injective
  simp only [WeightedL1.mulWeightGroupL1_biInvariantProjWeightedL1, WeightedL1.mulWeightGroupL1_mul]
  exact biInvariantProjL1_mul_left K hf (WeightedL1.mulWeightGroupL1 μ ω h)

omit [LocallyCompactSpace G] in
/-- Weighted convolution `weightedConvCc μ ω h f` is `K`-bi-invariant whenever `ω` is
`K`-bi-invariant, `h` is left `K`-invariant, and `f` is `K`-bi-invariant. -/
theorem isBiInvariant_weightedConvCc_of_isLeftKInvariant {μ : Measure G} [μ.IsHaarMeasure]
    {K : Subgroup G} {ω : Weight G} (hω : ω.IsBiInvariant K) {h f : C_c(G, ℂ)}
    (hh : IsLeftKInvariant K h) (hf : TauCeti.IsBiInvariant K f) :
    TauCeti.IsBiInvariant K (weightedConvCc μ ω h f) := by
  rw [TauCeti.isBiInvariant_iff]
  intro x k₁ k₂
  rw [weightedConvCc_apply, weightedConvFun_apply, weightedConvCc_apply, weightedConvFun_apply,
    Weight.isBiInvariant_iff.mp hω x k₁ k₂]
  congr 1
  rw [← integral_mul_left_eq_self _ (k₁ : G)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [show ((k₁ : G) * y)⁻¹ * ((k₁ : G) * x * (k₂ : G)) = (y⁻¹ * x) * (k₂ : G) by group,
    hh.apply y k₁, hf.mul_right (y⁻¹ * x) k₂, hω.mul_left y k₁, hω.mul_right (y⁻¹ * x) k₂]

/-- **Section 3.1 projection law (left `K`-invariant `h`, bi-invariant `f`)**: if `ω` is a
`K`-bi-invariant weight, `f ∈ C_c(K \ G / K)`, and `h ∈ C_c(G)` is left `K`-invariant, then
`(h ∗_ω f)^♯ = h ∗_ω f^♯`. -/
theorem biInvariantAverageCc_weightedConvCc_right {μ : Measure G} [μ.IsHaarMeasure]
    (K : Subgroup G) [CompactSpace K] {ω : Weight G} (hω : ω.IsBiInvariant K)
    {f h : C_c(G, ℂ)} (hf : TauCeti.IsBiInvariant K f) (hh : IsLeftKInvariant K h) :
    biInvariantAverageCc K (weightedConvCc μ ω h f) =
      weightedConvCc μ ω h (biInvariantAverageCc K f) := by
  rw [IsBiInvariant.biInvariantAverageCc_eq
      (isBiInvariant_weightedConvCc_of_isLeftKInvariant (μ := μ) hω hh hf),
    IsBiInvariant.biInvariantAverageCc_eq hf]

end ProjectionIdentities

/-! ### 2. Continuous Involutive Automorphisms and Weighted Convolution -/

section InvolutiveAutConv

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma mulEquivHaarChar_eq_one_of_involutive (θ : G ≃ₜ* G) (hθ : Function.Involutive θ) :
    mulEquivHaarChar θ = 1 := by
  have htrans : θ.trans θ = ContinuousMulEquiv.refl G := by
    ext x; exact hθ x
  have hsq : mulEquivHaarChar θ * mulEquivHaarChar θ = 1 := by
    rw [← mulEquivHaarChar_trans, htrans, mulEquivHaarChar_refl]
  have hpos : 0 < (mulEquivHaarChar θ : ℝ) := mulEquivHaarChar_pos θ
  have hsqR : ((mulEquivHaarChar θ : ℝ)) ^ 2 = 1 := by
    rw [sq]; exact_mod_cast hsq
  have h1 : (mulEquivHaarChar θ : ℝ) = ((1 : ℝ≥0) : ℝ) := by
    simpa using (sq_eq_one_iff.mp hsqR).resolve_right (by linarith)
  exact NNReal.eq h1

/-- Any continuous involutive automorphism preserves every regular Haar measure `μ`. -/
theorem measure_map_eq_self_of_involutive (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (θ : G ≃ₜ* G) (hθ : Function.Involutive θ) :
    μ.map θ = μ := by
  have hchar := mulEquivHaarChar_smul_map μ θ
  rwa [mulEquivHaarChar_eq_one_of_involutive θ hθ, one_smul] at hchar

/-- Measure preservation of a continuous involutive automorphism packaged on `MeasurableEquiv`. -/
theorem measurePreserving_of_involutive (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (θ : G ≃ₜ* G) (hθ : Function.Involutive θ) :
    MeasurePreserving θ.toHomeomorph.toMeasurableEquiv μ μ :=
  ⟨θ.toHomeomorph.toMeasurableEquiv.measurable, measure_map_eq_self_of_involutive μ θ hθ⟩

/-- **Theorem**: if `θ` is a continuous involutive automorphism of `G` and `ω` is
a weight with `ω^θ = ω`, then `f^θ ∗_ω h^θ = (f ∗_ω h)^θ` for all `f, h ∈ C_c(G, ℂ)`. -/
theorem weightedConvCc_compAut {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {ω : Weight G} (θ : G ≃ₜ* G) (hθ : Function.Involutive θ) (hω : ω.compAut θ = ω)
    (f h : C_c(G, ℂ)) :
    weightedConvCc μ ω (compAutCc θ f) (compAutCc θ h) =
      compAutCc θ (weightedConvCc μ ω f h) := by
  ext x
  rw [weightedConvCc_apply, weightedConvFun_apply, compAutCc_apply, weightedConvCc_apply,
    weightedConvFun_apply]
  have hωx : ω (θ x) = ω x := by
    simpa [Weight.compAut_apply] using congrFun (congrArg DFunLike.coe hω) x
  rw [hωx]; congr 1
  let e : G ≃ᵐ G := θ.toHomeomorph.toMeasurableEquiv
  have he (z : G) : e z = θ z := rfl
  let F : G → ℂ := fun s => f s * h (s⁻¹ * θ x) * (ω s * ω (s⁻¹ * θ x))
  have hint :
      (fun y : G =>
        compAutCc θ f y * compAutCc θ h (y⁻¹ * x) * (ω y * ω (y⁻¹ * x))) =
      fun y : G => F (e y) := by
    ext y
    have hωy : ω y = ω (θ y) := by
      simpa [Weight.compAut_apply] using (congrFun (congrArg DFunLike.coe hω) y).symm
    have hωyx : ω (y⁻¹ * x) = ω (θ (y⁻¹ * x)) := by
      simpa [Weight.compAut_apply] using (congrFun (congrArg DFunLike.coe hω) (y⁻¹ * x)).symm
    dsimp only [F]; rw [he y, compAutCc_apply, compAutCc_apply, hωy, hωyx]
    rw [map_mul θ, map_inv θ]
  rw [hint]
  exact (measurePreserving_of_involutive μ θ hθ).integral_comp' F

end InvolutiveAutConv

/-! ### 3. The Banach Algebra $\mathcal{L}^1_\omega(K \setminus G / K)$ -/

section WeightedBiInvariantSubalgebra

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The closed subalgebra `𝓛¹_ω(K \ G / K)` of `K`-bi-invariant elements inside `WeightedL1 μ ω`,
characterized via `WeightedL1.mulWeightAlgHom μ ω`. -/
def weightedBiInvariantSubalgebra (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) (ω : Weight G) : NonUnitalSubalgebra ℂ (WeightedL1 μ ω) :=
  (biInvariantSubalgebra μ K).toNonUnitalSubalgebra.comap (WeightedL1.mulWeightAlgHom μ ω)

theorem mem_weightedBiInvariantSubalgebra_iff {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) (ω : Weight G) (f : WeightedL1 μ ω) :
    f ∈ weightedBiInvariantSubalgebra μ K ω ↔
      WeightedL1.mulWeightGroupL1 μ ω f ∈ biInvariantSubalgebra μ K :=
  Iff.rfl

theorem isClosed_weightedBiInvariantSubalgebra {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) (ω : Weight G) :
    IsClosed (weightedBiInvariantSubalgebra μ K ω : Set (WeightedL1 μ ω)) :=
  (isClosed_biInvariantSubalgebra K).preimage (WeightedL1.mulWeightGroupL1 μ ω).continuous

/-- The Banach convolution algebra `𝓛¹_ω(K \ G / K)` of `K`-bi-invariant functions in
`WeightedL1 μ ω`. -/
@[ext]
structure WeightedBiInvariantL1 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) (ω : Weight G) where
  /-- Underlying element of `WeightedL1 μ ω`. -/
  toWeightedL1 : WeightedL1 μ ω
  /-- `K`-bi-invariance membership witness. -/
  mem_subalgebra : toWeightedL1 ∈ weightedBiInvariantSubalgebra μ K ω

namespace WeightedBiInvariantL1

section Instances

variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G} {ω : Weight G}

lemma toWeightedL1_injective :
    Function.Injective (WeightedBiInvariantL1.toWeightedL1 (μ := μ) (K := K) (ω := ω)) :=
  fun _ _ h => WeightedBiInvariantL1.ext h

instance : Zero (WeightedBiInvariantL1 μ K ω) := ⟨⟨0, zero_mem _⟩⟩
instance : Add (WeightedBiInvariantL1 μ K ω) := ⟨fun f g => ⟨f.1 + g.1, add_mem f.2 g.2⟩⟩
instance : Neg (WeightedBiInvariantL1 μ K ω) := ⟨fun f => ⟨-f.1, neg_mem f.2⟩⟩
instance : Sub (WeightedBiInvariantL1 μ K ω) := ⟨fun f g => ⟨f.1 - g.1, sub_mem f.2 g.2⟩⟩
instance : SMul ℕ (WeightedBiInvariantL1 μ K ω) := ⟨fun n f => ⟨n • f.1, nsmul_mem f.2 n⟩⟩
instance : SMul ℤ (WeightedBiInvariantL1 μ K ω) := ⟨fun n f => ⟨n • f.1, zsmul_mem f.2 n⟩⟩
instance : SMul ℂ (WeightedBiInvariantL1 μ K ω) :=
  ⟨fun c f => ⟨c • f.1, SMulMemClass.smul_mem c f.2⟩⟩
instance : Mul (WeightedBiInvariantL1 μ K ω) := ⟨fun f g => ⟨f.1 * g.1, mul_mem f.2 g.2⟩⟩

@[simp] lemma toWeightedL1_zero : (0 : WeightedBiInvariantL1 μ K ω).toWeightedL1 = 0 := rfl
@[simp] lemma toWeightedL1_add (f g : WeightedBiInvariantL1 μ K ω) :
    (f + g).toWeightedL1 = f.1 + g.1 := rfl
@[simp] lemma toWeightedL1_neg (f : WeightedBiInvariantL1 μ K ω) :
    (-f).toWeightedL1 = -f.1 := rfl
@[simp] lemma toWeightedL1_sub (f g : WeightedBiInvariantL1 μ K ω) :
    (f - g).toWeightedL1 = f.1 - g.1 := rfl
@[simp] lemma toWeightedL1_smul (c : ℂ) (f : WeightedBiInvariantL1 μ K ω) :
    (c • f).toWeightedL1 = c • f.1 := rfl
@[simp] lemma toWeightedL1_mul (f g : WeightedBiInvariantL1 μ K ω) :
    (f * g).toWeightedL1 = f.1 * g.1 := rfl

instance : NonUnitalRing (WeightedBiInvariantL1 μ K ω) :=
  toWeightedL1_injective.nonUnitalRing _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℂ (WeightedBiInvariantL1 μ K ω) := toWeightedL1_injective.module ℂ
  { toFun := WeightedBiInvariantL1.toWeightedL1, map_zero' := rfl, map_add' _ _ := rfl }
  fun _ _ => rfl

/-- Underlying `ℂ`-linear inclusion `WeightedBiInvariantL1 μ K ω →ₗ[ℂ] WeightedL1 μ ω`. -/
def toWeightedL1Linear : WeightedBiInvariantL1 μ K ω →ₗ[ℂ] WeightedL1 μ ω where
  toFun := WeightedBiInvariantL1.toWeightedL1; map_add' _ _ := rfl; map_smul' _ _ := rfl

instance : NormedAddCommGroup (WeightedBiInvariantL1 μ K ω) := @NormedAddCommGroup.ofSeparation
  (WeightedBiInvariantL1 μ K ω)
  (.induced _ _ (toWeightedL1Linear (μ := μ) (K := K) (ω := ω)).toAddMonoidHom)
  fun _ hf => toWeightedL1_injective <| norm_eq_zero.mp hf

instance : NormedSpace ℂ (WeightedBiInvariantL1 μ K ω) := .induced ℂ _ _ toWeightedL1Linear

@[simp] lemma norm_def (f : WeightedBiInvariantL1 μ K ω) : ‖f‖ = ‖f.toWeightedL1‖ := rfl

instance : NonUnitalNormedRing (WeightedBiInvariantL1 μ K ω) :=
  { (inferInstance : NormedAddCommGroup (WeightedBiInvariantL1 μ K ω)),
    (inferInstance : NonUnitalRing (WeightedBiInvariantL1 μ K ω)) with
    norm_mul_le f g := norm_mul_le f.1 g.1 }

instance : IsScalarTower ℂ (WeightedBiInvariantL1 μ K ω) (WeightedBiInvariantL1 μ K ω) :=
  ⟨fun c f g => WeightedBiInvariantL1.ext (smul_assoc c f.1 g.1)⟩

instance : SMulCommClass ℂ (WeightedBiInvariantL1 μ K ω) (WeightedBiInvariantL1 μ K ω) :=
  ⟨fun c f g => WeightedBiInvariantL1.ext (smul_comm c f.1 g.1)⟩

instance : CompleteSpace (WeightedBiInvariantL1 μ K ω) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hcu : CauchySeq fun n => (u n).toWeightedL1 :=
      (Isometry.of_dist_eq (f := WeightedBiInvariantL1.toWeightedL1)
        fun _ _ => rfl).uniformContinuous.comp_cauchySeq hu
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcu
    have hlmem : l ∈ weightedBiInvariantSubalgebra μ K ω :=
      (isClosed_weightedBiInvariantSubalgebra K ω).mem_of_tendsto hl (.of_forall fun n => (u n).2)
    exact ⟨⟨l, hlmem⟩, by
      simpa [Metric.tendsto_atTop, dist_eq_norm] using Metric.tendsto_atTop.mp hl⟩

variable (μ K ω) in
/-- Isometric linear equivalence `WeightedBiInvariantL1 μ K ω ≃ₗᵢ[ℂ] BiInvariantL1 μ K` given by
pointwise multiplication by `ω`. -/
def mulWeightBiInvariantLI : WeightedBiInvariantL1 μ K ω ≃ₗᵢ[ℂ] BiInvariantL1 μ K where
  toFun f := ⟨WeightedL1.mulWeightGroupL1 μ ω f.toWeightedL1, f.mem_subalgebra⟩
  invFun u := ⟨(WeightedL1.mulWeightGroupL1 μ ω).symm u.toGroupL1, by
    rw [mem_weightedBiInvariantSubalgebra_iff, (WeightedL1.mulWeightGroupL1 μ ω).apply_symm_apply]
    exact u.mem_subalgebra⟩
  left_inv f := WeightedBiInvariantL1.ext ((WeightedL1.mulWeightGroupL1 μ ω).symm_apply_apply _)
  right_inv u := BiInvariantL1.ext ((WeightedL1.mulWeightGroupL1 μ ω).apply_symm_apply _)
  map_add' f g := BiInvariantL1.ext (map_add (WeightedL1.mulWeightGroupL1 μ ω) f.1 g.1)
  map_smul' c f := BiInvariantL1.ext (map_smul (WeightedL1.mulWeightGroupL1 μ ω) c f.1)
  norm_map' f := (WeightedL1.mulWeightGroupL1 μ ω).norm_map f.1

@[simp]
lemma mulWeightBiInvariantLI_toGroupL1 (f : WeightedBiInvariantL1 μ K ω) :
    (mulWeightBiInvariantLI μ K ω f).toGroupL1 = WeightedL1.mulWeightGroupL1 μ ω f.toWeightedL1 :=
  rfl

@[simp]
lemma mulWeightBiInvariantLI_symm_toWeightedL1 (u : BiInvariantL1 μ K) :
    ((mulWeightBiInvariantLI μ K ω).symm u).toWeightedL1 =
      (WeightedL1.mulWeightGroupL1 μ ω).symm u.toGroupL1 :=
  rfl

variable (μ K ω) in
/-- Nonunital `ℂ`-algebra homomorphism `WeightedBiInvariantL1 μ K ω →ₙₐ[ℂ] BiInvariantL1 μ K`. -/
def mulWeightBiInvariantAlgHom : WeightedBiInvariantL1 μ K ω →ₙₐ[ℂ] BiInvariantL1 μ K where
  toFun := mulWeightBiInvariantLI μ K ω
  map_zero' := map_zero (mulWeightBiInvariantLI μ K ω)
  map_add' := map_add (mulWeightBiInvariantLI μ K ω)
  map_smul' := map_smul (mulWeightBiInvariantLI μ K ω)
  map_mul' f g := BiInvariantL1.ext <| by
    simp only [mulWeightBiInvariantLI_toGroupL1, toWeightedL1_mul, WeightedL1.mulWeightGroupL1_mul,
      BiInvariantL1.toGroupL1_mul]

variable (μ K ω) in
/-- Inverse nonunital `ℂ`-algebra homomorphism
`BiInvariantL1 μ K →ₙₐ[ℂ] WeightedBiInvariantL1 μ K ω`. -/
def mulWeightBiInvariantAlgHomInv : BiInvariantL1 μ K →ₙₐ[ℂ] WeightedBiInvariantL1 μ K ω where
  toFun := (mulWeightBiInvariantLI μ K ω).symm
  map_zero' := map_zero (mulWeightBiInvariantLI μ K ω).symm
  map_add' := map_add (mulWeightBiInvariantLI μ K ω).symm
  map_smul' := map_smul (mulWeightBiInvariantLI μ K ω).symm
  map_mul' u v := (mulWeightBiInvariantLI μ K ω).injective <| by
    apply BiInvariantL1.ext
    simp only [mulWeightBiInvariantLI_toGroupL1, BiInvariantL1.toGroupL1_mul,
      mulWeightBiInvariantLI_symm_toWeightedL1, toWeightedL1_mul,
      WeightedL1.mulWeightGroupL1_mul, (WeightedL1.mulWeightGroupL1 μ ω).apply_symm_apply]

@[simp]
lemma mulWeightBiInvariantAlgHom_apply (f : WeightedBiInvariantL1 μ K ω) :
    mulWeightBiInvariantAlgHom μ K ω f = mulWeightBiInvariantLI μ K ω f := rfl

@[simp]
lemma mulWeightBiInvariantAlgHomInv_apply (u : BiInvariantL1 μ K) :
    mulWeightBiInvariantAlgHomInv μ K ω u = (mulWeightBiInvariantLI μ K ω).symm u := rfl

end Instances

end WeightedBiInvariantL1

variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

theorem ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff (K : Subgroup G) [CompactSpace K]
    {ω : Weight G} (hω : ω.IsBiInvariant K) (φ : C_c(G, ℂ)) :
    WeightedL1.ccToWeightedL1 μ ω φ ∈ weightedBiInvariantSubalgebra μ K ω ↔
      TauCeti.IsBiInvariant K φ := by
  rw [mem_weightedBiInvariantSubalgebra_iff, WeightedL1.mulWeightGroupL1_ccToWeightedL1,
    ccToGroupL1_mem_biInvariantSubalgebra_iff K, isBiInvariant_mulWeightCc_iff (E := ℂ) hω]

/-- Construct a `WeightedBiInvariantL1 μ K ω` element from any pointwise `K`-bi-invariant function
integrable with respect to `weightedMeasure μ ω`. -/
def integrableBiInvariantToWeightedL1 (K : Subgroup G) [CompactSpace K] {ω : Weight G}
    (hω : ω.IsBiInvariant K) {g : G → ℂ} (hg : Integrable g (weightedMeasure μ ω))
    (hbi : TauCeti.IsBiInvariant K g) : WeightedBiInvariantL1 μ K ω :=
  let u := integrableBiInvariantToL1 K ((integrable_weightedMeasure_iff μ ω).1 hg)
    ((isBiInvariant_mulWeight_iff (E := ℂ) hω).2 hbi)
  (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).symm u

theorem coeFn_integrableBiInvariantToWeightedL1 (K : Subgroup G) [CompactSpace K] {ω : Weight G}
    (hω : ω.IsBiInvariant K) {g : G → ℂ} (hg : Integrable g (weightedMeasure μ ω))
    (hbi : TauCeti.IsBiInvariant K g) :
    ((integrableBiInvariantToWeightedL1 (μ := μ) K hω hg hbi).toWeightedL1 : G → ℂ) =ᵐ[μ] g := by
  simp only [integrableBiInvariantToWeightedL1,
    WeightedBiInvariantL1.mulWeightBiInvariantLI_symm_toWeightedL1,
    WeightedL1.mulWeightGroupL1_symm_toLp]
  have h1 := WeightedL1.coeFn_mulWeightLI_symm (μ := μ) (ω := ω)
    ((integrableBiInvariantToL1 K ((integrable_weightedMeasure_iff μ ω).1 hg)
      ((isBiInvariant_mulWeight_iff (E := ℂ) hω).2 hbi)).toGroupL1.toLp)
  have h2 : (integrableBiInvariantToL1 K ((integrable_weightedMeasure_iff μ ω).1 hg)
      ((isBiInvariant_mulWeight_iff (E := ℂ) hω).2 hbi)).toGroupL1.toLp =
      ((integrable_weightedMeasure_iff μ ω).1 hg).toL1 (mulWeight ω g) := rfl
  have h3 := ((integrable_weightedMeasure_iff μ ω).1 hg).coeFn_toL1
  filter_upwards [h1, h3] with x hx1 hx3
  change ((WeightedL1.mulWeightLI μ ω).symm _ : G → ℂ) x = _ at hx1
  rw [h2] at hx1 ⊢
  rw [hx1, divWeight_apply, hx3, mulWeight_apply, smul_smul, inv_mul_cancel₀ (ω.ne_zero x),
    one_smul]

/-- Every element of `WeightedBiInvariantL1 μ K ω` admits an everywhere `K`-bi-invariant
representative integrable with respect to `weightedMeasure μ ω`. -/
theorem exists_isBiInvariant_ae_eq (K : Subgroup G) [CompactSpace K] {ω : Weight G}
    (hω : ω.IsBiInvariant K) (f : WeightedBiInvariantL1 μ K ω) :
    ∃ g : G → ℂ, Integrable g (weightedMeasure μ ω) ∧ TauCeti.IsBiInvariant K g ∧
      g =ᵐ[μ] (f.toWeightedL1 : G → ℂ) := by
  obtain ⟨g₀, hg₀_int, hg₀_bi, hg₀_ae⟩ :=
    exists_integrable_isBiInvariant_ae_eq K (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω f)
  let g := divWeight ω g₀
  refine ⟨g, (integrable_weightedMeasure_iff μ ω).2 ?_,
    (isBiInvariant_divWeight_iff (E := ℂ) hω).2 hg₀_bi, ?_⟩
  · simpa [g] using hg₀_int
  · have hm : (WeightedL1.mulWeightLI μ ω f.toWeightedL1 : G → ℂ) =ᵐ[μ]
        mulWeight ω f.toWeightedL1 :=
      WeightedL1.coeFn_mulWeightLI f.toWeightedL1
    filter_upwards [hg₀_ae, hm] with x hx1 hx2
    rw [WeightedBiInvariantL1.mulWeightBiInvariantLI_toGroupL1,
      WeightedL1.toLp_mulWeightGroupL1] at hx1
    change divWeight ω g₀ x = (f.toWeightedL1 : G → ℂ) x
    have hmul : g₀ x = mulWeight ω f.toWeightedL1 x := hx1.trans hx2
    rw [divWeight_apply, hmul, mulWeight_apply, smul_smul, inv_mul_cancel₀ (ω.ne_zero x), one_smul]

/-- **Theorem**: for a `K`-bi-invariant weight `ω`, the compactly supported
`K`-bi-invariant continuous functions `C_c(K \ G / K)` form a dense subset of
`WeightedBiInvariantL1 μ K ω`. -/
theorem dense_ccToWeightedL1_biInvariant (K : Subgroup G) [CompactSpace K] {ω : Weight G}
    (hω : ω.IsBiInvariant K) :
    Dense {f : WeightedBiInvariantL1 μ K ω |
      ∃ φ : C_c(G, ℂ), TauCeti.IsBiInvariant K φ ∧
        f.toWeightedL1 = WeightedL1.ccToWeightedL1 μ ω φ} := by
  let S₀ : Set (BiInvariantL1 μ K) :=
    {u : BiInvariantL1 μ K |
      ∃ ψ : C_c(G, ℂ), TauCeti.IsBiInvariant K ψ ∧ u.toGroupL1 = ccToGroupL1 μ ψ}
  have hS₀ : Dense S₀ := dense_ccToGroupL1_biInvariant K
  have him : Dense ((WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).symm '' S₀) := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨u, hu_dist, huS⟩ := Metric.dense_iff.1 hS₀
      (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω x) ε hε
    refine ⟨(WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).symm u, ?_, u, huS, rfl⟩
    rw [Metric.mem_ball, ← (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).symm_apply_apply x,
      dist_eq_norm, ← map_sub,
      (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).symm.norm_map, ← dist_eq_norm]
    exact Metric.mem_ball.mp hu_dist
  refine him.mono ?_
  rintro f ⟨u, ⟨ψ, hψ, hu⟩, rfl⟩
  refine ⟨divWeightCc ω ψ, (isBiInvariant_divWeightCc_iff (E := ℂ) hω).mpr hψ, ?_⟩
  apply (WeightedL1.mulWeightGroupL1 μ ω).injective
  rw [WeightedBiInvariantL1.mulWeightBiInvariantLI_symm_toWeightedL1,
    (WeightedL1.mulWeightGroupL1 μ ω).apply_symm_apply, hu,
    WeightedL1.mulWeightGroupL1_ccToWeightedL1]
  congr 1
  exact ((mulWeightCcEquiv (𝕜 := ℂ) ω).apply_symm_apply ψ).symm

end WeightedBiInvariantSubalgebra

/-! ### 4. Weighted Gelfand Pairs, Automorphism Criteria, and Inversion Symmetry -/

section WeightedGelfandPairDef

/-- **Definition (Weighted Gelfand pair)**: for a locally compact topological group `G`, a compact
subgroup `K ≤ G`, a regular left Haar measure `μ`, and a weight `ω : Weight G`, the triple
`(G, K, ω)` is a *weighted Gelfand pair* if `ω` is `K`-bi-invariant and the convolution algebra
`WeightedBiInvariantL1 μ K ω` (`𝓛¹_ω(K \ G / K)`) is commutative. -/
def IsWeightedGelfandPair (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (K : Subgroup G)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (ω : Weight G) : Prop :=
  ω.IsBiInvariant K ∧ ∀ f g : WeightedBiInvariantL1 μ K ω, f * g = g * f

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma isWeightedGelfandPair_def (K : Subgroup G) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] (ω : Weight G) :
    IsWeightedGelfandPair G K μ ω =
      (ω.IsBiInvariant K ∧ ∀ f g : WeightedBiInvariantL1 μ K ω, f * g = g * f) := rfl

@[simp, grind =]
theorem isWeightedGelfandPair_iff (K : Subgroup G) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] (ω : Weight G) :
    IsWeightedGelfandPair G K μ ω ↔
      ω.IsBiInvariant K ∧ ∀ f g : WeightedBiInvariantL1 μ K ω, f * g = g * f := Iff.rfl

theorem IsWeightedGelfandPair.isBiInvariant_weight {K : Subgroup G} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hgp : IsWeightedGelfandPair G K μ ω) :
    ω.IsBiInvariant K := hgp.1

theorem IsWeightedGelfandPair.mul_comm {K : Subgroup G} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hgp : IsWeightedGelfandPair G K μ ω)
    (f g : WeightedBiInvariantL1 μ K ω) : f * g = g * f := hgp.2 f g

/-- For any `K`-bi-invariant weight `ω`, `(G, K, ω)` is a weighted Gelfand pair iff `(G, K)` is
a classical Gelfand pair. -/
theorem isWeightedGelfandPair_iff_isClassicalGelfandPair (K : Subgroup G) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hω : ω.IsBiInvariant K) :
    IsWeightedGelfandPair G K μ ω ↔ IsClassicalGelfandPair G K μ := by
  rw [isWeightedGelfandPair_iff, isClassicalGelfandPair_iff]
  refine ⟨fun h u v => ?_, fun h => ⟨hω, fun f g => ?_⟩⟩
  · have hc := congrArg (WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω)
      (h.2 (WeightedBiInvariantL1.mulWeightBiInvariantAlgHomInv μ K ω u)
        (WeightedBiInvariantL1.mulWeightBiInvariantAlgHomInv μ K ω v))
    simpa [map_mul, (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).apply_symm_apply] using hc
  · apply (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).injective
    have hc := h (WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω f)
      (WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω g)
    rw [← map_mul, ← map_mul] at hc
    exact hc

theorem IsWeightedGelfandPair.isClassicalGelfandPair {K : Subgroup G} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hgp : IsWeightedGelfandPair G K μ ω) :
    IsClassicalGelfandPair G K μ :=
  (isWeightedGelfandPair_iff_isClassicalGelfandPair K μ hgp.isBiInvariant_weight).mp hgp

/-- **Remark (Section 3.1)**: setting `ω ≡ 1` recovers the classical notion of Gelfand pair. -/
theorem isWeightedGelfandPair_one_iff (K : Subgroup G) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] :
    IsWeightedGelfandPair G K μ (1 : Weight G) ↔ IsClassicalGelfandPair G K μ :=
  isWeightedGelfandPair_iff_isClassicalGelfandPair K μ (Weight.isBiInvariant_one K)

/-- `(G, K, ω)` is a weighted Gelfand pair iff `ω` is `K`-bi-invariant and `weightedConvCc μ ω`
commutes on compactly supported continuous `K`-bi-invariant functions. -/
theorem isWeightedGelfandPair_iff_weightedConvCc_comm (K : Subgroup G) [CompactSpace K]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (ω : Weight G) :
    IsWeightedGelfandPair G K μ ω ↔
      ω.IsBiInvariant K ∧
        ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
          weightedConvCc μ ω f g = weightedConvCc μ ω g f := by
  constructor
  · intro hgp
    refine ⟨hgp.isBiInvariant_weight, fun f g hf hg => ?_⟩
    have hcc := (isClassicalGelfandPair_iff_haarConv_comm K μ).mp hgp.isClassicalGelfandPair
      (mulWeightCc ω f) (mulWeightCc ω g)
      ((isBiInvariant_mulWeightCc_iff (E := ℂ) hgp.isBiInvariant_weight).mpr hf)
      ((isBiInvariant_mulWeightCc_iff (E := ℂ) hgp.isBiInvariant_weight).mpr hg)
    apply (mulWeightCcEquiv (𝕜 := ℂ) ω).injective
    simpa only [mulWeightCcEquiv_apply, mulWeightCc_weightedConvCc] using hcc
  · rintro ⟨hω, hcomm⟩
    refine (isWeightedGelfandPair_iff_isClassicalGelfandPair K μ hω).mpr ?_
    refine (isClassicalGelfandPair_iff_haarConv_comm K μ).mpr fun f g hf hg => ?_
    have hw := hcomm (divWeightCc ω f) (divWeightCc ω g)
      ((isBiInvariant_divWeightCc_iff (E := ℂ) hω).mpr hf)
      ((isBiInvariant_divWeightCc_iff (E := ℂ) hω).mpr hg)
    have hmw := congrArg (mulWeightCc ω) hw
    have hinv (u : C_c(G, ℂ)) : mulWeightCc ω (divWeightCc ω u) = u :=
      (mulWeightCcEquiv (𝕜 := ℂ) ω).apply_symm_apply u
    rw [mulWeightCc_weightedConvCc, mulWeightCc_weightedConvCc, hinv f, hinv g] at hmw
    exact hmw

/-- Every weighted Gelfand pair `(G, K, ω)` has a unimodular ambient group `G`. -/
theorem IsWeightedGelfandPair.isUnimodularGroup {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) :
    MeasureTheory.IsUnimodularGroup G :=
  hgp.isClassicalGelfandPair.isUnimodularGroup

/-- For a weighted Gelfand pair `(G, K, ω)`, inversion preserves the Haar integral of every
compactly supported continuous `K`-bi-invariant function. -/
theorem IsWeightedGelfandPair.integral_comp_inv_eq_self {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) {f : C_c(G, ℂ)} (hf : TauCeti.IsBiInvariant K f) :
    ∫ x, f x ∂μ = ∫ x, f x⁻¹ ∂μ :=
  hgp.isClassicalGelfandPair.integral_comp_inv_eq_self hf

end WeightedGelfandPairDef

section AutomorphismCriteria

variable {G : Type*} [Group G]

/-- Pointwise version of **Theorem**: if an automorphism `θ` maps every `x` into
`K * {x⁻¹} * K`, then `f^θ = f̌` for every `K`-bi-invariant function `f`. -/
theorem compAut_eq_compInv_of_mem_doubleCoset {E : Type*} (K : Subgroup G) (θ : G ≃* G)
    (hmem : ∀ x : G, θ x ∈ (K : Set G) * {x⁻¹} * (K : Set G)) {f : G → E}
    (hf : TauCeti.IsBiInvariant K f) :
    compAut θ f = compInv f := by
  ext x
  obtain ⟨u, hu, k₂, hk₂, hux⟩ := Set.mem_mul.mp (hmem x)
  obtain ⟨k₁, hk₁, y, hy, hky⟩ := Set.mem_mul.mp hu
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have hθx : θ x = ((⟨k₁, hk₁⟩ : K) : G) * x⁻¹ * ((⟨k₂, hk₂⟩ : K) : G) := by
    simpa [hky] using hux.symm
  rw [compAut_apply, hθx, hf.apply x⁻¹ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩, compInv_apply]

/-- Compactly supported continuous version of `\label{aut}`: `compAutCc θ f = compInvCc f`. -/
theorem compAutCc_eq_compInvCc_of_mem_doubleCoset [TopologicalSpace G] [ContinuousInv G]
    {E : Type*} [TopologicalSpace E] [Zero E] (K : Subgroup G) (θ : G ≃ₜ* G)
    (hmem : ∀ x : G, θ x ∈ (K : Set G) * {x⁻¹} * (K : Set G)) {f : C_c(G, E)}
    (hf : TauCeti.IsBiInvariant K f) :
    compAutCc θ f = compInvCc f := by
  ext x
  exact congrFun (compAut_eq_compInv_of_mem_doubleCoset K θ.toMulEquiv hmem hf) x

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Theorem (`\label{aut}`, integrable version)**: for a continuous involutive automorphism `θ`
with `θ(x) ∈ K x⁻¹ K`, every integrable `K`-bi-invariant function satisfies `f^θ = f̌` and both
`f^θ` and `f̌` are integrable. -/
theorem compAut_eq_compInv_of_biInvariant_integrable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) (θ : G ≃ₜ* G) (hθ : Function.Involutive θ)
    (hmem : ∀ x : G, θ x ∈ (K : Set G) * {x⁻¹} * (K : Set G)) {f : G → ℂ}
    (hf_int : Integrable f μ) (hf_bi : TauCeti.IsBiInvariant K f) :
    compAut θ.toMulEquiv f = compInv f ∧
      Integrable (compAut θ.toMulEquiv f) μ ∧ Integrable (compInv f) μ := by
  have heq := compAut_eq_compInv_of_mem_doubleCoset K θ.toMulEquiv hmem hf_bi
  have hcomp : Integrable (compAut θ.toMulEquiv f) μ := by
    have hmp := measurePreserving_of_involutive μ θ hθ
    exact (hmp.integrable_comp_emb θ.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 hf_int
  exact ⟨heq, hcomp, heq ▸ hcomp⟩

/-- Precomposition by a continuous involutive automorphism `θ` as a linear isometry equivalence on
`GroupL1 μ`. -/
def compAutGroupL1 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (θ : G ≃ₜ* G) (hθ : Function.Involutive θ) : GroupL1 μ ≃ₗᵢ[ℂ] GroupL1 μ :=
  let e : G ≃ᵐ G := θ.toHomeomorph.toMeasurableEquiv
  let hmp : MeasurePreserving e μ μ := measurePreserving_of_involutive μ θ hθ
  have he (x : G) : e x = θ x := rfl
  have hcomp : ∀ u : Lp ℂ 1 μ, Integrable (fun x => u (θ x)) μ := fun u =>
    (hmp.integrable_comp_emb e.measurableEmbedding).2 (L1.integrable_coeFn u)
  let app (f : GroupL1 μ) : GroupL1 μ := ⟨(hcomp f.toLp).toL1 (fun x => f.toLp (θ x))⟩
  have hinv (f : GroupL1 μ) : app (app f) = f := GroupL1.ext <| Lp.ext <| by
    filter_upwards [(hcomp (app f).toLp).coeFn_toL1,
      hmp.quasiMeasurePreserving.ae (hcomp f.toLp).coeFn_toL1] with x h1 h2
    calc ((app (app f)).toLp : G → ℂ) x
        = ((app f).toLp : G → ℂ) (θ x) := h1
      _ = ((app f).toLp : G → ℂ) (e x) := by rw [he]
      _ = (f.toLp : G → ℂ) (θ (e x)) := h2
      _ = (f.toLp : G → ℂ) x := by rw [he, hθ x]
  { toFun := app
    invFun := app
    left_inv := hinv
    right_inv := hinv
    map_add' f g := GroupL1.ext <| Lp.ext <| by
      have ha := hmp.quasiMeasurePreserving.ae (Lp.coeFn_add f.toLp g.toLp)
      filter_upwards [(hcomp (f + g).toLp).coeFn_toL1, (hcomp f.toLp).coeFn_toL1,
        (hcomp g.toLp).coeFn_toL1, ha,
        Lp.coeFn_add ((hcomp f.toLp).toL1 _) ((hcomp g.toLp).toL1 _)]
        with x h1 h2 h3 h4 h5
      calc ((app (f + g)).toLp : G → ℂ) x
          = ((f + g).toLp : G → ℂ) (θ x) := h1
        _ = (f.toLp + g.toLp : Lp ℂ 1 μ) (θ x) := rfl
        _ = (f.toLp : G → ℂ) (θ x) + (g.toLp : G → ℂ) (θ x) := by rw [← he, h4, Pi.add_apply, he]
        _ = ((app f).toLp : G → ℂ) x + ((app g).toLp : G → ℂ) x := by rw [← h2, ← h3]
        _ = ((app f + app g).toLp : G → ℂ) x := by
            change ((app f).toLp : G → ℂ) x + ((app g).toLp : G → ℂ) x =
              ((app f).toLp + (app g).toLp : Lp ℂ 1 μ) x
            rw [← Pi.add_apply, ← h5]
    map_smul' c f := GroupL1.ext <| Lp.ext <| by
      have hs := hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c f.toLp)
      filter_upwards [(hcomp (c • f).toLp).coeFn_toL1, (hcomp f.toLp).coeFn_toL1, hs,
        Lp.coeFn_smul c ((hcomp f.toLp).toL1 _)]
        with x h1 h2 h3 h4
      calc ((app (c • f)).toLp : G → ℂ) x
          = ((c • f).toLp : G → ℂ) (θ x) := h1
        _ = (c • f.toLp : Lp ℂ 1 μ) (θ x) := rfl
        _ = c • (f.toLp : G → ℂ) (θ x) := by rw [← he, h3, Pi.smul_apply, he]
        _ = c • ((app f).toLp : G → ℂ) x := by rw [← h2]
        _ = ((c • app f).toLp : G → ℂ) x := by
            change c • ((app f).toLp : G → ℂ) x = (c • (app f).toLp : Lp ℂ 1 μ) x
            rw [← Pi.smul_apply, ← h4]
    norm_map' f := by
      change ‖(hcomp f.toLp).toL1 (fun x => f.toLp (θ x))‖ = ‖f.toLp‖
      rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
      have hae : (fun x => ‖((hcomp f.toLp).toL1 (fun y => f.toLp (θ y)) : G → ℂ) x‖) =ᵐ[μ]
          fun x => ‖(f.toLp : G → ℂ) (θ x)‖ := by
        filter_upwards [(hcomp f.toLp).coeFn_toL1] with x hx; rw [hx]
      rw [integral_congr_ae hae]
      exact hmp.integral_comp' (fun y => ‖(f.toLp : G → ℂ) y‖) }

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Symmetry of a `K`-bi-invariant `θ`-invariant weight when `θ(x) ∈ K x⁻¹ K`: `ω̌ = ω`. -/
theorem Weight.compInv_eq_self_of_involutive_aut {K : Subgroup G} {ω : Weight G}
    (hω : ω.IsBiInvariant K) (θ : G ≃ₜ* G) (hωθ : ω.compAut θ = ω)
    (hmem : ∀ x : G, θ x ∈ (K : Set G) * {x⁻¹} * (K : Set G)) :
    ω.compInv = ω := by
  have h1 : _root_.Papers.arxiv_2406_03613.compAut θ.toMulEquiv (ω : G → ℝ) =
      _root_.Papers.arxiv_2406_03613.compInv (ω : G → ℝ) :=
    compAut_eq_compInv_of_mem_doubleCoset K θ.toMulEquiv hmem
      ((Weight.isBiInvariant_def K ω).mp hω)
  ext x
  change ω.compInv x = ω x
  have hx1 := congrFun h1 x
  have hxθ := congrFun (congrArg DFunLike.coe hωθ) x
  have hθx : θ.toMulEquiv x = θ x := rfl
  simp only [_root_.Papers.arxiv_2406_03613.compAut_apply,
    _root_.Papers.arxiv_2406_03613.compInv_apply, hθx] at hx1
  simp only [Weight.compAut_apply] at hxθ
  rw [Weight.compInv_apply, ← hx1, hxθ]

omit [LocallyCompactSpace G] in
/-- For any symmetric weight (`ω̌ = ω`), `(f̌ ∗_ω ȟ)̌ = h ∗_ω f` on `C_c(G, ℂ)`. -/
theorem compInvCc_weightedConvCc_compInvCc {μ : Measure G} [μ.IsHaarMeasure]
    {ω : Weight G} (hω_sym : ω.compInv = ω) (f h : C_c(G, ℂ)) :
    compInvCc (weightedConvCc μ ω (compInvCc f) (compInvCc h)) = weightedConvCc μ ω h f := by
  ext x
  rw [compInvCc_apply, weightedConvCc_apply, weightedConvFun_apply, weightedConvCc_apply,
    weightedConvFun_apply]
  have hsym (z : G) : ω z⁻¹ = ω z := by
    simpa [Weight.compInv_apply] using congrFun (congrArg DFunLike.coe hω_sym) z
  rw [hsym x]; congr 1
  rw [← integral_mul_left_eq_self _ x⁻¹]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [compInvCc_apply]
  rw [show (x⁻¹ * z)⁻¹ = z⁻¹ * x by group, show (z⁻¹ * x) * x⁻¹ = z⁻¹ by group, inv_inv z,
    hsym z, ← hsym (x⁻¹ * z), show (x⁻¹ * z)⁻¹ = z⁻¹ * x by group]
  ring

/-- **Theorem**: if `K ≤ G` is compact, `ω` is a `K`-bi-invariant weight, and
there exists a continuous involutive automorphism `θ` of `G` with `ω^θ = ω` and
`θ(x) ∈ K x⁻¹ K` for all `x ∈ G`, then `(G, K, ω)` is a weighted Gelfand pair. -/
theorem isWeightedGelfandPair_of_involutive_aut (K : Subgroup G) [CompactSpace K]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (ω : Weight G)
    (hω : ω.IsBiInvariant K) (θ : G ≃ₜ* G) (hθ : Function.Involutive θ)
    (hωθ : ω.compAut θ = ω) (hmem : ∀ x : G, θ x ∈ (K : Set G) * {x⁻¹} * (K : Set G)) :
    IsWeightedGelfandPair G K μ ω := by
  rw [isWeightedGelfandPair_iff_weightedConvCc_comm]
  refine ⟨hω, fun f h hf hh => ?_⟩
  have hω_sym : ω.compInv = ω := Weight.compInv_eq_self_of_involutive_aut hω θ hωθ hmem
  have hinv : compInvCc f = compAutCc θ f :=
    (compAutCc_eq_compInvCc_of_mem_doubleCoset K θ hmem hf).symm
  have hinv_h : compInvCc h = compAutCc θ h :=
    (compAutCc_eq_compInvCc_of_mem_doubleCoset K θ hmem hh).symm
  have hconv_bi : TauCeti.IsBiInvariant K (weightedConvCc μ ω h f) :=
    isBiInvariant_weightedConvCc μ hω hh hf
  have hinv_conv : compInvCc (weightedConvCc μ ω h f) = compAutCc θ (weightedConvCc μ ω h f) :=
    (compAutCc_eq_compInvCc_of_mem_doubleCoset K θ hmem hconv_bi).symm
  have h1 : compInvCc (weightedConvCc μ ω h f) =
      weightedConvCc μ ω (compInvCc f) (compInvCc h) := by
    rw [← compInvCc_weightedConvCc_compInvCc hω_sym f h]
    ext x; simp
  have h2 : compAutCc θ (weightedConvCc μ ω f h) =
      compAutCc θ (weightedConvCc μ ω h f) := by
    calc compAutCc θ (weightedConvCc μ ω f h)
        = weightedConvCc μ ω (compAutCc θ f) (compAutCc θ h) :=
          (weightedConvCc_compAut θ hθ hωθ f h).symm
      _ = weightedConvCc μ ω (compInvCc f) (compInvCc h) := by rw [← hinv, ← hinv_h]
      _ = compInvCc (weightedConvCc μ ω h f) := h1.symm
      _ = compAutCc θ (weightedConvCc μ ω h f) := hinv_conv
  ext x
  simpa [compAutCc_apply, hθ x] using congrArg (fun φ : C_c(G, ℂ) => φ (θ x)) h2

/-- **Theorem (`\label{aut}`, `L¹` version on `BiInvariantL1`)**: if `θ` is a continuous involutive
automorphism of `G` with `θ(x) ∈ K x⁻¹ K`, then on `BiInvariantL1 μ K`, `compAutGroupL1`
coincides with group inversion `Lp.modularInversion μ 1 ℂ`. -/
theorem compAutGroupL1_eq_compInvGroupL1 {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (K : Subgroup G) [CompactSpace K] (θ : G ≃ₜ* G) (hθ : Function.Involutive θ)
    (hmem : ∀ x : G, θ x ∈ (K : Set G) * {x⁻¹} * (K : Set G)) (f : BiInvariantL1 μ K) :
    compAutGroupL1 μ θ hθ f.toGroupL1 = ⟨Lp.modularInversion μ 1 ℂ f.toGroupL1.toLp⟩ := by
  have hgp_cl : IsClassicalGelfandPair G K μ := by
    rw [← isWeightedGelfandPair_one_iff]
    exact isWeightedGelfandPair_of_involutive_aut K μ (1 : Weight G) (Weight.isBiInvariant_one K)
      θ hθ (by ext x; simp) hmem
  have huni : MeasureTheory.IsUnimodularGroup G := hgp_cl.isUnimodularGroup
  obtain ⟨g, hg_int, hg_bi, hg_ae⟩ := exists_integrable_isBiInvariant_ae_eq K f
  apply GroupL1.ext; refine Lp.ext ?_
  let e : G ≃ᵐ G := θ.toHomeomorph.toMeasurableEquiv
  have he (x : G) : e x = θ x := rfl
  have hmp : MeasurePreserving e μ μ := measurePreserving_of_involutive μ θ hθ
  have h1 : (compAutGroupL1 μ θ hθ f.toGroupL1).toLp =ᵐ[μ] fun x => f.toGroupL1.toLp (θ x) :=
    ((hmp.integrable_comp_emb e.measurableEmbedding).2 (L1.integrable_coeFn _)).coeFn_toL1
  have h2 : (fun x => f.toGroupL1.toLp (θ x)) =ᵐ[μ] fun x => g (θ x) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hg_ae] with x hx
    change g (e x) = (f.toGroupL1.toLp : G → ℂ) (e x) at hx
    rw [he] at hx; exact hx.symm
  have h3 := Lp.coeFn_modularInversion (μ := μ) (𝕜 := ℂ) f.toGroupL1.toLp
  have h4 := (quasiMeasurePreserving_inv_of_regular μ).ae hg_ae
  have h5 := compAut_eq_compInv_of_mem_doubleCoset K θ.toMulEquiv hmem hg_bi
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  have hmod : Measure.modularCharacter x = 1 := huni x
  have hcomp : g (θ x) = g x⁻¹ := congrFun h5 x
  change ((compAutGroupL1 μ θ hθ f.toGroupL1).toLp : G → ℂ) x =
    ((Lp.modularInversion μ 1 ℂ f.toGroupL1.toLp : G → ℂ) x)
  rw [hx1, hx2, hcomp, hx4, hx3, hmod, NNReal.coe_one, Real.one_rpow, one_smul]

end AutomorphismCriteria

section WeightedInversionSymmetry

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Theorem**: if `(G, K, ω)` is a weighted Gelfand pair
with `ω 1 = 1`, then `∫ x, 𝓜_{ωω̌} f x ∂μ = ∫ x, 𝓜_{ωω̌} f x⁻¹ ∂μ` for every
`f ∈ C_c(K \ G / K)`. -/
theorem integral_mulSymmWeight_eq_integral_inv (K : Subgroup G) [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hω1 : ω 1 = 1) (hgp : IsWeightedGelfandPair G K μ ω)
    {f : C_c(G, ℂ)} (hf : TauCeti.IsBiInvariant K f) :
    ∫ x, mulSymmWeight ω f x ∂μ = ∫ x, mulSymmWeight ω f x⁻¹ ∂μ := by
  have hK := isCompact_subgroup_set K
  let S : Set G := tsupport f ∪ (tsupport f)⁻¹
  have hS : IsCompact S := f.hasCompactSupport.union f.hasCompactSupport.inv
  obtain ⟨g₀, hg₀_one, -, hg₀_supp, -⟩ := exists_continuous_one_zero_of_isCompact
    ((hK.mul hS).mul hK) isClosed_empty (Set.disjoint_empty _)
  let g₁ : C_c(G, ℂ) :=
    { toFun x := (g₀ x : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp g₀.continuous
      hasCompactSupport' := hg₀_supp.comp_left Complex.ofReal_zero }
  let g : C_c(G, ℂ) := biInvariantAverageCc K g₁
  have hg_bi : TauCeti.IsBiInvariant K g := isBiInvariant_biInvariantAverageCc K g₁
  have hg_one : ∀ x ∈ S, g x = 1 := by
    intro x hx; rw [biInvariantAverageCc_apply]
    have hval (k₁ k₂ : K) : g₁ ((k₁ : G) * x * (k₂ : G)) = 1 := by
      have hmem : (k₁ : G) * x * (k₂ : G) ∈ (K : Set G) * S * (K : Set G) :=
        Set.mem_mul.mpr ⟨(k₁ : G) * x, Set.mem_mul.mpr ⟨(k₁ : G), k₁.2, x, hx, rfl⟩,
          (k₂ : G), k₂.2, rfl⟩
      simp [g₁, hg₀_one hmem]
    simp_rw [hval]; simp
  have hL : weightedConvCc μ ω f g 1 = ∫ x, mulSymmWeight ω f x ∂μ := by
    rw [weightedConvCc_apply, weightedConvFun_apply, hω1, inv_one, Complex.ofReal_one, one_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [mulSymmWeight_apply, Complex.real_smul]
    by_cases hy : f y = 0
    · simp [hy]
    · have hyS : y⁻¹ ∈ S := Or.inr (Set.mem_inv.mpr (by simpa using subset_tsupport _ hy))
      simp [hg_one y⁻¹ hyS]; ring
  have hR : weightedConvCc μ ω g f 1 = ∫ x, mulSymmWeight ω f x⁻¹ ∂μ := by
    rw [weightedConvCc_apply, weightedConvFun_apply, hω1, inv_one, Complex.ofReal_one, one_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [mulSymmWeight_apply, Complex.real_smul]
    by_cases hy : f y⁻¹ = 0
    · simp [hy]
    · have hyS : y ∈ S := Or.inr (Set.mem_inv.mpr (subset_tsupport _ hy))
      simp [hg_one y hyS]; ring
  have hcomm := (isWeightedGelfandPair_iff_weightedConvCc_comm K μ ω).mp hgp |>.2 f g hf hg_bi
  rw [← hL, ← hR, hcomm]

/-- **Remark (`\label{implies unimodularity}` at `ω ≡ 1`)**: when `ω = 1`, the inversion
identity reduces to `∫ f(x) dx = ∫ f(x⁻¹) dx` on `C_c(K \ G / K)`, recovering unimodularity
of classical Gelfand pairs. -/
theorem integral_eq_integral_inv_of_isWeightedGelfandPair_one (K : Subgroup G) [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (hgp : IsWeightedGelfandPair G K μ (1 : Weight G))
    {f : C_c(G, ℂ)} (hf : TauCeti.IsBiInvariant K f) :
    ∫ x, f x ∂μ = ∫ x, f x⁻¹ ∂μ := by
  simpa [mulSymmWeight_apply] using
    integral_mulSymmWeight_eq_integral_inv K (μ := μ) (ω := (1 : Weight G)) rfl hgp hf

end WeightedInversionSymmetry

end Papers.arxiv_2406_03613


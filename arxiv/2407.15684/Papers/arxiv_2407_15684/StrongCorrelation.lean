module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, Shay Sadovsky,
   "A refinement of the \v{S}id\'ak-Khatri inequality and a strong Gaussian correlation
   conjecture", arXiv:2407.15684, https://arxiv.org/abs/2407.15684. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, and Shay Sadovsky,
"A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation conjecture",
arXiv:2407.15684 (v1), https://arxiv.org/abs/2407.15684. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2407_15684/README.md.
-/

public import PaperLib.Probability.GaussianCorrelation.Tehranchi
public import Papers.arxiv_2407_15684.Defs

import PaperLib.MeasureTheory.Integral.KarlinRinott
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Strong Gaussian Correlation for Unconditional Sets and Asymptotic Tensorization

Formalization of Section 3.2 (*Stronger Gaussian correlation inequality*) and the corresponding
introduction statements of Assouline, Chor, and Sadovsky, *A refinement of the Šidák-Khatri
inequality and a strong Gaussian correlation conjecture* (`arXiv:2407.15684v1`):

1. **Karlin–Rinott four-function inequality on Euclidean product spaces**: specialization of the
   continuous four-function inequality to product pushforward measures
   `(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm` on `EuclideanSpace ℝ (Fin d)` in
   both extended-nonnegative Lebesgue (`lintegral`) and nonnegative Bochner (`integral`) forms.
2. **Strong correlation inequality for unconditional convex sets**: proof that
   `ν K * ν T ≤ ν (K + T) * ν (K ∩ T)` holds for arbitrary σ-finite product measures `ν` on
   `EuclideanSpace ℝ (Fin d)` and measurable unconditional convex sets `K, T` (without requiring
   measurability of `K + T`), via coordinatewise absolute-value pushforward to the nonnegative
   orthant and an unconditional measurable hull of `K + T`; together with the measurability-free
   standard Gaussian theorem for all unconditional convex sets `K, T ⊆ EuclideanSpace ℝ (Fin d)`
   via convex-closure regularity.
3. **Planar cross-rectangle counterexample for convex hulls**: construction of the compact,
   unconditional, convex planar rectangles `K = [-1 / N, 1 / N] × [-N, N]` and
   `T = [-N, N] × [-1 / N, 1 / N]` on `EuclideanSpace ℝ (Fin 2)`, proof via `45°` orthogonal
   invariance of `stdGaussian` that `γ₂(conv(K ∪ T)) * γ₂(K ∩ T) < γ₂(K) * γ₂(T)` for all
   `N ≥ 3` (so `K + T` cannot be strengthened to `convexHull ℝ (K ∪ T)` even for unconditional
   convex bodies), together with the contrasting Minkowski-sum witness at `N = 3`.
4. **Asymptotic-to-exact tensorization for Tehranchi's conjecture**: proof that if there exists a
   positive sequence `c_N > 0` with `c_N ^ (1 / N) → 1` as `N → ∞` such that every pair of
   origin-symmetric convex sets in `ℝ^N` satisfies
   `c_N * (γ_N(K) * γ_N(T)) ≤ γ_N(K + T) * γ_N(K ∩ T)`, then
   `TehranchiGaussianCorrelationConjecture` holds with constant `1` in all dimensions.

## Main declarations

- `karlin_rinott_lintegral_euclideanSpace`,
  `karlin_rinott_integral_euclideanSpace`
- `measure_euclideanSpace_pi_mul_le_add_mul_inter_of_isUnconditional`,
  `stdGaussian_mul_le_add_mul_inter_of_isUnconditional`
- `uncondCrossRectK`, `uncondCrossRectK_def`,
  `mem_uncondCrossRectK`, `uncondCrossRectT`,
  `uncondCrossRectT_def`, `mem_uncondCrossRectT`,
  `convex_uncondCrossRectK`, `convex_uncondCrossRectT`,
  `isUnconditional_uncondCrossRectK`,
  `isUnconditional_uncondCrossRectT`,
  `isCompact_uncondCrossRectK`, `isCompact_uncondCrossRectT`,
  `interior_uncondCrossRectK_nonempty`,
  `interior_uncondCrossRectT_nonempty`,
  `stdGaussian_convexHull_union_mul_inter_lt_of_three_le`,
  `uncondCrossRect_union_le_and_oneDim_lt_of_three_le`,
  `stdGaussian_uncond_fin_two_witness`
- `tehranchiGaussianCorrelationConjecture_of_asymptotic`,
  `tehranchiGaussianCorrelationConjecture_of_asymptotic_forall`

## Source correspondence

- Source file: `Arxiv-Note.tex` (`arXiv:2407.15684v1`)
  - Theorem 12 (`\label{thm:KR}`, lines 460–466):
    `karlin_rinott_lintegral_euclideanSpace`,
    `karlin_rinott_integral_euclideanSpace`
  - Remark 13 (lines 481–483):
    `measure_euclideanSpace_pi_mul_le_add_mul_inter_of_isUnconditional`
  - Theorem 5 (`\label{thm:uncond-strong-GCI}`, lines 298–300 and 469–478):
    `stdGaussian_mul_le_add_mul_inter_of_isUnconditional`,
    `stdGaussian_uncond_fin_two_witness`
  - Example 14 (`\label{ex:not-for-conv}`, lines 486–503):
    `uncondCrossRectK`, `uncondCrossRectT`,
    `stdGaussian_convexHull_union_mul_inter_lt_of_three_le`,
    `uncondCrossRect_union_le_and_oneDim_lt_of_three_le`
  - Theorem 6 (`\label{thm:asymptotic-GCI}`, lines 302–306 and 520–527):
    `tehranchiGaussianCorrelationConjecture_of_asymptotic`,
    `tehranchiGaussianCorrelationConjecture_of_asymptotic_forall`

## Formalization Notes

- In Example 14 (`\label{ex:not-for-conv}`, line 498 of `arXiv:2407.15684v1`), the penultimate
  displayed inequality writes
  `\gamma_2(K) \gamma_2(T) \le \gamma_2(K \cup T) \gamma_2(\conv(K \cup T))` with `\cup` in place
  of `\cap`; the preceding derivation on line 493 and equation (4) make clear that
  `\gamma_2(K \cap T) \gamma_2(\conv(K \cup T))` is intended. The literal `\cup` inequality
  holds trivially by set monotonicity (`K ⊆ K ∪ T` and `T ⊆ conv(K ∪ T)`), whereas the intended
  `\cap` inequality fails strictly for all `N ≥ 3`; both facts are formalized in
  `stdGaussian_convexHull_union_mul_inter_lt_of_three_le` and
  `uncondCrossRect_union_le_and_oneDim_lt_of_three_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2407_15684

/-! ### 1. Karlin–Rinott Theorem on `EuclideanSpace ℝ (Fin d)` -/

/-- **Karlin–Rinott four-function inequality in `ℝ≥0∞` on `EuclideanSpace ℝ (Fin d)`**: for any
product pushforward measure `(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm` of σ-finite
marginal measures `μ : Fin d → Measure ℝ` and measurable functions
`f₁, f₂, f₃, f₄ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞` satisfying
`f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)` under the coordinatewise lattice order, the product of
Lebesgue integrals of `f₁` and `f₂` is at most that of `f₃` and `f₄`. -/
theorem karlin_rinott_lintegral_euclideanSpace {d : ℕ}
    (μ : Fin d → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h : ∀ x y : EuclideanSpace ℝ (Fin d), f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) :
    (∫⁻ x, f₁ x ∂(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm) *
      (∫⁻ x, f₂ x ∂(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm) ≤
    (∫⁻ x, f₃ x ∂(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm) *
      (∫⁻ x, f₄ x ∂(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm) :=
  (hasFourFunctions_iff.mpr h).lintegral_map_euclideanSpace_pi_mul_le μ hf₁ hf₂ hf₃ hf₄

/-- **Karlin–Rinott four-function inequality for nonnegative Bochner integrals on
`EuclideanSpace ℝ (Fin d)`**: for any product pushforward measure
`(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm` of σ-finite marginal measures
`μ : Fin d → Measure ℝ` and nonnegative measurable functions
`f₁, f₂, f₃, f₄ : EuclideanSpace ℝ (Fin d) → ℝ` with `f₃` and `f₄` integrable and
`f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)` everywhere, `(∫ f₁) * (∫ f₂) ≤ (∫ f₃) * (∫ f₄)`. -/
theorem karlin_rinott_integral_euclideanSpace {d : ℕ}
    (μ : Fin d → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₃_nn : ∀ x, 0 ≤ f₃ x) (hf₄_nn : ∀ x, 0 ≤ f₄ x)
    (hf₃_int : Integrable f₃ ((Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm))
    (hf₄_int : Integrable f₄ ((Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm))
    (h : ∀ x y : EuclideanSpace ℝ (Fin d), f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) :
    (∫ x, f₁ x ∂(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm) *
      (∫ x, f₂ x ∂(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm) ≤
    (∫ x, f₃ x ∂(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm) *
      (∫ x, f₄ x ∂(Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm) :=
  (hasFourFunctions_iff.mpr h).integral_map_euclideanSpace_pi_mul_le μ hf₁ hf₂ hf₃ hf₄
    hf₁_nn hf₂_nn hf₃_nn hf₄_nn hf₃_int hf₄_int

/-! ### 2. Unconditional Strong Correlation for Product and Gaussian Measures -/

private lemma sigmaFinite_map_abs (m : Measure ℝ) [SigmaFinite m] :
    SigmaFinite (m.map abs) := by
  let S : ℕ → Set ℝ := fun n ↦ spanningSets m n ∩ Neg.neg ⁻¹' spanningSets m n
  refine ⟨⟨⟨S, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hS_meas : MeasurableSet (S n) :=
      (measurableSet_spanningSets m n).inter
        ((measurableSet_spanningSets m n).preimage measurable_neg)
    rw [Measure.map_apply continuous_abs.measurable hS_meas]
    have hsub : abs ⁻¹' S n ⊆ spanningSets m n := by
      rintro x ⟨hpos, hneg⟩
      rcases le_total 0 x with hx | hx
      · rwa [abs_of_nonneg hx] at hpos
      · change -|x| ∈ spanningSets m n at hneg
        rw [abs_of_nonpos hx, neg_neg] at hneg
        exact hneg
    exact (measure_mono hsub).trans_lt (measure_spanningSets_lt_top m n)
  · ext y
    simp only [mem_iUnion, mem_univ, iff_true, S, mem_inter_iff, mem_preimage]
    refine ⟨max (spanningSetsIndex m y) (spanningSetsIndex m (-y)),
      mem_spanningSets_of_index_le m y (le_max_left _ _),
      mem_spanningSets_of_index_le m (-y) (le_max_right _ _)⟩

/-- **Strong correlation inequality for unconditional convex sets under product measures**: for any
σ-finite product measure `ν = (Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm` on
`EuclideanSpace ℝ (Fin d)` and measurable unconditional convex sets `K, T` (without assuming
`K + T` is measurable), `ν K * ν T ≤ ν (K + T) * ν (K ∩ T)`. -/
theorem measure_euclideanSpace_pi_mul_le_add_mul_inter_of_isUnconditional {d : ℕ}
    (μ : Fin d → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {K T : Set (EuclideanSpace ℝ (Fin d))}
    (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_unc : IsUnconditional K)
    (hT_meas : MeasurableSet T) (hT_conv : Convex ℝ T) (hT_unc : IsUnconditional T) :
    (Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm K *
      (Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm T ≤
    (Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm (K + T) *
      (Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm (K ∩ T) := by
  classical
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    (Measure.pi μ).map (EuclideanSpace.equiv (Fin d) ℝ).symm
  let absMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ |x i|
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 ≤ x}
  have habs_cont : Continuous absMap :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_abs.comp (PiLp.continuous_apply 2 _ i))
  have hQ_meas : MeasurableSet Q := by
    have hQ_eq : Q = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x i} := by
      ext x
      simp only [Q, mem_ofPred_eq, mem_iInter]
      rfl
    rw [hQ_eq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).measurableSet
  have : ∀ i : Fin d, SigmaFinite ((μ i).map abs) := fun i ↦ sigmaFinite_map_abs (μ i)
  have hmap_abs : ν.map absMap =
      (Measure.pi fun i ↦ (μ i).map abs).map (EuclideanSpace.equiv (Fin d) ℝ).symm := by
    have htoLp : Measurable (EuclideanSpace.equiv (Fin d) ℝ).symm :=
      WithLp.measurable_toLp 2 (Fin d → ℝ)
    have hpi_abs : Measurable (fun (x : Fin d → ℝ) i ↦ |x i|) :=
      measurable_pi_iff.mpr fun i ↦ continuous_abs.measurable.comp (measurable_pi_apply i)
    dsimp only [ν]
    rw [Measure.map_map habs_cont.measurable htoLp]
    have hcomp : absMap ∘ ⇑(EuclideanSpace.equiv (Fin d) ℝ).symm =
        ⇑(EuclideanSpace.equiv (Fin d) ℝ).symm ∘ (fun (x : Fin d → ℝ) i ↦ |x i|) := rfl
    rw [hcomp, ← Measure.map_map htoLp hpi_abs,
      Measure.pi_map_pi (fun _ ↦ continuous_abs.measurable.aemeasurable)]
  have hpull : ∀ {S : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → IsUnconditional S → (ν.map absMap) (S ∩ Q) = ν S := by
    intro S hS_meas hS_unc
    rw [Measure.map_apply habs_cont.measurable (hS_meas.inter hQ_meas)]
    have hpre : absMap ⁻¹' (S ∩ Q) = S := by
      ext x
      simp only [mem_preimage, mem_inter_iff, absMap, Q, mem_ofPred_eq]
      have hnn : (0 : EuclideanSpace ℝ (Fin d)) ≤ WithLp.toLp 2 (fun i ↦ |x i|) :=
        fun i ↦ abs_nonneg (x i)
      exact ⟨fun hx ↦ hS_unc.abs_mem_iff.mp hx.1, fun hx ↦ ⟨hS_unc.abs_mem_iff.mpr hx, hnn⟩⟩
    rw [hpre]
  let signFlip : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun ε x ↦ WithLp.toLp 2 fun i ↦ if ε i then -x i else x i
  have hflip_cont : ∀ ε : Fin d → Bool, Continuous (signFlip ε) := fun ε ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      by_cases hε : ε i
      · simp only [hε, ↓reduceIte]
        exact continuous_neg.comp (PiLp.continuous_apply 2 _ i)
      · simp only [hε, Bool.false_eq_true, ↓reduceIte]
        exact PiLp.continuous_apply 2 _ i)
  let W : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ ε : Fin d → Bool, signFlip ε ⁻¹' toMeasurable ν (K + T)
  have hW_meas : MeasurableSet W :=
    MeasurableSet.iInter fun ε ↦
      (measurableSet_toMeasurable ν (K + T)).preimage (hflip_cont ε).measurable
  have hKT_unc : IsUnconditional (K + T) := hK_unc.add hT_unc
  have hKT_sub_W : K + T ⊆ W := by
    intro x hx
    refine mem_iInter.mpr fun ε ↦ subset_toMeasurable ν (K + T) ?_
    refine (isUnconditional_iff.mp hKT_unc) hx (signFlip ε x) fun i ↦ ?_
    change |if ε i then -x i else x i| = |x i|
    by_cases hε : ε i <;> simp [hε]
  have hW_sub_tm : W ⊆ toMeasurable ν (K + T) := by
    intro x hx
    have h0 := mem_iInter.mp hx (fun _ ↦ false)
    have hid : signFlip (fun _ ↦ false) x = x := by
      ext i
      rfl
    rwa [mem_preimage, hid] at h0
  have hνW : ν W = ν (K + T) :=
    le_antisymm ((measure_mono hW_sub_tm).trans_eq (measure_toMeasurable (K + T)))
      (measure_mono hKT_sub_W)
  have hW_unc : IsUnconditional W := by
    rw [isUnconditional_iff]
    intro x hx y hy
    refine mem_iInter.mpr fun ε ↦ ?_
    let ε' : Fin d → Bool := fun i ↦ if signFlip ε y i = x i then false else true
    have heq : signFlip ε y = signFlip ε' x := by
      ext i
      change (if ε i then -y i else y i) = if ε' i then -x i else x i
      by_cases h : signFlip ε y i = x i
      · have hε' : ε' i = false := by simp [ε', h]
        rw [hε']
        exact h
      · have hε' : ε' i = true := by simp [ε', h]
        rw [hε']
        have habs : |signFlip ε y i| = |x i| := by
          change |if ε i then -y i else y i| = |x i|
          by_cases hε : ε i <;> simp [hε, hy i]
        rcases abs_eq_abs.mp habs with hpos | hneg
        · exact False.elim (h hpos)
        · exact hneg
    rw [mem_preimage, heq]
    exact mem_iInter.mp hx ε'
  have hfour : ∀ ⦃x⦄, x ∈ K ∩ Q → ∀ ⦃y⦄, y ∈ T ∩ Q →
      x ⊔ y ∈ W ∩ Q ∧ x ⊓ y ∈ (K ∩ T) ∩ Q := by
    rintro x ⟨hxK, hxQ⟩ y ⟨hyT, hyQ⟩
    have hsup_nn : (0 : EuclideanSpace ℝ (Fin d)) ≤ x ⊔ y := hxQ.trans le_sup_left
    have hinf_nn : (0 : EuclideanSpace ℝ (Fin d)) ≤ x ⊓ y := le_inf hxQ hyQ
    have hsup_le : x ⊔ y ≤ x + y := fun i ↦
      max_le (le_add_of_nonneg_right (hyQ i)) (le_add_of_nonneg_left (hxQ i))
    have hsup_KT : x ⊔ y ∈ K + T :=
      hKT_unc.mem_of_nonneg_le (hK_conv.add hT_conv) hsup_nn hsup_le ⟨x, hxK, y, hyT, rfl⟩
    refine ⟨⟨hKT_sub_W hsup_KT, hsup_nn⟩,
      ⟨⟨hK_unc.mem_of_nonneg_le hK_conv hinf_nn inf_le_left hxK,
        hT_unc.mem_of_nonneg_le hT_conv hinf_nn inf_le_right hyT⟩, hinf_nn⟩⟩
  have hkr := measure_map_euclideanSpace_pi_mul_le_of_sup_inf_mem (fun i ↦ (μ i).map abs)
    (hK_meas.inter hQ_meas) (hT_meas.inter hQ_meas)
    (hW_meas.inter hQ_meas) ((hK_meas.inter hT_meas).inter hQ_meas) hfour
  rw [← hmap_abs, hpull hK_meas hK_unc, hpull hT_meas hT_unc, hpull hW_meas hW_unc,
    hpull (hK_meas.inter hT_meas) (hK_unc.inter hT_unc), hνW] at hkr
  exact hkr

/-! ### 3. Planar Cross-Rectangle Counterexample for Convex Hulls of Unions -/

/-- **Strong Gaussian correlation inequality for unconditional convex sets**: for any two
unconditional convex sets `K, T ⊆ EuclideanSpace ℝ (Fin d)` (with no measurability assumptions),
`γ_d(K) * γ_d(T) ≤ γ_d(K + T) * γ_d(K ∩ T)`. -/
theorem stdGaussian_mul_le_add_mul_inter_of_isUnconditional {d : ℕ}
    {K T : Set (EuclideanSpace ℝ (Fin d))}
    (hK_conv : Convex ℝ K) (hK_unc : IsUnconditional K)
    (hT_conv : Convex ℝ T) (hT_unc : IsUnconditional T) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) K *
      stdGaussian (EuclideanSpace ℝ (Fin d)) T ≤
    stdGaussian (EuclideanSpace ℝ (Fin d)) (K + T) *
      stdGaussian (EuclideanSpace ℝ (Fin d)) (K ∩ T) := by
  rw [← stdGaussian_closure_eq_of_convex hK_conv,
    ← stdGaussian_closure_eq_of_convex hT_conv,
    ← stdGaussian_closure_add_closure_eq_of_convex hK_conv hT_conv,
    ← stdGaussian_closure_inter_closure_eq_of_convex hK_conv hT_conv,
    ← map_pi_eq_stdGaussian]
  exact measure_euclideanSpace_pi_mul_le_add_mul_inter_of_isUnconditional
    (fun _ : Fin d ↦ gaussianReal 0 1)
    isClosed_closure.measurableSet hK_conv.closure hK_unc.closure
    isClosed_closure.measurableSet hT_conv.closure hT_unc.closure

/-- Vertical planar cross-rectangle `[-1 / N, 1 / N] × [-N, N]` in `EuclideanSpace ℝ (Fin 2)`. -/
def uncondCrossRectK (N : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ 1 / N ∧ |x 1| ≤ N}

/-- Definitional unfolding of `uncondCrossRectK`. -/
theorem uncondCrossRectK_def (N : ℝ) :
    uncondCrossRectK N = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 / N ∧ |x 1| ≤ N} := by
  rfl

@[simp, grind =]
theorem mem_uncondCrossRectK {N : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ uncondCrossRectK N ↔ |x 0| ≤ 1 / N ∧ |x 1| ≤ N := by
  rfl

/-- Horizontal planar cross-rectangle `[-N, N] × [-1 / N, 1 / N]` in `EuclideanSpace ℝ (Fin 2)`. -/
def uncondCrossRectT (N : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ N ∧ |x 1| ≤ 1 / N}

/-- Definitional unfolding of `uncondCrossRectT`. -/
theorem uncondCrossRectT_def (N : ℝ) :
    uncondCrossRectT N = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ N ∧ |x 1| ≤ 1 / N} := by
  rfl

@[simp, grind =]
theorem mem_uncondCrossRectT {N : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ uncondCrossRectT N ↔ |x 0| ≤ N ∧ |x 1| ≤ 1 / N := by
  rfl

private lemma convex_abs_box_fin_two (a b : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} := by
  have h1 : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-a) a} :=
    (convex_Icc (-a) a).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  have h2 : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Set.Icc (-b) b} :=
    (convex_Icc (-b) b).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have heq : {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-a) a} ∩
        {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Set.Icc (-b) b} := by
    ext x
    simp [abs_le]
  rw [heq]
  exact h1.inter h2

private lemma isCompact_abs_box_fin_two (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} :=
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  let R : ℝ := Real.sqrt (max a 0 ^ 2 + max b 0 ^ 2)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset hclosed ?_
  rintro x ⟨hx0, hx1⟩
  simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · exact pow_le_pow_left₀ (abs_nonneg _) (hx0.trans (le_max_left a 0)) 2
  · exact pow_le_pow_left₀ (abs_nonneg _) (hx1.trans (le_max_left b 0)) 2

/-- `uncondCrossRectK N` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_uncondCrossRectK (N : ℝ) : Convex ℝ (uncondCrossRectK N) :=
  convex_abs_box_fin_two (1 / N) N

/-- `uncondCrossRectT N` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_uncondCrossRectT (N : ℝ) : Convex ℝ (uncondCrossRectT N) :=
  convex_abs_box_fin_two N (1 / N)

/-- `uncondCrossRectK N` is unconditional in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnconditional_uncondCrossRectK (N : ℝ) : IsUnconditional (uncondCrossRectK N) := by
  rw [isUnconditional_iff]
  rintro x ⟨hx0, hx1⟩ y hy
  exact ⟨(hy 0).le.trans hx0, (hy 1).le.trans hx1⟩

/-- `uncondCrossRectT N` is unconditional in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnconditional_uncondCrossRectT (N : ℝ) : IsUnconditional (uncondCrossRectT N) := by
  rw [isUnconditional_iff]
  rintro x ⟨hx0, hx1⟩ y hy
  exact ⟨(hy 0).le.trans hx0, (hy 1).le.trans hx1⟩

/-- `uncondCrossRectK N` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_uncondCrossRectK (N : ℝ) : IsCompact (uncondCrossRectK N) :=
  isCompact_abs_box_fin_two (1 / N) N

/-- `uncondCrossRectT N` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_uncondCrossRectT (N : ℝ) : IsCompact (uncondCrossRectT N) :=
  isCompact_abs_box_fin_two N (1 / N)

/-- For `0 < N`, `uncondCrossRectK N` has nonempty interior (containing `0`). -/
theorem interior_uncondCrossRectK_nonempty {N : ℝ} (hN : 0 < N) :
    (interior (uncondCrossRectK N)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨{x | |x 0| < 1 / N ∧ |x 1| < N},
    fun x hx ↦ ⟨hx.1.le, hx.2.le⟩, ?_, ?_⟩⟩
  · exact (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  · simp [one_div, inv_pos.mpr hN, hN]

/-- For `0 < N`, `uncondCrossRectT N` has nonempty interior (containing `0`). -/
theorem interior_uncondCrossRectT_nonempty {N : ℝ} (hN : 0 < N) :
    (interior (uncondCrossRectT N)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨{x | |x 0| < N ∧ |x 1| < 1 / N},
    fun x hx ↦ ⟨hx.1.le, hx.2.le⟩, ?_, ?_⟩⟩
  · exact (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  · simp [one_div, inv_pos.mpr hN, hN]

private lemma stdGaussian_abs_box_fin_two (a b : ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin 2))
        {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} =
      gaussianReal 0 1 (Set.Icc (-a) a) * gaussianReal 0 1 (Set.Icc (-b) b) := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} :=
    (isCompact_abs_box_fin_two a b).isClosed.measurableSet
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (WithLp.measurable_toLp 2 _) hmeas]
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ a ∧ |x 1| ≤ b} =
      Set.univ.pi ![Set.Icc (-a) a, Set.Icc (-b) b] := by
    ext u
    simp only [mem_preimage, mem_ofPred_eq, abs_le, Set.mem_pi, mem_univ, true_implies,
      Fin.forall_fin_two]
    rfl
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
  rfl

private def rot45Fun (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (x 0 + x 1) / √2 else (x 0 - x 1) / √2

private lemma rot45Fun_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    rot45Fun (rot45Fun x) = x := by
  have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  have hy0 : (rot45Fun x) 0 = (x 0 + x 1) / √2 := rfl
  have hy1 : (rot45Fun x) 1 = (x 0 - x 1) / √2 := rfl
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · change ((rot45Fun x) 0 + (rot45Fun x) 1) / √2 = x 0
    rw [hy0, hy1]
    calc
      ((x 0 + x 1) / √2 + (x 0 - x 1) / √2) / √2 = 2 * x 0 / (√2 * √2) := by ring
      _ = x 0 := by rw [hsq]; ring
  · rw [Fin.eq_zero j]
    change ((rot45Fun x) 0 - (rot45Fun x) 1) / √2 = x 1
    rw [hy0, hy1]
    calc
      ((x 0 + x 1) / √2 - (x 0 - x 1) / √2) / √2 = 2 * x 1 / (√2 * √2) := by ring
      _ = x 1 := by rw [hsq]; ring

private def rot45Equiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := rot45Fun
  map_add' x y := by
    ext i
    change (if i = 0 then (x 0 + y 0 + (x 1 + y 1)) / √2 else (x 0 + y 0 - (x 1 + y 1)) / √2) =
      (if i = 0 then (x 0 + x 1) / √2 else (x 0 - x 1) / √2) +
        (if i = 0 then (y 0 + y 1) / √2 else (y 0 - y 1) / √2)
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    change (if i = 0 then (c * x 0 + c * x 1) / √2 else (c * x 0 - c * x 1) / √2) =
      c * (if i = 0 then (x 0 + x 1) / √2 else (x 0 - x 1) / √2)
    split_ifs <;> ring
  invFun := rot45Fun
  left_inv := rot45Fun_involutive
  right_inv := rot45Fun_involutive
  norm_map' x := by
    have hsq : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    change ((x 0 + x 1) / √2) ^ 2 + ((x 0 - x 1) / √2) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    rw [div_pow, div_pow, hsq]
    ring

private lemma stdGaussian_diag_square_fin_two {M : ℝ} :
    stdGaussian (EuclideanSpace ℝ (Fin 2))
        {x : EuclideanSpace ℝ (Fin 2) | |x 0 + x 1| ≤ M ∧ |x 0 - x 1| ≤ M} =
      gaussianReal 0 1 (Set.Icc (-M / √2) (M / √2)) ^ 2 := by
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hpre : rot45Equiv ⁻¹'
      {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ M / √2 ∧ |y 1| ≤ M / √2} =
      {x : EuclideanSpace ℝ (Fin 2) | |x 0 + x 1| ≤ M ∧ |x 0 - x 1| ≤ M} := by
    ext x
    change |(x 0 + x 1) / √2| ≤ M / √2 ∧ |(x 0 - x 1) / √2| ≤ M / √2 ↔
      |x 0 + x 1| ≤ M ∧ |x 0 - x 1| ≤ M
    rw [abs_div, abs_div, abs_of_pos hsqrt,
      div_le_div_iff_of_pos_right hsqrt, div_le_div_iff_of_pos_right hsqrt]
  have hmap : stdGaussian (EuclideanSpace ℝ (Fin 2))
        {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ M / √2 ∧ |y 1| ≤ M / √2} =
      stdGaussian (EuclideanSpace ℝ (Fin 2))
        (rot45Equiv ⁻¹' {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ M / √2 ∧ |y 1| ≤ M / √2}) := by
    conv_lhs => rw [← stdGaussian_map rot45Equiv]
    rw [← rot45Equiv.coe_toMeasurableEquiv, MeasurableEquiv.map_apply]
  rw [← hpre, ← hmap, stdGaussian_abs_box_fin_two (M / √2) (M / √2), neg_div, sq]

private lemma convexHull_uncondCrossRect_subset_diag_square (N : ℝ) :
    convexHull ℝ (uncondCrossRectK N ∪ uncondCrossRectT N) ⊆
      {x : EuclideanSpace ℝ (Fin 2) |
        |x 0 + x 1| ≤ N + 1 / N ∧ |x 0 - x 1| ≤ N + 1 / N} := by
  refine convexHull_min ?_ ?_
  · rintro x (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
    · exact ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
    · exact ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  · intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · change |a * x 0 + b * y 0 + (a * x 1 + b * y 1)| ≤ N + 1 / N
      have h1 : a * x 0 + b * y 0 + (a * x 1 + b * y 1) =
          a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
      rw [h1]
      calc
        |a * (x 0 + x 1) + b * (y 0 + y 1)|
            ≤ |a * (x 0 + x 1)| + |b * (y 0 + y 1)| := abs_add_le _ _
        _ = a * |x 0 + x 1| + b * |y 0 + y 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (N + 1 / N) + b * (N + 1 / N) :=
              add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
        _ = N + 1 / N := by linear_combination (N + 1 / N) * hab
    · change |a * x 0 + b * y 0 - (a * x 1 + b * y 1)| ≤ N + 1 / N
      have h2 : a * x 0 + b * y 0 - (a * x 1 + b * y 1) =
          a * (x 0 - x 1) + b * (y 0 - y 1) := by ring
      rw [h2]
      calc
        |a * (x 0 - x 1) + b * (y 0 - y 1)|
            ≤ |a * (x 0 - x 1)| + |b * (y 0 - y 1)| := abs_add_le _ _
        _ = a * |x 0 - x 1| + b * |y 0 - y 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (N + 1 / N) + b * (N + 1 / N) :=
              add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
        _ = N + 1 / N := by linear_combination (N + 1 / N) * hab

private lemma gaussianReal_zero_one_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Set.Ioo a b) := by
  have hsupp : (a + b) / 2 ∈ (gaussianReal 0 1).support := by
    simp [TauCeti.Probability.support_gaussianReal]
  exact (Measure.mem_support_iff_forall ((a + b) / 2)).mp hsupp (Set.Ioo a b)
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)

private lemma diag_half_width_lt_of_three_le {N : ℝ} (hN : 3 ≤ N) :
    (N + 1 / N) / √2 < N := by
  have hN_pos : 0 < N := by linarith
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  rw [div_lt_iff₀ hsqrt]
  have hsq : (N + 1 / N) ^ 2 < (N * √2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hinv : 1 / N ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hN
    have hinv_nn : 0 ≤ 1 / N := by positivity
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private lemma gaussianReal_diag_interval_lt_of_three_le {N : ℝ} (hN : 3 ≤ N) :
    gaussianReal 0 1 (Set.Icc (-(N + 1 / N) / √2) ((N + 1 / N) / √2)) <
      gaussianReal 0 1 (Set.Icc (-N) N) := by
  set r := (N + 1 / N) / √2
  have hr_lt : r < N := diag_half_width_lt_of_three_le hN
  have hr_pos : 0 < r := by
    dsimp only [r]
    positivity
  have hneg : -(N + 1 / N) / √2 = -r := neg_div _ _
  rw [hneg]
  have hU_pos : 0 < gaussianReal 0 1 (Set.Ioo r N) := gaussianReal_zero_one_Ioo_pos hr_lt
  have hdisj : Disjoint (Set.Icc (-r) r) (Set.Ioo r N) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.1
  have hsub : Set.Icc (-r) r ∪ Set.Ioo r N ⊆ Set.Icc (-N) N := by
    rintro x (hx | hx) <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc
    gaussianReal 0 1 (Set.Icc (-r) r)
        < gaussianReal 0 1 (Set.Icc (-r) r) + gaussianReal 0 1 (Set.Ioo r N) :=
          ENNReal.lt_add_right (measure_ne_top _ _) hU_pos.ne'
    _ = gaussianReal 0 1 (Set.Icc (-r) r ∪ Set.Ioo r N) :=
          (measure_union hdisj measurableSet_Ioo).symm
    _ ≤ gaussianReal 0 1 (Set.Icc (-N) N) := measure_mono hsub

/-- **Failure of the convex-hull strengthening for unconditional planar rectangles**: for every
`N ≥ 3`, the unconditional compact convex rectangles `K = [-1 / N, 1 / N] × [-N, N]` and
`T = [-N, N] × [-1 / N, 1 / N]` satisfy the strict reverse inequality
`γ₂(convexHull ℝ (K ∪ T)) * γ₂(K ∩ T) < γ₂(K) * γ₂(T)`. -/
theorem stdGaussian_convexHull_union_mul_inter_lt_of_three_le {N : ℝ} (hN : 3 ≤ N) :
    stdGaussian (EuclideanSpace ℝ (Fin 2))
        (convexHull ℝ (uncondCrossRectK N ∪ uncondCrossRectT N)) *
      stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectK N ∩ uncondCrossRectT N) <
    stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectK N) *
      stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectT N) := by
  have hN_pos : 0 < N := by linarith
  have hinv_le : 1 / N ≤ N := by
    have h1 : 1 / N ≤ 1 := div_le_one_of_le₀ (by linarith) hN_pos.le
    linarith
  have hinter : uncondCrossRectK N ∩ uncondCrossRectT N =
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 / N ∧ |x 1| ≤ 1 / N} := by
    ext x
    simp only [mem_inter_iff, mem_uncondCrossRectK, mem_uncondCrossRectT, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hinv_le⟩, ⟨h.1.trans hinv_le, h.2⟩⟩⟩
  have hK_eq : stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectK N) =
      gaussianReal 0 1 (Set.Icc (-(1 / N)) (1 / N)) * gaussianReal 0 1 (Set.Icc (-N) N) :=
    stdGaussian_abs_box_fin_two (1 / N) N
  have hT_eq : stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectT N) =
      gaussianReal 0 1 (Set.Icc (-N) N) * gaussianReal 0 1 (Set.Icc (-(1 / N)) (1 / N)) :=
    stdGaussian_abs_box_fin_two N (1 / N)
  have hinter_eq : stdGaussian (EuclideanSpace ℝ (Fin 2))
      (uncondCrossRectK N ∩ uncondCrossRectT N) =
      gaussianReal 0 1 (Set.Icc (-(1 / N)) (1 / N)) ^ 2 := by
    rw [hinter, stdGaussian_abs_box_fin_two (1 / N) (1 / N), sq]
  have hconv_le : stdGaussian (EuclideanSpace ℝ (Fin 2))
      (convexHull ℝ (uncondCrossRectK N ∪ uncondCrossRectT N)) ≤
      gaussianReal 0 1 (Set.Icc (-(N + 1 / N) / √2) ((N + 1 / N) / √2)) ^ 2 :=
    (measure_mono (convexHull_uncondCrossRect_subset_diag_square N)).trans_eq
      stdGaussian_diag_square_fin_two
  set c := gaussianReal 0 1 (Set.Icc (-(1 / N)) (1 / N))
  set a := gaussianReal 0 1 (Set.Icc (-(N + 1 / N) / √2) ((N + 1 / N) / √2))
  set b := gaussianReal 0 1 (Set.Icc (-N) N)
  have hc_pos : 0 < c := by
    have hlt : -(1 / N) < 1 / N := by
      have : 0 < 1 / N := by positivity
      linarith
    exact (gaussianReal_zero_one_Ioo_pos hlt).trans_le (measure_mono Ioo_subset_Icc_self)
  have hc2_pos : 0 < c ^ 2 := by
    rw [sq]
    exact ENNReal.mul_pos hc_pos.ne' hc_pos.ne'
  have hc2_top : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (measure_ne_top _ _)
  have hab : a < b := gaussianReal_diag_interval_lt_of_three_le hN
  have ha2_lt_b2 : a ^ 2 < b ^ 2 := by
    have hb_top : b ≠ ⊤ := measure_ne_top _ _
    have ha_top : a ≠ ⊤ := measure_ne_top _ _
    have hreal : a.toReal < b.toReal := (ENNReal.toReal_lt_toReal ha_top hb_top).mpr hab
    have hsq_real : a.toReal ^ 2 < b.toReal ^ 2 :=
      pow_lt_pow_left₀ hreal ENNReal.toReal_nonneg two_ne_zero
    rw [← ENNReal.toReal_lt_toReal (ENNReal.pow_ne_top ha_top) (ENNReal.pow_ne_top hb_top),
      ENNReal.toReal_pow, ENNReal.toReal_pow]
    exact hsq_real
  calc
    stdGaussian (EuclideanSpace ℝ (Fin 2))
          (convexHull ℝ (uncondCrossRectK N ∪ uncondCrossRectT N)) *
        stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectK N ∩ uncondCrossRectT N)
        ≤ c ^ 2 * a ^ 2 := by
          rw [hinter_eq, mul_comm _ (c ^ 2)]
          exact mul_le_mul' le_rfl hconv_le
    _ < c ^ 2 * b ^ 2 := ENNReal.mul_lt_mul_right hc2_pos.ne' hc2_top ha2_lt_b2
    _ = stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectK N) *
          stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectT N) := by
        rw [hK_eq, hT_eq]
        ring

/-- For `N ≥ 3`, the literal union inequality
`γ₂(K) * γ₂(T) ≤ γ₂(K ∪ T) * γ₂(convexHull ℝ (K ∪ T))` holds trivially by monotonicity of
measure, whereas the one-dimensional Gaussian comparison
`γ₁([-(N + 1 / N) / √2, (N + 1 / N) / √2]) < γ₁([-N, N])` holds strictly. -/
theorem uncondCrossRect_union_le_and_oneDim_lt_of_three_le {N : ℝ} (hN : 3 ≤ N) :
    stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectK N) *
        stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectT N) ≤
      stdGaussian (EuclideanSpace ℝ (Fin 2)) (uncondCrossRectK N ∪ uncondCrossRectT N) *
        stdGaussian (EuclideanSpace ℝ (Fin 2))
          (convexHull ℝ (uncondCrossRectK N ∪ uncondCrossRectT N)) ∧
    gaussianReal 0 1 (Set.Icc (-(N + 1 / N) / √2) ((N + 1 / N) / √2)) <
      gaussianReal 0 1 (Set.Icc (-N) N) := by
  refine ⟨mul_le_mul' (measure_mono Set.subset_union_left)
    (measure_mono (Set.subset_union_right.trans (subset_convexHull ℝ _))),
    gaussianReal_diag_interval_lt_of_three_le hN⟩

/-- Concrete planar witness at `N = 3`: `K = uncondCrossRectK 3` and `T = uncondCrossRectT 3` are
compact, unconditional, convex bodies with strictly positive Gaussian measure product satisfying
`γ₂(convexHull ℝ (K ∪ T)) * γ₂(K ∩ T) < γ₂(K) * γ₂(T) ≤ γ₂(K + T) * γ₂(K ∩ T)`. -/
theorem stdGaussian_uncond_fin_two_witness :
    let K := uncondCrossRectK 3
    let T := uncondCrossRectT 3
    Convex ℝ K ∧ IsUnconditional K ∧ Convex ℝ T ∧ IsUnconditional T ∧
      0 < stdGaussian (EuclideanSpace ℝ (Fin 2)) K *
        stdGaussian (EuclideanSpace ℝ (Fin 2)) T ∧
      stdGaussian (EuclideanSpace ℝ (Fin 2)) (convexHull ℝ (K ∪ T)) *
        stdGaussian (EuclideanSpace ℝ (Fin 2)) (K ∩ T) <
          stdGaussian (EuclideanSpace ℝ (Fin 2)) K *
            stdGaussian (EuclideanSpace ℝ (Fin 2)) T ∧
      stdGaussian (EuclideanSpace ℝ (Fin 2)) K *
        stdGaussian (EuclideanSpace ℝ (Fin 2)) T ≤
          stdGaussian (EuclideanSpace ℝ (Fin 2)) (K + T) *
            stdGaussian (EuclideanSpace ℝ (Fin 2)) (K ∩ T) := by
  have hlt := stdGaussian_convexHull_union_mul_inter_lt_of_three_le (le_refl (3 : ℝ))
  refine ⟨convex_uncondCrossRectK 3, isUnconditional_uncondCrossRectK 3,
    convex_uncondCrossRectT 3, isUnconditional_uncondCrossRectT 3,
    zero_le.trans_lt hlt, hlt,
    stdGaussian_mul_le_add_mul_inter_of_isUnconditional
      (convex_uncondCrossRectK 3) (isUnconditional_uncondCrossRectK 3)
      (convex_uncondCrossRectT 3) (isUnconditional_uncondCrossRectT 3)⟩

/-! ### 4. Asymptotic-to-Exact Tensorization for Tehranchi's Conjecture -/

private def blockLinearIsometryEquiv (N d : ℕ) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N * d)) where
  toFun u := WithLp.toLp 2 fun k : Fin (N * d) ↦
    u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' u v := by
    ext k
    rfl
  map_smul' r u := by
    ext k
    rfl
  invFun z := WithLp.toLp 2 fun j : Fin N ↦
    WithLp.toLp 2 fun i : Fin d ↦ z (finProdFinEquiv (j, i))
  left_inv u := by
    ext j i
    change u (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 = u j i
    simp
  right_inv z := by
    ext k
    exact congrArg z.ofLp (finProdFinEquiv.apply_symm_apply k)
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, PiLp.norm_eq_of_L2]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ k : Fin (N * d), (u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ^ 2 =
      ∑ j : Fin N, ‖u j‖ ^ 2
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]

private lemma map_pi_stdGaussian_block (N d : ℕ) :
    (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun u : Fin N → EuclideanSpace ℝ (Fin d) ↦
          blockLinearIsometryEquiv N d (WithLp.toLp 2 u)) =
      stdGaussian (EuclideanSpace ℝ (Fin (N * d))) := by
  let ν₁ : Measure (Fin N → Fin d → ℝ) :=
    Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let c : (Fin N → Fin d → ℝ) ≃ᵐ (Fin (N * d) → ℝ) :=
    (MeasurableEquiv.curry (Fin N) (Fin d) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (N * d) ↦ ℝ) finProdFinEquiv)
  have hc_apply : ∀ (x : Fin N → Fin d → ℝ) (k : Fin (N * d)),
      c x k = x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
    intro x k
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [c, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Function.uncurry]
  have hc_map : ν₁.map c = Measure.pi (fun _ : Fin (N * d) ↦ gaussianReal 0 1) := by
    refine (Measure.pi_eq (μ := fun _ : Fin (N * d) ↦ gaussianReal 0 1) fun t _ ↦ ?_).symm
    rw [c.map_apply]
    have hpre : c ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun j : Fin N ↦ Set.univ.pi (fun i : Fin d ↦ t (finProdFinEquiv (j, i)))) := by
      ext x
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, hc_apply]
      constructor
      · intro hx j i
        simpa using hx (finProdFinEquiv (j, i))
      · intro hx k
        obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
        simpa using hx j i
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    conv_rhs =>
      rw [← finProdFinEquiv.prod_comp (fun k ↦ gaussianReal 0 1 (t k)), Fintype.prod_prod_type]
  have hrow_meas : Measurable (fun (x : Fin N → Fin d → ℝ) (j : Fin N) ↦
      (WithLp.toLp 2 (x j) : EuclideanSpace ℝ (Fin d))) :=
    measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply j)
  have hrow_map : ν₁.map (fun x j ↦ (WithLp.toLp 2 (x j) : EuclideanSpace ℝ (Fin d))) =
      Measure.pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have : ∀ _ : Fin N, SigmaFinite
        ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
          (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))) := fun _ ↦ by
      rw [map_pi_eq_stdGaussian]
      infer_instance
    rw [Measure.pi_map_pi (fun _ ↦ (WithLp.measurable_toLp 2 _).aemeasurable)]
    simp_rw [map_pi_eq_stdGaussian]
  have hΦ_meas : Measurable (fun u : Fin N → EuclideanSpace ℝ (Fin d) ↦
      blockLinearIsometryEquiv N d (WithLp.toLp 2 u)) :=
    (blockLinearIsometryEquiv N d).continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  rw [← hrow_map, Measure.map_map hΦ_meas hrow_meas]
  have hcomm : (fun u : Fin N → EuclideanSpace ℝ (Fin d) ↦
        blockLinearIsometryEquiv N d (WithLp.toLp 2 u)) ∘
      (fun (x : Fin N → Fin d → ℝ) (j : Fin N) ↦
        (WithLp.toLp 2 (x j) : EuclideanSpace ℝ (Fin d))) =
      (WithLp.toLp 2 : (Fin (N * d) → ℝ) → EuclideanSpace ℝ (Fin (N * d))) ∘ c := by
    ext x k
    change x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 = c x k
    exact (hc_apply x k).symm
  rw [hcomm, ← Measure.map_map (WithLp.measurable_toLp 2 _) c.measurable, hc_map,
    map_pi_eq_stdGaussian]

private def blockPowSet (N : ℕ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin (N * d))) :=
  {z | ∀ j : Fin N, ((blockLinearIsometryEquiv N d).symm z).ofLp j ∈ S}

private lemma stdGaussian_blockPowSet (N : ℕ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    stdGaussian (EuclideanSpace ℝ (Fin (N * d))) (blockPowSet N S) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) S ^ N := by
  let e : (Fin N → EuclideanSpace ℝ (Fin d)) ≃ᵐ EuclideanSpace ℝ (Fin (N * d)) :=
    (MeasurableEquiv.toLp 2 (Fin N → EuclideanSpace ℝ (Fin d))).trans
      (blockLinearIsometryEquiv N d).toMeasurableEquiv
  have he_map : (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).map e =
      stdGaussian (EuclideanSpace ℝ (Fin (N * d))) := map_pi_stdGaussian_block N d
  have hpre : e ⁻¹' blockPowSet N S = Set.univ.pi (fun _ : Fin N ↦ S) := by
    ext u
    simp [e, blockPowSet, Set.mem_pi]
  rw [← he_map, e.map_apply, hpre, Measure.pi_pi, Finset.prod_const, Finset.card_fin]

private lemma convex_blockPowSet (N : ℕ) {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Convex ℝ S) : Convex ℝ (blockPowSet N S) := by
  intro x hx y hy a b ha hb hab j
  exact hS (hx j) (hy j) ha hb hab

private lemma neg_mem_blockPowSet (N : ℕ) {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ x ∈ S, -x ∈ S) : ∀ z ∈ blockPowSet N S, -z ∈ blockPowSet N S := by
  intro z hz j
  change (((blockLinearIsometryEquiv N d).symm (-z)).ofLp j) ∈ S
  rw [map_neg]
  exact hS _ (hz j)

private lemma blockPowSet_inter (N : ℕ) {d : ℕ} (K T : Set (EuclideanSpace ℝ (Fin d))) :
    blockPowSet N K ∩ blockPowSet N T = blockPowSet N (K ∩ T) := by
  ext z
  simp [blockPowSet, forall_and]

private lemma blockPowSet_add (N : ℕ) {d : ℕ} (K T : Set (EuclideanSpace ℝ (Fin d))) :
    blockPowSet N K + blockPowSet N T = blockPowSet N (K + T) := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩ j
    change (((blockLinearIsometryEquiv N d).symm (x + y)).ofLp j) ∈ K + T
    rw [map_add]
    exact ⟨_, hx j, _, hy j, rfl⟩
  · intro hz
    have hex : ∀ j : Fin N, ∃ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        p.1 ∈ K ∧ p.2 ∈ T ∧ p.1 + p.2 = ((blockLinearIsometryEquiv N d).symm z).ofLp j := by
      intro j
      obtain ⟨u, hu, v, hv, huv⟩ := hz j
      exact ⟨(u, v), hu, hv, huv⟩
    choose p hpK hpT hp_sum using hex
    let x : EuclideanSpace ℝ (Fin (N * d)) :=
      blockLinearIsometryEquiv N d (WithLp.toLp 2 fun j ↦ (p j).1)
    let y : EuclideanSpace ℝ (Fin (N * d)) :=
      blockLinearIsometryEquiv N d (WithLp.toLp 2 fun j ↦ (p j).2)
    refine ⟨x, fun j ↦ ?_, y, fun j ↦ ?_, ?_⟩
    · simpa [x] using hpK j
    · simpa [y] using hpT j
    · apply (blockLinearIsometryEquiv N d).symm.injective
      rw [map_add]
      ext j i
      have hj := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) (hp_sum j)
      simpa [x, y] using hj

/-- **Asymptotic-to-exact tensorization for Tehranchi's strong Gaussian correlation conjecture**:
if there exists a sequence `c : ℕ → ℝ` with `0 < c N` for all `N > 0` and
`c N ^ (1 / N) → 1` as `N → ∞` such that every pair of origin-symmetric convex sets
`K, T ⊆ EuclideanSpace ℝ (Fin N)` in positive dimension satisfies
`ENNReal.ofReal (c N) * (γ_N K * γ_N T) ≤ γ_N (K + T) * γ_N (K ∩ T)`, then
`TehranchiGaussianCorrelationConjecture` holds (with constant `1`) in all dimensions. -/
theorem tehranchiGaussianCorrelationConjecture_of_asymptotic {c : ℕ → ℝ}
    (hc_pos : ∀ N, 0 < N → 0 < c N)
    (hlim : Filter.Tendsto (fun N : ℕ ↦ c N ^ ((1 : ℝ) / (N : ℝ))) Filter.atTop (𝓝 1))
    (hbound : ∀ N : ℕ, 0 < N → ∀ K T : Set (EuclideanSpace ℝ (Fin N)),
      Convex ℝ K → (∀ x ∈ K, -x ∈ K) → Convex ℝ T → (∀ x ∈ T, -x ∈ T) →
        ENNReal.ofReal (c N) *
            (stdGaussian (EuclideanSpace ℝ (Fin N)) K *
              stdGaussian (EuclideanSpace ℝ (Fin N)) T) ≤
          stdGaussian (EuclideanSpace ℝ (Fin N)) (K + T) *
            stdGaussian (EuclideanSpace ℝ (Fin N)) (K ∩ T)) :
    TehranchiGaussianCorrelationConjecture := by
  rw [tehranchiGaussianCorrelationConjecture_iff]
  intro d hd
  rw [tehranchiGaussianCorrelationConjectureAt_iff]
  intro K T hK_conv hK_sym hT_conv hT_sym
  rw [← stdGaussian_closure_eq_of_convex hK_conv,
    ← stdGaussian_closure_eq_of_convex hT_conv,
    ← stdGaussian_closure_add_closure_eq_of_convex hK_conv hT_conv,
    ← stdGaussian_closure_inter_closure_eq_of_convex hK_conv hT_conv]
  set K' : Set (EuclideanSpace ℝ (Fin d)) := closure K
  set T' : Set (EuclideanSpace ℝ (Fin d)) := closure T
  have hK'_conv : Convex ℝ K' := hK_conv.closure
  have hK'_sym : ∀ x ∈ K', -x ∈ K' := closure_neg_mem_of_neg_mem hK_sym
  have hT'_conv : Convex ℝ T' := hT_conv.closure
  have hT'_sym : ∀ x ∈ T', -x ∈ T' := closure_neg_mem_of_neg_mem hT_sym
  set A : ℝ := (stdGaussian (EuclideanSpace ℝ (Fin d)) K').toReal
  set B : ℝ := (stdGaussian (EuclideanSpace ℝ (Fin d)) T').toReal
  set C : ℝ := (stdGaussian (EuclideanSpace ℝ (Fin d)) (K' + T')).toReal
  set D : ℝ := (stdGaussian (EuclideanSpace ℝ (Fin d)) (K' ∩ T')).toReal
  have hAB_nn : 0 ≤ A * B := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hCD_nn : 0 ≤ C * D := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hstep : ∀ N : ℕ, 1 ≤ N →
      (c (N * d) ^ ((1 : ℝ) / ((N * d : ℕ) : ℝ))) ^ d * (A * B) ≤ C * D := by
    intro N hN1
    have hN : 0 < N := Nat.pos_of_ne_zero (by omega)
    have hNd : 0 < N * d := Nat.mul_pos hN hd
    have hcNd : 0 < c (N * d) := hc_pos (N * d) hNd
    have hineq := hbound (N * d) hNd (blockPowSet N K') (blockPowSet N T')
      (convex_blockPowSet N hK'_conv) (neg_mem_blockPowSet N hK'_sym)
      (convex_blockPowSet N hT'_conv) (neg_mem_blockPowSet N hT'_sym)
    rw [blockPowSet_add, blockPowSet_inter,
      stdGaussian_blockPowSet N K', stdGaussian_blockPowSet N T',
      stdGaussian_blockPowSet N (K' + T'), stdGaussian_blockPowSet N (K' ∩ T')] at hineq
    have hrhs_top :
        stdGaussian (EuclideanSpace ℝ (Fin d)) (K' + T') ^ N *
          stdGaussian (EuclideanSpace ℝ (Fin d)) (K' ∩ T') ^ N ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _))
        (ENNReal.pow_ne_top (measure_ne_top _ _))
    have hreal : c (N * d) * (A * B) ^ N ≤ (C * D) ^ N := by
      have htr := ENNReal.toReal_mono hrhs_top hineq
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hcNd.le] at htr
      simpa only [mul_pow] using htr
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg hcNd.le (pow_nonneg hAB_nn N)) hreal (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hpow_inv : ∀ {u : ℝ}, 0 ≤ u → (u ^ N) ^ ((1 : ℝ) / (N : ℝ)) = u := by
      intro u hu
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu, mul_one_div_cancel hN_ne, Real.rpow_one]
    rw [Real.mul_rpow hcNd.le (pow_nonneg hAB_nn N), hpow_inv hAB_nn, hpow_inv hCD_nn] at hrpow
    have hexp : (1 : ℝ) / (N : ℝ) = (1 : ℝ) / ((N * d : ℕ) : ℝ) * (d : ℝ) := by
      push_cast
      field_simp [hN_ne, hd_ne]
    rw [hexp, Real.rpow_mul hcNd.le, Real.rpow_natCast] at hrpow
    exact hrpow
  have hmul_tendsto : Tendsto (fun N : ℕ ↦ N * d) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun m n hmn ↦ Nat.mul_le_mul_right d hmn)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hd⟩
  have hlim_sub : Tendsto
      (fun N : ℕ ↦ (c (N * d) ^ ((1 : ℝ) / ((N * d : ℕ) : ℝ))) ^ d * (A * B))
      atTop (𝓝 (A * B)) := by
    simpa only [Function.comp_def, one_pow, one_mul] using
      ((hlim.comp hmul_tendsto).pow d).mul_const (A * B)
  have hAB_le_CD : A * B ≤ C * D :=
    le_of_tendsto hlim_sub (eventually_atTop.mpr ⟨1, hstep⟩)
  have hofReal := ENNReal.ofReal_le_ofReal hAB_le_CD
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    at hofReal

/-- All-dimension variant of `tehranchiGaussianCorrelationConjecture_of_asymptotic` assuming
`0 < c N` and the approximate strong correlation bound across every `N : ℕ`. -/
theorem tehranchiGaussianCorrelationConjecture_of_asymptotic_forall {c : ℕ → ℝ}
    (hc_pos : ∀ N, 0 < c N)
    (hlim : Filter.Tendsto (fun N : ℕ ↦ c N ^ ((1 : ℝ) / (N : ℝ))) Filter.atTop (𝓝 1))
    (hbound : ∀ (N : ℕ) (K T : Set (EuclideanSpace ℝ (Fin N))),
      Convex ℝ K → (∀ x ∈ K, -x ∈ K) → Convex ℝ T → (∀ x ∈ T, -x ∈ T) →
        ENNReal.ofReal (c N) *
            (stdGaussian (EuclideanSpace ℝ (Fin N)) K *
              stdGaussian (EuclideanSpace ℝ (Fin N)) T) ≤
          stdGaussian (EuclideanSpace ℝ (Fin N)) (K + T) *
            stdGaussian (EuclideanSpace ℝ (Fin N)) (K ∩ T)) :
    TehranchiGaussianCorrelationConjecture :=
  tehranchiGaussianCorrelationConjecture_of_asymptotic
    (fun N _ ↦ hc_pos N) hlim (fun N _ ↦ hbound N)

end Papers.arxiv_2407_15684

end

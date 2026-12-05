module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todor D. Todorov, "Non-Standard Version of
   Egorov Algebra of Generalized Functions", arXiv:2403.07206, https://arxiv.org/abs/2403.07206,
   DOI: https://doi.org/10.1007/978-3-031-48579-4-21. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07206.EmbeddingProperties
public import Papers.arxiv_2403_07206.RegularAlgebra
import Mathlib.Order.Filter.FilterProduct

/-!
# Section 5 Corollary 5.4(ii) and Section 6 Theorem 6.2(iii): Polynomial Subalgebra Intersections

This module formalizes Section 5, Corollary 5.4(ii) ("Multiplication of Classical Functions")
and Section 6, Theorem 6.2(iii) ("Properties of
the Regular Algebra") of Todor D. Todorov,
*Non-Standard Version of Egorov Algebra of Generalized Functions* (`arXiv:2403.07206v1`):

1. **Exponential Convolution Fixed Point under the Distribution Embedding**:
   For $f(x) = e^{x_1} \in \mathcal{E}(\Omega)$ (`expFirstCoordSmooth Ω`) and any non-standard
   delta-function $\Delta$, $(\iota_\Omega \circ \mathcal{S}_\Omega)(e^{x_1}) = \sigma(e^{x_1})$
   in $\widehat{{}^*\mathcal{E}}(\Omega)$
   (`distEmbedding_schwartzSmooth_expFirstCoordSmooth_eq_sigma`).
2. **Section 5, Corollary 5.4(ii)**:
   - Equality of polynomial images:
     $(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]] = \sigma[\mathbb{C}[\Omega]]$
     (`distEmbedding_image_polynomialSubalgebra_eq_sigma`).
   - Forward inclusion:
     $\sigma[\mathbb{C}[\Omega]] \subseteq
     \sigma[\mathcal{E}(\Omega)] \cap (\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{E}(\Omega)]$
     (`sigma_image_polynomialSubalgebra_subset_inter`).
   - Counterexample and literal refutation of the converse inclusion on any nonempty open
     $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) via $g = \sigma(e^{x_1}) =
     (\iota_\Omega \circ \mathcal{S}_\Omega)(e^{x_1})$
     (`exists_mem_sigma_inter_distEmbeddingSmooth_notMem_polynomialSubalgebra`,
     `sigma_inter_distEmbeddingSmooth_ne_polynomialSubalgebra`).
3. **Section 6, Theorem 6.2(iii)**:
   - Forward inclusion:
     $(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]] \subseteq
     \widehat{\mathcal{R}}_\rho(\Omega) \cap \iota_\Omega[\mathcal{D}'(\Omega)]$ for
     $\rho = \mathrm{rad}(\mathrm{supp}(\Delta))$
     (`distEmbedding_image_polynomialSubalgebra_subset_hatRegular_inter`).
   - Counterexample and literal refutation of the converse inclusion on any nonempty open
     $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) via $g = \sigma(e^{x_1}) =
     (\iota_\Omega \circ \mathcal{S}_\Omega)(e^{x_1})$
     (`exists_mem_hatRegular_inter_distEmbedding_notMem_polynomialSubalgebra`,
     `hatRegular_inter_distEmbedding_ne_polynomialSubalgebra`), together with joint standing
     hypothesis non-vacuity (`exists_nonvacuous_polynomialIntersection_counterexample`).
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions Papers.arxiv_2403_07206

universe u
variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Exponential Function under the Distribution Embedding -/

private theorem stdDistConv_schwartzEmbedding {Ω : Opens (EucSpace d)} {f : EucSpace d → ℂ}
    (hf : LocallyIntegrableOn f Ω volume) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ))
    {x : EucSpace d}
    (hx : MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω) :
    stdDistConv (schwartzEmbedding Ω f) ψ x = ∫ y, f y * ψ (x - y) := by
  rw [stdDistConv_eq_complexPairing (schwartzEmbedding Ω f) ψ hx,
    schwartzEmbedding_complexPairing hf]
  congr 1; ext y; rw [translateReflectTest_apply]

/-- For the exponential function $f(x) = e^{x_1} \in \mathcal{E}(\Omega)$ and any non-standard
delta-function $\Delta$, the distribution embedding agrees with the canonical $\sigma$-embedding:
$(\iota_\Omega \circ \mathcal{S}_\Omega)(e^{x_1}) = \sigma(e^{x_1})$ in
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem distEmbedding_schwartzSmooth_expFirstCoordSmooth_eq_sigma [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (expFirstCoordSmooth Ω)) =
      sigmaEmbedding U Ω (expFirstCoordSmooth Ω) := by
  apply egorovAlgebra_ext U; intro ξ
  rw [egorovEval_distEmbedding U Ω hΔ _ ξ, sigmaEmbedding_apply,
    ← starSmoothRestrict_expFirstCoordSmooth U (le_top : Ω ≤ ⊤),
    ← starConvContinuous_expFirstCoordCont U hΔ, egorovEval_mk,
    starSmoothEval_starSmoothRestrict U (le_top : Ω ≤ ⊤) _
      (nearstandardSet_open_subset_starOpen U Ω ξ.2)]
  rcases ξ with ⟨ξ, hξ⟩
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ using Filter.Germ.inductionOn with | h x =>
    have hx4 := eventually_mem_stdInnerApproxSet_of_nearstandard U Ω hΔ
      (by positivity : (0 : ℝ) < 4) hξ
    have hr := Filter.Germ.coe_lt.mp (deltaSupportRadius_pos U hΔ)
    rw [starDistConvEval_coe, starConvContinuous_coe, starSmoothEval_coe, Filter.Germ.coe_eq]
    filter_upwards [hr, hx4] with i hri hxi4
    have hmaps := mapsTo_reflect_of_mem_stdInnerApproxSet_four Ω hri hxi4
    rw [schwartzEmbeddingSmooth_def,
      stdDistConv_schwartzEmbedding (locallyIntegrableOn_extend_smooth (expFirstCoordSmooth Ω))
        (ψ i) hmaps,
      SmoothMap.extend_apply_of_mem _ (trivial : x i ∈ (⊤ : Opens (EucSpace d))),
      stdConvContinuous_apply]
    congr 1; ext y
    by_cases hψy : ψ i (x i - y) = 0
    · simp [hψy]
    · have hy_supp : y - x i ∈ tsupport (reflectTestFunction (ψ i) : EucSpace d → ℂ) :=
        subset_tsupport _ (by simpa [reflectTestFunction_apply, neg_sub] using hψy)
      have hyΩ : y ∈ Ω := by simpa using hmaps hy_supp
      rw [SmoothMap.extend_apply_of_mem _ hyΩ, expFirstCoordSmooth_apply,
        expFirstCoordCont_apply]

/-! ### Section 5, Corollary 5.4(ii): Polynomial Intersection with Classical Smooth Functions -/

/-- Corollary 5.4(ii): The distribution
embedding $\iota_\Omega \circ \mathcal{S}_\Omega$ and the canonical $\sigma$-embedding have the
same image on the polynomial subalgebra $\mathbb{C}[\Omega]$:
$(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]] = \sigma[\mathbb{C}[\Omega]]$. -/
theorem distEmbedding_image_polynomialSubalgebra_eq_sigma [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω) ''
        (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) =
      (sigmaEmbedding U Ω) '' (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) := by
  ext g
  simp only [Set.mem_image, SetLike.mem_coe, Function.comp_apply]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  rw [distEmbedding_schwartz_eq_sigma_of_mem_polynomialSubalgebra U Ω hΔ hf]

/-- Corollary 5.4(ii), valid forward inclusion:
$\sigma[\mathbb{C}[\Omega]] \subseteq
\sigma[\mathcal{E}(\Omega)] \cap (\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{E}(\Omega)]$. -/
theorem sigma_image_polynomialSubalgebra_subset_inter [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    (sigmaEmbedding U Ω) '' (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) ⊆
      Set.range (sigmaEmbedding U Ω) ∩
        Set.range (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω) := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨⟨f, rfl⟩, ⟨f, ?_⟩⟩
  simp only [Function.comp_apply]
  exact distEmbedding_schwartz_eq_sigma_of_mem_polynomialSubalgebra U Ω hΔ hf

/-- Counterexample to the reverse inclusion in Corollary 5.4(ii) on any nonempty open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$): the generalized function
$g = \sigma(e^{x_1}) = (\iota_\Omega \circ \mathcal{S}_\Omega)(e^{x_1})$ belongs to
$\sigma[\mathcal{E}(\Omega)] \cap (\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{E}(\Omega)]$
but not to $\sigma[\mathbb{C}[\Omega]]$. -/
theorem exists_mem_sigma_inter_distEmbeddingSmooth_notMem_polynomialSubalgebra [NeZero d]
    {Ω : Opens (EucSpace d)} (hΩ : (Ω : Set (EucSpace d)).Nonempty)
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    ∃ g ∈ Set.range (sigmaEmbedding U Ω) ∩
        Set.range (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω),
      g ∉ (sigmaEmbedding U Ω) '' (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) := by
  refine ⟨sigmaEmbedding U Ω (expFirstCoordSmooth Ω), ⟨⟨expFirstCoordSmooth Ω, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨expFirstCoordSmooth Ω, ?_⟩
    simp only [Function.comp_apply]
    exact distEmbedding_schwartzSmooth_expFirstCoordSmooth_eq_sigma U Ω hΔ
  · rintro ⟨f, hf, hfeq⟩
    have hf_exp : f = expFirstCoordSmooth Ω := sigmaEmbedding_injective U Ω hfeq
    rw [hf_exp] at hf
    exact expFirstCoordSmooth_notMem_polynomialSubalgebra hΩ hf

/-- Refutation of the reverse equality $\sigma[\mathcal{E}(\Omega)] \cap
(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{E}(\Omega)] = \sigma[\mathbb{C}[\Omega]]$ on
any nonempty open set $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) for any non-standard
delta-function $\Delta$ satisfying `IsNonstandardDelta`. -/
theorem sigma_inter_distEmbeddingSmooth_ne_polynomialSubalgebra [NeZero d]
    {Ω : Opens (EucSpace d)} (hΩ : (Ω : Set (EucSpace d)).Nonempty)
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    Set.range (sigmaEmbedding U Ω) ∩
        Set.range (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω) ≠
      (sigmaEmbedding U Ω) '' (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) := by
  rcases exists_mem_sigma_inter_distEmbeddingSmooth_notMem_polynomialSubalgebra U hΩ hΔ with
    ⟨g, hg_mem, hg_not⟩
  intro heq
  exact hg_not (heq ▸ hg_mem)

/-! ### Section 6, Theorem 6.2(iii): Polynomial Intersection with the Regular Algebra -/

/-- Theorem 6.2(iii), valid forward inclusion:
$(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]] \subseteq
\widehat{\mathcal{R}}_\rho(\Omega) \cap \iota_\Omega[\mathcal{D}'(\Omega)]$ for
$\rho = \mathrm{rad}(\mathrm{supp}(\Delta))$. -/
theorem distEmbedding_image_polynomialSubalgebra_subset_hatRegular_inter [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω) ''
        (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) ⊆
      (hatRegularSubalgebra U Ω (deltaSupportRadius U Δ) : Set (EgorovAlgebra U Ω)) ∩
        Set.range (distEmbedding U Ω Δ) := by
  rintro _ ⟨f, hf, rfl⟩
  simp only [Function.comp_apply]
  refine ⟨?_, ⟨schwartzEmbeddingSmooth Ω f, rfl⟩⟩
  rw [distEmbedding_schwartz_eq_sigma_of_mem_polynomialSubalgebra U Ω hΔ hf]
  exact sigmaEmbedding_mem_hatRegularSubalgebra U (deltaSupportRadius U Δ) f

/-- Counterexample to the reverse inclusion in Theorem 6.2(iii) on any nonempty open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$): the generalized function
$g = \sigma(e^{x_1}) = (\iota_\Omega \circ \mathcal{S}_\Omega)(e^{x_1})$ belongs to
$\widehat{\mathcal{R}}_\rho(\Omega) \cap \iota_\Omega[\mathcal{D}'(\Omega)]$ for
$\rho = \mathrm{rad}(\mathrm{supp}(\Delta))$ but not to
$(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]]$. -/
theorem exists_mem_hatRegular_inter_distEmbedding_notMem_polynomialSubalgebra [NeZero d]
    {Ω : Opens (EucSpace d)} (hΩ : (Ω : Set (EucSpace d)).Nonempty)
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    ∃ g ∈ (hatRegularSubalgebra U Ω (deltaSupportRadius U Δ) : Set (EgorovAlgebra U Ω)) ∩
        Set.range (distEmbedding U Ω Δ),
      g ∉ (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω) ''
        (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) := by
  refine ⟨sigmaEmbedding U Ω (expFirstCoordSmooth Ω),
    ⟨sigmaEmbedding_mem_hatRegularSubalgebra U (deltaSupportRadius U Δ) (expFirstCoordSmooth Ω),
      ⟨schwartzEmbeddingSmooth Ω (expFirstCoordSmooth Ω),
        distEmbedding_schwartzSmooth_expFirstCoordSmooth_eq_sigma U Ω hΔ⟩⟩, ?_⟩
  rw [distEmbedding_image_polynomialSubalgebra_eq_sigma U Ω hΔ]
  rintro ⟨f, hf, hfeq⟩
  have hf_exp : f = expFirstCoordSmooth Ω := sigmaEmbedding_injective U Ω hfeq
  rw [hf_exp] at hf
  exact expFirstCoordSmooth_notMem_polynomialSubalgebra hΩ hf

/-- Refutation of the equality $\widehat{\mathcal{R}}_\rho(\Omega) \cap
\iota_\Omega[\mathcal{D}'(\Omega)] =
(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]]$ on any nonempty open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) for any non-standard delta-function $\Delta$ satisfying
`IsNonstandardDelta`, where $\rho = \mathrm{rad}(\mathrm{supp}(\Delta))$. -/
theorem hatRegular_inter_distEmbedding_ne_polynomialSubalgebra [NeZero d]
    {Ω : Opens (EucSpace d)} (hΩ : (Ω : Set (EucSpace d)).Nonempty)
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    (hatRegularSubalgebra U Ω (deltaSupportRadius U Δ) : Set (EgorovAlgebra U Ω)) ∩
        Set.range (distEmbedding U Ω Δ) ≠
      (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω) ''
        (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) := by
  rcases exists_mem_hatRegular_inter_distEmbedding_notMem_polynomialSubalgebra U hΩ hΔ with
    ⟨g, hg_mem, hg_not⟩
  intro heq
  exact hg_not (heq ▸ hg_mem)

/-- Joint standing-hypothesis non-vacuity witness for the polynomial intersection refutations:
for every $d \ge 1$, there exist a saturated ultrapower `(I, U)`, a proper nonempty bounded open
ball $\Omega = B(0, 1) \subseteq \mathbb{R}^d$, and a non-standard delta-function $\Delta$
satisfying `IsNonstandardDelta` together with both intersection separations. -/
theorem exists_nonvacuous_polynomialIntersection_counterexample (d : ℕ) [NeZero d] :
    ∃ (I : Type) (U : Ultrafilter I) (Ω : Opens (EucSpace d))
      (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))),
      U.IsSaturatedUltrapower 𝓓((⊤ : Opens (EucSpace d)), ℂ) ∧
        (Ω : Set (EucSpace d)).Nonempty ∧ IsNonstandardDelta U Δ ∧
        Set.range (sigmaEmbedding U Ω) ∩
            Set.range (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω) ≠
          (sigmaEmbedding U Ω) '' (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) ∧
        (hatRegularSubalgebra U Ω (deltaSupportRadius U Δ) : Set (EgorovAlgebra U Ω)) ∩
            Set.range (distEmbedding U Ω Δ) ≠
          (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω) ''
            (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) := by
  rcases exists_saturatedUltrapower_isNonstandardDelta d with ⟨I, U, hU, Δ, hΔ⟩
  let Ω : Opens (EucSpace d) := ⟨Metric.ball (0 : EucSpace d) 1, Metric.isOpen_ball⟩
  have hΩ : (Ω : Set (EucSpace d)).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact ⟨I, U, Ω, Δ, hU, hΩ, hΔ,
    sigma_inter_distEmbeddingSmooth_ne_polynomialSubalgebra U hΩ hΔ,
    hatRegular_inter_distEmbedding_ne_polynomialSubalgebra U hΩ hΔ⟩

end Papers.arxiv_2403_07206

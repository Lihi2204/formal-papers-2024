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

public import Papers.arxiv_2403_07206.BasicProperties
public import Papers.arxiv_2403_07206.DeltaRegularization
import Mathlib.Order.Filter.FilterProduct
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Topology.Algebra.Monoid

/-!
# Section 5, Theorem 5.2(i)–(ii): Distribution Embedding and Classical Function Subspaces

This module formalizes Section 5, Theorem 5.2 ("Properties of the Embedding", items (i) and
(ii)) of Todor D. Todorov,
*Non-Standard Version of Egorov Algebra of Generalized Functions* (`arXiv:2403.07206v1`).
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions Convolution Papers.arxiv_2403_07206

universe u
variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Helper Lemmas on Inner Approximations and Regularizations -/

private theorem ball_subset_open_of_mem_stdInnerApproxSet (Ω : Opens (EucSpace d))
    {r : ℝ} {x : EucSpace d} (hx : x ∈ stdInnerApproxSet Ω r) : Metric.ball x r ⊆ Ω := by
  rw [mem_stdInnerApproxSet_iff] at hx; intro z hz
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hz)
  have hsub : Metric.ball x r ⊆
      (Ω : Set (EucSpace d)) ∪ (closure (Ω : Set (EucSpace d)))ᶜ := fun y hy ↦ by
    by_cases hyΩ : y ∈ (Ω : Set (EucSpace d))
    · exact Or.inl hyΩ
    · refine Or.inr fun hycl ↦ ?_
      have hyfr : y ∈ frontier (Ω : Set (EucSpace d)) := by
        rw [frontier, Ω.isOpen.interior_eq]; exact ⟨hycl, hyΩ⟩
      have hlt : ‖x - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm'] using hy
      exact hlt.not_ge (hx.2.1 y hyfr)
  rcases (convex_ball x r).isPreconnected.subset_or_subset Ω.isOpen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hsub with h | h
  · exact h hz
  · exact (h (Metric.mem_ball_self hr) (subset_closure hx.1)).elim

theorem mapsTo_reflect_of_mem_stdInnerApproxSet_four (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} (hr₀ : 0 < stdSupportRadius ψ)
    {x : EucSpace d} (hx : x ∈ stdInnerApproxSet Ω (4 * stdSupportRadius ψ)) :
    MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω := fun z hz ↦ by
  have hz_norm : ‖z‖ ≤ stdSupportRadius ψ := norm_le_stdSupportRadius_of_mem_tsupport_reflect hz
  refine ball_subset_open_of_mem_stdInnerApproxSet Ω hx ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; linarith

private theorem ball_subset_stdInnerApproxSet_four_of_eight (Ω : Opens (EucSpace d))
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 8)
    {x : EucSpace d} (hx : x ∈ stdInnerApproxSet Ω (8 * r)) :
    Metric.ball x r ⊆ stdInnerApproxSet Ω (4 * r) := fun z hz ↦ by
  have hzx : ‖z - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hx' := hx; rw [mem_stdInnerApproxSet_iff] at hx'; rw [mem_stdInnerApproxSet_iff]
  refine ⟨ball_subset_open_of_mem_stdInnerApproxSet Ω hx
    (by rw [Metric.mem_ball, dist_eq_norm]; linarith), fun w hw ↦ ?_, ?_⟩
  · have h8 : 8 * r ≤ ‖x - w‖ := hx'.2.1 w hw
    have htri : ‖x - w‖ ≤ ‖z - x‖ + ‖z - w‖ := by
      simpa [norm_sub_rev] using norm_add_le (x - z) (z - w)
    linarith
  · have htri : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by simpa using norm_add_le x (z - x)
    have hxnorm : ‖x‖ ≤ 1 / (8 * r) := hx'.2.2
    have hdiff : 1 / (4 * r) - 1 / (8 * r) = 1 / (8 * r) := by field_simp; ring
    have hr8 : r ≤ 1 / (8 * r) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith

theorem eventually_stdSupportRadius_lt [NeZero d]
    {ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)}
    (hΔ : IsNonstandardDelta U (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in (U : Filter I), 0 < stdSupportRadius (ψ i) ∧ stdSupportRadius (ψ i) < c := by
  have hpos : ∀ᶠ i in (U : Filter I), 0 < stdSupportRadius (ψ i) :=
    Filter.Germ.coe_lt.mp (deltaSupportRadius_pos U hΔ)
  have hinf := deltaSupportRadius_isInfinitesimal U hΔ
  rw [deltaSupportRadius_coe, isInfinitesimalReal_iff,
    U.coe_mem_monadSet_iff_tendsto_nhds] at hinf
  refine hpos.and ((hinf.eventually (Metric.ball_mem_nhds 0 hc)).mono fun i hi ↦ ?_)
  exact (le_abs_self _).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hi)

theorem eventually_mem_stdInnerApproxSet_of_nearstandard [NeZero d]
    (Ω : Opens (EucSpace d)) {ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)}
    (hΔ : IsNonstandardDelta U (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))))
    {c : ℝ} (hc : 0 < c) {x : I → EucSpace d}
    (hx : (x : StarEuc U d) ∈ nearstandardSet U (Ω : Set (EucSpace d))) :
    ∀ᶠ i in (U : Filter I), x i ∈ stdInnerApproxSet Ω (c * stdSupportRadius (ψ i)) := by
  have hpos_c : 0 < ((fun i ↦ c * stdSupportRadius (ψ i)) : StarReal U) := by
    change ((fun _ : I ↦ (0 : ℝ)) : StarReal U) <
      ((fun i ↦ c * stdSupportRadius (ψ i)) : StarReal U)
    rw [Filter.Germ.coe_lt]
    filter_upwards [Filter.Germ.coe_lt.mp (deltaSupportRadius_pos U hΔ)] with i hi
    exact mul_pos hc hi
  have hinf_c : IsInfinitesimalReal U ((fun i ↦ c * stdSupportRadius (ψ i)) : StarReal U) := by
    have hinf := deltaSupportRadius_isInfinitesimal U hΔ
    rw [deltaSupportRadius_coe, isInfinitesimalReal_iff,
      U.coe_mem_monadSet_iff_tendsto_nhds] at hinf
    rw [isInfinitesimalReal_iff, U.coe_mem_monadSet_iff_tendsto_nhds]
    simpa using hinf.const_mul c
  exact (mem_innerApproxSet_coe U Ω _ x).mp
    (nearstandardSet_subset_innerApproxSet U Ω hpos_c hinf_c hx)

private theorem eventually_compact_subset_stdInnerApproxSet_four [NeZero d]
    (Ω : Opens (EucSpace d)) {ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)}
    (hΔ : IsNonstandardDelta U (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))))
    {K : Set (EucSpace d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∀ᶠ i in (U : Filter I), K ⊆ stdInnerApproxSet Ω (4 * stdSupportRadius (ψ i)) := by
  by_contra hnot
  have hev : ∀ᶠ i in (U : Filter I),
      ∃ x : EucSpace d, x ∈ K ∧ x ∉ stdInnerApproxSet Ω (4 * stdSupportRadius (ψ i)) := by
    filter_upwards [(Ultrafilter.mem_or_compl_mem U _).resolve_left hnot] with i hi
    simpa [Set.not_subset] using hi
  rcases Filter.Eventually.exists hev with ⟨_, x₀, _, _⟩
  have : Nonempty (EucSpace d) := ⟨x₀⟩
  let g : I → EucSpace d := fun i ↦ Classical.epsilon
    (fun x : EucSpace d ↦ x ∈ K ∧ x ∉ stdInnerApproxSet Ω (4 * stdSupportRadius (ψ i)))
  have hgK : (g : StarEuc U d) ∈ U.starSet K :=
    (U.coe_mem_starSet g).mpr (hev.mono fun _ hi ↦ (Classical.epsilon_spec hi).1)
  have hg_in := eventually_mem_stdInnerApproxSet_of_nearstandard U Ω hΔ
    (by positivity : (0 : ℝ) < 4) (starSet_compact_subset_nearstandardSet U hK hKΩ hgK)
  have hfalse : ∀ᶠ _ : I in (U : Filter I), False := by
    filter_upwards [hev, hg_in] with i hi hgi; exact (Classical.epsilon_spec hi).2 hgi
  exact absurd (Filter.eventually_false_iff_eq_bot.mp hfalse) U.neBot.ne

/-- The translated reflected test function $y \mapsto \psi(x - y)$ on $\Omega$. -/
def translateReflectTest {Ω : Opens (EucSpace d)}
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) {x : EucSpace d}
    (hx : MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω) : 𝓓(Ω, ℂ) :=
  TauCeti.translateTestFunction
    (V := ⟨(· + x) ⁻¹' Ω, Ω.isOpen.preimage (continuous_add_const x)⟩) (mapsTo_preimage _ _)
    ⟨reflectTestFunction ψ, (reflectTestFunction ψ).contDiff,
      (reflectTestFunction ψ).hasCompactSupport, hx⟩

@[simp]
theorem translateReflectTest_apply {Ω : Opens (EucSpace d)}
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) {x : EucSpace d}
    (hx : MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω)
    (y : EucSpace d) : translateReflectTest ψ hx y = ψ (x - y) := by
  rw [translateReflectTest, TauCeti.translateTestFunction_apply]
  change reflectTestFunction ψ (y - x) = ψ (x - y); rw [reflectTestFunction_apply, neg_sub]

theorem stdDistConv_eq_complexPairing {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) {x : EucSpace d}
    (hx : MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω) :
    stdDistConv T ψ x = T.complexPairing (translateReflectTest ψ hx) := by
  rw [stdDistConv_def, Distribution.complexPairing_apply]
  congr 1
  · refine T.translatePairing_eq fun y ↦ ?_
    change (translateReflectTest ψ hx y).re = (reflectTestFunction ψ (y - x)).re
    rw [translateReflectTest_apply, reflectTestFunction_apply, neg_sub]
  · congr 1; refine T.translatePairing_eq fun y ↦ ?_
    change (translateReflectTest ψ hx y).im = (reflectTestFunction ψ (y - x)).im
    rw [translateReflectTest_apply, reflectTestFunction_apply, neg_sub]

/-! ### Section 5, Theorem 5.2(i): Derivatives, Pairing, Injectivity, Differential Subspace -/

private theorem fderiv_stdDistConv_apply {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) {x : EucSpace d}
    (hx : MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω) (j : Fin d) :
    fderiv ℝ (stdDistConv T ψ) x (EuclideanSpace.single j (1 : ℝ)) =
      stdDistConv (distPartialDeriv j T) ψ x := by
  let ρ_re := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM (reflectTestFunction ψ)
  let ρ_im := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM (reflectTestFunction ψ)
  have hx_re : MapsTo (· + x) (tsupport (ρ_re : EucSpace d → ℝ)) Ω :=
    fun z hz ↦ hx (tsupport_comp_subset Complex.reCLM.map_zero _ hz)
  have hx_im : MapsTo (· + x) (tsupport (ρ_im : EucSpace d → ℝ)) Ω :=
    fun z hz ↦ hx (tsupport_comp_subset Complex.imCLM.map_zero _ hz)
  have hd_re := T.differentiableAt_translatePairing ρ_re hx_re
  have hd_im := T.differentiableAt_translatePairing ρ_im hx_im
  have heq : stdDistConv T ψ = T.translatePairing ρ_re + Complex.I • T.translatePairing ρ_im := by
    ext y; simp [stdDistConv_def, ρ_re, ρ_im]
  rw [heq, fderiv_add hd_re (hd_im.const_smul Complex.I), fderiv_const_smul hd_im Complex.I,
    add_apply, smul_apply, smul_eq_mul,
    T.fderiv_translatePairing_apply ρ_re hx_re, T.fderiv_translatePairing_apply ρ_im hx_im,
    Distribution.lineDerivOp_eq_lineDerivCLM, stdDistConv_def, distPartialDeriv_def]

/-- Theorem 5.2(i): The distribution embedding
$\iota_\Omega : \mathcal{D}'(\Omega) \to \widehat{{}^*\mathcal{E}}(\Omega)$ commutes with
coordinate partial derivatives $\partial_j$. -/
theorem egorovPartialDeriv_distEmbedding [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (j : Fin d) (T : 𝓓'(Ω, ℂ)) :
    egorovPartialDeriv U j (distEmbedding U Ω Δ T) =
      distEmbedding U Ω Δ (distPartialDeriv j T) := by
  apply egorovAlgebra_ext U; intro ξ
  rw [egorovEval_distEmbedding U Ω hΔ (distPartialDeriv j T) ξ,
    distEmbedding_apply, egorovPartialDeriv_mk, egorovEval_mk]
  have hint := hΔ.integral_cont_eq (ContinuousMap.const (EucSpace d) (1 : ℂ))
  rcases ξ with ⟨ξ, hξ⟩
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ using Filter.Germ.inductionOn with | h x =>
    have hint_ev : ∀ᶠ i in (U : Filter I), (∫ y, (ψ i y : ℂ)) = 1 := by
      rw [starTestIntegralCont_coe] at hint
      filter_upwards [Filter.Germ.coe_eq.mp hint] with i hi; simpa using hi
    have hx8 := eventually_mem_stdInnerApproxSet_of_nearstandard U Ω hΔ
      (by positivity : (0 : ℝ) < 8) hξ
    have hr8 := eventually_stdSupportRadius_lt U hΔ (by positivity : (0 : ℝ) < 1 / 8)
    rw [starCutoffDistConvSmooth_def, starCutoffDistConv_coe, starTestToSmooth_coe,
      starSmoothPartialDeriv_coe, starSmoothEval_coe, starDistConvEval_coe, Filter.Germ.coe_eq]
    filter_upwards [hr8, hx8, hint_ev] with i ⟨hr₀, hr₁⟩ hxi8 hi_int
    have hball4 := ball_subset_stdInnerApproxSet_four_of_eight Ω hr₀ hr₁.le hxi8
    have hxi4 : x i ∈ stdInnerApproxSet Ω (4 * stdSupportRadius (ψ i)) :=
      hball4 (Metric.mem_ball_self hr₀)
    have hloc : (testToSmooth Ω (stdCutoffDistConv Ω T (ψ i))).extend =ᶠ[𝓝 (x i)]
        stdDistConv T (ψ i) := by
      filter_upwards [Metric.ball_mem_nhds (x i) hr₀] with z hz
      rw [testToSmooth_extend, stdCutoffDistConv_apply,
        stdCutoffPi_eq_integral_of_mem_four Ω hr₀ (by linarith) (hball4 hz), hi_int, one_mul]
    rw [SmoothMap.extend_apply_of_mem _ (stdInnerApproxSet_subset_open Ω _ hxi4),
      smoothPartialDeriv_apply_eq_fderiv, hloc.fderiv_eq]
    exact fderiv_stdDistConv_apply T (ψ i)
      (mapsTo_reflect_of_mem_stdInnerApproxSet_four Ω hr₀ hxi4) j

private theorem egorovPartialDeriv_pow_mk {Ω : Opens (EucSpace d)} (j : Fin d) (n : ℕ)
    (f : I → SmoothMap Ω ℂ) :
    ((egorovPartialDeriv U (Ω := Ω) j) ^ n) (mkEgorov U Ω (f : StarSmoothMap U Ω)) =
      mkEgorov U Ω
        (((fun i ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ n) (f i)) : StarSmoothMap U Ω)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih, egorovPartialDeriv_mk, starSmoothPartialDeriv_coe]

private theorem egorovFoldr_mk {Ω : Opens (EucSpace d)} (α : Fin d → ℕ) (L : List (Fin d))
    (f : I → SmoothMap Ω ℂ) :
    (L.foldr (fun j (acc : EgorovAlgebra U Ω →ₗ[StarComplex U] EgorovAlgebra U Ω) ↦
        ((egorovPartialDeriv U (Ω := Ω) j) ^ (α j)).comp acc) LinearMap.id)
      (mkEgorov U Ω (f : StarSmoothMap U Ω)) =
      mkEgorov U Ω (((fun i ↦ L.foldr
        (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp acc)
        LinearMap.id (f i)) : StarSmoothMap U Ω)) := by
  induction L with
  | nil => rfl
  | cons j L ih => simp only [List.foldr_cons, LinearMap.comp_apply, ih, egorovPartialDeriv_pow_mk]

theorem egorovMultiDeriv_eq_foldr {Ω : Opens (EucSpace d)} (α : Fin d → ℕ)
    (f : EgorovAlgebra U Ω) :
    egorovMultiDeriv U α f =
      (List.finRange d).foldr
        (fun j (acc : EgorovAlgebra U Ω →ₗ[StarComplex U] EgorovAlgebra U Ω) ↦
          ((egorovPartialDeriv U (Ω := Ω) j) ^ (α j)).comp acc)
        LinearMap.id f := by
  rcases mkEgorov_surjective U Ω f with ⟨g, rfl⟩
  induction g using Filter.Germ.inductionOn with | h g =>
    rw [egorovMultiDeriv_mk, starSmoothMultiDeriv_coe, egorovFoldr_mk]
    congr 2; funext i; rw [smoothMultiDeriv_def]

private theorem egorovPartialDeriv_pow_distEmbedding [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (j : Fin d) (n : ℕ) (T : 𝓓'(Ω, ℂ)) :
    ((egorovPartialDeriv U j) ^ n) (distEmbedding U Ω Δ T) =
      distEmbedding U Ω Δ (clmIterate (distPartialDeriv j) n T) := by
  induction n with
  | zero => simp [clmIterate_zero]
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih, clmIterate_succ,
      ContinuousLinearMap.comp_apply, egorovPartialDeriv_distEmbedding U Ω hΔ]

private theorem egorovFoldr_distEmbedding [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (α : Fin d → ℕ) (L : List (Fin d)) (T : 𝓓'(Ω, ℂ)) :
    (L.foldr (fun j (acc : EgorovAlgebra U Ω →ₗ[StarComplex U] EgorovAlgebra U Ω) ↦
        ((egorovPartialDeriv U (Ω := Ω) j) ^ (α j)).comp acc) LinearMap.id)
      (distEmbedding U Ω Δ T) =
      distEmbedding U Ω Δ
        (L.foldr (fun j acc ↦ (clmIterate (distPartialDeriv (Ω := Ω) j) (α j)).comp acc)
          (ContinuousLinearMap.id ℝ 𝓓'(Ω, ℂ)) T) := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih,
      egorovPartialDeriv_pow_distEmbedding U Ω hΔ]

/-- Theorem 5.2(i): The distribution embedding
$\iota_\Omega$ commutes with multi-index partial derivatives $\partial^\alpha$ on
$\mathcal{D}'(\Omega)$ for all $\alpha \in \mathbb{N}_0^d$. -/
theorem egorovMultiDeriv_distEmbedding [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (α : Fin d → ℕ) (T : 𝓓'(Ω, ℂ)) :
    egorovMultiDeriv U α (distEmbedding U Ω Δ T) =
      distEmbedding U Ω Δ (distMultiDeriv α T) := by
  rw [egorovMultiDeriv_eq_foldr, distMultiDeriv_def]
  exact egorovFoldr_distEmbedding U Ω hΔ α (List.finRange d) T

open scoped Pointwise in
private theorem integral_smul_translatePairing_comm {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    (θ : 𝓓(Ω, ℝ)) (ρ : 𝓓((⊤ : Opens (EucSpace d)), ℝ))
    (hθρ : ∀ y ∈ tsupport (θ : EucSpace d → ℝ),
      MapsTo (· + y) (tsupport (ρ : EucSpace d → ℝ)) Ω) :
    (∫ y, θ y • T.translatePairing ρ y) = ∫ z, ρ z • T.translatePairing θ z := by
  have htsupp : tsupport
      ((θ : EucSpace d → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ : EucSpace d → ℝ)) ⊆ Ω := by
    have hK : IsCompact (tsupport (θ : EucSpace d → ℝ) + tsupport (ρ : EucSpace d → ℝ)) :=
      θ.hasCompactSupport.isCompact.add ρ.hasCompactSupport.isCompact
    refine (closure_minimal ((support_convolution_subset _).trans
      (add_subset_add (subset_tsupport _) (subset_tsupport _))) hK.isClosed).trans ?_
    rintro _ ⟨y, hy, z, hz, rfl⟩; simpa [add_comm] using hθρ y hy hz
  let χ : 𝓓(Ω, ℝ) :=
    ⟨(θ : EucSpace d → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ : EucSpace d → ℝ),
      ρ.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        θ.continuous.locallyIntegrable ρ.contDiff,
      θ.hasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ) ρ.hasCompactSupport, htsupp⟩
  have h₁ : T χ = ∫ y, θ y • T.translatePairing ρ y :=
    T.apply_eq_integral_smul_translatePairing ρ
      (θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport)
      θ.hasCompactSupport hθρ rfl
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp
  have hχ_comm : ⇑χ =
      (ρ : EucSpace d → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (θ : EucSpace d → ℝ) := by
    change (θ : EucSpace d → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ : EucSpace d → ℝ) = _
    rw [← convolution_flip, hflip]
  have h₂ : T χ = ∫ z, ρ z • T.translatePairing θ z :=
    T.apply_eq_integral_smul_translatePairing θ
      (ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport)
      ρ.hasCompactSupport (fun z hz y hy ↦ by simpa [add_comm] using hθρ y hy hz) hχ_comm
  exact h₁.symm.trans h₂

private theorem integral_stdCutoffDistConv_mul_real_eq {Ω : Opens (EucSpace d)}
    (T : 𝓓'(Ω, ℂ)) {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)}
    (hr₀ : 0 < stdSupportRadius ψ) (hr₁ : stdSupportRadius ψ ≤ 1 / 4)
    (hint : (∫ y, (ψ y : ℂ)) = 1) (θ : 𝓓(Ω, ℝ))
    (hθ4 : tsupport (θ : EucSpace d → ℝ) ⊆ stdInnerApproxSet Ω (4 * stdSupportRadius ψ)) :
    (∫ x, (stdCutoffDistConv Ω T ψ x : ℂ) * (θ x : ℂ)) =
      ∫ z, (ψ (-z) : ℂ) * T.translatePairing θ z := by
  let ρ_re := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM (reflectTestFunction ψ)
  let ρ_im := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM (reflectTestFunction ψ)
  have hcut : (fun x : EucSpace d ↦ (stdCutoffDistConv Ω T ψ x : ℂ) * (θ x : ℂ)) =
      fun x ↦ θ x • T.translatePairing ρ_re x +
        Complex.I * (θ x • T.translatePairing ρ_im x) := by
    ext x; by_cases hx : x ∈ tsupport (θ : EucSpace d → ℝ)
    · rw [stdCutoffDistConv_apply, stdCutoffPi_eq_integral_of_mem_four Ω hr₀ hr₁ (hθ4 hx),
        hint, one_mul, stdDistConv_def]
      simp [ρ_re, ρ_im, Complex.real_smul, mul_add, mul_comm, mul_left_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hmaps_refl : ∀ y ∈ tsupport (θ : EucSpace d → ℝ),
      MapsTo (· + y) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω :=
    fun y hy ↦ mapsTo_reflect_of_mem_stdInnerApproxSet_four Ω hr₀ (hθ4 hy)
  have hmaps_re : ∀ y ∈ tsupport (θ : EucSpace d → ℝ),
      MapsTo (· + y) (tsupport (ρ_re : EucSpace d → ℝ)) Ω :=
    fun y hy z hz ↦ hmaps_refl y hy (tsupport_comp_subset Complex.reCLM.map_zero _ hz)
  have hmaps_im : ∀ y ∈ tsupport (θ : EucSpace d → ℝ),
      MapsTo (· + y) (tsupport (ρ_im : EucSpace d → ℝ)) Ω :=
    fun y hy z hz ↦ hmaps_refl y hy (tsupport_comp_subset Complex.imCLM.map_zero _ hz)
  have hint_re : Integrable (fun x ↦ θ x • T.translatePairing ρ_re x) volume :=
    ((ContinuousOn.smul θ.continuous.continuousOn
      ((T.contDiffOn_translatePairing ρ_re).continuousOn.mono hmaps_re)).integrableOn_compact
      θ.hasCompactSupport).integrable_of_forall_notMem_eq_zero fun _ hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_im : Integrable (fun x ↦ θ x • T.translatePairing ρ_im x) volume :=
    ((ContinuousOn.smul θ.continuous.continuousOn
      ((T.contDiffOn_translatePairing ρ_im).continuousOn.mono hmaps_im)).integrableOn_compact
      θ.hasCompactSupport).integrable_of_forall_notMem_eq_zero fun _ hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx]
  have hmaps_θ : ∀ z ∈ tsupport (reflectTestFunction ψ : EucSpace d → ℂ),
      MapsTo (· + z) (tsupport (θ : EucSpace d → ℝ)) Ω :=
    fun z hz y hy ↦ by simpa [add_comm] using hmaps_refl y hy hz
  have hint_z_re : Integrable (fun z ↦ ρ_re z • T.translatePairing θ z) volume :=
    ((ContinuousOn.smul ρ_re.continuous.continuousOn
      ((T.contDiffOn_translatePairing θ).continuousOn.mono
        (fun z hz ↦ hmaps_θ z (tsupport_comp_subset Complex.reCLM.map_zero _ hz))))
      |>.integrableOn_compact ρ_re.hasCompactSupport).integrable_of_forall_notMem_eq_zero
      fun _ hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  have hint_z_im : Integrable (fun z ↦ ρ_im z • T.translatePairing θ z) volume :=
    ((ContinuousOn.smul ρ_im.continuous.continuousOn
      ((T.contDiffOn_translatePairing θ).continuousOn.mono
        (fun z hz ↦ hmaps_θ z (tsupport_comp_subset Complex.imCLM.map_zero _ hz))))
      |>.integrableOn_compact ρ_im.hasCompactSupport).integrable_of_forall_notMem_eq_zero
      fun _ hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  rw [hcut, integral_add hint_re (hint_im.const_mul Complex.I), integral_const_mul,
    integral_smul_translatePairing_comm T θ ρ_re hmaps_re,
    integral_smul_translatePairing_comm T θ ρ_im hmaps_im,
    ← integral_const_mul, ← integral_add hint_z_re (hint_z_im.const_mul Complex.I)]
  congr 1; ext z
  have hre : ρ_re z = (ψ (-z)).re := by
    change (reflectTestFunction ψ z).re = (ψ (-z)).re; rw [reflectTestFunction_apply]
  have him : ρ_im z = (ψ (-z)).im := by
    change (reflectTestFunction ψ z).im = (ψ (-z)).im; rw [reflectTestFunction_apply]
  calc ρ_re z • T.translatePairing θ z + Complex.I * (ρ_im z • T.translatePairing θ z)
      = ((ψ (-z)).re + (ψ (-z)).im * Complex.I) * T.translatePairing θ z := by
        rw [hre, him, Complex.real_smul, Complex.real_smul]; ring
    _ = (ψ (-z) : ℂ) * T.translatePairing θ z := by rw [Complex.re_add_im]

private theorem egorovPairing_distEmbedding_ofReal [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (T : 𝓓'(Ω, ℂ)) (θ : 𝓓(Ω, ℝ)) :
    egorovPairing U (distEmbedding U Ω Δ T)
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM θ) =
      (T θ : StarComplex U) := by
  let U_θ : Set (EucSpace d) :=
    {z : EucSpace d | MapsTo (· + z) (tsupport (θ : EucSpace d → ℝ)) Ω}
  have hU_open : IsOpen U_θ := θ.hasCompactSupport.isCompact.isOpen_setOf_mapsTo_add Ω.isOpen
  have h0_mem : (0 : EucSpace d) ∈ U_θ := fun y hy ↦ by simpa using θ.tsupport_subset hy
  rcases Metric.isOpen_iff.mp hU_open 0 h0_mem with ⟨δ, hδ, hball⟩
  let b : ContDiffBump (0 : EucSpace d) := ⟨δ / 3, 2 * δ / 3, by positivity, by linarith⟩
  have hb_supp : tsupport (b : EucSpace d → ℝ) ⊆ U_θ := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change 2 * δ / 3 < δ; linarith)).trans hball
  have hΦ_cont : Continuous (fun z : EucSpace d ↦ (b z : ℂ) * T.translatePairing θ z) := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z ∈ tsupport (b : EucSpace d → ℝ)
    · exact (Complex.ofRealCLM.continuous.comp b.continuous).continuousAt.mul
        ((T.contDiffOn_translatePairing θ).continuousOn.continuousAt
          (hU_open.mem_nhds (hb_supp hz)))
    · refine (continuousAt_const : ContinuousAt (fun _ : EucSpace d ↦ (0 : ℂ)) z)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (b : EucSpace d → ℝ)).isOpen_compl.mem_nhds hz] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  let Φ : C(EucSpace d, ℂ) := ⟨fun z ↦ (b z : ℂ) * T.translatePairing θ z, hΦ_cont⟩
  have hΦ0 : Φ 0 = T θ := by
    change (b 0 : ℂ) * T.translatePairing θ 0 = T θ
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
      Complex.ofReal_one, one_mul]
    exact T.translatePairing_eq (φ := θ) (by simp)
  have hint1 := hΔ.integral_cont_eq (ContinuousMap.const (EucSpace d) (1 : ℂ))
  have hintΦ := hΔ.integral_cont_neg_eq Φ
  rw [hΦ0] at hintΦ; rw [← hintΦ, distEmbedding_apply, egorovPairing_mk]
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    have hint1_ev : ∀ᶠ i in (U : Filter I), (∫ y, (ψ i y : ℂ)) = 1 := by
      rw [starTestIntegralCont_coe] at hint1
      filter_upwards [Filter.Germ.coe_eq.mp hint1] with i hi; simpa using hi
    have hK4 := eventually_compact_subset_stdInnerApproxSet_four U Ω hΔ
      θ.hasCompactSupport θ.tsupport_subset
    have hr := eventually_stdSupportRadius_lt U hΔ (c := min (1 / 4) (δ / 3))
      (lt_min (by positivity) (by positivity))
    rw [starCutoffDistConvSmooth_def, starCutoffDistConv_coe, starTestToSmooth_coe,
      starSmoothPairing_coe, starTestIntegralContNeg_coe, Filter.Germ.coe_eq]
    filter_upwards [hr, hK4, hint1_ev] with i ⟨hr₀, hri⟩ hθ4 hi_int
    have hr₁ : stdSupportRadius (ψ i) ≤ 1 / 4 := hri.le.trans (min_le_left _ _)
    have hrδ : stdSupportRadius (ψ i) < δ / 3 := hri.trans_le (min_le_right _ _)
    have heq_ext : (fun x : EucSpace d ↦
        (testToSmooth Ω (stdCutoffDistConv Ω T (ψ i))).extend x *
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM θ x)) =
        fun x ↦ (stdCutoffDistConv Ω T (ψ i) x : ℂ) * (θ x : ℂ) := by
      ext x; rw [testToSmooth_extend]; rfl
    rw [heq_ext, integral_stdCutoffDistConv_mul_real_eq T hr₀ hr₁ hi_int θ hθ4]
    congr 1; ext z
    by_cases hψz : ψ i (-z) = 0
    · simp [hψz]
    · have hz_norm : ‖z‖ ≤ δ / 3 := by
        rw [← norm_neg]; exact (norm_le_stdSupportRadius hψz).trans hrδ.le
      have hbz : b z = 1 := b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hz_norm)
      simp [Φ, hbz]

/-- Theorem 5.2(i): The distribution embedding
$\iota_\Omega$ preserves the pairing with test functions:
$\langle \iota_\Omega(T), \varphi \rangle = \langle T, \varphi \rangle$ for all
$T \in \mathcal{D}'(\Omega)$ and $\varphi \in \mathcal{D}(\Omega)$. -/
theorem egorovPairing_distEmbedding [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    egorovPairing U (distEmbedding U Ω Δ T) φ = (T.complexPairing φ : StarComplex U) := by
  let φ_re : 𝓓(Ω, ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ
  let φ_im : 𝓓(Ω, ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ
  let φ_reC : 𝓓(Ω, ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ_re
  let φ_imC : 𝓓(Ω, ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ_im
  have hlin : egorovPairing U (distEmbedding U Ω Δ T) φ =
      egorovPairing U (distEmbedding U Ω Δ T) φ_reC +
        (Complex.I : StarComplex U) * egorovPairing U (distEmbedding U Ω Δ T) φ_imC := by
    rw [distEmbedding_apply, egorovPairing_mk, egorovPairing_mk, egorovPairing_mk]
    induction Δ using Filter.Germ.inductionOn with | h ψ =>
      rw [starCutoffDistConvSmooth_def, starCutoffDistConv_coe, starTestToSmooth_coe,
        starSmoothPairing_coe, starSmoothPairing_coe, starSmoothPairing_coe]
      change ((fun i ↦ ∫ x, (testToSmooth Ω (stdCutoffDistConv Ω T (ψ i))).extend x * φ x) :
          StarComplex U) =
        ((fun i ↦ (∫ x, (testToSmooth Ω (stdCutoffDistConv Ω T (ψ i))).extend x * φ_reC x) +
          Complex.I * (∫ x, (testToSmooth Ω (stdCutoffDistConv Ω T (ψ i))).extend x * φ_imC x)) :
          StarComplex U)
      congr 1; funext i
      let g : 𝓓(Ω, ℂ) := stdCutoffDistConv Ω T (ψ i)
      have hre_int : Integrable (fun x ↦ (g x : ℂ) * φ_reC x) volume :=
        (g.continuous.mul φ_reC.continuous).integrable_of_hasCompactSupport
          g.hasCompactSupport.mul_right
      have him_int : Integrable (fun x ↦ (g x : ℂ) * φ_imC x) volume :=
        (g.continuous.mul φ_imC.continuous).integrable_of_hasCompactSupport
          g.hasCompactSupport.mul_right
      have hdecomp : (fun x ↦ (testToSmooth Ω g).extend x * φ x) =
          fun x ↦ (g x : ℂ) * φ_reC x + Complex.I * ((g x : ℂ) * φ_imC x) := by
        ext x; rw [testToSmooth_extend]
        have hφx : φ x = φ_reC x + φ_imC x * Complex.I := (Complex.re_add_im (φ x)).symm
        rw [hφx]; ring
      rw [hdecomp, integral_add hre_int (him_int.const_mul Complex.I),
        integral_const_mul Complex.I]
      simp only [g, testToSmooth_extend]
  rw [hlin, egorovPairing_distEmbedding_ofReal U Ω hΔ T φ_re,
    egorovPairing_distEmbedding_ofReal U Ω hΔ T φ_im, Distribution.complexPairing_apply]
  rfl

/-- Theorem 5.2(i): The distribution embedding
$\iota_\Omega : \mathcal{D}'(\Omega) \to \widehat{{}^*\mathcal{E}}(\Omega)$ is injective. -/
theorem distEmbedding_injective [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    Function.Injective (distEmbedding U Ω Δ) := by
  intro T₁ T₂ hT; ext φ
  have hpair := congr_arg
    (fun g ↦ egorovPairing U g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)) hT
  rw [egorovPairing_distEmbedding_ofReal U Ω hΔ T₁ φ,
    egorovPairing_distEmbedding_ofReal U Ω hΔ T₂ φ] at hpair
  rcases (Filter.Germ.coe_eq.mp hpair).exists with ⟨_, h⟩; exact h

/-- Theorem 5.2(i): The image
$\iota_\Omega[\mathcal{D}'(\Omega)]$ as a $\mathbb{C}$-vector subspace of
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def distEmbeddingRange (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : Submodule ℂ (EgorovAlgebra U Ω) :=
  LinearMap.range (distEmbedding U Ω Δ)

theorem distEmbeddingRange_def (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    distEmbeddingRange U Ω Δ = LinearMap.range (distEmbedding U Ω Δ) := by rfl

@[simp]
theorem mem_distEmbeddingRange_iff {Ω : Opens (EucSpace d)}
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} {g : EgorovAlgebra U Ω} :
    g ∈ distEmbeddingRange U Ω Δ ↔ ∃ T : 𝓓'(Ω, ℂ), distEmbedding U Ω Δ T = g := Iff.rfl

/-- Theorem 5.2(i): $\iota_\Omega[\mathcal{D}'(\Omega)]$ is stable under coordinate partial
derivatives $\partial_j$. -/
theorem egorovPartialDeriv_mem_distEmbeddingRange [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (j : Fin d) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingRange U Ω Δ) :
    egorovPartialDeriv U j g ∈ distEmbeddingRange U Ω Δ := by
  rcases hg with ⟨T, rfl⟩
  exact ⟨distPartialDeriv j T, (egorovPartialDeriv_distEmbedding U Ω hΔ j T).symm⟩

/-- Theorem 5.2(i): $\iota_\Omega[\mathcal{D}'(\Omega)]$ is stable under multi-index partial
derivatives $\partial^\alpha$, making it a differential $\mathbb{C}$-vector subspace of
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem egorovMultiDeriv_mem_distEmbeddingRange [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (α : Fin d → ℕ) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingRange U Ω Δ) :
    egorovMultiDeriv U α g ∈ distEmbeddingRange U Ω Δ := by
  rcases hg with ⟨T, rfl⟩
  exact ⟨distMultiDeriv α T, (egorovMultiDeriv_distEmbedding U Ω hΔ α T).symm⟩

/-! ### Section 5, Theorem 5.2(ii): Classical Function Subspaces and Weak Equality -/

theorem locallyIntegrableOn_extend_smooth {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) :
    LocallyIntegrableOn f.extend Ω volume :=
  f.contDiffOn_extend.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet

theorem continuousOn_extend_cont {Ω : Opens (EucSpace d)} (f : C(Ω, ℂ)) :
    ContinuousOn (Function.extend Subtype.val f 0) Ω := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Ω : Set (EucSpace d)).domRestrict (Function.extend Subtype.val f 0) = f := by
    ext x; exact Subtype.val_injective.extend_apply f 0 x
  rw [heq]; exact f.continuous

theorem locallyIntegrableOn_extend_cont {Ω : Opens (EucSpace d)} (f : C(Ω, ℂ)) :
    LocallyIntegrableOn (Function.extend Subtype.val f 0) Ω volume :=
  (continuousOn_extend_cont f).locallyIntegrableOn Ω.isOpen.measurableSet

theorem schwartzEmbedding_smul_complex {Ω : Opens (EucSpace d)} (c : ℂ) {f : EucSpace d → ℂ}
    (hf : LocallyIntegrableOn f Ω volume) :
    schwartzEmbedding Ω (c • f) = c • schwartzEmbedding Ω f := by
  ext φ
  rw [schwartzEmbedding_def, Distribution.ofFun_apply (hf.smul c), smul_apply,
    schwartzEmbedding_def, Distribution.ofFun_apply hf, ← integral_smul]
  congr 1; ext x; exact smul_comm (φ x) c (f x)

/-- The $\mathbb{C}$-vector space $\mathcal{L}_{\mathrm{loc}}(\Omega)$ of functions on
$\mathbb{R}^d$ that are locally integrable on $\Omega$. -/
def locallyIntegrableSubmodule (Ω : Opens (EucSpace d)) : Submodule ℂ (EucSpace d → ℂ) where
  carrier := {f : EucSpace d → ℂ | LocallyIntegrableOn f Ω volume}
  add_mem' hf hg := hf.add hg
  zero_mem' := locallyIntegrableOn_zero
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_locallyIntegrableSubmodule_iff {Ω : Opens (EucSpace d)} {f : EucSpace d → ℂ} :
    f ∈ locallyIntegrableSubmodule Ω ↔ LocallyIntegrableOn f Ω volume := Iff.rfl

/-- The Schwartz embedding $\mathcal{S}_\Omega : \mathcal{L}_{\mathrm{loc}}(\Omega) \to
\mathcal{D}'(\Omega)$ as a $\mathbb{C}$-linear map. -/
def schwartzEmbeddingLocLinearMap (Ω : Opens (EucSpace d)) :
    locallyIntegrableSubmodule Ω →ₗ[ℂ] 𝓓'(Ω, ℂ) where
  toFun f := schwartzEmbedding Ω f.1
  map_add' f g := by
    change schwartzEmbedding Ω (f.1 + g.1) = schwartzEmbedding Ω f.1 + schwartzEmbedding Ω g.1
    rw [schwartzEmbedding_def, schwartzEmbedding_def, schwartzEmbedding_def]
    exact Distribution.ofFun_add f.2 g.2
  map_smul' c f := schwartzEmbedding_smul_complex c f.2

@[simp]
theorem schwartzEmbeddingLocLinearMap_apply (Ω : Opens (EucSpace d))
    (f : locallyIntegrableSubmodule Ω) :
    schwartzEmbeddingLocLinearMap Ω f = schwartzEmbedding Ω f.1 := by rfl

/-- The Schwartz embedding $\mathcal{S}_\Omega : \mathcal{E}(\Omega) \to \mathcal{D}'(\Omega)$
as a $\mathbb{C}$-linear map. -/
def schwartzEmbeddingSmoothLinearMap (Ω : Opens (EucSpace d)) :
    SmoothMap Ω ℂ →ₗ[ℂ] 𝓓'(Ω, ℂ) where
  toFun := schwartzEmbeddingSmooth Ω
  map_add' f g := by
    simp only [schwartzEmbeddingSmooth_def, SmoothMap.extend_add, schwartzEmbedding_def]
    exact Distribution.ofFun_add (locallyIntegrableOn_extend_smooth f)
      (locallyIntegrableOn_extend_smooth g)
  map_smul' c f := by
    simp only [RingHom.id_apply, schwartzEmbeddingSmooth_def, SmoothMap.extend_smul]
    exact schwartzEmbedding_smul_complex c (locallyIntegrableOn_extend_smooth f)

@[simp]
theorem schwartzEmbeddingSmoothLinearMap_apply (Ω : Opens (EucSpace d)) (f : SmoothMap Ω ℂ) :
    schwartzEmbeddingSmoothLinearMap Ω f = schwartzEmbeddingSmooth Ω f := by rfl

/-- The Schwartz embedding $\mathcal{S}_\Omega : \mathcal{C}(\Omega) \to \mathcal{D}'(\Omega)$
as a $\mathbb{C}$-linear map. -/
def schwartzEmbeddingContLinearMap (Ω : Opens (EucSpace d)) :
    C(Ω, ℂ) →ₗ[ℂ] 𝓓'(Ω, ℂ) where
  toFun := schwartzEmbeddingCont Ω
  map_add' f g := by
    have hext : Function.extend Subtype.val (f + g) (0 : EucSpace d → ℂ) =
        Function.extend Subtype.val f 0 + Function.extend Subtype.val g 0 := by
      ext x; by_cases hx : x ∈ Ω
      · let y : Ω := ⟨x, hx⟩
        change Function.extend Subtype.val (f + g) (0 : EucSpace d → ℂ) y.1 =
          Function.extend Subtype.val f 0 y.1 + Function.extend Subtype.val g 0 y.1
        simp
      · have hnot : ¬ ∃ y : Ω, y.1 = x := fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)
        simp [Function.extend_apply' _ _ _ hnot]
    simp only [schwartzEmbeddingCont_def, hext, schwartzEmbedding_def]
    exact Distribution.ofFun_add (locallyIntegrableOn_extend_cont f)
      (locallyIntegrableOn_extend_cont g)
  map_smul' c f := by
    have hext : Function.extend Subtype.val (c • f) (0 : EucSpace d → ℂ) =
        c • Function.extend Subtype.val f 0 := by
      ext x; by_cases hx : x ∈ Ω
      · let y : Ω := ⟨x, hx⟩
        change Function.extend Subtype.val (c • f) (0 : EucSpace d → ℂ) y.1 =
          c * Function.extend Subtype.val f 0 y.1
        simp
      · have hnot : ¬ ∃ y : Ω, y.1 = x := fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)
        simp [Function.extend_apply' _ _ _ hnot]
    simp only [RingHom.id_apply, schwartzEmbeddingCont_def, hext]
    exact schwartzEmbedding_smul_complex c (locallyIntegrableOn_extend_cont f)

@[simp]
theorem schwartzEmbeddingContLinearMap_apply (Ω : Opens (EucSpace d)) (f : C(Ω, ℂ)) :
    schwartzEmbeddingContLinearMap Ω f = schwartzEmbeddingCont Ω f := by rfl

/-- The Schwartz embedding $\mathcal{S}_\Omega : \mathcal{D}(\Omega) \to \mathcal{D}'(\Omega)$
as a $\mathbb{C}$-linear map. -/
def schwartzEmbeddingTest (Ω : Opens (EucSpace d)) : 𝓓(Ω, ℂ) →ₗ[ℂ] 𝓓'(Ω, ℂ) :=
  (schwartzEmbeddingSmoothLinearMap Ω).comp (testToSmooth Ω)

@[simp]
theorem schwartzEmbeddingTest_apply (Ω : Opens (EucSpace d)) (φ : 𝓓(Ω, ℂ)) :
    schwartzEmbeddingTest Ω φ = schwartzEmbeddingSmooth Ω (testToSmooth Ω φ) := by rfl

/-- Theorem 5.2(ii): The $\mathbb{C}$-vector subspace
$(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{D}(\Omega)] \subseteq
\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def distEmbeddingTestRange (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : Submodule ℂ (EgorovAlgebra U Ω) :=
  LinearMap.range ((distEmbedding U Ω Δ).comp (schwartzEmbeddingTest Ω))

@[simp]
theorem mem_distEmbeddingTestRange_iff {Ω : Opens (EucSpace d)}
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} {g : EgorovAlgebra U Ω} :
    g ∈ distEmbeddingTestRange U Ω Δ ↔
      ∃ φ : 𝓓(Ω, ℂ), distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (testToSmooth Ω φ)) = g := by
  simp [distEmbeddingTestRange]

/-- Theorem 5.2(ii): The $\mathbb{C}$-vector subspace
$(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{E}(\Omega)] \subseteq
\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def distEmbeddingSmoothRange (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : Submodule ℂ (EgorovAlgebra U Ω) :=
  LinearMap.range ((distEmbedding U Ω Δ).comp (schwartzEmbeddingSmoothLinearMap Ω))

@[simp]
theorem mem_distEmbeddingSmoothRange_iff {Ω : Opens (EucSpace d)}
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} {g : EgorovAlgebra U Ω} :
    g ∈ distEmbeddingSmoothRange U Ω Δ ↔
      ∃ f : SmoothMap Ω ℂ, distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f) = g := by
  simp [distEmbeddingSmoothRange]

/-- Theorem 5.2(ii): The $\mathbb{C}$-vector subspace
$(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{C}(\Omega)] \subseteq
\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def distEmbeddingContRange (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : Submodule ℂ (EgorovAlgebra U Ω) :=
  LinearMap.range ((distEmbedding U Ω Δ).comp (schwartzEmbeddingContLinearMap Ω))

@[simp]
theorem mem_distEmbeddingContRange_iff {Ω : Opens (EucSpace d)}
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} {g : EgorovAlgebra U Ω} :
    g ∈ distEmbeddingContRange U Ω Δ ↔
      ∃ f : C(Ω, ℂ), distEmbedding U Ω Δ (schwartzEmbeddingCont Ω f) = g := by
  simp [distEmbeddingContRange]

/-- Theorem 5.2(ii): The $\mathbb{C}$-vector subspace
$(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{L}_{\mathrm{loc}}(\Omega)] \subseteq
\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def distEmbeddingLocRange (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : Submodule ℂ (EgorovAlgebra U Ω) :=
  LinearMap.range ((distEmbedding U Ω Δ).comp (schwartzEmbeddingLocLinearMap Ω))

@[simp]
theorem mem_distEmbeddingLocRange_iff {Ω : Opens (EucSpace d)}
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} {g : EgorovAlgebra U Ω} :
    g ∈ distEmbeddingLocRange U Ω Δ ↔
      ∃ f : locallyIntegrableSubmodule Ω,
        distEmbedding U Ω Δ (schwartzEmbedding Ω f.1) = g := by
  simp [distEmbeddingLocRange]


end Papers.arxiv_2403_07206

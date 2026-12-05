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

public import Papers.arxiv_2403_07206.ExamplesAndMultiplication
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Order.Filter.FilterProduct

/-!
# Section 5, Example 5.3(4): Coordinate-Axis Restriction of $\widehat{\Delta}_d$

This module formalizes Section 5, Example 5.3(4) of Todor D. Todorov,
*Non-Standard Version of Egorov Algebra of Generalized Functions* (`arXiv:2403.07206v1`):

1. **Axis restriction maps**: `axisEmbed`, `smoothRestrictAxis`, `starSmoothRestrictAxis`,
   `egorovRestrictAxis`, `stdTestRestrictAxis`, and `starTestRestrictAxis`.
2. **Unconditional $d = 1$ case**: `egorovRestrictAxis_hatDelta_eq_one_dim` and
   `weaklyEqual_egorovRestrictAxis_hatDelta_dim_one`.
3. **Counterexample for $d \ge 2$**:
   `exists_isNonstandardDelta_not_weaklyEqual_egorovRestrictAxis` constructs, for every $d \ge 2$,
   a non-standard delta-function $\Delta_d$ satisfying Lemma 4.1 whose coordinate-axis restriction
   `egorovRestrictAxis U n (hatDelta U Δ_d)` vanishes identically and therefore fails weak equality
   with any 1D $\widehat{\Delta}_1$.
4. **Simultaneous axis-normalized existence & sharp repair ($d \ge 1$)**:
   `exists_isNonstandardDelta_forall_axis` (and `exists_isNonstandardDelta_forall_axis_witness`)
   shows that a saturated ultrapower in any dimension $d \ge 1$ contains a non-standard
   delta-function $\Delta_d$ whose slices along *all* coordinate axes are 1D non-standard
   delta-functions, satisfying the sharp theorem `weaklyEqual_egorovRestrictAxis_hatDelta`.
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions Papers.arxiv_2403_07206

universe u
variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Coordinate-Axis Embedding and Restriction Maps -/

/-- Example 5.3(4):
The coordinate axis embedding $t \mapsto t_0 e_n$ from $\mathbb{R}^1$ into $\mathbb{R}^d$. -/
def axisEmbed (n : Fin d) : EucSpace 1 →L[ℝ] EucSpace d :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 1)) (EuclideanSpace.single n (1 : ℝ))

@[simp]
theorem axisEmbed_apply (n : Fin d) (t : EucSpace 1) (j : Fin d) :
    axisEmbed n t j = if j = n then t 0 else 0 := by
  change t 0 * (EuclideanSpace.single n (1 : ℝ) j) = _
  by_cases hj : j = n
  · subst hj; simp
  · simp [hj]

@[simp]
theorem norm_axisEmbed (n : Fin d) (t : EucSpace 1) :
    ‖axisEmbed n t‖ = ‖t‖ := by
  have ht : t = t 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i; fin_cases i; simp
  calc ‖axisEmbed n t‖
      = ‖t 0 • (EuclideanSpace.single n (1 : ℝ) : EucSpace d)‖ := rfl
    _ = |t 0| * ‖(EuclideanSpace.single n (1 : ℝ) : EucSpace d)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ = |t 0| * ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EucSpace 1)‖ := by
        rw [PiLp.norm_single, PiLp.norm_single]
    _ = ‖t‖ := by rw [← Real.norm_eq_abs, ← norm_smul, ← ht]

theorem axisEmbed_mem_nearstandardSet (n : Fin d)
    {η : StarEuc U 1} (hη : η ∈ nearstandardSet U ((⊤ : Opens (EucSpace 1)) : Set (EucSpace 1))) :
    Filter.Germ.map (axisEmbed n) η ∈
      nearstandardSet U ((⊤ : Opens (EucSpace d)) : Set (EucSpace d)) := by
  rcases (mem_nearstandardSet_iff U).mp hη with ⟨t, _, hmon⟩
  exact (mem_nearstandardSet_iff U).mpr ⟨axisEmbed n t, Set.mem_univ _,
    (axisEmbed n).continuous.continuousAt.map_mem_monadSet U hmon⟩

/-- Restriction of smooth functions $\mathcal{E}(\mathbb{R}^d) \to \mathcal{E}(\mathbb{R}^1)$ along
the $n$-th coordinate axis $\mathrm{span}(e_n) \simeq \mathbb{R}$. -/
def smoothRestrictAxis (n : Fin d) :
    SmoothMap (⊤ : Opens (EucSpace d)) ℂ →ₐ[ℂ] SmoothMap (⊤ : Opens (EucSpace 1)) ℂ where
  toFun := SmoothMap.compCLM ℂ (axisEmbed n) (axisEmbed n).contDiff.contDiffOn (mapsTo_univ _ _)
  map_one' := by ext t; simp [SmoothMap.compCLM_apply]
  map_mul' f g := by ext t; simp [SmoothMap.compCLM_apply]
  map_zero' := by ext t; simp
  map_add' f g := by ext t; simp [SmoothMap.compCLM_apply]
  commutes' c := by ext t; simp [SmoothMap.compCLM_apply, SmoothMap.algebraMap_apply]

@[simp]
theorem smoothRestrictAxis_apply (n : Fin d) (f : SmoothMap (⊤ : Opens (EucSpace d)) ℂ)
    (t : (⊤ : Opens (EucSpace 1))) :
    smoothRestrictAxis n f t = f ⟨axisEmbed n t.1, Set.mem_univ _⟩ := by
  rw [smoothRestrictAxis, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    SmoothMap.compCLM_apply]

/-- Internal restriction ${}^*\mathcal{E}(\mathbb{R}^d) \to {}^*\mathcal{E}(\mathbb{R}^1)$ along
the $n$-th coordinate axis. -/
def starSmoothRestrictAxis (n : Fin d) :
    StarSmoothMap U (⊤ : Opens (EucSpace d)) →ₐ[StarComplex U]
      StarSmoothMap U (⊤ : Opens (EucSpace 1)) where
  toFun := Filter.Germ.map (smoothRestrictAxis n)
  map_one' := by
    change Filter.Germ.map (smoothRestrictAxis n)
        ((fun _ : I ↦ (1 : SmoothMap (⊤ : Opens (EucSpace d)) ℂ)) : StarSmoothMap U ⊤) =
      ((fun _ : I ↦ (1 : SmoothMap (⊤ : Opens (EucSpace 1)) ℂ)) : StarSmoothMap U ⊤)
    exact congr_arg Filter.Germ.ofFun (funext fun _ ↦ map_one (smoothRestrictAxis n))
  map_mul' f g := by
    induction f using Filter.Germ.inductionOn with | h f =>
    induction g using Filter.Germ.inductionOn with | h g =>
      exact congr_arg Filter.Germ.ofFun (funext fun i ↦ map_mul (smoothRestrictAxis n) _ _)
  map_zero' := by
    change Filter.Germ.map (smoothRestrictAxis n)
        ((fun _ : I ↦ (0 : SmoothMap (⊤ : Opens (EucSpace d)) ℂ)) : StarSmoothMap U ⊤) =
      ((fun _ : I ↦ (0 : SmoothMap (⊤ : Opens (EucSpace 1)) ℂ)) : StarSmoothMap U ⊤)
    exact congr_arg Filter.Germ.ofFun (funext fun _ ↦ map_zero (smoothRestrictAxis n))
  map_add' f g := by
    induction f using Filter.Germ.inductionOn with | h f =>
    induction g using Filter.Germ.inductionOn with | h g =>
      exact congr_arg Filter.Germ.ofFun (funext fun i ↦ map_add (smoothRestrictAxis n) _ _)
  commutes' c := by
    induction c using Filter.Germ.inductionOn with | h c =>
      exact congr_arg Filter.Germ.ofFun (funext fun i ↦ (smoothRestrictAxis n).commutes (c i))

@[simp]
theorem starSmoothRestrictAxis_coe (n : Fin d)
    (f : I → SmoothMap (⊤ : Opens (EucSpace d)) ℂ) :
    starSmoothRestrictAxis U n (f : StarSmoothMap U ⊤) =
      ((fun i ↦ smoothRestrictAxis n (f i)) : StarSmoothMap U ⊤) := by
  rw [starSmoothRestrictAxis, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Filter.Germ.map_coe]; rfl

theorem starSmoothRestrictAxis_mem_negligibleIdeal (n : Fin d)
    {f : StarSmoothMap U (⊤ : Opens (EucSpace d))}
    (hf : f ∈ negligibleIdeal U (⊤ : Opens (EucSpace d))) :
    starSmoothRestrictAxis U n f ∈ negligibleIdeal U (⊤ : Opens (EucSpace 1)) := by
  rw [mem_negligibleIdeal_iff] at hf ⊢
  intro η hη
  have hval : starSmoothEval U (starSmoothRestrictAxis U n f) η =
      starSmoothEval U f (Filter.Germ.map (axisEmbed n) η) := by
    induction f using Filter.Germ.inductionOn with | h f =>
    induction η using Filter.Germ.inductionOn with | h t =>
      rw [starSmoothRestrictAxis_coe, starSmoothEval_coe, Filter.Germ.map_coe, starSmoothEval_coe]
      refine congr_arg Filter.Germ.ofFun (funext fun i ↦ ?_)
      have hti : t i ∈ (⊤ : Opens (EucSpace 1)) := Set.mem_univ (t i)
      have haxi : axisEmbed n (t i) ∈ (⊤ : Opens (EucSpace d)) := Set.mem_univ _
      rw [SmoothMap.extend_apply_of_mem _ hti, smoothRestrictAxis_apply]
      exact (SmoothMap.extend_apply_of_mem (f i) haxi).symm
  rw [hval]
  exact hf (Filter.Germ.map (axisEmbed n) η) (axisEmbed_mem_nearstandardSet U n hη)

/-- Example 5.3(4):
Restriction homomorphism $\widehat{{}^*\mathcal{E}}(\mathbb{R}^d) \to
\widehat{{}^*\mathcal{E}}(\mathbb{R}^1)$ to the $n$-th coordinate axis
$\mathrm{span}(e_n) \simeq \mathbb{R}$. -/
def egorovRestrictAxis (n : Fin d) :
    EgorovAlgebra U (⊤ : Opens (EucSpace d)) →ₐ[StarComplex U]
      EgorovAlgebra U (⊤ : Opens (EucSpace 1)) :=
  Ideal.Quotient.liftₐ (negligibleIdeal U (⊤ : Opens (EucSpace d)))
    ((mkEgorov U ⊤).comp (starSmoothRestrictAxis U n))
    (fun _ hf ↦ (mkEgorov_eq_zero_iff U).mpr
      (starSmoothRestrictAxis_mem_negligibleIdeal U n hf))

@[simp]
theorem egorovRestrictAxis_mk (n : Fin d) (f : StarSmoothMap U (⊤ : Opens (EucSpace d))) :
    egorovRestrictAxis U n (mkEgorov U ⊤ f) =
      mkEgorov U ⊤ (starSmoothRestrictAxis U n f) := by
  rw [egorovRestrictAxis, mkEgorov_def]; rfl

/-- Restriction of a test function $\psi \in \mathcal{D}(\mathbb{R}^d, \mathbb{C})$ to the $n$-th
coordinate axis $\mathrm{span}(e_n) \simeq \mathbb{R}$. -/
def stdTestRestrictAxis (n : Fin d) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    𝓓((⊤ : Opens (EucSpace 1)), ℂ) :=
  ⟨fun t ↦ ψ (axisEmbed n t),
    ψ.contDiff.comp (axisEmbed n).contDiff,
    by
      rcases ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0 with ⟨R, hR⟩
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun t ht ↦ ?_
      have haxis : axisEmbed n t ∈ tsupport (ψ : EucSpace d → ℂ) := subset_tsupport _ ht
      have hdist := hR haxis
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_axisEmbed] using hdist,
    subset_univ _⟩

@[simp]
theorem stdTestRestrictAxis_apply (n : Fin d) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ))
    (t : EucSpace 1) : stdTestRestrictAxis n ψ t = ψ (axisEmbed n t) := by rfl

/-- Internal restriction of a non-standard test function $\Delta_d \in
{}^*\mathcal{D}(\mathbb{R}^d)$ to the $n$-th coordinate axis $\mathrm{span}(e_n) \simeq
\mathbb{R}$. -/
def starTestRestrictAxis (n : Fin d)
    (Δ_d : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    StarTestFunction U (⊤ : Opens (EucSpace 1)) :=
  Filter.Germ.map (stdTestRestrictAxis n) Δ_d

@[simp]
theorem starTestRestrictAxis_coe (n : Fin d)
    (ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    starTestRestrictAxis U n (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) =
      ((fun i ↦ stdTestRestrictAxis n (ψ i)) : StarTestFunction U (⊤ : Opens (EucSpace 1))) := by
  rfl

theorem egorovRestrictAxis_hatDelta (n : Fin d)
    (Δ_d : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    egorovRestrictAxis U n (hatDelta U Δ_d) = hatDelta U (starTestRestrictAxis U n Δ_d) := by
  induction Δ_d using Filter.Germ.inductionOn with | h ψ =>
    rw [hatDelta_def, hatDelta_def, egorovRestrictAxis_mk, starTestToSmooth_coe,
      starSmoothRestrictAxis_coe, starTestRestrictAxis_coe, starTestToSmooth_coe]
    congr 2; funext i; ext t
    rw [smoothRestrictAxis_apply, testToSmooth_apply, testToSmooth_apply]
    exact stdTestRestrictAxis_apply n (ψ i) t.1

/-! ### Unconditional $d = 1$ Case and Sharp Repaired Theorem -/

private theorem axisEmbed_dim_one (n : Fin 1) (t : EucSpace 1) : axisEmbed n t = t := by
  ext j; fin_cases n; fin_cases j; simp

@[simp]
theorem stdTestRestrictAxis_dim_one (n : Fin 1) (ψ : 𝓓((⊤ : Opens (EucSpace 1)), ℂ)) :
    stdTestRestrictAxis n ψ = ψ := by
  ext t; rw [stdTestRestrictAxis_apply, axisEmbed_dim_one]

@[simp]
theorem starTestRestrictAxis_dim_one (n : Fin 1)
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace 1))) :
    starTestRestrictAxis U n Δ = Δ := by
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    rw [starTestRestrictAxis_coe]; congr 1; funext i; exact stdTestRestrictAxis_dim_one n (ψ i)

/-- Example 5.3(4) holds unconditionally for $d = 1$: restricting $\widehat{\Delta}$ to the
unique coordinate axis gives $\widehat{\Delta}$ identically. -/
theorem egorovRestrictAxis_hatDelta_eq_one_dim (n : Fin 1)
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace 1))) :
    egorovRestrictAxis U n (hatDelta U Δ) = hatDelta U Δ := by
  rw [egorovRestrictAxis_hatDelta, starTestRestrictAxis_dim_one]

/-- Example 5.3(4) holds unconditionally for $d = 1$:
$\widehat{\Delta}\upharpoonright\mathbb{R} \cong \widehat{\Delta}_1$ for all 1D non-standard
delta-functions $\Delta, \Delta_1$. -/
theorem weaklyEqual_egorovRestrictAxis_hatDelta_dim_one (n : Fin 1)
    {Δ Δ₁ : StarTestFunction U (⊤ : Opens (EucSpace 1))}
    (hΔ : IsNonstandardDelta U Δ) (hΔ₁ : IsNonstandardDelta U Δ₁) :
    WeaklyEqual U (egorovRestrictAxis U n (hatDelta U Δ)) (hatDelta U Δ₁) := by
  rw [egorovRestrictAxis_hatDelta_eq_one_dim, ← distEmbedding_diracDelta U hΔ,
    ← distEmbedding_diracDelta U hΔ₁, weaklyEqual_iff]
  intro φ
  rw [egorovPairing_distEmbedding U ⊤ hΔ, egorovPairing_distEmbedding U ⊤ hΔ₁]

/-- Example 5.3(4), sharp
repaired statement ($d \ge 1$): for any internal test function
$\Delta_d \in {}^*\mathcal{D}(\mathbb{R}^d)$ whose coordinate-axis slice
$\Delta_d \upharpoonright \mathrm{span}(e_n)$ is a 1D non-standard delta-function (such as the
simultaneous axis-normalized non-standard delta-functions constructed in
`exists_isNonstandardDelta_forall_axis`),
$\widehat{\Delta}_d \upharpoonright \mathrm{span}(e_n) \cong \widehat{\Delta}_1$ in
$\widehat{{}^*\mathcal{E}}(\mathbb{R})$. -/
theorem weaklyEqual_egorovRestrictAxis_hatDelta (n : Fin d)
    {Δ_d : StarTestFunction U (⊤ : Opens (EucSpace d))}
    (hslice : IsNonstandardDelta U (starTestRestrictAxis U n Δ_d))
    {Δ₁ : StarTestFunction U (⊤ : Opens (EucSpace 1))} (hΔ₁ : IsNonstandardDelta U Δ₁) :
    WeaklyEqual U (egorovRestrictAxis U n (hatDelta U Δ_d)) (hatDelta U Δ₁) := by
  rw [egorovRestrictAxis_hatDelta, ← distEmbedding_diracDelta U hslice,
    ← distEmbedding_diracDelta U hΔ₁, weaklyEqual_iff]
  intro φ
  rw [egorovPairing_distEmbedding U ⊤ hslice, egorovPairing_distEmbedding U ⊤ hΔ₁]

/-! ### Counterexample to Unqualified Example 5.3(4) for $d \ge 2$ -/

private theorem bump_shifted_integral_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : ℕ → ContDiffBump (0 : E)) (v : ℕ → E)
    (hr : Tendsto (fun k ↦ (b k).rOut) atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0)) (φ : C(E, ℂ)) :
    Tendsto (fun k ↦ ∫ y : E, ((b k).normed volume y : ℂ) * φ (y + v k)) atTop (𝓝 (φ 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.continuousAt_iff.mp φ.continuous.continuousAt (ε / 2) (half_pos hε) with
    ⟨δ, hδ_pos, hδ⟩
  rcases Metric.tendsto_atTop.mp hr (δ / 2) (half_pos hδ_pos) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hv (δ / 2) (half_pos hδ_pos) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h1 : (∫ y : E, ((b k).normed volume y : ℂ)) = 1 := by
    have hint_b : Integrable ((b k).normed volume) volume :=
      (b k).continuous_normed.integrable_of_hasCompactSupport (b k).hasCompactSupport_normed
    have hc := Complex.ofRealCLM.integral_comp_comm hint_b
    simp only [Complex.ofRealCLM_apply] at hc
    rw [hc, (b k).integral_normed, Complex.ofReal_one]
  have hint_const : (∫ y : E, ((b k).normed volume y : ℂ) * φ 0) = φ 0 := by
    rw [integral_mul_const, h1, one_mul]
  have hint1 : Integrable (fun y : E ↦ ((b k).normed volume y : ℂ) * φ (y + v k)) volume :=
    ((Complex.ofRealCLM.continuous.comp (b k).continuous_normed).mul
      (φ.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (((b k).hasCompactSupport_normed.comp_left Complex.ofReal_zero).mul_right)
  have hint2 : Integrable (fun y : E ↦ ((b k).normed volume y : ℂ) * φ 0) volume :=
    ((Complex.ofRealCLM.continuous.comp (b k).continuous_normed).mul
      continuous_const).integrable_of_hasCompactSupport
      (((b k).hasCompactSupport_normed.comp_left Complex.ofReal_zero).mul_right)
  have hint_diff :
      Integrable (fun y : E ↦ ((b k).normed volume y : ℂ) * (φ (y + v k) - φ 0)) volume := by
    have hfun : (fun y : E ↦ ((b k).normed volume y : ℂ) * (φ (y + v k) - φ 0)) =
        (fun y ↦ ((b k).normed volume y : ℂ) * φ (y + v k)) -
          (fun y ↦ ((b k).normed volume y : ℂ) * φ 0) := by
      ext y; simp [mul_sub]
    rw [hfun]; exact hint1.sub hint2
  have hsub : (∫ y : E, ((b k).normed volume y : ℂ) * φ (y + v k)) - φ 0 =
      ∫ y : E, ((b k).normed volume y : ℂ) * (φ (y + v k) - φ 0) := by
    conv_lhs => rw [← hint_const]
    rw [← integral_sub hint1 hint2]
    congr 1; ext y; ring
  have hrad : (b k).rOut < δ / 2 := by
    simpa [Real.dist_eq, abs_of_pos (b k).rOut_pos] using hN₁ k (le_trans (le_max_left _ _) hk)
  have hv_norm : ‖v k‖ < δ / 2 := by
    simpa [dist_zero_right] using hN₂ k (le_trans (le_max_right _ _) hk)
  have hnorm_le : ∀ y : E, ‖((b k).normed volume y : ℂ) * (φ (y + v k) - φ 0)‖ ≤
      (b k).normed volume y * (ε / 2) := fun y ↦ by
    by_cases hy : (b k).normed volume y = 0
    · simp [hy]
    · have hy_supp : y ∈ Function.support ((b k).normed volume) := hy
      rw [(b k).support_normed_eq, Metric.mem_ball, dist_zero_right] at hy_supp
      have hy_v : dist (y + v k) 0 < δ := by
        rw [dist_zero_right]
        exact (norm_add_le y (v k)).trans_lt (by linarith)
      have hφ_bd : ‖φ (y + v k) - φ 0‖ < ε / 2 := by
        simpa [dist_eq_norm] using hδ hy_v
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((b k).nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left hφ_bd.le ((b k).nonneg_normed y)
  have hint_bd : Integrable (fun y : E ↦ (b k).normed volume y * (ε / 2)) volume :=
    ((b k).continuous_normed.integrable_of_hasCompactSupport
      (b k).hasCompactSupport_normed).mul_const _
  have hint_rhs : (∫ y : E, (b k).normed volume y * (ε / 2)) = ε / 2 := by
    rw [integral_mul_const, (b k).integral_normed, one_mul]
  rw [dist_eq_norm, hsub]
  calc ‖∫ y : E, ((b k).normed volume y : ℂ) * (φ (y + v k) - φ 0)‖
      ≤ ∫ y : E, ‖((b k).normed volume y : ℂ) * (φ (y + v k) - φ 0)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, (b k).normed volume y * (ε / 2) :=
          integral_mono hint_diff.norm hint_bd hnorm_le
    _ = ε / 2 := hint_rhs
    _ < ε := half_lt_self hε

private def allOnesVec (d : ℕ) : EucSpace d :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

private theorem allOnesVec_apply (j : Fin d) : allOnesVec d j = 1 := rfl

private theorem norm_allOnesVec_le : ‖allOnesVec d‖ ≤ (d : ℝ) + 1 := by
  have hsq : ‖allOnesVec d‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [allOnesVec_apply]
  have h0 : 0 ≤ ‖allOnesVec d‖ := norm_nonneg _
  nlinarith

private def offAxisShift (d : ℕ) (r₀ : ℝ) (k : ℕ) : ℝ :=
  r₀ / (2 * (((d : ℝ) + 1) * ((k : ℝ) + 2)))

private theorem offAxisShift_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (k : ℕ) :
    0 < offAxisShift d r₀ k := by
  dsimp [offAxisShift]; positivity

private def offAxisBump (d : ℕ) (r₀ : ℝ) (hr₀ : 0 < r₀) (k : ℕ) :
    ContDiffBump (0 : EucSpace d) where
  rIn := r₀ / (8 * (((d : ℝ) + 1) * ((k : ℝ) + 2)))
  rOut := r₀ / (4 * (((d : ℝ) + 1) * ((k : ℝ) + 2)))
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left hr₀ (by positivity) (by
    have hdk : (0 : ℝ) < ((d : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
    linarith)

private theorem offAxisBump_rOut {r₀ : ℝ} (hr₀ : 0 < r₀) (k : ℕ) :
    (offAxisBump d r₀ hr₀ k).rOut = offAxisShift d r₀ k / 2 := by
  dsimp [offAxisBump, offAxisShift]; field_simp; ring

private def offAxisPairFun (d : ℕ) (r₀ : ℝ) (hr₀ : 0 < r₀) (k : ℕ) (x : EucSpace d) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) *
    (((offAxisBump d r₀ hr₀ k).normed volume (x - offAxisShift d r₀ k • allOnesVec d) : ℂ) +
      ((offAxisBump d r₀ hr₀ k).normed volume (x + offAxisShift d r₀ k • allOnesVec d) : ℂ))

private theorem offAxisPairFun_neg {r₀ : ℝ} (hr₀ : 0 < r₀) (k : ℕ) (x : EucSpace d) :
    offAxisPairFun d r₀ hr₀ k (-x) = offAxisPairFun d r₀ hr₀ k x := by
  dsimp [offAxisPairFun]
  have h1 : -x - offAxisShift d r₀ k • allOnesVec d =
      -(x + offAxisShift d r₀ k • allOnesVec d) := by abel
  have h2 : -x + offAxisShift d r₀ k • allOnesVec d =
      -(x - offAxisShift d r₀ k • allOnesVec d) := by abel
  rw [h1, h2, (offAxisBump d r₀ hr₀ k).normed_neg, (offAxisBump d r₀ hr₀ k).normed_neg]
  ring

private theorem offAxisPairFun_eq_zero_of_le_norm {r₀ : ℝ} (hr₀ : 0 < r₀) (k : ℕ)
    {x : EucSpace d} (hx : r₀ ≤ ‖x‖) : offAxisPairFun d r₀ hr₀ k x = 0 := by
  have hs_pos : 0 < offAxisShift d r₀ k := offAxisShift_pos hr₀ k
  have hsv : ‖offAxisShift d r₀ k • allOnesVec d‖ ≤ r₀ / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    calc offAxisShift d r₀ k * ‖allOnesVec d‖
        ≤ offAxisShift d r₀ k * ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left norm_allOnesVec_le hs_pos.le
      _ = r₀ / (2 * ((k : ℝ) + 2)) := by dsimp [offAxisShift]; field_simp
      _ ≤ r₀ / (2 * 2) := by
          gcongr; linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      _ = r₀ / 4 := by ring
  have hrout : (offAxisBump d r₀ hr₀ k).rOut < 3 * r₀ / 4 := by
    dsimp [offAxisBump]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ ((d : ℝ) + 1) * ((k : ℝ) + 2) := by
      have hd : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
      have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      nlinarith
    nlinarith
  have hsub_ge : (offAxisBump d r₀ hr₀ k).rOut ≤
      dist (x - offAxisShift d r₀ k • allOnesVec d) 0 := by
    rw [dist_zero_right]
    have htri : ‖x‖ ≤
        ‖x - offAxisShift d r₀ k • allOnesVec d‖ + ‖offAxisShift d r₀ k • allOnesVec d‖ := by
      simpa using norm_add_le (x - offAxisShift d r₀ k • allOnesVec d)
        (offAxisShift d r₀ k • allOnesVec d)
    linarith
  have hadd_ge : (offAxisBump d r₀ hr₀ k).rOut ≤
      dist (x + offAxisShift d r₀ k • allOnesVec d) 0 := by
    rw [dist_zero_right]
    have htri : ‖x‖ ≤
        ‖x + offAxisShift d r₀ k • allOnesVec d‖ + ‖offAxisShift d r₀ k • allOnesVec d‖ := by
      simpa using norm_sub_le (x + offAxisShift d r₀ k • allOnesVec d)
        (offAxisShift d r₀ k • allOnesVec d)
    linarith
  simp [offAxisPairFun, ContDiffBump.normed_def,
    (offAxisBump d r₀ hr₀ k).zero_of_le_dist hsub_ge,
    (offAxisBump d r₀ hr₀ k).zero_of_le_dist hadd_ge]

private theorem offAxisPairFun_axisEmbed_eq_zero (hd : 2 ≤ d) {r₀ : ℝ} (hr₀ : 0 < r₀) (k : ℕ)
    (j : Fin d) (t : EucSpace 1) :
    offAxisPairFun d r₀ hr₀ k (axisEmbed j t) = 0 := by
  let p : Fin d := ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
  have hpj : p ≠ j := by
    intro hp; have hval := congr_arg Fin.val hp; dsimp [p] at hval
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.2) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [Nat.succ_eq_add_one] at heq; rw [heq, Nat.mod_self] at hval; omega
  have hs_pos : 0 < offAxisShift d r₀ k := offAxisShift_pos hr₀ k
  have hp_sub : (offAxisBump d r₀ hr₀ k).rOut ≤
      dist (axisEmbed j t - offAxisShift d r₀ k • allOnesVec d) 0 := by
    rw [dist_zero_right]
    have hcoord : |(axisEmbed j t - offAxisShift d r₀ k • allOnesVec d) p| =
        offAxisShift d r₀ k := by
      simp [axisEmbed_apply, hpj, allOnesVec_apply, abs_of_pos hs_pos]
    have hle : |(axisEmbed j t - offAxisShift d r₀ k • allOnesVec d) p| ≤
        ‖axisEmbed j t - offAxisShift d r₀ k • allOnesVec d‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (axisEmbed j t - offAxisShift d r₀ k • allOnesVec d) p
    rw [offAxisBump_rOut hr₀ k]; linarith
  have hp_add : (offAxisBump d r₀ hr₀ k).rOut ≤
      dist (axisEmbed j t + offAxisShift d r₀ k • allOnesVec d) 0 := by
    rw [dist_zero_right]
    have hcoord : |(axisEmbed j t + offAxisShift d r₀ k • allOnesVec d) p| =
        offAxisShift d r₀ k := by
      simp [axisEmbed_apply, hpj, allOnesVec_apply, abs_of_pos hs_pos]
    have hle : |(axisEmbed j t + offAxisShift d r₀ k • allOnesVec d) p| ≤
        ‖axisEmbed j t + offAxisShift d r₀ k • allOnesVec d‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (axisEmbed j t + offAxisShift d r₀ k • allOnesVec d) p
    rw [offAxisBump_rOut hr₀ k]; linarith
  simp [offAxisPairFun, ContDiffBump.normed_def,
    (offAxisBump d r₀ hr₀ k).zero_of_le_dist hp_sub,
    (offAxisBump d r₀ hr₀ k).zero_of_le_dist hp_add]

private def offAxisPairTest (d : ℕ) (r₀ : ℝ) (hr₀ : 0 < r₀) (k : ℕ) :
    𝓓((⊤ : Opens (EucSpace d)), ℂ) where
  toFun := offAxisPairFun d r₀ hr₀ k
  contDiff' := by
    let b := offAxisBump d r₀ hr₀ k
    let v := offAxisShift d r₀ k • allOnesVec d
    have h1 : ContDiff ℝ ∞ (fun x : EucSpace d ↦ (b.normed volume (x - v) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (b.contDiff_normed.comp (contDiff_id.sub contDiff_const))
    have h2 : ContDiff ℝ ∞ (fun x : EucSpace d ↦ (b.normed volume (x + v) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (b.contDiff_normed.comp (contDiff_id.add contDiff_const))
    exact contDiff_const.mul (h1.add h2)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EucSpace d) r₀)
      fun x hx ↦ ?_
    by_contra hx_not
    have hx_le : r₀ ≤ ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx_not
      exact le_of_not_ge hx_not
    exact hx (offAxisPairFun_eq_zero_of_le_norm hr₀ k hx_le)
  tsupport_subset' := subset_univ _

private theorem offAxisPairTest_integral_tendsto {r₀ : ℝ} (hr₀ : 0 < r₀) (φ : C(EucSpace d, ℂ)) :
    Tendsto (fun k ↦ ∫ x, (offAxisPairTest d r₀ hr₀ k x : ℂ) * φ x) atTop (𝓝 (φ 0)) := by
  have hr_tendsto : Tendsto (fun k ↦ (offAxisBump d r₀ hr₀ k).rOut) atTop (𝓝 0) := by
    dsimp [offAxisBump]
    have hden : Tendsto (fun k : ℕ ↦ 4 * (((d : ℝ) + 1) * ((k : ℝ) + 2))) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by positivity : (0 : ℝ) < (d : ℝ) + 1)).const_mul_atTop (by positivity)
    exact tendsto_const_nhds.div_atTop hden
  have hs_tendsto : Tendsto (fun k ↦ offAxisShift d r₀ k) atTop (𝓝 0) := by
    dsimp [offAxisShift]
    have hden : Tendsto (fun k : ℕ ↦ 2 * (((d : ℝ) + 1) * ((k : ℝ) + 2))) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by positivity : (0 : ℝ) < (d : ℝ) + 1)).const_mul_atTop (by positivity)
    exact tendsto_const_nhds.div_atTop hden
  have hv_pos : Tendsto (fun k ↦ offAxisShift d r₀ k • allOnesVec d) atTop (𝓝 0) := by
    simpa using hs_tendsto.smul_const (allOnesVec d)
  have hv_neg : Tendsto (fun k ↦ -(offAxisShift d r₀ k • allOnesVec d)) atTop (𝓝 0) := by
    simpa using hv_pos.neg
  have h1 := bump_shifted_integral_tendsto (offAxisBump d r₀ hr₀)
    (fun k ↦ offAxisShift d r₀ k • allOnesVec d) hr_tendsto hv_pos φ
  have h2 := bump_shifted_integral_tendsto (offAxisBump d r₀ hr₀)
    (fun k ↦ -(offAxisShift d r₀ k • allOnesVec d)) hr_tendsto hv_neg φ
  have heq : (fun k ↦ ∫ x, (offAxisPairTest d r₀ hr₀ k x : ℂ) * φ x) =
      fun k ↦ ((1 / 2 : ℝ) : ℂ) *
        ((∫ y, ((offAxisBump d r₀ hr₀ k).normed volume y : ℂ) *
            φ (y + offAxisShift d r₀ k • allOnesVec d)) +
          (∫ y, ((offAxisBump d r₀ hr₀ k).normed volume y : ℂ) *
            φ (y + -(offAxisShift d r₀ k • allOnesVec d)))) := by
    ext k
    let b := offAxisBump d r₀ hr₀ k
    let v := offAxisShift d r₀ k • allOnesVec d
    have hi1 : Integrable (fun x : EucSpace d ↦ (b.normed volume (x - v) : ℂ) * φ x) volume :=
      ((Complex.ofRealCLM.continuous.comp
        (b.continuous_normed.comp (continuous_id.sub continuous_const))).mul
        φ.continuous).integrable_of_hasCompactSupport
        (((b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight v)).comp_left
          Complex.ofReal_zero).mul_right)
    have hi2 : Integrable (fun x : EucSpace d ↦ (b.normed volume (x + v) : ℂ) * φ x) volume :=
      ((Complex.ofRealCLM.continuous.comp
        (b.continuous_normed.comp (continuous_id.add continuous_const))).mul
        φ.continuous).integrable_of_hasCompactSupport
        (((b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.addRight v)).comp_left
          Complex.ofReal_zero).mul_right)
    have hsplit : (fun x : EucSpace d ↦ (offAxisPairTest d r₀ hr₀ k x : ℂ) * φ x) =
        fun x ↦ ((1 / 2 : ℝ) : ℂ) *
          ((b.normed volume (x - v) : ℂ) * φ x + (b.normed volume (x + v) : ℂ) * φ x) := by
      ext x; change offAxisPairFun d r₀ hr₀ k x * φ x = _; dsimp [offAxisPairFun, b, v]; ring
    rw [hsplit, integral_const_mul, integral_add hi1 hi2]
    have ha : (∫ x, (b.normed volume (x - v) : ℂ) * φ x) =
        ∫ y, (b.normed volume y : ℂ) * φ (y + v) := by
      have hsub := integral_sub_right_eq_self
        (μ := volume) (fun y ↦ (b.normed volume y : ℂ) * φ (y + v)) v
      simpa [sub_add_cancel] using hsub
    have hb : (∫ x, (b.normed volume (x + v) : ℂ) * φ x) =
        ∫ y, (b.normed volume y : ℂ) * φ (y + -v) := by
      have hadd := integral_add_right_eq_self
        (μ := volume) (fun y ↦ (b.normed volume y : ℂ) * φ (y + -v)) v
      simpa [sub_eq_add_neg, add_sub_cancel_right] using hadd
    rw [ha, hb]
  rw [heq]
  have heq_val : ((1 / 2 : ℝ) : ℂ) * (φ 0 + φ 0) = φ 0 := by push_cast; ring
  exact heq_val ▸ ((h1.add h2).const_mul ((1 / 2 : ℝ) : ℂ))

private def offAxisEvenSubmodule (d : ℕ) (r₀ : ℝ) :
    Submodule ℂ 𝓓((⊤ : Opens (EucSpace d)), ℂ) where
  carrier :=
    {ψ | (∀ x, ψ (-x) = ψ x) ∧ (∀ x, r₀ ≤ ‖x‖ → ψ x = 0) ∧
      (∀ j : Fin d, ∀ t : EucSpace 1, ψ (axisEmbed j t) = 0)}
  add_mem' {ψ₁ ψ₂} h₁ h₂ :=
    ⟨fun x ↦ by simp [h₁.1 x, h₂.1 x],
      fun x hx ↦ by simp [h₁.2.1 x hx, h₂.2.1 x hx],
      fun j t ↦ by simp [h₁.2.2 j t, h₂.2.2 j t]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' c {ψ} h :=
    ⟨fun x ↦ by simp [h.1 x], fun x hx ↦ by simp [h.2.1 x hx], fun j t ↦ by simp [h.2.2 j t]⟩

private def offAxisEvenEvalLinearMap (d : ℕ) (r₀ : ℝ) (F : Finset C(EucSpace d, ℂ)) :
    offAxisEvenSubmodule d r₀ →ₗ[ℂ] (F → ℂ) where
  toFun ψ φ := ∫ x, (ψ.1 x : ℂ) * φ.1 x
  map_add' ψ₁ ψ₂ := by
    ext φ
    have h₁ : Integrable (fun x ↦ (ψ₁.1 x : ℂ) * φ.1 x) volume :=
      (ψ₁.1.continuous.mul φ.1.continuous).integrable_of_hasCompactSupport
        ψ₁.1.hasCompactSupport.mul_right
    have h₂ : Integrable (fun x ↦ (ψ₂.1 x : ℂ) * φ.1 x) volume :=
      (ψ₂.1.continuous.mul φ.1.continuous).integrable_of_hasCompactSupport
        ψ₂.1.hasCompactSupport.mul_right
    change (∫ x, ((ψ₁.1 x : ℂ) + (ψ₂.1 x : ℂ)) * φ.1 x) = _
    simp_rw [add_mul]; exact integral_add h₁ h₂
  map_smul' c ψ := by
    ext φ; change (∫ x, (c * (ψ.1 x : ℂ)) * φ.1 x) = c * ∫ x, (ψ.1 x : ℂ) * φ.1 x
    simp_rw [mul_assoc]; exact integral_const_mul c _

private theorem exists_even_offAxis_testFunction_integral_eq (hd : 2 ≤ d)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (F : Finset C(EucSpace d, ℂ)) :
    ∃ ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ), (∀ x, ψ (-x) = ψ x) ∧
      (∀ x, r₀ ≤ ‖x‖ → ψ x = 0) ∧
      (∀ j : Fin d, ∀ t : EucSpace 1, ψ (axisEmbed j t) = 0) ∧
      (∀ φ ∈ F, (∫ x, (ψ x : ℂ) * φ x) = φ 0) := by
  let L := offAxisEvenEvalLinearMap d r₀ F
  let u : ℕ → offAxisEvenSubmodule d r₀ := fun k ↦
    ⟨offAxisPairTest d r₀ hr₀ k,
      offAxisPairFun_neg hr₀ k,
      fun _ hx ↦ offAxisPairFun_eq_zero_of_le_norm hr₀ k hx,
      fun j t ↦ offAxisPairFun_axisEmbed_eq_zero hd hr₀ k j t⟩
  have hu_tendsto : Tendsto (fun k ↦ L (u k)) atTop (𝓝 (fun φ : F ↦ φ.1 0)) := by
    rw [tendsto_pi_nhds]; intro φ
    exact offAxisPairTest_integral_tendsto hr₀ φ.1
  rcases (LinearMap.range L).isClosed_of_finiteDimensional.mem_of_tendsto hu_tendsto
      (Filter.Eventually.of_forall fun k ↦ ⟨u k, rfl⟩) with
    ⟨⟨ψ, hψ_even, hψ_supp, hψ_axis⟩, hψ_eval⟩
  exact ⟨ψ, hψ_even, hψ_supp, hψ_axis, fun φ hφ ↦ congr_fun hψ_eval ⟨φ, hφ⟩⟩

/-- For every dimension $d \ge 2$, a saturated ultrapower contains a non-standard delta-function
$\Delta_d \in {}^*\mathcal{D}(\mathbb{R}^d)$ whose restriction to every coordinate axis vanishes
identically. -/
theorem exists_isNonstandardDelta_offAxis_zero (hd : 2 ≤ d)
    (hU : U.IsSaturatedUltrapower 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    ∃ Δ_d : StarTestFunction U (⊤ : Opens (EucSpace d)),
      IsNonstandardDelta U Δ_d ∧
        ∀ n : Fin d, egorovRestrictAxis U n (hatDelta U Δ_d) = 0 := by
  let J := {r : ℝ // 0 < r} ⊕ C(EucSpace d, ℂ)
  let A : J → Set 𝓓((⊤ : Opens (EucSpace d)), ℂ) := fun j ↦ match j with
    | Sum.inl r =>
      {ψ | (∀ x : EucSpace d, r.1 ≤ ‖x‖ → ψ x = 0) ∧
        (∀ m : Fin d, ∀ t : EucSpace 1, ψ (axisEmbed m t) = 0)}
    | Sum.inr φ => {ψ | (∫ x, (ψ x : ℂ) * φ x) = φ 0 ∧ (∫ x, (ψ (-x) : ℂ) * φ x) = φ 0}
  have hFIP : ∀ s : Finset J, (⋂ j ∈ s, A j).Nonempty := by
    classical
    intro s
    let R : Finset {r : ℝ // 0 < r} :=
      s.biUnion (fun j ↦ match j with | Sum.inl r => {r} | Sum.inr _ => ∅)
    let F₀ : Finset C(EucSpace d, ℂ) :=
      s.biUnion (fun j ↦ match j with | Sum.inl _ => ∅ | Sum.inr φ => {φ})
    let r_set : Finset {r : ℝ // 0 < r} := insert ⟨1, zero_lt_one⟩ R
    have hr_ne : r_set.Nonempty := Finset.insert_nonempty _ _
    let r₀ : ℝ := (r_set.image Subtype.val).min' (hr_ne.image _)
    have hr₀_pos : 0 < r₀ := by
      rcases Finset.mem_image.mp (Finset.min'_mem (r_set.image Subtype.val) (hr_ne.image _)) with
        ⟨r, _, hr_eq⟩
      change 0 < (r_set.image Subtype.val).min' (hr_ne.image _); rw [← hr_eq]; exact r.2
    have hr₀_le : ∀ r : {r : ℝ // 0 < r}, Sum.inl r ∈ s → r₀ ≤ r.1 := fun r hr ↦
      Finset.min'_le _ r.1 (Finset.mem_image.mpr ⟨r, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨Sum.inl r, hr, Finset.mem_singleton_self r⟩), rfl⟩)
    rcases exists_even_offAxis_testFunction_integral_eq hd hr₀_pos F₀ with
      ⟨ψ, hψ_even, hψ_supp, hψ_axis, hψ_int⟩
    refine ⟨ψ, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    cases j with
    | inl r =>
      exact ⟨fun x hx ↦ hψ_supp x ((hr₀_le r hj).trans hx), hψ_axis⟩
    | inr φ =>
      have hφF : φ ∈ F₀ := Finset.mem_biUnion.mpr ⟨Sum.inr φ, hj, Finset.mem_singleton_self φ⟩
      have hint_φ : (∫ x, (ψ x : ℂ) * φ x) = φ 0 := hψ_int φ hφF
      exact ⟨hint_φ, by simpa [hψ_even] using hint_φ⟩
  rcases hU.iInter_starSet_nonempty hFIP with ⟨Δ, hΔ⟩
  refine ⟨Δ, ?_, ?_⟩
  · induction Δ using Filter.Germ.inductionOn with | h ψ =>
    have hmem : ∀ j : J, ∀ᶠ i in (U : Filter I), ψ i ∈ A j :=
      fun j ↦ (U.coe_mem_starSet ψ).mp (Set.mem_iInter.mp hΔ j)
    refine ⟨?_, ?_, ?_⟩
    · intro ξ hξ
      rw [isInfinitesimalVec_iff, U.mem_monadSet_iff] at hξ; push Not at hξ
      rcases hξ with ⟨u, hu_open, h0u, hξu⟩
      rcases Metric.isOpen_iff.mp hu_open 0 h0u with ⟨r, hr, hball⟩
      have hξ_ball : ξ ∉ U.starSet (Metric.ball (0 : EucSpace d) r) :=
        fun h ↦ hξu (U.starSet_mono hball h)
      induction ξ using Filter.Germ.inductionOn with | h x =>
        have hx_ge : ∀ᶠ i in (U : Filter I), r ≤ ‖x i‖ := by
          have hcompl : (x : StarEuc U d) ∈ U.starSet (Metric.ball (0 : EucSpace d) r)ᶜ := by
            rwa [U.starSet_compl]
          filter_upwards [(U.coe_mem_starSet x).mp hcompl] with i hi
          simpa [Metric.mem_ball, dist_zero_right] using hi
        rw [starTestEval_coe]
        change ((fun i ↦ (ψ i (x i) : ℂ)) : StarComplex U) = ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
        rw [Filter.Germ.coe_eq]
        filter_upwards [hmem (Sum.inl ⟨r, hr⟩), hx_ge] with i hi hxi
        exact hi.1 (x i) hxi
    · intro φ; rw [starTestIntegralCont_coe]
      change ((fun i ↦ ∫ x, (ψ i x : ℂ) * φ x) : StarComplex U) =
        ((fun _ : I ↦ φ 0) : StarComplex U)
      rw [Filter.Germ.coe_eq]; filter_upwards [hmem (Sum.inr φ)] with i hi; exact hi.1
    · intro φ; rw [starTestIntegralContNeg_coe]
      change ((fun i ↦ ∫ x, (ψ i (-x) : ℂ) * φ x) : StarComplex U) =
        ((fun _ : I ↦ φ 0) : StarComplex U)
      rw [Filter.Germ.coe_eq]; filter_upwards [hmem (Sum.inr φ)] with i hi; exact hi.2
  · intro n
    induction Δ using Filter.Germ.inductionOn with | h ψ =>
    have hmem : ∀ᶠ i in (U : Filter I), ψ i ∈ A (Sum.inl ⟨1, zero_lt_one⟩) :=
      (U.coe_mem_starSet ψ).mp (Set.mem_iInter.mp hΔ (Sum.inl ⟨1, zero_lt_one⟩))
    rw [egorovRestrictAxis_hatDelta, hatDelta_def]
    change mkEgorov U ⊤ (starTestToSmooth U ⊤ (starTestRestrictAxis U n
      (ψ : StarTestFunction U ⊤))) = 0
    rw [mkEgorov_eq_zero_iff, mem_negligibleIdeal_iff]
    intro η _
    induction η using Filter.Germ.inductionOn with | h t =>
      rw [starTestRestrictAxis_coe, starTestToSmooth_coe, starSmoothEval_coe]
      change ((fun i ↦ (testToSmooth ⊤ (stdTestRestrictAxis n (ψ i))).extend (t i)) :
          StarComplex U) = ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
      rw [Filter.Germ.coe_eq]
      filter_upwards [hmem] with i hi
      rw [testToSmooth_extend, stdTestRestrictAxis_apply]
      exact hi.2 n (t i)

/-- Counterexample to the unqualified Example 5.3(4) in every dimension $d \ge 2$: for any
saturated ultrapower, any axis $n \in \mathrm{Fin}\,d$, and any 1D non-standard delta-function
$\Delta_1$, there exists a $d$-dimensional non-standard delta-function $\Delta_d$ satisfying Lemma
4.1 whose coordinate-axis restriction satisfies
$\widehat{\Delta}_d \upharpoonright \mathrm{span}(e_n) = 0$ and
$\widehat{\Delta}_d \upharpoonright \mathrm{span}(e_n) \not\cong \widehat{\Delta}_1$. -/
theorem exists_isNonstandardDelta_not_weaklyEqual_egorovRestrictAxis
    (hd : 2 ≤ d) (hU : U.IsSaturatedUltrapower 𝓓((⊤ : Opens (EucSpace d)), ℂ))
    (n : Fin d) {Δ₁ : StarTestFunction U (⊤ : Opens (EucSpace 1))}
    (hΔ₁ : IsNonstandardDelta U Δ₁) :
    ∃ Δ_d : StarTestFunction U (⊤ : Opens (EucSpace d)),
      IsNonstandardDelta U Δ_d ∧
        egorovRestrictAxis U n (hatDelta U Δ_d) = 0 ∧
        ¬ WeaklyEqual U (egorovRestrictAxis U n (hatDelta U Δ_d)) (hatDelta U Δ₁) := by
  rcases exists_isNonstandardDelta_offAxis_zero U hd hU with ⟨Δ_d, hΔ_d, hzero⟩
  refine ⟨Δ_d, hΔ_d, hzero n, fun hweak ↦ ?_⟩
  let b : ContDiffBump (0 : EucSpace 1) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EucSpace 1)), ℂ) :=
    ⟨fun t ↦ (b t : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩
  have hpair := (weaklyEqual_iff U _ _).mp hweak φ
  rw [hzero n] at hpair
  have hleft : egorovPairing U (0 : EgorovAlgebra U (⊤ : Opens (EucSpace 1))) φ = 0 := by
    rw [← map_zero (sigmaEmbedding U (⊤ : Opens (EucSpace 1))), egorovPairing_sigmaEmbedding]
    simp only [SmoothMap.extend_zero, Pi.zero_apply, zero_mul, integral_zero]; rfl
  have hright : egorovPairing U (hatDelta U Δ₁) φ = 1 := by
    rw [← distEmbedding_diracDelta U hΔ₁, egorovPairing_distEmbedding U ⊤ hΔ₁,
      complexPairing_diracDeltaDist]
    change (((b 0 : ℂ) : StarComplex U)) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
    rfl
  rw [hleft, hright] at hpair
  exact zero_ne_one hpair

/-! ### Simultaneous Axis-Normalized Non-Standard Delta-Function ($d \ge 1$) -/

private def oneDAxisShift (d : ℕ) (r₀ : ℝ) (k : ℕ) : ℝ :=
  r₀ / (4 * (((d : ℝ) + 1) * ((k : ℝ) + 2)))

private theorem oneDAxisShift_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (k : ℕ) :
    0 < oneDAxisShift d r₀ k := by
  dsimp [oneDAxisShift]; positivity

private def oneDAxisWidth (d : ℕ) (r₀ : ℝ) (k : ℕ) : ℝ :=
  oneDAxisShift d r₀ k / ((k : ℝ) + 2)

private theorem oneDAxisWidth_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (k : ℕ) :
    0 < oneDAxisWidth d r₀ k := by
  dsimp [oneDAxisWidth]; have := oneDAxisShift_pos (d := d) hr₀ k; positivity

private def oneDAxisBump (s : ℝ) (hs : 0 < s) : ContDiffBump (0 : ℝ) where
  rIn := s / 4
  rOut := s / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private def oneDAxisPair (s : ℝ) (hs : 0 < s) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((oneDAxisBump s hs).normed volume (t - s) + (oneDAxisBump s hs).normed volume (t + s))

private theorem contDiff_oneDAxisPair {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (oneDAxisPair s hs) :=
  contDiff_const.mul
    (((oneDAxisBump s hs).contDiff_normed.comp (contDiff_id.sub contDiff_const)).add
      ((oneDAxisBump s hs).contDiff_normed.comp (contDiff_id.add contDiff_const)))

private theorem oneDAxisPair_nonneg {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 ≤ oneDAxisPair s hs t := by
  dsimp [oneDAxisPair]
  exact mul_nonneg (by positivity)
    (add_nonneg ((oneDAxisBump s hs).nonneg_normed _) ((oneDAxisBump s hs).nonneg_normed _))

private theorem oneDAxisPair_neg {s : ℝ} (hs : 0 < s) (t : ℝ) :
    oneDAxisPair s hs (-t) = oneDAxisPair s hs t := by
  dsimp [oneDAxisPair]
  have h1 : -t - s = -(t + s) := by ring
  have h2 : -t + s = -(t - s) := by ring
  rw [h1, h2, (oneDAxisBump s hs).normed_neg, (oneDAxisBump s hs).normed_neg]; ring

private theorem oneDAxisPair_zero {s : ℝ} (hs : 0 < s) :
    oneDAxisPair s hs 0 = 0 := by
  have h1 : (oneDAxisBump s hs).rOut ≤ dist (-s) 0 := by
    dsimp [oneDAxisBump]; simp [abs_of_pos hs]; linarith
  have h2 : (oneDAxisBump s hs).rOut ≤ dist s 0 := by
    dsimp [oneDAxisBump]; simp [abs_of_pos hs]; linarith
  simp [oneDAxisPair, ContDiffBump.normed_def,
    (oneDAxisBump s hs).zero_of_le_dist h1, (oneDAxisBump s hs).zero_of_le_dist h2]

private theorem oneDAxisPair_eq_zero_of_le_abs {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 2 * s ≤ |t|) :
    oneDAxisPair s hs t = 0 := by
  have h1 : (oneDAxisBump s hs).rOut ≤ dist (t - s) 0 := by
    rw [dist_zero_right, Real.norm_eq_abs]
    have htri : |t| ≤ |t - s| + |s| := by
      calc |t| = |(t - s) + s| := by ring_nf
      _ ≤ |t - s| + |s| := abs_add_le (t - s) s
    rw [abs_of_pos hs] at htri
    change s / 2 ≤ |t - s|; linarith
  have h2 : (oneDAxisBump s hs).rOut ≤ dist (t + s) 0 := by
    rw [dist_zero_right, Real.norm_eq_abs]
    have htri : |t| ≤ |t + s| + |s| := by
      calc |t| = |(t + s) + (-s)| := by ring_nf
      _ ≤ |t + s| + |-s| := abs_add_le (t + s) (-s)
      _ = |t + s| + |s| := by rw [abs_neg]
    rw [abs_of_pos hs] at htri
    change s / 2 ≤ |t + s|; linarith
  simp [oneDAxisPair, ContDiffBump.normed_def,
    (oneDAxisBump s hs).zero_of_le_dist h1, (oneDAxisBump s hs).zero_of_le_dist h2]

private theorem integral_oneDAxisPair {s : ℝ} (hs : 0 < s) :
    (∫ t : ℝ, oneDAxisPair s hs t) = 1 := by
  let b := oneDAxisBump s hs
  have hi1 : Integrable (fun t : ℝ ↦ b.normed volume (t - s)) volume :=
    (b.continuous_normed.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight s))
  have hi2 : Integrable (fun t : ℝ ↦ b.normed volume (t + s)) volume :=
    (b.continuous_normed.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.addRight s))
  have ha : (∫ t : ℝ, b.normed volume (t - s)) = 1 :=
    (integral_sub_right_eq_self (b.normed volume) s).trans b.integral_normed
  have hb : (∫ t : ℝ, b.normed volume (t + s)) = 1 :=
    (integral_add_right_eq_self (b.normed volume) s).trans b.integral_normed
  dsimp [oneDAxisPair]
  rw [integral_const_mul, integral_add hi1 hi2]
  change (1 / 2 : ℝ) * ((∫ t, b.normed volume (t - s)) + ∫ t, b.normed volume (t + s)) = 1
  rw [ha, hb]; ring

private def oneDOutBump (w : ℝ) (hw : 0 < w) : ContDiffBump (0 : ℝ) where
  rIn := w / 2
  rOut := w
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private theorem integral_oneDOutBump_le {w : ℝ} (hw : 0 < w) :
    (∫ t : ℝ, (oneDOutBump w hw) t) ≤ 2 * w := by
  have hint_b : Integrable (fun t : ℝ ↦ (oneDOutBump w hw) t) volume :=
    (oneDOutBump w hw).continuous.integrable_of_hasCompactSupport
      (oneDOutBump w hw).hasCompactSupport
  let g : ℝ → ℝ := (Set.Icc (-w) w).indicator (fun _ ↦ (1 : ℝ))
  have hint_g : Integrable g volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  have hmono : ∀ t : ℝ, (oneDOutBump w hw) t ≤ g t := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-w) w
    · dsimp [g]; rw [Set.indicator_of_mem ht]; exact (oneDOutBump w hw).le_one
    · have hdist : (oneDOutBump w hw).rOut ≤ dist t 0 := by
        rw [dist_zero_right, Real.norm_eq_abs]
        change w ≤ |t|
        by_contra hlt; apply ht; rw [Set.mem_Icc]; exact abs_le.mp (le_of_not_ge hlt)
      rw [(oneDOutBump w hw).zero_of_le_dist hdist]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hg_int : (∫ t : ℝ, g t) = 2 * w := by
    dsimp [g]; rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  exact (integral_mono hint_b hint_g hmono).trans_eq hg_int

private theorem oneDOutBump_nonneg {w : ℝ} (hw : 0 < w) (t : ℝ) : 0 ≤ (oneDOutBump w hw) t :=
  (oneDOutBump w hw).nonneg

private theorem oneDOutBump_neg {w : ℝ} (hw : 0 < w) (t : ℝ) :
    (oneDOutBump w hw) (-t) = (oneDOutBump w hw) t :=
  (oneDOutBump w hw).neg t

private theorem euc1_integral_eq_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : (∫ t : EucSpace 1, f (t 0)) = ∫ r : ℝ, f r := by
  let e : EucSpace 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving (⇑e) (volume : Measure (EucSpace 1)) (volume : Measure ℝ) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (PiLp.volume_preserving_ofLp (ι := Fin 1))
  exact hmp.integral_comp' f

private theorem oneDAxisPair_shifted_integral_tendsto {r₀ : ℝ} (hr₀ : 0 < r₀)
    (φ₁ : C(EucSpace 1, ℂ)) :
    Tendsto (fun k ↦ ∫ t : EucSpace 1,
        (oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) (t 0) : ℂ) * φ₁ t)
      atTop (𝓝 (φ₁ 0)) := by
  let g : ℝ → ℂ := fun r ↦ φ₁ (WithLp.toLp 2 (fun _ : Fin 1 ↦ r))
  have hg_cont : Continuous g :=
    φ₁.continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))
  have hg0 : g 0 = φ₁ 0 := by dsimp [g]; congr 1
  have heq : (fun k ↦ ∫ t : EucSpace 1,
      (oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) (t 0) : ℂ) * φ₁ t) =
      fun k ↦ ∫ r : ℝ,
        (oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) r : ℂ) * g r := by
    ext k
    have hft : (fun t : EucSpace 1 ↦
        (oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) (t 0) : ℂ) * φ₁ t) =
        fun t ↦ (oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) (t 0) : ℂ) *
          g (t 0) := by
      ext t; congr 2; ext i; fin_cases i; rfl
    rw [hft]
    exact euc1_integral_eq_real
      (fun r ↦ (oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) r : ℂ) * g r)
  rw [heq, ← hg0, Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 2) (half_pos hε) with
    ⟨δ, hδ_pos, hδ⟩
  have hs_tendsto : Tendsto (fun k ↦ 2 * oneDAxisShift d r₀ k) atTop (𝓝 0) := by
    dsimp [oneDAxisShift]
    have hden : Tendsto (fun k : ℕ ↦ 4 * (((d : ℝ) + 1) * ((k : ℝ) + 2))) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by positivity : (0 : ℝ) < (d : ℝ) + 1)).const_mul_atTop (by positivity)
    simpa using (tendsto_const_nhds.div_atTop hden).const_mul 2
  rcases Metric.tendsto_atTop.mp hs_tendsto δ hδ_pos with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  let s := oneDAxisShift d r₀ k
  have hs : 0 < s := oneDAxisShift_pos hr₀ k
  have hsδ : 2 * s < δ := by
    have hNk := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos (mul_pos zero_lt_two hs)] at hNk
  have hcs : HasCompactSupport (oneDAxisPair s hs) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (2 * s))
      fun r hr ↦ by
        by_contra hnot
        have hle : 2 * s ≤ |r| := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hnot
          exact le_of_not_ge hnot
        exact hr (oneDAxisPair_eq_zero_of_le_abs hs hle)
  have hint_pair : Integrable (oneDAxisPair s hs) volume :=
    (contDiff_oneDAxisPair hs).continuous.integrable_of_hasCompactSupport hcs
  have h1 : (∫ r : ℝ, (oneDAxisPair s hs r : ℂ)) = 1 := by
    have hc := Complex.ofRealCLM.integral_comp_comm hint_pair
    simp only [Complex.ofRealCLM_apply] at hc
    rw [hc, integral_oneDAxisPair hs, Complex.ofReal_one]
  have hint_const : (∫ r : ℝ, (oneDAxisPair s hs r : ℂ) * g 0) = g 0 := by
    rw [integral_mul_const, h1, one_mul]
  have hint1 : Integrable (fun r : ℝ ↦ (oneDAxisPair s hs r : ℂ) * g r) volume :=
    ((Complex.ofRealCLM.continuous.comp (contDiff_oneDAxisPair hs).continuous).mul
      hg_cont).integrable_of_hasCompactSupport ((hcs.comp_left Complex.ofReal_zero).mul_right)
  have hint2 : Integrable (fun r : ℝ ↦ (oneDAxisPair s hs r : ℂ) * g 0) volume :=
    ((Complex.ofRealCLM.continuous.comp (contDiff_oneDAxisPair hs).continuous).mul
      continuous_const).integrable_of_hasCompactSupport
      ((hcs.comp_left Complex.ofReal_zero).mul_right)
  have hint_diff : Integrable (fun r : ℝ ↦ (oneDAxisPair s hs r : ℂ) * (g r - g 0)) volume := by
    have hfun : (fun r : ℝ ↦ (oneDAxisPair s hs r : ℂ) * (g r - g 0)) =
        (fun r ↦ (oneDAxisPair s hs r : ℂ) * g r) -
          (fun r ↦ (oneDAxisPair s hs r : ℂ) * g 0) := by
      ext r; simp [mul_sub]
    rw [hfun]; exact hint1.sub hint2
  have hsub : (∫ r : ℝ, (oneDAxisPair s hs r : ℂ) * g r) - g 0 =
      ∫ r : ℝ, (oneDAxisPair s hs r : ℂ) * (g r - g 0) := by
    conv_lhs => rw [← hint_const]
    rw [← integral_sub hint1 hint2]; congr 1; ext r; ring
  have hnorm_le : ∀ r : ℝ, ‖(oneDAxisPair s hs r : ℂ) * (g r - g 0)‖ ≤
      oneDAxisPair s hs r * (ε / 2) := fun r ↦ by
    by_cases hr : oneDAxisPair s hs r = 0
    · simp [hr]
    · have hr_lt : dist r 0 < δ := by
        by_contra hnot
        have hle : δ ≤ |r| := by simpa [dist_zero_right, Real.norm_eq_abs] using le_of_not_gt hnot
        exact hr (oneDAxisPair_eq_zero_of_le_abs hs (by linarith))
      have hg_bd : ‖g r - g 0‖ < ε / 2 := by simpa [dist_eq_norm] using hδ hr_lt
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (oneDAxisPair_nonneg hs r)]
      exact mul_le_mul_of_nonneg_left hg_bd.le (oneDAxisPair_nonneg hs r)
  have hint_bd : Integrable (fun r : ℝ ↦ oneDAxisPair s hs r * (ε / 2)) volume :=
    hint_pair.mul_const _
  have hint_rhs : (∫ r : ℝ, oneDAxisPair s hs r * (ε / 2)) = ε / 2 := by
    rw [integral_mul_const, integral_oneDAxisPair hs, one_mul]
  rw [dist_eq_norm, hsub]
  calc ‖∫ r : ℝ, (oneDAxisPair s hs r : ℂ) * (g r - g 0)‖
      ≤ ∫ r : ℝ, ‖(oneDAxisPair s hs r : ℂ) * (g r - g 0)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ r : ℝ, oneDAxisPair s hs r * (ε / 2) :=
          integral_mono hint_diff.norm hint_bd hnorm_le
    _ = ε / 2 := hint_rhs
    _ < ε := half_lt_self hε

private def axisCrossFactor (d : ℕ) (r₀ : ℝ) (hr₀ : 0 < r₀) (n : Fin d) (k : ℕ)
    (j : Fin d) (t : ℝ) : ℝ :=
  if j = n then oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) t
  else oneDOutBump (oneDAxisWidth d r₀ k) (oneDAxisWidth_pos hr₀ k) t

private def axisCrossRealFun (d : ℕ) (r₀ : ℝ) (hr₀ : 0 < r₀) (n : Fin d) (k : ℕ)
    (x : EucSpace d) : ℝ :=
  ∏ j : Fin d, axisCrossFactor d r₀ hr₀ n k j (x j)

private theorem axisCrossRealFun_nonneg {r₀ : ℝ} (hr₀ : 0 < r₀) (n : Fin d) (k : ℕ)
    (x : EucSpace d) : 0 ≤ axisCrossRealFun d r₀ hr₀ n k x := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  dsimp [axisCrossFactor]; split_ifs
  · exact oneDAxisPair_nonneg _ _
  · exact oneDOutBump_nonneg _ _

private theorem axisCrossRealFun_neg {r₀ : ℝ} (hr₀ : 0 < r₀) (n : Fin d) (k : ℕ)
    (x : EucSpace d) : axisCrossRealFun d r₀ hr₀ n k (-x) = axisCrossRealFun d r₀ hr₀ n k x := by
  dsimp [axisCrossRealFun]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  change axisCrossFactor d r₀ hr₀ n k j (-x j) = _
  dsimp [axisCrossFactor]; split_ifs
  · exact oneDAxisPair_neg _ _
  · exact oneDOutBump_neg _ _

private theorem axisCrossRealFun_eq_zero_of_le_norm [NeZero d] {r₀ : ℝ} (hr₀ : 0 < r₀)
    (n : Fin d) (k : ℕ) {x : EucSpace d} (hx : r₀ ≤ ‖x‖) :
    axisCrossRealFun d r₀ hr₀ n k x = 0 := by
  by_contra hne
  dsimp [axisCrossRealFun] at hne
  have hfac : ∀ j : Fin d, axisCrossFactor d r₀ hr₀ n k j (x j) ≠ 0 :=
    fun j hj ↦ hne (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hcoord : ∀ j : Fin d, |x j| < r₀ / ((d : ℝ) + 1) := fun j ↦ by
    have hs : 2 * oneDAxisShift d r₀ k ≤ r₀ / ((d : ℝ) + 1) := by
      dsimp [oneDAxisShift]
      have hdiv : 2 * (((d : ℝ) + 1) * ((k : ℝ) + 2)) ≥ (d : ℝ) + 1 := by
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by
          linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
        nlinarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
      calc 2 * (r₀ / (4 * (((d : ℝ) + 1) * ((k : ℝ) + 2))))
          = r₀ / (2 * (((d : ℝ) + 1) * ((k : ℝ) + 2))) := by
            field_simp; ring
        _ ≤ r₀ / ((d : ℝ) + 1) := by gcongr
    have hj_ne := hfac j
    dsimp [axisCrossFactor] at hj_ne; split_ifs at hj_ne
    · by_contra hnot
      exact hj_ne (oneDAxisPair_eq_zero_of_le_abs _ (hs.trans (le_of_not_gt hnot)))
    · have hw : oneDAxisWidth d r₀ k ≤ r₀ / ((d : ℝ) + 1) := by
        dsimp [oneDAxisWidth]
        have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by
          linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
        have h1 : oneDAxisShift d r₀ k / ((k : ℝ) + 2) ≤ oneDAxisShift d r₀ k :=
          div_le_self (oneDAxisShift_pos (d := d) hr₀ k).le hk
        exact h1.trans (by linarith [oneDAxisShift_pos (d := d) hr₀ k, hs])
      by_contra hnot
      have hdist : (oneDOutBump (oneDAxisWidth d r₀ k) (oneDAxisWidth_pos hr₀ k)).rOut ≤
          dist (x j) 0 := by
        rw [dist_zero_right, Real.norm_eq_abs]; exact hw.trans (le_of_not_gt hnot)
      exact hj_ne ((oneDOutBump _ _).zero_of_le_dist hdist)
  have hsq : ‖x‖ ^ 2 < r₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin d, ‖x j‖ ^ 2 < (r₀ / ((d : ℝ) + 1)) ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs]
      exact sq_lt_sq' (by linarith [abs_nonneg (x j), hcoord j]) (hcoord j)
    calc (∑ j : Fin d, ‖x j‖ ^ 2)
        < ∑ _j : Fin d, (r₀ / ((d : ℝ) + 1)) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hterm j
      _ = (d : ℝ) * (r₀ / ((d : ℝ) + 1)) ^ 2 := by simp
      _ < r₀ ^ 2 := by
          have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          have hlt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
          calc (d : ℝ) * (r₀ / ((d : ℝ) + 1)) ^ 2
              = ((d : ℝ) / ((d : ℝ) + 1) ^ 2) * r₀ ^ 2 := by field_simp
            _ < 1 * r₀ ^ 2 := mul_lt_mul_of_pos_right
                ((div_lt_one (by positivity)).mpr hlt) (sq_pos_of_pos hr₀)
            _ = r₀ ^ 2 := one_mul _
  nlinarith [norm_nonneg x]

private theorem contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ j ∈ s, ContDiff ℝ ∞ (f j)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s has ih =>
    have hfun : (fun x ↦ ∏ j ∈ insert a s, f j x) = fun x ↦ f a x * ∏ j ∈ s, f j x := by
      ext x; exact Finset.prod_insert has
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem contDiff_axisCrossRealFun {r₀ : ℝ} (hr₀ : 0 < r₀) (n : Fin d) (k : ℕ) :
    ContDiff ℝ ∞ (axisCrossRealFun d r₀ hr₀ n k) := by
  let f : Fin d → EucSpace d → ℝ := fun j x ↦ axisCrossFactor d r₀ hr₀ n k j (x j)
  have h : ContDiff ℝ ∞ (fun x : EucSpace d ↦ ∏ j ∈ Finset.univ, f j x) :=
    contDiff_finset_prod (E := EucSpace d) Finset.univ f fun j _ ↦ by
      have hp : ContDiff ℝ ∞ (fun x : EucSpace d ↦ x j) :=
        (EuclideanSpace.proj j : EucSpace d →L[ℝ] ℝ).contDiff
      dsimp [f, axisCrossFactor]; split_ifs
      · exact (contDiff_oneDAxisPair (oneDAxisShift_pos hr₀ k)).comp hp
      · exact (oneDOutBump (oneDAxisWidth d r₀ k) (oneDAxisWidth_pos hr₀ k)).contDiff.comp hp
  exact h

private def axisCrossTest (d : ℕ) [NeZero d] (r₀ : ℝ) (hr₀ : 0 < r₀) (n : Fin d) (k : ℕ) :
    𝓓((⊤ : Opens (EucSpace d)), ℂ) where
  toFun x := (axisCrossRealFun d r₀ hr₀ n k x : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp (contDiff_axisCrossRealFun hr₀ n k)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EucSpace d) r₀)
      fun x hx ↦ ?_
    by_contra hnot
    have hx_le : r₀ ≤ ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hnot
      exact le_of_not_ge hnot
    exact hx (by simp [axisCrossRealFun_eq_zero_of_le_norm hr₀ n k hx_le])
  tsupport_subset' := subset_univ _

private theorem continuous_axisCrossRealFun {r₀ : ℝ} (hr₀ : 0 < r₀) (n : Fin d) (k : ℕ) :
    Continuous (axisCrossRealFun d r₀ hr₀ n k) :=
  (contDiff_axisCrossRealFun hr₀ n k).continuous

private theorem axisCrossTest_axisEmbed_self [NeZero d] {r₀ : ℝ} (hr₀ : 0 < r₀)
    (n : Fin d) (k : ℕ) (t : EucSpace 1) :
    axisCrossTest d r₀ hr₀ n k (axisEmbed n t) =
      (oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) (t 0) : ℂ) := by
  change ((∏ j : Fin d, axisCrossFactor d r₀ hr₀ n k j (axisEmbed n t j) : ℝ) : ℂ) = _
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
  have h1 : axisCrossFactor d r₀ hr₀ n k n (axisEmbed n t n) =
      oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) (t 0) := by
    simp [axisCrossFactor]
  have h2 : ∏ m ∈ Finset.univ.erase n, axisCrossFactor d r₀ hr₀ n k m (axisEmbed n t m) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hmn : m ≠ n := (Finset.mem_erase.mp hm).1
    simp only [axisCrossFactor, hmn, ↓reduceIte, axisEmbed_apply]
    exact (oneDOutBump _ _).one_of_mem_closedBall
      (Metric.mem_closedBall_self (oneDOutBump _ _).rIn_pos.le)
  rw [h1, h2, mul_one]

private theorem axisCrossTest_axisEmbed_ne [NeZero d] {r₀ : ℝ} (hr₀ : 0 < r₀)
    {m n : Fin d} (hmn : m ≠ n) (k : ℕ) (t : EucSpace 1) :
    axisCrossTest d r₀ hr₀ n k (axisEmbed m t) = 0 := by
  change ((∏ j : Fin d, axisCrossFactor d r₀ hr₀ n k j (axisEmbed m t j) : ℝ) : ℂ) = 0
  have hn : axisCrossFactor d r₀ hr₀ n k n (axisEmbed m t n) = 0 := by
    simp [axisCrossFactor, axisEmbed_apply, hmn.symm, oneDAxisPair_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ n) hn, Complex.ofReal_zero]

private theorem axisCrossTest_integral_tendsto_zero [NeZero d] (hd : 2 ≤ d)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (n : Fin d) (φ : C(EucSpace d, ℂ)) :
    Tendsto (fun k ↦ ∫ x, (axisCrossTest d r₀ hr₀ n k x : ℂ) * φ x) atTop (𝓝 0) := by
  have hne : (Metric.closedBall (0 : EucSpace d) r₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr₀.le⟩
  rcases (isCompact_closedBall (0 : EucSpace d) r₀).exists_isMaxOn hne
      φ.continuous.norm.continuousOn with ⟨x_max, _, hx_max⟩
  let M : ℝ := ‖φ x_max‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hbd_fn : ∀ k (x : EucSpace d), ‖(axisCrossTest d r₀ hr₀ n k x : ℂ) * φ x‖ ≤
      M * axisCrossRealFun d r₀ hr₀ n k x := fun k x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EucSpace d) r₀
    · have hφ : ‖φ x‖ ≤ M := hx_max hx
      change ‖(axisCrossRealFun d r₀ hr₀ n k x : ℂ) * φ x‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (axisCrossRealFun_nonneg hr₀ n k x)]
      calc axisCrossRealFun d r₀ hr₀ n k x * ‖φ x‖
          ≤ axisCrossRealFun d r₀ hr₀ n k x * M :=
            mul_le_mul_of_nonneg_left hφ (axisCrossRealFun_nonneg hr₀ n k x)
        _ = M * axisCrossRealFun d r₀ hr₀ n k x := mul_comm _ _
    · have hx_le : r₀ ≤ ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        exact le_of_not_ge hx
      have hz := axisCrossRealFun_eq_zero_of_le_norm hr₀ n k hx_le
      change ‖(axisCrossRealFun d r₀ hr₀ n k x : ℂ) * φ x‖ ≤ _
      simp [hz]
  have hint_prod : ∀ k, (∫ x : EucSpace d, axisCrossRealFun d r₀ hr₀ n k x) ≤
      (2 * oneDAxisWidth d r₀ k) ^ (d - 1) := fun k ↦ by
    have hmp : MeasurePreserving
        (⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) volume volume :=
      PiLp.volume_preserving_ofLp (ι := Fin d)
    have heuc : (∫ x : EucSpace d, axisCrossRealFun d r₀ hr₀ n k x) =
        ∫ u : Fin d → ℝ, ∏ j : Fin d, axisCrossFactor d r₀ hr₀ n k j (u j) :=
      hmp.integral_comp' (fun u : Fin d → ℝ ↦ ∏ j : Fin d, axisCrossFactor d r₀ hr₀ n k j (u j))
    rw [heuc, MeasureTheory.integral_fintype_prod_volume_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
    have hself : (∫ r : ℝ, axisCrossFactor d r₀ hr₀ n k n r) = 1 := by
      simp [axisCrossFactor, integral_oneDAxisPair]
    rw [hself, one_mul]
    have hcard : (Finset.univ.erase n).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin]
    have hle_each : ∀ m ∈ Finset.univ.erase n,
        0 ≤ (∫ r : ℝ, axisCrossFactor d r₀ hr₀ n k m r) ∧
          (∫ r : ℝ, axisCrossFactor d r₀ hr₀ n k m r) ≤ 2 * oneDAxisWidth d r₀ k := fun m hm ↦ by
      have hmn : m ≠ n := (Finset.mem_erase.mp hm).1
      simp only [axisCrossFactor, hmn, ↓reduceIte]
      exact ⟨integral_nonneg (oneDOutBump_nonneg _), integral_oneDOutBump_le _⟩
    calc (∏ m ∈ Finset.univ.erase n, ∫ r : ℝ, axisCrossFactor d r₀ hr₀ n k m r)
        ≤ ∏ _m ∈ Finset.univ.erase n, (2 * oneDAxisWidth d r₀ k) :=
          Finset.prod_le_prod₀ (fun m hm ↦ (hle_each m hm).1) (fun m hm ↦ (hle_each m hm).2)
      _ = (2 * oneDAxisWidth d r₀ k) ^ (d - 1) := by
          rw [Finset.prod_const, hcard]
  have hw_tendsto : Tendsto (fun k ↦ M * (2 * oneDAxisWidth d r₀ k) ^ (d - 1)) atTop (𝓝 0) := by
    have hw0 : Tendsto (fun k ↦ 2 * oneDAxisWidth d r₀ k) atTop (𝓝 0) := by
      dsimp [oneDAxisWidth, oneDAxisShift]
      have hden : Tendsto (fun k : ℕ ↦ 4 * (((d : ℝ) + 1) * ((k : ℝ) + 2)) * ((k : ℝ) + 2))
          atTop atTop := by
        have hk : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact ((hk.const_mul_atTop (by positivity : (0 : ℝ) < (d : ℝ) + 1)).const_mul_atTop
          (by positivity)).atTop_mul_atTop₀ hk
      simpa [div_div] using (tendsto_const_nhds.div_atTop hden).const_mul 2
    have hpow : Tendsto (fun k ↦ (2 * oneDAxisWidth d r₀ k) ^ (d - 1)) atTop (𝓝 0) := by
      simpa [zero_pow (show d - 1 ≠ 0 by omega)] using hw0.pow (d - 1)
    simpa using hpow.const_mul M
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_tendsto
    (fun k ↦ norm_nonneg _) fun k ↦ ?_
  have hint_real : Integrable (fun x : EucSpace d ↦ axisCrossRealFun d r₀ hr₀ n k x) volume :=
    (continuous_axisCrossRealFun hr₀ n k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EucSpace d) r₀)
        fun x hx ↦ by
          by_contra hnot
          rw [Metric.mem_closedBall, dist_zero_right] at hnot
          exact hx (axisCrossRealFun_eq_zero_of_le_norm hr₀ n k (le_of_not_ge hnot)))
  have hint_c :
      Integrable (fun x : EucSpace d ↦ (axisCrossTest d r₀ hr₀ n k x : ℂ) * φ x) volume :=
    ((axisCrossTest d r₀ hr₀ n k).continuous.mul φ.continuous).integrable_of_hasCompactSupport
      (axisCrossTest d r₀ hr₀ n k).hasCompactSupport.mul_right
  calc ‖∫ x : EucSpace d, (axisCrossTest d r₀ hr₀ n k x : ℂ) * φ x‖
      ≤ ∫ x : EucSpace d, ‖(axisCrossTest d r₀ hr₀ n k x : ℂ) * φ x‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x : EucSpace d, M * axisCrossRealFun d r₀ hr₀ n k x :=
          integral_mono hint_c.norm (hint_real.const_mul M) (hbd_fn k)
    _ = M * ∫ x : EucSpace d, axisCrossRealFun d r₀ hr₀ n k x := integral_const_mul _ _
    _ ≤ M * (2 * oneDAxisWidth d r₀ k) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (hint_prod k) hM_nonneg

private def evenTestSubmodule' (d : ℕ) (r₀ : ℝ) :
    Submodule ℂ 𝓓((⊤ : Opens (EucSpace d)), ℂ) where
  carrier := {ψ | (∀ x, ψ (-x) = ψ x) ∧ (∀ x, r₀ ≤ ‖x‖ → ψ x = 0)}
  add_mem' {ψ₁ ψ₂} h₁ h₂ :=
    ⟨fun x ↦ by simp [h₁.1 x, h₂.1 x], fun x hx ↦ by simp [h₁.2 x hx, h₂.2 x hx]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' c {ψ} h := ⟨fun x ↦ by simp [h.1 x], fun x hx ↦ by simp [h.2 x hx]⟩

private def axisCrossSubmoduleElt (d : ℕ) [NeZero d] (r₀ : ℝ) (hr₀ : 0 < r₀) (n : Fin d)
    (k : ℕ) : evenTestSubmodule' d r₀ :=
  ⟨axisCrossTest d r₀ hr₀ n k,
    fun x ↦ by
      change (axisCrossRealFun d r₀ hr₀ n k (-x) : ℂ) = (axisCrossRealFun d r₀ hr₀ n k x : ℂ)
      rw [axisCrossRealFun_neg],
    fun x hx ↦ by
      change (axisCrossRealFun d r₀ hr₀ n k x : ℂ) = 0
      rw [axisCrossRealFun_eq_zero_of_le_norm hr₀ n k hx, Complex.ofReal_zero]⟩

private theorem tendsto_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hsum : (fun k ↦ ∑ i ∈ insert a s, f i k) = fun k ↦ f a k + ∑ i ∈ s, f i k := by
      ext k; exact Finset.sum_insert has
    rw [hsum, show (0 : ℂ) = 0 + 0 by simp]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def evenMultiAxisLinearMap (d : ℕ) (r₀ : ℝ) (Fd : Finset C(EucSpace d, ℂ))
    (F1 : Finset C(EucSpace 1, ℂ)) :
    evenTestSubmodule' d r₀ →ₗ[ℂ] (Fd → ℂ) × (Fin d → F1 → ℂ) where
  toFun ψ :=
    (fun φ ↦ ∫ x, (ψ.1 x : ℂ) * φ.1 x,
      fun n φ₁ ↦ ∫ t : EucSpace 1, (ψ.1 (axisEmbed n t) : ℂ) * φ₁.1 t)
  map_add' ψ₁ ψ₂ := by
    refine Prod.ext (funext fun φ ↦ ?_) (funext fun n ↦ funext fun φ₁ ↦ ?_)
    · have h₁ : Integrable (fun x ↦ (ψ₁.1 x : ℂ) * φ.1 x) volume :=
        (ψ₁.1.continuous.mul φ.1.continuous).integrable_of_hasCompactSupport
          ψ₁.1.hasCompactSupport.mul_right
      have h₂ : Integrable (fun x ↦ (ψ₂.1 x : ℂ) * φ.1 x) volume :=
        (ψ₂.1.continuous.mul φ.1.continuous).integrable_of_hasCompactSupport
          ψ₂.1.hasCompactSupport.mul_right
      change (∫ x, ((ψ₁.1 x : ℂ) + (ψ₂.1 x : ℂ)) * φ.1 x) = _
      simp_rw [add_mul]; exact integral_add h₁ h₂
    · have h₁ : Integrable (fun t : EucSpace 1 ↦
          (stdTestRestrictAxis n ψ₁.1 t : ℂ) * φ₁.1 t) volume :=
        ((stdTestRestrictAxis n ψ₁.1).continuous.mul
          φ₁.1.continuous).integrable_of_hasCompactSupport
          (stdTestRestrictAxis n ψ₁.1).hasCompactSupport.mul_right
      have h₂ : Integrable (fun t : EucSpace 1 ↦
          (stdTestRestrictAxis n ψ₂.1 t : ℂ) * φ₁.1 t) volume :=
        ((stdTestRestrictAxis n ψ₂.1).continuous.mul
          φ₁.1.continuous).integrable_of_hasCompactSupport
          (stdTestRestrictAxis n ψ₂.1).hasCompactSupport.mul_right
      change (∫ t : EucSpace 1,
          ((ψ₁.1 (axisEmbed n t) : ℂ) + (ψ₂.1 (axisEmbed n t) : ℂ)) * φ₁.1 t) = _
      simp_rw [add_mul]; exact integral_add h₁ h₂
  map_smul' c ψ := by
    refine Prod.ext (funext fun φ ↦ ?_) (funext fun n ↦ funext fun φ₁ ↦ ?_)
    · change (∫ x, (c * (ψ.1 x : ℂ)) * φ.1 x) = c * ∫ x, (ψ.1 x : ℂ) * φ.1 x
      simp_rw [mul_assoc]; exact integral_const_mul c _
    · change (∫ t : EucSpace 1, (c * (ψ.1 (axisEmbed n t) : ℂ)) * φ₁.1 t) =
        c * ∫ t : EucSpace 1, (ψ.1 (axisEmbed n t) : ℂ) * φ₁.1 t
      simp_rw [mul_assoc]; exact integral_const_mul c _

private theorem exists_even_multiAxis_testFunction_integral_eq (hd : 2 ≤ d)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (Fd : Finset C(EucSpace d, ℂ)) (F1 : Finset C(EucSpace 1, ℂ)) :
    ∃ ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ), (∀ x, ψ (-x) = ψ x) ∧
      (∀ x, r₀ ≤ ‖x‖ → ψ x = 0) ∧
      (∀ φ ∈ Fd, (∫ x, (ψ x : ℂ) * φ x) = φ 0) ∧
      (∀ n : Fin d, ∀ φ₁ ∈ F1, (∫ t : EucSpace 1, (ψ (axisEmbed n t) : ℂ) * φ₁ t) = φ₁ 0) := by
  have : NeZero d := ⟨by omega⟩
  rcases exists_even_offAxis_testFunction_integral_eq hd hr₀ Fd with
    ⟨ψ₀, hψ₀_even, hψ₀_supp, hψ₀_axis, hψ₀_int⟩
  let L := evenMultiAxisLinearMap d r₀ Fd F1
  let ψ₀_mem : evenTestSubmodule' d r₀ := ⟨ψ₀, hψ₀_even, hψ₀_supp⟩
  let u : ℕ → evenTestSubmodule' d r₀ := fun k ↦
    ψ₀_mem + ∑ n : Fin d, axisCrossSubmoduleElt d r₀ hr₀ n k
  have hu_tendsto : Tendsto (fun k ↦ L (u k)) atTop
      (𝓝 (fun φ : Fd ↦ φ.1 0, fun (_ : Fin d) (φ₁ : F1) ↦ φ₁.1 0)) := by
    rw [Prod.tendsto_iff]
    refine ⟨?_, ?_⟩
    · rw [tendsto_pi_nhds]; intro φ
      have heq : (fun k ↦ (L (u k)).1 φ) =
          fun k ↦ (L ψ₀_mem).1 φ +
            ∑ n : Fin d, ∫ x, (axisCrossTest d r₀ hr₀ n k x : ℂ) * φ.1 x := by
        ext k
        have hLu : L (u k) =
            L ψ₀_mem + ∑ n : Fin d, L (axisCrossSubmoduleElt d r₀ hr₀ n k) := by
          rw [map_add, map_sum]
        rw [hLu]
        dsimp [L, evenMultiAxisLinearMap]
        rw [Prod.fst_sum]; simp only [Finset.sum_apply]; rfl
      have hψ₀_val : (L ψ₀_mem).1 φ = φ.1 0 := hψ₀_int φ.1 φ.2
      have hsum_lim :
          Tendsto (fun k ↦ ∑ n : Fin d, ∫ x, (axisCrossTest d r₀ hr₀ n k x : ℂ) * φ.1 x)
            atTop (𝓝 0) :=
        tendsto_finset_sum' Finset.univ _ fun n _ ↦
          axisCrossTest_integral_tendsto_zero hd hr₀ n φ.1
      rw [heq, hψ₀_val]
      simpa using tendsto_const_nhds.add hsum_lim
    · rw [tendsto_pi_nhds]; intro n; rw [tendsto_pi_nhds]; intro φ₁
      have heq : (fun k ↦ (L (u k)).2 n φ₁) =
          fun k ↦ ∫ t : EucSpace 1,
            (oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) (t 0) : ℂ) *
              φ₁.1 t := by
        ext k
        have hLu : L (u k) =
            L ψ₀_mem + ∑ m : Fin d, L (axisCrossSubmoduleElt d r₀ hr₀ m k) := by
          rw [map_add, map_sum]
        have hψ₀_0 : (L ψ₀_mem).2 n φ₁ = 0 := by
          change (∫ t : EucSpace 1, (ψ₀ (axisEmbed n t) : ℂ) * φ₁.1 t) = 0
          simp [hψ₀_axis n]
        have hsum : (∑ m : Fin d, (L (axisCrossSubmoduleElt d r₀ hr₀ m k)).2 n φ₁) =
            ∫ t : EucSpace 1,
              (oneDAxisPair (oneDAxisShift d r₀ k) (oneDAxisShift_pos hr₀ k) (t 0) : ℂ) *
                φ₁.1 t := by
          rw [Finset.sum_eq_single n]
          · change (∫ t : EucSpace 1,
              (axisCrossTest d r₀ hr₀ n k (axisEmbed n t) : ℂ) * φ₁.1 t) = _
            congr 1; ext t; rw [axisCrossTest_axisEmbed_self hr₀ n k t]
          · intro m _ hmn
            change (∫ t : EucSpace 1,
              (axisCrossTest d r₀ hr₀ m k (axisEmbed n t) : ℂ) * φ₁.1 t) = 0
            simp [axisCrossTest_axisEmbed_ne hr₀ hmn.symm k]
          · intro hn; exact absurd (Finset.mem_univ n) hn
        rw [hLu]
        dsimp [L, evenMultiAxisLinearMap] at hψ₀_0 hsum ⊢
        rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_apply]
        rw [hψ₀_0, zero_add]
        exact hsum
      rw [heq]; exact oneDAxisPair_shifted_integral_tendsto hr₀ φ₁.1
  rcases (LinearMap.range L).isClosed_of_finiteDimensional.mem_of_tendsto hu_tendsto
      (Filter.Eventually.of_forall fun k ↦ ⟨u k, rfl⟩) with
    ⟨⟨ψ, hψ_even, hψ_supp⟩, hψ_eval⟩
  have h1 := congr_arg Prod.fst hψ_eval
  have h2 := congr_arg Prod.snd hψ_eval
  exact ⟨ψ, hψ_even, hψ_supp,
    fun φ hφ ↦ congr_fun h1 ⟨φ, hφ⟩,
    fun n φ₁ hφ₁ ↦ congr_fun (congr_fun h2 n) ⟨φ₁, hφ₁⟩⟩

/-- Existence of a simultaneous axis-normalized non-standard delta-function in any positive
dimension $d \ge 1$: a saturated ultrapower contains $\Delta_d \in {}^*\mathcal{D}(\mathbb{R}^d)$
satisfying Lemma 4.1 whose restriction `starTestRestrictAxis U n Δ_d` along *every* coordinate axis
$n \in \mathrm{Fin}\,d$ is also a 1D non-standard delta-function. -/
theorem exists_isNonstandardDelta_forall_axis [NeZero d]
    (hU : U.IsSaturatedUltrapower 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    ∃ Δ_d : StarTestFunction U (⊤ : Opens (EucSpace d)),
      IsNonstandardDelta U Δ_d ∧
        ∀ n : Fin d, IsNonstandardDelta U (starTestRestrictAxis U n Δ_d) := by
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · exact absurd (Nat.lt_one_iff.mp hd0) (NeZero.ne d)
  · rcases exists_nonstandardDelta U hU with ⟨Δ, hΔ⟩
    exact ⟨Δ, hΔ, fun n ↦ by rwa [starTestRestrictAxis_dim_one]⟩
  · let J := {r : ℝ // 0 < r} ⊕ C(EucSpace d, ℂ) ⊕ C(EucSpace 1, ℂ)
    let A : J → Set 𝓓((⊤ : Opens (EucSpace d)), ℂ) := fun j ↦ match j with
      | Sum.inl r => {ψ | ∀ x : EucSpace d, r.1 ≤ ‖x‖ → ψ x = 0}
      | Sum.inr (Sum.inl φ) =>
        {ψ | (∫ x, (ψ x : ℂ) * φ x) = φ 0 ∧ (∫ x, (ψ (-x) : ℂ) * φ x) = φ 0}
      | Sum.inr (Sum.inr φ₁) =>
        {ψ | ∀ n : Fin d,
          (∫ t : EucSpace 1, (stdTestRestrictAxis n ψ t : ℂ) * φ₁ t) = φ₁ 0 ∧
            (∫ t : EucSpace 1, (stdTestRestrictAxis n ψ (-t) : ℂ) * φ₁ t) = φ₁ 0}
    have hFIP : ∀ s : Finset J, (⋂ j ∈ s, A j).Nonempty := by
      classical
      intro s
      let R : Finset {r : ℝ // 0 < r} :=
        s.biUnion (fun j ↦ match j with | Sum.inl r => {r} | Sum.inr _ => ∅)
      let Fd : Finset C(EucSpace d, ℂ) :=
        s.biUnion (fun j ↦ match j with | Sum.inr (Sum.inl φ) => {φ} | _ => ∅)
      let F1 : Finset C(EucSpace 1, ℂ) :=
        s.biUnion (fun j ↦ match j with | Sum.inr (Sum.inr φ₁) => {φ₁} | _ => ∅)
      let r_set : Finset {r : ℝ // 0 < r} := insert ⟨1, zero_lt_one⟩ R
      have hr_ne : r_set.Nonempty := Finset.insert_nonempty _ _
      let r₀ : ℝ := (r_set.image Subtype.val).min' (hr_ne.image _)
      have hr₀_pos : 0 < r₀ := by
        rcases Finset.mem_image.mp (Finset.min'_mem (r_set.image Subtype.val) (hr_ne.image _)) with
          ⟨r, _, hr_eq⟩
        change 0 < (r_set.image Subtype.val).min' (hr_ne.image _); rw [← hr_eq]; exact r.2
      have hr₀_le : ∀ r : {r : ℝ // 0 < r}, Sum.inl r ∈ s → r₀ ≤ r.1 := fun r hr ↦
        Finset.min'_le _ r.1 (Finset.mem_image.mpr ⟨r, Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨Sum.inl r, hr, Finset.mem_singleton_self r⟩), rfl⟩)
      rcases exists_even_multiAxis_testFunction_integral_eq hd2 hr₀_pos Fd F1 with
        ⟨ψ, hψ_even, hψ_supp, hψ_d, hψ_1⟩
      refine ⟨ψ, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
      cases j with
      | inl r => exact fun x hx ↦ hψ_supp x ((hr₀_le r hj).trans hx)
      | inr j' =>
        cases j' with
        | inl φ =>
          have hφF : φ ∈ Fd :=
            Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inl φ), hj, Finset.mem_singleton_self φ⟩
          have hint_φ : (∫ x, (ψ x : ℂ) * φ x) = φ 0 := hψ_d φ hφF
          exact ⟨hint_φ, by simpa [hψ_even] using hint_φ⟩
        | inr φ₁ =>
          have hφF : φ₁ ∈ F1 :=
            Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inr φ₁), hj, Finset.mem_singleton_self φ₁⟩
          intro n
          have hint_n : (∫ t : EucSpace 1, (stdTestRestrictAxis n ψ t : ℂ) * φ₁ t) = φ₁ 0 :=
            hψ_1 n φ₁ hφF
          have hne_n : ∀ t : EucSpace 1, stdTestRestrictAxis n ψ (-t) = stdTestRestrictAxis n ψ t :=
            fun t ↦ by
              rw [stdTestRestrictAxis_apply, stdTestRestrictAxis_apply, map_neg, hψ_even]
          exact ⟨hint_n, by simpa [hne_n] using hint_n⟩
    rcases hU.iInter_starSet_nonempty hFIP with ⟨Δ, hΔ⟩
    refine ⟨Δ, ?_, ?_⟩
    · induction Δ using Filter.Germ.inductionOn with | h ψ =>
      have hmem : ∀ j : J, ∀ᶠ i in (U : Filter I), ψ i ∈ A j :=
        fun j ↦ (U.coe_mem_starSet ψ).mp (Set.mem_iInter.mp hΔ j)
      refine ⟨?_, ?_, ?_⟩
      · intro ξ hξ
        rw [isInfinitesimalVec_iff, U.mem_monadSet_iff] at hξ; push Not at hξ
        rcases hξ with ⟨u, hu_open, h0u, hξu⟩
        rcases Metric.isOpen_iff.mp hu_open 0 h0u with ⟨r, hr, hball⟩
        have hξ_ball : ξ ∉ U.starSet (Metric.ball (0 : EucSpace d) r) :=
          fun h ↦ hξu (U.starSet_mono hball h)
        induction ξ using Filter.Germ.inductionOn with | h x =>
          have hx_ge : ∀ᶠ i in (U : Filter I), r ≤ ‖x i‖ := by
            have hcompl : (x : StarEuc U d) ∈ U.starSet (Metric.ball (0 : EucSpace d) r)ᶜ := by
              rwa [U.starSet_compl]
            filter_upwards [(U.coe_mem_starSet x).mp hcompl] with i hi
            simpa [Metric.mem_ball, dist_zero_right] using hi
          rw [starTestEval_coe]
          change ((fun i ↦ (ψ i (x i) : ℂ)) : StarComplex U) =
            ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
          rw [Filter.Germ.coe_eq]
          filter_upwards [hmem (Sum.inl ⟨r, hr⟩), hx_ge] with i hi hxi; exact hi (x i) hxi
      · intro φ; rw [starTestIntegralCont_coe]
        change ((fun i ↦ ∫ x, (ψ i x : ℂ) * φ x) : StarComplex U) =
          ((fun _ : I ↦ φ 0) : StarComplex U)
        rw [Filter.Germ.coe_eq]; filter_upwards [hmem (Sum.inr (Sum.inl φ))] with i hi; exact hi.1
      · intro φ; rw [starTestIntegralContNeg_coe]
        change ((fun i ↦ ∫ x, (ψ i (-x) : ℂ) * φ x) : StarComplex U) =
          ((fun _ : I ↦ φ 0) : StarComplex U)
        rw [Filter.Germ.coe_eq]; filter_upwards [hmem (Sum.inr (Sum.inl φ))] with i hi; exact hi.2
    · intro n
      induction Δ using Filter.Germ.inductionOn with | h ψ =>
      have hmem : ∀ j : J, ∀ᶠ i in (U : Filter I), ψ i ∈ A j :=
        fun j ↦ (U.coe_mem_starSet ψ).mp (Set.mem_iInter.mp hΔ j)
      rw [starTestRestrictAxis_coe]
      refine ⟨?_, ?_, ?_⟩
      · intro η hη
        rw [isInfinitesimalVec_iff, U.mem_monadSet_iff] at hη; push Not at hη
        rcases hη with ⟨u, hu_open, h0u, hηu⟩
        rcases Metric.isOpen_iff.mp hu_open 0 h0u with ⟨r, hr, hball⟩
        have hη_ball : η ∉ U.starSet (Metric.ball (0 : EucSpace 1) r) :=
          fun h ↦ hηu (U.starSet_mono hball h)
        induction η using Filter.Germ.inductionOn with | h t =>
          have ht_ge : ∀ᶠ i in (U : Filter I), r ≤ ‖t i‖ := by
            have hcompl : (t : StarEuc U 1) ∈ U.starSet (Metric.ball (0 : EucSpace 1) r)ᶜ := by
              rwa [U.starSet_compl]
            filter_upwards [(U.coe_mem_starSet t).mp hcompl] with i hi
            simpa [Metric.mem_ball, dist_zero_right] using hi
          rw [starTestEval_coe]
          change ((fun i ↦ (stdTestRestrictAxis n (ψ i) (t i) : ℂ)) : StarComplex U) =
            ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
          rw [Filter.Germ.coe_eq]
          filter_upwards [hmem (Sum.inl ⟨r, hr⟩), ht_ge] with i hi hti
          rw [stdTestRestrictAxis_apply]
          exact hi (axisEmbed n (t i)) (by simpa [norm_axisEmbed] using hti)
      · intro φ₁; rw [starTestIntegralCont_coe]
        change ((fun i ↦ ∫ t, (stdTestRestrictAxis n (ψ i) t : ℂ) * φ₁ t) : StarComplex U) =
          ((fun _ : I ↦ φ₁ 0) : StarComplex U)
        rw [Filter.Germ.coe_eq]
        filter_upwards [hmem (Sum.inr (Sum.inr φ₁))] with i hi; exact (hi n).1
      · intro φ₁; rw [starTestIntegralContNeg_coe]
        change ((fun i ↦ ∫ t, (stdTestRestrictAxis n (ψ i) (-t) : ℂ) * φ₁ t) : StarComplex U) =
          ((fun _ : I ↦ φ₁ 0) : StarComplex U)
        rw [Filter.Germ.coe_eq]
        filter_upwards [hmem (Sum.inr (Sum.inr φ₁))] with i hi; exact (hi n).2

/-- Joint non-vacuity witness for Example 5.3(4) in every positive dimension $d \ge 1$: there
exist a saturated ultrapower and a non-standard delta-function $\Delta_d$ whose coordinate-axis
slices satisfy `weaklyEqual_egorovRestrictAxis_hatDelta` along every coordinate axis. -/
theorem exists_isNonstandardDelta_forall_axis_witness (d : ℕ) [NeZero d] :
    ∃ (I : Type) (U : Ultrafilter I) (Δ_d : StarTestFunction U (⊤ : Opens (EucSpace d))),
      IsNonstandardDelta U Δ_d ∧
        (∀ n : Fin d, IsNonstandardDelta U (starTestRestrictAxis U n Δ_d)) ∧
        ∀ (n : Fin d), WeaklyEqual U (egorovRestrictAxis U n (hatDelta U Δ_d))
          (hatDelta U (starTestRestrictAxis U ⟨0, NeZero.pos d⟩ Δ_d)) := by
  let I := Ultrafilter.SaturatedIndex 𝓓((⊤ : Opens (EucSpace d)), ℂ)
  let U := Ultrafilter.saturatedUltrafilter 𝓓((⊤ : Opens (EucSpace d)), ℂ)
  have hU : U.IsSaturatedUltrapower 𝓓((⊤ : Opens (EucSpace d)), ℂ) :=
    Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter _
  rcases exists_isNonstandardDelta_forall_axis U hU with ⟨Δ_d, hΔ_d, haxes⟩
  exact ⟨I, U, Δ_d, hΔ_d, haxes, fun n ↦
    weaklyEqual_egorovRestrictAxis_hatDelta U n (haxes n) (haxes ⟨0, NeZero.pos d⟩)⟩

end Papers.arxiv_2403_07206

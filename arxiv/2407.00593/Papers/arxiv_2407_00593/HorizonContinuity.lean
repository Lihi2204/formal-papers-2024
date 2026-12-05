module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Papers.arxiv_2407_00593.CanonicalGauge
public import Papers.arxiv_2407_00593.MinkowskiReference
public import Papers.arxiv_2407_00593.TimelikeFrame
public import Papers.arxiv_2407_00593.TimelikeQLE
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# Blowup and Breakdown Across a Non-Embeddable Null Horizon

This module formalizes the horizon blowup/blowdown theorem (`Theorem thm:limit_horizon_spacelike`,
lines 323–331) in Section 3.3 (`subsec:continuity_horizon`) of Zhao, Yau, and Andersson
(`arXiv:2407.00593v1`) in the canonical-gauge angle variables:

1. **Pointwise hyperbolic-angle pairing bounds (`Main.tex:325–327`)**
   (`real_mul_log_ge_neg_inv_exp`, `integral_max_laplaceBeltrami_eq_half_integral_abs`).
2. **Blowup, blowdown, and OEE non-solvability across a non-$\mathbb{R}^3$-embeddable horizon**
   (`eventually_integral_abs_laplaceBeltrami_ge_of_not_isometricEmbedding_R3`,
   `spacelikeQLE_tendsto_atTop_at_horizon`, `timelikeQLE_tendsto_atBot_at_horizon`,
   `no_spacelikeOEE_solution_near_horizon`, `no_timelikeOEE_solution_near_horizon`,
   `spacelikeQLE_tendsto_atTop_and_no_OEE_of_not_isometricEmbedding_R3`,
   `timelikeQLE_tendsto_atBot_and_no_OEE_of_not_isometricEmbedding_R3`): proves that when the
   limiting horizon cannot be isometrically embedded into $\mathbb{R}^3$,
   $\int_M |\Delta\tau_k|\,dV$ stays uniformly positive, $\mathrm{QLE} \to +\infty$ as
   $|H| \to 0^+$, $\mathrm{QLE}^{\mathrm{new}} \to -\infty$ as $|H| \to 0^-$, and neither optimal
   embedding equation is solvable near the horizon. See `HorizonNullBlowup` for the null-frame
   extension removing explicit remainder-integral bounds.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* `real_mul_log_ge_neg_inv_exp`, `integral_max_laplaceBeltrami_eq_half_integral_abs`,
  `contMDiff_spacelikeCurrent`,
  `eventually_integral_abs_laplaceBeltrami_ge_of_not_isometricEmbedding_R3`,
  `spacelikeQLE_tendsto_atTop_at_horizon`, `timelikeQLE_tendsto_atBot_at_horizon`,
  `no_spacelikeOEE_solution_near_horizon`, `no_timelikeOEE_solution_near_horizon`,
  `spacelikeQLE_tendsto_atTop_and_no_OEE_of_not_isometricEmbedding_R3`,
  `timelikeQLE_tendsto_atBot_and_no_OEE_of_not_isometricEmbedding_R3`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2407.00593v1`), Section 3.3
(lines 323–331, 336).
-/

public section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2407_00593

section HorizonBlowup

/-- Elementary logarithmic lower bound `-(1 / e) ≤ t * ln t` for every `t > 0`. -/
theorem real_mul_log_ge_neg_inv_exp {t : ℝ} (ht : 0 < t) :
    -(1 / Real.exp 1) ≤ t * Real.log t := by
  have hx : 0 < 1 / (t * Real.exp 1) := div_pos zero_lt_one (mul_pos ht (Real.exp_pos 1))
  have hlog := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div one_ne_zero (mul_pos ht (Real.exp_pos 1)).ne',
    Real.log_one, Real.log_mul ht.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  have h1 : -Real.log t ≤ 1 / (t * Real.exp 1) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  have h3 : t * (1 / (t * Real.exp 1)) = 1 / Real.exp 1 := by
    field_simp [ht.ne', (Real.exp_pos 1).ne']
  linarith

/-- **Spacelike pointwise angle pairing lower bound (`Main.tex:325`).** For `0 < A ≤ ε < 1`,
`1 ≤ s ≤ S`, and any `u : ℝ`,
`max u 0 * ln(1 / ε) - S / (2e) ≤ -u * arsinh(-u / (A * s))`. -/
private lemma spacelike_angle_pairing_lower_bound {A ε s S : ℝ}
    (hA : 0 < A) (hAε : A ≤ ε) (hε1 : ε < 1)
    (hs1 : 1 ≤ s) (hsS : s ≤ S) (u : ℝ) :
    max u 0 * Real.log (1 / ε) - S / (2 * Real.exp 1) ≤
      -u * Real.arsinh (-u / (A * s)) := by
  have hs_pos : 0 < s := by linarith
  have hS_pos : 0 < S := by linarith
  have hAs_pos : 0 < A * s := mul_pos hA hs_pos
  have hAs_le : A * s ≤ ε * S := mul_le_mul hAε hsS hs_pos.le (by linarith)
  rcases le_or_gt u 0 with hu_le | hu_pos
  · have hmax : max u 0 = 0 := max_eq_right hu_le
    rw [hmax, zero_mul, zero_sub]
    have harg : 0 ≤ -u / (A * s) := div_nonneg (neg_nonneg.mpr hu_le) hAs_pos.le
    have harsinh : 0 ≤ Real.arsinh (-u / (A * s)) := by
      simpa using Real.arsinh_strictMono.monotone harg
    have hprod : 0 ≤ -u * Real.arsinh (-u / (A * s)) := mul_nonneg (neg_nonneg.mpr hu_le) harsinh
    have hS_nonneg : 0 ≤ S / (2 * Real.exp 1) := by positivity
    linarith
  · have hmax : max u 0 = u := max_eq_left hu_pos.le
    rw [hmax]
    set x := u / (A * s)
    have hx_pos : 0 < x := div_pos hu_pos hAs_pos
    have harsinh_neg : Real.arsinh (-x) = -Real.arsinh x := Real.arsinh_neg x
    have hneg_eq : -u / (A * s) = -x := by dsimp only [x]; ring
    rw [hneg_eq, harsinh_neg, neg_mul_neg]
    change u * Real.log (1 / ε) - S / (2 * Real.exp 1) ≤
      u * Real.log (x + Real.sqrt (1 + x ^ 2))
    have hge_2x : 2 * x ≤ x + Real.sqrt (1 + x ^ 2) := by
      have hlt : x < Real.sqrt (1 + x ^ 2) := by
        calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_pos.le).symm
          _ < Real.sqrt (1 + x ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
      linarith
    have h2x_ge : 2 * u / (ε * S) ≤ 2 * x := by
      dsimp only [x]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hAs_pos hAs_le
    have hεS_pos : 0 < ε * S := mul_pos (by linarith) hS_pos
    have hlog_ge : Real.log (2 * u / (ε * S)) ≤ Real.log (x + Real.sqrt (1 + x ^ 2)) :=
      Real.log_le_log (div_pos (by positivity) hεS_pos) (h2x_ge.trans hge_2x)
    have hmul_log := mul_le_mul_of_nonneg_left hlog_ge hu_pos.le
    have hsplit : Real.log (2 * u / (ε * S)) = Real.log (1 / ε) + Real.log (2 * u / S) := by
      have heq : 2 * u / (ε * S) = (1 / ε) * (2 * u / S) := by
        field_simp [(by linarith : ε ≠ 0), hS_pos.ne']
      rw [heq, Real.log_mul (one_div_ne_zero (by linarith : ε ≠ 0))
        (div_pos (by positivity) hS_pos).ne']
    have hmul_eq : u * Real.log (2 * u / (ε * S)) =
        u * Real.log (1 / ε) + u * Real.log (2 * u / S) := by
      rw [hsplit, mul_add]
    have hbound_t := real_mul_log_ge_neg_inv_exp (div_pos (mul_pos two_pos hu_pos) hS_pos)
    have hscaled : -(S / (2 * Real.exp 1)) ≤ u * Real.log (2 * u / S) := by
      have h1 := mul_le_mul_of_nonneg_left hbound_t (div_nonneg hS_pos.le two_pos.le)
      have h2 : S / 2 * (-(1 / Real.exp 1)) = -(S / (2 * Real.exp 1)) := by ring
      have h3 : S / 2 * (2 * u / S * Real.log (2 * u / S)) = u * Real.log (2 * u / S) := by
        field_simp [hS_pos.ne']
      linarith
    linarith

/-- **Timelike pointwise angle pairing upper bound (`Main.tex:327`).** For `0 < A ≤ ε < 1`,
`0 < s ≤ 1`, and any `u : ℝ`,
`-u * arsinh(u / (A * s)) ≤ -(max (-u) 0 * ln(1 / ε)) + 1 / (2e)`. -/
private lemma timelike_angle_pairing_upper_bound {A ε s : ℝ}
    (hA : 0 < A) (hAε : A ≤ ε) (hε1 : ε < 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (u : ℝ) :
    -u * Real.arsinh (u / (A * s)) ≤
      -(max (-u) 0 * Real.log (1 / ε)) + 1 / (2 * Real.exp 1) := by
  have h1 : A * s ≤ ε * 1 := mul_le_mul hAε hs1 hs0.le (by linarith)
  rw [mul_one] at h1
  have hsp := spacelike_angle_pairing_lower_bound (mul_pos hA hs0) h1 hε1 le_rfl le_rfl (-u)
  have harg : -(-u) / (A * s * 1) = u / (A * s) := by ring
  rw [harg] at hsp
  linarith

section ClosedManifoldHorizonLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma continuous_inner_tangent_hc {V W : (x : M) → TangentSpace I x}
    (hV : Continuous (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (hW : Continuous (fun x ↦ (⟨x, W x⟩ : TangentBundle I M))) :
    Continuous (fun x ↦ inner ℝ (V x) (W x)) :=
  Continuous.inner_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hV hW

/-- On a closed smooth Riemannian manifold `M`, the positive and negative parts of `Δτ` each
integrate to `(1 / 2) ∫_M |Δτ| dV`. -/
theorem integral_max_laplaceBeltrami_eq_half_integral_abs
    {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) 2 τ) :
    (∫ x, max (TauCeti.Manifold.laplaceBeltrami I τ x) 0 ∂TauCeti.riemannianVolume I M =
        (1 / 2 : ℝ) *
          ∫ x, |TauCeti.Manifold.laplaceBeltrami I τ x| ∂TauCeti.riemannianVolume I M) ∧
      (∫ x, max (-TauCeti.Manifold.laplaceBeltrami I τ x) 0 ∂TauCeti.riemannianVolume I M =
        (1 / 2 : ℝ) *
          ∫ x, |TauCeti.Manifold.laplaceBeltrami I τ x| ∂TauCeti.riemannianVolume I M) := by
  let μ := TauCeti.riemannianVolume I M
  have hΔ_cont : Continuous (TauCeti.Manifold.laplaceBeltrami I τ) :=
    TauCeti.Manifold.continuous_laplaceBeltrami hτ
  have hi_pos : Integrable (fun x ↦ max (TauCeti.Manifold.laplaceBeltrami I τ x) 0) μ :=
    (hΔ_cont.max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_neg : Integrable (fun x ↦ max (-TauCeti.Manifold.laplaceBeltrami I τ x) 0) μ :=
    (hΔ_cont.neg.max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub_pt : (fun x ↦ max (TauCeti.Manifold.laplaceBeltrami I τ x) 0 -
      max (-TauCeti.Manifold.laplaceBeltrami I τ x) 0) =
      TauCeti.Manifold.laplaceBeltrami I τ := by
    funext x
    rcases le_total 0 (TauCeti.Manifold.laplaceBeltrami I τ x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hadd_pt : (fun x ↦ max (TauCeti.Manifold.laplaceBeltrami I τ x) 0 +
      max (-TauCeti.Manifold.laplaceBeltrami I τ x) 0) =
      fun x ↦ |TauCeti.Manifold.laplaceBeltrami I τ x| := by
    funext x
    rcases le_total 0 (TauCeti.Manifold.laplaceBeltrami I τ x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
  have hdiff : ∫ x, max (TauCeti.Manifold.laplaceBeltrami I τ x) 0 ∂μ -
      ∫ x, max (-TauCeti.Manifold.laplaceBeltrami I τ x) 0 ∂μ = 0 := by
    rw [← integral_sub hi_pos hi_neg, hsub_pt,
      TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hτ (HasCompactSupport.of_compactSpace τ)]
  have hsum : ∫ x, max (TauCeti.Manifold.laplaceBeltrami I τ x) 0 ∂μ +
      ∫ x, max (-TauCeti.Manifold.laplaceBeltrami I τ x) 0 ∂μ =
      ∫ x, |TauCeti.Manifold.laplaceBeltrami I τ x| ∂μ := by
    rw [← integral_add hi_pos hi_neg, hadd_pt]
  exact ⟨by linarith, by linarith⟩

/-- **Theorem `thm:limit_horizon_spacelike` (spacelike blowup, `Main.tex:325`).** As a sequence of
surfaces approaches a horizon from the spacelike side (`|H_k| → 0⁺` uniformly) with bounded
gradient `‖∇τ_k‖ ≤ G`, bounded reference/connection integral `≥ -B₀`, and `∫_M |Δτ_k| dV ≥ c₀ > 0`
(which is forced whenever the limit horizon cannot be isometrically embedded into `ℝ³`),
`QLE_k → +∞`. -/
theorem spacelikeQLE_tendsto_atTop_at_horizon
    (normH₀ normH τ : ℕ → M → ℝ)
    (αv₀ αH : ℕ → (x : M) → TangentSpace I x)
    (hnormH₀ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (normH₀ k))
    (hnormH₀_pos : ∀ k x, 0 < normH₀ k x)
    (hnormH : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (normH k))
    (hnormH_pos : ∀ k x, 0 < normH k x)
    (hnormH_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M, normH k x ≤ ε)
    (hαv₀ : ∀ k, ContMDiff I I.tangent ∞ (T% (αv₀ k)))
    (hαH : ∀ k, ContMDiff I I.tangent ∞ (T% (αH k)))
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    {G B₀ c₀ : ℝ} (hG : 0 ≤ G) (hc₀ : 0 < c₀)
    (hgrad_bound : ∀ k x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ≤ G)
    (hrem_bound : ∀ k,
      -B₀ ≤ ∫ x, (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
            normH₀ k x * Real.cosh (spacelikeSurfaceAngle I (normH₀ k) (τ k) x) -
          inner ℝ (αv₀ k x) (TauCeti.Manifold.mgradient I (τ k) x) -
          Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
            normH k x * Real.cosh (spacelikeSurfaceAngle I (normH k) (τ k) x) +
          inner ℝ (αH k x) (TauCeti.Manifold.mgradient I (τ k) x))
        ∂TauCeti.riemannianVolume I M)
    (hlap_lb : ∀ᶠ k in atTop,
      c₀ ≤ ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂TauCeti.riemannianVolume I M) :
    Tendsto (fun k ↦ spacelikeQLE I (normH₀ k) (normH k) (τ k) (αv₀ k)
      (fun x ↦ αH k x + TauCeti.Manifold.mgradient I (spacelikeSurfaceAngle I (normH k) (τ k)) x))
      atTop atTop := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let μ := TauCeti.riemannianVolume I M
  have hfin : IsFiniteMeasure μ := by infer_instance
  let V := μ.real Set.univ
  have hV_eq : μ.real Set.univ = V := rfl
  let S := Real.sqrt (1 + G ^ 2)
  have hS1 : 1 ≤ S := Real.one_le_sqrt.mpr (by nlinarith)
  rw [Filter.tendsto_atTop]
  intro R
  rw [Filter.eventually_atTop]
  let L := max 1 ((8 * Real.pi * R + B₀ + S / (2 * Real.exp 1) * V) / (c₀ / 2))
  have hL1 : 1 ≤ L := le_max_left _ _
  let ε := min (1 / 2 : ℝ) (Real.exp (-L))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlog_ge : L ≤ Real.log (1 / ε) := by
    have h1 : 1 / Real.exp (-L) ≤ 1 / ε :=
      one_div_le_one_div_of_le hε_pos (min_le_right _ _)
    have hexp_eq : 1 / Real.exp (-L) = Real.exp L := by
      rw [Real.exp_neg]; field_simp
    rw [hexp_eq] at h1
    calc L = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos L) h1
  obtain ⟨N₁, hN₁⟩ := hnormH_tendsto ε hε_pos
  rw [eventually_atTop] at hlap_lb
  obtain ⟨N₂, hN₂⟩ := hlap_lb
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 : N₁ ≤ k := le_of_max_le_left hk
  have hk2 : N₂ ≤ k := le_of_max_le_right hk
  let θ₀ := spacelikeSurfaceAngle I (normH₀ k) (τ k)
  let θ := spacelikeSurfaceAngle I (normH k) (τ k)
  let αv : (x : M) → TangentSpace I x := fun x ↦
    αH k x + TauCeti.Manifold.mgradient I θ x
  have hθ₀_sm : ContMDiff I 𝓘(ℝ) ∞ θ₀ :=
    contMDiff_referenceGaugeAngle (hnormH₀ k) (hnormH₀_pos k) (hτ k)
  have hθ_sm : ContMDiff I 𝓘(ℝ) ∞ θ :=
    contMDiff_referenceGaugeAngle (hnormH k) (hnormH_pos k) (hτ k)
  have hgrad_τ := contMDiff_mgradient_inf (hτ k)
  have hgrad_θ := contMDiff_mgradient_inf hθ_sm
  have hΔτ := contMDiff_laplaceBeltrami_inf (hτ k)
  have hgn_cont : Continuous (fun x ↦ ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) :=
    (Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      hgrad_τ.continuous).pow 2
  let rem : M → ℝ := fun x ↦
    Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
        normH₀ k x * Real.cosh (θ₀ x) -
      inner ℝ (αv₀ k x) (TauCeti.Manifold.mgradient I (τ k) x) -
      Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
        normH k x * Real.cosh (θ x) +
      inner ℝ (αH k x) (TauCeti.Manifold.mgradient I (τ k) x)
  have hrem_cont : Continuous rem :=
    ((((continuous_const.add hgn_cont).sqrt.mul (hnormH₀ k).continuous).mul
      (Real.continuous_cosh.comp hθ₀_sm.continuous)).sub
      (continuous_inner_tangent_hc (hαv₀ k).continuous hgrad_τ.continuous)).sub
      (((continuous_const.add hgn_cont).sqrt.mul (hnormH k).continuous).mul
        (Real.continuous_cosh.comp hθ_sm.continuous)) |>.add
      (continuous_inner_tangent_hc (hαH k).continuous hgrad_τ.continuous)
  have hpair_cont : Continuous (fun x ↦
      inner ℝ (TauCeti.Manifold.mgradient I θ x) (TauCeti.Manifold.mgradient I (τ k) x)) :=
    continuous_inner_tangent_hc hgrad_θ.continuous hgrad_τ.continuous
  have hpt : (fun x ↦ spacelikeMassDensity I (normH₀ k) (normH k) (τ k) x +
        inner ℝ (spacelikeCurrent I (normH₀ k) (normH k) (τ k) (αv₀ k) αv x)
          (TauCeti.Manifold.mgradient I (τ k) x)) =
      fun x ↦ rem x +
        inner ℝ (TauCeti.Manifold.mgradient I θ x) (TauCeti.Manifold.mgradient I (τ k) x) := by
    funext x
    have hθ₀_sinh : Real.sinh (θ₀ x) = -TauCeti.Manifold.laplaceBeltrami I (τ k) x /
        (normH₀ k x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient I (τ k) x)
          (TauCeti.Manifold.mgradient I (τ k) x))) := by
      dsimp only [θ₀]
      rw [spacelikeSurfaceAngle_def, Real.sinh_arsinh, real_inner_self_eq_norm_sq]
    have hθ_sinh : Real.sinh (θ x) = -TauCeti.Manifold.laplaceBeltrami I (τ k) x /
        (normH k x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient I (τ k) x)
          (TauCeti.Manifold.mgradient I (τ k) x))) := by
      dsimp only [θ]
      rw [spacelikeSurfaceAngle_def, Real.sinh_arsinh, real_inner_self_eq_norm_sq]
    rw [spacelikeMassDensity_add_inner_current_eq I (hnormH₀_pos k x) (hnormH_pos k x)
      hθ₀_sinh hθ_sinh]
    dsimp only [rem, αv, θ₀, θ]
    simp only [inner_add_left, real_inner_self_eq_norm_sq]
    ring
  have hibp := integral_inner_mgradient_eq_neg_mul_laplace hθ_sm (hτ k)
  have hpw_lb : ∀ x : M,
      max (TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε) -
          S / (2 * Real.exp 1) ≤
        -(θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) := by
    intro x
    set s := Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2)
    have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr
      (by linarith [sq_nonneg ‖TauCeti.Manifold.mgradient I (τ k) x‖])
    have hsS : s ≤ S := by
      dsimp only [s, S]
      apply Real.sqrt_le_sqrt
      have hg := hgrad_bound k x
      have hgn := norm_nonneg (TauCeti.Manifold.mgradient I (τ k) x)
      nlinarith
    have hsp := spacelike_angle_pairing_lower_bound (hnormH_pos k x) (hN₁ k hk1 x) hε_lt1
      hs1 hsS (TauCeti.Manifold.laplaceBeltrami I (τ k) x)
    have hθ_eq : θ x = Real.arsinh (-TauCeti.Manifold.laplaceBeltrami I (τ k) x /
        (normH k x * s)) := rfl
    rw [hθ_eq]
    linarith
  have hi_lb : Integrable (fun x ↦
      max (TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε) -
        S / (2 * Real.exp 1)) μ :=
    (((hΔτ.continuous.max continuous_const).mul continuous_const).sub
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_ub : Integrable (fun x ↦ -(θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x)) μ :=
    (hθ_sm.continuous.mul hΔτ.continuous).neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_mono := integral_mono hi_lb hi_ub hpw_lb
  have hi_max : Integrable (fun x ↦ max (TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0) μ :=
    (hΔτ.continuous.max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (hi_max.mul_const _) (integrable_const _), integral_mul_const,
    integral_const, smul_eq_mul, hV_eq,
    (integral_max_laplaceBeltrami_eq_half_integral_abs ((hτ k).of_le (by norm_num))).1] at hint_mono
  have hlog_nonneg : 0 ≤ Real.log (1 / ε) := (by linarith : (0 : ℝ) ≤ L).trans hlog_ge
  have hprod_lb : L * (c₀ / 2) ≤
      ((1 / 2 : ℝ) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ) * Real.log (1 / ε) := by
    have h1 : (1 / 2 : ℝ) * c₀ ≤
        (1 / 2 : ℝ) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ :=
      mul_le_mul_of_nonneg_left (hN₂ k hk2) (by norm_num)
    calc L * (c₀ / 2) = ((1 / 2 : ℝ) * c₀) * L := by ring
      _ ≤ ((1 / 2 : ℝ) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ) *
            Real.log (1 / ε) :=
          mul_le_mul h1 hlog_ge (by linarith) (by linarith [hc₀])
  have hL_ge : (8 * Real.pi * R + B₀ + S / (2 * Real.exp 1) * V) / (c₀ / 2) ≤ L :=
    le_max_right _ _
  have hL_mul : 8 * Real.pi * R + B₀ + S / (2 * Real.exp 1) * V ≤ L * (c₀ / 2) := by
    have hc2 : 0 < c₀ / 2 := half_pos hc₀
    rwa [div_le_iff₀ hc2] at hL_ge
  have hrem_k : -B₀ ≤ ∫ x, rem x ∂μ := hrem_bound k
  rw [spacelikeQLE_def, hpt,
    integral_add (hrem_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hpair_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hibp]
  have hpi : 0 < 8 * Real.pi := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpi, mul_comm R (8 * Real.pi)]
  rw [mul_comm V, integral_neg] at hint_mono
  dsimp only [μ] at hint_mono hrem_k hprod_lb
  linarith

/-- **Theorem `thm:limit_horizon_spacelike` (timelike blowdown, `Main.tex:327`).** As a sequence of
surfaces approaches a horizon from the timelike side (`|H_k| → 0⁻` uniformly) with strictly
sub-unit gradient `‖∇τ_k‖ ≤ G < 1`, bounded reference/connection integral `≤ B₀`, and
`∫_M |Δτ_k| dV ≥ c₀ > 0` (forced whenever the limit horizon cannot be isometrically embedded into
`ℝ³`), `QLE^{new}_k → -∞`. -/
theorem timelikeQLE_tendsto_atBot_at_horizon
    (absH0 absH τ : ℕ → M → ℝ)
    (αH0 αJ : ℕ → (x : M) → TangentSpace I x)
    (habsH0 : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH0 k))
    (habsH0_pos : ∀ k x, 0 < absH0 k x)
    (habsH : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH k))
    (habsH_pos : ∀ k x, 0 < absH k x)
    (habsH_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M, absH k x ≤ ε)
    (hαH0 : ∀ k, ContMDiff I I.tangent ∞ (T% (αH0 k)))
    (hαJ : ∀ k, ContMDiff I I.tangent ∞ (T% (αJ k)))
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    {G B₀ c₀ : ℝ} (hG1 : G < 1) (hc₀ : 0 < c₀)
    (hgrad_bound : ∀ k x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ≤ G)
    (hrem_bound : ∀ k,
      ∫ x, (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
              Real.cosh (referenceGaugeAngle I (absH0 k) (τ k) x) * absH0 k x +
            referenceGaugeAngle I (absH0 k) (τ k) x *
              TauCeti.Manifold.laplaceBeltrami I (τ k) x -
            inner ℝ (αH0 k x) (TauCeti.Manifold.mgradient I (τ k) x) +
            Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
              Real.cosh (timelikeSurfaceAngle I (absH k) (τ k) x) * absH k x +
            inner ℝ (αJ k x) (TauCeti.Manifold.mgradient I (τ k) x))
          ∂TauCeti.riemannianVolume I M ≤ B₀)
    (hlap_lb : ∀ᶠ k in atTop,
      c₀ ≤ ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂TauCeti.riemannianVolume I M) :
    Tendsto (fun k ↦ timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k))
      atTop atBot := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let μ := TauCeti.riemannianVolume I M
  have hfin : IsFiniteMeasure μ := by infer_instance
  let V := μ.real Set.univ
  have hV_eq : μ.real Set.univ = V := rfl
  rw [Filter.tendsto_atBot]
  intro R
  rw [Filter.eventually_atTop]
  let L := max 1 ((-8 * Real.pi * R + B₀ + (1 / (2 * Real.exp 1)) * V) / (c₀ / 2))
  have hL1 : 1 ≤ L := le_max_left _ _
  let ε := min (1 / 2 : ℝ) (Real.exp (-L))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlog_ge : L ≤ Real.log (1 / ε) := by
    have h1 : 1 / Real.exp (-L) ≤ 1 / ε :=
      one_div_le_one_div_of_le hε_pos (min_le_right _ _)
    have hexp_eq : 1 / Real.exp (-L) = Real.exp L := by
      rw [Real.exp_neg]; field_simp
    rw [hexp_eq] at h1
    calc L = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos L) h1
  obtain ⟨N₁, hN₁⟩ := habsH_tendsto ε hε_pos
  rw [eventually_atTop] at hlap_lb
  obtain ⟨N₂, hN₂⟩ := hlap_lb
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 : N₁ ≤ k := le_of_max_le_left hk
  have hk2 : N₂ ≤ k := le_of_max_le_right hk
  have hgrad_lt : ∀ x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ < 1 :=
    fun x ↦ (hgrad_bound k x).trans_lt hG1
  let θ₀ := referenceGaugeAngle I (absH0 k) (τ k)
  let θ := timelikeSurfaceAngle I (absH k) (τ k)
  have hθ₀_sm : ContMDiff I 𝓘(ℝ) ∞ θ₀ :=
    contMDiff_referenceGaugeAngle (habsH0 k) (habsH0_pos k) (hτ k)
  have hθ_sm : ContMDiff I 𝓘(ℝ) ∞ θ :=
    contMDiff_timelikeSurfaceAngle (habsH k) (habsH_pos k) (hτ k) hgrad_lt
  have hgrad_τ := contMDiff_mgradient_inf (hτ k)
  have hgrad_θ := contMDiff_mgradient_inf hθ_sm
  have hΔτ := contMDiff_laplaceBeltrami_inf (hτ k)
  have hgn_cont : Continuous (fun x ↦ ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) :=
    (Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      hgrad_τ.continuous).pow 2
  let rem : M → ℝ := fun x ↦
    Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
        Real.cosh (θ₀ x) * absH0 k x +
      θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x -
      inner ℝ (αH0 k x) (TauCeti.Manifold.mgradient I (τ k) x) +
      Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
        Real.cosh (θ x) * absH k x +
      inner ℝ (αJ k x) (TauCeti.Manifold.mgradient I (τ k) x)
  have hrem_cont : Continuous rem :=
    (((((continuous_const.add hgn_cont).sqrt.mul (Real.continuous_cosh.comp hθ₀_sm.continuous)).mul
      (habsH0 k).continuous).add (hθ₀_sm.continuous.mul hΔτ.continuous)).sub
      (continuous_inner_tangent_hc (hαH0 k).continuous hgrad_τ.continuous)).add
      (((continuous_const.sub hgn_cont).sqrt.mul (Real.continuous_cosh.comp hθ_sm.continuous)).mul
        (habsH k).continuous) |>.add
      (continuous_inner_tangent_hc (hαJ k).continuous hgrad_τ.continuous)
  have hpair_cont : Continuous (fun x ↦
      inner ℝ (TauCeti.Manifold.mgradient I θ x) (TauCeti.Manifold.mgradient I (τ k) x)) :=
    continuous_inner_tangent_hc hgrad_θ.continuous hgrad_τ.continuous
  have hpt : (fun x ↦ (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
          Real.cosh (θ₀ x) * absH0 k x +
        θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x -
        inner ℝ (αH0 k x) (TauCeti.Manifold.mgradient I (τ k) x)) -
      (-Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
          Real.cosh (θ x) * absH k x -
        inner ℝ (TauCeti.Manifold.mgradient I θ x) (TauCeti.Manifold.mgradient I (τ k) x) -
        inner ℝ (αJ k x) (TauCeti.Manifold.mgradient I (τ k) x))) =
      fun x ↦ rem x +
        inner ℝ (TauCeti.Manifold.mgradient I θ x) (TauCeti.Manifold.mgradient I (τ k) x) := by
    funext x; dsimp only [rem]; ring
  have hibp := integral_inner_mgradient_eq_neg_mul_laplace hθ_sm (hτ k)
  have hpw_ub : ∀ x : M,
      -(θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) ≤
        -(max (-TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε)) +
          1 / (2 * Real.exp 1) := by
    intro x
    have hsub_pos : 0 < 1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2 := by
      nlinarith [hgrad_lt x, norm_nonneg (TauCeti.Manifold.mgradient I (τ k) x)]
    set s := Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2)
    have hs0 : 0 < s := Real.sqrt_pos.mpr hsub_pos
    have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr
      (by linarith [sq_nonneg ‖TauCeti.Manifold.mgradient I (τ k) x‖])
    have htl := timelike_angle_pairing_upper_bound (habsH_pos k x) (hN₁ k hk1 x) hε_lt1
      hs0 hs1 (TauCeti.Manifold.laplaceBeltrami I (τ k) x)
    have hθ_eq : θ x = Real.arsinh (TauCeti.Manifold.laplaceBeltrami I (τ k) x /
        (absH k x * s)) := rfl
    rw [hθ_eq]
    linarith
  have hi_lb : Integrable (fun x ↦ -(θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x)) μ :=
    (hθ_sm.continuous.mul hΔτ.continuous).neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_ub : Integrable (fun x ↦
      -(max (-TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε)) +
        1 / (2 * Real.exp 1)) μ :=
    (((hΔτ.continuous.neg.max continuous_const).mul continuous_const).neg.add
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_mono := integral_mono hi_lb hi_ub hpw_ub
  have hi_max : Integrable (fun x ↦ max (-TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0) μ :=
    (hΔτ.continuous.neg.max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_neg_max : Integrable (fun x ↦
      -(max (-TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε))) μ :=
    ((hΔτ.continuous.neg.max continuous_const).mul continuous_const).neg
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi_neg_max (integrable_const _), integral_neg, integral_neg,
    integral_mul_const, integral_const, smul_eq_mul, hV_eq,
    (integral_max_laplaceBeltrami_eq_half_integral_abs ((hτ k).of_le (by norm_num))).2] at hint_mono
  have hlog_nonneg : 0 ≤ Real.log (1 / ε) := (by linarith : (0 : ℝ) ≤ L).trans hlog_ge
  have hprod_lb : L * (c₀ / 2) ≤
      ((1 / 2 : ℝ) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ) * Real.log (1 / ε) := by
    have h1 : (1 / 2 : ℝ) * c₀ ≤
        (1 / 2 : ℝ) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ :=
      mul_le_mul_of_nonneg_left (hN₂ k hk2) (by norm_num)
    calc L * (c₀ / 2) = ((1 / 2 : ℝ) * c₀) * L := by ring
      _ ≤ ((1 / 2 : ℝ) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ) *
            Real.log (1 / ε) :=
          mul_le_mul h1 hlog_ge (by linarith) (by linarith [hc₀])
  have hL_ge : (-8 * Real.pi * R + B₀ + (1 / (2 * Real.exp 1)) * V) / (c₀ / 2) ≤ L :=
    le_max_right _ _
  have hL_mul : -8 * Real.pi * R + B₀ + (1 / (2 * Real.exp 1)) * V ≤ L * (c₀ / 2) := by
    have hc2 : 0 < c₀ / 2 := half_pos hc₀
    rwa [div_le_iff₀ hc2] at hL_ge
  have hrem_k : ∫ x, rem x ∂μ ≤ B₀ := hrem_bound k
  rw [timelikeQLE_def, hpt,
    integral_add (hrem_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hpair_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hibp]
  have hpi : 0 < 8 * Real.pi := by positivity
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hpi, mul_comm R (8 * Real.pi)]
  rw [mul_comm V] at hint_mono
  dsimp only [μ] at hint_mono hrem_k hprod_lb
  linarith

/-- **Theorem `thm:limit_horizon_spacelike` (non-solvability of spacelike OEE, `Main.tex:329`).**
When `spacelikeQLE_k → +∞` while `0 ≤ |H_{0,k}| ≤ H_max`, the optimal embedding equation
`div j_k = 0` has no smooth solution for sufficiently large `k`. -/
theorem no_spacelikeOEE_solution_near_horizon
    (normH₀ normH τ : ℕ → M → ℝ)
    (αv₀ αv : ℕ → (x : M) → TangentSpace I x)
    (hnormH₀_cont : ∀ k, Continuous (normH₀ k))
    (hnormH_cont : ∀ k, Continuous (normH k))
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    (hj : ∀ k, ContMDiff I I.tangent 1
      (T% (spacelikeCurrent I (normH₀ k) (normH k) (τ k) (αv₀ k) (αv k))))
    {H_max : ℝ} (hH_max : 0 ≤ H_max)
    (hnormH₀_nonneg : ∀ k x, 0 ≤ normH₀ k x)
    (hnormH₀_le : ∀ k x, normH₀ k x ≤ H_max)
    (hblowup : Tendsto (fun k ↦ spacelikeQLE I (normH₀ k) (normH k) (τ k) (αv₀ k) (αv k))
      atTop atTop) :
    ∃ N : ℕ, ∀ k ≥ N,
      ¬ ∀ x : M, TauCeti.Manifold.divergence I
        (spacelikeCurrent I (normH₀ k) (normH k) (τ k) (αv₀ k) (αv k)) x = 0 := by
  let μ := TauCeti.riemannianVolume I M
  have hfin : IsFiniteMeasure μ := by infer_instance
  let V := μ.real Set.univ
  rw [Filter.tendsto_atTop] at hblowup
  have hev := hblowup ((1 / (8 * Real.pi)) * (H_max * V) + 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun k hk hdiv ↦ ?_⟩
  have hqle_eq := spacelikeQLE_eq_spacelikeQLM_of_divergence_eq_zero I (hnormH₀_cont k)
    (hnormH_cont k) ((hτ k).of_le (by norm_num)) (hj k) hdiv
  have hpw : ∀ x : M, spacelikeMassDensity I (normH₀ k) (normH k) (τ k) x ≤ H_max := by
    intro x
    rw [spacelikeMassDensity_def]
    set g := inner ℝ (TauCeti.Manifold.mgradient I (τ k) x)
      (TauCeti.Manifold.mgradient I (τ k) x)
    have hgnn : 0 ≤ g := real_inner_self_nonneg
    set q := TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 / (1 + g)
    have hqnn : 0 ≤ q := by positivity
    have hs1 : 1 ≤ Real.sqrt (1 + g) := Real.one_le_sqrt.mpr (by linarith)
    have hnum_le : Real.sqrt (normH₀ k x ^ 2 + q) - Real.sqrt (normH k x ^ 2 + q) ≤ H_max := by
      have h1 : Real.sqrt (normH₀ k x ^ 2 + q) ≤ |normH₀ k x| + Real.sqrt q := by
        have hsq : (|normH₀ k x| + Real.sqrt q) ^ 2 =
            normH₀ k x ^ 2 + 2 * |normH₀ k x| * Real.sqrt q + q := by
          rw [add_sq, sq_abs, Real.sq_sqrt hqnn]
        have hle : normH₀ k x ^ 2 + q ≤ (|normH₀ k x| + Real.sqrt q) ^ 2 := by
          nlinarith [abs_nonneg (normH₀ k x), Real.sqrt_nonneg q]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ |normH₀ k x| + Real.sqrt q)]
        exact Real.sqrt_le_sqrt hle
      have h2 : Real.sqrt q ≤ Real.sqrt (normH k x ^ 2 + q) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (normH k x)])
      rw [abs_of_nonneg (hnormH₀_nonneg k x)] at h1
      linarith [hnormH₀_le k x]
    rcases le_or_gt (Real.sqrt (normH₀ k x ^ 2 + q) - Real.sqrt (normH k x ^ 2 + q)) 0 with hn | hp
    · exact (div_nonpos_of_nonpos_of_nonneg hn (Real.sqrt_nonneg _)).trans hH_max
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
  have hint_mono : ∫ x, spacelikeMassDensity I (normH₀ k) (normH k) (τ k) x ∂μ ≤
      ∫ _ : M, H_max ∂μ :=
    integral_mono
      ((continuous_spacelikeMassDensity I (hnormH₀_cont k) (hnormH_cont k)
        ((hτ k).of_le (by norm_num))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (integrable_const _) hpw
  rw [integral_const, smul_eq_mul, mul_comm V H_max] at hint_mono
  have hqlm_le : spacelikeQLM I (normH₀ k) (normH k) (τ k) ≤
      (1 / (8 * Real.pi)) * (H_max * V) := by
    rw [spacelikeQLM_def]
    exact mul_le_mul_of_nonneg_left hint_mono (by positivity)
  have hqle_ge := hN k hk
  linarith

/-- **Theorem `thm:limit_horizon_spacelike` (non-solvability of timelike OEE, `Main.tex:329`).**
When `timelikeQLE_k → -∞` with `0 ≤ |H_{0,k}|` and `0 ≤ |H_k|`, the optimal embedding equation
`div j^{new}_k = 0` has no smooth solution for sufficiently large `k` because any solution would
satisfy `QLE^{new}_k = QLM^{new}_k ≥ 0`. -/
theorem no_timelikeOEE_solution_near_horizon
    (absH0 absH τ : ℕ → M → ℝ)
    (αH0 αJ : ℕ → (x : M) → TangentSpace I x)
    (habsH0 : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH0 k))
    (habsH0_pos : ∀ k x, 0 < absH0 k x)
    (habsH : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH k))
    (habsH_pos : ∀ k x, 0 < absH k x)
    (hαH0 : ∀ k, ContMDiff I I.tangent ∞ (T% (αH0 k)))
    (hαJ : ∀ k, ContMDiff I I.tangent ∞ (T% (αJ k)))
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    (hgrad : ∀ k x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ < 1)
    (hblowdown : Tendsto (fun k ↦ timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k))
      atTop atBot) :
    ∃ N : ℕ, ∀ k ≥ N,
      ¬ ∀ x : M, TauCeti.Manifold.divergence I
        (timelikeCurrent I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k)) x = 0 := by
  rw [Filter.tendsto_atBot] at hblowdown
  have hev := hblowdown (-1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun k hk hdiv ↦ ?_⟩
  have hqle_eq := timelikeQLE_eq_timelikeQLM_of_divergence_eq_zero (I := I)
    (absH0 k) (absH k) (αH0 k) (αJ k) (τ k)
    (habsH0 k) (habsH0_pos k) (habsH k) (habsH_pos k) (hαH0 k) (hαJ k) (hτ k) (hgrad k) hdiv
  have hnonneg := timelikeQLM_nonneg (I := I) (absH0 k) (absH k) (τ k)
    (fun x ↦ (habsH0_pos k x).le) (fun x ↦ (habsH_pos k x).le)
  have hqle_le := hN k hk
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_div_ne_zero_hc {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hg_ne : ∀ x, g x ≠ 0) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ f x / g x) :=
  (hf.mul (hg.inv₀ hg_ne)).congr fun x ↦ (div_eq_mul_inv (f x) (g x)).symm

omit [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
lemma contMDiff_spacelikeCurrent {normH₀ normH τ : M → ℝ}
    {αv₀ αv : (x : M) → TangentSpace I x}
    (hnormH₀ : ContMDiff I 𝓘(ℝ) ∞ normH₀) (hnormH₀_pos : ∀ x, 0 < normH₀ x)
    (hnormH : ContMDiff I 𝓘(ℝ) ∞ normH) (hnormH_pos : ∀ x, 0 < normH x)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hαv₀ : ContMDiff I I.tangent ∞ (T% αv₀))
    (hαv : ContMDiff I I.tangent ∞ (T% αv)) :
    ContMDiff I I.tangent 1 (T% (spacelikeCurrent I normH₀ normH τ αv₀ αv)) := by
  have hgn := contMDiff_norm_sq_mgradient_inf hτ
  have hΔ := contMDiff_laplaceBeltrami_inf hτ
  have hgrad_τ := contMDiff_mgradient_inf hτ
  have h1grad : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
    contMDiff_const.add hgn
  have h1grad_pos : ∀ x, 0 < 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := fun x ↦ by
    positivity
  have hquot : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
      TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
        (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) :=
    contMDiff_div_ne_zero_hc (hΔ.pow 2) h1grad fun x ↦ (h1grad_pos x).ne'
  have hrad₀ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
      normH₀ x ^ 2 +
        TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
          (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) :=
    (hnormH₀.pow 2).add hquot
  have hr₀ := contMDiff_sqrt_pos hrad₀ fun x ↦ by
    have : 0 ≤ TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
        (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) := by positivity
    linarith [sq_pos_of_pos (hnormH₀_pos x)]
  have hrad : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
      normH x ^ 2 +
        TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
          (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) :=
    (hnormH.pow 2).add hquot
  have hr := contMDiff_sqrt_pos hrad fun x ↦ by
    have : 0 ≤ TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
        (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) := by positivity
    linarith [sq_pos_of_pos (hnormH_pos x)]
  have hdiff : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
      Real.sqrt (normH₀ x ^ 2 + TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
          (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) -
        Real.sqrt (normH x ^ 2 + TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
          (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2))) :=
    hr₀.sub hr
  have hρ : ContMDiff I 𝓘(ℝ) ∞ (spacelikeMassDensity I normH₀ normH τ) := by
    refine (contMDiff_div_ne_zero_hc hdiff (contMDiff_sqrt_pos h1grad h1grad_pos)
      fun x ↦ (Real.sqrt_pos.mpr (h1grad_pos x)).ne').congr fun x ↦ ?_
    rw [spacelikeMassDensity_def, real_inner_self_eq_norm_sq]
  have heq : (T% (spacelikeCurrent I normH₀ normH τ αv₀ αv)) =
      fun x ↦ TotalSpace.mk' E x
        (spacelikeMassDensity I normH₀ normH τ x • TauCeti.Manifold.mgradient I τ x -
          αv₀ x + αv x) := by
    funext x; exact congrArg (TotalSpace.mk' E x) (spacelikeCurrent_def I normH₀ normH τ αv₀ αv x)
  rw [heq]
  exact (((hρ.smul_section hgrad_τ).sub_section hαv₀).add_section hαv).of_le (by norm_num)

/-- On a closed connected smooth Riemannian manifold `M` admitting no `C^∞` isometric embedding
into `ℝ³`, if `Δτ_k → Δτ_lim` uniformly where `τ_lim = -⟨X_lim, T₀⟩` comes from a `C^∞`
Minkowski isometric embedding `X_lim : M → ℝ^{3,1}`, then `∫_M |Δτ_k| dV` stays uniformly
positive for all sufficiently large `k`. -/
theorem eventually_integral_abs_laplaceBeltrami_ge_of_not_isometricEmbedding_R3
    [ConnectedSpace M]
    (τ : ℕ → M → ℝ) (X_lim : M → Fin 4 → ℝ) (T₀ : Fin 4 → ℝ)
    (hno_emb : ¬ ∃ X₀ : M → EuclideanSpace ℝ (Fin 3),
      PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ X₀)
    (hX_lim : IsMinkowskiIsometricEmbedding I ∞ X_lim)
    (hT₀ : IsFutureTimelikeMinkowski T₀)
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    (hlap_conv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M,
      |TauCeti.Manifold.laplaceBeltrami I (τ k) x -
        TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X_lim T₀) x| ≤ ε) :
    ∃ c₀ > 0, ∀ᶠ k in atTop,
      c₀ ≤ ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂TauCeti.riemannianVolume I M := by
  let _ := IsContMDiffRiemannianBundle.of_le (IB := I) (n := ∞) (n' := 1)
    (F := E) (E := fun x : M ↦ TangentSpace I x) (by decide)
  let μ := TauCeti.riemannianVolume I M
  have hfin : IsFiniteMeasure μ := by infer_instance
  let τ_lim := minkowskiTimeFunction X_lim T₀
  let I_lim := ∫ x : M, |TauCeti.Manifold.laplaceBeltrami I τ_lim x| ∂μ
  have hI_pos : 0 < I_lim :=
    integral_abs_laplaceBeltrami_pos_of_not_isometricEmbedding_R3
      I hno_emb hX_lim hT₀
  let V := μ.real Set.univ
  let eps := I_lim / (2 * (V + 1))
  have heps_pos : 0 < eps := div_pos hI_pos (by positivity)
  have heps_V : eps * V ≤ I_lim / 2 := by
    have hV_lt : V ≤ V + 1 := by linarith
    have hmul : eps * V ≤ eps * (V + 1) := mul_le_mul_of_nonneg_left hV_lt heps_pos.le
    have heq : eps * (V + 1) = I_lim / 2 := by
      dsimp only [eps]
      field_simp [(by positivity : V + 1 ≠ 0)]
    linarith
  obtain ⟨N, hN⟩ := hlap_conv eps heps_pos
  have hτ_lim : ContMDiff I 𝓘(ℝ) 2 τ_lim :=
    ((minkowskiTimeFunctional T₀).contDiff.contMDiff.comp hX_lim.1).of_le (by norm_num)
  have hΔ_lim_cont : Continuous (fun x ↦ |TauCeti.Manifold.laplaceBeltrami I τ_lim x|) :=
    (TauCeti.Manifold.continuous_laplaceBeltrami hτ_lim).abs
  refine ⟨I_lim / 2, half_pos hI_pos, ?_⟩
  rw [eventually_atTop]
  refine ⟨N, fun k hk ↦ ?_⟩
  have hΔk_cont : Continuous (fun x ↦ |TauCeti.Manifold.laplaceBeltrami I (τ k) x|) :=
    (TauCeti.Manifold.continuous_laplaceBeltrami ((hτ k).of_le (by norm_num))).abs
  have hpw : ∀ x : M,
      |TauCeti.Manifold.laplaceBeltrami I τ_lim x| - eps ≤
        |TauCeti.Manifold.laplaceBeltrami I (τ k) x| := fun x ↦ by
    have hdiff := hN k hk x
    have htri := abs_sub_abs_le_abs_sub
      (TauCeti.Manifold.laplaceBeltrami I τ_lim x)
      (TauCeti.Manifold.laplaceBeltrami I (τ k) x)
    rw [abs_sub_comm] at htri
    linarith
  have hi_lb : Integrable (fun x ↦ |TauCeti.Manifold.laplaceBeltrami I τ_lim x| - eps) μ :=
    (hΔ_lim_cont.sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_ub : Integrable (fun x ↦ |TauCeti.Manifold.laplaceBeltrami I (τ k) x|) μ :=
    hΔk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint := integral_mono hi_lb hi_ub hpw
  rw [integral_sub
    (hΔ_lim_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _), integral_const, smul_eq_mul, mul_comm V eps] at hint
  change I_lim - eps * V ≤ ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ at hint
  linarith

/-- **Theorem `thm:limit_horizon_spacelike` (spacelike blowup + OEE non-solvability under
non-`ℝ³`-embeddability, `Main.tex:323–331`).** Combines the non-embeddability Laplacian lower
bound with `spacelikeQLE_tendsto_atTop_at_horizon` and `no_spacelikeOEE_solution_near_horizon`. -/
theorem spacelikeQLE_tendsto_atTop_and_no_OEE_of_not_isometricEmbedding_R3
    [ConnectedSpace M]
    (normH₀ normH τ : ℕ → M → ℝ)
    (αv₀ αH : ℕ → (x : M) → TangentSpace I x)
    (X_lim : M → Fin 4 → ℝ) (T₀ : Fin 4 → ℝ)
    (hno_emb : ¬ ∃ X₀ : M → EuclideanSpace ℝ (Fin 3),
      PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ X₀)
    (hX_lim : IsMinkowskiIsometricEmbedding I ∞ X_lim)
    (hT₀ : IsFutureTimelikeMinkowski T₀)
    (hnormH₀ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (normH₀ k))
    (hnormH₀_pos : ∀ k x, 0 < normH₀ k x)
    {H_max : ℝ} (hH_max : 0 ≤ H_max)
    (hnormH₀_le : ∀ k x, normH₀ k x ≤ H_max)
    (hnormH : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (normH k))
    (hnormH_pos : ∀ k x, 0 < normH k x)
    (hnormH_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M, normH k x ≤ ε)
    (hαv₀ : ∀ k, ContMDiff I I.tangent ∞ (T% (αv₀ k)))
    (hαH : ∀ k, ContMDiff I I.tangent ∞ (T% (αH k)))
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    {G B₀ : ℝ} (hG : 0 ≤ G)
    (hgrad_bound : ∀ k x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ≤ G)
    (hlap_conv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M,
      |TauCeti.Manifold.laplaceBeltrami I (τ k) x -
        TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X_lim T₀) x| ≤ ε)
    (hrem_bound : ∀ k,
      -B₀ ≤ ∫ x, (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
            normH₀ k x * Real.cosh (spacelikeSurfaceAngle I (normH₀ k) (τ k) x) -
          inner ℝ (αv₀ k x) (TauCeti.Manifold.mgradient I (τ k) x) -
          Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
            normH k x * Real.cosh (spacelikeSurfaceAngle I (normH k) (τ k) x) +
          inner ℝ (αH k x) (TauCeti.Manifold.mgradient I (τ k) x))
        ∂TauCeti.riemannianVolume I M) :
    let αv : ℕ → (x : M) → TangentSpace I x := fun k x ↦
      αH k x + TauCeti.Manifold.mgradient I (spacelikeSurfaceAngle I (normH k) (τ k)) x
    Tendsto (fun k ↦ spacelikeQLE I (normH₀ k) (normH k) (τ k) (αv₀ k) (αv k))
        atTop atTop ∧
      ∃ N : ℕ, ∀ k ≥ N,
        ¬ ∀ x : M, TauCeti.Manifold.divergence I
          (spacelikeCurrent I (normH₀ k) (normH k) (τ k) (αv₀ k) (αv k)) x = 0 := by
  intro αv
  obtain ⟨c₀, hc₀, hlap_lb⟩ :=
    eventually_integral_abs_laplaceBeltrami_ge_of_not_isometricEmbedding_R3
      τ X_lim T₀ hno_emb hX_lim hT₀ hτ hlap_conv
  have hblowup : Tendsto (fun k ↦ spacelikeQLE I (normH₀ k) (normH k) (τ k) (αv₀ k) (αv k))
      atTop atTop :=
    spacelikeQLE_tendsto_atTop_at_horizon normH₀ normH τ αv₀ αH
      hnormH₀ hnormH₀_pos hnormH hnormH_pos hnormH_tendsto hαv₀ hαH hτ
      hG hc₀ hgrad_bound hrem_bound hlap_lb
  have hαv_sm : ∀ k, ContMDiff I I.tangent ∞ (T% (αv k)) := fun k ↦ by
    have hθ_sm : ContMDiff I 𝓘(ℝ) ∞ (spacelikeSurfaceAngle I (normH k) (τ k)) :=
      contMDiff_referenceGaugeAngle (hnormH k) (hnormH_pos k) (hτ k)
    exact (hαH k).add_section (contMDiff_mgradient_inf hθ_sm)
  have hj_sm : ∀ k, ContMDiff I I.tangent 1
      (T% (spacelikeCurrent I (normH₀ k) (normH k) (τ k) (αv₀ k) (αv k))) := fun k ↦
    contMDiff_spacelikeCurrent (hnormH₀ k) (hnormH₀_pos k) (hnormH k) (hnormH_pos k) (hτ k)
      (hαv₀ k) (hαv_sm k)
  refine ⟨hblowup, no_spacelikeOEE_solution_near_horizon normH₀ normH τ αv₀ αv
    (fun k ↦ (hnormH₀ k).continuous) (fun k ↦ (hnormH k).continuous) hτ hj_sm
    hH_max (fun k x ↦ (hnormH₀_pos k x).le) hnormH₀_le hblowup⟩

/-- **Theorem `thm:limit_horizon_spacelike` (timelike blowdown + OEE non-solvability under
non-`ℝ³`-embeddability, `Main.tex:323–331`).** Combines the non-embeddability Laplacian lower
bound with `timelikeQLE_tendsto_atBot_at_horizon` and `no_timelikeOEE_solution_near_horizon`. -/
theorem timelikeQLE_tendsto_atBot_and_no_OEE_of_not_isometricEmbedding_R3
    [ConnectedSpace M]
    (absH0 absH τ : ℕ → M → ℝ)
    (αH0 αJ : ℕ → (x : M) → TangentSpace I x)
    (X_lim : M → Fin 4 → ℝ) (T₀ : Fin 4 → ℝ)
    (hno_emb : ¬ ∃ X₀ : M → EuclideanSpace ℝ (Fin 3),
      PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ X₀)
    (hX_lim : IsMinkowskiIsometricEmbedding I ∞ X_lim)
    (hT₀ : IsFutureTimelikeMinkowski T₀)
    (habsH0 : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH0 k))
    (habsH0_pos : ∀ k x, 0 < absH0 k x)
    (habsH : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH k))
    (habsH_pos : ∀ k x, 0 < absH k x)
    (habsH_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M, absH k x ≤ ε)
    (hαH0 : ∀ k, ContMDiff I I.tangent ∞ (T% (αH0 k)))
    (hαJ : ∀ k, ContMDiff I I.tangent ∞ (T% (αJ k)))
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    {G B₀ : ℝ} (hG1 : G < 1)
    (hgrad_bound : ∀ k x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ≤ G)
    (hlap_conv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M,
      |TauCeti.Manifold.laplaceBeltrami I (τ k) x -
        TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X_lim T₀) x| ≤ ε)
    (hrem_bound : ∀ k,
      ∫ x, (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
              Real.cosh (referenceGaugeAngle I (absH0 k) (τ k) x) * absH0 k x +
            referenceGaugeAngle I (absH0 k) (τ k) x *
              TauCeti.Manifold.laplaceBeltrami I (τ k) x -
            inner ℝ (αH0 k x) (TauCeti.Manifold.mgradient I (τ k) x) +
            Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
              Real.cosh (timelikeSurfaceAngle I (absH k) (τ k) x) * absH k x +
            inner ℝ (αJ k x) (TauCeti.Manifold.mgradient I (τ k) x))
          ∂TauCeti.riemannianVolume I M ≤ B₀) :
    Tendsto (fun k ↦ timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k))
        atTop atBot ∧
      ∃ N : ℕ, ∀ k ≥ N,
        ¬ ∀ x : M, TauCeti.Manifold.divergence I
          (timelikeCurrent I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k)) x = 0 := by
  obtain ⟨c₀, hc₀, hlap_lb⟩ :=
    eventually_integral_abs_laplaceBeltrami_ge_of_not_isometricEmbedding_R3
      τ X_lim T₀ hno_emb hX_lim hT₀ hτ hlap_conv
  have hblowdown : Tendsto (fun k ↦ timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k))
      atTop atBot :=
    timelikeQLE_tendsto_atBot_at_horizon absH0 absH τ αH0 αJ
      habsH0 habsH0_pos habsH habsH_pos habsH_tendsto hαH0 hαJ hτ
      hG1 hc₀ hgrad_bound hrem_bound hlap_lb
  refine ⟨hblowdown, no_timelikeOEE_solution_near_horizon absH0 absH τ αH0 αJ
    habsH0 habsH0_pos habsH habsH_pos hαH0 hαJ hτ
    (fun k x ↦ (hgrad_bound k x).trans_lt hG1) hblowdown⟩

end ClosedManifoldHorizonLimits

end HorizonBlowup

end Papers.arxiv_2407_00593
end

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
public import Papers.arxiv_2407_00593.TimelikeFrame
public import Papers.arxiv_2407_00593.TimelikeQLE
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continuity of Quasi-Local Energy Across an $\mathbb{R}^3$-Embeddable Horizon

This module formalizes the $\mathbb{R}^3$-embeddable horizon continuity remark in Section 3.3
(`subsec:continuity_horizon`, lines 332–335) and Section 3.4 (line 353) of Zhao, Yau, and
Andersson (`arXiv:2407.00593v1`), proving that when
$|\Delta\tau_k| \le C |H_k| \sqrt{1 \pm |\nabla\tau_k|^2}$
with $|H_k| \to 0$ uniformly and $|H_{0,k}| \to |H_0|$ uniformly, both $\mathrm{QLE}$ and
$\mathrm{QLE}^{\mathrm{new}}$ converge to $\frac{1}{8\pi}\int_\Sigma |H_0|\,dV$.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* `integral_norm_sq_mgradient_tendsto_zero_of_ratio_bound`
* `spacelikeQLE_tendsto_horizon_area_integral`
* `timelikeQLE_tendsto_horizon_area_integral`

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2407.00593v1`), Section 3.3
(lines 332–335) and Section 3.4 (line 353).
-/

@[expose] public section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2407_00593

private lemma arsinh_le_self {y : ℝ} (hy : 0 ≤ y) : Real.arsinh y ≤ y := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.sinh t - t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun t _ ↦
        ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ ?_)
    have hd : deriv (fun t : ℝ ↦ Real.sinh t - t) t = Real.cosh t - 1 :=
      ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv
    rw [hd]
    linarith [Real.one_le_cosh t]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [Real.sinh_zero, sub_self, sub_nonneg] at h0
  calc Real.arsinh y ≤ Real.arsinh (Real.sinh y) := Real.arsinh_strictMono.monotone h0
    _ = y := Real.arsinh_sinh y

private lemma mul_le_add_sq_div {a δ : ℝ} (hδ : 0 < δ) : a ≤ δ + a ^ 2 / (4 * δ) := by
  have hsq_nn : 0 ≤ (a - 2 * δ) ^ 2 := sq_nonneg _
  have h1 : a * (4 * δ) ≤ (δ + a ^ 2 / (4 * δ)) * (4 * δ) := by
    have hmul_div : (δ + a ^ 2 / (4 * δ)) * (4 * δ) = 4 * δ ^ 2 + a ^ 2 := by
      field_simp [hδ.ne']
    linarith
  exact le_of_mul_le_mul_right h1 (by positivity)

section EmbeddableHorizonContinuity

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
private lemma continuous_inner_tangent_he {V W : (x : M) → TangentSpace I x}
    (hV : Continuous (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (hW : Continuous (fun x ↦ (⟨x, W x⟩ : TangentBundle I M))) :
    Continuous (fun x ↦ inner ℝ (V x) (W x)) :=
  Continuous.inner_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hV hW

/-! ### 4. Continuity Across an $\mathbb{R}^3$-Embeddable Horizon (`Main.tex:332–335, 353`) -/

/-- When `|τ_k - c_k| ≤ M_τ`, `|Δτ_k| ≤ C * |H_k| * S`, and `|H_k| → 0` uniformly on a closed
smooth Riemannian manifold `M`, `∫_M ‖∇τ_k‖² dV → 0`. -/
theorem integral_norm_sq_mgradient_tendsto_zero_of_ratio_bound
    (absH τ : ℕ → M → ℝ) (c : ℕ → ℝ)
    (habsH_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M, absH k x ≤ ε)
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    {M_τ C S : ℝ} (hM_τ : 0 ≤ M_τ) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hτ_osc : ∀ k x, |τ k x - c k| ≤ M_τ)
    (hlap_ratio : ∀ k x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤ C * absH k x * S) :
    Tendsto (fun k ↦ ∫ x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2
      ∂TauCeti.riemannianVolume I M) atTop (nhds 0) := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let μ := TauCeti.riemannianVolume I M
  have _ : IsFiniteMeasure μ := by infer_instance
  let V := μ.real Set.univ
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  rw [Metric.tendsto_atTop]
  intro η hη
  let denom := M_τ * C * S * V + 1
  have hdenom_pos : 0 < denom := by positivity
  obtain ⟨N, hN⟩ := habsH_tendsto (η / denom) (div_pos hη hdenom_pos)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hgrad_τ := contMDiff_mgradient_inf (hτ k)
  have hΔτ := contMDiff_laplaceBeltrami_inf (hτ k)
  let τ_shift : M → ℝ := fun x ↦ τ k x - c k
  have hshift_sm : ContMDiff I 𝓘(ℝ) ∞ τ_shift := (hτ k).sub contMDiff_const
  have hgrad_shift : TauCeti.Manifold.mgradient I τ_shift = TauCeti.Manifold.mgradient I (τ k) := by
    funext x
    have hd1 := ((hτ k).of_le (by norm_num)).mdifferentiable one_ne_zero
    have hd2 : MDifferentiable I 𝓘(ℝ) (fun _ : M ↦ c k) := fun _ ↦ mdifferentiableAt_const
    have hsub : τ_shift = τ k + (-fun _ : M ↦ c k) := rfl
    rw [hsub, TauCeti.Manifold.mgradient_add (I := I) hd1 hd2.neg]
    simp only [Pi.add_apply, TauCeti.Manifold.mgradient_neg, TauCeti.Manifold.mgradient_const,
      Pi.zero_apply, neg_zero, add_zero]
  have hibp := TauCeti.Manifold.integral_mul_laplaceBeltrami (I := I)
    (hshift_sm.of_le (by norm_num)) (HasCompactSupport.of_compactSpace τ_shift)
    ((hτ k).of_le (by norm_num))
  rw [hgrad_shift] at hibp
  have hint_gn : ∫ x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2 ∂μ =
      -∫ x, τ_shift x * TauCeti.Manifold.laplaceBeltrami I (τ k) x ∂μ := by
    have heq : (fun x ↦ ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) =
        fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I (τ k) x)
          (TauCeti.Manifold.mgradient I (τ k) x) := by
      funext x; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]; linarith
  have hpw_bound : ∀ x : M,
      -(τ_shift x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) ≤
        M_τ * C * (η / denom) * S := by
    intro x
    have h1 : -(τ_shift x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) ≤
        |τ_shift x| * |TauCeti.Manifold.laplaceBeltrami I (τ k) x| := by
      rw [← abs_mul]
      exact neg_le_abs _
    have h2 : |τ_shift x| * |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤
        M_τ * (C * (η / denom) * S) := by
      apply mul_le_mul (hτ_osc k x) _ (abs_nonneg _) hM_τ
      calc |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
          ≤ C * absH k x * S := hlap_ratio k x
        _ ≤ C * (η / denom) * S := by
            have hH_le := hN k hk x
            have hCS : 0 ≤ C * S := mul_nonneg hC hS
            nlinarith
    linarith
  have hi_neg : Integrable
      (fun x ↦ -(τ_shift x * TauCeti.Manifold.laplaceBeltrami I (τ k) x)) μ :=
    (hshift_sm.continuous.mul hΔτ.continuous).neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_mono := integral_mono hi_neg (integrable_const _) hpw_bound
  rw [integral_neg, integral_const, smul_eq_mul, mul_comm V] at hint_mono
  have hnonneg : 0 ≤ ∫ x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hint_gn]
  have hlt : M_τ * C * (η / denom) * S * V < η := by
    have heq : M_τ * C * (η / denom) * S * V = η * (M_τ * C * S * V / denom) := by ring
    rw [heq]
    have hfrac : M_τ * C * S * V / denom < 1 := by
      rw [div_lt_one hdenom_pos]
      dsimp only [denom]; linarith
    nlinarith
  exact hint_mono.trans_lt hlt

omit [FiniteDimensional ℝ E] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_pos_upper_bound_of_continuous {f : M → ℝ} (hf : Continuous f) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : M, f x ≤ B := by
  rcases isEmpty_or_nonempty M with hempty | _
  · exact ⟨1, zero_lt_one, fun x ↦ hempty.elim x⟩
  · obtain ⟨xmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
    refine ⟨max (f xmax) 0 + 1, by positivity, fun x ↦ ?_⟩
    have hx : f x ≤ f xmax := hmax (Set.mem_univ x)
    linarith [le_max_left (f xmax) 0]

private lemma arsinh_abs_le_of_abs_le {y C : ℝ} (hy : |y| ≤ C) :
    |Real.arsinh y| ≤ Real.arsinh C := by
  rw [abs_le] at hy ⊢
  refine ⟨?_, Real.arsinh_strictMono.monotone hy.2⟩
  rw [← Real.arsinh_neg]
  exact Real.arsinh_strictMono.monotone hy.1

private lemma sqrt_add_sq_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ a + b + c := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ a + b + c)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma sqrt_add_sq_two_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ a + b)]
  exact Real.sqrt_le_sqrt (by nlinarith)

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma dist_lt_of_eight_pi_diff_bound
    {qle limVal : ℝ} {diffInt gn : M → ℝ}
    (hdiff_cont : Continuous diffInt) (hgn_cont : Continuous gn)
    (hgn_nonneg : ∀ x, 0 ≤ gn x)
    {K_eps eps K_δ δ K_grad η : ℝ}
    (hKeps_pos : 0 < K_eps) (hKδ_pos : 0 < K_δ) (hKgrad_pos : 0 < K_grad) (hη_pos : 0 < η)
    (heps_ub : eps ≤ (4 * Real.pi * η) /
      (3 * (K_eps * (TauCeti.riemannianVolume I M).real Set.univ + 1)))
    (hδ_eq : δ = (4 * Real.pi * η) /
      (3 * (K_δ * (TauCeti.riemannianVolume I M).real Set.univ + 1)))
    (hgn_int : dist (∫ x, gn x ∂TauCeti.riemannianVolume I M) 0 <
      (4 * Real.pi * η) / (3 * (K_grad + 1)))
    (hqle_sub : 8 * Real.pi * (qle - limVal) = ∫ x, diffInt x ∂TauCeti.riemannianVolume I M)
    (hpw_abs : ∀ x : M, |diffInt x| ≤ K_eps * eps + K_δ * δ + K_grad * gn x) :
    dist qle limVal < η := by
  let μ := TauCeti.riemannianVolume I M
  have _ : IsFiniteMeasure μ := by infer_instance
  let V := μ.real Set.univ
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hi_abs : Integrable (fun x ↦ |diffInt x|) μ :=
    hdiff_cont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_rhs : Integrable (fun x ↦ K_eps * eps + K_δ * δ + K_grad * gn x) μ :=
    (continuous_const.add (continuous_const.mul hgn_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_mono := integral_mono hi_abs hi_rhs hpw_abs
  rw [integral_add (integrable_const _)
      ((hgn_cont.const_mul K_grad).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    integral_const, smul_eq_mul, mul_comm V, integral_const_mul, add_mul] at hint_mono
  have h1_lt : K_eps * eps * V < (4 * Real.pi * η) / 3 := by
    have hmul : K_eps * eps * V ≤
        (4 * Real.pi * η) / 3 * (K_eps * V / (K_eps * V + 1)) := by
      have heq : K_eps * ((4 * Real.pi * η) / (3 * (K_eps * V + 1))) * V =
          (4 * Real.pi * η) / 3 * (K_eps * V / (K_eps * V + 1)) := by
        field_simp [show (3 : ℝ) ≠ 0 by norm_num, (by positivity : K_eps * V + 1 ≠ 0)]
      calc K_eps * eps * V
          ≤ K_eps * ((4 * Real.pi * η) / (3 * (K_eps * V + 1))) * V :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left heps_ub hKeps_pos.le) hV_nonneg
        _ = (4 * Real.pi * η) / 3 * (K_eps * V / (K_eps * V + 1)) := heq
    have hfrac : K_eps * V / (K_eps * V + 1) < 1 := by
      rw [div_lt_one (by positivity)]; exact lt_add_one _
    have h43 : 0 < (4 * Real.pi * η) / 3 := by positivity
    calc K_eps * eps * V ≤ (4 * Real.pi * η) / 3 * (K_eps * V / (K_eps * V + 1)) := hmul
      _ < (4 * Real.pi * η) / 3 * 1 := mul_lt_mul_of_pos_left hfrac h43
      _ = (4 * Real.pi * η) / 3 := mul_one _
  have h2_lt : K_δ * δ * V < (4 * Real.pi * η) / 3 := by
    have heq : K_δ * δ * V = (4 * Real.pi * η) / 3 * (K_δ * V / (K_δ * V + 1)) := by
      rw [hδ_eq]
      dsimp only [V, μ]
      field_simp [show (3 : ℝ) ≠ 0 by norm_num,
        (by positivity : K_δ * (TauCeti.riemannianVolume I M).real Set.univ + 1 ≠ 0)]
    rw [heq]
    have hfrac : K_δ * V / (K_δ * V + 1) < 1 := by
      rw [div_lt_one (by positivity)]; exact lt_add_one _
    have h43 : 0 < (4 * Real.pi * η) / 3 := by positivity
    calc (4 * Real.pi * η) / 3 * (K_δ * V / (K_δ * V + 1))
        < (4 * Real.pi * η) / 3 * 1 := mul_lt_mul_of_pos_left hfrac h43
      _ = (4 * Real.pi * η) / 3 := mul_one _
  have h3_lt : K_grad * ∫ x, gn x ∂μ < (4 * Real.pi * η) / 3 := by
    have hg_lt := hgn_int
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg hgn_nonneg)] at hg_lt
    have hmul := mul_lt_mul_of_pos_left hg_lt hKgrad_pos
    have hfrac : K_grad / (K_grad + 1) < 1 := by
      rw [div_lt_one (by positivity)]; exact lt_add_one _
    have h43 : 0 < (4 * Real.pi * η) / 3 := by positivity
    have heq : K_grad * ((4 * Real.pi * η) / (3 * (K_grad + 1))) =
        (4 * Real.pi * η) / 3 * (K_grad / (K_grad + 1)) := by
      field_simp [show (3 : ℝ) ≠ 0 by norm_num, (by positivity : K_grad + 1 ≠ 0)]
    rw [heq] at hmul
    calc K_grad * ∫ x, gn x ∂μ
        < (4 * Real.pi * η) / 3 * (K_grad / (K_grad + 1)) := hmul
      _ < (4 * Real.pi * η) / 3 * 1 := mul_lt_mul_of_pos_left hfrac h43
      _ = (4 * Real.pi * η) / 3 := mul_one _
  have habs_int : |∫ x, diffInt x ∂μ| < 8 * Real.pi * η := by
    have hle := abs_integral_le_integral_abs (f := diffInt) (μ := μ)
    have hsum : (4 * Real.pi * η) / 3 + (4 * Real.pi * η) / 3 + (4 * Real.pi * η) / 3 =
        4 * Real.pi * η := by ring
    have h4_lt_8 : 4 * Real.pi * η < 8 * Real.pi * η := by
      have hp : 0 < Real.pi * η := mul_pos Real.pi_pos hη_pos
      linarith
    linarith
  rw [Real.dist_eq]
  have hpi_pos : 0 < 8 * Real.pi := by positivity
  have hdist_eq : |qle - limVal| = |∫ x, diffInt x ∂μ| / (8 * Real.pi) := by
    have hdiv : qle - limVal = (∫ x, diffInt x ∂μ) / (8 * Real.pi) := by
      rw [eq_div_iff hpi_pos.ne', mul_comm, hqle_sub]
    rw [hdiv, abs_div, abs_of_pos hpi_pos]
  rw [hdist_eq, div_lt_iff₀ hpi_pos]
  linarith

/-- **Remark (`Main.tex:332–335, 353`, spacelike limit across an `ℝ³`-embeddable horizon).** When
`|H₀_k| → |H₀|` uniformly, `|H_k| → 0⁺` uniformly, `|Δτ_k| ≤ C |H_k| √(1 + |∇τ_k|²)`, and
`‖τ_k - c_k‖ ≤ M_τ`, `‖∇τ_k‖ ≤ G`, `‖α_{v_0,k}‖ ≤ A₀`, `‖α_{H,k}‖ ≤ A_H`,
`QLE_k → (1 / (8π)) ∫_M |H₀| dV`. -/
theorem spacelikeQLE_tendsto_horizon_area_integral
    (normH₀_lim : M → ℝ) (normH₀ normH τ : ℕ → M → ℝ) (c : ℕ → ℝ)
    (αv₀ αH : ℕ → (x : M) → TangentSpace I x)
    (hlim_cont : Continuous normH₀_lim)
    (hnormH₀ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (normH₀ k))
    (hnormH₀_pos : ∀ k x, 0 < normH₀ k x)
    (hnormH₀_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M, |normH₀ k x - normH₀_lim x| ≤ ε)
    (hnormH : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (normH k))
    (hnormH_pos : ∀ k x, 0 < normH k x)
    (hnormH_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M, normH k x ≤ ε)
    (hαv₀ : ∀ k, ContMDiff I I.tangent ∞ (T% (αv₀ k)))
    (hαH : ∀ k, ContMDiff I I.tangent ∞ (T% (αH k)))
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    {M_τ G A₀ A_H C : ℝ} (hM_τ : 0 ≤ M_τ) (hG : 0 ≤ G) (hA₀ : 0 ≤ A₀) (hA_H : 0 ≤ A_H)
    (hC : 0 ≤ C)
    (hτ_osc : ∀ k x, |τ k x - c k| ≤ M_τ)
    (hgrad_bound : ∀ k x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ≤ G)
    (hαv₀_bound : ∀ k x, ‖αv₀ k x‖ ≤ A₀)
    (hαH_bound : ∀ k x, ‖αH k x‖ ≤ A_H)
    (hlap_ratio : ∀ k x,
      |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤
        C * normH k x * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2)) :
    Tendsto (fun k ↦ spacelikeQLE I (normH₀ k) (normH k) (τ k) (αv₀ k)
      (fun x ↦ αH k x + TauCeti.Manifold.mgradient I (spacelikeSurfaceAngle I (normH k) (τ k)) x))
      atTop (nhds ((1 / (8 * Real.pi)) * ∫ x, normH₀_lim x ∂TauCeti.riemannianVolume I M)) := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let μ := TauCeti.riemannianVolume I M
  let V := μ.real Set.univ
  let S := Real.sqrt (1 + G ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨H₀_max, hH₀_max_pos, hH₀_le_max⟩ := exists_pos_upper_bound_of_continuous hlim_cont
  have hlap_const : ∀ k x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤ C * normH k x * S := by
    intro k x
    calc |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
        ≤ C * normH k x * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) :=
          hlap_ratio k x
      _ ≤ C * normH k x * S := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (hnormH_pos k x).le)
          apply Real.sqrt_le_sqrt
          have hg := hgrad_bound k x
          have hgn := norm_nonneg (TauCeti.Manifold.mgradient I (τ k) x)
          nlinarith
  have hgrad_l2 := integral_norm_sq_mgradient_tendsto_zero_of_ratio_bound normH τ c
    hnormH_tendsto hτ hM_τ hC hS_pos.le hτ_osc hlap_const
  rw [Metric.tendsto_atTop] at hgrad_l2 ⊢
  intro η hη
  let K_δ := 1 + A_H + A₀
  have hKδ_pos : 0 < K_δ := by positivity
  let δ := (4 * Real.pi * η) / (3 * (K_δ * V + 1))
  have hδ_pos : 0 < δ := div_pos (by positivity) (by positivity)
  let K_grad := (H₀_max + 1) ^ 2 / (4 * δ) + (A_H + A₀) / (4 * δ)
  have hKgrad_pos : 0 < K_grad := by positivity
  obtain ⟨N₁, hN₁⟩ := hgrad_l2 ((4 * Real.pi * η) / (3 * (K_grad + 1))) (by positivity)
  let K_eps := 2 + G + 2 * C * S + Real.arsinh C * C * S
  have hKeps_pos : 0 < K_eps := by
    have : 0 ≤ Real.arsinh C := by simpa using Real.arsinh_strictMono.monotone hC
    positivity
  let eps := min 1 ((4 * Real.pi * η) / (3 * (K_eps * V + 1)))
  have heps_pos : 0 < eps := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  have heps_le1 : eps ≤ 1 := min_le_left _ _
  obtain ⟨N₂, hN₂⟩ := hnormH₀_tendsto eps heps_pos
  obtain ⟨N₃, hN₃⟩ := hnormH_tendsto eps heps_pos
  refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
  have hk1 : N₁ ≤ k := le_of_max_le_left hk
  have hk2 : N₂ ≤ k := le_of_max_le_left (le_of_max_le_right hk)
  have hk3 : N₃ ≤ k := le_of_max_le_right (le_of_max_le_right hk)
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
  have hibp := integral_inner_mgradient_eq_neg_mul_laplace hθ_sm (hτ k)
  let diffInt : M → ℝ := fun x ↦
    (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
        normH₀ k x * Real.cosh (θ₀ x) -
      inner ℝ (αv₀ k x) (TauCeti.Manifold.mgradient I (τ k) x) -
      Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
        normH k x * Real.cosh (θ x) +
      inner ℝ (αH k x) (TauCeti.Manifold.mgradient I (τ k) x) -
      θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) - normH₀_lim x
  have hdiff_cont : Continuous diffInt :=
    (((((((continuous_const.add hgn_cont).sqrt.mul (hnormH₀ k).continuous).mul
      (Real.continuous_cosh.comp hθ₀_sm.continuous)).sub
      (continuous_inner_tangent_he (hαv₀ k).continuous hgrad_τ.continuous)).sub
      (((continuous_const.add hgn_cont).sqrt.mul (hnormH k).continuous).mul
        (Real.continuous_cosh.comp hθ_sm.continuous))).add
      (continuous_inner_tangent_he (hαH k).continuous hgrad_τ.continuous)).sub
      (hθ_sm.continuous.mul hΔτ.continuous)).sub hlim_cont
  have hqle_sub : 8 * Real.pi *
      (spacelikeQLE I (normH₀ k) (normH k) (τ k) (αv₀ k) αv -
        (1 / (8 * Real.pi)) * ∫ x, normH₀_lim x ∂μ) =
      ∫ x, diffInt x ∂μ := by
    have hpt : (fun x ↦ spacelikeMassDensity I (normH₀ k) (normH k) (τ k) x +
          inner ℝ (spacelikeCurrent I (normH₀ k) (normH k) (τ k) (αv₀ k) αv x)
            (TauCeti.Manifold.mgradient I (τ k) x)) =
        fun x ↦ (diffInt x + normH₀_lim x +
          θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) +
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
      dsimp only [diffInt, αv, θ₀, θ]
      simp only [inner_add_left, real_inner_self_eq_norm_sq]
      ring
    have hi_d : Integrable diffInt μ := hdiff_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hi_l : Integrable normH₀_lim μ := hlim_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hi_θ : Integrable (fun x ↦ θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) μ :=
      (hθ_sm.continuous.mul hΔτ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_g : Integrable
        (fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I θ x)
          (TauCeti.Manifold.mgradient I (τ k) x)) μ :=
      (continuous_inner_tangent_he hgrad_θ.continuous
        hgrad_τ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [spacelikeQLE_def, hpt]
    dsimp only [μ] at hi_d hi_l hi_θ hi_g ⊢
    rw [integral_add ((hi_d.fun_add hi_l).fun_add hi_θ) hi_g,
      integral_add (hi_d.fun_add hi_l) hi_θ,
      integral_add hi_d hi_l,
      hibp]
    have hpi : (8 * Real.pi) * (1 / (8 * Real.pi)) = 1 := by field_simp [Real.pi_ne_zero]
    rw [mul_sub, ← mul_assoc, hpi, one_mul, ← mul_assoc, hpi, one_mul]
    ring
  have hpw_abs : ∀ x : M,
      |diffInt x| ≤ K_eps * eps + K_δ * δ +
        K_grad * ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2 := by
    intro x
    set g := TauCeti.Manifold.mgradient I (τ k) x
    set s := Real.sqrt (1 + ‖g‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith [norm_nonneg g])
    have hs_sq : s ^ 2 = 1 + ‖g‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hlap_x : |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤ C * S * eps := by
      calc |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
          ≤ C * normH k x * S := hlap_const k x
        _ ≤ C * eps * S := by
            have := hN₃ k hk3 x
            have hCS : 0 ≤ C * S := mul_nonneg hC hS_pos.le
            nlinarith
        _ = C * S * eps := by ring
    have hcosh₀ : s * normH₀ k x * Real.cosh (θ₀ x) =
        Real.sqrt (normH₀ k x ^ 2 * s ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2) := by
      have hhyp : Real.cosh (θ₀ x) ^ 2 = 1 + Real.sinh (θ₀ x) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (θ₀ x)]
      have hsinh : Real.sinh (θ₀ x) =
          -TauCeti.Manifold.laplaceBeltrami I (τ k) x / (normH₀ k x * s) :=
        Real.sinh_arsinh _
      have hsq : (s * normH₀ k x * Real.cosh (θ₀ x)) ^ 2 =
          normH₀ k x ^ 2 * s ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 := by
        calc (s * normH₀ k x * Real.cosh (θ₀ x)) ^ 2
            = s ^ 2 * normH₀ k x ^ 2 * Real.cosh (θ₀ x) ^ 2 := by ring
          _ = s ^ 2 * normH₀ k x ^ 2 *
                (1 + (-TauCeti.Manifold.laplaceBeltrami I (τ k) x / (normH₀ k x * s)) ^ 2) := by
              rw [hhyp, hsinh]
          _ = normH₀ k x ^ 2 * s ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 := by
              field_simp [hs_pos.ne', (hnormH₀_pos k x).ne']
      rw [← hsq, Real.sqrt_sq
        (mul_nonneg (mul_nonneg hs_pos.le (hnormH₀_pos k x).le) (Real.cosh_pos _).le)]
    have hcosh : s * normH k x * Real.cosh (θ x) =
        Real.sqrt (normH k x ^ 2 * s ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2) := by
      have hhyp : Real.cosh (θ x) ^ 2 = 1 + Real.sinh (θ x) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (θ x)]
      have hsinh : Real.sinh (θ x) =
          -TauCeti.Manifold.laplaceBeltrami I (τ k) x / (normH k x * s) :=
        Real.sinh_arsinh _
      have hsq : (s * normH k x * Real.cosh (θ x)) ^ 2 =
          normH k x ^ 2 * s ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 := by
        calc (s * normH k x * Real.cosh (θ x)) ^ 2
            = s ^ 2 * normH k x ^ 2 * Real.cosh (θ x) ^ 2 := by ring
          _ = s ^ 2 * normH k x ^ 2 *
                (1 + (-TauCeti.Manifold.laplaceBeltrami I (τ k) x / (normH k x * s)) ^ 2) := by
              rw [hhyp, hsinh]
          _ = normH k x ^ 2 * s ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 := by
              field_simp [hs_pos.ne', (hnormH_pos k x).ne']
      rw [← hsq, Real.sqrt_sq
        (mul_nonneg (mul_nonneg hs_pos.le (hnormH_pos k x).le) (Real.cosh_pos _).le)]
    have hterm₁ : |s * normH₀ k x * Real.cosh (θ₀ x) - normH₀ k x| ≤
        δ + (H₀_max + 1) ^ 2 / (4 * δ) * ‖g‖ ^ 2 + C * S * eps := by
      have hge : normH₀ k x ≤ s * normH₀ k x * Real.cosh (θ₀ x) := by
        have h1 : normH₀ k x ≤ s * normH₀ k x := by
          simpa using mul_le_mul_of_nonneg_right hs1 (hnormH₀_pos k x).le
        have h2 : s * normH₀ k x ≤ (s * normH₀ k x) * Real.cosh (θ₀ x) := by
          simpa using mul_le_mul_of_nonneg_left (Real.one_le_cosh (θ₀ x))
            (mul_nonneg hs_pos.le (hnormH₀_pos k x).le)
        exact h1.trans h2
      rw [abs_of_nonneg (sub_nonneg.mpr hge), hcosh₀]
      have hrad : normH₀ k x ^ 2 * s ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 =
          normH₀ k x ^ 2 + (normH₀ k x * ‖g‖) ^ 2 +
            |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ^ 2 := by
        rw [hs_sq, sq_abs]; ring
      rw [hrad]
      have hsq3 := sqrt_add_sq_three_le (hnormH₀_pos k x).le
        (mul_nonneg (hnormH₀_pos k x).le (norm_nonneg g))
        (abs_nonneg (TauCeti.Manifold.laplaceBeltrami I (τ k) x))
      have hH₀_ub : normH₀ k x ≤ H₀_max + 1 := by
        have h1 := (abs_le.mp (hN₂ k hk2 x)).2
        have h2 := hH₀_le_max x
        linarith
      have hamgm : (H₀_max + 1) * ‖g‖ ≤ δ + (H₀_max + 1) ^ 2 / (4 * δ) * ‖g‖ ^ 2 := by
        have h := mul_le_add_sq_div (a := (H₀_max + 1) * ‖g‖) hδ_pos
        convert h using 1; ring
      have hmul_le : normH₀ k x * ‖g‖ ≤ (H₀_max + 1) * ‖g‖ :=
        mul_le_mul_of_nonneg_right hH₀_ub (norm_nonneg g)
      linarith
    have hterm₂ : |normH₀ k x - normH₀_lim x| ≤ eps := hN₂ k hk2 x
    have hterm₃ : |s * normH k x * Real.cosh (θ x)| ≤ (1 + G + C * S) * eps := by
      rw [abs_of_pos (mul_pos (mul_pos hs_pos (hnormH_pos k x)) (Real.cosh_pos _)), hcosh]
      have hrad : normH k x ^ 2 * s ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 =
          normH k x ^ 2 + (normH k x * ‖g‖) ^ 2 +
            |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ^ 2 := by
        rw [hs_sq, sq_abs]; ring
      rw [hrad]
      have hsq3 := sqrt_add_sq_three_le (hnormH_pos k x).le
        (mul_nonneg (hnormH_pos k x).le (norm_nonneg g))
        (abs_nonneg (TauCeti.Manifold.laplaceBeltrami I (τ k) x))
      have hHk_le := hN₃ k hk3 x
      have hHg_le : normH k x * ‖g‖ ≤ eps * G :=
        mul_le_mul hHk_le (hgrad_bound k x) (norm_nonneg g) heps_pos.le
      have hrhs : eps + eps * G + C * S * eps = (1 + G + C * S) * eps := by ring
      linarith
    have hterm₄ : |θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤
        (Real.arsinh C * C * S) * eps := by
      rw [abs_mul]
      have hθ_abs : |θ x| ≤ Real.arsinh C := by
        dsimp only [θ]
        rw [spacelikeSurfaceAngle_def]
        refine arsinh_abs_le_of_abs_le ?_
        rw [abs_div, abs_neg, abs_of_pos (mul_pos (hnormH_pos k x) hs_pos),
          div_le_iff₀ (mul_pos (hnormH_pos k x) hs_pos)]
        calc |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
            ≤ C * normH k x * s := hlap_ratio k x
          _ = C * (normH k x * s) := by ring
      have harsinh_nn : 0 ≤ Real.arsinh C := by simpa using Real.arsinh_strictMono.monotone hC
      calc |θ x| * |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
          ≤ Real.arsinh C * (C * S * eps) :=
            mul_le_mul hθ_abs hlap_x (abs_nonneg _) harsinh_nn
        _ = (Real.arsinh C * C * S) * eps := by ring
    have hterm₅ : |inner ℝ (αH k x) g - inner ℝ (αv₀ k x) g| ≤
        (A_H + A₀) * δ + (A_H + A₀) / (4 * δ) * ‖g‖ ^ 2 := by
      have h1 : |inner ℝ (αH k x) g - inner ℝ (αv₀ k x) g| ≤ (A_H + A₀) * ‖g‖ := by
        calc |inner ℝ (αH k x) g - inner ℝ (αv₀ k x) g|
            ≤ |inner ℝ (αH k x) g| + |inner ℝ (αv₀ k x) g| := abs_sub _ _
          _ ≤ ‖αH k x‖ * ‖g‖ + ‖αv₀ k x‖ * ‖g‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ ≤ A_H * ‖g‖ + A₀ * ‖g‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (hαH_bound k x) (norm_nonneg g))
                (mul_le_mul_of_nonneg_right (hαv₀_bound k x) (norm_nonneg g))
          _ = (A_H + A₀) * ‖g‖ := by ring
      have hamgm : ‖g‖ ≤ δ + ‖g‖ ^ 2 / (4 * δ) := mul_le_add_sq_div hδ_pos
      have h2 := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ A_H + A₀)
      have h3 : (A_H + A₀) * (δ + ‖g‖ ^ 2 / (4 * δ)) =
          (A_H + A₀) * δ + (A_H + A₀) / (4 * δ) * ‖g‖ ^ 2 := by ring
      linarith
    have hsplit : diffInt x =
        (s * normH₀ k x * Real.cosh (θ₀ x) - normH₀ k x) +
        (normH₀ k x - normH₀_lim x) -
        (s * normH k x * Real.cosh (θ x)) -
        (θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) +
        (inner ℝ (αH k x) g - inner ℝ (αv₀ k x) g) := by
      dsimp only [diffInt, g, s]; ring
    have htri : |diffInt x| ≤
        |s * normH₀ k x * Real.cosh (θ₀ x) - normH₀ k x| +
        |normH₀ k x - normH₀_lim x| +
        |s * normH k x * Real.cosh (θ x)| +
        |θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x| +
        |inner ℝ (αH k x) g - inner ℝ (αv₀ k x) g| := by
      rw [hsplit]
      have t1 := abs_add_le
        ((s * normH₀ k x * Real.cosh (θ₀ x) - normH₀ k x) + (normH₀ k x - normH₀_lim x) -
          (s * normH k x * Real.cosh (θ x)) - (θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x))
        (inner ℝ (αH k x) g - inner ℝ (αv₀ k x) g)
      have t2 := abs_sub
        ((s * normH₀ k x * Real.cosh (θ₀ x) - normH₀ k x) + (normH₀ k x - normH₀_lim x) -
          (s * normH k x * Real.cosh (θ x)))
        (θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x)
      have t3 := abs_sub
        ((s * normH₀ k x * Real.cosh (θ₀ x) - normH₀ k x) + (normH₀ k x - normH₀_lim x))
        (s * normH k x * Real.cosh (θ x))
      have t4 := abs_add_le
        (s * normH₀ k x * Real.cosh (θ₀ x) - normH₀ k x) (normH₀ k x - normH₀_lim x)
      linarith
    have hsum_eq :
        (δ + (H₀_max + 1) ^ 2 / (4 * δ) * ‖g‖ ^ 2 + C * S * eps) + eps +
        (1 + G + C * S) * eps + (Real.arsinh C * C * S) * eps +
        ((A_H + A₀) * δ + (A_H + A₀) / (4 * δ) * ‖g‖ ^ 2) =
        K_eps * eps + K_δ * δ + K_grad * ‖g‖ ^ 2 := by
      dsimp only [K_eps, K_δ, K_grad]; ring
    linarith
  exact dist_lt_of_eight_pi_diff_bound hdiff_cont hgn_cont (fun _ ↦ sq_nonneg _)
    hKeps_pos hKδ_pos hKgrad_pos hη (min_le_right _ _) rfl (hN₁ k hk1) hqle_sub hpw_abs

/-- **Remark (`Main.tex:332–335, 353`, timelike limit across an `ℝ³`-embeddable horizon).** When
`0 < h₀_min ≤ |H₀_k| → |H₀|` uniformly, `|H_k| → 0⁻` uniformly,
`|Δτ_k| ≤ C |H_k| √(1 - |∇τ_k|²)`, `‖τ_k - c_k‖ ≤ M_τ`, `‖∇τ_k‖ ≤ G < 1`, `‖α_{H₀,k}‖ ≤ A₀`,
and `‖α_{J,k}‖ ≤ A_J`, `QLE^{new}_k → (1 / (8π)) ∫_M |H₀| dV`. -/
theorem timelikeQLE_tendsto_horizon_area_integral
    (normH₀_lim : M → ℝ) (absH0 absH τ : ℕ → M → ℝ) (c : ℕ → ℝ)
    (αH0 αJ : ℕ → (x : M) → TangentSpace I x)
    (hlim_cont : Continuous normH₀_lim)
    (habsH0 : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH0 k))
    {h₀_min : ℝ} (hh₀_min_pos : 0 < h₀_min)
    (habsH0_ge : ∀ k x, h₀_min ≤ absH0 k x)
    (habsH0_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M, |absH0 k x - normH₀_lim x| ≤ ε)
    (habsH : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH k))
    (habsH_pos : ∀ k x, 0 < absH k x)
    (habsH_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M, absH k x ≤ ε)
    (hαH0 : ∀ k, ContMDiff I I.tangent ∞ (T% (αH0 k)))
    (hαJ : ∀ k, ContMDiff I I.tangent ∞ (T% (αJ k)))
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    {M_τ G A₀ A_J C : ℝ} (hM_τ : 0 ≤ M_τ) (hG1 : G < 1)
    (hA₀ : 0 ≤ A₀) (hA_J : 0 ≤ A_J) (hC : 0 ≤ C)
    (hτ_osc : ∀ k x, |τ k x - c k| ≤ M_τ)
    (hgrad_bound : ∀ k x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ≤ G)
    (hαH0_bound : ∀ k x, ‖αH0 k x‖ ≤ A₀)
    (hαJ_bound : ∀ k x, ‖αJ k x‖ ≤ A_J)
    (hlap_ratio : ∀ k x,
      |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤
        C * absH k x * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2)) :
    Tendsto (fun k ↦ timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k))
      atTop (nhds ((1 / (8 * Real.pi)) * ∫ x, normH₀_lim x ∂TauCeti.riemannianVolume I M)) := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let μ := TauCeti.riemannianVolume I M
  let V := μ.real Set.univ
  obtain ⟨H₀_max, hH₀_max_pos, hH₀_le_max⟩ := exists_pos_upper_bound_of_continuous hlim_cont
  have hlap_const : ∀ k x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤ C * absH k x * 1 := by
    intro k x
    have hsub_le : 1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (TauCeti.Manifold.mgradient I (τ k) x)]
    calc |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
        ≤ C * absH k x * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) :=
          hlap_ratio k x
      _ ≤ C * absH k x * 1 := by
          apply mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hsub_le)
            (mul_nonneg hC (habsH_pos k x).le)
  have hgrad_l2 := integral_norm_sq_mgradient_tendsto_zero_of_ratio_bound absH τ c
    habsH_tendsto hτ hM_τ hC zero_le_one hτ_osc hlap_const
  rw [Metric.tendsto_atTop] at hgrad_l2 ⊢
  intro η hη
  let K_δ := 1 + A_J + A₀
  have hKδ_pos : 0 < K_δ := by positivity
  let δ := (4 * Real.pi * η) / (3 * (K_δ * V + 1))
  have hδ_pos : 0 < δ := div_pos (by positivity) (by positivity)
  let K_grad := (H₀_max + 1) ^ 2 / (4 * δ) + (A_J + A₀) / (4 * δ)
  have hKgrad_pos : 0 < K_grad := by positivity
  obtain ⟨N₁, hN₁⟩ := hgrad_l2 ((4 * Real.pi * η) / (3 * (K_grad + 1))) (by positivity)
  let K_eps := 2 + 2 * C + C ^ 2 / h₀_min + Real.arsinh C * C
  have hKeps_pos : 0 < K_eps := by
    have : 0 ≤ Real.arsinh C := by simpa using Real.arsinh_strictMono.monotone hC
    positivity
  let eps := min 1 ((4 * Real.pi * η) / (3 * (K_eps * V + 1)))
  have heps_pos : 0 < eps := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  have heps_le1 : eps ≤ 1 := min_le_left _ _
  obtain ⟨N₂, hN₂⟩ := habsH0_tendsto eps heps_pos
  obtain ⟨N₃, hN₃⟩ := habsH_tendsto eps heps_pos
  refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
  have hk1 : N₁ ≤ k := le_of_max_le_left hk
  have hk2 : N₂ ≤ k := le_of_max_le_left (le_of_max_le_right hk)
  have hk3 : N₃ ≤ k := le_of_max_le_right (le_of_max_le_right hk)
  have habsH0_pos : ∀ x, 0 < absH0 k x := fun x ↦ lt_of_lt_of_le hh₀_min_pos (habsH0_ge k x)
  have hgrad_lt : ∀ x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ < 1 :=
    fun x ↦ (hgrad_bound k x).trans_lt hG1
  let θ₀ := referenceGaugeAngle I (absH0 k) (τ k)
  let θ := timelikeSurfaceAngle I (absH k) (τ k)
  have hθ₀_sm : ContMDiff I 𝓘(ℝ) ∞ θ₀ :=
    contMDiff_referenceGaugeAngle (habsH0 k) habsH0_pos (hτ k)
  have hθ_sm : ContMDiff I 𝓘(ℝ) ∞ θ :=
    contMDiff_timelikeSurfaceAngle (habsH k) (habsH_pos k) (hτ k) hgrad_lt
  have hgrad_τ := contMDiff_mgradient_inf (hτ k)
  have hgrad_θ := contMDiff_mgradient_inf hθ_sm
  have hΔτ := contMDiff_laplaceBeltrami_inf (hτ k)
  have hgn_cont : Continuous (fun x ↦ ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) :=
    (Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      hgrad_τ.continuous).pow 2
  have hibp := integral_inner_mgradient_eq_neg_mul_laplace hθ_sm (hτ k)
  let diffInt : M → ℝ := fun x ↦
    (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
        Real.cosh (θ₀ x) * absH0 k x +
      θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x -
      inner ℝ (αH0 k x) (TauCeti.Manifold.mgradient I (τ k) x) +
      Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
        Real.cosh (θ x) * absH k x +
      inner ℝ (αJ k x) (TauCeti.Manifold.mgradient I (τ k) x) -
      θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) - normH₀_lim x
  have hdiff_cont : Continuous diffInt :=
    (((((((continuous_const.add hgn_cont).sqrt.mul
      (Real.continuous_cosh.comp hθ₀_sm.continuous)).mul (habsH0 k).continuous).add
      (hθ₀_sm.continuous.mul hΔτ.continuous)).sub
      (continuous_inner_tangent_he (hαH0 k).continuous hgrad_τ.continuous)).add
      (((continuous_const.sub hgn_cont).sqrt.mul
        (Real.continuous_cosh.comp hθ_sm.continuous)).mul (habsH k).continuous)).add
      (continuous_inner_tangent_he (hαJ k).continuous hgrad_τ.continuous) |>.sub
      (hθ_sm.continuous.mul hΔτ.continuous)).sub hlim_cont
  have hqle_sub : 8 * Real.pi *
      (timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k) -
        (1 / (8 * Real.pi)) * ∫ x, normH₀_lim x ∂μ) =
      ∫ x, diffInt x ∂μ := by
    have hpt : (fun x ↦ (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
            Real.cosh (θ₀ x) * absH0 k x +
          θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x -
          inner ℝ (αH0 k x) (TauCeti.Manifold.mgradient I (τ k) x)) -
        (-Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
            Real.cosh (θ x) * absH k x -
          inner ℝ (TauCeti.Manifold.mgradient I θ x) (TauCeti.Manifold.mgradient I (τ k) x) -
          inner ℝ (αJ k x) (TauCeti.Manifold.mgradient I (τ k) x))) =
        fun x ↦ (diffInt x + normH₀_lim x +
          θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) +
          inner ℝ (TauCeti.Manifold.mgradient I θ x) (TauCeti.Manifold.mgradient I (τ k) x) := by
      funext x; dsimp only [diffInt]; ring
    have hi_d : Integrable diffInt μ := hdiff_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hi_l : Integrable normH₀_lim μ := hlim_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hi_θ : Integrable (fun x ↦ θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) μ :=
      (hθ_sm.continuous.mul hΔτ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_g : Integrable
        (fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I θ x)
          (TauCeti.Manifold.mgradient I (τ k) x)) μ :=
      (continuous_inner_tangent_he hgrad_θ.continuous
        hgrad_τ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [timelikeQLE_def, hpt]
    dsimp only [μ] at hi_d hi_l hi_θ hi_g ⊢
    rw [integral_add ((hi_d.fun_add hi_l).fun_add hi_θ) hi_g,
      integral_add (hi_d.fun_add hi_l) hi_θ,
      integral_add hi_d hi_l,
      hibp]
    have hpi : (8 * Real.pi) * (1 / (8 * Real.pi)) = 1 := by field_simp [Real.pi_ne_zero]
    rw [mul_sub, ← mul_assoc, hpi, one_mul, ← mul_assoc, hpi, one_mul]
    ring
  have hpw_abs : ∀ x : M,
      |diffInt x| ≤ K_eps * eps + K_δ * δ +
        K_grad * ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2 := by
    intro x
    set g := TauCeti.Manifold.mgradient I (τ k) x
    set s_sp := Real.sqrt (1 + ‖g‖ ^ 2)
    have hsp_pos : 0 < s_sp := Real.sqrt_pos.mpr (by positivity)
    have hsp1 : 1 ≤ s_sp := Real.one_le_sqrt.mpr (by nlinarith [norm_nonneg g])
    have hsp_sq : s_sp ^ 2 = 1 + ‖g‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hsub_pos : 0 < 1 - ‖g‖ ^ 2 := by nlinarith [hgrad_lt x, norm_nonneg g]
    set s_tl := Real.sqrt (1 - ‖g‖ ^ 2)
    have htl_pos : 0 < s_tl := Real.sqrt_pos.mpr hsub_pos
    have htl1 : s_tl ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [norm_nonneg g])
    have htl_sq : s_tl ^ 2 = 1 - ‖g‖ ^ 2 := Real.sq_sqrt hsub_pos.le
    have hlap_x : |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤ C * eps := by
      calc |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
          ≤ C * absH k x * 1 := hlap_const k x
        _ ≤ C * eps := by
            have := hN₃ k hk3 x
            nlinarith
    have hcosh₀ : s_sp * absH0 k x * Real.cosh (θ₀ x) =
        Real.sqrt (absH0 k x ^ 2 * s_sp ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2) := by
      have hhyp : Real.cosh (θ₀ x) ^ 2 = 1 + Real.sinh (θ₀ x) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (θ₀ x)]
      have hsinh : Real.sinh (θ₀ x) =
          -TauCeti.Manifold.laplaceBeltrami I (τ k) x / (absH0 k x * s_sp) :=
        Real.sinh_arsinh _
      have hsq : (s_sp * absH0 k x * Real.cosh (θ₀ x)) ^ 2 =
          absH0 k x ^ 2 * s_sp ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 := by
        calc (s_sp * absH0 k x * Real.cosh (θ₀ x)) ^ 2
            = s_sp ^ 2 * absH0 k x ^ 2 * Real.cosh (θ₀ x) ^ 2 := by ring
          _ = s_sp ^ 2 * absH0 k x ^ 2 *
                (1 + (-TauCeti.Manifold.laplaceBeltrami I (τ k) x / (absH0 k x * s_sp)) ^ 2) := by
              rw [hhyp, hsinh]
          _ = absH0 k x ^ 2 * s_sp ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 := by
              field_simp [hsp_pos.ne', (habsH0_pos x).ne']
      rw [← hsq, Real.sqrt_sq
        (mul_nonneg (mul_nonneg hsp_pos.le (habsH0_pos x).le) (Real.cosh_pos _).le)]
    have hcosh_tl : s_tl * absH k x * Real.cosh (θ x) =
        Real.sqrt (absH k x ^ 2 * s_tl ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2) := by
      have hhyp : Real.cosh (θ x) ^ 2 = 1 + Real.sinh (θ x) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (θ x)]
      have hsinh : Real.sinh (θ x) =
          TauCeti.Manifold.laplaceBeltrami I (τ k) x / (absH k x * s_tl) :=
        Real.sinh_arsinh _
      have hsq : (s_tl * absH k x * Real.cosh (θ x)) ^ 2 =
          absH k x ^ 2 * s_tl ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 := by
        calc (s_tl * absH k x * Real.cosh (θ x)) ^ 2
            = s_tl ^ 2 * absH k x ^ 2 * Real.cosh (θ x) ^ 2 := by ring
          _ = s_tl ^ 2 * absH k x ^ 2 *
                (1 + (TauCeti.Manifold.laplaceBeltrami I (τ k) x / (absH k x * s_tl)) ^ 2) := by
              rw [hhyp, hsinh]
          _ = absH k x ^ 2 * s_tl ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 := by
              field_simp [htl_pos.ne', (habsH_pos k x).ne']
      rw [← hsq, Real.sqrt_sq
        (mul_nonneg (mul_nonneg htl_pos.le (habsH_pos k x).le) (Real.cosh_pos _).le)]
    have hterm₁ : |s_sp * Real.cosh (θ₀ x) * absH0 k x - absH0 k x| ≤
        (H₀_max + 1) ^ 2 / (4 * δ) * ‖g‖ ^ 2 + δ + C * eps := by
      have hcomm : s_sp * Real.cosh (θ₀ x) * absH0 k x = s_sp * absH0 k x * Real.cosh (θ₀ x) := by
        ring
      rw [hcomm]
      have hge : absH0 k x ≤ s_sp * absH0 k x * Real.cosh (θ₀ x) := by
        have h1 : absH0 k x ≤ s_sp * absH0 k x := by
          simpa using mul_le_mul_of_nonneg_right hsp1 (habsH0_pos x).le
        have h2 : s_sp * absH0 k x ≤ (s_sp * absH0 k x) * Real.cosh (θ₀ x) := by
          simpa using mul_le_mul_of_nonneg_left (Real.one_le_cosh (θ₀ x))
            (mul_nonneg hsp_pos.le (habsH0_pos x).le)
        exact h1.trans h2
      rw [abs_of_nonneg (sub_nonneg.mpr hge), hcosh₀]
      have hrad : absH0 k x ^ 2 * s_sp ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 =
          absH0 k x ^ 2 + (absH0 k x * ‖g‖) ^ 2 +
            |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ^ 2 := by
        rw [hsp_sq, sq_abs]; ring
      rw [hrad]
      have hsq3 := sqrt_add_sq_three_le (habsH0_pos x).le
        (mul_nonneg (habsH0_pos x).le (norm_nonneg g))
        (abs_nonneg (TauCeti.Manifold.laplaceBeltrami I (τ k) x))
      have hH₀_ub : absH0 k x ≤ H₀_max + 1 := by
        have h1 := (abs_le.mp (hN₂ k hk2 x)).2
        have h2 := hH₀_le_max x
        linarith
      have hamgm : (H₀_max + 1) * ‖g‖ ≤ δ + (H₀_max + 1) ^ 2 / (4 * δ) * ‖g‖ ^ 2 := by
        have h := mul_le_add_sq_div (a := (H₀_max + 1) * ‖g‖) hδ_pos
        convert h using 1; ring
      have hmul_le : absH0 k x * ‖g‖ ≤ (H₀_max + 1) * ‖g‖ :=
        mul_le_mul_of_nonneg_right hH₀_ub (norm_nonneg g)
      linarith
    have hterm₂ : |absH0 k x - normH₀_lim x| ≤ eps := hN₂ k hk2 x
    have hterm₃ : |θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤
        (C ^ 2 / h₀_min) * eps := by
      rw [abs_mul]
      have hθ₀_abs : |θ₀ x| ≤ (C / h₀_min) * eps := by
        dsimp only [θ₀]
        rw [referenceGaugeAngle_def]
        have harg : |-TauCeti.Manifold.laplaceBeltrami I (τ k) x / (absH0 k x * s_sp)| ≤
            (C / h₀_min) * eps := by
          rw [abs_div, abs_neg, abs_of_pos (mul_pos (habsH0_pos x) hsp_pos),
            div_le_iff₀ (mul_pos (habsH0_pos x) hsp_pos)]
          have hden : h₀_min ≤ absH0 k x * s_sp := by
            simpa using mul_le_mul (habsH0_ge k x) hsp1 zero_le_one (habsH0_pos x).le
          have h1 : (C / h₀_min) * eps * h₀_min = C * eps := by
            field_simp [hh₀_min_pos.ne']
          have h2 : (C / h₀_min) * eps * h₀_min ≤
              (C / h₀_min) * eps * (absH0 k x * s_sp) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
          linarith
        exact (arsinh_abs_le_of_abs_le harg).trans (arsinh_le_self (by positivity))
      calc |θ₀ x| * |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
          ≤ ((C / h₀_min) * eps) * (C * eps) :=
            mul_le_mul hθ₀_abs hlap_x (abs_nonneg _) (by positivity)
        _ = (C ^ 2 / h₀_min) * (eps * eps) := by ring
        _ ≤ (C ^ 2 / h₀_min) * eps := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa using mul_le_mul_of_nonneg_left heps_le1 heps_pos.le
    have hterm₄ : |s_tl * Real.cosh (θ x) * absH k x| ≤ (1 + C) * eps := by
      have hcomm : s_tl * Real.cosh (θ x) * absH k x = s_tl * absH k x * Real.cosh (θ x) := by
        ring
      rw [hcomm, abs_of_pos (mul_pos (mul_pos htl_pos (habsH_pos k x)) (Real.cosh_pos _)), hcosh_tl]
      have hrad : absH k x ^ 2 * s_tl ^ 2 + TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 =
          (absH k x * s_tl) ^ 2 + |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ^ 2 := by
        rw [sq_abs]; ring
      rw [hrad]
      have hsq2 := sqrt_add_sq_two_le (mul_nonneg (habsH_pos k x).le htl_pos.le)
        (abs_nonneg (TauCeti.Manifold.laplaceBeltrami I (τ k) x))
      have hHk_le : absH k x * s_tl ≤ eps := by
        have h1 : absH k x * s_tl ≤ absH k x * 1 :=
          mul_le_mul_of_nonneg_left htl1 (habsH_pos k x).le
        exact h1.trans (by simpa using hN₃ k hk3 x)
      linarith
    have hterm₅ : |θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤
        (Real.arsinh C * C) * eps := by
      rw [abs_mul]
      have hθ_abs : |θ x| ≤ Real.arsinh C := by
        dsimp only [θ]
        rw [timelikeSurfaceAngle_def]
        refine arsinh_abs_le_of_abs_le ?_
        rw [abs_div, abs_of_pos (mul_pos (habsH_pos k x) htl_pos),
          div_le_iff₀ (mul_pos (habsH_pos k x) htl_pos)]
        calc |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
            ≤ C * absH k x * s_tl := hlap_ratio k x
          _ = C * (absH k x * s_tl) := by ring
      have harsinh_nn : 0 ≤ Real.arsinh C := by simpa using Real.arsinh_strictMono.monotone hC
      calc |θ x| * |TauCeti.Manifold.laplaceBeltrami I (τ k) x|
          ≤ Real.arsinh C * (C * eps) := mul_le_mul hθ_abs hlap_x (abs_nonneg _) harsinh_nn
        _ = (Real.arsinh C * C) * eps := by ring
    have hterm₆ : |inner ℝ (αJ k x) g - inner ℝ (αH0 k x) g| ≤
        (A_J + A₀) * δ + (A_J + A₀) / (4 * δ) * ‖g‖ ^ 2 := by
      have h1 : |inner ℝ (αJ k x) g - inner ℝ (αH0 k x) g| ≤ (A_J + A₀) * ‖g‖ := by
        calc |inner ℝ (αJ k x) g - inner ℝ (αH0 k x) g|
            ≤ |inner ℝ (αJ k x) g| + |inner ℝ (αH0 k x) g| := abs_sub _ _
          _ ≤ ‖αJ k x‖ * ‖g‖ + ‖αH0 k x‖ * ‖g‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ ≤ A_J * ‖g‖ + A₀ * ‖g‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (hαJ_bound k x) (norm_nonneg g))
                (mul_le_mul_of_nonneg_right (hαH0_bound k x) (norm_nonneg g))
          _ = (A_J + A₀) * ‖g‖ := by ring
      have hamgm : ‖g‖ ≤ δ + ‖g‖ ^ 2 / (4 * δ) := mul_le_add_sq_div hδ_pos
      have h2 := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ A_J + A₀)
      have h3 : (A_J + A₀) * (δ + ‖g‖ ^ 2 / (4 * δ)) =
          (A_J + A₀) * δ + (A_J + A₀) / (4 * δ) * ‖g‖ ^ 2 := by ring
      linarith
    have hsplit : diffInt x =
        (s_sp * Real.cosh (θ₀ x) * absH0 k x - absH0 k x) +
        (absH0 k x - normH₀_lim x) +
        (θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) +
        (s_tl * Real.cosh (θ x) * absH k x) -
        (θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) +
        (inner ℝ (αJ k x) g - inner ℝ (αH0 k x) g) := by
      dsimp only [diffInt, g, s_sp, s_tl]; ring
    have htri : |diffInt x| ≤
        |s_sp * Real.cosh (θ₀ x) * absH0 k x - absH0 k x| +
        |absH0 k x - normH₀_lim x| +
        |θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x| +
        |s_tl * Real.cosh (θ x) * absH k x| +
        |θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x| +
        |inner ℝ (αJ k x) g - inner ℝ (αH0 k x) g| := by
      rw [hsplit]
      have t1 := abs_add_le
        ((s_sp * Real.cosh (θ₀ x) * absH0 k x - absH0 k x) +
          (absH0 k x - normH₀_lim x) +
          (θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) +
          (s_tl * Real.cosh (θ x) * absH k x) -
          (θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x))
        (inner ℝ (αJ k x) g - inner ℝ (αH0 k x) g)
      have t2 := abs_sub
        ((s_sp * Real.cosh (θ₀ x) * absH0 k x - absH0 k x) +
          (absH0 k x - normH₀_lim x) +
          (θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) +
          (s_tl * Real.cosh (θ x) * absH k x))
        (θ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x)
      have t3 := abs_add_le
        ((s_sp * Real.cosh (θ₀ x) * absH0 k x - absH0 k x) +
          (absH0 k x - normH₀_lim x) +
          (θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x))
        (s_tl * Real.cosh (θ x) * absH k x)
      have t4 := abs_add_le
        ((s_sp * Real.cosh (θ₀ x) * absH0 k x - absH0 k x) +
          (absH0 k x - normH₀_lim x))
        (θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x)
      have t5 := abs_add_le
        (s_sp * Real.cosh (θ₀ x) * absH0 k x - absH0 k x)
        (absH0 k x - normH₀_lim x)
      linarith
    have hsum_eq :
        ((H₀_max + 1) ^ 2 / (4 * δ) * ‖g‖ ^ 2 + δ + C * eps) + eps +
        (C ^ 2 / h₀_min) * eps + (1 + C) * eps + (Real.arsinh C * C) * eps +
        ((A_J + A₀) * δ + (A_J + A₀) / (4 * δ) * ‖g‖ ^ 2) =
        K_eps * eps + K_δ * δ + K_grad * ‖g‖ ^ 2 := by
      dsimp only [K_eps, K_δ, K_grad]; ring
    linarith
  exact dist_lt_of_eight_pi_diff_bound hdiff_cont hgn_cont (fun _ ↦ sq_nonneg _)
    hKeps_pos hKδ_pos hKgrad_pos hη (min_le_right _ _) rfl (hN₁ k hk1) hqle_sub hpw_abs

end EmbeddableHorizonContinuity

end Papers.arxiv_2407_00593
end

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2407_21425.AffineGenerating

/-!
# Directional Cluster Positivity and Spherical Laplace Approximation

Auxiliary analytic results from Section 3 (`\label{sec Reducibility of equations with multivariate
noise}`) of `arXiv:2407.21425v1` leading to Theorem 3.1:
1. Incommensurability of `ln 2` and `ln 3` (`irrational_log_two_div_log_three`).
2. **Proposition 3.11 (`\label{positivity}`)**: any directional cluster point `G_∞` in the closure
   of `{G(x)/‖G(x)‖ : x > 0}` satisfies `ν {y : ⟨G_∞, y⟩ < 0} = 0`.
3. **Uniform radial Laplace comparability (`\label{warunek na miary radialne}`)**:
   `HasUniformRadialLaplaceComparability lam γ K`.
4. **Proposition 3.12 (`\label{sferycznosc}`)**: under spherical decomposition with non-degenerate
   support and uniform radial Laplace comparability, `J_X(b G(x))` is asymptotically comparable to
   `J_X(b ‖G(x)‖ G_∞)` as `G(x)/‖G(x)‖ → G_∞`.

## Main declarations

* `Papers.«arxiv-2407.21425».irrational_log_two_div_log_three`
* `Papers.«arxiv-2407.21425».nu_inner_lt_zero_eq_zero_of_clusterPoint`
* `Papers.«arxiv-2407.21425».HasUniformRadialLaplaceComparability`
* `Papers.«arxiv-2407.21425».ofReal_jumpLaplaceExponent_eq_lintegral`
* `Papers.«arxiv-2407.21425».infiniteVariationDirections_eq_support_of_nonempty`
* `Papers.«arxiv-2407.21425».exists_delta_directional_jumpLaplaceExponent_approx`
* `Papers.«arxiv-2407.21425».exists_delta_jumpLaplaceExponent_approx`

## Source correspondence

* `arXiv:2407.21425v1`, Section 3.1 (`\label{warunek na miary radialne}`) and Section 3.2
  (`\label{positivity}`, `\label{sferycznosc}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2407_21425

/-! ### Incommensurability of `ln 2` and `ln 3` -/

section LogIrrational

/-- `ln 2 / ln 3` is irrational (used in Theorem 3.1 with `β = 2`, `γ = 3` to invoke
Lemma 3.13 `power_law_of_two_incommensurable_scalings`). -/
theorem irrational_log_two_div_log_three : Irrational (Real.log 2 / Real.log 3) := by
  intro hrat
  rcases hrat with ⟨q, hq⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < q := by rw [hq]; exact div_pos hlog2_pos hlog3_pos
  have hq_rat_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_rat_pos
  have hden_pos : 0 < q.den := q.pos
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have ha_pos : 0 < a := Int.natAbs_pos.mpr hnum_pos.ne'
  have hb_pos : 0 < b := hden_pos
  have hnum_cast : (a : ℝ) = (q.num : ℝ) := by
    have h1 : ((q.num.natAbs : ℤ) : ℝ) = (q.num : ℝ) := by
      rw [Int.natAbs_of_nonneg hnum_pos.le]
    simpa [a] using h1
  have hq_real : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, hnum_cast]
  rw [hq_real, div_eq_div_iff (Nat.cast_ne_zero.mpr hb_pos.ne') hlog3_pos.ne',
    mul_comm (Real.log 2)] at hq
  have hexp : Real.exp ((a : ℝ) * Real.log 3) = Real.exp ((b : ℝ) * Real.log 2) :=
    congrArg Real.exp hq
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  have hnat : (3 ^ a : ℕ) = 2 ^ b := by exact_mod_cast hexp
  have heven : Even (2 ^ b) := Even.pow_of_ne_zero (by decide) hb_pos.ne'
  have hodd : Odd (3 ^ a) := Odd.pow (by decide)
  rw [← hnat] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

end LogIrrational

/-! ### Proposition 3.11 (`\label{positivity}`) -/

section Positivity

/-- **Proposition 3.11 (`\label{positivity}`)**: if an affine generating model has directional
cluster point `G_∞` in the closure of `{G(x)/‖G(x)‖ : x > 0}`, then
`ν {y ∈ ℝ^d : ⟨G_∞, y⟩ < 0} = 0`. -/
theorem nu_inner_lt_zero_eq_zero_of_clusterPoint {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {G_inf : EuclideanSpace ℝ (Fin d)}
    (hcluster : G_inf ∈ closure ((fun x : ℝ ↦ ‖G x‖⁻¹ • G x) '' Set.Ioi 0)) :
    ν {y : EuclideanSpace ℝ (Fin d) | ⟪G_inf, y⟫ < 0} = 0 := by
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {y : EuclideanSpace ℝ (Fin d) |
      y ≠ 0 ∧ ⟪G_inf, ‖y‖⁻¹ • y⟫ < -(1 / ((n : ℝ) + 1))}
  have hsub_union : {y : EuclideanSpace ℝ (Fin d) | ⟪G_inf, y⟫ < 0} ⊆ ⋃ n : ℕ, V n := by
    intro y hy
    change ⟪G_inf, y⟫ < 0 at hy
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
    have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    have hunit_neg : ⟪G_inf, ‖y‖⁻¹ • y⟫ < 0 := by
      rw [inner_smul_right]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hy_norm) hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hunit_neg)
    refine Set.mem_iUnion.mpr ⟨n, hy_ne, ?_⟩
    linarith
  refine measure_mono_null hsub_union (measure_iUnion_null fun n ↦ ?_)
  by_cases hV_empty : V n = ∅
  · simp [hV_empty]
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hV_empty
  let k : ℝ := (n : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  obtain ⟨u, ⟨x, hx_pos, rfl⟩, hu_dist⟩ :=
    Metric.mem_closure_iff.mp hcluster (1 / (2 * k)) (by positivity)
  rw [dist_comm, dist_eq_norm] at hu_dist
  dsimp only at hu_dist
  have hGx_ne : G x ≠ 0 := by
    intro hGx0
    rw [hGx0, norm_zero, inv_zero, zero_smul, zero_sub, norm_neg] at hu_dist
    have hy₀_norm : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀.1
    have hcs := abs_real_inner_le_norm G_inf (‖y₀‖⁻¹ • y₀)
    have hunit_norm : ‖‖y₀‖⁻¹ • y₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy₀_norm.le),
        inv_mul_cancel₀ hy₀_norm.ne']
    rw [hunit_norm, mul_one] at hcs
    have h1 : 1 / k < ‖G_inf‖ := by
      have h2 := hy₀.2
      dsimp [k] at *
      linarith [neg_abs_le ⟪G_inf, ‖y₀‖⁻¹ • y₀⟫]
    have h2 : 1 / (2 * k) < 1 / k :=
      one_div_lt_one_div_of_lt hk_pos (by linarith)
    linarith
  have hGx_norm : 0 < ‖G x‖ := norm_pos_iff.mpr hGx_ne
  have hV_sub : V n ⊆ {y : EuclideanSpace ℝ (Fin d) | ⟪G x, y⟫ < 0} := by
    intro y hy
    change ⟪G x, y⟫ < 0
    have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy.1
    have hdiff_cs : |⟪‖G x‖⁻¹ • G x - G_inf, y⟫| ≤ ‖‖G x‖⁻¹ • G x - G_inf‖ * ‖y‖ :=
      abs_real_inner_le_norm _ _
    have hdiff_lt : ⟪‖G x‖⁻¹ • G x - G_inf, y⟫ < (1 / (2 * k)) * ‖y‖ := by
      calc ⟪‖G x‖⁻¹ • G x - G_inf, y⟫ ≤ |⟪‖G x‖⁻¹ • G x - G_inf, y⟫| := le_abs_self _
        _ ≤ ‖‖G x‖⁻¹ • G x - G_inf‖ * ‖y‖ := hdiff_cs
        _ < (1 / (2 * k)) * ‖y‖ := mul_lt_mul_of_pos_right hu_dist hy_norm
    have hGinf_y : ⟪G_inf, y⟫ < -(1 / k) * ‖y‖ := by
      have h := hy.2
      rw [inner_smul_right, inv_mul_lt_iff₀ hy_norm] at h
      dsimp [k]; linarith
    have hunit_y : ⟪‖G x‖⁻¹ • G x, y⟫ < 0 := by
      have hsplit : ⟪‖G x‖⁻¹ • G x, y⟫ = ⟪G_inf, y⟫ + ⟪‖G x‖⁻¹ • G x - G_inf, y⟫ := by
        rw [inner_sub_left]; ring
      rw [hsplit]
      have hhalf : -(1 / k) * ‖y‖ + (1 / (2 * k)) * ‖y‖ = -(1 / (2 * k)) * ‖y‖ := by
        field_simp [hk_pos.ne']; ring
      have hneg_rhs : -(1 / (2 * k)) * ‖y‖ < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hy_norm
      linarith
    have hGx_eq : G x = ‖G x‖ • (‖G x‖⁻¹ • G x) := by
      rw [smul_smul, mul_inv_cancel₀ hGx_norm.ne', one_smul]
    rw [hGx_eq, inner_smul_left, starRingEnd_apply, star_trivial]
    exact mul_neg_of_pos_of_neg hGx_norm hunit_y
  exact measure_mono_null hV_sub (hgen.2.2.2.2.2.1 x (le_of_lt hx_pos))

end Positivity

/-! ### Proposition 3.12 (`\label{sferycznosc}`) -/

section SphericalApproximation

/-- Uniform radial Laplace comparability (`\label{warunek na miary radialne}`): there exists
`K ≥ 1` such that `J_{γ_{ξ₁}}(b) ≤ K · J_{γ_{ξ₂}}(b)` for all `b ≥ 0` and all
`ξ₁, ξ₂ ∈ supp(λ)`. -/
def HasUniformRadialLaplaceComparability {d : ℕ}
    (lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ)
    (K : ℝ) : Prop :=
  1 ≤ K ∧
  ∀ b ≥ 0, ∀ ξ₁ ∈ lam.support, ∀ ξ₂ ∈ lam.support,
    radialLaplaceExponent (γ ξ₁) b ≤ K * radialLaplaceExponent (γ ξ₂) b

private lemma monotoneOn_radialLaplaceExponent {ρ : Measure ℝ}
    (hρ : IsRadialLevyMeasure ρ) :
    MonotoneOn (radialLaplaceExponent ρ) (Set.Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  simp only [radialLaplaceExponent_def]
  refine integral_mono_ae
    (integrableOn_laplaceJumpKernel_Ioi hρ ha)
    (integrableOn_laplaceJumpKernel_Ioi hρ hb) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  exact strictMonoOn_laplaceJumpKernel.monotoneOn
    (Set.mem_Ici.mpr (mul_nonneg ha hr.le))
    (Set.mem_Ici.mpr (mul_nonneg hb hr.le))
    (mul_le_mul_of_nonneg_right hab hr.le)

/-- Disintegration of `jumpLaplaceExponent ν u` into radial Laplace exponents along `lam`. -/
lemma ofReal_jumpLaplaceExponent_eq_lintegral {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMartingaleMeasure ν)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu_nonneg : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      0 ≤ ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫) :
    ENNReal.ofReal (jumpLaplaceExponent ν u) =
      ∫⁻ ξ, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
        ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫) ∂lam := by
  have hu_ν : ∀ᵐ y ∂ν, 0 ≤ ⟪u, y⟫ := by
    let A : Set (EuclideanSpace ℝ (Fin d)) := {y | ⟪u, y⟫ < 0}
    have hA_meas : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
    have hA_eq : {y : EuclideanSpace ℝ (Fin d) | ¬0 ≤ ⟪u, y⟫} = A := by ext y; exact not_le
    rw [ae_iff, hA_eq, hsph.measure_apply hA_meas]
    have hmeas_ind : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫⁻ r in Set.Ioi (0 : ℝ),
          A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
            (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) :=
      hsph.measurable_lintegral _ ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA_meas)
    rw [lintegral_eq_zero_iff hmeas_ind]
    filter_upwards [hu_nonneg] with (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hξ
    refine setLIntegral_eq_zero measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [Set.indicator_of_notMem (by
      change ¬ (⟪u, r • (ξ : EuclideanSpace ℝ (Fin d))⟫ < 0)
      rw [inner_smul_right, not_lt]
      exact mul_nonneg hr.le hξ), Pi.zero_apply]
  have hint := integrable_laplaceJumpKernel_inner hν hu_ν
  rw [jumpLaplaceExponent_def,
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _),
    hsph.lintegral_eq _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [hsph.ae_isRadialLevyMeasure hν, hu_nonneg] with
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hγξ hξ
  have hint_r := integrableOn_laplaceJumpKernel_Ioi hγξ hξ
  rw [radialLaplaceExponent_def,
    ofReal_integral_eq_lintegral_ofReal hint_r
      (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [inner_smul_right, mul_comm]

private lemma exists_eps_small_for_spherical {K ε₀ : ℝ}
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      (1 + ε) ^ 2 + 4 * K * ε / (1 - ε) ^ 3 ≤ 1 + ε₀ ∧
      1 - ε₀ ≤ (1 - ε) ^ 2 * (1 - 4 * K * ε / (1 - ε) ^ 3) := by
  let f₁ : ℝ → ℝ := fun ε ↦ (1 + ε) ^ 2 + 4 * K * ε / (1 - ε) ^ 3
  let f₂ : ℝ → ℝ := fun ε ↦ (1 - ε) ^ 2 * (1 - 4 * K * ε / (1 - ε) ^ 3)
  have hf₁_cont : ContinuousAt f₁ 0 := by dsimp [f₁]; fun_prop (disch := norm_num)
  have hf₂_cont : ContinuousAt f₂ 0 := by dsimp [f₂]; fun_prop (disch := norm_num)
  have hf₁_val : f₁ 0 = 1 := by simp [f₁]
  have hf₂_val : f₂ 0 = 1 := by simp [f₂]
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), f₁ ε < 1 + ε₀ :=
    hf₁_cont.eventually (gt_mem_nhds (by linarith [hε₀.1]))
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 - ε₀ < f₂ ε :=
    hf₂_cont.eventually (lt_mem_nhds (by linarith [hε₀.1]))
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < 1 := gt_mem_nhds zero_lt_one
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f₁ ε < 1 + ε₀ ∧ 1 - ε₀ < f₂ ε ∧ ε < 1 :=
    nhdsWithin_le_nhds (h1.and (h2.and h3))
  obtain ⟨ε, hε_mem, hε_pos⟩ := (hall.and self_mem_nhdsWithin).exists
  exact ⟨ε, ⟨hε_pos, hε_mem.2.2⟩, hε_mem.1.le, hε_mem.2.1.le⟩

private lemma exists_eta_small_sphere_slice {d : ℕ}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsFiniteMeasure lam] (G_inf : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      lam {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        0 < ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ ∧
        ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ < η} ≤ ENNReal.ofReal c := by
  let E : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    fun n ↦ {ξ | 0 < ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ ∧
      ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ < 1 / ((n : ℝ) + 2)}
  have hE_anti : Antitone E := by
    intro m n hmn ξ hξ
    refine ⟨hξ.1, hξ.2.trans_le ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
  have hinner_meas : Measurable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hE_meas : ∀ n, NullMeasurableSet (E n) lam := fun n ↦ by
    dsimp [E]
    exact ((measurableSet_lt measurable_const hinner_meas).inter
      (measurableSet_lt hinner_meas measurable_const)).nullMeasurableSet
  have hinter_empty : (⋂ n : ℕ, E n) = ∅ := by
    ext ξ
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hpos : 0 < ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨n, fun hmem ↦ ?_⟩
      have h2 : ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ < 1 / ((n : ℝ) + 2) := hmem.2
      have hlt_div : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    · exact ⟨0, fun hmem ↦ hpos hmem.1⟩
  have htend : Tendsto (fun n ↦ lam (E n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top lam (E 0)⟩
    rw [hinter_empty, measure_empty] at h
    exact h
  have hev := (tendsto_order.mp htend).2 (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hc)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨1 / ((n : ℝ) + 2), ⟨by positivity, ?_⟩, hn.le⟩
  rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Under `IsRadialLevyMeasure` on `supp(λ)` and uniform radial Laplace comparability
`HasUniformRadialLaplaceComparability`, if `infiniteVariationDirections lam γ` is nonempty then
every direction in `supp(λ)` has infinite variation
(`infiniteVariationDirections lam γ = lam.support`). -/
theorem infiniteVariationDirections_eq_support_of_nonempty {d : ℕ}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hrad_supp : ∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ))
    {K : ℝ} (hcomp : HasUniformRadialLaplaceComparability lam γ K)
    (hne : (infiniteVariationDirections lam γ).Nonempty) :
    infiniteVariationDirections lam γ = lam.support := by
  obtain ⟨ξ₀, hξ₀_supp, hξ₀_top⟩ := hne
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hcomp.1
  refine Set.Subset.antisymm (fun _ h ↦ h.1) fun ξ hξ_supp ↦ ⟨hξ_supp, ?_⟩
  by_contra hne_top
  have hfin_Ioc : ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ) < ⊤ :=
    lt_top_iff_ne_top.mpr hne_top
  have hrad_ξ := hrad_supp ξ hξ_supp
  have hrad_ξ₀ := hrad_supp ξ₀ hξ₀_supp
  have hfin_Ioi1 : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal r ∂(γ ξ) < ⊤ := by
    refine lt_of_le_of_lt ?_ hrad_ξ.2.hasFiniteIntegral
    refine (setLIntegral_mono' measurableSet_Ioi fun r (hr : 1 < r) ↦ ?_).trans
      (lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one))
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_min (sq_nonneg r) (zero_lt_one.trans hr).le)]
    exact ENNReal.ofReal_le_ofReal (le_min (by nlinarith) le_rfl)
  have hfin_Ioi : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r ∂(γ ξ) < ⊤ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
    exact lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨hfin_Ioc, hfin_Ioi1⟩)
  have hint_r_ξ : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioi 0) (γ ξ) :=
    ⟨measurable_id.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi
        fun _ (hr : 0 < _) ↦ hr.le)).mpr hfin_Ioi⟩
  let M : ℝ := ∫ r in Set.Ioi (0 : ℝ), r ∂(γ ξ)
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun _ (hr : 0 < _) ↦ hr.le
  have hJ_ξ_le : ∀ {b : ℝ}, 0 < b → radialLaplaceExponent (γ ξ) b ≤ b * M := by
    intro b hb
    rw [radialLaplaceExponent_def]
    calc ∫ r in Set.Ioi (0 : ℝ), laplaceJumpKernel (b * r) ∂(γ ξ)
        ≤ ∫ r in Set.Ioi (0 : ℝ), b * r ∂(γ ξ) :=
          integral_mono_ae (integrableOn_laplaceJumpKernel_Ioi hrad_ξ hb.le)
            (hint_r_ξ.const_mul b) (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
              laplaceJumpKernel_le_self (mul_nonneg hb.le hr.le))
      _ = b * M := integral_const_mul b _
  let ε_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hε_pos (n : ℕ) : 0 < ε_seq n := by dsimp [ε_seq]; positivity
  have hseq_le (n : ℕ) :
      ∫⁻ r in Set.Ioc (ε_seq n) 1, ENNReal.ofReal r ∂(γ ξ₀) ≤ ENNReal.ofReal (2 * K * M) := by
    let b_n : ℝ := 2 * ((n : ℝ) + 2)
    have hb_n_pos : 0 < b_n := by dsimp [b_n]; positivity
    have hb_ε : b_n * ε_seq n = 2 := by
      dsimp [b_n, ε_seq]; field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity]
    have hlow : ENNReal.ofReal ((1 / 2) * b_n) *
          ∫⁻ r in Set.Ioc (ε_seq n) 1, ENNReal.ofReal r ∂(γ ξ₀) ≤
        ENNReal.ofReal (radialLaplaceExponent (γ ξ₀) b_n) := by
      rw [radialLaplaceExponent_def,
        ofReal_integral_eq_lintegral_ofReal
          (integrableOn_laplaceJumpKernel_Ioi hrad_ξ₀ hb_n_pos.le)
          (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _),
        ← lintegral_const_mul _ ENNReal.measurable_ofReal]
      refine (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_).trans
        (lintegral_mono_set fun _ hr ↦ lt_trans (hε_pos n) hr.1)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbr_gt2 : 2 < b_n * r := by
        calc (2 : ℝ) = b_n * ε_seq n := hb_ε.symm
          _ < b_n * r := mul_lt_mul_of_pos_left hr.1 hb_n_pos
      have hexp_pos : 0 < Real.exp (-(b_n * r)) := Real.exp_pos _
      rw [laplaceJumpKernel_def]
      linarith
    have hhi : radialLaplaceExponent (γ ξ₀) b_n ≤ ((1 / 2) * b_n) * (2 * K * M) := by
      calc radialLaplaceExponent (γ ξ₀) b_n
          ≤ K * radialLaplaceExponent (γ ξ) b_n :=
            hcomp.2 b_n hb_n_pos.le ξ₀ hξ₀_supp ξ hξ_supp
        _ ≤ K * (b_n * M) := mul_le_mul_of_nonneg_left (hJ_ξ_le hb_n_pos) hK_pos.le
        _ = ((1 / 2) * b_n) * (2 * K * M) := by ring
    have hc_ne0 : ENNReal.ofReal ((1 / 2) * b_n) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hmul_le : ENNReal.ofReal ((1 / 2) * b_n) *
          ∫⁻ r in Set.Ioc (ε_seq n) 1, ENNReal.ofReal r ∂(γ ξ₀) ≤
        ENNReal.ofReal ((1 / 2) * b_n) * ENNReal.ofReal (2 * K * M) :=
      hlow.trans ((ENNReal.ofReal_le_ofReal hhi).trans_eq
        (ENNReal.ofReal_mul (by positivity)))
    calc ∫⁻ r in Set.Ioc (ε_seq n) 1, ENNReal.ofReal r ∂(γ ξ₀)
        = (ENNReal.ofReal ((1 / 2) * b_n))⁻¹ *
            (ENNReal.ofReal ((1 / 2) * b_n) *
              ∫⁻ r in Set.Ioc (ε_seq n) 1, ENNReal.ofReal r ∂(γ ξ₀)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal ((1 / 2) * b_n))⁻¹ *
            (ENNReal.ofReal ((1 / 2) * b_n) * ENNReal.ofReal (2 * K * M)) :=
          mul_le_mul_of_nonneg_left hmul_le bot_le
      _ = ENNReal.ofReal (2 * K * M) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
  have hunion : (⋃ n : ℕ, Set.Ioc (ε_seq n) 1) = Set.Ioc (0 : ℝ) 1 := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun ⟨n, hr1, hr2⟩ ↦ ⟨lt_trans (hε_pos n) hr1, hr2⟩, fun ⟨hr1, hr2⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr1
    refine ⟨n, ?_, hr2⟩
    dsimp [ε_seq]
    exact lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hn
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Set.Ioc (ε_seq n) 1) :=
    Monotone.directed_le fun m n hmn ↦ Set.Ioc_subset_Ioc_left (by
      dsimp [ε_seq]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 2))
  have htop_le : ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ₀) ≤
      ENNReal.ofReal (2 * K * M) := by
    rw [← hunion, setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_le hseq_le
  rw [hξ₀_top, top_le_iff] at htop_le
  exact ENNReal.ofReal_ne_top htop_le

/-- Directional asymptotic comparability (`\label{sferycznosc}`) for unit directions `u` near
`G_∞` and any scale `t ≥ 0`. -/
theorem exists_delta_directional_jumpLaplaceExponent_approx {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν)
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (hrad_supp : ∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ))
    {K : ℝ} (hcomp : HasUniformRadialLaplaceComparability lam γ K)
    (hspan : Submodule.span ℝ ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    {G_inf : EuclideanSpace ℝ (Fin d)} (hG_inf_norm : ‖G_inf‖ = 1)
    (hcluster : G_inf ∈ closure ((fun x : ℝ ↦ ‖G x‖⁻¹ • G x) '' Set.Ioi 0)) :
    ∀ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ (t : ℝ), 0 ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
      (∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
        0 ≤ ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫) →
      ‖u - G_inf‖ ≤ δ →
      (1 - ε₀) * jumpLaplaceExponent ν (t • G_inf) ≤ jumpLaplaceExponent ν (t • u) ∧
      jumpLaplaceExponent ν (t • u) ≤ (1 + ε₀) * jumpLaplaceExponent ν (t • G_inf) := by
  intro ε₀ hε₀
  have : IsFiniteMeasure lam := hsph.isFiniteMeasure
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hcomp.1
  have hae_nonneg_or_zero :=
    hsph.ae_nonneg_inner_or_radial_zero (nu_inner_lt_zero_eq_zero_of_clusterPoint hgen hcluster)
  have hae_supp : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      ξ ∈ lam.support := ae_iff.mp lam.measure_compl_support
  -- Case 1: `supp(λ) = ∅`, so `ν = 0` and `J_X ≡ 0`
  by_cases hall_zero : ∀ ξ ∈ lam.support, γ ξ (Set.Ioi 0) = 0
  · refine ⟨1 / 2, by norm_num, fun t _ u _ _ ↦ ?_⟩
    have hν0 : ν = 0 := by
      refine Measure.measure_univ_eq_zero.mp ?_
      rw [hsph.measure_apply MeasurableSet.univ]
      simp only [Set.indicator_univ, Pi.one_apply]
      rw [lintegral_eq_zero_iff (hsph.measurable_lintegral _ measurable_const)]
      filter_upwards [hae_supp] with
        (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hξ
      simp [hall_zero ξ hξ]
    simp [jumpLaplaceExponent_def, hν0]
  push Not at hall_zero
  obtain ⟨ξ₀, hξ₀_supp, hξ₀_ne⟩ := hall_zero
  have hγ_pos_supp : ∀ ξ ∈ lam.support, ∀ s > 0, 0 < radialLaplaceExponent (γ ξ) s := by
    intro ξ hξ s hs
    have h0 := radialLaplaceExponent_pos (hrad_supp ξ₀ hξ₀_supp) hξ₀_ne hs
    have hcomp_s := hcomp.2 s hs.le ξ₀ hξ₀_supp ξ hξ
    exact pos_of_mul_pos_right (lt_of_lt_of_le h0 hcomp_s) hK_pos.le
  have hae_Ginf_nn :
      ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
        0 ≤ ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
    filter_upwards [hae_nonneg_or_zero, hae_supp] with
      (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hor hξ_supp
    refine hor.resolve_right fun h0 ↦ ?_
    have hpos := hγ_pos_supp ξ hξ_supp 1 zero_lt_one
    rw [radialLaplaceExponent_def, Measure.restrict_eq_zero.mpr h0, integral_zero_measure] at hpos
    exact lt_irrefl 0 hpos
  let P : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {ξ | 0 < ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫}
  have hP_ne_zero : lam P ≠ 0 := by
    have hGinf_ne : G_inf ≠ 0 := fun h0 ↦ by simp [h0] at hG_inf_norm
    have hex_dir : ∃ ξ₁ ∈ lam.support, ⟪G_inf, (ξ₁ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0 := by
      by_contra hall
      push Not at hall
      let orth : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        { carrier := {y : EuclideanSpace ℝ (Fin d) | ⟪G_inf, y⟫ = 0}
          zero_mem' := inner_zero_right _
          add_mem' := fun {u v} (hu : ⟪G_inf, u⟫ = 0) (hv : ⟪G_inf, v⟫ = 0) ↦ by
            change ⟪G_inf, u + v⟫ = 0; rw [inner_add_right, hu, hv, add_zero]
          smul_mem' := fun r {u} (hu : ⟪G_inf, u⟫ = 0) ↦ by
            change ⟪G_inf, r • u⟫ = 0; rw [inner_smul_right, hu, mul_zero] }
      have hsub : Submodule.span ℝ
          ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) ≤ orth := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨ξ, hξ, rfl⟩
        exact hall ξ hξ
      rw [hspan, top_le_iff] at hsub
      have hmem : G_inf ∈ orth := by rw [hsub]; trivial
      exact hGinf_ne (inner_self_eq_zero.mp hmem)
    obtain ⟨ξ₁, hξ₁_supp, hξ₁_ne⟩ := hex_dir
    let U₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      {ξ | ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0}
    have hU₁_open : IsOpen U₁ :=
      isOpen_ne.preimage (continuous_const.inner continuous_subtype_val)
    have hU₁_pos : lam U₁ ≠ 0 := by
      intro hU0
      exact (MeasureTheory.Measure.mem_support_iff.mp hξ₁_supp)
        (Filter.eventually_smallSets.mpr
          ⟨U₁, hU₁_open.mem_nhds hξ₁_ne, fun u hu ↦
            not_lt_of_ge (le_of_eq (measure_mono_null hu hU0))⟩)
    intro hP0
    apply hU₁_pos
    have hneg_null : lam {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ < 0} = 0 := by
      have hae' := hae_Ginf_nn
      rw [ae_iff] at hae'
      simpa [not_le] using hae'
    refine measure_mono_null ?_ (measure_union_null hP0 hneg_null)
    intro ξ (hξ : ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0)
    rcases lt_trichotomy ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact absurd heq hξ
    · exact Or.inl hgt
  let L : ℝ := (lam P).toReal
  have hL_pos : 0 < L := ENNReal.toReal_pos hP_ne_zero (measure_ne_top lam P)
  obtain ⟨ε, hε, hε_up, hε_lo⟩ := exists_eps_small_for_spherical (K := K) hε₀
  obtain ⟨η₀, hη₀, hlam_η₀⟩ := exists_eta_small_sphere_slice (lam := lam) G_inf (half_pos hL_pos)
  let M_lam : ℝ := (lam Set.univ).toReal
  have hM_lam_pos : 0 < M_lam := by
    refine ENNReal.toReal_pos (fun h0 ↦ hP_ne_zero ?_) (measure_ne_top lam Set.univ)
    exact measure_mono_null (Set.subset_univ P) h0
  let c_small : ℝ := min 1 ((L / 2) * (4 * ε / (1 - ε) ^ 3) / (4 * K * M_lam))
  have hc_small_pos : 0 < c_small := by
    have h1m : 0 < 1 - ε := sub_pos.mpr hε.2
    have hnum : 0 < 4 * ε / (1 - ε) ^ 3 := div_pos (by linarith [hε.1]) (pow_pos h1m 3)
    positivity
  let η : ℝ := η₀ * min ε c_small
  have hη_pos : 0 < η := mul_pos hη₀.1 (lt_min hε.1 hc_small_pos)
  have hη_le_η₀ : η ≤ η₀ :=
    mul_le_of_le_one_right hη₀.1.le ((min_le_right _ _).trans (min_le_left _ _))
  have hη_ratio : η / η₀ = min ε c_small := by dsimp [η]; field_simp [hη₀.1.ne']
  have hη_ratio_le_ε : η / η₀ ≤ ε := hη_ratio.le.trans (min_le_left _ _)
  have hη_ratio_le_c : η / η₀ ≤ (L / 2) * (4 * ε / (1 - ε) ^ 3) / (4 * K * M_lam) :=
    hη_ratio.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let δ : ℝ := min (η * ε) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (mul_pos hη_pos hε.1) (by norm_num)
  refine ⟨δ, hδ_pos, fun (t : ℝ) ht u hu_nn hu_dist ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [jumpLaplaceExponent_zero]
  have hδ_le_ηε : δ ≤ η * ε := min_le_left _ _
  have hinner_meas : Measurable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  -- Lower bound set `S_big := {ξ | η₀ ≤ ⟪G_inf, ξ⟫}` has `lam S_big ≥ ENNReal.ofReal (L / 2)`
  let S_big : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {ξ | η₀ ≤ ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫}
  have hS_big_lam : ENNReal.ofReal (L / 2) ≤ lam S_big := by
    let E₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      {ξ | 0 < ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ ∧
        ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ < η₀}
    have hE₀_meas : MeasurableSet E₀ :=
      (measurableSet_lt measurable_const hinner_meas).inter
        (measurableSet_lt hinner_meas measurable_const)
    have hdiff_eq : P \ E₀ = S_big := by
      ext ξ
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, P, E₀, S_big]
      constructor
      · rintro ⟨hpos, hnot⟩
        by_contra hlt; push Not at hlt; exact hnot ⟨hpos, hlt⟩
      · intro hge
        exact ⟨hη₀.1.trans_le hge, fun h ↦ not_lt_of_ge hge h.2⟩
    have hsub_PE : E₀ ⊆ P := fun _ h ↦ h.1
    rw [← hdiff_eq, measure_sdiff hsub_PE hE₀_meas.nullMeasurableSet (measure_ne_top lam E₀)]
    have hlamP_eq : lam P = ENNReal.ofReal L :=
      (ENNReal.ofReal_toReal (measure_ne_top lam P)).symm
    rw [hlamP_eq]
    calc ENNReal.ofReal (L / 2) = ENNReal.ofReal L - ENNReal.ofReal (L / 2) := by
          rw [← ENNReal.ofReal_sub L (half_pos hL_pos).le]; congr 1; ring
      _ ≤ ENNReal.ofReal L - lam E₀ := tsub_le_tsub_left hlam_η₀ _
  have hS_big_ne_zero : lam S_big ≠ 0 := by
    intro h0
    rw [h0] at hS_big_lam
    exact not_lt_of_ge hS_big_lam (ENNReal.ofReal_pos.mpr (half_pos hL_pos))
  have hS_big_inter_nonempty : (S_big ∩ lam.support).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hS_big_ne_zero
    refine measure_mono_null (fun ξ hξ ↦ ?_) lam.measure_compl_support
    intro hsupp
    have : ξ ∈ S_big ∩ lam.support := ⟨hξ, hsupp⟩
    rw [hemp] at this; exact this
  obtain ⟨ξ_star, hξ_star_big, hξ_star_supp⟩ := hS_big_inter_nonempty
  let m₀ : ℝ := radialLaplaceExponent (γ ξ_star) (t * η₀)
  have hm₀_pos : 0 < m₀ := hγ_pos_supp ξ_star hξ_star_supp (t * η₀) (mul_pos ht_pos hη₀.1)
  have hm₀_scale : radialLaplaceExponent (γ ξ_star) (t * η) ≤ (η / η₀) * m₀ := by
    have hrad_star := hrad_supp ξ_star hξ_star_supp
    have hinv_ge : 1 ≤ η₀ / η := (one_le_div hη_pos).mpr hη_le_η₀
    have hsuper : (η₀ / η) * radialLaplaceExponent (γ ξ_star) (t * η) ≤ m₀ := by
      have harg : (η₀ / η) * (t * η) = t * η₀ := by field_simp [hη_pos.ne']
      dsimp [m₀]
      rw [← harg, radialLaplaceExponent_def, radialLaplaceExponent_def, ← integral_const_mul]
      refine integral_mono_ae
        ((integrableOn_laplaceJumpKernel_Ioi hrad_star (mul_nonneg ht_pos.le hη_pos.le)).const_mul
          (η₀ / η))
        (integrableOn_laplaceJumpKernel_Ioi hrad_star
          (mul_nonneg (div_nonneg hη₀.1.le hη_pos.le) (mul_nonneg ht_pos.le hη_pos.le))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      simpa [mul_assoc] using
        mul_laplaceJumpKernel_le_of_one_le
          (mul_nonneg (mul_nonneg ht_pos.le hη_pos.le) hv.le)
          hinv_ge
    calc radialLaplaceExponent (γ ξ_star) (t * η)
        = (η / η₀) * ((η₀ / η) * radialLaplaceExponent (γ ξ_star) (t * η)) := by
            field_simp [hη_pos.ne', hη₀.1.ne']
      _ ≤ (η / η₀) * m₀ := mul_le_mul_of_nonneg_left hsuper (div_nonneg hη_pos.le hη₀.1.le)
  -- Partition `𝕊^{d-1}` into `V_small := {ξ | ⟪G_inf, ξ⟫ < η}` and `V_smallᶜ`
  let V_small : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {ξ | ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ < η}
  have hV_small_meas : MeasurableSet V_small := measurableSet_lt hinner_meas measurable_const
  -- General small-slice bound for any vector `w` satisfying `0 ≤ ⟪w, ξ⟫ ≤ 2 * η` a.e. on `V_small`
  let tail_cap : ℝ := (L / 2) * (4 * ε / (1 - ε) ^ 3) * m₀
  have hV_small_cap : ∀ w : EuclideanSpace ℝ (Fin d),
      (∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
        0 ≤ ⟪w, (ξ : EuclideanSpace ℝ (Fin d))⟫) →
      (∀ ξ ∈ V_small, ⟪w, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≤ 2 * η) →
      ∫⁻ ξ in V_small, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
        (t * ⟪w, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam ≤ ENNReal.ofReal tail_cap := by
    intro w hw_nn hw_bd
    have hae_bd : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam.restrict V_small,
        ENNReal.ofReal (radialLaplaceExponent (γ ξ)
          (t * ⟪w, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ≤
        ENNReal.ofReal (4 * K * (η / η₀) * m₀) := by
      rw [ae_restrict_iff' hV_small_meas]
      filter_upwards [hw_nn, hae_supp] with
        (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hw_ξ hξ_supp hξ_V
      apply ENNReal.ofReal_le_ofReal
      have hrad := hrad_supp ξ hξ_supp
      have hstep1 : radialLaplaceExponent (γ ξ) (t * ⟪w, (ξ : EuclideanSpace ℝ (Fin d))⟫) ≤
          radialLaplaceExponent (γ ξ) (2 * (t * η)) := by
        refine monotoneOn_radialLaplaceExponent hrad
          (Set.mem_Ici.mpr (mul_nonneg ht_pos.le hw_ξ))
          (Set.mem_Ici.mpr (mul_nonneg (by norm_num) (mul_nonneg ht_pos.le hη_pos.le))) ?_
        calc t * ⟪w, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≤ t * (2 * η) :=
              mul_le_mul_of_nonneg_left (hw_bd ξ hξ_V) ht_pos.le
          _ = 2 * (t * η) := by ring
      have hstep2 : radialLaplaceExponent (γ ξ) (2 * (t * η)) ≤
          4 * radialLaplaceExponent (γ ξ) (t * η) := by
        have hb2 := (radialLaplaceExponent_mul_bounds hrad (mul_nonneg ht_pos.le hη_pos.le)
          (by norm_num : (0 : ℝ) < 2)).2
        have hmax : max (1 : ℝ) ((2 : ℝ) ^ 2) = 4 := by norm_num
        rwa [hmax] at hb2
      have hstep3 : radialLaplaceExponent (γ ξ) (t * η) ≤
          K * radialLaplaceExponent (γ ξ_star) (t * η) :=
        hcomp.2 (t * η) (mul_nonneg ht_pos.le hη_pos.le) ξ hξ_supp ξ_star hξ_star_supp
      calc radialLaplaceExponent (γ ξ) (t * ⟪w, (ξ : EuclideanSpace ℝ (Fin d))⟫)
          ≤ 4 * radialLaplaceExponent (γ ξ) (t * η) := hstep1.trans hstep2
        _ ≤ 4 * (K * radialLaplaceExponent (γ ξ_star) (t * η)) :=
            mul_le_mul_of_nonneg_left hstep3 (by norm_num)
        _ ≤ 4 * (K * ((η / η₀) * m₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm₀_scale hK_pos.le) (by norm_num)
        _ = 4 * K * (η / η₀) * m₀ := by ring
    have hcoeff_nn : 0 ≤ 4 * K * (η / η₀) * m₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK_pos.le)
        (div_nonneg hη_pos.le hη₀.1.le)) hm₀_pos.le
    calc ∫⁻ ξ in V_small, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
          (t * ⟪w, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam
        ≤ ∫⁻ _ in V_small, ENNReal.ofReal (4 * K * (η / η₀) * m₀) ∂lam :=
          lintegral_mono_ae hae_bd
      _ = ENNReal.ofReal (4 * K * (η / η₀) * m₀) * lam V_small := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (4 * K * (η / η₀) * m₀) * lam Set.univ :=
          mul_le_mul_right (measure_mono (Set.subset_univ V_small)) _
      _ = ENNReal.ofReal (4 * K * M_lam * (η / η₀) * m₀) := by
          have hlam_u : lam Set.univ = ENNReal.ofReal M_lam :=
            (ENNReal.ofReal_toReal (measure_ne_top lam Set.univ)).symm
          rw [hlam_u, ← ENNReal.ofReal_mul hcoeff_nn]; congr 1; ring
      _ ≤ ENNReal.ofReal tail_cap := by
          apply ENNReal.ofReal_le_ofReal
          dsimp [tail_cap]
          have hmul : 4 * K * M_lam * (η / η₀) ≤ (L / 2) * (4 * ε / (1 - ε) ^ 3) := by
            calc 4 * K * M_lam * (η / η₀)
                ≤ 4 * K * M_lam * ((L / 2) * (4 * ε / (1 - ε) ^ 3) / (4 * K * M_lam)) :=
                  mul_le_mul_of_nonneg_left hη_ratio_le_c
                    (mul_nonneg (mul_nonneg (by norm_num) hK_pos.le) hM_lam_pos.le)
              _ = (L / 2) * (4 * ε / (1 - ε) ^ 3) := by field_simp [hK_pos.ne', hM_lam_pos.ne']
          exact mul_le_mul_of_nonneg_right hmul hm₀_pos.le
  have hV_small_u :
      ∫⁻ ξ in V_small, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
        (t * ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam ≤ ENNReal.ofReal tail_cap := by
    refine hV_small_cap u hu_nn fun ξ (hξ_V : ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ < η) ↦ ?_
    have hξ_norm : ‖(ξ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hdiff_le : ⟪u - G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≤ η * ε := by
      calc ⟪u - G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫
          ≤ |⟪u - G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫| := le_abs_self _
        _ ≤ ‖u - G_inf‖ * ‖(ξ : EuclideanSpace ℝ (Fin d))‖ := abs_real_inner_le_norm _ _
        _ = ‖u - G_inf‖ := by rw [hξ_norm, mul_one]
        _ ≤ δ := hu_dist
        _ ≤ η * ε := hδ_le_ηε
    have hsplit : ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫ =
        ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ + ⟪u - G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
      rw [inner_sub_left]; ring
    have hηε_le : η * ε ≤ η := mul_le_of_le_one_right hη_pos.le hε.2.le
    linarith
  have hV_small_Ginf :
      ∫⁻ ξ in V_small, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
        (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam ≤ ENNReal.ofReal tail_cap :=
    hV_small_cap G_inf hae_Ginf_nn fun _ (hξ_V : ⟪G_inf, _⟫ < η) ↦ by linarith
  -- Lower bound on `J_X(t • G_inf)` via `S_big ⊆ V_smallᶜ`
  have hJ_Ginf_lower : (L / 2) * (m₀ / K) ≤ jumpLaplaceExponent ν (t • G_inf) := by
    have hae_Ginf_t : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
        0 ≤ ⟪t • G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
      filter_upwards [hae_Ginf_nn] with ξ hξ
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      exact mul_nonneg ht_pos.le hξ
    have hlint_eq := ofReal_jumpLaplaceExponent_eq_lintegral hν hsph hae_Ginf_t
    simp_rw [inner_smul_left, starRingEnd_apply, star_trivial] at hlint_eq
    have hae_S : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam.restrict S_big,
        ENNReal.ofReal (m₀ / K) ≤
          ENNReal.ofReal (radialLaplaceExponent (γ ξ)
            (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)) := by
      have hS_meas : MeasurableSet S_big := measurableSet_le measurable_const hinner_meas
      rw [ae_restrict_iff' hS_meas]
      filter_upwards [hae_supp] with
        (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hξ_supp (hξ_S : η₀ ≤ _)
      apply ENNReal.ofReal_le_ofReal
      have hmono := monotoneOn_radialLaplaceExponent (hrad_supp ξ_star hξ_star_supp)
        (Set.mem_Ici.mpr (mul_nonneg ht_pos.le hη₀.1.le))
        (Set.mem_Ici.mpr (mul_nonneg ht_pos.le (hη₀.1.trans_le hξ_S).le))
        (mul_le_mul_of_nonneg_left hξ_S ht_pos.le)
      have hcomp_s := hcomp.2 (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)
        (mul_nonneg ht_pos.le (hη₀.1.trans_le hξ_S).le) ξ_star hξ_star_supp ξ hξ_supp
      rw [div_le_iff₀ hK_pos, mul_comm]
      exact hmono.trans hcomp_s
    have h1 : ENNReal.ofReal ((L / 2) * (m₀ / K)) ≤
        ∫⁻ ξ in S_big, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
          (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam := by
      calc ENNReal.ofReal ((L / 2) * (m₀ / K))
          = ENNReal.ofReal (m₀ / K) * ENNReal.ofReal (L / 2) := by
              rw [← ENNReal.ofReal_mul (div_nonneg hm₀_pos.le hK_pos.le)]; congr 1; ring
        _ ≤ ENNReal.ofReal (m₀ / K) * lam S_big := mul_le_mul_right hS_big_lam _
        _ = ∫⁻ _ in S_big, ENNReal.ofReal (m₀ / K) ∂lam := (setLIntegral_const _ _).symm
        _ ≤ _ := lintegral_mono_ae hae_S
    have h2 : ∫⁻ ξ in S_big, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
          (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam ≤
        ENNReal.ofReal (jumpLaplaceExponent ν (t • G_inf)) := by
      rw [hlint_eq]; exact setLIntegral_le_lintegral S_big _
    exact (ENNReal.ofReal_le_ofReal_iff (jumpLaplaceExponent_nonneg)).mp (h1.trans h2)
  have hfrac_nn : 0 ≤ 4 * K * ε / (1 - ε) ^ 3 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK_pos.le) hε.1.le)
      (pow_nonneg (sub_pos.mpr hε.2).le 3)
  have htail_nn : 0 ≤ tail_cap :=
    mul_nonneg
      (mul_nonneg (half_pos hL_pos).le
        (div_nonneg (mul_nonneg (by norm_num) hε.1.le) (pow_nonneg (sub_pos.mpr hε.2).le 3)))
      hm₀_pos.le
  have htail_le : tail_cap ≤ (4 * K * ε / (1 - ε) ^ 3) * jumpLaplaceExponent ν (t • G_inf) := by
    dsimp [tail_cap]
    have heq : (L / 2) * (4 * ε / (1 - ε) ^ 3) * m₀ =
        (4 * K * ε / (1 - ε) ^ 3) * ((L / 2) * (m₀ / K)) := by field_simp [hK_pos.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_left hJ_Ginf_lower hfrac_nn
  -- Two-sided comparison on `V_smallᶜ = {ξ | η ≤ ⟪G_inf, ξ⟫}`
  let I_u_compl := ∫⁻ ξ in V_smallᶜ, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
    (t * ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam
  let I_G_compl := ∫⁻ ξ in V_smallᶜ, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
    (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam
  have hcompl_bounds :
      ENNReal.ofReal ((1 - ε) ^ 2) * I_G_compl ≤ I_u_compl ∧
      I_u_compl ≤ ENNReal.ofReal ((1 + ε) ^ 2) * I_G_compl := by
    have hae_comp : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam.restrict V_smallᶜ,
        ENNReal.ofReal ((1 - ε) ^ 2) * ENNReal.ofReal (radialLaplaceExponent (γ ξ)
          (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ≤
          ENNReal.ofReal (radialLaplaceExponent (γ ξ)
            (t * ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∧
        ENNReal.ofReal (radialLaplaceExponent (γ ξ)
            (t * ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ≤
          ENNReal.ofReal ((1 + ε) ^ 2) * ENNReal.ofReal (radialLaplaceExponent (γ ξ)
            (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)) := by
      rw [ae_restrict_iff' hV_small_meas.compl]
      filter_upwards [hu_nn, hae_supp] with
        (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hu_ξ hξ_supp hξ_compl
      have hξ_ge : η ≤ ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := not_lt.mp hξ_compl
      have hξ_pos : 0 < ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := hη_pos.trans_le hξ_ge
      have hξ_norm : ‖(ξ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
      have hdiff_abs : |⟪u - G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫| ≤
          ε * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
        calc |⟪u - G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫|
            ≤ ‖u - G_inf‖ * ‖(ξ : EuclideanSpace ℝ (Fin d))‖ := abs_real_inner_le_norm _ _
          _ = ‖u - G_inf‖ := by rw [hξ_norm, mul_one]
          _ ≤ δ := hu_dist
          _ ≤ η * ε := hδ_le_ηε
          _ ≤ ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ * ε :=
              mul_le_mul_of_nonneg_right hξ_ge hε.1.le
          _ = ε * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by ring
      have hsplit : ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫ =
          ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ +
            ⟪u - G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
        rw [inner_sub_left]; ring
      have hlo_inner : (1 - ε) * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≤
          ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
        have := (abs_le.mp hdiff_abs).1; linarith
      have hhi_inner : ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≤
          (1 + ε) * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
        have := (abs_le.mp hdiff_abs).2; linarith
      have hrad := hrad_supp ξ hξ_supp
      have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε.2
      have h1m_lt1 : 1 - ε < 1 := by linarith [hε.1]
      have h1p_gt1 : 1 < 1 + ε := by linarith [hε.1]
      have hlo_J : (1 - ε) ^ 2 * radialLaplaceExponent (γ ξ)
            (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫) ≤
          radialLaplaceExponent (γ ξ) (t * ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫) := by
        have hb1 := (radialLaplaceExponent_mul_bounds hrad
          (mul_nonneg ht_pos.le hξ_pos.le) h1m_pos).1
        have hmin : min (1 : ℝ) ((1 - ε) ^ 2) = (1 - ε) ^ 2 := min_eq_right (by nlinarith)
        rw [hmin] at hb1
        refine hb1.trans (monotoneOn_radialLaplaceExponent hrad
          (Set.mem_Ici.mpr (mul_nonneg h1m_pos.le (mul_nonneg ht_pos.le hξ_pos.le)))
          (Set.mem_Ici.mpr (mul_nonneg ht_pos.le hu_ξ)) ?_)
        calc (1 - ε) * (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)
            = t * ((1 - ε) * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫) := by ring
          _ ≤ t * ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫ :=
              mul_le_mul_of_nonneg_left hlo_inner ht_pos.le
      have hhi_J : radialLaplaceExponent (γ ξ) (t * ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫) ≤
          (1 + ε) ^ 2 * radialLaplaceExponent (γ ξ)
            (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫) := by
        have hb2 := (radialLaplaceExponent_mul_bounds hrad
          (mul_nonneg ht_pos.le hξ_pos.le) (zero_lt_one.trans h1p_gt1)).2
        have hmax : max (1 : ℝ) ((1 + ε) ^ 2) = (1 + ε) ^ 2 := max_eq_right (by nlinarith)
        rw [hmax] at hb2
        refine (monotoneOn_radialLaplaceExponent hrad
          (Set.mem_Ici.mpr (mul_nonneg ht_pos.le hu_ξ))
          (Set.mem_Ici.mpr (mul_nonneg (zero_lt_one.trans h1p_gt1).le
            (mul_nonneg ht_pos.le hξ_pos.le))) ?_).trans hb2
        calc t * ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫
            ≤ t * ((1 + ε) * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫) :=
              mul_le_mul_of_nonneg_left hhi_inner ht_pos.le
          _ = (1 + ε) * (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫) := by ring
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ⟨ENNReal.ofReal_le_ofReal hlo_J, ENNReal.ofReal_le_ofReal hhi_J⟩
    refine ⟨?_, ?_⟩
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (hae_comp.mono fun _ h ↦ h.1)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (hae_comp.mono fun _ h ↦ h.2)
  -- Assemble full integrals over `𝕊^{d-1} = V_small ∪ V_smallᶜ`
  have hae_u_t : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      0 ≤ ⟪t • u, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
    filter_upwards [hu_nn] with ξ hξ
    rw [inner_smul_left, starRingEnd_apply, star_trivial]; exact mul_nonneg ht_pos.le hξ
  have hae_Ginf_t : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      0 ≤ ⟪t • G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
    filter_upwards [hae_Ginf_nn] with ξ hξ
    rw [inner_smul_left, starRingEnd_apply, star_trivial]; exact mul_nonneg ht_pos.le hξ
  have hJu_lint := ofReal_jumpLaplaceExponent_eq_lintegral hν hsph hae_u_t
  simp_rw [inner_smul_left, starRingEnd_apply, star_trivial] at hJu_lint
  have hJG_lint := ofReal_jumpLaplaceExponent_eq_lintegral hν hsph hae_Ginf_t
  simp_rw [inner_smul_left, starRingEnd_apply, star_trivial] at hJG_lint
  have hsplit_u : ENNReal.ofReal (jumpLaplaceExponent ν (t • u)) =
      (∫⁻ ξ in V_small, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
        (t * ⟪u, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam) + I_u_compl := by
    rw [hJu_lint, ← lintegral_add_compl _ hV_small_meas]
  have hsplit_G : ENNReal.ofReal (jumpLaplaceExponent ν (t • G_inf)) =
      (∫⁻ ξ in V_small, ENNReal.ofReal (radialLaplaceExponent (γ ξ)
        (t * ⟪G_inf, (ξ : EuclideanSpace ℝ (Fin d))⟫)) ∂lam) + I_G_compl := by
    rw [hJG_lint, ← lintegral_add_compl _ hV_small_meas]
  have hI_G_compl_le : I_G_compl ≤ ENNReal.ofReal (jumpLaplaceExponent ν (t • G_inf)) := by
    rw [hJG_lint]; exact setLIntegral_le_lintegral V_smallᶜ _
  have hI_G_compl_ge :
      ENNReal.ofReal (jumpLaplaceExponent ν (t • G_inf) - tail_cap) ≤ I_G_compl := by
    have hsum_le : ENNReal.ofReal (jumpLaplaceExponent ν (t • G_inf)) ≤
        ENNReal.ofReal tail_cap + I_G_compl := by
      rw [hsplit_G]; exact add_le_add_left hV_small_Ginf _
    calc ENNReal.ofReal (jumpLaplaceExponent ν (t • G_inf) - tail_cap)
        = ENNReal.ofReal (jumpLaplaceExponent ν (t • G_inf)) - ENNReal.ofReal tail_cap :=
            ENNReal.ofReal_sub _ htail_nn
      _ ≤ (ENNReal.ofReal tail_cap + I_G_compl) - ENNReal.ofReal tail_cap :=
            tsub_le_tsub_right hsum_le _
      _ = I_G_compl := ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · -- Lower bound: `(1 - ε₀) * J_X(t • G_inf) ≤ J_X(t • u)`
    have hlow_enn :
        ENNReal.ofReal ((1 - ε) ^ 2 * (jumpLaplaceExponent ν (t • G_inf) - tail_cap)) ≤
        ENNReal.ofReal (jumpLaplaceExponent ν (t • u)) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), hsplit_u]
      exact (mul_le_mul_right hI_G_compl_ge _).trans (hcompl_bounds.1.trans le_add_self)
    have hlow_real := (ENNReal.ofReal_le_ofReal_iff jumpLaplaceExponent_nonneg).mp hlow_enn
    have hdiff_ge : (1 - 4 * K * ε / (1 - ε) ^ 3) * jumpLaplaceExponent ν (t • G_inf) ≤
        jumpLaplaceExponent ν (t • G_inf) - tail_cap := by linarith
    calc (1 - ε₀) * jumpLaplaceExponent ν (t • G_inf)
        ≤ ((1 - ε) ^ 2 * (1 - 4 * K * ε / (1 - ε) ^ 3)) * jumpLaplaceExponent ν (t • G_inf) :=
          mul_le_mul_of_nonneg_right hε_lo jumpLaplaceExponent_nonneg
      _ = (1 - ε) ^ 2 * ((1 - 4 * K * ε / (1 - ε) ^ 3) * jumpLaplaceExponent ν (t • G_inf)) := by
          ring
      _ ≤ (1 - ε) ^ 2 * (jumpLaplaceExponent ν (t • G_inf) - tail_cap) :=
          mul_le_mul_of_nonneg_left hdiff_ge (sq_nonneg _)
      _ ≤ jumpLaplaceExponent ν (t • u) := hlow_real
  · -- Upper bound: `J_X(t • u) ≤ (1 + ε₀) * J_X(t • G_inf)`
    have hup_enn :
        ENNReal.ofReal (jumpLaplaceExponent ν (t • u)) ≤
        ENNReal.ofReal (tail_cap + (1 + ε) ^ 2 * jumpLaplaceExponent ν (t • G_inf)) := by
      rw [hsplit_u, ENNReal.ofReal_add htail_nn
        (mul_nonneg (sq_nonneg _) jumpLaplaceExponent_nonneg), ENNReal.ofReal_mul (sq_nonneg _)]
      exact add_le_add hV_small_u (hcompl_bounds.2.trans (mul_le_mul_right hI_G_compl_le _))
    have hup_real := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg htail_nn (mul_nonneg (sq_nonneg _) jumpLaplaceExponent_nonneg))).mp hup_enn
    calc jumpLaplaceExponent ν (t • u)
        ≤ tail_cap + (1 + ε) ^ 2 * jumpLaplaceExponent ν (t • G_inf) := hup_real
      _ ≤ (4 * K * ε / (1 - ε) ^ 3) * jumpLaplaceExponent ν (t • G_inf) +
            (1 + ε) ^ 2 * jumpLaplaceExponent ν (t • G_inf) := by linarith
      _ = ((1 + ε) ^ 2 + 4 * K * ε / (1 - ε) ^ 3) * jumpLaplaceExponent ν (t • G_inf) := by ring
      _ ≤ (1 + ε₀) * jumpLaplaceExponent ν (t • G_inf) :=
          mul_le_mul_of_nonneg_right hε_up jumpLaplaceExponent_nonneg

/-- **Proposition 3.12 (`\label{sferycznosc}`)**: for every `ε₀ ∈ (0, 1)`, there exists `δ > 0`
such that for all `b ≥ 0` and all `x > 0` with `G x ≠ 0` and `‖‖G x‖⁻¹ • G x - G_∞‖ ≤ δ`,
`(1 - ε₀) J_X(b ‖G x‖ G_∞) ≤ J_X(b G x) ≤ (1 + ε₀) J_X(b ‖G x‖ G_∞)`. -/
theorem exists_delta_jumpLaplaceExponent_approx {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν)
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (hrad_supp : ∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ))
    {K : ℝ} (hcomp : HasUniformRadialLaplaceComparability lam γ K)
    (hspan : Submodule.span ℝ ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    {G_inf : EuclideanSpace ℝ (Fin d)} (hG_inf_norm : ‖G_inf‖ = 1)
    (hcluster : G_inf ∈ closure ((fun x : ℝ ↦ ‖G x‖⁻¹ • G x) '' Set.Ioi 0)) :
    ∀ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ b' ≥ 0, ∀ x > 0, G x ≠ 0 →
      ‖‖G x‖⁻¹ • G x - G_inf‖ ≤ δ →
      (1 - ε₀) * jumpLaplaceExponent ν ((b' * ‖G x‖) • G_inf) ≤
        jumpLaplaceExponent ν (b' • G x) ∧
      jumpLaplaceExponent ν (b' • G x) ≤
        (1 + ε₀) * jumpLaplaceExponent ν ((b' * ‖G x‖) • G_inf) := by
  intro ε₀ hε₀
  obtain ⟨δ, hδ_pos, hdir⟩ := exists_delta_directional_jumpLaplaceExponent_approx
    hν hgen hsph hrad_supp hcomp hspan hG_inf_norm hcluster ε₀ hε₀
  refine ⟨δ, hδ_pos, fun b' hb' x hx hGx_ne hdist ↦ ?_⟩
  by_cases hex_zero : ∃ ξ ∈ lam.support, γ ξ (Set.Ioi 0) = 0
  · obtain ⟨ξ₀, hξ₀_supp, hγ₀⟩ := hex_zero
    have hae_supp : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
        ξ ∈ lam.support := ae_iff.mp lam.measure_compl_support
    have hall0 : ∀ ξ ∈ lam.support, γ ξ (Set.Ioi 0) = 0 := by
      intro ξ hξ; by_contra hne
      have hpos := radialLaplaceExponent_pos (hrad_supp ξ hξ) hne zero_lt_one
      rw [radialLaplaceExponent_def] at hpos
      have hle := hcomp.2 1 zero_le_one ξ hξ ξ₀ hξ₀_supp
      rw [radialLaplaceExponent_def, radialLaplaceExponent_def] at hle
      rw [Measure.restrict_eq_zero.mpr hγ₀, integral_zero_measure, mul_zero] at hle
      linarith
    have hν0 : ν = 0 := by
      refine Measure.measure_univ_eq_zero.mp ?_
      rw [hsph.measure_apply MeasurableSet.univ]
      simp only [Set.indicator_univ, Pi.one_apply]
      rw [lintegral_eq_zero_iff (hsph.measurable_lintegral _ measurable_const)]
      filter_upwards [hae_supp] with ξ hξ; simp [hall0 ξ hξ]
    simp [jumpLaplaceExponent_def, hν0]
  push Not at hex_zero
  have hGx_norm : 0 < ‖G x‖ := norm_pos_iff.mpr hGx_ne
  have hae_supp : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      ξ ∈ lam.support := ae_iff.mp lam.measure_compl_support
  have hae_nonneg_or_zero := hsph.ae_nonneg_inner_or_radial_zero (hgen.2.2.2.2.2.1 x hx.le)
  have hu_nn : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      0 ≤ ⟪‖G x‖⁻¹ • G x, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
    filter_upwards [hae_nonneg_or_zero, hae_supp] with
      (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hor hξ_supp
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    exact mul_nonneg (inv_nonneg.mpr hGx_norm.le)
      (hor.resolve_right fun h0 ↦ hex_zero ξ hξ_supp h0)
  have h1 := hdir (t := b' * ‖G x‖) (mul_nonneg hb' hGx_norm.le) (‖G x‖⁻¹ • G x) hu_nn hdist
  have hsmul : (b' * ‖G x‖) • (‖G x‖⁻¹ • G x) = b' • G x := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hGx_norm.ne', mul_one]
  rw [hsmul] at h1; exact h1

end SphericalApproximation

end Papers.arxiv_2407_21425

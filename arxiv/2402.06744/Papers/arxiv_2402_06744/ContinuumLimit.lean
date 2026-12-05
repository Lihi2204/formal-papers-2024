module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06744.PoissonDePoissonization

import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Continuum Limit of the Kuramoto Energy on Circle Random Geometric Graphs

Continuum Taylor kernel limit, covariance decay, Poissonized law of large numbers, and
in-probability continuum energy limit for De Vita, Fernández Bonder, and Groisman, *The energy
landscape of the Kuramoto model in random geometric graphs in a circle* (`arXiv:2402.06744`),
under standard Lean axioms.

## Main declarations

- `integral_derivWithin_sq_eq_integral_deriv_sq`,
  `tendsto_mul_integral_one_sub_cos_nhdsGT_zero`,
  `tendsto_mul_integral_one_sub_cos_nhdsGT_zero_deriv`.

## Source correspondence

- `main_arxiv.tex`, lines 421–432.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06744

open Filter MeasureTheory ProbabilityTheory Set Finset ODE
open scoped ENNReal NNReal Topology ProbabilityTheory

local notation "Circle2Pi" => AddCircle (2 * Real.pi)

/-! #### Continuum kernel Taylor limit -/

/-- On `(0, 2 * π)`, `derivWithin u (Set.Icc 0 (2 * π))` agrees with `deriv u`, so their squared
`intervalIntegral`s over `0..(2 * π)` are equal. -/
theorem integral_derivWithin_sq_eq_integral_deriv_sq (u : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), (derivWithin u (Set.Icc 0 (2 * Real.pi)) x) ^ 2) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2 := by
  have hae : ∀ᵐ x ∂volume, x ≠ 2 * Real.pi := by rw [ae_iff]; simp
  refine intervalIntegral.integral_congr_ae (hae.mono fun x hx hmem ↦ ?_)
  rw [Set.uIoc_of_le Real.two_pi_pos.le] at hmem
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hx))]

private lemma taylor_first_order_bound {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi)) (hb : b ∈ Set.Icc 0 (2 * Real.pi)) :
    |u b - u a - derivWithin u (Set.Icc 0 (2 * Real.pi)) a * (b - a)| ≤
      Real.sqrt (derivSqSup (derivWithin u (Set.Icc 0 (2 * Real.pi)))) * (b - a) ^ 2 := by
  let I := Set.Icc (0 : ℝ) (2 * Real.pi); let u' := derivWithin u I
  have hu1 : ContDiffOn ℝ 1 u I := hu.of_le one_le_two
  have hu' : ContDiffOn ℝ 1 u' I :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc Real.two_pi_pos)).1 hu).2.2
  have hJI : Set.uIcc a b ⊆ I := Set.ordConnected_Icc.uIcc_subset ha hb
  let g : ℝ → ℝ := fun t ↦ u t - u a - u' a * (t - a)
  have hdg : ∀ t ∈ Set.uIcc a b, HasDerivWithinAt g (u' t - u' a) (Set.uIcc a b) t := fun t ht ↦ by
    have hdu := ((hu1.differentiableOn one_ne_zero) t (hJI ht)).hasDerivWithinAt.mono hJI
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ u' a * (s - a)) (u' a) (Set.uIcc a b) t := by
      simpa using (((hasDerivAt_id t).sub_const a).const_mul (u' a)).hasDerivWithinAt
    exact (hdu.sub_const (u a)).sub hlin
  have hbound : ∀ t ∈ Set.uIcc a b, ‖u' t - u' a‖ ≤ Real.sqrt (derivSqSup u') * |b - a| :=
    fun t ht ↦ by
      rw [Real.norm_eq_abs]
      have h2 : |t - a| ≤ |b - a| := by
        rcases le_total a b with hab | hba
        · rw [Set.uIcc_of_le hab] at ht
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hab)]
          linarith [ht.2]
        · rw [Set.uIcc_of_ge hba] at ht
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2),
            abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hba)]
          linarith [ht.1]
      exact (abs_sub_le_sqrt_derivSqSup_mul hu' ha (hJI ht)).trans
        (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdg hbound (convex_uIcc a b)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hab_sq : |b - a| * |b - a| = (b - a) ^ 2 := by rw [← sq, sq_abs]
  simpa [g, Real.norm_eq_abs, mul_assoc, hab_sq] using hmvt

private lemma intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono' hg.aestronglyMeasurable
    (ae_of_all _ hB)

private lemma integral_edgeTerm_interior_approx {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hr_pi : r < Real.pi / 2)
    {a : ℝ} (ha : a ∈ Set.Ioo r (2 * Real.pi - r)) :
    |(∫ y : Circle2Pi, edgeTerm r u (a : Circle2Pi) y ∂AddCircle.haarAddCircle) -
        (r ^ 3 / (6 * Real.pi)) * (derivWithin u (Set.Icc 0 (2 * Real.pi)) a) ^ 2| ≤
      (((derivSqSup u) ^ 2 +
        Real.sqrt (derivSqSup u) *
          Real.sqrt (derivSqSup (derivWithin u (Set.Icc 0 (2 * Real.pi))))) / Real.pi) *
        r ^ 4 := by
  let I := Set.Icc (0 : ℝ) (2 * Real.pi); let u' := derivWithin u I
  have hu1 : ContDiffOn ℝ 1 u I := hu.of_le one_le_two
  let L₁ := Real.sqrt (derivSqSup u); let L₂ := Real.sqrt (derivSqSup u')
  have hL₁_nn : 0 ≤ L₁ := Real.sqrt_nonneg _; have hL₂_nn : 0 ≤ L₂ := Real.sqrt_nonneg _
  have hL₁_sq : L₁ ^ 2 = derivSqSup u := Real.sq_sqrt (derivSqSup_nonneg hu1)
  have ha_Ico : a ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have ha_I : a ∈ I := Set.Ico_subset_Icc_self ha_Ico
  have hu'a_le : |u' a| ≤ L₁ := by
    have hbdd := (isCompact_Icc.image_of_continuousOn
      ((hu1.continuousOn_derivWithin (uniqueDiffOn_Icc Real.two_pi_pos) le_rfl).pow 2)).bddAbove
    rw [← Real.sqrt_sq_eq_abs]; dsimp only [L₁]; rw [derivSqSup_def]
    exact Real.sqrt_le_sqrt (le_csSup hbdd (Set.mem_image_of_mem _ ha_I))
  let φ : ℝ → Circle2Pi := fun θ ↦ (a : Circle2Pi) + (θ : Circle2Pi)
  have hadd_meas : Measurable (fun z : Circle2Pi ↦ (a : Circle2Pi) + z) := by fun_prop
  have hφ_meas : Measurable φ := hadd_meas.comp AddCircle.measurable_mk'
  have hmap_φ : (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi).map φ =
      (AddCircle.haarAddCircle : Measure Circle2Pi) := by
    have h1 := TauCeti.Probability.map_coe_uniformMeasure (T := 2 * Real.pi) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    rw [show φ = (fun z : Circle2Pi ↦ (a : Circle2Pi) + z) ∘ ((↑) : ℝ → Circle2Pi) from rfl,
      ← Measure.map_map hadd_meas AddCircle.measurable_mk', h1,
      (measurePreserving_add_left AddCircle.haarAddCircle (a : Circle2Pi)).map_eq]
  have hm_f := measurable_edgeTerm_comp r hu1.continuousOn (measurable_const (a := (a : Circle2Pi)))
    measurable_id
  have hint_unif : ∫ y, edgeTerm r u (a : Circle2Pi) y ∂AddCircle.haarAddCircle =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, edgeTerm r u (a : Circle2Pi) (φ θ) := by
    rw [← hmap_φ, integral_map hφ_meas.aemeasurable
      (by rw [hmap_φ]; exact hm_f.aestronglyMeasurable),
      TauCeti.Probability.integral_uniformMeasure (by linarith [Real.pi_pos]),
      show Real.pi - -Real.pi = 2 * Real.pi by ring, smul_eq_mul]
  have hφ_eval : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, edgeTerm r u (a : Circle2Pi) (φ θ) =
      @ite ℝ (|θ| < r) (Classical.propDecidable _) (1 - Real.cos (u (a + θ) - u a)) 0 := by
    intro θ hθ
    have hdist_θ : dist (a : Circle2Pi) (φ θ) = |θ| := by
      rw [dist_comm, dist_eq_norm, show φ θ - (a : Circle2Pi) = (θ : Circle2Pi) by
        dsimp only [φ]; abel,
        (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
      rw [abs_of_pos Real.two_pi_pos, abs_le]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [edgeTerm_def]; rw [hdist_θ]; split_ifs with hlt
    · have habs := abs_lt.mp hlt
      have hcoe_add : φ θ = ((a + θ : ℝ) : Circle2Pi) := rfl
      rw [hcoe_add,
        angleRep_coe_of_mem ⟨by linarith [ha.1, habs.1], by linarith [ha.2, habs.2]⟩,
        angleRep_coe_of_mem ha_Ico]
    · rfl
  have h_ii : ∀ c d : ℝ,
      IntervalIntegrable (fun θ ↦ edgeTerm r u (a : Circle2Pi) (φ θ)) volume c d :=
    intervalIntegrable_of_measurable_bounded (hm_f.comp hφ_meas) fun θ ↦ by
      rw [Real.norm_of_nonneg (edgeTerm_nonneg r u _ _)]; exact edgeTerm_le_two r u _ _
  have hleft0 : (∫ θ in (-Real.pi)..(-r), edgeTerm r u (a : Circle2Pi) (φ θ)) = 0 := by
    refine (intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hmem ↦ ?_)).trans
      intervalIntegral.integral_zero
    rw [Set.uIoc_of_le (by linarith)] at hmem
    rw [hφ_eval θ ⟨hmem.1, by linarith [hmem.2]⟩]
    simp [not_lt.mpr (by rw [abs_of_neg (by linarith [hmem.2])]; linarith [hmem.2] : r ≤ |θ|)]
  have hright0 : (∫ θ in r..Real.pi, edgeTerm r u (a : Circle2Pi) (φ θ)) = 0 := by
    have hae_pi : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by rw [ae_iff]; simp
    refine (intervalIntegral.integral_congr_ae (hae_pi.mono fun θ hne hmem ↦ ?_)).trans
      intervalIntegral.integral_zero
    rw [Set.uIoc_of_le (by linarith)] at hmem
    rw [hφ_eval θ ⟨by linarith [hmem.1], lt_of_le_of_ne hmem.2 hne⟩]
    simp [not_lt.mpr (by rw [abs_of_pos (by linarith [hmem.1])]; linarith [hmem.1] : r ≤ |θ|)]
  have hmid_eq : (∫ θ in (-r)..r, edgeTerm r u (a : Circle2Pi) (φ θ)) =
      ∫ θ in (-r)..r, (1 - Real.cos (u (a + θ) - u a)) := by
    have hae_r : ∀ᵐ θ ∂volume, θ ≠ r := by rw [ae_iff]; simp
    refine intervalIntegral.integral_congr_ae (hae_r.mono fun θ hne hmem ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have habs_lt : |θ| < r := abs_lt.mpr ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hφ_eval θ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩]; simp [habs_lt]
  have hsplit_all : (∫ θ in (-Real.pi)..Real.pi, edgeTerm r u (a : Circle2Pi) (φ θ)) =
      ∫ θ in (-r)..r, (1 - Real.cos (u (a + θ) - u a)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (h_ii (-Real.pi) (-r))
      (h_ii (-r) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (h_ii (-r) r) (h_ii r Real.pi),
      hleft0, hright0, zero_add, add_zero, hmid_eq]
  have hquad_int : (∫ θ in (-r)..r, (1 / 2) * (u' a) ^ 2 * θ ^ 2) =
      (1 / 3) * (u' a) ^ 2 * r ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hcos_ii : IntervalIntegrable (fun θ ↦ 1 - Real.cos (u (a + θ) - u a)) volume (-r) r := by
    have hmap_I : Set.MapsTo (fun θ : ℝ ↦ a + θ) (Set.Icc (-r) r) I :=
      fun θ hθ ↦ ⟨by linarith [ha.1, hθ.1], by linarith [ha.2, hθ.2]⟩
    exact (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn
      ((hu1.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmap_I).sub
        continuousOn_const))).intervalIntegrable_of_Icc (by linarith)
  have hquad_ii : IntervalIntegrable (fun θ ↦ (1 / 2) * (u' a) ^ 2 * θ ^ 2) volume (-r) r :=
    ((continuous_const.mul (continuous_pow 2)).continuousOn).intervalIntegrable_of_Icc (by linarith)
  let B : ℝ := ((derivSqSup u) ^ 2 + L₁ * L₂) * r ^ 3
  have hpt_err : ∀ θ ∈ Set.Icc (-r) r,
      |(1 - Real.cos (u (a + θ) - u a)) - (1 / 2) * (u' a) ^ 2 * θ ^ 2| ≤ B := fun θ hθ ↦ by
    have habs_θ : |θ| ≤ r := abs_le.mpr hθ
    have haθ_I : a + θ ∈ I := ⟨by linarith [ha.1, hθ.1], by linarith [ha.2, hθ.2]⟩
    set Δ := u (a + θ) - u a; set Δ₀ := u' a * θ
    have hΔ_le : |Δ| ≤ L₁ * r := by
      have h1 := abs_sub_le_sqrt_derivSqSup_mul hu1 ha_I haθ_I
      rw [show a + θ - a = θ by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left habs_θ hL₁_nn)
    have hΔ₀_le : |Δ₀| ≤ L₁ * r := by
      rw [abs_mul]; exact mul_le_mul hu'a_le habs_θ (abs_nonneg _) hL₁_nn
    have hrem_le : |Δ - Δ₀| ≤ L₂ * r ^ 2 := by
      have h1 := taylor_first_order_bound hu ha_I haθ_I
      rw [show a + θ - a = θ by ring] at h1
      have hθ2 : θ ^ 2 ≤ r ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg _) habs_θ 2
      exact h1.trans (mul_le_mul_of_nonneg_left hθ2 hL₂_nn)
    have hcos_err : |(1 - Real.cos Δ) - Δ ^ 2 / 2| ≤ (derivSqSup u) ^ 2 * r ^ 3 := by
      have habs_c : |(1 - Real.cos Δ) - Δ ^ 2 / 2| ≤ Δ ^ 4 / 8 := abs_le.mpr
        ⟨by linarith [sq_div_two_sub_one_add_cos_le_pow_four Δ, sq_nonneg (Δ ^ 2)],
         by linarith [one_sub_cos_le_sq_div_two Δ, sq_nonneg (Δ ^ 2)]⟩
      have hΔ4 : Δ ^ 4 ≤ (derivSqSup u) ^ 2 * r ^ 4 := by
        calc Δ ^ 4 = (|Δ| ^ 2) ^ 2 := by rw [sq_abs]; ring
          _ ≤ ((L₁ * r) ^ 2) ^ 2 := by gcongr
          _ = (derivSqSup u) ^ 2 * r ^ 4 := by rw [mul_pow, hL₁_sq]; ring
      have hr4 : r ^ 4 ≤ r ^ 3 := by nlinarith [pow_pos hr0 3]
      nlinarith [mul_le_mul_of_nonneg_left hr4 (sq_nonneg (derivSqSup u))]
    have hsq_err : |Δ ^ 2 / 2 - Δ₀ ^ 2 / 2| ≤ L₁ * L₂ * r ^ 3 := by
      have hsum_le : |Δ + Δ₀| ≤ 2 * L₁ * r := by linarith [abs_add_le Δ Δ₀]
      rw [show Δ ^ 2 / 2 - Δ₀ ^ 2 / 2 = (1 / 2) * (Δ - Δ₀) * (Δ + Δ₀) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc 1 / 2 * |Δ - Δ₀| * |Δ + Δ₀|
          ≤ 1 / 2 * (L₂ * r ^ 2) * (2 * L₁ * r) :=
            mul_le_mul (by linarith) hsum_le (abs_nonneg _) (by positivity)
        _ = L₁ * L₂ * r ^ 3 := by ring
    calc |(1 - Real.cos Δ) - (1 / 2) * (u' a) ^ 2 * θ ^ 2|
        = |((1 - Real.cos Δ) - Δ ^ 2 / 2) + (Δ ^ 2 / 2 - Δ₀ ^ 2 / 2)| := by
          congr 1; dsimp only [Δ₀]; ring
      _ ≤ (derivSqSup u) ^ 2 * r ^ 3 + L₁ * L₂ * r ^ 3 :=
          (abs_add_le _ _).trans (add_le_add hcos_err hsq_err)
      _ = B := by dsimp only [B]; ring
  have hint_diff : |(∫ θ in (-r)..r, (1 - Real.cos (u (a + θ) - u a))) -
      (∫ θ in (-r)..r, (1 / 2) * (u' a) ^ 2 * θ ^ 2)| ≤ 2 * r * B := by
    rw [← intervalIntegral.integral_sub hcos_ii hquad_ii]
    have hb : ‖∫ θ in (-r)..r, ((1 - Real.cos (u (a + θ) - u a)) -
        (1 / 2) * (u' a) ^ 2 * θ ^ 2)‖ ≤ B * |r - -r| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hθ; rw [Real.norm_eq_abs]
        exact hpt_err θ ⟨hθ.1.le, hθ.2⟩
    have hlen : |r - -r| = 2 * r := by
      rw [show r - -r = 2 * r by ring, abs_of_pos (by linarith)]
    rw [Real.norm_eq_abs, hlen, mul_comm B (2 * r)] at hb
    exact hb
  rw [hint_unif, hsplit_all, show (2 * Real.pi)⁻¹ *
      (∫ θ in (-r)..r, (1 - Real.cos (u (a + θ) - u a))) - (r ^ 3 / (6 * Real.pi)) * (u' a) ^ 2 =
      (2 * Real.pi)⁻¹ * ((∫ θ in (-r)..r, (1 - Real.cos (u (a + θ) - u a))) -
        (∫ θ in (-r)..r, (1 / 2) * (u' a) ^ 2 * θ ^ 2)) by
      rw [hquad_int]; field_simp [Real.pi_ne_zero]; ring,
    abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * r * B) :=
        mul_le_mul_of_nonneg_left hint_diff (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = (((derivSqSup u) ^ 2 + L₁ * L₂) / Real.pi) * r ^ 4 := by
        dsimp only [B]; field_simp [Real.pi_ne_zero]

/-- **Continuum Taylor limit of the circle Kuramoto interaction kernel**: for `u` of class `C^2` on
`[0, 2 * π]` with `Circle.exp (u (2 * π)) = Circle.exp (u 0)`, as `r → 0⁺`, `(π / r ^ 3)` times the
double Haar integral of `1 - cos (u (angleRep q.2) - u (angleRep q.1))` on `{dist q.1 q.2 < r}`
tends to `(1 / (12 * π)) * ∫ x in 0..(2 * π), (derivWithin u (Set.Icc 0 (2 * π)) x) ^ 2`. -/
theorem tendsto_mul_integral_one_sub_cos_nhdsGT_zero {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    Tendsto (fun r : ℝ ↦ (Real.pi / r ^ 3) *
      ∫ q : Circle2Pi × Circle2Pi,
        (if dist q.1 q.2 < r then
          1 - Real.cos (u (angleRep q.2) - u (angleRep q.1))
        else 0) ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      (𝓝[>] 0)
      (𝓝 ((1 / (12 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), (derivWithin u (Set.Icc 0 (2 * Real.pi)) x) ^ 2)) := by
  let I := Set.Icc (0 : ℝ) (2 * Real.pi); let u' := derivWithin u I
  have hu1 : ContDiffOn ℝ 1 u I := hu.of_le one_le_two
  have hM_nn : 0 ≤ derivSqSup u := derivSqSup_nonneg hu1
  let L₁ := Real.sqrt (derivSqSup u); let L₂ := Real.sqrt (derivSqSup u')
  let C : ℝ := 2 * derivSqSup u / Real.pi + (derivSqSup u) ^ 2 + L₁ * L₂
  let target : ℝ := (1 / (12 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (u' x) ^ 2
  suffices hdist0 : Tendsto (fun r : ℝ ↦
      |(Real.pi / r ^ 3) * (∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
          ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)) -
        target|) (𝓝[>] 0) (𝓝 0) by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (hdist0.congr fun r ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [target, u', I]
    congr 3; refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only; rw [edgeTerm_def]
  have hCr0 : Tendsto (fun r : ℝ ↦ C * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCr0
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (by positivity : (0 : ℝ) < Real.pi / 2))]
    with r ⟨hr0, hr_lt⟩
  have hr1 : r ≤ 1 := (hr_lt.trans_le (min_le_left _ _)).le
  have hr_pi : r < Real.pi / 2 := hr_lt.trans_le (min_le_right _ _)
  have hr_Ioc : r ∈ Set.Ioc 0 Real.pi := ⟨hr0, by linarith [Real.pi_pos]⟩
  let F : ℝ → ℝ := fun a ↦
    ∫ y : Circle2Pi, edgeTerm r u (a : Circle2Pi) y ∂(AddCircle.haarAddCircle : Measure Circle2Pi)
  have hm_prod := measurable_edgeTerm_comp r hu1.continuousOn measurable_fst measurable_snd
  have hint_prod : Integrable (fun q : Circle2Pi × Circle2Pi ↦ edgeTerm r u q.1 q.2)
      ((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) :=
    (integrable_const (2 : ℝ)).mono' hm_prod.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (edgeTerm_nonneg r u q.1 q.2)]; exact edgeTerm_le_two r u q.1 q.2)
  have hm_sl : Measurable (fun x : Circle2Pi ↦
      ∫ y : Circle2Pi, edgeTerm r u x y ∂(AddCircle.haarAddCircle : Measure Circle2Pi)) :=
    hm_prod.stronglyMeasurable.integral_prod_right'.measurable
  have hF_meas : Measurable F := hm_sl.comp AddCircle.measurable_mk'
  have hF_nn : ∀ a : ℝ, 0 ≤ F a := fun _ ↦ integral_nonneg fun y ↦ edgeTerm_nonneg r u _ y
  have hF_le : ∀ a : ℝ, F a ≤ derivSqSup u * r ^ 3 / (2 * Real.pi) :=
    fun a ↦ integral_edgeTerm_right_le hr_Ioc hu1 hper (a : Circle2Pi)
  have hprod_eq : (∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
      ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)) =
      (2 * Real.pi)⁻¹ * ∫ a in (0 : ℝ)..(2 * Real.pi), F a := by
    rw [integral_prod _ hint_prod]
    have hmap0 := TauCeti.Probability.map_coe_uniformMeasure (T := 2 * Real.pi) 0
    rw [zero_add] at hmap0
    have hG0 : (∫ x : Circle2Pi,
        (∫ y : Circle2Pi, edgeTerm r u (x, y).1 (x, y).2
          ∂(AddCircle.haarAddCircle : Measure Circle2Pi))
        ∂(AddCircle.haarAddCircle : Measure Circle2Pi)) =
        ∫ x : Circle2Pi,
          (fun z : Circle2Pi ↦ ∫ y : Circle2Pi, edgeTerm r u z y
            ∂(AddCircle.haarAddCircle : Measure Circle2Pi)) x
          ∂(Measure.map ((↑) : ℝ → Circle2Pi)
            (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) := by rw [hmap0]
    rw [hG0, integral_map AddCircle.measurable_mk'.aemeasurable
      (by rw [hmap0]; exact hm_sl.aestronglyMeasurable),
      TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le, sub_zero, smul_eq_mul]
  have hu'_cont : ContinuousOn (fun a ↦ (u' a) ^ 2) I :=
    (hu1.continuousOn_derivWithin (uniqueDiffOn_Icc Real.two_pi_pos) le_rfl).pow 2
  have hu'_le : ∀ a ∈ I, (u' a) ^ 2 ≤ derivSqSup u := fun a ha ↦ by
    rw [derivSqSup_def]
    exact le_csSup (isCompact_Icc.image_of_continuousOn hu'_cont).bddAbove
      (Set.mem_image_of_mem _ ha)
  let G : ℝ → ℝ := fun a ↦ (1 / (2 * r ^ 3)) * F a - (1 / (12 * Real.pi)) * (u' a) ^ 2
  have hF_ii : ∀ c d : ℝ, IntervalIntegrable F volume c d :=
    intervalIntegrable_of_measurable_bounded hF_meas fun a ↦ by
      rw [Real.norm_of_nonneg (hF_nn a)]; exact hF_le a
  have hu'_ii : ∀ {c d : ℝ}, c ∈ I → d ∈ I → c ≤ d →
      IntervalIntegrable (fun a ↦ (u' a) ^ 2) volume c d := fun hc hd hcd ↦
    (hu'_cont.mono (Set.Icc_subset_Icc hc.1 hd.2)).intervalIntegrable_of_Icc hcd
  have hG_ii : ∀ {c d : ℝ}, c ∈ I → d ∈ I → c ≤ d → IntervalIntegrable G volume c d :=
    fun {c d} hc hd hcd ↦ ((hF_ii c d).const_mul _).sub ((hu'_ii hc hd hcd).const_mul _)
  have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hr_I : r ∈ I := ⟨hr0.le, by linarith⟩
  have h2pir_I : 2 * Real.pi - r ∈ I := ⟨by linarith, by linarith⟩
  have h2pi_I : 2 * Real.pi ∈ I := ⟨Real.two_pi_pos.le, le_rfl⟩
  have hlhs_sub : (Real.pi / r ^ 3) *
      (∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
        ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)) - target =
      (∫ a in (0 : ℝ)..r, G a) + (∫ a in r..(2 * Real.pi - r), G a) +
        (∫ a in (2 * Real.pi - r)..(2 * Real.pi), G a) := by
    rw [hprod_eq, show (Real.pi / r ^ 3) * ((2 * Real.pi)⁻¹ *
        ∫ a in (0 : ℝ)..(2 * Real.pi), F a) =
        ∫ a in (0 : ℝ)..(2 * Real.pi), (1 / (2 * r ^ 3)) * F a by
      rw [intervalIntegral.integral_const_mul]; field_simp [Real.pi_ne_zero, hr0.ne']]
    dsimp only [target]
    rw [← intervalIntegral.integral_const_mul (1 / (12 * Real.pi)),
      ← intervalIntegral.integral_sub ((hF_ii 0 (2 * Real.pi)).const_mul _)
        ((hu'_ii h0_I h2pi_I Real.two_pi_pos.le).const_mul _)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hG_ii h0_I hr_I hr0.le) (hG_ii hr_I h2pi_I (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hG_ii hr_I h2pir_I (by linarith)) (hG_ii h2pir_I h2pi_I (by linarith))
    linarith
  have hcollar_pt : ∀ a ∈ I, |G a| ≤ derivSqSup u / Real.pi := fun a ha ↦ by
    have h2 : (1 / (2 * r ^ 3)) * F a ≤ derivSqSup u / (4 * Real.pi) := by
      calc (1 / (2 * r ^ 3)) * F a
          ≤ (1 / (2 * r ^ 3)) * (derivSqSup u * r ^ 3 / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left (hF_le a) (by positivity)
        _ = derivSqSup u / (4 * Real.pi) := by field_simp [hr0.ne', Real.pi_ne_zero]; ring
    have h4 : (1 / (12 * Real.pi)) * (u' a) ^ 2 ≤ derivSqSup u / (12 * Real.pi) :=
      (mul_le_mul_of_nonneg_left (hu'_le a ha) (by positivity)).trans_eq (by ring)
    have hsum : derivSqSup u / (4 * Real.pi) + derivSqSup u / (12 * Real.pi) =
        (1 / 3) * (derivSqSup u / Real.pi) := by field_simp [Real.pi_ne_zero]; ring
    have hnn_f : 0 ≤ (1 / (2 * r ^ 3)) * F a := mul_nonneg (by positivity) (hF_nn a)
    have hnn_u : 0 ≤ (1 / (12 * Real.pi)) * (u' a) ^ 2 := by positivity
    have hnn_m : 0 ≤ derivSqSup u / Real.pi := by positivity
    dsimp only [G]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have herr_left : |∫ a in (0 : ℝ)..r, G a| ≤ (derivSqSup u / Real.pi) * r := by
    have hb : ‖∫ a in (0 : ℝ)..r, G a‖ ≤ (derivSqSup u / Real.pi) * |r - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun a ha ↦ by
        rw [Set.uIoc_of_le hr0.le] at ha; rw [Real.norm_eq_abs]
        exact hcollar_pt a ⟨ha.1.le, ha.2.trans hr_I.2⟩
    simpa [Real.norm_eq_abs, sub_zero, abs_of_pos hr0] using hb
  have herr_right : |∫ a in (2 * Real.pi - r)..(2 * Real.pi), G a| ≤
      (derivSqSup u / Real.pi) * r := by
    have hb : ‖∫ a in (2 * Real.pi - r)..(2 * Real.pi), G a‖ ≤
        (derivSqSup u / Real.pi) * |2 * Real.pi - (2 * Real.pi - r)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun a ha ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ha; rw [Real.norm_eq_abs]
        exact hcollar_pt a ⟨h2pir_I.1.trans ha.1.le, ha.2⟩
    simpa [Real.norm_eq_abs, show 2 * Real.pi - (2 * Real.pi - r) = r by ring,
      abs_of_pos hr0] using hb
  have herr_mid : |∫ a in r..(2 * Real.pi - r), G a| ≤ ((derivSqSup u) ^ 2 + L₁ * L₂) * r := by
    have hae_end : ∀ᵐ a ∂volume, a ≠ 2 * Real.pi - r := by rw [ae_iff]; simp
    let Bmid : ℝ := (((derivSqSup u) ^ 2 + L₁ * L₂) / (2 * Real.pi)) * r
    have hBmid_nn : 0 ≤ Bmid := by dsimp only [Bmid, L₁, L₂]; positivity
    have hcongr_le : ‖∫ a in r..(2 * Real.pi - r), G a‖ ≤ Bmid * |2 * Real.pi - r - r| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [hae_end] with a hne ha
      rw [Set.uIoc_of_le (by linarith)] at ha
      have happrox := integral_edgeTerm_interior_approx hu hr0 hr1 hr_pi
        ⟨ha.1, lt_of_le_of_ne ha.2 hne⟩
      rw [Real.norm_eq_abs, show G a = (1 / (2 * r ^ 3)) *
          (F a - (r ^ 3 / (6 * Real.pi)) * (u' a) ^ 2) by
        dsimp only [G]; field_simp [hr0.ne', Real.pi_ne_zero]; ring,
        abs_mul, abs_of_pos (by positivity)]
      calc 1 / (2 * r ^ 3) * |F a - r ^ 3 / (6 * Real.pi) * (u' a) ^ 2|
          ≤ 1 / (2 * r ^ 3) * ((((derivSqSup u) ^ 2 + L₁ * L₂) / Real.pi) * r ^ 4) :=
            mul_le_mul_of_nonneg_left happrox (by positivity)
        _ = Bmid := by dsimp only [Bmid]; field_simp [hr0.ne', Real.pi_ne_zero]
    rw [← Real.norm_eq_abs]
    calc ‖∫ a in r..(2 * Real.pi - r), G a‖ ≤ Bmid * |2 * Real.pi - r - r| := hcongr_le
      _ ≤ Bmid * (2 * Real.pi) := mul_le_mul_of_nonneg_left
            (by rw [abs_of_pos (by linarith)]; linarith) hBmid_nn
      _ = ((derivSqSup u) ^ 2 + L₁ * L₂) * r := by dsimp only [Bmid]; field_simp [Real.pi_ne_zero]
  rw [hlhs_sub]
  calc |(∫ a in (0 : ℝ)..r, G a) + (∫ a in r..(2 * Real.pi - r), G a) +
        (∫ a in (2 * Real.pi - r)..(2 * Real.pi), G a)|
      ≤ |∫ a in (0 : ℝ)..r, G a| + |∫ a in r..(2 * Real.pi - r), G a| +
          |∫ a in (2 * Real.pi - r)..(2 * Real.pi), G a| := by
        linarith [abs_add_le ((∫ a in (0 : ℝ)..r, G a) + (∫ a in r..(2 * Real.pi - r), G a))
          (∫ a in (2 * Real.pi - r)..(2 * Real.pi), G a),
          abs_add_le (∫ a in (0 : ℝ)..r, G a) (∫ a in r..(2 * Real.pi - r), G a)]
    _ ≤ (derivSqSup u / Real.pi) * r + ((derivSqSup u) ^ 2 + L₁ * L₂) * r +
          (derivSqSup u / Real.pi) * r := add_le_add (add_le_add herr_left herr_mid) herr_right
    _ = C * r := by dsimp only [C]; ring

/-- `deriv`-form of `tendsto_mul_integral_one_sub_cos_nhdsGT_zero`. -/
theorem tendsto_mul_integral_one_sub_cos_nhdsGT_zero_deriv {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    Tendsto (fun r : ℝ ↦ (Real.pi / r ^ 3) *
      ∫ q : Circle2Pi × Circle2Pi,
        (if dist q.1 q.2 < r then
          1 - Real.cos (u (angleRep q.2) - u (angleRep q.1))
        else 0) ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      (𝓝[>] 0)
      (𝓝 ((1 / (12 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2)) := by
  rw [← integral_derivWithin_sq_eq_integral_deriv_sq]
  exact tendsto_mul_integral_one_sub_cos_nhdsGT_zero hu hper


end Papers.arxiv_2402_06744

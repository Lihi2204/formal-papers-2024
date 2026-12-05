module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Olamide Olanipekun,
"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces",
arXiv:2404.09400 (v1), https://arxiv.org/abs/2404.09400v1.
Original paper copyright (c) 2024 Peter Olamide Olanipekun, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Papers.arxiv_2404_09400.HermiteHadamardEstimates

/-!
# Symmetric Katugampola Estimates, Distance Powers, and Sturm Four-Point Bounds

Formalization of the second half of Section 3 (`lines 481--591`) of Peter Olamide Olanipekun,
*"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces"*
(`arXiv:2404.09400v1`), paired with `Papers/arxiv_2404_09400/HermiteHadamardEstimates.lean`
(`lines 394--476`):

1. **Symmetric Katugampola fractional Hermite--Hadamard estimate (`\label{lab}` / `\eqref{ty1}`)**:
   - `katugampola_hermiteHadamard_symmetric` and
     `katugampola_hermiteHadamard_symmetric_of_continuousOn` for a geodesically $h$-convex function
     $f$ along a constant-speed minimizing geodesic segment $\gamma$, using the symmetric
     endpoints $c = (1 - a^\rho)^{1/\rho}$ and $s = (1 - b^\rho)^{1/\rho}$.
2. **Distance-power application in $\mathrm{CAT}(0)$ spaces (`lines 527--538`)**:
   - `katugampola_dist_rpow_bounds` and `katugampola_dist_rpow_bounds_of_continuousOn` applying
     `katugampola_hermiteHadamard_symmetric` to $x \mapsto d(y, x)^k$ ($k \ge 1$) when
     $t \le h(t)$ on $[0, 1]$, assuming only Katugampola integrability of $h$.
3. **Sturm four-point squared-distance estimates (Corollary 3.9, `lines 547--591`, repaired)**:
   - `sturmDefectIntegral` and `katugampola_sturm_defect_integral_eq` evaluating the nonnegative
     integral $C(\alpha, \rho, a, b) = \int_0^1 2 u_\rho(t)(1 - u_\rho(t)) t^{\alpha\rho - 1}\,dt$.
   - `katugampola_four_point_dist_sq_bounds` and
     `katugampola_four_point_dist_sq_bounds_of_continuousOn` (Corollary 3.9, repaired with
     $(d(y_1, y_2) - d(x_1, x_2))^2$ and prefactor $\alpha \rho h(1/2) C(\alpha, \rho, a, b)$ as
     documented in `Papers/arxiv_2404_09400/Errata.lean`), assuming only Katugampola integrability
     of $h$.
4. **Curved hyperbolic plane non-vacuity witness**:
   - `hyperboloidSpace_katugampola_estimates_witness` jointly instantiating
     `katugampola_hermiteHadamard_Lp`, `katugampola_hermiteHadamard_refined`,
     `katugampola_hermiteHadamard_symmetric`, `katugampola_dist_rpow_bounds`, and
     `katugampola_four_point_dist_sq_bounds` on $\mathbb{H}^2 = \mathrm{HyperboloidSpace}\
     (\mathbb{R}^2)$ with $\rho = 2$, $\alpha = 3/2$, $q = 2$, $a = 1/4$, $b = 3/4$, and
     $h(t) = t^{1/2}$, with strictly positive Sturm four-point improvement.

## Main declarations

* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_symmetric`
* `Papers.arxiv_2404_09400.katugampola_hermiteHadamard_symmetric_of_continuousOn`
* `Papers.arxiv_2404_09400.katugampola_dist_rpow_bounds`
* `Papers.arxiv_2404_09400.katugampola_dist_rpow_bounds_of_continuousOn`
* `Papers.arxiv_2404_09400.sturmDefectIntegral`
* `Papers.arxiv_2404_09400.katugampola_sturm_defect_integral_eq`
* `Papers.arxiv_2404_09400.katugampola_four_point_dist_sq_bounds`
* `Papers.arxiv_2404_09400.katugampola_four_point_dist_sq_bounds_of_continuousOn`
* `Papers.arxiv_2404_09400.hyperboloidSpace_katugampola_estimates_witness`

## Source correspondence

Formalizes `main.tex`, Section 3 (lines 481--591):
* Lines 481--521 (`\label{lab}`, `\eqref{ty1}`, `\eqref{hj1}`, `\eqref{fg}`, `\eqref{ty2}`,
  `\eqref{gh2}`): `katugampola_hermiteHadamard_symmetric`,
  `katugampola_hermiteHadamard_symmetric_of_continuousOn`.
* Lines 527--538: `katugampola_dist_rpow_bounds`,
  `katugampola_dist_rpow_bounds_of_continuousOn`.
* Lines 547--591 (Corollary 3.9, `\eqref{rstu}`): `sturmDefectIntegral`,
  `katugampola_sturm_defect_integral_eq`, `katugampola_four_point_dist_sq_bounds`,
  `katugampola_four_point_dist_sq_bounds_of_continuousOn`.

## Formalization Notes

See `Papers/arxiv_2404_09400/Errata.lean` for formal counterexamples to the un-repaired literal
statement of Corollary 3.9 in `arXiv:2404.09400v1`.
-/

public section

namespace Papers.arxiv_2404_09400

open Filter MeasureTheory MeasureTheory.Katugampola Metric PaperLib.Geometry.Hyperbolic Real Set

/-! ### Helper Identities for Symmetric Endpoints and Geodesic Continuity -/

section Helpers

private lemma intervalIntegral_zero_one_eq_Ioo' (φ : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, φ t = ∫ t in Ioo (0 : ℝ) 1, φ t := by
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma symm_endpoints_props {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
    let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
    0 ≤ s ∧ s < c ∧ c ^ ρ = 1 - a ^ ρ ∧ s ^ ρ = 1 - b ^ ρ ∧ c ^ ρ - s ^ ρ = b ^ ρ - a ^ ρ := by
  dsimp only
  have ha_le1 : a ≤ 1 := hab.le.trans hb
  have hb_nn : 0 ≤ b := ha.trans hab.le
  have ha_pow1 : a ^ ρ ≤ 1 := Real.rpow_le_one ha ha_le1 hρ.le
  have hb_pow1 : b ^ ρ ≤ 1 := Real.rpow_le_one hb_nn hb hρ.le
  have hab_pow : a ^ ρ < b ^ ρ := Real.rpow_lt_rpow ha hab hρ
  have h1b_nn : 0 ≤ 1 - b ^ ρ := sub_nonneg.mpr hb_pow1
  have h1a_nn : 0 ≤ 1 - a ^ ρ := sub_nonneg.mpr ha_pow1
  have hc_pow : ((1 - a ^ ρ) ^ (1 / ρ)) ^ ρ = 1 - a ^ ρ := by
    rw [one_div, Real.rpow_inv_rpow h1a_nn hρ.ne']
  have hs_pow : ((1 - b ^ ρ) ^ (1 / ρ)) ^ ρ = 1 - b ^ ρ := by
    rw [one_div, Real.rpow_inv_rpow h1b_nn hρ.ne']
  refine ⟨Real.rpow_nonneg h1b_nn _,
    Real.rpow_lt_rpow h1b_nn (sub_lt_sub_left hab_pow 1) (one_div_pos.mpr hρ),
    hc_pow, hs_pow, ?_⟩
  rw [hc_pow, hs_pow]
  ring

private lemma unit_rpow_integral_symm_right_eq {α ρ a b : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (g : ℝ → ℝ) :
    let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
    let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
    (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * g (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) =
      (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
        katugampolaIntegralRight ρ α c (fun u ↦ g (u ^ ρ)) s := by
  dsimp only
  obtain ⟨hs_nn, hsc, hc_pow, hs_pow, hcs_sub⟩ := symm_endpoints_props hρ ha hab hb
  have hright := unit_rpow_integral_right_eq_katugampolaRight hα hρ hs_nn hsc g
  have harg : (fun t : ℝ ↦ t ^ (α * ρ - 1) *
      g (t ^ ρ * ((1 - a ^ ρ) ^ (1 / ρ)) ^ ρ + (1 - t ^ ρ) * ((1 - b ^ ρ) ^ (1 / ρ)) ^ ρ)) =
      fun t : ℝ ↦ t ^ (α * ρ - 1) * g (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) := by
    ext t
    rw [hc_pow, hs_pow]
    congr 2
    ring
  rw [harg, hcs_sub] at hright
  exact hright

private lemma isGeodesicSegment_continuousOn {M : Type*} [PseudoMetricSpace M] {γ : ℝ → M}
    {x₀ x₁ : M} (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) :
    ContinuousOn γ (Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  rcases eq_or_ne (dist x₀ x₁) 0 with hd0 | hd_ne
  · refine ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
    rw [hγ.dist_eq s hs t ht, hd0, mul_zero]
    exact hε
  · have hd_pos : 0 < dist x₀ x₁ := lt_of_le_of_ne dist_nonneg hd_ne.symm
    refine ⟨ε / dist x₀ x₁, div_pos hε hd_pos, fun s hs hst ↦ ?_⟩
    rw [hγ.dist_eq s hs t ht]
    rw [Real.dist_eq] at hst
    calc |s - t| * dist x₀ x₁ < (ε / dist x₀ x₁) * dist x₀ x₁ :=
          mul_lt_mul_of_pos_right hst hd_pos
      _ = ε := div_mul_cancel₀ ε hd_ne

private lemma rpow_image_Ioo_unit' {ρ : ℝ} (hρ : 0 < ρ) :
    (fun t : ℝ ↦ t ^ ρ) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext u
  refine ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ ⟨Real.rpow_pos_of_pos ht.1 ρ, Real.rpow_lt_one ht.1.le ht.2 hρ⟩,
    fun hu ↦ ?_⟩
  refine ⟨u ^ ρ⁻¹, ⟨Real.rpow_pos_of_pos hu.1 ρ⁻¹, Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr hρ)⟩,
    Real.rpow_inv_rpow hu.1.le hρ.ne'⟩

private lemma intervalIntegrable_unit_rpow_subst_iff' {α ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ → ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (α * ρ - 1) * φ (t ^ ρ)) volume 0 1 ↔
      IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * φ u) (Ioo (0 : ℝ) 1) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  symm
  rw [← rpow_image_Ioo_unit' hρ,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt)
      (fun _ ht₁ _ _ h12 ↦ Real.rpow_le_rpow ht₁.1.le h12 hρ.le)]
  have hcongr : IntegrableOn
      (fun t : ℝ ↦ (ρ * t ^ (ρ - 1)) • ((t ^ ρ) ^ (α - 1) * φ (t ^ ρ))) (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun t : ℝ ↦ ρ • (t ^ (α * ρ - 1) * φ (t ^ ρ))) (Ioo (0 : ℝ) 1) := by
    refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have ht0 : 0 < t := ht.1
    rw [smul_eq_mul, smul_eq_mul, ← Real.rpow_mul ht0.le, show ρ * (α - 1) = α * ρ - ρ by ring]
    have hp : t ^ (ρ - 1) * t ^ (α * ρ - ρ) = t ^ (α * ρ - 1) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    calc (ρ * t ^ (ρ - 1)) * (t ^ (α * ρ - ρ) * φ (t ^ ρ))
        = ρ * ((t ^ (ρ - 1) * t ^ (α * ρ - ρ)) * φ (t ^ ρ)) := by ring
      _ = ρ * (t ^ (α * ρ - 1) * φ (t ^ ρ)) := by rw [hp]
  rw [hcongr, rpow_image_Ioo_unit' hρ]
  exact integrable_fun_smul_iff hρ.ne' (fun t : ℝ ↦ t ^ (α * ρ - 1) * φ (t ^ ρ))

private lemma intervalIntegrable_unit_rpow_left_iff_katugampola' {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (g : ℝ → ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * g (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) volume 0 1 ↔
      KatugampolaIntegrable ρ α a (fun x ↦ g (x ^ ρ)) b := by
  have hAB : a ^ ρ < b ^ ρ := Real.rpow_lt_rpow ha hab hρ
  have hBA : 0 < b ^ ρ - a ^ ρ := sub_pos.mpr hAB
  have ha_pow : 0 ≤ a ^ ρ := Real.rpow_nonneg ha ρ
  rw [katugampolaIntegrable_iff_riemannLiouvilleIntegrable hρ ha (ha.trans hab.le)]
  have hcongr_rl :
      RiemannLiouvilleIntegrable α (a ^ ρ) (fun u : ℝ ↦ g ((u ^ ρ⁻¹) ^ ρ)) (b ^ ρ) ↔
        RiemannLiouvilleIntegrable α (a ^ ρ) g (b ^ ρ) := by
    rw [riemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff]
    refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    rw [Real.rpow_inv_rpow (ha_pow.trans hu.1.le) hρ.ne']
  rw [hcongr_rl, riemannLiouvilleIntegrable_iff,
    intervalIntegrable_unit_rpow_subst_iff' hρ (fun u ↦ g (u * a ^ ρ + (1 - u) * b ^ ρ))]
  have him : (fun u : ℝ ↦ b ^ ρ - (b ^ ρ - a ^ ρ) * u) '' Ioo (0 : ℝ) 1 = Ioo (a ^ ρ) (b ^ ρ) := by
    ext s
    refine ⟨fun ⟨u, hu, hus⟩ ↦ ?_, fun hs ↦ ?_⟩
    · subst hus; exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    · refine ⟨(b ^ ρ - s) / (b ^ ρ - a ^ ρ),
        ⟨div_pos (sub_pos.mpr hs.2) hBA, (div_lt_one hBA).mpr (by linarith [hs.1])⟩, ?_⟩
      field_simp [hBA.ne']; ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun v : ℝ ↦ b ^ ρ - (b ^ ρ - a ^ ρ) * v) (-(b ^ ρ - a ^ ρ))
        (Ioo (0 : ℝ) 1) u := by
    intro u _
    have hd : HasDerivAt (fun v : ℝ ↦ b ^ ρ - (b ^ ρ - a ^ ρ) * v) (0 - (b ^ ρ - a ^ ρ) * 1) u :=
      (hasDerivAt_const u (b ^ ρ)).sub ((hasDerivAt_id' u).const_mul (b ^ ρ - a ^ ρ))
    simpa using hd.hasDerivWithinAt
  have hanti : AntitoneOn (fun v : ℝ ↦ b ^ ρ - (b ^ ρ - a ^ ρ) * v) (Ioo (0 : ℝ) 1) := by
    intro x _ y _ hxy; dsimp only; linarith [mul_le_mul_of_nonneg_left hxy hBA.le]
  rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioo
    hderiv hanti]
  have hc_ne : (b ^ ρ - a ^ ρ) ^ α / Real.Gamma α ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hBA α).ne' (Real.Gamma_pos_of_pos hα).ne'
  have hcongr_u :
      IntegrableOn (fun u : ℝ ↦ (- -(b ^ ρ - a ^ ρ)) •
        (((b ^ ρ - (b ^ ρ - (b ^ ρ - a ^ ρ) * u)) ^ (α - 1) / Real.Gamma α) •
          g (b ^ ρ - (b ^ ρ - a ^ ρ) * u))) (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun u : ℝ ↦ ((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) •
        (u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ))) (Ioo (0 : ℝ) 1) := by
    refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hsub : b ^ ρ - (b ^ ρ - (b ^ ρ - a ^ ρ) * u) = (b ^ ρ - a ^ ρ) * u := by ring
    have hconv : b ^ ρ - (b ^ ρ - a ^ ρ) * u = u * a ^ ρ + (1 - u) * b ^ ρ := by ring
    have hBA_pow : (b ^ ρ - a ^ ρ) * (b ^ ρ - a ^ ρ) ^ (α - 1) = (b ^ ρ - a ^ ρ) ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one (b ^ ρ - a ^ ρ)]
      rw [← Real.rpow_add hBA, add_sub_cancel]
    rw [neg_neg, hsub, hconv, Real.mul_rpow hBA.le hu.1.le, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    calc (b ^ ρ - a ^ ρ) * ((b ^ ρ - a ^ ρ) ^ (α - 1) * u ^ (α - 1) / Real.Gamma α *
          g (u * a ^ ρ + (1 - u) * b ^ ρ))
        = ((b ^ ρ - a ^ ρ) * (b ^ ρ - a ^ ρ) ^ (α - 1)) / Real.Gamma α *
            (u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ)) := by ring
      _ = ((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) *
            (u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ)) := by rw [hBA_pow]
  change IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ))
      (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun u : ℝ ↦ (- -(b ^ ρ - a ^ ρ)) •
        (((b ^ ρ - (b ^ ρ - (b ^ ρ - a ^ ρ) * u)) ^ (α - 1) / Real.Gamma α) •
          g (b ^ ρ - (b ^ ρ - a ^ ρ) * u))) (Ioo (0 : ℝ) 1)
  rw [hcongr_u]
  exact (integrable_fun_smul_iff hc_ne
    (fun u : ℝ ↦ u ^ (α - 1) * g (u * a ^ ρ + (1 - u) * b ^ ρ))).symm

private lemma intervalIntegrable_unit_rpow_right_iff_katugampolaRight' {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (g : ℝ → ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * g (t ^ ρ * b ^ ρ + (1 - t ^ ρ) * a ^ ρ)) volume 0 1 ↔
      KatugampolaIntegrableRight ρ α b (fun y ↦ g (y ^ ρ)) a := by
  have hAB : a ^ ρ < b ^ ρ := Real.rpow_lt_rpow ha hab hρ
  have hBA : 0 < b ^ ρ - a ^ ρ := sub_pos.mpr hAB
  have ha_pow : 0 ≤ a ^ ρ := Real.rpow_nonneg ha ρ
  rw [katugampolaIntegrableRight_iff_riemannLiouvilleIntegrableRight hρ ha (ha.trans hab.le)]
  have hcongr_rl :
      RiemannLiouvilleIntegrableRight α (b ^ ρ) (fun u : ℝ ↦ g ((u ^ ρ⁻¹) ^ ρ)) (a ^ ρ) ↔
        RiemannLiouvilleIntegrableRight α (b ^ ρ) g (a ^ ρ) := by
    rw [riemannLiouvilleIntegrableRight_iff, riemannLiouvilleIntegrableRight_iff]
    refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    rw [Real.rpow_inv_rpow (ha_pow.trans hu.1.le) hρ.ne']
  rw [hcongr_rl, riemannLiouvilleIntegrableRight_iff,
    intervalIntegrable_unit_rpow_subst_iff' hρ (fun u ↦ g (u * b ^ ρ + (1 - u) * a ^ ρ))]
  have him : (fun u : ℝ ↦ a ^ ρ + (b ^ ρ - a ^ ρ) * u) '' Ioo (0 : ℝ) 1 = Ioo (a ^ ρ) (b ^ ρ) := by
    ext s
    refine ⟨fun ⟨u, hu, hus⟩ ↦ ?_, fun hs ↦ ?_⟩
    · subst hus; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · refine ⟨(s - a ^ ρ) / (b ^ ρ - a ^ ρ),
        ⟨div_pos (sub_pos.mpr hs.1) hBA, (div_lt_one hBA).mpr (by linarith [hs.2])⟩, ?_⟩
      field_simp [hBA.ne']; ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun v : ℝ ↦ a ^ ρ + (b ^ ρ - a ^ ρ) * v) (b ^ ρ - a ^ ρ)
        (Ioo (0 : ℝ) 1) u := by
    intro u _
    have hd : HasDerivAt (fun v : ℝ ↦ a ^ ρ + (b ^ ρ - a ^ ρ) * v) (0 + (b ^ ρ - a ^ ρ) * 1) u :=
      (hasDerivAt_const u (a ^ ρ)).add ((hasDerivAt_id' u).const_mul (b ^ ρ - a ^ ρ))
    simpa using hd.hasDerivWithinAt
  have hmono : MonotoneOn (fun v : ℝ ↦ a ^ ρ + (b ^ ρ - a ^ ρ) * v) (Ioo (0 : ℝ) 1) := by
    intro x _ y _ hxy; dsimp only; linarith [mul_le_mul_of_nonneg_left hxy hBA.le]
  rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    hderiv hmono]
  have hc_ne : (b ^ ρ - a ^ ρ) ^ α / Real.Gamma α ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hBA α).ne' (Real.Gamma_pos_of_pos hα).ne'
  have hcongr_u :
      IntegrableOn (fun u : ℝ ↦ (b ^ ρ - a ^ ρ) •
        (((a ^ ρ + (b ^ ρ - a ^ ρ) * u - a ^ ρ) ^ (α - 1) / Real.Gamma α) •
          g (a ^ ρ + (b ^ ρ - a ^ ρ) * u))) (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun u : ℝ ↦ ((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) •
        (u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ))) (Ioo (0 : ℝ) 1) := by
    refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hsub : a ^ ρ + (b ^ ρ - a ^ ρ) * u - a ^ ρ = (b ^ ρ - a ^ ρ) * u := by ring
    have hconv : a ^ ρ + (b ^ ρ - a ^ ρ) * u = u * b ^ ρ + (1 - u) * a ^ ρ := by ring
    have hBA_pow : (b ^ ρ - a ^ ρ) * (b ^ ρ - a ^ ρ) ^ (α - 1) = (b ^ ρ - a ^ ρ) ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one (b ^ ρ - a ^ ρ)]
      rw [← Real.rpow_add hBA, add_sub_cancel]
    rw [hsub, hconv, Real.mul_rpow hBA.le hu.1.le, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    calc (b ^ ρ - a ^ ρ) * ((b ^ ρ - a ^ ρ) ^ (α - 1) * u ^ (α - 1) / Real.Gamma α *
          g (u * b ^ ρ + (1 - u) * a ^ ρ))
        = ((b ^ ρ - a ^ ρ) * (b ^ ρ - a ^ ρ) ^ (α - 1)) / Real.Gamma α *
            (u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ)) := by ring
      _ = ((b ^ ρ - a ^ ρ) ^ α / Real.Gamma α) *
            (u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ)) := by rw [hBA_pow]
  change IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ))
      (Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun u : ℝ ↦ (b ^ ρ - a ^ ρ) •
        (((a ^ ρ + (b ^ ρ - a ^ ρ) * u - a ^ ρ) ^ (α - 1) / Real.Gamma α) •
          g (a ^ ρ + (b ^ ρ - a ^ ρ) * u))) (Ioo (0 : ℝ) 1)
  rw [hcongr_u]
  exact (integrable_fun_smul_iff hc_ne
    (fun u : ℝ ↦ u ^ (α - 1) * g (u * b ^ ρ + (1 - u) * a ^ ρ))).symm

private lemma intervalIntegrable_symm_right_iff_katugampolaRight {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (g : ℝ → ℝ) :
    let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
    let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * g (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
      volume 0 1 ↔
      KatugampolaIntegrableRight ρ α c (fun u ↦ g (u ^ ρ)) s := by
  dsimp only
  obtain ⟨hs_nn, hsc, hc_pow, hs_pow, _⟩ := symm_endpoints_props hρ ha hab hb
  have hright := intervalIntegrable_unit_rpow_right_iff_katugampolaRight' hα hρ hs_nn hsc g
  have harg : (fun t : ℝ ↦ t ^ (α * ρ - 1) *
      g (t ^ ρ * ((1 - a ^ ρ) ^ (1 / ρ)) ^ ρ + (1 - t ^ ρ) * ((1 - b ^ ρ) ^ (1 / ρ)) ^ ρ)) =
      fun t : ℝ ↦ t ^ (α * ρ - 1) * g (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) := by
    ext t
    rw [hc_pow, hs_pow]
    congr 2
    ring
  rwa [harg] at hright

end Helpers

/-! ### Symmetric Katugampola Fractional Hermite--Hadamard Inequality -/

section SymmetricEstimate

/-- **Symmetric Katugampola fractional Hermite--Hadamard inequality**: for a geodesically
$h$-convex function $f$ along a constant-speed minimizing geodesic segment $\gamma$ in a
geodesically convex set $K$, with $c = (1 - a^\rho)^{1/\rho}$ and $s = (1 - b^\rho)^{1/\rho}$. -/
theorem katugampola_hermiteHadamard_symmetric {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α ρ a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh_half : 0 ≤ h (1 / 2))
    (hint₁ : KatugampolaIntegrable ρ α a (fun x ↦ f (γ (x ^ ρ))) b)
    (hint₂ : KatugampolaIntegrableRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
      (fun u ↦ f (γ (u ^ ρ))) ((1 - b ^ ρ) ^ (1 / ρ)))
    (hh_int₁ : KatugampolaIntegrable ρ α a (fun x ↦ h (x ^ ρ)) b)
    (hh_int₂ : KatugampolaIntegrableRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
      (fun u ↦ h (u ^ ρ)) ((1 - b ^ ρ) ^ (1 / ρ))) :
    (let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
    let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
    f (γ (1 / 2)) ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α c (fun u ↦ f (γ (u ^ ρ))) s) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α c (fun u ↦ f (γ (u ^ ρ))) s) ≤
      ((f (γ 0) + f (γ 1)) / (b ^ ρ - a ^ ρ) ^ α) * ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
          katugampolaIntegralRight ρ α c (fun u ↦ h (u ^ ρ)) s)) := by
  dsimp only
  have hint₁' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) volume 0 1 :=
    (intervalIntegrable_unit_rpow_left_iff_katugampola' hα hρ ha hab (fun r ↦ f (γ r))).mpr hint₁
  have hint₂' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))))
      volume 0 1 :=
    (intervalIntegrable_symm_right_iff_katugampolaRight hα hρ ha hab hb (fun r ↦ f (γ r))).mpr
      hint₂
  have hh_int₁' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) volume 0 1 :=
    (intervalIntegrable_unit_rpow_left_iff_katugampola' hα hρ ha hab h).mpr hh_int₁
  have hh_int₂' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
      volume 0 1 :=
    (intervalIntegrable_symm_right_iff_katugampolaRight hα hρ ha hab hb h).mpr hh_int₂
  have haI : a ^ ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg ha ρ, Real.rpow_le_one ha (hab.le.trans hb) hρ.le⟩
  have hbI : b ^ ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg (ha.trans hab.le) ρ, Real.rpow_le_one (ha.trans hab.le) hb hρ.le⟩
  have hmaps : MapsTo γ (Icc 0 1) K := fun r hr ↦ isGeodesicallyConvex_iff.1 hK hγ hx₀ hx₁ r hr
  have hγ0 : γ 0 ∈ K := hmaps (left_mem_Icc.2 zero_le_one)
  have hγ1 : γ 1 ∈ K := hmaps (right_mem_Icc.2 zero_le_one)
  have hxρ_mem : ∀ t ∈ Ioo (0 : ℝ) 1, t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    have htI : t ^ ρ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg ht.1.le ρ, Real.rpow_le_one ht.1.le ht.2.le hρ.le⟩
    exact ⟨by nlinarith [htI.1, htI.2, haI.1, hbI.1], by nlinarith [htI.1, htI.2, haI.2, hbI.2]⟩
  have hpref : α * ρ * (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) =
      ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α := by
    have hρ_pow : ρ * ρ ^ (α - 1) = ρ ^ α := by
      calc ρ * ρ ^ (α - 1) = ρ ^ (1 : ℝ) * ρ ^ (α - 1) := by rw [Real.rpow_one]
        _ = ρ ^ (1 + (α - 1)) := (Real.rpow_add hρ _ _).symm
        _ = ρ ^ α := by ring_nf
    rw [Real.Gamma_add_one hα.ne', ← hρ_pow]
    ring
  have hf_sum_eq :
      (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
        (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
          f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))))) =
        (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ f (γ (u ^ ρ)))
              ((1 - b ^ ρ) ^ (1 / ρ))) := by
    have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) *
        (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
          f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) =
        t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
          t ^ (α * ρ - 1) * f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) := fun t ↦ by ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hsp t),
      intervalIntegral.integral_add hint₁' hint₂',
      unit_rpow_integral_left_eq_katugampola hα hρ ha hab (fun r ↦ f (γ r)),
      unit_rpow_integral_symm_right_eq hα hρ ha hab hb (fun r ↦ f (γ r)), mul_add]
  have hh_sum_eq :
      (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
        (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
          h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) =
        (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
          (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
            katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
              ((1 - b ^ ρ) ^ (1 / ρ))) := by
    have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) *
        (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
          h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) =
        t ^ (α * ρ - 1) * h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
          t ^ (α * ρ - 1) * h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) := fun t ↦ by ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hsp t),
      intervalIntegral.integral_add hh_int₁' hh_int₂',
      unit_rpow_integral_left_eq_katugampola hα hρ ha hab h,
      unit_rpow_integral_symm_right_eq hα hρ ha hab hb h, mul_add]
  refine ⟨?_, ?_⟩
  · -- First inequality `\eqref{fg}`
    have hpt_low : ∀ t ∈ Ioo (0 : ℝ) 1,
        t ^ (α * ρ - 1) * f (γ (1 / 2)) ≤
          t ^ (α * ρ - 1) * (h (1 / 2) *
            (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
              f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))))) := by
      intro t ht
      set xr := t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ
      have hxr : xr ∈ Icc (0 : ℝ) 1 := hxρ_mem t ht
      have h1xr : 1 - xr ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hxr.2, sub_le_self 1 hxr.1⟩
      have hmid := (Metric.geodesicallyHConvexOn_iff.1 hf) (hmaps hxr) (hmaps h1xr)
        (hγ.comp_lineMap hxr h1xr)
        (fun r hr ↦ hmaps ((convex_Icc (0 : ℝ) 1).lineMap_mem hxr h1xr hr))
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
      have hmid_pt : γ (AffineMap.lineMap xr (1 - xr) (1 / 2 : ℝ)) = γ (1 / 2) := by
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; congr 1; ring
      rw [hmid_pt] at hmid
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht.1 _).le
      linarith
    have hlhs_int : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (α * ρ - 1) * f (γ (1 / 2))) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [mul_pos hα hρ])).mul_const _
    have hsum_int : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (α * ρ - 1) *
          (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
            f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))))) volume 0 1 := by
      have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) *
          (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
            f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) =
          t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
            t ^ (α * ρ - 1) * f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) := fun t ↦ by ring
      exact (hint₁'.add hint₂').congr (fun t _ ↦ (hsp t).symm)
    have hmono : (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * f (γ (1 / 2))) ≤
        h (1 / 2) * ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
          (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
            f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) := by
      rw [intervalIntegral_zero_one_eq_Ioo', intervalIntegral_zero_one_eq_Ioo',
        ← integral_const_mul]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hlhs_int hsum_int
      change Integrable _ (volume.restrict (Ioc 0 1)) at hlhs_int hsum_int
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hlhs_int hsum_int
      refine setIntegral_mono_on hlhs_int (hsum_int.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
      have hp := hpt_low t ht; linarith
    have hlhs_val : (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) * f (γ (1 / 2))) =
        (α * ρ)⁻¹ * f (γ (1 / 2)) := by
      rw [intervalIntegral.integral_mul_const,
        integral_rpow (Or.inl (by linarith [mul_pos hα hρ])),
        Real.one_rpow, sub_add_cancel, Real.zero_rpow (mul_pos hα hρ).ne', sub_zero, one_div]
    rw [hlhs_val, hf_sum_eq] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (mul_pos hα hρ).le
    calc f (γ (1 / 2))
        = (α * ρ) * ((α * ρ)⁻¹ * f (γ (1 / 2))) := by
          rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hα hρ).ne', one_mul]
      _ ≤ (α * ρ) * (h (1 / 2) * ((ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
            (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
              katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ f (γ (u ^ ρ)))
                ((1 - b ^ ρ) ^ (1 / ρ))))) := hmul
      _ = (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
            (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
              katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ f (γ (u ^ ρ)))
                ((1 - b ^ ρ) ^ (1 / ρ))) := by
          rw [← hpref]; ring
  · -- Second inequality `\eqref{gh2}`
    have hγ' : TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) := by
      simpa only [hγ.source, hγ.target] using hγ
    have hpt_up : ∀ t ∈ Ioo (0 : ℝ) 1,
        t ^ (α * ρ - 1) * (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
          f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) ≤
        t ^ (α * ρ - 1) * ((f (γ 0) + f (γ 1)) *
          (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) := by
      intro t ht
      set xr := t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ
      have hxr : xr ∈ Icc (0 : ℝ) 1 := hxρ_mem t ht
      have h1xr : 1 - xr ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hxr.2, sub_le_self 1 hxr.1⟩
      have hle₁ := (Metric.geodesicallyHConvexOn_iff.1 hf) hγ0 hγ1 hγ' hmaps hxr
      have hle₂ := (Metric.geodesicallyHConvexOn_iff.1 hf) hγ0 hγ1 hγ' hmaps h1xr
      rw [sub_sub_cancel] at hle₂
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht.1 _).le
      linarith
    have hf_sum_int : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (α * ρ - 1) *
          (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
            f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))))) volume 0 1 := by
      have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) *
          (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
            f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) =
          t ^ (α * ρ - 1) * f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
            t ^ (α * ρ - 1) * f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) := fun t ↦ by ring
      exact (hint₁'.add hint₂').congr (fun t _ ↦ (hsp t).symm)
    have hh_sum_int : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (α * ρ - 1) *
          (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) volume 0 1 := by
      have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) *
          (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) =
          t ^ (α * ρ - 1) * h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            t ^ (α * ρ - 1) * h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) := fun t ↦ by ring
      exact (hh_int₁'.add hh_int₂').congr (fun t _ ↦ (hsp t).symm)
    have hmono : (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
        (f (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) +
          f (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))))) ≤
        (f (γ 0) + f (γ 1)) * ∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
          (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) := by
      rw [intervalIntegral_zero_one_eq_Ioo', intervalIntegral_zero_one_eq_Ioo',
        ← integral_const_mul]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hf_sum_int hh_sum_int
      change Integrable _ (volume.restrict (Ioc 0 1)) at hf_sum_int hh_sum_int
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hf_sum_int hh_sum_int
      refine setIntegral_mono_on hf_sum_int (hh_sum_int.const_mul _) measurableSet_Ioo
        fun t ht ↦ ?_
      have hp := hpt_up t ht; linarith
    rw [hf_sum_eq, hh_sum_eq] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ h (1 / 2) * α * ρ)
    have hb_ne : (b ^ ρ - a ^ ρ) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_rpow ha hab hρ)) _).ne'
    calc (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ f (γ (u ^ ρ)))
              ((1 - b ^ ρ) ^ (1 / ρ)))
        = (h (1 / 2) * α * ρ) * ((ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
            (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
              katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ f (γ (u ^ ρ)))
                ((1 - b ^ ρ) ^ (1 / ρ)))) := by
          rw [← hpref]; ring
      _ ≤ (h (1 / 2) * α * ρ) * ((f (γ 0) + f (γ 1)) *
            ((ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
              (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
                katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
                  ((1 - b ^ ρ) ^ (1 / ρ))))) := hmul
      _ = ((f (γ 0) + f (γ 1)) / (b ^ ρ - a ^ ρ) ^ α) *
            (α * ρ * (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α)) *
            (b ^ ρ - a ^ ρ) ^ α * h (1 / 2) *
            (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
              katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
                ((1 - b ^ ρ) ^ (1 / ρ))) := by
          field_simp [hb_ne]
      _ = ((f (γ 0) + f (γ 1)) / (b ^ ρ - a ^ ρ) ^ α) * ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
            (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
              katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
                ((1 - b ^ ρ) ^ (1 / ρ))) := by
          rw [hpref]; field_simp [hb_ne]

private lemma katugampolaIntegrable_of_continuousOn_comp {α ρ a b : ℝ} (hα : 0 < α)
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    KatugampolaIntegrable ρ α a (fun x ↦ g (x ^ ρ)) b ∧
      KatugampolaIntegrableRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ g (u ^ ρ))
        ((1 - b ^ ρ) ^ (1 / ρ)) := by
  have hβ : -1 < α * ρ - 1 := by linarith [mul_pos hα hρ]
  have haI : a ^ ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg ha ρ, Real.rpow_le_one ha (hab.le.trans hb) hρ.le⟩
  have hbI : b ^ ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg (ha.trans hab.le) ρ, Real.rpow_le_one (ha.trans hab.le) hb hρ.le⟩
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ ρ) (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hρ.le
  have hcont_xr : ContinuousOn (fun t : ℝ ↦ t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) (Icc 0 1) :=
    (hcont_pow.mul continuousOn_const).add
      ((continuousOn_const.sub hcont_pow).mul continuousOn_const)
  have hmaps_xr : MapsTo (fun t : ℝ ↦ t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have hu : t ^ ρ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg ht.1 ρ, Real.rpow_le_one ht.1 ht.2 hρ.le⟩
    exact ⟨by nlinarith [hu.1, hu.2, haI.1, hbI.1], by nlinarith [hu.1, hu.2, haI.2, hbI.2]⟩
  have hmaps_1xr :
      MapsTo (fun t : ℝ ↦ 1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) (Icc 0 1) (Icc 0 1) :=
    fun t ht ↦ ⟨sub_nonneg.mpr (hmaps_xr ht).2, sub_le_self 1 (hmaps_xr ht).1⟩
  exact ⟨(intervalIntegrable_unit_rpow_left_iff_katugampola' hα hρ ha hab g).mp
      (intervalIntegrable_rpow_mul_of_continuousOn hβ (hg.comp hcont_xr hmaps_xr)),
    (intervalIntegrable_symm_right_iff_katugampolaRight hα hρ ha hab hb g).mp
      (intervalIntegrable_rpow_mul_of_continuousOn hβ
        (hg.comp (continuousOn_const.sub hcont_xr) hmaps_1xr))⟩

/-- Continuous-function specialization of `katugampola_hermiteHadamard_symmetric`. -/
theorem katugampola_hermiteHadamard_symmetric_of_continuousOn {M : Type*} [PseudoMetricSpace M]
    {K : Set M} {f : M → ℝ} {h : ℝ → ℝ} {γ : ℝ → M} {x₀ x₁ : M} {α ρ a b : ℝ}
    (hK : IsGeodesicallyConvex K) (hf : GeodesicallyHConvexOn K h f)
    (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K)
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh_half : 0 ≤ h (1 / 2))
    (hfg_cont : ContinuousOn (fun r : ℝ ↦ f (γ r)) (Icc 0 1))
    (hh_cont : ContinuousOn h (Icc 0 1)) :
    (let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
    let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
    f (γ (1 / 2)) ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α c (fun u ↦ f (γ (u ^ ρ))) s) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α c (fun u ↦ f (γ (u ^ ρ))) s) ≤
      ((f (γ 0) + f (γ 1)) / (b ^ ρ - a ^ ρ) ^ α) * ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
          katugampolaIntegralRight ρ α c (fun u ↦ h (u ^ ρ)) s)) := by
  obtain ⟨hint₁, hint₂⟩ :=
    katugampolaIntegrable_of_continuousOn_comp hα hρ ha hab hb hfg_cont
  obtain ⟨hh_int₁, hh_int₂⟩ :=
    katugampolaIntegrable_of_continuousOn_comp hα hρ ha hab hb hh_cont
  exact katugampola_hermiteHadamard_symmetric hK hf hγ hx₀ hx₁ hα hρ ha hab hb hh_half
    hint₁ hint₂ hh_int₁ hh_int₂

end SymmetricEstimate

/-! ### Distance-Power Application in $\mathrm{CAT}(0)$ Spaces (`lines 527--538`) -/

section DistancePowerBounds

/-- **Distance-power Katugampola bounds** (`lines 527--538` of `main.tex`): in a $\mathrm{CAT}(0)$
space $(M, d)$, for any $y \in M$, $k \ge 1$, geodesic segment $\gamma$ connecting $x_1$ to $x_2$,
and Katugampola-integrable weight $h$ satisfying $t \le h(t)$ on $[0, 1]$, the function
$x \mapsto d(y, x)^k$ satisfies the symmetric Katugampola fractional Hermite--Hadamard double
inequality. -/
theorem katugampola_dist_rpow_bounds {M : Type*} [PseudoMetricSpace M] [TauCeti.IsCATZeroSpace M]
    {γ : ℝ → M} {x₁ x₂ : M} (y : M) (hγ : TauCeti.IsGeodesicSegment γ x₁ x₂)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ h t)
    {k α ρ a b : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hρ : 0 < ρ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh_int₁ : KatugampolaIntegrable ρ α a (fun x ↦ h (x ^ ρ)) b)
    (hh_int₂ : KatugampolaIntegrableRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
      (fun u ↦ h (u ^ ρ)) ((1 - b ^ ρ) ^ (1 / ρ))) :
    (let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
    let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
    dist y (γ (1 / 2)) ^ k ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist y (γ (x ^ ρ)) ^ k) b +
          katugampolaIntegralRight ρ α c (fun u ↦ dist y (γ (u ^ ρ)) ^ k) s) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist y (γ (x ^ ρ)) ^ k) b +
          katugampolaIntegralRight ρ α c (fun u ↦ dist y (γ (u ^ ρ)) ^ k) s) ≤
      ((dist y x₁ ^ k + dist y x₂ ^ k) / (b ^ ρ - a ^ ρ) ^ α) * ρ ^ α * Real.Gamma (α + 1) *
        h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
            katugampolaIntegralRight ρ α c (fun u ↦ h (u ^ ρ)) s)) := by
  have hconv : GeodesicallyConvexOn (univ : Set M) (fun x ↦ dist y x ^ k) := by
    simpa only [dist_comm] using Metric.geodesicallyConvexOn_dist_rpow y hk
  have hhconv : GeodesicallyHConvexOn (univ : Set M) h (fun x ↦ dist y x ^ k) :=
    hconv.nonneg_geodesicallyHConvexOn_of_geodesicallyConvexOn hh
      fun _ _ ↦ Real.rpow_nonneg dist_nonneg k
  have hh_half : 0 ≤ h (1 / 2) :=
    le_trans (by norm_num) (hh (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hfg_cont : ContinuousOn (fun r : ℝ ↦ dist y (γ r) ^ k) (Icc 0 1) :=
    ((continuous_dist.comp_continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ y) (Icc 0 1)).prodMk
        (isGeodesicSegment_continuousOn hγ))).rpow_const
      fun _ _ ↦ Or.inr (zero_le_one.trans hk))
  obtain ⟨hint₁, hint₂⟩ :=
    katugampolaIntegrable_of_continuousOn_comp hα hρ ha hab hb hfg_cont
  have hres := katugampola_hermiteHadamard_symmetric isGeodesicallyConvex_univ
    hhconv hγ (mem_univ x₁) (mem_univ x₂) hα hρ ha hab hb hh_half hint₁ hint₂ hh_int₁ hh_int₂
  rwa [hγ.source, hγ.target] at hres

/-- Continuous-weight specialization of `katugampola_dist_rpow_bounds`. -/
theorem katugampola_dist_rpow_bounds_of_continuousOn {M : Type*} [PseudoMetricSpace M]
    [TauCeti.IsCATZeroSpace M] {γ : ℝ → M} {x₁ x₂ : M} (y : M)
    (hγ : TauCeti.IsGeodesicSegment γ x₁ x₂) {h : ℝ → ℝ}
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ h t) (hh_cont : ContinuousOn h (Icc 0 1))
    {k α ρ a b : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hρ : 0 < ρ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
    let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
    dist y (γ (1 / 2)) ^ k ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist y (γ (x ^ ρ)) ^ k) b +
          katugampolaIntegralRight ρ α c (fun u ↦ dist y (γ (u ^ ρ)) ^ k) s) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist y (γ (x ^ ρ)) ^ k) b +
          katugampolaIntegralRight ρ α c (fun u ↦ dist y (γ (u ^ ρ)) ^ k) s) ≤
      ((dist y x₁ ^ k + dist y x₂ ^ k) / (b ^ ρ - a ^ ρ) ^ α) * ρ ^ α * Real.Gamma (α + 1) *
        h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
            katugampolaIntegralRight ρ α c (fun u ↦ h (u ^ ρ)) s)) := by
  obtain ⟨hh_int₁, hh_int₂⟩ :=
    katugampolaIntegrable_of_continuousOn_comp hα hρ ha hab hb hh_cont
  exact katugampola_dist_rpow_bounds y hγ hh hk hα hρ ha hab hb hh_int₁ hh_int₂

end DistancePowerBounds

/-! ### Sturm Four-Point Defect Integral and Corollary 3.9 (`lines 547--591`, Repaired) -/

section SturmFourPoint

/-- Sturm four-point defect weight
$C(\alpha, \rho, a, b) = \int_0^1 2 u_\rho(t)(1 - u_\rho(t)) t^{\alpha\rho - 1}\,dt$, where
$u_\rho(t) = t^\rho a^\rho + (1 - t^\rho) b^\rho$. -/
noncomputable def sturmDefectIntegral (α ρ a b : ℝ) : ℝ :=
  ((a ^ ρ * α + b ^ ρ) * (2 * (α + 2) - 4 * b ^ ρ) - 2 * a ^ (2 * ρ) * α * (α + 1)) /
    (α * ρ * (α + 1) * (α + 2))

/-- Closed-form definitional formula for `sturmDefectIntegral`. -/
theorem sturmDefectIntegral_def (α ρ a b : ℝ) :
    sturmDefectIntegral α ρ a b =
      ((a ^ ρ * α + b ^ ρ) * (2 * (α + 2) - 4 * b ^ ρ) - 2 * a ^ (2 * ρ) * α * (α + 1)) /
        (α * ρ * (α + 1) * (α + 2)) := (rfl)

/-- Exact closed-form evaluation and nonnegativity of the Sturm four-point defect integral:
for $\alpha > 0$, $\rho > 0$, and $0 \le a \le b \le 1$,
$\int_0^1 2 u_\rho(t)(1 - u_\rho(t)) t^{\alpha\rho - 1}\,dt = \mathrm{sturmDefectIntegral}(\alpha,
\rho, a, b) \ge 0$. -/
theorem katugampola_sturm_defect_integral_eq {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in (0 : ℝ)..1,
      2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
        (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) * t ^ (α * ρ - 1)) =
      sturmDefectIntegral α ρ a b ∧
    0 ≤ sturmDefectIntegral α ρ a b := by
  have hb_nn : 0 ≤ b := ha.trans hab
  have haI : a ^ ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg ha ρ, Real.rpow_le_one ha (hab.trans hb) hρ.le⟩
  have hbI : b ^ ρ ∈ Icc (0 : ℝ) 1 := ⟨Real.rpow_nonneg hb_nn ρ, Real.rpow_le_one hb_nn hb hρ.le⟩
  have hβ0 : -1 < α * ρ - 1 := by linarith [mul_pos hα hρ]
  have hβ1 : -1 < (α + 1) * ρ - 1 := by linarith [mul_pos (by linarith : 0 < α + 1) hρ]
  have hβ2 : -1 < (α + 2) * ρ - 1 := by linarith [mul_pos (by linarith : 0 < α + 2) hρ]
  have hdecomp :
      (∫ t in (0 : ℝ)..1,
        2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
          (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) * t ^ (α * ρ - 1)) =
        2 * b ^ ρ * (1 - b ^ ρ) * (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1)) +
          2 * (b ^ ρ - a ^ ρ) * (2 * b ^ ρ - 1) * (∫ t in (0 : ℝ)..1, t ^ ((α + 1) * ρ - 1)) -
          2 * (b ^ ρ - a ^ ρ) ^ 2 * (∫ t in (0 : ℝ)..1, t ^ ((α + 2) * ρ - 1)) := by
    rw [intervalIntegral_zero_one_eq_Ioo', intervalIntegral_zero_one_eq_Ioo',
      intervalIntegral_zero_one_eq_Ioo', intervalIntegral_zero_one_eq_Ioo',
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    have hi0 : IntegrableOn (fun t : ℝ ↦ 2 * b ^ ρ * (1 - b ^ ρ) * t ^ (α * ρ - 1))
        (Ioo (0 : ℝ) 1) := by
      change Integrable _ (volume.restrict (Ioo 0 1))
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ((intervalIntegral.intervalIntegrable_rpow' hβ0).const_mul _).1
    have hi1 : IntegrableOn
        (fun t : ℝ ↦ 2 * (b ^ ρ - a ^ ρ) * (2 * b ^ ρ - 1) * t ^ ((α + 1) * ρ - 1))
        (Ioo (0 : ℝ) 1) := by
      change Integrable _ (volume.restrict (Ioo 0 1))
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ((intervalIntegral.intervalIntegrable_rpow' hβ1).const_mul _).1
    have hi2 : IntegrableOn (fun t : ℝ ↦ 2 * (b ^ ρ - a ^ ρ) ^ 2 * t ^ ((α + 2) * ρ - 1))
        (Ioo (0 : ℝ) 1) := by
      change Integrable _ (volume.restrict (Ioo 0 1))
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ((intervalIntegral.intervalIntegrable_rpow' hβ2).const_mul _).1
    have hadd01 :
        (∫ t in Ioo (0 : ℝ) 1,
          2 * b ^ ρ * (1 - b ^ ρ) * t ^ (α * ρ - 1) +
            2 * (b ^ ρ - a ^ ρ) * (2 * b ^ ρ - 1) * t ^ ((α + 1) * ρ - 1)) =
        (∫ t in Ioo (0 : ℝ) 1, 2 * b ^ ρ * (1 - b ^ ρ) * t ^ (α * ρ - 1)) +
          ∫ t in Ioo (0 : ℝ) 1,
            2 * (b ^ ρ - a ^ ρ) * (2 * b ^ ρ - 1) * t ^ ((α + 1) * ρ - 1) :=
      integral_add hi0 hi1
    have hsub012 :
        (∫ t in Ioo (0 : ℝ) 1,
          2 * b ^ ρ * (1 - b ^ ρ) * t ^ (α * ρ - 1) +
            2 * (b ^ ρ - a ^ ρ) * (2 * b ^ ρ - 1) * t ^ ((α + 1) * ρ - 1) -
            2 * (b ^ ρ - a ^ ρ) ^ 2 * t ^ ((α + 2) * ρ - 1)) =
        (∫ t in Ioo (0 : ℝ) 1,
          2 * b ^ ρ * (1 - b ^ ρ) * t ^ (α * ρ - 1) +
            2 * (b ^ ρ - a ^ ρ) * (2 * b ^ ρ - 1) * t ^ ((α + 1) * ρ - 1)) -
          ∫ t in Ioo (0 : ℝ) 1, 2 * (b ^ ρ - a ^ ρ) ^ 2 * t ^ ((α + 2) * ρ - 1) :=
      integral_sub (hi0.add hi1) hi2
    rw [← hadd01, ← hsub012]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hp1 : t ^ ((α + 1) * ρ - 1) = t ^ (α * ρ - 1) * t ^ ρ := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hp2 : t ^ ((α + 2) * ρ - 1) = t ^ (α * ρ - 1) * (t ^ ρ) ^ 2 := by
      rw [sq, ← mul_assoc, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    rw [hp1, hp2]
    ring
  have heval :
      (∫ t in (0 : ℝ)..1,
        2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
          (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) * t ^ (α * ρ - 1)) =
        sturmDefectIntegral α ρ a b := by
    rw [hdecomp, integral_rpow (Or.inl hβ0), integral_rpow (Or.inl hβ1),
      integral_rpow (Or.inl hβ2), Real.one_rpow, Real.one_rpow, Real.one_rpow,
      sub_add_cancel, sub_add_cancel, sub_add_cancel,
      Real.zero_rpow (mul_pos hα hρ).ne',
      Real.zero_rpow (mul_pos (by linarith : 0 < α + 1) hρ).ne',
      Real.zero_rpow (mul_pos (by linarith : 0 < α + 2) hρ).ne']
    simp only [sub_zero, sturmDefectIntegral]
    have ha2ρ : a ^ (2 * ρ) = (a ^ ρ) ^ 2 := by
      rw [← Real.rpow_two (a ^ ρ), ← Real.rpow_mul ha, show ρ * 2 = 2 * ρ by ring]
    rw [ha2ρ]
    field_simp [hα.ne', hρ.ne', (by linarith : α + 1 ≠ 0), (by linarith : α + 2 ≠ 0)]
    ring
  refine ⟨heval, ?_⟩
  rw [← heval, intervalIntegral_zero_one_eq_Ioo']
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have htI : t ^ ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg ht.1.le ρ, Real.rpow_le_one ht.1.le ht.2.le hρ.le⟩
  have hu : t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [htI.1, htI.2, haI.1, hbI.1], by nlinarith [htI.1, htI.2, haI.2, hbI.2]⟩
  have hu0 : 0 ≤ t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ := hu.1
  have h1u : 0 ≤ 1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) := sub_nonneg.mpr hu.2
  have htpow : 0 ≤ t ^ (α * ρ - 1) := (Real.rpow_pos_of_pos ht.1 _).le
  positivity

/-- **Katugampola fractional Sturm four-point squared-distance bounds**: for two constant-speed
minimizing geodesic segments $\gamma$ (connecting $x_1$ to $x_2$) and $\tilde{\gamma}$
(connecting $y_1$ to $y_2$) in a $\mathrm{CAT}(0)$ space $(M, d)$, with
$c = (1 - a^\rho)^{1/\rho}$, $s = (1 - b^\rho)^{1/\rho}$, and Katugampola-integrable weight $h$
satisfying $t \le h(t)$ on $[0, 1]$, establishes the three-step inequality chain subtracting
$\alpha \rho h(1/2)\,\mathrm{sturmDefectIntegral}(\alpha, \rho, a, b)\,
(d(y_1, y_2) - d(x_1, x_2))^2$. -/
theorem katugampola_four_point_dist_sq_bounds {M : Type*} [PseudoMetricSpace M]
    [TauCeti.IsCATZeroSpace M] {γ γtilde : ℝ → M} {x₁ x₂ y₁ y₂ : M}
    (hγ : TauCeti.IsGeodesicSegment γ x₁ x₂) (hγtilde : TauCeti.IsGeodesicSegment γtilde y₁ y₂)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ h t)
    {α ρ a b : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh_int₁ : KatugampolaIntegrable ρ α a (fun x ↦ h (x ^ ρ)) b)
    (hh_int₂ : KatugampolaIntegrableRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
      (fun u ↦ h (u ^ ρ)) ((1 - b ^ ρ) ^ (1 / ρ))) :
    (let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
    let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
    let energy : ℝ := ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
      (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
        katugampolaIntegralRight ρ α c (fun u ↦ h (u ^ ρ)) s)
    dist (γtilde (1 / 2)) (γ (1 / 2)) ^ 2 ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
          katugampolaIntegralRight ρ α c (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) s) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
          katugampolaIntegralRight ρ α c (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) s) ≤
      ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) * energy -
        α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 ∧
    ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) * energy -
        α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 ≤
      ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) * energy) := by
  dsimp only
  have hh_half : 0 ≤ h (1 / 2) :=
    le_trans (by norm_num) (hh (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hβ : -1 < α * ρ - 1 := by linarith [mul_pos hα hρ]
  have hd_cont : ContinuousOn (fun r : ℝ ↦ dist (γtilde r) (γ r) ^ 2) (Icc 0 1) :=
    (continuous_dist.comp_continuousOn
      ((isGeodesicSegment_continuousOn hγtilde).prodMk (isGeodesicSegment_continuousOn hγ))).pow 2
  -- Geodesic h-convexity of r ↦ d(γtilde(r), γ(r))^2 on [0, 1] via Sturm's four-point inequality
  have hhconv :
      GeodesicallyHConvexOn (Icc (0 : ℝ) 1) h (fun r : ℝ ↦ dist (γtilde r) (γ r) ^ 2) := by
    rw [Metric.geodesicallyHConvexOn_iff]
    intro r₀ r₁ η hr₀ hr₁ hη _ t ht
    have hsturm := (hγ.comp_lineMap hr₀ hr₁).dist_sq_le_sturm (hγtilde.comp_lineMap hr₀ hr₁) ht
    have hη_eq : η t = AffineMap.lineMap r₀ r₁ t := by
      rw [hη.eq_lineMap ht]
    rw [hη_eq]
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    have hdef : 0 ≤ t * (1 - t) *
        (dist (γtilde r₀) (γtilde r₁) - dist (γ r₀) (γ r₁)) ^ 2 := by
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := ht'.1
      positivity
    have h1 := mul_le_mul_of_nonneg_right (hh (1 - t) ht') (sq_nonneg (dist (γtilde r₀) (γ r₀)))
    have h2 := mul_le_mul_of_nonneg_right (hh t ht) (sq_nonneg (dist (γtilde r₁) (γ r₁)))
    linarith
  have hIcc_conv : IsGeodesicallyConvex (Icc (0 : ℝ) 1) := by
    rw [isGeodesicallyConvex_iff]
    intro η x y hη hx hy t ht
    rw [hη.eq_lineMap ht]
    exact (convex_Icc (0 : ℝ) 1).lineMap_mem hx hy ht
  have hcont_xr : ContinuousOn (fun t : ℝ ↦ t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) (Icc 0 1) :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hρ.le).mul continuousOn_const).add
      ((continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hρ.le)).mul
        continuousOn_const)
  have hmaps_xr : MapsTo (fun t : ℝ ↦ t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have hu : t ^ ρ ∈ Icc (0 : ℝ) 1 := ⟨Real.rpow_nonneg ht.1 ρ, Real.rpow_le_one ht.1 ht.2 hρ.le⟩
    have haI' : a ^ ρ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg ha ρ, Real.rpow_le_one ha (hab.le.trans hb) hρ.le⟩
    have hbI' : b ^ ρ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg (ha.trans hab.le) ρ, Real.rpow_le_one (ha.trans hab.le) hb hρ.le⟩
    exact ⟨by nlinarith [hu.1, hu.2, haI'.1, hbI'.1], by nlinarith [hu.1, hu.2, haI'.2, hbI'.2]⟩
  obtain ⟨hd_kat₁, hd_kat₂⟩ :=
    katugampolaIntegrable_of_continuousOn_comp hα hρ ha hab hb hd_cont
  have hd_int₁ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) *
        dist (γtilde (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))
          (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) ^ 2) volume 0 1 :=
    (intervalIntegrable_unit_rpow_left_iff_katugampola' hα hρ ha hab
      (fun r ↦ dist (γtilde r) (γ r) ^ 2)).mpr hd_kat₁
  have hd_int₂ : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) *
        dist (γtilde (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
          (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) ^ 2) volume 0 1 :=
    (intervalIntegrable_symm_right_iff_katugampolaRight hα hρ ha hab hb
      (fun r ↦ dist (γtilde r) (γ r) ^ 2)).mpr hd_kat₂
  have hline_id : (fun r : ℝ ↦ AffineMap.lineMap (0 : ℝ) 1 r) = id := by
    ext r; simp [AffineMap.lineMap_apply]
  have hd_kat₁' : KatugampolaIntegrable ρ α a
      (fun x ↦ dist (γtilde (AffineMap.lineMap (0 : ℝ) 1 (x ^ ρ)))
        (γ (AffineMap.lineMap (0 : ℝ) 1 (x ^ ρ))) ^ 2) b := by
    simpa only [hline_id, id_eq] using hd_kat₁
  have hd_kat₂' : KatugampolaIntegrableRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
      (fun u ↦ dist (γtilde (AffineMap.lineMap (0 : ℝ) 1 (u ^ ρ)))
        (γ (AffineMap.lineMap (0 : ℝ) 1 (u ^ ρ))) ^ 2) ((1 - b ^ ρ) ^ (1 / ρ)) := by
    simpa only [hline_id, id_eq] using hd_kat₂
  have hfirst := (katugampola_hermiteHadamard_symmetric
    hIcc_conv hhconv (TauCeti.isGeodesicSegment_lineMap (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    hα hρ ha hab hb hh_half hd_kat₁' hd_kat₂' hh_int₁ hh_int₂).1
  simp only [AffineMap.lineMap_apply_ring', sub_zero, mul_one, add_zero] at hfirst
  -- Integrate Sturm's 4-point inequality `\eqref{rstu}`
  obtain ⟨hdef_eq, hdef_nn⟩ := katugampola_sturm_defect_integral_eq hα hρ ha hab.le hb
  have hh_int₁' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) volume 0 1 :=
    (intervalIntegrable_unit_rpow_left_iff_katugampola' hα hρ ha hab h).mpr hh_int₁
  have hh_int₂' : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) * h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
      volume 0 1 :=
    (intervalIntegrable_symm_right_iff_katugampolaRight hα hρ ha hab hb h).mpr hh_int₂
  have hdef_int : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
        (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) * t ^ (α * ρ - 1)) volume 0 1 := by
    have hcont_u : ContinuousOn
        (fun t : ℝ ↦ 2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
          (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) (Icc 0 1) :=
      (continuousOn_const.mul hcont_xr).mul (continuousOn_const.sub hcont_xr)
    have hi := intervalIntegrable_rpow_mul_of_continuousOn hβ hcont_u
    have heq : (fun t : ℝ ↦ 2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
        (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) * t ^ (α * ρ - 1)) =
        fun t : ℝ ↦ t ^ (α * ρ - 1) * (2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
          (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) := by
      ext t; ring
    rwa [heq]
  have hpt_rstu : ∀ t ∈ Ioo (0 : ℝ) 1,
      t ^ (α * ρ - 1) *
        (dist (γtilde (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))
            (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) ^ 2 +
          dist (γtilde (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
            (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) ^ 2) ≤
      t ^ (α * ρ - 1) *
        ((h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) *
          (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2)) -
      (2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
        (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) * t ^ (α * ρ - 1)) *
          (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
    intro t ht
    set ur := t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ
    have hur : ur ∈ Icc (0 : ℝ) 1 := hmaps_xr (Ioo_subset_Icc_self ht)
    have h1ur : 1 - ur ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hur.2, sub_le_self 1 hur.1⟩
    have hs₁ := hγ.dist_sq_le_sturm hγtilde hur
    have hs₂ := hγ.dist_sq_le_sturm hγtilde h1ur
    rw [sub_sub_cancel] at hs₂
    have hle1 := mul_le_mul_of_nonneg_right (hh (1 - ur) h1ur) (sq_nonneg (dist y₁ x₁))
    have hle2 := mul_le_mul_of_nonneg_right (hh ur hur) (sq_nonneg (dist y₂ x₂))
    have hle3 := mul_le_mul_of_nonneg_right (hh ur hur) (sq_nonneg (dist y₁ x₁))
    have hle4 := mul_le_mul_of_nonneg_right (hh (1 - ur) h1ur) (sq_nonneg (dist y₂ x₂))
    have hexp :
        h (1 - ur) * dist y₁ x₁ ^ 2 + h ur * dist y₂ x₂ ^ 2 +
          (h ur * dist y₁ x₁ ^ 2 + h (1 - ur) * dist y₂ x₂ ^ 2) -
          ur * (1 - ur) * (dist y₁ y₂ - dist x₁ x₂) ^ 2 -
          (1 - ur) * ur * (dist y₁ y₂ - dist x₁ x₂) ^ 2 =
        (h ur + h (1 - ur)) * (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) -
          2 * ur * (1 - ur) * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by ring
    have hsum_pt :
        dist (γtilde ur) (γ ur) ^ 2 + dist (γtilde (1 - ur)) (γ (1 - ur)) ^ 2 ≤
          (h ur + h (1 - ur)) * (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) -
            2 * ur * (1 - ur) * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_pt (Real.rpow_pos_of_pos ht.1 (α * ρ - 1)).le
    linarith [show t ^ (α * ρ - 1) * ((h ur + h (1 - ur)) * (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) -
        2 * ur * (1 - ur) * (dist y₁ y₂ - dist x₁ x₂) ^ 2) =
      t ^ (α * ρ - 1) * ((h ur + h (1 - ur)) * (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2)) -
        (2 * ur * (1 - ur) * t ^ (α * ρ - 1)) * (dist y₁ y₂ - dist x₁ x₂) ^ 2 by ring]
  have hlhs_sum_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) *
        (dist (γtilde (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))
            (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) ^ 2 +
          dist (γtilde (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
            (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) ^ 2)) volume 0 1 := by
    have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) *
        (dist (γtilde (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))
            (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) ^ 2 +
          dist (γtilde (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
            (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) ^ 2) =
        t ^ (α * ρ - 1) *
          dist (γtilde (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))
            (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) ^ 2 +
          t ^ (α * ρ - 1) *
            dist (γtilde (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
              (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) ^ 2 := fun t ↦ by ring
    exact (hd_int₁.add hd_int₂).congr (fun t _ ↦ (hsp t).symm)
  have hrhs_h_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (α * ρ - 1) *
        ((h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) *
          (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2))) volume 0 1 := by
    have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) *
        ((h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) *
          (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2)) =
        (t ^ (α * ρ - 1) * h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
          t ^ (α * ρ - 1) * h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) *
          (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) := fun t ↦ by ring
    exact ((hh_int₁'.add hh_int₂').mul_const _).congr (fun t _ ↦ (hsp t).symm)
  have hint_mono :
      (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
        (dist (γtilde (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))
            (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) ^ 2 +
          dist (γtilde (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
            (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) ^ 2)) ≤
      (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) *
        (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
          (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) -
      sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
    have hrhs_eq :
        (∫ t in (0 : ℝ)..1,
          t ^ (α * ρ - 1) *
            ((h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
                h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) *
              (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2)) -
          (2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
            (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) * t ^ (α * ρ - 1)) *
              (dist y₁ y₂ - dist x₁ x₂) ^ 2) =
        (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) *
          (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
            (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
              h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) -
        sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
      have hsub_fn : ∀ t : ℝ,
          t ^ (α * ρ - 1) *
            ((h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
                h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) *
              (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2)) -
          (2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
            (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) * t ^ (α * ρ - 1)) *
              (dist y₁ y₂ - dist x₁ x₂) ^ 2 =
          (t ^ (α * ρ - 1) * (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
            h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) *
            (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) -
          (2 * (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) *
            (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) * t ^ (α * ρ - 1)) *
              (dist y₁ y₂ - dist x₁ x₂) ^ 2 := fun t ↦ by ring
      rw [intervalIntegral.integral_congr (fun t _ ↦ hsub_fn t),
        intervalIntegral.integral_sub
          ((hh_int₁'.add hh_int₂').congr (fun t _ ↦ by ring) |>.mul_const _)
          (hdef_int.mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hdef_eq]
      ring
    rw [← hrhs_eq, intervalIntegral_zero_one_eq_Ioo', intervalIntegral_zero_one_eq_Ioo']
    have hrhs_tot := hrhs_h_int.sub (hdef_int.mul_const ((dist y₁ y₂ - dist x₁ x₂) ^ 2))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hlhs_sum_int hrhs_tot
    change Integrable _ (volume.restrict (Ioc 0 1)) at hlhs_sum_int hrhs_tot
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hlhs_sum_int hrhs_tot
    exact setIntegral_mono_on hlhs_sum_int hrhs_tot measurableSet_Ioo hpt_rstu
  have hd_kat_eq :
      (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
        (dist (γtilde (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))
            (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) ^ 2 +
          dist (γtilde (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
            (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) ^ 2)) =
        (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
          (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
            katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
              (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) ((1 - b ^ ρ) ^ (1 / ρ))) := by
    have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) *
        (dist (γtilde (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))
            (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) ^ 2 +
          dist (γtilde (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
            (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) ^ 2) =
        t ^ (α * ρ - 1) *
          dist (γtilde (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))
            (γ (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) ^ 2 +
          t ^ (α * ρ - 1) *
            dist (γtilde (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))
              (γ (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) ^ 2 := fun t ↦ by ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hsp t),
      intervalIntegral.integral_add hd_int₁ hd_int₂,
      unit_rpow_integral_left_eq_katugampola hα hρ ha hab (fun r ↦ dist (γtilde r) (γ r) ^ 2),
      unit_rpow_integral_symm_right_eq hα hρ ha hab hb (fun r ↦ dist (γtilde r) (γ r) ^ 2),
      mul_add]
  have hh_kat_eq :
      (∫ t in (0 : ℝ)..1, t ^ (α * ρ - 1) *
        (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
          h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)))) =
        (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
          (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
            katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
              ((1 - b ^ ρ) ^ (1 / ρ))) := by
    have hsp : ∀ t : ℝ, t ^ (α * ρ - 1) *
        (h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
          h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ))) =
        t ^ (α * ρ - 1) * h (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ) +
          t ^ (α * ρ - 1) * h (1 - (t ^ ρ * a ^ ρ + (1 - t ^ ρ) * b ^ ρ)) := fun t ↦ by ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hsp t),
      intervalIntegral.integral_add hh_int₁' hh_int₂',
      unit_rpow_integral_left_eq_katugampola hα hρ ha hab h,
      unit_rpow_integral_symm_right_eq hα hρ ha hab hb h, mul_add]
  rw [hd_kat_eq, hh_kat_eq] at hint_mono
  have hpref : α * ρ * (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) =
      ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α := by
    have hρ_pow : ρ * ρ ^ (α - 1) = ρ ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one ρ]
      rw [← Real.rpow_add hρ, add_sub_cancel]
    rw [Real.Gamma_add_one hα.ne', ← hρ_pow]
    ring
  have hmul := mul_le_mul_of_nonneg_left hint_mono (by positivity : 0 ≤ α * ρ * h (1 / 2))
  have hb_ne : (b ^ ρ - a ^ ρ) ^ α ≠ 0 :=
    (Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_rpow ha hab hρ)) _).ne'
  have hsecond :
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
          katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
            (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) ((1 - b ^ ρ) ^ (1 / ρ))) ≤
      ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) *
        (ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
            katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
              ((1 - b ^ ρ) ^ (1 / ρ)))) -
        α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
    calc (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
            katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
              (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) ((1 - b ^ ρ) ^ (1 / ρ)))
        = (α * ρ * h (1 / 2)) *
            ((ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
              (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
                katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
                  (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) ((1 - b ^ ρ) ^ (1 / ρ)))) := by
          rw [← hpref]; ring
      _ ≤ (α * ρ * h (1 / 2)) *
            ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) *
              ((ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α) *
                (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
                  katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
                    ((1 - b ^ ρ) ^ (1 / ρ)))) -
              sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2) := hmul
      _ = ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) *
            ((α * ρ * (ρ ^ (α - 1) * Real.Gamma α / (b ^ ρ - a ^ ρ) ^ α)) *
              (b ^ ρ - a ^ ρ) ^ α * h (1 / 2) *
              (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
                katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
                  ((1 - b ^ ρ) ^ (1 / ρ)))) -
            α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
          field_simp [hb_ne]
      _ = ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) *
            (ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
              (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
                katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
                  ((1 - b ^ ρ) ^ (1 / ρ)))) -
            α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
          rw [hpref]; field_simp [hb_ne]
  have hthird :
      ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) *
        (ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
            katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
              ((1 - b ^ ρ) ^ (1 / ρ)))) -
        α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 ≤
      ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) *
        (ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
            katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
              ((1 - b ^ ρ) ^ (1 / ρ)))) := by
    refine sub_le_self _ ?_
    have hsq : 0 ≤ (dist y₁ y₂ - dist x₁ x₂) ^ 2 := sq_nonneg _
    positivity
  exact ⟨hfirst, hsecond, hthird⟩

/-- Continuous-weight specialization of `katugampola_four_point_dist_sq_bounds`. -/
theorem katugampola_four_point_dist_sq_bounds_of_continuousOn {M : Type*} [PseudoMetricSpace M]
    [TauCeti.IsCATZeroSpace M] {γ γtilde : ℝ → M} {x₁ x₂ y₁ y₂ : M}
    (hγ : TauCeti.IsGeodesicSegment γ x₁ x₂) (hγtilde : TauCeti.IsGeodesicSegment γtilde y₁ y₂)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ h t) (hh_cont : ContinuousOn h (Icc 0 1))
    {α ρ a b : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
    let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
    let energy : ℝ := ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
      (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
        katugampolaIntegralRight ρ α c (fun u ↦ h (u ^ ρ)) s)
    dist (γtilde (1 / 2)) (γ (1 / 2)) ^ 2 ≤
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
          katugampolaIntegralRight ρ α c (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) s) ∧
    (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
          katugampolaIntegralRight ρ α c (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) s) ≤
      ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) * energy -
        α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 ∧
    ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) * energy -
        α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 ≤
      ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) * energy) := by
  obtain ⟨hh_int₁, hh_int₂⟩ :=
    katugampolaIntegrable_of_continuousOn_comp hα hρ ha hab hb hh_cont
  exact katugampola_four_point_dist_sq_bounds hγ hγtilde hh hα hρ ha hab hb hh_int₁ hh_int₂

end SturmFourPoint

/-! ### Joint Curved Hyperbolic Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint non-vacuity and strict Sturm-improvement witness on the curved hyperbolic plane
$\mathbb{H}^2 = \mathrm{HyperboloidSpace}\ (\mathbb{R}^2)$ with nonlinear Katugampola parameter
$\rho = 2$, $\alpha = 3/2$, $q = 2$, $a = 1/4$, $b = 3/4$, $k = 2$, $f(p) = d(p, x_1)^2$, and
non-identity superlinear weight $h(t) = t^{1/2}$: jointly realizes the inequalities of
`katugampola_hermiteHadamard_Lp`, `katugampola_hermiteHadamard_refined`,
`katugampola_hermiteHadamard_symmetric`, `katugampola_dist_rpow_bounds`, and
`katugampola_four_point_dist_sq_bounds` with strictly positive Sturm four-point defect term. -/
theorem hyperboloidSpace_katugampola_estimates_witness :
    ∃ (γ γtilde : ℝ → HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))
      (x₁ x₂ y₁ y₂ : HyperboloidSpace (EuclideanSpace ℝ (Fin 2))),
      (let f : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) → ℝ := fun p ↦ dist x₁ p ^ 2
      let h : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
      let α : ℝ := 3 / 2
      let ρ : ℝ := 2
      let q : ℝ := 2
      let a : ℝ := 1 / 4
      let b : ℝ := 3 / 4
      let c : ℝ := (1 - a ^ ρ) ^ (1 / ρ)
      let s : ℝ := (1 - b ^ ρ) ^ (1 / ρ)
      let energy : ℝ := ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
          katugampolaIntegralRight ρ α c (fun u ↦ h (u ^ ρ)) s)
      TauCeti.IsGeodesicSegment γ x₁ x₂ ∧
      TauCeti.IsGeodesicSegment γtilde y₁ y₂ ∧
      (0 < α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2) ∧
      (f (restrictedSegment γ a b ρ (1 / 2)) ≤
        (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ∧
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ≤
        h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
          (α * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
              (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc 0 1))).toReal +
            ρ ^ α * Real.Gamma (α + 1) * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1)) ∧
      ((ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) ≤
        h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) * Real.Gamma (α + 1) *
          (riemannLiouvilleIntegralRight α 1 h 0 +
            ρ ^ α * katugampolaIntegral ρ α 0 (fun u ↦ h (u ^ ρ)) 1)) ∧
      (f (γ (1 / 2)) ≤
        (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α c (fun u ↦ f (γ (u ^ ρ))) s) ∧
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
            katugampolaIntegralRight ρ α c (fun u ↦ f (γ (u ^ ρ))) s) ≤
        ((f (γ 0) + f (γ 1)) / (b ^ ρ - a ^ ρ) ^ α) * ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
            katugampolaIntegralRight ρ α c (fun u ↦ h (u ^ ρ)) s)) ∧
      (dist x₁ (γ (1 / 2)) ^ (2 : ℝ) ≤
        (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ dist x₁ (γ (x ^ ρ)) ^ (2 : ℝ)) b +
            katugampolaIntegralRight ρ α c (fun u ↦ dist x₁ (γ (u ^ ρ)) ^ (2 : ℝ)) s) ∧
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ dist x₁ (γ (x ^ ρ)) ^ (2 : ℝ)) b +
            katugampolaIntegralRight ρ α c (fun u ↦ dist x₁ (γ (u ^ ρ)) ^ (2 : ℝ)) s) ≤
        ((dist x₁ x₁ ^ (2 : ℝ) + dist x₁ x₂ ^ (2 : ℝ)) / (b ^ ρ - a ^ ρ) ^ α) * ρ ^ α *
          Real.Gamma (α + 1) * h (1 / 2) *
            (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
              katugampolaIntegralRight ρ α c (fun u ↦ h (u ^ ρ)) s)) ∧
      (dist (γtilde (1 / 2)) (γ (1 / 2)) ^ 2 ≤
        (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
            katugampolaIntegralRight ρ α c (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) s) ∧
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
          (katugampolaIntegral ρ α a (fun x ↦ dist (γtilde (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
            katugampolaIntegralRight ρ α c (fun u ↦ dist (γtilde (u ^ ρ)) (γ (u ^ ρ)) ^ 2) s) ≤
        ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) * energy -
          α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 ∧
      ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) * energy -
          α * ρ * h (1 / 2) * sturmDefectIntegral α ρ a b * (dist y₁ y₂ - dist x₁ x₂) ^ 2 ≤
        ((dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α) * energy)) := by
  set x₁ : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) := HyperboloidSpace.origin
  set x₂ : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
    HyperboloidSpace.ofHyperboloid
      (TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![1, 0]))
  set y₁ : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) := x₂
  set y₂ : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
    HyperboloidSpace.ofHyperboloid
      (TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![0, 1]))
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₁ x₂
  obtain ⟨γtilde, hγtilde⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y₁ y₂
  let f : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) → ℝ := fun p ↦ dist x₁ p ^ 2
  let h : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
  have hh_sup : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ h t := fun t ht ↦ by
    dsimp only [h]
    rcases eq_or_lt_of_le ht.1 with h0 | ht0
    · subst h0; simp
    · calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by norm_num)
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hfg_cont : ContinuousOn (fun r : ℝ ↦ f (γ r)) (Icc 0 1) :=
    (continuous_dist.comp_continuousOn
      ((continuousOn_const : ContinuousOn
          (fun _ : ℝ ↦ x₁) (Icc 0 1)).prodMk (isGeodesicSegment_continuousOn hγ))).pow 2
  have hconv : GeodesicallyConvexOn
      (univ : Set (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))) f := by
    have hconv' : GeodesicallyConvexOn
        (univ : Set (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))))
        (fun p ↦ dist p x₁ ^ (2 : ℝ)) :=
      Metric.geodesicallyConvexOn_dist_rpow x₁ (by norm_num)
    simpa only [f, dist_comm, Real.rpow_two] using hconv'
  have hhconv : GeodesicallyHConvexOn
      (univ : Set (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))) h f :=
    hconv.nonneg_geodesicallyHConvexOn_of_geodesicallyConvexOn hh_sup
      fun p _ ↦ sq_nonneg (dist x₁ p)
  have hf_nn : ∀ p ∈ (univ : Set (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))), 0 ≤ f p :=
    fun p _ ↦ sq_nonneg (dist x₁ p)
  have hh_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t := fun t ht ↦ Real.rpow_nonneg ht.1 _
  have hlp := katugampola_hermiteHadamard_Lp_of_continuousOn isGeodesicallyConvex_univ hhconv hγ
    (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < (3 / 2 : ℝ) * 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ 1) hf_nn hh_nn hfg_cont hh_cont
  have href := katugampola_hermiteHadamard_refined_of_continuousOn isGeodesicallyConvex_univ hhconv
    hγ (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ 1) (hh_nn (1 / 2) ⟨by norm_num, by norm_num⟩) hfg_cont hh_cont
  have hsym := katugampola_hermiteHadamard_symmetric_of_continuousOn isGeodesicallyConvex_univ
    hhconv hγ (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    (hh_nn (1 / 2) ⟨by norm_num, by norm_num⟩) hfg_cont hh_cont
  have hdist := katugampola_dist_rpow_bounds_of_continuousOn x₁ hγ hh_sup hh_cont
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hsturm := katugampola_four_point_dist_sq_bounds_of_continuousOn hγ hγtilde hh_sup hh_cont
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ 1)
  set v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hv₁ : ‖v₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v₁, Fin.sum_univ_two]
  have hv₂ : ‖v₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v₂, Fin.sum_univ_two]
  have hv₁₂ : inner ℝ v₁ v₂ = 0 := by
    rw [PiLp.inner_apply]; simp [v₁, v₂, Fin.sum_univ_two]
  have hdx : Real.cosh (dist x₁ x₂) = Real.sqrt 2 := by
    rw [HyperboloidSpace.cosh_dist_origin_left]
    simp only [x₂, HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
      TauCeti.Hyperboloid.coe_parametrization]
    change Real.sqrt (1 + ‖v₁‖ ^ 2) = Real.sqrt 2
    rw [hv₁]; norm_num
  have hdy : Real.cosh (dist y₁ y₂) = 2 := by
    rw [HyperboloidSpace.cosh_dist]
    simp only [y₁, y₂, x₂, HyperboloidSpace.val_toHyperboloid_ofHyperboloid,
      TauCeti.Hyperboloid.coe_parametrization, TauCeti.lorentzForm_apply]
    change -(inner ℝ v₁ v₂ - Real.sqrt (1 + ‖v₁‖ ^ 2) * Real.sqrt (1 + ‖v₂‖ ^ 2)) = 2
    rw [hv₁₂, hv₁, hv₂]; norm_num
  have hdist_ne : dist y₁ y₂ ≠ dist x₁ x₂ := by
    intro heq
    rw [heq, hdx] at hdy
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hdy
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hC : 0 < sturmDefectIntegral (3 / 2) 2 (1 / 4) (3 / 4) := by
    simp only [sturmDefectIntegral]
    norm_num
  have hhalf : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : 0 < (dist y₁ y₂ - dist x₁ x₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdist_ne)
  have hpos_def :
      0 < (3 / 2 : ℝ) * 2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) *
        sturmDefectIntegral (3 / 2) 2 (1 / 4) (3 / 4) * (dist y₁ y₂ - dist x₁ x₂) ^ 2 := by
    positivity
  exact ⟨γ, γtilde, x₁, x₂, y₁, y₂, hγ, hγtilde, hpos_def, hlp, href.2, hsym, hdist, hsturm⟩

end NonVacuityWitness

end Papers.arxiv_2404_09400

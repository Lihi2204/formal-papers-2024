module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Defant, Daniel Galicer, Martín
   Mansilla, Mieczysław Mastyło, Santiago Muro, "Ryll-Wojtaszczyk Formulas for bihomogeneous
   polynomials on the sphere", arXiv:2411.12579 (v2), https://arxiv.org/abs/2411.12579v2, DOI:
   https://doi.org/10.1016/j.jfa.2026.111360. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.UnitaryInvariance
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Analytic Preliminaries for Asymptotics of Complex Spherical Projection Constants

Formalizes under standard Lean axioms the analytic and combinatorial preliminaries used in
Section 6 of `arXiv:2411.12579v2`:

1. **Gamma ratio asymptotics**: the exact limit
   `Γ(x + a) / (Γ(x + b) * x ^ (a - b)) → 1` as `x → +∞` for all `a, b : ℝ`, proved via
   Gautschi's log-convexity inequality, together with its natural-number and half-argument
   (`x = p / 2`) specializations.
2. **Trigonometric Beta integral**: the symmetric half-angle integral `C(u, v)` and its identities
   `C(u, v) = B((u + 1) / 2, (v + 1) / 2) = Γ((u + 1) / 2) Γ((v + 1) / 2) / Γ((u + v + 2) / 2)`
   for all `-1 < u` and `-1 < v` (which extends the `u, v > 0` statement to cover the `n = 2`
   boundary value `u = -1 / 2` arising in equidistant asymptotics for bihomogeneous polynomials).
3. **Jacobi expansion and real Beta integrals**: Szegő's expansion of `P_d^{(α, β)}(t)` in powers
   of `(t - 1) / 2` with Gamma coefficients, and the real Beta integral
   `∫ t in 0..1, (1 - t) ^ k * t ^ r = k! Γ(r + 1) / Γ(k + r + 2)` together with the comparison
   bound `∫ t in 0..1, (1 - t) ^ k * t ^ r ≤ ∫ t in 0..1, (1 + t) ^ k * t ^ r`.
4. **Dimension formulas and asymptotics**: binomial-coefficient formulas, equidistant and product
   dimension asymptotics, and the `(1, 1)`-degree dimensions for the biharmonic and bihomogeneous
   spherical polynomial subspaces `ℋ_{p, q}(S^{2n-1})` and `𝔓_{p, q}(S^{2n-1})`.

## Main declarations

* `Papers.arxiv_2411_12579.tendsto_gamma_add_div_gamma_add_mul_rpow`,
  `Papers.arxiv_2411_12579.tendsto_gamma_nat_add_div_gamma_nat_add_mul_rpow`,
  `Papers.arxiv_2411_12579.tendsto_gamma_half_ratio`
* `Papers.arxiv_2411_12579.trigBetaIntegral`,
  `Papers.arxiv_2411_12579.trigBetaIntegral_def`,
  `Papers.arxiv_2411_12579.trigBetaIntegral_eq_beta`,
  `Papers.arxiv_2411_12579.trigBetaIntegral_eq_gamma`
* `Papers.arxiv_2411_12579.jacobiPoly_eq_sum_gamma`,
  `Papers.arxiv_2411_12579.intervalIntegrable_one_sub_pow_mul_rpow`,
  `Papers.arxiv_2411_12579.integral_one_sub_pow_mul_rpow_eq_gamma`,
  `Papers.arxiv_2411_12579.integral_one_sub_pow_mul_rpow`,
  `Papers.arxiv_2411_12579.integral_one_sub_pow_mul_rpow_le_one_add`
* `Papers.arxiv_2411_12579.finrank_biharmonicSphere_eq_choose`,
  `Papers.arxiv_2411_12579.finrank_bihomogeneousSphere_eq_choose`,
  `Papers.arxiv_2411_12579.tendsto_finrank_biharmonicSphere_equidistant`,
  `Papers.arxiv_2411_12579.tendsto_finrank_bihomogeneousSphere_zero_right`,
  `Papers.arxiv_2411_12579.tendsto_finrank_bihomogeneousSphere_prod`,
  `Papers.arxiv_2411_12579.tendsto_sqrt_finrank_bihomogeneousSphere_equidistant`,
  `Papers.arxiv_2411_12579.finrank_biharmonicSphere_one_one`,
  `Papers.arxiv_2411_12579.finrank_bihomogeneousSphere_one_one`

## Source correspondence

All references are to `JFA_revised__1_.tex` (`arXiv:2411.12579v2`):
* Equation (16): `tendsto_gamma_add_div_gamma_add_mul_rpow`,
  `tendsto_gamma_nat_add_div_gamma_nat_add_mul_rpow`, `tendsto_gamma_half_ratio`
* Remark 6.2, Equation (17): `trigBetaIntegral`, `trigBetaIntegral_def`,
  `trigBetaIntegral_eq_beta`, `trigBetaIntegral_eq_gamma`
* Propositions 6.4 and 6.5 (Equations (19)–(24)):
  `jacobiPoly_eq_sum_gamma`, `intervalIntegrable_one_sub_pow_mul_rpow`,
  `integral_one_sub_pow_mul_rpow_eq_gamma`, `integral_one_sub_pow_mul_rpow`,
  `integral_one_sub_pow_mul_rpow_le_one_add`, `tendsto_gamma_half_ratio`
* Section 6 dimension identities and asymptotics (Propositions 6.1, 6.3, 6.5, and 6.8):
  `finrank_biharmonicSphere_eq_choose`, `finrank_bihomogeneousSphere_eq_choose`,
  `tendsto_finrank_biharmonicSphere_equidistant`, `tendsto_finrank_bihomogeneousSphere_zero_right`,
  `tendsto_finrank_bihomogeneousSphere_prod`,
  `tendsto_sqrt_finrank_bihomogeneousSphere_equidistant`,
  `finrank_biharmonicSphere_one_one`, `finrank_bihomogeneousSphere_one_one`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2411_12579

/-! ### Section 1: Gamma ratio asymptotics -/

section GammaAsymptotics

private lemma gamma_add_div_gamma_le_rpow {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.Gamma (x + s) / Real.Gamma x ≤ x ^ s := by
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (by linarith : 0 < x + 1)) (by linarith : 0 ≤ 1 - s) hs0 (by ring)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [show (1 - s) * x + s * (x + 1) = x + s by ring, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne'] at hconv
  have hlog : Real.log (Real.Gamma (x + s) / Real.Gamma x) ≤ Real.log (x ^ s) := by
    rw [Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos hx).ne',
      Real.log_rpow hx]
    linarith
  exact (Real.log_le_log_iff (div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos hx)) (Real.rpow_pos_of_pos hx s)).mp hlog

private lemma rpow_le_gamma_add_div_gamma {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    x * (x + 1) ^ (s - 1) ≤ Real.Gamma (x + s) / Real.Gamma x := by
  have hup := gamma_add_div_gamma_le_rpow (x := x + s) (s := 1 - s)
    (by linarith) (by linarith) (by linarith)
  rw [show x + s + (1 - s) = x + 1 by ring, Real.Gamma_add_one hx.ne'] at hup
  have h1 : x * Real.Gamma x / Real.Gamma (x + s) ≤ (x + 1) ^ (1 - s) :=
    hup.trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
  have hinv : x * Real.Gamma x ≤ (x + 1) ^ (1 - s) * Real.Gamma (x + s) :=
    (div_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))).mp h1
  rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg (by linarith), ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.Gamma_pos_of_pos hx)]
  linarith

private lemma tendsto_add_const_div_self (c : ℝ) :
    Tendsto (fun x : ℝ ↦ (x + c) / x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ ↦ (1 : ℝ) + c * x⁻¹) atTop (𝓝 (1 + c * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']

private lemma tendsto_gamma_add_div_gamma_mul_rpow_of_unit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + s) / (Real.Gamma x * x ^ s)) atTop (𝓝 1) := by
  have hbase : Tendsto (fun x : ℝ ↦ x / (x + 1)) atTop (𝓝 1) := by
    have hinv := (tendsto_add_const_div_self 1).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne', (by linarith : x + 1 ≠ 0)]
  have hlow : Tendsto (fun x : ℝ ↦ (x / (x + 1)) ^ (1 - s)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const (1 : ℝ) (1 - s) (Or.inl one_ne_zero)).tendsto.comp hbase
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx1 : 0 < x + 1 := by linarith
    have hxs : 0 < x ^ s := Real.rpow_pos_of_pos hx s
    have hle := rpow_le_gamma_add_div_gamma hx hs0 hs1
    rw [← div_div]
    refine le_trans ?_ ((div_le_div_iff_of_pos_right hxs).mpr hle)
    rw [Real.div_rpow hx.le hx1.le, show s - 1 = -(1 - s) by ring, Real.rpow_neg hx1.le,
      div_eq_mul_inv, div_eq_mul_inv, Real.rpow_sub hx, Real.rpow_one]
    ring_nf
    exact le_rfl
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxs : 0 < x ^ s := Real.rpow_pos_of_pos hx s
    rw [← div_div, div_le_one hxs]
    exact gamma_add_div_gamma_le_rpow hx hs0 hs1

private lemma tendsto_gamma_add_nat_add_unit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + (k : ℝ) + s) /
      (Real.Gamma x * x ^ ((k : ℝ) + s))) atTop (𝓝 1) := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, add_zero, zero_add] using
      tendsto_gamma_add_div_gamma_mul_rpow_of_unit hs0 hs1
  | succ k ih =>
    have hmul : Tendsto (fun x : ℝ ↦ ((x + ((k : ℝ) + s)) / x) *
        (Real.Gamma (x + (k : ℝ) + s) / (Real.Gamma x * x ^ ((k : ℝ) + s))))
        atTop (𝓝 (1 * 1)) :=
      (tendsto_add_const_div_self ((k : ℝ) + s)).mul ih
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpos : 0 < x + (k : ℝ) + s := by positivity
    rw [Nat.cast_succ, show x + ((k : ℝ) + 1) + s = (x + (k : ℝ) + s) + 1 by ring,
      Real.Gamma_add_one hpos.ne', show (k : ℝ) + 1 + s = ((k : ℝ) + s) + 1 by ring,
      Real.rpow_add_one hx.ne' ((k : ℝ) + s)]
    field_simp [hx.ne', (Real.Gamma_pos_of_pos hx).ne', (Real.rpow_pos_of_pos hx _).ne']
    ring

private lemma tendsto_gamma_add_div_gamma_mul_rpow_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + r) / (Real.Gamma x * x ^ r)) atTop (𝓝 1) := by
  set k : ℕ := ⌊r⌋₊
  set s : ℝ := r - (k : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hr)
  have hs1 : s ≤ 1 := by
    have hlt : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
    linarith
  have hks : (k : ℝ) + s = r := by dsimp [s]; ring
  simpa only [add_assoc, hks] using tendsto_gamma_add_nat_add_unit hs0 hs1 k

private lemma tendsto_gamma_add_div_gamma_add_mul_rpow_of_le {a b : ℝ} (hba : b ≤ a) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + a) / (Real.Gamma (x + b) * x ^ (a - b)))
      atTop (𝓝 1) := by
  have hr : 0 ≤ a - b := sub_nonneg.mpr hba
  have hshift : Tendsto (fun x : ℝ ↦ x + b) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun x : ℝ ↦ Real.Gamma ((x + b) + (a - b)) /
      (Real.Gamma (x + b) * (x + b) ^ (a - b))) atTop (𝓝 1) :=
    (tendsto_gamma_add_div_gamma_mul_rpow_of_nonneg hr).comp hshift
  have h2 : Tendsto (fun x : ℝ ↦ ((x + b) / x) ^ (a - b)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const (1 : ℝ) (a - b) (Or.inl one_ne_zero)).tendsto.comp
        (tendsto_add_const_div_self b)
  have hprod := h1.mul h2
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-b))] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxb : 0 < x + b := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
  rw [show x + b + (a - b) = x + a by ring, Real.div_rpow hxb.le hx0.le]
  field_simp [(Real.Gamma_pos_of_pos hxb).ne', (Real.rpow_pos_of_pos hxb _).ne',
    (Real.rpow_pos_of_pos hx0 _).ne']

/-- Exact asymptotic ratio of shifted real Gamma functions: for all `a, b : ℝ`,
`Γ(x + a) / (Γ(x + b) * x ^ (a - b)) → 1` as `x → +∞`. -/
theorem tendsto_gamma_add_div_gamma_add_mul_rpow (a b : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + a) / (Real.Gamma (x + b) * x ^ (a - b)))
      atTop (𝓝 1) := by
  rcases le_total b a with hba | hab
  · exact tendsto_gamma_add_div_gamma_add_mul_rpow_of_le hba
  · have hinv := (tendsto_gamma_add_div_gamma_add_mul_rpow_of_le hab).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (max (-a) (-b)))] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxa : 0 < x + a := by
      linarith [lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx]
    have hxb : 0 < x + b := by
      linarith [lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx]
    rw [show a - b = -(b - a) by ring, Real.rpow_neg hx0.le]
    field_simp [(Real.Gamma_pos_of_pos hxa).ne', (Real.Gamma_pos_of_pos hxb).ne',
      (Real.rpow_pos_of_pos hx0 _).ne']

/-- Natural-number specialization of `tendsto_gamma_add_div_gamma_add_mul_rpow`:
for all `a, b : ℝ`, `Γ(p + a) / (Γ(p + b) * p ^ (a - b)) → 1` as `p → ∞`. -/
theorem tendsto_gamma_nat_add_div_gamma_nat_add_mul_rpow (a b : ℝ) :
    Tendsto (fun p : ℕ ↦ Real.Gamma ((p : ℝ) + a) /
      (Real.Gamma ((p : ℝ) + b) * (p : ℝ) ^ (a - b))) atTop (𝓝 1) :=
  (tendsto_gamma_add_div_gamma_add_mul_rpow a b).comp tendsto_natCast_atTop_atTop

/-- Half-argument specialization of the Gamma ratio limit: for all `a, b : ℝ`,
`Γ(p / 2 + a) / (Γ(p / 2 + b) * p ^ (a - b)) → 2 ^ (b - a)` as `p → ∞`. -/
theorem tendsto_gamma_half_ratio (a b : ℝ) :
    Tendsto (fun p : ℕ ↦ Real.Gamma ((p : ℝ) / 2 + a) /
      (Real.Gamma ((p : ℝ) / 2 + b) * (p : ℝ) ^ (a - b))) atTop (𝓝 ((2 : ℝ) ^ (b - a))) := by
  have hhalf : Tendsto (fun p : ℕ ↦ (p : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hlim := ((tendsto_gamma_add_div_gamma_add_mul_rpow a b).comp hhalf).mul_const
    ((2 : ℝ) ^ (b - a))
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < 2 := by norm_num
  simp only [Function.comp_apply]
  rw [Real.div_rpow hp0.le h2.le, show b - a = -(a - b) by ring, Real.rpow_neg h2.le]
  field_simp [(Real.rpow_pos_of_pos hp0 _).ne', (Real.rpow_pos_of_pos h2 _).ne']

end GammaAsymptotics

/-! ### Section 2: Trigonometric Beta integral -/

section TrigBetaIntegral

/-- Symmetric half-angle trigonometric integral
`C(u, v) = ∫ θ in 0..(π / 2), sin(θ / 2)^u cos(θ / 2)^v
  + ∫ θ in 0..(π / 2), cos(θ / 2)^u sin(θ / 2)^v`. -/
noncomputable def trigBetaIntegral (u v : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (θ / 2) ^ u * Real.cos (θ / 2) ^ v) +
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (θ / 2) ^ u * Real.sin (θ / 2) ^ v

/-- Definitional formula for `trigBetaIntegral`. -/
theorem trigBetaIntegral_def (u v : ℝ) :
    trigBetaIntegral u v =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (θ / 2) ^ u * Real.cos (θ / 2) ^ v) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (θ / 2) ^ u * Real.sin (θ / 2) ^ v := by
  rfl

private lemma image_sin_sq_Ioo :
    (fun t : ℝ ↦ Real.sin t ^ 2) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hsin0 : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
    have hsin1 : Real.sin t < 1 := by
      have h := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], ht1.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ ht1
      rwa [Real.sin_pi_div_two] at h
    exact ⟨sq_pos_of_pos hsin0, by nlinarith⟩
  · rintro ⟨hx0, hx1⟩
    have hsq0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hsq1 : Real.sqrt x < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hx0.le hx1
    refine ⟨Real.arcsin (Real.sqrt x), ⟨Real.arcsin_pos.mpr hsq0,
      Real.arcsin_lt_pi_div_two.mpr hsq1⟩, ?_⟩
    dsimp only
    rw [Real.sin_arcsin (by linarith) hsq1.le, Real.sq_sqrt hx0.le]

private lemma injOn_sin_sq_Ioo :
    InjOn (fun t : ℝ ↦ Real.sin t ^ 2) (Ioo (0 : ℝ) (Real.pi / 2)) := by
  intro t₁ ht₁ t₂ ht₂ h
  have hs1 : 0 < Real.sin t₁ :=
    Real.sin_pos_of_pos_of_lt_pi ht₁.1 (by linarith [ht₁.2, Real.pi_pos])
  have hs2 : 0 < Real.sin t₂ :=
    Real.sin_pos_of_pos_of_lt_pi ht₂.1 (by linarith [ht₂.2, Real.pi_pos])
  have hsin : Real.sin t₁ = Real.sin t₂ := by nlinarith
  exact Real.injOn_sin ⟨by linarith [ht₁.1, Real.pi_pos], ht₁.2.le⟩
    ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2.le⟩ hsin

private lemma hasDerivWithinAt_sin_sq {t : ℝ} :
    HasDerivWithinAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin t * Real.cos t)
      (Ioo (0 : ℝ) (Real.pi / 2)) t := by
  refine (((Real.hasDerivAt_sin t).pow 2).hasDerivWithinAt).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

private lemma abs_deriv_sin_sq_smul (u v : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    |2 * Real.sin t * Real.cos t| •
        ((Real.sin t ^ 2) ^ ((u + 1) / 2 - 1) * (1 - Real.sin t ^ 2) ^ ((v + 1) / 2 - 1)) =
      2 * (Real.sin t ^ u * Real.cos t ^ v) := by
  have hs : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hc : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have h1s : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  rw [smul_eq_mul, abs_of_pos (by positivity), h1s,
    ← Real.rpow_two (Real.sin t), ← Real.rpow_two (Real.cos t),
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hc.le,
    show (2 : ℝ) * ((u + 1) / 2 - 1) = u - 1 by ring,
    show (2 : ℝ) * ((v + 1) / 2 - 1) = v - 1 by ring]
  have hsu : Real.sin t * Real.sin t ^ (u - 1) = Real.sin t ^ u := by
    rw [Real.rpow_sub_one hs.ne' u, mul_div_cancel₀ _ hs.ne']
  have hcv : Real.cos t * Real.cos t ^ (v - 1) = Real.cos t ^ v := by
    rw [Real.rpow_sub_one hc.ne' v, mul_div_cancel₀ _ hc.ne']
  calc 2 * Real.sin t * Real.cos t * (Real.sin t ^ (u - 1) * Real.cos t ^ (v - 1))
      = 2 * ((Real.sin t * Real.sin t ^ (u - 1)) * (Real.cos t * Real.cos t ^ (v - 1))) := by ring
    _ = 2 * (Real.sin t ^ u * Real.cos t ^ v) := by rw [hsu, hcv]

private lemma intervalIntegrable_sin_rpow_mul_cos_rpow {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ u * Real.cos t ^ v) volume 0 (Real.pi / 2) := by
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun _ _ ↦ hasDerivWithinAt_sin_sq) injOn_sin_sq_Ioo
    (fun x : ℝ ↦ x ^ ((u + 1) / 2 - 1) * (1 - x) ^ ((v + 1) / 2 - 1))).1 (by
      rw [image_sin_sq_Ioo]
      exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨by linarith, by linarith⟩)
  have hint' : IntegrableOn (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (2 * (Real.sin t ^ u * Real.cos t ^ v)))
      (Ioo (0 : ℝ) (Real.pi / 2)) :=
    (hint.congr_fun (fun _ ht ↦ abs_deriv_sin_sq_smul u v ht) measurableSet_Ioo).const_mul 2⁻¹
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).2
    (hint'.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo)

private lemma two_mul_integral_sin_rpow_mul_cos_rpow {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    2 * (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ u * Real.cos t ^ v) =
      ProbabilityTheory.beta ((u + 1) / 2) ((v + 1) / 2) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ _ ↦ hasDerivWithinAt_sin_sq) injOn_sin_sq_Ioo
    (fun x : ℝ ↦ x ^ ((u + 1) / 2 - 1) * (1 - x) ^ ((v + 1) / 2 - 1))
  rw [image_sin_sq_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun _ ht ↦ abs_deriv_sin_sq_smul u v ht),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)] at hsub
  exact hsub.symm

/-- Beta-function evaluation of the trigonometric integral `C(u, v)` for all `u > -1` and
`v > -1`: `C(u, v) = B((u + 1) / 2, (v + 1) / 2)`. -/
theorem trigBetaIntegral_eq_beta {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    trigBetaIntegral u v = ProbabilityTheory.beta ((u + 1) / 2) ((v + 1) / 2) := by
  rw [trigBetaIntegral_def]
  have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (θ / 2) ^ u * Real.cos (θ / 2) ^ v) =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 4), Real.sin t ^ u * Real.cos t ^ v := by
    have h := intervalIntegral.integral_comp_div
      (f := fun t : ℝ ↦ Real.sin t ^ u * Real.cos t ^ v)
      (a := (0 : ℝ)) (b := Real.pi / 2) (two_ne_zero (α := ℝ))
    simpa only [smul_eq_mul, zero_div, show Real.pi / 2 / 2 = Real.pi / 4 by ring] using h
  have h2 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (θ / 2) ^ u * Real.sin (θ / 2) ^ v) =
      2 * ∫ t in (Real.pi / 4)..(Real.pi / 2), Real.sin t ^ u * Real.cos t ^ v := by
    have ha := intervalIntegral.integral_comp_div
      (f := fun t : ℝ ↦ Real.cos t ^ u * Real.sin t ^ v)
      (a := (0 : ℝ)) (b := Real.pi / 2) (two_ne_zero (α := ℝ))
    have hb : (∫ t in (0 : ℝ)..(Real.pi / 4), Real.cos t ^ u * Real.sin t ^ v) =
        ∫ s in (Real.pi / 4)..(Real.pi / 2), Real.sin s ^ u * Real.cos s ^ v := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ ↦ Real.sin s ^ u * Real.cos s ^ v) (Real.pi / 2)
        (a := (0 : ℝ)) (b := Real.pi / 4)
      simpa only [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, sub_zero,
        show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] using hc
    simpa only [smul_eq_mul, zero_div, show Real.pi / 2 / 2 = Real.pi / 4 by ring, hb] using ha
  have hint := intervalIntegrable_sin_rpow_mul_cos_rpow hu hv
  have hpi4 : Real.pi / 4 ∈ uIcc (0 : ℝ) (Real.pi / 2) := by
    rw [uIcc_of_le (by positivity)]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ u * Real.cos t ^ v)
      volume 0 (Real.pi / 4) :=
    hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hpi4)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ u * Real.cos t ^ v)
      volume (Real.pi / 4) (Real.pi / 2) :=
    hint.mono_set (uIcc_subset_uIcc hpi4 right_mem_uIcc)
  rw [h1, h2, ← mul_add, intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    two_mul_integral_sin_rpow_mul_cos_rpow hu hv]

/-- Gamma-function evaluation of the trigonometric integral `C(u, v)` for all `u > -1` and
`v > -1`: `C(u, v) = Γ((u + 1) / 2) * Γ((v + 1) / 2) / Γ((u + v + 2) / 2)`. -/
theorem trigBetaIntegral_eq_gamma {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    trigBetaIntegral u v =
      Real.Gamma ((u + 1) / 2) * Real.Gamma ((v + 1) / 2) / Real.Gamma ((u + v + 2) / 2) := by
  rw [trigBetaIntegral_eq_beta hu hv]
  change Real.Gamma ((u + 1) / 2) * Real.Gamma ((v + 1) / 2) /
      Real.Gamma ((u + 1) / 2 + (v + 1) / 2) = _
  rw [show (u + 1) / 2 + (v + 1) / 2 = (u + v + 2) / 2 by ring]

end TrigBetaIntegral

/-! ### Section 3: Jacobi expansion and real Beta integrals on `[0, 1]` -/

section JacobiAndBeta

private lemma ring_choose_eq_gamma_div {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Ring.choose (s + (k : ℝ) - 1) k =
      Real.Gamma (s + (k : ℝ)) / ((k.factorial : ℝ) * Real.Gamma s) := by
  have h1 : ((k.factorial : ℝ)) * Ring.multichoose s k = (ascPochhammer ℕ k).smeval s := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer s k
  rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] at h1
  have h2 := Real.Gamma_add_nat_div_Gamma_eq (n := k) s (fun m hm ↦ by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith)
  rw [← h1] at h2
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hΓ : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  rw [eq_div_iff (mul_ne_zero hk hΓ)]
  field_simp [hk, hΓ] at h2
  linarith

/-- Explicit Gamma-coefficient expansion of the real Jacobi polynomial `P_d^{(α, β)}(t)` in powers
of `(t - 1) / 2`, valid whenever `-1 < α` and `0 < α + β + d + 1`. -/
theorem jacobiPoly_eq_sum_gamma {α β : ℝ} {d : ℕ} (hα : -1 < α)
    (hαβ : 0 < α + β + (d : ℝ) + 1) (t : ℝ) :
    (Polynomial.jacobiPoly ℝ α β d).eval t =
      (Real.Gamma (α + (d : ℝ) + 1) / ((d.factorial : ℝ) * Real.Gamma (α + β + (d : ℝ) + 1))) *
        ∑ m ∈ Finset.range (d + 1),
          ((d.choose m : ℕ) : ℝ) *
            (Real.Gamma (α + β + (d : ℝ) + (m : ℝ) + 1) / Real.Gamma (α + (m : ℝ) + 1)) *
            ((t - 1) / 2) ^ m := by
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [show (2 : ℝ)⁻¹ * (t - 1) = (t - 1) / 2 by ring]
  have hαm : 0 < α + (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h1 : Ring.choose (α + (d : ℝ)) (d - m) =
      Real.Gamma (α + (d : ℝ) + 1) / (((d - m).factorial : ℝ) * Real.Gamma (α + (m : ℝ) + 1)) := by
    have hch := ring_choose_eq_gamma_div hαm (d - m)
    rw [show α + (m : ℝ) + 1 + ((d - m : ℕ) : ℝ) - 1 = α + (d : ℝ) by
        rw [Nat.cast_sub hmd]; ring,
      show α + (m : ℝ) + 1 + ((d - m : ℕ) : ℝ) = α + (d : ℝ) + 1 by
        rw [Nat.cast_sub hmd]; ring] at hch
    exact hch
  have h2 : Ring.choose ((d : ℝ) + α + β + (m : ℝ)) m =
      Real.Gamma (α + β + (d : ℝ) + (m : ℝ) + 1) /
        ((m.factorial : ℝ) * Real.Gamma (α + β + (d : ℝ) + 1)) := by
    have hch := ring_choose_eq_gamma_div hαβ m
    rw [show α + β + (d : ℝ) + 1 + (m : ℝ) - 1 = (d : ℝ) + α + β + (m : ℝ) by ring,
      show α + β + (d : ℝ) + 1 + (m : ℝ) = α + β + (d : ℝ) + (m : ℝ) + 1 by ring] at hch
    exact hch
  have hchoose : ((d.choose m : ℕ) : ℝ) * (m.factorial : ℝ) * ((d - m).factorial : ℝ) =
      (d.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmd
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hdm_ne : ((d - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d - m).factorial_ne_zero
  have hd_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hΓ1 : Real.Gamma (α + (m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hαm).ne'
  have hΓ2 : Real.Gamma (α + β + (d : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hαβ).ne'
  rw [h1, h2]
  have hcoeff :
      (Real.Gamma (α + (d : ℝ) + 1) / (((d - m).factorial : ℝ) * Real.Gamma (α + (m : ℝ) + 1))) *
        (Real.Gamma (α + β + (d : ℝ) + (m : ℝ) + 1) /
          ((m.factorial : ℝ) * Real.Gamma (α + β + (d : ℝ) + 1))) =
      (Real.Gamma (α + (d : ℝ) + 1) / ((d.factorial : ℝ) * Real.Gamma (α + β + (d : ℝ) + 1))) *
        (((d.choose m : ℕ) : ℝ) *
          (Real.Gamma (α + β + (d : ℝ) + (m : ℝ) + 1) / Real.Gamma (α + (m : ℝ) + 1))) := by
    field_simp [hm_ne, hdm_ne, hd_ne, hΓ1, hΓ2]
    linear_combination
      -(Real.Gamma (α + (d : ℝ) + 1) * Real.Gamma (α + β + (d : ℝ) + (m : ℝ) + 1)) * hchoose
  calc _ = _ * ((t - 1) / 2) ^ m := rfl
    _ = ((Real.Gamma (α + (d : ℝ) + 1) / ((d.factorial : ℝ) * Real.Gamma (α + β + (d : ℝ) + 1))) *
          (((d.choose m : ℕ) : ℝ) *
            (Real.Gamma (α + β + (d : ℝ) + (m : ℝ) + 1) / Real.Gamma (α + (m : ℝ) + 1)))) *
          ((t - 1) / 2) ^ m := by rw [hcoeff]
    _ = _ := by ring

/-- Interval integrability of `(1 - t) ^ k * t ^ r` on `[0, 1]` for any `k : ℕ` and `-1 < r`. -/
theorem intervalIntegrable_one_sub_pow_mul_rpow (k : ℕ) {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ k * t ^ r) volume 0 1 := by
  have h := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
    (a := r + 1) (b := (k : ℝ) + 1) (by linarith) (by positivity)
    (u := 0) (v := 1) (by simp) (by simp)
  refine h.congr fun t _ ↦ ?_
  simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

/-- Real Beta integral in Gamma form: for `k : ℕ` and `-1 < r`,
`∫ t in 0..1, (1 - t) ^ k * t ^ r = Γ(k + 1) * Γ(r + 1) / Γ(k + r + 2)`. -/
theorem integral_one_sub_pow_mul_rpow_eq_gamma (k : ℕ) {r : ℝ} (hr : -1 < r) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ r =
      Real.Gamma ((k : ℝ) + 1) * Real.Gamma (r + 1) / Real.Gamma ((k : ℝ) + r + 2) := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := r + 1) (b := (k : ℝ) + 1)
    (by linarith) (by positivity)
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ r) =
      ∫ t in (0 : ℝ)..1, t ^ (r + 1 - 1) * (1 - t) ^ ((k : ℝ) + 1 - 1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [hcongr, h]
  change Real.Gamma (r + 1) * Real.Gamma ((k : ℝ) + 1) /
      Real.Gamma (r + 1 + ((k : ℝ) + 1)) = _
  rw [mul_comm (Real.Gamma (r + 1)), show r + 1 + ((k : ℝ) + 1) = (k : ℝ) + r + 2 by ring]

/-- Real Beta integral in factorial-Gamma form: for `k : ℕ` and `-1 < r`,
`∫ t in 0..1, (1 - t) ^ k * t ^ r = k! * Γ(r + 1) / Γ(k + r + 2)`. -/
theorem integral_one_sub_pow_mul_rpow (k : ℕ) {r : ℝ} (hr : -1 < r) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ r =
      (k.factorial : ℝ) * Real.Gamma (r + 1) / Real.Gamma ((k : ℝ) + r + 2) := by
  rw [integral_one_sub_pow_mul_rpow_eq_gamma k hr, Real.Gamma_nat_eq_factorial]

/-- Comparison bound on `[0, 1]`: for `k : ℕ` and `-1 < r`,
`∫ t in 0..1, (1 - t) ^ k * t ^ r ≤ ∫ t in 0..1, (1 + t) ^ k * t ^ r`. -/
theorem integral_one_sub_pow_mul_rpow_le_one_add (k : ℕ) {r : ℝ} (hr : -1 < r) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ r ≤ ∫ t in (0 : ℝ)..1, (1 + t) ^ k * t ^ r := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ k * t ^ r) volume 0 1 :=
    intervalIntegrable_one_sub_pow_mul_rpow k hr
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 + t) ^ k * t ^ r) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' hr).continuousOn_mul (by fun_prop)
  refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [ht.2]) (by linarith [ht.1]) k)
    (Real.rpow_nonneg ht.1 r)

end JacobiAndBeta

/-! ### Section 4: Dimension formulas and asymptotics -/

section DimensionAsymptotics

private lemma choose_add_eq_gamma_div (k m : ℕ) :
    ((k + m).choose m : ℝ) =
      Real.Gamma ((m : ℝ) + (k : ℝ) + 1) /
        (Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1)) := by
  rw [Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show (m : ℝ) + (k : ℝ) + 1 = ((k + m : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]
  have h := Nat.add_choose_mul_factorial_mul_factorial k m
  have hc : ((k + m).choose m : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ) =
      ((k + m).factorial : ℝ) := by
    exact_mod_cast h
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero hm hk)]
  linarith

private lemma finrank_biharmonicSphere_mul_sub_one {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) * (n - 1) =
      (n - 2 + p).choose p * (n - 2 + q).choose q * (n - 1 + p + q) := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hmul := MvPolynomial.finrank_biharmonicSubmodule_mul_factorial hm p q
  rw [← MvPolynomial.finrank_biharmonicSphereSubmodule] at hmul
  have hp : (m - 1 + p).choose p * (m - 1).factorial * p.factorial = (p + m - 1).factorial := by
    calc (m - 1 + p).choose p * (m - 1).factorial * p.factorial
        = (m - 1 + p).factorial := Nat.add_choose_mul_factorial_mul_factorial (m - 1) p
      _ = (p + m - 1).factorial := by congr 1; omega
  have hq : (m - 1 + q).choose q * (m - 1).factorial * q.factorial = (q + m - 1).factorial := by
    calc (m - 1 + q).choose q * (m - 1).factorial * q.factorial
        = (m - 1 + q).factorial := Nat.add_choose_mul_factorial_mul_factorial (m - 1) q
      _ = (q + m - 1).factorial := by congr 1; omega
  have hm_fac : m.factorial = m * (m - 1).factorial := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    simp [Nat.factorial_succ]
  set D := (m - 1).factorial * (m - 1).factorial * p.factorial * q.factorial
  have hD : 0 < D := by positivity
  have heq : Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule (m + 1) p q) * m * D =
      ((m - 1 + p).choose p * (m - 1 + q).choose q * (m + p + q)) * D := by
    calc Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule (m + 1) p q) * m * D
        = Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule (m + 1) p q) *
            (m.factorial * (m - 1).factorial * p.factorial * q.factorial) := by
          dsimp [D]; rw [hm_fac]; ring
      _ = (p + m - 1).factorial * (q + m - 1).factorial * (m + p + q) := hmul
      _ = ((m - 1 + p).choose p * (m - 1).factorial * p.factorial) *
            ((m - 1 + q).choose q * (m - 1).factorial * q.factorial) * (m + p + q) := by
          rw [hp, hq]
      _ = ((m - 1 + p).choose p * (m - 1 + q).choose q * (m + p + q)) * D := by
          dsimp [D]; ring
  simpa only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega] using
    Nat.eq_of_mul_eq_mul_right hD heq

/-- Binomial-coefficient dimension formula for `(p, q)`-bihomogeneous spherical harmonics on the
unit sphere in `ℂⁿ` (`n ≥ 2`). -/
theorem finrank_biharmonicSphere_eq_choose {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) =
      ((n - 2 + p).choose p : ℝ) * ((n - 2 + q).choose q : ℝ) *
        ((n - 1 + p + q : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (finrank_biharmonicSphere_mul_sub_one hn p q)
  have hden : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hden]
  simpa only [Nat.cast_mul] using hnat

/-- Binomial-coefficient dimension formula for `(p, q)`-bihomogeneous polynomials on the unit sphere
in `ℂⁿ` (`n ≥ 1`). -/
theorem finrank_bihomogeneousSphere_eq_choose {n : ℕ} (hn : 1 ≤ n) (p q : ℕ) :
    Module.finrank ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p q) =
      (n - 1 + p).choose p * (n - 1 + q).choose q := by
  have _ : NeZero n := ⟨by omega⟩
  rw [MvPolynomial.finrank_bihomogeneousSphereSubmodule,
    show n + p - 1 = n - 1 + p by omega, show n + q - 1 = n - 1 + q by omega]

private lemma tendsto_choose_shift_div_pow (k : ℕ) (d : ℤ) :
    Tendsto (fun p : ℕ ↦ ((k + ((p : ℤ) + d).toNat).choose ((p : ℤ) + d).toNat : ℝ) /
      (p : ℝ) ^ k) atTop (𝓝 (1 / Real.Gamma ((k : ℝ) + 1))) := by
  have hΓ := (tendsto_gamma_nat_add_div_gamma_nat_add_mul_rpow
    ((d : ℝ) + (k : ℝ) + 1) ((d : ℝ) + 1)).div_const (Real.Gamma ((k : ℝ) + 1))
  refine hΓ.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (-d).toNat)] with p hp
  have hp1 : 1 ≤ p := le_trans (le_max_left _ _) hp
  have hpd : 0 ≤ (p : ℤ) + d := by
    have h := le_trans (le_max_right _ _) hp
    omega
  have hcast : ((((p : ℤ) + d).toNat : ℕ) : ℝ) = (p : ℝ) + (d : ℝ) := by
    have hz : (((p : ℤ) + d).toNat : ℤ) = (p : ℤ) + d := Int.toNat_of_nonneg hpd
    exact_mod_cast hz
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  rw [choose_add_eq_gamma_div, hcast,
    show (d : ℝ) + (k : ℝ) + 1 - ((d : ℝ) + 1) = (k : ℝ) by ring, Real.rpow_natCast,
    show (p : ℝ) + ((d : ℝ) + (k : ℝ) + 1) = (p : ℝ) + (d : ℝ) + (k : ℝ) + 1 by ring,
    show (p : ℝ) + ((d : ℝ) + 1) = (p : ℝ) + (d : ℝ) + 1 by ring]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne',
    (pow_pos hp0 k).ne']

/-- Equidistant dimension asymptotic for `(p, p + d)`-biharmonic spherical polynomials on the
unit sphere in `ℂⁿ` (`n ≥ 2`): `dim ℋ_{p, p + d}(S^{2n-1}) / p^{2n - 3} → 2 / (Γ(n - 1) Γ(n))`. -/
theorem tendsto_finrank_biharmonicSphere_equidistant {n : ℕ} (hn : 2 ≤ n) (d : ℤ) :
    Tendsto (fun p : ℕ ↦
      (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p ((p : ℤ) + d).toNat) : ℝ) /
        (p : ℝ) ^ (2 * n - 3))
      atTop (𝓝 (2 / (Real.Gamma ((n : ℝ) - 1) * Real.Gamma (n : ℝ)))) := by
  have h1 := tendsto_choose_shift_div_pow (n - 2) 0
  have h2 := tendsto_choose_shift_div_pow (n - 2) d
  have h3 : Tendsto (fun p : ℕ ↦ ((n - 1 : ℕ) + (p : ℝ) + ((p : ℝ) + (d : ℝ))) / (p : ℝ))
      atTop (𝓝 2) := by
    have h := (tendsto_add_const_div_self (((n - 1 : ℕ) : ℝ) + (d : ℝ))).add_const (1 : ℝ)
    have h' := h.comp tendsto_natCast_atTop_atTop
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    simp only [Function.comp_apply]
    field_simp [hp0.ne']
    ring
  have hprod := ((h1.mul h2).mul h3).div_const ((n - 1 : ℕ) : ℝ)
  have hlim : 1 / Real.Gamma (((n - 2 : ℕ) : ℝ) + 1) *
      (1 / Real.Gamma (((n - 2 : ℕ) : ℝ) + 1)) * 2 / ((n - 1 : ℕ) : ℝ) =
      2 / (Real.Gamma ((n : ℝ) - 1) * Real.Gamma (n : ℝ)) := by
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn2 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_ofNat]; ring
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrec : Real.Gamma (n : ℝ) = ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one hpos.ne'
    rw [hn1, hn2, hrec]
    field_simp [hpos.ne', (Real.Gamma_pos_of_pos hpos).ne']
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (-d).toNat)] with p hp
  have hp1 : 1 ≤ p := le_trans (le_max_left _ _) hp
  have hpd : 0 ≤ (p : ℤ) + d := by
    have h := le_trans (le_max_right _ _) hp
    omega
  have hcast : ((((p : ℤ) + d).toNat : ℕ) : ℝ) = (p : ℝ) + (d : ℝ) := by
    have hz : (((p : ℤ) + d).toNat : ℤ) = (p : ℤ) + d := Int.toNat_of_nonneg hpd
    exact_mod_cast hz
  have hpow : (p : ℝ) ^ (2 * n - 3) = (p : ℝ) ^ (n - 2) * (p : ℝ) ^ (n - 2) * (p : ℝ) := by
    rw [← pow_add, ← pow_succ, show n - 2 + (n - 2) + 1 = 2 * n - 3 by omega]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  rw [finrank_biharmonicSphere_eq_choose hn p ((p : ℤ) + d).toNat, hpow]
  simp only [add_zero, Int.toNat_natCast, Nat.cast_add, hcast]
  have hden : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hden, (pow_pos hp0 (n - 2)).ne', hp0.ne']

/-- Asymptotic dimension of holomorphic homogeneous polynomials `𝔓_{p, 0}(S^{2n-1})` (`n ≥ 2`):
`(Γ(n) / p^{n - 1}) * dim 𝔓_{p, 0}(S^{2n-1}) → 1` as `p → ∞`. -/
theorem tendsto_finrank_bihomogeneousSphere_zero_right {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun p : ℕ ↦ (Real.Gamma (n : ℝ) / (p : ℝ) ^ (n - 1)) *
      (Module.finrank ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p 0) : ℝ))
      atTop (𝓝 1) := by
  have hΓ : Real.Gamma (((n - 1 : ℕ) : ℝ) + 1) = Real.Gamma (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
  have hΓpos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have h := (tendsto_choose_shift_div_pow (n - 1) 0).const_mul (Real.Gamma (n : ℝ))
  rw [hΓ, mul_one_div_cancel hΓpos.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p _
  rw [finrank_bihomogeneousSphere_eq_choose (by omega) p 0]
  simp only [add_zero, Int.toNat_natCast, Nat.choose_zero_right, mul_one]
  ring

/-- Joint product dimension asymptotic for `𝔓_{p, q}(S^{2n-1})` (`n ≥ 2`):
`dim 𝔓_{p, q}(S^{2n-1}) / (p^{n - 1} q^{n - 1}) → 1 / Γ(n)^2` as `p, q → ∞`. -/
theorem tendsto_finrank_bihomogeneousSphere_prod {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun pq : ℕ × ℕ ↦
      (Module.finrank ℂ (MvPolynomial.bihomogeneousSphereSubmodule n pq.1 pq.2) : ℝ) /
        ((pq.1 : ℝ) ^ (n - 1) * (pq.2 : ℝ) ^ (n - 1)))
      (atTop ×ˢ atTop) (𝓝 (1 / Real.Gamma (n : ℝ) ^ 2)) := by
  have hΓ : Real.Gamma (((n - 1 : ℕ) : ℝ) + 1) = Real.Gamma (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
  have h1 := (tendsto_choose_shift_div_pow (n - 1) 0).comp
    (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
  have h2 := (tendsto_choose_shift_div_pow (n - 1) 0).comp
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
  have hprod := h1.mul h2
  rw [hΓ, show (1 / Real.Gamma (n : ℝ)) * (1 / Real.Gamma (n : ℝ)) =
    1 / Real.Gamma (n : ℝ) ^ 2 by ring] at hprod
  refine hprod.congr fun ⟨p, q⟩ ↦ ?_
  rw [finrank_bihomogeneousSphere_eq_choose (by omega) p q]
  simp only [Function.comp_apply, add_zero, Int.toNat_natCast, Nat.cast_mul]
  ring

/-- Equidistant square-root dimension asymptotic for `𝔓_{p, p + d}(S^{2n-1})` (`n ≥ 2`):
`√(dim 𝔓_{p, p + d}(S^{2n-1})) / p^{n - 1} → 1 / Γ(n)` as `p → ∞`. -/
theorem tendsto_sqrt_finrank_bihomogeneousSphere_equidistant {n : ℕ} (hn : 2 ≤ n) (d : ℤ) :
    Tendsto (fun p : ℕ ↦
      Real.sqrt (Module.finrank ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p ((p : ℤ) + d).toNat) : ℝ) /
        (p : ℝ) ^ (n - 1))
      atTop (𝓝 (1 / Real.Gamma (n : ℝ))) := by
  have hΓ : Real.Gamma (((n - 1 : ℕ) : ℝ) + 1) = Real.Gamma (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
  have hΓpos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have hprod := (tendsto_choose_shift_div_pow (n - 1) 0).mul
    (tendsto_choose_shift_div_pow (n - 1) d)
  rw [hΓ] at hprod
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hprod
  rw [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ 1 / Real.Gamma (n : ℝ))] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpow0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp0 (n - 1)
  simp only [Function.comp_apply, add_zero, Int.toNat_natCast]
  rw [finrank_bihomogeneousSphere_eq_choose (by omega) p ((p : ℤ) + d).toNat, Nat.cast_mul,
    div_mul_div_comm, Real.sqrt_div (by positivity), Real.sqrt_mul_self hpow0.le]

/-- Exact complex dimension of `(1, 1)`-biharmonic spherical polynomials on `S^{2n-1}` (`n ≥ 2`):
`dim ℋ_{1, 1}(S^{2n-1}) = (n + 1) * (n - 1)`. -/
theorem finrank_biharmonicSphere_one_one {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n 1 1) = (n + 1) * (n - 1) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [MvPolynomial.finrank_biharmonicSphereSubmodule,
    MvPolynomial.finrank_biharmonicSubmodule_one_one]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : (m + 1) ^ 2 - 1 = (m + 1 + 1) * m := by
    zify [show 1 ≤ (m + 1) ^ 2 by nlinarith]
    ring
  simpa only [Nat.add_sub_cancel] using this

/-- Exact complex dimension of `(1, 1)`-bihomogeneous spherical polynomials on `S^{2n-1}` (`n ≥ 2`):
`dim 𝔓_{1, 1}(S^{2n-1}) = n ^ 2`. -/
theorem finrank_bihomogeneousSphere_one_one {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℂ (MvPolynomial.bihomogeneousSphereSubmodule n 1 1) = n ^ 2 := by
  rw [finrank_bihomogeneousSphere_eq_choose (by omega) 1 1,
    show n - 1 + 1 = n by omega, Nat.choose_one_right, sq]

end DimensionAsymptotics

end Papers.arxiv_2411_12579

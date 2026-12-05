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

public import Papers.arxiv_2411_12579.AsymptoticPrelims
public import Papers.arxiv_2411_12579.IntegralFormulas

import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics

/-!
# Equidistant Asymptotics of Complex Spherical Projection Constants

Formalizes under standard Lean axioms the equidistant (`q = p + d` for fixed `d ∈ ℤ` as `p → ∞`)
asymptotic formulas and Kadets–Snobar growth comparisons for `(p, p + d)`-bihomogeneous spherical
harmonics `ℋ_{p, p + d}(S^{2n-1})` and bihomogeneous spherical polynomials
`𝔓_{p, p + d}(S^{2n-1})` (`n ≥ 2`) in `arXiv:2411.12579v2`, together with non-convergence
witnesses for the factor-of-`2` constant discrepancy in the source displays.

## Main declarations

All declarations live in `namespace Papers.arxiv_2411_12579`:
* `tendsto_projectionConstant_biharmonicSphere_equidistant`,
  `not_tendsto_projectionConstant_biharmonicSphere_equidistant_paper`,
  `tendsto_projectionConstant_div_sqrt_finrank_biharmonicSphere_equidistant`
* `tendsto_projectionConstant_bihomogeneousSphere_equidistant`,
  `not_tendsto_projectionConstant_bihomogeneousSphere_equidistant_paper`,
  `tendsto_projectionConstant_div_sqrt_finrank_bihomogeneousSphere_equidistant`

## Source correspondence

All references are to `JFA_revised__1_.tex` (`arXiv:2411.12579v2`):
* Proposition 6.1 (lines 1764–1880):
  `tendsto_projectionConstant_biharmonicSphere_equidistant`,
  `not_tendsto_projectionConstant_biharmonicSphere_equidistant_paper`,
  `tendsto_projectionConstant_div_sqrt_finrank_biharmonicSphere_equidistant`
* Proposition 6.3 (lines 1943–2012):
  `tendsto_projectionConstant_bihomogeneousSphere_equidistant`,
  `not_tendsto_projectionConstant_bihomogeneousSphere_equidistant_paper`,
  `tendsto_projectionConstant_div_sqrt_finrank_bihomogeneousSphere_equidistant`

## Formalization notes

* In Propositions 6.1 and 6.3 (`arXiv:2411.12579v2`, lines 1766, 1832, 1945, and 1980), the
  prefactor copied from Theorems 5.2 and 5.3 has denominator `2 ^ (n + d / 2)` instead of
  `2 ^ (n - 1 + d / 2)` (see `IntegralFormulas.lean`). Because Szegő's weighted `L¹` Jacobi
  asymptotic contributes `2 ^ (n + d / 2) / π ^ (3 / 2)` on `[0, 1]` and on `[-1, 0]`, dividing by
  `2 ^ (n - 1 + d / 2)` multiplies both asymptotic constants by `2` relative to the printed
  displays (`4` instead of `2` for `ℋ_{p, p + d}`, and `2` instead of `1` for `𝔓_{p, p + d}`). The
  sharp limits are proved in `tendsto_projectionConstant_biharmonicSphere_equidistant` and
  `tendsto_projectionConstant_bihomogeneousSphere_equidistant`, and non-convergence to the literal
  printed constants is recorded for every `n ≥ 2` and `d ∈ ℤ` in
  `not_tendsto_projectionConstant_biharmonicSphere_equidistant_paper` and
  `not_tendsto_projectionConstant_bihomogeneousSphere_equidistant_paper`.
-/

public section

open Filter MeasureTheory Metric Module Set Topology

namespace Papers.arxiv_2411_12579

/-! ### Section 1: Shared weighted `[-1, 1]` Jacobi asymptotic and symmetry helpers -/

section EquidistantHelpers

private lemma continuous_rpow_nonneg_const {c : ℝ} (hc : 0 ≤ c) :
    Continuous (fun t : ℝ ↦ t ^ c) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · exact continuous_const.congr fun t ↦ (Real.rpow_zero t).symm
  · exact continuous_id.rpow_const fun _ ↦ Or.inr hpos.le

private lemma integral_neg_one_zero_jacobiPoly_abs (n k p : ℕ) (α : ℝ) :
    (∫ s in (-1 : ℝ)..0, (1 - s) ^ (n - 2) * (1 + s) ^ ((k : ℝ) / 2) *
        |(Polynomial.jacobiPoly ℝ α (k : ℝ) p).eval s|) =
      ∫ u in (0 : ℝ)..1, (1 - u) ^ ((k : ℝ) / 2) * (1 + u) ^ ((n - 2 : ℕ) : ℝ) *
        |(Polynomial.jacobiPoly ℝ (k : ℝ) α p).eval u| := by
  let g : ℝ → ℝ := fun u ↦ (1 + u) ^ (n - 2) * (1 - u) ^ ((k : ℝ) / 2) *
    |(Polynomial.jacobiPoly ℝ α (k : ℝ) p).eval (-u)|
  have hsub := intervalIntegral.integral_comp_neg (f := g) (a := (-1 : ℝ)) (b := 0)
  rw [neg_zero, neg_neg] at hsub
  have hlhs : (∫ s in (-1 : ℝ)..0, (1 - s) ^ (n - 2) * (1 + s) ^ ((k : ℝ) / 2) *
        |(Polynomial.jacobiPoly ℝ α (k : ℝ) p).eval s|) = ∫ s in (-1 : ℝ)..0, g (-s) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [g]; rw [neg_neg, show 1 + -s = 1 - s by ring, show 1 - -s = 1 + s by ring]
  rw [hlhs, hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [g]
  rw [Polynomial.jacobiPoly_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Real.rpow_natCast]; ring

private lemma tendsto_sqrt_mul_integral_neg_one_one_jacobiPoly_abs {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    {α : ℝ} (hα : 0 ≤ α) (hu : -1 < 2 * ((n - 2 : ℕ) : ℝ) - α + 1 / 2) :
    Tendsto (fun p : ℕ ↦ Real.sqrt p * ∫ s in (-1 : ℝ)..1,
        (1 - s) ^ (n - 2) * (1 + s) ^ ((k : ℝ) / 2) *
          |(Polynomial.jacobiPoly ℝ α (k : ℝ) p).eval s|)
      atTop (𝓝 ((2 ^ ((n : ℝ) + (k : ℝ) / 2) / Real.pi ^ (3 / 2 : ℝ)) *
        trigBetaIntegral (2 * ((n - 2 : ℕ) : ℝ) - α + 1 / 2) (1 / 2))) := by
  let u : ℝ := 2 * ((n - 2 : ℕ) : ℝ) - α + 1 / 2
  have hn2 : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_ofNat]; ring
  have hright := Polynomial.tendsto_sqrt_mul_integral_jacobiPoly_abs
    (α := α) (β := (k : ℝ)) (μ := ((n - 2 : ℕ) : ℝ)) (ν := (k : ℝ) / 2)
    (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  have hleft := Polynomial.tendsto_sqrt_mul_integral_jacobiPoly_abs
    (α := (k : ℝ)) (β := α) (μ := (k : ℝ) / 2) (ν := ((n - 2 : ℕ) : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith) (by linarith)
  have hsum := hleft.add hright
  have hlim_eq :
      (2 ^ ((k : ℝ) / 2 + ((n - 2 : ℕ) : ℝ) + 2) / Real.pi ^ (3 / 2 : ℝ) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.sin (θ / 2) ^ (2 * ((k : ℝ) / 2) - (k : ℝ) + 1 / 2) * Real.cos (θ / 2) ^ u) +
        (2 ^ (((n - 2 : ℕ) : ℝ) + (k : ℝ) / 2 + 2) / Real.pi ^ (3 / 2 : ℝ) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.sin (θ / 2) ^ u * Real.cos (θ / 2) ^ (2 * ((k : ℝ) / 2) - (k : ℝ) + 1 / 2)) =
      (2 ^ ((n : ℝ) + (k : ℝ) / 2) / Real.pi ^ (3 / 2 : ℝ)) * trigBetaIntegral u (1 / 2) := by
    have hexp1 : (k : ℝ) / 2 + ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) + (k : ℝ) / 2 := by linarith [hn2]
    have hexp2 : ((n - 2 : ℕ) : ℝ) + (k : ℝ) / 2 + 2 = (n : ℝ) + (k : ℝ) / 2 := by linarith [hn2]
    have hk_half : 2 * ((k : ℝ) / 2) - (k : ℝ) + 1 / 2 = (1 / 2 : ℝ) := by ring
    have hint_comm :
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (θ / 2) ^ (1 / 2 : ℝ) * Real.cos (θ / 2) ^ u) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.cos (θ / 2) ^ u * Real.sin (θ / 2) ^ (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
    rw [hexp1, hexp2, hk_half, trigBetaIntegral_def, hint_comm]; ring
  rw [hlim_eq] at hsum
  refine hsum.congr fun p ↦ ?_
  let F : ℝ → ℝ := fun s ↦
    (1 - s) ^ (n - 2) * (1 + s) ^ ((k : ℝ) / 2) * |(Polynomial.jacobiPoly ℝ α (k : ℝ) p).eval s|
  have hF_cont : Continuous F := by
    refine (((continuous_const.sub continuous_id).pow (n - 2)).mul ?_).mul
      (continuous_abs.comp (Polynomial.jacobiPoly ℝ α (k : ℝ) p).continuous)
    exact (continuous_rpow_nonneg_const (by positivity)).comp (continuous_const.add continuous_id)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (μ := volume) (-1) 0)
    (hF_cont.intervalIntegrable (μ := volume) 0 1)).symm
  dsimp only [F] at hsplit
  have hr_eq : (∫ s in (0 : ℝ)..1, (1 - s) ^ ((n - 2 : ℕ) : ℝ) * (1 + s) ^ ((k : ℝ) / 2) *
        |(Polynomial.jacobiPoly ℝ α (k : ℝ) p).eval s|) =
      ∫ s in (0 : ℝ)..1, (1 - s) ^ (n - 2) * (1 + s) ^ ((k : ℝ) / 2) *
        |(Polynomial.jacobiPoly ℝ α (k : ℝ) p).eval s| :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [Real.rpow_natCast]
  rw [← integral_neg_one_zero_jacobiPoly_abs n k p α, hr_eq, ← mul_add, ← hsplit]

private lemma tendsto_sub_div_self_rpow (k : ℕ) (r : ℝ) :
    Tendsto (fun p : ℕ ↦ (((p - k : ℕ) : ℝ) / (p : ℝ)) ^ r) atTop (𝓝 1) := by
  have hlin : Tendsto (fun p : ℕ ↦ (1 : ℝ) - (k : ℝ) * (p : ℝ)⁻¹) atTop (𝓝 (1 - (k : ℝ) * 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero, sub_zero] at hlin
  have hdiv : Tendsto (fun p : ℕ ↦ ((p - k : ℕ) : ℝ) / (p : ℝ)) atTop (𝓝 1) := by
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with p hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub (by omega : k ≤ p)]; field_simp [hp0.ne']
  simpa [Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const (1 : ℝ) r (Or.inl one_ne_zero)).tendsto.comp hdiv

private lemma tendsto_equidistant_of_nat_shift {F : ℕ → ℕ → ℝ} {r L : ℝ}
    (hcomm : ∀ p q : ℕ, F p q = F q p)
    (hnat : ∀ k : ℕ, Tendsto (fun p : ℕ ↦ F p (p + k) / (p : ℝ) ^ r) atTop (𝓝 L)) (d : ℤ) :
    Tendsto (fun p : ℕ ↦ F p ((p : ℤ) + d).toNat / (p : ℝ) ^ r) atTop (𝓝 L) := by
  by_cases hd : 0 ≤ d
  · let k : ℕ := d.toNat
    have hdk : d = (k : ℤ) := (Int.toNat_of_nonneg hd).symm
    exact (hnat k).congr fun p ↦ by rw [hdk, show ((p : ℤ) + (k : ℤ)).toNat = p + k by omega]
  · let k : ℕ := (-d).toNat
    have hdk : d = -(k : ℤ) := by
      have h := Int.toNat_of_nonneg (show 0 ≤ -d by omega); dsimp only [k]; omega
    have hmul := ((hnat k).comp (tendsto_sub_atTop_nat k)).mul (tendsto_sub_div_self_rpow k r)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with p hp
    have hpk_pos : (0 : ℝ) < ((p - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    change (F (p - k) (p - k + k) / ((p - k : ℕ) : ℝ) ^ r) *
        (((p - k : ℕ) : ℝ) / (p : ℝ)) ^ r = F p ((p : ℤ) + d).toNat / (p : ℝ) ^ r
    rw [show ((p : ℤ) + d).toNat = p - k by rw [hdk]; omega, hcomm p (p - k),
      Nat.sub_add_cancel (by omega), Real.div_rpow hpk_pos.le hp_pos.le]
    field_simp [(Real.rpow_pos_of_pos hpk_pos r).ne', (Real.rpow_pos_of_pos hp_pos r).ne']

private lemma not_tendsto_of_tendsto_two_mul_pos {f : ℕ → ℝ} {c : ℝ}
    (htrue : Tendsto f atTop (𝓝 (2 * c))) (hc : 0 < c) : ¬ Tendsto f atTop (𝓝 c) :=
  fun h ↦ by linarith [tendsto_nhds_unique htrue h]

private lemma two_rpow_eq_two_mul_sub_one_rpow {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) + (k : ℝ) / 2) = 2 * (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + (k : ℝ) / 2) := by
  have hexp : (n : ℝ) + (k : ℝ) / 2 = (((n - 1 : ℕ) : ℝ) + (k : ℝ) / 2) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  rw [hexp, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), mul_comm]

end EquidistantHelpers

/-! ### Section 2: Equidistant asymptotics for biharmonic spherical harmonics -/

section BiharmonicEquidistant

private lemma tendsto_projectionConstant_biharmonicSphere_nat_add {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p (p + k))).toReal /
        (p : ℝ) ^ ((n : ℝ) - 3 / 2))
      atTop (𝓝 (4 * Real.Gamma ((2 * (n : ℝ) - 1) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) *
          Real.Gamma (((n : ℝ) + 1) / 2)))) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn, Nat.cast_ofNat]
  have hlin : Tendsto (fun p : ℕ ↦ ((n + p + (p + k) - 1 : ℕ) : ℝ) / (p : ℝ)) atTop (𝓝 2) := by
    have h0 : Tendsto (fun p : ℕ ↦ (2 : ℝ) + ((n : ℝ) + (k : ℝ) - 1) * (p : ℝ)⁻¹)
        atTop (𝓝 (2 + ((n : ℝ) + (k : ℝ) - 1) * 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    rw [mul_zero, add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    rw [Nat.cast_sub (by omega : 1 ≤ n + p + (p + k))]; push_cast; field_simp [hp0.ne']; ring
  have hgamma := tendsto_gamma_nat_add_div_gamma_nat_add_mul_rpow
    ((n : ℝ) + (k : ℝ) - 1) ((k : ℝ) + 1)
  rw [show ((n : ℝ) + (k : ℝ) - 1) - ((k : ℝ) + 1) = (n : ℝ) - 2 by ring] at hgamma
  have hint := tendsto_sqrt_mul_integral_neg_one_one_jacobiPoly_abs hn k
    (α := ((n - 2 : ℕ) : ℝ)) (Nat.cast_nonneg _) (by rw [hn2]; linarith)
  rw [show 2 * ((n - 2 : ℕ) : ℝ) - ((n - 2 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) - 3 / 2 by
      rw [hn2]; ring] at hint
  let D : ℝ := Real.Gamma ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + (k : ℝ) / 2)
  have hprod := (((tendsto_const_nhds (x := 1 / D)).mul hlin).mul hgamma).mul hint
  have hlim_eq : 1 / D * 2 * 1 * ((2 ^ ((n : ℝ) + (k : ℝ) / 2) / Real.pi ^ (3 / 2 : ℝ)) *
        trigBetaIntegral ((n : ℝ) - 3 / 2) (1 / 2)) =
      4 * Real.Gamma ((2 * (n : ℝ) - 1) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) *
          Real.Gamma (((n : ℝ) + 1) / 2)) := by
    rw [trigBetaIntegral_eq_gamma (by linarith) (by norm_num),
      show ((n : ℝ) - 3 / 2 + 1) / 2 = (2 * (n : ℝ) - 1) / 4 by ring,
      show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num,
      show ((n : ℝ) - 3 / 2 + 1 / 2 + 2) / 2 = ((n : ℝ) + 1) / 2 by ring]
    dsimp only [D]; rw [two_rpow_eq_two_mul_sub_one_rpow hn k, hn1]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two ((n : ℝ) - 1 + (k : ℝ) / 2)).ne',
      (Real.Gamma_pos_of_pos (show (0 : ℝ) < (n : ℝ) - 1 by linarith)).ne',
      (Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by linarith)).ne',
      (Real.rpow_pos_of_pos Real.pi_pos (3 / 2 : ℝ)).ne']; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [projectionConstant_biharmonicSphere_eq_integral_neg_one_one hn p (p + k),
    jacobiPrefactor_def, max_eq_right (Nat.le_add_right p k), min_eq_left (Nat.le_add_right p k),
    show Int.natAbs ((p : ℤ) - ((p + k : ℕ) : ℤ)) = k by omega,
    show ((n + (p + k) - 1 : ℕ) : ℝ) = (p : ℝ) + ((n : ℝ) + (k : ℝ) - 1) by
      rw [Nat.cast_sub (by omega : 1 ≤ n + (p + k))]; push_cast; ring,
    show ((1 + (p + k) : ℕ) : ℝ) = (p : ℝ) + ((k : ℝ) + 1) by push_cast; ring,
    show (p : ℝ) ^ ((n : ℝ) - 3 / 2) = (p : ℝ) * (p : ℝ) ^ ((n : ℝ) - 2) / Real.sqrt p by
      rw [eq_div_iff (Real.sqrt_pos.mpr hp0).ne', Real.sqrt_eq_rpow, ← Real.rpow_add hp0,
        ← Real.rpow_one_add' hp0.le (by linarith),
        show ((n : ℝ) - 3 / 2) + 1 / 2 = 1 + ((n : ℝ) - 2) by ring]]
  dsimp only [D]
  field_simp [(Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n - 1))).ne',
    (Real.Gamma_pos_of_pos (show (0 : ℝ) < (p : ℝ) + ((k : ℝ) + 1) by positivity)).ne',
    (Real.rpow_pos_of_pos zero_lt_two (((n - 1 : ℕ) : ℝ) + (k : ℝ) / 2)).ne',
    hp0.ne', (Real.rpow_pos_of_pos hp0 ((n : ℝ) - 2)).ne', (Real.sqrt_pos.mpr hp0).ne']

/-- **Equidistant projection-constant asymptotic for bihomogeneous spherical harmonics**: for every
`n ≥ 2` and `d ∈ ℤ`, `λ(ℋ_{p, p + d}(S^{2n-1})) / p^(n - 3 / 2)` converges as `p → ∞` to
`4 Γ((2n - 1) / 4) Γ(3 / 4) / (π^(3 / 2) Γ(n - 1) Γ((n + 1) / 2))`. -/
theorem tendsto_projectionConstant_biharmonicSphere_equidistant {n : ℕ} (hn : 2 ≤ n) (d : ℤ) :
    Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p ((p : ℤ) + d).toNat)).toReal /
        (p : ℝ) ^ ((n : ℝ) - 3 / 2))
      atTop (𝓝 (4 * Real.Gamma ((2 * (n : ℝ) - 1) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) *
          Real.Gamma (((n : ℝ) + 1) / 2)))) :=
  tendsto_equidistant_of_nat_shift
    (F := fun p q ↦
      (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal)
    (fun p q ↦ congrArg ENNReal.toReal (projectionConstant_biharmonicSphere_comm n p q))
    (tendsto_projectionConstant_biharmonicSphere_nat_add hn) d

/-- Non-convergence of `λ(ℋ_{p, p + d}(S^{2n-1})) / p^(n - 3 / 2)` to the factor-of-`2` smaller
constant `2 Γ((2n - 1) / 4) Γ(3 / 4) / (π^(3 / 2) Γ(n - 1) Γ((n + 1) / 2))` for every `n ≥ 2` and
`d ∈ ℤ`. -/
theorem not_tendsto_projectionConstant_biharmonicSphere_equidistant_paper {n : ℕ} (hn : 2 ≤ n)
    (d : ℤ) :
    ¬ Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p ((p : ℤ) + d).toNat)).toReal /
        (p : ℝ) ^ ((n : ℝ) - 3 / 2))
      atTop (𝓝 (2 * Real.Gamma ((2 * (n : ℝ) - 1) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) *
          Real.Gamma (((n : ℝ) + 1) / 2)))) := by
  let c : ℝ := 2 * Real.Gamma ((2 * (n : ℝ) - 1) / 4) * Real.Gamma (3 / 4) /
    (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) * Real.Gamma (((n : ℝ) + 1) / 2))
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hc_pos : 0 < c := div_pos
    (mul_pos (mul_pos zero_lt_two (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by norm_num)))
    (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
  have htrue := tendsto_projectionConstant_biharmonicSphere_equidistant hn d
  rw [show 4 * Real.Gamma ((2 * (n : ℝ) - 1) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) *
          Real.Gamma (((n : ℝ) + 1) / 2)) = 2 * c by dsimp only [c]; ring] at htrue
  exact not_tendsto_of_tendsto_two_mul_pos htrue hc_pos

/-- **Kadets–Snobar optimality of equidistant biharmonic spherical harmonics**: for every `n ≥ 2`
and `d ∈ ℤ`, the normalized ratio `λ(ℋ_{p, p + d}(S^{2n-1})) / √(dim_ℂ ℋ_{p, p + d}(S^{2n-1}))`
converges as `p → ∞` to the strictly positive constant
`2 √(2 (n - 1)) Γ((2n - 1) / 4) Γ(3 / 4) / (π^(3 / 2) Γ((n + 1) / 2))`. -/
theorem tendsto_projectionConstant_div_sqrt_finrank_biharmonicSphere_equidistant {n : ℕ}
    (hn : 2 ≤ n) (d : ℤ) :
    Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p ((p : ℤ) + d).toNat)).toReal /
        Real.sqrt (Module.finrank ℂ
          (MvPolynomial.biharmonicSphereSubmodule n p ((p : ℤ) + d).toNat) : ℝ))
      atTop (𝓝 (2 * Real.sqrt (2 * ((n : ℝ) - 1)) * Real.Gamma ((2 * (n : ℝ) - 1) / 4) *
        Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (((n : ℝ) + 1) / 2)))) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hGn : Real.Gamma (n : ℝ) = ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) - 1) := by
    simpa [sub_add_cancel] using Real.Gamma_add_one hnm1_pos.ne'
  have hGnm1_pos : 0 < Real.Gamma ((n : ℝ) - 1) := Real.Gamma_pos_of_pos hnm1_pos
  have hGn_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by linarith)
  have hnum := tendsto_projectionConstant_biharmonicSphere_equidistant hn d
  have hden := (Real.continuous_sqrt.tendsto _).comp
    (tendsto_finrank_biharmonicSphere_equidistant hn d)
  have hquot := hnum.div hden
    (Real.sqrt_pos.mpr (show 0 < 2 / (Real.Gamma ((n : ℝ) - 1) * Real.Gamma (n : ℝ)) by
      positivity)).ne'
  have hlim_eq :
      (4 * Real.Gamma ((2 * (n : ℝ) - 1) / 4) * Real.Gamma (3 / 4) /
          (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) *
            Real.Gamma (((n : ℝ) + 1) / 2))) /
        Real.sqrt (2 / (Real.Gamma ((n : ℝ) - 1) * Real.Gamma (n : ℝ))) =
      2 * Real.sqrt (2 * ((n : ℝ) - 1)) * Real.Gamma ((2 * (n : ℝ) - 1) / 4) *
        Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
    have hsq_den : Real.sqrt (2 / (Real.Gamma ((n : ℝ) - 1) * Real.Gamma (n : ℝ))) =
        Real.sqrt 2 / (Real.sqrt ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) - 1)) := by
      rw [hGn, show Real.Gamma ((n : ℝ) - 1) * (((n : ℝ) - 1) * Real.Gamma ((n : ℝ) - 1)) =
          ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) - 1) ^ 2 by ring,
        Real.sqrt_div zero_le_two, Real.sqrt_mul hnm1_pos.le, Real.sqrt_sq hGnm1_pos.le]
    rw [hsq_den, Real.sqrt_mul zero_le_two,
      show (4 : ℝ) = 2 * (Real.sqrt 2 * Real.sqrt 2) by
        rw [Real.mul_self_sqrt zero_le_two]; norm_num]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hnm1_pos).ne',
      hGnm1_pos.ne', (Real.rpow_pos_of_pos Real.pi_pos (3 / 2 : ℝ)).ne',
      (Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by linarith)).ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let q := ((p : ℤ) + d).toNat
  have hdim_pos : 0 < (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) := by
    rw [finrank_biharmonicSphere_eq_factorial hn p q]
    have : (0 : ℝ) < ((n + p + q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hp_sq : ((p : ℝ) ^ (2 * n - 3) : ℝ) = ((p : ℝ) ^ ((n : ℝ) - 3 / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (p : ℝ) (2 * n - 3), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp0.le]
    congr 1; rw [Nat.cast_sub (by omega : 3 ≤ 2 * n)]; push_cast; ring
  change ((NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal /
        (p : ℝ) ^ ((n : ℝ) - 3 / 2)) /
      Real.sqrt ((Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) /
        (p : ℝ) ^ (2 * n - 3)) =
    (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal /
      Real.sqrt (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ)
  rw [hp_sq, Real.sqrt_div hdim_pos.le, Real.sqrt_sq (Real.rpow_pos_of_pos hp0 _).le]
  field_simp [(Real.rpow_pos_of_pos hp0 ((n : ℝ) - 3 / 2)).ne', (Real.sqrt_pos.mpr hdim_pos).ne']

end BiharmonicEquidistant

/-! ### Section 3: Equidistant asymptotics for bihomogeneous spherical polynomials -/

section BihomogeneousEquidistant

private lemma tendsto_projectionConstant_bihomogeneousSphere_nat_add {n : ℕ} (hn : 2 ≤ n)
    (k : ℕ) :
    Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p (p + k))).toReal /
        (p : ℝ) ^ ((n : ℝ) - 3 / 2))
      atTop (𝓝 (2 * Real.Gamma ((2 * (n : ℝ) - 3) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2)))) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn, Nat.cast_ofNat]
  have hgamma := tendsto_gamma_nat_add_div_gamma_nat_add_mul_rpow ((n : ℝ) + (k : ℝ)) ((k : ℝ) + 1)
  rw [show ((n : ℝ) + (k : ℝ)) - ((k : ℝ) + 1) = (n : ℝ) - 1 by ring] at hgamma
  have hint := tendsto_sqrt_mul_integral_neg_one_one_jacobiPoly_abs hn k
    (α := ((n - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) (by rw [hn1, hn2]; linarith)
  rw [show 2 * ((n - 2 : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) - 5 / 2 by
      rw [hn1, hn2]; ring] at hint
  let D : ℝ := Real.Gamma ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + (k : ℝ) / 2)
  have hprod := ((tendsto_const_nhds (x := 1 / D)).mul hgamma).mul hint
  have hlim_eq : 1 / D * 1 * ((2 ^ ((n : ℝ) + (k : ℝ) / 2) / Real.pi ^ (3 / 2 : ℝ)) *
        trigBetaIntegral ((n : ℝ) - 5 / 2) (1 / 2)) =
      2 * Real.Gamma ((2 * (n : ℝ) - 3) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2)) := by
    rw [trigBetaIntegral_eq_gamma (by linarith) (by norm_num),
      show ((n : ℝ) - 5 / 2 + 1) / 2 = (2 * (n : ℝ) - 3) / 4 by ring,
      show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num,
      show ((n : ℝ) - 5 / 2 + 1 / 2 + 2) / 2 = (n : ℝ) / 2 by ring]
    dsimp only [D]; rw [two_rpow_eq_two_mul_sub_one_rpow hn k, hn1]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two ((n : ℝ) - 1 + (k : ℝ) / 2)).ne',
      (Real.Gamma_pos_of_pos (show (0 : ℝ) < (n : ℝ) - 1 by linarith)).ne',
      (Real.Gamma_pos_of_pos (show (0 : ℝ) < (n : ℝ) / 2 by linarith)).ne',
      (Real.rpow_pos_of_pos Real.pi_pos (3 / 2 : ℝ)).ne']
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [projectionConstant_bihomogeneousSphere_eq_integral_neg_one_one hn p (p + k),
    max_eq_right (Nat.le_add_right p k), min_eq_left (Nat.le_add_right p k),
    show Int.natAbs ((p : ℤ) - ((p + k : ℕ) : ℤ)) = k by omega,
    show ((n + (p + k) : ℕ) : ℝ) = (p : ℝ) + ((n : ℝ) + (k : ℝ)) by push_cast; ring,
    show ((1 + (p + k) : ℕ) : ℝ) = (p : ℝ) + ((k : ℝ) + 1) by push_cast; ring,
    show (p : ℝ) ^ ((n : ℝ) - 3 / 2) = (p : ℝ) ^ ((n : ℝ) - 1) / Real.sqrt p by
      rw [eq_div_iff (Real.sqrt_pos.mpr hp0).ne', Real.sqrt_eq_rpow, ← Real.rpow_add hp0,
        show ((n : ℝ) - 3 / 2) + 1 / 2 = (n : ℝ) - 1 by ring]]
  dsimp only [D]
  field_simp [(Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n - 1))).ne',
    (Real.Gamma_pos_of_pos (show (0 : ℝ) < (p : ℝ) + ((k : ℝ) + 1) by positivity)).ne',
    (Real.rpow_pos_of_pos zero_lt_two (((n - 1 : ℕ) : ℝ) + (k : ℝ) / 2)).ne',
    (Real.rpow_pos_of_pos hp0 ((n : ℝ) - 1)).ne', (Real.sqrt_pos.mpr hp0).ne']

/-- **Equidistant projection-constant asymptotic for bihomogeneous spherical polynomials**: for
every `n ≥ 2` and `d ∈ ℤ`, `λ(𝔓_{p, p + d}(S^{2n-1})) / p^(n - 3 / 2)` converges as `p → ∞` to
`2 Γ((2n - 3) / 4) Γ(3 / 4) / (π^(3 / 2) Γ(n - 1) Γ(n / 2))` (independent of `d`). -/
theorem tendsto_projectionConstant_bihomogeneousSphere_equidistant {n : ℕ} (hn : 2 ≤ n) (d : ℤ) :
    Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p ((p : ℤ) + d).toNat)).toReal /
        (p : ℝ) ^ ((n : ℝ) - 3 / 2))
      atTop (𝓝 (2 * Real.Gamma ((2 * (n : ℝ) - 3) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2)))) :=
  tendsto_equidistant_of_nat_shift
    (F := fun p q ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal)
    (fun p q ↦ congrArg ENNReal.toReal (projectionConstant_bihomogeneousSphere_comm n p q))
    (tendsto_projectionConstant_bihomogeneousSphere_nat_add hn) d

/-- Non-convergence of `λ(𝔓_{p, p + d}(S^{2n-1})) / p^(n - 3 / 2)` to the factor-of-`2` smaller
constant `Γ((2n - 3) / 4) Γ(3 / 4) / (π^(3 / 2) Γ(n - 1) Γ(n / 2))` for every `n ≥ 2` and
`d ∈ ℤ`. -/
theorem not_tendsto_projectionConstant_bihomogeneousSphere_equidistant_paper {n : ℕ} (hn : 2 ≤ n)
    (d : ℤ) :
    ¬ Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p ((p : ℤ) + d).toNat)).toReal /
        (p : ℝ) ^ ((n : ℝ) - 3 / 2))
      atTop (𝓝 (Real.Gamma ((2 * (n : ℝ) - 3) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2)))) := by
  let c : ℝ := Real.Gamma ((2 * (n : ℝ) - 3) / 4) * Real.Gamma (3 / 4) /
    (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2))
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hc_pos : 0 < c := div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by norm_num)))
    (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
  have htrue := tendsto_projectionConstant_bihomogeneousSphere_equidistant hn d
  rw [show 2 * Real.Gamma ((2 * (n : ℝ) - 3) / 4) * Real.Gamma (3 / 4) /
        (Real.pi ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2)) =
      2 * c by dsimp only [c]; ring] at htrue
  exact not_tendsto_of_tendsto_two_mul_pos htrue hc_pos

/-- **Sub-optimal Kadets–Snobar asymptotic growth of equidistant bihomogeneous spherical
polynomials**: for every `n ≥ 2` and `d ∈ ℤ`,
`λ(𝔓_{p, p + d}(S^{2n-1})) / √(dim_ℂ 𝔓_{p, p + d}(S^{2n-1})) → 0` as `p → ∞`. -/
theorem tendsto_projectionConstant_div_sqrt_finrank_bihomogeneousSphere_equidistant {n : ℕ}
    (hn : 2 ≤ n) (d : ℤ) :
    Tendsto (fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p ((p : ℤ) + d).toNat)).toReal /
        Real.sqrt (Module.finrank ℂ
          (MvPolynomial.bihomogeneousSphereSubmodule n p ((p : ℤ) + d).toNat) : ℝ))
      atTop (𝓝 0) := by
  have hnum := tendsto_projectionConstant_bihomogeneousSphere_equidistant hn d
  have hden := tendsto_sqrt_finrank_bihomogeneousSphere_equidistant hn d
  have hGn_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))
  have hinv_sqrt : Tendsto (fun p : ℕ ↦ (Real.sqrt (p : ℝ))⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun p : ℕ ↦ Real.sqrt ((p : ℝ)⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [Real.sqrt_zero] at h0
    exact h0.congr fun p ↦ Real.sqrt_inv (p : ℝ)
  have hprod := (hnum.div hden (one_div_ne_zero hGn_pos.ne')).mul hinv_sqrt
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let q := ((p : ℤ) + d).toNat
  have hdim_pos :
      0 < (Module.finrank ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p q) : ℝ) := by
    rw [finrank_bihomogeneousSphere_eq_choose (by omega) p q, Nat.cast_mul]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hp_pow : ((p : ℝ) ^ (n - 1) : ℝ) = (p : ℝ) ^ ((n : ℝ) - 3 / 2) * Real.sqrt p := by
    rw [← Real.rpow_natCast (p : ℝ) (n - 1), Real.sqrt_eq_rpow, ← Real.rpow_add hp0]
    congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  change ((NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal /
        (p : ℝ) ^ ((n : ℝ) - 3 / 2)) /
      (Real.sqrt (Module.finrank ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p q) : ℝ) /
        (p : ℝ) ^ (n - 1)) * (Real.sqrt (p : ℝ))⁻¹ =
    (NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal /
      Real.sqrt (Module.finrank ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p q) : ℝ)
  rw [hp_pow]
  field_simp [(Real.rpow_pos_of_pos hp0 ((n : ℝ) - 3 / 2)).ne',
    (Real.sqrt_pos.mpr hp0).ne', (Real.sqrt_pos.mpr hdim_pos).ne']

end BihomogeneousEquidistant

end Papers.arxiv_2411_12579

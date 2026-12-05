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

import Mathlib.Topology.Order.LiminfLimsup

/-!
# Upper Estimates and Asymptotic Bounds for Complex Spherical Projection Constants

Formalizes under standard Lean axioms the explicit upper estimates and fixed-degree asymptotic
`limsup` bounds of Section 6.2 in `arXiv:2411.12579v2` for the projection constants of
`(p, q)`-bihomogeneous spherical polynomials `𝔓_{p, q}(S^{2n-1})` and `(p, q)`-bihomogeneous
spherical harmonics `ℋ_{p, q}(S^{2n-1})` on the unit sphere in `ℂⁿ` (`n ≥ 2`), including the
`(1 - t) ^ (n + m - 2)` and `(1 + t) ^ (n + m - 2)` weighted integral bounds, closed Gamma-ratio
finite sums for `q ≤ p`, uniform sequence boundedness with `IsBoundedUnder`/`IsCoboundedUnder`
guards, `p → ∞` `limsup` bounds, and the Ryll–Wojtaszczyk `q = 0` bound `≤ 2 ^ (n - 1)`.

## Main declarations

* `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_le_sum_integral_one_sub`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_le_sum_integral`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_le_sum_gamma`
* `Papers.arxiv_2411_12579.isCoboundedUnder_projectionConstant_bihomogeneousSphere`,
  `Papers.arxiv_2411_12579.exists_projectionConstant_bihomogeneousSphere_le`,
  `Papers.arxiv_2411_12579.exists_projectionConstant_bihomogeneousSphere_le_right`,
  `Papers.arxiv_2411_12579.isBoundedUnder_projectionConstant_bihomogeneousSphere`
* `Papers.arxiv_2411_12579.limsup_projectionConstant_bihomogeneousSphere_le`,
  `Papers.arxiv_2411_12579.bihomogeneousUpperAsymptoticSum_le_choose`,
  `Papers.arxiv_2411_12579.limsup_projectionConstant_bihomogeneousSphere_le_choose`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_zero_right_le_two_pow`
* `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_le_sum_integral_one_sub`,
  `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_le_sum_integral`,
  `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_le_sum_gamma`
* `Papers.arxiv_2411_12579.isCoboundedUnder_projectionConstant_biharmonicSphere`,
  `Papers.arxiv_2411_12579.exists_projectionConstant_biharmonicSphere_le`,
  `Papers.arxiv_2411_12579.exists_projectionConstant_biharmonicSphere_le_right`,
  `Papers.arxiv_2411_12579.isBoundedUnder_projectionConstant_biharmonicSphere`
* `Papers.arxiv_2411_12579.biharmonicUpperAsymptoticSum_eq_choose`,
  `Papers.arxiv_2411_12579.limsup_projectionConstant_biharmonicSphere_le_sum`,
  `Papers.arxiv_2411_12579.limsup_projectionConstant_biharmonicSphere_le`

## Source correspondence

All references are to `JFA_revised__1_.tex` (`arXiv:2411.12579v2`):
* Proposition 6.4, Equations (19)–(21):
  `projectionConstant_bihomogeneousSphere_le_sum_integral_one_sub`,
  `projectionConstant_bihomogeneousSphere_le_sum_integral`,
  `projectionConstant_bihomogeneousSphere_le_sum_gamma`,
  `limsup_projectionConstant_bihomogeneousSphere_le`,
  `bihomogeneousUpperAsymptoticSum_le_choose`,
  `limsup_projectionConstant_bihomogeneousSphere_le_choose`
* Ryll–Wojtaszczyk `q = 0` remark (lines 2054–2055):
  `projectionConstant_bihomogeneousSphere_zero_right_le_two_pow`
* Proposition 6.5, Equations (22)–(24):
  `projectionConstant_biharmonicSphere_le_sum_integral_one_sub`,
  `projectionConstant_biharmonicSphere_le_sum_integral`,
  `projectionConstant_biharmonicSphere_le_sum_gamma`, `biharmonicUpperAsymptoticSum_eq_choose`,
  `limsup_projectionConstant_biharmonicSphere_le_sum`,
  `limsup_projectionConstant_biharmonicSphere_le`
* Fixed-degree uniform boundedness remark (lines 2152–2159):
  `isCoboundedUnder_projectionConstant_bihomogeneousSphere`,
  `exists_projectionConstant_bihomogeneousSphere_le`,
  `exists_projectionConstant_bihomogeneousSphere_le_right`,
  `isBoundedUnder_projectionConstant_bihomogeneousSphere`,
  `isCoboundedUnder_projectionConstant_biharmonicSphere`,
  `exists_projectionConstant_biharmonicSphere_le`,
  `exists_projectionConstant_biharmonicSphere_le_right`,
  `isBoundedUnder_projectionConstant_biharmonicSphere`
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2411_12579

/-! ### Section 1: Shared Jacobi-integral, Gamma-asymptotic, and `limsup` helpers -/

section UpperBoundHelpers

private lemma gamma_nat_pos {m : ℕ} (hm : 0 < m) : 0 < Real.Gamma (m : ℝ) :=
  Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hm)

private lemma gamma_nat_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ Real.Gamma (m : ℝ) :=
  (gamma_nat_pos hm).le

private lemma gamma_nat_ne_zero {m : ℕ} (hm : 0 < m) : Real.Gamma (m : ℝ) ≠ 0 :=
  (gamma_nat_pos hm).ne'

private lemma neg_one_lt_div_two (b : ℕ) : (-1 : ℝ) < (b : ℝ) / 2 := by
  linarith [Nat.cast_nonneg (α := ℝ) b]

private lemma natAbs_sub_add_min (p q : ℕ) :
    Int.natAbs ((p : ℤ) - q) + min p q = max p q := by
  rcases le_total p q with h | h <;>
    [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h]] <;> omega

private lemma gamma_one_add_min_mul_max (p q : ℕ) :
    Real.Gamma ((1 + min p q : ℕ) : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ) =
      Real.Gamma ((1 + p : ℕ) : ℝ) * Real.Gamma ((1 + q : ℕ) : ℝ) := by
  rcases le_total p q with h | h <;>
    [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h, mul_comm]]

private lemma intervalIntegrable_sum_zero_one {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [intervalIntegral.integral_add ha_int hs_int, hs_eq]⟩

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun p ↦ ∑ i ∈ s, f i p) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_jacobiPoly_le_sum_integral_one_sub {n : ℕ} (hn : 2 ≤ n) (k b d : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) *
        |(Polynomial.jacobiPoly ℝ (k : ℝ) (b : ℝ) d).eval (2 * t - 1)| ≤
      (Real.Gamma ((k + d + 1 : ℕ) : ℝ) /
          (Real.Gamma ((1 + d : ℕ) : ℝ) * Real.Gamma ((k + b + d + 1 : ℕ) : ℝ))) *
        ∑ m ∈ Finset.range (d + 1), (d.choose m : ℝ) *
          (Real.Gamma ((k + b + d + m + 1 : ℕ) : ℝ) / Real.Gamma ((k + m + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + m - 2) * t ^ ((b : ℝ) / 2) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkbd : (0 : ℝ) < (k : ℝ) + (b : ℝ) + (d : ℝ) + 1 := by positivity
  have hr := neg_one_lt_div_two b
  let c0 : ℝ := Real.Gamma ((k + d + 1 : ℕ) : ℝ) /
    (Real.Gamma ((1 + d : ℕ) : ℝ) * Real.Gamma ((k + b + d + 1 : ℕ) : ℝ))
  let cm : ℕ → ℝ := fun m ↦ (d.choose m : ℝ) *
    (Real.Gamma ((k + b + d + m + 1 : ℕ) : ℝ) / Real.Gamma ((k + m + 1 : ℕ) : ℝ))
  have hc0_nn : 0 ≤ c0 := div_nonneg (gamma_nat_nonneg (by omega))
    (mul_nonneg (gamma_nat_nonneg (by omega)) (gamma_nat_nonneg (by omega)))
  have hcm_nn : ∀ m : ℕ, 0 ≤ cm m := fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (gamma_nat_nonneg (by omega)) (gamma_nat_nonneg (by omega)))
  have hdfac : (d.factorial : ℝ) = Real.Gamma ((1 + d : ℕ) : ℝ) := by
    rw [show 1 + d = d + 1 by omega, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) *
      |(Polynomial.jacobiPoly ℝ (k : ℝ) (b : ℝ) d).eval (2 * t - 1)|) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (n - 2) *
        |(Polynomial.jacobiPoly ℝ (k : ℝ) (b : ℝ) d).eval (2 * t - 1)|) (uIcc 0 1) :=
      ((continuous_const.sub continuous_id).pow (n - 2)).mul
        (continuous_abs.comp ((Polynomial.jacobiPoly ℝ (k : ℝ) (b : ℝ) d).continuous.comp
          ((continuous_const.mul continuous_id).sub continuous_const))) |>.continuousOn
    exact ((intervalIntegral.intervalIntegrable_rpow' hr).continuousOn_mul hcont).congr
      fun _ _ ↦ by ring
  obtain ⟨hint_sum, hsum_eq⟩ := intervalIntegrable_sum_zero_one (Finset.range (d + 1))
    (fun m t ↦ cm m * ((1 - t) ^ (n + m - 2) * t ^ ((b : ℝ) / 2))) fun m _ ↦
      (intervalIntegrable_one_sub_pow_mul_rpow (n + m - 2) hr).const_mul (cm m)
  refine (intervalIntegral.integral_mono_on zero_le_one hint_lhs (hint_sum.const_mul c0)
    fun t ht ↦ ?_).trans_eq ?_
  · have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hw_nn : 0 ≤ (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) :=
      mul_nonneg (pow_nonneg ht1 _) (Real.rpow_nonneg ht.1 _)
    rw [jacobiPoly_eq_sum_gamma hk hkbd (2 * t - 1), hdfac,
      show (k : ℝ) + (d : ℝ) + 1 = ((k + d + 1 : ℕ) : ℝ) by push_cast; ring,
      show (k : ℝ) + (b : ℝ) + (d : ℝ) + 1 = ((k + b + d + 1 : ℕ) : ℝ) by push_cast; ring]
    change (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * |c0 * _| ≤ _
    rw [abs_mul, abs_of_nonneg hc0_nn]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun m ↦ cm m * (1 - t) ^ m)
        fun m _ ↦ ?_)) hc0_nn) hw_nn).trans_eq ?_
    · rw [show (k : ℝ) + (b : ℝ) + (d : ℝ) + (m : ℝ) + 1 = ((k + b + d + m + 1 : ℕ) : ℝ) by
            push_cast; ring,
        show (k : ℝ) + (m : ℝ) + 1 = ((k + m + 1 : ℕ) : ℝ) by push_cast; ring,
        show (2 * t - 1 - 1) / 2 = -(1 - t) by ring]
      change |cm m * (-(1 - t)) ^ m| ≤ cm m * (1 - t) ^ m
      rw [abs_mul, abs_of_nonneg (hcm_nn m), abs_pow, abs_neg, abs_of_nonneg ht1]
    · rw [← mul_assoc, mul_comm ((1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2)) c0, mul_assoc,
        Finset.mul_sum]
      refine congrArg (c0 * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [show (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * (cm m * (1 - t) ^ m) =
          cm m * ((1 - t) ^ (n - 2) * (1 - t) ^ m * t ^ ((b : ℝ) / 2)) by ring,
        ← pow_add, show n - 2 + m = n + m - 2 by omega]
  · rw [intervalIntegral.integral_const_mul, hsum_eq]
    exact congrArg (c0 * ·) (Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _)

private lemma tendsto_gamma_upper_ratio {n : ℕ} (hn : 2 ≤ n) (q m : ℕ) :
    Tendsto (fun p : ℕ ↦
      (Real.Gamma ((n + m + p : ℕ) : ℝ) / Real.Gamma ((1 + p : ℕ) : ℝ)) *
        (Real.Gamma (((p - q : ℕ) : ℝ) / 2 + 1) /
          Real.Gamma ((n + m : ℝ) + ((p - q : ℕ) : ℝ) / 2)))
      atTop (𝓝 ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ m)) := by
  let a1 : ℝ := ((n + m : ℕ) : ℝ)
  let a2 : ℝ := 1 - (q : ℝ) / 2
  let b2 : ℝ := ((n + m : ℕ) : ℝ) - (q : ℝ) / 2
  have hprod := (tendsto_gamma_nat_add_div_gamma_nat_add_mul_rpow a1 1).mul
    (tendsto_gamma_half_ratio a2 b2)
  rw [one_mul, show b2 - a2 = ((n + m - 1 : ℕ) : ℝ) by
      dsimp only [a2, b2]; rw [Nat.cast_sub (by omega : 1 ≤ n + m)]; push_cast; ring,
    Real.rpow_natCast, show n + m - 1 = (n - 1) + m by omega, pow_add] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 q)] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (le_max_left 1 q).trans hp
  have hpq : q ≤ p := (le_max_right 1 q).trans hp
  have hrpow : (p : ℝ) ^ (a1 - 1) * (p : ℝ) ^ (a2 - b2) = 1 := by
    rw [← Real.rpow_add hp0, show a1 - 1 + (a2 - b2) = 0 by dsimp only [a1, a2, b2]; ring,
      Real.rpow_zero]
  rw [show ((n + m + p : ℕ) : ℝ) = (p : ℝ) + a1 by dsimp only [a1]; push_cast; ring,
    show ((1 + p : ℕ) : ℝ) = (p : ℝ) + 1 by push_cast; ring,
    show ((p - q : ℕ) : ℝ) / 2 + 1 = (p : ℝ) / 2 + a2 by
      dsimp only [a2]; rw [Nat.cast_sub hpq]; ring,
    show (n + m : ℝ) + ((p - q : ℕ) : ℝ) / 2 = (p : ℝ) / 2 + b2 by
      dsimp only [b2]; rw [Nat.cast_sub hpq]; push_cast; ring,
    div_mul_div_comm, mul_mul_mul_comm (Real.Gamma ((p : ℝ) + 1)), hrpow, mul_one,
    ← div_mul_div_comm]

private lemma tendsto_one_add_mul_inv (c : ℝ) :
    Tendsto (fun p : ℕ ↦ 1 + c * (p : ℝ)⁻¹) atTop (𝓝 1) := by
  have h : Tendsto (fun p : ℕ ↦ (1 : ℝ) + c * (p : ℝ)⁻¹) atTop (𝓝 (1 + c * 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop))
  rwa [mul_zero, add_zero] at h

private lemma tendsto_gamma_biharmonic_upper_ratio {n : ℕ} (hn : 2 ≤ n) (q m : ℕ) :
    Tendsto (fun p : ℕ ↦ ((n + p + q - 1 : ℕ) : ℝ) *
      (Real.Gamma ((n - 1 + m + p : ℕ) : ℝ) / Real.Gamma ((1 + p : ℕ) : ℝ)) *
      (Real.Gamma (((p - q : ℕ) : ℝ) / 2 + 1) /
        Real.Gamma ((n + m : ℝ) + ((p - q : ℕ) : ℝ) / 2)))
      atTop (𝓝 ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ m)) := by
  have hlin : Tendsto (fun p : ℕ ↦ ((n + p + q - 1 : ℕ) : ℝ) / ((n - 1 + m + p : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have hdiv := (tendsto_one_add_mul_inv ((n + q - 1 : ℕ) : ℝ)).div
      (tendsto_one_add_mul_inv ((n - 1 + m : ℕ) : ℝ)) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd0 : (p : ℝ) + ((n - 1 + m : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [Pi.div_apply]
    rw [show n + p + q - 1 = p + (n + q - 1) by omega,
      show n - 1 + m + p = p + (n - 1 + m) by omega, Nat.cast_add p, Nat.cast_add p]
    field_simp [hp0, hd0]
  have hprod := hlin.mul (tendsto_gamma_upper_ratio hn q m)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p _
  have hpos : ((n - 1 + m + p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG : Real.Gamma ((n + m + p : ℕ) : ℝ) =
      ((n - 1 + m + p : ℕ) : ℝ) * Real.Gamma ((n - 1 + m + p : ℕ) : ℝ) := by
    rw [show n + m + p = (n - 1 + m + p) + 1 by omega, Nat.cast_add, Nat.cast_one]
    exact Real.Gamma_add_one hpos
  rw [hG]; field_simp [hpos]

private lemma exists_le_and_limsup_le_of_eventually_le_tendsto {u v : ℕ → ℝ} {L : ℝ} {q : ℕ}
    (hu0 : ∀ p, 0 ≤ u p) (huv : ∀ p, q ≤ p → u p ≤ v p) (hv : Tendsto v atTop (𝓝 L)) :
    (∃ γ : ℝ, ∀ p : ℕ, u p ≤ γ) ∧ Filter.limsup u atTop ≤ L := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds (lt_add_one L)))
  let M := max N q
  refine ⟨⟨max (∑ k ∈ Finset.range M, u k) (L + 1), fun p ↦ ?_⟩, ?_⟩
  · rcases lt_or_ge p M with hp | hp
    · exact (Finset.single_le_sum (fun k _ ↦ hu0 k) (Finset.mem_range.mpr hp)).trans
        (le_max_left _ _)
    · exact ((huv p ((le_max_right N q).trans hp)).trans
        (hN p ((le_max_left N q).trans hp)).le).trans (le_max_right _ _)
  · have h_ev : ∀ᶠ p in atTop, u p ≤ v p := by
      filter_upwards [eventually_ge_atTop q] with p hp using huv p hp
    have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_le atTop hu0
    have hv_bdd : IsBoundedUnder (· ≤ ·) atTop v := hv.isBoundedUnder_le
    exact (limsup_le_limsup h_ev hu_cobdd hv_bdd).trans_eq hv.limsup_eq

private lemma sum_choose_mul_two_pow (q : ℕ) :
    ∑ m ∈ Finset.range (q + 1), (q.choose m : ℝ) * (2 : ℝ) ^ m = (3 : ℝ) ^ q := by
  have h := add_pow (2 : ℝ) 1 q
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans h.symm

private lemma gamma_add_div_gamma_mul_gamma_eq_choose (k q : ℕ) :
    Real.Gamma ((k + 1 + q : ℕ) : ℝ) /
        (Real.Gamma ((k + 1 : ℕ) : ℝ) * Real.Gamma ((1 + q : ℕ) : ℝ)) =
      ((k + q).choose q : ℝ) := by
  have h1 : Real.Gamma ((k + 1 + q : ℕ) : ℝ) = ((k + q).factorial : ℝ) := by
    rw [show k + 1 + q = (k + q) + 1 by omega, Nat.cast_add, Nat.cast_one,
      Real.Gamma_nat_eq_factorial]
  have h2 : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k.factorial : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have h3 : Real.Gamma ((1 + q : ℕ) : ℝ) = (q.factorial : ℝ) := by
    rw [show 1 + q = q + 1 by omega, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hch : ((k + q).choose q : ℝ) * (k.factorial : ℝ) * (q.factorial : ℝ) =
      ((k + q).factorial : ℝ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k q
  rw [h1, h2, h3, div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr q.factorial_ne_zero))]
  linarith

end UpperBoundHelpers

/-! ### Section 2: Upper estimates and `limsup` bounds for bihomogeneous spherical polynomials -/

section BihomogeneousUpperBounds

/-- **Sharp `(1 - t)` weighted integral upper bound for bihomogeneous spherical polynomials**:
for `n ≥ 2` and `p, q : ℕ`, `λ(𝔓_{p, q}(S^{2n-1}))` is at most
`(Γ(n + min p q) / (Γ(n - 1) Γ(1 + p) Γ(1 + q)))` times
`∑_{m = 0}^{min p q} ((min p q).choose m) (Γ(n + m + max p q) / Γ(n + m))`
`∫_0^1 (1 - t)^(n + m - 2) t^(|p - q| / 2) dt`. -/
theorem projectionConstant_bihomogeneousSphere_le_sum_integral_one_sub {n : ℕ} (hn : 2 ≤ n)
    (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal ≤
      (1 / Real.Gamma ((n - 1 : ℕ) : ℝ)) *
        (Real.Gamma ((n + min p q : ℕ) : ℝ) /
          (Real.Gamma ((1 + p : ℕ) : ℝ) * Real.Gamma ((1 + q : ℕ) : ℝ))) *
        ∑ m ∈ Finset.range (min p q + 1), ((min p q).choose m : ℝ) *
          (Real.Gamma ((n + m + max p q : ℕ) : ℝ) / Real.Gamma ((n + m : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + m - 2) * t ^ ((Int.natAbs ((p : ℤ) - q) : ℝ) / 2) := by
  let b := Int.natAbs ((p : ℤ) - q)
  have hbd : b + min p q = max p q := natAbs_sub_add_min p q
  have hpre_nn : 0 ≤ Real.Gamma ((n + max p q : ℕ) : ℝ) /
      (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ)) :=
    div_nonneg (gamma_nat_nonneg (by omega))
      (mul_nonneg (gamma_nat_nonneg (by omega)) (gamma_nat_nonneg (by omega)))
  rw [projectionConstant_bihomogeneousSphere_eq_integral_zero_one hn p q]
  refine (mul_le_mul_of_nonneg_left
    (integral_jacobiPoly_le_sum_integral_one_sub hn (n - 1) b (min p q)) hpre_nn).trans_eq ?_
  rw [show n - 1 + min p q + 1 = n + min p q by omega,
    show n - 1 + b + min p q + 1 = n + max p q by omega, ← mul_assoc]
  congr 1
  · rw [div_mul_div_comm]
    conv_rhs => rw [div_mul_div_comm, one_mul]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (gamma_nat_ne_zero (by omega))
        (gamma_nat_ne_zero (by omega))) (mul_ne_zero (gamma_nat_ne_zero (by omega))
        (gamma_nat_ne_zero (by omega))))
        (mul_ne_zero (gamma_nat_ne_zero (by omega))
          (mul_ne_zero (gamma_nat_ne_zero (by omega)) (gamma_nat_ne_zero (by omega))))]
    linear_combination Real.Gamma ((n + max p q : ℕ) : ℝ) *
      Real.Gamma ((n + min p q : ℕ) : ℝ) * Real.Gamma ((n - 1 : ℕ) : ℝ) *
      (gamma_one_add_min_mul_max p q).symm
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show n - 1 + b + min p q + m + 1 = n + m + max p q by omega,
      show n - 1 + m + 1 = n + m by omega]

/-- **Comparison `(1 + t)` weighted integral upper bound for bihomogeneous spherical
polynomials**: for `n ≥ 2` and `p, q : ℕ`, `λ(𝔓_{p, q}(S^{2n-1}))` is at most
`(Γ(n + min p q) / (Γ(n - 1) Γ(1 + p) Γ(1 + q)))` times
`∑_{m = 0}^{min p q} ((min p q).choose m) (Γ(n + m + max p q) / Γ(n + m))`
`∫_0^1 (1 + t)^(n + m - 2) t^(|p - q| / 2) dt`. -/
theorem projectionConstant_bihomogeneousSphere_le_sum_integral {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal ≤
      (1 / Real.Gamma ((n - 1 : ℕ) : ℝ)) *
        (Real.Gamma ((n + min p q : ℕ) : ℝ) /
          (Real.Gamma ((1 + p : ℕ) : ℝ) * Real.Gamma ((1 + q : ℕ) : ℝ))) *
        ∑ m ∈ Finset.range (min p q + 1), ((min p q).choose m : ℝ) *
          (Real.Gamma ((n + m + max p q : ℕ) : ℝ) / Real.Gamma ((n + m : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 + t) ^ (n + m - 2) * t ^ ((Int.natAbs ((p : ℤ) - q) : ℝ) / 2) := by
  refine (projectionConstant_bihomogeneousSphere_le_sum_integral_one_sub hn p q).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_)
    (mul_nonneg (div_nonneg zero_le_one (gamma_nat_nonneg (by omega)))
      (div_nonneg (gamma_nat_nonneg (by omega))
        (mul_nonneg (gamma_nat_nonneg (by omega)) (gamma_nat_nonneg (by omega)))))
  exact mul_le_mul_of_nonneg_left
    (integral_one_sub_pow_mul_rpow_le_one_add (n + m - 2) (neg_one_lt_div_two _))
    (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (gamma_nat_nonneg (by omega)) (gamma_nat_nonneg (by omega))))

/-- **Closed Gamma-ratio finite-sum upper bound for bihomogeneous spherical polynomials** (`q ≤ p`):
for `n ≥ 2` and `q ≤ p`, `λ(𝔓_{p, q}(S^{2n-1}))` is bounded above by
`(1 / Γ(n - 1)) * (Γ(n + q) / Γ(1 + q))` times
`∑_{m = 0}^q (q.choose m) (Γ(n + m - 1) / Γ(n + m)) (Γ(n + m + p) / Γ(1 + p))`
`(Γ((p - q) / 2 + 1) / Γ(n + m + (p - q) / 2))`. -/
theorem projectionConstant_bihomogeneousSphere_le_sum_gamma {n : ℕ} (hn : 2 ≤ n) {p q : ℕ}
    (hpq : q ≤ p) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal ≤
      (1 / Real.Gamma ((n - 1 : ℕ) : ℝ)) *
        (Real.Gamma ((n + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (q + 1),
          (q.choose m : ℝ) *
            (Real.Gamma ((n + m - 1 : ℕ) : ℝ) / Real.Gamma ((n + m : ℕ) : ℝ)) *
            (Real.Gamma ((n + m + p : ℕ) : ℝ) / Real.Gamma ((1 + p : ℕ) : ℝ)) *
            (Real.Gamma (((p - q : ℕ) : ℝ) / 2 + 1) /
              Real.Gamma ((n + m : ℝ) + ((p - q : ℕ) : ℝ) / 2)) := by
  refine (projectionConstant_bihomogeneousSphere_le_sum_integral_one_sub hn p q).trans_eq ?_
  rw [min_eq_right hpq, max_eq_left hpq, show Int.natAbs ((p : ℤ) - q) = p - q by omega,
    show (1 / Real.Gamma ((n - 1 : ℕ) : ℝ)) *
        (Real.Gamma ((n + q : ℕ) : ℝ) /
          (Real.Gamma ((1 + p : ℕ) : ℝ) * Real.Gamma ((1 + q : ℕ) : ℝ))) =
      (1 / Real.Gamma ((n - 1 : ℕ) : ℝ)) *
        (Real.Gamma ((n + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        (Real.Gamma ((1 + p : ℕ) : ℝ))⁻¹ by ring,
    mul_assoc _ (Real.Gamma ((1 + p : ℕ) : ℝ))⁻¹, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [integral_one_sub_pow_mul_rpow_eq_gamma (n + m - 2) (neg_one_lt_div_two _),
    show ((n + m - 2 : ℕ) : ℝ) + 1 = ((n + m - 1 : ℕ) : ℝ) by
      exact_mod_cast (by omega : (n + m - 2) + 1 = n + m - 1),
    show ((n + m - 2 : ℕ) : ℝ) + ((p - q : ℕ) : ℝ) / 2 + 2 =
        (n + m : ℝ) + ((p - q : ℕ) : ℝ) / 2 by
      rw [Nat.cast_sub (by omega : 2 ≤ n + m)]; push_cast; ring]
  ring

private lemma exists_le_and_limsup_bihomogeneousSphere {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (∃ γ : ℝ, ∀ p : ℕ,
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal ≤ γ) ∧
    Filter.limsup (fun p : ℕ ↦ (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal) atTop ≤
      (2 : ℝ) ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) : ℝ) *
        (Real.Gamma ((n + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (q + 1), (q.choose m : ℝ) * ((2 : ℝ) ^ m / ((n + m - 1 : ℕ) : ℝ)) := by
  let c : ℝ := (1 / Real.Gamma ((n - 1 : ℕ) : ℝ)) *
    (Real.Gamma ((n + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ))
  have hmul := (tendsto_sum_atTop (Finset.range (q + 1)) fun m _ ↦
    (tendsto_gamma_upper_ratio hn q m).const_mul ((q.choose m : ℝ) *
      (Real.Gamma ((n + m - 1 : ℕ) : ℝ) / Real.Gamma ((n + m : ℕ) : ℝ)))).const_mul c
  have hlim_eq : c * ∑ m ∈ Finset.range (q + 1),
      (q.choose m : ℝ) * (Real.Gamma ((n + m - 1 : ℕ) : ℝ) / Real.Gamma ((n + m : ℕ) : ℝ)) *
        ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ m) =
      (2 : ℝ) ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) : ℝ) *
        (Real.Gamma ((n + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (q + 1), (q.choose m : ℝ) * ((2 : ℝ) ^ m / ((n + m - 1 : ℕ) : ℝ)) := by
    have hterm : ∀ m ∈ Finset.range (q + 1),
        (q.choose m : ℝ) * (Real.Gamma ((n + m - 1 : ℕ) : ℝ) / Real.Gamma ((n + m : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ m) =
        (2 : ℝ) ^ (n - 1) * ((q.choose m : ℝ) * ((2 : ℝ) ^ m / ((n + m - 1 : ℕ) : ℝ))) :=
      fun m _ ↦ by
        have hpos : ((n + m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hG : Real.Gamma ((n + m : ℕ) : ℝ) =
            ((n + m - 1 : ℕ) : ℝ) * Real.Gamma ((n + m - 1 : ℕ) : ℝ) := by
          rw [show n + m = (n + m - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
          exact Real.Gamma_add_one hpos
        rw [hG]; field_simp [hpos, gamma_nat_ne_zero (m := n + m - 1) (by omega)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; dsimp only [c]; ring
  rw [hlim_eq] at hmul
  exact exists_le_and_limsup_le_of_eventually_le_tendsto (fun _ ↦ ENNReal.toReal_nonneg)
    (fun p hpq ↦ (projectionConstant_bihomogeneousSphere_le_sum_gamma hn hpq).trans_eq
      (congrArg (c * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))) hmul

/-- Filter coboundedness from below (`0 ≤ λ`) for `p ↦ λ(𝔓_{p, q}(S^{2n-1}))` along `atTop`. -/
theorem isCoboundedUnder_projectionConstant_bihomogeneousSphere (n q : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal :=
  isCoboundedUnder_le_of_le atTop fun _ ↦ ENNReal.toReal_nonneg

/-- Uniform boundedness in `p : ℕ` of the projection constants `λ(𝔓_{p, q}(S^{2n-1}))` for fixed
`n ≥ 2` and `q : ℕ`. -/
theorem exists_projectionConstant_bihomogeneousSphere_le {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    ∃ γ : ℝ, ∀ p : ℕ,
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal ≤ γ :=
  (exists_le_and_limsup_bihomogeneousSphere hn q).1

/-- Symmetric uniform boundedness in `q : ℕ` of the projection constants `λ(𝔓_{p, q}(S^{2n-1}))`
for fixed `n ≥ 2` and `p : ℕ`. -/
theorem exists_projectionConstant_bihomogeneousSphere_le_right {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    ∃ γ : ℝ, ∀ q : ℕ,
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal ≤ γ := by
  obtain ⟨γ, hγ⟩ := exists_projectionConstant_bihomogeneousSphere_le hn p
  exact ⟨γ, fun q ↦ by rw [projectionConstant_bihomogeneousSphere_comm]; exact hγ q⟩

/-- Filter boundedness from above for `p ↦ λ(𝔓_{p, q}(S^{2n-1}))` along `atTop` (`n ≥ 2`). -/
theorem isBoundedUnder_projectionConstant_bihomogeneousSphere {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal :=
  isBoundedUnder_of (exists_projectionConstant_bihomogeneousSphere_le hn q)

/-- **Asymptotic `limsup` finite-sum upper bound for bihomogeneous spherical polynomials**:
for `n ≥ 2` and `q : ℕ`, `limsup_{p → ∞} λ(𝔓_{p, q}(S^{2n-1}))` is bounded above by
`(2 ^ (n - 1) / Γ(n - 1)) * (Γ(n + q) / Γ(1 + q))` times
`∑_{m = 0}^q (q.choose m) * 2 ^ m / (n + m - 1)`. -/
theorem limsup_projectionConstant_bihomogeneousSphere_le {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    Filter.limsup (fun p : ℕ ↦ (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal) atTop ≤
      (2 : ℝ) ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) : ℝ) *
        (Real.Gamma ((n + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (q + 1), (q.choose m : ℝ) * ((2 : ℝ) ^ m / ((n + m - 1 : ℕ) : ℝ)) :=
  (exists_le_and_limsup_bihomogeneousSphere hn q).2

/-- Binomial-coefficient upper estimate for the asymptotic finite sum bounding
`limsup_{p → ∞} λ(𝔓_{p, q}(S^{2n-1}))` (`n ≥ 2`): the sum is at most
`2 ^ (n - 1) * 3 ^ q * ((n - 1 + q).choose q)`. -/
theorem bihomogeneousUpperAsymptoticSum_le_choose {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (2 : ℝ) ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) : ℝ) *
        (Real.Gamma ((n + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (q + 1), (q.choose m : ℝ) * ((2 : ℝ) ^ m / ((n + m - 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ q * ((n - 1 + q).choose q : ℝ) := by
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le : ∑ m ∈ Finset.range (q + 1),
        (q.choose m : ℝ) * ((2 : ℝ) ^ m / ((n + m - 1 : ℕ) : ℝ)) ≤
      (((n - 1 : ℕ) : ℝ))⁻¹ * (3 : ℝ) ^ q := by
    rw [← sum_choose_mul_two_pow q, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hle : ((n - 1 : ℕ) : ℝ) ≤ ((n + m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hnm1_pos hle)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hsum_le
    (mul_nonneg (div_nonneg (by positivity) (gamma_nat_nonneg (by omega)))
      (div_nonneg (gamma_nat_nonneg (by omega)) (gamma_nat_nonneg (by omega))))).trans_eq ?_
  have hGn : ((n - 1 : ℕ) : ℝ) * Real.Gamma ((n - 1 : ℕ) : ℝ) = Real.Gamma ((n : ℕ) : ℝ) := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega]
    rw [Nat.cast_add, Nat.cast_one]; exact (Real.Gamma_add_one hnm1_pos.ne').symm
  have hch := gamma_add_div_gamma_mul_gamma_eq_choose (n - 1) q
  rw [show n - 1 + 1 = n by omega] at hch
  rw [← hch, ← hGn]
  field_simp [hnm1_pos.ne', gamma_nat_ne_zero (m := n - 1) (by omega),
    gamma_nat_ne_zero (m := 1 + q) (by omega)]

/-- **Closed binomial `limsup` upper bound for bihomogeneous spherical polynomials**:
for `n ≥ 2` and `q : ℕ`,
`limsup_{p → ∞} λ(𝔓_{p, q}(S^{2n-1})) ≤ 2 ^ (n - 1) * 3 ^ q * ((n - 1 + q).choose q)`. -/
theorem limsup_projectionConstant_bihomogeneousSphere_le_choose {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    Filter.limsup (fun p : ℕ ↦ (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal) atTop ≤
      (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ q * ((n - 1 + q).choose q : ℝ) :=
  (limsup_projectionConstant_bihomogeneousSphere_le hn q).trans
    (bihomogeneousUpperAsymptoticSum_le_choose hn q)

private lemma gamma_holomorphic_ratio_le_two_pow :
    ∀ (k p : ℕ), Real.Gamma ((k + 1 + p : ℕ) : ℝ) * Real.Gamma (1 + (p : ℝ) / 2) /
      (Real.Gamma ((1 + p : ℕ) : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + (p : ℝ) / 2)) ≤ (2 : ℝ) ^ k
  | 0, p => by
    simp only [zero_add, pow_zero]
    have h2 : Real.Gamma (((1 : ℕ) : ℝ) + (p : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [Nat.cast_one] at h2 ⊢
    exact le_of_eq (div_self (mul_ne_zero (gamma_nat_ne_zero (by omega)) h2))
  | k + 1, p => by
    have hhalf_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + (p : ℝ) / 2 := by positivity
    have hG1 : Real.Gamma ((k + 1 + 1 + p : ℕ) : ℝ) =
        ((k + 1 + p : ℕ) : ℝ) * Real.Gamma ((k + 1 + p : ℕ) : ℝ) := by
      rw [show k + 1 + 1 + p = (k + 1 + p) + 1 by omega, Nat.cast_add, Nat.cast_one]
      exact Real.Gamma_add_one (Nat.cast_ne_zero.mpr (by omega))
    have hG2 : Real.Gamma (((k + 1 + 1 : ℕ) : ℝ) + (p : ℝ) / 2) =
        (((k + 1 : ℕ) : ℝ) + (p : ℝ) / 2) * Real.Gamma (((k + 1 : ℕ) : ℝ) + (p : ℝ) / 2) := by
      rw [show (((k + 1 + 1 : ℕ) : ℝ) + (p : ℝ) / 2) =
          (((k + 1 : ℕ) : ℝ) + (p : ℝ) / 2) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hhalf_pos.ne'
    have hstep : ((k + 1 + p : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + (p : ℝ) / 2) ≤ 2 := by
      rw [div_le_iff₀ hhalf_pos]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) p]
    rw [hG1, hG2, pow_succ]
    refine le_trans ?_ (mul_le_mul (gamma_holomorphic_ratio_le_two_pow k p) hstep
      (div_nonneg (Nat.cast_nonneg _) hhalf_pos.le) (by positivity))
    rw [div_mul_div_comm]; exact le_of_eq (by congr 1 <;> ring)

/-- **Ryll–Wojtaszczyk upper bound for holomorphic homogeneous spherical polynomials**:
for `n ≥ 2` and every degree `p : ℕ`, `λ(𝔓_{p, 0}(S^{2n-1})) ≤ 2 ^ (n - 1)`. -/
theorem projectionConstant_bihomogeneousSphere_zero_right_le_two_pow {n : ℕ} (hn : 2 ≤ n)
    (p : ℕ) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p 0)).toReal ≤ (2 : ℝ) ^ (n - 1) := by
  rw [(projectionConstant_bihomogeneousSphere_zero_right hn p).2]
  have h := gamma_holomorphic_ratio_le_two_pow (n - 1) p
  rwa [show n - 1 + 1 = n by omega] at h

end BihomogeneousUpperBounds

/-! ### Section 3: Upper estimates and `limsup` bounds for biharmonic spherical harmonics -/

section BiharmonicUpperBounds

/-- **Sharp `(1 - t)` weighted integral upper bound for biharmonic spherical harmonics**:
for `n ≥ 2` and `p, q : ℕ`, `λ(ℋ_{p, q}(S^{2n-1}))` is at most
`((n + p + q - 1) Γ(n - 1 + min p q) / (Γ(n - 1) Γ(1 + p) Γ(1 + q)))` times
`∑_{m = 0}^{min p q} ((min p q).choose m) (Γ(n - 1 + m + max p q) / Γ(n - 1 + m))`
`∫_0^1 (1 - t)^(n + m - 2) t^(|p - q| / 2) dt`. -/
theorem projectionConstant_biharmonicSphere_le_sum_integral_one_sub {n : ℕ} (hn : 2 ≤ n)
    (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal ≤
      (((n + p + q - 1 : ℕ) : ℝ) * Real.Gamma ((n - 1 + min p q : ℕ) : ℝ) /
          (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + p : ℕ) : ℝ) *
            Real.Gamma ((1 + q : ℕ) : ℝ))) *
        ∑ m ∈ Finset.range (min p q + 1), ((min p q).choose m : ℝ) *
          (Real.Gamma ((n - 1 + m + max p q : ℕ) : ℝ) / Real.Gamma ((n - 1 + m : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + m - 2) * t ^ ((Int.natAbs ((p : ℤ) - q) : ℝ) / 2) := by
  let b := Int.natAbs ((p : ℤ) - q)
  have hbd : b + min p q = max p q := natAbs_sub_add_min p q
  have hjac_nn : 0 ≤ jacobiPrefactor p q n := by
    rw [jacobiPrefactor_def]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (gamma_nat_nonneg (by omega)))
      (mul_nonneg (gamma_nat_nonneg (by omega)) (gamma_nat_nonneg (by omega)))
  rw [projectionConstant_biharmonicSphere_eq_integral_zero_one hn p q]
  refine (mul_le_mul_of_nonneg_left
    (integral_jacobiPoly_le_sum_integral_one_sub hn (n - 2) b (min p q)) hjac_nn).trans_eq ?_
  rw [jacobiPrefactor_def, show n - 2 + min p q + 1 = n - 1 + min p q by omega,
    show n - 2 + b + min p q + 1 = n + max p q - 1 by omega, ← mul_assoc]
  congr 1
  · rw [div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (gamma_nat_ne_zero (by omega))
        (gamma_nat_ne_zero (by omega))) (mul_ne_zero (gamma_nat_ne_zero (by omega))
        (gamma_nat_ne_zero (by omega))))
        (mul_ne_zero (mul_ne_zero (gamma_nat_ne_zero (by omega)) (gamma_nat_ne_zero (by omega)))
          (gamma_nat_ne_zero (by omega)))]
    linear_combination ((n + p + q - 1 : ℕ) : ℝ) * Real.Gamma ((n + max p q - 1 : ℕ) : ℝ) *
      Real.Gamma ((n - 1 + min p q : ℕ) : ℝ) * Real.Gamma ((n - 1 : ℕ) : ℝ) *
      (gamma_one_add_min_mul_max p q).symm
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show n - 2 + b + min p q + m + 1 = n - 1 + m + max p q by omega,
      show n - 2 + m + 1 = n - 1 + m by omega]

/-- **Comparison `(1 + t)` weighted integral upper bound for biharmonic spherical harmonics**:
for `n ≥ 2` and `p, q : ℕ`, `λ(ℋ_{p, q}(S^{2n-1}))` is at most
`((n + p + q - 1) Γ(n - 1 + min p q) / (Γ(n - 1) Γ(1 + p) Γ(1 + q)))` times
`∑_{m = 0}^{min p q} ((min p q).choose m) (Γ(n - 1 + m + max p q) / Γ(n - 1 + m))`
`∫_0^1 (1 + t)^(n + m - 2) t^(|p - q| / 2) dt`. -/
theorem projectionConstant_biharmonicSphere_le_sum_integral {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal ≤
      (((n + p + q - 1 : ℕ) : ℝ) * Real.Gamma ((n - 1 + min p q : ℕ) : ℝ) /
          (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + p : ℕ) : ℝ) *
            Real.Gamma ((1 + q : ℕ) : ℝ))) *
        ∑ m ∈ Finset.range (min p q + 1), ((min p q).choose m : ℝ) *
          (Real.Gamma ((n - 1 + m + max p q : ℕ) : ℝ) / Real.Gamma ((n - 1 + m : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, (1 + t) ^ (n + m - 2) * t ^ ((Int.natAbs ((p : ℤ) - q) : ℝ) / 2) := by
  refine (projectionConstant_biharmonicSphere_le_sum_integral_one_sub hn p q).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (gamma_nat_nonneg (by omega)))
      (mul_nonneg (mul_nonneg (gamma_nat_nonneg (by omega)) (gamma_nat_nonneg (by omega)))
        (gamma_nat_nonneg (by omega))))
  exact mul_le_mul_of_nonneg_left
    (integral_one_sub_pow_mul_rpow_le_one_add (n + m - 2) (neg_one_lt_div_two _))
    (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (gamma_nat_nonneg (by omega)) (gamma_nat_nonneg (by omega))))

/-- **Closed Gamma-ratio finite-sum upper bound for biharmonic spherical harmonics** (`q ≤ p`):
for `n ≥ 2` and `q ≤ p`, `λ(ℋ_{p, q}(S^{2n-1}))` is bounded above by
`(Γ(n - 1 + q) / (Γ(n - 1) Γ(1 + q)))` times
`∑_{m = 0}^q (q.choose m) (n + p + q - 1) (Γ(n - 1 + m + p) / Γ(1 + p))`
`(Γ((p - q) / 2 + 1) / Γ(n + m + (p - q) / 2))`. -/
theorem projectionConstant_biharmonicSphere_le_sum_gamma {n : ℕ} (hn : 2 ≤ n) {p q : ℕ}
    (hpq : q ≤ p) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal ≤
      (Real.Gamma ((n - 1 + q : ℕ) : ℝ) /
          (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + q : ℕ) : ℝ))) *
        ∑ m ∈ Finset.range (q + 1),
          (q.choose m : ℝ) * ((n + p + q - 1 : ℕ) : ℝ) *
            (Real.Gamma ((n - 1 + m + p : ℕ) : ℝ) / Real.Gamma ((1 + p : ℕ) : ℝ)) *
            (Real.Gamma (((p - q : ℕ) : ℝ) / 2 + 1) /
              Real.Gamma ((n + m : ℝ) + ((p - q : ℕ) : ℝ) / 2)) := by
  refine (projectionConstant_biharmonicSphere_le_sum_integral_one_sub hn p q).trans_eq ?_
  rw [min_eq_right hpq, max_eq_left hpq, show Int.natAbs ((p : ℤ) - q) = p - q by omega,
    show ((n + p + q - 1 : ℕ) : ℝ) * Real.Gamma ((n - 1 + q : ℕ) : ℝ) /
        (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + p : ℕ) : ℝ) *
          Real.Gamma ((1 + q : ℕ) : ℝ)) =
      (Real.Gamma ((n - 1 + q : ℕ) : ℝ) /
        (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + q : ℕ) : ℝ))) *
        (((n + p + q - 1 : ℕ) : ℝ) / Real.Gamma ((1 + p : ℕ) : ℝ)) by ring,
    mul_assoc, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
  have hGden : Real.Gamma ((n + m : ℝ) + ((p - q : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by
      have : (2 : ℝ) ≤ (n + m : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + m)
      linarith [Nat.cast_nonneg (α := ℝ) (p - q)])).ne'
  rw [integral_one_sub_pow_mul_rpow_eq_gamma (n + m - 2) (neg_one_lt_div_two _),
    show ((n + m - 2 : ℕ) : ℝ) + 1 = ((n - 1 + m : ℕ) : ℝ) by
      exact_mod_cast (by omega : (n + m - 2) + 1 = n - 1 + m),
    show ((n + m - 2 : ℕ) : ℝ) + ((p - q : ℕ) : ℝ) / 2 + 2 =
        (n + m : ℝ) + ((p - q : ℕ) : ℝ) / 2 by
      rw [Nat.cast_sub (by omega : 2 ≤ n + m)]; push_cast; ring]
  field_simp [gamma_nat_ne_zero (m := n - 1 + m) (by omega),
    gamma_nat_ne_zero (m := 1 + p) (by omega), hGden]
  exact mul_div_cancel_right₀ _ (gamma_nat_ne_zero (by omega))

private lemma exists_le_and_limsup_biharmonicSphere {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (∃ γ : ℝ, ∀ p : ℕ,
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal ≤ γ) ∧
    Filter.limsup (fun p : ℕ ↦ (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal) atTop ≤
      (2 : ℝ) ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) : ℝ) *
        (Real.Gamma ((n - 1 + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (q + 1), (q.choose m : ℝ) * (2 : ℝ) ^ m := by
  let c : ℝ := Real.Gamma ((n - 1 + q : ℕ) : ℝ) /
    (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + q : ℕ) : ℝ))
  have hmul := (tendsto_sum_atTop (Finset.range (q + 1)) fun m _ ↦
    (tendsto_gamma_biharmonic_upper_ratio hn q m).const_mul (q.choose m : ℝ)).const_mul c
  have hlim_eq : c * ∑ m ∈ Finset.range (q + 1),
      (q.choose m : ℝ) * ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ m) =
      (2 : ℝ) ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) : ℝ) *
        (Real.Gamma ((n - 1 + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (q + 1), (q.choose m : ℝ) * (2 : ℝ) ^ m := by
    have hterm : ∀ m ∈ Finset.range (q + 1),
        (q.choose m : ℝ) * ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ m) =
          (2 : ℝ) ^ (n - 1) * ((q.choose m : ℝ) * (2 : ℝ) ^ m) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; dsimp only [c]; ring
  rw [hlim_eq] at hmul
  exact exists_le_and_limsup_le_of_eventually_le_tendsto (fun _ ↦ ENNReal.toReal_nonneg)
    (fun p hpq ↦ (projectionConstant_biharmonicSphere_le_sum_gamma hn hpq).trans_eq
      (congrArg (c * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))) hmul

/-- Filter coboundedness from below (`0 ≤ λ`) for `p ↦ λ(ℋ_{p, q}(S^{2n-1}))` along `atTop`. -/
theorem isCoboundedUnder_projectionConstant_biharmonicSphere (n q : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal :=
  isCoboundedUnder_le_of_le atTop fun _ ↦ ENNReal.toReal_nonneg

/-- Uniform boundedness in `p : ℕ` of the projection constants `λ(ℋ_{p, q}(S^{2n-1}))` for fixed
`n ≥ 2` and `q : ℕ`. -/
theorem exists_projectionConstant_biharmonicSphere_le {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    ∃ γ : ℝ, ∀ p : ℕ,
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal ≤ γ :=
  (exists_le_and_limsup_biharmonicSphere hn q).1

/-- Symmetric uniform boundedness in `q : ℕ` of the projection constants `λ(ℋ_{p, q}(S^{2n-1}))`
for fixed `n ≥ 2` and `p : ℕ`. -/
theorem exists_projectionConstant_biharmonicSphere_le_right {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    ∃ γ : ℝ, ∀ q : ℕ,
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal ≤ γ := by
  obtain ⟨γ, hγ⟩ := exists_projectionConstant_biharmonicSphere_le hn p
  exact ⟨γ, fun q ↦ by rw [projectionConstant_biharmonicSphere_comm]; exact hγ q⟩

/-- Filter boundedness from above for `p ↦ λ(ℋ_{p, q}(S^{2n-1}))` along `atTop` (`n ≥ 2`). -/
theorem isBoundedUnder_projectionConstant_biharmonicSphere {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop fun p : ℕ ↦
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal :=
  isBoundedUnder_of (exists_projectionConstant_biharmonicSphere_le hn q)

/-- Exact evaluation of the harmonic upper asymptotic sum: for `n ≥ 2` and `q : ℕ`,
`(2 ^ (n - 1) / Γ(n - 1)) * (Γ(n - 1 + q) / Γ(1 + q)) * ∑_{m = 0}^q (q.choose m) * 2 ^ m`
equals `2 ^ (n - 1) * 3 ^ q * ((n - 2 + q).choose q)`. -/
theorem biharmonicUpperAsymptoticSum_eq_choose {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (2 : ℝ) ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) : ℝ) *
        (Real.Gamma ((n - 1 + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (q + 1), (q.choose m : ℝ) * (2 : ℝ) ^ m =
      (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ q * ((n - 2 + q).choose q : ℝ) := by
  rw [sum_choose_mul_two_pow q]
  have hch := gamma_add_div_gamma_mul_gamma_eq_choose (n - 2) q
  rw [show n - 2 + 1 = n - 1 by omega] at hch
  rw [← hch]; ring

/-- **Asymptotic `limsup` finite-sum upper bound for biharmonic spherical harmonics**:
for `n ≥ 2` and `q : ℕ`, `limsup_{p → ∞} λ(ℋ_{p, q}(S^{2n-1}))` is at most
`(2 ^ (n - 1) / Γ(n - 1)) * (Γ(n - 1 + q) / Γ(1 + q)) * ∑_{m = 0}^q (q.choose m) * 2 ^ m`. -/
theorem limsup_projectionConstant_biharmonicSphere_le_sum {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    Filter.limsup (fun p : ℕ ↦ (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal) atTop ≤
      (2 : ℝ) ^ (n - 1) / Real.Gamma ((n - 1 : ℕ) : ℝ) *
        (Real.Gamma ((n - 1 + q : ℕ) : ℝ) / Real.Gamma ((1 + q : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (q + 1), (q.choose m : ℝ) * (2 : ℝ) ^ m :=
  (exists_le_and_limsup_biharmonicSphere hn q).2

/-- **Closed binomial `limsup` upper bound for biharmonic spherical harmonics**:
for `n ≥ 2` and `q : ℕ`,
`limsup_{p → ∞} λ(ℋ_{p, q}(S^{2n-1})) ≤ 2 ^ (n - 1) * 3 ^ q * ((n - 2 + q).choose q)`. -/
theorem limsup_projectionConstant_biharmonicSphere_le {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    Filter.limsup (fun p : ℕ ↦ (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal) atTop ≤
      (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ q * ((n - 2 + q).choose q : ℝ) :=
  (limsup_projectionConstant_biharmonicSphere_le_sum hn q).trans_eq
    (biharmonicUpperAsymptoticSum_eq_choose hn q)

end BiharmonicUpperBounds

end Papers.arxiv_2411_12579

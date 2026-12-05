module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.Algorithms

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration

/-!
# Uniform-in-`N` Moments and Increment Bounds for `tIPLAu`

Uniform-in-`(N, n, lam)` `L²`, `L^{2q}` (`1 ≤ q ≤ 2(ℓ + 1)`), and `L⁴` increment bounds for
`tIplaURescaleIter` and `tIplaURescaleInterp` (`arXiv:2403.19587`, App. A.2, `Lemmas 2–4`,
ll. 893–1119, 1185–1202).

## Main declarations

* `norm_sq_tIplaURescaleDrift_le`, `inner_tIplaURescaleDrift_le`,
  `norm_sq_add_tIplaURescaleDrift_le`, `lemma2_tIPLAu_sq_moment_add`, `lemma2_tIPLAu_sq_moment`.
* `tIplaURpowConst`, `tIplaURpowConst_nonneg`, `lemma3_tIPLAu_rpow_moment`,
  `lemma3_tIPLAu_four_add_moment`, `tIplaUFourellConst`, `tIplaUFourellConst_nonneg`,
  `lemma3_tIPLAu_four_ell_moment`.
* `tIplaUIncrConst`, `tIplaUIncrConst_nonneg`, `tIplaURescaleInterp_sub_floor_eq`,
  `lemma4_tIPLAu_increment_l4`, `integrable_tIplaURescaleInterp_sub_floor_pow_four`,
  `integral_tIplaURescaleInterp_sub_floor_pow_four_le`, `tIplaUInterpFourEllConst`,
  `tIplaUInterpFourEllConst_nonneg`, `integrable_tIplaURescaleInterp_rpow_four_ell`,
  `integral_tIplaURescaleInterp_rpow_four_ell_le`, `memLp_tIplaURescaleInterp`.

## Formalization Notes

* App. A.2 (`\label{lemma2}`, l. 932) restricts `q ∈ [2, 2ℓ + 1) ∩ ℕ`, whereas Proposition 5
  (l. 1186) uses `2q = 4(ℓ + 1)`. `lemma3_tIPLAu_rpow_moment` proves all real `1 ≤ q ≤ 2(ℓ + 1)`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real
namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

/-! ### Part 1: Real-exponent Hilbert, convex contraction, Young, and measure helpers -/

section Helpers

private lemma sq_rpow {x r : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ r = x ^ (2 * r) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num

private lemma rpow_sq {x r : ℝ} (hx : 0 ≤ x) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_natCast (x ^ r) 2, ← Real.rpow_mul hx]; congr 1; push_cast; ring

private lemma rpow_le_one_add_rpow {x r s : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hrs : r ≤ s) :
    x ^ r ≤ 1 + x ^ s := by
  rcases le_or_gt x 1 with h1 | h1
  · exact (Real.rpow_le_one hx h1 hr).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx s))
  · exact (Real.rpow_le_rpow_of_exponent_le h1.le hrs).trans (le_add_of_nonneg_left zero_le_one)

private lemma rpow_one_sub_add_le {α a β q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hq : 1 ≤ q) :
    ((1 - α) * a + β) ^ q ≤ (1 - α) * a ^ q + (2 / α) ^ (q - 1) * β ^ q := by
  let t : ℝ := 1 - α / 2; have ht : 0 < t := by dsimp [t]; linarith
  have hs : 0 < 1 - t := by dsimp [t]; linarith
  have hr0 : 0 ≤ (1 - α) / t := div_nonneg (sub_nonneg.mpr hα1) ht.le
  have hr1 : (1 - α) / t ≤ 1 := (div_le_one ht).mpr (by dsimp [t]; linarith)
  have hc := (convexOn_rpow hq).2 (mul_nonneg hr0 ha) (div_nonneg hβ hs.le)
    ht.le hs.le (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul] at hc
  rw [show t * ((1 - α) / t * a) + (1 - t) * (β / (1 - t)) = (1 - α) * a + β by
    field_simp [ht.ne', hs.ne']] at hc
  have hp : ((1 - α) / t) ^ q ≤ (1 - α) / t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 zero_le_one hq
  have h1 : t * (((1 - α) / t) * a) ^ q ≤ (1 - α) * a ^ q := by
    rw [Real.mul_rpow hr0 ha, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hp ht.le).trans_eq (by field_simp [ht.ne'])) (by positivity)
  have h2 : (1 - t) * (β / (1 - t)) ^ q = (2 / α) ^ (q - 1) * β ^ q := by
    rw [Real.div_rpow hβ hs.le, show (1 - t) * (β ^ q / (1 - t) ^ q) =
        ((1 - t) ^ (1 : ℝ) / (1 - t) ^ q) * β ^ q by rw [Real.rpow_one]; ring,
      ← Real.rpow_sub hs, show (1 : ℝ) - q = -(q - 1) by ring, Real.rpow_neg hs.le,
      ← Real.inv_rpow hs.le, show (1 - t)⁻¹ = 2 / α by dsimp [t]; ring]
  exact hc.trans (by linarith)

private lemma rpow_sub_one_div_mul_le {q δ a b : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((q - 1) / q) * b ≤ (1 - 1 / q) * δ * a + (1 / q) * δ ^ (-(q - 1)) * b ^ q := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have h1q : 1 - 1 / q = (q - 1) / q := by field_simp [hq0]
  have hgm := Real.geom_mean_le_arith_mean2_weighted (h1q ▸ by positivity : 0 ≤ 1 - 1 / q)
    (by positivity : 0 ≤ 1 / q) (mul_nonneg hδ.le ha)
    (mul_nonneg (Real.rpow_nonneg hδ.le (-(q - 1))) (Real.rpow_nonneg hb q))
    (by ring : (1 - 1 / q) + 1 / q = 1)
  rw [Real.mul_rpow hδ.le ha, Real.mul_rpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hb q),
    ← Real.rpow_mul hδ.le, ← Real.rpow_mul hb, show q * (1 / q) = 1 by field_simp [hq0],
    Real.rpow_one, h1q] at hgm
  have hδp : δ ^ ((q - 1) / q) * δ ^ (-(q - 1) * (1 / q)) = 1 := by
    rw [← Real.rpow_add hδ, show (q - 1) / q + -(q - 1) * (1 / q) = 0 by field_simp [hq0]; ring,
      Real.rpow_zero]
  rw [show (δ ^ ((q - 1) / q) * a ^ ((q - 1) / q)) * (δ ^ (-(q - 1) * (1 / q)) * b) =
    a ^ ((q - 1) / q) * b by linear_combination (a ^ ((q - 1) / q) * b) * hδp] at hgm
  exact hgm.trans_eq (by rw [← h1q]; ring)

private lemma deriv_le_on_Icc {f f' g G : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hG : ∀ t, HasDerivAt G (g t) t) (hbd : ∀ t ∈ Icc (0 : ℝ) 1, f' t ≤ g t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t - f 0 ≤ G t - G 0 := by
  have hh s : HasDerivAt (fun x ↦ f x - G x) (f' s - g s) s := (hf s).sub (hG s)
  have h0 := (antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun s ↦ (hh s).continuousAt).continuousOn
    (fun s _ ↦ (hh s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hh s).deriv, sub_nonpos]; exact hbd s (interior_subset hs)) ⟨le_rfl, zero_le_one⟩ ht ht.1
  dsimp at h0; linarith

private lemma hilbert_add_rpow_eps_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) (Δ G : H) :
    (‖Δ + G‖ ^ 2 + ε) ^ q ≤ (‖Δ‖ ^ 2 + ε) ^ q + 2 * q * (‖Δ‖ ^ 2 + ε) ^ (q - 1) * ⟪Δ, G⟫_ℝ +
      q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) *
        ((‖Δ‖ ^ 2 + ε) ^ (q - 1) * ‖G‖ ^ 2 + ‖G‖ ^ (2 * q)) := by
  have hq1p : 0 < q - 1 := by linarith
  have h2q1 : 0 < 2 * q - 1 := by linarith
  let u t : ℝ := ‖Δ‖ ^ 2 + 2 * ⟪Δ, G⟫_ℝ * t + ‖G‖ ^ 2 * t ^ 2 + ε
  let u' t : ℝ := 2 * ⟪Δ, G⟫_ℝ + 2 * ‖G‖ ^ 2 * t
  let ψ t : ℝ := (u t) ^ q; let ψ' t : ℝ := q * (u t) ^ (q - 1) * u' t
  let ψ'' t : ℝ := q * (q - 1) * (u t) ^ (q - 2) * (u' t) ^ 2 + q * (u t) ^ (q - 1) * (2 * ‖G‖ ^ 2)
  let M := 2 * q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) *
    ((‖Δ‖ ^ 2 + ε) ^ (q - 1) * ‖G‖ ^ 2 + ‖G‖ ^ (2 * q))
  have hu_eq t : u t = ‖Δ + t • G‖ ^ 2 + ε := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [u]; ring
  have hu_pos t : 0 < u t := by rw [hu_eq t]; positivity
  have hu_d t : HasDerivAt u (u' t) t :=
    ((((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul _)).add
      ((hasDerivAt_pow 2 t).const_mul _)).add (hasDerivAt_const t ε)).congr_deriv
      (by dsimp [u']; ring)
  have hu'_d t : HasDerivAt u' (2 * ‖G‖ ^ 2) t :=
    ((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul _)).congr_deriv (by simp)
  have hψ_d t : HasDerivAt ψ (ψ' t) t :=
    ((hu_d t).rpow_const (p := q) (Or.inl (hu_pos t).ne')).congr_deriv (by dsimp [ψ']; ring)
  have hψ'_d t : HasDerivAt ψ' (ψ'' t) t :=
    ((((hu_d t).rpow_const (p := q - 1) (Or.inl (hu_pos t).ne')).const_mul q).mul
      (hu'_d t)).congr_deriv (by dsimp [ψ'']; rw [show q - 1 - 1 = q - 2 by ring]; ring)
  have hψ''_le : ∀ t ∈ Icc (0 : ℝ) 1, ψ'' t ≤ M := fun t ht ↦ by
    have hu'_sq : (u' t) ^ 2 ≤ 4 * u t * ‖G‖ ^ 2 := by
      have hu'e : u' t = 2 * ⟪Δ + t • G, G⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; dsimp [u']; ring
      have hsq : ⟪Δ + t • G, G⟫_ℝ ^ 2 ≤ ‖Δ + t • G‖ ^ 2 * ‖G‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      rw [hu'e, mul_pow, hu_eq t]; nlinarith [mul_nonneg hε.le (sq_nonneg ‖G‖)]
    have hexp : (u t) ^ (q - 2) * u t = (u t) ^ (q - 1) := by
      rw [← Real.rpow_add_one (hu_pos t).ne']; congr 1; ring
    have h1 : q * (q - 1) * u t ^ (q - 2) * u' t ^ 2 ≤ 4 * q * (q - 1) * u t ^ (q - 1) * ‖G‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hu'_sq (mul_nonneg (mul_nonneg (by linarith) hq1p.le)
        (Real.rpow_nonneg (hu_pos t).le _))).trans_eq (by rw [← hexp]; ring)
    have h2 : ψ'' t ≤ 2 * q * (2 * q - 1) * (u t) ^ (q - 1) * ‖G‖ ^ 2 :=
      (add_le_add h1 le_rfl).trans_eq (by ring)
    have hut_le : u t ≤ 4 * max (‖Δ‖ ^ 2 + ε) (‖G‖ ^ 2) := by
      have hnt : ‖t • G‖ ≤ ‖G‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le Δ (t • G)).trans (add_le_add le_rfl hnt)) 2
      rw [hu_eq t]; nlinarith [sq_nonneg (‖Δ‖ - ‖G‖), le_max_left (‖Δ‖ ^ 2 + ε) (‖G‖ ^ 2),
        le_max_right (‖Δ‖ ^ 2 + ε) (‖G‖ ^ 2), hε.le]
    have hur_le : (u t) ^ (q - 1) ≤
        (4 : ℝ) ^ (q - 1) * ((‖Δ‖ ^ 2 + ε) ^ (q - 1) + ‖G‖ ^ (2 * (q - 1))) := by
      have hm1 := Real.rpow_le_rpow (hu_pos t).le hut_le hq1p.le
      rw [Real.mul_rpow (by norm_num) (le_max_iff.mpr (Or.inr (sq_nonneg _)))] at hm1
      refine hm1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases le_total (‖Δ‖ ^ 2 + ε) (‖G‖ ^ 2) with hle | hle
      · rw [max_eq_right hle, sq_rpow (norm_nonneg G)]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
    have hG_eq : ‖G‖ ^ (2 * (q - 1)) * ‖G‖ ^ 2 = ‖G‖ ^ (2 * q) := by
      by_cases hG0 : ‖G‖ = 0
      · simp [hG0, (by linarith : 2 * q ≠ 0), (by linarith : 2 * (q - 1) ≠ 0)]
      · rw [← Real.rpow_natCast ‖G‖ 2, ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg G) (.symm hG0))]
        congr 1; push_cast; ring
    refine h2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hur_le (by positivity))
      (sq_nonneg _)).trans_eq ?_)
    dsimp [M]; linear_combination (2 * q * (2 * q - 1) * (4 : ℝ) ^ (q - 1)) * hG_eq
  have hψ'_le : ∀ t ∈ Icc (0 : ℝ) 1, ψ' t ≤ ψ' 0 + M * t := fun t ht ↦ by
    have hd := deriv_le_on_Icc hψ'_d
      (fun s ↦ ((hasDerivAt_id s).const_mul M).congr_deriv (by simp)) hψ''_le ht
    simp only [id_eq, mul_zero, sub_zero] at hd; linarith
  have hstep := deriv_le_on_Icc hψ_d (fun s ↦ (((hasDerivAt_id s).const_mul (ψ' 0)).add
    ((hasDerivAt_pow 2 s).const_mul (M / 2))).congr_deriv (by push_cast; ring))
    hψ'_le ⟨zero_le_one, le_rfl⟩
  have hψ1 : ψ 1 = (‖Δ + G‖ ^ 2 + ε) ^ q := by dsimp [ψ]; rw [hu_eq 1, one_smul]
  have hψ0 : ψ 0 = (‖Δ‖ ^ 2 + ε) ^ q := by dsimp [ψ]; rw [hu_eq 0, zero_smul, add_zero]
  have hψ'0 : ψ' 0 = 2 * q * (‖Δ‖ ^ 2 + ε) ^ (q - 1) * ⟪Δ, G⟫_ℝ := by
    dsimp [ψ', u, u']; simp only [mul_zero, zero_pow two_ne_zero, add_zero]; ring
  simp only [id_eq, Pi.add_apply] at hstep; norm_num at hstep
  rw [hψ1, hψ0, hψ'0] at hstep; linarith

private lemma hilbert_add_rpow_two_mul_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {q : ℝ} (hq : 1 ≤ q) (Δ G : H) :
    ‖Δ + G‖ ^ (2 * q) ≤ ‖Δ‖ ^ (2 * q) + 2 * q * ‖Δ‖ ^ (2 * (q - 1)) * ⟪Δ, G⟫_ℝ +
      q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) * (‖Δ‖ ^ (2 * (q - 1)) * ‖G‖ ^ 2 + ‖G‖ ^ (2 * q)) := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp only [mul_one, one_mul, sub_self, mul_zero, Real.rpow_zero, Real.rpow_two,
      norm_add_sq_real]; linarith [sq_nonneg ‖G‖]
  · have hlim (v : H) {r : ℝ} (hr : 0 < r) :
        Tendsto (fun k : ℕ ↦ (‖v‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ r) atTop (𝓝 (‖v‖ ^ (2 * r))) := by
      rw [← sq_rpow (norm_nonneg v)]
      simpa only [add_zero] using ((tendsto_const_nhds (x := ‖v‖ ^ 2)).add
        tendsto_one_div_add_atTop_nhds_zero_nat).rpow_const (Or.inr hr.le)
    exact le_of_tendsto_of_tendsto' (hlim (Δ + G) (by linarith))
      (((hlim Δ (by linarith)).add (((hlim Δ (by linarith)).const_mul (2 * q)).mul_const _)).add
        ((((hlim Δ (by linarith)).mul_const _).add tendsto_const_nhds).const_mul _))
      fun k ↦ hilbert_add_rpow_eps_le hq1 (by positivity) Δ G

private lemma add_three_rpow_le {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ r) : (a + b + c) ^ r ≤ (3 : ℝ) ^ r * (a ^ r + b ^ r + c ^ r) := by
  have hm : a + b + c ≤ 3 * max a (max b c) := by
    linarith [le_max_left a (max b c), (le_max_left b c).trans (le_max_right a (max b c)),
      (le_max_right b c).trans (le_max_right a (max b c))]
  have hmax {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (max x y) ^ r ≤ x ^ r + y ^ r := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hx r)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hy r)
  refine (Real.rpow_le_rpow (by linarith) hm hr).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)]
  exact mul_le_mul_of_nonneg_left ((hmax ha (le_max_of_le_left hb)).trans
    (add_le_add le_rfl (hmax hb hc)) |>.trans_eq (by ring)) (by positivity)

private lemma norm_add_pow_four_le {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 4 ≤ 8 * ‖u‖ ^ 4 + 8 * ‖v‖ ^ 4 := by
  have h1 : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [← pow_mul] at h2; nlinarith [sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]

private lemma integrable_norm_rpow_of_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {g : Ω → ℝ} {r : ℝ} (hf : AEStronglyMeasurable f P)
    (hg : Integrable g P) (hpt : ∀ ω, ‖f ω‖ ^ r ≤ g ω) : Integrable (fun ω ↦ ‖f ω‖ ^ r) P :=
  hg.mono' (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt ω)

private lemma integral_le_mul_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} {a b : ℝ} (hf : Integrable f P)
    (hg : Integrable g P) (hpt : ∀ ω, f ω ≤ a * g ω + b) : ∫ ω, f ω ∂P ≤ a * ∫ ω, g ω ∂P + b := by
  have hm := integral_mono hf ((hg.const_mul a).add (integrable_const b)) hpt
  simp only [Pi.add_apply] at hm
  rwa [integral_add (hg.const_mul a) (integrable_const b), integral_const_mul,
    integral_const, smul_eq_mul, probReal_univ, one_mul] at hm

private lemma integral_add₃ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) :
    ∫ ω, f ω + g ω + h ω ∂P = ∫ ω, f ω ∂P + ∫ ω, g ω ∂P + ∫ ω, h ω ∂P :=
  (integral_add (hf.add hg) hh).trans (congrArg (· + ∫ ω, h ω ∂P) (integral_add hf hg))

end Helpers

/-! ### Part 2: One-step drift contraction and Lemma 2 -/

section DriftAndLemmaTwo
variable {dθ dx : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Squared norm bound on the rescaled `tIPLAu` drift `tIplaURescaleDrift`. -/
theorem norm_sq_tIplaURescaleDrift_le (μ : ℝ) {lam : ℝ} (p : ℝ) {N : ℕ}
    (hlam : 0 < lam) (hN : 0 < N) (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) :
    ‖tIplaURescaleDrift μ lam p N U z‖ ^ 2 ≤
      2 * μ ^ 2 * (N : ℝ) ^ (-2 * p) * ‖z‖ ^ 2 + 2 * lam⁻¹ * (N : ℝ) ^ (-p) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let s := tIplaUnrescale N z
  let g : Fin N → tPair(dθ, dx) := fun i ↦ tameUniformGrad μ lam p N U (tIplaStatePair s i)
  have hz_eq : ‖z‖ ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaStatePair s i‖ ^ 2 := by
    have h0 := norm_sq_tIplaRescale_eq_mean_pair hN s; rwa [tIplaRescale_tIplaUnrescale hN] at h0
  have hθ : ‖tIplaStateTheta (tIplaURescaleDrift μ lam p N U z)‖ ^ 2 ≤
      (N : ℝ) ^ (-(2 * p + 1)) * ∑ i : Fin N, ‖tIplaPairTheta (g i)‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun i ↦ ‖tIplaPairTheta (g i)‖)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hle := (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le Finset.univ (fun i ↦ tIplaPairTheta (g i))) 2).trans hcs
    rw [tIplaStateTheta_tIplaURescaleDrift, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg hNp.le _), mul_pow, rpow_sq hNp.le]
    have hpow : (N : ℝ) ^ (2 * -(p + 1)) * (N : ℝ) = (N : ℝ) ^ (-(2 * p + 1)) := by
      rw [← Real.rpow_add_one hN0]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hNp.le _)).trans_eq
      (by rw [← mul_assoc, hpow])
  have hx : ∑ i : Fin N, ‖tIplaStateParticle (tIplaURescaleDrift μ lam p N U z) i‖ ^ 2 =
      (N : ℝ) ^ (-(2 * p + 1)) * ∑ i : Fin N, ‖tIplaPairX (g i)‖ ^ 2 := by
    have hpow : (N : ℝ)⁻¹ * (N : ℝ) ^ (2 * -p) = (N : ℝ) ^ (-(2 * p + 1)) := by
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNp]; congr 1; ring
    have hpt i : ‖tIplaStateParticle (tIplaURescaleDrift μ lam p N U z) i‖ ^ 2 =
        (N : ℝ) ^ (-(2 * p + 1)) * ‖tIplaPairX (g i)‖ ^ 2 := by
      dsimp [g]; rw [tIplaStateParticle_tIplaURescaleDrift, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        abs_of_nonneg (Real.rpow_nonneg hNp.le _), mul_pow, mul_pow, inv_pow, Real.sq_sqrt hNp.le,
        rpow_sq hNp.le, ← mul_assoc, hpow]
    simp_rw [hpt, Finset.mul_sum]
  have htot : ‖tIplaURescaleDrift μ lam p N U z‖ ^ 2 ≤
      (N : ℝ) ^ (-(2 * p + 1)) * ∑ i : Fin N, ‖g i‖ ^ 2 := by
    rw [norm_sq_tIplaState_eq, show ∑ i : Fin N, ‖g i‖ ^ 2 =
        ∑ i : Fin N, ‖tIplaPairTheta (g i)‖ ^ 2 + ∑ i : Fin N, ‖tIplaPairX (g i)‖ ^ 2 by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ norm_sq_eq_tIplaPairTheta_add_tIplaPairX (g i)]
    nlinarith [hθ, hx]
  have hsum : ∑ i : Fin N, ‖g i‖ ^ 2 ≤
      2 * μ ^ 2 * (N : ℝ) * ‖z‖ ^ 2 + 2 * (N : ℝ) * lam⁻¹ * (N : ℝ) ^ p := by
    refine (Finset.sum_le_sum fun i _ ↦ norm_sq_tameUniformGrad_le μ p hlam hN U _).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      hz_eq]; field_simp [hN0]
  have h1 : (N : ℝ) ^ (-(2 * p + 1)) * (N : ℝ) = (N : ℝ) ^ (-2 * p) := by
    rw [← Real.rpow_add_one hN0]; congr 1; ring
  have h2 : (N : ℝ) ^ (-2 * p) * (N : ℝ) ^ p = (N : ℝ) ^ (-p) := by
    rw [← Real.rpow_add hNp]; congr 1; ring
  refine htot.trans ((mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hNp.le _)).trans_eq ?_)
  linear_combination (2 * μ ^ 2 * ‖z‖ ^ 2 + 2 * lam⁻¹ * (N : ℝ) ^ p) * h1 + (2 * lam⁻¹) * h2

/-- Inherited dissipativity inner-product bound on `tIplaURescaleDrift`. -/
theorem inner_tIplaURescaleDrift_le {μ : ℝ} (lam p : ℝ) {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : HasStrongConvexGrad μ U) (z : tState(dθ, dx, N)) :
    ⟪z, tIplaURescaleDrift μ lam p N U z⟫_ℝ ≤
      -(μ / 2) * (N : ℝ) ^ (-p) * ‖z‖ ^ 2 + (N : ℝ) ^ (-p) * tIplaDissipConst μ U := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let s := tIplaUnrescale N z
  let g : Fin N → tPair(dθ, dx) := fun i ↦ tameUniformGrad μ lam p N U (tIplaStatePair s i)
  have hinner : ⟪z, tIplaURescaleDrift μ lam p N U z⟫_ℝ =
      -(N : ℝ) ^ (-(p + 1)) * ∑ i : Fin N, ⟪tIplaStatePair s i, g i⟫_ℝ := by
    rw [inner_tIplaState_eq, tIplaStateTheta_tIplaURescaleDrift]
    have hθ : ⟪tIplaStateTheta z, -(N : ℝ) ^ (-(p + 1)) • ∑ i : Fin N, tIplaPairTheta (g i)⟫_ℝ =
        -(N : ℝ) ^ (-(p + 1)) * ∑ i : Fin N, ⟪tIplaStateTheta s, tIplaPairTheta (g i)⟫_ℝ := by
      rw [← tIplaStateTheta_tIplaUnrescale z, inner_smul_right, inner_sum]
    have hx i : ⟪tIplaStateParticle z i,
        tIplaStateParticle (tIplaURescaleDrift μ lam p N U z) i⟫_ℝ =
        -(N : ℝ) ^ (-(p + 1)) * ⟪tIplaStateParticle s i, tIplaPairX (g i)⟫_ℝ := by
      have hz_i : tIplaStateParticle z i = (Real.sqrt N)⁻¹ • tIplaStateParticle s i := by
        rw [← tIplaStateParticle_tIplaRescale s i, tIplaRescale_tIplaUnrescale hN]
      have hpow : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * -(N : ℝ) ^ (-p) = -(N : ℝ) ^ (-(p + 1)) := by
        rw [mul_neg, ← mul_inv, Real.mul_self_sqrt hNp.le, ← Real.rpow_neg_one (N : ℝ),
          ← Real.rpow_add hNp]; congr 2; ring
      dsimp [g]; rw [hz_i, tIplaStateParticle_tIplaURescaleDrift, inner_smul_left, inner_smul_right,
        inner_smul_right, conj_trivial, ← mul_assoc, ← mul_assoc, hpow]
    rw [hθ]; simp_rw [hx]; rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_eq_tIplaPairTheta_add_tIplaPairX, tIplaPairTheta_tIplaStatePair,
        tIplaPairX_tIplaStatePair]
  have hdissip := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    inner_tameUniformGrad_ge lam p N hU (tIplaStatePair s i)
  have hz_eq : ‖z‖ ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaStatePair s i‖ ^ 2 := by
    have h0 := norm_sq_tIplaRescale_eq_mean_pair hN s; rwa [tIplaRescale_tIplaUnrescale hN] at h0
  have hlhs : ∑ i : Fin N, ((μ / 2) * ‖tIplaStatePair s i‖ ^ 2 - tIplaDissipConst μ U) =
      (μ / 2) * (N : ℝ) * ‖z‖ ^ 2 - (N : ℝ) * tIplaDissipConst μ U := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      hz_eq]; field_simp [hN0]
  have h1 : (N : ℝ) ^ (-(p + 1)) * (N : ℝ) = (N : ℝ) ^ (-p) := by
    rw [← Real.rpow_add_one hN0]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left hdissip (Real.rpow_nonneg hNp.le (-(p + 1)))
  have hlin : (N : ℝ) ^ (-(p + 1)) * ((μ / 2) * (N : ℝ) * ‖z‖ ^ 2 -
      (N : ℝ) * tIplaDissipConst μ U) =
      (μ / 2) * (N : ℝ) ^ (-p) * ‖z‖ ^ 2 - (N : ℝ) ^ (-p) * tIplaDissipConst μ U := by
    linear_combination ((μ / 2) * ‖z‖ ^ 2 - tIplaDissipConst μ U) * h1
  rw [hlhs, hlin] at hmul; rw [hinner]; linarith

private lemma lam_eff_props {μ lam p : ℝ} {N : ℕ} (hμ : 0 < μ) (hN : 0 < N)
    (hlam0 : 0 < lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) :
    0 < lam / (N : ℝ) ^ p ∧ lam / (N : ℝ) ^ p ≤ 1 / (4 * μ) :=
  have hNp : 0 < (N : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) p
  ⟨div_pos hlam0 hNp, (div_le_div_iff₀ hNp (by positivity)).mpr
    (by linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hlam])⟩

private lemma norm_sq_smul_tIplaURescaleDrift_le (μ : ℝ) {lam : ℝ} (p : ℝ) {N : ℕ} (hN : 0 < N)
    (hlam0 : 0 < lam) (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) :
    ‖lam • tIplaURescaleDrift μ lam p N U z‖ ^ 2 ≤
      2 * (lam / (N : ℝ) ^ p) ^ 2 * μ ^ 2 * ‖z‖ ^ 2 + 2 * (lam / (N : ℝ) ^ p) := by
  have hNp : 0 < (N : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) p
  rw [norm_smul, Real.norm_of_nonneg hlam0.le, mul_pow]
  have hm := mul_le_mul_of_nonneg_left
    (norm_sq_tIplaURescaleDrift_le μ p hlam0 hN U z) (sq_nonneg lam)
  rw [show (N : ℝ) ^ (-2 * p) = (((N : ℝ) ^ p) ^ 2)⁻¹ by
      rw [show -2 * p = 2 * -p by ring, ← rpow_sq (Nat.cast_nonneg N),
        Real.rpow_neg (Nat.cast_nonneg N), inv_pow], Real.rpow_neg (Nat.cast_nonneg N) p] at hm
  exact hm.trans_eq (by field_simp [hlam0.ne', hNp.ne'])

/-- One-step quadratic contraction for `z + lam • tIplaURescaleDrift μ lam p N U z`. -/
theorem norm_sq_add_tIplaURescaleDrift_le {μ lam : ℝ} (p : ℝ) {N : ℕ}
    {U : tPair(dθ, dx) → ℝ} (hU : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam0 : 0 < lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (z : tState(dθ, dx, N)) :
    ‖z + lam • tIplaURescaleDrift μ lam p N U z‖ ^ 2 ≤
      (1 - (lam / (N : ℝ) ^ p) * μ / 2) * ‖z‖ ^ 2 +
        2 * (lam / (N : ℝ) ^ p) * (tIplaDissipConst μ U + 1) := by
  have hμ : 0 < μ := hU.2.1; obtain ⟨hleff_pos, hleff_le⟩ := lam_eff_props hμ hN hlam0 hlam
  have hleff_μ : (lam / (N : ℝ) ^ p) * μ ≤ 1 / 4 :=
    (le_div_iff₀ hμ).mp (hleff_le.trans_eq (by ring))
  rw [norm_add_sq_real, real_inner_smul_right]
  have h1 : 2 * lam * ⟪z, tIplaURescaleDrift μ lam p N U z⟫_ℝ ≤
      -(lam / (N : ℝ) ^ p) * μ * ‖z‖ ^ 2 + 2 * (lam / (N : ℝ) ^ p) * tIplaDissipConst μ U := by
    have hm := mul_le_mul_of_nonneg_left (inner_tIplaURescaleDrift_le lam p hN hU z)
      (by positivity : 0 ≤ 2 * lam)
    rw [Real.rpow_neg (Nat.cast_nonneg N) p] at hm; exact hm.trans_eq (by rw [div_eq_mul_inv]; ring)
  have h2 := norm_sq_smul_tIplaURescaleDrift_le μ p hN hlam0 U z
  have hquad : 2 * (lam / (N : ℝ) ^ p) ^ 2 * μ ^ 2 ≤ (lam / (N : ℝ) ^ p) * μ / 2 := by
    nlinarith [mul_pos hleff_pos hμ]
  have hcoef : (1 - (lam / (N : ℝ) ^ p) * μ + 2 * (lam / (N : ℝ) ^ p) ^ 2 * μ ^ 2) * ‖z‖ ^ 2 ≤
      (1 - (lam / (N : ℝ) ^ p) * μ / 2) * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

private lemma tIplaURescaleIter_zero_step (μ p : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaURescaleIter μ 0 p N U w z₀ n = z₀ := by
  induction n with
  | zero => exact tIplaURescaleIter_zero μ 0 p hN U w z₀
  | succ n ih => rw [tIplaURescaleIter_succ μ 0 p hN, ih]; simp

private lemma toEuclideanLin_one (D : ℕ) (v : EuclideanSpace ℝ (Fin D)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin D) (Fin D) ℝ) v = v := by ext i; simp

private lemma integrable_and_integral_scaled_sub_rpow_le {lam : ℝ} (p r : ℝ) {N : ℕ}
    (hlam : 0 < lam) (hN : 0 < N) (hr : 0 < r) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht1 : t - s ≤ 1) :
    Integrable (fun ω ↦ ‖√(2 * lam / (N : ℝ) ^ (p + 1)) •
        (tIplaScaledBM lam B t ω - tIplaScaledBM lam B s ω)‖ ^ r) P ∧
      ∫ ω, ‖√(2 * lam / (N : ℝ) ^ (p + 1)) •
          (tIplaScaledBM lam B t ω - tIplaScaledBM lam B s ω)‖ ^ r ∂P ≤
        (2 * max 1 (r - 1)) ^ (r / 2) * (lam / (N : ℝ) ^ p) ^ (r / 2) *
          ((dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (r / 2) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  let M : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ := √(2 * lam / (N : ℝ) ^ (p + 1)) • 1
  have hnorm_eq ω : ‖√(2 * lam / (N : ℝ) ^ (p + 1)) •
      (tIplaScaledBM lam B t ω - tIplaScaledBM lam B s ω)‖ = ‖Matrix.toEuclideanLin M
        (tIplaVecToFinBM (tIplaScaledBM lam B) t ω -
          tIplaVecToFinBM (tIplaScaledBM lam B) s ω)‖ := by
    dsimp only [M]; rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one, tIplaVecToFinBM_apply,
      tIplaVecToFinBM_apply, ← map_sub, ← map_smul, LinearIsometryEquiv.norm_map]
  simp_rw [hnorm_eq]
  have hint := (hW.memLp_toEuclideanLin_sub M hs hst hr).norm_rpow
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hint; refine ⟨memLp_one_iff_integrable.mp hint, ?_⟩
  have hbd := hW.rpow_integral_norm_toEuclideanLin_sub_le M hs hst hr
  have hin : 0 ≤ ∫ ω, ‖Matrix.toEuclideanLin M (tIplaVecToFinBM (tIplaScaledBM lam B) t ω -
      tIplaVecToFinBM (tIplaScaledBM lam B) s ω)‖ ^ r ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hin _) hbd hr.le
  rw [← Real.rpow_mul hin, one_div_mul_cancel hr.ne', Real.rpow_one] at hpow
  have hMM : Mᵀ * M = (√(2 * lam / (N : ℝ) ^ (p + 1))) ^ 2 • (1 : Matrix _ _ ℝ) := by
    rw [show M = √(2 * lam / (N : ℝ) ^ (p + 1)) • (1 : Matrix _ _ ℝ) from rfl,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_one, sq]
  have htr : Matrix.trace (Mᵀ * M) = 2 * (lam / (N : ℝ) ^ p) * ((dθ : ℝ) / (N : ℝ) + dx) := by
    rw [hMM, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Real.sq_sqrt (by positivity), Real.rpow_add (Nat.cast_pos.mpr hN), Real.rpow_one]
    push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']
  have hm1 : √(max 1 (r - 1)) * √(Matrix.trace (Mᵀ * M)) * √(t - s) ≤
      √(max 1 (r - 1)) * √(Matrix.trace (Mᵀ * M)) := by
    simpa only [Real.sqrt_one, mul_one] using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht1)
      (by positivity)
  have h_rhs : (√(max 1 (r - 1)) * √(Matrix.trace (Mᵀ * M))) ^ r =
      (2 * max 1 (r - 1)) ^ (r / 2) * (lam / (N : ℝ) ^ p) ^ (r / 2) *
        ((dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (r / 2) := by
    rw [htr, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * r = r / 2 by ring, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, ← mul_assoc,
      mul_comm ((max 1 (r - 1)) ^ (r / 2)) ((2 : ℝ) ^ (r / 2)),
      ← Real.mul_rpow zero_le_two (by positivity)]
  exact hpow.trans ((Real.rpow_le_rpow (by positivity) hm1 hr.le).trans_eq h_rhs)

private lemma integral_inner_indep_bm_zero {N : ℕ} {W : ℝ → Ω → tState(dθ, dx, N)}
    (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P) {V : Ω → tState(dθ, dx, N)}
    (hV_int : Integrable V P) (c : ℝ) (k : ℕ) (hind : IndepFun V (tIplaBMIncrement W k) P) :
    Integrable (fun ω ↦ ⟪V ω, c • tIplaBMIncrement W k ω⟫_ℝ) P ∧
      ∫ ω, ⟪V ω, c • tIplaBMIncrement W k ω⟫_ℝ ∂P = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hG : Integrable (tIplaBMIncrement W k) P :=
    (memLp_tIplaBMIncrement hW k 2 (by simp)).integrable one_le_two
  have hi := hind.integral_bilin hV_int hG (innerSL ℝ)
  rw [integral_tIplaBMIncrement_eq_zero hW k, map_zero] at hi
  change ∫ ω, ⟪V ω, tIplaBMIncrement W k ω⟫_ℝ ∂P = 0 at hi
  simp_rw [real_inner_smul_right]
  exact ⟨(hind.integrable_bilin hV_int hG (innerSL ℝ)).const_mul c,
    by rw [integral_const_mul, hi, mul_zero]⟩

section LemmaTwoIter
variable {μ lam p ℓ : ℝ} {N : ℕ} {U : tPair(dθ, dx) → ℝ}
  {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}

private lemma lemma2_sq_moment_of_memLp (hU : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam0 : 0 ≤ lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hz₀_mem : MemLp z₀ 2 P)
    (hz₀_meas : Measurable z₀) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    MemLp (Z n) 2 P ∧ ∫ ω, ‖Z n ω‖ ^ 2 ∂P ≤ ∫ ω, ‖z₀ ω‖ ^ 2 ∂P +
        (4 / μ) * (tIplaDissipConst μ U + 1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure; have hμ : 0 < μ := hU.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  intro Z; rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · rw [(funext fun ω ↦ tIplaURescaleIter_zero_step μ p hN U _ (z₀ ω) n : Z n = z₀)]
    exact ⟨hz₀_mem, le_add_of_nonneg_right (by positivity)⟩
  · have hW := isStandardBrownianVec_tIplaScaledBM hlam_pos hB
    have hzW := indepFun_tIplaScaledBM lam hzB
    obtain ⟨_, hleff_le⟩ := lam_eff_props hμ hN hlam_pos hlam
    let α : ℝ := (lam / (N : ℝ) ^ p) * μ / 2
    have hα0 : 0 ≤ α := by dsimp [α]; positivity
    have hα_le : α ≤ 1 := by
      have hμ_le : (lam / (N : ℝ) ^ p) * μ ≤ 1 / 4 :=
        (le_div_iff₀ hμ).mp (hleff_le.trans_eq (by ring))
      dsimp [α]; linarith
    let M : ℝ := (4 / μ) * (tIplaDissipConst μ U + 1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ))
    induction n with
    | zero =>
      rw [(funext fun ω ↦ tIplaURescaleIter_zero μ lam p hN U _ (z₀ ω) : Z 0 = z₀)]
      exact ⟨hz₀_mem, le_add_of_nonneg_right (by positivity)⟩
    | succ n ih =>
      obtain ⟨hZn_mem, hZn_int⟩ := ih
      have hZn_meas := measurable_tIplaURescaleIter μ lam p N U
        (measurable_tIplaBMIncrement hW) hz₀_meas n
      let fΔ : tState(dθ, dx, N) → tState(dθ, dx, N) :=
        fun z ↦ z + lam • tIplaURescaleDrift μ lam p N U z
      have hfΔ_meas : Measurable fΔ :=
        measurable_id.add ((measurable_tIplaURescaleDrift μ lam p N U).const_smul lam)
      let Δ ω := fΔ (Z n ω); let c := √(2 * lam / (N : ℝ) ^ (p + 1))
      let G ω := c • tIplaBMIncrement (tIplaScaledBM lam B) n ω
      have hΔ_meas : Measurable Δ := hfΔ_meas.comp hZn_meas
      have hΔ_pt ω : ‖Δ ω‖ ^ 2 ≤
          (1 - α) * ‖Z n ω‖ ^ 2 + 2 * (lam / (N : ℝ) ^ p) * (tIplaDissipConst μ U + 1) :=
        norm_sq_add_tIplaURescaleDrift_le p hU hN hlam_pos hlam (Z n ω)
      have hZn_sq := (memLp_two_iff_integrable_sq_norm hZn_mem.aestronglyMeasurable).mp hZn_mem
      have hΔ_sq : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) P := by
        simpa only [Real.rpow_two] using integrable_norm_rpow_of_le (f := Δ) (r := 2)
          hΔ_meas.aestronglyMeasurable ((hZn_sq.const_mul (1 - α)).add (integrable_const _))
          fun ω ↦ by simpa only [Real.rpow_two, Pi.add_apply] using hΔ_pt ω
      have hΔ_mem : MemLp Δ 2 P :=
        (memLp_two_iff_integrable_sq_norm hΔ_meas.aestronglyMeasurable).mpr hΔ_sq
      have hG_mem : MemLp G 2 P := (memLp_tIplaBMIncrement hW n 2 (by simp)).const_smul c
      have hZ_succ : Z (n + 1) = fun ω ↦ Δ ω + G ω :=
        funext fun ω ↦ tIplaURescaleIter_succ μ lam p hN U _ (z₀ ω) n
      refine ⟨hZ_succ ▸ hΔ_mem.add hG_mem, ?_⟩
      obtain ⟨hcross1, hcross0⟩ := integral_inner_indep_bm_zero hW (hΔ_mem.integrable one_le_two)
        c n ((indepFun_tIplaURescaleIter_tIplaBMIncrement μ lam p N U hW hz₀_meas hzW n).comp
          hfΔ_meas measurable_id)
      have hG_sq_int := (memLp_two_iff_integrable_sq_norm hG_mem.aestronglyMeasurable).mp hG_mem
      have hG_sq : ∫ ω, ‖G ω‖ ^ 2 ∂P = 2 * (lam / (N : ℝ) ^ p) * ((dθ : ℝ) / (N : ℝ) + dx) := by
        have hpull : (fun ω ↦ ‖G ω‖ ^ 2) =
            fun ω ↦ c ^ 2 * ‖tIplaBMIncrement (tIplaScaledBM lam B) n ω‖ ^ 2 := funext fun ω ↦ by
          dsimp [G]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        rw [hpull, integral_const_mul, integral_norm_sq_tIplaBMIncrement hW n,
          Real.sq_sqrt (by positivity), Real.rpow_add (Nat.cast_pos.mpr hN), Real.rpow_one]
        field_simp [Nat.cast_ne_zero.mpr hN.ne']
      simp_rw [fun ω ↦ (by rw [hZ_succ, norm_add_sq_real] :
        ‖Z (n + 1) ω‖ ^ 2 = ‖Δ ω‖ ^ 2 + 2 * ⟪Δ ω, G ω⟫_ℝ + ‖G ω‖ ^ 2)]
      rw [integral_add₃ hΔ_sq (hcross1.const_mul 2) hG_sq_int, integral_const_mul, hcross0,
        mul_zero, add_zero, hG_sq]
      have hΔ_int_le := integral_le_mul_add_const hΔ_sq hZn_sq hΔ_pt
      have hM_eq : 2 * (lam / (N : ℝ) ^ p) * (tIplaDissipConst μ U + 1) +
          2 * (lam / (N : ℝ) ^ p) * ((dθ : ℝ) / (N : ℝ) + (dx : ℝ)) = α * M := by
        dsimp [α, M]; field_simp [hμ.ne']; norm_num; ring
      have hlin1 := mul_le_mul_of_nonneg_left hZn_int (sub_nonneg.mpr hα_le)
      have hlin2 : (1 - α) * ∫ ω, ‖z₀ ω‖ ^ 2 ∂P ≤ ∫ ω, ‖z₀ ω‖ ^ 2 ∂P :=
        mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith)
      linarith [show (1 - α) * M + α * M = M by ring]

/-- Sharper additive Lemma 2: uniform `L²` bound for `tIplaURescaleIter`. -/
theorem lemma2_tIPLAu_sq_moment_add (hU : HasStrongConvexGrad μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 ≤ ℓ) (hz₀_fin : HasFiniteInitialMoment ℓ P z₀)
    (hz₀_meas : Measurable z₀) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    MemLp (Z n) 2 P ∧ ∫ ω, ‖Z n ω‖ ^ 2 ∂P ≤ ∫ ω, ‖z₀ ω‖ ^ 2 ∂P +
        (4 / μ) * (tIplaDissipConst μ U + 1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) :=
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  lemma2_sq_moment_of_memLp hU hN hlam0 hlam (hz₀_fin.memLp_two hℓ) hz₀_meas hB hzB n

/-- Lemma 2: uniform-in-`(N, n, lam)` `L²` bound on `tIplaURescaleIter`. -/
theorem lemma2_tIPLAu_sq_moment (hU : HasStrongConvexGrad μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 ≤ ℓ) (hz₀_fin : HasFiniteInitialMoment ℓ P z₀)
    (hz₀_meas : Measurable z₀) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    MemLp (Z n) 2 P ∧ ∫ ω, ‖Z n ω‖ ^ 2 ∂P ≤ (∫ ω, ‖z₀ ω‖ ^ 2 ∂P +
        (4 / μ) * (tIplaDissipConst μ U + 1)) * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) := by
  have hμ : 0 < μ := hU.2.1; have hb_nn : 0 ≤ tIplaDissipConst μ U := by
    rw [tIplaDissipConst_def]; positivity
  have hd_nn : 0 ≤ (dθ : ℝ) / (N : ℝ) + (dx : ℝ) := by positivity
  have hI0_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hbd : 0 ≤ (4 / μ) * tIplaDissipConst μ U := by positivity
  obtain ⟨hmem, hadd⟩ := lemma2_tIPLAu_sq_moment_add hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB hzB n
  exact ⟨hmem, hadd.trans (by nlinarith [mul_nonneg hI0_nn hd_nn, mul_nonneg hbd hd_nn])⟩

end LemmaTwoIter
end DriftAndLemmaTwo

/-! ### Part 3: Lemma 3 for all real `1 ≤ q ≤ 2 * (ℓ + 1)` -/

section LemmaThree
variable {dθ dx : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def tIplaURpowCoreConst (q μ b : ℝ) : ℝ :=
  let Kq := q * (2 * q - 1) * (4 : ℝ) ^ (q - 1); let γ := μ / (4 * Kq * (1 - 1 / q))
  let Cb := (4 / μ) ^ (q - 1) * (2 * (b + 1)) ^ q
  let CG := (Kq / q * γ ^ (-(q - 1)) + Kq * (1 / (4 * μ)) ^ (q - 1)) * (2 * (2 * q - 1)) ^ q
  (4 / μ) * (2 * Cb + CG)

/-- Explicit `(N, n, lam, dθ, dx)`-independent constant for the `2 * q`-th moment bound. -/
def tIplaURpowConst (q μ b : ℝ) : ℝ :=
  let Kq := q * (2 * q - 1) * (4 : ℝ) ^ (q - 1); let γ := μ / (4 * Kq * (1 - 1 / q))
  let Cb := (4 / μ) ^ (q - 1) * (2 * (b + 1)) ^ q
  let CG := (Kq / q * γ ^ (-(q - 1)) + Kq * (1 / (4 * μ)) ^ (q - 1)) * (2 * (2 * q - 1)) ^ q
  max ((4 / μ) * (b + 1)) ((4 / μ) * (2 * Cb + CG))

/-- Nonnegativity of `tIplaURpowConst` when `0 < μ` and `0 ≤ b`. -/
theorem tIplaURpowConst_nonneg {q μ b : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) :
    0 ≤ tIplaURpowConst q μ b := by dsimp [tIplaURpowConst]; exact le_max_of_le_left (by positivity)

/-- Monotonicity of `tIplaURpowConst` in `b`. -/
theorem tIplaURpowConst_mono_b {q μ b₁ b₂ : ℝ} (hq : 0 ≤ q) (hμ : 0 < μ) (hb1 : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) : tIplaURpowConst q μ b₁ ≤ tIplaURpowConst q μ b₂ := by
  dsimp only [tIplaURpowConst]; gcongr

/-- Explicit `(N, n, lam, dθ, dx)`-independent constant for the `4 * ℓ`-th moment bound. -/
def tIplaUFourellConst (ℓ μ b : ℝ) : ℝ := max ((4 / μ) * (b + 1) + 1) (tIplaURpowConst (2 * ℓ) μ b)

/-- Nonnegativity of `tIplaUFourellConst` when `0 < μ` and `0 ≤ b`. -/
theorem tIplaUFourellConst_nonneg {ℓ μ b : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) :
    0 ≤ tIplaUFourellConst ℓ μ b := le_max_of_le_left (by positivity)

/-- Monotonicity of `tIplaUFourellConst` in `b`. -/
theorem tIplaUFourellConst_mono_b {ℓ μ b₁ b₂ : ℝ} (hℓ : 0 ≤ ℓ) (hμ : 0 < μ) (hb1 : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) : tIplaUFourellConst ℓ μ b₁ ≤ tIplaUFourellConst ℓ μ b₂ :=
  max_le_max (by gcongr) (tIplaURpowConst_mono_b (by linarith) hμ hb1 hb)

private lemma norm_add_rpow_drift_step_le {μ lam p q : ℝ} {N : ℕ} {U : tPair(dθ, dx) → ℝ}
    (hU : HasStrongConvexGrad μ U) (hN : 0 < N) (hlam_pos : 0 < lam)
    (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hq1 : 1 < q) (z : tState(dθ, dx, N)) :
    let lam_eff := lam / (N : ℝ) ^ p
    ‖z + lam • tIplaURescaleDrift μ lam p N U z‖ ^ (2 * q) ≤ (1 - lam_eff * μ / 2) *
      ‖z‖ ^ (2 * q) + lam_eff * ((4 / μ) ^ (q - 1) * (2 * (tIplaDissipConst μ U + 1)) ^ q) := by
  have hμ : 0 < μ := hU.2.1; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  obtain ⟨hleff_pos, hleff_le⟩ := lam_eff_props hμ hN hlam_pos hlam; intro lam_eff
  have hα_le : lam_eff * μ / 2 ≤ 1 := by
    have hμ_le : lam_eff * μ ≤ 1 / 4 := (le_div_iff₀ hμ).mp (hleff_le.trans_eq (by ring))
    linarith
  have hr1 := Real.rpow_le_rpow (sq_nonneg _)
    (norm_sq_add_tIplaURescaleDrift_le p hU hN hlam_pos hlam z) hq0.le
  have hr2 := rpow_one_sub_add_le (by dsimp [lam_eff]; positivity) hα_le (sq_nonneg ‖z‖)
    (mul_nonneg (mul_nonneg zero_le_two hleff_pos.le) (add_nonneg hb_nn zero_le_one)) hq1.le
  rw [sq_rpow (norm_nonneg _)] at hr1; rw [sq_rpow (norm_nonneg z)] at hr2
  have h2l : 2 / (lam_eff * μ / 2) = (4 / μ) * lam_eff⁻¹ := by
    field_simp [hμ.ne', hleff_pos.ne']; norm_num
  have hcoef : (2 / (lam_eff * μ / 2)) ^ (q - 1) *
      (2 * lam_eff * (tIplaDissipConst μ U + 1)) ^ q =
      lam_eff * ((4 / μ) ^ (q - 1) * (2 * (tIplaDissipConst μ U + 1)) ^ q) := by
    rw [h2l, show 2 * lam_eff * (tIplaDissipConst μ U + 1) =
        lam_eff * (2 * (tIplaDissipConst μ U + 1)) by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hleff_pos.le),
      Real.mul_rpow hleff_pos.le (by linarith), Real.inv_rpow hleff_pos.le,
      ← Real.rpow_neg hleff_pos.le]
    have hlq : lam_eff ^ (-(q - 1)) * lam_eff ^ q = lam_eff := by
      rw [← Real.rpow_add hleff_pos, show -(q - 1) + q = 1 by ring, Real.rpow_one]
    linear_combination ((4 / μ) ^ (q - 1) * (2 * (tIplaDissipConst μ U + 1)) ^ q) * hlq
  exact hr1.trans (hr2.trans_eq (by rw [hcoef]))

private lemma hilbert_rpow_young_step_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {q α δ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (hKq_δ : q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) * (1 - 1 / q) * δ = α / 2) (Δ G : H) :
    ‖Δ + G‖ ^ (2 * q) ≤ (1 + α / 2) * ‖Δ‖ ^ (2 * q) + ⟪(2 * q * ‖Δ‖ ^ (2 * (q - 1))) • Δ, G⟫_ℝ +
      (q * (2 * q - 1) * (4 : ℝ) ^ (q - 1) * (1 / q) * δ ^ (-(q - 1)) +
        q * (2 * q - 1) * (4 : ℝ) ^ (q - 1)) * ‖G‖ ^ (2 * q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have h2q1 : 0 < 2 * q - 1 := by linarith
  let Kq := q * (2 * q - 1) * (4 : ℝ) ^ (q - 1)
  have htay := hilbert_add_rpow_two_mul_le hq.le Δ G
  have hyng := rpow_sub_one_div_mul_le hq hδ
    (Real.rpow_nonneg (norm_nonneg Δ) (2 * q)) (sq_nonneg ‖G‖)
  rw [← Real.rpow_mul (norm_nonneg Δ), show 2 * q * ((q - 1) / q) = 2 * (q - 1) by
    field_simp [hq0.ne'], sq_rpow (norm_nonneg G)] at hyng
  have hmy := mul_le_mul_of_nonneg_left hyng (by dsimp [Kq]; positivity : 0 ≤ Kq)
  have hV : ⟪(2 * q * ‖Δ‖ ^ (2 * (q - 1))) • Δ, G⟫_ℝ = 2 * q * ‖Δ‖ ^ (2 * (q - 1)) * ⟪Δ, G⟫_ℝ := by
    rw [inner_smul_left, conj_trivial]
  change _ ≤ _ + Kq * (‖Δ‖ ^ (2 * (q - 1)) * ‖G‖ ^ 2 + ‖G‖ ^ (2 * q)) at htay
  have htot : ‖Δ + G‖ ^ (2 * q) ≤ ‖Δ‖ ^ (2 * q) + ⟪(2 * q * ‖Δ‖ ^ (2 * (q - 1))) • Δ, G⟫_ℝ +
      (Kq * ((1 - 1 / q) * δ * ‖Δ‖ ^ (2 * q) + (1 / q) * δ ^ (-(q - 1)) * ‖G‖ ^ (2 * q)) +
        Kq * ‖G‖ ^ (2 * q)) := by rw [hV]; linarith
  refine htot.trans_eq ?_; change _ = _ + _ + (Kq * (1 / q) * δ ^ (-(q - 1)) + Kq) * ‖G‖ ^ (2 * q)
  rw [← show Kq * (1 - 1 / q) * δ = α / 2 from hKq_δ]; ring

private lemma integrable_and_integral_z0_rpow_le_four_add [IsProbabilityMeasure P] {N : ℕ}
    {ℓ r : ℝ} {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : HasFiniteInitialMoment ℓ P z₀)
    (hr0 : 0 ≤ r) (hr : r ≤ 4 * (ℓ + 1)) :
    Integrable (fun ω ↦ ‖z₀ ω‖ ^ r) P ∧
      ∫ ω, ‖z₀ ω‖ ^ r ∂P ≤ 1 + ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P := by
  have hpt ω : ‖z₀ ω‖ ^ r ≤ 1 + ‖z₀ ω‖ ^ (4 * (ℓ + 1)) :=
    rpow_le_one_add_rpow (norm_nonneg _) hr0 hr
  have hint := integrable_norm_rpow_of_le hz₀.1 ((integrable_const (1 : ℝ)).add hz₀.2) hpt
  exact ⟨hint, integral_le_mul_add_const (a := 1) (b := 1) hint hz₀.2
    (fun ω ↦ by simpa only [one_mul, add_comm] using hpt ω) |>.trans_eq (by ring)⟩

private lemma integral_rpow_le_of_memLp_two {E : Type*} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    Integrable (fun ω ↦ ‖f ω‖ ^ r) P ∧ ∫ ω, ‖f ω‖ ^ r ∂P ≤ (∫ ω, ‖f ω‖ ^ 2 ∂P) ^ (r / 2) := by
  have hr_le2 : ENNReal.ofReal r ≤ (2 : ℝ≥0∞) := by simpa using ENNReal.ofReal_le_ofReal hr2
  have hint_r : Integrable (fun ω ↦ ‖f ω‖ ^ r) P := by
    have h1 := (hf.mono_exponent hr_le2).norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr0.le] at h1; exact memLp_one_iff_integrable.mp h1
  refine ⟨hint_r, ?_⟩
  have hto := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_le_eLpNorm_of_exponent_le hr_le2)
  have hnorm_eLp {q : ℝ} (hq : 0 < q) (hI : Integrable (fun ω ↦ ‖f ω‖ ^ q) P) :
      (eLpNorm f (ENNReal.ofReal q) P).toReal = (∫ ω, ‖f ω‖ ^ q ∂P) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
        hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
    have hc : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P = ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ q) ∂P := lintegral_congr
      fun ω ↦ by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    rw [hc, ← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have h2_int : Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ)) P := by
    simpa using (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [hnorm_eLp hr0 hint_r, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    hnorm_eLp two_pos h2_int] at hto
  have hpow := Real.rpow_le_rpow (by positivity) hto hr0.le
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr0.ne', Real.rpow_one,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    show 1 / 2 * r = r / 2 by ring] at hpow
  simpa [Real.rpow_two] using hpow

section LemmaThreeIter
variable {μ lam p ℓ : ℝ} {N : ℕ} {U : tPair(dθ, dx) → ℝ}
  {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}

private lemma lemma3_succ_step {q I0 : ℝ} (hU : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam_pos : 0 < lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hq1 : 1 < q)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) (hI0 : 0 ≤ I0) (k : ℕ)
    (Zk : Ω → tState(dθ, dx, N)) (hZk_meas : Measurable Zk)
    (hZk_int : Integrable (fun ω ↦ ‖Zk ω‖ ^ (2 * q)) P)
    (hind : IndepFun Zk (tIplaBMIncrement (tIplaScaledBM lam B) k) P)
    (hZk_le : ∫ ω, ‖Zk ω‖ ^ (2 * q) ∂P ≤ (I0 + tIplaURpowCoreConst q μ (tIplaDissipConst μ U)) *
      (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q) :
    let Zk1 : Ω → tState(dθ, dx, N) := fun ω ↦ Zk ω + lam • tIplaURescaleDrift μ lam p N U (Zk ω) +
      √(2 * lam / (N : ℝ) ^ (p + 1)) • tIplaBMIncrement (tIplaScaledBM lam B) k ω
    Integrable (fun ω ↦ ‖Zk1 ω‖ ^ (2 * q)) P ∧ ∫ ω, ‖Zk1 ω‖ ^ (2 * q) ∂P ≤
      (I0 + tIplaURpowCoreConst q μ (tIplaDissipConst μ U)) *
        (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hW := isStandardBrownianVec_tIplaScaledBM hlam_pos hB
  have hμ : 0 < μ := hU.2.1; have hq0 : 0 < q := zero_lt_one.trans hq1
  have h2q1 : 0 < 2 * q - 1 := by linarith
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hd_nn : 0 ≤ (dθ : ℝ) / (N : ℝ) + (dx : ℝ) := by positivity
  have hDq_ge : 1 ≤ (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q := Real.one_le_rpow (by linarith) hq0.le
  obtain ⟨hleff_pos, hleff_le⟩ := lam_eff_props hμ hN hlam_pos hlam
  let lam_eff := lam / (N : ℝ) ^ p; let α := lam_eff * μ / 2
  let Kq := q * (2 * q - 1) * (4 : ℝ) ^ (q - 1); let γ := μ / (4 * Kq * (1 - 1 / q))
  let Cb := (4 / μ) ^ (q - 1) * (2 * (tIplaDissipConst μ U + 1)) ^ q
  let CG := (Kq / q * γ ^ (-(q - 1)) + Kq * (1 / (4 * μ)) ^ (q - 1)) * (2 * (2 * q - 1)) ^ q
  let M := tIplaURpowCoreConst q μ (tIplaDissipConst μ U)
  have hα_le : α ≤ 1 := by
    have hμ_le : lam_eff * μ ≤ 1 / 4 := (le_div_iff₀ hμ).mp (hleff_le.trans_eq (by ring))
    dsimp [α]; linarith
  have hKq_pos : 0 < Kq := by dsimp [Kq]; positivity
  have h1q_pos : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq1)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let fΔ : tState(dθ, dx, N) → tState(dθ, dx, N) :=
    fun z ↦ z + lam • tIplaURescaleDrift μ lam p N U z
  have hfΔ_meas : Measurable fΔ :=
    measurable_id.add ((measurable_tIplaURescaleDrift μ lam p N U).const_smul lam)
  let Δ ω := fΔ (Zk ω); let c := √(2 * lam / (N : ℝ) ^ (p + 1))
  let G ω := c • tIplaBMIncrement (tIplaScaledBM lam B) k ω
  have hΔ_meas : Measurable Δ := hfΔ_meas.comp hZk_meas
  have hΔ_rpow ω : ‖Δ ω‖ ^ (2 * q) ≤ (1 - α) * ‖Zk ω‖ ^ (2 * q) + lam_eff * Cb :=
    norm_add_rpow_drift_step_le hU hN hlam_pos hlam hq1 (Zk ω)
  have hΔ_int : Integrable (fun ω ↦ ‖Δ ω‖ ^ (2 * q)) P := integrable_norm_rpow_of_le (f := Δ)
    hΔ_meas.aestronglyMeasurable ((hZk_int.const_mul (1 - α)).add (integrable_const _)) hΔ_rpow
  let δ := lam_eff * γ; let CG_lam := Kq * (1 / q) * δ ^ (-(q - 1)) + Kq
  have hKq_δ : Kq * (1 - 1 / q) * δ = α / 2 := by
    dsimp [δ, γ, α]; field_simp [hKq_pos.ne', h1q_pos.ne']; norm_num
  have hδ_neg : CG_lam =
      lam_eff ^ (-(q - 1)) * (Kq / q * γ ^ (-(q - 1)) + Kq * lam_eff ^ (q - 1)) := by
    dsimp [CG_lam, δ]; rw [Real.mul_rpow hleff_pos.le hγ_pos.le]
    have hl : lam_eff ^ (-(q - 1)) * lam_eff ^ (q - 1) = 1 := by
      rw [← Real.rpow_add hleff_pos, neg_add_cancel, Real.rpow_zero]
    linear_combination -Kq * hl
  let V ω := (2 * q * ‖Δ ω‖ ^ (2 * (q - 1))) • Δ ω
  have hV_fn_meas : Measurable (fun z : tState(dθ, dx, N) ↦
      (2 * q * ‖fΔ z‖ ^ (2 * (q - 1))) • fΔ z) :=
    ((hfΔ_meas.norm.pow_const (2 * (q - 1))).const_mul (2 * q)).smul hfΔ_meas
  have hpt ω : ‖Δ ω + G ω‖ ^ (2 * q) ≤
      (1 + α / 2) * ‖Δ ω‖ ^ (2 * q) + ⟪V ω, G ω⟫_ℝ + CG_lam * ‖G ω‖ ^ (2 * q) :=
    hilbert_rpow_young_step_le hq1 (mul_pos hleff_pos hγ_pos) hKq_δ (Δ ω) (G ω)
  have hV_int : Integrable V P := by
    refine ((integrable_const (1 : ℝ)).add hΔ_int |>.const_mul (2 * q)).mono'
      (hV_fn_meas.comp hZk_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hn : ‖V ω‖ = 2 * q * ‖Δ ω‖ ^ (2 * q - 1) := by
      dsimp [V]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]; congr 1
      by_cases h0 : ‖Δ ω‖ = 0
      · rw [h0, Real.zero_rpow (by linarith), mul_zero, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add_one h0]; congr 1; ring
    rw [hn]; exact mul_le_mul_of_nonneg_left
      (rpow_le_one_add_rpow (norm_nonneg _) (by linarith) (by linarith)) (by positivity)
  obtain ⟨hcross_int, hcross_zero⟩ := integral_inner_indep_bm_zero hW hV_int c k
    (hind.comp hV_fn_meas measurable_id)
  obtain ⟨hG_int0, hG_bd0⟩ := integrable_and_integral_scaled_sub_rpow_le p (2 * q) hlam_pos hN
    (by linarith : 0 < 2 * q) hB (k : ℝ) ((k : ℝ) + 1) (Nat.cast_nonneg k)
    (by linarith) (by linarith)
  have hG_int : Integrable (fun ω ↦ ‖G ω‖ ^ (2 * q)) P := hG_int0
  have hrhs_int : Integrable (fun ω ↦
      (1 + α / 2) * ‖Δ ω‖ ^ (2 * q) + ⟪V ω, G ω⟫_ℝ + CG_lam * ‖G ω‖ ^ (2 * q)) P :=
    ((hΔ_int.const_mul (1 + α / 2)).add hcross_int).add (hG_int.const_mul CG_lam)
  have hZ1_meas : Measurable (fun ω ↦ Δ ω + G ω) :=
    hΔ_meas.add ((measurable_tIplaBMIncrement hW k).const_smul c)
  have hZ1_int : Integrable (fun ω ↦ ‖Δ ω + G ω‖ ^ (2 * q)) P :=
    integrable_norm_rpow_of_le (f := fun ω ↦ Δ ω + G ω) hZ1_meas.aestronglyMeasurable hrhs_int hpt
  refine ⟨hZ1_int, ?_⟩
  have hint_mono := integral_mono hZ1_int hrhs_int hpt
  rw [integral_add₃ (hΔ_int.const_mul _) hcross_int (hG_int.const_mul _),
    integral_const_mul, integral_const_mul, hcross_zero, add_zero] at hint_mono
  have hΔ_int_le := integral_le_mul_add_const hΔ_int hZk_int hΔ_rpow
  have hG_int_le : ∫ ω, ‖G ω‖ ^ (2 * q) ∂P ≤
      (2 * (2 * q - 1)) ^ q * lam_eff ^ q * ((dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q := by
    rw [show (2 * q) / 2 = q by ring, max_eq_right (by linarith : 1 ≤ 2 * q - 1)] at hG_bd0
    exact hG_bd0
  have hpow : lam_eff ^ (-(q - 1)) * lam_eff ^ q = lam_eff := by
    rw [← Real.rpow_add hleff_pos, show -(q - 1) + q = 1 by ring, Real.rpow_one]
  have hlam_pow := Real.rpow_le_rpow hleff_pos.le hleff_le (by linarith : 0 ≤ q - 1)
  have hd_pow := Real.rpow_le_rpow hd_nn (by linarith : (dθ : ℝ) / N + dx ≤ 1 + dθ / N + dx) hq0.le
  have hCG_le : CG_lam * ∫ ω, ‖G ω‖ ^ (2 * q) ∂P ≤
      lam_eff * CG * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q := calc
    CG_lam * ∫ ω, ‖G ω‖ ^ (2 * q) ∂P
        ≤ CG_lam * ((2 * (2 * q - 1)) ^ q * lam_eff ^ q * ((dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q) :=
          mul_le_mul_of_nonneg_left hG_int_le (by dsimp [CG_lam]; positivity)
    _ = (lam_eff ^ (-(q - 1)) * lam_eff ^ q) * (Kq / q * γ ^ (-(q - 1)) + Kq * lam_eff ^ (q - 1)) *
          (2 * (2 * q - 1)) ^ q * ((dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q := by rw [hδ_neg]; ring
    _ ≤ lam_eff * CG * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q := by
        rw [hpow]; exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlam_pow hKq_pos.le))
          hleff_pos.le) (by positivity)) hd_pow (by positivity) (by positivity)).trans_eq
          (by dsimp [CG]; ring)
  have hα_pos : 0 < α := by dsimp [α, lam_eff]; positivity
  have hcontr : (1 + α / 2) * (1 - α) ≤ 1 - α / 2 := by nlinarith [sq_nonneg α]
  have hM_eq : lam_eff * (2 * Cb + CG) = (α / 2) * M := by
    change _ = (α / 2) * ((4 / μ) * (2 * Cb + CG)); dsimp [α]; field_simp [hμ.ne']; norm_num; ring
  have hΔ_tot : (1 + α / 2) * ∫ ω, ‖Δ ω‖ ^ (2 * q) ∂P ≤ (1 - α / 2) * ∫ ω, ‖Zk ω‖ ^ (2 * q) ∂P +
      lam_eff * (2 * Cb) * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_int_le (by linarith : 0 ≤ 1 + α / 2)
    have h2 : (1 + α / 2) * ((1 - α) * ∫ ω, ‖Zk ω‖ ^ (2 * q) ∂P) ≤
        (1 - α / 2) * ∫ ω, ‖Zk ω‖ ^ (2 * q) ∂P := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcontr
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have h3 : (1 + α / 2) * (lam_eff * Cb) ≤
        lam_eff * (2 * Cb) * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q :=
      ((mul_le_mul_of_nonneg_right (by linarith : 1 + α / 2 ≤ 2)
        (by dsimp [Cb]; positivity)).trans_eq (by ring)).trans
        (le_mul_of_one_le_right (by dsimp [Cb]; positivity) hDq_ge)
    linarith
  have hrec : ∫ ω, ‖Δ ω + G ω‖ ^ (2 * q) ∂P ≤ (1 - α / 2) * ∫ ω, ‖Zk ω‖ ^ (2 * q) ∂P +
      (α / 2) * M * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q :=
    (hint_mono.trans (add_le_add hΔ_tot hCG_le)).trans_eq (by rw [← hM_eq]; ring)
  have hmul_k := mul_le_mul_of_nonneg_left hZk_le (by linarith : 0 ≤ 1 - α / 2)
  have hI0_le : (1 - α / 2) * I0 ≤ I0 := mul_le_of_le_one_left hI0 (by linarith)
  have hmul_D := mul_le_mul_of_nonneg_right (by linarith :
    (1 - α / 2) * (I0 + M) + (α / 2) * M ≤ I0 + M) (by positivity :
    0 ≤ (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q)
  linarith

/-- Lemma 3: uniform-in-`(N, n, lam)` `2 * q`-th moment bound for
`tIplaURescaleIter` across **all real** `1 ≤ q ≤ 2 * (ℓ + 1)`. -/
theorem lemma3_tIPLAu_rpow_moment {q : ℝ} (hU : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam0 : 0 ≤ lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hz₀_fin : HasFiniteInitialMoment ℓ P z₀)
    (hz₀_meas : Measurable z₀) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * (ℓ + 1)) (n : ℕ) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    Integrable (fun ω ↦ ‖Z n ω‖ ^ (2 * q)) P ∧ ∫ ω, ‖Z n ω‖ ^ (2 * q) ∂P ≤
        (∫ ω, ‖z₀ ω‖ ^ (2 * q) ∂P + tIplaURpowConst q μ (tIplaDissipConst μ U)) *
          (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure; have hμ : 0 < μ := hU.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  intro Z; rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · have hz₀_mem : MemLp z₀ 2 P := (memLp_two_iff_integrable_sq_norm hz₀_fin.1).mpr
      (by simpa using hz₀_fin.integrable_rpow_two_mul (q := 1) le_rfl hq2)
    obtain ⟨hmem, hadd⟩ := lemma2_sq_moment_of_memLp hU hN hlam0 hlam hz₀_mem hz₀_meas hB hzB n
    have hint2 : Integrable (fun ω ↦ ‖Z n ω‖ ^ (2 * (1 : ℝ))) P := by
      simpa [Z] using (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have h4μ_le : (4 / μ) * (tIplaDissipConst μ U + 1) ≤
        tIplaURpowConst 1 μ (tIplaDissipConst μ U) := le_max_left _ _
    have hI0_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hd_nn : 0 ≤ (dθ : ℝ) / (N : ℝ) + (dx : ℝ) := by positivity
    have hbd : 0 ≤ (4 / μ) * tIplaDissipConst μ U := by positivity
    refine ⟨hint2, ?_⟩; simp only [mul_one, Real.rpow_one, Real.rpow_two]
    exact (hadd.trans (by nlinarith [mul_nonneg hI0_nn hd_nn, mul_nonneg hbd hd_nn])).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl h4μ_le) (by positivity))
  · have hq0 : 0 < q := zero_lt_one.trans hq1_lt; have h2q1 : 0 < 2 * q - 1 := by linarith
    have hDq_ge : 1 ≤ (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q :=
      Real.one_le_rpow (by linarith [show 0 ≤ (dθ : ℝ) / (N : ℝ) + (dx : ℝ) by positivity]) hq0.le
    have hz₀_int := hz₀_fin.integrable_rpow_two_mul hq1_lt.le hq2
    have hI0_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ (2 * q) ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · rw [(funext fun ω ↦ tIplaURescaleIter_zero_step μ p hN U _ (z₀ ω) n : Z n = z₀)]
      exact ⟨hz₀_int, (le_add_of_nonneg_right (tIplaURpowConst_nonneg hμ hb_nn)).trans
        (le_mul_of_one_le_right (add_nonneg hI0_nn (tIplaURpowConst_nonneg hμ hb_nn)) hDq_ge)⟩
    · have hW := isStandardBrownianVec_tIplaScaledBM hlam_pos hB
      have hzW := indepFun_tIplaScaledBM lam hzB
      let M := tIplaURpowCoreConst q μ (tIplaDissipConst μ U)
      have hM_nn : 0 ≤ M := by
        have h1q : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq1_lt)
        dsimp [M, tIplaURpowCoreConst]; positivity
      have h_ind : ∀ k, Integrable (fun ω ↦ ‖Z k ω‖ ^ (2 * q)) P ∧ ∫ ω, ‖Z k ω‖ ^ (2 * q) ∂P ≤
          (∫ ω, ‖z₀ ω‖ ^ (2 * q) ∂P + M) * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ q := by
        intro k; induction k with
        | zero =>
          rw [(funext fun ω ↦ tIplaURescaleIter_zero μ lam p hN U _ (z₀ ω) : Z 0 = z₀)]
          exact ⟨hz₀_int, (le_add_of_nonneg_right hM_nn).trans
            (le_mul_of_one_le_right (add_nonneg hI0_nn hM_nn) hDq_ge)⟩
        | succ k ih =>
          rw [(funext fun ω ↦ tIplaURescaleIter_succ μ lam p hN U _ (z₀ ω) k : Z (k + 1) = fun ω ↦
            Z k ω + lam • tIplaURescaleDrift μ lam p N U (Z k ω) +
              √(2 * lam / (N : ℝ) ^ (p + 1)) • tIplaBMIncrement (tIplaScaledBM lam B) k ω)]
          exact lemma3_succ_step hU hN hlam_pos hlam hq1_lt hB hI0_nn k (Z k)
            (measurable_tIplaURescaleIter μ lam p N U (measurable_tIplaBMIncrement hW) hz₀_meas k)
            ih.1 (indepFun_tIplaURescaleIter_tIplaBMIncrement μ lam p N U hW hz₀_meas hzW k) ih.2
      exact ⟨(h_ind n).1, (h_ind n).2.trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (le_max_right _ _)) (by positivity))⟩

/-- Lemma 3 specialization at `q = 2 * (ℓ + 1)` (`4 * (ℓ + 1)`-th moment). -/
theorem lemma3_tIPLAu_four_add_moment (hU : HasStrongConvexGrad μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 ≤ ℓ) (hz₀_fin : HasFiniteInitialMoment ℓ P z₀)
    (hz₀_meas : Measurable z₀) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    Integrable (fun ω ↦ ‖Z n ω‖ ^ (4 * (ℓ + 1))) P ∧ ∫ ω, ‖Z n ω‖ ^ (4 * (ℓ + 1)) ∂P ≤
        (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P +
          tIplaURpowConst (2 * (ℓ + 1)) μ (tIplaDissipConst μ U)) *
          (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * (ℓ + 1)) := by
  simpa only [show 2 * (2 * (ℓ + 1)) = 4 * (ℓ + 1) by ring] using lemma3_tIPLAu_rpow_moment
    hU hN hlam0 hlam hz₀_fin hz₀_meas hB hzB (q := 2 * (ℓ + 1)) (by linarith) le_rfl n

/-- Lemma 3 specialization at `4 * ℓ` (`ℓ > 0`) for all `ℓ > 0`. -/
theorem lemma3_tIPLAu_four_ell_moment (hU : HasStrongConvexGrad μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 < ℓ) (hz₀_fin : HasFiniteInitialMoment ℓ P z₀)
    (hz₀_meas : Measurable z₀) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    Integrable (fun ω ↦ ‖Z n ω‖ ^ (4 * ℓ)) P ∧ ∫ ω, ‖Z n ω‖ ^ (4 * ℓ) ∂P ≤
        (1 + ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P + tIplaUFourellConst ℓ μ (tIplaDissipConst μ U)) *
          (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * ℓ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure; have hμ : 0 < μ := hU.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  by_cases hhalf : 1 / 2 ≤ ℓ
  · obtain ⟨hint, hle⟩ := lemma3_tIPLAu_rpow_moment hU hN hlam0 hlam hz₀_fin hz₀_meas hB hzB
      (q := 2 * ℓ) (by linarith) (by linarith) n
    rw [show 2 * (2 * ℓ) = 4 * ℓ by ring] at hint hle
    have hz0 := (integrable_and_integral_z0_rpow_le_four_add hz₀_fin (r := 4 * ℓ)
      (by linarith) (by linarith)).2
    have hC : tIplaURpowConst (2 * ℓ) μ (tIplaDissipConst μ U) ≤
        tIplaUFourellConst ℓ μ (tIplaDissipConst μ U) := le_max_right _ _
    exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  · have hlt : ℓ < 1 / 2 := lt_of_not_ge hhalf
    obtain ⟨hmem2, hle2⟩ := lemma2_tIPLAu_sq_moment hU hN hlam0 hlam hℓ.le hz₀_fin hz₀_meas hB hzB n
    obtain ⟨hint4ℓ, hle4ℓ⟩ := integral_rpow_le_of_memLp_two hmem2 (by linarith : 0 < 4 * ℓ)
      (by linarith)
    rw [show (4 * ℓ) / 2 = 2 * ℓ by ring] at hle4ℓ
    refine ⟨hint4ℓ, hle4ℓ.trans ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hle2
      (by linarith)).trans ?_)⟩
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hz0 := (integrable_and_integral_z0_rpow_le_four_add hz₀_fin (r := 2) zero_le_two
      (by linarith)).2
    have hF : (4 / μ) * (tIplaDissipConst μ U + 1) + 1 ≤
        tIplaUFourellConst ℓ μ (tIplaDissipConst μ U) := le_max_left _ _
    have hF_nn := tIplaUFourellConst_nonneg (ℓ := ℓ) hμ hb_nn
    have hI_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hbase : ∫ ω, ‖z₀ ω‖ ^ 2 ∂P + (4 / μ) * (tIplaDissipConst μ U + 1) ≤
        1 + ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P + tIplaUFourellConst ℓ μ (tIplaDissipConst μ U) := by
      simp only [Real.rpow_two] at hz0; linarith
    have hr1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 +
      ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P + tIplaUFourellConst ℓ μ (tIplaDissipConst μ U))
      (by linarith : 2 * ℓ ≤ 1)
    rw [Real.rpow_one] at hr1
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow (by positivity) hbase (by linarith)).trans hr1) (by positivity)

end LemmaThreeIter
end LemmaThree

/-! ### Part 4: Lemma 4 and continuous interpolation `tIplaURescaleInterp` bounds -/

section LemmaFourAndInterp
variable {dθ dx : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Explicit `(N, n, lam, dθ, dx)`-independent constant for the `L⁴` increment bound. -/
def tIplaUIncrConst (μ b : ℝ) : ℝ := 4 * μ ^ 2 * tIplaURpowConst 2 μ b + 352

/-- Nonnegativity of `tIplaUIncrConst` when `0 < μ` and `0 ≤ b`. -/
theorem tIplaUIncrConst_nonneg {μ b : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) : 0 ≤ tIplaUIncrConst μ b := by
  have := tIplaURpowConst_nonneg (q := 2) hμ hb; dsimp [tIplaUIncrConst]; positivity

/-- Monotonicity of `tIplaUIncrConst` in `b`. -/
theorem tIplaUIncrConst_mono_b {μ b₁ b₂ : ℝ} (hμ : 0 < μ) (hb1 : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    tIplaUIncrConst μ b₁ ≤ tIplaUIncrConst μ b₂ := by
  dsimp only [tIplaUIncrConst]; gcongr; exact tIplaURpowConst_mono_b zero_le_two hμ hb1 hb

/-- Explicit `(N, t, lam, dθ, dx)`-independent constant for the `4 * ℓ`-th moment of `Z̄ t`. -/
def tIplaUInterpFourEllConst (ℓ μ b : ℝ) : ℝ :=
  (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) * (1 + tIplaUFourellConst ℓ μ b) +
    (1 / (2 * μ)) ^ (2 * ℓ) + (2 * max 1 (4 * ℓ - 1)) ^ (2 * ℓ) * (1 / (4 * μ)) ^ (2 * ℓ))

/-- Nonnegativity of `tIplaUInterpFourEllConst` when `0 < μ` and `0 ≤ b`. -/
theorem tIplaUInterpFourEllConst_nonneg {ℓ μ b : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) :
    0 ≤ tIplaUInterpFourEllConst ℓ μ b := by
  have := tIplaUFourellConst_nonneg (ℓ := ℓ) hμ hb; dsimp [tIplaUInterpFourEllConst]; positivity

/-- Monotonicity of `tIplaUInterpFourEllConst` in `b`. -/
theorem tIplaUInterpFourEllConst_mono_b {ℓ μ b₁ b₂ : ℝ} (hℓ : 0 ≤ ℓ) (hμ : 0 < μ) (hb1 : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) : tIplaUInterpFourEllConst ℓ μ b₁ ≤ tIplaUInterpFourEllConst ℓ μ b₂ := by
  dsimp only [tIplaUInterpFourEllConst]; have := tIplaUFourellConst_mono_b hℓ hμ hb1 hb; gcongr

private lemma isStandardBrownianVec_init_and_cont {N : ℕ} {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    (∀ ω, B 0 ω = 0) ∧ (∀ ω, Continuous (fun t ↦ B t ω)) :=
  ⟨fun ω ↦ by simpa [tIplaVecToFinBM_apply] using
      congrArg (tIplaStateEquivFin dθ dx N).symm (hB.init_zero ω),
   fun ω ↦ (funext fun t ↦ (tIplaFinToVecBM_tIplaVecToFinBM B t ω).symm) ▸
      (tIplaStateEquivFin dθ dx N).symm.continuous.comp (hB.continuous_path ω)⟩

omit [MeasurableSpace Ω] in
/-- Exact increment decomposition `Z̄ t ω - Z ⌊t⌋₊ ω` for `tIplaURescaleInterp` at `0 ≤ t`. -/
theorem tIplaURescaleInterp_sub_floor_eq (μ lam p : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) {B : ℝ → Ω → tState(dθ, dx, N)} (hB0 : ∀ ω, B 0 ω = 0)
    (hB_cont : ∀ ω, Continuous (fun s ↦ B s ω)) (z₀ : Ω → tState(dθ, dx, N))
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - tIplaURescaleIter μ lam p N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊t⌋₊ =
      (t - (⌊t⌋₊ : ℝ)) • lam • tIplaURescaleDrift μ lam p N U (tIplaURescaleIter μ lam p N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊t⌋₊) +
      Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) •
        (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω) := by
  have hsub := sub_eulerGridFloor_eq_of_isAdditiveNoiseProcess one_pos
    (isAdditiveNoiseProcess_tIplaURescaleInterp t μ lam p N U hB0 hB_cont (z₀ ω)) ⟨ht, le_rfl⟩ ω
  rw [eulerGridFloor_of_pos one_pos t, div_one, one_mul] at hsub
  have h1 v : (√(2 * lam / (N : ℝ) ^ (p + 1)) • Matrix.toEuclideanLin
      (1 : Matrix (Fin (dθ + N * dx)) _ ℝ)) v = √(2 * lam / (N : ℝ) ^ (p + 1)) • v := by
    rw [LinearMap.smul_apply, toEuclideanLin_one]
  simpa only [map_sub, map_add, map_smul, Function.comp_apply, h1, tIplaVecToFinBM_apply,
    LinearIsometryEquiv.symm_apply_apply, tIplaURescaleInterp_nat μ lam p hN, ← smul_sub] using
    congrArg (tIplaStateEquivFin dθ dx N).symm hsub

private lemma measurable_tIplaScaledBM_eval {N : ℕ} (lam s : ℝ) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    Measurable (fun ω ↦ tIplaScaledBM lam B s ω) := by
  have h1 : Measurable (fun ω ↦ B (lam * s) ω) := by
    simpa only [Function.comp_def, tIplaVecToFinBM_apply, LinearIsometryEquiv.symm_apply_apply]
      using (tIplaStateEquivFin dθ dx N).symm.continuous.measurable.comp
        (hB.measurable_eval (lam * s))
  simpa only [tIplaScaledBM_apply, Function.comp_def] using
    (continuous_const_smul (Real.sqrt lam)⁻¹).measurable.comp h1

private lemma measurable_tIplaU_Z {μ lam p : ℝ} {N : ℕ} (hlam : 0 < lam) (U : tPair(dθ, dx) → ℝ)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) (n : ℕ) :
    Measurable (fun ω ↦ tIplaURescaleIter μ lam p N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) n) :=
  measurable_tIplaURescaleIter μ lam p N U
    (measurable_tIplaBMIncrement (isStandardBrownianVec_tIplaScaledBM hlam hB)) hz₀ n

private lemma norm_drift_add_pow_four_le {μ lam p c : ℝ} {N : ℕ} {U : tPair(dθ, dx) → ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hlam_pos : 0 < lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (z g : tState(dθ, dx, N)) :
    ‖c • lam • tIplaURescaleDrift μ lam p N U z + g‖ ^ 4 ≤
      (lam / (N : ℝ) ^ p) ^ 2 * (4 * μ ^ 2 * ‖z‖ ^ 4 + 64) + 8 * ‖g‖ ^ 4 := by
  obtain ⟨hleff_pos, hleff_le⟩ := lam_eff_props hμ hN hlam_pos hlam
  let lam_eff := lam / (N : ℝ) ^ p
  have hc_le : ‖c • lam • tIplaURescaleDrift μ lam p N U z‖ ≤
      ‖lam • tIplaURescaleDrift μ lam p N U z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc0]; exact mul_le_of_le_one_left (norm_nonneg _) hc1
  have h4 := pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (norm_nonneg _) hc_le 2).trans
    (norm_sq_smul_tIplaURescaleDrift_le μ p hN hlam_pos U z)) 2
  rw [← pow_mul] at h4
  have hμ_le : lam_eff * μ ≤ 1 / 4 := (le_div_iff₀ hμ).mp (hleff_le.trans_eq (by ring))
  have hleff_sq : lam_eff ^ 2 * μ ^ 2 ≤ 1 / 16 := by nlinarith [mul_pos hleff_pos hμ]
  have h8 : 8 * lam_eff ^ 4 * μ ^ 4 * ‖z‖ ^ 4 ≤ (1 / 2 : ℝ) * lam_eff ^ 2 * μ ^ 2 * ‖z‖ ^ 4 :=
    by nlinarith [mul_le_mul_of_nonneg_right hleff_sq (mul_nonneg (sq_nonneg lam_eff)
      (pow_nonneg (norm_nonneg z) 4)), pow_nonneg (norm_nonneg z) 4]
  nlinarith [norm_add_pow_four_le (c • lam • tIplaURescaleDrift μ lam p N U z) g,
    sq_nonneg (2 * lam_eff ^ 2 * μ ^ 2 * ‖z‖ ^ 2 - 2 * lam_eff)]

private lemma norm_smul_tIplaURescaleDrift_le {μ lam p : ℝ} {N : ℕ} (hμ : 0 < μ) (hN : 0 < N)
    (hlam_pos : 0 < lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (U : tPair(dθ, dx) → ℝ)
    (z : tState(dθ, dx, N)) :
    ‖lam • tIplaURescaleDrift μ lam p N U z‖ ≤ ‖z‖ + √(1 / (2 * μ)) := by
  obtain ⟨hleff_pos, hleff_le⟩ := lam_eff_props hμ hN hlam_pos hlam
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hμ_le : (lam / (N : ℝ) ^ p) * μ ≤ 1 / 4 := (le_div_iff₀ hμ).mp (hleff_le.trans_eq (by ring))
  have h1 : 2 * (lam / (N : ℝ) ^ p) ^ 2 * μ ^ 2 ≤ 1 := by nlinarith [mul_pos hleff_pos hμ]
  have h2 : 2 * (lam / (N : ℝ) ^ p) ≤ 1 / (2 * μ) :=
    (mul_le_mul_of_nonneg_left hleff_le zero_le_two).trans_eq (by ring)
  rw [add_sq, Real.sq_sqrt (by positivity)]
  nlinarith [norm_sq_smul_tIplaURescaleDrift_le μ p hN hlam_pos U z, sq_nonneg ‖z‖,
    mul_nonneg (norm_nonneg z) (Real.sqrt_nonneg (1 / (2 * μ)))]

section LemmaFourIter
variable {μ lam p ℓ : ℝ} {N : ℕ} {U : tPair(dθ, dx) → ℝ}
  {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}

private lemma integrable_and_integral_drift_step_pow_four {c : ℝ} (hU : HasStrongConvexGrad μ U)
    (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 ≤ ℓ)
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht1 : t - s ≤ 1) (n : ℕ) :
    Integrable (fun ω ↦ ‖c • lam • tIplaURescaleDrift μ lam p N U
        (tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω)
          (z₀ ω) n) + √(2 * lam / (N : ℝ) ^ (p + 1)) •
          (tIplaScaledBM lam B t ω - tIplaScaledBM lam B s ω)‖ ^ 4) P ∧
      ∫ ω, ‖c • lam • tIplaURescaleDrift μ lam p N U
          (tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω)
            (z₀ ω) n) + √(2 * lam / (N : ℝ) ^ (p + 1)) •
            (tIplaScaledBM lam B t ω - tIplaScaledBM lam B s ω)‖ ^ 4 ∂P ≤
        (lam / (N : ℝ) ^ p) ^ 2 * (4 * μ ^ 2 * ∫ ω, ‖z₀ ω‖ ^ 4 ∂P +
          tIplaUIncrConst μ (tIplaDissipConst μ U)) * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ 2 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure; have hμ : 0 < μ := hU.2.1
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · simp only [zero_smul, smul_zero, mul_zero, zero_div, Real.sqrt_zero, add_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact ⟨integrable_zero _ _ P, by simp⟩
  · let Z_n ω :=
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) n
    let G ω := √(2 * lam / (N : ℝ) ^ (p + 1)) • (tIplaScaledBM lam B t ω - tIplaScaledBM lam B s ω)
    let D ω := c • lam • tIplaURescaleDrift μ lam p N U (Z_n ω) + G ω
    let lam_eff := lam / (N : ℝ) ^ p
    have hD_meas : Measurable D :=
      (((measurable_tIplaURescaleDrift μ lam p N U).comp (measurable_tIplaU_Z hlam_pos U hz₀_meas
        hB n)).const_smul lam |>.const_smul c).add (((measurable_tIplaScaledBM_eval lam t hB).sub
          (measurable_tIplaScaledBM_eval lam s hB)).const_smul (√(2 * lam / (N : ℝ) ^ (p + 1))))
    obtain ⟨hZ4_int, hZ4_le⟩ := lemma3_tIPLAu_rpow_moment hU hN hlam0 hlam hz₀_fin hz₀_meas hB hzB
      (q := 2) (by norm_num) (by linarith) n
    obtain ⟨hG4_int, hG4_le⟩ := integrable_and_integral_scaled_sub_rpow_le p 4 hlam_pos hN
      (by norm_num : (0 : ℝ) < 4) hB s t hs hst ht1
    rw [show (4 : ℝ) / 2 = 2 by norm_num, show max (1 : ℝ) (4 - 1) = 3 by norm_num] at hG4_le
    simp only [show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two]
      at hZ4_int hZ4_le hG4_int hG4_le
    let g1 ω := lam_eff ^ 2 * (4 * μ ^ 2 * ‖Z_n ω‖ ^ 4 + 64)
    have hpt ω : ‖D ω‖ ^ 4 ≤ g1 ω + 8 * ‖G ω‖ ^ 4 :=
      norm_drift_add_pow_four_le hμ hN hlam_pos hlam hc0 hc1 (Z_n ω) (G ω)
    have hg1_int : Integrable g1 P :=
      ((hZ4_int.const_mul (4 * μ ^ 2)).add (integrable_const (64 : ℝ))).const_mul (lam_eff ^ 2)
    have hrhs_int : Integrable (fun ω ↦ g1 ω + 8 * ‖G ω‖ ^ 4) P := hg1_int.add (hG4_int.const_mul 8)
    have hD4_int : Integrable (fun ω ↦ ‖D ω‖ ^ 4) P := by
      simpa only [Real.rpow_natCast] using integrable_norm_rpow_of_le (f := D) (r := (4 : ℕ))
        hD_meas.aestronglyMeasurable hrhs_int fun ω ↦ by simpa only [Real.rpow_natCast] using hpt ω
    refine ⟨hD4_int, ?_⟩
    have hm := integral_mono hD4_int hrhs_int hpt
    have hg1_eq : ∫ ω, g1 ω ∂P = lam_eff ^ 2 * (4 * μ ^ 2 * ∫ ω, ‖Z_n ω‖ ^ 4 ∂P + 64) := by
      dsimp [g1]; rw [integral_const_mul, integral_add (hZ4_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [integral_add hg1_int (hG4_int.const_mul 8), hg1_eq, integral_const_mul] at hm
    have hd_nn : 0 ≤ (dθ : ℝ) / (N : ℝ) + (dx : ℝ) := by positivity
    have h1d : (1 : ℝ) ≤ (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ 2 := by nlinarith
    have hd2 : ((dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ 2 ≤ (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ 2 := by
      nlinarith
    have hZ_step : 4 * μ ^ 2 * ∫ ω, ‖Z_n ω‖ ^ 4 ∂P + 64 ≤ (4 * μ ^ 2 * (∫ ω, ‖z₀ ω‖ ^ 4 ∂P +
        tIplaURpowConst 2 μ (tIplaDissipConst μ U)) + 64) *
        (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hZ4_le (by positivity : 0 ≤ 4 * μ ^ 2),
        le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 64) h1d]
    have hG_step : 8 * ∫ ω, ‖G ω‖ ^ 4 ∂P ≤
        288 * lam_eff ^ 2 * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ 2 := by
      have hg' : ∫ ω, ‖G ω‖ ^ 4 ∂P ≤ 36 * lam_eff ^ 2 * ((dθ : ℝ) / N + dx) ^ 2 :=
        hG4_le.trans_eq (by dsimp [lam_eff]; norm_num)
      exact (mul_le_mul_of_nonneg_left (hg'.trans (mul_le_mul_of_nonneg_left hd2 (by positivity)))
        (by norm_num)).trans_eq (by ring)
    exact (hm.trans (add_le_add (mul_le_mul_of_nonneg_left hZ_step (sq_nonneg lam_eff))
      hG_step)).trans_eq (by dsimp [tIplaUIncrConst]; ring)

/-- Lemma 4 (ll. 1069–1119): uniform-in-`(N, n, lam)` `L⁴` one-step increment bound. -/
theorem lemma4_tIPLAu_increment_l4 (hU : HasStrongConvexGrad μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 ≤ ℓ) (hz₀_fin : HasFiniteInitialMoment ℓ P z₀)
    (hz₀_meas : Measurable z₀) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (n : ℕ) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    Integrable (fun ω ↦ ‖Z (n + 1) ω - Z n ω‖ ^ 4) P ∧ ∫ ω, ‖Z (n + 1) ω - Z n ω‖ ^ 4 ∂P ≤
        (lam / (N : ℝ) ^ p) ^ 2 * (4 * μ ^ 2 * ∫ ω, ‖z₀ ω‖ ^ 4 ∂P +
          tIplaUIncrConst μ (tIplaDissipConst μ U)) * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ 2 := by
  intro Z
  rw [show (fun ω ↦ ‖Z (n + 1) ω - Z n ω‖ ^ 4) = fun ω ↦ ‖(1 : ℝ) • lam •
      tIplaURescaleDrift μ lam p N U (Z n ω) + √(2 * lam / (N : ℝ) ^ (p + 1)) •
        (tIplaScaledBM lam B ((n : ℝ) + 1) ω - tIplaScaledBM lam B (n : ℝ) ω)‖ ^ 4 from
    funext fun ω ↦ congrArg (fun x ↦ ‖x‖ ^ 4) (by
      dsimp only [Z]
      rw [tIplaURescaleIter_succ μ lam p hN, tIplaBMIncrement_apply, one_smul]; abel)]
  exact integrable_and_integral_drift_step_pow_four hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB
    hzB zero_le_one le_rfl (n : ℝ) ((n : ℝ) + 1) (Nat.cast_nonneg n) (by linarith) (by linarith) n

private lemma interp_sub_floor_pow_four_pack (hU : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam0 : 0 ≤ lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 ≤ ℓ)
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    Integrable (fun ω ↦ ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - Z ⌊t⌋₊ ω‖ ^ 4) P ∧
      ∫ ω, ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - Z ⌊t⌋₊ ω‖ ^ 4 ∂P ≤
        (lam / (N : ℝ) ^ p) ^ 2 * (4 * μ ^ 2 * ∫ ω, ‖z₀ ω‖ ^ 4 ∂P +
          tIplaUIncrConst μ (tIplaDissipConst μ U)) * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ 2 := by
  intro Z; obtain ⟨hB0, hB_cont⟩ := isStandardBrownianVec_init_and_cont hB
  rw [show (fun ω ↦ ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - Z ⌊t⌋₊ ω‖ ^ 4) =
      fun ω ↦ ‖(t - (⌊t⌋₊ : ℝ)) • lam • tIplaURescaleDrift μ lam p N U (Z ⌊t⌋₊ ω) +
        √(2 * lam / (N : ℝ) ^ (p + 1)) •
          (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω)‖ ^ 4 from
    funext fun ω ↦ congrArg (fun x ↦ ‖x‖ ^ 4)
      (tIplaURescaleInterp_sub_floor_eq μ lam p hN U hB0 hB_cont z₀ ht ω)]
  exact integrable_and_integral_drift_step_pow_four hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB hzB
    (sub_nonneg.mpr (Nat.floor_le ht)) (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le)
    (⌊t⌋₊ : ℝ) t (Nat.cast_nonneg ⌊t⌋₊) (Nat.floor_le ht)
    (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le) ⌊t⌋₊

/-- `L⁴` integrability of the interpolation increment `Z̄ t - Z ⌊t⌋₊` for `0 ≤ t`. -/
theorem integrable_tIplaURescaleInterp_sub_floor_pow_four (hU : HasStrongConvexGrad μ U)
    (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 ≤ ℓ)
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    Integrable (fun ω ↦ ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - Z ⌊t⌋₊ ω‖ ^ 4) P :=
  (interp_sub_floor_pow_four_pack hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB hzB ht).1

/-- Uniform-in-`(N, t, lam)` `L⁴` bound on `Z̄ t - Z ⌊t⌋₊` for `0 ≤ t`. -/
theorem integral_tIplaURescaleInterp_sub_floor_pow_four_le (hU : HasStrongConvexGrad μ U)
    (hN : 0 < N) (hlam0 : 0 ≤ lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 ≤ ℓ)
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    let Z : ℕ → Ω → tState(dθ, dx, N) := fun k ω ↦
      tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
    ∫ ω, ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - Z ⌊t⌋₊ ω‖ ^ 4 ∂P ≤
      (lam / (N : ℝ) ^ p) ^ 2 * (4 * μ ^ 2 * ∫ ω, ‖z₀ ω‖ ^ 4 ∂P +
        tIplaUIncrConst μ (tIplaDissipConst μ U)) * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ 2 :=
  (interp_sub_floor_pow_four_pack hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB hzB ht).2

private lemma tIplaURescaleInterp_four_ell_pack (hU : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam0 : 0 ≤ lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 < ℓ)
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω‖ ^ (4 * ℓ)) P ∧
      ∫ ω, ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω‖ ^ (4 * ℓ) ∂P ≤
        ((6 : ℝ) ^ (4 * ℓ) * ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P +
          tIplaUInterpFourEllConst ℓ μ (tIplaDissipConst μ U)) *
          (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * ℓ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure; have hμ : 0 < μ := hU.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  obtain ⟨hB0, hB_cont⟩ := isStandardBrownianVec_init_and_cont hB
  have hd_nn : 0 ≤ (dθ : ℝ) / (N : ℝ) + (dx : ℝ) := by positivity
  have hD2ℓ_ge : 1 ≤ (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * ℓ) :=
    Real.one_le_rpow (by linarith) (by positivity)
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · have hzeq ω : tIplaURescaleInterp μ 0 p N U B (z₀ ω) t ω = z₀ ω := by
      have hs := tIplaURescaleInterp_sub_floor_eq μ 0 p hN U hB0 hB_cont z₀ ht ω
      rw [tIplaURescaleIter_zero_step μ p hN] at hs; simpa [sub_eq_zero] using hs
    obtain ⟨hint, hle⟩ := integrable_and_integral_z0_rpow_le_four_add hz₀_fin (r := 4 * ℓ)
      (by positivity) (by linarith)
    have h6_ge : (1 : ℝ) ≤ (6 : ℝ) ^ (4 * ℓ) := Real.one_le_rpow (by norm_num) (by positivity)
    have h1_le : 1 ≤ tIplaUInterpFourEllConst ℓ μ (tIplaDissipConst μ U) := by
      have h3 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by positivity : 0 ≤ 4 * ℓ)
      have h2 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ 4 * ℓ)
      have := tIplaUFourellConst_nonneg (ℓ := ℓ) hμ hb_nn; dsimp [tIplaUInterpFourEllConst]
      calc (1 : ℝ) = 1 * (1 * (1 + 0) + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> positivity
    have hI_nn : 0 ≤ ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hbd : 1 + ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P ≤ (6 : ℝ) ^ (4 * ℓ) *
        ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P + tIplaUInterpFourEllConst ℓ μ (tIplaDissipConst μ U) := by
      nlinarith
    simp_rw [hzeq]
    exact ⟨hint, hle.trans (hbd.trans (le_mul_of_one_le_right (by positivity) hD2ℓ_ge))⟩
  · let Z_fl ω := tIplaURescaleIter μ lam p N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) ⌊t⌋₊
    let c := √(2 * lam / (N : ℝ) ^ (p + 1))
    let G ω := c • (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω)
    have hZ_meas : Measurable Z_fl := measurable_tIplaU_Z hlam_pos U hz₀_meas hB ⌊t⌋₊
    have hZbar_eq ω : tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω =
        Z_fl ω + (t - (⌊t⌋₊ : ℝ)) • lam • tIplaURescaleDrift μ lam p N U (Z_fl ω) + G ω := by
      rw [eq_add_of_sub_eq (tIplaURescaleInterp_sub_floor_eq μ lam p hN U hB0 hB_cont z₀ ht ω)]
      abel
    have hZbar_meas : Measurable (fun ω ↦ tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω) := by
      rw [funext hZbar_eq]
      exact (hZ_meas.add (((measurable_tIplaURescaleDrift μ lam p N U).comp hZ_meas).const_smul
        lam |>.const_smul (t - (⌊t⌋₊ : ℝ)))).add (((measurable_tIplaScaledBM_eval lam t hB).sub
          (measurable_tIplaScaledBM_eval lam (⌊t⌋₊ : ℝ) hB)).const_smul c)
    obtain ⟨_, hleff_le⟩ := lam_eff_props hμ hN hlam_pos hlam
    have hpt_norm ω : ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω‖ ≤
        2 * ‖Z_fl ω‖ + √(1 / (2 * μ)) + ‖G ω‖ := by
      rw [hZbar_eq ω]
      have h3 : ‖(t - (⌊t⌋₊ : ℝ)) • lam • tIplaURescaleDrift μ lam p N U (Z_fl ω)‖ ≤
          ‖lam • tIplaURescaleDrift μ lam p N U (Z_fl ω)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le)
      linarith [norm_add_le (Z_fl ω + (t - (⌊t⌋₊ : ℝ)) • lam •
          tIplaURescaleDrift μ lam p N U (Z_fl ω)) (G ω),
        norm_add_le (Z_fl ω) ((t - (⌊t⌋₊ : ℝ)) • lam • tIplaURescaleDrift μ lam p N U (Z_fl ω)),
        norm_smul_tIplaURescaleDrift_le hμ hN hlam_pos hlam U (Z_fl ω)]
    have hpt_rpow ω : ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω‖ ^ (4 * ℓ) ≤
        (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) * ‖Z_fl ω‖ ^ (4 * ℓ) +
          (1 / (2 * μ)) ^ (2 * ℓ) + ‖G ω‖ ^ (4 * ℓ)) := by
      have hr2 := add_three_rpow_le (by positivity : 0 ≤ 2 * ‖Z_fl ω‖)
        (Real.sqrt_nonneg (1 / (2 * μ))) (norm_nonneg (G ω)) (by positivity : 0 ≤ 4 * ℓ)
      have hsq : (√(1 / (2 * μ))) ^ (4 * ℓ) = (1 / (2 * μ)) ^ (2 * ℓ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
      rw [Real.mul_rpow zero_le_two (norm_nonneg _), hsq] at hr2
      exact (Real.rpow_le_rpow (norm_nonneg _) (hpt_norm ω) (by positivity)).trans hr2
    obtain ⟨hZ4ℓ_int, hZ4ℓ_le⟩ :=
      lemma3_tIPLAu_four_ell_moment hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB hzB ⌊t⌋₊
    obtain ⟨hG4ℓ_int, hG4ℓ_bd⟩ := integrable_and_integral_scaled_sub_rpow_le p (4 * ℓ) hlam_pos hN
      (by positivity : 0 < 4 * ℓ) hB (⌊t⌋₊ : ℝ) t (Nat.cast_nonneg ⌊t⌋₊) (Nat.floor_le ht)
      (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le)
    have hrhs_int : Integrable (fun ω ↦ (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) *
        ‖Z_fl ω‖ ^ (4 * ℓ) + (1 / (2 * μ)) ^ (2 * ℓ) + ‖G ω‖ ^ (4 * ℓ))) P :=
      (((hZ4ℓ_int.const_mul _).add (integrable_const _)).add hG4ℓ_int).const_mul _
    have hZbar_int := integrable_norm_rpow_of_le
      (f := fun ω ↦ tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω)
      hZbar_meas.aestronglyMeasurable hrhs_int hpt_rpow
    refine ⟨hZbar_int, ?_⟩
    have hm := integral_mono hZbar_int hrhs_int hpt_rpow
    rw [integral_const_mul, integral_add₃ (hZ4ℓ_int.const_mul _) (integrable_const _) hG4ℓ_int,
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hm
    have hG4ℓ_le : ∫ ω, ‖G ω‖ ^ (4 * ℓ) ∂P ≤ (2 * max 1 (4 * ℓ - 1)) ^ (2 * ℓ) *
        (1 / (4 * μ)) ^ (2 * ℓ) * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * ℓ) := by
      rw [show 4 * ℓ / 2 = 2 * ℓ by ring] at hG4ℓ_bd
      have hlp := Real.rpow_le_rpow (by positivity) hleff_le (by positivity : 0 ≤ 2 * ℓ)
      have hd_le := Real.rpow_le_rpow hd_nn (by linarith : (dθ : ℝ) / N + dx ≤ 1 + dθ / N + dx)
        (by positivity : 0 ≤ 2 * ℓ)
      exact hG4ℓ_bd.trans (by gcongr)
    have h6_eq : (3 : ℝ) ^ (4 * ℓ) * (2 : ℝ) ^ (4 * ℓ) = (6 : ℝ) ^ (4 * ℓ) := by
      rw [← Real.mul_rpow (by norm_num) zero_le_two]; norm_num
    refine hm.trans ?_
    calc (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) * ∫ ω, ‖Z_fl ω‖ ^ (4 * ℓ) ∂P +
          (1 / (2 * μ)) ^ (2 * ℓ) + ∫ ω, ‖G ω‖ ^ (4 * ℓ) ∂P)
        ≤ (3 : ℝ) ^ (4 * ℓ) * ((2 : ℝ) ^ (4 * ℓ) * ((1 + ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P +
            tIplaUFourellConst ℓ μ (tIplaDissipConst μ U)) * (1 + (dθ : ℝ) / (N : ℝ) +
            (dx : ℝ)) ^ (2 * ℓ)) + (1 / (2 * μ)) ^ (2 * ℓ) * (1 + (dθ : ℝ) / (N : ℝ) +
            (dx : ℝ)) ^ (2 * ℓ) + (2 * max 1 (4 * ℓ - 1)) ^ (2 * ℓ) * (1 / (4 * μ)) ^ (2 * ℓ) *
            (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * ℓ)) := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hD2ℓ_ge
      _ = ((6 : ℝ) ^ (4 * ℓ) * ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P +
            tIplaUInterpFourEllConst ℓ μ (tIplaDissipConst μ U)) *
            (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * ℓ) := by
          dsimp [tIplaUInterpFourEllConst]
          linear_combination ((∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) *
            (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * ℓ)) * h6_eq

/-- `4 * ℓ`-th moment integrability of the continuous interpolation `tIplaURescaleInterp`. -/
theorem integrable_tIplaURescaleInterp_rpow_four_ell (hU : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam0 : 0 ≤ lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 < ℓ)
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω‖ ^ (4 * ℓ)) P :=
  (tIplaURescaleInterp_four_ell_pack hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB hzB ht).1

/-- Uniform-in-`(N, t, lam)` `4 * ℓ`-th moment bound on `tIplaURescaleInterp`. -/
theorem integral_tIplaURescaleInterp_rpow_four_ell_le (hU : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam0 : 0 ≤ lam) (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 < ℓ)
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω‖ ^ (4 * ℓ) ∂P ≤
      ((6 : ℝ) ^ (4 * ℓ) * ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P +
        tIplaUInterpFourEllConst ℓ μ (tIplaDissipConst μ U)) *
        (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * ℓ) :=
  (tIplaURescaleInterp_four_ell_pack hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB hzB ht).2

/-- `L²(P)` integrability (`MemLp _ 2 P`) of `tIplaURescaleInterp` for every `t ≥ 0`. -/
theorem memLp_tIplaURescaleInterp (hU : HasStrongConvexGrad μ U) (hN : 0 < N) (hlam0 : 0 ≤ lam)
    (hlam : lam < (N : ℝ) ^ p / (4 * μ)) (hℓ : 0 ≤ ℓ) (hz₀_fin : HasFiniteInitialMoment ℓ P z₀)
    (hz₀_meas : Measurable z₀) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω) 2 P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨hB0, hB_cont⟩ := isStandardBrownianVec_init_and_cont hB
  let Z_fl ω := tIplaURescaleIter μ lam p N U
    (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) ⌊t⌋₊
  let R ω := tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - Z_fl ω
  have hZ_mem := (lemma2_tIPLAu_sq_moment hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB hzB ⌊t⌋₊).1
  have hR4 := integrable_tIplaURescaleInterp_sub_floor_pow_four
    hU hN hlam0 hlam hℓ hz₀_fin hz₀_meas hB hzB ht
  have hZ_meas : Measurable Z_fl := by
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · exact (funext fun ω ↦ tIplaURescaleIter_zero_step μ p hN U _ (z₀ ω) ⌊t⌋₊ : Z_fl = z₀) ▸
        hz₀_meas
    · exact measurable_tIplaU_Z hlam_pos U hz₀_meas hB ⌊t⌋₊
  have hR_meas : Measurable R := by
    rw [show R = fun ω ↦ (t - (⌊t⌋₊ : ℝ)) • lam • tIplaURescaleDrift μ lam p N U (Z_fl ω) +
        Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) •
          (tIplaScaledBM lam B t ω - tIplaScaledBM lam B (⌊t⌋₊ : ℝ) ω) from
      funext fun ω ↦ tIplaURescaleInterp_sub_floor_eq μ lam p hN U hB0 hB_cont z₀ ht ω]
    exact (((measurable_tIplaURescaleDrift μ lam p N U).comp hZ_meas).const_smul lam
      |>.const_smul (t - (⌊t⌋₊ : ℝ))).add (((measurable_tIplaScaledBM_eval lam t hB).sub
        (measurable_tIplaScaledBM_eval lam (⌊t⌋₊ : ℝ) hB)).const_smul
        (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1))))
  have hR_sq : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P :=
    ((integrable_const (1 : ℝ)).add hR4).mono' (hR_meas.norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (‖R ω‖ ^ 2 - 1)])
  exact (funext fun ω ↦ by dsimp [R]; abel :
    (fun ω ↦ tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω) = fun ω ↦ Z_fl ω + R ω) ▸
    hZ_mem.add ((memLp_two_iff_integrable_sq_norm hR_meas.aestronglyMeasurable).mpr hR_sq)

end LemmaFourIter
end LemmaFourAndInterp
end Papers.arxiv_2403_19587
end
end

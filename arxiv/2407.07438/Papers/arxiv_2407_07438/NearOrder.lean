module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinmi Hwang, Sejong Kim, "Near-order
   relation of power means", arXiv:2407.07438, https://arxiv.org/abs/2407.07438. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07438.MeansDefs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.TFAE

/-!
# Near-Order Theory, Furuta & Ando–Hiai Inequalities, Chaotic Order, and Limits

General unital $C^*$-algebra theory of the near-order `nearOrder` (`\preceq`) for
`arXiv:2407.07438v1`:
1. Negative-power Loewner antitonicity (`rpow_le_rpow_of_mem_Icc_neg_one_zero`), Furuta's
   inequality (`furuta_inequality`), and the Ando–Hiai inequality (`andoHiai_le_one`).
2. Power monotonicity (`nearOrder_rpow_of_one_le`, `nearOrder_rpow_of_le_neg_one`).
3. Chaotic order `chaoticOrder` and implications `a ≤ b → log a ≤ log b → nearOrder a b`.
4. Commuting-congruence criterion (`nearOrder_conj_iff_le_of_commute`), 7-way characterization
   (`nearOrder_tfae`), in-betweenness (`metricGeomMean`, `spectralGeomMean`, `wassersteinMean`),
   and geodesic monotonicity (`metricGeomMean_param_mono`).
5. Limit preservation (`nearOrder_of_tendsto_thompsonPoint`, `nearOrder_of_tendsto`).

## Main declarations

* `rpow_le_rpow_of_mem_Icc_neg_one_zero`, `furuta_inequality`, `andoHiai_le_one`
* `nearOrder_rpow_of_one_le`, `nearOrder_rpow_of_le_neg_one`
* `chaoticOrder`, `chaoticOrder_def`, `chaoticOrder_iff`, `log_le_log_of_le`,
  `chaoticOrder_of_le`, `nearOrder_of_log_le_log`, `nearOrder_of_chaoticOrder`
* `nearOrder_conj_iff_le_of_commute`, `metricGeomMean_inBetween`, `nearOrder_tfae`,
  `nearOrder_iff_geomMean_inv_right_le_one`,
  `nearOrder_iff_exists_nearOrder_spectralGeomMean_left`,
  `nearOrder_iff_exists_nearOrder_spectralGeomMean_right`,
  `nearOrder_iff_exists_nearOrder_wassersteinMean_left`,
  `nearOrder_iff_exists_nearOrder_wassersteinMean_right`,
  `nearOrder_spectralGeomMean_inBetween`, `nearOrder_wassersteinMean_inBetween`,
  `metricGeomMean_param_mono`
* `nearOrder_of_tendsto_thompsonPoint`, `nearOrder_of_tendsto`

## Source correspondence (`main.tex`)

* `\eqref{E:log}`: `chaoticOrder`, `log_le_log_of_le`, `chaoticOrder_of_le`,
  `nearOrder_of_log_le_log`, `nearOrder_of_chaoticOrder`.
* `Proposition \ref{P:mono-p>1}`: `nearOrder_rpow_of_one_le`, `nearOrder_rpow_of_le_neg_one`.
* In-betweenness: `metricGeomMean_inBetween`, `nearOrder_spectralGeomMean_inBetween`,
  `nearOrder_wassersteinMean_inBetween`.
* 7-way theorem & geodesic monotonicity: `nearOrder_tfae`, `metricGeomMean_param_mono`.
* `Lemma \ref{L:commute}`: `nearOrder_conj_iff_le_of_commute`.
* `Lemma \ref{L:limit}`: `nearOrder_of_tendsto_thompsonPoint`, `nearOrder_of_tendsto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_07438

open Filter Ring Set Topology
open scoped CStarAlgebra

section FurutaAndAndoHiai

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Negative-power Loewner antitonicity: for `q ∈ [-1, 0]` and strictly positive `a ≤ b`,
`b ^ q ≤ a ^ q`. -/
theorem rpow_le_rpow_of_mem_Icc_neg_one_zero {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 0) {a b : A}
    (ha : IsStrictlyPositive a) (hab : a ≤ b) : b ^ q ≤ a ^ q := by
  have hb := ha.of_le hab
  have hinv_eq {x : A} (hx : IsStrictlyPositive x) : x ^ q = (x⁻¹ʳ) ^ (-q) := by
    rw [CFC.inverse_eq_rpow_neg_one hx, CFC.rpow_rpow x (-1) (-q) hx, neg_mul, one_mul, neg_neg]
  rw [hinv_eq ha, hinv_eq hb]
  exact CFC.rpow_le_rpow ⟨neg_nonneg.mpr hq.2, neg_le.mp hq.1⟩
    (CStarAlgebra.ringInverse_le_ringInverse hab ha)

private lemma furuta_base {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hba : b ≤ a) {p r : ℝ} (hp : 1 ≤ p) (hr : r ∈ Icc (0 : ℝ) 1) :
    (a ^ (r / 2) * b ^ p * a ^ (r / 2)) ^ ((1 + r) / (p + r)) ≤ a ^ (1 + r) := by
  have hpr : 0 < p + r := by linarith [hr.1]
  have har2 := ha.rpow a (r / 2)
  have hbp2 := hb.rpow b (p / 2)
  let M : A := a ^ (r / 2) * b ^ (p / 2)
  have hMs : star M = b ^ (p / 2) * a ^ (r / 2) := by
    simp only [M, star_mul, har2.isSelfAdjoint.star_eq, hbp2.isSelfAdjoint.star_eq]
  have hMM : M * star M = a ^ (r / 2) * b ^ p * a ^ (r / 2) := by
    simp only [M, hMs, mul_assoc]
    rw [← mul_assoc (b ^ (p / 2)), ← CFC.rpow_add hb.isUnit, add_halves]
  have hMM' : star M * M = b ^ (p / 2) * a ^ r * b ^ (p / 2) := by
    simp only [M, hMs, mul_assoc]
    rw [← mul_assoc (a ^ (r / 2)), ← CFC.rpow_add ha.isUnit, add_halves]
  rw [← hMM, rpow_mul_star_self_eq (har2.isUnit.mul hbp2.isUnit) ((1 + r) / (p + r)),
    show (1 + r) / (p + r) - 1 = (1 - p) / (p + r) by field_simp [hpr.ne']; ring]
  have hBpr_le : b ^ (p + r) ≤ star M * M := by
    have hc := hbp2.isSelfAdjoint.conjugate_le_conjugate (CFC.rpow_le_rpow hr hba)
    have hBpr : b ^ (p / 2) * b ^ r * b ^ (p / 2) = b ^ (p + r) := by
      rw [← CFC.rpow_add hb.isUnit, ← CFC.rpow_add hb.isUnit]; congr 1; ring
    rwa [hBpr, ← hMM'] at hc
  have hq_mem : (1 - p) / (p + r) ∈ Icc (-1 : ℝ) 0 :=
    ⟨(le_div_iff₀ hpr).mpr (by nlinarith [hr.1]),
      div_nonpos_of_nonpos_of_nonneg (by linarith) hpr.le⟩
  have hstep := rpow_le_rpow_of_mem_Icc_neg_one_zero hq_mem (hb.rpow b (p + r)) hBpr_le
  rw [CFC.rpow_rpow b (p + r) ((1 - p) / (p + r)) hb, mul_div_cancel₀ _ hpr.ne'] at hstep
  have hMBM : M * b ^ (1 - p) * star M = a ^ (r / 2) * b * a ^ (r / 2) := by
    rw [hMs]
    calc a ^ (r / 2) * b ^ (p / 2) * b ^ (1 - p) * (b ^ (p / 2) * a ^ (r / 2))
        = a ^ (r / 2) * (b ^ (p / 2) * b ^ (1 - p) * b ^ (p / 2)) * a ^ (r / 2) := by
          simp only [mul_assoc]
      _ = a ^ (r / 2) * b * a ^ (r / 2) := by
          rw [← CFC.rpow_add hb.isUnit, ← CFC.rpow_add hb.isUnit,
            show p / 2 + (1 - p) + p / 2 = 1 by ring, CFC.rpow_one b hb.nonneg]
  have hABA : a ^ (r / 2) * b * a ^ (r / 2) ≤ a ^ (1 + r) := by
    have hc := har2.isSelfAdjoint.conjugate_le_conjugate hba
    have hA1r : a ^ (r / 2) * a * a ^ (r / 2) = a ^ (1 + r) := by
      calc a ^ (r / 2) * a * a ^ (r / 2)
          = a ^ (r / 2) * a ^ (1 : ℝ) * a ^ (r / 2) := by rw [CFC.rpow_one a ha.nonneg]
        _ = a ^ (1 + r) := by
          rw [← CFC.rpow_add ha.isUnit, ← CFC.rpow_add ha.isUnit]; congr 1; ring
    rwa [hA1r] at hc
  exact (star_right_conjugate_le_conjugate hstep M).trans (by rw [hMBM]; exact hABA)

private lemma furuta_of_le_two_pow_sub_one : ∀ (k : ℕ) {a b : A},
    IsStrictlyPositive a → IsStrictlyPositive b → b ≤ a →
    ∀ {p r : ℝ}, 1 ≤ p → 0 ≤ r → r ≤ (2 : ℝ) ^ k - 1 →
      (a ^ (r / 2) * b ^ p * a ^ (r / 2)) ^ ((1 + r) / (p + r)) ≤ a ^ (1 + r)
  | 0, _, _, ha, hb, hba, _, _, hp, hr0, hrk =>
      furuta_base ha hb hba hp ⟨hr0, by norm_num at hrk; linarith⟩
  | k + 1, a, b, ha, hb, hba, p, r, hp, hr0, hrk => by
      by_cases hr1 : r ≤ 1
      · exact furuta_base ha hb hba hp ⟨hr0, hr1⟩
      push Not at hr1
      let r₀ : ℝ := (r - 1) / 2
      have hr₀0 : 0 ≤ r₀ := by dsimp only [r₀]; linarith
      have hr₀k : r₀ ≤ (2 : ℝ) ^ k - 1 := by
        rw [pow_succ] at hrk; dsimp only [r₀]; linarith
      have hih := furuta_of_le_two_pow_sub_one k ha hb hba hp hr₀0 hr₀k
      let c₀ : A := a ^ (r₀ / 2) * b ^ p * a ^ (r₀ / 2)
      have hc₀ : IsStrictlyPositive c₀ := by
        dsimp only [c₀]
        nth_rw 2 [← (ha.rpow a (r₀ / 2)).isSelfAdjoint.star_eq]
        exact isStrictlyPositive_conj_of_isUnit (ha.rpow a (r₀ / 2)).isUnit (hb.rpow b p)
      have h1r₀ : 0 < 1 + r₀ := by linarith
      have hpr₀ : 0 < p + r₀ := by linarith
      let p₁ : ℝ := (p + r₀) / (1 + r₀)
      have hp₁ : 1 ≤ p₁ := (le_div_iff₀ h1r₀).mpr (by linarith)
      have hstep := furuta_base (ha.rpow a (1 + r₀)) (hc₀.rpow c₀ ((1 + r₀) / (p + r₀)))
        hih hp₁ ⟨zero_le_one, le_rfl⟩
      have hb1p1 : (c₀ ^ ((1 + r₀) / (p + r₀))) ^ p₁ = c₀ := by
        rw [CFC.rpow_rpow c₀ _ _ hc₀, show (1 + r₀) / (p + r₀) * p₁ = 1 by
          dsimp only [p₁]; field_simp [hpr₀.ne', h1r₀.ne'], CFC.rpow_one c₀ hc₀.nonneg]
      have hinner : (a ^ (1 + r₀)) ^ ((1 : ℝ) / 2) * (c₀ ^ ((1 + r₀) / (p + r₀))) ^ p₁ *
          (a ^ (1 + r₀)) ^ ((1 : ℝ) / 2) = a ^ (r / 2) * b ^ p * a ^ (r / 2) := by
        rw [CFC.rpow_rpow a (1 + r₀) (1 / 2) ha, hb1p1]
        simp only [c₀, ← mul_assoc]; rw [← CFC.rpow_add ha.isUnit]
        simp only [mul_assoc]; rw [← CFC.rpow_add ha.isUnit,
          show (1 + r₀) * (1 / 2) + r₀ / 2 = r / 2 by dsimp only [r₀]; ring,
          show r₀ / 2 + (1 + r₀) * (1 / 2) = r / 2 by dsimp only [r₀]; ring]
      rwa [hinner, show (1 + (1 : ℝ)) / (p₁ + 1) = (1 + r) / (p + r) by
        dsimp only [p₁, r₀]; field_simp [h1r₀.ne']; ring,
        CFC.rpow_rpow a (1 + r₀) (1 + 1) ha,
        show (1 + r₀) * (1 + 1) = 1 + r by dsimp only [r₀]; ring] at hstep

/-- **Furuta's inequality** in a unital $C^*$-algebra: for strictly positive `b ≤ a`, `1 ≤ p`,
and `0 ≤ r`, `(CFC.conjSqrt (a ^ r) (b ^ p)) ^ ((1 + r) / (p + r)) ≤ a ^ (1 + r)`. -/
theorem furuta_inequality {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hba : b ≤ a) {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) :
    (CFC.conjSqrt (a ^ r) (b ^ p)) ^ ((1 + r) / (p + r)) ≤ a ^ (1 + r) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (r + 1)
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  rw [CFC.conjSqrt_apply, CFC.sqrt_rpow ha.isUnit]
  exact furuta_of_le_two_pow_sub_one k ha hb hba hp hr (by linarith)

private lemma rpow_le_one_of_le_one {a : A} (ha : IsStrictlyPositive a) (hle : a ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) : a ^ r ≤ 1 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (spectrum ℝ a) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ha.spectrum_pos hx).ne'
  rw [CFC.rpow_eq_cfc_real ha.nonneg, cfc_le_one_iff _ a hcont ha.isSelfAdjoint]
  exact fun x hx ↦ Real.rpow_le_one (ha.spectrum_pos hx).le
    ((CFC.le_one_iff a ha.isSelfAdjoint).mp hle x hx) hr

private lemma metricGeomMean_rpow_left_le_one {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) {t p : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hp : 1 ≤ p)
    (hle : metricGeomMean t a b ≤ 1) :
    metricGeomMean (p * t / (1 - t + p * t)) (a ^ p) b ≤ 1 := by
  let w : A := CFC.conjSqrt a⁻¹ʳ b
  have hw := (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  have hstep1 : w ^ t ≤ a⁻¹ʳ := by
    have hc := CFC.conjSqrt_le_conjSqrt (c := a⁻¹ʳ) hle
    rwa [metricGeomMean_def, CFC.conjSqrt_ringInverse_conjSqrt a _ ha,
      CFC.conjSqrt_one a⁻¹ʳ ha.ringInverse.nonneg] at hc
  have hfur := furuta_inequality ha.ringInverse (hw.rpow w t) hstep1
    ((one_le_div ht.1).mpr ht.2.le) (sub_nonneg.mpr hp)
  have hbase : CFC.conjSqrt ((a⁻¹ʳ) ^ (p - 1)) ((w ^ t) ^ (1 / t)) =
      CFC.conjSqrt ((a ^ p)⁻¹ʳ) b := by
    rw [CFC.rpow_rpow w t (1 / t) hw, mul_one_div_cancel ht.1.ne', CFC.rpow_one w hw.nonneg,
      CFC.inverse_eq_rpow_neg_one ha, CFC.rpow_rpow a (-1) (p - 1) ha, neg_one_mul,
      CFC.conjSqrt_apply, CFC.conjSqrt_apply, CFC.inverse_rpow a p ha, CFC.sqrt_rpow ha.isUnit,
      neg_div, CFC.sqrt_rpow ha.isUnit]
    simp only [w, CFC.conjSqrt_apply, CFC.inverse_eq_rpow_neg_one ha, CFC.sqrt_rpow ha.isUnit,
      ← mul_assoc]
    rw [← CFC.rpow_add ha.isUnit]; simp only [mul_assoc]; rw [← CFC.rpow_add ha.isUnit,
      show -((p - 1) / 2) + -1 / 2 = -p / 2 by ring,
      show -1 / 2 + -((p - 1) / 2) = -p / 2 by ring]
  have hrhs : (a⁻¹ʳ) ^ (1 + (p - 1)) = (a ^ p)⁻¹ʳ := by
    rw [CFC.inverse_eq_rpow_neg_one ha, CFC.rpow_rpow a (-1) (1 + (p - 1)) ha,
      CFC.inverse_rpow a p ha]; congr 1; ring
  have hexp : (1 + (p - 1)) / (1 / t + (p - 1)) = p * t / (1 - t + p * t) := by
    rw [show 1 + (p - 1) = p by ring, show 1 / t + (p - 1) = (1 - t + p * t) / t by
      field_simp [ht.1.ne']; ring, div_div_eq_mul_div]
  rw [hbase, hrhs, hexp] at hfur
  have hc := CFC.conjSqrt_le_conjSqrt (c := a ^ p) hfur
  have h1 : CFC.conjSqrt (a ^ p) (a ^ p)⁻¹ʳ = 1 := by
    have h := CFC.conjSqrt_ringInverse_self (a ^ p)⁻¹ʳ (ha.rpow a p).ringInverse
    rwa [Ring.inverse_inverse (ha.rpow a p).isUnit] at h
  rwa [← metricGeomMean_def, h1] at hc

/-- **Ando–Hiai inequality** in a unital $C^*$-algebra: for `t ∈ [0, 1]`, `1 ≤ p`, and strictly
positive `a, b`, `metricGeomMean t a b ≤ 1` implies `metricGeomMean t (a ^ p) (b ^ p) ≤ 1`. -/
theorem andoHiai_le_one {t p : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hp : 1 ≤ p) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hle : metricGeomMean t a b ≤ 1) :
    metricGeomMean t (a ^ p) (b ^ p) ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [metricGeomMean_zero ha hb] at hle
    rw [metricGeomMean_zero (ha.rpow a p) (hb.rpow b p)]
    exact rpow_le_one_of_le_one ha hle (by linarith)
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [metricGeomMean_one ha hb] at hle
    rw [metricGeomMean_one (ha.rpow a p) (hb.rpow b p)]
    exact rpow_le_one_of_le_one hb hle (by linarith)
  let t' : ℝ := p * t / (1 - t + p * t)
  have hden : 0 < 1 - t + p * t := by nlinarith
  have h1t' : 1 - t' = (1 - t) / (1 - t + p * t) := by
    dsimp only [t']; field_simp [hden.ne']; ring
  have h1 := metricGeomMean_rpow_left_le_one ha hb ⟨ht0, ht1⟩ hp hle
  rw [metricGeomMean_one_sub t' (ha.rpow a p) hb] at h1
  have h2 := metricGeomMean_rpow_left_le_one hb (ha.rpow a p)
    ⟨h1t' ▸ div_pos (sub_pos.mpr ht1) hden, h1t' ▸ (div_lt_one hden).mpr (by nlinarith)⟩ hp h1
  have hexp : p * (1 - t') / (1 - (1 - t') + p * (1 - t')) = 1 - t := by
    rw [sub_sub_cancel, h1t']; dsimp only [t']
    rw [show p * t / (1 - t + p * t) + p * ((1 - t) / (1 - t + p * t)) =
      p / (1 - t + p * t) by ring]
    field_simp [hden.ne', (by linarith : p ≠ 0)]
  rwa [hexp, ← metricGeomMean_one_sub t (ha.rpow a p) (hb.rpow b p)] at h2

private lemma geomMean_inv_left_one_le_iff {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    (1 : A) ≤ CStarAlgebra.geomMean a⁻¹ʳ b ↔ CStarAlgebra.geomMean a b⁻¹ʳ ≤ 1 := by
  have hc := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hinv : (CStarAlgebra.geomMean a⁻¹ʳ b)⁻¹ʳ = CStarAlgebra.geomMean a b⁻¹ʳ := by
    rw [← metricGeomMean_half, metricGeomMean_ringInverse (1 / 2) ha.ringInverse hb,
      Ring.inverse_inverse ha.isUnit, metricGeomMean_half]
  rw [(ringInverse_le_ringInverse_iff hc isStrictlyPositive_one).symm, Ring.inverse_one, hinv]

/-- Near-order monotonicity for exponents `p ≥ 1`: `a ⪯ b` implies `a ^ p ⪯ b ^ p`. -/
theorem nearOrder_rpow_of_one_le {p : ℝ} (hp : 1 ≤ p) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hab : nearOrder a b) :
    nearOrder (a ^ p) (b ^ p) := by
  rw [nearOrder_iff, geomMean_inv_left_one_le_iff ha hb, ← metricGeomMean_half] at hab
  have hle := andoHiai_le_one ⟨by norm_num, by norm_num⟩ hp ha hb.ringInverse hab
  have hbinv : (b⁻¹ʳ) ^ p = (b ^ p)⁻¹ʳ := by
    rw [CFC.inverse_eq_rpow_neg_one hb, CFC.rpow_rpow b (-1) p hb,
      CFC.inverse_rpow b p hb, neg_one_mul]
  rw [hbinv, metricGeomMean_half, ← geomMean_inv_left_one_le_iff (ha.rpow a p) (hb.rpow b p)]
    at hle
  exact (nearOrder_iff _ _).mpr hle

/-- Near-order antitonicity for exponents `p ≤ -1`: `a ⪯ b` implies `b ^ p ⪯ a ^ p`. -/
theorem nearOrder_rpow_of_le_neg_one {p : ℝ} (hp : p ≤ -1) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hab : nearOrder a b) :
    nearOrder (b ^ p) (a ^ p) := by
  have h1 := nearOrder_rpow_of_one_le (by linarith : 1 ≤ -p) ha hb hab
  rw [← nearOrder_ringInverse_iff (ha.rpow a (-p)) (hb.rpow b (-p)),
    CFC.inverse_rpow a (-p) ha, CFC.inverse_rpow b (-p) hb, neg_neg] at h1
  exact h1

end FurutaAndAndoHiai

section ChaoticOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- The **chaotic order** $A \ll B \iff \log A \le \log B$. -/
def chaoticOrder (a b : A) : Prop :=
  CFC.log a ≤ CFC.log b

/-- Definitional unfolding of `chaoticOrder`. -/
theorem chaoticOrder_def (a b : A) :
    chaoticOrder a b ↔ CFC.log a ≤ CFC.log b := Iff.rfl

/-- Simp characterization of `chaoticOrder`. -/
@[simp]
theorem chaoticOrder_iff (a b : A) :
    chaoticOrder a b ↔ CFC.log a ≤ CFC.log b := Iff.rfl

variable [StarOrderedRing A]

/-- Loewner order implies logarithm order on strictly positive elements. -/
theorem log_le_log_of_le {a b : A} (ha : IsStrictlyPositive a) (hab : a ≤ b) :
    CFC.log a ≤ CFC.log b :=
  CFC.log_le_log hab ha

/-- Loewner order implies chaotic order on strictly positive elements. -/
theorem chaoticOrder_of_le {a b : A} (ha : IsStrictlyPositive a) (hab : a ≤ b) :
    chaoticOrder a b :=
  CFC.log_le_log hab ha

private lemma one_add_le_exp_of_isSelfAdjoint {z : A} (hz : IsSelfAdjoint z) :
    1 + z ≤ NormedSpace.exp z := by
  have hid : (1 : A) + z = cfc (fun u : ℝ ↦ 1 + u) z := by
    rw [cfc_const_add 1 (fun u : ℝ ↦ u) z continuousOn_id hz, cfc_id' ℝ z hz, map_one]
  rw [hid, ← CFC.real_exp_eq_normedSpace_exp hz,
    cfc_le_iff (fun u : ℝ ↦ 1 + u) Real.exp z
      (continuous_const.add continuous_id).continuousOn Real.continuous_exp.continuousOn hz]
  exact fun u _ ↦ by linarith [Real.add_one_le_exp u]

private lemma exp_le_one_add_sq_of_isSelfAdjoint {z : A} (hz : IsSelfAdjoint z)
    (hnorm : ‖z‖ ≤ 1 / 2) :
    NormedSpace.exp z ≤ (1 + 2 * ‖z‖ ^ 2) • (1 : A) + z := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (NormedSpace.exp z) 0,
      Subsingleton.elim ((1 + 2 * ‖z‖ ^ 2) • (1 : A) + z) 0]
  have hrhs : (1 + 2 * ‖z‖ ^ 2) • (1 : A) + z =
      cfc (fun u : ℝ ↦ 1 + 2 * ‖z‖ ^ 2 + u) z := by
    rw [cfc_const_add (1 + 2 * ‖z‖ ^ 2) (fun u : ℝ ↦ u) z continuousOn_id hz, cfc_id' ℝ z hz,
      Algebra.algebraMap_eq_smul_one]
  rw [← CFC.real_exp_eq_normedSpace_exp hz, hrhs,
    cfc_le_iff Real.exp (fun u : ℝ ↦ 1 + 2 * ‖z‖ ^ 2 + u) z
      Real.continuous_exp.continuousOn (continuous_const.add continuous_id).continuousOn hz]
  intro u hu
  have hu_norm : |u| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hu
  have hu_abs : |u| ≤ 1 / 2 := hu_norm.trans hnorm
  have h1u_pos : 1 / 2 ≤ 1 - u := by linarith [(abs_le.mp hu_abs).2]
  have h1u_le : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hexp_inv : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [show Real.exp u = (Real.exp (-u))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ (by linarith) h1u_le
  have hdiff : (1 - u)⁻¹ - (1 + u) = u ^ 2 / (1 - u) := by
    have hne : (1 - u) ≠ 0 := by linarith
    field_simp [hne]; ring
  have hsq_le : u ^ 2 / (1 - u) ≤ 2 * ‖z‖ ^ 2 := by
    calc u ^ 2 / (1 - u) ≤ ‖z‖ ^ 2 / (1 - u) :=
          div_le_div_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg z)]))
            (by linarith)
      _ ≤ ‖z‖ ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h1u_pos
      _ = 2 * ‖z‖ ^ 2 := by ring
  linarith

/-- Chaotic order implies near-order on strictly positive elements. -/
theorem nearOrder_of_log_le_log {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hlog : CFC.log a ≤ CFC.log b) :
    nearOrder a b := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let x : A := CFC.log a
  let y : A := CFC.log b
  have hx_sa : IsSelfAdjoint x := IsSelfAdjoint.log
  have hy_sa : IsSelfAdjoint y := IsSelfAdjoint.log
  have hε_near : ∀ {ε : ℝ}, 0 < ε → nearOrder a (Real.exp ε • b) := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (max (2 * ‖x‖) (2 * ‖x‖ ^ 2 / ε))
    have hk_pos : 0 < k := by
      exact_mod_cast lt_of_le_of_lt
        (le_max_of_le_left (mul_nonneg zero_le_two (norm_nonneg x))) hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    let s : ℝ := (1 : ℝ) / (k : ℝ)
    have hs_pos : 0 < s := div_pos zero_lt_one (Nat.cast_pos.mpr hk_pos)
    have hsx_norm : ‖s • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      dsimp only [s]
      rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hk_pos)]
      linarith [(le_max_left _ _).trans hk.le]
    have hquad : 2 * ‖s • x‖ ^ 2 ≤ s * ε := by
      have h2 : 2 * ‖x‖ ^ 2 ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hk.le)
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc 2 * (s * ‖x‖) ^ 2 = s * ((2 * ‖x‖ ^ 2) / (k : ℝ)) := by dsimp only [s]; ring
        _ ≤ s * ε := mul_le_mul_of_nonneg_left
            ((div_le_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr (h2.trans_eq (mul_comm _ _))) hs_pos.le
    let yε : A := y + ε • (1 : A)
    have hyε_sa : IsSelfAdjoint yε :=
      hy_sa.add (IsSelfAdjoint.smul (IsSelfAdjoint.all ε) (isSelfAdjoint_iff.mpr (star_one A)))
    have hexp_le : NormedSpace.exp (s • x) ≤ NormedSpace.exp (s • yε) :=
      calc NormedSpace.exp (s • x)
          ≤ (1 + 2 * ‖s • x‖ ^ 2) • (1 : A) + s • x :=
            exp_le_one_add_sq_of_isSelfAdjoint
              (IsSelfAdjoint.smul (IsSelfAdjoint.all s) hx_sa) hsx_norm
        _ ≤ (1 + s * ε) • (1 : A) + s • y :=
            add_le_add (smul_le_smul_of_nonneg_right (by linarith) zero_le_one)
              (smul_le_smul_of_nonneg_left hlog hs_pos.le)
        _ = 1 + s • yε := by simp only [yε, add_smul, one_smul, smul_add, smul_smul]; abel
        _ ≤ NormedSpace.exp (s • yε) :=
            one_add_le_exp_of_isSelfAdjoint (IsSelfAdjoint.smul (IsSelfAdjoint.all s) hyε_sa)
    have hexp_yε : NormedSpace.exp yε = Real.exp ε • b := by
      have hcomm : Commute y (ε • (1 : A)) := by
        change y * (ε • (1 : A)) = (ε • (1 : A)) * y
        simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      have h1sa : IsSelfAdjoint (ε • (1 : A)) :=
        IsSelfAdjoint.smul (IsSelfAdjoint.all ε) (isSelfAdjoint_iff.mpr (star_one A))
      have he1 : NormedSpace.exp (ε • (1 : A)) = Real.exp ε • (1 : A) := by
        rw [← CFC.real_exp_eq_normedSpace_exp h1sa, ← Algebra.algebraMap_eq_smul_one,
          cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
      rw [show yε = y + ε • (1 : A) from rfl, NormedSpace.exp_add_of_commute hcomm,
        CFC.exp_log b hb, he1, mul_smul_comm, mul_one]
    rw [← rpow_exp hx_sa s, CFC.exp_log a ha, ← rpow_exp hyε_sa s, hexp_yε] at hexp_le
    have hnear_k := nearOrder_rpow_of_one_le hk_ge1 (ha.rpow a s)
      ((hb.smul (Real.exp_pos ε)).rpow (Real.exp ε • b) s) (nearOrder_of_le (ha.rpow a s) hexp_le)
    rwa [CFC.rpow_rpow a s (k : ℝ) ha,
      CFC.rpow_rpow (Real.exp ε • b) s (k : ℝ) (hb.smul (Real.exp_pos ε)),
      show s * (k : ℝ) = 1 by dsimp only [s]; exact one_div_mul_cancel (by positivity),
      CFC.rpow_one a ha.nonneg,
      CFC.rpow_one (Real.exp ε • b) (hb.smul (Real.exp_pos ε)).nonneg] at hnear_k
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 : A) ≤ Real.exp (ε / 2) • CStarAlgebra.geomMean a⁻¹ʳ b := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h0 := (nearOrder_iff a (Real.exp ε • b)).mp (hε_near hε)
    rw [← metricGeomMean_half, show a⁻¹ʳ = (1 : ℝ) • a⁻¹ʳ from (one_smul ℝ _).symm,
      metricGeomMean_smul (1 / 2) one_pos (Real.exp_pos ε) ha.ringInverse hb,
      Real.one_rpow, one_mul, ← Real.exp_mul, mul_one_div, metricGeomMean_half] at h0
    exact h0
  have htend : Tendsto (fun ε : ℝ ↦ Real.exp (ε / 2) • CStarAlgebra.geomMean a⁻¹ʳ b)
      (𝓝[>] (0 : ℝ)) (𝓝 (CStarAlgebra.geomMean a⁻¹ʳ b)) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.exp (ε / 2) • CStarAlgebra.geomMean a⁻¹ʳ b) := by
      fun_prop
    simpa only [zero_div, Real.exp_zero, one_smul] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact (nearOrder_iff a b).mpr (ge_of_tendsto htend hev)

/-- Chaotic order implies near-order on strictly positive elements. -/
theorem nearOrder_of_chaoticOrder {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (h : chaoticOrder a b) :
    nearOrder a b :=
  nearOrder_of_log_le_log ha hb h

end ChaoticOrder

section CommuteAndCharacterizations

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma conjSqrt_le_conjSqrt_iff {c u v : A} (hc : IsStrictlyPositive c) :
    CFC.conjSqrt c u ≤ CFC.conjSqrt c v ↔ u ≤ v :=
  ⟨fun h ↦ by
      simpa only [CFC.conjSqrt_ringInverse_conjSqrt c _ hc] using
        CFC.conjSqrt_le_conjSqrt (c := c⁻¹ʳ) h,
    CFC.conjSqrt_le_conjSqrt⟩

private lemma conjSqrt_ringInverse_mul_of_commute {u v : A} (hu : IsStrictlyPositive u)
    (hv : IsStrictlyPositive v) (huv : Commute u v) :
    CFC.conjSqrt u⁻¹ʳ (u * v) = v := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (-(1 : ℝ) / 2)) (spectrum ℝ u) :=
    ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hu.spectrum_pos hr).ne'
  have hcomm : Commute (CFC.sqrt u⁻¹ʳ) v := by
    rw [CFC.sqrt_eq_rpow, CFC.inverse_eq_rpow_neg_one hu, CFC.rpow_rpow u (-1) (1 / 2) hu,
      show (-1 : ℝ) * (1 / 2) = -(1 : ℝ) / 2 by ring, CFC.rpow_eq_cfc_real hu.nonneg]
    conv_rhs => rw [← cfc_id' ℝ v hv.isSelfAdjoint]
    exact commute_cfc_of_commute hu.isSelfAdjoint hv.isSelfAdjoint huv _ id hcont continuousOn_id
  rw [CFC.conjSqrt_apply]
  calc CFC.sqrt u⁻¹ʳ * (u * v) * CFC.sqrt u⁻¹ʳ
      = CFC.sqrt u⁻¹ʳ * u * (v * CFC.sqrt u⁻¹ʳ) := by simp only [mul_assoc]
    _ = (CFC.sqrt u⁻¹ʳ * u * CFC.sqrt u⁻¹ʳ) * v := by rw [← hcomm.eq]; simp only [mul_assoc]
    _ = v := by rw [← CFC.conjSqrt_apply, CFC.conjSqrt_ringInverse_self u hu, one_mul]

/-- For commuting strictly positive `x, y` and strictly positive `a`,
`x ≤ y ↔ nearOrder (x * a * x) (y * a * y)`. -/
theorem nearOrder_conj_iff_le_of_commute {x y a : A} (hx : IsStrictlyPositive x)
    (hy : IsStrictlyPositive y) (hcomm : Commute x y) (ha : IsStrictlyPositive a) :
    x ≤ y ↔ nearOrder (x * a * x) (y * a * y) := by
  have hsp {z : A} (hz : IsStrictlyPositive z) : IsStrictlyPositive (z * a * z) := by
    rw [show z * a * z = z * a * star z by rw [hz.isSelfAdjoint.star_eq]]
    exact isStrictlyPositive_conj_of_isUnit hz.isUnit ha
  have hxax := hsp hx
  have hyay := hsp hy
  have hxax_inv : (x * a * x)⁻¹ʳ = x⁻¹ʳ * a⁻¹ʳ * x⁻¹ʳ := by
    refine ringInverse_eq_of_mul_eq_one hxax.isUnit ?_
    calc (x * a * x) * (x⁻¹ʳ * a⁻¹ʳ * x⁻¹ʳ)
        = x * (a * ((x * x⁻¹ʳ) * a⁻¹ʳ)) * x⁻¹ʳ := by simp only [mul_assoc]
      _ = 1 := by
          rw [Ring.mul_inverse_cancel x hx.isUnit, one_mul,
            Ring.mul_inverse_cancel a ha.isUnit, mul_one, Ring.mul_inverse_cancel x hx.isUnit]
  let c : A := CFC.sqrt a * x
  have hc_unit : IsUnit c := ha.isUnit_cfcSqrt.mul hx.isUnit
  have hcs : star c = x * CFC.sqrt a := by
    simp only [c, star_mul, hx.isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg (a := a)).isSelfAdjoint.star_eq]
  have hc_inv : c * (x * a * x)⁻¹ʳ * star c = 1 := by
    rw [hxax_inv, hcs]
    calc (CFC.sqrt a * x) * (x⁻¹ʳ * a⁻¹ʳ * x⁻¹ʳ) * (x * CFC.sqrt a)
        = CFC.sqrt a * ((x * x⁻¹ʳ) * a⁻¹ʳ * (x⁻¹ʳ * x)) * CFC.sqrt a := by simp only [mul_assoc]
      _ = CFC.conjSqrt a a⁻¹ʳ := by
          rw [Ring.mul_inverse_cancel x hx.isUnit, Ring.inverse_mul_cancel x hx.isUnit,
            one_mul, mul_one, CFC.conjSqrt_apply]
      _ = 1 := by
          have h := CFC.conjSqrt_ringInverse_self a⁻¹ʳ ha.ringInverse
          rwa [Ring.inverse_inverse ha.isUnit] at h
  have hc_one : c * (1 : A) * star c = CFC.conjSqrt a (x * x) := by
    rw [mul_one, hcs, CFC.conjSqrt_apply]; simp only [c, mul_assoc]
  have hxy_conj : c * (y * a * y) * star c = (CFC.conjSqrt a (x * y)) ^ 2 := by
    rw [hcs, CFC.conjSqrt_apply, sq]
    calc (CFC.sqrt a * x) * (y * a * y) * (x * CFC.sqrt a)
        = CFC.sqrt a * (x * y) * (CFC.sqrt a * CFC.sqrt a) * (y * x) * CFC.sqrt a := by
          rw [CFC.sqrt_mul_sqrt_self a ha.nonneg]; simp only [mul_assoc]
      _ = (CFC.sqrt a * (x * y) * CFC.sqrt a) * (CFC.sqrt a * (x * y) * CFC.sqrt a) := by
          rw [← hcomm.eq]; simp only [mul_assoc]
  have hxy_nonneg : 0 ≤ CFC.conjSqrt a (x * y) := by
    have hcont (z : A) (hz : IsStrictlyPositive z) :
        ContinuousOn (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) (spectrum ℝ z) :=
      ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hz.spectrum_pos hr).ne'
    have hsqrt_comm : Commute (CFC.sqrt x) (CFC.sqrt y) := by
      rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hx.nonneg,
        CFC.rpow_eq_cfc_real hy.nonneg]
      exact commute_cfc_of_commute hx.isSelfAdjoint hy.isSelfAdjoint hcomm _ _
        (hcont x hx) (hcont y hy)
    have hxy_sq : x * y = (CFC.sqrt x * CFC.sqrt y) * star (CFC.sqrt x * CFC.sqrt y) := by
      rw [star_mul, (CFC.sqrt_nonneg (a := x)).isSelfAdjoint.star_eq,
        (CFC.sqrt_nonneg (a := y)).isSelfAdjoint.star_eq, ← hsqrt_comm.eq]
      calc x * y = (CFC.sqrt x * CFC.sqrt x) * (CFC.sqrt y * CFC.sqrt y) := by
            rw [CFC.sqrt_mul_sqrt_self x hx.nonneg, CFC.sqrt_mul_sqrt_self y hy.nonneg]
        _ = CFC.sqrt x * (CFC.sqrt x * CFC.sqrt y) * CFC.sqrt y := by simp only [mul_assoc]
        _ = CFC.sqrt x * (CFC.sqrt y * CFC.sqrt x) * CFC.sqrt y := by rw [hsqrt_comm.eq]
        _ = (CFC.sqrt x * CFC.sqrt y) * (CFC.sqrt x * CFC.sqrt y) := by simp only [mul_assoc]
    have hxy_nn : 0 ≤ x * y := by rw [hxy_sq]; exact mul_star_self_nonneg _
    simpa only [map_zero] using CFC.conjSqrt_le_conjSqrt (c := a) hxy_nn
  symm
  calc nearOrder (x * a * x) (y * a * y)
      ↔ (1 : A) ≤ CStarAlgebra.geomMean (x * a * x)⁻¹ʳ (y * a * y) := nearOrder_iff _ _
    _ ↔ c * 1 * star c ≤ c * CStarAlgebra.geomMean (x * a * x)⁻¹ʳ (y * a * y) * star c :=
        (le_conj_iff_of_isUnit hc_unit).symm
    _ ↔ CFC.conjSqrt a (x * x) ≤ CFC.conjSqrt a (x * y) := by
        rw [hc_one, ← metricGeomMean_half,
          metricGeomMean_conj (1 / 2) hc_unit hxax.ringInverse hyay,
          metricGeomMean_half, hc_inv, hxy_conj, CStarAlgebra.geomMean_one_left,
          CFC.sqrt_sq _ hxy_nonneg]
    _ ↔ x * x ≤ x * y := conjSqrt_le_conjSqrt_iff ha
    _ ↔ CFC.conjSqrt x⁻¹ʳ (x * x) ≤ CFC.conjSqrt x⁻¹ʳ (x * y) :=
        (conjSqrt_le_conjSqrt_iff hx.ringInverse).symm
    _ ↔ x ≤ y := by
        rw [conjSqrt_ringInverse_mul_of_commute hx hx (Commute.refl x),
          conjSqrt_ringInverse_mul_of_commute hx hy hcomm]

/-- Loewner in-betweenness for the metric geometric mean: `a ≤ b` and `t ∈ [0, 1]` implies
`a ≤ metricGeomMean t a b ∧ metricGeomMean t a b ≤ b`. -/
theorem metricGeomMean_inBetween {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a ≤ metricGeomMean t a b ∧ metricGeomMean t a b ≤ b := by
  refine ⟨?_, ?_⟩
  · calc a = metricGeomMean t a a := (metricGeomMean_self t ha).symm
      _ ≤ metricGeomMean t a b := metricGeomMean_mono_right ht hab
  · calc metricGeomMean t a b ≤ metricGeomMean t b b := metricGeomMean_mono_left ht ha hb hb hab
      _ = b := metricGeomMean_self t hb

private lemma one_le_rpow_iff_of_pos {c : A} (hc : IsStrictlyPositive c) {t : ℝ} (ht : 0 < t) :
    (1 : A) ≤ c ^ t ↔ (1 : A) ≤ c := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ t) (spectrum ℝ c) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hc.spectrum_pos hx).ne'
  rw [CFC.rpow_eq_cfc_real hc.nonneg, one_le_cfc_iff _ c hcont hc.isSelfAdjoint,
    CFC.one_le_iff (R := ℝ) c hc.isSelfAdjoint]
  refine forall₂_congr fun x hx ↦ ?_
  calc (1 : ℝ) ≤ x ^ t ↔ (1 : ℝ) ^ t ≤ x ^ t := by rw [Real.one_rpow]
    _ ↔ 1 ≤ x := Real.rpow_le_rpow_iff zero_le_one (hc.spectrum_pos hx).le ht

private lemma one_le_rpow_of_one_le {c : A} (hc : IsStrictlyPositive c) (hc1 : (1 : A) ≤ c)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 : A) ≤ c ^ t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [CFC.rpow_zero c hc.nonneg]
  · exact (one_le_rpow_iff_of_pos hc ht0).mpr hc1

/-- Seven-way characterization of the near-order `a ⪯ b` on strictly positive elements. -/
theorem nearOrder_tfae {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    [ nearOrder a b,
      (1 : A) ≤ CStarAlgebra.geomMean a⁻¹ʳ b,
      CStarAlgebra.geomMean a b⁻¹ʳ ≤ 1,
      ∃ t ∈ Ioc (0 : ℝ) 1, nearOrder a (spectralGeomMean t a b),
      ∃ t ∈ Ico (0 : ℝ) 1, nearOrder (spectralGeomMean t a b) b,
      ∃ t ∈ Ioc (0 : ℝ) 1, nearOrder a (wassersteinMean t a b),
      ∃ t ∈ Ico (0 : ℝ) 1, nearOrder (wassersteinMean t a b) b ].TFAE := by
  let c : A := CStarAlgebra.geomMean a⁻¹ʳ b
  have hc : IsStrictlyPositive c := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hcac : c * a * c = b := by
    simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit] using
      CStarAlgebra.thompsonReflect_geomMean ha.ringInverse hb
  tfae_have 1 ↔ 2 := nearOrder_iff a b
  tfae_have 2 ↔ 3 := geomMean_inv_left_one_le_iff ha hb
  tfae_have 1 → 4 := fun h ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, by rwa [spectralGeomMean_one ha hb]⟩
  tfae_have 4 → 1 := by
    rintro ⟨t, ht, hnt⟩
    have h0 := geomMean_inv_spectralGeomMean 0 t ha hb
    rw [spectralGeomMean_zero ha hb, sub_zero] at h0
    rw [nearOrder_iff, h0] at hnt
    exact (nearOrder_iff a b).mpr ((one_le_rpow_iff_of_pos hc ht.1).mp hnt)
  tfae_have 1 → 5 := fun h ↦ ⟨0, ⟨le_rfl, zero_lt_one⟩, by rwa [spectralGeomMean_zero ha hb]⟩
  tfae_have 5 → 1 := by
    rintro ⟨t, ht, hnt⟩
    have h1 := geomMean_inv_spectralGeomMean t 1 ha hb
    rw [spectralGeomMean_one ha hb] at h1
    rw [nearOrder_iff, h1] at hnt
    exact (nearOrder_iff a b).mpr ((one_le_rpow_iff_of_pos hc (sub_pos.mpr ht.2)).mp hnt)
  tfae_have 1 → 6 := fun h ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, by rwa [wassersteinMean_one ha hb]⟩
  tfae_have 6 → 1 := by
    rintro ⟨t, ht, hnt⟩
    have hw := isStrictlyPositive_arithMean₂ ⟨ht.1.le, ht.2⟩ isStrictlyPositive_one hc
    have hle := (nearOrder_conj_iff_le_of_commute isStrictlyPositive_one hw
      (Commute.one_left _) ha).mpr (by
        rw [one_mul, mul_one]; change nearOrder a (wassersteinMean t a b); exact hnt)
    have hsub : t • (1 : A) ≤ t • c := by
      have h := sub_le_sub_right hle ((1 - t) • (1 : A))
      simpa only [arithMean₂_def, add_sub_cancel_left] using
        (show (1 : A) - (1 - t) • (1 : A) = t • (1 : A) by module).symm.trans_le h
    have hm := smul_le_smul_of_nonneg_left hsub (inv_pos.mpr ht.1).le
    rw [smul_smul, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul, one_smul] at hm
    exact (nearOrder_iff a b).mpr hm
  tfae_have 1 → 7 := fun h ↦ ⟨0, ⟨le_rfl, zero_lt_one⟩, by rwa [wassersteinMean_zero]⟩
  tfae_have 7 → 1 := by
    rintro ⟨t, ht, hnt⟩
    have hw := isStrictlyPositive_arithMean₂ ⟨ht.1, ht.2.le⟩ isStrictlyPositive_one hc
    have hcomm : Commute (arithMean₂ t 1 c) c := by
      simpa only [arithMean₂_one] using commute_arithMean₂_one_left t 1 c
    have hle := (nearOrder_conj_iff_le_of_commute hw hc hcomm ha).mpr (by
      rw [hcac]; change nearOrder (wassersteinMean t a b) b; exact hnt)
    have hsub : (1 - t) • (1 : A) ≤ (1 - t) • c := by
      have h := sub_le_sub_right hle (t • c)
      simpa only [arithMean₂_def, add_sub_cancel_right] using
        h.trans_eq (show c - t • c = (1 - t) • c by module)
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hm := smul_le_smul_of_nonneg_left hsub (inv_pos.mpr h1t).le
    rw [smul_smul, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, one_smul] at hm
    exact (nearOrder_iff a b).mpr hm
  tfae_finish

/-- Near-order equivalence `a ⪯ b ↔ CStarAlgebra.geomMean a b⁻¹ʳ ≤ 1`. -/
theorem nearOrder_iff_geomMean_inv_right_le_one {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder a b ↔ CStarAlgebra.geomMean a b⁻¹ʳ ≤ 1 :=
  (nearOrder_tfae ha hb).out 1 3

/-- Near-order equivalence with left spectral geometric mean comparison. -/
theorem nearOrder_iff_exists_nearOrder_spectralGeomMean_left {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder a b ↔ ∃ t ∈ Ioc (0 : ℝ) 1, nearOrder a (spectralGeomMean t a b) :=
  (nearOrder_tfae ha hb).out 1 4

/-- Near-order equivalence with right spectral geometric mean comparison. -/
theorem nearOrder_iff_exists_nearOrder_spectralGeomMean_right {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder a b ↔ ∃ t ∈ Ico (0 : ℝ) 1, nearOrder (spectralGeomMean t a b) b :=
  (nearOrder_tfae ha hb).out 1 5

/-- Near-order equivalence with left Wasserstein mean comparison. -/
theorem nearOrder_iff_exists_nearOrder_wassersteinMean_left {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder a b ↔ ∃ t ∈ Ioc (0 : ℝ) 1, nearOrder a (wassersteinMean t a b) :=
  (nearOrder_tfae ha hb).out 1 6

/-- Near-order equivalence with right Wasserstein mean comparison. -/
theorem nearOrder_iff_exists_nearOrder_wassersteinMean_right {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder a b ↔ ∃ t ∈ Ico (0 : ℝ) 1, nearOrder (wassersteinMean t a b) b :=
  (nearOrder_tfae ha hb).out 1 7

/-- Near-order in-betweenness for the spectral geometric mean: `a ⪯ b` and `t ∈ [0, 1]` implies
`a ⪯ spectralGeomMean t a b ∧ spectralGeomMean t a b ⪯ b`. -/
theorem nearOrder_spectralGeomMean_inBetween {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hab : nearOrder a b) :
    nearOrder a (spectralGeomMean t a b) ∧ nearOrder (spectralGeomMean t a b) b := by
  have hc := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  refine ⟨?_, ?_⟩
  · have h0 := geomMean_inv_spectralGeomMean 0 t ha hb
    rw [spectralGeomMean_zero ha hb, sub_zero] at h0
    rw [nearOrder_iff, h0]
    exact one_le_rpow_of_one_le hc ((nearOrder_iff a b).mp hab) ht.1
  · have h1 := geomMean_inv_spectralGeomMean t 1 ha hb
    rw [spectralGeomMean_one ha hb] at h1
    rw [nearOrder_iff, h1]
    exact one_le_rpow_of_one_le hc ((nearOrder_iff a b).mp hab) (sub_nonneg.mpr ht.2)

/-- Near-order in-betweenness for the Wasserstein mean: `a ⪯ b` and `t ∈ [0, 1]` implies
`a ⪯ wassersteinMean t a b ∧ wassersteinMean t a b ⪯ b`. -/
theorem nearOrder_wassersteinMean_inBetween {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hab : nearOrder a b) :
    nearOrder a (wassersteinMean t a b) ∧ nearOrder (wassersteinMean t a b) b := by
  let c : A := CStarAlgebra.geomMean a⁻¹ʳ b
  have hc : IsStrictlyPositive c := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hw := isStrictlyPositive_arithMean₂ ht isStrictlyPositive_one hc
  have hcac : c * a * c = b := by
    simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit] using
      CStarAlgebra.thompsonReflect_geomMean ha.ringInverse hb
  have h1c : (1 : A) ≤ c := (nearOrder_iff a b).mp hab
  refine ⟨?_, ?_⟩
  · have h0 := (nearOrder_conj_iff_le_of_commute isStrictlyPositive_one hw
      (Commute.one_left _) ha).mp
    rw [one_mul, mul_one] at h0
    exact h0 (calc (1 : A) = arithMean₂ t 1 1 := (arithMean₂_self t 1).symm
      _ ≤ arithMean₂ t 1 c := arithMean₂_mono ht le_rfl h1c)
  · have hcomm : Commute (arithMean₂ t 1 c) c := by
      simpa only [arithMean₂_one] using commute_arithMean₂_one_left t 1 c
    have h0 := (nearOrder_conj_iff_le_of_commute hw hc hcomm ha).mp
    rw [hcac] at h0
    exact h0 (calc arithMean₂ t 1 c ≤ arithMean₂ t c c := arithMean₂_mono ht h1c le_rfl
      _ = c := arithMean₂_self t c)

/-- Geodesic parameter monotonicity for `metricGeomMean`: if `a ≤ b` and `s ≤ t`, then
`metricGeomMean s a b ≤ metricGeomMean t a b`. -/
theorem metricGeomMean_param_mono {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (hab : a ≤ b) {s t : ℝ} (hst : s ≤ t) :
    metricGeomMean s a b ≤ metricGeomMean t a b := by
  let w : A := CFC.conjSqrt a⁻¹ʳ b
  have hw : IsStrictlyPositive w :=
    (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  have hw1 : (1 : A) ≤ w := by
    simpa only [CFC.conjSqrt_ringInverse_self a ha] using
      CFC.conjSqrt_le_conjSqrt (c := a⁻¹ʳ) hab
  have hcs : ContinuousOn (fun x : ℝ ↦ x ^ s) (spectrum ℝ w) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hw.spectrum_pos hx).ne'
  have hct : ContinuousOn (fun x : ℝ ↦ x ^ t) (spectrum ℝ w) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hw.spectrum_pos hx).ne'
  have hrpow : w ^ s ≤ w ^ t := by
    rw [CFC.rpow_eq_cfc_real hw.nonneg, CFC.rpow_eq_cfc_real hw.nonneg,
      cfc_le_iff _ _ w hcs hct hw.isSelfAdjoint]
    intro x hx
    exact Real.rpow_le_rpow_of_exponent_le
      ((CFC.one_le_iff (R := ℝ) w hw.isSelfAdjoint).mp hw1 x hx) hst
  rw [metricGeomMean_def, metricGeomMean_def]
  exact CFC.conjSqrt_le_conjSqrt hrpow

end CommuteAndCharacterizations

section LimitPreservation

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Filter limit preservation of `nearOrder` in `ThompsonPoint A`. -/
theorem nearOrder_of_tendsto_thompsonPoint {ι : Type*} {F : Filter ι} [F.NeBot]
    {f g : ι → ThompsonPoint A} {l₁ l₂ : ThompsonPoint A}
    (hf : Tendsto f F (𝓝 l₁)) (hg : Tendsto g F (𝓝 l₂))
    (hfg : ∀ᶠ x in F, nearOrder (f x).val (g x).val) :
    nearOrder l₁.val l₂.val := by
  let invPt : ThompsonPoint A → ThompsonPoint A := fun p ↦ ⟨p.val⁻¹ʳ, p.pos.ringInverse⟩
  have hinv_cont : Continuous invPt :=
    (Isometry.of_dist_eq fun x y ↦ CStarAlgebra.thompsonDist_ringInverse x.pos y.pos).continuous
  let half : Icc (0 : ℝ) 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let midPt : ThompsonPoint A × ThompsonPoint A → ThompsonPoint A := fun p ↦
    ⟨metricGeomMean half.1 p.1.val p.2.val,
      metricGeomMean_isStrictlyPositive half.1 p.1.pos p.2.pos⟩
  have hmid_cont : Continuous midPt :=
    continuous_metricGeomMean_Icc.comp (continuous_const.prodMk continuous_id)
  let m : ι → ThompsonPoint A := fun x ↦ midPt (invPt (f x), g x)
  let L : ThompsonPoint A := midPt (invPt l₁, l₂)
  have hm_tend : Tendsto m F (𝓝 L) := hmid_cont.continuousAt.tendsto.comp
    (by rw [nhds_prod_eq]; exact (hinv_cont.continuousAt.tendsto.comp hf).prodMk hg)
  have hnorm : Tendsto (fun x ↦ (m x).val) F (𝓝 L.val) :=
    (CStarAlgebra.tendsto_thompsonDist_zero_iff_tendsto_norm (fun x ↦ (m x).pos) L.pos).mp
      (tendsto_iff_dist_tendsto_zero.mp hm_tend)
  have hev : ∀ᶠ x in F, (1 : A) ≤ (m x).val := by
    filter_upwards [hfg] with x hx
    simpa only [m, midPt, invPt, half, metricGeomMean_half] using (nearOrder_iff _ _).mp hx
  have h1L : (1 : A) ≤ CStarAlgebra.geomMean l₁.val⁻¹ʳ l₂.val := by
    simpa only [L, midPt, invPt, half, metricGeomMean_half] using ge_of_tendsto hnorm hev
  exact (nearOrder_iff _ _).mpr h1L

/-- Filter limit preservation of `nearOrder` in the norm topology of a unital $C^*$-algebra. -/
theorem nearOrder_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    {f g : ι → A} {l₁ l₂ : A}
    (hf : Tendsto f F (𝓝 l₁)) (hg : Tendsto g F (𝓝 l₂))
    (hl₁ : IsStrictlyPositive l₁) (hl₂ : IsStrictlyPositive l₂)
    (hfg : ∀ᶠ x in F,
      IsStrictlyPositive (f x) ∧ IsStrictlyPositive (g x) ∧ nearOrder (f x) (g x)) :
    nearOrder l₁ l₂ := by
  classical
  let liftPt (u : ι → A) (l : A) (hl : IsStrictlyPositive l) : ι → ThompsonPoint A :=
    fun x ↦ if hx : IsStrictlyPositive (u x) then ⟨u x, hx⟩ else ⟨l, hl⟩
  have mkTend (u : ι → A) (l : A) (hl : IsStrictlyPositive l) (hu : Tendsto u F (𝓝 l))
      (hev : ∀ᶠ x in F, IsStrictlyPositive (u x)) :
      Tendsto (liftPt u l hl) F (𝓝 ⟨l, hl⟩) ∧ (fun x ↦ (liftPt u l hl x).val) =ᶠ[F] u := by
    have heq : (fun x ↦ (liftPt u l hl x).val) =ᶠ[F] u := by
      filter_upwards [hev] with x hx; simp only [liftPt, dite_eq_left hx]
    exact ⟨tendsto_iff_dist_tendsto_zero.mpr
      ((CStarAlgebra.tendsto_thompsonDist_zero_iff_tendsto_norm
        (fun x ↦ (liftPt u l hl x).pos) hl).mpr (hu.congr' heq.symm)), heq⟩
  obtain ⟨hf'_tend, hf'_eq⟩ := mkTend f l₁ hl₁ hf (hfg.mono fun _ h ↦ h.1)
  obtain ⟨hg'_tend, hg'_eq⟩ := mkTend g l₂ hl₂ hg (hfg.mono fun _ h ↦ h.2.1)
  have hfg' : ∀ᶠ x in F, nearOrder (liftPt f l₁ hl₁ x).val (liftPt g l₂ hl₂ x).val := by
    filter_upwards [hfg, hf'_eq, hg'_eq] with x hx hfx hgx; rw [hfx, hgx]; exact hx.2.2
  exact nearOrder_of_tendsto_thompsonPoint hf'_tend hg'_tend hfg'

end LimitPreservation

end Papers.arxiv_2407_07438

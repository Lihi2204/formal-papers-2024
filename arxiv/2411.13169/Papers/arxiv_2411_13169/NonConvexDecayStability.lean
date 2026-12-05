module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Li Shen, Zerui Tao, Yan Sun,
   Guodong Zheng, Dacheng Tao, "A Unified Analysis for Finite Weight Averaging",
   arXiv:2411.13169 (v1), https://arxiv.org/abs/2411.13169. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13169.NonConvexConstStability
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Convex Stability Analysis: Decaying Stepsizes, Counterexample, and Non-Vacuity

Decaying-stepsize uniform stability and generalization bounds for Finite Weight Averaging on
`[0, 1]`-bounded smooth non-convex losses, small-`k` exponent comparison, counterexample, and
Hilbert-space non-vacuity witness (`arXiv:2411.13169v1`, Section 3.2), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.13169».fwa_integral_abs_sub_nonconvex_decay`,
  `Papers.«arxiv-2411.13169».fwa_uniformStability_nonconvex_decay`,
  `Papers.«arxiv-2411.13169».fwa_genError_nonconvex_decay`: `O(T^{cβ / (1 + cβ)} / n)` bounds.
* `Papers.«arxiv-2411.13169».fwa_uniformStability_nonconvex_decay_small_k`: small-`k` corollary.
* `Papers.«arxiv-2411.13169».not_fwa_uniformStability_nonconvex_decay_paper`: refutation of
  `O(T^{5/17} / n)` for `k = 2, c = 1, β = 1 / 2, L = 1` via a `Θ(T^{3/10} / n)` lower bound.
* `Papers.«arxiv-2411.13169».exists_nontrivial_nonconvex_fwa_stability`: witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

`non-convex.tex` (`:40-108`, Theorem
`\label{thm:stability-non-with-decay}`) and `appendix.tex`
(`:220-336`, `\label{proof-thm-non-with-decay}`).

## Formalization notes

In `non-convex.tex:40-45, 71` (Theorem `\label{thm:stability-non-with-decay}`) and
`appendix.tex:287-334`, `t_0 = T^{cβ / (cβ + k)}` is substituted prematurely in Eq. `\label{41}`
and `appendix.tex:318` needs `cβ / k - k cβ / (cβ + k) > 0` (false for `k ≥ 2`, `cβ ≤ 1`). For
`k = 2, c = 1, β = 1 / 2`, single-hit paths force instability `≥ (1 / 128) T^{3/10} / n`
(`3 / 10 > 5 / 17`, `not_fwa_uniformStability_nonconvex_decay_paper`). Setting
`t_0 = ⌊T^{cβ / (1 + cβ)}⌋` in `noHitDiff_succ_le` gives `O(T^{cβ / (1 + cβ)} / n)`
(`fwa_uniformStability_nonconvex_decay`), yielding the stated exponent when `cβ < 1` and
`k² - k ≤ cβ / (1 - cβ)` (`fwa_uniformStability_nonconvex_decay_small_k`).
-/

public section
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_13169

/-! ### 1. Decaying-Stepsize Stability and Generalization Bounds -/

private lemma Icc_insert_right {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
    have h := mul_le_mul_of_nonneg_left (one_sub_mul_le_one_sub_pow hx0 hx1 k) (sub_nonneg.mpr hx1)
    push_cast; rw [pow_succ']; nlinarith [sq_nonneg x, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma hasLipschitzGrad_real_of_hasDerivAt {β : ℝ} {f g : ℝ → ℝ} (hβ : 0 ≤ β)
    (hderiv : ∀ w, HasDerivAt f (g w) w) (hlip : ∀ u v, |g u - g v| ≤ β * |u - v|) :
    TauCeti.HasLipschitzGrad β f g := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hβ, fun w ↦ ?_, fun u v ↦ ?_⟩
  · have h : ContinuousLinearMap.toSpanSingleton ℝ (g w) = innerSL ℝ (g w) := by
      ext; simp [mul_comm]
    rw [← h]; exact (hderiv w).hasFDerivAt
  · simpa [Real.norm_eq_abs] using hlip u v

private lemma one_add_div_le_div_rpow {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 2 ≤ m) :
    1 + b / (m : ℝ) ≤ ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ b := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hsub : 1 - 1 / (m : ℝ) = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp
  have hle : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    linarith [hsub, Real.add_one_le_exp (-(1 / (m : ℝ)))]
  have hrpow : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ b ≤ Real.exp (-(b / (m : ℝ))) :=
    (Real.rpow_le_rpow (by positivity) hle hb).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos (div_pos hm1_pos hm_pos) b) hrpow
  rw [← Real.exp_neg, neg_neg, ← Real.inv_rpow (by positivity), inv_div] at hinv
  linarith [Real.add_one_le_exp (b / (m : ℝ)), hinv]

private lemma sum_Icc_rpow_neg_one_add_le {b : ℝ} (hb : 0 < b) {t₀ t : ℕ} (ht₀ : 1 ≤ t₀)
    (ht : t₀ ≤ t) : ∑ m ∈ Finset.Icc (t₀ + 1) t, (m : ℝ) ^ (-(1 + b)) ≤ (t₀ : ℝ) ^ (-b) / b := by
  have hstep : ∀ {m : ℕ}, 2 ≤ m → b * (m : ℝ) ^ (-(1 + b)) ≤ ((m - 1 : ℕ) : ℝ) ^ (-b) -
      (m : ℝ) ^ (-b) := fun {m} hm ↦ by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hmul := mul_le_mul_of_nonneg_right (one_add_div_le_div_rpow hb.le hm)
      (Real.rpow_nonneg hm_pos.le (-b))
    have hrhs : ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ b * (m : ℝ) ^ (-b) = ((m - 1 : ℕ) : ℝ) ^ (-b) := by
      rw [div_eq_mul_inv, Real.mul_rpow hm_pos.le (inv_nonneg.mpr hm1_pos.le),
        Real.inv_rpow hm1_pos.le, ← Real.rpow_neg hm1_pos.le, mul_comm ((m : ℝ) ^ b), mul_assoc,
        ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hlhs : (1 + b / (m : ℝ)) * (m : ℝ) ^ (-b) = (m : ℝ) ^ (-b) + b * (m : ℝ) ^ (-(1 + b)) := by
      rw [add_mul, one_mul, div_eq_mul_inv, mul_assoc,
        show (m : ℝ)⁻¹ = (m : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
        ← Real.rpow_add hm_pos, show -1 + -b = -(1 + b) by ring]
    linarith
  have htel : ∀ d : ℕ, b * ∑ m ∈ Finset.Icc (t₀ + 1) (t₀ + d), (m : ℝ) ^ (-(1 + b)) ≤
      (t₀ : ℝ) ^ (-b) - ((t₀ + d : ℕ) : ℝ) ^ (-b) := fun d ↦ by induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Icc_insert_right (by omega), Finset.sum_insert (by simp), mul_add]
      have h := hstep (m := t₀ + d + 1) (by omega)
      rw [show t₀ + d + 1 - 1 = t₀ + d by omega] at h; linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [le_div_iff₀ hb, mul_comm]
  linarith [htel d, Real.rpow_nonneg (Nat.cast_nonneg (t₀ + d)) (-b)]

private lemma prod_Icc_one_add_div_le_rpow {b : ℝ} (hb : 0 ≤ b) {m t : ℕ} (hm : 1 ≤ m)
    (hmt : m ≤ t) :
    ∏ s ∈ Finset.Icc (m + 1) t, (1 + b / (s : ℝ)) ≤ (t : ℝ) ^ b * (m : ℝ) ^ (-b) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmt; induction d with
  | zero =>
    simp only [Nat.add_zero, show Finset.Icc (m + 1) m = ∅ from Finset.Icc_eq_empty (by omega),
      Finset.prod_empty, ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, le_rfl]
  | succ d ih =>
    have hmd_pos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d)
    have hmd1_pos : (0 : ℝ) < ((m + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d + 1)
    rw [← Nat.add_assoc, Icc_insert_right (by omega), Finset.prod_insert (by simp), mul_comm]
    have h1 := one_add_div_le_div_rpow hb (m := m + d + 1) (by omega)
    rw [show m + d + 1 - 1 = m + d by omega] at h1
    refine (mul_le_mul (ih (Nat.le_add_right m d)) h1 (by positivity) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow hmd1_pos.le (inv_nonneg.mpr hmd_pos.le),
      Real.inv_rpow hmd_pos.le, ← Real.rpow_neg hmd_pos.le,
      show ((m + d : ℕ) : ℝ) ^ b * (m : ℝ) ^ (-b) *
        (((m + d + 1 : ℕ) : ℝ) ^ b * ((m + d : ℕ) : ℝ) ^ (-b)) =
        (((m + d : ℕ) : ℝ) ^ b * ((m + d : ℕ) : ℝ) ^ (-b)) *
        (((m + d + 1 : ℕ) : ℝ) ^ b * (m : ℝ) ^ (-b)) by ring,
      ← Real.rpow_add hmd_pos, add_neg_cancel, Real.rpow_zero, one_mul]

section DecayStability
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `[0, 1]`-valued, `L`-Lipschitz (`0 ≤ L`), `β`-smooth (`0 < β`) losses, there exists `C ≥ 0`
such that FWA with unit weights on `Finset.Icc 1 k` (`1 ≤ k ≤ T`) and stepsizes
`0 ≤ α t ≤ c / t` (`1 ≤ t ≤ T`, `0 < c`) satisfies
`𝔼 |F (w̄_T^k) z - F (w̄_T^{k'}) z| ≤ C * T ^ (c * β / (1 + c * β)) / n` on datasets differing
in at most one coordinate. -/
theorem fwa_integral_abs_sub_nonconvex_decay {L β : ℝ} (c : ℝ) (hL : 0 ≤ L) (hβ : 0 < β)
    (hc : 0 < c) (F : E → Z → ℝ) (gradF : E → Z → E) (hF_range : ∀ w z, F w z ∈ Set.Icc (0 : ℝ) 1)
    (hF_lip : ∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T k n : ℕ} [NeZero n], 1 ≤ k → k ≤ T →
      ∀ {ρ : ℕ → ℝ}, (∀ j ∈ Finset.Icc 1 k, ρ j = 1) →
        ∀ (w₀ : E) (α : ℕ → ℝ), (∀ t ∈ Finset.Icc 1 T, 0 ≤ α t ∧ α t ≤ c / (t : ℝ)) →
          ∀ {S S' : Fin n → Z}, DifferInAtMostOne S S' → ∀ z : Z, ∫ ω : Fin T → Fin n,
            |F (fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k) z -
              F (fwaIterate (sgdIterate gradF S' α w₀ (extendIdx ω)) ρ T k) z|
            ∂(unifIdxMeasure n T) ≤ C * (T : ℝ) ^ (c * β / (1 + c * β)) / (n : ℝ) := by
  let b : ℝ := c * β; have hb : 0 < b := mul_pos hc hβ
  let p : ℝ := b / (1 + b); have hp_pos : 0 < p := div_pos hb (by positivity)
  have hp_lt1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let C : ℝ := max 2 (1 + 2 ^ (2 + b) * L ^ 2 / β)
  refine ⟨C, by positivity, ?_⟩; intro T k n _ hk hkT ρ hρ w₀ α hα S S' hdiff z
  let μ : Measure (Fin T → Fin n) := unifIdxMeasure n T
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unifIdxMeasure n T
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (le_trans hk hkT)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast le_trans hk hkT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hTp_pos : 0 < (T : ℝ) ^ p := Real.rpow_pos_of_pos hT_pos p
  let wbar := fun ω : Fin T → Fin n ↦ fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k
  let wbar' := fun ω : Fin T → Fin n ↦ fwaIterate (sgdIterate gradF S' α w₀ (extendIdx ω)) ρ T k
  rcases differInAtMostOne_iff.mp hdiff with ⟨i₀, hi₀⟩ | rfl
  · by_cases hn_small : (n : ℝ) ≤ 2 * (T : ℝ) ^ p
    · have hint1 : ∫ ω : Fin T → Fin n, |F (wbar ω) z - F (wbar' ω) z| ∂μ ≤ 1 :=
        (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
          abs_sub_le_one_of_mem_Icc (hF_range _ _) (hF_range _ _)).trans_eq
          (by simp [Measure.real_def, measure_univ])
      exact hint1.trans ((le_div_iff₀ hn_pos).mpr ((one_mul (n : ℝ)).trans_le
        (hn_small.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hTp_pos.le))))
    · push Not at hn_small; let t₀ : ℕ := Nat.floor ((T : ℝ) ^ p)
      have ht₀_pos : 1 ≤ t₀ := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT1 hp_pos.le)
      have ht₀_real_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀_pos
      have ht₀_le_Tp : (t₀ : ℝ) ≤ (T : ℝ) ^ p := Nat.floor_le hTp_pos.le
      have hTp_le_2t₀ : (T : ℝ) ^ p ≤ 2 * (t₀ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((T : ℝ) ^ p), (by exact_mod_cast ht₀_pos : (1 : ℝ) ≤ t₀)]
      have ht₀_le_T : t₀ ≤ T := by
        exact_mod_cast ht₀_le_Tp.trans
          ((Real.rpow_le_rpow_of_exponent_le hT1 hp_lt1.le).trans_eq (Real.rpow_one _))
      let Δ := noHitDiff gradF S S' α w₀ i₀ t₀; let S_sum : ℕ → ℝ := fun t ↦
        ∑ m ∈ Finset.Icc (t₀ + 1) t, (1 / (m : ℝ)) * ∏ s ∈ Finset.Icc (m + 1) t, (1 + b / (s : ℝ))
      have hΔ_bound : ∀ t : ℕ, t₀ ≤ t → t ≤ T → Δ t ≤ (2 * c * L / (n : ℝ)) * S_sum t := by
        intro t ht htT; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; induction d with
        | zero => simp [Δ, S_sum, noHitDiff_eq_zero_of_le gradF α w₀ hi₀ (le_refl _)]
        | succ d ih =>
          have htd : t₀ ≤ t₀ + d := Nat.le_add_right t₀ d
          have hmem : t₀ + d + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hstep := noHitDiff_succ_le hL F gradF hF_lip hF_smooth hi₀ α w₀
            (hα (t₀ + d + 1) hmem).1 htd
          have hnn : 0 ≤ Δ (t₀ + d) := noHitDiff_nonneg gradF S S' α w₀ i₀ t₀ (t₀ + d)
          have hcoeff : 1 + α (t₀ + d + 1) * β ≤ 1 + b / ((t₀ + d + 1 : ℕ) : ℝ) := by
            dsimp [b]; linarith [mul_le_mul_of_nonneg_right (hα (t₀ + d + 1) hmem).2 hβ.le,
              show c / ((t₀ + d + 1 : ℕ) : ℝ) * β = c * β / ((t₀ + d + 1 : ℕ) : ℝ) by ring]
          have hadd : 2 * L * α (t₀ + d + 1) / (n : ℝ) ≤
              (2 * c * L / (n : ℝ)) * (1 / ((t₀ + d + 1 : ℕ) : ℝ)) :=
            (by gcongr; exact (hα (t₀ + d + 1) hmem).2 :
              _ ≤ 2 * L * (c / ((t₀ + d + 1 : ℕ) : ℝ)) / (n : ℝ)).trans_eq (by ring)
          have hsplit_sum : S_sum (t₀ + (d + 1)) =
              (1 + b / ((t₀ + d + 1 : ℕ) : ℝ)) * S_sum (t₀ + d) + 1 / ((t₀ + d + 1 : ℕ) : ℝ) := by
            dsimp [S_sum]; rw [← Nat.add_assoc, Icc_insert_right (by omega),
              Finset.sum_insert (by simp), Finset.Icc_eq_empty (by omega), Finset.prod_empty,
              mul_one, add_comm]
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
            have := (Finset.mem_Icc.mp hm).2
            rw [Icc_insert_right (by omega), Finset.prod_insert (by simp)]; ring
          rw [show t₀ + (d + 1) = t₀ + d + 1 by omega] at hsplit_sum ⊢
          linarith [hstep.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff hnn) hadd),
            mul_le_mul_of_nonneg_left (ih htd (by omega))
              (by positivity : 0 ≤ 1 + b / ((t₀ + d + 1 : ℕ) : ℝ)),
            show (1 + b / ((t₀ + d + 1 : ℕ) : ℝ)) * ((2 * c * L / (n : ℝ)) * S_sum (t₀ + d)) +
              (2 * c * L / (n : ℝ)) * (1 / ((t₀ + d + 1 : ℕ) : ℝ)) =
              (2 * c * L / (n : ℝ)) * S_sum (t₀ + d + 1) by rw [hsplit_sum]; ring]
      have hΔ_le : ∀ t, t₀ ≤ t → t ≤ T →
          Δ t ≤ (2 * L / (β * (n : ℝ))) * ((T : ℝ) / (t₀ : ℝ)) ^ b := fun t ht1 ht2 ↦ by
        have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le ht₀_pos ht1)
        have hsum_bd : S_sum t ≤ (t : ℝ) ^ b * ((t₀ : ℝ) ^ (-b) / b) := by
          calc S_sum t ≤ ∑ m ∈ Finset.Icc (t₀ + 1) t,
                  (1 / (m : ℝ)) * ((t : ℝ) ^ b * (m : ℝ) ^ (-b)) :=
                Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
                  (prod_Icc_one_add_div_le_rpow hb.le
                    (by have := (Finset.mem_Icc.mp hm).1; omega) (Finset.mem_Icc.mp hm).2)
                  (by positivity)
            _ = (t : ℝ) ^ b * ∑ m ∈ Finset.Icc (t₀ + 1) t, (m : ℝ) ^ (-(1 + b)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
                have hm_pos : (0 : ℝ) < (m : ℝ) :=
                  Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
                rw [show 1 / (m : ℝ) = (m : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; ring,
                  ← mul_assoc, mul_comm ((m : ℝ) ^ (-1 : ℝ)), mul_assoc, ← Real.rpow_add hm_pos,
                  show -1 + -b = -(1 + b) by ring]
            _ ≤ (t : ℝ) ^ b * ((t₀ : ℝ) ^ (-b) / b) := mul_le_mul_of_nonneg_left
                (sum_Icc_rpow_neg_one_add_le hb ht₀_pos ht1) (by positivity)
        calc Δ t ≤ (2 * c * L / (n : ℝ)) * ((t : ℝ) ^ b * ((t₀ : ℝ) ^ (-b) / b)) :=
              (hΔ_bound t ht1 ht2).trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
          _ = (2 * L / (β * (n : ℝ))) * ((t : ℝ) / (t₀ : ℝ)) ^ b := by
              rw [div_eq_mul_inv (t : ℝ) (t₀ : ℝ),
                Real.mul_rpow ht_pos.le (inv_nonneg.mpr ht₀_real_pos.le),
                Real.inv_rpow ht₀_real_pos.le, ← Real.rpow_neg ht₀_real_pos.le]
              dsimp [b]; field_simp
          _ ≤ (2 * L / (β * (n : ℝ))) * ((T : ℝ) / (t₀ : ℝ)) ^ b := by gcongr
      let E₀ : Set (Fin T → Fin n) := noHitSet t₀ T i₀
      have hsplit := (integral_add_compl (f := fun ω ↦ |F (wbar ω) z - F (wbar' ω) z|) (μ := μ)
        (s := E₀) MeasurableSet.of_discrete Integrable.of_finite).symm
      have hpart1 : ∫ ω in E₀, |F (wbar ω) z - F (wbar' ω) z| ∂μ ≤
          (2 * L ^ 2 / (β * (n : ℝ))) * ((T : ℝ) / (t₀ : ℝ)) ^ b := by
        have h_fwa := setIntegral_fwaIterate_abs_diff_le
          (B := (2 * L / (β * (n : ℝ))) * ((T : ℝ) / (t₀ : ℝ)) ^ b) hk hρ F z hL (hF_lip z)
          (fun ω ↦ sgdIterate gradF S α w₀ (extendIdx ω))
          (fun ω ↦ sgdIterate gradF S' α w₀ (extendIdx ω)) E₀ fun j hj ↦ by
          have := (Finset.mem_Icc.mp hj).2; by_cases hle0 : T - k + j ≤ t₀
          · rw [setIntegral_noHit_sgdIterate_eq_of_lt gradF α w₀ hi₀ hle0 ht₀_le_T]; positivity
          · rw [setIntegral_noHit_sgdIterate_eq_of_ge gradF S S' α w₀ i₀ (by omega) (by omega)]
            exact hΔ_le (T - k + j) (by omega) (by omega)
        linarith [show L * ((2 * L / (β * (n : ℝ))) * ((T : ℝ) / (t₀ : ℝ)) ^ b) =
          (2 * L ^ 2 / (β * (n : ℝ))) * ((T : ℝ) / (t₀ : ℝ)) ^ b by ring]
      have hpart2 : ∫ ω in E₀ᶜ, |F (wbar ω) z - F (wbar' ω) z| ∂μ ≤ (t₀ : ℝ) / (n : ℝ) := by
        exact (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
          abs_sub_le_one_of_mem_Icc (hF_range _ _) (hF_range _ _)).trans
          (by simpa [Measure.real_def, show E₀ᶜ =
            {ω : Fin T → Fin n | ∃ s : Fin T, (s : ℕ) < t₀ ∧ ω s = i₀} by ext; simp [E₀]] using
            unifIdxMeasure_prob_hit_le i₀ t₀)
      have hratio_bd : ((T : ℝ) / (t₀ : ℝ)) ^ b ≤ 2 ^ (1 + b) * (T : ℝ) ^ p := by
        have hT_bd : (T : ℝ) ^ b ≤ (2 * (t₀ : ℝ)) ^ (1 + b) := by
          have h1 := Real.rpow_le_rpow hTp_pos.le hTp_le_2t₀ (by positivity : 0 ≤ 1 / p)
          rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
            one_div] at h1; have h2 := Real.rpow_le_rpow hT_pos.le h1 hb.le
          rwa [← Real.rpow_mul (by positivity), ← div_eq_inv_mul,
            show b / p = 1 + b by dsimp [p]; field_simp] at h2
        calc ((T : ℝ) / (t₀ : ℝ)) ^ b = (T : ℝ) ^ b * (t₀ : ℝ) ^ (-b) := by
              rw [div_eq_mul_inv, Real.mul_rpow hT_pos.le (inv_nonneg.mpr ht₀_real_pos.le),
                Real.inv_rpow ht₀_real_pos.le, ← Real.rpow_neg ht₀_real_pos.le]
          _ ≤ (2 * (t₀ : ℝ)) ^ (1 + b) * (t₀ : ℝ) ^ (-b) :=
              mul_le_mul_of_nonneg_right hT_bd (Real.rpow_nonneg ht₀_real_pos.le (-b))
          _ = 2 ^ (1 + b) * (t₀ : ℝ) := by
              rw [Real.mul_rpow (by positivity) ht₀_real_pos.le, mul_assoc,
                ← Real.rpow_add ht₀_real_pos, show 1 + b + -b = (1 : ℝ) by ring, Real.rpow_one]
          _ ≤ 2 ^ (1 + b) * (T : ℝ) ^ p := mul_le_mul_of_nonneg_left ht₀_le_Tp (by positivity)
      have h2pow : 2 * (2 : ℝ) ^ (1 + b) = (2 : ℝ) ^ (2 + b) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]; norm_num; ring
      calc ∫ ω : Fin T → Fin n, |F (wbar ω) z - F (wbar' ω) z| ∂μ
          ≤ (t₀ : ℝ) / (n : ℝ) +
              (2 * L ^ 2 / (β * (n : ℝ))) * ((T : ℝ) / (t₀ : ℝ)) ^ b := by linarith
        _ ≤ (T : ℝ) ^ p / (n : ℝ) +
              (2 * L ^ 2 / (β * (n : ℝ))) * (2 ^ (1 + b) * (T : ℝ) ^ p) := by gcongr
        _ = (1 + 2 ^ (2 + b) * L ^ 2 / β) * (T : ℝ) ^ p / (n : ℝ) := by rw [← h2pow]; field_simp
        _ ≤ C * (T : ℝ) ^ p / (n : ℝ) := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hTp_pos.le) hn_pos.le
  · simp only [sub_self, abs_zero, integral_zero]; positivity

/-- For `[0, 1]`-valued, `L`-Lipschitz (`0 ≤ L`), `β`-smooth (`0 < β`) losses, there exists `C ≥ 0`
such that FWA with unit weights on `Finset.Icc 1 k` (`1 ≤ k ≤ T`) and stepsizes
`0 ≤ α t ≤ c / t` (`1 ≤ t ≤ T`, `0 < c`) is `(C * T ^ (c * β / (1 + c * β)) / n)`-uniformly
stable. -/
theorem fwa_uniformStability_nonconvex_decay {L β : ℝ} (c : ℝ) (hL : 0 ≤ L) (hβ : 0 < β)
    (hc : 0 < c) (F : E → Z → ℝ) (gradF : E → Z → E) (hF_range : ∀ w z, F w z ∈ Set.Icc (0 : ℝ) 1)
    (hF_lip : ∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T k n : ℕ} [NeZero n], 1 ≤ k → k ≤ T →
      ∀ {ρ : ℕ → ℝ}, (∀ j ∈ Finset.Icc 1 k, ρ j = 1) → ∀ (w₀ : E) (α : ℕ → ℝ),
        (∀ t ∈ Finset.Icc 1 T, 0 ≤ α t ∧ α t ≤ c / (t : ℝ)) → IsUniformlyStable
          (fun S ω ↦ fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
          (unifIdxMeasure n T) F (C * (T : ℝ) ^ (c * β / (1 + c * β)) / (n : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ := fwa_integral_abs_sub_nonconvex_decay c hL hβ hc F gradF hF_range
    hF_lip hF_smooth; refine ⟨C, hC, ?_⟩; intro T k n _ hk hkT ρ hρ w₀ α hα
  exact isUniformlyStable_unifIdx_of_integral_abs_sub_le fun _ _ hdiff z ↦
    hmain hk hkT hρ w₀ α hα hdiff z

/-- When `c * β < 1` and `k ^ 2 - k ≤ c * β / (1 - c * β)` (`1 ≤ k`), FWA with unit weights on
`Finset.Icc 1 k` and stepsizes `0 ≤ α t ≤ c / t` (`1 ≤ t ≤ T`) achieves uniform stability at
exponent `(k * c * β + (c * β) ^ 2) / (2 * k * c * β + (c * β) ^ 2 + k ^ 2 * (1 - c * β))`. -/
theorem fwa_uniformStability_nonconvex_decay_small_k {L β : ℝ} (c : ℝ) (hL : 0 ≤ L) (hβ : 0 < β)
    (hc : 0 < c) (hcb : c * β < 1) {k : ℕ} (hk : 1 ≤ k)
    (hk_small : (k : ℝ) ^ 2 - (k : ℝ) ≤ (c * β) / (1 - c * β))
    (F : E → Z → ℝ) (gradF : E → Z → E) (hF_range : ∀ w z, F w z ∈ Set.Icc (0 : ℝ) 1)
    (hF_lip : ∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T n : ℕ} [NeZero n], k ≤ T →
      ∀ {ρ : ℕ → ℝ}, (∀ j ∈ Finset.Icc 1 k, ρ j = 1) → ∀ (w₀ : E) (α : ℕ → ℝ),
        (∀ t ∈ Finset.Icc 1 T, 0 ≤ α t ∧ α t ≤ c / (t : ℝ)) → let b : ℝ := c * β; let e_decay : ℝ :=
          ((k : ℝ) * b + b ^ 2) / (2 * (k : ℝ) * b + b ^ 2 + (k : ℝ) ^ 2 * (1 - b))
          IsUniformlyStable (fun S ω ↦ fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
            (unifIdxMeasure n T) F (C * (T : ℝ) ^ e_decay / (n : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ := fwa_uniformStability_nonconvex_decay c hL hβ hc F gradF hF_range hF_lip
    hF_smooth; refine ⟨C, hC, ?_⟩; intro T n _ hkT ρ hρ w₀ α hα b e_decay
  have hb : 0 < b := mul_pos hc hβ; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hexp_le : b / (1 + b) ≤ e_decay := by
    dsimp [e_decay]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := (le_div_iff₀ (sub_pos.mpr hcb)).mp hk_small
    dsimp [b] at hmul ⊢; nlinarith [sq_nonneg (c * β), mul_pos hk_pos hb]
  have hbase := isUniformlyStable_iff.mp (hmain (n := n) hk hkT hρ w₀ α hα)
  refine isUniformlyStable_iff.mpr fun S S' hdiff z ↦ (hbase S S' hdiff z).trans ?_
  have hrpow : (T : ℝ) ^ (b / (1 + b)) ≤ (T : ℝ) ^ e_decay :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_trans hk hkT) hexp_le; gcongr

/-- Expected generalization error bound `C * T ^ (c * β / (1 + c * β)) / n` for FWA with unit
weights on `Finset.Icc 1 k` (`1 ≤ k ≤ T`) and stepsizes `0 ≤ α t ≤ c / t` (`1 ≤ t ≤ T`) on
`[0, 1]`-valued, `L`-Lipschitz, `β`-smooth losses under joint integrability. -/
theorem fwa_genError_nonconvex_decay [MeasurableSpace Z] {L β : ℝ} (c : ℝ) (hL : 0 ≤ L)
    (hβ : 0 < β) (hc : 0 < c) (F : E → Z → ℝ) (gradF : E → Z → E)
    (hF_range : ∀ w z, F w z ∈ Set.Icc (0 : ℝ) 1) (hF_lip : ∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T k n : ℕ} [NeZero n] (D : Measure Z) [IsProbabilityMeasure D],
      1 ≤ k → k ≤ T → ∀ {ρ : ℕ → ℝ}, (∀ j ∈ Finset.Icc 1 k, ρ j = 1) → ∀ (w₀ : E) (α : ℕ → ℝ),
        (∀ t ∈ Finset.Icc 1 T, 0 ≤ α t ∧ α t ≤ c / (t : ℝ)) →
          Integrable (fun p : ((Fin n → Z) × Z) × (Fin T → Fin n) ↦
            F (fwaIterate (sgdIterate gradF p.1.1 α w₀ (extendIdx p.2)) ρ T k) p.1.2)
            (((Measure.pi (fun _ : Fin n ↦ D)).prod D).prod (unifIdxMeasure n T)) →
          (∀ i : Fin n, Integrable (fun p : (Fin n → Z) × (Fin T → Fin n) ↦
            F (fwaIterate (sgdIterate gradF p.1 α w₀ (extendIdx p.2)) ρ T k) (p.1 i))
            ((Measure.pi (fun _ : Fin n ↦ D)).prod (unifIdxMeasure n T))) →
          |∫ S : Fin n → Z, ∫ ω : Fin T → Fin n, genError D F S
            (fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
            ∂(unifIdxMeasure n T) ∂(Measure.pi (fun _ : Fin n ↦ D))| ≤
            C * (T : ℝ) ^ (c * β / (1 + c * β)) / (n : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := fwa_uniformStability_nonconvex_decay c hL hβ hc F gradF hF_range
    hF_lip hF_smooth; refine ⟨C, hC, ?_⟩; intro T k n _ D _ hk hkT ρ hρ w₀ α hα hint hdiag
  exact generalization_in_expectation_unifIdx D _ F (hmain hk hkT hρ w₀ α hα) hint hdiag

end DecayStability

/-! ### 2. Counterexample to the Smaller Decaying-Stepsize Exponent for `k = 2` -/

private def singleHit {T n : ℕ} [NeZero n] (m : ℕ) (hm : m < T) (y : Fin (T - 1) → Fin (n - 1)) :
    Fin T → Fin n := fun s ↦ have := s.isLt; if hEq : (s : ℕ) = m then 0
  else if hlt : (s : ℕ) < m then Fin.cast (Nat.sub_add_cancel (NeZero.pos n)) (y ⟨s, by omega⟩).succ
  else Fin.cast (Nat.sub_add_cancel (NeZero.pos n)) (y ⟨(s : ℕ) - 1, by omega⟩).succ

private lemma singleHit_eq_zero_iff {T n : ℕ} [NeZero n] (m : ℕ) (hm : m < T)
    (y : Fin (T - 1) → Fin (n - 1)) (s : Fin T) : singleHit m hm y s = 0 ↔ (s : ℕ) = m := by
  dsimp [singleHit]; split_ifs with hEq hlt <;> simp [Fin.ext_iff, hEq]

private lemma rpow_four_ninths_step {s : ℕ} (hs : 17 ≤ s) :
    (((s + 1 : ℕ) : ℝ) / (s : ℝ)) ^ (4 / 9 : ℝ) ≤ 1 + (31 / 64 : ℝ) / ((s + 1 : ℕ) : ℝ) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  let y : ℝ := (4 / 9 : ℝ) / (s : ℝ); have hs_ge : (17 : ℝ) ≤ s := by exact_mod_cast hs
  have h1my : 0 < 1 - y := by dsimp [y]; rw [sub_pos, div_lt_one hs_pos]; linarith
  have hexp1 : (((s + 1 : ℕ) : ℝ) / (s : ℝ)) ^ (4 / 9 : ℝ) ≤ Real.exp y := by
    rw [Nat.cast_add, Nat.cast_one, show ((s : ℝ) + 1) / (s : ℝ) = 1 + 1 / (s : ℝ) by field_simp]
    calc (1 + 1 / (s : ℝ)) ^ (4 / 9 : ℝ) ≤ (Real.exp (1 / (s : ℝ))) ^ (4 / 9 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (1 / (s : ℝ))])
            (by norm_num)
      _ = Real.exp y := by rw [← Real.exp_mul]; dsimp [y]; ring_nf
  have hexp2 : Real.exp y ≤ 1 / (1 - y) := by
    have hinv := inv_anti₀ h1my (by linarith [Real.add_one_le_exp (-y)] : 1 - y ≤ Real.exp (-y))
    rw [← Real.exp_neg, neg_neg] at hinv; rw [one_div]; exact hinv
  have hrat : 1 / (1 - y) ≤ 1 + (31 / 64 : ℝ) / ((s + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ h1my]; dsimp [y]; rw [Nat.cast_add, Nat.cast_one]
    have hle0 : 1 - (1 + (31 / 64 : ℝ) / ((s : ℝ) + 1)) * (1 - (4 / 9 : ℝ) / (s : ℝ)) ≤ 0 := by
      rw [show 1 - (1 + (31 / 64 : ℝ) / ((s : ℝ) + 1)) * (1 - (4 / 9 : ℝ) / (s : ℝ)) =
        (576 * (s : ℝ) * ((s : ℝ) + 1) - (64 * ((s : ℝ) + 1) + 31) * (9 * (s : ℝ) - 4)) /
          (576 * (s : ℝ) * ((s : ℝ) + 1)) by field_simp; ring]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    linarith
  exact (hexp1.trans hexp2).trans hrat

/-- There exists a `[0, 1]`-valued, `1`-Lipschitz, `(1 / 2)`-smooth, non-convex loss
`F : ℝ → Fin 2 → ℝ` such that for `k = 2`, `c = 1`, `β = 1 / 2`, unit weights `ρ ≡ 1`, and
stepsizes `α t = 1 / t`, for every `C ≥ 0` there exist `T ≥ 2` and `n > 0` violating
`(C * T ^ e_decay / n)`-uniform stability at `e_decay = 5 / 17`. -/
theorem not_fwa_uniformStability_nonconvex_decay_paper :
    ∃ (F : ℝ → Fin 2 → ℝ) (gradF : ℝ → Fin 2 → ℝ),
      (∀ w z, F w z ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ z u v, |F u z - F v z| ≤ 1 * ‖u - v‖) ∧
      (∀ z, TauCeti.HasLipschitzGrad (1 / 2 : ℝ) (fun w ↦ F w z) (fun w ↦ gradF w z)) ∧
      (∃ z, ¬ ConvexOn ℝ Set.univ (fun w ↦ F w z)) ∧
      (∀ C : ℝ, 0 ≤ C → ∃ (T n : ℕ) (hn : NeZero n), 2 ≤ T ∧
        let b : ℝ := 1 * (1 / 2 : ℝ); let e_decay : ℝ :=
          ((2 : ℝ) * b + b ^ 2) / (2 * (2 : ℝ) * b + b ^ 2 + (2 : ℝ) ^ 2 * (1 - b))
        ¬ IsUniformlyStable (fun S ω ↦ fwaIterate
          (sgdIterate gradF S (fun t ↦ 1 / (t : ℝ)) 0 (@extendIdx n T hn ω)) (fun _ ↦ (1 : ℝ)) T 2)
          (unifIdxMeasure n T) F (C * (T : ℝ) ^ e_decay / (n : ℝ))) := by
  let F : ℝ → Fin 2 → ℝ := fun w z ↦ if z = 0 then 1 / 2 + (1 / 2) * Real.cos w
    else 1 / 2 + (1 / 4) * Real.cos w - (1 / 4) * Real.sin w
  let gradF : ℝ → Fin 2 → ℝ := fun w z ↦ if z = 0 then -(1 / 2) * Real.sin w
    else -(1 / 4) * Real.sin w - (1 / 4) * Real.cos w
  let α : ℕ → ℝ := fun t ↦ 1 / (t : ℝ)
  have hcos (u v : ℝ) : |Real.cos u - Real.cos v| ≤ |u - v| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul u v
  have hsin (u v : ℝ) : |Real.sin u - Real.sin v| ≤ |u - v| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul u v
  refine ⟨F, gradF, ?_, ?_, ?_, ⟨0, fun hconv ↦ ?_⟩, fun C hC ↦ ?_⟩
  · intro w z; rcases Fin.exists_fin_two.mp ⟨z, rfl⟩ with rfl | rfl <;>
      (dsimp [F]; constructor <;> linarith [Real.neg_one_le_cos w, Real.cos_le_one w,
        Real.neg_one_le_sin w, Real.sin_le_one w])
  · intro z u v; rw [Real.norm_eq_abs, one_mul]
    have hc := abs_le.mp (hcos u v); have hs := abs_le.mp (hsin u v)
    rcases Fin.exists_fin_two.mp ⟨z, rfl⟩ with rfl | rfl <;>
      (dsimp [F]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  · intro z; refine hasLipschitzGrad_real_of_hasDerivAt (by norm_num) (fun w ↦ ?_) fun u v ↦ ?_
    · rcases Fin.exists_fin_two.mp ⟨z, rfl⟩ with rfl | rfl <;> dsimp only [F, gradF]
      · simp only [↓reduceIte]
        convert ((Real.hasDerivAt_cos w).const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ) using 1; ring
      · simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
        convert (((Real.hasDerivAt_cos w).const_mul (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)).sub
          ((Real.hasDerivAt_sin w).const_mul (1 / 4 : ℝ)) using 1; ring
    · have hc := abs_le.mp (hcos u v); have hs := abs_le.mp (hsin u v)
      rcases Fin.exists_fin_two.mp ⟨z, rfl⟩ with rfl | rfl <;>
        (dsimp [gradF]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hmid := hconv.2 (Set.mem_univ (-(Real.pi / 2))) (Set.mem_univ (Real.pi / 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (-(Real.pi / 2)) + (1 / 2 : ℝ) • (Real.pi / 2) = 0 by ring] at hmid
    simp [F, Real.cos_neg, Real.cos_pi_div_two, Real.cos_zero] at hmid; norm_num at hmid
  · have h_in_Icc : ∀ {T n : ℕ} [NeZero n] (S' : Fin n → Fin 2) (ω : Fin T → Fin n) (t : ℕ),
        0 ≤ sgdIterate gradF S' α 0 (extendIdx ω) t ∧
          sgdIterate gradF S' α 0 (extendIdx ω) t ≤ Real.pi := fun S' ω t ↦ by induction t with
      | zero => simp [sgdIterate_zero, Real.pi_nonneg]
      | succ t ih =>
        rw [sgdIterate_succ]; set w := sgdIterate gradF S' α 0 (extendIdx ω) t
        set z := S' (extendIdx ω t); have hα0 : 0 ≤ α (t + 1) := by dsimp [α]; positivity
        have hα1 : α (t + 1) ≤ 1 := by
          dsimp [α]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ t + 1)
        have hsin0 : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi ih.1 ih.2
        have hsin_pi : Real.sin w ≤ Real.pi - w := by
          rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith)
        have hs1 := mul_nonneg hα0 hsin0; have hs2 := mul_le_of_le_one_left hsin0 hα1
        have hpi1 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
        rcases Fin.exists_fin_two.mp ⟨z, rfl⟩ with hz | hz
        · change z = 0 at hz; dsimp only [gradF]; rw [hz]
          simp only [↓reduceIte, smul_eq_mul]; constructor <;> linarith [Real.pi_pos]
        · change z = 1 at hz; dsimp only [gradF]; rw [hz]
          simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, smul_eq_mul]
          by_cases hw_half : w ≤ Real.pi / 2
          · have hcos0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hw_half⟩
            have hc1 := mul_nonneg hα0 hcos0
            have hc2 := mul_le_of_le_one_right hα0 (Real.cos_le_one w)
            constructor <;> linarith [Real.pi_pos]
          · have hcos0 : Real.cos w ≤ 0 :=
              Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
            have hc1 : -1 ≤ α (t + 1) * Real.cos w := by nlinarith [Real.neg_one_le_cos w]
            have hc2 := mul_nonpos_of_nonneg_of_nonpos hα0 hcos0
            constructor <;> linarith [Real.pi_pos]
    have h_gap_nonneg : ∀ w, 0 ≤ w → w ≤ Real.pi → 0 ≤ F 0 1 - F w 1 := fun w hw0 hwpi ↦ by
      simp [F]; linarith [Real.cos_le_one w, Real.sin_nonneg_of_nonneg_of_le_pi hw0 hwpi]
    have h_gap_lower : ∀ w, 1 / 4 ≤ w → w ≤ Real.pi → 1 / 64 ≤ F 0 1 - F w 1 := fun w hw4 hwpi ↦ by
      by_cases hw_half : w ≤ Real.pi / 2
      · by_cases hw1 : w ≤ 1
        · simp [F]; nlinarith [Real.sin_gt_sub_cube (by linarith : 0 < w), Real.cos_le_one w,
            sq_nonneg w]
        · have hsin : (5 / 6 : ℝ) ≤ Real.sin w :=
            (by linarith [Real.sin_gt_sub_cube zero_lt_one] : (5 / 6 : ℝ) ≤ Real.sin 1).trans
              (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hw_half
                (by linarith)); simp [F]; linarith [Real.cos_le_one w]
      · have hcos : Real.cos w ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hwpi; simp [F]; linarith
    let c₀ : ℝ := (1 / 20) * (1 / 10 : ℝ) ^ (4 / 9 : ℝ); have hc₀_pos : 0 < c₀ := by positivity
    let T₁ := Nat.ceil ((1 / (4 * c₀)) ^ (90 : ℝ)) + 2
    let T₂ := Nat.ceil ((128 * C + 1) ^ (170 : ℝ)) + 2
    let T : ℕ := max (2 ^ 20) (max T₁ T₂); let n : ℕ := 2 * T
    have hT_220 : 2 ^ 20 ≤ T := le_max_left _ _; have hn_pos_nat : 0 < n := by dsimp [n]; omega
    have hT_T₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have hT_T₂ : T₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    have : NeZero n := ⟨hn_pos_nat.ne'⟩; refine ⟨T, n, inferInstance, by omega, ?_⟩
    dsimp only; rw [isUniformlyStable_iff]; push Not
    let S : Fin n → Fin 2 := fun _ ↦ 0; let S' : Fin n → Fin 2 := Function.update S 0 1
    refine ⟨S, S', differInAtMostOne_iff.mpr
      (Or.inl ⟨0, fun j hj ↦ (Function.update_of_ne hj 1 S).symm⟩), 1, ?_⟩
    let μ := unifIdxMeasure n T
    let wbar (ω : Fin T → Fin n) :=
      fwaIterate (sgdIterate gradF S α 0 (extendIdx ω)) (fun _ ↦ (1 : ℝ)) T 2
    let wbar' (ω : Fin T → Fin n) :=
      fwaIterate (sgdIterate gradF S' α 0 (extendIdx ω)) (fun _ ↦ (1 : ℝ)) T 2
    have hwbar'_avg (ω : Fin T → Fin n) : wbar' ω = (2 : ℝ)⁻¹ *
        (sgdIterate gradF S' α 0 (extendIdx ω) (T - 1) +
          sgdIterate gradF S' α 0 (extendIdx ω) T) := by
      simp only [wbar', fwaIterate_def, show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), one_mul, smul_eq_mul, Nat.cast_ofNat]
      rw [show T - 2 + 1 = T - 1 by omega, show T - 2 + 2 = T by omega]
    have hwbar_zero (ω : Fin T → Fin n) : wbar ω = 0 := by
      have hw0 (t : ℕ) : sgdIterate gradF S α 0 (extendIdx ω) t = 0 := by induction t with
        | zero => simp [sgdIterate_zero]
        | succ t ih => rw [sgdIterate_succ, ih]; simp [S, gradF]
      simp [wbar, fwaIterate_def, hw0]
    have hwbar'_Icc (ω : Fin T → Fin n) : 0 ≤ wbar' ω ∧ wbar' ω ≤ Real.pi := by
      rw [hwbar'_avg ω]; constructor <;> linarith [(h_in_Icc S' ω (T - 1)).1,
        (h_in_Icc S' ω (T - 1)).2, (h_in_Icc S' ω T).1, (h_in_Icc S' ω T).2]
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    let M₁ := Nat.ceil ((T : ℝ) ^ (3 / 10 : ℝ)); let M₂ := 2 * M₁
    have hM₁_ge64 : 64 ≤ M₁ := by
      have h64 : (64 : ℝ) ≤ (T : ℝ) ^ (3 / 10 : ℝ) := by
        rw [show (64 : ℝ) = ((2 ^ 20 : ℝ)) ^ (3 / 10 : ℝ) by
          rw [show (2 ^ 20 : ℝ) = (2 : ℝ) ^ (20 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
          norm_num]; exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hT_220) (by norm_num)
      exact_mod_cast h64.trans (Nat.le_ceil _)
    have hM₁_le : (M₁ : ℝ) ≤ 2 * (T : ℝ) ^ (3 / 10 : ℝ) := by
      linarith [Real.one_le_rpow hT1 (by norm_num : (0 : ℝ) ≤ 3 / 10),
        Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (T : ℝ) ^ (3 / 10 : ℝ))]
    have hM₂_lt : M₂ + 2 ≤ T := by
      have hrpow_le := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (3 / 10 : ℝ) ≤ 1 / 2)
      have h16 : (16 : ℝ) ≤ (T : ℝ) ^ (1 / 2 : ℝ) :=
        (by norm_num : (16 : ℝ) = ((256 : ℝ)) ^ (1 / 2 : ℝ)).trans_le
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (by omega : 256 ≤ T)) (by norm_num))
      have hsq' : ((T : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
      exact_mod_cast (by dsimp [M₂]; push_cast; nlinarith : ((M₂ + 2 : ℕ) : ℝ) ≤ T)
    have h_traj_good : ∀ (m : ℕ) (hm : m ∈ Finset.Icc M₁ M₂) (y : Fin (T - 1) → Fin (n - 1)),
        let hmT : m < T := by have := (Finset.mem_Icc.mp hm).2; omega
        1 / 64 ≤ F (wbar (singleHit m hmT y)) 1 - F (wbar' (singleHit m hmT y)) 1 := by
      intro m hm y hmT; have hm1 := (Finset.mem_Icc.mp hm).1; have hm2 := (Finset.mem_Icc.mp hm).2
      let ω := singleHit (n := n) (T := T) m hmT y; let w' := sgdIterate gradF S' α 0 (extendIdx ω)
      have hw'_zero : ∀ s ≤ m, w' s = 0 := fun s hs ↦ by induction s with
        | zero => simp [w', sgdIterate_zero]
        | succ s ih =>
          have hne : extendIdx ω s ≠ 0 := by
            simp only [ω, extendIdx_apply_lt _ (by omega : s < T), ne_eq, singleHit_eq_zero_iff]
            omega
          dsimp only [w']; rw [sgdIterate_succ, show sgdIterate gradF S' α 0 (extendIdx ω) s = 0
            from ih (by omega)]; dsimp [S']; rw [Function.update_of_ne hne]; simp [S, gradF]
      have hw'_hit : w' (m + 1) = 1 / (4 * ((m + 1 : ℕ) : ℝ)) := by
        have h0 : extendIdx ω m = 0 := by simp [ω, singleHit_eq_zero_iff]
        dsimp only [w']; rw [sgdIterate_succ, show sgdIterate gradF S' α 0 (extendIdx ω) m = 0
          from hw'_zero m (le_refl _), h0]; simp [S', α, gradF]
      have hw'_step : ∀ s, m + 1 ≤ s → s < T →
          w' (s + 1) = w' s + (1 / (2 * ((s + 1 : ℕ) : ℝ))) * Real.sin (w' s) := fun s hs1 hs2 ↦ by
        have hne : extendIdx ω s ≠ 0 := by
          simp only [ω, extendIdx_apply_lt _ hs2, ne_eq, singleHit_eq_zero_iff]; omega
        dsimp only [w']; rw [sgdIterate_succ]; dsimp [S']
        rw [Function.update_of_ne hne]; simp [S, α, gradF]; ring
      have hw'_mono : ∀ s₁ s₂, m + 1 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T → w' s₁ ≤ w' s₂ := by
        intro s₁ s₂ hs₁ h12 hs₂; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12; induction d with
        | zero => simp
        | succ d ih =>
          have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (h_in_Icc S' ω (s₁ + d)).1
            (h_in_Icc S' ω (s₁ + d)).2
          rw [← Nat.add_assoc, hw'_step (s₁ + d) (by omega) (by omega)]; linarith [ih (by omega)
            (by omega), show 0 ≤ (1 / (2 * ((s₁ + d + 1 : ℕ) : ℝ))) * Real.sin (w' (s₁ + d))
              by positivity]
      have hw'_ge_quarter : 1 / 4 ≤ w' (T - 1) := by
        by_contra hlt; push Not at hlt
        have hrpow_step : ∀ d : ℕ, m + 1 + d ≤ T - 1 → w' (m + 1) *
            (((m + 1 + d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (4 / 9 : ℝ) ≤ w' (m + 1 + d) := fun d ↦ by
          induction d with
          | zero => intro _; rw [Nat.add_zero, div_self (by positivity), Real.one_rpow, mul_one]
          | succ d ih =>
            intro hd; set s := m + 1 + d
            have hle : w' s ≤ w' (T - 1) := hw'_mono _ _ (by omega) (by omega) (by omega)
            have hpos : 0 < w' s := lt_of_lt_of_le (by rw [hw'_hit]; positivity)
              (hw'_mono _ _ (le_refl _) (by omega) (by omega))
            have hsin_ge : (31 / 32 : ℝ) * w' s ≤ Real.sin (w' s) := by
              nlinarith [Real.sin_gt_sub_cube hpos, sq_nonneg (w' s)]
            have hfac : (1 + (31 / 64 : ℝ) / ((s + 1 : ℕ) : ℝ)) * w' s ≤ w' (s + 1) := by
              rw [hw'_step s (by omega) (by omega)]; linarith [mul_le_mul_of_nonneg_left hsin_ge
                  (by positivity : 0 ≤ 1 / (2 * ((s + 1 : ℕ) : ℝ))),
                show (1 + (31 / 64 : ℝ) / ((s + 1 : ℕ) : ℝ)) * w' s =
                  w' s + (1 / (2 * ((s + 1 : ℕ) : ℝ))) * ((31 / 32 : ℝ) * w' s) by ring]
            have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
            have hsplit_r : (((s + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (4 / 9 : ℝ) =
                ((s : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (4 / 9 : ℝ) *
                  (((s + 1 : ℕ) : ℝ) / (s : ℝ)) ^ (4 / 9 : ℝ) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
            rw [show m + 1 + (d + 1) = s + 1 by omega, hsplit_r, ← mul_assoc]
            exact (mul_le_mul (ih (by omega)) (rpow_four_ninths_step (by omega))
              (by positivity) hpos.le).trans (by linarith)
        have hm1_bd : ((m + 1 : ℕ) : ℝ) ≤ 5 * (T : ℝ) ^ (3 / 10 : ℝ) := by
          have : ((m + 1 : ℕ) : ℝ) ≤ 2 * (M₁ : ℝ) + 1 := by
            exact_mod_cast (by omega : m + 1 ≤ 2 * M₁ + 1)
          linarith [Real.one_le_rpow hT1 (by norm_num : (0 : ℝ) ≤ 3 / 10)]
        have hTm1_bd : (1 / 2 : ℝ) * T ≤ ((T - 1 : ℕ) : ℝ) := by
          have hcast : (T : ℝ) ≤ ((2 * (T - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at hcast; linarith
        have hratio_ge : (1 / 10 : ℝ) * (T : ℝ) ^ (7 / 10 : ℝ) ≤
            ((T - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; refine (by gcongr : _ ≤ (1 / 10 : ℝ) *
            (T : ℝ) ^ (7 / 10 : ℝ) * (5 * (T : ℝ) ^ (3 / 10 : ℝ))).trans ?_
          rwa [show (1 / 10 : ℝ) * (T : ℝ) ^ (7 / 10 : ℝ) * (5 * (T : ℝ) ^ (3 / 10 : ℝ)) =
            (1 / 2 : ℝ) * ((T : ℝ) ^ (7 / 10 : ℝ) * (T : ℝ) ^ (3 / 10 : ℝ)) by ring,
            ← Real.rpow_add hT_pos, show (7 / 10 : ℝ) + 3 / 10 = 1 by norm_num, Real.rpow_one]
        have h_pow_ge : (1 / 10 : ℝ) ^ (4 / 9 : ℝ) * (T : ℝ) ^ ((4 / 9 : ℝ) * (7 / 10 : ℝ)) ≤
            (((T - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (4 / 9 : ℝ) := by
          rw [mul_comm (4 / 9 : ℝ), Real.rpow_mul hT_pos.le,
            ← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hratio_ge (by norm_num)
        have hstep_T := hrpow_step (T - 1 - (m + 1)) (by omega)
        rw [show m + 1 + (T - 1 - (m + 1)) = T - 1 by omega] at hstep_T
        have hw'_low : c₀ * (T : ℝ) ^ (1 / 90 : ℝ) ≤ w' (T - 1) := by
          calc c₀ * (T : ℝ) ^ (1 / 90 : ℝ) = (1 / (4 * (5 * (T : ℝ) ^ (3 / 10 : ℝ)))) *
                ((1 / 10 : ℝ) ^ (4 / 9 : ℝ) * (T : ℝ) ^ ((4 / 9 : ℝ) * (7 / 10 : ℝ))) := by
                dsimp [c₀]; rw [show (T : ℝ) ^ (1 / 90 : ℝ) =
                  (T : ℝ) ^ ((4 / 9 : ℝ) * (7 / 10 : ℝ)) * (T : ℝ) ^ (-(3 / 10 : ℝ)) by
                  rw [← Real.rpow_add hT_pos]; congr 1; norm_num, Real.rpow_neg hT_pos.le]
                field_simp; ring
            _ ≤ (1 / (4 * ((m + 1 : ℕ) : ℝ))) *
                  (((T - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (4 / 9 : ℝ) := by gcongr
            _ ≤ w' (T - 1) := by rwa [← hw'_hit]
        have hT_ge1 : (1 / (4 * c₀)) ^ (90 : ℝ) ≤ T := by
          have : ((T₁ : ℕ) : ℝ) ≤ T := Nat.cast_le.mpr hT_T₁
          dsimp [T₁] at this; push_cast at this; linarith [Nat.le_ceil ((1 / (4 * c₀)) ^ (90 : ℝ))]
        have hT_pow1 : 1 / (4 * c₀) ≤ (T : ℝ) ^ (1 / 90 : ℝ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hT_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 90)
          rwa [← Real.rpow_mul (by positivity),
            show (90 : ℝ) * (1 / 90 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        linarith [mul_le_mul_of_nonneg_left hT_pow1 hc₀_pos.le,
          show c₀ * (1 / (4 * c₀)) = 1 / 4 by field_simp]
      have hwbar'_ge : 1 / 4 ≤ wbar' ω := by
        rw [hwbar'_avg ω]; linarith [hw'_mono (T - 1) T (by omega) (by omega) (le_refl _)]
      rw [hwbar_zero ω]; exact h_gap_lower (wbar' ω) hwbar'_ge (hwbar'_Icc ω).2
    let fiber (m : ℕ) (hm : m < T) : Finset (Fin T → Fin n) :=
      (Finset.univ : Finset (Fin (T - 1) → Fin (n - 1))).image (singleHit m hm)
    let idxSet := (Finset.Icc M₁ M₂).attach; let S_good : Finset (Fin T → Fin n) :=
      idxSet.biUnion fun ⟨m, hm⟩ ↦ fiber m (by have := (Finset.mem_Icc.mp hm).2; omega)
    have hdisj : (idxSet : Set {m // m ∈ Finset.Icc M₁ M₂}).PairwiseDisjoint
        fun ⟨m, hm⟩ ↦ fiber m (by have := (Finset.mem_Icc.mp hm).2; omega) := by
      rintro ⟨m₁, hm₁⟩ _ ⟨m₂, hm₂⟩ _ hne
      have hm₁T : m₁ < T := by have := (Finset.mem_Icc.mp hm₁).2; omega
      have hm₂T : m₂ < T := by have := (Finset.mem_Icc.mp hm₂).2; omega
      change Disjoint _ _; rw [Finset.disjoint_left]; intro ω h1 h2
      rcases Finset.mem_image.mp h1, Finset.mem_image.mp h2 with ⟨⟨y₁, _, rfl⟩, ⟨y₂, _, hEq⟩⟩
      have h0 : singleHit (n := n) (T := T) m₂ hm₂T y₂ ⟨m₁, hm₁T⟩ = 0 := by
        rw [congr_fun hEq ⟨m₁, hm₁T⟩, singleHit_eq_zero_iff]
      have hm_eq := (singleHit_eq_zero_iff m₂ hm₂T y₂ ⟨m₁, hm₁T⟩).mp h0
      dsimp at hm_eq; exact hne (Subtype.ext hm_eq)
    have hinj : ∀ (m : ℕ) (hm : m < T), Set.InjOn (singleHit (n := n) (T := T) m hm)
        (Finset.univ : Finset (Fin (T - 1) → Fin (n - 1))) := by
      intro m hm y₁ _ y₂ _ hEq; ext k; by_cases hkm : (k : ℕ) < m <;>
        [have h0 := congr_fun hEq ⟨(k : ℕ), by omega⟩;
          have h0 := congr_fun hEq ⟨(k : ℕ) + 1, by omega⟩] <;>
        (dsimp [singleHit] at h0; split_ifs at h0 <;> try omega) <;> simpa [Fin.ext_iff] using h0
    have hcard_good : S_good.card = (M₁ + 1) * (n - 1) ^ (T - 1) := by
      rw [Finset.card_biUnion (fun a ha b hb hab ↦ hdisj ha hb hab),
        Finset.sum_congr rfl (g := fun _ ↦ (n - 1) ^ (T - 1)) fun ⟨m, hm⟩ _ ↦ by
          dsimp [fiber]; rw [Finset.card_image_of_injOn (hinj m _), Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin],
        Finset.sum_const, Finset.card_attach, Nat.card_Icc, smul_eq_mul]; congr 1; dsimp [M₂]; omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
    have hbern : (1 / 2 : ℝ) ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (T - 1) := by
      have hinv_le1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn_pos_nat)
      have hpow_le : (1 - 1 / (n : ℝ)) ^ T ≤ (1 - 1 / (n : ℝ)) ^ (T - 1) :=
        pow_le_pow_of_le_one (sub_nonneg.mpr hinv_le1) (sub_le_self _ (by positivity)) (by omega)
      rw [show ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp]
      linarith [one_sub_mul_le_one_sub_pow (by positivity) hinv_le1 T,
        show (T : ℝ) * (1 / (n : ℝ)) = 1 / 2 by dsimp [n]; push_cast; field_simp]
    have hint_ge : (1 / 128 : ℝ) * (T : ℝ) ^ (3 / 10 : ℝ) / (n : ℝ) ≤
        ∫ ω : Fin T → Fin n, (F (wbar ω) 1 - F (wbar' ω) 1) ∂μ := by
      rw [integral_unifIdxMeasure]; have hsum_ge : (S_good.card : ℝ) * (1 / 64 : ℝ) ≤
          ∑ ω : Fin T → Fin n, (F (wbar ω) 1 - F (wbar' ω) 1) :=
        (by rw [Finset.sum_const, nsmul_eq_mul] : _ = ∑ _ω ∈ S_good, (1 / 64 : ℝ)).trans_le
          ((Finset.sum_le_sum fun ω hω ↦ by rcases Finset.mem_biUnion.mp hω with ⟨⟨m, hm⟩, _, hω'⟩
                                            rcases Finset.mem_image.mp hω' with ⟨y, _, rfl⟩
                                            exact h_traj_good m hm y).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ ↦ by
              rw [hwbar_zero ω]; exact h_gap_nonneg (wbar' ω) (hwbar'_Icc ω).1 (hwbar'_Icc ω).2))
      have hn_pow : (n : ℝ) ^ T = (n : ℝ) * (n : ℝ) ^ (T - 1) := by
        rw [← pow_succ', show T - 1 + 1 = T by omega]
      have hM1_ge : (T : ℝ) ^ (3 / 10 : ℝ) ≤ ((M₁ + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil ((T : ℝ) ^ (3 / 10 : ℝ))]
      calc (1 / 128 : ℝ) * (T : ℝ) ^ (3 / 10 : ℝ) / (n : ℝ)
          = (T : ℝ) ^ (3 / 10 : ℝ) * (1 / 2 : ℝ) * (1 / 64 : ℝ) / (n : ℝ) := by ring
        _ ≤ ((M₁ + 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (T - 1) *
              (1 / 64 : ℝ) / (n : ℝ) := by gcongr
        _ = ((n : ℝ) ^ T)⁻¹ * ((S_good.card : ℝ) * (1 / 64 : ℝ)) := by
            rw [hcard_good, hn_pow, div_pow]; push_cast; field_simp
        _ ≤ ((n : ℝ) ^ T)⁻¹ * ∑ ω : Fin T → Fin n, (F (wbar ω) 1 - F (wbar' ω) 1) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    rw [show ((2 : ℝ) * (1 * (1 / 2 : ℝ)) + (1 * (1 / 2 : ℝ)) ^ 2) /
      (2 * (2 : ℝ) * (1 * (1 / 2 : ℝ)) + (1 * (1 / 2 : ℝ)) ^ 2 +
        (2 : ℝ) ^ 2 * (1 - 1 * (1 / 2 : ℝ))) = 5 / 17 by norm_num]
    have hT_ge2 : (128 * C + 1) ^ (170 : ℝ) ≤ T := by
      have : ((T₂ : ℕ) : ℝ) ≤ T := Nat.cast_le.mpr hT_T₂
      dsimp [T₂] at this; push_cast at this; linarith [Nat.le_ceil ((128 * C + 1) ^ (170 : ℝ))]
    have hT_gap : 128 * C + 1 ≤ (T : ℝ) ^ (1 / 170 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hT_ge2 (by norm_num : (0 : ℝ) ≤ 1 / 170)
      rwa [← Real.rpow_mul (by positivity), show (170 : ℝ) * (1 / 170) = 1 by norm_num,
        Real.rpow_one] at h1
    have hnum : 128 * C * (T : ℝ) ^ (5 / 17 : ℝ) < (T : ℝ) ^ (3 / 10 : ℝ) :=
      (mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hT_pos _)).trans_eq
        (by rw [← Real.rpow_add hT_pos]; norm_num)
    exact ((div_lt_div_iff_of_pos_right hn_pos).mpr (by linarith)).trans_le hint_ge

/-! ### 3. Intended-Domain Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- On `EuclideanSpace ℝ (Fin 2)` with binary examples `Fin 2`, there exists a `[0, 1]`-valued,
`1`-Lipschitz, `(1 / 2)`-smooth, non-convex loss `F` with gradient map `gradF` satisfying both the
constant-stepsize and decaying-stepsize uniform stability guarantees for FWA. -/
theorem exists_nontrivial_nonconvex_fwa_stability : ∃ (F : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (gradF : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2)),
    (∀ w z, F w z ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ z u v, |F u z - F v z| ≤ 1 * ‖u - v‖) ∧
    (∀ z, TauCeti.HasLipschitzGrad (1 / 2 : ℝ) (fun w ↦ F w z) (fun w ↦ gradF w z)) ∧
    (∃ z, ¬ ConvexOn ℝ Set.univ (fun w ↦ F w z)) ∧
    IsUniformlyStable (fun S ω ↦ fwaIterate (sgdIterate gradF S (fun _ ↦ (1 / 4 : ℝ)) 0
      (extendIdx ω)) (fun _ ↦ (1 : ℝ)) 4 2) (unifIdxMeasure 4 4) F
      (2 * 1 * (1 : ℝ) ^ 2 * Real.exp (1 * (1 / 2 : ℝ)) / (4 : ℝ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      IsUniformlyStable (fun S ω ↦ fwaIterate
        (sgdIterate gradF S (fun t ↦ 1 / ((t + 1 : ℕ) : ℝ)) 0 (extendIdx ω)) (fun _ ↦ (1 : ℝ)) 4 2)
        (unifIdxMeasure 4 4) F
        (C * (4 : ℝ) ^ ((1 : ℝ) * (1 / 2 : ℝ) / (1 + 1 * (1 / 2 : ℝ))) / (4 : ℝ)) ∧
      ∀ {T k n : ℕ} [NeZero n], 1 ≤ k → k ≤ T → ∀ {ρ : ℕ → ℝ}, (∀ j ∈ Finset.Icc 1 k, ρ j = 1) →
        ∀ (w₀ : EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ),
          (∀ t ∈ Finset.Icc 1 T, 0 ≤ α t ∧ α t ≤ 1 / (t : ℝ)) →
            IsUniformlyStable (fun S ω ↦ fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
              (unifIdxMeasure n T) F
              (C * (T : ℝ) ^ ((1 : ℝ) * (1 / 2 : ℝ) / (1 + 1 * (1 / 2 : ℝ))) / (n : ℝ))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let F (w : EuclideanSpace ℝ (Fin 2)) (z : Fin 2) : ℝ := (1 / 2) * (1 + Real.cos (w 0 - (z : ℝ)))
  let gradF (w : EuclideanSpace ℝ (Fin 2)) (z : Fin 2) := (-(1 / 2) * Real.sin (w 0 - (z : ℝ))) • e₀
  have hcoord (u v : EuclideanSpace ℝ (Fin 2)) : |u 0 - v 0| ≤ ‖u - v‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) (0 : Fin 2)
  have hrange : ∀ w z, F w z ∈ Set.Icc (0 : ℝ) 1 := fun w z ↦ by
    dsimp [F]; constructor <;>
      linarith [Real.neg_one_le_cos (w 0 - (z : ℝ)), Real.cos_le_one (w 0 - (z : ℝ))]
  have hlip : ∀ z u v, |F u z - F v z| ≤ 1 * ‖u - v‖ := fun z u v ↦ by
    have hc := abs_le.mp (by simpa [Real.dist_eq, sub_sub_sub_cancel_right] using
      Real.lipschitzWith_cos.dist_le_mul (u 0 - (z : ℝ)) (v 0 - (z : ℝ)) :
      |Real.cos (u 0 - (z : ℝ)) - Real.cos (v 0 - (z : ℝ))| ≤ |u 0 - v 0|)
    dsimp [F]; exact abs_le.mpr ⟨by linarith [hcoord u v], by linarith [hcoord u v]⟩
  have hsmooth : ∀ z, TauCeti.HasLipschitzGrad (1 / 2 : ℝ) (fun w ↦ F w z) (fun w ↦ gradF w z) := by
    intro z; refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun w ↦ ?_, fun u v ↦ ?_⟩
    · have hproj := ((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := w)).sub_const (z : ℝ)
      exact ((((Real.hasDerivAt_cos (w 0 - (z : ℝ))).comp_hasFDerivAt w hproj).const_add
        (1 : ℝ)).const_mul (1 / 2 : ℝ)).congr_fderiv (by
          ext x; dsimp [gradF]; simp [e₀, PiLp.inner_apply, PiLp.single_apply]; ring)
    · have hs := abs_le.mp (by simpa [Real.dist_eq, sub_sub_sub_cancel_right] using
        Real.lipschitzWith_sin.dist_le_mul (u 0 - (z : ℝ)) (v 0 - (z : ℝ)) :
        |Real.sin (u 0 - (z : ℝ)) - Real.sin (v 0 - (z : ℝ))| ≤ |u 0 - v 0|)
      rw [show gradF u z - gradF v z =
          (-(1 / 2) * (Real.sin (u 0 - (z : ℝ)) - Real.sin (v 0 - (z : ℝ)))) • e₀ by
          dsimp [gradF]; rw [← sub_smul]; congr 1; ring,
        norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hcoord u v], by linarith [hcoord u v]⟩
  obtain ⟨C, hC, hdec⟩ := fwa_uniformStability_nonconvex_decay 1 zero_le_one (by norm_num)
    zero_lt_one F gradF hrange hlip hsmooth
  refine ⟨F, gradF, hrange, hlip, hsmooth, ⟨0, fun hconv ↦ ?_⟩,
    fwa_uniformStability_nonconvex_const (n := 4) (by omega) (by omega) (fun _ _ ↦ rfl) 1
      zero_le_one (by norm_num) zero_le_one F gradF 0 hlip hsmooth (fun _ ↦ (1 / 4 : ℝ))
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩),
    C, hC, hdec (T := 4) (k := 2) (n := 4) (by omega) (by omega) (fun _ _ ↦ rfl) 0
      (fun t ↦ 1 / ((t + 1 : ℕ) : ℝ)) (fun t ht ↦ by
        have ht1 : (0 : ℝ) < t := Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1
        exact ⟨by positivity, by gcongr; exact_mod_cast Nat.le_succ t⟩),
    hdec⟩
  have hmid := hconv.2 (Set.mem_univ (-(Real.pi / 2) • e₀)) (Set.mem_univ ((Real.pi / 2) • e₀))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (-(Real.pi / 2) • e₀) + (1 / 2 : ℝ) • ((Real.pi / 2) • e₀) = 0 by
    rw [← smul_add, ← add_smul]; simp] at hmid
  simp [F, e₀, Real.cos_neg, Real.cos_pi_div_two] at hmid; norm_num at hmid

end Papers.arxiv_2411_13169

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.MultiplierTailBounds
public import Papers.arxiv_2402_05475.BumpDiscretizationBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Preabsolute Linear Widths for Super-Small, Small, and Finite Smoothness

Formalization of Theorem 2 Parts 1–3 (`\label{THEOREM 2}`, `main.tex:471-507`, proofs
`main.tex:526-620`) and the canonical logarithmic super-small smoothness example
(`main.tex:272-275`) from Alexander Kushpel, *"Optimal linear approximation and isometric
extensions"* (`arXiv:2402.05475v1`), under standard Lean axioms:

1. **Super-small smoothness (`Theorem 2 Part 1`, `\label{sss}`)**: for all `1 < p, q < ∞`, `β : ℝ`,
   and positive antitone slowly-decaying `φ` (`φ k → 0` and `φ(k^s) ≍ φ(k)`),
   `Λ_{n,m}(Λ_β U_p, L_q) ≍ φ(n)` for all `1 ≤ n` and `m : ℕ` (generalizing `1 < p < q ≤ 2`,
   `β = 0`, `m ≤ n`), together with the logarithmic family `φ(k) = (log (k + 1)) ^ (-ϱ)`.
2. **Small and finite smoothness (`Theorem 2 Parts 2–3`, `\label{ss}`, `\label{fs}`)**: for
   `1 < p < q ≤ 2`, sharp lower and upper power-law estimates for `sobolevClass r p q` (`β = r`),
   `sobolevZeroBetaClass r p q` (`β = 0`), and general `β : ℝ`, plus concrete non-vacuity
   witnesses (`p = 3/2`, `q = 2`, `r = 1/3` and `r = 1`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2402_05475

/-! ### 1. Conjugate-Exponent Identities and Threshold Algebra -/

section ConjugateExponents

private lemma conjExponent_one_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    1 < ENNReal.conjExponent p :=
  (ENNReal.HolderConjugate.lt_top_iff_one_lt p (ENNReal.conjExponent p)).mp
    (lt_top_iff_ne_top.mpr hp_top)

private lemma conjExponent_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) :
    ENNReal.conjExponent p ≠ ∞ :=
  (ENNReal.HolderConjugate.ne_top_iff_ne_one (ENNReal.conjExponent p) p).mpr hp1.ne'

private lemma conjExponent_toReal_inv_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) :
    p.toReal⁻¹ + (ENNReal.conjExponent p).toReal⁻¹ = 1 := by
  let p' := ENNReal.conjExponent p
  have hp_hc : p.HolderConjugate p' := ENNReal.HolderConjugate.conjExponent Fact.out
  rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
    ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp1).ne')
      (ENNReal.inv_ne_top.mpr hp_hc.symm.ne_zero),
    hp_hc.inv_add_inv_eq_one, ENNReal.toReal_one]

private lemma conjExponent_le_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞) (hqp : q ≤ p) :
    ENNReal.conjExponent p ≤ ENNReal.conjExponent q := by
  let p' := ENNReal.conjExponent p
  let q' := ENNReal.conjExponent q
  have hp'_top : p' ≠ ∞ := conjExponent_ne_top hp1
  have hq'_top : q' ≠ ∞ := conjExponent_ne_top hq1
  have hp'_pos : 0 < p'.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans (conjExponent_one_lt hp_top)).ne' hp'_top
  have hq'_pos : 0 < q'.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans (conjExponent_one_lt hq_top)).ne' hq'_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hqp
  have hp_inv_sum := conjExponent_toReal_inv_add hp1
  have hq_inv_sum := conjExponent_toReal_inv_add hq1
  have hinv_le : q'.toReal⁻¹ ≤ p'.toReal⁻¹ := by
    have h1 : p.toReal⁻¹ ≤ q.toReal⁻¹ := inv_anti₀ hq_pos hqp_real
    change q'.toReal⁻¹ ≤ p'.toReal⁻¹
    linarith
  have hle_real : p'.toReal ≤ q'.toReal := (inv_le_inv₀ hq'_pos hp'_pos).mp hinv_le
  exact (ENNReal.toReal_le_toReal hp'_top hq'_top).mp hle_real

private lemma conjExponent_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hp2 : p ≤ 2) :
    2 ≤ ENNReal.conjExponent p := by
  let p' := ENNReal.conjExponent p
  have hp'_top : p' ≠ ∞ := conjExponent_ne_top hp1
  have hp'_pos : 0 < p'.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans (conjExponent_one_lt hp_top)).ne' hp'_top
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hp2_real : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  have hp_inv_sum := conjExponent_toReal_inv_add hp1
  have hp'_inv_le : p'.toReal⁻¹ ≤ (2 : ℝ)⁻¹ := by
    have h1 : (2 : ℝ)⁻¹ ≤ p.toReal⁻¹ := inv_anti₀ hp_pos hp2_real
    change p'.toReal⁻¹ ≤ (2 : ℝ)⁻¹
    linarith
  have h2_le : (2 : ℝ) ≤ p'.toReal := (inv_le_inv₀ hp'_pos zero_lt_two).mp hp'_inv_le
  simpa using (ENNReal.toReal_le_toReal ENNReal.ofNat_ne_top hp'_top).mp h2_le

private lemma sobolev_threshold_gt_diff {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2) :
    1 / p.toReal - 1 / q.toReal <
      (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2) := by
  have hq_top : q ≠ ∞ := (hq2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp_top : p ≠ ∞ := (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  have hp_gt1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hq2_real : q.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hq2
  have hp2_real : p.toReal < 2 := hpq_real.trans_le hq2_real
  have hdiff_pos : 0 < 1 / p.toReal - 1 / q.toReal :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (zero_lt_one.trans hp_gt1) hpq_real)
  have hp_half_pos : 0 < 1 / p.toReal - 1 / 2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (zero_lt_one.trans hp_gt1) hp2_real)
  have hhalf_lt : 1 / p.toReal - 1 / 2 < 1 / 2 := by
    have hinv_lt1 : 1 / p.toReal < 1 := (div_lt_one (zero_lt_one.trans hp_gt1)).mpr hp_gt1
    linarith
  rw [lt_div_iff₀ hp_half_pos]
  nlinarith [hdiff_pos, hhalf_lt]

/-- On the small-smoothness regime `r < (1/2) * (1/p - 1/q) / (1/p - 1/2)` (`1 < p < q ≤ 2`), the
Gluskin–Maiorov lower-bound exponent strictly exceeds `-r` (`main.tex:587-588, 616`). -/
theorem smallSmoothness_exponent_gt_neg {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2) {r : ℝ}
    (hr_high : r < (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2)) :
    -r < p.toReal / (2 * (p.toReal - 1)) * (-r + 1 / p.toReal - 1 / q.toReal) := by
  have hq_top : q ≠ ∞ := (hq2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp_top : p ≠ ∞ := (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  have hp_gt1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt1
  have hq2_real : q.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hq2
  have hp2_real : p.toReal < 2 := (ENNReal.toReal_strict_mono hq_top hpq).trans_le hq2_real
  have hp_half_pos : 0 < 1 / p.toReal - 1 / 2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hp2_real)
  have hmul : r * (1 / p.toReal - 1 / 2) < (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) :=
    (lt_div_iff₀ hp_half_pos).mp hr_high
  have hp_sub_pos : 0 < p.toReal - 1 := sub_pos.mpr hp_gt1
  rw [← sub_pos]
  have hid : p.toReal / (2 * (p.toReal - 1)) * (-r + 1 / p.toReal - 1 / q.toReal) - (-r) =
      p.toReal / (p.toReal - 1) *
        ((1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) - r * (1 / p.toReal - 1 / 2)) := by
    field_simp [hp_pos.ne', hp_sub_pos.ne']
    ring
  rw [hid]
  exact mul_pos (div_pos hp_pos hp_sub_pos) (sub_pos.mpr hmul)

end ConjugateExponents

/-! ### 2. Super-Small Smoothness (`Theorem 2 Part 1`, `\label{sss}`) -/

section SuperSmallSmoothness

private lemma nat_le_pow_of_two_le {n k : ℕ} (hn : 2 ≤ n) : k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : 1 ≤ n ^ m := Nat.one_le_pow m n (by omega)
    calc m + 1 ≤ n ^ m + 1 := Nat.add_le_add_right ih 1
      _ ≤ n ^ m + n ^ m := Nat.add_le_add_left hm (n ^ m)
      _ = 2 * n ^ m := by ring
      _ ≤ n * n ^ m := Nat.mul_le_mul_right (n ^ m) hn
      _ = n ^ (m + 1) := by rw [pow_succ']

private lemma nat_le_sq_div_two_add_one (n : ℕ) : n ≤ (n / 2 + 1) ^ 2 := by
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n <;> norm_num
  · have h2 : 2 ≤ n / 2 + 1 := by omega
    calc n ≤ 2 * (n / 2 + 1) := by omega
      _ ≤ (n / 2 + 1) * (n / 2 + 1) := Nat.mul_le_mul_right _ h2
      _ = (n / 2 + 1) ^ 2 := (pow_two _).symm

private lemma slow_decay_of_real_exponent {φ : ℕ → ℝ}
    (hφ_real : ∀ s : ℝ, 0 < s → ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      c * φ k ≤ φ (Nat.ceil ((k : ℝ) ^ s))) :
    ∀ s : ℕ, 1 ≤ s → ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * φ k ≤ φ (k ^ s) := by
  intro s hs
  obtain ⟨c, hc_pos, hc⟩ := hφ_real (s : ℝ) (by positivity)
  refine ⟨c, hc_pos, fun k hk ↦ ?_⟩
  have h1 : Nat.ceil ((k : ℝ) ^ (s : ℝ)) = k ^ s := by
    rw [Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]
  rw [← h1]
  exact hc k hk

private lemma isBounded_multiplierClassHaar_dual {lam : ℕ → ℝ} {β : ℝ} (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hq'1 : 1 < q') (hq'_top : q' ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) :
    Bornology.IsBounded (multiplierClassHaar lam β q' p') := by
  have hT_adj := multiplierOp_adjoint_tendsto p p' q q' hp1 hp_top hq1 hq_top hT
  have hcomp_neg : IsCompact (multiplierClassHaar lam (-β) q' p') :=
    isCompact_multiplierClassHaar hq'1 hq'_top hT_adj
  rw [← reflectHaarLp_image_multiplierClassHaar lam β q' p']
  exact (reflectHaarLp p').lipschitzWith.isBounded_image hcomp_neg.isBounded

private lemma superSmall_lower_haar_aux (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hp'1 : 1 < p') (hp'_top : p' ≠ ∞) (hq'1 : 1 < q') (hq'_top : q' ≠ ∞)
    {φ : ℕ → ℝ} (β : ℝ)
    (hφ_pos : ∀ k : ℕ, 1 ≤ k → 0 < φ k) (hφ_anti : AntitoneOn φ (Set.Ici 1))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hφ_slow : ∀ s : ℕ, 1 ≤ s → ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * φ k ≤ φ (k ^ s)) :
    let lam : ℕ → ℝ := fun k ↦ φ k * (k : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0)
    ∃ C₁ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * φ n ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m := by
  intro lam
  obtain ⟨C_tail, -, htail_ex⟩ := exists_tendsto_truncMultiplierCLM_superSmall hp1 hp_top hq1 hq_top
  obtain ⟨T, hT, -⟩ := htail_ex β (fun k hk ↦ (hφ_pos k hk).le) hφ_anti hφ_lim
  have hlam_pos (k : ℕ) (hk : 1 ≤ k) : 0 < lam k :=
    mul_pos (hφ_pos k hk) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _)
  have hlam_anti : AntitoneOn lam (Set.Ici 1) := by
    intro j hj k hk hjk
    have hj1 : 1 ≤ j := hj
    have hpow : (k : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0) ≤
        (j : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hj1) (by exact_mod_cast hjk)
        (neg_nonpos.mpr (le_max_right _ _))
    exact mul_le_mul (hφ_anti hj hk hjk) hpow (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      (hφ_pos j hj1).le
  have hbdd_dual : Bornology.IsBounded (multiplierClassHaar lam β q' p') :=
    isBounded_multiplierClassHaar_dual p p' q q' hp1 hp_top hq1 hq_top hq'1 hq'_top hT
  have hdual_le (n m : ℕ) :
      Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n ≤
        preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m :=
    kolmogorovWidth_multiplierClassHaar_dual_le_preabsoluteLinearWidth p p' q q'
      hp1 hp_top hq1 hq_top hT n m
  rcases le_or_gt q p with hqp | hpq
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
    have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hqp
    have hmax : max (1 / p.toReal - 1 / q.toReal) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hq_pos hqp_real))
    have hlam_eq (k : ℕ) : lam k = φ k := by
      dsimp [lam]; rw [hmax, neg_zero, Real.rpow_zero, mul_one]
    obtain ⟨c, hc_pos, C₀, hC₀_ge1, hfreq⟩ :=
      exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_freqLinear hq'1 hq'_top hp'1 hp'_top
    let s : ℕ := C₀ + 1
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    obtain ⟨c_s, hcs_pos, hs_low⟩ := hφ_slow s hs1
    let c₁ : ℝ := min (c * c_s) (c * φ C₀ / φ 1)
    have hφ1_pos : 0 < φ 1 := hφ_pos 1 le_rfl
    have hφC₀_pos : 0 < φ C₀ := hφ_pos C₀ hC₀_ge1
    have hc₁_pos : 0 < c₁ := lt_min (mul_pos hc_pos hcs_pos) (by positivity)
    refine ⟨c₁, hc₁_pos, fun {n} hn m ↦ ?_⟩
    have hkol : c * lam (C₀ * n) ≤
        Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n :=
      hfreq hlam_pos hlam_anti hbdd_dual hn
    rw [hlam_eq] at hkol
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hc₁_le : c₁ ≤ c * φ C₀ / φ 1 := min_le_right _ _
      calc c₁ * φ 1 ≤ (c * φ C₀ / φ 1) * φ 1 :=
            mul_le_mul_of_nonneg_right hc₁_le hφ1_pos.le
        _ = c * φ (C₀ * 1) := by rw [div_mul_cancel₀ _ hφ1_pos.ne', mul_one]
        _ ≤ Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') 1 := hkol
        _ ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) 1 m :=
            hdual_le 1 m
    · have hn_ge2 : 2 ≤ n := hn2
      have hC₀_pow : C₀ ≤ n ^ C₀ := nat_le_pow_of_two_le hn_ge2
      have hmul_le : C₀ * n ≤ n ^ s := by
        calc C₀ * n ≤ n ^ C₀ * n := Nat.mul_le_mul_right n hC₀_pow
          _ = n ^ s := by dsimp [s]; rw [pow_succ]
      have h1_mul : 1 ≤ C₀ * n := Nat.mul_pos hC₀_ge1 hn
      have h1_ns : 1 ≤ n ^ s := Nat.one_le_pow s n hn
      have hφ_ns : φ (n ^ s) ≤ φ (C₀ * n) := hφ_anti h1_mul h1_ns hmul_le
      have hc₁_le : c₁ ≤ c * c_s := min_le_left _ _
      calc c₁ * φ n ≤ (c * c_s) * φ n := mul_le_mul_of_nonneg_right hc₁_le (hφ_pos n hn).le
        _ = c * (c_s * φ n) := by ring
        _ ≤ c * φ (n ^ s) := mul_le_mul_of_nonneg_left (hs_low n hn) hc_pos.le
        _ ≤ c * φ (C₀ * n) := mul_le_mul_of_nonneg_left hφ_ns hc_pos.le
        _ ≤ Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n := hkol
        _ ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m :=
            hdual_le n m
  · have hq'p' : q' ≤ p' := by
      have hp_hc : p.HolderConjugate p' := inferInstance
      have hq_hc : q.HolderConjugate q' := inferInstance
      have hp_sum : p.toReal⁻¹ + p'.toReal⁻¹ = 1 := by
        rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
          ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp1).ne')
            (ENNReal.inv_ne_top.mpr hp_hc.symm.ne_zero),
          hp_hc.inv_add_inv_eq_one, ENNReal.toReal_one]
      have hq_sum : q.toReal⁻¹ + q'.toReal⁻¹ = 1 := by
        rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
          ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hq1).ne')
            (ENNReal.inv_ne_top.mpr hq_hc.symm.ne_zero),
          hq_hc.inv_add_inv_eq_one, ENNReal.toReal_one]
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
      have hp'_pos : 0 < p'.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp'1).ne' hp'_top
      have hq'_pos : 0 < q'.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq'1).ne' hq'_top
      have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq.le
      have hinv : p'.toReal⁻¹ ≤ q'.toReal⁻¹ := by
        have h1 : q.toReal⁻¹ ≤ p.toReal⁻¹ := inv_anti₀ hp_pos hpq_real
        linarith
      exact (ENNReal.toReal_le_toReal hq'_top hp'_top).mp ((inv_le_inv₀ hp'_pos hq'_pos).mp hinv)
    obtain ⟨c, hc_pos, C₀, hC₀_ge1, hgm⟩ :=
      exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_of_le hq'1 hq'_top hp'_top hq'p'
    let r : ℝ := 1 / p.toReal - 1 / q.toReal
    have hr_pos : 0 < r := by
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
      have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
      exact sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hpq_real)
    have hmax : max (1 / p.toReal - 1 / q.toReal) 0 = r := max_eq_left hr_pos.le
    have hconj : 1 / q'.toReal - 1 / p'.toReal = r :=
      one_div_conj_sub_one_div_conj q q' p p'
    let d₀ : ℕ := Nat.ceil (max p'.toReal 2 / 2)
    let s : ℕ := d₀ + 5 * C₀
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    obtain ⟨c_s, hcs_pos, hs_low⟩ := hφ_slow s hs1
    let K₁ : ℕ := Nat.ceil (4 * ((1 : ℕ) : ℝ) ^ (max p'.toReal 2 / 2))
    have hK₁_pos : 1 ≤ K₁ := by
      have h1 : (1 : ℝ) ≤ (K₁ : ℝ) := by
        dsimp [K₁]
        rw [Nat.cast_one, Real.one_rpow, mul_one]
        exact (by norm_num : (1 : ℝ) ≤ 4).trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hC₀_rpow : (0 : ℝ) < (C₀ : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by positivity) (-r)
    have hφ1_pos : 0 < φ 1 := hφ_pos 1 le_rfl
    have hφK₁_pos : 0 < φ (C₀ * K₁) := hφ_pos (C₀ * K₁) (Nat.mul_pos hC₀_ge1 hK₁_pos)
    let c₀ : ℝ := c * (C₀ : ℝ) ^ (-r)
    have hc₀_pos : 0 < c₀ := mul_pos hc_pos hC₀_rpow
    let c₁ : ℝ := min (c₀ * c_s) (c₀ * φ (C₀ * K₁) / φ 1)
    have hc₁_pos : 0 < c₁ := lt_min (mul_pos hc₀_pos hcs_pos) (by positivity)
    refine ⟨c₁, hc₁_pos, fun {n} hn m ↦ ?_⟩
    let K : ℕ := Nat.ceil (4 * (n : ℝ) ^ (max p'.toReal 2 / 2))
    have hK_ge4 : 4 * (1 : ℝ) ≤ (K : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hpow1 : 1 ≤ (n : ℝ) ^ (max p'.toReal 2 / 2) :=
        Real.one_le_rpow hn1 (by positivity)
      exact (by linarith : 4 * (1 : ℝ) ≤ 4 * (n : ℝ) ^ (max p'.toReal 2 / 2)).trans
        (Nat.le_ceil _)
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) ≤ (K : ℝ) := by linarith
      exact_mod_cast this
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hgm_n : c * lam (C₀ * K) * (K : ℝ) ^ (1 / q'.toReal - 1 / p'.toReal) ≤
        Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n :=
      hgm hlam_pos hlam_anti hbdd_dual hn
    have hcancel : c * lam (C₀ * K) * (K : ℝ) ^ (1 / q'.toReal - 1 / p'.toReal) =
        c₀ * φ (C₀ * K) := by
      dsimp [lam, c₀]
      rw [hmax, hconj, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      calc c * (φ (C₀ * K) * ((C₀ : ℝ) ^ (-r) * (K : ℝ) ^ (-r))) * (K : ℝ) ^ r
          = (c * (C₀ : ℝ) ^ (-r)) * φ (C₀ * K) * ((K : ℝ) ^ (-r) * (K : ℝ) ^ r) := by ring
        _ = (c * (C₀ : ℝ) ^ (-r)) * φ (C₀ * K) * 1 := by
            rw [← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero]
        _ = c₀ * φ (C₀ * K) := by rw [mul_one]
    rw [hcancel] at hgm_n
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hK_eq : K = K₁ := rfl
      have hc₁_le : c₁ ≤ c₀ * φ (C₀ * K₁) / φ 1 := min_le_right _ _
      calc c₁ * φ 1 ≤ (c₀ * φ (C₀ * K₁) / φ 1) * φ 1 :=
            mul_le_mul_of_nonneg_right hc₁_le hφ1_pos.le
        _ = c₀ * φ (C₀ * K) := by rw [div_mul_cancel₀ _ hφ1_pos.ne', hK_eq]
        _ ≤ Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') 1 := hgm_n
        _ ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) 1 m :=
            hdual_le 1 m
    · have hn_ge2 : 2 ≤ n := hn2
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hpow_le : (n : ℝ) ^ (max p'.toReal 2 / 2) ≤ (n : ℝ) ^ d₀ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn1_real (Nat.le_ceil _)
      have hnd₀_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ d₀ := by
        exact_mod_cast Nat.one_le_pow d₀ n hn
      have hK_lt : (K : ℝ) < 5 * (n : ℝ) ^ d₀ := by
        have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (n : ℝ) ^ (max p'.toReal 2 / 2))
        dsimp [K]
        linarith
      have hK_nat_le : K ≤ 5 * n ^ d₀ := by
        have h1 : (K : ℝ) ≤ ((5 * n ^ d₀ : ℕ) : ℝ) := by
          push_cast; exact hK_lt.le
        exact_mod_cast h1
      have h5C₀_pow : 5 * C₀ ≤ n ^ (5 * C₀) := nat_le_pow_of_two_le hn_ge2
      have hC₀K_le : C₀ * K ≤ n ^ s := by
        calc C₀ * K ≤ C₀ * (5 * n ^ d₀) := Nat.mul_le_mul_left C₀ hK_nat_le
          _ = (5 * C₀) * n ^ d₀ := by ring
          _ ≤ n ^ (5 * C₀) * n ^ d₀ := Nat.mul_le_mul_right _ h5C₀_pow
          _ = n ^ s := by dsimp [s]; rw [← pow_add]; ring_nf
      have h1_mul : 1 ≤ C₀ * K := Nat.mul_pos hC₀_ge1 hK1
      have h1_ns : 1 ≤ n ^ s := Nat.one_le_pow s n hn
      have hφ_ns : φ (n ^ s) ≤ φ (C₀ * K) := hφ_anti h1_mul h1_ns hC₀K_le
      have hc₁_le : c₁ ≤ c₀ * c_s := min_le_left _ _
      calc c₁ * φ n ≤ (c₀ * c_s) * φ n := mul_le_mul_of_nonneg_right hc₁_le (hφ_pos n hn).le
        _ = c₀ * (c_s * φ n) := by ring
        _ ≤ c₀ * φ (n ^ s) := mul_le_mul_of_nonneg_left (hs_low n hn) hc₀_pos.le
        _ ≤ c₀ * φ (C₀ * K) := mul_le_mul_of_nonneg_left hφ_ns hc₀_pos.le
        _ ≤ Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n := hgm_n
        _ ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m :=
            hdual_le n m

/-- **Theorem 2, Part 1 (Haar form; super-small smoothness, `\label{sss}`, `main.tex:472-485`)**:
for all `1 < p, q < ∞`, `β : ℝ`, and any positive antitone sequence `φ` tending to `0` with
`φ (k ^ s) ≍ φ k` (`1 ≤ s`), letting `lam k := φ k * k ^ (-max (1 / p - 1 / q) 0)`, there exist
`C₁, C₂ > 0` such that `C₁ * φ n ≤ Λ_{n,m}(Λ_β U_p, L_q) ≤ C₂ * φ n` for all `1 ≤ n` and `m`. -/
theorem preabsoluteLinearWidth_multiplierClassHaar_superSmall
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {φ : ℕ → ℝ} (β : ℝ)
    (hφ_pos : ∀ k : ℕ, 1 ≤ k → 0 < φ k) (hφ_anti : AntitoneOn φ (Set.Ici 1))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hφ_slow : ∀ s : ℕ, 1 ≤ s → ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * φ k ≤ φ (k ^ s)) :
    let lam : ℕ → ℝ := fun k ↦ φ k * (k : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * φ n ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ∧
      preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ≤ C₂ * φ n := by
  intro lam
  have hp'1 : 1 < ENNReal.conjExponent p := conjExponent_one_lt hp_top
  have hp'_top : ENNReal.conjExponent p ≠ ∞ := conjExponent_ne_top hp1
  have hq'1 : 1 < ENNReal.conjExponent q := conjExponent_one_lt hq_top
  have hq'_top : ENNReal.conjExponent q ≠ ∞ := conjExponent_ne_top hq1
  obtain ⟨C₁, hC₁_pos, hlow⟩ :=
    @superSmall_lower_haar_aux p (ENNReal.conjExponent p) q (ENNReal.conjExponent q)
      _ _ ⟨hp'1.le⟩ ⟨hq'1.le⟩ (ENNReal.HolderConjugate.conjExponent Fact.out)
      (ENNReal.HolderConjugate.conjExponent Fact.out)
      hp1 hp_top hq1 hq_top hp'1 hp'_top hq'1 hq'_top φ β hφ_pos hφ_anti hφ_lim hφ_slow
  obtain ⟨C, hC_pos, htail_ex⟩ := exists_tendsto_truncMultiplierCLM_superSmall hp1 hp_top hq1 hq_top
  obtain ⟨T, hT, htail⟩ := htail_ex β (fun k hk ↦ (hφ_pos k hk).le) hφ_anti hφ_lim
  obtain ⟨c₂, hc₂_pos, hs₂⟩ := hφ_slow 2 (by decide)
  let C₂ : ℝ := C / c₂
  have hC₂_pos : 0 < C₂ := div_pos hC_pos hc₂_pos
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun {n} hn m ↦ ⟨hlow hn m, ?_⟩⟩
  let N : ℕ := n / 2
  have hNn : 2 * N ≤ n := Nat.mul_div_le n 2
  have hN1_nn : 0 ≤ C * φ (N + 1) := mul_nonneg hC_pos.le (hφ_pos (N + 1) (by omega)).le
  have hup := preabsoluteLinearWidth_multiplierClassHaar_le_of_tendsto (m := m) hp1 hp_top hT
    hNn hN1_nn (htail N)
  have hsq : n ≤ (N + 1) ^ 2 := nat_le_sq_div_two_add_one n
  have h1_sq : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N)
  have hφ_sq : φ ((N + 1) ^ 2) ≤ φ n := hφ_anti hn h1_sq hsq
  have hφ_N1 : c₂ * φ (N + 1) ≤ φ n := (hs₂ (N + 1) (by omega)).trans hφ_sq
  have hφ_le : φ (N + 1) ≤ φ n / c₂ := (le_div_iff₀ hc₂_pos).mpr (by linarith)
  exact hup.trans (by
    calc C * φ (N + 1) ≤ C * (φ n / c₂) := mul_le_mul_of_nonneg_left hφ_le hC_pos.le
      _ = C₂ * φ n := by dsimp [C₂]; ring)

/-- Transfer two-sided asymptotic `preabsoluteLinearWidth` bounds from `CircleHaarLp q` to
`CircleLp q` (`volume`), scaling both constants by `(2 * Real.pi) ^ (1 / q - 1 / p)`. -/
theorem preabsoluteLinearWidth_multiplierClass_of_haar_bounds
    {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q))
    {L U : ℕ → ℝ}
    (hhaar : ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * L n ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ∧
      preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ≤ C₂ * U n) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * L n ≤ preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ≤ C₂ * U n := by
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hbounds⟩ := hhaar
  let α : ℝ := (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos Real.two_pi_pos _
  refine ⟨α * C₁, mul_pos hα_pos hC₁_pos, α * C₂, mul_pos hα_pos hC₂_pos, fun {n} hn m ↦ ?_⟩
  rw [preabsoluteLinearWidth_multiplierClass_eq_haar hbdd n m]
  obtain ⟨hl, hu⟩ := hbounds hn m
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hα_pos.le,
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu hα_pos.le⟩

/-- **Theorem 2, Part 1 (`CircleLp` volume form, `\label{sss}`, `main.tex:472-485`)**:
two-sided order estimate `Λ_{n,m}(Λ_β U_p, L_q(𝕋, dx)) ≍ φ(n)` for `1 < p, q < ∞` and `β : ℝ`. -/
theorem preabsoluteLinearWidth_multiplierClass_superSmall
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {φ : ℕ → ℝ} (β : ℝ)
    (hφ_pos : ∀ k : ℕ, 1 ≤ k → 0 < φ k) (hφ_anti : AntitoneOn φ (Set.Ici 1))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hφ_slow : ∀ s : ℕ, 1 ≤ s → ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * φ k ≤ φ (k ^ s)) :
    let lam : ℕ → ℝ := fun k ↦ φ k * (k : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * φ n ≤ preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ≤ C₂ * φ n := by
  intro lam
  obtain ⟨C_tail, -, htail_ex⟩ := exists_tendsto_truncMultiplierCLM_superSmall hp1 hp_top hq1 hq_top
  obtain ⟨T, hT, -⟩ := htail_ex β (fun k hk ↦ (hφ_pos k hk).le) hφ_anti hφ_lim
  have hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q) :=
    (isCompact_multiplierClassHaar hp1 hp_top hT).isBounded
  exact preabsoluteLinearWidth_multiplierClass_of_haar_bounds hbdd
    (preabsoluteLinearWidth_multiplierClassHaar_superSmall hp1 hp_top hq1 hq_top β
      hφ_pos hφ_anti hφ_lim hφ_slow)

/-- **Theorem 2, Part 1 (`\label{sss}`, unshifted `β = 0` specialization, `main.tex:472-485`)**:
`Λ_{n,m}(Λ U_p, L_q(𝕋, dx)) ≍ φ(n)` for `1 < p, q < ∞`, `1 ≤ n`, and `m : ℕ` (in particular
`0 ≤ m ≤ n`), also accepting real-exponent slow decay `φ (Nat.ceil (k ^ s)) ≍ φ k` (`s > 0`). -/
theorem theorem2_part1_superSmall
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {φ : ℕ → ℝ}
    (hφ_pos : ∀ k : ℕ, 1 ≤ k → 0 < φ k) (hφ_anti : AntitoneOn φ (Set.Ici 1))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hφ_slow : ∀ s : ℝ, 0 < s → ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      c * φ k ≤ φ (Nat.ceil ((k : ℝ) ^ s))) :
    let lam : ℕ → ℝ := fun k ↦ φ k * (k : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * φ n ≤ preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ≤ C₂ * φ n := by
  simpa only [unshiftedMultiplierClass_def] using
    preabsoluteLinearWidth_multiplierClass_superSmall hp1 hp_top hq1 hq_top 0
      hφ_pos hφ_anti hφ_lim (slow_decay_of_real_exponent hφ_slow)

/-- Canonical logarithmic smoothness sequence `φ(k) = (log (k + 1)) ^ (-ϱ)` (`ϱ > 0`,
`main.tex:272-275`). -/
def logSmoothnessSeq (ϱ : ℝ) (k : ℕ) : ℝ :=
  (Real.log ((k : ℝ) + 1)) ^ (-ϱ)

/-- Unapplied definitional formula for `logSmoothnessSeq`. -/
theorem logSmoothnessSeq_def (ϱ : ℝ) :
    logSmoothnessSeq ϱ = fun k : ℕ ↦ (Real.log ((k : ℝ) + 1)) ^ (-ϱ) := by rfl

@[simp]
theorem logSmoothnessSeq_apply (ϱ : ℝ) (k : ℕ) :
    logSmoothnessSeq ϱ k = (Real.log ((k : ℝ) + 1)) ^ (-ϱ) := by rfl

private lemma rpow_add_one_le_add_one_rpow {x s : ℝ} (hx : 0 ≤ x) (hs : 1 ≤ s) :
    x ^ s + 1 ≤ (x + 1) ^ s := by
  have hx1 : 1 ≤ x + 1 := by linarith
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow (zero_lt_one.trans_le hs).ne']
  · have h1 : x ^ s = (x / (x + 1)) ^ s * (x + 1) ^ s := by
      rw [Real.div_rpow hx_pos.le (by positivity),
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) s).ne']
    have h2 : 1 = (1 / (x + 1)) ^ s * (x + 1) ^ s := by
      rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) s).ne']
    have ha : (x / (x + 1)) ^ s ≤ x / (x + 1) :=
      Real.rpow_le_self_of_le_one (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith)) hs
    have hb : (1 / (x + 1)) ^ s ≤ 1 / (x + 1) :=
      Real.rpow_le_self_of_le_one (by positivity) ((div_le_one (by positivity)).mpr hx1) hs
    have hsum : (x / (x + 1)) ^ s + (1 / (x + 1)) ^ s ≤ 1 := by
      calc (x / (x + 1)) ^ s + (1 / (x + 1)) ^ s ≤ x / (x + 1) + 1 / (x + 1) := add_le_add ha hb
        _ = 1 := by field_simp [(by positivity : 0 < x + 1).ne']
    calc x ^ s + 1 = ((x / (x + 1)) ^ s + (1 / (x + 1)) ^ s) * (x + 1) ^ s := by
          rw [add_mul, ← h1, ← h2]
      _ ≤ 1 * (x + 1) ^ s := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = (x + 1) ^ s := one_mul _

/-- Positivity of `logSmoothnessSeq ϱ k` for `1 ≤ k`. -/
theorem logSmoothnessSeq_pos (ϱ : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < logSmoothnessSeq ϱ k := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
  have hlog : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  exact Real.rpow_pos_of_pos hlog (-ϱ)

/-- Antitonicity of `logSmoothnessSeq ϱ` on `Set.Ici 1` for `0 < ϱ`. -/
theorem antitoneOn_logSmoothnessSeq {ϱ : ℝ} (hϱ : 0 < ϱ) :
    AntitoneOn (logSmoothnessSeq ϱ) (Set.Ici 1) := by
  intro j hj k hk hjk
  have hj1 : 1 ≤ j := hj
  have hj_log : 0 < Real.log ((j : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
  have hlog_le : Real.log ((j : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : j + 1 ≤ k + 1))
  exact Real.rpow_le_rpow_of_nonpos hj_log hlog_le (neg_nonpos.mpr hϱ.le)

/-- `logSmoothnessSeq ϱ k → 0` as `k → ∞` for `0 < ϱ`. -/
theorem tendsto_logSmoothnessSeq {ϱ : ℝ} (hϱ : 0 < ϱ) :
    Tendsto (logSmoothnessSeq ϱ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  exact (tendsto_rpow_neg_atTop hϱ).comp h2

/-- Slow real-power-scaling decay of `logSmoothnessSeq ϱ` (`0 < ϱ`, `0 < s`). -/
theorem slow_logSmoothnessSeq {ϱ s : ℝ} (hϱ : 0 < ϱ) (hs : 0 < s) :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      c * logSmoothnessSeq ϱ k ≤ logSmoothnessSeq ϱ (Nat.ceil ((k : ℝ) ^ s)) := by
  let s₀ : ℝ := max s 1
  let s₁ : ℝ := s₀ + 1
  have hs₀_ge1 : 1 ≤ s₀ := le_max_right s 1
  have hs₀_ge_s : s ≤ s₀ := le_max_left s 1
  refine ⟨s₁ ^ (-ϱ), Real.rpow_pos_of_pos (by positivity) (-ϱ), fun k hk ↦ ?_⟩
  have hk1_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_log : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  have hceil_le : ((Nat.ceil ((k : ℝ) ^ s) : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ s₁ := by
    have hceil_lt : (Nat.ceil ((k : ℝ) ^ s) : ℝ) < (k : ℝ) ^ s + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hpow : (k : ℝ) ^ s ≤ (k : ℝ) ^ s₀ := Real.rpow_le_rpow_of_exponent_le hk1_real hs₀_ge_s
    have hk_pow_ge1 : 1 ≤ (k : ℝ) ^ s₀ := Real.one_le_rpow hk1_real (by positivity)
    have hadd : (k : ℝ) ^ s₀ + 1 ≤ ((k : ℝ) + 1) ^ s₀ :=
      rpow_add_one_le_add_one_rpow (Nat.cast_nonneg k) hs₀_ge1
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hsucc : 2 * ((k : ℝ) + 1) ^ s₀ ≤ ((k : ℝ) + 1) ^ s₁ := by
      dsimp [s₁]
      rw [Real.rpow_add (by positivity), Real.rpow_one,
        mul_comm (((k : ℝ) + 1) ^ s₀) ((k : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_right hk2 (by positivity)
    calc ((Nat.ceil ((k : ℝ) ^ s) : ℕ) : ℝ) + 1
        ≤ (k : ℝ) ^ s + 2 := by linarith
      _ ≤ (k : ℝ) ^ s₀ + 2 := by linarith
      _ ≤ 2 * ((k : ℝ) ^ s₀ + 1) := by linarith
      _ ≤ 2 * ((k : ℝ) + 1) ^ s₀ := by linarith
      _ ≤ ((k : ℝ) + 1) ^ s₁ := hsucc
  have hceil_ge1 : 1 ≤ Nat.ceil ((k : ℝ) ^ s) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ s := Real.one_le_rpow hk1_real hs.le
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hceil_pos : (0 : ℝ) < ((Nat.ceil ((k : ℝ) ^ s) : ℕ) : ℝ) + 1 := by positivity
  have hlog_le : Real.log (((Nat.ceil ((k : ℝ) ^ s) : ℕ) : ℝ) + 1) ≤
      s₁ * Real.log ((k : ℝ) + 1) := by
    calc Real.log (((Nat.ceil ((k : ℝ) ^ s) : ℕ) : ℝ) + 1)
        ≤ Real.log (((k : ℝ) + 1) ^ s₁) := Real.log_le_log hceil_pos hceil_le
      _ = s₁ * Real.log ((k : ℝ) + 1) := Real.log_rpow (by positivity) s₁
  have hceil_log_pos : 0 < Real.log (((Nat.ceil ((k : ℝ) ^ s) : ℕ) : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.ceil ((k : ℝ) ^ s) + 1))
  calc s₁ ^ (-ϱ) * logSmoothnessSeq ϱ k
      = (s₁ * Real.log ((k : ℝ) + 1)) ^ (-ϱ) := by
        dsimp [logSmoothnessSeq]
        rw [Real.mul_rpow (by positivity) hk_log.le]
    _ ≤ (Real.log (((Nat.ceil ((k : ℝ) ^ s) : ℕ) : ℝ) + 1)) ^ (-ϱ) :=
        Real.rpow_le_rpow_of_nonpos hceil_log_pos hlog_le (neg_nonpos.mpr hϱ.le)
    _ = logSmoothnessSeq ϱ (Nat.ceil ((k : ℝ) ^ s)) := rfl

/-- Intended-domain non-vacuity witness for Theorem 2 Part 1 (`p = 3/2`, `q = 2`,
`φ k = (Real.log (k + 1)) ^ (-1)`): genuine infinite-dimensional `CircleLp` preabsolute-width
equivalence with explicit logarithmic decay rate. -/
theorem intendedDomain_theorem2_part1_log_witness :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let φ : ℕ → ℝ := logSmoothnessSeq 1
    let lam : ℕ → ℝ := fun k ↦ φ k * (k : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * φ n ≤ preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ≤ C₂ * φ n := by
  let p : ℝ≥0∞ := 3 / 2
  let q : ℝ≥0∞ := 2
  have hp1 : 1 < p := by
    dsimp [p]
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hp_top : p ≠ ∞ := by dsimp [p]; exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hq1 : 1 < q := by dsimp [q]; norm_num
  have hq_top : q ≠ ∞ := by dsimp [q]; norm_num
  have hp_fact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq_fact : Fact (1 ≤ q) := ⟨hq1.le⟩
  exact @theorem2_part1_superSmall p q hp_fact hq_fact hp1 hp_top hq1 hq_top
    (logSmoothnessSeq 1) (fun k hk ↦ logSmoothnessSeq_pos 1 hk)
    (antitoneOn_logSmoothnessSeq zero_lt_one) (tendsto_logSmoothnessSeq zero_lt_one)
    (fun s hs ↦ slow_logSmoothnessSeq zero_lt_one hs)

end SuperSmallSmoothness

/-! ### 3. Small and Finite Smoothness (`Theorem 2 Parts 2–3`, `\label{ss}`, `\label{fs}`) -/

section SmallAndFiniteSmoothness

private lemma rpow_neg_pos (r : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < (k : ℝ) ^ (-r) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) (-r)

private lemma rpow_neg_antitoneOn {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun k : ℕ ↦ (k : ℝ) ^ (-r)) (Set.Ici 1) := by
  intro j hj k hk hjk
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by exact hj : 1 ≤ j))
    (by exact_mod_cast hjk) (neg_nonpos.mpr hr)

private lemma rpow_neg_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-r)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop

/-- Upper bound `Λ_{n,m}(Λ_β^r U_p, L_q(𝕋, Haar)) ≤ C₂ * n ^ (-r + 1/p - 1/q)` for
`1 < p < q < ∞`, `r > 1/p - 1/q`, and general `β : ℝ` (`\label{upper}`, `main.tex:549-552`). -/
theorem preabsoluteLinearWidth_multiplierClassHaar_rpow_le
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq_top : q ≠ ∞)
    {r : ℝ} (hr : 1 / p.toReal - 1 / q.toReal < r) (β : ℝ) :
    ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      preabsoluteLinearWidth (CircleHaarLp q)
        (multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m ≤
        C₂ * (n : ℝ) ^ (-r + 1 / p.toReal - 1 / q.toReal) := by
  have hp_top : p ≠ ∞ := (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hdiff_pos : 0 < 1 / p.toReal - 1 / q.toReal :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hpq_real)
  have hr_pos : 0 < r := hdiff_pos.trans hr
  let s : ℝ := r - (1 / p.toReal - 1 / q.toReal)
  have hs_pos : 0 < s := sub_pos.mpr hr
  have hs_neg : -r + 1 / p.toReal - 1 / q.toReal = -s := by dsimp [s]; ring
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-r)
  let φ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-s)
  obtain ⟨C, hC_pos, htail_ex⟩ := exists_tendsto_truncMultiplierCLM_of_lt_rpow hp1 hpq hq_top
  have hdom (k : ℕ) (hk : 1 ≤ k) :
      lam k ≤ φ k * (k : ℝ) ^ (-(1 / p.toReal - 1 / q.toReal)) := by
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    exact le_of_eq (by dsimp [lam, φ]; rw [← Real.rpow_add hk_pos]; congr 1; dsimp [s]; ring)
  obtain ⟨T, hT, htail⟩ := htail_ex β (fun k hk ↦ (rpow_neg_pos r hk).le)
    (rpow_neg_antitoneOn hr_pos.le) (fun k hk ↦ (rpow_neg_pos s hk).le)
    (rpow_neg_antitoneOn hs_pos.le) (rpow_neg_tendsto hs_pos) hdom
  let C₂ : ℝ := C * (2 : ℝ) ^ s
  have hC₂_pos : 0 < C₂ := mul_pos hC_pos (Real.rpow_pos_of_pos zero_lt_two s)
  refine ⟨C₂, hC₂_pos, fun {n} hn m ↦ ?_⟩
  let N : ℕ := n / 2
  have hNn : 2 * N ≤ n := Nat.mul_div_le n 2
  have hN1_nn : 0 ≤ C * φ (N + 1) := mul_nonneg hC_pos.le (rpow_neg_pos s (by omega)).le
  have hup := preabsoluteLinearWidth_multiplierClassHaar_le_of_tendsto (m := m) hp1 hp_top hT
    hNn hN1_nn (htail N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_le : (n : ℝ) / 2 ≤ ((N + 1 : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (N + 1) := by dsimp [N]; omega
    have hreal : (n : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hrp_le : (((N + 1 : ℕ) : ℝ)) ^ (-s) ≤ ((n : ℝ) / 2) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hdiv_le (neg_nonpos.mpr hs_pos.le)
  have hdiv_eq : ((n : ℝ) / 2) ^ (-s) = (2 : ℝ) ^ s * (n : ℝ) ^ (-s) := by
    rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by positivity),
      Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
  rw [hs_neg]
  calc preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m
      ≤ C * φ (N + 1) := hup
    _ = C * (((N + 1 : ℕ) : ℝ)) ^ (-s) := by rfl
    _ ≤ C * ((n : ℝ) / 2) ^ (-s) := mul_le_mul_of_nonneg_left hrp_le hC_pos.le
    _ = C₂ * (n : ℝ) ^ (-s) := by rw [hdiv_eq]; dsimp [C₂]; ring

private lemma small_lower_haar_aux (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hpq : p < q) (hq_top : q ≠ ∞)
    (hp'1 : 1 < p') (hp'_top : p' ≠ ∞) (hq'1 : 1 < q') (hq'_top : q' ≠ ∞)
    (hq'p' : q' ≤ p') (hp'2 : 2 ≤ p')
    {r : ℝ} (hr : 1 / p.toReal - 1 / q.toReal < r) (β : ℝ) :
    ∃ C₁ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (p.toReal / (2 * (p.toReal - 1)) * (-r + 1 / p.toReal - 1 / q.toReal)) ≤
        preabsoluteLinearWidth (CircleHaarLp q)
          (multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m := by
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-r)
  have hq1 : 1 < q := hp1.trans hpq
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hr_pos : 0 < r := (sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hpq_real)).trans hr
  have hs_pos : 0 < r - (1 / p.toReal - 1 / q.toReal) := sub_pos.mpr hr
  let s : ℝ := r - (1 / p.toReal - 1 / q.toReal)
  have hdom (k : ℕ) (hk : 1 ≤ k) :
      lam k ≤ (k : ℝ) ^ (-s) * (k : ℝ) ^ (-(1 / p.toReal - 1 / q.toReal)) := by
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    exact le_of_eq (by dsimp [lam]; rw [← Real.rpow_add hk_pos]; congr 1; dsimp [s]; ring)
  obtain ⟨C_tail, -, htail_ex⟩ := exists_tendsto_truncMultiplierCLM_of_lt_rpow hp1 hpq hq_top
  obtain ⟨T, hT, -⟩ := htail_ex β (fun k hk ↦ (rpow_neg_pos r hk).le)
    (rpow_neg_antitoneOn hr_pos.le) (fun k hk ↦ (rpow_neg_pos s hk).le)
    (rpow_neg_antitoneOn hs_pos.le) (rpow_neg_tendsto hs_pos) hdom
  have hbdd_dual : Bornology.IsBounded (multiplierClassHaar lam β q' p') :=
    isBounded_multiplierClassHaar_dual p p' q q' hp1 hp_top hq1 hq_top hq'1 hq'_top hT
  obtain ⟨c, hc_pos, C₀, hC₀_ge1, hgm⟩ :=
    exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_of_le hq'1 hq'_top hp'_top hq'p'
  have hconj : 1 / q'.toReal - 1 / p'.toReal = 1 / p.toReal - 1 / q.toReal :=
    one_div_conj_sub_one_div_conj q q' p p'
  have hp'2_real : 2 ≤ p'.toReal := by
    simpa using ENNReal.toReal_mono hp'_top hp'2
  have hmax_p' : max p'.toReal 2 / 2 = p'.toReal / 2 := by
    rw [max_eq_left hp'2_real]
  have hp'_eq : p'.toReal / 2 = p.toReal / (2 * (p.toReal - 1)) := by
    have hp_hc : p.HolderConjugate p' := inferInstance
    have h1 : p.toReal⁻¹ + p'.toReal⁻¹ = 1 := by
      rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
        ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp1).ne')
          (ENNReal.inv_ne_top.mpr hp_hc.symm.ne_zero),
        hp_hc.inv_add_inv_eq_one, ENNReal.toReal_one]
    have hp_gt1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
    have hp'_pos : 0 < p'.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp'1).ne' hp'_top
    have h2 : p'.toReal = p.toReal / (p.toReal - 1) := by
      have h3 : p'.toReal⁻¹ = (p.toReal - 1) / p.toReal := by
        rw [sub_div, div_self hp_pos.ne', one_div]
        linarith
      calc p'.toReal = (p'.toReal⁻¹)⁻¹ := (inv_inv _).symm
        _ = ((p.toReal - 1) / p.toReal)⁻¹ := by rw [h3]
        _ = p.toReal / (p.toReal - 1) := inv_div _ _
    rw [h2]
    field_simp [hp_pos.ne', sub_ne_zero.mpr hp_gt1.ne']
  let C₁ : ℝ := c * (C₀ : ℝ) ^ (-r) * (5 : ℝ) ^ (-s)
  have hC₁_pos : 0 < C₁ := by
    have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) := Nat.cast_pos.mpr hC₀_ge1
    positivity
  refine ⟨C₁, hC₁_pos, fun {n} hn m ↦ ?_⟩
  let K : ℕ := Nat.ceil (4 * (n : ℝ) ^ (max p'.toReal 2 / 2))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow1 : 1 ≤ (n : ℝ) ^ (p'.toReal / 2) := Real.one_le_rpow hn1 (by positivity)
  have hK_ge4 : 4 * (1 : ℝ) ≤ (K : ℝ) := by
    have h1 : 4 * (1 : ℝ) ≤ 4 * (n : ℝ) ^ (max p'.toReal 2 / 2) := by
      rw [hmax_p']; linarith
    exact h1.trans (Nat.le_ceil _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_le5 : (K : ℝ) ≤ 5 * (n : ℝ) ^ (p'.toReal / 2) := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (n : ℝ) ^ (max p'.toReal 2 / 2))
    dsimp [K]
    rw [hmax_p'] at hceil ⊢
    linarith
  have hgm_n : c * lam (C₀ * K) * (K : ℝ) ^ (1 / q'.toReal - 1 / p'.toReal) ≤
      Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n :=
    hgm (fun k hk ↦ rpow_neg_pos r hk) (rpow_neg_antitoneOn hr_pos.le) hbdd_dual hn
  have hdual_n : Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n ≤
      preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m :=
    kolmogorovWidth_multiplierClassHaar_dual_le_preabsoluteLinearWidth p p' q q'
      hp1 hp_top hq1 hq_top hT n m
  have hexp_eq : -r + 1 / p.toReal - 1 / q.toReal = -s := by dsimp [s]; ring
  have hpow_eq : c * lam (C₀ * K) * (K : ℝ) ^ (1 / q'.toReal - 1 / p'.toReal) =
      c * (C₀ : ℝ) ^ (-r) * (K : ℝ) ^ (-s) := by
    dsimp [lam]
    rw [hconj, Nat.cast_mul, Real.mul_rpow (by positivity) hK_pos.le]
    calc c * ((C₀ : ℝ) ^ (-r) * (K : ℝ) ^ (-r)) * (K : ℝ) ^ (1 / p.toReal - 1 / q.toReal)
        = (c * (C₀ : ℝ) ^ (-r)) * ((K : ℝ) ^ (-r) * (K : ℝ) ^ (1 / p.toReal - 1 / q.toReal)) := by
          ring
      _ = (c * (C₀ : ℝ) ^ (-r)) * (K : ℝ) ^ (-s) := by
          rw [← Real.rpow_add hK_pos]
          congr 2
          linarith [hexp_eq]
  have hK_pow_ge : (5 : ℝ) ^ (-s) * (n : ℝ) ^ (p'.toReal / 2 * (-s)) ≤ (K : ℝ) ^ (-s) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hK_pos hK_le5 (neg_nonpos.mpr hs_pos.le)
    refine le_trans ?_ h1
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le]
  calc C₁ * (n : ℝ) ^ (p.toReal / (2 * (p.toReal - 1)) * (-r + 1 / p.toReal - 1 / q.toReal))
      = c * (C₀ : ℝ) ^ (-r) * ((5 : ℝ) ^ (-s) * (n : ℝ) ^ (p'.toReal / 2 * (-s))) := by
        dsimp [C₁]; rw [hp'_eq, hexp_eq]; ring
    _ ≤ c * (C₀ : ℝ) ^ (-r) * (K : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_left hK_pow_ge
          (by have : 0 < (C₀ : ℝ) := Nat.cast_pos.mpr hC₀_ge1; positivity)
    _ = c * lam (C₀ * K) * (K : ℝ) ^ (1 / q'.toReal - 1 / p'.toReal) := hpow_eq.symm
    _ ≤ Metric.kolmogorovWidth ℝ (multiplierClassHaar lam β q' p') n := hgm_n
    _ ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m := hdual_n

/-- **Theorem 2, Part 2 (`multiplierClassHaar` form; small smoothness, `\label{ss}`,
`main.tex:486-496`)**: for `1 < p < q ≤ 2`, `1/p - 1/q < r`, and general `β : ℝ` (generalizing the
small-smoothness range `r < (1/2)*(1/p - 1/q)/(1/p - 1/2)`), two-sided power-law bounds for
`Λ_{n,m}(Λ_β^r U_p, L_q(𝕋, Haar))`. -/
theorem preabsoluteLinearWidth_multiplierClassHaar_smallSmoothness
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2)
    {r : ℝ} (hr_low : 1 / p.toReal - 1 / q.toReal < r) (β : ℝ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (p.toReal / (2 * (p.toReal - 1)) * (-r + 1 / p.toReal - 1 / q.toReal)) ≤
        preabsoluteLinearWidth (CircleHaarLp q)
          (multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m ∧
      preabsoluteLinearWidth (CircleHaarLp q)
          (multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m ≤
        C₂ * (n : ℝ) ^ (-r + 1 / p.toReal - 1 / q.toReal) := by
  have hq_top : q ≠ ∞ := (hq2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp_top : p ≠ ∞ := (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  have hq1 : 1 < q := hp1.trans hpq
  have hp'1 : 1 < ENNReal.conjExponent p := conjExponent_one_lt hp_top
  have hp'_top : ENNReal.conjExponent p ≠ ∞ := conjExponent_ne_top hp1
  have hq'1 : 1 < ENNReal.conjExponent q := conjExponent_one_lt hq_top
  have hq'_top : ENNReal.conjExponent q ≠ ∞ := conjExponent_ne_top hq1
  have hq'p' : ENNReal.conjExponent q ≤ ENNReal.conjExponent p :=
    conjExponent_le_of_le hq1 hq_top hp1 hp_top hpq.le
  have hp'2 : 2 ≤ ENNReal.conjExponent p :=
    conjExponent_two_le hp1 hp_top (hpq.le.trans hq2)
  obtain ⟨C₁, hC₁_pos, hlow⟩ :=
    @small_lower_haar_aux p (ENNReal.conjExponent p) q (ENNReal.conjExponent q)
      _ _ ⟨hp'1.le⟩ ⟨hq'1.le⟩ (ENNReal.HolderConjugate.conjExponent Fact.out)
      (ENNReal.HolderConjugate.conjExponent Fact.out)
      hp1 hp_top hpq hq_top hp'1 hp'_top hq'1 hq'_top hq'p' hp'2 r hr_low β
  obtain ⟨C₂, hC₂_pos, hup⟩ :=
    preabsoluteLinearWidth_multiplierClassHaar_rpow_le hp1 hpq hq_top hr_low β
  exact ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun {n} hn m ↦ ⟨hlow hn m, hup hn m⟩⟩

private lemma isBounded_rpow_multiplierClassHaar {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq_top : q ≠ ∞)
    {r : ℝ} (hr : 1 / p.toReal - 1 / q.toReal < r) (β : ℝ) :
    Bornology.IsBounded (multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) β p q) := by
  have hp_top : p ≠ ∞ := (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hr_pos : 0 < r := (sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hpq_real)).trans hr
  let s : ℝ := r - (1 / p.toReal - 1 / q.toReal)
  have hs_pos : 0 < s := sub_pos.mpr hr
  obtain ⟨C_tail, -, htail_ex⟩ := exists_tendsto_truncMultiplierCLM_of_lt_rpow hp1 hpq hq_top
  obtain ⟨T, hT, -⟩ := htail_ex β (fun k hk ↦ (rpow_neg_pos r hk).le)
    (rpow_neg_antitoneOn hr_pos.le) (fun k hk ↦ (rpow_neg_pos s hk).le)
    (rpow_neg_antitoneOn hs_pos.le) (rpow_neg_tendsto hs_pos) fun k hk ↦
      le_of_eq (by rw [← Real.rpow_add (Nat.cast_pos.mpr hk)]; congr 1; dsimp [s]; ring)
  exact (isCompact_multiplierClassHaar hp1 hp_top hT).isBounded

/-- **Theorem 2, Part 2 (`CircleLp` volume form, `\label{ss}`, `main.tex:486-496`)**:
for `1 < p < q ≤ 2`, `1/p - 1/q < r`, and any `β : ℝ`. -/
theorem preabsoluteLinearWidth_multiplierClass_smallSmoothness
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2)
    {r : ℝ} (hr_low : 1 / p.toReal - 1 / q.toReal < r) (β : ℝ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (p.toReal / (2 * (p.toReal - 1)) * (-r + 1 / p.toReal - 1 / q.toReal)) ≤
        preabsoluteLinearWidth (CircleLp q)
          (multiplierClass (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m ∧
      preabsoluteLinearWidth (CircleLp q)
          (multiplierClass (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m ≤
        C₂ * (n : ℝ) ^ (-r + 1 / p.toReal - 1 / q.toReal) := by
  have hq_top : q ≠ ∞ := (hq2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  exact preabsoluteLinearWidth_multiplierClass_of_haar_bounds
    (isBounded_rpow_multiplierClassHaar hp1 hpq hq_top hr_low β)
    (preabsoluteLinearWidth_multiplierClassHaar_smallSmoothness hp1 hpq hq2 hr_low β)

/-- **Theorem 2, Part 2 on Weyl–Sobolev classes `W_p^r` (`\label{ss}`, `main.tex:486-496`,
`β = r`)**: generalizes `(1/p - 1/q, (1/2)*(1/p - 1/q)/(1/p - 1/2))` to all `r > 1/p - 1/q`:
`n ^ (p / (2 * (p - 1)) * (-r + 1/p - 1/q)) ≪ Λ_{n,m}(W_p^r, L_q(𝕋, dx)) ≪ n ^ (-r + 1/p - 1/q)`. -/
theorem theorem2_part2_sobolevClass
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2)
    {r : ℝ} (hr_low : 1 / p.toReal - 1 / q.toReal < r) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (p.toReal / (2 * (p.toReal - 1)) * (-r + 1 / p.toReal - 1 / q.toReal)) ≤
        preabsoluteLinearWidth (CircleLp q) (sobolevClass r p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (sobolevClass r p q) n m ≤
        C₂ * (n : ℝ) ^ (-r + 1 / p.toReal - 1 / q.toReal) := by
  simpa only [sobolevClass_def] using
    preabsoluteLinearWidth_multiplierClass_smallSmoothness hp1 hpq hq2 hr_low r

/-- **Theorem 2, Part 2 on unshifted power-multiplier classes (`β = 0`,
`main.tex:249, 486-496`)**. -/
theorem theorem2_part2_sobolevZeroBetaClass
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2)
    {r : ℝ} (hr_low : 1 / p.toReal - 1 / q.toReal < r) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (p.toReal / (2 * (p.toReal - 1)) * (-r + 1 / p.toReal - 1 / q.toReal)) ≤
        preabsoluteLinearWidth (CircleLp q) (sobolevZeroBetaClass r p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (sobolevZeroBetaClass r p q) n m ≤
        C₂ * (n : ℝ) ^ (-r + 1 / p.toReal - 1 / q.toReal) := by
  simpa only [sobolevZeroBetaClass_def, unshiftedMultiplierClass_def] using
    preabsoluteLinearWidth_multiplierClass_smallSmoothness hp1 hpq hq2 hr_low 0

private lemma finite_lower_haar_aux (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hpq : p < q) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hp'1 : 1 < p') (hp'_top : p' ≠ ∞) (hq'1 : 1 < q') (hq'_top : q' ≠ ∞)
    {r : ℝ} (hr : 1 / p.toReal - 1 / q.toReal < r) (β : ℝ) :
    ∃ C₁ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (-r) ≤
        preabsoluteLinearWidth (CircleHaarLp q)
          (multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m := by
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-r)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hr_pos : 0 < r := (sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos hpq_real)).trans hr
  let s : ℝ := r - (1 / p.toReal - 1 / q.toReal)
  have hs_pos : 0 < s := sub_pos.mpr hr
  have hdom (k : ℕ) (hk : 1 ≤ k) :
      lam k ≤ (k : ℝ) ^ (-s) * (k : ℝ) ^ (-(1 / p.toReal - 1 / q.toReal)) := by
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    exact le_of_eq (by dsimp [lam]; rw [← Real.rpow_add hk_pos]; congr 1; dsimp [s]; ring)
  obtain ⟨C_tail, -, htail_ex⟩ := exists_tendsto_truncMultiplierCLM_of_lt_rpow hp1 hpq hq_top
  obtain ⟨T, hT, -⟩ := htail_ex β (fun k hk ↦ (rpow_neg_pos r hk).le)
    (rpow_neg_antitoneOn hr_pos.le) (fun k hk ↦ (rpow_neg_pos s hk).le)
    (rpow_neg_antitoneOn hs_pos.le) (rpow_neg_tendsto hs_pos) hdom
  have hbdd_dual : Bornology.IsBounded (multiplierClassHaar lam β q' p') :=
    isBounded_multiplierClassHaar_dual p p' q q' hp1 hp_top hq1 hq_top hq'1 hq'_top hT
  obtain ⟨c, hc_pos, C₀, hC₀_ge1, hfreq⟩ :=
    exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_freqLinear hq'1 hq'_top hp'1 hp'_top
  let C₁ : ℝ := c * (C₀ : ℝ) ^ (-r)
  have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) := Nat.cast_pos.mpr hC₀_ge1
  refine ⟨C₁, by positivity, fun {n} hn m ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : C₁ * (n : ℝ) ^ (-r) = c * lam (C₀ * n) := by
    dsimp [C₁, lam]
    rw [Nat.cast_mul, Real.mul_rpow hC₀_pos.le hn_pos.le]
    ring
  rw [heq]
  exact (hfreq (fun k hk ↦ rpow_neg_pos r hk) (rpow_neg_antitoneOn hr_pos.le) hbdd_dual hn).trans
    (kolmogorovWidth_multiplierClassHaar_dual_le_preabsoluteLinearWidth p p' q q'
      hp1 hp_top hq1 hq_top hT n m)

/-- **Theorem 2, Part 3 (`multiplierClassHaar` form; finite smoothness, `\label{fs}`,
`main.tex:498-507`)**: for `1 < p < q ≤ 2`, `r > (1/2)*(1/p - 1/q)/(1/p - 1/2)`, and general
`β : ℝ`, `n ^ (-r) ≪ Λ_{n,m}(Λ_β^r U_p, L_q(𝕋, Haar)) ≪ n ^ (-r + 1/p - 1/q)`. -/
theorem preabsoluteLinearWidth_multiplierClassHaar_finiteSmoothness
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2)
    {r : ℝ} (hr : (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2) < r)
    (β : ℝ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (-r) ≤
        preabsoluteLinearWidth (CircleHaarLp q)
          (multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m ∧
      preabsoluteLinearWidth (CircleHaarLp q)
          (multiplierClassHaar (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m ≤
        C₂ * (n : ℝ) ^ (-r + 1 / p.toReal - 1 / q.toReal) := by
  have hr_low : 1 / p.toReal - 1 / q.toReal < r :=
    (sobolev_threshold_gt_diff hp1 hpq hq2).trans hr
  have hq_top : q ≠ ∞ := (hq2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp_top : p ≠ ∞ := (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  have hq1 : 1 < q := hp1.trans hpq
  have hp'1 : 1 < ENNReal.conjExponent p := conjExponent_one_lt hp_top
  have hp'_top : ENNReal.conjExponent p ≠ ∞ := conjExponent_ne_top hp1
  have hq'1 : 1 < ENNReal.conjExponent q := conjExponent_one_lt hq_top
  have hq'_top : ENNReal.conjExponent q ≠ ∞ := conjExponent_ne_top hq1
  obtain ⟨C₁, hC₁_pos, hlow⟩ :=
    @finite_lower_haar_aux p (ENNReal.conjExponent p) q (ENNReal.conjExponent q)
      _ _ ⟨hp'1.le⟩ ⟨hq'1.le⟩ (ENNReal.HolderConjugate.conjExponent Fact.out)
      (ENNReal.HolderConjugate.conjExponent Fact.out)
      hp1 hp_top hpq hq1 hq_top hp'1 hp'_top hq'1 hq'_top r hr_low β
  obtain ⟨C₂, hC₂_pos, hup⟩ :=
    preabsoluteLinearWidth_multiplierClassHaar_rpow_le hp1 hpq hq_top hr_low β
  exact ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun {n} hn m ↦ ⟨hlow hn m, hup hn m⟩⟩

/-- **Theorem 2, Part 3 (`CircleLp` volume form, `\label{fs}`, `main.tex:498-507`)**:
for `1 < p < q ≤ 2`, `r > (1/2)*(1/p - 1/q)/(1/p - 1/2)`, and general `β : ℝ`. -/
theorem preabsoluteLinearWidth_multiplierClass_finiteSmoothness
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2)
    {r : ℝ} (hr : (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2) < r)
    (β : ℝ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (-r) ≤
        preabsoluteLinearWidth (CircleLp q)
          (multiplierClass (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m ∧
      preabsoluteLinearWidth (CircleLp q)
          (multiplierClass (fun k ↦ (k : ℝ) ^ (-r)) β p q) n m ≤
        C₂ * (n : ℝ) ^ (-r + 1 / p.toReal - 1 / q.toReal) := by
  have hr_low : 1 / p.toReal - 1 / q.toReal < r :=
    (sobolev_threshold_gt_diff hp1 hpq hq2).trans hr
  have hq_top : q ≠ ∞ := (hq2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  exact preabsoluteLinearWidth_multiplierClass_of_haar_bounds
    (isBounded_rpow_multiplierClassHaar hp1 hpq hq_top hr_low β)
    (preabsoluteLinearWidth_multiplierClassHaar_finiteSmoothness hp1 hpq hq2 hr β)

/-- **Theorem 2, Part 3 on Weyl–Sobolev classes `W_p^r` (`\label{fs}`, `main.tex:498-507`,
`β = r`)**: `n ^ (-r) ≪ Λ_{n,m}(W_p^r, L_q(𝕋, dx)) ≪ n ^ (-r + 1/p - 1/q)`. -/
theorem theorem2_part3_sobolevClass
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2)
    {r : ℝ} (hr : (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2) < r) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (-r) ≤
        preabsoluteLinearWidth (CircleLp q) (sobolevClass r p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (sobolevClass r p q) n m ≤
        C₂ * (n : ℝ) ^ (-r + 1 / p.toReal - 1 / q.toReal) := by
  simpa only [sobolevClass_def] using
    preabsoluteLinearWidth_multiplierClass_finiteSmoothness hp1 hpq hq2 hr r

/-- **Theorem 2, Part 3 on unshifted power-multiplier classes (`β = 0`,
`main.tex:249, 498-507`)**. -/
theorem theorem2_part3_sobolevZeroBetaClass
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq2 : q ≤ 2)
    {r : ℝ} (hr : (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2) < r) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * (n : ℝ) ^ (-r) ≤
        preabsoluteLinearWidth (CircleLp q) (sobolevZeroBetaClass r p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (sobolevZeroBetaClass r p q) n m ≤
        C₂ * (n : ℝ) ^ (-r + 1 / p.toReal - 1 / q.toReal) := by
  simpa only [sobolevZeroBetaClass_def, unshiftedMultiplierClass_def] using
    preabsoluteLinearWidth_multiplierClass_finiteSmoothness hp1 hpq hq2 hr 0

/-- Intended-domain non-vacuity witness for Theorem 2 Part 2 (`p = 3/2`, `q = 2`, `r = 1/3`):
all hypotheses `1 < p < q ≤ 2` and `1/6 = 1/p - 1/q < r = 1/3 < 1/2` hold jointly, yielding
`-r < -1/4` and `n ^ (-1/4) ≪ Λ_{n,m}(W_{3/2}^{1/3}, L_2) ≪ n ^ (-1/6)`. -/
theorem intendedDomain_theorem2_part2_witness :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let r : ℝ := 1 / 3
    1 < p ∧ p < q ∧ q ≤ 2 ∧
      1 / p.toReal - 1 / q.toReal < r ∧
      r < (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2) ∧
      -r < -(1 / 4 : ℝ) ∧
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
        C₁ * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          preabsoluteLinearWidth (CircleLp q) (sobolevClass r p q) n m ∧
        preabsoluteLinearWidth (CircleLp q) (sobolevClass r p q) n m ≤
          C₂ * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
  let p : ℝ≥0∞ := 3 / 2
  let q : ℝ≥0∞ := 2
  let r : ℝ := 1 / 3
  have hp1 : 1 < p := by
    dsimp [p]
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hpq : p < q := by
    dsimp [p, q]
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hq2 : q ≤ 2 := by dsimp [q]; norm_num
  have hp_real : p.toReal = 3 / 2 := by
    dsimp [p]; rw [ENNReal.toReal_div]; norm_num
  have hq_real : q.toReal = 2 := by dsimp [q]; norm_num
  have hlow : 1 / p.toReal - 1 / q.toReal < r := by rw [hp_real, hq_real]; dsimp [r]; norm_num
  have hhigh : r < (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2) := by
    rw [hp_real, hq_real]; dsimp [r]; norm_num
  have hp_fact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq_fact : Fact (1 ≤ q) := ⟨(hp1.trans hpq).le⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ :=
    @theorem2_part2_sobolevClass p q hp_fact hq_fact hp1 hpq hq2 r hlow
  have hexp1 : p.toReal / (2 * (p.toReal - 1)) * (-r + 1 / p.toReal - 1 / q.toReal) = -(1 / 4) := by
    rw [hp_real, hq_real]; dsimp [r]; norm_num
  have hexp2 : -r + 1 / p.toReal - 1 / q.toReal = -(1 / 6) := by
    rw [hp_real, hq_real]; dsimp [r]; norm_num
  have hgt := hexp1 ▸ smallSmoothness_exponent_gt_neg hp1 hpq hq2 hhigh
  refine ⟨hp1, hpq, hq2, hlow, hhigh, hgt, C₁, hC₁, C₂, hC₂, fun {n} hn m ↦ ?_⟩
  have hb := hbounds hn m
  rwa [hexp1, hexp2] at hb

/-- Intended-domain non-vacuity witness for Theorem 2 Part 3 (`p = 3/2`, `q = 2`, `r = 1`):
all hypotheses `1 < p < q ≤ 2` and `1/2 < r = 1` hold jointly, yielding
`n ^ (-1) ≪ Λ_{n,m}(W_{3/2}^1, L_2) ≪ n ^ (-5/6)`. -/
theorem intendedDomain_theorem2_part3_witness :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let r : ℝ := 1
    1 < p ∧ p < q ∧ q ≤ 2 ∧
      (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2) < r ∧
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
        C₁ * (n : ℝ) ^ (-1 : ℝ) ≤
          preabsoluteLinearWidth (CircleLp q) (sobolevClass r p q) n m ∧
        preabsoluteLinearWidth (CircleLp q) (sobolevClass r p q) n m ≤
          C₂ * (n : ℝ) ^ (-(5 / 6 : ℝ)) := by
  let p : ℝ≥0∞ := 3 / 2
  let q : ℝ≥0∞ := 2
  let r : ℝ := 1
  have hp1 : 1 < p := by
    dsimp [p]
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hpq : p < q := by
    dsimp [p, q]
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hq2 : q ≤ 2 := by dsimp [q]; norm_num
  have hp_real : p.toReal = 3 / 2 := by
    dsimp [p]; rw [ENNReal.toReal_div]; norm_num
  have hq_real : q.toReal = 2 := by dsimp [q]; norm_num
  have hr : (1 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal) / (1 / p.toReal - 1 / 2) < r := by
    rw [hp_real, hq_real]; dsimp [r]; norm_num
  have hp_fact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq_fact : Fact (1 ≤ q) := ⟨(hp1.trans hpq).le⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ :=
    @theorem2_part3_sobolevClass p q hp_fact hq_fact hp1 hpq hq2 r hr
  have hexp2 : -r + 1 / p.toReal - 1 / q.toReal = -(5 / 6) := by
    rw [hp_real, hq_real]; dsimp [r]; norm_num
  refine ⟨hp1, hpq, hq2, hr, C₁, hC₁, C₂, hC₂, fun {n} hn m ↦ ?_⟩
  have hb := hbounds hn m
  rwa [hexp2] at hb

end SmallAndFiniteSmoothness

end Papers.arxiv_2402_05475

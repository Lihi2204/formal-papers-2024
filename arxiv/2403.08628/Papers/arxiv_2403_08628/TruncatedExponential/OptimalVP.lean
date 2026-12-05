module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Barreto, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for truncated Gaussian and exponential random
   variables", arXiv:2403.08628, https://arxiv.org/abs/2403.08628. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2403_08628.TruncatedExponential.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Truncated Exponential Distribution: Optimal Variance Proxy

Formalizes the optimal sub-Gaussian variance proxy and failure of strict sub-Gaussianity for
truncated exponential distributions in `arXiv:2403.08628` (Section 3 and Appendix B) in Lean with
standard axioms: positivity of `P(ε)` and `K(ε)`, variance-proxy separation `σ² < c*`,
non-positivity of `G_{α,β,s_c}`, and the closed-form optimal variance proxy on finite and extended
intervals `(a, b)`.

## Main declarations

- `Papers.arxiv_2403_08628.expoEpsilonPoly`, `expoEpsilonPoly_pos`: positivity of `P(ε)`.
- `Papers.arxiv_2403_08628.expoK`, `expoK_pos`, `expoOptVP_sub_expoVar`,
  `expoVar_lt_expoOptVP`, `expoSInf_lt_sqrt_expoOptVP`: variance-proxy separation.
- `Papers.arxiv_2403_08628.expo_h_deriv_zero_optVP`, `expo_h_deriv_two_optVP`,
  `expo_h_deriv_three_one_optVP`, `expo_h_deriv_three_one_optVP_pos`, `expo_G_le_zero_optVP`:
  derivative signs and `expo_G α β √(expoOptVP α β) ≤ 0`.
- `Papers.arxiv_2403_08628.optimalVarianceProxy_id_truncatedExpMeasure_one_Ioo`,
  `not_isStrictlySubgaussian_id_truncatedExpMeasure_one_Ioo`,
  `optimalVarianceProxy_id_truncatedExpMeasure_Ioo`,
  `not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioo`,
  `optimalVarianceProxy_id_truncatedExpMeasure_Ioo_ereal`,
  `not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioo_ereal`: optimal variance proxies and
  non-strict sub-Gaussianity for standard, finite, and extended intervals `(a, b)`.

## Source correspondence

- `\label{Lemmaepsilon}`: `expoEpsilonPoly`, `expoEpsilonPoly_pos`.
- `\label{NotStrictlySubGaussian}`: `expoK`, `expoK_pos`, `expoOptVP_sub_expoVar`,
  `expoVar_lt_expoOptVP`, `expoSInf_lt_sqrt_expoOptVP`.
- `\label{thm:main_trunc_expo_standard}`, `\label{thm:main_trunc_expo}`:
  `optimalVarianceProxy_id_truncatedExpMeasure_*`,
  `not_isStrictlySubgaussian_id_truncatedExpMeasure_*`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2403_08628

/-! ### 0. Shared Real-Calculus Helpers -/

section CalculusHelpers

private lemma strictMonoOn_Ici_pos_of_deriv_pos {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0) (hf' : ∀ x > 0, 0 < f' x) :
    ∀ x > 0, 0 < f x := fun x hx ↦ by
  have hm : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
      fun y hy ↦ by rw [interior_Ici, mem_Ioi] at hy; rw [(hf y).deriv]; exact hf' y hy
  linarith [hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx.le hx]

private lemma quad_three_roots_absurd {A B C u₁ u₂ u₃ : ℝ} (hA : A ≠ 0) (h12 : u₁ < u₂)
    (h23 : u₂ < u₃) (hz1 : A * u₁ ^ 2 + B * u₁ + C = 0) (hz2 : A * u₂ ^ 2 + B * u₂ + C = 0)
    (hz3 : A * u₃ ^ 2 + B * u₃ + C = 0) : False := by
  have hd1 : A * (u₁ + u₂) + B = 0 := (mul_eq_zero.mp (by
    linarith [hz1, hz2] : (u₂ - u₁) * (A * (u₁ + u₂) + B) = 0)).resolve_left
    (sub_ne_zero.mpr h12.ne')
  have hd2 : A * (u₂ + u₃) + B = 0 := (mul_eq_zero.mp (by
    linarith [hz2, hz3] : (u₃ - u₂) * (A * (u₂ + u₃) + B) = 0)).resolve_left
    (sub_ne_zero.mpr h23.ne')
  exact (mul_eq_zero.mp (by linarith [hd1, hd2] : A * (u₃ - u₁) = 0)).elim hA
    (fun h ↦ sub_ne_zero.mpr (h12.trans h23).ne' h)

private lemma rolle_strict {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (ha : f a = 0) (hb : f b = 0) :
    ∃ c ∈ Ioo a b, f' c = 0 := by
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero hab
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (ha.trans hb.symm)
  exact ⟨c, hc, by rwa [(hf c).deriv] at hd⟩

/-- Intermediate value theorem for a continuous function with `f a < 0 < f b`. -/
lemma ivt_zero_of_neg_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f)
    (ha : f a < 0) (hb : 0 < f b) : ∃ c ∈ Ioo a b, f c = 0 :=
  intermediate_value_Ioo hab.le hf.continuousOn ⟨ha, hb⟩

/-- Intermediate value theorem for a continuous function with `f b < 0 < f a`. -/
lemma ivt_zero_of_pos_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f)
    (ha : 0 < f a) (hb : f b < 0) : ∃ c ∈ Ioo a b, f c = 0 := by
  obtain ⟨c, hc, hfc⟩ := ivt_zero_of_neg_pos hab hf.neg (neg_lt_zero.mpr ha) (neg_pos.mpr hb)
  exact ⟨c, hc, neg_eq_zero.mp hfc⟩

private lemma pos_on_convex_of_no_zero {f : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ} (hc : Convex ℝ s)
    (hf : Continuous f) (hx₀ : x₀ ∈ s) (hfx₀ : 0 < f x₀) (hnoz : ∀ x ∈ s, f x ≠ 0) :
    ∀ x ∈ s, 0 < f x := fun x hx ↦ by
  by_contra! hle; have hlt : f x < 0 := lt_of_le_of_ne hle (hnoz x hx)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hf.continuousOn (Icc_subset_uIcc ⟨hlt.le, hfx₀.le⟩)
  exact hnoz z (hc.ordConnected.uIcc_subset hx hx₀ hz) hz0

private lemma monotoneOn_split {f : ℝ → ℝ} {C : Set ℝ} (z : ℝ) (hz : z ∈ C)
    (h1 : MonotoneOn f (C ∩ Iic z)) (h2 : MonotoneOn f (C ∩ Ici z)) : MonotoneOn f C :=
  fun _ hx _ hy hxy ↦ (le_total _ z).elim (fun hyz ↦ h1 ⟨hx, hxy.trans hyz⟩ ⟨hy, hyz⟩ hxy)
    (fun hzy ↦ (le_total z _).elim (fun hzx ↦ h2 ⟨hx, hzx⟩ ⟨hy, hzy⟩ hxy)
      (fun hxz ↦ (h1 ⟨hx, hxz⟩ ⟨hz, le_rfl⟩ hxz).trans (h2 ⟨hz, le_rfl⟩ ⟨hy, hzy⟩ hzy)))

/-- Glues strict monotonicity across a split point `z ∈ C`. -/
lemma strictMonoOn_split {f : ℝ → ℝ} {C : Set ℝ} (z : ℝ) (hz : z ∈ C)
    (h1 : StrictMonoOn f (C ∩ Iic z)) (h2 : StrictMonoOn f (C ∩ Ici z)) : StrictMonoOn f C :=
  fun _ hx _ hy hxy ↦ (lt_or_ge _ z).elim (fun hyz ↦ h1 ⟨hx, (hxy.trans hyz).le⟩ ⟨hy, hyz.le⟩ hxy)
    (fun hzy ↦ (lt_or_ge _ z).elim
      (fun hxz ↦ (eq_or_lt_of_le hzy).elim
        (fun heq ↦ by subst heq; exact h1 ⟨hx, hxz.le⟩ ⟨hz, le_rfl⟩ hxy)
        (fun hzy' ↦ (h1 ⟨hx, hxz.le⟩ ⟨hz, le_rfl⟩ hxz).trans (h2 ⟨hz, le_rfl⟩ ⟨hy, hzy⟩ hzy')))
      (fun hzx ↦ h2 ⟨hx, hzx⟩ ⟨hy, hzy⟩ hxy))

/-- Strict monotonicity on a convex set from positive derivative except at one point `z`. -/
lemma strictMonoOn_of_deriv_pos_except {f f' : ℝ → ℝ} {C : Set ℝ} (hC : Convex ℝ C)
    (z : ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ interior C, x ≠ z → 0 < f' x) :
    StrictMonoOn f C := by
  have hno : ∀ {S : Set ℝ}, Convex ℝ S → (∀ x ∈ interior S, 0 < f' x) → StrictMonoOn f S :=
    fun hS hS' ↦ strictMonoOn_of_deriv_pos hS
      (continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt).continuousOn
      fun x hx ↦ by rw [(hf x).deriv]; exact hS' x hx
  by_cases hz : z ∈ interior C
  · refine strictMonoOn_split z (interior_subset hz)
      (hno (hC.inter (convex_Iic z)) fun x hx ↦ hpos x (interior_mono inter_subset_left hx)
        (by have := interior_mono inter_subset_right hx; rw [interior_Iic] at this; exact this.ne))
      (hno (hC.inter (convex_Ici z)) fun x hx ↦ hpos x (interior_mono inter_subset_left hx)
        (by have := interior_mono inter_subset_right hx; rw [interior_Ici] at this; exact this.ne'))
  · exact hno hC fun x hx ↦ hpos x hx (fun h ↦ hz (h ▸ hx))

/-- Strict antitonicity on a convex set from negative derivative except at one point `z`. -/
lemma strictAntiOn_of_deriv_neg_except {f f' : ℝ → ℝ} {C : Set ℝ} (hC : Convex ℝ C)
    (z : ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ interior C, x ≠ z → f' x < 0) :
    StrictAntiOn f C := fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp <|
  strictMonoOn_of_deriv_pos_except hC z (fun x ↦ (hf x).neg)
    (fun x hx hxz ↦ neg_pos.mpr (hneg x hx hxz)) hx hy hxy

/-- Strict positivity on `(a, c)` when `f` is strictly increasing on `[a, b]` and strictly
decreasing on `[b, c]` with nonnegative endpoint values. -/
lemma pos_of_mono_anti {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hm : StrictMonoOn f (Icc a b)) (ha : StrictAntiOn f (Icc b c))
    (hfa : 0 ≤ f a) (hfc : 0 ≤ f c) : ∀ x ∈ Ioo a c, 0 < f x := fun x hx ↦
  (le_total x b).elim (fun hxb ↦ hfa.trans_lt (hm ⟨le_rfl, hab⟩ ⟨hx.1.le, hxb⟩ hx.1))
    (fun hbx ↦ hfc.trans_lt (ha ⟨hbx, hx.2.le⟩ ⟨hbc, le_rfl⟩ hx.2))

/-- Strict negativity on `(a, c)` when `f` is strictly decreasing on `[a, b]` and strictly
increasing on `[b, c]` with nonpositive endpoint values. -/
lemma neg_of_anti_mono {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : StrictAntiOn f (Icc a b)) (hm : StrictMonoOn f (Icc b c))
    (hfa : f a ≤ 0) (hfc : f c ≤ 0) : ∀ x ∈ Ioo a c, f x < 0 := fun x hx ↦
  (le_total x b).elim (fun hxb ↦ (ha ⟨le_rfl, hab⟩ ⟨hx.1.le, hxb⟩ hx.1).trans_le hfa)
    (fun hbx ↦ (hm ⟨hbx, hx.2.le⟩ ⟨hbc, le_rfl⟩ hx.2).trans_le hfc)

/-- Nonnegativity on `[a, c]` when `f` increases on `[a, b]` and decreases on `[b, c]`. -/
lemma ge_zero_of_mono_anti {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hm : StrictMonoOn f (Icc a b)) (ha : StrictAntiOn f (Icc b c))
    (hfa : 0 ≤ f a) (hfc : 0 ≤ f c) : ∀ x ∈ Icc a c, 0 ≤ f x := fun x hx ↦
  (le_total x b).elim (fun hxb ↦ hfa.trans (hm.monotoneOn ⟨le_rfl, hab⟩ ⟨hx.1, hxb⟩ hx.1))
    (fun hbx ↦ hfc.trans (ha.antitoneOn ⟨hbx, hx.2⟩ ⟨hbc, le_rfl⟩ hx.2))

/-- Nonpositivity on `[a, c]` when `f` decreases on `[a, b]` and increases on `[b, c]`. -/
lemma le_zero_of_anti_mono {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : StrictAntiOn f (Icc a b)) (hm : StrictMonoOn f (Icc b c))
    (hfa : f a ≤ 0) (hfc : f c ≤ 0) : ∀ x ∈ Icc a c, f x ≤ 0 := fun x hx ↦
  (le_total x b).elim (fun hxb ↦ (ha.antitoneOn ⟨le_rfl, hab⟩ ⟨hx.1, hxb⟩ hx.1).trans hfa)
    (fun hbx ↦ (hm.monotoneOn ⟨hbx, hx.2⟩ ⟨hbc, le_rfl⟩ hx.2).trans hfc)

private lemma hasDerivAt_poly3_mul_exp (a b c d k ε : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (a * x ^ 3 + b * x ^ 2 + c * x + d) * exp (k * x))
      (((k * a) * ε ^ 3 + (3 * a + k * b) * ε ^ 2 + (2 * b + k * c) * ε + (c + k * d)) *
        exp (k * ε)) ε := by
  have hp : HasDerivAt (fun x : ℝ ↦ a * x ^ 3 + b * x ^ 2 + c * x + d)
      (3 * a * ε ^ 2 + 2 * b * ε + c) ε := by
    convert (((((hasDerivAt_pow 3 ε).const_mul a).fun_add
      ((hasDerivAt_pow 2 ε).const_mul b)).fun_add ((hasDerivAt_id' ε).const_mul c)).add_const d)
      using 1; ring
  have he : HasDerivAt (fun x : ℝ ↦ exp (k * x)) (k * exp (k * ε)) ε := by
    simpa [mul_comm] using ((hasDerivAt_id' ε).const_mul k).exp
  convert hp.fun_mul he using 1; ring

private lemma hasDerivAt_cubic_pair (a b c d p q r s ε : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (a * x ^ 3 + b * x ^ 2 + c * x + d) * exp (-x) +
        (p * x ^ 3 + q * x ^ 2 + r * x + s))
      (((-a) * ε ^ 3 + (3 * a - b) * ε ^ 2 + (2 * b - c) * ε + (c - d)) * exp (-ε) +
        (3 * p * ε ^ 2 + 2 * q * ε + r)) ε := by
  have h1 := hasDerivAt_poly3_mul_exp a b c d (-1) ε; simp only [neg_one_mul] at h1
  have h2 : HasDerivAt (fun x : ℝ ↦ p * x ^ 3 + q * x ^ 2 + r * x + s)
      (3 * p * ε ^ 2 + 2 * q * ε + r) ε := by
    convert (((((hasDerivAt_pow 3 ε).const_mul p).fun_add
      ((hasDerivAt_pow 2 ε).const_mul q)).fun_add ((hasDerivAt_id' ε).const_mul r)).add_const s)
      using 1; ring
  convert h1.fun_add h2 using 1

/-- Exponential ratio identities expressing `exp β`, `exp β - exp α`, and `exp α - exp β` in
terms of `exp α` and `exp (β - α)`. -/
lemma expo_exp_sub_ratio (α β : ℝ) :
    exp β = exp α * exp (β - α) ∧ exp β - exp α = exp α * (exp (β - α) - 1) ∧
      exp α - exp β = -exp α * (exp (β - α) - 1) := by
  have hb : exp β = exp α * exp (β - α) := by rw [← exp_add]; congr 1; ring
  exact ⟨hb, by rw [hb]; ring, by rw [hb]; ring⟩

end CalculusHelpers

/-! ### 1. Positivity of `P(ε)` (`Lemmaepsilon`) -/

section PositivityEpsilon

/-- Auxiliary exponential polynomial `P(ε) = 2 e^{3ε} - (ε³ + 6) e^{2ε} + (6 - ε³) e^ε - 2`. -/
noncomputable def expoEpsilonPoly (ε : ℝ) : ℝ :=
  2 * exp (3 * ε) - (ε ^ 3 + 6) * exp (2 * ε) + (6 - ε ^ 3) * exp ε - 2

/-- Definitional unfolding of `expoEpsilonPoly`. -/
theorem expoEpsilonPoly_def (ε : ℝ) :
    expoEpsilonPoly ε =
      2 * exp (3 * ε) - (ε ^ 3 + 6) * exp (2 * ε) + (6 - ε ^ 3) * exp ε - 2 := rfl

private noncomputable def expoQ (ε : ℝ) : ℝ :=
  (6 - 3 * ε ^ 2 - ε ^ 3) * exp (-2 * ε) - (12 + 3 * ε ^ 2 + 2 * ε ^ 3) * exp (-ε) + 6
private noncomputable def expoR (ε : ℝ) : ℝ :=
  (2 * ε ^ 3 + 3 * ε ^ 2 - 6 * ε - 12) * exp (-ε) + 2 * ε ^ 3 - 3 * ε ^ 2 - 6 * ε + 12
private noncomputable def expoR1 (ε : ℝ) : ℝ :=
  (-2 * ε ^ 3 + 3 * ε ^ 2 + 12 * ε + 6) * exp (-ε) + 6 * ε ^ 2 - 6 * ε - 6
private noncomputable def expoR2 (ε : ℝ) : ℝ :=
  (2 * ε ^ 3 - 9 * ε ^ 2 - 6 * ε + 6) * exp (-ε) + 12 * ε - 6
private noncomputable def expoR3 (ε : ℝ) : ℝ :=
  (-2 * ε ^ 3 + 15 * ε ^ 2 - 12 * ε - 12) * exp (-ε) + 12

private lemma expoR3_pos {ε : ℝ} (hε : 0 < ε) : 0 < expoR3 ε := by
  have hsum := Real.sum_le_exp_of_nonneg hε.le 4
  have hpoly : ∑ i ∈ Finset.range 4, ε ^ i / ↑(i.factorial) =
      1 + ε + ε ^ 2 / 2 + ε ^ 3 / 6 := by simp [Finset.sum_range_succ, Nat.factorial]
  rw [hpoly] at hsum
  have hid : exp ε * expoR3 ε = 12 * (exp ε - (1 + ε + ε ^ 2 / 2 + ε ^ 3 / 6)) + 21 * ε ^ 2 := by
    rw [expoR3, mul_add, mul_left_comm (exp ε) _ (exp (-ε)), ← exp_add, add_neg_cancel,
      exp_zero, mul_one]; ring
  exact pos_of_mul_pos_right (by rw [hid]; nlinarith [sq_pos_of_pos hε]) (exp_pos ε).le

/-- Strict positivity of `expoEpsilonPoly ε` for all `ε > 0`. -/
theorem expoEpsilonPoly_pos {ε : ℝ} (hε : 0 < ε) : 0 < expoEpsilonPoly ε := by
  have hdR2 : ∀ x, HasDerivAt expoR2 (expoR3 x) x := fun x ↦ by
    rw [show expoR2 = fun t ↦ (2 * t ^ 3 + (-9) * t ^ 2 + (-6) * t + 6) * exp (-t) +
        (0 * t ^ 3 + 0 * t ^ 2 + 12 * t + (-6)) by ext t; simp [expoR2]; ring_nf]
    convert hasDerivAt_cubic_pair 2 (-9) (-6) 6 0 0 12 (-6) x using 1; simp [expoR3]; ring_nf
  have hdR1 : ∀ x, HasDerivAt expoR1 (expoR2 x) x := fun x ↦ by
    rw [show expoR1 = fun t ↦ (-2 * t ^ 3 + 3 * t ^ 2 + 12 * t + 6) * exp (-t) +
        (0 * t ^ 3 + 6 * t ^ 2 + (-6) * t + (-6)) by ext t; simp [expoR1]; ring_nf]
    convert hasDerivAt_cubic_pair (-2) 3 12 6 0 6 (-6) (-6) x using 1; simp [expoR2]; ring_nf
  have hdR : ∀ x, HasDerivAt expoR (expoR1 x) x := fun x ↦ by
    rw [show expoR = fun t ↦ (2 * t ^ 3 + 3 * t ^ 2 + (-6) * t + (-12)) * exp (-t) +
        (2 * t ^ 3 + (-3) * t ^ 2 + (-6) * t + 12) by ext t; simp [expoR]; ring_nf]
    convert hasDerivAt_cubic_pair 2 3 (-6) (-12) 2 (-3) (-6) 12 x using 1; simp [expoR1]; ring_nf
  have hdQ : ∀ x, HasDerivAt expoQ (exp (-x) * expoR x) x := fun x ↦ by
    rw [show expoQ = fun t ↦ ((-1) * t ^ 3 + (-3) * t ^ 2 + 0 * t + 6) * exp (-2 * t) -
        (2 * t ^ 3 + 3 * t ^ 2 + 0 * t + 12) * exp (-1 * t) + 6 by ext t; simp [expoQ]; ring_nf]
    convert ((hasDerivAt_poly3_mul_exp (-1) (-3) 0 6 (-2) x).fun_sub
      (hasDerivAt_poly3_mul_exp 2 3 0 12 (-1) x)).add_const 6 using 1
    have h2 : exp (-2 * x) = exp (-x) * exp (-x) := by rw [← exp_add]; ring_nf
    have h1 : exp (-1 * x) = exp (-x) := by ring_nf
    simp only [expoR]; rw [h2, h1]; ring
  have hdP : ∀ x, HasDerivAt expoEpsilonPoly (exp (3 * x) * expoQ x) x := fun x ↦ by
    rw [show expoEpsilonPoly = fun t ↦ (0 * t ^ 3 + 0 * t ^ 2 + 0 * t + 2) * exp (3 * t) -
        (1 * t ^ 3 + 0 * t ^ 2 + 0 * t + 6) * exp (2 * t) +
        ((-1) * t ^ 3 + 0 * t ^ 2 + 0 * t + 6) * exp (1 * t) - 2 by
      ext t; simp [expoEpsilonPoly]; ring_nf]
    convert (((hasDerivAt_poly3_mul_exp 0 0 0 2 3 x).fun_sub
      (hasDerivAt_poly3_mul_exp 1 0 0 6 2 x)).fun_add
      (hasDerivAt_poly3_mul_exp (-1) 0 0 6 1 x)).sub_const 2 using 1
    have h2 : exp (3 * x) * exp (-2 * x) = exp x := by rw [← exp_add]; ring_nf
    have h1 : exp (3 * x) * exp (-x) = exp (2 * x) := by rw [← exp_add]; ring_nf
    have h1' : exp (1 * x) = exp x := by ring_nf
    simp only [expoQ]; rw [mul_add, mul_sub, mul_left_comm (exp (3 * x)) _ (exp (-2 * x)), h2,
      mul_left_comm (exp (3 * x)) _ (exp (-x)), h1, h1']; ring
  have hR2 := strictMonoOn_Ici_pos_of_deriv_pos hdR2 (by simp [expoR2]) fun x hx ↦ expoR3_pos hx
  have hR1 := strictMonoOn_Ici_pos_of_deriv_pos hdR1 (by simp [expoR1]) hR2
  have hR := strictMonoOn_Ici_pos_of_deriv_pos hdR (by simp [expoR]) hR1
  have hQ := strictMonoOn_Ici_pos_of_deriv_pos hdQ (by simp [expoQ]; norm_num)
    fun x hx ↦ mul_pos (exp_pos _) (hR x hx)
  exact strictMonoOn_Ici_pos_of_deriv_pos hdP (by simp [expoEpsilonPoly])
    (fun x hx ↦ mul_pos (exp_pos _) (hQ x hx)) ε hε

end PositivityEpsilon

/-! ### 2. Non-Strict Sub-Gaussianity (`NotStrictlySubGaussian`) -/

section NotStrictlySubgaussian

/-- Auxiliary function `K(ε) = (ε - 4) e^ε - (ε + 4) e^{-ε} + 2 ε² + 8`. -/
noncomputable def expoK (ε : ℝ) : ℝ :=
  (ε - 4) * exp ε - (ε + 4) * exp (-ε) + 2 * ε ^ 2 + 8

/-- Definitional unfolding of `expoK`. -/
theorem expoK_def (ε : ℝ) :
    expoK ε = (ε - 4) * exp ε - (ε + 4) * exp (-ε) + 2 * ε ^ 2 + 8 := rfl

private noncomputable def expoK1 (ε : ℝ) : ℝ := (ε - 3) * exp ε + (ε + 3) * exp (-ε) + 4 * ε
private noncomputable def expoK2 (ε : ℝ) : ℝ := (ε - 2) * exp ε - (ε + 2) * exp (-ε) + 4
private noncomputable def expoK3 (ε : ℝ) : ℝ := (ε - 1) * exp ε + (ε + 1) * exp (-ε)

/-- Positivity of `expoK ε` for all `ε > 0`. -/
theorem expoK_pos {ε : ℝ} (hε : 0 < ε) : 0 < expoK ε := by
  have aux : ∀ a b c d e f x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (t + a) * exp t + (b * t + c) * exp (-t) + (d * t ^ 2 + e * t + f))
        ((x + a + 1) * exp x + (-b * x + (b - c)) * exp (-x) + (2 * d * x + e)) x :=
    fun a b c d e f x ↦ by
      have h1 := ((hasDerivAt_id' x).add_const a).fun_mul (hasDerivAt_exp x)
      have h2 := (((hasDerivAt_id' x).const_mul b).add_const c).fun_mul
        (by simpa using (hasDerivAt_id' x).neg.exp :
          HasDerivAt (fun t : ℝ ↦ exp (-t)) (-exp (-x)) x)
      have h3 : HasDerivAt (fun t : ℝ ↦ d * t ^ 2 + e * t + f) (2 * d * x + e) x := by
        convert (((hasDerivAt_pow 2 x).const_mul d).fun_add
          ((hasDerivAt_id' x).const_mul e)).add_const f using 1; ring
      convert (h1.fun_add h2).fun_add h3 using 1; ring
  have hd3 : ∀ x, HasDerivAt expoK3 (x * (exp x - exp (-x))) x := fun x ↦ by
    rw [show expoK3 = fun t ↦ (t + (-1)) * exp t + (1 * t + 1) * exp (-t) +
        (0 * t ^ 2 + 0 * t + 0) by ext t; simp [expoK3]; ring]
    convert aux (-1) 1 1 0 0 0 x using 1; ring
  have hd2 : ∀ x, HasDerivAt expoK2 (expoK3 x) x := fun x ↦ by
    rw [show expoK2 = fun t ↦ (t + (-2)) * exp t + (-1 * t + (-2)) * exp (-t) +
        (0 * t ^ 2 + 0 * t + 4) by ext t; simp [expoK2]; ring]
    convert aux (-2) (-1) (-2) 0 0 4 x using 1; simp [expoK3]; ring
  have hd1 : ∀ x, HasDerivAt expoK1 (expoK2 x) x := fun x ↦ by
    rw [show expoK1 = fun t ↦ (t + (-3)) * exp t + (1 * t + 3) * exp (-t) +
        (0 * t ^ 2 + 4 * t + 0) by ext t; simp [expoK1]; ring]
    convert aux (-3) 1 3 0 4 0 x using 1; simp [expoK2]; ring
  have hd : ∀ x, HasDerivAt expoK (expoK1 x) x := fun x ↦ by
    rw [show expoK = fun t ↦ (t + (-4)) * exp t + (-1 * t + (-4)) * exp (-t) +
        (2 * t ^ 2 + 0 * t + 8) by ext t; simp [expoK]; ring]
    convert aux (-4) (-1) (-4) 2 0 8 x using 1; simp [expoK1]; ring
  have hK3 := strictMonoOn_Ici_pos_of_deriv_pos hd3 (by simp [expoK3])
    fun x hx ↦ mul_pos hx (sub_pos.mpr (exp_lt_exp.mpr (by linarith)))
  have hK2 := strictMonoOn_Ici_pos_of_deriv_pos hd2 (by simp [expoK2]; norm_num) hK3
  have hK1 := strictMonoOn_Ici_pos_of_deriv_pos hd1 (by simp [expoK1]) hK2
  exact strictMonoOn_Ici_pos_of_deriv_pos hd (by simp [expoK]; norm_num) hK1 ε hε

/-- Exact difference between `expoOptVP α β` and `expoVar α β` for `α < β`. -/
theorem expoOptVP_sub_expoVar {α β : ℝ} (hαβ : α < β) :
    expoOptVP α β - expoVar α β =
      exp (α + β) / (2 * (exp β - exp α) ^ 2) * expoK (β - α) := by
  rw [expoOptVP_def, expoVar_def, expoK_def]
  have hE1 : exp (β - α) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ)).ne'
  have hE : exp (β - α) ≠ 0 := exp_ne_zero _; have hA : exp α ≠ 0 := exp_ne_zero _
  rcases expo_exp_sub_ratio α β with ⟨hb, hBA, _⟩; rw [exp_neg, exp_add, hBA, hb]
  generalize exp α = A at hA ⊢; generalize exp (β - α) = E at hE1 hE ⊢; field_simp [hE1, hE, hA]
  ring

/-- For `α < β`, the truncated exponential variance is strictly smaller than `expoOptVP α β`. -/
theorem expoVar_lt_expoOptVP {α β : ℝ} (hαβ : α < β) : expoVar α β < expoOptVP α β := by
  rw [← sub_pos, expoOptVP_sub_expoVar hαβ]
  exact mul_pos (div_pos (exp_pos _)
    (mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (exp_lt_exp.mpr hαβ).ne'))))
    (expoK_pos (sub_pos.mpr hαβ))

/-- For `α < β`, `expoSInf α β < √(expoOptVP α β)`. -/
theorem expoSInf_lt_sqrt_expoOptVP {α β : ℝ} (hαβ : α < β) :
    expoSInf α β < √(expoOptVP α β) := by
  rw [expoSInf_def]; exact Real.sqrt_lt_sqrt (expoVar_pos hαβ).le (expoVar_lt_expoOptVP hαβ)

end NotStrictlySubgaussian

/-! ### 3. Critical-Point Variations & Optimal Variance Proxy (`thm:main_trunc_expo`) -/

section OptimalVarianceProxyProof

private noncomputable def expoM (ε : ℝ) : ℝ :=
  (ε ^ 2 - 6 * ε + 12) * exp ε - (ε ^ 2 + 6 * ε + 12)
private noncomputable def expoM1 (ε : ℝ) : ℝ := (ε ^ 2 - 4 * ε + 6) * exp ε - (2 * ε + 6)
private noncomputable def expoM2 (ε : ℝ) : ℝ := (ε ^ 2 - 2 * ε + 2) * exp ε - 2

private lemma expoM_pos {ε : ℝ} (hε : 0 < ε) : 0 < expoM ε := by
  have aux : ∀ a b p q r x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (t ^ 2 + a * t + b) * exp t - (p * t ^ 2 + q * t + r))
        ((x ^ 2 + (a + 2) * x + (a + b)) * exp x - (2 * p * x + q)) x := fun a b p q r x ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 + a * t + b) (2 * x + a) x := by
      convert ((hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id' x).const_mul a)).add_const b using 1
      ring
    have hq : HasDerivAt (fun t : ℝ ↦ p * t ^ 2 + q * t + r) (2 * p * x + q) x := by
      convert (((hasDerivAt_pow 2 x).const_mul p).fun_add
        ((hasDerivAt_id' x).const_mul q)).add_const r using 1; ring
    convert (hp.fun_mul (hasDerivAt_exp x)).fun_sub hq using 1; ring
  have hm2 : ∀ x, HasDerivAt expoM2 (x ^ 2 * exp x) x := fun x ↦ by
    rw [show expoM2 = fun t ↦ (t ^ 2 + (-2) * t + 2) * exp t - (0 * t ^ 2 + 0 * t + 2) by
      ext t; simp [expoM2]; ring]
    convert aux (-2) 2 0 0 2 x using 1; ring
  have hm1 : ∀ x, HasDerivAt expoM1 (expoM2 x) x := fun x ↦ by
    rw [show expoM1 = fun t ↦ (t ^ 2 + (-4) * t + 6) * exp t - (0 * t ^ 2 + 2 * t + 6) by
      ext t; simp [expoM1]; ring]
    convert aux (-4) 6 0 2 6 x using 1; simp [expoM2]; ring
  have hm : ∀ x, HasDerivAt expoM (expoM1 x) x := fun x ↦ by
    rw [show expoM = fun t ↦ (t ^ 2 + (-6) * t + 12) * exp t - (1 * t ^ 2 + 6 * t + 12) by
      ext t; simp [expoM]; ring]
    convert aux (-6) 12 1 6 12 x using 1; simp [expoM1]; ring
  have hM2 := strictMonoOn_Ici_pos_of_deriv_pos hm2 (by simp [expoM2])
    fun x hx ↦ mul_pos (sq_pos_of_pos hx) (exp_pos x)
  have hM1 := strictMonoOn_Ici_pos_of_deriv_pos hm1 (by simp [expoM1]) hM2
  exact strictMonoOn_Ici_pos_of_deriv_pos hm (by simp [expoM]) hM1 ε hε

/-- First derivative of `expo_h α β √(expoOptVP α β)` at `θ = 0` for `α < β`. -/
theorem expo_h_deriv_zero_optVP {α β : ℝ} (hαβ : α < β) :
    deriv (expo_h α β √(expoOptVP α β)) 0 = -1 / (2 * (exp (β - α) - 1)) * expoK (β - α) := by
  rw [(hasDerivAt_expo_h α β √(expoOptVP α β) 0).deriv,
    Real.sq_sqrt (expoOptVP_pos hαβ).le, expoOptVP_def, expoMean_eq_pos hαβ.ne, expoK_def]
  have hE1 : exp (β - α) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ)).ne'
  have hE : exp (β - α) ≠ 0 := exp_ne_zero _; have hA : exp α ≠ 0 := exp_ne_zero _
  rcases expo_exp_sub_ratio α β with ⟨hb, hBA, hAB⟩
  rw [show exp ((0 - 1) * (β - α)) = (exp (β - α))⁻¹ by rw [← exp_neg]; congr 1; ring,
    exp_neg, hBA, hAB, hb]
  generalize exp α = A at hA ⊢; generalize exp (β - α) = E at hE1 hE ⊢; field_simp [hE1, hE, hA]
  ring

private lemma expo_h_deriv_zero_optVP_neg {α β : ℝ} (hαβ : α < β) :
    deriv (expo_h α β √(expoOptVP α β)) 0 < 0 := by
  rw [expo_h_deriv_zero_optVP hαβ]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num)
    (mul_pos two_pos (sub_pos.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ)))))
    (expoK_pos (sub_pos.mpr hαβ))

/-- First derivative of `expo_h α β √(expoOptVP α β)` at `θ = 2` for `α < β`. -/
theorem expo_h_deriv_two_optVP {α β : ℝ} (hαβ : α < β) :
    deriv (expo_h α β √(expoOptVP α β)) 2 =
      -exp (β - α) / (2 * (exp (β - α) - 1)) * expoK (β - α) := by
  rw [(hasDerivAt_expo_h α β √(expoOptVP α β) 2).deriv,
    Real.sq_sqrt (expoOptVP_pos hαβ).le, expoOptVP_def, expoMean_eq_pos hαβ.ne, expoK_def]
  have hE1 : exp (β - α) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ)).ne'
  have hE : exp (β - α) ≠ 0 := exp_ne_zero _; have hA : exp α ≠ 0 := exp_ne_zero _
  rcases expo_exp_sub_ratio α β with ⟨hb, hBA, hAB⟩
  rw [show exp ((2 - 1) * (β - α)) = exp (β - α) by congr 1; ring, exp_neg, hBA, hAB, hb]
  generalize exp α = A at hA ⊢; generalize exp (β - α) = E at hE1 hE ⊢; field_simp [hE1, hE, hA]
  ring

private lemma expo_h_deriv_two_optVP_neg {α β : ℝ} (hαβ : α < β) :
    deriv (expo_h α β √(expoOptVP α β)) 2 < 0 := by
  rw [expo_h_deriv_two_optVP hαβ]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _))
    (mul_pos two_pos (sub_pos.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ)))))
    (expoK_pos (sub_pos.mpr hαβ))

/-- Third derivative of `expo_h α β √(expoOptVP α β)` at `θ = 1` for `α < β`. -/
theorem expo_h_deriv_three_one_optVP {α β : ℝ} (hαβ : α < β) :
    deriv^[3] (expo_h α β √(expoOptVP α β)) 1 =
      (β - α) * (((β - α) ^ 2 - 6 * (β - α) + 12) * exp (β - α) -
        ((β - α) ^ 2 + 6 * (β - α) + 12)) / (2 * (exp (β - α) - 1)) := by
  rw [expo_h_deriv_three, expo_P_def, expo_A_def, expo_B_def, expo_C_def,
    Real.sq_sqrt (expoOptVP_pos hαβ).le, expoOptVP_def, expoMean_eq_pos hαβ.ne]
  have hE1 : exp (β - α) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ)).ne'
  have hA : exp α ≠ 0 := exp_ne_zero _; rcases expo_exp_sub_ratio α β with ⟨hb, hBA, hAB⟩
  rw [show (1 - 1 : ℝ) * (β - α) = 0 by ring, exp_zero, hBA, hAB, hb]
  generalize exp α = A at hA ⊢; generalize exp (β - α) = E at hE1 ⊢; field_simp [hE1, hA]; ring

/-- Positivity of the third derivative of `expo_h α β √(expoOptVP α β)` at `θ = 1`. -/
theorem expo_h_deriv_three_one_optVP_pos {α β : ℝ} (hαβ : α < β) :
    0 < deriv^[3] (expo_h α β √(expoOptVP α β)) 1 := by
  rw [expo_h_deriv_three_one_optVP hαβ]
  exact div_pos (mul_pos (sub_pos.mpr hαβ) (by simpa [expoM] using expoM_pos (sub_pos.mpr hαβ)))
    (mul_pos two_pos (sub_pos.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hαβ))))

/-- `HasDerivAt` for `expo_h α β s` expressed in terms of `deriv (expo_h α β s)`. -/
lemma hh_deriv (α β s x : ℝ) : HasDerivAt (expo_h α β s) (deriv (expo_h α β s) x) x := by
  have hd := hasDerivAt_expo_h α β s x; rwa [← hd.deriv] at hd

/-- `HasDerivAt` for `deriv (expo_h α β s)` expressed in terms of `deriv (deriv (expo_h α β s))`. -/
lemma hh'_deriv (α β s x : ℝ) :
    HasDerivAt (deriv (expo_h α β s)) (deriv (deriv (expo_h α β s)) x) x := by
  have hd := hasDerivAt_deriv_expo_h α β s x; rwa [← hd.deriv] at hd

/-- Continuity of `expo_h α β s`. -/
lemma continuous_expo_h (α β s : ℝ) : Continuous (expo_h α β s) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_expo_h α β s θ).continuousAt

/-- Continuity of `deriv (expo_h α β s)`. -/
lemma continuous_deriv_expo_h (α β s : ℝ) : Continuous (deriv (expo_h α β s)) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_deriv_expo_h α β s θ).continuousAt

/-- Exact derivative formula for `deriv^[2] (expo_h α β s)` matching `deriv^[3] (expo_h α β s)`. -/
lemma hasDerivAt_deriv_two_expo_h (α β s θ : ℝ) :
    HasDerivAt (deriv^[2] (expo_h α β s)) (deriv^[3] (expo_h α β s) θ) θ := by
  change HasDerivAt (deriv (deriv (expo_h α β s))) (deriv^[3] (expo_h α β s) θ) θ
  have hderiv2_eq : deriv (deriv (expo_h α β s)) = fun t ↦
      (-(β - α) ^ 2 * s ^ 2 * t ^ 2 +
          ((β - α) * (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) -
            2 * (β - α) * s ^ 2) * t +
          (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β) +
            (β - α) * (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1)))) *
          exp ((t - 1) * (β - α)) + 2 * s ^ 2 :=
    funext fun t ↦ (hasDerivAt_deriv_expo_h α β s t).deriv
  have hhp : HasDerivAt (fun t : ℝ ↦
      (-(β - α) ^ 2 * s ^ 2 * t ^ 2 +
        ((β - α) * (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) -
          2 * (β - α) * s ^ 2) * t +
        (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β) +
          (β - α) * (s ^ 2 + β - expoMean α β + (β - α) * (expoMean α β - β - 1)))))
      (-2 * (β - α) ^ 2 * s ^ 2 * θ +
        ((β - α) * (-2 * s ^ 2 + (β - α) * (s ^ 2 + β - expoMean α β)) -
          2 * (β - α) * s ^ 2)) θ := by
    convert (((hasDerivAt_pow 2 θ).const_mul (-(β - α) ^ 2 * s ^ 2)).fun_add
      ((hasDerivAt_id' θ).const_mul _)).add_const _ using 1; ring
  have he : HasDerivAt (fun t : ℝ ↦ exp ((t - 1) * (β - α)))
      ((β - α) * exp ((θ - 1) * (β - α))) θ := by
    simpa [mul_comm] using (((hasDerivAt_id' θ).sub_const 1).mul_const (β - α)).exp
  have htot := (hhp.fun_mul he).add_const (2 * s ^ 2)
  rw [← hderiv2_eq] at htot; refine htot.congr_deriv ?_
  rw [expo_h_deriv_three, expo_P_def, expo_A_def, expo_B_def, expo_C_def]; ring

/-- Continuity of `deriv^[2] (expo_h α β s)`. -/
lemma continuous_deriv_two_expo_h (α β s : ℝ) : Continuous (deriv^[2] (expo_h α β s)) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_deriv_two_expo_h α β s θ).continuousAt

private lemma continuous_deriv_three_expo_h (α β s : ℝ) :
    Continuous (deriv^[3] (expo_h α β s)) := by
  rw [show deriv^[3] (expo_h α β s) =
      fun θ ↦ (β - α) * exp ((θ - 1) * (β - α)) * expo_P α β s θ from
    funext (expo_h_deriv_three α β s)]
  simp only [expo_P_def]; fun_prop

private lemma expo_G_differentiableAt (α β s θ : ℝ) : DifferentiableAt ℝ (expo_G α β s) θ :=
  (eq_or_ne θ 1).elim (fun h ↦ h ▸ (hasDerivAt_expo_G_one α β s).differentiableAt)
    (fun h ↦ (hasDerivAt_expo_G α β s h).differentiableAt)

private lemma expo_G_deriv_pos_factor (α β s : ℝ) {θ : ℝ} (hθ : θ ≠ 1) :
    0 < 1 / (θ - 1) ^ 2 * exp (α * θ + β) * exp (-s ^ 2 * θ ^ 2 / 2 - expoMean α β * θ) :=
  mul_pos (mul_pos (div_pos one_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hθ))) (exp_pos _))
    (exp_pos _)

private lemma expo_G_monotoneOn_sign {α β s : ℝ} (c : ℝ) {C : Set ℝ} (hC : Convex ℝ C)
    (hh : ∀ θ ∈ interior C, θ ≠ 1 → 0 ≤ c * expo_h α β s θ) :
    MonotoneOn (fun θ ↦ c * expo_G α β s θ) C := by
  have hno : ∀ {S : Set ℝ}, Convex ℝ S → (1 : ℝ) ∉ interior S →
      (∀ θ ∈ interior S, 0 ≤ c * expo_h α β s θ) →
      MonotoneOn (fun θ ↦ c * expo_G α β s θ) S := fun hS h1 hS' ↦
    monotoneOn_of_deriv_nonneg hS ((continuous_expo_G α β s).const_mul c).continuousOn
      (fun x _ ↦ ((expo_G_differentiableAt α β s x).const_mul c).differentiableWithinAt)
      fun x hx ↦ by
        have hx1 : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
        rw [((hasDerivAt_expo_G α β s hx1).const_mul c).deriv,
          show c * (1 / (x - 1) ^ 2 * exp (α * x + β) *
            exp (-s ^ 2 * x ^ 2 / 2 - expoMean α β * x) * expo_h α β s x) =
            (1 / (x - 1) ^ 2 * exp (α * x + β) *
              exp (-s ^ 2 * x ^ 2 / 2 - expoMean α β * x)) * (c * expo_h α β s x) by ring]
        exact mul_nonneg (expo_G_deriv_pos_factor α β s hx1).le (hS' x hx)
  by_cases h1 : (1 : ℝ) ∈ interior C
  · refine monotoneOn_split 1 (interior_subset h1)
      (hno (hC.inter (convex_Iic 1)) (fun h ↦ lt_irrefl _
        (by have := interior_mono inter_subset_right h; rw [interior_Iic] at this; exact this))
        fun θ hθ ↦ hh θ (interior_mono inter_subset_left hθ) (by
          have := interior_mono inter_subset_right hθ; rw [interior_Iic] at this; exact this.ne))
      (hno (hC.inter (convex_Ici 1)) (fun h ↦ lt_irrefl _
        (by have := interior_mono inter_subset_right h; rw [interior_Ici] at this; exact this))
        fun θ hθ ↦ hh θ (interior_mono inter_subset_left hθ) (by
          have := interior_mono inter_subset_right hθ; rw [interior_Ici] at this; exact this.ne'))
  · exact hno hC h1 fun θ hθ ↦ hh θ hθ (fun h ↦ h1 (h ▸ hθ))

/-- Monotonicity of `expo_G α β s` on a convex set where `0 ≤ expo_h α β s`. -/
lemma expo_G_monotoneOn_convex {α β s : ℝ} {C : Set ℝ} (hC : Convex ℝ C)
    (hh : ∀ θ ∈ interior C, θ ≠ 1 → 0 ≤ expo_h α β s θ) : MonotoneOn (expo_G α β s) C := by
  simpa using expo_G_monotoneOn_sign (α := α) (β := β) (s := s) 1 hC (by simpa using hh)

/-- Antitonicity of `expo_G α β s` on a convex set where `expo_h α β s ≤ 0`. -/
lemma expo_G_antitoneOn_convex {α β s : ℝ} {C : Set ℝ} (hC : Convex ℝ C)
    (hh : ∀ θ ∈ interior C, θ ≠ 1 → expo_h α β s θ ≤ 0) : AntitoneOn (expo_G α β s) C :=
  fun _ hx _ hy hxy ↦ by
    have hm := expo_G_monotoneOn_sign (α := α) (β := β) (s := s) (-1) hC
      fun θ hθ hθ1 ↦ by simpa using neg_nonneg.mpr (hh θ hθ hθ1)
    have := hm hx hy hxy; simp only [neg_one_mul] at this; linarith

private lemma expo_G_strictMonoOn_sign_except {α β s : ℝ} (c z : ℝ) {C : Set ℝ} (hC : Convex ℝ C)
    (hh : ∀ θ ∈ interior C, θ ≠ 1 → θ ≠ z → 0 < c * expo_h α β s θ) :
    StrictMonoOn (fun θ ↦ c * expo_G α β s θ) C := by
  have hno1 : ∀ {S : Set ℝ}, Convex ℝ S → (1 : ℝ) ∉ interior S →
      (∀ θ ∈ interior S, 0 < c * expo_h α β s θ) →
      StrictMonoOn (fun θ ↦ c * expo_G α β s θ) S := fun hS h1 hS' ↦
    strictMonoOn_of_deriv_pos hS ((continuous_expo_G α β s).const_mul c).continuousOn
      fun x hx ↦ by
        have hx1 : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
        rw [((hasDerivAt_expo_G α β s hx1).const_mul c).deriv,
          show c * (1 / (x - 1) ^ 2 * exp (α * x + β) *
            exp (-s ^ 2 * x ^ 2 / 2 - expoMean α β * x) * expo_h α β s x) =
            (1 / (x - 1) ^ 2 * exp (α * x + β) *
              exp (-s ^ 2 * x ^ 2 / 2 - expoMean α β * x)) * (c * expo_h α β s x) by ring]
        exact mul_pos (expo_G_deriv_pos_factor α β s hx1) (hS' x hx)
  have hno : ∀ {S : Set ℝ}, Convex ℝ S → (1 : ℝ) ∉ interior S →
      (∀ θ ∈ interior S, θ ≠ z → 0 < c * expo_h α β s θ) →
      StrictMonoOn (fun θ ↦ c * expo_G α β s θ) S := fun {S} hS h1 hS' ↦ by
    by_cases hz : z ∈ interior S
    · exact strictMonoOn_split z (interior_subset hz)
        (hno1 (hS.inter (convex_Iic z)) (fun h ↦ h1 (interior_mono inter_subset_left h))
          fun θ hθ ↦ hS' θ (interior_mono inter_subset_left hθ) (by
            have := interior_mono inter_subset_right hθ; rw [interior_Iic] at this; exact this.ne))
        (hno1 (hS.inter (convex_Ici z)) (fun h ↦ h1 (interior_mono inter_subset_left h))
          fun θ hθ ↦ hS' θ (interior_mono inter_subset_left hθ) (by
            have := interior_mono inter_subset_right hθ; rw [interior_Ici] at this; exact this.ne'))
    · exact hno1 hS h1 fun θ hθ ↦ hS' θ hθ (fun h ↦ hz (h ▸ hθ))
  by_cases h1 : (1 : ℝ) ∈ interior C
  · exact strictMonoOn_split 1 (interior_subset h1)
      (hno (hC.inter (convex_Iic 1)) (fun h ↦ lt_irrefl _
        (by have := interior_mono inter_subset_right h; rw [interior_Iic] at this; exact this))
        fun θ hθ hθz ↦ hh θ (interior_mono inter_subset_left hθ) (by
          have := interior_mono inter_subset_right hθ; rw [interior_Iic] at this; exact this.ne)
          hθz)
      (hno (hC.inter (convex_Ici 1)) (fun h ↦ lt_irrefl _
        (by have := interior_mono inter_subset_right h; rw [interior_Ici] at this; exact this))
        fun θ hθ hθz ↦ hh θ (interior_mono inter_subset_left hθ) (by
          have := interior_mono inter_subset_right hθ; rw [interior_Ici] at this; exact this.ne')
          hθz)
  · exact hno hC h1 fun θ hθ hθz ↦ hh θ hθ (fun h ↦ h1 (h ▸ hθ)) hθz

/-- Strict monotonicity of `expo_G α β s` on a convex set where `0 < expo_h α β s`. -/
lemma expo_G_strictMonoOn_convex {α β s : ℝ} {C : Set ℝ} (hC : Convex ℝ C)
    (hh : ∀ θ ∈ interior C, θ ≠ 1 → 0 < expo_h α β s θ) : StrictMonoOn (expo_G α β s) C := by
  simpa using expo_G_strictMonoOn_sign_except (α := α) (β := β) (s := s) 1 1 hC
    (fun θ hθ h1 _ ↦ by simpa using hh θ hθ h1)

/-- Strict antitonicity of `expo_G α β s` on a convex set where `expo_h α β s < 0` except at
one point `z`. -/
lemma expo_G_strictAntiOn_convex_except {α β s z : ℝ} {C : Set ℝ} (hC : Convex ℝ C)
    (hh : ∀ θ ∈ interior C, θ ≠ 1 → θ ≠ z → expo_h α β s θ < 0) :
    StrictAntiOn (expo_G α β s) C := fun _ hx _ hy hxy ↦ by
  have hm := expo_G_strictMonoOn_sign_except (α := α) (β := β) (s := s) (-1) z hC
    fun θ hθ h1 hz ↦ by simpa using neg_pos.mpr (hh θ hθ h1 hz)
  have := hm hx hy hxy; simp only [neg_one_mul] at this; linarith

/-- Existence of a positive local maximum `θ_c > 0` of `expo_G α β s` governing global
non-positivity from four alternating sign intervals of `expo_h α β s`. -/
lemma expo_G_secondLocalMax_of_h_sign {α β s c_mid θ_c : ℝ}
    (hc_pos : 0 < c_mid) (hc_lt : c_mid < θ_c)
    (h1 : ∀ θ < 0, 0 ≤ expo_h α β s θ) (h2 : ∀ θ ∈ Ioo 0 c_mid, θ ≠ 1 → expo_h α β s θ ≤ 0)
    (h3 : ∀ θ ∈ Ioo c_mid θ_c, θ ≠ 1 → 0 ≤ expo_h α β s θ)
    (h4 : ∀ θ > θ_c, θ ≠ 1 → expo_h α β s θ ≤ 0) :
    IsLocalMax (expo_G α β s) θ_c ∧
      ((∀ θ : ℝ, expo_G α β s θ ≤ 0) ↔ expo_G α β s θ_c ≤ 0) := by
  have hG1 := expo_G_monotoneOn_convex (α := α) (β := β) (s := s) (convex_Iic 0)
    fun θ hθ _ ↦ by rw [interior_Iic] at hθ; exact h1 θ hθ
  have hG2 := expo_G_antitoneOn_convex (α := α) (β := β) (s := s) (convex_Icc 0 c_mid)
    fun θ hθ h1' ↦ by rw [interior_Icc] at hθ; exact h2 θ hθ h1'
  have hG3 := expo_G_monotoneOn_convex (α := α) (β := β) (s := s) (convex_Icc c_mid θ_c)
    fun θ hθ h1' ↦ by rw [interior_Icc] at hθ; exact h3 θ hθ h1'
  have hG4 := expo_G_antitoneOn_convex (α := α) (β := β) (s := s) (convex_Ici θ_c)
    fun θ hθ h1' ↦ by rw [interior_Ici] at hθ; exact h4 θ hθ h1'
  have hmax_Ici : ∀ θ ∈ Ici c_mid, expo_G α β s θ ≤ expo_G α β s θ_c := fun θ hθ ↦
    (le_or_gt θ θ_c).elim (fun hle ↦ hG3 ⟨hθ, hle⟩ ⟨hc_lt.le, le_rfl⟩ hle)
      (fun hgt ↦ hG4 le_rfl hgt.le hgt.le)
  refine ⟨Eventually.mono (Ici_mem_nhds hc_lt) hmax_Ici, ⟨fun hall ↦ hall θ_c, fun hθc θ ↦ ?_⟩⟩
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · rw [← expo_G_zero α β s]; exact hG1 hθ0 le_rfl hθ0
  · rcases le_or_gt θ c_mid with hθc' | hcθ
    · rw [← expo_G_zero α β s]; exact hG2 ⟨le_rfl, hc_pos.le⟩ ⟨hθ0.le, hθc'⟩ hθ0.le
    · exact (hmax_Ici θ hcθ.le).trans hθc

/-- Non-positivity of `expo_G α β √(expoOptVP α β)` everywhere on `ℝ` for `α < β`. -/
theorem expo_G_le_zero_optVP {α β : ℝ} (hαβ : α < β) (θ : ℝ) :
    expo_G α β √(expoOptVP α β) θ ≤ 0 := by
  let s_c : ℝ := √(expoOptVP α β); let h := expo_h α β s_c; let h' := deriv h
  let h'' := deriv h'; let h''' := deriv h''
  have hs_pos : 0 < s_c := Real.sqrt_pos.mpr (expoOptVP_pos hαβ)
  have hh''_deriv : ∀ x, HasDerivAt h'' (h''' x) x := hasDerivAt_deriv_two_expo_h α β s_c
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_Ioo_pos (1 : ℝ) |>.mem_iff.mp
    ((continuous_deriv_three_expo_h α β s_c).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (expo_h_deriv_three_one_optVP_pos hαβ)))
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have h''_mono : StrictMonoOn h'' (Icc (1 - δ) (1 + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_deriv_two_expo_h α β s_c).continuousOn
      fun x hx ↦ by
        rw [(hh''_deriv x).deriv]; have hx' := interior_subset hx
        exact hsub ⟨by linarith [hx'.1, min_le_left (ε / 2) (1 / 2)],
          by linarith [hx'.2, min_le_left (ε / 2) (1 / 2)]⟩
  have h''1 : h'' 1 = 0 := expo_h_deriv_two_one_optVP hαβ
  have h'_dec : StrictAntiOn h' (Icc (1 - δ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_deriv_expo_h α β s_c).continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hh'_deriv α β s_c x).deriv, ← h''1]
        exact h''_mono ⟨hx.1.le, hx.2.le.trans (by linarith)⟩ ⟨by linarith, by linarith⟩ hx.2
  have h'_inc : StrictMonoOn h' (Icc 1 (1 + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_deriv_expo_h α β s_c).continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hh'_deriv α β s_c x).deriv, ← h''1]
        exact h''_mono ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], hx.2.le⟩ hx.1
  have h'1 : h' 1 = 0 := expo_h_deriv_one α β s_c
  have h'_left_pos : 0 < h' (1 - δ) := by
    have := h'_dec ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 1 - δ < 1); linarith
  have h'_right_pos : 0 < h' (1 + δ) := by
    have := h'_inc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 1 < 1 + δ); linarith
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := ivt_zero_of_neg_pos (by linarith : (0 : ℝ) < 1 - δ)
    (continuous_deriv_expo_h α β s_c) (expo_h_deriv_zero_optVP_neg hαβ) h'_left_pos
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := ivt_zero_of_pos_neg (by linarith : 1 + δ < 2)
    (continuous_deriv_expo_h α β s_c) h'_right_pos (expo_h_deriv_two_optVP_neg hαβ)
  have hs₁_lt1 : s₁ < 1 := by linarith [hs₁.2]
  have hs₂_gt1 : 1 < s₂ := by linarith [hs₂.1]
  obtain ⟨r₁, hr₁, hr₁_eq⟩ := rolle_strict hs₁_lt1 (hh'_deriv α β s_c) hs₁_eq h'1
  obtain ⟨r₂, hr₂, hr₂_eq⟩ := rolle_strict hs₂_gt1 (hh'_deriv α β s_c) h'1 hs₂_eq
  have h''_at_most_three : ∀ a b c d : ℝ, a < b → b < c → c < d →
      h'' a = 0 → h'' b = 0 → h'' c = 0 → h'' d = 0 → False :=
    fun a b c d hab hbc hcd ha hb hc hd ↦ by
    obtain ⟨u₁, hu₁, e1⟩ := rolle_strict hab hh''_deriv ha hb
    obtain ⟨u₂, hu₂, e2⟩ := rolle_strict hbc hh''_deriv hb hc
    obtain ⟨u₃, hu₃, e3⟩ := rolle_strict hcd hh''_deriv hc hd
    have hP : ∀ u, h''' u = 0 →
        expo_A α β s_c * u ^ 2 + expo_B α β s_c * u + expo_C α β s_c = 0 := fun u hu ↦ by
      change deriv^[3] (expo_h α β s_c) u = 0 at hu
      rw [expo_h_deriv_three] at hu; rw [← expo_P_def]
      exact (mul_eq_zero.mp hu).resolve_left
        (mul_ne_zero (sub_ne_zero.mpr hαβ.ne') (exp_ne_zero _))
    have hA_ne : expo_A α β s_c ≠ 0 := by
      rw [expo_A_def]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hs_pos.ne'))
        (pow_ne_zero 2 (sub_ne_zero.mpr hαβ.ne'))
    exact quad_three_roots_absurd hA_ne (hu₁.2.trans hu₂.1) (hu₂.2.trans hu₃.1)
      (hP u₁ e1) (hP u₂ e2) (hP u₃ e3)
  have h'_only_three : ∀ x : ℝ, h' x = 0 → x = s₁ ∨ x = 1 ∨ x = s₂ := by
    intro x hx; by_contra! hne; rcases hne with ⟨hxs₁, hx1, hxs₂⟩
    rcases lt_or_gt_of_ne hxs₁ with hlt | hgt
    · obtain ⟨r₀, hr₀, e0⟩ := rolle_strict hlt (hh'_deriv α β s_c) hx hs₁_eq
      exact h''_at_most_three r₀ r₁ 1 r₂ (hr₀.2.trans hr₁.1) hr₁.2 hr₂.1 e0 hr₁_eq h''1 hr₂_eq
    · rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
      · obtain ⟨r₀₁, hr₀₁, e1⟩ := rolle_strict hgt (hh'_deriv α β s_c) hs₁_eq hx
        obtain ⟨r₀₂, hr₀₂, e2⟩ := rolle_strict hlt1 (hh'_deriv α β s_c) hx h'1
        exact h''_at_most_three r₀₁ r₀₂ 1 r₂ (hr₀₁.2.trans hr₀₂.1) hr₀₂.2 hr₂.1 e1 e2 h''1 hr₂_eq
      · rcases lt_or_gt_of_ne hxs₂ with hlt2 | hgt2
        · obtain ⟨r₀₁, hr₀₁, e1⟩ := rolle_strict hgt1 (hh'_deriv α β s_c) h'1 hx
          obtain ⟨r₀₂, hr₀₂, e2⟩ := rolle_strict hlt2 (hh'_deriv α β s_c) hx hs₂_eq
          exact h''_at_most_three r₁ 1 r₀₁ r₀₂ hr₁.2 hr₀₁.1 (hr₀₁.2.trans hr₀₂.1)
            hr₁_eq h''1 e1 e2
        · obtain ⟨r₃, hr₃, e3⟩ := rolle_strict hgt2 (hh'_deriv α β s_c) hs₂_eq hx
          exact h''_at_most_three r₁ 1 r₂ r₃ hr₁.2 hr₂.1 (hr₂.2.trans hr₃.1) hr₁_eq h''1 hr₂_eq e3
  have h'_neg_left : ∀ x < s₁, h' x < 0 := fun x hx ↦ neg_pos.mp <|
    pos_on_convex_of_no_zero (convex_Iio s₁) (continuous_deriv_expo_h α β s_c).neg hs₁.1
      (neg_pos.mpr (expo_h_deriv_zero_optVP_neg hαβ)) (fun y hy heq ↦ by
        rcases h'_only_three y (neg_eq_zero.mp heq) with rfl | rfl | rfl <;>
          linarith [mem_Iio.mp hy, hs₁_lt1, hs₂_gt1]) x hx
  have h'_pos_left : ∀ x ∈ Ioo s₁ 1, 0 < h' x :=
    pos_on_convex_of_no_zero (convex_Ioo s₁ 1) (continuous_deriv_expo_h α β s_c)
      ⟨hs₁.2, by linarith⟩ h'_left_pos
      fun x hx heq ↦ by rcases h'_only_three x heq with rfl | rfl | rfl <;> linarith [hx.1, hx.2]
  have h'_pos_right : ∀ x ∈ Ioo 1 s₂, 0 < h' x :=
    pos_on_convex_of_no_zero (convex_Ioo 1 s₂) (continuous_deriv_expo_h α β s_c)
      ⟨by linarith, hs₂.1⟩ h'_right_pos
      fun x hx heq ↦ by rcases h'_only_three x heq with rfl | rfl | rfl <;> linarith [hx.1, hx.2]
  have h'_neg_right : ∀ x > s₂, h' x < 0 := fun x hx ↦ neg_pos.mp <|
    pos_on_convex_of_no_zero (convex_Ioi s₂) (continuous_deriv_expo_h α β s_c).neg hs₂.2
      (neg_pos.mpr (expo_h_deriv_two_optVP_neg hαβ)) (fun y hy heq ↦ by
        rcases h'_only_three y (neg_eq_zero.mp heq) with rfl | rfl | rfl <;>
          linarith [mem_Ioi.mp hy, hs₁_lt1, hs₂_gt1]) x hx
  have hh_anti_left := strictAntiOn_of_deriv_neg_except (convex_Iic s₁) s₁ (hh_deriv α β s_c)
    fun x hx _ ↦ by rw [interior_Iic] at hx; exact h'_neg_left x hx
  have hh_mono_mid := strictMonoOn_of_deriv_pos_except (convex_Icc s₁ s₂) 1 (hh_deriv α β s_c)
    fun x hx hx1 ↦ by
      rw [interior_Icc] at hx
      exact (lt_or_gt_of_ne hx1).elim (fun h ↦ h'_pos_left x ⟨hx.1, h⟩)
        (fun h ↦ h'_pos_right x ⟨h, hx.2⟩)
  have hh_anti_right := strictAntiOn_of_deriv_neg_except (convex_Ici s₂) s₂ (hh_deriv α β s_c)
    fun x hx _ ↦ by rw [interior_Ici] at hx; exact h'_neg_right x hx
  have hh0 : h 0 = 0 := expo_h_zero hαβ.ne s_c
  have hh1 : h 1 = 0 := expo_h_one α β s_c; have hh2 : h 2 = 0 := expo_h_two_optVP hαβ
  exact (expo_G_secondLocalMax_of_h_sign (s := s_c) zero_lt_one one_lt_two
    (fun t ht ↦ by linarith [hh_anti_left (ht.le.trans hs₁.1.le) hs₁.1.le ht, hh0])
    (fun t ht _ ↦ le_zero_of_anti_mono hs₁.1.le hs₁_lt1.le (hh_anti_left.mono Icc_subset_Iic_self)
      (hh_mono_mid.mono (Icc_subset_Icc_right hs₂_gt1.le)) hh0.le hh1.le t ⟨ht.1.le, ht.2.le⟩)
    (fun t ht _ ↦ ge_zero_of_mono_anti hs₂_gt1.le hs₂.2.le
      (hh_mono_mid.mono (Icc_subset_Icc_left hs₁_lt1.le)) (hh_anti_right.mono Icc_subset_Ici_self)
      hh1.ge hh2.ge t ⟨ht.1.le, ht.2.le⟩)
    (fun t ht _ ↦ by linarith [hh_anti_right hs₂.2.le (hs₂.2.le.trans ht.le) ht, hh2])).2.mpr
    (expo_G_two_optVP hαβ).le θ

/-- Optimal sub-Gaussian variance proxy of the standard exponential distribution truncated to
`(α, β)` for `0 ≤ α < β`. -/
theorem optimalVarianceProxy_id_truncatedExpMeasure_one_Ioo {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) :
    optimalVarianceProxy id (truncatedExpMeasure 1 (Ioo α β)) = ENNReal.ofReal (expoOptVP α β) := by
  let μ := truncatedExpMeasure 1 (Ioo α β)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_truncatedExpMeasure_Ioo one_pos hα hαβ
  have hopt_pos : 0 < expoOptVP α β := expoOptVP_pos hαβ
  let c₀ : ℝ≥0 := ⟨expoOptVP α β, hopt_pos.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hopt_pos.le]
  refine optimalVarianceProxy_eq_of_isLeast (c₀ := c₀) ?_ ?_
  · have hsg := (expo_G_le_zero_iff_hasSubgaussianMGF hα hαβ).mp (expo_G_le_zero_optVP hαβ)
    have hc₀ : (⟨(√(expoOptVP α β)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = c₀ := by
      ext; exact Real.sq_sqrt hopt_pos.le
    rw [hc₀] at hsg; simpa [id_eq, expoMean_eq_integral hα hαβ] using hsg
  · intro c hc; have hmgf := hc.mgf_le 2
    have hm : ∫ y, y ∂μ = expoMean α β := (expoMean_eq_integral hα hαβ).symm
    have hmgf_eq : mgf (fun ω ↦ id ω - ∫ y, id y ∂μ) μ 2 =
        mgf id μ 2 * exp (-2 * expoMean α β) := by
      simpa [hm, sub_eq_add_neg, id_eq, mul_neg, neg_mul] using
        mgf_add_const (X := id) (μ := μ) (t := (2 : ℝ)) (-expoMean α β)
    have hg2 : expo_g α β √(expoOptVP α β) 2 = 0 := expo_g_two_optVP hα hαβ
    rw [expo_g_def, Real.sq_sqrt hopt_pos.le, sub_eq_zero] at hg2
    rw [hmgf_eq, hg2, exp_le_exp] at hmgf; exact_mod_cast (by linarith : expoOptVP α β ≤ (c : ℝ))

/-- No standard exponential distribution truncated to `(α, β)` (`0 ≤ α < β`) is strictly
sub-Gaussian. -/
theorem not_isStrictlySubgaussian_id_truncatedExpMeasure_one_Ioo {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) :
    ¬ IsStrictlySubgaussian id (truncatedExpMeasure 1 (Ioo α β)) := by
  intro hstrict; have heq := hstrict.eq
  rw [optimalVarianceProxy_id_truncatedExpMeasure_one_Ioo hα hαβ,
    ← expoVar_eq_variance hα hαβ] at heq
  exact (expoVar_lt_expoOptVP hαβ).ne'
    ((ENNReal.ofReal_eq_ofReal_iff (expoOptVP_pos hαβ).le (expoVar_pos hαβ).le).mp heq)

/-- Optimal sub-Gaussian variance proxy of an exponential distribution of rate `r > 0` truncated to
`(a, b)` for `0 ≤ a < b`. -/
theorem optimalVarianceProxy_id_truncatedExpMeasure_Ioo {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    optimalVarianceProxy id (truncatedExpMeasure r (Ioo a b)) =
      ENNReal.ofReal ((b - a) * (exp (r * b) + exp (r * a)) /
        (2 * r * (exp (r * b) - exp (r * a))) - 1 / r ^ 2) := by
  have hsc := optimalVarianceProxy_id_truncatedExpMeasure_Ioo_scaling hr ha hab
  rw [optimalVarianceProxy_id_truncatedExpMeasure_one_Ioo (mul_nonneg hr.le ha)
    (mul_lt_mul_of_pos_left hab hr)] at hsc
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hmul : ENNReal.ofReal (r ^ 2)⁻¹ *
      (ENNReal.ofReal (r ^ 2) * optimalVarianceProxy id (truncatedExpMeasure r (Ioo a b))) =
      ENNReal.ofReal (r ^ 2)⁻¹ * ENNReal.ofReal (expoOptVP (r * a) (r * b)) :=
    congrArg (ENNReal.ofReal (r ^ 2)⁻¹ * ·) hsc
  have hinv : ENNReal.ofReal (r ^ 2)⁻¹ * ENNReal.ofReal (r ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr2.le), inv_mul_cancel₀ hr2.ne', ENNReal.ofReal_one]
  rw [← mul_assoc, hinv, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr2.le)] at hmul
  rw [hmul]; congr 1; rw [expoOptVP_def]
  have hne : exp (r * b) - exp (r * a) ≠ 0 :=
    sub_ne_zero.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hr)).ne'
  field_simp [hr.ne', hne]; ring

/-- No exponential distribution of rate `r > 0` truncated to `(a, b)` (`0 ≤ a < b`) is strictly
sub-Gaussian. -/
theorem not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioo {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    ¬ IsStrictlySubgaussian id (truncatedExpMeasure r (Ioo a b)) := by
  rw [isStrictlySubgaussian_id_truncatedExpMeasure_Ioo_iff_scaling hr ha hab]
  exact not_isStrictlySubgaussian_id_truncatedExpMeasure_one_Ioo (mul_nonneg hr.le ha)
    (mul_lt_mul_of_pos_left hab hr)

/-- Extended-interval optimal variance proxy summary for `truncatedExpMeasure r` on `(a, b)` with
`0 ≤ a` and `(a : EReal) < b` (`b` finite or `⊤`). -/
theorem optimalVarianceProxy_id_truncatedExpMeasure_Ioo_ereal {r a : ℝ} {b : EReal}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : (a : EReal) < b) :
    optimalVarianceProxy id
        (truncatedExpMeasure r (Real.toEReal ⁻¹' Set.Ioo (a : EReal) b)) =
      EReal.rec ⊤ (fun b₀ : ℝ ↦ ENNReal.ofReal
        ((b₀ - a) * (exp (r * b₀) + exp (r * a)) /
          (2 * r * (exp (r * b₀) - exp (r * a))) - 1 / r ^ 2)) ⊤ b := by
  induction b with
  | bot => exact False.elim (not_lt_bot hab)
  | coe b₀ =>
    rw [show Real.toEReal ⁻¹' Set.Ioo (a : EReal) (b₀ : EReal) = Ioo a b₀ by ext x; simp]
    exact optimalVarianceProxy_id_truncatedExpMeasure_Ioo hr ha (EReal.coe_lt_coe_iff.mp hab)
  | top =>
    rw [show Real.toEReal ⁻¹' Set.Ioo (a : EReal) ⊤ = Ioi a by ext x; simp]
    exact optimalVarianceProxy_id_truncatedExpMeasure_Ioi hr ha

/-- Extended-interval non-strict sub-Gaussianity for `truncatedExpMeasure r` on `(a, b)` with
`0 ≤ a` and `(a : EReal) < b` (`b` finite or `⊤`). -/
theorem not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioo_ereal {r a : ℝ} {b : EReal}
    (hr : 0 < r) (ha : 0 ≤ a) (hab : (a : EReal) < b) :
    ¬ IsStrictlySubgaussian id
        (truncatedExpMeasure r (Real.toEReal ⁻¹' Set.Ioo (a : EReal) b)) := by
  induction b with
  | bot => exact False.elim (not_lt_bot hab)
  | coe b₀ =>
    rw [show Real.toEReal ⁻¹' Set.Ioo (a : EReal) (b₀ : EReal) = Ioo a b₀ by ext x; simp]
    exact not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioo hr ha (EReal.coe_lt_coe_iff.mp hab)
  | top =>
    rw [show Real.toEReal ⁻¹' Set.Ioo (a : EReal) ⊤ = Ioi a by ext x; simp]
    exact not_isStrictlySubgaussian_id_truncatedExpMeasure_Ioi hr ha

end OptimalVarianceProxyProof

end Papers.arxiv_2403_08628

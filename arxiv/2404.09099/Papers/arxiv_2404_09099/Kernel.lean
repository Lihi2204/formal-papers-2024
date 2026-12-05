module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuo Aoki, Vincent Giovangigli, François
   Golse, Shingo Kosuge, "The Physisorbate-Layer Problem Arising in Kinetic Theory of
   Gas-Surface Interaction", arXiv:2404.09099v1, https://arxiv.org/abs/2404.09099v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09099.Attenuation

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Kernels and Iteration Scheme for the Physisorbate-Layer Problem

This module defines the trapped-orbit denominator `θDenom`, the non-negative integral kernels
`Kplus` and `Kminus` (eqs. (41a)–(41b), expressed via eq. (35)), the one-step integral operators
`FplusStep`, `FminusStep`, and `densityOf`, and the monotone iteration sequences `nIter`,
`FplusIter`, and `FminusIter` (Sections 2.5 and 3.3.1–3.3.3 of arXiv:2404.09099).

## Main declarations

- `θDenom`, `θDenom_pos`: denominator `θ(ζ_b(ε), ζ_a(ε); ε) - θ(ζ_a(ε), ζ_b(ε); ε)` for trapped
  orbits (`W_min < ε < 0`).
- `Kplus`, `Kminus`: explicit integral kernels (eqs. (41a)–(41b)) with closed turning-point
  conditions.
- `Kplus_nonneg`, `Kminus_nonneg`, `integrableOn_Kplus`, `integrableOn_Kminus`: non-negativity
  and integrability on `(0, ∞)`.
- `integral_Kplus_of_pos`, `integral_Kplus_of_neg`, `integral_Kminus_of_pos`,
  `integral_Kminus_of_neg`, `integral_Kplus_eq`, `integral_Kminus_eq`: kernel normalization
  identities (eqs. (42)–(43)).
- `Kplus_at_ζa_eq_Kminus_at_ζa`, `Kminus_at_ζb_eq_Kplus_at_ζb`: turning-point kernel symmetry.
- `FplusStep`, `FminusStep`, `densityOf`, `nIter`, `FplusIter`, `FminusIter`: one-step operators
  and Picard-type iteration scheme (eqs. (30)–(31), (40a)–(40b)).
- `FplusStep_at_ζa`, `FminusStep_at_ζb`, `FplusStep_mild_eq`, `FminusStep_mild_pos_eq`,
  `FminusStep_mild_neg_eq`: turning-point continuity (28a)–(28b) and mild equations (31a)–(31b).
- `measurable_Kplus_uncurry`, `measurable_Kminus_uncurry`, `measurable_FplusStep`,
  `measurable_FminusStep`, `measurable_densityOf`, `measurable_nIter`, `measurable_FplusIter`,
  `measurable_FminusIter`: joint measurability of kernels, one-step operators, and iterates.
-/

public section

namespace Papers.arxiv_2404_09099

open MeasureTheory Set Filter Topology Real

/-! ### Trapped-orbit denominator and integral kernels -/

/-- Denominator `θ(ζ_b(ε), ζ_a(ε); ε) - θ(ζ_a(ε), ζ_b(ε); ε)` appearing in the trapped-orbit
formulas for `W_min < ε < 0` (Section 3.3.1). -/
noncomputable def θDenom (P : Potential) (R : RelaxationTime) (ε : ℝ) : ℝ :=
  θ P R (P.ζb ε) (P.ζa ε) ε - θ P R (P.ζa ε) (P.ζb ε) ε

lemma θDenom_def (P : Potential) (R : RelaxationTime) (ε : ℝ) :
    θDenom P R ε = θ P R (P.ζb ε) (P.ζa ε) ε - θ P R (P.ζa ε) (P.ζb ε) ε := by
  rw [θDenom]

/-- Strict positivity of `θDenom` for trapped energies `W_min < ε < 0`. -/
lemma θDenom_pos (P : Potential) (R : RelaxationTime) {ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    0 < θDenom P R ε := by
  rw [θDenom_def]
  have hlt := P.ζa_lt_ζb hε_lo hε_hi
  linarith [θ_lt_one_of_neg P R hε_lo hε_hi le_rfl le_rfl hlt,
    θ_gt_one_of_neg P R hε_lo hε_hi le_rfl le_rfl hlt]

/-- Outgoing integral kernel `K_+(ζ, s, ε)` from eq. (41a), rewritten via eq. (35) and defined
with closed turning-point conditions `ζ_a(ε) ≤ ζ` (and `ζ ≤ ζ_b(ε)` for `ε < 0`). -/
noncomputable def Kplus (P : Potential) (R : RelaxationTime) (ζ s ε : ℝ) : ℝ :=
  if 0 < ε ∧ P.ζa ε ≤ ζ then
    (if P.ζa ε < s then θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε * μ P R s ε else 0) +
    (if P.ζa ε < s ∧ s < ζ then θ P R s ζ ε * μ P R s ε else 0)
  else if P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε then
    (if P.ζa ε < s ∧ s < P.ζb ε then
      θ P R (P.ζa ε) ζ ε *
        ((θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) * μ P R s ε / θDenom P R ε) else 0) +
    (if P.ζa ε < s ∧ s < ζ then θ P R s ζ ε * μ P R s ε else 0)
  else 0

/-- Incoming integral kernel `K_-(ζ, s, ε)` from eq. (41b), rewritten via eq. (35) and defined
with closed turning-point conditions `ζ_a(ε) ≤ ζ` (and `ζ ≤ ζ_b(ε)` for `ε < 0`). -/
noncomputable def Kminus (P : Potential) (R : RelaxationTime) (ζ s ε : ℝ) : ℝ :=
  if 0 < ε ∧ P.ζa ε ≤ ζ then
    if ζ < s then θ P R ζ s ε * μ P R s ε else 0
  else if P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε then
    (if ζ < s ∧ s < P.ζb ε then θ P R ζ s ε * μ P R s ε else 0) +
    (if P.ζa ε < s ∧ s < P.ζb ε then
      θ P R ζ (P.ζb ε) ε *
        ((θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) * μ P R s ε / θDenom P R ε) else 0)
  else 0

lemma Kplus_def (P : Potential) (R : RelaxationTime) (ζ s ε : ℝ) :
    Kplus P R ζ s ε =
      if 0 < ε ∧ P.ζa ε ≤ ζ then
        (if P.ζa ε < s then θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε * μ P R s ε else 0) +
        (if P.ζa ε < s ∧ s < ζ then θ P R s ζ ε * μ P R s ε else 0)
      else if P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε then
        (if P.ζa ε < s ∧ s < P.ζb ε then
          θ P R (P.ζa ε) ζ ε *
            ((θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) * μ P R s ε / θDenom P R ε) else 0) +
        (if P.ζa ε < s ∧ s < ζ then θ P R s ζ ε * μ P R s ε else 0)
      else 0 := by rw [Kplus]

lemma Kminus_def (P : Potential) (R : RelaxationTime) (ζ s ε : ℝ) :
    Kminus P R ζ s ε =
      if 0 < ε ∧ P.ζa ε ≤ ζ then
        if ζ < s then θ P R ζ s ε * μ P R s ε else 0
      else if P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε then
        (if ζ < s ∧ s < P.ζb ε then θ P R ζ s ε * μ P R s ε else 0) +
        (if P.ζa ε < s ∧ s < P.ζb ε then
          θ P R ζ (P.ζb ε) ε *
            ((θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) * μ P R s ε / θDenom P R ε) else 0)
      else 0 := by rw [Kminus]

lemma Kplus_of_pos (P : Potential) (R : RelaxationTime) {ζ s ε : ℝ}
    (hε : 0 < ε) (hζ : P.ζa ε ≤ ζ) :
    Kplus P R ζ s ε =
      (if P.ζa ε < s then θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε * μ P R s ε else 0) +
      (if P.ζa ε < s ∧ s < ζ then θ P R s ζ ε * μ P R s ε else 0) := by
  rw [Kplus_def, ite_eq_left_iff.mpr (fun h => absurd ⟨hε, hζ⟩ h)]

lemma Kplus_of_neg (P : Potential) (R : RelaxationTime) {ζ s ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hζ1 : P.ζa ε ≤ ζ) (hζ2 : ζ ≤ P.ζb ε) :
    Kplus P R ζ s ε =
      (if P.ζa ε < s ∧ s < P.ζb ε then
        θ P R (P.ζa ε) ζ ε *
          ((θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) * μ P R s ε / θDenom P R ε) else 0) +
      (if P.ζa ε < s ∧ s < ζ then θ P R s ζ ε * μ P R s ε else 0) := by
  rw [Kplus_def,
    ite_eq_right_iff.mpr (fun h => absurd hε_hi (not_lt.mpr h.1.le)),
    ite_eq_left_iff.mpr (fun h => absurd ⟨hε_lo, hε_hi, hζ1, hζ2⟩ h)]

lemma Kminus_of_pos (P : Potential) (R : RelaxationTime) {ζ s ε : ℝ}
    (hε : 0 < ε) (hζ : P.ζa ε ≤ ζ) :
    Kminus P R ζ s ε = if ζ < s then θ P R ζ s ε * μ P R s ε else 0 := by
  rw [Kminus_def, ite_eq_left_iff.mpr (fun h => absurd ⟨hε, hζ⟩ h)]

lemma Kminus_of_neg (P : Potential) (R : RelaxationTime) {ζ s ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hζ1 : P.ζa ε ≤ ζ) (hζ2 : ζ ≤ P.ζb ε) :
    Kminus P R ζ s ε =
      (if ζ < s ∧ s < P.ζb ε then θ P R ζ s ε * μ P R s ε else 0) +
      (if P.ζa ε < s ∧ s < P.ζb ε then
        θ P R ζ (P.ζb ε) ε *
          ((θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) * μ P R s ε / θDenom P R ε) else 0) := by
  rw [Kminus_def,
    ite_eq_right_iff.mpr (fun h => absurd hε_hi (not_lt.mpr h.1.le)),
    ite_eq_left_iff.mpr (fun h => absurd ⟨hε_lo, hε_hi, hζ1, hζ2⟩ h)]

lemma Kplus_eq_zero_of_nonpos (P : Potential) (R : RelaxationTime) {ζ s ε : ℝ} (hζ : ζ ≤ 0) :
    Kplus P R ζ s ε = 0 := by
  rw [Kplus_def]
  have h1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => by
    linarith [P.ζa_pos (lt_trans P.WMin_neg' h.1).le, h.2]
  have h2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) := fun h => by
    linarith [P.ζa_pos h.1.le, h.2.2.1]
  simp only [h1, h2, ↓reduceIte]

lemma Kminus_eq_zero_of_nonpos (P : Potential) (R : RelaxationTime) {ζ s ε : ℝ} (hζ : ζ ≤ 0) :
    Kminus P R ζ s ε = 0 := by
  rw [Kminus_def]
  have h1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => by
    linarith [P.ζa_pos (lt_trans P.WMin_neg' h.1).le, h.2]
  have h2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) := fun h => by
    linarith [P.ζa_pos h.1.le, h.2.2.1]
  simp only [h1, h2, ↓reduceIte]

/-! ### Non-negativity, integrability, and normalization of `Kplus` and `Kminus` -/

/-- Non-negativity `K_+(ζ, s, ε) ≥ 0` (Section 3.3.3). -/
lemma Kplus_nonneg (P : Potential) (R : RelaxationTime) (ζ s ε : ℝ) :
    0 ≤ Kplus P R ζ s ε := by
  by_cases h1 : 0 < ε ∧ P.ζa ε ≤ ζ
  · rw [Kplus_of_pos P R h1.1 h1.2]
    have ha := P.ζa_pos (lt_trans P.WMin_neg' h1.1).le
    refine add_nonneg ?_ ?_
    · split_ifs with hs
      · exact mul_nonneg (mul_nonneg (θ_pos _ _ _ _ _).le (θ_pos _ _ _ _ _).le)
          (μ_nonneg P R (lt_trans ha hs).le)
      · exact le_rfl
    · split_ifs with hs
      · exact mul_nonneg (θ_pos _ _ _ _ _).le (μ_nonneg P R (lt_trans ha hs.1).le)
      · exact le_rfl
  · by_cases h2 : P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε
    · rw [Kplus_of_neg P R h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
      have ha := P.ζa_pos h2.1.le
      have hden := θDenom_pos P R h2.1 h2.2.1
      refine add_nonneg ?_ ?_
      · split_ifs with hs
        · exact mul_nonneg (θ_pos _ _ _ _ _).le (div_nonneg
            (mul_nonneg (add_nonneg (θ_pos _ _ _ _ _).le (θ_pos _ _ _ _ _).le)
              (μ_nonneg P R (lt_trans ha hs.1).le)) hden.le)
        · exact le_rfl
      · split_ifs with hs
        · exact mul_nonneg (θ_pos _ _ _ _ _).le (μ_nonneg P R (lt_trans ha hs.1).le)
        · exact le_rfl
    · simp only [Kplus_def, h1, h2, ↓reduceIte, le_rfl]

/-- Non-negativity `K_-(ζ, s, ε) ≥ 0` (Section 3.3.3). -/
lemma Kminus_nonneg (P : Potential) (R : RelaxationTime) (ζ s ε : ℝ) :
    0 ≤ Kminus P R ζ s ε := by
  by_cases h1 : 0 < ε ∧ P.ζa ε ≤ ζ
  · rw [Kminus_of_pos P R h1.1 h1.2]
    have ha := P.ζa_pos (lt_trans P.WMin_neg' h1.1).le
    split_ifs with hs
    · exact mul_nonneg (θ_pos _ _ _ _ _).le
        (μ_nonneg P R (lt_of_lt_of_le ha (le_trans h1.2 hs.le)).le)
    · exact le_rfl
  · by_cases h2 : P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε
    · rw [Kminus_of_neg P R h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
      have ha := P.ζa_pos h2.1.le
      have hden := θDenom_pos P R h2.1 h2.2.1
      refine add_nonneg ?_ ?_
      · split_ifs with hs
        · exact mul_nonneg (θ_pos _ _ _ _ _).le
            (μ_nonneg P R (lt_of_lt_of_le ha (le_trans h2.2.2.1 hs.1.le)).le)
        · exact le_rfl
      · split_ifs with hs
        · exact mul_nonneg (θ_pos _ _ _ _ _).le (div_nonneg
            (mul_nonneg (add_nonneg (θ_pos _ _ _ _ _).le (θ_pos _ _ _ _ _).le)
              (μ_nonneg P R (lt_trans ha hs.1).le)) hden.le)
        · exact le_rfl
    · simp only [Kminus_def, h1, h2, ↓reduceIte, le_rfl]

/-! #### Auxiliary integrability and FTC lemmas on `Ioi 0` -/

private lemma integrableOn_θ_right_mul_μ_Ioi (P : Potential) (R : RelaxationTime) {ε a : ℝ}
    (hε : 0 < ε) (ha : P.ζa ε ≤ a) :
    IntegrableOn (fun s => θ P R a s ε * μ P R s ε) (Ioi a) := by
  have hpos_s : ∀ s ∈ Ioi a, 0 < s ∧ P.W s < ε := fun s hs => by
    have hs_gt : P.ζa ε < s := lt_of_le_of_lt ha hs
    have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hs_gt
    exact ⟨hs_pos, (P.W_lt_iff_ζa_lt hs_pos hε.le).mpr hs_gt⟩
  have hcont : ContinuousOn (fun s => θ P R a s ε * μ P R s ε) (Ioi a) := fun s hs =>
    ((hasDerivAt_θ_right P R (hpos_s s hs).1 (hpos_s s hs).2
      (intervalIntegrable_μ_of_pos P R hε ha (le_trans ha hs.le))).continuousAt.mul
      (continuousAt_μ P R (hpos_s s hs).1 (hpos_s s hs).2)).continuousWithinAt
  refine ((integrableOn_μ_Ioi P R hε).mono_set (Ioi_subset_Ioi ha)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have ha_nn : 0 ≤ a := le_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le).le ha
  have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (hpos_s s hs).1.le
  rw [Real.norm_of_nonneg (mul_nonneg (θ_pos _ _ _ _ _).le hμ_nn)]
  exact mul_le_of_le_one_left hμ_nn (θ_le_one_of_le P R hs.le ha_nn)

private lemma integrableOn_θ_left_mul_μ_Ioo (P : Potential) (R : RelaxationTime) {a b ε : ℝ}
    (ha_nn : 0 ≤ a) (hab : a ≤ b) (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hint : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    IntegrableOn (fun s => θ P R s b ε * μ P R s ε) (Ioo a b) := by
  have hcont_θ : ContinuousOn (fun s => θ P R s b ε) (Ioo a b) := by
    have := continuousOn_θ_left P R hint
    rw [uIcc_of_le hab] at this
    exact this.mono Ioo_subset_Icc_self
  have hcont : ContinuousOn (fun s => θ P R s b ε * μ P R s ε) (Ioo a b) :=
    hcont_θ.mul (fun s hs => (continuousAt_μ P R (hpos s hs).1 (hpos s hs).2).continuousWithinAt)
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (le_trans ha_nn hs.1.le)
  rw [Real.norm_of_nonneg (mul_nonneg (θ_pos _ _ _ _ _).le hμ_nn)]
  exact mul_le_of_le_one_left hμ_nn (θ_le_one_of_le P R hs.2.le (le_trans ha_nn hs.1.le))

private lemma integrableOn_θ_right_mul_μ_Ioo (P : Potential) (R : RelaxationTime) {a b ε : ℝ}
    (ha_nn : 0 ≤ a) (hab : a ≤ b) (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hint : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    IntegrableOn (fun s => θ P R a s ε * μ P R s ε) (Ioo a b) := by
  have hcont_θ : ContinuousOn (fun s => θ P R a s ε) (Ioo a b) := by
    have := continuousOn_θ_right P R hint
    rw [uIcc_of_le hab] at this
    exact this.mono Ioo_subset_Icc_self
  have hcont : ContinuousOn (fun s => θ P R a s ε * μ P R s ε) (Ioo a b) :=
    hcont_θ.mul (fun s hs => (continuousAt_μ P R (hpos s hs).1 (hpos s hs).2).continuousWithinAt)
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (le_trans ha_nn hs.1.le)
  rw [Real.norm_of_nonneg (mul_nonneg (θ_pos _ _ _ _ _).le hμ_nn)]
  exact mul_le_of_le_one_left hμ_nn (θ_le_one_of_le P R hs.1.le ha_nn)

private lemma integrableOn_indicator_subset {f : ℝ → ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hsub : A ⊆ B) (hf : IntegrableOn f A) :
    IntegrableOn (A.indicator f) B := by
  rw [IntegrableOn, integrable_indicator_iff hA, IntegrableOn,
    Measure.restrict_restrict hA, inter_eq_self_of_subset_left hsub]
  exact hf

private lemma setIntegral_indicator_subset {f : ℝ → ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hsub : A ⊆ B) :
    ∫ s in B, A.indicator f s = ∫ s in A, f s := by
  rw [setIntegral_indicator hA, inter_eq_self_of_subset_right hsub]

private lemma trapped_pos_in_Ioo (P : Potential) {ε a b : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (ha : P.ζa ε ≤ a) (hb : b ≤ P.ζb ε) :
    ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε := fun s hs => by
  have hs1 : P.ζa ε < s := lt_of_le_of_lt ha hs.1
  have hs_pos : 0 < s := lt_trans (P.ζa_pos hε_lo.le) hs1
  exact ⟨hs_pos, (P.W_lt_iff_mem_Ioo hs_pos hε_lo hε_hi).mpr ⟨hs1, lt_of_lt_of_le hs.2 hb⟩⟩

private lemma pos_in_Ioo (P : Potential) {ε a b : ℝ} (hε : 0 < ε) (ha : P.ζa ε ≤ a) :
    ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε := fun s hs => by
  have hs_gt : P.ζa ε < s := lt_of_le_of_lt ha hs.1
  have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hs_gt
  exact ⟨hs_pos, (P.W_lt_iff_ζa_lt hs_pos hε.le).mpr hs_gt⟩

private lemma trapped_b_integrable_and_integral (P : Potential) (R : RelaxationTime) {ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    IntegrableOn (fun s => (θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) * μ P R s ε)
      (Ioo (P.ζa ε) (P.ζb ε)) ∧
    ∫ s in Ioo (P.ζa ε) (P.ζb ε),
        (θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) * μ P R s ε = θDenom P R ε := by
  have hlt := P.ζa_lt_ζb hε_lo hε_hi
  have ha_pos := P.ζa_pos hε_lo.le
  have hint_μ := intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
  have hpos := trapped_pos_in_Ioo P hε_lo hε_hi le_rfl le_rfl
  have h1_int := integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le hlt.le hpos hint_μ
  have h2_eq : ∀ s ∈ Ioo (P.ζa ε) (P.ζb ε),
      θ P R (P.ζb ε) s ε * μ P R s ε =
        θ P R (P.ζb ε) (P.ζa ε) ε * (θ P R (P.ζa ε) s ε * μ P R s ε) := fun s hs => by
    rw [← mul_assoc]
    congr 1
    exact (θ_mul_θ P R
      (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hlt.le, le_rfl⟩ ⟨le_rfl, hlt.le⟩)
      (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hs.1.le, hs.2.le⟩)).symm
  have h2_int : IntegrableOn (fun s => θ P R (P.ζb ε) s ε * μ P R s ε) (Ioo (P.ζa ε) (P.ζb ε)) :=
    IntegrableOn.congr_fun
      ((integrableOn_θ_right_mul_μ_Ioo P R ha_pos.le hlt.le hpos hint_μ).const_mul _)
      (fun s hs => (h2_eq s hs).symm) measurableSet_Ioo
  have hsum : (fun s => (θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) * μ P R s ε) =
      fun s => θ P R s (P.ζb ε) ε * μ P R s ε + θ P R (P.ζb ε) s ε * μ P R s ε := by
    ext s; ring
  refine ⟨by rw [hsum]; exact h1_int.add h2_int, ?_⟩
  rw [hsum, integral_add h1_int h2_int, integral_θ_left_mul_μ P R hlt.le hpos hint_μ,
    setIntegral_congr_fun measurableSet_Ioo h2_eq, integral_const_mul,
    integral_θ_right_mul_μ P R hlt.le hpos hint_μ, θDenom_def]
  have hinv : θ P R (P.ζb ε) (P.ζa ε) ε * θ P R (P.ζa ε) (P.ζb ε) ε = 1 := by
    rw [θ_swap, inv_mul_cancel₀ (θ_pos _ _ _ _ _).ne']
  linarith

private lemma trapped_a_integrable_and_integral (P : Potential) (R : RelaxationTime) {ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    IntegrableOn (fun s => (θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) * μ P R s ε)
      (Ioo (P.ζa ε) (P.ζb ε)) ∧
    ∫ s in Ioo (P.ζa ε) (P.ζb ε),
        (θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) * μ P R s ε = θDenom P R ε := by
  have hlt := P.ζa_lt_ζb hε_lo hε_hi
  have ha_pos := P.ζa_pos hε_lo.le
  have hint_μ := intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
  have hpos := trapped_pos_in_Ioo P hε_lo hε_hi le_rfl le_rfl
  have h2_int := integrableOn_θ_right_mul_μ_Ioo P R ha_pos.le hlt.le hpos hint_μ
  have h1_eq : ∀ s ∈ Ioo (P.ζa ε) (P.ζb ε),
      θ P R s (P.ζa ε) ε * μ P R s ε =
        θ P R (P.ζb ε) (P.ζa ε) ε * (θ P R s (P.ζb ε) ε * μ P R s ε) := fun s hs => by
    have hmul : θ P R s (P.ζb ε) ε * θ P R (P.ζb ε) (P.ζa ε) ε = θ P R s (P.ζa ε) ε :=
      θ_mul_θ P R
        (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hs.1.le, hs.2.le⟩ ⟨hlt.le, le_rfl⟩)
        (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hlt.le, le_rfl⟩ ⟨le_rfl, hlt.le⟩)
    rw [← hmul]; ring
  have h1_int : IntegrableOn (fun s => θ P R s (P.ζa ε) ε * μ P R s ε) (Ioo (P.ζa ε) (P.ζb ε)) :=
    IntegrableOn.congr_fun
      ((integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le hlt.le hpos hint_μ).const_mul _)
      (fun s hs => (h1_eq s hs).symm) measurableSet_Ioo
  have hsum : (fun s => (θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) * μ P R s ε) =
      fun s => θ P R s (P.ζa ε) ε * μ P R s ε + θ P R (P.ζa ε) s ε * μ P R s ε := by
    ext s; ring
  refine ⟨by rw [hsum]; exact h1_int.add h2_int, ?_⟩
  rw [hsum, integral_add h1_int h2_int, setIntegral_congr_fun measurableSet_Ioo h1_eq,
    integral_const_mul, integral_θ_left_mul_μ P R hlt.le hpos hint_μ,
    integral_θ_right_mul_μ P R hlt.le hpos hint_μ, θDenom_def]
  have hinv : θ P R (P.ζb ε) (P.ζa ε) ε * θ P R (P.ζa ε) (P.ζb ε) ε = 1 := by
    rw [θ_swap, inv_mul_cancel₀ (θ_pos _ _ _ _ _).ne']
  linarith

/-- Integrability of `s ↦ K_+(ζ, s, ε)` on `(0, ∞)` for every `(ζ, ε)`. -/
lemma integrableOn_Kplus (P : Potential) (R : RelaxationTime) (ζ ε : ℝ) :
    IntegrableOn (fun s => Kplus P R ζ s ε) (Ioi 0) := by
  by_cases h1 : 0 < ε ∧ P.ζa ε ≤ ζ
  · have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' h1.1).le
    have hfun : (fun s => Kplus P R ζ s ε) =
        (Ioi (P.ζa ε)).indicator
          (fun s => θ P R (P.ζa ε) ζ ε * (θ P R (P.ζa ε) s ε * μ P R s ε)) +
        (Ioo (P.ζa ε) ζ).indicator (fun s => θ P R s ζ ε * μ P R s ε) := by
      ext s; rw [Pi.add_apply, Kplus_of_pos P R h1.1 h1.2, indicator_apply, indicator_apply]
      simp only [mem_Ioi, mem_Ioo, mul_assoc]
    rw [hfun]
    exact (integrableOn_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi ha_pos.le)
      ((integrableOn_θ_right_mul_μ_Ioi P R h1.1 le_rfl).const_mul _)).add
      (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1)
        (integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le h1.2 (pos_in_Ioo P h1.1 le_rfl)
          (intervalIntegrable_μ_of_pos P R h1.1 le_rfl h1.2)))
  · by_cases h2 : P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε
    · have ha_pos := P.ζa_pos h2.1.le
      have hfun : (fun s => Kplus P R ζ s ε) =
          (Ioo (P.ζa ε) (P.ζb ε)).indicator
            (fun s => (θ P R (P.ζa ε) ζ ε / θDenom P R ε) *
              ((θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) * μ P R s ε)) +
          (Ioo (P.ζa ε) ζ).indicator (fun s => θ P R s ζ ε * μ P R s ε) := by
        ext s
        rw [Pi.add_apply, Kplus_of_neg P R h2.1 h2.2.1 h2.2.2.1 h2.2.2.2,
          indicator_apply, indicator_apply]
        simp only [mem_Ioo]; ring_nf
      rw [hfun]
      exact (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1)
        ((trapped_b_integrable_and_integral P R h2.1 h2.2.1).1.const_mul _)).add
        (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1)
          (integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le h2.2.2.1
            (trapped_pos_in_Ioo P h2.1 h2.2.1 le_rfl h2.2.2.2)
            (intervalIntegrable_μ_of_neg P R h2.1 h2.2.1
              ⟨le_rfl, (P.ζa_lt_ζb h2.1 h2.2.1).le⟩ ⟨h2.2.2.1, h2.2.2.2⟩)))
    · have hfun : (fun s => Kplus P R ζ s ε) = 0 := by
        ext s; simp only [Kplus_def, h1, h2, ↓reduceIte, Pi.zero_apply]
      rw [hfun]; exact integrableOn_zero

/-- Integrability of `s ↦ K_-(ζ, s, ε)` on `(0, ∞)` for every `(ζ, ε)`. -/
lemma integrableOn_Kminus (P : Potential) (R : RelaxationTime) (ζ ε : ℝ) :
    IntegrableOn (fun s => Kminus P R ζ s ε) (Ioi 0) := by
  by_cases h1 : 0 < ε ∧ P.ζa ε ≤ ζ
  · have hζ_pos : 0 < ζ := lt_of_lt_of_le (P.ζa_pos (lt_trans P.WMin_neg' h1.1).le) h1.2
    have hfun : (fun s => Kminus P R ζ s ε) =
        (Ioi ζ).indicator (fun s => θ P R ζ s ε * μ P R s ε) := by
      ext s; rw [Kminus_of_pos P R h1.1 h1.2, indicator_apply]; simp only [mem_Ioi]
    rw [hfun]
    exact integrableOn_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi hζ_pos.le)
      (integrableOn_θ_right_mul_μ_Ioi P R h1.1 h1.2)
  · by_cases h2 : P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε
    · have ha_pos := P.ζa_pos h2.1.le
      have hζ_pos : 0 < ζ := lt_of_lt_of_le ha_pos h2.2.2.1
      have hfun : (fun s => Kminus P R ζ s ε) =
          (Ioo ζ (P.ζb ε)).indicator (fun s => θ P R ζ s ε * μ P R s ε) +
          (Ioo (P.ζa ε) (P.ζb ε)).indicator
            (fun s => (θ P R ζ (P.ζb ε) ε / θDenom P R ε) *
              ((θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) * μ P R s ε)) := by
        ext s
        rw [Pi.add_apply, Kminus_of_neg P R h2.1 h2.2.1 h2.2.2.1 h2.2.2.2,
          indicator_apply, indicator_apply]
        simp only [mem_Ioo]; ring_nf
      rw [hfun]
      exact (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans hζ_pos hs.1)
        (integrableOn_θ_right_mul_μ_Ioo P R hζ_pos.le h2.2.2.2
          (trapped_pos_in_Ioo P h2.1 h2.2.1 h2.2.2.1 le_rfl)
          (intervalIntegrable_μ_of_neg P R h2.1 h2.2.1
            ⟨h2.2.2.1, h2.2.2.2⟩ ⟨(P.ζa_lt_ζb h2.1 h2.2.1).le, le_rfl⟩))).add
        (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1)
          ((trapped_a_integrable_and_integral P R h2.1 h2.2.1).1.const_mul _))
    · have hfun : (fun s => Kminus P R ζ s ε) = 0 := by
        ext s; simp only [Kminus_def, h1, h2, ↓reduceIte, Pi.zero_apply]
      rw [hfun]; exact integrableOn_zero

/-- Normalization of `K_+` for escaping energies `ε > 0`, `ζ ≥ ζ_a(ε)` (eq. (42)). -/
lemma integral_Kplus_of_pos (P : Potential) (R : RelaxationTime) {ζ ε : ℝ}
    (hε : 0 < ε) (hζ : P.ζa ε ≤ ζ) :
    ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε = 1 - θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε := by
  have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' hε).le
  let f1 := (Ioi (P.ζa ε)).indicator
    (fun s => θ P R (P.ζa ε) ζ ε * (θ P R (P.ζa ε) s ε * μ P R s ε))
  let f2 := (Ioo (P.ζa ε) ζ).indicator (fun s => θ P R s ζ ε * μ P R s ε)
  have hfun : (fun s => Kplus P R ζ s ε) = fun s => f1 s + f2 s := by
    ext s; rw [Kplus_of_pos P R hε hζ]
    simp only [f1, f2, indicator_apply, mem_Ioi, mem_Ioo, mul_assoc]
  rw [hfun, integral_add
    (integrableOn_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi ha_pos.le)
      ((integrableOn_θ_right_mul_μ_Ioi P R hε le_rfl).const_mul _))
    (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1)
      (integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le hζ (pos_in_Ioo P hε le_rfl)
        (intervalIntegrable_μ_of_pos P R hε le_rfl hζ)))]
  rw [setIntegral_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi ha_pos.le),
    setIntegral_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1),
    integral_const_mul, integral_Ioi_θ_right_mul_μ P R hε le_rfl,
    integral_θ_left_mul_μ P R hζ (pos_in_Ioo P hε le_rfl)
      (intervalIntegrable_μ_of_pos P R hε le_rfl hζ)]
  ring

/-- Normalization of `K_+` for trapped energies `W_min < ε < 0`, `ζ ∈ [ζ_a(ε), ζ_b(ε)]`
(eq. (42)). -/
lemma integral_Kplus_of_neg (P : Potential) (R : RelaxationTime) {ζ ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hζ1 : P.ζa ε ≤ ζ) (hζ2 : ζ ≤ P.ζb ε) :
    ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε = 1 := by
  have ha_pos := P.ζa_pos hε_lo.le
  have htrapped := trapped_b_integrable_and_integral P R hε_lo hε_hi
  let f1 := (Ioo (P.ζa ε) (P.ζb ε)).indicator
    (fun s => (θ P R (P.ζa ε) ζ ε / θDenom P R ε) *
      ((θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) * μ P R s ε))
  let f2 := (Ioo (P.ζa ε) ζ).indicator (fun s => θ P R s ζ ε * μ P R s ε)
  have hfun : (fun s => Kplus P R ζ s ε) = fun s => f1 s + f2 s := by
    ext s; rw [Kplus_of_neg P R hε_lo hε_hi hζ1 hζ2]
    simp only [f1, f2, indicator_apply, mem_Ioo]; ring_nf
  have hint_μ := intervalIntegrable_μ_of_neg P R hε_lo hε_hi
    ⟨le_rfl, (P.ζa_lt_ζb hε_lo hε_hi).le⟩ ⟨hζ1, hζ2⟩
  rw [hfun, integral_add
    (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1)
      (htrapped.1.const_mul _))
    (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1)
      (integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le hζ1
        (trapped_pos_in_Ioo P hε_lo hε_hi le_rfl hζ2) hint_μ))]
  rw [setIntegral_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1),
    setIntegral_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1),
    integral_const_mul, htrapped.2, div_mul_cancel₀ _ (θDenom_pos P R hε_lo hε_hi).ne',
    integral_θ_left_mul_μ P R hζ1 (trapped_pos_in_Ioo P hε_lo hε_hi le_rfl hζ2) hint_μ]
  ring

/-- Normalization of `K_-` for escaping energies `ε > 0`, `ζ ≥ ζ_a(ε)` (eq. (43)). -/
lemma integral_Kminus_of_pos (P : Potential) (R : RelaxationTime) {ζ ε : ℝ}
    (hε : 0 < ε) (hζ : P.ζa ε ≤ ζ) :
    ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε = 1 - θInf P R ζ ε := by
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hζ
  have hfun : (fun s => Kminus P R ζ s ε) =
      (Ioi ζ).indicator (fun s => θ P R ζ s ε * μ P R s ε) := by
    ext s; rw [Kminus_of_pos P R hε hζ, indicator_apply]; simp only [mem_Ioi]
  rw [hfun, setIntegral_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi hζ_pos.le),
    integral_Ioi_θ_right_mul_μ P R hε hζ]

/-- Normalization of `K_-` for trapped energies `W_min < ε < 0`, `ζ ∈ [ζ_a(ε), ζ_b(ε)]`
(eq. (43)). -/
lemma integral_Kminus_of_neg (P : Potential) (R : RelaxationTime) {ζ ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hζ1 : P.ζa ε ≤ ζ) (hζ2 : ζ ≤ P.ζb ε) :
    ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε = 1 := by
  have ha_pos := P.ζa_pos hε_lo.le
  have hζ_pos : 0 < ζ := lt_of_lt_of_le ha_pos hζ1
  have htrapped := trapped_a_integrable_and_integral P R hε_lo hε_hi
  let f1 := (Ioo ζ (P.ζb ε)).indicator (fun s => θ P R ζ s ε * μ P R s ε)
  let f2 := (Ioo (P.ζa ε) (P.ζb ε)).indicator
    (fun s => (θ P R ζ (P.ζb ε) ε / θDenom P R ε) *
      ((θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) * μ P R s ε))
  have hfun : (fun s => Kminus P R ζ s ε) = fun s => f1 s + f2 s := by
    ext s; rw [Kminus_of_neg P R hε_lo hε_hi hζ1 hζ2]
    simp only [f1, f2, indicator_apply, mem_Ioo]; ring_nf
  have hint_μ := intervalIntegrable_μ_of_neg P R hε_lo hε_hi
    ⟨hζ1, hζ2⟩ ⟨(P.ζa_lt_ζb hε_lo hε_hi).le, le_rfl⟩
  rw [hfun, integral_add
    (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans hζ_pos hs.1)
      (integrableOn_θ_right_mul_μ_Ioo P R hζ_pos.le hζ2
        (trapped_pos_in_Ioo P hε_lo hε_hi hζ1 le_rfl) hint_μ))
    (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1)
      (htrapped.1.const_mul _))]
  rw [setIntegral_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans hζ_pos hs.1),
    setIntegral_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1),
    integral_θ_right_mul_μ P R hζ2 (trapped_pos_in_Ioo P hε_lo hε_hi hζ1 le_rfl) hint_μ,
    integral_const_mul, htrapped.2, div_mul_cancel₀ _ (θDenom_pos P R hε_lo hε_hi).ne']
  ring

private lemma W_le_iff_ζa_le_of_pos (P : Potential) {ζ ε : ℝ} (hζ : 0 < ζ) (hε : 0 < ε) :
    P.W ζ ≤ ε ↔ P.ζa ε ≤ ζ := by
  have hε_lo : P.WMin ≤ ε := (lt_trans P.WMin_neg' hε).le
  constructor
  · intro hW
    rcases le_total ζ P.ζMin with hle | hge
    · by_contra h; push Not at h
      have h1 := P.strictAntiOn_left ⟨hζ, hle⟩ (P.ζa_mem hε_lo) h
      rw [P.W_ζa hε_lo] at h1; linarith
    · exact le_trans (P.ζa_le_ζMin hε_lo) hge
  · intro hle
    rcases le_total ζ P.ζMin with h1 | h2
    · have := P.strictAntiOn_left.antitoneOn (P.ζa_mem hε_lo) ⟨hζ, h1⟩ hle
      rwa [P.W_ζa hε_lo] at this
    · exact (lt_trans (P.W_neg_of_ge_ζMin h2) hε).le

private lemma W_le_iff_mem_Icc_of_neg (P : Potential) {ζ ε : ℝ} (hζ : 0 < ζ)
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    P.W ζ ≤ ε ↔ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε := by
  constructor
  · intro hW; constructor
    · rcases le_total ζ P.ζMin with hle | hge
      · by_contra h; push Not at h
        have h1 := P.strictAntiOn_left ⟨hζ, hle⟩ (P.ζa_mem hε_lo.le) h
        rw [P.W_ζa hε_lo.le] at h1; linarith
      · exact le_trans (P.ζa_le_ζMin hε_lo.le) hge
    · rcases le_total ζ P.ζMin with hle | hge
      · exact le_trans hle (P.ζMin_le_ζb hε_lo.le hε_hi)
      · by_contra h; push Not at h
        have h1 := P.strictMonoOn_right (P.ζb_mem hε_lo.le hε_hi) hge h
        rw [P.W_ζb hε_lo.le hε_hi] at h1; linarith
  · rintro ⟨h1, h2⟩
    rcases le_total ζ P.ζMin with hle | hge
    · have := P.strictAntiOn_left.antitoneOn (P.ζa_mem hε_lo.le) ⟨hζ, hle⟩ h1
      rwa [P.W_ζa hε_lo.le] at this
    · have := P.strictMonoOn_right.monotoneOn hge (P.ζb_mem hε_lo.le hε_hi) h2
      rwa [P.W_ζb hε_lo.le hε_hi] at this

/-- Unified normalization identity for `K_+` (eq. (42)) for `ζ > 0` and `ε ≠ 0`. -/
lemma integral_Kplus_eq (P : Potential) (R : RelaxationTime) {ζ ε : ℝ}
    (hζ : 0 < ζ) (hε : ε ≠ 0) :
    ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε =
      (if P.WMin < ε ∧ P.W ζ ≤ ε then 1 else 0) -
      (if 0 < ε ∧ P.ζa ε ≤ ζ then θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε else 0) := by
  rcases lt_or_gt_of_ne hε with hneg | hpos
  · have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => not_lt.mpr h.1.le hneg
    simp only [hnot1, ↓reduceIte, sub_zero]
    by_cases hcond : P.WMin < ε ∧ P.W ζ ≤ ε
    · have hmem := (W_le_iff_mem_Icc_of_neg P hζ hcond.1 hneg).mp hcond.2
      simp only [hcond, and_self, ↓reduceIte]
      exact integral_Kplus_of_neg P R hcond.1 hneg hmem.1 hmem.2
    · have hnot2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) := fun h =>
        hcond ⟨h.1, (W_le_iff_mem_Icc_of_neg P hζ h.1 hneg).mpr ⟨h.2.2.1, h.2.2.2⟩⟩
      have hzero : (fun s => Kplus P R ζ s ε) = fun _ => 0 := by
        ext s; simp only [Kplus_def, hnot1, hnot2, ↓reduceIte]
      simp only [hcond, ↓reduceIte, hzero, integral_zero]
  · have hlo : P.WMin < ε := lt_trans P.WMin_neg' hpos
    by_cases hζa : P.ζa ε ≤ ζ
    · have hW := (W_le_iff_ζa_le_of_pos P hζ hpos).mpr hζa
      simp only [hlo, hW, hpos, hζa, and_self, ↓reduceIte]
      exact integral_Kplus_of_pos P R hpos hζa
    · have hnotW : ¬ P.W ζ ≤ ε := fun hW => hζa ((W_le_iff_ζa_le_of_pos P hζ hpos).mp hW)
      have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => hζa h.2
      have hnot2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) :=
        fun h => not_lt.mpr hpos.le h.2.1
      have hzero : (fun s => Kplus P R ζ s ε) = fun _ => 0 := by
        ext s; simp only [Kplus_def, hnot1, hnot2, ↓reduceIte]
      simp only [hnotW, and_false, hnot1, ↓reduceIte, sub_self, hzero, integral_zero]

/-- Unified normalization identity for `K_-` (eq. (43)) for `ζ > 0` and `ε ≠ 0`. -/
lemma integral_Kminus_eq (P : Potential) (R : RelaxationTime) {ζ ε : ℝ}
    (hζ : 0 < ζ) (hε : ε ≠ 0) :
    ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε =
      (if P.WMin < ε ∧ P.W ζ ≤ ε then 1 else 0) -
      (if 0 < ε ∧ P.ζa ε ≤ ζ then θInf P R ζ ε else 0) := by
  rcases lt_or_gt_of_ne hε with hneg | hpos
  · have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => not_lt.mpr h.1.le hneg
    simp only [hnot1, ↓reduceIte, sub_zero]
    by_cases hcond : P.WMin < ε ∧ P.W ζ ≤ ε
    · have hmem := (W_le_iff_mem_Icc_of_neg P hζ hcond.1 hneg).mp hcond.2
      simp only [hcond, and_self, ↓reduceIte]
      exact integral_Kminus_of_neg P R hcond.1 hneg hmem.1 hmem.2
    · have hnot2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) := fun h =>
        hcond ⟨h.1, (W_le_iff_mem_Icc_of_neg P hζ h.1 hneg).mpr ⟨h.2.2.1, h.2.2.2⟩⟩
      have hzero : (fun s => Kminus P R ζ s ε) = fun _ => 0 := by
        ext s; simp only [Kminus_def, hnot1, hnot2, ↓reduceIte]
      simp only [hcond, ↓reduceIte, hzero, integral_zero]
  · have hlo : P.WMin < ε := lt_trans P.WMin_neg' hpos
    by_cases hζa : P.ζa ε ≤ ζ
    · have hW := (W_le_iff_ζa_le_of_pos P hζ hpos).mpr hζa
      simp only [hlo, hW, hpos, hζa, and_self, ↓reduceIte]
      exact integral_Kminus_of_pos P R hpos hζa
    · have hnotW : ¬ P.W ζ ≤ ε := fun hW => hζa ((W_le_iff_ζa_le_of_pos P hζ hpos).mp hW)
      have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => hζa h.2
      have hnot2 : ¬ (P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε) :=
        fun h => not_lt.mpr hpos.le h.2.1
      have hzero : (fun s => Kminus P R ζ s ε) = fun _ => 0 := by
        ext s; simp only [Kminus_def, hnot1, hnot2, ↓reduceIte]
      simp only [hnotW, and_false, hnot1, ↓reduceIte, sub_self, hzero, integral_zero]

/-- Interior normalization of `K_+` when `W(ζ) < ε` and `ε ≠ 0` (eq. (42)). -/
lemma integral_Kplus_of_W_lt (P : Potential) (R : RelaxationTime) {ζ ε : ℝ}
    (hζ : 0 < ζ) (hW : P.W ζ < ε) (hε : ε ≠ 0) :
    ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε =
      1 - if 0 < ε then θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε else 0 := by
  have hlo : P.WMin < ε := lt_of_le_of_lt (P.WMin_le hζ) hW
  rw [integral_Kplus_eq P R hζ hε]
  simp only [hlo, hW.le, and_self, ↓reduceIte]
  congr 1
  by_cases hpos : 0 < ε
  · simp [hpos, ((P.W_lt_iff_ζa_lt hζ hpos.le).mp hW).le]
  · simp [hpos]

/-- Interior normalization of `K_-` when `W(ζ) < ε` and `ε ≠ 0` (eq. (43)). -/
lemma integral_Kminus_of_W_lt (P : Potential) (R : RelaxationTime) {ζ ε : ℝ}
    (hζ : 0 < ζ) (hW : P.W ζ < ε) (hε : ε ≠ 0) :
    ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε = 1 - if 0 < ε then θInf P R ζ ε else 0 := by
  have hlo : P.WMin < ε := lt_of_le_of_lt (P.WMin_le hζ) hW
  rw [integral_Kminus_eq P R hζ hε]
  simp only [hlo, hW.le, and_self, ↓reduceIte]
  congr 1
  by_cases hpos : 0 < ε
  · simp [hpos, ((P.W_lt_iff_ζa_lt hζ hpos.le).mp hW).le]
  · simp [hpos]

/-! ### Turning-point kernel symmetry -/

/-- At the left turning point `ζ = ζ_a(ε)`, `K_+(ζ_a(ε), s, ε) = K_-(ζ_a(ε), s, ε)`. -/
lemma Kplus_at_ζa_eq_Kminus_at_ζa (P : Potential) (R : RelaxationTime) {ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_ne : ε ≠ 0) (s : ℝ) :
    Kplus P R (P.ζa ε) s ε = Kminus P R (P.ζa ε) s ε := by
  have hfalse : ¬ (P.ζa ε < s ∧ s < P.ζa ε) := fun h => lt_asymm h.1 h.2
  rcases lt_or_gt_of_ne hε_ne with hneg | hpos
  · have hlt := P.ζa_lt_ζb hε_lo hneg
    rw [Kplus_of_neg P R hε_lo hneg le_rfl hlt.le,
      Kminus_of_neg P R hε_lo hneg le_rfl hlt.le, θ_self, one_mul]
    simp only [hfalse, ↓reduceIte, add_zero]
    by_cases hs : P.ζa ε < s ∧ s < P.ζb ε
    · simp only [hs, and_self, ↓reduceIte]
      have hden_ne : θDenom P R ε ≠ 0 := (θDenom_pos P R hε_lo hneg).ne'
      have h1 : θ P R (P.ζb ε) (P.ζa ε) ε * θ P R (P.ζa ε) s ε = θ P R (P.ζb ε) s ε :=
        θ_mul_θ P R
          (intervalIntegrable_μ_of_neg P R hε_lo hneg ⟨hlt.le, le_rfl⟩ ⟨le_rfl, hlt.le⟩)
          (intervalIntegrable_μ_of_neg P R hε_lo hneg ⟨le_rfl, hlt.le⟩ ⟨hs.1.le, hs.2.le⟩)
      have h2 : θ P R s (P.ζa ε) ε * θ P R (P.ζa ε) (P.ζb ε) ε = θ P R s (P.ζb ε) ε :=
        θ_mul_θ P R
          (intervalIntegrable_μ_of_neg P R hε_lo hneg ⟨hs.1.le, hs.2.le⟩ ⟨le_rfl, hlt.le⟩)
          (intervalIntegrable_μ_of_neg P R hε_lo hneg ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩)
      have halg : (θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) / θDenom P R ε =
          θ P R (P.ζa ε) s ε + θ P R (P.ζa ε) (P.ζb ε) ε *
            ((θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) / θDenom P R ε) := by
        field_simp [hden_ne]; rw [θDenom_def]; linear_combination -h1 - h2
      linear_combination μ P R s ε * halg
    · simp only [hs, ↓reduceIte, add_zero]
  · rw [Kplus_of_pos P R hpos le_rfl, Kminus_of_pos P R hpos le_rfl, θ_self, one_mul]
    simp only [hfalse, ↓reduceIte, add_zero]

/-- At the right turning point `ζ = ζ_b(ε)` (for `W_min < ε < 0`),
`K_-(ζ_b(ε), s, ε) = K_+(ζ_b(ε), s, ε)`. -/
lemma Kminus_at_ζb_eq_Kplus_at_ζb (P : Potential) (R : RelaxationTime) {ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (s : ℝ) :
    Kminus P R (P.ζb ε) s ε = Kplus P R (P.ζb ε) s ε := by
  have hlt := P.ζa_lt_ζb hε_lo hε_hi
  have hfalse : ¬ (P.ζb ε < s ∧ s < P.ζb ε) := fun h => lt_asymm h.1 h.2
  rw [Kminus_of_neg P R hε_lo hε_hi hlt.le le_rfl,
    Kplus_of_neg P R hε_lo hε_hi hlt.le le_rfl, θ_self, one_mul]
  simp only [hfalse, ↓reduceIte, zero_add]
  by_cases hs : P.ζa ε < s ∧ s < P.ζb ε
  · simp only [hs, and_self, ↓reduceIte]
    have hden_ne : θDenom P R ε ≠ 0 := (θDenom_pos P R hε_lo hε_hi).ne'
    have h1 : θ P R (P.ζa ε) (P.ζb ε) ε * θ P R (P.ζb ε) s ε = θ P R (P.ζa ε) s ε :=
      θ_mul_θ P R
        (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩)
        (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hlt.le, le_rfl⟩ ⟨hs.1.le, hs.2.le⟩)
    have h2 : θ P R s (P.ζb ε) ε * θ P R (P.ζb ε) (P.ζa ε) ε = θ P R s (P.ζa ε) ε :=
      θ_mul_θ P R
        (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hs.1.le, hs.2.le⟩ ⟨hlt.le, le_rfl⟩)
        (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hlt.le, le_rfl⟩ ⟨le_rfl, hlt.le⟩)
    have halg : (θ P R s (P.ζa ε) ε + θ P R (P.ζa ε) s ε) / θDenom P R ε =
        θ P R (P.ζa ε) (P.ζb ε) ε *
          ((θ P R s (P.ζb ε) ε + θ P R (P.ζb ε) s ε) / θDenom P R ε) +
        θ P R s (P.ζb ε) ε := by
      field_simp [hden_ne]; rw [θDenom_def]; linear_combination -h1 - h2
    linear_combination μ P R s ε * halg
  · simp only [hs, ↓reduceIte, add_zero]

/-! ### One-step integral operators and iteration scheme -/

/-- One-step outgoing energy-distribution operator `F_+(ζ, ε)` from eq. (40a). -/
noncomputable def FplusStep (P : Potential) (R : RelaxationTime)
    (Finf n : ℝ → ℝ) (ζ ε : ℝ) : ℝ :=
  (if 0 < ε ∧ P.ζa ε ≤ ζ then
    θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε * Finf (-Real.sqrt (2 * ε)) else 0) +
  ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε * n s * energyMaxwellian P s ε

/-- One-step incoming energy-distribution operator `F_-(ζ, ε)` from eq. (40b). -/
noncomputable def FminusStep (P : Potential) (R : RelaxationTime)
    (Finf n : ℝ → ℝ) (ζ ε : ℝ) : ℝ :=
  (if 0 < ε ∧ P.ζa ε ≤ ζ then
    θInf P R ζ ε * Finf (-Real.sqrt (2 * ε)) else 0) +
  ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε * n s * energyMaxwellian P s ε

/-- Number density `n(ζ) = ∫_{W(ζ)}^∞ (F_-(ζ, ε) + F_+(ζ, ε)) / √(2(ε - W(ζ))) dε`
from eq. (27b). -/
noncomputable def densityOf (P : Potential) (Fplus Fminus : ℝ → ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ∫ ε in Ioi (P.W ζ), (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ))

lemma FplusStep_def (P : Potential) (R : RelaxationTime) (Finf n : ℝ → ℝ) (ζ ε : ℝ) :
    FplusStep P R Finf n ζ ε =
      (if 0 < ε ∧ P.ζa ε ≤ ζ then
        θ P R (P.ζa ε) ζ ε * θInf P R (P.ζa ε) ε * Finf (-Real.sqrt (2 * ε)) else 0) +
      ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε * n s * energyMaxwellian P s ε := by rw [FplusStep]

lemma FminusStep_def (P : Potential) (R : RelaxationTime) (Finf n : ℝ → ℝ) (ζ ε : ℝ) :
    FminusStep P R Finf n ζ ε =
      (if 0 < ε ∧ P.ζa ε ≤ ζ then
        θInf P R ζ ε * Finf (-Real.sqrt (2 * ε)) else 0) +
      ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε * n s * energyMaxwellian P s ε := by rw [FminusStep]

lemma densityOf_def (P : Potential) (Fplus Fminus : ℝ → ℝ → ℝ) (ζ : ℝ) :
    densityOf P Fplus Fminus ζ =
      ∫ ε in Ioi (P.W ζ), (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ)) := by
  rw [densityOf]

/-- Density iteration sequence `n^k` starting from `n^0 = 0` (Section 2.5, eq. (30)). -/
noncomputable def nIter (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | k + 1 => densityOf P
      (FplusStep P R Finf (nIter P R Finf k))
      (FminusStep P R Finf (nIter P R Finf k))

/-- Outgoing distribution iteration sequence `F_+^k` starting from `F_+^0 = 0` (eq. (31a)). -/
noncomputable def FplusIter (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0 => 0
  | k + 1 => FplusStep P R Finf (nIter P R Finf k)

/-- Incoming distribution iteration sequence `F_-^k` starting from `F_-^0 = 0` (eq. (31b)). -/
noncomputable def FminusIter (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0 => 0
  | k + 1 => FminusStep P R Finf (nIter P R Finf k)

@[simp]
lemma nIter_zero (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ : ℝ) :
    nIter P R Finf 0 ζ = 0 := by rw [nIter]; rfl

@[simp]
lemma nIter_succ (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (k : ℕ) (ζ : ℝ) :
    nIter P R Finf (k + 1) ζ =
      densityOf P (FplusStep P R Finf (nIter P R Finf k))
        (FminusStep P R Finf (nIter P R Finf k)) ζ := by rw [nIter]

@[simp]
lemma FplusIter_zero (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ ε : ℝ) :
    FplusIter P R Finf 0 ζ ε = 0 := by rw [FplusIter]; rfl

@[simp]
lemma FplusIter_succ (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (k : ℕ) (ζ ε : ℝ) :
    FplusIter P R Finf (k + 1) ζ ε = FplusStep P R Finf (nIter P R Finf k) ζ ε := by
  rw [FplusIter]

@[simp]
lemma FminusIter_zero (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ ε : ℝ) :
    FminusIter P R Finf 0 ζ ε = 0 := by rw [FminusIter]; rfl

@[simp]
lemma FminusIter_succ (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (k : ℕ) (ζ ε : ℝ) :
    FminusIter P R Finf (k + 1) ζ ε = FminusStep P R Finf (nIter P R Finf k) ζ ε := by
  rw [FminusIter]

lemma FplusStep_eq_zero_of_nonpos (P : Potential) (R : RelaxationTime)
    (Finf n : ℝ → ℝ) {ζ : ℝ} (hζ : ζ ≤ 0) (ε : ℝ) :
    FplusStep P R Finf n ζ ε = 0 := by
  have hnot : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => by
    linarith [P.ζa_pos (lt_trans P.WMin_neg' h.1).le, h.2]
  have hzero : (fun s => Kplus P R ζ s ε * n s * energyMaxwellian P s ε) = fun _ => 0 := by
    ext s; simp [Kplus_eq_zero_of_nonpos P R hζ]
  rw [FplusStep_def, hzero]; simp [hnot]

lemma FminusStep_eq_zero_of_nonpos (P : Potential) (R : RelaxationTime)
    (Finf n : ℝ → ℝ) {ζ : ℝ} (hζ : ζ ≤ 0) (ε : ℝ) :
    FminusStep P R Finf n ζ ε = 0 := by
  have hnot : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => by
    linarith [P.ζa_pos (lt_trans P.WMin_neg' h.1).le, h.2]
  have hzero : (fun s => Kminus P R ζ s ε * n s * energyMaxwellian P s ε) = fun _ => 0 := by
    ext s; simp [Kminus_eq_zero_of_nonpos P R hζ]
  rw [FminusStep_def, hzero]; simp [hnot]

/-! ### Turning-point continuity and mild transport equations -/

/-- Continuity at the left turning point `ζ_a(ε)` (eq. (28a)). -/
lemma FplusStep_at_ζa (P : Potential) (R : RelaxationTime) (Finf n : ℝ → ℝ) {ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_ne : ε ≠ 0) :
    FplusStep P R Finf n (P.ζa ε) ε = FminusStep P R Finf n (P.ζa ε) ε := by
  rw [FplusStep_def, FminusStep_def]
  congr 1
  · split_ifs <;> simp
  · refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [Kplus_at_ζa_eq_Kminus_at_ζa P R hε_lo hε_ne s]

/-- Continuity at the right turning point `ζ_b(ε)` for trapped energies `W_min < ε < 0`
(eq. (28b)). -/
lemma FminusStep_at_ζb (P : Potential) (R : RelaxationTime) (Finf n : ℝ → ℝ) {ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    FminusStep P R Finf n (P.ζb ε) ε = FplusStep P R Finf n (P.ζb ε) ε := by
  have hnot : ¬ (0 < ε ∧ P.ζa ε ≤ P.ζb ε) := fun h => not_lt.mpr h.1.le hε_hi
  rw [FminusStep_def, FplusStep_def]
  simp only [hnot, ↓reduceIte, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [Kminus_at_ζb_eq_Kplus_at_ζb P R hε_lo hε_hi s]

private lemma abs_mul_energyMaxwellian_le (P : Potential) {n : ℝ → ℝ} {C s ε : ℝ}
    (hs : 0 < s) (hn : ∀ t > 0, |n t| ≤ C * Real.exp (-P.W t)) :
    |n s * energyMaxwellian P s ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) := by
  rw [abs_mul, abs_of_pos (energyMaxwellian_pos P s ε), energyMaxwellian_def]
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε + P.W s) := by positivity
  refine (mul_le_mul_of_nonneg_right (hn s hs) hnn).trans_eq ?_
  have hexp : Real.exp (-P.W s) * Real.exp (-ε + P.W s) = Real.exp (-ε) := by
    rw [← Real.exp_add]; congr 1; ring
  calc C * Real.exp (-P.W s) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε + P.W s))
      = C * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-P.W s) * Real.exp (-ε + P.W s)) := by ring
    _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) := by rw [hexp]

private lemma integrableOn_mul_n_energyMaxwellian {P : Potential} {f n : ℝ → ℝ} {C ε : ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f s)
    (hn_meas : Measurable n) (hn_bd : ∀ s > 0, |n s| ≤ C * Real.exp (-P.W s)) :
    IntegrableOn (fun s => f s * n s * energyMaxwellian P s ε) (Ioi 0) := by
  set M : ℝ := C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε)
  have hcont_M : ContinuousOn (fun s => energyMaxwellian P s ε) (Ioi 0) := by
    have hfun : (fun s => energyMaxwellian P s ε) =
        fun s => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε + P.W s) :=
      funext fun s => energyMaxwellian_def P s ε
    rw [hfun]
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.add P.continuousOn_W))
  refine (hf.const_mul M).mono'
    ((hf.aestronglyMeasurable.mul hn_meas.aestronglyMeasurable).mul
      (hcont_M.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn s hs), mul_comm M (f s)]
  exact mul_le_mul_of_nonneg_left (abs_mul_energyMaxwellian_le P hs hn_bd) (hf_nn s hs)

/-- Integrability of `s ↦ K_+(ζ, s, ε) n(s) 𝓜(s, ε)` on `(0, ∞)` when `|n(s)| ≤ C e^{-W(s)}`. -/
lemma integrableOn_Kplus_mul (P : Potential) (R : RelaxationTime) {n : ℝ → ℝ} {C : ℝ}
    (hn_meas : Measurable n) (hn_bd : ∀ s > 0, |n s| ≤ C * Real.exp (-P.W s))
    (ζ ε : ℝ) :
    IntegrableOn (fun s => Kplus P R ζ s ε * n s * energyMaxwellian P s ε) (Ioi 0) :=
  integrableOn_mul_n_energyMaxwellian (integrableOn_Kplus P R ζ ε)
    (fun s _ => Kplus_nonneg P R ζ s ε) hn_meas hn_bd

/-- Integrability of `s ↦ K_-(ζ, s, ε) n(s) 𝓜(s, ε)` on `(0, ∞)` when `|n(s)| ≤ C e^{-W(s)}`. -/
lemma integrableOn_Kminus_mul (P : Potential) (R : RelaxationTime) {n : ℝ → ℝ} {C : ℝ}
    (hn_meas : Measurable n) (hn_bd : ∀ s > 0, |n s| ≤ C * Real.exp (-P.W s))
    (ζ ε : ℝ) :
    IntegrableOn (fun s => Kminus P R ζ s ε * n s * energyMaxwellian P s ε) (Ioi 0) :=
  integrableOn_mul_n_energyMaxwellian (integrableOn_Kminus P R ζ ε)
    (fun s _ => Kminus_nonneg P R ζ s ε) hn_meas hn_bd

/-- Mild characteristic transport equation for `F_+` (eq. (31a)). -/
lemma FplusStep_mild_eq (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ)
    {n : ℝ → ℝ} {C ε ζ : ℝ}
    (hn_meas : Measurable n) (hn_bd : ∀ s > 0, |n s| ≤ C * Real.exp (-P.W s))
    (hε_lo : P.WMin < ε) (hε_ne : ε ≠ 0) (hζ : P.ζa ε ≤ ζ) (hζ_hi : ε < 0 → ζ ≤ P.ζb ε) :
    FplusStep P R Finf n ζ ε = θ P R (P.ζa ε) ζ ε *
      (FminusStep P R Finf n (P.ζa ε) ε + ∫ s in P.ζa ε..ζ,
        θ P R s (P.ζa ε) ε * μ P R s ε * n s * energyMaxwellian P s ε) := by
  rw [← FplusStep_at_ζa P R Finf n hε_lo hε_ne]
  have ha_pos := P.ζa_pos hε_lo.le
  let g1 : ℝ → ℝ := fun s => θ P R (P.ζa ε) ζ ε * Kplus P R (P.ζa ε) s ε
  let g2 : ℝ → ℝ := (Ioo (P.ζa ε) ζ).indicator (fun s => θ P R s ζ ε * μ P R s ε)
  have hKsplit : ∀ s : ℝ, Kplus P R ζ s ε = g1 s + g2 s := fun s => by
    have hfalse : ¬ (P.ζa ε < s ∧ s < P.ζa ε) := fun h => lt_asymm h.1 h.2
    rcases lt_or_gt_of_ne hε_ne with hneg | hpos
    · rw [Kplus_of_neg P R hε_lo hneg hζ (hζ_hi hneg)]
      simp only [g1, g2, Kplus_of_neg P R hε_lo hneg le_rfl (P.ζa_lt_ζb hε_lo hneg).le,
        θ_self, one_mul, hfalse, ↓reduceIte, add_zero, indicator_apply, mem_Ioo]
      split_ifs <;> ring
    · rw [Kplus_of_pos P R hpos hζ]
      simp only [g1, g2, Kplus_of_pos P R hpos le_rfl, θ_self, one_mul, hfalse, ↓reduceIte,
        add_zero, indicator_apply, mem_Ioo]
      split_ifs <;> ring
  have hg1_int := integrableOn_mul_n_energyMaxwellian
    ((integrableOn_Kplus P R (P.ζa ε) ε).const_mul (θ P R (P.ζa ε) ζ ε))
    (fun s _ => mul_nonneg (θ_pos _ _ _ _ _).le (Kplus_nonneg P R (P.ζa ε) s ε))
    hn_meas hn_bd (ε := ε)
  have hg2_base : IntegrableOn g2 (Ioi 0) := by
    refine integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1) ?_
    rcases lt_or_gt_of_ne hε_ne with hneg | hpos
    · exact integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le hζ
        (trapped_pos_in_Ioo P hε_lo hneg le_rfl (hζ_hi hneg))
        (intervalIntegrable_μ_of_neg P R hε_lo hneg
          ⟨le_rfl, (P.ζa_lt_ζb hε_lo hneg).le⟩ ⟨hζ, hζ_hi hneg⟩)
    · exact integrableOn_θ_left_mul_μ_Ioo P R ha_pos.le hζ (pos_in_Ioo P hpos le_rfl)
        (intervalIntegrable_μ_of_pos P R hpos le_rfl hζ)
  have hg2_int := integrableOn_mul_n_energyMaxwellian hg2_base (fun s hs => by
    simp only [g2, indicator_apply]; split_ifs
    · exact mul_nonneg (θ_pos _ _ _ _ _).le (μ_nonneg P R (mem_Ioi.mp hs).le)
    · exact le_rfl) hn_meas hn_bd (ε := ε)
  have hint_split :
      ∫ s in Ioi (0 : ℝ), Kplus P R ζ s ε * n s * energyMaxwellian P s ε =
        (∫ s in Ioi (0 : ℝ), g1 s * n s * energyMaxwellian P s ε) +
        ∫ s in Ioi (0 : ℝ), g2 s * n s * energyMaxwellian P s ε := by
    rw [← integral_add hg1_int hg2_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by rw [hKsplit s]; ring
  have h1_val :
      ∫ s in Ioi (0 : ℝ), g1 s * n s * energyMaxwellian P s ε =
        θ P R (P.ζa ε) ζ ε *
          ∫ s in Ioi (0 : ℝ), Kplus P R (P.ζa ε) s ε * n s * energyMaxwellian P s ε := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp only [g1]; ring
  have h2_val :
      ∫ s in Ioi (0 : ℝ), g2 s * n s * energyMaxwellian P s ε =
        θ P R (P.ζa ε) ζ ε * ∫ s in P.ζa ε..ζ,
          θ P R s (P.ζa ε) ε * μ P R s ε * n s * energyMaxwellian P s ε := by
    have hrew : (fun s => g2 s * n s * energyMaxwellian P s ε) =
        (Ioo (P.ζa ε) ζ).indicator
          (fun s => θ P R s ζ ε * μ P R s ε * n s * energyMaxwellian P s ε) := by
      ext s; simp only [g2, indicator_apply]; split_ifs <;> ring
    rw [hrew, setIntegral_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans ha_pos hs.1),
      intervalIntegral.integral_of_le hζ, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hθ : θ P R s (P.ζa ε) ε * θ P R (P.ζa ε) ζ ε = θ P R s ζ ε := by
      rcases lt_or_gt_of_ne hε_ne with hneg | hpos
      · exact θ_mul_θ P R
          (intervalIntegrable_μ_of_neg P R hε_lo hneg
            ⟨hs.1.le, le_trans hs.2.le (hζ_hi hneg)⟩ ⟨le_rfl, (P.ζa_lt_ζb hε_lo hneg).le⟩)
          (intervalIntegrable_μ_of_neg P R hε_lo hneg
            ⟨le_rfl, (P.ζa_lt_ζb hε_lo hneg).le⟩ ⟨hζ, hζ_hi hneg⟩)
      · exact θ_mul_θ P R
          (intervalIntegrable_μ_of_pos P R hpos hs.1.le le_rfl)
          (intervalIntegrable_μ_of_pos P R hpos le_rfl hζ)
    rw [← hθ]; ring
  rw [FplusStep_def, FplusStep_def, hint_split, h1_val, h2_val]
  rcases lt_or_gt_of_ne hε_ne with hneg | hpos
  · have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => not_lt.mpr h.1.le hneg
    have hnot2 : ¬ (0 < ε ∧ P.ζa ε ≤ P.ζa ε) := fun h => not_lt.mpr h.1.le hneg
    simp only [hnot1, hnot2, ↓reduceIte]; ring
  · simp only [hpos, hζ, le_rfl, and_self, ↓reduceIte, θ_self, one_mul]; ring

/-- Mild characteristic transport equation for `F_-` when `ε > 0` (eq. (31b)). -/
lemma FminusStep_mild_pos_eq (P : Potential) (R : RelaxationTime) (Finf n : ℝ → ℝ)
    {ε ζ : ℝ} (hε : 0 < ε) (hζ : P.ζa ε ≤ ζ) :
    FminusStep P R Finf n ζ ε =
      θInf P R ζ ε * Finf (-Real.sqrt (2 * ε)) +
      ∫ s in Ioi ζ, θ P R ζ s ε * μ P R s ε * n s * energyMaxwellian P s ε := by
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hζ
  rw [FminusStep_def]
  simp only [hε, hζ, and_self, ↓reduceIte]
  congr 1
  have hfun : (fun s => Kminus P R ζ s ε * n s * energyMaxwellian P s ε) =
      (Ioi ζ).indicator (fun s => θ P R ζ s ε * μ P R s ε * n s * energyMaxwellian P s ε) := by
    ext s; rw [Kminus_of_pos P R hε hζ, indicator_apply]; simp only [mem_Ioi]; split_ifs <;> ring
  rw [hfun, setIntegral_indicator_subset measurableSet_Ioi (Ioi_subset_Ioi hζ_pos.le)]

/-- Mild characteristic transport equation for `F_-` when `W_min < ε < 0` (eq. (31b)). -/
lemma FminusStep_mild_neg_eq (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ)
    {n : ℝ → ℝ} {C ε ζ : ℝ}
    (hn_meas : Measurable n) (hn_bd : ∀ s > 0, |n s| ≤ C * Real.exp (-P.W s))
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) (hζ : ζ ∈ Icc (P.ζa ε) (P.ζb ε)) :
    FminusStep P R Finf n ζ ε = θ P R ζ (P.ζb ε) ε *
      (FplusStep P R Finf n (P.ζb ε) ε + ∫ s in ζ..P.ζb ε,
        θ P R (P.ζb ε) s ε * μ P R s ε * n s * energyMaxwellian P s ε) := by
  rw [← FminusStep_at_ζb P R Finf n hε_lo hε_hi]
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (P.ζa_pos hε_lo.le) hζ.1
  have hlt := P.ζa_lt_ζb hε_lo hε_hi
  let g1 : ℝ → ℝ := (Ioo ζ (P.ζb ε)).indicator (fun s => θ P R ζ s ε * μ P R s ε)
  let g2 : ℝ → ℝ := fun s => θ P R ζ (P.ζb ε) ε * Kminus P R (P.ζb ε) s ε
  have hKsplit : ∀ s : ℝ, Kminus P R ζ s ε = g1 s + g2 s := fun s => by
    have hfalse : ¬ (P.ζb ε < s ∧ s < P.ζb ε) := fun h => lt_asymm h.1 h.2
    rw [Kminus_of_neg P R hε_lo hε_hi hζ.1 hζ.2]
    simp only [g1, g2, Kminus_of_neg P R hε_lo hε_hi hlt.le le_rfl, θ_self, one_mul,
      hfalse, ↓reduceIte, zero_add, indicator_apply, mem_Ioo]
    split_ifs <;> ring
  have hg1_int := integrableOn_mul_n_energyMaxwellian
    (integrableOn_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans hζ_pos hs.1)
      (integrableOn_θ_right_mul_μ_Ioo P R hζ_pos.le hζ.2
        (trapped_pos_in_Ioo P hε_lo hε_hi hζ.1 le_rfl)
        (intervalIntegrable_μ_of_neg P R hε_lo hε_hi hζ ⟨hlt.le, le_rfl⟩)))
    (fun s hs => by
      simp only [indicator_apply]; split_ifs
      · exact mul_nonneg (θ_pos _ _ _ _ _).le (μ_nonneg P R (mem_Ioi.mp hs).le)
      · exact le_rfl) hn_meas hn_bd (ε := ε)
  have hg2_int := integrableOn_mul_n_energyMaxwellian
    ((integrableOn_Kminus P R (P.ζb ε) ε).const_mul (θ P R ζ (P.ζb ε) ε))
    (fun s _ => mul_nonneg (θ_pos _ _ _ _ _).le (Kminus_nonneg P R (P.ζb ε) s ε))
    hn_meas hn_bd (ε := ε)
  have hint_split :
      ∫ s in Ioi (0 : ℝ), Kminus P R ζ s ε * n s * energyMaxwellian P s ε =
        (∫ s in Ioi (0 : ℝ), g1 s * n s * energyMaxwellian P s ε) +
        ∫ s in Ioi (0 : ℝ), g2 s * n s * energyMaxwellian P s ε := by
    rw [← integral_add hg1_int hg2_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by rw [hKsplit s]; ring
  have h1_val :
      ∫ s in Ioi (0 : ℝ), g1 s * n s * energyMaxwellian P s ε =
        θ P R ζ (P.ζb ε) ε * ∫ s in ζ..P.ζb ε,
          θ P R (P.ζb ε) s ε * μ P R s ε * n s * energyMaxwellian P s ε := by
    have hrew : (fun s => g1 s * n s * energyMaxwellian P s ε) =
        (Ioo ζ (P.ζb ε)).indicator
          (fun s => θ P R ζ s ε * μ P R s ε * n s * energyMaxwellian P s ε) := by
      ext s; simp only [g1, indicator_apply]; split_ifs <;> ring
    rw [hrew, setIntegral_indicator_subset measurableSet_Ioo (fun _ hs => lt_trans hζ_pos hs.1),
      intervalIntegral.integral_of_le hζ.2, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hθ : θ P R ζ (P.ζb ε) ε * θ P R (P.ζb ε) s ε = θ P R ζ s ε :=
      θ_mul_θ P R
        (intervalIntegrable_μ_of_neg P R hε_lo hε_hi hζ ⟨hlt.le, le_rfl⟩)
        (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨hlt.le, le_rfl⟩
          ⟨le_trans hζ.1 hs.1.le, hs.2.le⟩)
    rw [← hθ]; ring
  have h2_val :
      ∫ s in Ioi (0 : ℝ), g2 s * n s * energyMaxwellian P s ε =
        θ P R ζ (P.ζb ε) ε *
          ∫ s in Ioi (0 : ℝ), Kminus P R (P.ζb ε) s ε * n s * energyMaxwellian P s ε := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp only [g2]; ring
  have hnot1 : ¬ (0 < ε ∧ P.ζa ε ≤ ζ) := fun h => not_lt.mpr h.1.le hε_hi
  have hnot2 : ¬ (0 < ε ∧ P.ζa ε ≤ P.ζb ε) := fun h => not_lt.mpr h.1.le hε_hi
  rw [FminusStep_def, FminusStep_def, hint_split, h1_val, h2_val]
  simp only [hnot1, hnot2, ↓reduceIte]; ring

/-! ### Joint measurability of kernels, one-step operators, and iterates -/

private lemma measurable_indicator_of_continuousOn {f : ℝ → ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hf : ContinuousOn f S) :
    Measurable (S.indicator f) := by
  classical
  intro U hU
  have hpre : S.indicator f ⁻¹' U =
      ((↑) : S → ℝ) '' ((S.domRestrict f) ⁻¹' U) ∪ (Sᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
    ext x
    simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_compl_iff,
      Subtype.exists, domRestrict_apply, exists_and_right, exists_eq_right]
    by_cases hx : x ∈ S
    · simp [hx]
    · split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf).measurable hU)
  · split_ifs
    · exact hS.compl.inter MeasurableSet.univ
    · simp

private noncomputable def W0 (P : Potential) : ℝ → ℝ := (Ioi 0).indicator P.W
private noncomputable def τ0 (R : RelaxationTime) : ℝ → ℝ := (Ici 0).indicator R.τ

private lemma measurable_W0 (P : Potential) : Measurable (W0 P) :=
  measurable_indicator_of_continuousOn measurableSet_Ioi P.continuousOn_W

private lemma measurable_τ0 (R : RelaxationTime) : Measurable (τ0 R) :=
  measurable_indicator_of_continuousOn measurableSet_Ici R.continuousOn_τ

private noncomputable def μ0 (P : Potential) (R : RelaxationTime) (s ε : ℝ) : ℝ :=
  if 0 < s then (τ0 R s * Real.sqrt (2 * (ε - W0 P s)))⁻¹ else 0

private lemma μ0_eq_μ (P : Potential) (R : RelaxationTime) {s : ℝ} (hs : 0 < s) (ε : ℝ) :
    μ0 P R s ε = μ P R s ε := by
  simp only [μ0, hs, ↓reduceIte, τ0, W0, indicator_of_mem (mem_Ici.mpr hs.le),
    indicator_of_mem (mem_Ioi.mpr hs), μ_def]

private lemma measurable_μ0 (P : Potential) (R : RelaxationTime) :
    Measurable (fun p : ℝ × ℝ => μ0 P R p.1 p.2) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((((measurable_τ0 R).comp measurable_fst).mul
      (((measurable_snd.sub ((measurable_W0 P).comp measurable_fst)).const_mul 2).sqrt)).inv)
    measurable_const

private noncomputable def θ0 (P : Potential) (R : RelaxationTime) (a b ε : ℝ) : ℝ :=
  Real.exp (-(∫ s in a..b, μ0 P R s ε))

private lemma θ0_eq_θ (P : Potential) (R : RelaxationTime) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ε : ℝ) :
    θ0 P R a b ε = θ P R a b ε := by
  rw [θ0, θ_def]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s hs
  have hs_pos : 0 < s := (mem_uIoc.mp hs).elim
    (fun h => lt_of_le_of_lt ha h.1) (fun h => lt_of_le_of_lt hb h.1)
  exact μ0_eq_μ P R hs_pos ε

private lemma measurable_Ioc_μ0 (P : Potential) (R : RelaxationTime) :
    Measurable (fun p : ℝ × ℝ × ℝ => ∫ s in Ioc p.1 p.2.1, μ0 P R s p.2.2) := by
  have hrew : (fun p : ℝ × ℝ × ℝ => ∫ s in Ioc p.1 p.2.1, μ0 P R s p.2.2) =
      fun p => ∫ s : ℝ, if p.1 < s ∧ s ≤ p.2.1 then μ0 P R s p.2.2 else 0 := by
    ext p; rw [← integral_indicator measurableSet_Ioc]; simp [indicator_apply, mem_Ioc]
  rw [hrew]
  have hμ : Measurable (fun q : (ℝ × ℝ × ℝ) × ℝ => μ0 P R q.2 q.1.2.2) :=
    (measurable_μ0 P R).comp
      (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hset : MeasurableSet {q : (ℝ × ℝ × ℝ) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ q.1.2.1} :=
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  exact (Measurable.ite hset hμ measurable_const).stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma measurable_θ0 (P : Potential) (R : RelaxationTime) :
    Measurable (fun p : ℝ × ℝ × ℝ => θ0 P R p.1 p.2.1 p.2.2) := by
  have h1 := measurable_Ioc_μ0 P R
  have h2 : Measurable (fun p : ℝ × ℝ × ℝ => ∫ s in Ioc p.2.1 p.1, μ0 P R s p.2.2) :=
    h1.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hsub : (fun p : ℝ × ℝ × ℝ => ∫ s in p.1..p.2.1, μ0 P R s p.2.2) =
      fun p => (∫ s in Ioc p.1 p.2.1, μ0 P R s p.2.2) - ∫ s in Ioc p.2.1 p.1, μ0 P R s p.2.2 := by
    ext ⟨a, b, ε⟩
    rcases le_total a b with h | h
    · rw [intervalIntegral.integral_of_le h, Ioc_eq_empty (not_lt.mpr h),
        setIntegral_empty, sub_zero]
    · rw [intervalIntegral.integral_of_ge h, Ioc_eq_empty (not_lt.mpr h),
        setIntegral_empty, zero_sub]
  have hmeas : Measurable (fun p : ℝ × ℝ × ℝ => ∫ s in p.1..p.2.1, μ0 P R s p.2.2) := by
    rw [hsub]; exact h1.sub h2
  exact Real.continuous_exp.measurable.comp hmeas.neg

private noncomputable def θInf0 (P : Potential) (R : RelaxationTime) (a ε : ℝ) : ℝ :=
  Real.exp (-(∫ s in Ioi a, μ0 P R s ε))

private lemma θInf0_eq_θInf (P : Potential) (R : RelaxationTime) {a : ℝ} (ha : 0 ≤ a) (ε : ℝ) :
    θInf0 P R a ε = θInf P R a ε := by
  rw [θInf0, θInf_def]; congr 2
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => μ0_eq_μ P R (lt_of_le_of_lt ha hs) ε

private lemma measurable_θInf0 (P : Potential) (R : RelaxationTime) :
    Measurable (fun p : ℝ × ℝ => θInf0 P R p.1 p.2) := by
  have hrew : (fun p : ℝ × ℝ => ∫ s in Ioi p.1, μ0 P R s p.2) =
      fun p => ∫ s : ℝ, if p.1 < s then μ0 P R s p.2 else 0 := by
    ext p; rw [← integral_indicator measurableSet_Ioi]; simp [indicator_apply, mem_Ioi]
  have hμ : Measurable (fun q : (ℝ × ℝ) × ℝ => μ0 P R q.2 q.1.2) :=
    (measurable_μ0 P R).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hint : Measurable (fun p : ℝ × ℝ => ∫ s in Ioi p.1, μ0 P R s p.2) := by
    rw [hrew]
    exact (Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)
      hμ measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  exact Real.continuous_exp.measurable.comp hint.neg

private noncomputable def θDenom0 (P : Potential) (R : RelaxationTime) (ε : ℝ) : ℝ :=
  θ0 P R (P.ζb ε) (P.ζa ε) ε - θ0 P R (P.ζa ε) (P.ζb ε) ε

private lemma measurable_θDenom0 (P : Potential) (R : RelaxationTime) :
    Measurable (θDenom0 P R) :=
  ((measurable_θ0 P R).comp (P.measurable_ζb.prodMk (P.measurable_ζa.prodMk measurable_id))).sub
    ((measurable_θ0 P R).comp (P.measurable_ζa.prodMk (P.measurable_ζb.prodMk measurable_id)))

/-- Joint measurability of `K_+(ζ, s, ε)` on `ℝ × ℝ × ℝ`. -/
lemma measurable_Kplus_uncurry (P : Potential) (R : RelaxationTime) :
    Measurable (fun p : ℝ × ℝ × ℝ => Kplus P R p.1 p.2.1 p.2.2) := by
  let f : ℝ × ℝ × ℝ → ℝ := fun p =>
    if 0 < p.2.2 ∧ P.ζa p.2.2 ≤ p.1 then
      (if P.ζa p.2.2 < p.2.1 then
        θ0 P R (P.ζa p.2.2) p.1 p.2.2 * θ0 P R (P.ζa p.2.2) p.2.1 p.2.2 *
          μ0 P R p.2.1 p.2.2 else 0) +
      (if P.ζa p.2.2 < p.2.1 ∧ p.2.1 < p.1 then
        θ0 P R p.2.1 p.1 p.2.2 * μ0 P R p.2.1 p.2.2 else 0)
    else if P.WMin < p.2.2 ∧ p.2.2 < 0 ∧ P.ζa p.2.2 ≤ p.1 ∧ p.1 ≤ P.ζb p.2.2 then
      (if P.ζa p.2.2 < p.2.1 ∧ p.2.1 < P.ζb p.2.2 then
        θ0 P R (P.ζa p.2.2) p.1 p.2.2 *
          ((θ0 P R p.2.1 (P.ζb p.2.2) p.2.2 + θ0 P R (P.ζb p.2.2) p.2.1 p.2.2) *
            μ0 P R p.2.1 p.2.2 / θDenom0 P R p.2.2) else 0) +
      (if P.ζa p.2.2 < p.2.1 ∧ p.2.1 < p.1 then
        θ0 P R p.2.1 p.1 p.2.2 * μ0 P R p.2.1 p.2.2 else 0)
    else 0
  have heq : (fun p : ℝ × ℝ × ℝ => Kplus P R p.1 p.2.1 p.2.2) = f := by
    ext ⟨ζ, s, ε⟩; simp only [f]
    by_cases h1 : 0 < ε ∧ P.ζa ε ≤ ζ
    · rw [Kplus_of_pos P R h1.1 h1.2, ite_eq_left_iff.mpr (fun h => absurd h1 h)]
      have ha := P.ζa_pos (lt_trans P.WMin_neg' h1.1).le
      have hζ := le_trans ha.le h1.2
      congr 1
      · by_cases hs : P.ζa ε < s
        · simp only [hs, ↓reduceIte]
          rw [θ0_eq_θ P R ha.le hζ, θ0_eq_θ P R ha.le (lt_trans ha hs).le,
            μ0_eq_μ P R (lt_trans ha hs)]
        · simp only [hs, ↓reduceIte]
      · by_cases hs : P.ζa ε < s ∧ s < ζ
        · simp only [hs, and_self, ↓reduceIte]
          rw [θ0_eq_θ P R (lt_trans ha hs.1).le hζ, μ0_eq_μ P R (lt_trans ha hs.1)]
        · simp only [hs, ↓reduceIte]
    · by_cases h2 : P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε
      · rw [Kplus_of_neg P R h2.1 h2.2.1 h2.2.2.1 h2.2.2.2,
          ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_left_iff.mpr (fun h => absurd h2 h)]
        have ha := P.ζa_pos h2.1.le
        have hb := P.ζb_pos h2.1.le h2.2.1
        have hζ := le_trans ha.le h2.2.2.1
        congr 1
        · by_cases hs : P.ζa ε < s ∧ s < P.ζb ε
          · simp only [hs, and_self, ↓reduceIte]
            have hs_pos := lt_trans ha hs.1
            rw [θ0_eq_θ P R ha.le hζ, θ0_eq_θ P R hs_pos.le hb.le, θ0_eq_θ P R hb.le hs_pos.le,
              μ0_eq_μ P R hs_pos, θDenom0, θ0_eq_θ P R hb.le ha.le, θ0_eq_θ P R ha.le hb.le,
              θDenom_def]
          · simp only [hs, ↓reduceIte]
        · by_cases hs : P.ζa ε < s ∧ s < ζ
          · simp only [hs, and_self, ↓reduceIte]
            rw [θ0_eq_θ P R (lt_trans ha hs.1).le hζ, μ0_eq_μ P R (lt_trans ha hs.1)]
          · simp only [hs, ↓reduceIte]
      · simp only [Kplus_def, h1, h2, ↓reduceIte]
  rw [heq]
  have mζ : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
  have ms : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
  have mε : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.comp measurable_snd
  have mζa := P.measurable_ζa.comp mε
  have mζb := P.measurable_ζb.comp mε
  have mμ0 := (measurable_μ0 P R).comp (ms.prodMk mε)
  have mθ : ∀ {a b : ℝ × ℝ × ℝ → ℝ}, Measurable a → Measurable b →
      Measurable (fun p => θ0 P R (a p) (b p) p.2.2) := fun ha hb =>
    (measurable_θ0 P R).comp (ha.prodMk (hb.prodMk mε))
  refine Measurable.ite ((measurableSet_lt measurable_const mε).inter (measurableSet_le mζa mζ))
    ((Measurable.ite (measurableSet_lt mζa ms) (((mθ mζa mζ).mul (mθ mζa ms)).mul mμ0)
      measurable_const).add
      (Measurable.ite ((measurableSet_lt mζa ms).inter (measurableSet_lt ms mζ))
        ((mθ ms mζ).mul mμ0) measurable_const))
    (Measurable.ite ((measurableSet_lt measurable_const mε).inter
      ((measurableSet_lt mε measurable_const).inter
        ((measurableSet_le mζa mζ).inter (measurableSet_le mζ mζb))))
      ((Measurable.ite ((measurableSet_lt mζa ms).inter (measurableSet_lt ms mζb))
        ((mθ mζa mζ).mul ((((mθ ms mζb).add (mθ mζb ms)).mul mμ0).div
          ((measurable_θDenom0 P R).comp mε))) measurable_const).add
        (Measurable.ite ((measurableSet_lt mζa ms).inter (measurableSet_lt ms mζ))
          ((mθ ms mζ).mul mμ0) measurable_const))
      measurable_const)

/-- Joint measurability of `K_-(ζ, s, ε)` on `ℝ × ℝ × ℝ`. -/
lemma measurable_Kminus_uncurry (P : Potential) (R : RelaxationTime) :
    Measurable (fun p : ℝ × ℝ × ℝ => Kminus P R p.1 p.2.1 p.2.2) := by
  let f : ℝ × ℝ × ℝ → ℝ := fun p =>
    if 0 < p.2.2 ∧ P.ζa p.2.2 ≤ p.1 then
      if p.1 < p.2.1 then θ0 P R p.1 p.2.1 p.2.2 * μ0 P R p.2.1 p.2.2 else 0
    else if P.WMin < p.2.2 ∧ p.2.2 < 0 ∧ P.ζa p.2.2 ≤ p.1 ∧ p.1 ≤ P.ζb p.2.2 then
      (if p.1 < p.2.1 ∧ p.2.1 < P.ζb p.2.2 then
        θ0 P R p.1 p.2.1 p.2.2 * μ0 P R p.2.1 p.2.2 else 0) +
      (if P.ζa p.2.2 < p.2.1 ∧ p.2.1 < P.ζb p.2.2 then
        θ0 P R p.1 (P.ζb p.2.2) p.2.2 *
          ((θ0 P R p.2.1 (P.ζa p.2.2) p.2.2 + θ0 P R (P.ζa p.2.2) p.2.1 p.2.2) *
            μ0 P R p.2.1 p.2.2 / θDenom0 P R p.2.2) else 0)
    else 0
  have heq : (fun p : ℝ × ℝ × ℝ => Kminus P R p.1 p.2.1 p.2.2) = f := by
    ext ⟨ζ, s, ε⟩; simp only [f]
    by_cases h1 : 0 < ε ∧ P.ζa ε ≤ ζ
    · rw [Kminus_of_pos P R h1.1 h1.2, ite_eq_left_iff.mpr (fun h => absurd h1 h)]
      have hζ := lt_of_lt_of_le (P.ζa_pos (lt_trans P.WMin_neg' h1.1).le) h1.2
      by_cases hs : ζ < s
      · simp only [hs, ↓reduceIte]
        rw [θ0_eq_θ P R hζ.le (lt_trans hζ hs).le, μ0_eq_μ P R (lt_trans hζ hs)]
      · simp only [hs, ↓reduceIte]
    · by_cases h2 : P.WMin < ε ∧ ε < 0 ∧ P.ζa ε ≤ ζ ∧ ζ ≤ P.ζb ε
      · rw [Kminus_of_neg P R h2.1 h2.2.1 h2.2.2.1 h2.2.2.2,
          ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_left_iff.mpr (fun h => absurd h2 h)]
        have ha := P.ζa_pos h2.1.le
        have hb := P.ζb_pos h2.1.le h2.2.1
        have hζ := lt_of_lt_of_le ha h2.2.2.1
        congr 1
        · by_cases hs : ζ < s ∧ s < P.ζb ε
          · simp only [hs, and_self, ↓reduceIte]
            rw [θ0_eq_θ P R hζ.le (lt_trans hζ hs.1).le, μ0_eq_μ P R (lt_trans hζ hs.1)]
          · simp only [hs, ↓reduceIte]
        · by_cases hs : P.ζa ε < s ∧ s < P.ζb ε
          · simp only [hs, and_self, ↓reduceIte]
            have hs_pos := lt_trans ha hs.1
            rw [θ0_eq_θ P R hζ.le hb.le, θ0_eq_θ P R hs_pos.le ha.le, θ0_eq_θ P R ha.le hs_pos.le,
              μ0_eq_μ P R hs_pos, θDenom0, θ0_eq_θ P R hb.le ha.le, θ0_eq_θ P R ha.le hb.le,
              θDenom_def]
          · simp only [hs, ↓reduceIte]
      · simp only [Kminus_def, h1, h2, ↓reduceIte]
  rw [heq]
  have mζ : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
  have ms : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
  have mε : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.comp measurable_snd
  have mζa := P.measurable_ζa.comp mε
  have mζb := P.measurable_ζb.comp mε
  have mμ0 := (measurable_μ0 P R).comp (ms.prodMk mε)
  have mθ : ∀ {a b : ℝ × ℝ × ℝ → ℝ}, Measurable a → Measurable b →
      Measurable (fun p => θ0 P R (a p) (b p) p.2.2) := fun ha hb =>
    (measurable_θ0 P R).comp (ha.prodMk (hb.prodMk mε))
  refine Measurable.ite ((measurableSet_lt measurable_const mε).inter (measurableSet_le mζa mζ))
    (Measurable.ite (measurableSet_lt mζ ms) ((mθ mζ ms).mul mμ0) measurable_const)
    (Measurable.ite ((measurableSet_lt measurable_const mε).inter
      ((measurableSet_lt mε measurable_const).inter
        ((measurableSet_le mζa mζ).inter (measurableSet_le mζ mζb))))
      ((Measurable.ite ((measurableSet_lt mζ ms).inter (measurableSet_lt ms mζb))
        ((mθ mζ ms).mul mμ0) measurable_const).add
        (Measurable.ite ((measurableSet_lt mζa ms).inter (measurableSet_lt ms mζb))
          ((mθ mζ mζb).mul ((((mθ ms mζa).add (mθ mζa ms)).mul mμ0).div
            ((measurable_θDenom0 P R).comp mε))) measurable_const))
      measurable_const)

private lemma measurable_kernel_integral (P : Potential) {K : ℝ → ℝ → ℝ → ℝ} {n : ℝ → ℝ}
    (hK : Measurable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2)) (hn : Measurable n) :
    Measurable (fun p : ℝ × ℝ =>
      ∫ s in Ioi (0 : ℝ), K p.1 s p.2 * n s * energyMaxwellian P s p.2) := by
  have hrew : (fun p : ℝ × ℝ =>
      ∫ s in Ioi (0 : ℝ), K p.1 s p.2 * n s * energyMaxwellian P s p.2) =
      fun p : ℝ × ℝ => ∫ s : ℝ,
        if 0 < s then K p.1 s p.2 * n s *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 + W0 P s)) else 0 := by
    ext ⟨ζ, ε⟩
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext s; simp only [indicator_apply, mem_Ioi]
    split_ifs with hs
    · rw [energyMaxwellian_def, W0, indicator_of_mem (mem_Ioi.mpr hs)]
    · rfl
  rw [hrew]
  have hK' : Measurable (fun q : (ℝ × ℝ) × ℝ => K q.1.1 q.2 q.1.2) :=
    hK.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hM : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-q.1.2 + W0 P q.2)) :=
    measurable_const.mul (Real.continuous_exp.measurable.comp
      ((measurable_snd.comp measurable_fst).neg.add ((measurable_W0 P).comp measurable_snd)))
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((hK'.mul (hn.comp measurable_snd)).mul hM) measurable_const).stronglyMeasurable
    |>.integral_prod_right'.measurable

/-- Joint measurability of `FplusStep P R Finf n` when `Finf` and `n` are measurable. -/
lemma measurable_FplusStep (P : Potential) (R : RelaxationTime) {Finf n : ℝ → ℝ}
    (hFinf : Measurable Finf) (hn : Measurable n) :
    Measurable (Function.uncurry (FplusStep P R Finf n)) := by
  have hfun : Function.uncurry (FplusStep P R Finf n) = fun p : ℝ × ℝ =>
      (if 0 < p.2 ∧ P.ζa p.2 ≤ p.1 then
        θ0 P R (P.ζa p.2) p.1 p.2 * θInf0 P R (P.ζa p.2) p.2 *
          Finf (-Real.sqrt (2 * p.2)) else 0) +
      ∫ s in Ioi (0 : ℝ), Kplus P R p.1 s p.2 * n s * energyMaxwellian P s p.2 := by
    ext ⟨ζ, ε⟩; rw [Function.uncurry_apply_pair, FplusStep_def]
    congr 1; split_ifs with h
    · have ha := P.ζa_pos (lt_trans P.WMin_neg' h.1).le
      rw [θ0_eq_θ P R ha.le (le_trans ha.le h.2), θInf0_eq_θInf P R ha.le]
    · rfl
  rw [hfun]
  have mζa : Measurable (fun p : ℝ × ℝ => P.ζa p.2) := P.measurable_ζa.comp measurable_snd
  refine (Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le mζa measurable_fst))
    ((((measurable_θ0 P R).comp (mζa.prodMk (measurable_fst.prodMk measurable_snd))).mul
      ((measurable_θInf0 P R).comp (mζa.prodMk measurable_snd))).mul
      (hFinf.comp ((measurable_snd.const_mul 2).sqrt.neg))) measurable_const).add
    (measurable_kernel_integral P (measurable_Kplus_uncurry P R) hn)

/-- Joint measurability of `FminusStep P R Finf n` when `Finf` and `n` are measurable. -/
lemma measurable_FminusStep (P : Potential) (R : RelaxationTime) {Finf n : ℝ → ℝ}
    (hFinf : Measurable Finf) (hn : Measurable n) :
    Measurable (Function.uncurry (FminusStep P R Finf n)) := by
  have hfun : Function.uncurry (FminusStep P R Finf n) = fun p : ℝ × ℝ =>
      (if 0 < p.2 ∧ P.ζa p.2 ≤ p.1 then
        θInf0 P R p.1 p.2 * Finf (-Real.sqrt (2 * p.2)) else 0) +
      ∫ s in Ioi (0 : ℝ), Kminus P R p.1 s p.2 * n s * energyMaxwellian P s p.2 := by
    ext ⟨ζ, ε⟩; rw [Function.uncurry_apply_pair, FminusStep_def]
    congr 1; split_ifs with h
    · have ha := P.ζa_pos (lt_trans P.WMin_neg' h.1).le
      rw [θInf0_eq_θInf P R (le_trans ha.le h.2)]
    · rfl
  rw [hfun]
  refine (Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le (P.measurable_ζa.comp measurable_snd) measurable_fst))
    ((measurable_θInf0 P R).mul (hFinf.comp ((measurable_snd.const_mul 2).sqrt.neg)))
    measurable_const).add (measurable_kernel_integral P (measurable_Kminus_uncurry P R) hn)

/-- Measurability of `densityOf P Fplus Fminus` when `Fplus` and `Fminus` are jointly measurable
and vanish for `ζ ≤ 0`. -/
lemma measurable_densityOf (P : Potential) {Fplus Fminus : ℝ → ℝ → ℝ}
    (hFp : Measurable (Function.uncurry Fplus))
    (hFm : Measurable (Function.uncurry Fminus))
    (hzero : ∀ ζ ≤ 0, ∀ ε, Fplus ζ ε = 0 ∧ Fminus ζ ε = 0) :
    Measurable (densityOf P Fplus Fminus) := by
  have hrew : densityOf P Fplus Fminus = fun ζ : ℝ =>
      ∫ ε : ℝ, if W0 P ζ < ε then
        (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - W0 P ζ)) else 0 := by
    ext ζ; rw [densityOf_def]
    by_cases hζ : 0 < ζ
    · rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext ε
      rw [W0, indicator_of_mem (mem_Ioi.mpr hζ)]
      simp only [indicator_apply, mem_Ioi]
    · have hle : ζ ≤ 0 := not_lt.mp hζ
      have hlhs : (fun ε => (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ))) =
          fun _ => 0 := by ext ε; simp [(hzero ζ hle ε).1, (hzero ζ hle ε).2]
      have hrhs : (fun ε => if W0 P ζ < ε then
          (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - W0 P ζ)) else 0) = fun _ => 0 := by
        ext ε; simp [(hzero ζ hle ε).1, (hzero ζ hle ε).2]
      rw [hlhs, hrhs, integral_zero, integral_zero]
  rw [hrew]
  exact (Measurable.ite (measurableSet_lt ((measurable_W0 P).comp measurable_fst) measurable_snd)
    ((hFm.add hFp).div
      (((measurable_snd.sub ((measurable_W0 P).comp measurable_fst)).const_mul 2).sqrt))
    measurable_const).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of the density iterates `n^k` for every `k : ℕ`. -/
lemma measurable_nIter (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    (hFinf : Measurable Finf) : ∀ k : ℕ, Measurable (nIter P R Finf k)
  | 0 => by rw [show nIter P R Finf 0 = 0 from funext (nIter_zero P R Finf)]; exact measurable_const
  | k + 1 => by
      rw [show nIter P R Finf (k + 1) = densityOf P (FplusStep P R Finf (nIter P R Finf k))
        (FminusStep P R Finf (nIter P R Finf k)) from funext (nIter_succ P R Finf k)]
      have hk := measurable_nIter P R hFinf k
      exact measurable_densityOf P (measurable_FplusStep P R hFinf hk)
        (measurable_FminusStep P R hFinf hk)
        (fun ζ hζ ε => ⟨FplusStep_eq_zero_of_nonpos P R Finf _ hζ ε,
          FminusStep_eq_zero_of_nonpos P R Finf _ hζ ε⟩)

/-- Joint measurability of `F_+^k` for every `k : ℕ`. -/
lemma measurable_FplusIter (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    (hFinf : Measurable Finf) : ∀ k : ℕ, Measurable (Function.uncurry (FplusIter P R Finf k))
  | 0 => by
      rw [show Function.uncurry (FplusIter P R Finf 0) = 0 from
        funext fun p => FplusIter_zero P R Finf p.1 p.2]
      exact measurable_const
  | k + 1 => by
      rw [show Function.uncurry (FplusIter P R Finf (k + 1)) =
        Function.uncurry (FplusStep P R Finf (nIter P R Finf k)) from
        funext fun p => FplusIter_succ P R Finf k p.1 p.2]
      exact measurable_FplusStep P R hFinf (measurable_nIter P R hFinf k)

/-- Joint measurability of `F_-^k` for every `k : ℕ`. -/
lemma measurable_FminusIter (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    (hFinf : Measurable Finf) : ∀ k : ℕ, Measurable (Function.uncurry (FminusIter P R Finf k))
  | 0 => by
      rw [show Function.uncurry (FminusIter P R Finf 0) = 0 from
        funext fun p => FminusIter_zero P R Finf p.1 p.2]
      exact measurable_const
  | k + 1 => by
      rw [show Function.uncurry (FminusIter P R Finf (k + 1)) =
        Function.uncurry (FminusStep P R Finf (nIter P R Finf k)) from
        funext fun p => FminusIter_succ P R Finf k p.1 p.2]
      exact measurable_FminusStep P R hFinf (measurable_nIter P R hFinf k)

end Papers.arxiv_2404_09099

end

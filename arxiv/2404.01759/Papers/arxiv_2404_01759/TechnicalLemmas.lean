module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Anouar Bahrouni, Abdelhakim Sahbani, Ariel Salort,
"Maximum principles and moving planes method for the fractional p(x,·)-Laplacian",
arXiv:2404.01759 (v1), https://arxiv.org/abs/2404.01759.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2404.01759/README.md.
-/

public import Papers.arxiv_2404_01759.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.ContinuousOn

/-!
# Technical Lemmas and Variable-Exponent Examples

This module formalizes Section 2 (`Example 2.1`, `Lemma 2.1` / `\label{rem1}`, and `Lemma 2.3` /
`\label{lem1}`) of Bahrouni–Sahbani–Salort, *Maximum principles and moving planes method for the
fractional `p(x, ·)`-Laplacian* (`arXiv:2404.01759v1`):

1. **Concrete variable-exponent examples (`Example 2.1`)**:
   explicit piecewise-linear/arctangent (`exampleExpQ1`) and logistic (`exampleExpQ2`) radial
   profiles satisfying both `(P₁)` and `(P₂)`, together with a concrete `N = 2` non-constant
   witness `exists_nonconstant_varExponent_P1_P2`.
2. **Exterior kernel weight lower bound (`Lemma 2.1`, `\label{rem1}`)**:
   positivity of the infimum `inf_{‖x - y‖ > 1} ‖x - y‖ ^ (N + s p(x, y)) /
   (1 + ‖y‖ ^ (N + s p(x, y)))` (`inf_kernel_weight_pos`, `sInf_kernel_weight_pos`).
3. **Uniform Mean Value Theorem power estimate (`Lemma 2.3`, `\label{lem1}`)**:
   explicit `(x, y)`-independent lower bound `mvtSignedPowConst` for intermediate derivatives of
   `t ↦ |t| ^ (p(x, y) - 2) * t` (`mvt_signedPow_lowerBound`,
   `exists_between_signedPow_lowerBound`).

## Main declarations

* `Papers.«arxiv-2404.01759».exampleExpQ1`, `Papers.«arxiv-2404.01759».exampleExpQ1Literal`,
  `Papers.«arxiv-2404.01759».not_exampleExpQ1Literal_continuousOn`,
  `Papers.«arxiv-2404.01759».exampleExpQ2`,
  `Papers.«arxiv-2404.01759».exampleExpQ1_isVarExponentP1_and_P2`,
  `Papers.«arxiv-2404.01759».exampleExpQ2_isVarExponentP1_and_P2`,
  `Papers.«arxiv-2404.01759».exists_nonconstant_varExponent_P1_P2`.
* `Papers.«arxiv-2404.01759».inf_kernel_weight_pos`,
  `Papers.«arxiv-2404.01759».sInf_kernel_weight_pos`.
* `Papers.«arxiv-2404.01759».mvtSignedPowConst`,
  `Papers.«arxiv-2404.01759».mvtSignedPowConst_pos`,
  `Papers.«arxiv-2404.01759».mvt_signedPow_lowerBound`,
  `Papers.«arxiv-2404.01759».exists_between_signedPow_lowerBound`.

## Source correspondence

* `main.tex` (`arXiv:2404.01759v1`):
  * Section 2, Example 2.1 (lines 195–207): `exampleExpQ1`, `exampleExpQ1Literal`,
    `not_exampleExpQ1Literal_continuousOn`, `exampleExpQ2`,
    `exampleExpQ1_isVarExponentP1_and_P2`, `exampleExpQ2_isVarExponentP1_and_P2`.
  * Section 2, Lemma `\ref{rem1}` (lines 211–220): `inf_kernel_weight_pos`,
    `sInf_kernel_weight_pos`.
  * Section 2, Lemma `\ref{lem1}` (lines 293–343): `mvtSignedPowConst`,
    `mvt_signedPow_lowerBound`, `exists_between_signedPow_lowerBound`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_01759

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

/-! ### Section 2, Example 2.1: Explicit Variable-Exponent Profiles -/

section Examples

/-- First radial variable-exponent profile from Section 2, Example 2.1(i) (continuous version on
`[0, ∞)`): `Q₁(t) = t χ_{[0,1]}(t) + (arctan t - π/4 + 1) χ_{(1,∞)}(t) + 1 - 1 / log m`. -/
def exampleExpQ1 (m t : ℝ) : ℝ :=
  Set.indicator (Set.Icc 0 1) id t +
    Set.indicator (Set.Ioi 1) (fun r : ℝ ↦ Real.arctan r - Real.pi / 4 + 1) t +
    1 - 1 / Real.log m

/-- Literal formula written in Section 2, Example 2.1(i) (`arXiv:2404.01759v1`, line 200):
`Q₁_lit(t) = t χ_{[0,1]}(t) + (arctan t - π/4) χ_{[1,∞)}(t) + 1 - 1 / log m`. -/
def exampleExpQ1Literal (m t : ℝ) : ℝ :=
  Set.indicator (Set.Icc 0 1) id t +
    Set.indicator (Set.Ici 1) (fun r : ℝ ↦ Real.arctan r - Real.pi / 4) t +
    1 - 1 / Real.log m

/-- The literal formula `exampleExpQ1Literal m` has a jump discontinuity of size `1` at `t = 1`
(`Q₁_lit(1) = 2 - 1 / log m`, whereas `lim_{t → 1⁺} Q₁_lit(t) = 1 - 1 / log m`), so it is not
continuous on `[0, ∞)`. -/
theorem not_exampleExpQ1Literal_continuousOn (m : ℝ) :
    ¬ ContinuousOn (exampleExpQ1Literal m) (Set.Ici 0) := by
  intro hcont
  have h1 : exampleExpQ1Literal m 1 = 2 - 1 / Real.log m := by
    have hm1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hm2 : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := le_rfl
    simp only [exampleExpQ1Literal, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, id_eq,
      Real.arctan_one, sub_self, add_zero]
    ring
  have hev : exampleExpQ1Literal m =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun r : ℝ ↦ Real.arctan r - Real.pi / 4 + 1 - 1 / Real.log m := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    have hnot : r ∉ Set.Icc (0 : ℝ) 1 := by simp [hr]
    have hmem : r ∈ Set.Ici (1 : ℝ) := hr.le
    simp only [exampleExpQ1Literal, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]
    ring
  have hlim1 : Tendsto (exampleExpQ1Literal m) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (exampleExpQ1Literal m 1)) :=
    (hcont 1 (by simp : (1 : ℝ) ∈ Set.Ici 0)).mono_left
      (nhdsWithin_mono 1 fun r (hr : 1 < r) ↦ zero_le_one.trans hr.le)
  have hlim2 : Tendsto (fun r : ℝ ↦ Real.arctan r - Real.pi / 4 + 1 - 1 / Real.log m)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 - 1 / Real.log m)) := by
    have hc : Continuous (fun r : ℝ ↦ Real.arctan r - Real.pi / 4 + 1 - 1 / Real.log m) :=
      (((Real.continuous_arctan.sub continuous_const).add continuous_const).sub continuous_const)
    have hev0 : Real.arctan 1 - Real.pi / 4 + 1 - 1 / Real.log m = 1 - 1 / Real.log m := by
      rw [Real.arctan_one]
      ring
    rw [← hev0]
    exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique (hlim1.congr' hev) hlim2
  rw [h1] at heq
  linarith

/-- Evaluates `exampleExpQ1 m t` on `0 ≤ t ≤ 1`. -/
theorem exampleExpQ1_eq_of_le_one {m t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    exampleExpQ1 m t = t + 1 - 1 / Real.log m := by
  have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hnot : t ∉ Set.Ioi (1 : ℝ) := by simp [ht1]
  simp [exampleExpQ1, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]

/-- Evaluates `exampleExpQ1 m t` on `1 < t`. -/
theorem exampleExpQ1_eq_of_one_lt {m t : ℝ} (ht1 : 1 < t) :
    exampleExpQ1 m t = Real.arctan t - Real.pi / 4 + 2 - 1 / Real.log m := by
  have hnot : t ∉ Set.Icc (0 : ℝ) 1 := by simp [ht1]
  have hmem : t ∈ Set.Ioi (1 : ℝ) := ht1
  simp only [exampleExpQ1, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]
  ring

/-- Evaluates `exampleExpQ1 m t` on `1 ≤ t`. -/
theorem exampleExpQ1_eq_of_one_le {m t : ℝ} (ht1 : 1 ≤ t) :
    exampleExpQ1 m t = Real.arctan t - Real.pi / 4 + 2 - 1 / Real.log m := by
  rcases eq_or_lt_of_le ht1 with rfl | hgt
  · rw [exampleExpQ1_eq_of_le_one zero_le_one le_rfl, Real.arctan_one]
    ring
  · exact exampleExpQ1_eq_of_one_lt hgt

/-- Second radial variable-exponent profile from Section 2, Example 2.1(ii):
`Q₂(t) = 1 / (1 + exp (-t)) + 1/2 - 1 / log m`. -/
def exampleExpQ2 (m t : ℝ) : ℝ :=
  1 / (1 + Real.exp (-t)) + 1 / 2 - 1 / Real.log m

/-- Definitional formula for `exampleExpQ2`. -/
theorem exampleExpQ2_def (m t : ℝ) :
    exampleExpQ2 m t = 1 / (1 + Real.exp (-t)) + 1 / 2 - 1 / Real.log m := rfl

private theorem strictMonoOn_rpow_of_hasDerivAt {Q Q' : ℝ → ℝ}
    (hQ_cont : ContinuousOn Q (Set.Ici 0))
    (hQ_mono : MonotoneOn Q (Set.Ici 0))
    (hQ_ge2 : ∀ t ≥ 0, 2 ≤ Q t)
    (hQ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q (Q' t) t)
    (hQ'_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Q' t ∧ Q' t ≤ 1) :
    StrictMonoOn (fun t : ℝ ↦ t ^ Q t) (Set.Ici 0) := by
  have hQ_pos : ∀ t ≥ 0, 0 < Q t := fun t ht ↦ lt_of_lt_of_le zero_lt_two (hQ_ge2 t ht)
  have hIoc : StrictMonoOn (fun t : ℝ ↦ t ^ Q t) (Set.Ioc 0 1) := by
    have hlog_mono : StrictMonoOn (fun t : ℝ ↦ Q t * Real.log t) (Set.Ioc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) ?_ ?_
      · exact (hQ_cont.mono fun _ (ht : _ ∈ Set.Ioc 0 1) ↦ ht.1.le).mul
          (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Ioc 0 1) ↦ ne_of_gt ht.1)
      · rw [interior_Ioc]
        intro t ht
        have hd : HasDerivAt (fun r : ℝ ↦ Q r * Real.log r)
            (Q' t * Real.log t + Q t * t⁻¹) t :=
          (hQ_deriv t ht).mul (Real.hasDerivAt_log ht.1.ne')
        rw [hd.deriv]
        have hlog_ge : 1 - 1 / t ≤ Real.log t := by
          have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht.1)
          rw [Real.log_inv] at h
          have hinv : t⁻¹ = 1 / t := inv_eq_one_div t
          linarith
        have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
        have h1 : 1 * Real.log t ≤ Q' t * Real.log t :=
          mul_le_mul_of_nonpos_right (hQ'_bounds t ht).2 hlog_neg
        have h2 : 2 * t⁻¹ ≤ Q t * t⁻¹ :=
          mul_le_mul_of_nonneg_right (hQ_ge2 t ht.1.le) (inv_nonneg.mpr ht.1.le)
        have hinv : t⁻¹ = 1 / t := inv_eq_one_div t
        have ht_pos : 0 < 1 / t := one_div_pos.mpr ht.1
        linarith
    intro a ha b hb hab
    dsimp only
    rw [Real.rpow_def_of_pos ha.1, Real.rpow_def_of_pos hb.1, mul_comm (Real.log a),
      mul_comm (Real.log b)]
    exact Real.exp_lt_exp.mpr (hlog_mono ha hb hab)
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp only [Real.zero_rpow (hQ_pos 0 le_rfl).ne']
    exact Real.rpow_pos_of_pos hb0 _
  · rcases le_or_gt b 1 with hb1 | hb1
    · exact hIoc ⟨ha_pos, hab.le.trans hb1⟩ ⟨hb0, hb1⟩ hab
    · rcases le_or_gt 1 a with ha1 | ha1
      · calc
          a ^ Q a < b ^ Q a := Real.rpow_lt_rpow ha_pos.le hab (hQ_pos a ha)
          _ ≤ b ^ Q b := Real.rpow_le_rpow_of_exponent_le hb1.le (hQ_mono ha hb hab.le)
      · calc
          a ^ Q a < (1 : ℝ) ^ Q 1 := hIoc ⟨ha_pos, ha1.le⟩ ⟨zero_lt_one, le_rfl⟩ ha1
          _ < b ^ Q 1 := Real.rpow_lt_rpow zero_le_one hb1 (hQ_pos 1 zero_le_one)
          _ ≤ b ^ Q b := Real.rpow_le_rpow_of_exponent_le hb1.le
              (hQ_mono zero_le_one hb hb1.le)

/-- `exampleExpQ1 m` is continuous on `[0, ∞)`. -/
theorem exampleExpQ1_continuousOn (m : ℝ) :
    ContinuousOn (exampleExpQ1 m) (Set.Ici 0) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ t + 1 - 1 / Real.log m) (Set.Icc 0 1) :=
    ((continuous_id.add continuous_const).sub continuous_const).continuousOn
  have h2 : ContinuousOn (fun t : ℝ ↦ Real.arctan t - Real.pi / 4 + 2 - 1 / Real.log m)
      (Set.Ici 1) :=
    (((Real.continuous_arctan.sub continuous_const).add continuous_const).sub
      continuous_const).continuousOn
  have hunion : Set.Icc (0 : ℝ) 1 ∪ Set.Ici 1 = Set.Ici 0 := by
    ext t
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    constructor
    · rintro (⟨h0, _⟩ | h1) <;> linarith
    · intro h0
      by_cases h : t ≤ 1
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr (le_of_not_ge h)
  rw [← hunion]
  exact (h1.congr fun t ht ↦ exampleExpQ1_eq_of_le_one ht.1 ht.2).union_of_isClosed
    (h2.congr fun t ht ↦ exampleExpQ1_eq_of_one_le ht) isClosed_Icc isClosed_Ici

/-- `exampleExpQ1 m` is nondecreasing on `[0, ∞)`. -/
theorem exampleExpQ1_monotoneOn (m : ℝ) :
    MonotoneOn (exampleExpQ1 m) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases le_or_gt a 1 with ha1 | ha1
  · rcases le_or_gt b 1 with hb1 | hb1
    · rw [exampleExpQ1_eq_of_le_one ha (hab.trans hb1), exampleExpQ1_eq_of_le_one hb hb1]
      linarith
    · rw [exampleExpQ1_eq_of_le_one ha ha1, exampleExpQ1_eq_of_one_le hb1.le]
      have harc : Real.pi / 4 ≤ Real.arctan b := by
        rw [← Real.arctan_one]
        exact Real.arctan_mono hb1.le
      linarith
  · have hb1 : 1 ≤ b := ha1.le.trans hab
    rw [exampleExpQ1_eq_of_one_le ha1.le, exampleExpQ1_eq_of_one_le hb1]
    linarith [Real.arctan_mono hab]

/-- `exampleExpQ1 m` satisfies both `(P₁)` and `(P₂)` for suitable `(s, m)`. -/
theorem exampleExpQ1_isVarExponentP1_and_P2 {N : ℕ} {s m : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hm0 : 0 < m) (hm1 : m < 1)
    (h2 : 2 < 1 - 1 / Real.log m)
    (hN : s * (2 + Real.pi / 4 - 1 / Real.log m) < (N : ℝ)) :
    let p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
      fun z ↦ exampleExpQ1 m ‖z.1 - z.2‖
    IsVarExponentP1 s m p ∧ IsRadialExponentP2 (exampleExpQ1 m) p := by
  intro p
  have hQ_cont : ContinuousOn (exampleExpQ1 m) (Set.Ici 0) := exampleExpQ1_continuousOn m
  have hQ_mono : MonotoneOn (exampleExpQ1 m) (Set.Ici 0) := exampleExpQ1_monotoneOn m
  have hQ_ge : ∀ t ≥ 0, 1 - 1 / Real.log m ≤ exampleExpQ1 m t := by
    intro t ht
    have h0 : exampleExpQ1 m 0 ≤ exampleExpQ1 m t := hQ_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    rw [exampleExpQ1_eq_of_le_one le_rfl zero_le_one, zero_add] at h0
    exact h0
  have hQ_le : ∀ t ≥ 0, exampleExpQ1 m t ≤ 2 + Real.pi / 4 - 1 / Real.log m := by
    intro t ht
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [exampleExpQ1_eq_of_le_one ht ht1]
      have hpi : 0 ≤ Real.pi / 4 := by positivity
      linarith
    · rw [exampleExpQ1_eq_of_one_le ht1.le]
      have harc : Real.arctan t ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two t).le
      linarith
  have hQ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (exampleExpQ1 m) 1 t := by
    intro t ht
    have hev : exampleExpQ1 m =ᶠ[𝓝 t] fun r : ℝ ↦ r + 1 - 1 / Real.log m := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact exampleExpQ1_eq_of_le_one hr.1.le hr.2.le
    exact (((hasDerivAt_id t).add_const 1).sub_const (1 / Real.log m)).congr_of_eventuallyEq hev
  have hp_cont : Continuous p :=
    hQ_cont.comp_continuous (continuous_fst.sub continuous_snd).norm fun z ↦ norm_nonneg _
  have hbdd_above : BddAbove (Set.range p) :=
    ⟨2 + Real.pi / 4 - 1 / Real.log m, by rintro _ ⟨z, rfl⟩; exact hQ_le _ (norm_nonneg _)⟩
  have hinf_ge : 1 - 1 / Real.log m ≤ expLowerBound p :=
    le_csInf (Set.range_nonempty p) (by rintro _ ⟨z, rfl⟩; exact hQ_ge _ (norm_nonneg _))
  have hsup_le : expUpperBound p ≤ 2 + Real.pi / 4 - 1 / Real.log m :=
    csSup_le (Set.range_nonempty p) (by rintro _ ⟨z, rfl⟩; exact hQ_le _ (norm_nonneg _))
  refine ⟨⟨hs0, hs1, hm0, hm1, hp_cont, ?_, hbdd_above, hinf_ge, h2.trans_le hinf_ge, ?_⟩,
    ⟨hQ_cont, fun t ht ↦ (zero_lt_two.trans (h2.trans_le (hQ_ge t ht))).le,
      fun _ ↦ rfl, hQ_mono,
      strictMonoOn_rpow_of_hasDerivAt hQ_cont hQ_mono
        (fun t ht ↦ h2.le.trans (hQ_ge t ht))
        hQ_deriv (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)⟩⟩
  · intro z
    exact h2.trans_le (hQ_ge _ (norm_nonneg _))
  · exact (mul_le_mul_of_nonneg_left hsup_le hs0.le).trans_lt hN

/-- `exampleExpQ2 m` satisfies both `(P₁)` and `(P₂)` for suitable `(s, m)`. -/
theorem exampleExpQ2_isVarExponentP1_and_P2 {N : ℕ} {s m : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hm0 : 0 < m) (hm1 : m < 1)
    (h2 : 2 < 1 - 1 / Real.log m)
    (hN : s * (3 / 2 - 1 / Real.log m) < (N : ℝ)) :
    let p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
      fun z ↦ exampleExpQ2 m ‖z.1 - z.2‖
    IsVarExponentP1 s m p ∧ IsRadialExponentP2 (exampleExpQ2 m) p := by
  intro p
  have hden_pos : ∀ t : ℝ, 0 < 1 + Real.exp (-t) := fun t ↦ by positivity
  have hQ_cont : ContinuousOn (exampleExpQ2 m) (Set.Ici 0) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun t ↦ (hden_pos t).ne').add continuous_const).sub continuous_const
  have hQ_mono : MonotoneOn (exampleExpQ2 m) (Set.Ici 0) := by
    intro a _ b _ hab
    simp only [exampleExpQ2_def]
    have hexp : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
    have hdiv : 1 / (1 + Real.exp (-a)) ≤ 1 / (1 + Real.exp (-b)) :=
      one_div_le_one_div_of_le (hden_pos b) (by linarith)
    linarith
  have hQ_ge : ∀ t ≥ 0, 1 - 1 / Real.log m ≤ exampleExpQ2 m t := by
    intro t ht
    have h0 : exampleExpQ2 m 0 ≤ exampleExpQ2 m t := hQ_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    have hev : exampleExpQ2 m 0 = 1 - 1 / Real.log m := by
      simp only [exampleExpQ2_def, neg_zero, Real.exp_zero]
      ring
    linarith
  have hQ_le : ∀ t ≥ 0, exampleExpQ2 m t ≤ 3 / 2 - 1 / Real.log m := by
    intro t _
    simp only [exampleExpQ2_def]
    have hdiv : 1 / (1 + Real.exp (-t)) ≤ 1 := by
      rw [div_le_one (hden_pos t)]
      linarith [Real.exp_pos (-t)]
    linarith
  let Q2' : ℝ → ℝ := fun t ↦ Real.exp (-t) / (1 + Real.exp (-t)) ^ 2
  have hQ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (exampleExpQ2 m) (Q2' t) t := by
    intro t _
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hd_den : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (-r)) (-Real.exp (-t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add hexp).congr_deriv (zero_add _)
    have hd_div : HasDerivAt (fun r : ℝ ↦ (1 + Real.exp (-r))⁻¹)
        (-(-Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) t :=
      hd_den.inv (hden_pos t).ne'
    have hd_full : HasDerivAt (fun r : ℝ ↦ (1 + Real.exp (-r))⁻¹ + 1 / 2 - 1 / Real.log m)
        (-(-Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) t :=
      (hd_div.add_const (1 / 2 : ℝ)).sub_const (1 / Real.log m)
    have heq_fn : (fun r : ℝ ↦ (1 + Real.exp (-r))⁻¹ + 1 / 2 - 1 / Real.log m) =
        exampleExpQ2 m := by
      ext r
      simp [exampleExpQ2]
    rw [heq_fn] at hd_full
    refine hd_full.congr_deriv ?_
    dsimp [Q2']
    ring
  have hQ'_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Q2' t ∧ Q2' t ≤ 1 := by
    intro t _
    dsimp [Q2']
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
    nlinarith [sq_nonneg (Real.exp (-t))]
  have hp_cont : Continuous p :=
    hQ_cont.comp_continuous (continuous_fst.sub continuous_snd).norm fun z ↦ norm_nonneg _
  have hbdd_above : BddAbove (Set.range p) :=
    ⟨3 / 2 - 1 / Real.log m, by rintro _ ⟨z, rfl⟩; exact hQ_le _ (norm_nonneg _)⟩
  have hinf_ge : 1 - 1 / Real.log m ≤ expLowerBound p :=
    le_csInf (Set.range_nonempty p) (by rintro _ ⟨z, rfl⟩; exact hQ_ge _ (norm_nonneg _))
  have hsup_le : expUpperBound p ≤ 3 / 2 - 1 / Real.log m :=
    csSup_le (Set.range_nonempty p) (by rintro _ ⟨z, rfl⟩; exact hQ_le _ (norm_nonneg _))
  refine ⟨⟨hs0, hs1, hm0, hm1, hp_cont, ?_, hbdd_above, hinf_ge, h2.trans_le hinf_ge, ?_⟩,
    ⟨hQ_cont, fun t ht ↦ (zero_lt_two.trans (h2.trans_le (hQ_ge t ht))).le,
      fun _ ↦ rfl, hQ_mono,
      strictMonoOn_rpow_of_hasDerivAt hQ_cont hQ_mono
        (fun t ht ↦ h2.le.trans (hQ_ge t ht))
        hQ_deriv hQ'_bounds⟩⟩
  · intro z
    exact h2.trans_le (hQ_ge _ (norm_nonneg _))
  · exact (mul_le_mul_of_nonneg_left hsup_le hs0.le).trans_lt hN

/-- Concrete `N = 2` non-constant variable exponent satisfying both `(P₁)` and `(P₂)`. -/
theorem exists_nonconstant_varExponent_P1_P2 :
    let s : ℝ := 1 / 8
    let m : ℝ := Real.exp (-1 / 2)
    let p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ exampleExpQ2 m ‖z.1 - z.2‖
    IsVarExponentP1 s m p ∧ IsRadialExponentP2 (exampleExpQ2 m) p ∧
      p (0, 0) < p (0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  dsimp only
  let s : ℝ := 1 / 8
  let m : ℝ := Real.exp (-1 / 2)
  have hm0 : 0 < m := Real.exp_pos _
  have hm1 : m < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog : 1 - 1 / Real.log m = 3 := by
    simp only [m, Real.log_exp]
    norm_num
  have h2 : 2 < 1 - 1 / Real.log m := by linarith
  have hN : s * (3 / 2 - 1 / Real.log m) < ((2 : ℕ) : ℝ) := by
    have hinv : -1 / Real.log m = 2 := by
      simp only [m, Real.log_exp]
      norm_num
    have hval : 3 / 2 - 1 / Real.log m = 7 / 2 := by
      have : 3 / 2 - 1 / Real.log m = 3 / 2 + (-1 / Real.log m) := by ring
      linarith
    rw [hval]
    norm_num [s]
  obtain ⟨hp1, hp2⟩ :=
    exampleExpQ2_isVarExponentP1_and_P2 (N := 2) (by norm_num) (by norm_num) hm0 hm1 h2 hN
  refine ⟨hp1, hp2, ?_⟩
  have hnorm0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ = 0 := by simp
  have hnorm1 : ‖(0 : EuclideanSpace ℝ (Fin 2)) -
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [zero_sub, norm_neg]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  simp only [hnorm0, hnorm1, exampleExpQ2_def, neg_zero, Real.exp_zero]
  have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden : 0 < 1 + Real.exp (-1) := by positivity
  have hdiv : (1 : ℝ) / 2 < 1 / (1 + Real.exp (-1)) := by
    rw [div_lt_div_iff₀ (by norm_num) hden]
    linarith
  linarith

end Examples

/-! ### Section 2, Lemma 2.1 (`\label{rem1}`): Exterior Kernel Weight Lower Bound -/

section ExteriorKernelWeight

variable {N : ℕ}

/-- Lemma 2.1 (`\label{rem1}`): uniform positive lower bound for
`‖x - y‖ ^ (N + s p(x, y)) / (1 + ‖y‖ ^ (N + s p(x, y)))` on `{y | 1 < ‖x - y‖}`. -/
theorem inf_kernel_weight_pos {s m : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (x : EuclideanSpace ℝ (Fin N)) :
    ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖x - y‖ →
      C ≤ ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) / (1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y))) := by
  let B : ℝ := (‖x‖ + 1) ^ ((N : ℝ) + s * expUpperBound p)
  refine ⟨1 / (1 + B), by positivity, fun y hy ↦ ?_⟩
  set α : ℝ := (N : ℝ) + s * p (x, y)
  have hα_pos : 0 < α := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hp1.dim_pos
    have hs : 0 < s := hp1.s_pos
    have hp : 0 < p (x, y) := lt_trans zero_lt_two (hp1.two_lt (x, y))
    positivity
  have hα_le : α ≤ (N : ℝ) + s * expUpperBound p := by
    have hs : 0 ≤ s := hp1.s_pos.le
    linarith [mul_le_mul_of_nonneg_left (hp1.le_expUpperBound (x, y)) hs]
  have hy_norm : ‖y‖ ≤ (‖x‖ + 1) * ‖x - y‖ := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have h1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        simpa [add_sub_cancel] using norm_add_le x (y - x)
      rwa [norm_sub_rev] at h1
    nlinarith [norm_nonneg x]
  have h1_lt : 1 < ‖x - y‖ ^ α := Real.one_lt_rpow hy hα_pos
  have hy_rpow : ‖y‖ ^ α ≤ B * ‖x - y‖ ^ α := by
    calc
      ‖y‖ ^ α ≤ ((‖x‖ + 1) * ‖x - y‖) ^ α :=
        Real.rpow_le_rpow (norm_nonneg y) hy_norm hα_pos.le
      _ = (‖x‖ + 1) ^ α * ‖x - y‖ ^ α :=
        Real.mul_rpow (by positivity) (norm_nonneg _)
      _ ≤ B * ‖x - y‖ ^ α := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hα_le
  have hden_le : 1 + ‖y‖ ^ α ≤ (1 + B) * ‖x - y‖ ^ α := by linarith
  have hden_pos : 0 < 1 + ‖y‖ ^ α := by positivity
  rw [div_le_div_iff₀ (by positivity) hden_pos]
  linarith

/-- Infimum formulation of Lemma 2.1 (`\label{rem1}`) for all `x ∈ ℝ^N`. -/
theorem sInf_kernel_weight_pos {s m : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (x : EuclideanSpace ℝ (Fin N)) :
    0 < sInf {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin N), 1 < ‖x - y‖ ∧
      r = ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) / (1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y)))} := by
  obtain ⟨C, hC_pos, hC_le⟩ := inf_kernel_weight_pos hp1 x
  have hne : {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin N), 1 < ‖x - y‖ ∧
      r = ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) /
        (1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y)))}.Nonempty := by
    let e₀ : EuclideanSpace ℝ (Fin N) :=
      EuclideanSpace.single ⟨0, hp1.dim_pos⟩ (1 : ℝ)
    refine ⟨_, ⟨x + (2 : ℝ) • e₀, ?_, rfl⟩⟩
    have he₀ : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one ⟨0, hp1.dim_pos⟩
    simp only [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, he₀, mul_one]
    norm_num
  refine lt_of_lt_of_le hC_pos (le_csInf hne ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact hC_le y hy

end ExteriorKernelWeight

/-! ### Section 2, Lemma 2.3 (`\label{lem1}`): Uniform MVT Signed-Power Estimate -/

section MVTSignedPow

/-- Universal `(x, y)`-independent constant `c₀` in Lemma 2.3 (`\label{lem1}`). -/
def mvtSignedPowConst (pMin pMax : ℝ) : ℝ :=
  min (1 / (2 : ℝ) ^ (pMax - 2))
    (min (1 / (2 * (pMax - 1))) (((2 : ℝ) ^ (pMin - 1) - 1) / ((pMax - 1) * (2 : ℝ) ^ pMin)))

/-- Positivity of `mvtSignedPowConst pMin pMax` for `2 < pMin ≤ pMax`. -/
theorem mvtSignedPowConst_pos {pMin pMax : ℝ} (hpMin : 2 < pMin) (hp : pMin ≤ pMax) :
    0 < mvtSignedPowConst pMin pMax := by
  dsimp [mvtSignedPowConst]
  have hpMax : 2 < pMax := lt_of_lt_of_le hpMin hp
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (pMin - 1) := Real.one_lt_rpow one_lt_two (by linarith)
  have hnum : 0 < (2 : ℝ) ^ (pMin - 1) - 1 := sub_pos.mpr hpow
  have hden : 0 < (pMax - 1) * (2 : ℝ) ^ pMin :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos zero_lt_two _)
  refine lt_min (div_pos zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))
    (lt_min (div_pos zero_lt_one (by linarith)) (div_pos hnum hden))

private theorem mvtSignedPowConst_le_one {pMin pMax : ℝ} (hpMin : 2 < pMin) (hp : pMin ≤ pMax) :
    mvtSignedPowConst pMin pMax ≤ 1 := by
  have hpMax : 2 < pMax := lt_of_lt_of_le hpMin hp
  refine (min_le_left _ _).trans ?_
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (pMax - 2) := Real.one_le_rpow one_le_two (by linarith)
  exact div_le_one_of_le₀ h1 (Real.rpow_pos_of_pos zero_lt_two _).le

private theorem mvt_signedPow_lowerBound_ordered {pMin pMax r t₁ t₂ α : ℝ}
    (hpMin : 2 < pMin) (hr_lo : pMin ≤ r) (hr_hi : r ≤ pMax)
    (h12 : |t₁| ≤ |t₂|) (hα : α ∈ Set.uIcc t₁ t₂)
    (hmvt : signedPow r t₂ - signedPow r t₁ = (r - 1) * |α| ^ (r - 2) * (t₂ - t₁)) :
    mvtSignedPowConst pMin pMax * |t₂| ^ (r - 2) ≤ |α| ^ (r - 2) := by
  have hr2 : 2 < r := lt_of_lt_of_le hpMin hr_lo
  have hpMax2 : 2 < pMax := lt_of_lt_of_le hr2 hr_hi
  rcases eq_or_lt_of_le (abs_nonneg t₂) with ht2_zero | ht2_pos
  · have ht2 : t₂ = 0 := abs_eq_zero.mp ht2_zero.symm
    have ht1 : t₁ = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg t₁))
    subst ht1; subst ht2
    simp only [Set.uIcc_self, Set.mem_singleton_iff] at hα
    subst hα
    simp [Real.zero_rpow (by linarith : r - 2 ≠ 0)]
  · by_cases hhalf : |t₂| / 2 ≤ |t₁|
    · by_cases hsame : 0 ≤ t₁ * t₂
      · have hα_ge : |t₁| ≤ |α| := by
          rcases Set.mem_uIcc.mp hα with ⟨ht1α, hαt2⟩ | ⟨ht2α, hαt1⟩
          · rcases lt_or_ge t₁ 0 with ht1_neg | ht1_nonneg
            · have ht2_nonpos : t₂ ≤ 0 := nonpos_of_mul_nonneg_right hsame ht1_neg
              have hα_nonpos : α ≤ 0 := hαt2.trans ht2_nonpos
              have ht2_le_t1 : t₂ ≤ t₁ := by
                have h12' := h12
                rw [abs_of_neg ht1_neg, abs_of_nonpos ht2_nonpos] at h12'
                linarith
              rw [abs_of_neg ht1_neg, abs_of_nonpos hα_nonpos]
              exact neg_le_neg (hαt2.trans ht2_le_t1)
            · have hα_nonneg : 0 ≤ α := ht1_nonneg.trans ht1α
              rw [abs_of_nonneg ht1_nonneg, abs_of_nonneg hα_nonneg]
              exact ht1α
          · rcases lt_or_ge t₁ 0 with ht1_neg | ht1_nonneg
            · have hα_nonpos : α ≤ 0 := hαt1.trans ht1_neg.le
              rw [abs_of_neg ht1_neg, abs_of_nonpos hα_nonpos]
              exact neg_le_neg hαt1
            · have ht2_nonneg : 0 ≤ t₂ := by
                rcases eq_or_lt_of_le ht1_nonneg with rfl | ht1_pos
                · simp at h12
                  linarith [abs_pos.mp ht2_pos]
                · exact nonneg_of_mul_nonneg_right hsame ht1_pos
              have ht1_le_t2 : t₁ ≤ t₂ := by
                rwa [abs_of_nonneg ht1_nonneg, abs_of_nonneg ht2_nonneg] at h12
              have hα_nonneg : 0 ≤ α := ht2_nonneg.trans ht2α
              rw [abs_of_nonneg ht1_nonneg, abs_of_nonneg hα_nonneg]
              exact ht1_le_t2.trans ht2α
        have hpow1 : |t₁| ^ (r - 2) ≤ |α| ^ (r - 2) :=
          Real.rpow_le_rpow (abs_nonneg t₁) hα_ge (by linarith)
        have hpow2 : (|t₂| / 2) ^ (r - 2) ≤ |t₁| ^ (r - 2) :=
          Real.rpow_le_rpow (by positivity) hhalf (by linarith)
        have hdiv : (|t₂| / 2) ^ (r - 2) = (1 / (2 : ℝ) ^ (r - 2)) * |t₂| ^ (r - 2) := by
          rw [Real.div_rpow (abs_nonneg t₂) zero_le_two]
          ring
        have hexp : 1 / (2 : ℝ) ^ (pMax - 2) ≤ 1 / (2 : ℝ) ^ (r - 2) :=
          one_div_le_one_div_of_le (by positivity)
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
        have hc0 : mvtSignedPowConst pMin pMax ≤ 1 / (2 : ℝ) ^ (pMax - 2) := min_le_left _ _
        calc
          mvtSignedPowConst pMin pMax * |t₂| ^ (r - 2)
              ≤ (1 / (2 : ℝ) ^ (pMax - 2)) * |t₂| ^ (r - 2) :=
                mul_le_mul_of_nonneg_right hc0 (Real.rpow_nonneg (abs_nonneg t₂) _)
          _ ≤ (1 / (2 : ℝ) ^ (r - 2)) * |t₂| ^ (r - 2) :=
                mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (abs_nonneg t₂) _)
          _ = (|t₂| / 2) ^ (r - 2) := hdiv.symm
          _ ≤ |t₁| ^ (r - 2) := hpow2
          _ ≤ |α| ^ (r - 2) := hpow1
      · push Not at hsame
        have hdiff_le : |t₂ - t₁| ≤ 2 * |t₂| := by linarith [abs_sub t₂ t₁]
        have hsp_ge : |t₂| ^ (r - 1) ≤ |signedPow r t₂ - signedPow r t₁| := by
          have hopp : |signedPow r t₂ - signedPow r t₁| = |t₂| ^ (r - 1) + |t₁| ^ (r - 1) := by
            rcases lt_trichotomy 0 t₂ with ht2_pos' | rfl | ht2_neg'
            · have ht1_neg' : t₁ < 0 := neg_of_mul_neg_left hsame ht2_pos'.le
              have hs2 : 0 ≤ signedPow r t₂ := signedPow_nonneg_iff.mpr ht2_pos'.le
              have hs1 : signedPow r t₁ ≤ 0 := signedPow_nonpos_iff.mpr ht1_neg'.le
              rw [abs_of_nonneg (by linarith), sub_eq_add_neg, ← abs_of_nonneg hs2,
                ← abs_of_nonpos hs1, abs_signedPow (one_lt_two.trans hr2),
                abs_signedPow (one_lt_two.trans hr2)]
            · simp at hsame
            · have ht1_pos' : 0 < t₁ := pos_of_mul_neg_left hsame ht2_neg'.le
              have hs2 : signedPow r t₂ ≤ 0 := signedPow_nonpos_iff.mpr ht2_neg'.le
              have hs1 : 0 ≤ signedPow r t₁ := signedPow_nonneg_iff.mpr ht1_pos'.le
              rw [abs_of_nonpos (by linarith), neg_sub, sub_eq_add_neg, ← abs_of_nonpos hs2,
                ← abs_of_nonneg hs1, abs_signedPow (one_lt_two.trans hr2),
                abs_signedPow (one_lt_two.trans hr2), add_comm]
          linarith [Real.rpow_nonneg (abs_nonneg t₁) (r - 1)]
        have hmvt_abs : |signedPow r t₂ - signedPow r t₁| =
            (r - 1) * |α| ^ (r - 2) * |t₂ - t₁| := by
          rw [hmvt, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < r - 1),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg α) _)]
        have hmul_le : (r - 1) * |α| ^ (r - 2) * |t₂ - t₁| ≤
            2 * (pMax - 1) * |α| ^ (r - 2) * |t₂| := by
          have hr1_le : r - 1 ≤ pMax - 1 := by linarith
          have hr_nonneg : 0 ≤ (r - 1) * |α| ^ (r - 2) :=
            mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg α) _)
          calc
            (r - 1) * |α| ^ (r - 2) * |t₂ - t₁|
                ≤ (r - 1) * |α| ^ (r - 2) * (2 * |t₂|) :=
                  mul_le_mul_of_nonneg_left hdiff_le hr_nonneg
            _ ≤ (pMax - 1) * |α| ^ (r - 2) * (2 * |t₂|) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact mul_le_mul_of_nonneg_right hr1_le (Real.rpow_nonneg (abs_nonneg α) _)
            _ = 2 * (pMax - 1) * |α| ^ (r - 2) * |t₂| := by ring
        have hsplit_pow : |t₂| ^ (r - 1) = |t₂| ^ (r - 2) * |t₂| := by
          rw [← Real.rpow_add_one ht2_pos.ne']
          congr 1; ring
        have hkey : |t₂| ^ (r - 2) ≤ 2 * (pMax - 1) * |α| ^ (r - 2) := by
          have h1 : |t₂| ^ (r - 2) * |t₂| ≤ (2 * (pMax - 1) * |α| ^ (r - 2)) * |t₂| := by
            linarith [hsp_ge, hmvt_abs, hmul_le, hsplit_pow]
          exact le_of_mul_le_mul_right h1 ht2_pos
        have hc0 : mvtSignedPowConst pMin pMax ≤ 1 / (2 * (pMax - 1)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hden_pos : 0 < 2 * (pMax - 1) := by linarith
        calc
          mvtSignedPowConst pMin pMax * |t₂| ^ (r - 2)
              ≤ (1 / (2 * (pMax - 1))) * |t₂| ^ (r - 2) :=
                mul_le_mul_of_nonneg_right hc0 (Real.rpow_nonneg (abs_nonneg t₂) _)
          _ ≤ (1 / (2 * (pMax - 1))) * (2 * (pMax - 1) * |α| ^ (r - 2)) :=
                mul_le_mul_of_nonneg_left hkey (by positivity)
          _ = |α| ^ (r - 2) := by
                rw [one_div_mul_eq_div, mul_div_cancel_left₀ _ hden_pos.ne']
    · push Not at hhalf
      have hdiff_le : |t₂ - t₁| ≤ 2 * |t₂| := by linarith [abs_sub t₂ t₁]
      have ht1_pow : |t₁| ^ (r - 1) ≤ (|t₂| / 2) ^ (r - 1) :=
        Real.rpow_le_rpow (abs_nonneg t₁) hhalf.le (by linarith)
      have hdiv_pow : (|t₂| / 2) ^ (r - 1) = (1 / (2 : ℝ) ^ (r - 1)) * |t₂| ^ (r - 1) := by
        rw [Real.div_rpow (abs_nonneg t₂) zero_le_two]
        ring
      have hsp_ge : (1 - 1 / (2 : ℝ) ^ (pMin - 1)) * |t₂| ^ (r - 1) ≤
          |signedPow r t₂ - signedPow r t₁| := by
        have htri : |signedPow r t₂| - |signedPow r t₁| ≤ |signedPow r t₂ - signedPow r t₁| :=
          abs_sub_abs_le_abs_sub _ _
        rw [abs_signedPow (one_lt_two.trans hr2), abs_signedPow (one_lt_two.trans hr2)] at htri
        have hexp : 1 / (2 : ℝ) ^ (r - 1) ≤ 1 / (2 : ℝ) ^ (pMin - 1) :=
          one_div_le_one_div_of_le (by positivity)
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
        have h1 : (1 - 1 / (2 : ℝ) ^ (pMin - 1)) * |t₂| ^ (r - 1) ≤
            (1 - 1 / (2 : ℝ) ^ (r - 1)) * |t₂| ^ (r - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg t₂) _)
        linarith
      have hmvt_abs : |signedPow r t₂ - signedPow r t₁| =
          (r - 1) * |α| ^ (r - 2) * |t₂ - t₁| := by
        rw [hmvt, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < r - 1),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg α) _)]
      have hmul_le : (r - 1) * |α| ^ (r - 2) * |t₂ - t₁| ≤
          2 * (pMax - 1) * |α| ^ (r - 2) * |t₂| := by
        have hr_nonneg : 0 ≤ (r - 1) * |α| ^ (r - 2) :=
          mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg α) _)
        calc
          (r - 1) * |α| ^ (r - 2) * |t₂ - t₁|
              ≤ (r - 1) * |α| ^ (r - 2) * (2 * |t₂|) :=
                mul_le_mul_of_nonneg_left hdiff_le hr_nonneg
          _ ≤ (pMax - 1) * |α| ^ (r - 2) * (2 * |t₂|) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg α) _)
          _ = 2 * (pMax - 1) * |α| ^ (r - 2) * |t₂| := by ring
      have hsplit_pow : |t₂| ^ (r - 1) = |t₂| ^ (r - 2) * |t₂| := by
        rw [← Real.rpow_add_one ht2_pos.ne']
        congr 1; ring
      have hkey : (1 - 1 / (2 : ℝ) ^ (pMin - 1)) * |t₂| ^ (r - 2) ≤
          2 * (pMax - 1) * |α| ^ (r - 2) := by
        have h1 : ((1 - 1 / (2 : ℝ) ^ (pMin - 1)) * |t₂| ^ (r - 2)) * |t₂| ≤
            (2 * (pMax - 1) * |α| ^ (r - 2)) * |t₂| := by
          have hassoc : ((1 - 1 / (2 : ℝ) ^ (pMin - 1)) * |t₂| ^ (r - 2)) * |t₂| =
              (1 - 1 / (2 : ℝ) ^ (pMin - 1)) * |t₂| ^ (r - 1) := by
            rw [hsplit_pow, mul_assoc]
          linarith [hsp_ge, hmvt_abs, hmul_le, hassoc]
        exact le_of_mul_le_mul_right h1 ht2_pos
      have hconst_eq : ((2 : ℝ) ^ (pMin - 1) - 1) / ((pMax - 1) * (2 : ℝ) ^ pMin) =
          (1 - 1 / (2 : ℝ) ^ (pMin - 1)) / (2 * (pMax - 1)) := by
        have h2pow : (2 : ℝ) ^ pMin = 2 * (2 : ℝ) ^ (pMin - 1) := by
          rw [← Real.rpow_one_add' zero_le_two (by linarith : 1 + (pMin - 1) ≠ 0)]
          congr 1; ring
        have hp_ne : pMax - 1 ≠ 0 := by linarith
        have hpow_ne : (2 : ℝ) ^ (pMin - 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        rw [h2pow]
        field_simp [hp_ne, hpow_ne]
      have hc0 : mvtSignedPowConst pMin pMax ≤
          (1 - 1 / (2 : ℝ) ^ (pMin - 1)) / (2 * (pMax - 1)) := by
        rw [← hconst_eq]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hden_pos : 0 < 2 * (pMax - 1) := by linarith
      calc
        mvtSignedPowConst pMin pMax * |t₂| ^ (r - 2)
            ≤ ((1 - 1 / (2 : ℝ) ^ (pMin - 1)) / (2 * (pMax - 1))) * |t₂| ^ (r - 2) :=
              mul_le_mul_of_nonneg_right hc0 (Real.rpow_nonneg (abs_nonneg t₂) _)
        _ ≤ (2 * (pMax - 1) * |α| ^ (r - 2)) / (2 * (pMax - 1)) := by
              rw [div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right hkey hden_pos.le
        _ = |α| ^ (r - 2) :=
              mul_div_cancel_left₀ _ hden_pos.ne'

/-- Quantitative Mean Value Theorem lower bound for `signedPow r` (`Lemma 2.3`, `\label{lem1}`). -/
theorem mvt_signedPow_lowerBound {pMin pMax r t₁ t₂ α : ℝ}
    (hpMin : 2 < pMin) (hr_lo : pMin ≤ r) (hr_hi : r ≤ pMax)
    (hα : α ∈ Set.uIcc t₁ t₂)
    (hmvt : signedPow r t₂ - signedPow r t₁ = (r - 1) * |α| ^ (r - 2) * (t₂ - t₁)) :
    mvtSignedPowConst pMin pMax * max (|t₁| ^ (r - 2)) (|t₂| ^ (r - 2)) ≤ |α| ^ (r - 2) := by
  have hr2 : 2 < r := lt_of_lt_of_le hpMin hr_lo
  rcases le_total |t₁| |t₂| with h12 | h21
  · have hmax : max (|t₁| ^ (r - 2)) (|t₂| ^ (r - 2)) = |t₂| ^ (r - 2) :=
      max_eq_right (Real.rpow_le_rpow (abs_nonneg t₁) h12 (by linarith))
    rw [hmax]
    exact mvt_signedPow_lowerBound_ordered hpMin hr_lo hr_hi h12 hα hmvt
  · have hmax : max (|t₁| ^ (r - 2)) (|t₂| ^ (r - 2)) = |t₁| ^ (r - 2) :=
      max_eq_left (Real.rpow_le_rpow (abs_nonneg t₂) h21 (by linarith))
    have hmvt' : signedPow r t₁ - signedPow r t₂ = (r - 1) * |α| ^ (r - 2) * (t₁ - t₂) := by
      linarith
    rw [hmax]
    exact mvt_signedPow_lowerBound_ordered hpMin hr_lo hr_hi h21 (Set.uIcc_comm t₁ t₂ ▸ hα) hmvt'

/-- Literal Lemma 2.3 (`\label{lem1}`): given `(P₁)`, there exists `c₀ > 0` independent of
`x, y ∈ ℝ^N` such that for any `t₁, t₂ ∈ ℝ` there exists `α` between `t₁` and `t₂` with
`|α| ^ (p(x, y) - 2) ≥ c₀ max(|t₁| ^ (p(x, y) - 2), |t₂| ^ (p(x, y) - 2))` for all `x, y`. -/
theorem exists_between_signedPow_lowerBound {N : ℕ} {s m : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) :
    ∃ c₀ > 0, ∀ t₁ t₂ : ℝ, ∃ α ∈ Set.uIcc t₁ t₂, ∀ x y : EuclideanSpace ℝ (Fin N),
      c₀ * max (|t₁| ^ (p (x, y) - 2)) (|t₂| ^ (p (x, y) - 2)) ≤ |α| ^ (p (x, y) - 2) := by
  refine ⟨mvtSignedPowConst (expLowerBound p) (expUpperBound p),
    mvtSignedPowConst_pos hp1.two_lt_expLowerBound hp1.expLowerBound_le_expUpperBound,
    fun t₁ t₂ ↦ ?_⟩
  have hc0_le : mvtSignedPowConst (expLowerBound p) (expUpperBound p) ≤ 1 :=
    mvtSignedPowConst_le_one hp1.two_lt_expLowerBound hp1.expLowerBound_le_expUpperBound
  rcases le_total |t₁| |t₂| with h12 | h21
  · refine ⟨t₂, Set.right_mem_uIcc, fun x y ↦ ?_⟩
    have hr2 : 2 < p (x, y) := hp1.two_lt (x, y)
    have hmax : max (|t₁| ^ (p (x, y) - 2)) (|t₂| ^ (p (x, y) - 2)) = |t₂| ^ (p (x, y) - 2) :=
      max_eq_right (Real.rpow_le_rpow (abs_nonneg t₁) h12 (by linarith))
    rw [hmax]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg t₂) _) hc0_le
  · refine ⟨t₁, Set.left_mem_uIcc, fun x y ↦ ?_⟩
    have hr2 : 2 < p (x, y) := hp1.two_lt (x, y)
    have hmax : max (|t₁| ^ (p (x, y) - 2)) (|t₂| ^ (p (x, y) - 2)) = |t₁| ^ (p (x, y) - 2) :=
      max_eq_left (Real.rpow_le_rpow (abs_nonneg t₂) h21 (by linarith))
    rw [hmax]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg t₁) _) hc0_le

end MVTSignedPow

end Papers.arxiv_2404_01759

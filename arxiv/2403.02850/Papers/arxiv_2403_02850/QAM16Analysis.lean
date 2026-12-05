module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02850.ConstellationBSC

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# 16-QAM Gray Constellation: Labeling, Decision Regions, and Sign-Bit Symmetries

This module formalizes the 16-QAM Gray-labeled constellation construction, average energy
normalization, Figure 5 decision regions, and sign-bit exact symmetries ($s \in \{0, 2\}$) from
Section II-B.2 and Appendix A (Figure 5, Eq. (34)) of De Boni Rovella et al. (`arXiv:2403.02850v1`)
strictly inside `namespace Papers.«arxiv-2403.02850»`:

1. **Parameterized and unit-energy normalized 16-QAM Gray constellations (`qam16Constellation`,
   `qam16GrayConstellation`, `qam16NormalizedConstellation`)**: points $\{ \pm a, \pm 3a \} +
   i\{ \pm a, \pm 3a \}$ ($a > 0$), Gray labeling on `Fin 4 → ZMod 2`, and normalization identity
   $E[|X|^2] = 1$ at $a = 1/\sqrt{10}$.
2. **Figure 5 decision regions (`qam16DecisionRegion`, `qam16_approxDecisionRegion_ae_eq`)**: exact
   `volume`-a.e. agreement with max-log approximate bit-LLR regions for every bit position $s$ and
   noise variance $\sigma^2 > 0$.
3. **Sign-bit exact symmetries ($s \in \{0, 2\}$, Appendix A Eq. (34))**: exact LLR and
   hard-decision symmetry (`qam16_exactDecisionRegion_ae_eq_sign`,
   `qam16_posHardDecisionProb_exact_symm_sign`, `qam16_posLLRMeasure_map_neg_sign`) via negation
   ($s = 0$) and conjugation ($s = 2$).

## Main declarations

- `Papers.«arxiv-2403.02850».qam16Constellation`,
  `Papers.«arxiv-2403.02850».qam16GrayConstellation`,
  `Papers.«arxiv-2403.02850».qam16NormalizedConstellation`,
  `Papers.«arxiv-2403.02850».qam16NormalizedConstellation_avgEnergy`
- `Papers.«arxiv-2403.02850».qam16DecisionRegion`,
  `Papers.«arxiv-2403.02850».qam16_approxDecisionRegion_ae_eq`,
  `Papers.«arxiv-2403.02850».qam16_exactDecisionRegion_ae_eq_sign`
- `Papers.«arxiv-2403.02850».qam16_isPositionSymmetry_bit0`,
  `Papers.«arxiv-2403.02850».qam16_isPositionSymmetry_bit2`,
  `Papers.«arxiv-2403.02850».qam16_posHardDecisionProb_exact_symm_sign`,
  `Papers.«arxiv-2403.02850».qam16_posLLRMeasure_map_neg_sign`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section II-B.2 lines 144–145 & Appendix A Figure 5 (`\label{fig:16-QAM-regions}`), Eq. (34),
  lines 372–384. (Note: 1-based bit indices $s \in \{1, 3\}$ and $\{2, 4\}$ in the paper
  correspond to 0-based `Fin 4` indices $s \in \{0, 2\}$ and $\{1, 3\}$.)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal

namespace Papers.arxiv_2403_02850

section QAM16

/-! ### 1. 16-QAM Gray Constellation & Average Energy Normalization -/

/-- 4-PAM coordinates `-3a, -a, a, 3a`. -/
def pam4Coord (a : ℝ) : Fin 4 → ℝ
  | 0 => -3 * a
  | 1 => -a
  | 2 => a
  | 3 => 3 * a

@[simp] theorem pam4Coord_zero (a : ℝ) : pam4Coord a 0 = -3 * a := rfl
@[simp] theorem pam4Coord_one (a : ℝ) : pam4Coord a 1 = -a := rfl
@[simp] theorem pam4Coord_two (a : ℝ) : pam4Coord a 2 = a := rfl
@[simp] theorem pam4Coord_three (a : ℝ) : pam4Coord a 3 = 3 * a := rfl

/-- 16-QAM constellation points `(pam4Coord a i, pam4Coord a j)` for `i, j : Fin 4`. -/
def qam16Point (a : ℝ) (i j : Fin 4) : ℂ := ⟨pam4Coord a i, pam4Coord a j⟩

@[simp] theorem qam16Point_re (a : ℝ) (i j : Fin 4) :
    (qam16Point a i j).re = pam4Coord a i := rfl

@[simp] theorem qam16Point_im (a : ℝ) (i j : Fin 4) :
    (qam16Point a i j).im = pam4Coord a j := rfl

lemma pam4Coord_injective {a : ℝ} (ha : 0 < a) : Function.Injective (pam4Coord a) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; dsimp [pam4Coord] at hij; linarith)

lemma qam16Point_injective {a : ℝ} (ha : 0 < a) :
    Function.Injective (fun p : Fin 4 × Fin 4 ↦ qam16Point a p.1 p.2) := by
  intro p q hpq
  exact Prod.ext (pam4Coord_injective ha (congrArg Complex.re hpq))
    (pam4Coord_injective ha (congrArg Complex.im hpq))

/-- 16-QAM Gray labeling on `ℂ`: bit 0 (`re` sign), bit 1 (`re` amplitude `2a < |re|`),
bit 2 (`im` sign), bit 3 (`im` amplitude `2a < |im|`). -/
noncomputable def qam16Label (a : ℝ) (x : ℂ) : Fin 4 → ZMod 2
  | 0 => if 0 < x.re then 1 else 0
  | 1 => if 2 * a < |x.re| then 1 else 0
  | 2 => if 0 < x.im then 1 else 0
  | 3 => if 2 * a < |x.im| then 1 else 0

/-- 2-bit Gray label assignment for each 4-PAM coordinate index `Fin 4`. -/
def pam4IndexBit : Fin 4 → Fin 2 → ZMod 2
  | 0 => ![0, 1] | 1 => ![0, 0] | 2 => ![1, 0] | 3 => ![1, 1]

@[simp] theorem pam4IndexBit_zero : pam4IndexBit 0 = ![0, 1] := rfl
@[simp] theorem pam4IndexBit_one : pam4IndexBit 1 = ![0, 0] := rfl
@[simp] theorem pam4IndexBit_two : pam4IndexBit 2 = ![1, 0] := rfl
@[simp] theorem pam4IndexBit_three : pam4IndexBit 3 = ![1, 1] := rfl

private lemma pam4IndexBit_injective : Function.Injective pam4IndexBit := by
  have h : ∀ i j : Fin 4, pam4IndexBit i = pam4IndexBit j → i = j := by decide
  exact fun i j hij ↦ h i j hij

lemma qam16Label_qam16Point {a : ℝ} (ha : 0 < a) (i j : Fin 4) :
    qam16Label a (qam16Point a i j) 0 = pam4IndexBit i 0 ∧
      qam16Label a (qam16Point a i j) 1 = pam4IndexBit i 1 ∧
      qam16Label a (qam16Point a i j) 2 = pam4IndexBit j 0 ∧
      qam16Label a (qam16Point a i j) 3 = pam4IndexBit j 1 := by
  have hsgn (k : Fin 4) :
      (if 0 < pam4Coord a k then (1 : ZMod 2) else 0) = pam4IndexBit k 0 := by
    fin_cases k
    · change (if 0 < -3 * a then (1 : ZMod 2) else 0) = 0
      split_ifs <;> [exfalso; rfl]; linarith
    · change (if 0 < -a then (1 : ZMod 2) else 0) = 0
      split_ifs <;> [exfalso; rfl]; linarith
    · change (if 0 < a then (1 : ZMod 2) else 0) = 1
      split_ifs; rfl
    · change (if 0 < 3 * a then (1 : ZMod 2) else 0) = 1
      split_ifs <;> [rfl; exfalso]; linarith
  have hamp (k : Fin 4) :
      (if 2 * a < |pam4Coord a k| then (1 : ZMod 2) else 0) = pam4IndexBit k 1 := by
    have h3 : |(-3 : ℝ) * a| = 3 * a := by
      rw [show (-3 : ℝ) * a = -(3 * a) by ring, abs_neg, abs_of_pos (by linarith)]
    fin_cases k <;> dsimp [pam4Coord, pam4IndexBit] <;>
      simp only [h3, abs_neg, abs_of_pos ha, abs_of_pos (by linarith : 0 < 3 * a)] <;>
      split_ifs <;> first | rfl | (exfalso; linarith)
  exact ⟨hsgn i, hamp i, hsgn j, hamp j⟩

/-- Finite set of all 16 constellation symbols of the scaled 16-QAM constellation. -/
noncomputable def qam16Points (a : ℝ) : Finset ℂ :=
  (Finset.univ : Finset (Fin 4 × Fin 4)).image (fun p ↦ qam16Point a p.1 p.2)

theorem qam16Points_card {a : ℝ} (ha : 0 < a) : (qam16Points a).card = 16 := by
  rw [qam16Points, Finset.card_image_of_injective _ (qam16Point_injective ha)]
  decide

/-- Parameterized 16-QAM Gray constellation (`m = 4`) on `{±a, ±3a} + i{±a, ±3a}`. -/
noncomputable def qam16Constellation (a : ℝ) (ha : 0 < a) : ConstellationLabeling 4 where
  m_pos := by norm_num
  points := qam16Points a
  card_points := qam16Points_card ha
  label := qam16Label a
  label_injOn := by
    intro x hx y hy hxy
    simp only [qam16Points, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hx hy
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := hx; obtain ⟨⟨i₂, j₂⟩, rfl⟩ := hy
    have hl₁ := qam16Label_qam16Point ha i₁ j₁
    have hl₂ := qam16Label_qam16Point ha i₂ j₂
    have hi : pam4IndexBit i₁ = pam4IndexBit i₂ := by
      funext t; fin_cases t
      · exact (hl₁.1.symm.trans (congrFun hxy 0)).trans hl₂.1
      · exact (hl₁.2.1.symm.trans (congrFun hxy 1)).trans hl₂.2.1
    have hj : pam4IndexBit j₁ = pam4IndexBit j₂ := by
      funext t; fin_cases t
      · exact (hl₁.2.2.1.symm.trans (congrFun hxy 2)).trans hl₂.2.2.1
      · exact (hl₁.2.2.2.symm.trans (congrFun hxy 3)).trans hl₂.2.2.2
    rw [pam4IndexBit_injective hi, pam4IndexBit_injective hj]

/-- Unnormalized 16-QAM Gray constellation (`a = 1`, coordinates `±1, ±3`). -/
noncomputable def qam16GrayConstellation : ConstellationLabeling 4 :=
  qam16Constellation 1 zero_lt_one

/-- Unit-average-energy normalized 16-QAM Gray constellation (`a = 1 / √10`). -/
noncomputable def qam16NormalizedConstellation : ConstellationLabeling 4 :=
  qam16Constellation (1 / Real.sqrt 10) (by positivity)

theorem qam16Constellation_avgEnergy {a : ℝ} (ha : 0 < a) :
    (1 / 16 : ℝ) * ∑ x ∈ (qam16Constellation a ha).points, ‖x‖ ^ 2 = 10 * a ^ 2 := by
  change (1 / 16 : ℝ) * ∑ x ∈ qam16Points a, ‖x‖ ^ 2 = 10 * a ^ 2
  rw [qam16Points, Finset.sum_image (fun p _ q _ h ↦ qam16Point_injective ha h)]
  have hnorm : ∀ p : Fin 4 × Fin 4,
      ‖qam16Point a p.1 p.2‖ ^ 2 = (pam4Coord a p.1) ^ 2 + (pam4Coord a p.2) ^ 2 := fun p ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, qam16Point]; ring
  simp_rw [hnorm, Fintype.sum_prod_type, Fin.sum_univ_four, pam4Coord]; ring

theorem qam16NormalizedConstellation_avgEnergy :
    (1 / 16 : ℝ) * ∑ x ∈ qam16NormalizedConstellation.points, ‖x‖ ^ 2 = 1 := by
  rw [qam16NormalizedConstellation, qam16Constellation_avgEnergy]
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  rw [div_pow, one_pow, h10]; ring

lemma qam16_subconstellation_eq_image {a : ℝ} (ha : 0 < a) (s : Fin 4) (c : ZMod 2) :
    (qam16Constellation a ha).subconstellation s c =
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
        qam16Label a (qam16Point a p.1 p.2) s = c).image
        (fun p ↦ qam16Point a p.1 p.2) := by
  classical
  change ((qam16Points a).filter (fun x ↦ qam16Label a x s = c)) = _
  rw [qam16Points, Finset.filter_image]

/-! ### 2. Figure 5 Decision Regions & Sign-Bit Exact Symmetries (Eq. (32)) -/

/-- Figure 5 geometric decision regions $\mathcal{Y}_b^s$ for 16-QAM Gray labeling. -/
def qam16DecisionRegion (a : ℝ) : Fin 4 → ZMod 2 → Set ℂ
  | 0, b => if b = 0 then {y : ℂ | y.re < 0} else {y : ℂ | 0 < y.re}
  | 1, b => if b = 0 then {y : ℂ | |y.re| < 2 * a} else {y : ℂ | 2 * a < |y.re|}
  | 2, b => if b = 0 then {y : ℂ | y.im < 0} else {y : ℂ | 0 < y.im}
  | 3, b => if b = 0 then {y : ℂ | |y.im| < 2 * a} else {y : ℂ | 2 * a < |y.im|}

@[simp]
theorem qam16DecisionRegion_one_zero (a : ℝ) :
    qam16DecisionRegion a 1 0 = {y : ℂ | |y.re| < 2 * a} := by
  simp [qam16DecisionRegion]

@[simp]
theorem qam16DecisionRegion_one_one (a : ℝ) :
    qam16DecisionRegion a 1 1 = {y : ℂ | 2 * a < |y.re|} := by
  simp [qam16DecisionRegion]

@[simp]
theorem qam16DecisionRegion_three_zero (a : ℝ) :
    qam16DecisionRegion a 3 0 = {y : ℂ | |y.im| < 2 * a} := by
  simp [qam16DecisionRegion]

@[simp]
theorem qam16DecisionRegion_three_one (a : ℝ) :
    qam16DecisionRegion a 3 1 = {y : ℂ | 2 * a < |y.im|} := by
  simp [qam16DecisionRegion]

private lemma zmod2_cases_qam16 (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

private lemma pam4IndexBit_three_sub (i : Fin 4) :
    pam4IndexBit (3 - i) 0 = pam4IndexBit i 0 + 1 := by
  fin_cases i <;> decide

private lemma neg_qam16Point (a : ℝ) (i j : Fin 4) :
    -qam16Point a i j = qam16Point a (3 - i) (3 - j) := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qam16Point, pam4Coord]

private lemma conj_qam16Point (a : ℝ) (i j : Fin 4) :
    starRingEnd ℂ (qam16Point a i j) = qam16Point a i (3 - j) := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qam16Point, pam4Coord]

private lemma zmod2_add_one_cancel (c : ZMod 2) : c + 1 + 1 = c := by
  rcases zmod2_cases_qam16 c with rfl | rfl <;> decide

theorem qam16_isPositionSymmetry_bit0 {a : ℝ} (ha : 0 < a) :
    IsPositionSymmetry (qam16Constellation a ha) 0
      (LinearIsometryEquiv.neg ℝ (E := ℂ)) := by
  classical
  rw [isPositionSymmetry_iff]
  have hswap : ∀ c : ZMod 2,
      ((qam16Constellation a ha).subconstellation 0 c).image
          (LinearIsometryEquiv.neg ℝ (E := ℂ)) =
        (qam16Constellation a ha).subconstellation 0 (c + 1) := fun c ↦ by
    rw [qam16_subconstellation_eq_image, qam16_subconstellation_eq_image, Finset.image_image]
    have hpre : ((Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          qam16Label a (qam16Point a p.1 p.2) 0 = c).image
          (fun p : Fin 4 × Fin 4 ↦ (3 - p.1, 3 - p.2))) =
        Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          qam16Label a (qam16Point a p.1 p.2) 0 = c + 1 := by
      ext ⟨i, j⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
        (qam16Label_qam16Point ha _ _).1]
      constructor
      · rintro ⟨i', j', hi', hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
        rw [pam4IndexBit_three_sub, hi']
      · intro hi
        refine ⟨3 - i, 3 - j, ?_, Prod.ext (by fin_cases i <;> rfl) (by fin_cases j <;> rfl)⟩
        rw [pam4IndexBit_three_sub, hi, zmod2_add_one_cancel]
    calc
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          qam16Label a (qam16Point a p.1 p.2) 0 = c).image
          (fun p ↦ (LinearIsometryEquiv.neg ℝ (E := ℂ)) (qam16Point a p.1 p.2))
        = (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
            qam16Label a (qam16Point a p.1 p.2) 0 = c).image
            (fun p ↦ qam16Point a (3 - p.1) (3 - p.2)) :=
          Finset.image_congr fun p _ ↦ neg_qam16Point a p.1 p.2
      _ = ((Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
            qam16Label a (qam16Point a p.1 p.2) 0 = c).image
            (fun p ↦ (3 - p.1, 3 - p.2))).image (fun p ↦ qam16Point a p.1 p.2) := by
          rw [Finset.image_image]; rfl
      _ = _ := by rw [hpre]
  exact ⟨by simpa using hswap 0, by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hswap 1⟩

theorem qam16_isPositionSymmetry_bit2 {a : ℝ} (ha : 0 < a) :
    IsPositionSymmetry (qam16Constellation a ha) 2 Complex.conjLIE := by
  classical
  rw [isPositionSymmetry_iff]
  have hswap : ∀ c : ZMod 2,
      ((qam16Constellation a ha).subconstellation 2 c).image Complex.conjLIE =
        (qam16Constellation a ha).subconstellation 2 (c + 1) := fun c ↦ by
    rw [qam16_subconstellation_eq_image, qam16_subconstellation_eq_image, Finset.image_image]
    have hpre : ((Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          qam16Label a (qam16Point a p.1 p.2) 2 = c).image
          (fun p : Fin 4 × Fin 4 ↦ (p.1, 3 - p.2))) =
        Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          qam16Label a (qam16Point a p.1 p.2) 2 = c + 1 := by
      ext ⟨i, j⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
        (qam16Label_qam16Point ha _ _).2.2.1]
      constructor
      · rintro ⟨i', j', hj', hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
        rw [pam4IndexBit_three_sub, hj']
      · intro hj
        refine ⟨i, 3 - j, ?_, Prod.ext rfl (by fin_cases j <;> rfl)⟩
        rw [pam4IndexBit_three_sub, hj, zmod2_add_one_cancel]
    calc
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          qam16Label a (qam16Point a p.1 p.2) 2 = c).image
          (fun p ↦ Complex.conjLIE (qam16Point a p.1 p.2))
        = (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
            qam16Label a (qam16Point a p.1 p.2) 2 = c).image
            (fun p ↦ qam16Point a p.1 (3 - p.2)) :=
          Finset.image_congr fun p _ ↦ conj_qam16Point a p.1 p.2
      _ = ((Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
            qam16Label a (qam16Point a p.1 p.2) 2 = c).image
            (fun p ↦ (p.1, 3 - p.2))).image (fun p ↦ qam16Point a p.1 p.2) := by
          rw [Finset.image_image]; rfl
      _ = _ := by rw [hpre]
  exact ⟨by simpa using hswap 0, by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hswap 1⟩

private lemma qam16_volume_setOf_abs_re_eq (c : ℝ) : volume {y : ℂ | |y.re| = c} = 0 := by
  have hsub : {y : ℂ | |y.re| = c} ⊆ {y : ℂ | y.re = c} ∪ {y : ℂ | y.re = -c} := fun y hy ↦ by
    rcases le_or_gt 0 y.re with h | h
    · left; simpa [abs_of_nonneg h] using hy
    · right; simp only [Set.mem_ofPred_eq] at hy ⊢; linarith [abs_of_neg h]
  exact measure_mono_null hsub
    (measure_union_null (Complex.volume_setOf_re_eq c) (Complex.volume_setOf_re_eq (-c)))

private lemma qam16_volume_setOf_abs_im_eq (c : ℝ) : volume {y : ℂ | |y.im| = c} = 0 := by
  have hsub : {y : ℂ | |y.im| = c} ⊆ {y : ℂ | y.im = c} ∪ {y : ℂ | y.im = -c} := fun y hy ↦ by
    rcases le_or_gt 0 y.im with h | h
    · left; simpa [abs_of_nonneg h] using hy
    · right; simp only [Set.mem_ofPred_eq] at hy ⊢; linarith [abs_of_neg h]
  exact measure_mono_null hsub
    (measure_union_null (Complex.volume_setOf_im_eq c) (Complex.volume_setOf_im_eq (-c)))

private lemma qam16_minSqDist_re_sign {a : ℝ} (ha : 0 < a) {y : ℂ} (hy : y.re < 0) :
    minSqDist ((qam16Constellation a ha).subconstellation 0 0) y <
      minSqDist ((qam16Constellation a ha).subconstellation 0 1) y := by
  classical
  obtain ⟨x1, hx1, hmin1⟩ :=
    exists_mem_eq_minSqDist (subconstellation_nonempty (qam16Constellation a ha) 0 1) y
  rw [qam16_subconstellation_eq_image, Finset.mem_image] at hx1
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx1
  have hl := (Finset.mem_filter.mp hij).2
  rw [(qam16Label_qam16Point ha i j).1] at hl
  have hpos : 0 < pam4Coord a i := by fin_cases i <;> simp_all [pam4IndexBit, pam4Coord]
  have href : qam16Point a (3 - i) j ∈ (qam16Constellation a ha).subconstellation 0 0 := by
    rw [qam16_subconstellation_eq_image, Finset.mem_image]
    refine ⟨(3 - i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [(qam16Label_qam16Point ha _ _).1, pam4IndexBit_three_sub, hl]; decide
  have hlt : ‖y - qam16Point a (3 - i) j‖ ^ 2 < ‖y - qam16Point a i j‖ ^ 2 := by
    have hr3 : pam4Coord a (3 - i) = -pam4Coord a i := by fin_cases i <;> simp [pam4Coord]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      qam16Point, hr3, sub_neg_eq_add]
    nlinarith
  exact (minSqDist_le_of_mem href y).trans_lt (hmin1 ▸ hlt)

private lemma qam16_minSqDist_im_sign {a : ℝ} (ha : 0 < a) {y : ℂ} (hy : y.im < 0) :
    minSqDist ((qam16Constellation a ha).subconstellation 2 0) y <
      minSqDist ((qam16Constellation a ha).subconstellation 2 1) y := by
  classical
  obtain ⟨x1, hx1, hmin1⟩ :=
    exists_mem_eq_minSqDist (subconstellation_nonempty (qam16Constellation a ha) 2 1) y
  have hconj : Complex.conjLIE x1 ∈ (qam16Constellation a ha).subconstellation 2 0 := by
    rw [← (qam16_isPositionSymmetry_bit2 ha).2]; exact Finset.mem_image_of_mem _ hx1
  rw [qam16_subconstellation_eq_image, Finset.mem_image] at hx1
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx1
  have hl := (Finset.mem_filter.mp hij).2
  rw [(qam16Label_qam16Point ha i j).2.2.1] at hl
  have hpos : 0 < pam4Coord a j := by fin_cases j <;> simp_all [pam4IndexBit, pam4Coord]
  have hlt : ‖y - Complex.conjLIE (qam16Point a i j)‖ ^ 2 < ‖y - qam16Point a i j‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conjLIE_apply, Complex.conj_re, Complex.conj_im, qam16Point]
    nlinarith
  exact (minSqDist_le_of_mem hconj y).trans_lt (hmin1 ▸ hlt)

private lemma qam16_minSqDist_re_amp {a : ℝ} (ha : 0 < a) {y : ℂ} (hy : |y.re| < 2 * a) :
    minSqDist ((qam16Constellation a ha).subconstellation 1 0) y <
      minSqDist ((qam16Constellation a ha).subconstellation 1 1) y := by
  classical
  obtain ⟨x1, hx1, hmin1⟩ :=
    exists_mem_eq_minSqDist (subconstellation_nonempty (qam16Constellation a ha) 1 1) y
  rw [qam16_subconstellation_eq_image, Finset.mem_image] at hx1
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx1
  have hl := (Finset.mem_filter.mp hij).2
  rw [(qam16Label_qam16Point ha i j).2.1] at hl
  let sgn_x : Fin 4 := if y.re < 0 then 1 else 2
  have hsgn_mem : qam16Point a sgn_x j ∈ (qam16Constellation a ha).subconstellation 1 0 := by
    rw [qam16_subconstellation_eq_image, Finset.mem_image]
    refine ⟨(sgn_x, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [(qam16Label_qam16Point ha _ _).2.1]
    dsimp [sgn_x]; split_ifs <;> rfl
  have hre0 : (y.re - pam4Coord a sgn_x) ^ 2 = (|y.re| - a) ^ 2 := by
    dsimp [sgn_x]; split_ifs with h
    · simp [pam4Coord, abs_of_neg h]; ring
    · simp [pam4Coord, abs_of_nonneg (not_lt.mp h)]
  have hre1 : (|y.re| - 3 * a) ^ 2 ≤ (y.re - pam4Coord a i) ^ 2 := by
    have hcases : pam4Coord a i = -3 * a ∨ pam4Coord a i = 3 * a := by
      fin_cases i <;> simp_all [pam4IndexBit, pam4Coord]
    rcases le_total 0 y.re with hr | hr <;> [rw [abs_of_nonneg hr]; rw [abs_of_nonpos hr]] <;>
      rcases hcases with hc | hc <;> rw [hc] <;> nlinarith
  have hlt : ‖y - qam16Point a sgn_x j‖ ^ 2 < ‖y - qam16Point a i j‖ ^ 2 := by
    have hsq : ∀ i', ‖y - qam16Point a i' j‖ ^ 2 =
        (y.re - pam4Coord a i') ^ 2 + (y.im - pam4Coord a j) ^ 2 := fun i' ↦ by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        qam16Point]; ring
    rw [hsq sgn_x, hsq i, hre0]; nlinarith [hy, ha]
  exact (minSqDist_le_of_mem hsgn_mem y).trans_lt (hmin1 ▸ hlt)

private lemma qam16_minSqDist_re_amp_gt {a : ℝ} (ha : 0 < a) {y : ℂ} (hy : 2 * a < |y.re|) :
    minSqDist ((qam16Constellation a ha).subconstellation 1 1) y <
      minSqDist ((qam16Constellation a ha).subconstellation 1 0) y := by
  classical
  obtain ⟨x0, hx0, hmin0⟩ :=
    exists_mem_eq_minSqDist (subconstellation_nonempty (qam16Constellation a ha) 1 0) y
  rw [qam16_subconstellation_eq_image, Finset.mem_image] at hx0
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx0
  have hl := (Finset.mem_filter.mp hij).2
  rw [(qam16Label_qam16Point ha i j).2.1] at hl
  let sgn_x : Fin 4 := if y.re < 0 then 0 else 3
  have hsgn_mem : qam16Point a sgn_x j ∈ (qam16Constellation a ha).subconstellation 1 1 := by
    rw [qam16_subconstellation_eq_image, Finset.mem_image]
    refine ⟨(sgn_x, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [(qam16Label_qam16Point ha _ _).2.1]
    dsimp [sgn_x]; split_ifs <;> rfl
  have hre1 : (y.re - pam4Coord a sgn_x) ^ 2 = (|y.re| - 3 * a) ^ 2 := by
    dsimp [sgn_x]; split_ifs with h
    · simp [pam4Coord, abs_of_neg h]; ring
    · simp [pam4Coord, abs_of_nonneg (not_lt.mp h)]
  have hre0 : (|y.re| - a) ^ 2 ≤ (y.re - pam4Coord a i) ^ 2 := by
    have hcases : pam4Coord a i = -a ∨ pam4Coord a i = a := by
      fin_cases i <;> simp_all [pam4IndexBit, pam4Coord]
    rcases le_total 0 y.re with hr | hr <;> [rw [abs_of_nonneg hr]; rw [abs_of_nonpos hr]] <;>
      rcases hcases with hc | hc <;> rw [hc] <;> nlinarith
  have hlt : ‖y - qam16Point a sgn_x j‖ ^ 2 < ‖y - qam16Point a i j‖ ^ 2 := by
    have hsq : ∀ i', ‖y - qam16Point a i' j‖ ^ 2 =
        (y.re - pam4Coord a i') ^ 2 + (y.im - pam4Coord a j) ^ 2 := fun i' ↦ by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        qam16Point]; ring
    rw [hsq sgn_x, hsq i, hre1]; nlinarith [hy, ha]
  exact (minSqDist_le_of_mem hsgn_mem y).trans_lt (hmin0 ▸ hlt)

private lemma minSqDist_swap_re_im (S : Finset ℂ) (y : ℂ) :
    minSqDist (S.image fun z ↦ ⟨z.im, z.re⟩) y = minSqDist S ⟨y.im, y.re⟩ := by
  classical
  have hiso : ∀ z : ℂ, ‖y - ⟨z.im, z.re⟩‖ = ‖(⟨y.im, y.re⟩ : ℂ) - z‖ := fun z ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  by_cases hS : S.Nonempty
  · rw [minSqDist_eq_inf' (hS.image _), minSqDist_eq_inf' hS, Finset.inf'_image]
    refine Finset.inf'_congr hS rfl fun z _ ↦ ?_
    dsimp [Function.comp_def]; rw [hiso z]
  · have hSim : ¬(S.image (fun z : ℂ ↦ (⟨z.im, z.re⟩ : ℂ))).Nonempty := by simpa using hS
    simp [minSqDist_def, hS, hSim]

private lemma qam16_sub3_eq_swap_sub1 {a : ℝ} (ha : 0 < a) (b : ZMod 2) :
    (qam16Constellation a ha).subconstellation 3 b =
      ((qam16Constellation a ha).subconstellation 1 b).image (fun z ↦ ⟨z.im, z.re⟩) := by
  classical
  rw [qam16_subconstellation_eq_image, qam16_subconstellation_eq_image, Finset.image_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, h, rfl⟩
    refine ⟨j, i, ?_, by simp [qam16Point]⟩
    simpa [(qam16Label_qam16Point ha _ _).2.1, (qam16Label_qam16Point ha _ _).2.2.2] using h
  · rintro ⟨j, i, h, rfl⟩
    refine ⟨i, j, ?_, by simp [qam16Point]⟩
    simpa [(qam16Label_qam16Point ha _ _).2.1, (qam16Label_qam16Point ha _ _).2.2.2] using h

private lemma qam16_ae_eq_of_partition {reg : ZMod 2 → Set ℂ} {S0 S1 : Set ℂ}
    (h01 : ∀ y ∈ S0, y ∈ reg 0) (h11 : ∀ y ∈ S1, y ∈ reg 1)
    (hdisj : ∀ y, y ∈ reg 0 → y ∈ reg 1 → False) (hcov : volume (S0 ∪ S1)ᶜ = 0) :
    reg 0 =ᵐ[volume] S0 ∧ reg 1 =ᵐ[volume] S1 :=
  ⟨ae_eq_set.mpr ⟨measure_mono_null (t := (S0 ∪ S1)ᶜ)
      (fun y ⟨h0, hn⟩ hu ↦ Or.elim hu hn fun h ↦ hdisj y h0 (h11 y h)) hcov,
    measure_mono_null (t := ∅) (fun y ⟨hy, hn⟩ ↦ hn (h01 y hy)) measure_empty⟩,
  ae_eq_set.mpr ⟨measure_mono_null (t := (S0 ∪ S1)ᶜ)
      (fun y ⟨h1, hn⟩ hu ↦ Or.elim hu (fun h ↦ hdisj y (h01 y h) h1) hn) hcov,
    measure_mono_null (t := ∅) (fun y ⟨hy, hn⟩ ↦ hn (h11 y hy)) measure_empty⟩⟩

/-- For all $a > 0$, $\sigma^2 > 0$, $s \in \mathrm{Fin}\ 4$, and $b \in \mathrm{ZMod}\ 2$, the
max-log decision region of `qam16Constellation a ha` agrees `volume`-a.e. with
`qam16DecisionRegion a s b`. -/
theorem qam16_approxDecisionRegion_ae_eq {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin 4) (b : ZMod 2) :
    approxDecisionRegion (qam16Constellation a ha) σSq s b =ᵐ[volume]
      qam16DecisionRegion a s b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hdisj : ∀ y, y ∈ approxDecisionRegion (qam16Constellation a ha) σSq s 0 →
      y ∈ approxDecisionRegion (qam16Constellation a ha) σSq s 1 → False := fun y h0 h1 ↦
    zero_ne_one (h0.symm.trans h1)
  fin_cases s
  · have hcov : volume (qam16DecisionRegion a 0 0 ∪ qam16DecisionRegion a 0 1)ᶜ = 0 := by
      refine measure_mono_null (t := {y : ℂ | y.re = 0}) (fun y hy ↦ ?_)
        (Complex.volume_setOf_re_eq 0)
      simp only [Set.mem_compl_iff, Set.mem_union, qam16DecisionRegion, h10, ↓reduceIte, not_or,
        Set.mem_ofPred_eq, not_lt] at hy
      exact le_antisymm hy.2 hy.1
    have hp := qam16_ae_eq_of_partition
      (fun y hy ↦ (mem_approxDecisionRegion_zero_iff (qam16Constellation a ha) hσ 0 y).mpr
        (qam16_minSqDist_re_sign ha hy).le)
      (fun y hy ↦ (mem_approxDecisionRegion_iff (qam16Constellation a ha) σSq 0 1 y).mpr (by
        rw [llrHardDecision_eq_one_iff]
        have h := mul_pos (one_div_pos.mpr hσ) (sub_pos.mpr (qam16_minSqDist_re_sign ha
          (y := (LinearIsometryEquiv.neg ℝ (E := ℂ)) y)
          (by simpa [qam16DecisionRegion, h10] using hy)))
        change 0 < approxBitLLR (qam16Constellation a ha) σSq 0
          ((LinearIsometryEquiv.neg ℝ (E := ℂ)) y) at h
        rw [approxBitLLR_isometry_neg (qam16Constellation a ha) σSq 0
          (qam16_isPositionSymmetry_bit0 ha)] at h
        exact neg_pos.mp h)) hdisj hcov
    rcases zmod2_cases_qam16 b with rfl | rfl <;> [exact hp.1; exact hp.2]
  · have hcov : volume (qam16DecisionRegion a 1 0 ∪ qam16DecisionRegion a 1 1)ᶜ = 0 := by
      refine measure_mono_null (t := {y : ℂ | |y.re| = 2 * a}) (fun y hy ↦ ?_)
        (qam16_volume_setOf_abs_re_eq (2 * a))
      simp only [Set.mem_compl_iff, Set.mem_union, qam16DecisionRegion, h10, ↓reduceIte, not_or,
        Set.mem_ofPred_eq, not_lt] at hy
      exact le_antisymm hy.2 hy.1
    have hp := qam16_ae_eq_of_partition
      (fun y hy ↦ (mem_approxDecisionRegion_zero_iff (qam16Constellation a ha) hσ 1 y).mpr
        (qam16_minSqDist_re_amp ha hy).le)
      (fun y hy ↦ (mem_approxDecisionRegion_one_iff (qam16Constellation a ha) hσ 1 y).mpr
        (qam16_minSqDist_re_amp_gt ha (by simpa [qam16DecisionRegion, h10] using hy))) hdisj hcov
    rcases zmod2_cases_qam16 b with rfl | rfl <;> [exact hp.1; exact hp.2]
  · have hcov : volume (qam16DecisionRegion a 2 0 ∪ qam16DecisionRegion a 2 1)ᶜ = 0 := by
      refine measure_mono_null (t := {y : ℂ | y.im = 0}) (fun y hy ↦ ?_)
        (Complex.volume_setOf_im_eq 0)
      simp only [Set.mem_compl_iff, Set.mem_union, qam16DecisionRegion, h10, ↓reduceIte, not_or,
        Set.mem_ofPred_eq, not_lt] at hy
      exact le_antisymm hy.2 hy.1
    have hp := qam16_ae_eq_of_partition
      (fun y hy ↦ (mem_approxDecisionRegion_zero_iff (qam16Constellation a ha) hσ 2 y).mpr
        (qam16_minSqDist_im_sign ha hy).le)
      (fun y hy ↦ (mem_approxDecisionRegion_iff (qam16Constellation a ha) σSq 2 1 y).mpr (by
        rw [llrHardDecision_eq_one_iff]
        have h := mul_pos (one_div_pos.mpr hσ) (sub_pos.mpr (qam16_minSqDist_im_sign ha
          (y := Complex.conjLIE y) (by simpa [qam16DecisionRegion, h10] using hy)))
        change 0 < approxBitLLR (qam16Constellation a ha) σSq 2 (Complex.conjLIE y) at h
        rw [approxBitLLR_isometry_neg (qam16Constellation a ha) σSq 2
          (qam16_isPositionSymmetry_bit2 ha)] at h
        exact neg_pos.mp h)) hdisj hcov
    rcases zmod2_cases_qam16 b with rfl | rfl <;> [exact hp.1; exact hp.2]
  · have hcov : volume (qam16DecisionRegion a 3 0 ∪ qam16DecisionRegion a 3 1)ᶜ = 0 := by
      refine measure_mono_null (t := {y : ℂ | |y.im| = 2 * a}) (fun y hy ↦ ?_)
        (qam16_volume_setOf_abs_im_eq (2 * a))
      simp only [Set.mem_compl_iff, Set.mem_union, qam16DecisionRegion, h10, ↓reduceIte, not_or,
        Set.mem_ofPred_eq, not_lt] at hy
      exact le_antisymm hy.2 hy.1
    have hp := qam16_ae_eq_of_partition
      (fun y hy ↦ (mem_approxDecisionRegion_zero_iff (qam16Constellation a ha) hσ 3 y).mpr (by
        rw [qam16_sub3_eq_swap_sub1 ha 0, qam16_sub3_eq_swap_sub1 ha 1,
          minSqDist_swap_re_im, minSqDist_swap_re_im]
        exact (qam16_minSqDist_re_amp ha (y := ⟨y.im, y.re⟩) hy).le))
      (fun y hy ↦ (mem_approxDecisionRegion_one_iff (qam16Constellation a ha) hσ 3 y).mpr (by
        rw [qam16_sub3_eq_swap_sub1 ha 0, qam16_sub3_eq_swap_sub1 ha 1,
          minSqDist_swap_re_im, minSqDist_swap_re_im]
        exact qam16_minSqDist_re_amp_gt ha (y := ⟨y.im, y.re⟩)
          (by simpa [qam16DecisionRegion, h10] using hy)))
      hdisj hcov
    rcases zmod2_cases_qam16 b with rfl | rfl <;> [exact hp.1; exact hp.2]

private lemma qam16_exact_bit0_pos {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    {y : ℂ} (hy : y.re < 0) :
    0 < bitLLR (qam16Constellation a ha) σSq 0 y := by
  classical
  rw [bitLLR_eq_log_sum_sub_log_sum _ hσ 0 y, sub_pos]
  refine Real.log_lt_log (sum_subconstellation_complexGaussianPDF_pos _ hσ 0 1 y) ?_
  let reflRe : ℂ → ℂ := fun z ↦ ⟨-z.re, z.im⟩
  have hrefl_inj : Function.Injective reflRe := fun z₁ z₂ h ↦ by
    have hre := neg_inj.mp (congrArg Complex.re h)
    have him := congrArg Complex.im h
    exact Complex.ext hre him
  have him : ((qam16Constellation a ha).subconstellation 0 0).image reflRe =
      (qam16Constellation a ha).subconstellation 0 1 := by
    rw [qam16_subconstellation_eq_image, qam16_subconstellation_eq_image, Finset.image_image]
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
      (qam16Label_qam16Point ha _ _).1]
    have hpt : ∀ i j, reflRe (qam16Point a i j) = qam16Point a (3 - i) j := fun i j ↦ by
      fin_cases i <;> apply Complex.ext <;> simp [reflRe, qam16Point, pam4Coord]
    constructor
    · rintro ⟨i, j, hi, rfl⟩
      exact ⟨3 - i, j, by rw [pam4IndexBit_three_sub, hi]; decide, (hpt i j).symm⟩
    · rintro ⟨i, j, hi, rfl⟩
      refine ⟨3 - i, j, by rw [pam4IndexBit_three_sub, hi]; decide, ?_⟩
      simp [hpt, show (3 : Fin 4) - (3 - i) = i by fin_cases i <;> rfl]
  rw [← him, Finset.sum_image fun _ _ _ _ h ↦ hrefl_inj h]
  have hpt : qam16Point a 1 1 ∈ (qam16Constellation a ha).subconstellation 0 0 := by
    rw [qam16_subconstellation_eq_image, Finset.mem_image]
    exact ⟨(1, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [(qam16Label_qam16Point ha _ _).1]; decide⟩, rfl⟩
  refine Finset.sum_lt_sum (fun x hx ↦ ?_) ⟨_, hpt, ?_⟩
  · have hxre : x.re < 0 := by
      rw [qam16_subconstellation_eq_image, Finset.mem_image] at hx
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx
      have hi := (Finset.mem_filter.mp hij).2
      rw [(qam16Label_qam16Point ha i j).1] at hi
      fin_cases i <;> simp_all [pam4IndexBit, qam16Point, pam4Coord]
    have hnorm : ‖y - x‖ ^ 2 < ‖y - reflRe x‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, reflRe]
      nlinarith
    rw [complexGaussianPDF_of_pos hσ, complexGaussianPDF_of_pos hσ]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hnorm.le) hσ.le)) (by positivity)
  · have hnorm : ‖y - qam16Point a 1 1‖ ^ 2 < ‖y - reflRe (qam16Point a 1 1)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        reflRe, qam16Point, pam4Coord]
      nlinarith
    rw [complexGaussianPDF_of_pos hσ, complexGaussianPDF_of_pos hσ]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (div_lt_div_of_pos_right (neg_lt_neg hnorm) hσ)) (by positivity)

private lemma qam16_exact_bit2_pos {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    {y : ℂ} (hy : y.im < 0) :
    0 < bitLLR (qam16Constellation a ha) σSq 2 y := by
  classical
  rw [bitLLR_eq_log_sum_sub_log_sum _ hσ 2 y, sub_pos]
  refine Real.log_lt_log (sum_subconstellation_complexGaussianPDF_pos _ hσ 2 1 y) ?_
  rw [← (qam16_isPositionSymmetry_bit2 ha).1,
    Finset.sum_image fun _ _ _ _ h ↦ Complex.conjLIE.injective h]
  have hpt : qam16Point a 1 1 ∈ (qam16Constellation a ha).subconstellation 2 0 := by
    rw [qam16_subconstellation_eq_image, Finset.mem_image]
    exact ⟨(1, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [(qam16Label_qam16Point ha _ _).2.2.1]; decide⟩, rfl⟩
  refine Finset.sum_lt_sum (fun x hx ↦ ?_) ⟨_, hpt, ?_⟩
  · have hxim : x.im < 0 := by
      rw [qam16_subconstellation_eq_image, Finset.mem_image] at hx
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx
      have hj := (Finset.mem_filter.mp hij).2
      rw [(qam16Label_qam16Point ha i j).2.2.1] at hj
      fin_cases j <;> simp_all [pam4IndexBit, qam16Point, pam4Coord]
    have hnorm : ‖y - x‖ ^ 2 < ‖y - Complex.conjLIE x‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.conjLIE_apply, Complex.conj_re, Complex.conj_im]
      nlinarith
    rw [complexGaussianPDF_of_pos hσ, complexGaussianPDF_of_pos hσ]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hnorm.le) hσ.le)) (by positivity)
  · have hnorm : ‖y - qam16Point a 1 1‖ ^ 2 < ‖y - Complex.conjLIE (qam16Point a 1 1)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.conjLIE_apply, Complex.conj_re, Complex.conj_im, qam16Point, pam4Coord]
      nlinarith
    rw [complexGaussianPDF_of_pos hσ, complexGaussianPDF_of_pos hσ]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (div_lt_div_of_pos_right (neg_lt_neg hnorm) hσ)) (by positivity)

/-- For 16-QAM sign bits $s \in \{0, 2\}$, the exact bit-LLR decision regions agree
`volume`-a.e. with the half-planes `qam16DecisionRegion a s b` for every $a > 0, \sigma^2 > 0$. -/
theorem qam16_exactDecisionRegion_ae_eq_sign {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    {s : Fin 4} (hs : s = 0 ∨ s = 2) (b : ZMod 2) :
    exactDecisionRegion (qam16Constellation a ha) σSq s b =ᵐ[volume]
      qam16DecisionRegion a s b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hdisj : ∀ y, y ∈ exactDecisionRegion (qam16Constellation a ha) σSq s 0 →
      y ∈ exactDecisionRegion (qam16Constellation a ha) σSq s 1 → False := fun y h0 h1 ↦
    zero_ne_one (h0.symm.trans h1)
  rcases hs with rfl | rfl
  · have hcov : volume (qam16DecisionRegion a 0 0 ∪ qam16DecisionRegion a 0 1)ᶜ = 0 := by
      refine measure_mono_null (t := {y : ℂ | y.re = 0}) (fun y hy ↦ ?_)
        (Complex.volume_setOf_re_eq 0)
      simp only [Set.mem_compl_iff, Set.mem_union, qam16DecisionRegion, h10, ↓reduceIte, not_or,
        Set.mem_ofPred_eq, not_lt] at hy
      exact le_antisymm hy.2 hy.1
    have hp := qam16_ae_eq_of_partition
      (fun y hy ↦ (mem_exactDecisionRegion_iff (qam16Constellation a ha) σSq 0 0 y).mpr (by
        rw [llrHardDecision_eq_zero_iff]; exact (qam16_exact_bit0_pos ha hσ hy).le))
      (fun y hy ↦ (mem_exactDecisionRegion_iff (qam16Constellation a ha) σSq 0 1 y).mpr (by
        rw [llrHardDecision_eq_one_iff]
        have hp' := qam16_exact_bit0_pos ha hσ
          (y := (LinearIsometryEquiv.neg ℝ (E := ℂ)) y)
          (by simpa [qam16DecisionRegion, h10] using hy)
        rw [bitLLR_isometry_neg (qam16Constellation a ha) σSq 0
          (qam16_isPositionSymmetry_bit0 ha)] at hp'
        exact neg_pos.mp hp')) hdisj hcov
    rcases zmod2_cases_qam16 b with rfl | rfl <;> [exact hp.1; exact hp.2]
  · have hcov : volume (qam16DecisionRegion a 2 0 ∪ qam16DecisionRegion a 2 1)ᶜ = 0 := by
      refine measure_mono_null (t := {y : ℂ | y.im = 0}) (fun y hy ↦ ?_)
        (Complex.volume_setOf_im_eq 0)
      simp only [Set.mem_compl_iff, Set.mem_union, qam16DecisionRegion, h10, ↓reduceIte, not_or,
        Set.mem_ofPred_eq, not_lt] at hy
      exact le_antisymm hy.2 hy.1
    have hp := qam16_ae_eq_of_partition
      (fun y hy ↦ (mem_exactDecisionRegion_iff (qam16Constellation a ha) σSq 2 0 y).mpr (by
        rw [llrHardDecision_eq_zero_iff]; exact (qam16_exact_bit2_pos ha hσ hy).le))
      (fun y hy ↦ (mem_exactDecisionRegion_iff (qam16Constellation a ha) σSq 2 1 y).mpr (by
        rw [llrHardDecision_eq_one_iff]
        have hp' := qam16_exact_bit2_pos ha hσ (y := Complex.conjLIE y)
          (by simpa [qam16DecisionRegion, h10] using hy)
        rw [bitLLR_isometry_neg (qam16Constellation a ha) σSq 2
          (qam16_isPositionSymmetry_bit2 ha)] at hp'
        exact neg_pos.mp hp')) hdisj hcov
    rcases zmod2_cases_qam16 b with rfl | rfl <;> [exact hp.1; exact hp.2]

/-- Exact hard-decision symmetry for 16-QAM sign bits $s \in \{0, 2\}$ on `qam16DecisionRegion`.
-/
theorem qam16_posHardDecisionProb_symm_sign {a : ℝ} (ha : 0 < a) (σSq : ℝ)
    {s : Fin 4} (hs : s = 0 ∨ s = 2) :
    posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 0 0 =
      posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s 1 1 := by
  classical
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  refine posHardDecisionProb_zero_zero_eq_one_one _ σSq (qam16DecisionRegion a) s ?_
  rcases hs with rfl | rfl
  · exact sum_integral_subconstellation_eq_of_isometry (qam16Constellation a ha) σSq
      (qam16DecisionRegion a) 0 (LinearIsometryEquiv.neg ℝ (E := ℂ))
      (qam16_isPositionSymmetry_bit0 ha).1
      (ae_of_all _ fun y ↦ by simp [qam16DecisionRegion, h10])
  · exact sum_integral_subconstellation_eq_of_isometry (qam16Constellation a ha) σSq
      (qam16DecisionRegion a) 2 Complex.conjLIE (qam16_isPositionSymmetry_bit2 ha).1
      (ae_of_all _ fun y ↦ by simp [qam16DecisionRegion, h10])

/-- Exact hard-decision symmetry for 16-QAM sign bits $s \in \{0, 2\}$ on `exactDecisionRegion`.
-/
theorem qam16_posHardDecisionProb_exact_symm_sign {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    {s : Fin 4} (hs : s = 0 ∨ s = 2) :
    posHardDecisionProb (qam16Constellation a ha) σSq
        (exactDecisionRegion (qam16Constellation a ha) σSq) s 0 0 =
      posHardDecisionProb (qam16Constellation a ha) σSq
        (exactDecisionRegion (qam16Constellation a ha) σSq) s 1 1 := by
  have heq (c b : ZMod 2) : posHardDecisionProb (qam16Constellation a ha) σSq
      (exactDecisionRegion (qam16Constellation a ha) σSq) s c b =
      posHardDecisionProb (qam16Constellation a ha) σSq (qam16DecisionRegion a) s c b := by
    rw [posHardDecisionProb_def, posHardDecisionProb_def]
    refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_)
    exact setIntegral_congr_set (qam16_exactDecisionRegion_ae_eq_sign ha hσ hs b)
  rw [heq 0 0, heq 1 1]
  exact qam16_posHardDecisionProb_symm_sign ha σSq hs

/-- Continuous output symmetry of the 16-QAM position-level LLR law for sign bits $s \in \{0, 2\}$.
-/
theorem qam16_posLLRMeasure_map_neg_sign {a : ℝ} (ha : 0 < a) {σSq : ℝ} (hσ : 0 < σSq)
    {s : Fin 4} (hs : s = 0 ∨ s = 2) :
    ((posChannelMeasure (qam16Constellation a ha) σSq s 0).map
        (bitLLR (qam16Constellation a ha) σSq s)).map (-·) =
      (posChannelMeasure (qam16Constellation a ha) σSq s 1).map
        (bitLLR (qam16Constellation a ha) σSq s) := by
  rcases hs with rfl | rfl
  · exact posLLRMeasure_map_neg_isometry _ hσ 0 (qam16_isPositionSymmetry_bit0 ha)
  · exact posLLRMeasure_map_neg_isometry _ hσ 2 (qam16_isPositionSymmetry_bit2 ha)

end QAM16

end Papers.arxiv_2403_02850

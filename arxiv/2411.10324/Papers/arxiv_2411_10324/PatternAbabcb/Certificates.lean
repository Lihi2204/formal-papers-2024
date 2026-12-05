module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Algebra.Polynomial.SturmInterval
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sturm Root-Isolation and Sign Certificates for the `ababcb` Pattern

Explicit restitution thresholds, univariate polynomial evaluators, kernel-verified Sturm
root-uniqueness theorems, rational enclosures, and strict sign certificates on `(0, 1)`,
`(0, 5 - 2 * √6)`, and `[5 - 2 * √6, 1)` for the six-collision `ababcb` collapse pattern
and the four-particle Cipra et al. existence threshold.

## Main declarations

- `ababcbCritR`, `ababcbCritR_sq_sub_ten_add_one`, `ababcbCritR_bounds`, `quadCrit_pos_iff`,
  `quadCrit_eq_zero_iff`, `quadCrit_neg_iff`, `ababcbDoubleRootR`, `three_mul_ababcbDoubleRootR_sq`,
  `ababcbDoubleRootR_bounds`, `three_mul_sq_sub_fourteen_add_three_eq_zero_iff`, `ababcbP0`,
  `existsUnique_root_ababcbP0_Ioo`, `ababcbSpecSplitR`, `ababcbSpecSplitR_spec`,
  `ababcbSpecSplitR_bounds`, `ababcbCritR_lt_ababcbSpecSplitR`, `ababcbP1`,
  `existsUnique_root_ababcbP1_Ioo`, `ababcbAdRootR`, `ababcbAdRootR_spec`, `ababcbAdRootR_bounds`,
  `ababcbSpecSplitR_lt_ababcbAdRootR`, `exists_root_ababcbP1_le_zero`,
  `exists_root_ababcbP1_ge_one`, `ababcbP2`, `ababcbP3`, `ababcbP3Rev`, `ababcbQDen`,
  `ababcbQDenRev`, `five_mul_r_pow_four_sub_pos`, `five_mul_r_sq_sub_two_r_add_five_pos`,
  `r_sq_add_fourteen_mul_r_add_one_pos`, `r_pow_four_sub_eight_mul_r_cube_add_pos`,
  `palindromic_quartic_pos_of_mem_Icc`, `r_sq_sub_six_mul_r_add_one_pos_of_mem_Icc`,
  `ababcbTraceNum`, `ababcbQuadNum`, `cp_eval_one_num_pos_of_mem_Ioo`,
  `three_mul_sixty_four_sub_ababcbTraceNum_pos`, `cp_shift_linear_coeff_pos`, `cipraExistPoly`,
  `existsUnique_root_cipraExistPoly_Icc`, `existsUnique_root_cipraExistPoly_Ioo_tight`.

## Source correspondence

- `asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`):
  `\label{THEORPatteAsyme}`, lines 110–315 (Steps 1–4 of the `ababcb` pattern analysis).
- `main.tex`: lines 915–940 (Cipra et al. existence polynomial).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2411_10324

section CriticalThresholds

/-- Critical restitution threshold $5 - 2\sqrt{6}$ for the `ababcb` pattern. -/
noncomputable def ababcbCritR : ℝ := 5 - 2 * Real.sqrt 6
theorem ababcbCritR_def : ababcbCritR = 5 - 2 * Real.sqrt 6 := by rfl

/-- Minimal quadratic relation satisfied by `ababcbCritR`. -/
theorem ababcbCritR_sq_sub_ten_add_one : ababcbCritR ^ 2 - 10 * ababcbCritR + 1 = 0 := by
  rw [ababcbCritR_def]; linear_combination 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

/-- Tight rational enclosure $0.101 < 5 - 2\sqrt{6} < 0.102$. -/
theorem ababcbCritR_bounds : (101 : ℝ) / 1000 < ababcbCritR ∧ ababcbCritR < 102 / 1000 := by
  rw [ababcbCritR_def]
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  constructor <;> by_contra h <;> push Not at h <;> nlinarith

theorem ababcbCritR_pos : 0 < ababcbCritR := by linarith [ababcbCritR_bounds.1]
theorem ababcbCritR_lt_one : ababcbCritR < 1 := by linarith [ababcbCritR_bounds.2]
theorem ababcbCritR_mem_Ioo : ababcbCritR ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨ababcbCritR_pos, ababcbCritR_lt_one⟩

private lemma quadCrit_factor (r : ℝ) :
    r ^ 2 - 10 * r + 1 = (r - ababcbCritR) * (r - (10 - ababcbCritR)) := by
  linear_combination ababcbCritR_sq_sub_ten_add_one
private lemma quadCrit_other_neg {r : ℝ} (hr : r ≤ 1) : r - (10 - ababcbCritR) < 0 := by
  linarith [ababcbCritR_lt_one]

/-- On `(0, 1)`, `r^2 - 10 * r + 1 > 0` iff `r < ababcbCritR`. -/
theorem quadCrit_pos_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < r ^ 2 - 10 * r + 1 ↔ r < ababcbCritR := by
  rw [quadCrit_factor]; have hneg := quadCrit_other_neg hr.2.le
  constructor <;> intro h <;> nlinarith
/-- On `(0, 1)`, `r^2 - 10 * r + 1 = 0` iff `r = ababcbCritR`. -/
theorem quadCrit_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r ^ 2 - 10 * r + 1 = 0 ↔ r = ababcbCritR := by
  rw [quadCrit_factor]; have hneg := quadCrit_other_neg hr.2.le
  exact ⟨fun h ↦ by rcases mul_eq_zero.mp h with h1 | h2 <;> linarith, fun h ↦ by subst h; simp⟩
/-- On `(0, 1)`, `r^2 - 10 * r + 1 < 0` iff `ababcbCritR < r`. -/
theorem quadCrit_neg_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r ^ 2 - 10 * r + 1 < 0 ↔ ababcbCritR < r := by
  rw [quadCrit_factor]; have hneg := quadCrit_other_neg hr.2.le
  constructor <;> intro h <;> nlinarith
/-- Nonpositivity of `r^2 - 10 * r + 1` on `[ababcbCritR, 1)`. -/
theorem quadCrit_nonpos_of_mem_Ico {r : ℝ} (hr : r ∈ Set.Ico ababcbCritR 1) :
    r ^ 2 - 10 * r + 1 ≤ 0 := by
  have hmem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨ababcbCritR_pos.trans_le hr.1, hr.2⟩
  rcases hr.1.eq_or_lt with rfl | hlt
  · exact le_of_eq ((quadCrit_eq_zero_iff hmem).mpr rfl)
  · exact ((quadCrit_neg_iff hmem).mpr hlt).le

/-- Double-eigenvalue restitution parameter $(7 - 2\sqrt{10})/3$ in the discriminant of $M$. -/
noncomputable def ababcbDoubleRootR : ℝ := (7 - 2 * Real.sqrt 10) / 3
theorem ababcbDoubleRootR_def : ababcbDoubleRootR = (7 - 2 * Real.sqrt 10) / 3 := by rfl
/-- Minimal quadratic relation satisfied by `ababcbDoubleRootR`. -/
theorem three_mul_ababcbDoubleRootR_sq :
    3 * ababcbDoubleRootR ^ 2 - 14 * ababcbDoubleRootR + 3 = 0 := by
  rw [ababcbDoubleRootR_def]
  linear_combination (4 / 3 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
/-- Tight rational enclosure $0.225 < (7 - 2\sqrt{10})/3 < 0.226$. -/
theorem ababcbDoubleRootR_bounds :
    (225 : ℝ) / 1000 < ababcbDoubleRootR ∧ ababcbDoubleRootR < 226 / 1000 := by
  rw [ababcbDoubleRootR_def]
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  constructor <;> by_contra h <;> push Not at h <;> nlinarith
theorem ababcbDoubleRootR_mem_Ioo : ababcbDoubleRootR ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [ababcbDoubleRootR_bounds.1], by linarith [ababcbDoubleRootR_bounds.2]⟩
/-- On `(0, 1)`, `3 * r^2 - 14 * r + 3 = 0` iff `r = ababcbDoubleRootR`. -/
theorem three_mul_sq_sub_fourteen_add_three_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    3 * r ^ 2 - 14 * r + 3 = 0 ↔ r = ababcbDoubleRootR := by
  have hfac : 3 * r ^ 2 - 14 * r + 3 =
      3 * (r - ababcbDoubleRootR) * (r - (14 / 3 - ababcbDoubleRootR)) := by
    linear_combination three_mul_ababcbDoubleRootR_sq
  have hneg : r - (14 / 3 - ababcbDoubleRootR) < 0 := by linarith [hr.2, ababcbDoubleRootR_bounds.2]
  rw [hfac]; constructor
  · intro h; rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4 <;> [norm_num at h3; linarith]
    · linarith
  · intro h; subst h; simp

end CriticalThresholds

section SturmHelpers

private lemma continuous_of_ratList {cs : List ℚ} {f : ℝ → ℝ}
    (heval : ∀ r : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval r = f r) :
    Continuous f := by
  simpa only [heval] using ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).continuous

private lemma uniqueRoot_Ioo_of_sturm {cs : List ℚ} {f : ℝ → ℝ} (a b : ℚ)
    (heval : ∀ r : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval r = f r)
    (hbool : Polynomial.polyUniqueRootIooBool cs a b = true) :
    ∃! r : ℝ, r ∈ Set.Ioo (a : ℝ) b ∧ f r = 0 := by
  simpa only [heval] using (Polynomial.polyUniqueRootIooBool_eq_true_iff cs a b).mp hbool

private lemma neg_on_Icc_of_sturm {cs : List ℚ} {f : ℝ → ℝ} (a b : ℚ)
    (heval : ∀ r : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval r = f r)
    (hbool : Polynomial.polyNegOnIccBool cs a b = true) :
    ∀ r ∈ Set.Icc (a : ℝ) b, f r < 0 := by
  simpa only [heval] using (Polynomial.polyNegOnIccBool_eq_true_iff cs a b).mp hbool

private lemma pos_on_Icc_divInt (cs : List ℚ) (f : ℝ → ℝ) (n d : ℤ)
    (heval : ∀ r : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval r = f r)
    (hbool : Polynomial.polyPosOnIccBool cs 0 (Rat.divInt n d) = true) :
    ∀ r ∈ Set.Icc (0 : ℝ) ((n : ℝ) / d), 0 < f r := fun r hr ↦ by
  simpa only [heval] using (Polynomial.polyPosOnIccBool_eq_true_iff cs 0 (Rat.divInt n d)).mp
    hbool r (by simpa only [Rat.cast_zero, Rat.cast_divInt] using hr)

private lemma pos_on_Ico_of_uniqueRoot {f : ℝ → ℝ} {a b r₀ : ℝ} (hf : Continuous f)
    (hr₀ : r₀ ∈ Set.Ioo a b ∧ f r₀ = 0) (huniq : ∀ r, r ∈ Set.Ioo a b ∧ f r = 0 → r = r₀)
    (ha : 0 < f a) : ∀ r ∈ Set.Ico a r₀, 0 < f r := by
  intro r hr; by_contra hle; push Not at hle
  obtain ⟨c, ⟨hca, hcr⟩, hfc⟩ := intermediate_value_Icc' hr.1 hf.continuousOn ⟨hle, ha.le⟩
  have hne : c ≠ a := fun h ↦ by rw [h] at hfc; linarith
  have := huniq c ⟨⟨lt_of_le_of_ne hca hne.symm, hcr.trans_lt (hr.2.trans hr₀.1.2)⟩, hfc⟩
  linarith [hr.2]

private lemma neg_on_Ioc_of_uniqueRoot {f : ℝ → ℝ} {a b r₀ : ℝ} (hf : Continuous f)
    (hr₀ : r₀ ∈ Set.Ioo a b ∧ f r₀ = 0) (huniq : ∀ r, r ∈ Set.Ioo a b ∧ f r = 0 → r = r₀)
    (hb : f b < 0) : ∀ r ∈ Set.Ioc r₀ b, f r < 0 := by
  intro r hr; by_contra hge; push Not at hge
  obtain ⟨c, ⟨hrc, hcb⟩, hfc⟩ := intermediate_value_Icc' hr.2 hf.continuousOn ⟨hb.le, hge⟩
  have hne : c ≠ b := fun h ↦ by rw [h] at hfc; linarith
  have := huniq c ⟨⟨hr₀.1.1.trans (hr.1.trans_le hrc), lt_of_le_of_ne hcb hne⟩, hfc⟩
  linarith [hr.1]

private lemma lt_uniqueRoot_of_pos {f : ℝ → ℝ} {a b r₀ a' : ℝ} (hf : Continuous f)
    (hr₀ : r₀ ∈ Set.Ioo a b ∧ f r₀ = 0) (huniq : ∀ r, r ∈ Set.Ioo a b ∧ f r = 0 → r = r₀)
    (hb : f b < 0) (ha' : a' ∈ Set.Ioo a b) (hfa' : 0 < f a') : a' < r₀ := by
  by_contra hle; push Not at hle; rcases hle.lt_or_eq with hlt | rfl
  · linarith [neg_on_Ioc_of_uniqueRoot hf hr₀ huniq hb a' ⟨hlt, ha'.2.le⟩]
  · linarith [hr₀.2]

private lemma uniqueRoot_lt_of_neg {f : ℝ → ℝ} {a b r₀ b' : ℝ} (hf : Continuous f)
    (hr₀ : r₀ ∈ Set.Ioo a b ∧ f r₀ = 0) (huniq : ∀ r, r ∈ Set.Ioo a b ∧ f r = 0 → r = r₀)
    (ha : 0 < f a) (hb' : b' ∈ Set.Ioo a b) (hfb' : f b' < 0) : r₀ < b' := by
  by_contra hle; push Not at hle; rcases hle.lt_or_eq with hlt | rfl
  · linarith [pos_on_Ico_of_uniqueRoot hf hr₀ huniq ha b' ⟨hb'.1.le, hlt⟩]
  · linarith [hr₀.2]

private lemma unit_bounds {cs : List ℚ} {f : ℝ → ℝ} {r₀ a' b' : ℝ}
    (heval : ∀ r : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval r = f r)
    (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ f r₀ = 0)
    (huniq : ∀ r, r ∈ Set.Ioo (0 : ℝ) 1 ∧ f r = 0 → r = r₀)
    (ha : 0 < f 0 := by norm_num) (hb : f 1 < 0 := by norm_num)
    (ha' : a' ∈ Set.Ioo (0 : ℝ) 1 := by norm_num) (hb' : b' ∈ Set.Ioo (0 : ℝ) 1 := by norm_num)
    (hfa' : 0 < f a' := by norm_num) (hfb' : f b' < 0 := by norm_num) :
    a' < r₀ ∧ r₀ < b' :=
  ⟨lt_uniqueRoot_of_pos (continuous_of_ratList heval) hr₀ huniq hb ha' hfa',
   uniqueRoot_lt_of_neg (continuous_of_ratList heval) hr₀ huniq ha hb' hfb'⟩

private lemma unit_tight {cs : List ℚ} {f : ℝ → ℝ} {a' b' : ℝ}
    (heval : ∀ r : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval r = f r)
    (huniq_ex : ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ f r = 0)
    (ha : 0 < f 0 := by norm_num) (hb : f 1 < 0 := by norm_num)
    (ha' : a' ∈ Set.Ioo (0 : ℝ) 1 := by norm_num) (hb' : b' ∈ Set.Ioo (0 : ℝ) 1 := by norm_num)
    (hfa' : 0 < f a' := by norm_num) (hfb' : f b' < 0 := by norm_num) :
    ∃! r : ℝ, r ∈ Set.Ioo a' b' ∧ f r = 0 := by
  obtain ⟨r₀, hr₀, huniq⟩ := huniq_ex
  exact ⟨r₀, ⟨unit_bounds heval hr₀ huniq ha hb ha' hb' hfa' hfb', hr₀.2⟩,
    fun r hr ↦ huniq r ⟨⟨ha'.1.trans hr.1.1, hr.1.2.trans hb'.2⟩, hr.2⟩⟩

private lemma unit_pos_Icc {cs : List ℚ} {f : ℝ → ℝ} {a' r : ℝ}
    (heval : ∀ r : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval r = f r)
    (huniq_ex : ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ f r = 0) (hr : r ∈ Set.Icc (0 : ℝ) a')
    (ha : 0 < f 0 := by norm_num) (hb : f 1 < 0 := by norm_num)
    (ha' : a' ∈ Set.Ioo (0 : ℝ) 1 := by norm_num) (hfa' : 0 < f a' := by norm_num) : 0 < f r := by
  obtain ⟨r₀, hr₀, huniq⟩ := huniq_ex; have hf := continuous_of_ratList heval
  exact pos_on_Ico_of_uniqueRoot hf hr₀ huniq ha r
    ⟨hr.1, hr.2.trans_lt (lt_uniqueRoot_of_pos hf hr₀ huniq hb ha' hfa')⟩

private lemma unit_neg_Icc {cs : List ℚ} {f : ℝ → ℝ} {b' r : ℝ}
    (heval : ∀ r : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval r = f r)
    (huniq_ex : ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ f r = 0) (hr : r ∈ Set.Icc b' (1 : ℝ))
    (ha : 0 < f 0 := by norm_num) (hb : f 1 < 0 := by norm_num)
    (hb' : b' ∈ Set.Ioo (0 : ℝ) 1 := by norm_num) (hfb' : f b' < 0 := by norm_num) : f r < 0 := by
  obtain ⟨r₀, hr₀, huniq⟩ := huniq_ex; have hf := continuous_of_ratList heval
  exact neg_on_Ioc_of_uniqueRoot hf hr₀ huniq hb r
    ⟨(uniqueRoot_lt_of_neg hf hr₀ huniq ha hb' hfb').trans_le hr.1, hr.2⟩

end SturmHelpers

section AbabcbPolynomials

/-- Discriminant tenth-degree polynomial $P_0(r)$ governing three real eigenvalues of $M$. -/
noncomputable def ababcbP0 (r : ℝ) : ℝ :=
  41 * r ^ 10 - 646 * r ^ 9 + 3733 * r ^ 8 - 14600 * r ^ 7 + 42306 * r ^ 6 - 78052 * r ^ 5 +
    42306 * r ^ 4 - 14600 * r ^ 3 + 3733 * r ^ 2 - 646 * r + 41
theorem ababcbP0_def : ababcbP0 = fun r : ℝ ↦ 41 * r ^ 10 - 646 * r ^ 9 + 3733 * r ^ 8 -
    14600 * r ^ 7 + 42306 * r ^ 6 - 78052 * r ^ 5 + 42306 * r ^ 4 - 14600 * r ^ 3 + 3733 * r ^ 2 -
      646 * r + 41 := by rfl
@[simp, grind =] theorem ababcbP0_apply (r : ℝ) : ababcbP0 r = 41 * r ^ 10 - 646 * r ^ 9 +
    3733 * r ^ 8 - 14600 * r ^ 7 + 42306 * r ^ 6 - 78052 * r ^ 5 + 42306 * r ^ 4 - 14600 * r ^ 3 +
      3733 * r ^ 2 - 646 * r + 41 := by rfl
private def ababcbP0List : List ℚ :=
  [41, -646, 3733, -14600, 42306, -78052, 42306, -14600, 3733, -646, 41]
private lemma ababcbP0_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly ababcbP0List).map (Rat.castHom ℝ)).eval r = ababcbP0 r := by
  simp [ababcbP0List, Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring

/-- Unique real root of `ababcbP0` in $(0, 1)$. -/
theorem existsUnique_root_ababcbP0_Ioo : ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ ababcbP0 r = 0 := by
  simpa using uniqueRoot_Ioo_of_sturm 0 1 ababcbP0_ratList (by decide)
/-- Unique real root $r_* \simeq 0.11384$ of `ababcbP0` in $(0, 1)$. -/
noncomputable def ababcbSpecSplitR : ℝ := Classical.choose existsUnique_root_ababcbP0_Ioo.exists
theorem ababcbSpecSplitR_spec :
    ababcbSpecSplitR ∈ Set.Ioo (0 : ℝ) 1 ∧ ababcbP0 ababcbSpecSplitR = 0 :=
  Classical.choose_spec existsUnique_root_ababcbP0_Ioo.exists
theorem ababcbSpecSplitR_mem_Ioo : ababcbSpecSplitR ∈ Set.Ioo (0 : ℝ) 1 := ababcbSpecSplitR_spec.1
theorem ababcbP0_ababcbSpecSplitR : ababcbP0 ababcbSpecSplitR = 0 := ababcbSpecSplitR_spec.2
theorem ababcbSpecSplitR_eq_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h0 : ababcbP0 r = 0) :
    r = ababcbSpecSplitR := existsUnique_root_ababcbP0_Ioo.unique ⟨hr, h0⟩ ababcbSpecSplitR_spec
/-- Tight rational enclosure $0.1138 < r_* < 0.1139$. -/
theorem ababcbSpecSplitR_bounds :
    (1138 : ℝ) / 10000 < ababcbSpecSplitR ∧ ababcbSpecSplitR < 1139 / 10000 :=
  unit_bounds ababcbP0_ratList ababcbSpecSplitR_spec
    (fun r hr ↦ ababcbSpecSplitR_eq_of_mem_Ioo hr.1 hr.2)
/-- Strict ordering `ababcbCritR < ababcbSpecSplitR`. -/
theorem ababcbCritR_lt_ababcbSpecSplitR : ababcbCritR < ababcbSpecSplitR := by
  linarith [ababcbCritR_bounds.2, ababcbSpecSplitR_bounds.1]
theorem ababcbP0_pos_of_mem_Ico {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) ababcbSpecSplitR) :
    0 < ababcbP0 r := pos_on_Ico_of_uniqueRoot (continuous_of_ratList ababcbP0_ratList)
  ababcbSpecSplitR_spec (fun s hs ↦ ababcbSpecSplitR_eq_of_mem_Ioo hs.1 hs.2) (by norm_num) r hr
theorem ababcbP0_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    0 < ababcbP0 r := ababcbP0_pos_of_mem_Ico ⟨hr.1.le, hr.2⟩
theorem ababcbP0_pos_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1138 / 10000)) :
    0 < ababcbP0 r := ababcbP0_pos_of_mem_Ico ⟨hr.1, hr.2.trans_lt ababcbSpecSplitR_bounds.1⟩
theorem ababcbP0_pos_of_mem_Ioc_crit {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) ababcbCritR) :
    0 < ababcbP0 r := ababcbP0_pos_of_mem_Ioo ⟨hr.1, hr.2.trans_lt ababcbCritR_lt_ababcbSpecSplitR⟩
theorem ababcbP0_neg_of_mem_Ioc {r : ℝ} (hr : r ∈ Set.Ioc ababcbSpecSplitR 1) : ababcbP0 r < 0 :=
  neg_on_Ioc_of_uniqueRoot (continuous_of_ratList ababcbP0_ratList) ababcbSpecSplitR_spec
    (fun s hs ↦ ababcbSpecSplitR_eq_of_mem_Ioo hs.1 hs.2) (by norm_num) r hr
theorem ababcbP0_neg_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo ababcbSpecSplitR 1) : ababcbP0 r < 0 :=
  ababcbP0_neg_of_mem_Ioc ⟨hr.1, hr.2.le⟩
theorem ababcbP0_neg_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc ((1139 : ℝ) / 10000) 1) :
    ababcbP0 r < 0 := ababcbP0_neg_of_mem_Ioc ⟨ababcbSpecSplitR_bounds.2.trans_le hr.1, hr.2⟩

/-- Eleventh-degree resultant polynomial $P_1(r)$ for common roots of $a - d$ and
$\mathrm{cp}(M)$. -/
noncomputable def ababcbP1 (r : ℝ) : ℝ :=
  17 * r ^ 11 - 435 * r ^ 10 + 4363 * r ^ 9 - 22753 * r ^ 8 + 61530 * r ^ 7 - 65806 * r ^ 6 -
    27194 * r ^ 5 + 24494 * r ^ 4 - 9499 * r ^ 3 + 3025 * r ^ 2 - 545 * r + 35
theorem ababcbP1_def : ababcbP1 = fun r : ℝ ↦ 17 * r ^ 11 - 435 * r ^ 10 + 4363 * r ^ 9 -
    22753 * r ^ 8 + 61530 * r ^ 7 - 65806 * r ^ 6 - 27194 * r ^ 5 + 24494 * r ^ 4 - 9499 * r ^ 3 +
      3025 * r ^ 2 - 545 * r + 35 := by rfl
@[simp, grind =] theorem ababcbP1_apply (r : ℝ) : ababcbP1 r = 17 * r ^ 11 - 435 * r ^ 10 +
    4363 * r ^ 9 - 22753 * r ^ 8 + 61530 * r ^ 7 - 65806 * r ^ 6 - 27194 * r ^ 5 + 24494 * r ^ 4 -
      9499 * r ^ 3 + 3025 * r ^ 2 - 545 * r + 35 := by rfl
private def ababcbP1List : List ℚ :=
  [35, -545, 3025, -9499, 24494, -27194, -65806, 61530, -22753, 4363, -435, 17]
private lemma ababcbP1_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly ababcbP1List).map (Rat.castHom ℝ)).eval r = ababcbP1 r := by
  simp [ababcbP1List, Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring

/-- Unique real root of `ababcbP1` in $(0, 1)$. -/
theorem existsUnique_root_ababcbP1_Ioo : ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ ababcbP1 r = 0 := by
  simpa using uniqueRoot_Ioo_of_sturm 0 1 ababcbP1_ratList (by decide)
/-- Unique real root $r_2 \simeq 0.13145$ of `ababcbP1` in $(0, 1)$. -/
noncomputable def ababcbAdRootR : ℝ := Classical.choose existsUnique_root_ababcbP1_Ioo.exists
theorem ababcbAdRootR_spec : ababcbAdRootR ∈ Set.Ioo (0 : ℝ) 1 ∧ ababcbP1 ababcbAdRootR = 0 :=
  Classical.choose_spec existsUnique_root_ababcbP1_Ioo.exists
theorem ababcbAdRootR_mem_Ioo : ababcbAdRootR ∈ Set.Ioo (0 : ℝ) 1 := ababcbAdRootR_spec.1
theorem ababcbP1_ababcbAdRootR : ababcbP1 ababcbAdRootR = 0 := ababcbAdRootR_spec.2
theorem ababcbAdRootR_eq_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h0 : ababcbP1 r = 0) :
    r = ababcbAdRootR := existsUnique_root_ababcbP1_Ioo.unique ⟨hr, h0⟩ ababcbAdRootR_spec
/-- Tight rational enclosure $0.1314 < r_2 < 0.1315$. -/
theorem ababcbAdRootR_bounds :
    (1314 : ℝ) / 10000 < ababcbAdRootR ∧ ababcbAdRootR < 1315 / 10000 :=
  unit_bounds ababcbP1_ratList ababcbAdRootR_spec (fun r hr ↦ ababcbAdRootR_eq_of_mem_Ioo hr.1 hr.2)
/-- Strict ordering `ababcbSpecSplitR < ababcbAdRootR`. -/
theorem ababcbSpecSplitR_lt_ababcbAdRootR : ababcbSpecSplitR < ababcbAdRootR := by
  linarith [ababcbSpecSplitR_bounds.2, ababcbAdRootR_bounds.1]
theorem ababcbP1_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbAdRootR) :
    0 < ababcbP1 r := pos_on_Ico_of_uniqueRoot (continuous_of_ratList ababcbP1_ratList)
  ababcbAdRootR_spec (fun s hs ↦ ababcbAdRootR_eq_of_mem_Ioo hs.1 hs.2) (by norm_num) r
  ⟨hr.1.le, hr.2⟩
theorem ababcbP1_neg_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo ababcbAdRootR 1) : ababcbP1 r < 0 :=
  neg_on_Ioc_of_uniqueRoot (continuous_of_ratList ababcbP1_ratList) ababcbAdRootR_spec
    (fun s hs ↦ ababcbAdRootR_eq_of_mem_Ioo hs.1 hs.2) (by norm_num) r ⟨hr.1, hr.2.le⟩
/-- Unique real root of `ababcbP1` in $(-1, 0)$. -/
theorem existsUnique_root_ababcbP1_Ioo_neg :
    ∃! r : ℝ, r ∈ Set.Ioo (-1 : ℝ) 0 ∧ ababcbP1 r = 0 := by
  simpa using uniqueRoot_Ioo_of_sturm (-1) 0 ababcbP1_ratList (by decide)
/-- Existence of a real root of `ababcbP1` satisfying `r ≤ 0`. -/
theorem exists_root_ababcbP1_le_zero : ∃ r : ℝ, r ≤ 0 ∧ ababcbP1 r = 0 := by
  obtain ⟨r, ⟨hr, h0⟩, _⟩ := existsUnique_root_ababcbP1_Ioo_neg; exact ⟨r, hr.2.le, h0⟩
/-- Unique real root of `ababcbP1` in $(1, 20)$. -/
theorem existsUnique_root_ababcbP1_Ioo_gt_one :
    ∃! r : ℝ, r ∈ Set.Ioo (1 : ℝ) 20 ∧ ababcbP1 r = 0 := by
  simpa using uniqueRoot_Ioo_of_sturm 1 20 ababcbP1_ratList (by decide)
/-- Existence of a real root of `ababcbP1` satisfying `1 ≤ r`. -/
theorem exists_root_ababcbP1_ge_one : ∃ r : ℝ, 1 ≤ r ∧ ababcbP1 r = 0 := by
  obtain ⟨r, ⟨hr, h0⟩, _⟩ := existsUnique_root_ababcbP1_Ioo_gt_one; exact ⟨r, hr.1.le, h0⟩

/-- Eighth-degree stability resultant polynomial $P_2(r)$ from Step 4. -/
noncomputable def ababcbP2 (r : ℝ) : ℝ :=
  25 * r ^ 8 - 224 * r ^ 7 + 284 * r ^ 6 - 416 * r ^ 5 + 150 * r ^ 4 - 416 * r ^ 3 +
    284 * r ^ 2 - 224 * r + 25
theorem ababcbP2_def : ababcbP2 = fun r : ℝ ↦ 25 * r ^ 8 - 224 * r ^ 7 + 284 * r ^ 6 -
    416 * r ^ 5 + 150 * r ^ 4 - 416 * r ^ 3 + 284 * r ^ 2 - 224 * r + 25 := by rfl
@[simp, grind =] theorem ababcbP2_apply (r : ℝ) : ababcbP2 r = 25 * r ^ 8 - 224 * r ^ 7 +
    284 * r ^ 6 - 416 * r ^ 5 + 150 * r ^ 4 - 416 * r ^ 3 + 284 * r ^ 2 - 224 * r + 25 := by rfl
private lemma ababcbP2_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly [25, -224, 284, -416, 150, -416, 284, -224, 25]).map
      (Rat.castHom ℝ)).eval r = ababcbP2 r := by
  simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring
/-- Unique real root of `ababcbP2` in $(0, 1)$. -/
theorem existsUnique_root_ababcbP2_Ioo : ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ ababcbP2 r = 0 := by
  simpa using uniqueRoot_Ioo_of_sturm 0 1 ababcbP2_ratList (by decide)
/-- Unique real root of `ababcbP2` in $(0.1287, 0.1288)$. -/
theorem existsUnique_root_ababcbP2_Ioo_tight :
    ∃! r : ℝ, r ∈ Set.Ioo ((1287 : ℝ) / 10000) (1288 / 10000) ∧ ababcbP2 r = 0 :=
  unit_tight ababcbP2_ratList existsUnique_root_ababcbP2_Ioo
theorem ababcbP2_pos_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1287 / 10000)) :
    0 < ababcbP2 r := unit_pos_Icc ababcbP2_ratList existsUnique_root_ababcbP2_Ioo hr
theorem ababcbP2_pos_of_mem_Ioc_crit {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) ababcbCritR) :
    0 < ababcbP2 r :=
  ababcbP2_pos_of_mem_Icc ⟨hr.1.le, hr.2.trans (by linarith [ababcbCritR_bounds.2])⟩

/-- Fifth-degree resultant polynomial $P_3(r)$ from Steps 3.1 and 4. -/
noncomputable def ababcbP3 (r : ℝ) : ℝ := r ^ 5 - 15 * r ^ 4 + 66 * r ^ 3 - 86 * r ^ 2 - 35 * r + 5
theorem ababcbP3_def : ababcbP3 = fun r : ℝ ↦
    r ^ 5 - 15 * r ^ 4 + 66 * r ^ 3 - 86 * r ^ 2 - 35 * r + 5 := by rfl
@[simp, grind =] theorem ababcbP3_apply (r : ℝ) :
    ababcbP3 r = r ^ 5 - 15 * r ^ 4 + 66 * r ^ 3 - 86 * r ^ 2 - 35 * r + 5 := by rfl
private lemma ababcbP3_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly [5, -35, -86, 66, -15, 1]).map
      (Rat.castHom ℝ)).eval r = ababcbP3 r := by
  simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring
/-- Unique real root of `ababcbP3` in $(0, 1)$. -/
theorem existsUnique_root_ababcbP3_Ioo : ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ ababcbP3 r = 0 := by
  simpa using uniqueRoot_Ioo_of_sturm 0 1 ababcbP3_ratList (by decide)
/-- Unique real root of `ababcbP3` in $(0.1137, 0.1138)$. -/
theorem existsUnique_root_ababcbP3_Ioo_tight :
    ∃! r : ℝ, r ∈ Set.Ioo ((1137 : ℝ) / 10000) (1138 / 10000) ∧ ababcbP3 r = 0 :=
  unit_tight ababcbP3_ratList existsUnique_root_ababcbP3_Ioo
/-- Any root of `ababcbP3` in $(0, 1)$ lies strictly between `ababcbCritR` and
`ababcbSpecSplitR`. -/
theorem root_ababcbP3_between_crit_and_specSplit {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : ababcbP3 r = 0) : ababcbCritR < r ∧ r < ababcbSpecSplitR := by
  obtain ⟨r₀, hr₀, _⟩ := existsUnique_root_ababcbP3_Ioo_tight
  have hr_eq : r = r₀ := existsUnique_root_ababcbP3_Ioo.unique ⟨hr, h0⟩
    ⟨⟨by linarith [hr₀.1.1], by linarith [hr₀.1.2]⟩, hr₀.2⟩
  rw [hr_eq]; exact ⟨by linarith [ababcbCritR_bounds.2, hr₀.1.1],
    by linarith [hr₀.1.2, ababcbSpecSplitR_bounds.1]⟩
theorem ababcbP3_pos_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1137 / 10000)) :
    0 < ababcbP3 r := unit_pos_Icc ababcbP3_ratList existsUnique_root_ababcbP3_Ioo hr
theorem ababcbP3_pos_of_mem_Ioc_crit {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) ababcbCritR) :
    0 < ababcbP3 r :=
  ababcbP3_pos_of_mem_Icc ⟨hr.1.le, hr.2.trans (by linarith [ababcbCritR_bounds.2])⟩
theorem ababcbP3_neg_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc ((1138 : ℝ) / 10000) 1) :
    ababcbP3 r < 0 := unit_neg_Icc ababcbP3_ratList existsUnique_root_ababcbP3_Ioo hr

/-- Reciprocal fifth-degree resultant polynomial from Step 3.1. -/
noncomputable def ababcbP3Rev (r : ℝ) : ℝ :=
  5 * r ^ 5 - 35 * r ^ 4 - 86 * r ^ 3 + 66 * r ^ 2 - 15 * r + 1
theorem ababcbP3Rev_def : ababcbP3Rev = fun r : ℝ ↦
    5 * r ^ 5 - 35 * r ^ 4 - 86 * r ^ 3 + 66 * r ^ 2 - 15 * r + 1 := by rfl
@[simp, grind =] theorem ababcbP3Rev_apply (r : ℝ) :
    ababcbP3Rev r = 5 * r ^ 5 - 35 * r ^ 4 - 86 * r ^ 3 + 66 * r ^ 2 - 15 * r + 1 := by rfl
private lemma ababcbP3Rev_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly [1, -15, 66, -86, -35, 5]).map
      (Rat.castHom ℝ)).eval r = ababcbP3Rev r := by
  simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring
/-- Unique real root of `ababcbP3Rev` in $(0, 1)$. -/
theorem existsUnique_root_ababcbP3Rev_Ioo :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ ababcbP3Rev r = 0 := by
  simpa using uniqueRoot_Ioo_of_sturm 0 1 ababcbP3Rev_ratList (by decide)
/-- Unique real root of `ababcbP3Rev` in $(0.118, 0.119)$. -/
theorem existsUnique_root_ababcbP3Rev_Ioo_tight :
    ∃! r : ℝ, r ∈ Set.Ioo ((118 : ℝ) / 1000) (119 / 1000) ∧ ababcbP3Rev r = 0 :=
  unit_tight ababcbP3Rev_ratList existsUnique_root_ababcbP3Rev_Ioo
theorem ababcbP3Rev_pos_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (105 / 1000)) :
    0 < ababcbP3Rev r := unit_pos_Icc ababcbP3Rev_ratList existsUnique_root_ababcbP3Rev_Ioo hr
theorem ababcbP3Rev_pos_of_mem_Ioc_crit {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) ababcbCritR) :
    0 < ababcbP3Rev r :=
  ababcbP3Rev_pos_of_mem_Icc ⟨hr.1.le, hr.2.trans (by linarith [ababcbCritR_bounds.2])⟩
/-- Unique real root of `ababcbP3Rev` in $(0, 1)$ lies strictly above `ababcbCritR`. -/
theorem exists_root_ababcbP3Rev_Ioo_gt_crit :
    ∃ r : ℝ, r ∈ Set.Ioo ababcbCritR 1 ∧ ababcbP3Rev r = 0 := by
  obtain ⟨r₀, hr₀, _⟩ := existsUnique_root_ababcbP3Rev_Ioo
  have hnot : ¬ r₀ ≤ 105 / 1000 := fun hle ↦
    (ababcbP3Rev_pos_of_mem_Icc ⟨hr₀.1.1.le, hle⟩).ne' hr₀.2
  push Not at hnot; exact ⟨r₀, ⟨ababcbCritR_bounds.2.trans (by linarith), hr₀.1.2⟩, hr₀.2⟩

/-- Eigenvector denominator resultant polynomial $r^5 - 8 r^4 + 22 r^3 - 76 r^2 + 33 r - 4$. -/
noncomputable def ababcbQDen (r : ℝ) : ℝ := r ^ 5 - 8 * r ^ 4 + 22 * r ^ 3 - 76 * r ^ 2 + 33 * r - 4
theorem ababcbQDen_def : ababcbQDen = fun r : ℝ ↦
    r ^ 5 - 8 * r ^ 4 + 22 * r ^ 3 - 76 * r ^ 2 + 33 * r - 4 := by rfl
@[simp, grind =] theorem ababcbQDen_apply (r : ℝ) :
    ababcbQDen r = r ^ 5 - 8 * r ^ 4 + 22 * r ^ 3 - 76 * r ^ 2 + 33 * r - 4 := by rfl
private lemma ababcbQDen_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly [-4, 33, -76, 22, -8, 1]).map
      (Rat.castHom ℝ)).eval r = ababcbQDen r := by
  simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring
/-- Strict negativity of `ababcbQDen` on $[0, 1]$. -/
theorem ababcbQDen_neg_of_mem_Icc_zero_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ababcbQDen r < 0 := by
  simpa using neg_on_Icc_of_sturm 0 1 ababcbQDen_ratList (by decide) r (by simpa using hr)
theorem ababcbQDen_neg_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (113 / 1000)) :
    ababcbQDen r < 0 := ababcbQDen_neg_of_mem_Icc_zero_one ⟨hr.1, hr.2.trans (by norm_num)⟩
theorem ababcbQDen_neg_of_mem_Ioc_crit {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) ababcbCritR) :
    ababcbQDen r < 0 :=
  ababcbQDen_neg_of_mem_Icc ⟨hr.1.le, hr.2.trans (by linarith [ababcbCritR_bounds.2])⟩
theorem ababcbQDen_ne_zero_of_mem_Ioc_crit {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) ababcbCritR) :
    ababcbQDen r ≠ 0 := (ababcbQDen_neg_of_mem_Ioc_crit hr).ne

/-- Reciprocal eigenvector denominator resultant polynomial from Step 3.1. -/
noncomputable def ababcbQDenRev (r : ℝ) : ℝ :=
  4 * r ^ 5 - 33 * r ^ 4 + 76 * r ^ 3 - 22 * r ^ 2 + 8 * r - 1
theorem ababcbQDenRev_def : ababcbQDenRev = fun r : ℝ ↦
    4 * r ^ 5 - 33 * r ^ 4 + 76 * r ^ 3 - 22 * r ^ 2 + 8 * r - 1 := by rfl
@[simp, grind =] theorem ababcbQDenRev_apply (r : ℝ) :
    ababcbQDenRev r = 4 * r ^ 5 - 33 * r ^ 4 + 76 * r ^ 3 - 22 * r ^ 2 + 8 * r - 1 := by rfl
private def ababcbQDenRevList : List ℚ := [-1, 8, -22, 76, -33, 4]
private lemma ababcbQDenRev_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly ababcbQDenRevList).map (Rat.castHom ℝ)).eval r =
      ababcbQDenRev r := by
  simp [ababcbQDenRevList, Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring
private lemma ababcbQDenRev_neg_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly (ababcbQDenRevList.map (- ·))).map
      (Rat.castHom ℝ)).eval r = -ababcbQDenRev r := by
  simp [ababcbQDenRevList, Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring

/-- Unique real root of `ababcbQDenRev` in $(0, 1)$. -/
theorem existsUnique_root_ababcbQDenRev_Ioo :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ ababcbQDenRev r = 0 := by
  simpa using uniqueRoot_Ioo_of_sturm 0 1 ababcbQDenRev_ratList (by decide)
private lemma ababcbQDenRev_neg_unique :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ -ababcbQDenRev r = 0 := by
  obtain ⟨r₀, hr₀, huniq⟩ := existsUnique_root_ababcbQDenRev_Ioo
  exact ⟨r₀, ⟨hr₀.1, by rw [hr₀.2, neg_zero]⟩, fun s hs ↦ huniq s ⟨hs.1, neg_eq_zero.mp hs.2⟩⟩
/-- Unique real root of `ababcbQDenRev` in $(0.158, 0.159)$. -/
theorem existsUnique_root_ababcbQDenRev_Ioo_tight :
    ∃! r : ℝ, r ∈ Set.Ioo ((158 : ℝ) / 1000) (159 / 1000) ∧ ababcbQDenRev r = 0 := by
  simpa only [neg_eq_zero] using
    unit_tight (a' := 158 / 1000) (b' := 159 / 1000) ababcbQDenRev_neg_ratList
      ababcbQDenRev_neg_unique
/-- Strict negativity of `ababcbQDenRev` on $[0, 0.113]$. -/
theorem ababcbQDenRev_neg_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (113 / 1000)) :
    ababcbQDenRev r < 0 := by
  linarith [unit_pos_Icc ababcbQDenRev_neg_ratList ababcbQDenRev_neg_unique hr]
theorem ababcbQDenRev_neg_of_mem_Ioc_crit {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) ababcbCritR) :
    ababcbQDenRev r < 0 :=
  ababcbQDenRev_neg_of_mem_Icc ⟨hr.1.le, hr.2.trans (by linarith [ababcbCritR_bounds.2])⟩
theorem ababcbQDenRev_ne_zero_of_mem_Ioc_crit {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) ababcbCritR) :
    ababcbQDenRev r ≠ 0 := (ababcbQDenRev_neg_of_mem_Ioc_crit hr).ne
/-- Unique real root of `ababcbQDenRev` in $(0, 1)$ lies strictly above `ababcbCritR`. -/
theorem exists_root_ababcbQDenRev_Ioo_gt_crit :
    ∃ r : ℝ, r ∈ Set.Ioo ababcbCritR 1 ∧ ababcbQDenRev r = 0 := by
  obtain ⟨r₀, hr₀, _⟩ := existsUnique_root_ababcbQDenRev_Ioo
  have hnot : ¬ r₀ ≤ 113 / 1000 := fun hle ↦
    (ababcbQDenRev_neg_of_mem_Icc ⟨hr₀.1.1.le, hle⟩).ne hr₀.2
  push Not at hnot; exact ⟨r₀, ⟨ababcbCritR_bounds.2.trans (by linarith), hr₀.1.2⟩, hr₀.2⟩

end AbabcbPolynomials

section AuxiliaryAndCipra

/-- Global positivity of $5 r^4 - 40 r^3 + 102 r^2 - 40 r + 5$. -/
theorem five_mul_r_pow_four_sub_pos (r : ℝ) :
    0 < 5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5 := by
  have hid : 5 * r ^ 4 - 40 * r ^ 3 + 102 * r ^ 2 - 40 * r + 5 =
      5 * (r ^ 2 - 4 * r + 1) ^ 2 + 12 * r ^ 2 := by ring
  rw [hid]; rcases eq_or_ne r 0 with rfl | hr
  · norm_num
  · nlinarith [sq_nonneg (r ^ 2 - 4 * r + 1), sq_pos_iff.mpr hr]
/-- Global positivity of $5 r^2 - 2 r + 5$. -/
theorem five_mul_r_sq_sub_two_r_add_five_pos (r : ℝ) : 0 < 5 * r ^ 2 - 2 * r + 5 := by
  nlinarith [sq_nonneg (5 * r - 1)]
/-- Positivity of $r^2 + 14 r + 1$ for $r \ge 0$. -/
theorem r_sq_add_fourteen_mul_r_add_one_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < r ^ 2 + 14 * r + 1 := by nlinarith
/-- Global positivity of $r^4 - 8 r^3 + 18 r^2 + 5$. -/
theorem r_pow_four_sub_eight_mul_r_cube_add_pos (r : ℝ) :
    0 < r ^ 4 - 8 * r ^ 3 + 18 * r ^ 2 + 5 := by
  nlinarith [sq_nonneg (r ^ 2 - 4 * r), sq_nonneg r]
/-- Strict positivity of $r^4 - 8 r^3 - 2 r^2 - 8 r + 1$ on $[0, 0.119]$. -/
theorem palindromic_quartic_pos_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (119 / 1000)) :
    0 < r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1 :=
  pos_on_Icc_divInt [1, -8, -2, -8, 1] (fun x ↦ x ^ 4 - 8 * x ^ 3 - 2 * x ^ 2 - 8 * x + 1)
    119 1000 (fun x ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
    (by decide) r (by norm_num at hr ⊢; exact hr)
/-- Strict positivity of $r^4 - 8 r^3 - 2 r^2 - 8 r + 1$ on $(0, r_*]$. -/
theorem palindromic_quartic_pos_of_mem_Ioc_specSplit {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) ababcbSpecSplitR) :
    0 < r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1 :=
  palindromic_quartic_pos_of_mem_Icc ⟨hr.1.le, hr.2.trans (by linarith [ababcbSpecSplitR_bounds.2])⟩
/-- Strict positivity of $r^2 - 6 r + 1$ on $[0, 0.17]$. -/
theorem r_sq_sub_six_mul_r_add_one_pos_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (17 / 100)) :
    0 < r ^ 2 - 6 * r + 1 := by
  have h1 : r ≤ 17 / 100 := hr.2; have h2 : 0 ≤ r := hr.1; nlinarith

/-- Scaled trace numerator of $M$: $64 \mathrm{tr}(M)$. -/
noncomputable def ababcbTraceNum (r : ℝ) : ℝ :=
  r ^ 6 - 10 * r ^ 5 + 23 * r ^ 4 - 44 * r ^ 3 + 15 * r ^ 2 - 74 * r + 25
theorem ababcbTraceNum_def : ababcbTraceNum = fun r : ℝ ↦
    r ^ 6 - 10 * r ^ 5 + 23 * r ^ 4 - 44 * r ^ 3 + 15 * r ^ 2 - 74 * r + 25 := by rfl
@[simp, grind =] theorem ababcbTraceNum_apply (r : ℝ) :
    ababcbTraceNum r =
      r ^ 6 - 10 * r ^ 5 + 23 * r ^ 4 - 44 * r ^ 3 + 15 * r ^ 2 - 74 * r + 25 := by rfl
/-- Scaled quadratic invariant numerator of $M$. -/
noncomputable def ababcbQuadNum (r : ℝ) : ℝ :=
  25 * r ^ 6 - 74 * r ^ 5 + 15 * r ^ 4 - 44 * r ^ 3 + 23 * r ^ 2 - 10 * r + 1
theorem ababcbQuadNum_def : ababcbQuadNum = fun r : ℝ ↦
    25 * r ^ 6 - 74 * r ^ 5 + 15 * r ^ 4 - 44 * r ^ 3 + 23 * r ^ 2 - 10 * r + 1 := by rfl
@[simp, grind =] theorem ababcbQuadNum_apply (r : ℝ) :
    ababcbQuadNum r =
      25 * r ^ 6 - 74 * r ^ 5 + 15 * r ^ 4 - 44 * r ^ 3 + 23 * r ^ 2 - 10 * r + 1 := by rfl
/-- Strict positivity of `ababcbTraceNum` on $[0, 0.33]$. -/
theorem ababcbTraceNum_pos_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (33 / 100)) :
    0 < ababcbTraceNum r :=
  pos_on_Icc_divInt [25, -74, 15, -44, 23, -10, 1] ababcbTraceNum 33 100
    (fun x ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
    (by decide) r (by norm_num at hr ⊢; exact hr)
/-- Strict positivity of `ababcbQuadNum` on $[0, 0.119]$. -/
theorem ababcbQuadNum_pos_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (119 / 1000)) :
    0 < ababcbQuadNum r :=
  pos_on_Icc_divInt [1, -10, 23, -44, 15, -74, 25] ababcbQuadNum 119 1000
    (fun x ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
    (by decide) r (by norm_num at hr ⊢; exact hr)
/-- Positivity of $64 \cdot \mathrm{cp}(M)(1)$ for $r \in (0, 1)$. -/
theorem cp_eval_one_num_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 64 - ababcbTraceNum r + ababcbQuadNum r - 64 * r ^ 6 := by
  have hid : 64 - ababcbTraceNum r + ababcbQuadNum r - 64 * r ^ 6 =
      40 * (1 - r ^ 6) + 64 * r * (1 - r ^ 4) + 8 * r ^ 2 * (1 - r ^ 2) := by simp; ring
  have h1 : 0 < 1 - r ^ 6 := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by norm_num))
  have h2 : 0 ≤ 1 - r ^ 4 := sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le)
  have h3 : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le)
  rw [hid]; nlinarith [hr.1]
/-- Positivity of $192 - \mathrm{ababcbTraceNum}(r)$ on $(0, 1)$. -/
theorem three_mul_sixty_four_sub_ababcbTraceNum_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 3 * 64 - ababcbTraceNum r := by
  have hid : 3 * 64 - ababcbTraceNum r = 128 + 15 * (1 - r ^ 2) + 23 * (1 - r ^ 4) +
      (1 - r ^ 6) + 74 * r + 44 * r ^ 3 + 10 * r ^ 5 := by simp; ring
  have hle : ∀ k : ℕ, 0 ≤ 1 - r ^ k := fun k ↦ sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le)
  have hpos : 0 ≤ r := hr.1.le
  rw [hid]; have h2 := hle 2; have h4 := hle 4; have h6 := hle 6; positivity
/-- Positivity of $192 - 2\cdot\mathrm{ababcbTraceNum}(r) + \mathrm{ababcbQuadNum}(r)$
on $(0, 1)$. -/
theorem cp_shift_linear_coeff_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 3 * 64 - 2 * ababcbTraceNum r + ababcbQuadNum r := by
  have hid : 3 * 64 - 2 * ababcbTraceNum r + ababcbQuadNum r = 51 + 7 * (1 - r ^ 2) +
      31 * (1 - r ^ 4) + 54 * (1 - r ^ 5) + 138 * r + 44 * r ^ 3 + 23 * r ^ 6 := by simp; ring
  have hle : ∀ k : ℕ, 0 ≤ 1 - r ^ k := fun k ↦ sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le)
  have hpos : 0 ≤ r := hr.1.le
  rw [hid]; have h2 := hle 2; have h4 := hle 4; have h5 := hle 5; positivity

/-- Sixth-degree Cipra et al. existence polynomial from Section 5. -/
noncomputable def cipraExistPoly (r : ℝ) : ℝ :=
  17 * r ^ 6 - 138 * r ^ 5 + 831 * r ^ 4 - 3148 * r ^ 3 + 831 * r ^ 2 - 138 * r + 17
theorem cipraExistPoly_def : cipraExistPoly = fun r : ℝ ↦
    17 * r ^ 6 - 138 * r ^ 5 + 831 * r ^ 4 - 3148 * r ^ 3 + 831 * r ^ 2 - 138 * r + 17 := by rfl
@[simp, grind =] theorem cipraExistPoly_apply (r : ℝ) :
    cipraExistPoly r =
      17 * r ^ 6 - 138 * r ^ 5 + 831 * r ^ 4 - 3148 * r ^ 3 + 831 * r ^ 2 - 138 * r + 17 := by rfl
private lemma cipraExistPoly_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly [17, -138, 831, -3148, 831, -138, 17]).map
      (Rat.castHom ℝ)).eval r = cipraExistPoly r := by
  simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring
/-- Unique real root of `cipraExistPoly` in $(0, 1)$. -/
theorem existsUnique_root_cipraExistPoly_Ioo :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ cipraExistPoly r = 0 := by
  simpa using uniqueRoot_Ioo_of_sturm 0 1 cipraExistPoly_ratList (by decide)
/-- Unique real root of `cipraExistPoly` in $[0, 1]$. -/
theorem existsUnique_root_cipraExistPoly_Icc :
    ∃! r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ cipraExistPoly r = 0 := by
  obtain ⟨r₀, ⟨hr₀, h0⟩, huniq⟩ := existsUnique_root_cipraExistPoly_Ioo
  refine ⟨r₀, ⟨⟨hr₀.1.le, hr₀.2.le⟩, h0⟩, fun r ⟨hr, hr0⟩ ↦ huniq r ⟨⟨?_, ?_⟩, hr0⟩⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | hlt <;> [norm_num at hr0; exact hlt]
  · rcases eq_or_lt_of_le hr.2 with rfl | hlt <;> [norm_num at hr0; exact hlt]
/-- Unique real root of `cipraExistPoly` in $(0.1916, 0.1917)$. -/
theorem existsUnique_root_cipraExistPoly_Ioo_tight :
    ∃! r : ℝ, r ∈ Set.Ioo ((1916 : ℝ) / 10000) (1917 / 10000) ∧ cipraExistPoly r = 0 :=
  unit_tight cipraExistPoly_ratList existsUnique_root_cipraExistPoly_Ioo

end AuxiliaryAndCipra

end Papers.arxiv_2411_10324

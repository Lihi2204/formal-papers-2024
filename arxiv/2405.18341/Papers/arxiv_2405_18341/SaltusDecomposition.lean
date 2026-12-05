module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.SaltusLimits

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Canonical Reduced Saltus Decomposition

This module proves countability of discontinuities and summability of one-sided jumps for functions
of bounded variation on `[a, b]`, constructs the canonical reduced saltus decomposition
`f = Gf + S_L f + S_R f`, and proves monotonicity preservation for monotone functions, following
Section 7 of David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.countable_not_continuousWithinAt_Icc`,
  `Papers.arxiv_2405_18341.summable_abs_rightLimIcc_sub`,
  `Papers.arxiv_2405_18341.summable_abs_sub_leftLimIcc`: countability and jump summability.
* `Papers.arxiv_2405_18341.leftSaltusSet`, `Papers.arxiv_2405_18341.rightSaltusSet`,
  `Papers.arxiv_2405_18341.leftSaltus`, `Papers.arxiv_2405_18341.rightSaltus`,
  `Papers.arxiv_2405_18341.continuousPart`,
  `Papers.arxiv_2405_18341.exists_reduced_saltus_decomposition`,
  `Papers.arxiv_2405_18341.monotoneOn_continuousPart`: canonical reduced saltus decomposition.

## Source correspondence

* Section 7, Proposition 7.3 and Remark 7.4:
  `leftSaltusSet`, `rightSaltusSet`, `leftSaltus`, `rightSaltus`, `continuousPart`,
  `saltus_decomposition_eq`, `continuousOn_continuousPart`, `leftSaltus_left`, `rightSaltus_left`,
  `exists_reduced_saltus_decomposition`, and `monotoneOn_continuousPart`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

/-! ### Canonical reduced saltus decomposition -/

/-- Every function of bounded variation on `[a, b]` has at most countably many points of
discontinuity within `[a, b]`. -/
theorem countable_not_continuousWithinAt_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) :
    {x ∈ Set.Icc a b | ¬ContinuousWithinAt f (Set.Icc a b) x}.Countable := by
  rcases le_or_gt a b with hab | hba
  · refine ((boundedVariationOn_iccExtendFun hab hf).countable_not_continuousAt).mono ?_
    rintro x ⟨hx, hnc⟩ hcont
    exact hnc (hcont.continuousWithinAt.congr
      (fun y hy ↦ (iccExtendFun_of_mem_Icc f hy).symm) (iccExtendFun_of_mem_Icc f hx).symm)
  · simp [Set.Icc_eq_empty hba.not_ge]

private lemma sum_insert_le_of_nonneg {α : Type*} [DecidableEq α] (x : α) (s : Finset α)
    (f : α → ℝ) (hx : 0 ≤ f x) : ∑ y ∈ insert x s, f y ≤ f x + ∑ y ∈ s, f y := by
  by_cases h : x ∈ s
  · rw [Finset.insert_eq_of_mem h]; linarith
  · rw [Finset.sum_insert h]

private lemma sum_Ioo_alphaLengthSingleton_le_of_monotoneOn {a b : ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Icc a b)) :
    ∀ (n : ℕ) (F : Finset ℝ), F.card = n →
      ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x < y →
        (∀ z ∈ F, z ∈ Set.Ioo x y) →
        (rightLimIcc a b g x - g x) + (∑ z ∈ F, alphaLengthSingleton a b g z) +
          (g y - leftLimIcc a b g y) ≤ g y - g x
  | 0, F, hcard, x, y, hx, hy, hxy, _ => by
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    linarith [rightLimIcc_le_leftLimIcc_of_lt hg hx hy hxy]
  | n + 1, F, hcard, x, y, hx, hy, _, hF => by
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    let z := F.min' hne
    have hzF : z ∈ F := F.min'_mem hne
    have hz_ioo : z ∈ Set.Ioo x y := hF z hzF
    have hz_icc : z ∈ Set.Icc a b := ⟨hx.1.trans hz_ioo.1.le, hz_ioo.2.le.trans hy.2⟩
    have hcard' : (F.erase z).card = n := by rw [Finset.card_erase_of_mem hzF, hcard]; rfl
    have hF' : ∀ u ∈ F.erase z, u ∈ Set.Ioo z y := fun u hu ↦
      ⟨lt_of_le_of_ne (F.min'_le u (Finset.mem_of_mem_erase hu))
        (Finset.ne_of_mem_erase hu).symm, (hF u (Finset.mem_of_mem_erase hu)).2⟩
    have ih := sum_Ioo_alphaLengthSingleton_le_of_monotoneOn hg n (F.erase z) hcard'
      hz_icc hy hz_ioo.2 hF'
    have hrl := rightLimIcc_le_leftLimIcc_of_lt hg hx hz_icc hz_ioo.1
    rw [← Finset.add_sum_erase F _ hzF, alphaLengthSingleton_def]; linarith

private lemma sum_Icc_alphaLengthSingleton_le_of_monotoneOn {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Icc a b)) (F : Finset ℝ) (hF : ∀ z ∈ F, z ∈ Set.Icc a b) :
    ∑ z ∈ F, alphaLengthSingleton a b g z ≤ g b - g a := by
  classical
  let F₀ := F.filter fun z ↦ z ∈ Set.Ioo a b
  have hsub : F ⊆ insert a (insert b F₀) := fun z hz ↦ by
    obtain ⟨hza, hzb⟩ := hF z hz
    rcases hza.eq_or_lt with heq | hgt
    · rw [← heq]; exact Finset.mem_insert_self a _
    · rcases hzb.eq_or_lt with heq | hlt
      · rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz, hgt, hlt⟩))
  have hnn : ∀ z, 0 ≤ alphaLengthSingleton a b g z := alphaLengthSingleton_nonneg hab.le hg
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hnn z
  have h2 := (sum_insert_le_of_nonneg a _ _ (hnn a)).trans
    (add_le_add le_rfl (sum_insert_le_of_nonneg b F₀ _ (hnn b)))
  have ha_eq : alphaLengthSingleton a b g a = rightLimIcc a b g a - g a := by
    rw [alphaLengthSingleton_def, leftLimIcc_left hab.le]
  have hb_eq : alphaLengthSingleton a b g b = g b - leftLimIcc a b g b := by
    rw [alphaLengthSingleton_def, rightLimIcc_right hab.le]
  have hmain := sum_Ioo_alphaLengthSingleton_le_of_monotoneOn hg F₀.card F₀ rfl
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab (fun z hz ↦ (Finset.mem_filter.mp hz).2)
  linarith

private lemma abs_rightLimIcc_sub_le_variationFun {a b : ℝ} {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    |rightLimIcc a b f z - f z| ≤
      rightLimIcc a b (variationFun a b f) z - variationFun a b f z := by
  have hab : a ≤ b := hz.1.trans hz.2
  rcases hz.2.eq_or_lt with rfl | hlt
  · simp [hab]
  · refine le_of_tendsto_of_tendsto
      (((tendsto_nhdsGT_rightLimIcc_of_mem_Ico hf ⟨hz.1, hlt⟩).sub_const (f z)).abs)
      ((tendsto_nhdsGT_rightLimIcc_of_mem_Ico (boundedVariationOn_variationFun hf)
        ⟨hz.1, hlt⟩).sub_const _) ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with w hw
    have hw_zw : w ∈ Set.Icc z b := ⟨hw.1.le, hw.2.le⟩
    rw [← variationFun_subinterval_right hf hz hw_zw, variationFun_eq_toReal_of_mem_Icc hw_zw f]
    simpa [Real.dist_eq] using (hf.mono (Set.Icc_subset_Icc hz.1 hw.2.le)).dist_le
      (Set.right_mem_Icc.mpr hw.1.le) (Set.left_mem_Icc.mpr hw.1.le)

private lemma abs_sub_leftLimIcc_le_variationFun {a b : ℝ} {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    |f z - leftLimIcc a b f z| ≤
      variationFun a b f z - leftLimIcc a b (variationFun a b f) z := by
  have hab : a ≤ b := hz.1.trans hz.2
  rcases hz.1.eq_or_lt with rfl | hgt
  · simp [hab]
  · refine le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.sub (tendsto_nhdsLT_leftLimIcc_of_mem_Ioc hf ⟨hgt, hz.2⟩)).abs)
      (tendsto_const_nhds.sub
        (tendsto_nhdsLT_leftLimIcc_of_mem_Ioc (boundedVariationOn_variationFun hf) ⟨hgt, hz.2⟩)) ?_
    filter_upwards [Ioo_mem_nhdsLT hgt] with w hw
    have hw_icc : w ∈ Set.Icc a b := ⟨hw.1.le, hw.2.le.trans hz.2⟩
    have hz_wb : z ∈ Set.Icc w b := ⟨hw.2.le, hz.2⟩
    rw [← variationFun_subinterval_right hf hw_icc hz_wb,
      variationFun_eq_toReal_of_mem_Icc hz_wb f]
    simpa [Real.dist_eq] using (hf.mono (Set.Icc_subset_Icc hw.1.le hz.2)).dist_le
      (Set.right_mem_Icc.mpr hw.2.le) (Set.left_mem_Icc.mpr hw.2.le)

private lemma summable_abs_jump_aux {a b : ℝ} {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) (w : ℝ → ℝ)
    (hw_le : a < b → ∀ z ∈ Set.Icc a b, |w z| ≤ alphaLengthSingleton a b (variationFun a b f) z)
    (hw_eq : b ≤ a → ∀ z ∈ Set.Icc a b, w z = 0) :
    Summable fun p : {x ∈ Set.Icc a b | w x ≠ 0} ↦ |w p.1| := by
  classical
  rcases lt_or_ge a b with hab | hba
  · refine summable_of_sum_le (fun _ ↦ abs_nonneg _)
      (c := (eVariationOn f (Set.Icc a b)).toReal) fun F ↦ ?_
    let F' := F.image Subtype.val
    have himg : ∑ p ∈ F, |w p.1| = ∑ z ∈ F', |w z| :=
      (Finset.sum_image (f := fun z ↦ |w z|) fun _ _ _ _ heq ↦ Subtype.ext heq).symm
    have hF' : ∀ z ∈ F', z ∈ Set.Icc a b := by
      intro z hz; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz; exact p.2.1
    rw [himg]
    exact (Finset.sum_le_sum fun z hz ↦ hw_le hab z (hF' z hz)).trans
      ((sum_Icc_alphaLengthSingleton_le_of_monotoneOn hab (monotoneOn_variationFun hab.le hf)
        F' hF').trans_eq (by rw [variationFun_right hab.le, variationFun_left, sub_zero]))
  · exact summable_of_sum_le (fun _ ↦ abs_nonneg _) (c := 0) fun F ↦
      Finset.sum_nonpos fun ⟨x, hx, hne⟩ _ ↦ False.elim (hne (hw_eq hba x hx))

/-- Absolute summability of the right-hand jumps `|f(x+) - f(x)|` of `f ∈ BV[a, b]`. -/
theorem summable_abs_rightLimIcc_sub {a b : ℝ} {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) :
    Summable fun p : {x ∈ Set.Icc a b | rightLimIcc a b f x - f x ≠ 0} ↦
      |rightLimIcc a b f p.1 - f p.1| :=
  summable_abs_jump_aux hf _
    (fun hab z hz ↦ by
      have h1 := abs_rightLimIcc_sub_le_variationFun hf hz
      have h2 := leftLimIcc_le_self (monotoneOn_variationFun hab.le hf) hz
      rw [alphaLengthSingleton_def]; linarith)
    (fun hba z hz ↦ by
      have heq : a = b := le_antisymm (hz.1.trans hz.2) hba
      rw [le_antisymm hz.2 (heq ▸ hz.1), rightLimIcc_right heq.le, sub_self])

/-- Absolute summability of the left-hand jumps `|f(x) - f(x-)|` of `f ∈ BV[a, b]`. -/
theorem summable_abs_sub_leftLimIcc {a b : ℝ} {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) :
    Summable fun p : {x ∈ Set.Icc a b | f x - leftLimIcc a b f x ≠ 0} ↦
      |f p.1 - leftLimIcc a b f p.1| :=
  summable_abs_jump_aux hf _
    (fun hab z hz ↦ by
      have h1 := abs_sub_leftLimIcc_le_variationFun hf hz
      have h2 := self_le_rightLimIcc (monotoneOn_variationFun hab.le hf) hz
      rw [alphaLengthSingleton_def]; linarith)
    (fun hba z hz ↦ by
      have heq : a = b := le_antisymm (hz.1.trans hz.2) hba
      rw [le_antisymm (heq.symm ▸ hz.2) hz.1, leftLimIcc_left heq.le, sub_self])

/-- Canonical reduced left saltus set of `f` on `[a, b]`, recording all nonzero right-hand jumps
`f(x+) - f(x)` on `[a, b]` when `a < b` and `f ∈ BV[a, b]` (and empty otherwise). -/
def leftSaltusSet (a b : ℝ) (f : ℝ → ℝ) : SaltusSet a b :=
  by
    classical
    exact if h : a < b ∧ BoundedVariationOn f (Set.Icc a b) then
      { pts := {x ∈ Set.Icc a b | rightLimIcc a b f x - f x ≠ 0}
        pts_subset := fun _ hx ↦ hx.1
        countable_pts := by
          refine (countable_not_continuousWithinAt_Icc h.2).mono ?_
          rintro x ⟨hx, hne⟩; refine ⟨hx, fun hc ↦ hne ?_⟩
          rw [((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc h.2 hx).mp hc).2, sub_self]
        weight := fun p ↦ rightLimIcc a b f p.1 - f p.1
        weight_ne_zero := fun p ↦ p.2.2
        summable_abs_weight := summable_abs_rightLimIcc_sub h.2 }
    else SaltusSet.empty a b

/-- Canonical reduced right saltus set of `f` on `[a, b]`, recording all nonzero left-hand jumps
`f(x) - f(x-)` on `[a, b]` when `a < b` and `f ∈ BV[a, b]` (and empty otherwise). -/
def rightSaltusSet (a b : ℝ) (f : ℝ → ℝ) : SaltusSet a b :=
  by
    classical
    exact if h : a < b ∧ BoundedVariationOn f (Set.Icc a b) then
      { pts := {x ∈ Set.Icc a b | f x - leftLimIcc a b f x ≠ 0}
        pts_subset := fun _ hx ↦ hx.1
        countable_pts := by
          refine (countable_not_continuousWithinAt_Icc h.2).mono ?_
          rintro x ⟨hx, hne⟩; refine ⟨hx, fun hc ↦ hne ?_⟩
          rw [((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc h.2 hx).mp hc).1, sub_self]
        weight := fun p ↦ f p.1 - leftLimIcc a b f p.1
        weight_ne_zero := fun p ↦ p.2.2
        summable_abs_weight := summable_abs_sub_leftLimIcc h.2 }
    else SaltusSet.empty a b

/-- Canonical reduced left-continuous saltus component `S_L f` of `f` on `[a, b]`. -/
def leftSaltus (a b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := (leftSaltusSet a b f).saltusFun 0

/-- Canonical reduced right-continuous saltus component `S_R f` of `f` on `[a, b]`. -/
def rightSaltus (a b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := (rightSaltusSet a b f).saltusFun 1

/-- Continuous component `Gf = f - S_L f - S_R f` of the reduced saltus decomposition on `[a, b]`.
-/
def continuousPart (a b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ f x - leftSaltus a b f x - rightSaltus a b f x

theorem leftSaltus_def (a b : ℝ) (f : ℝ → ℝ) :
    leftSaltus a b f = (leftSaltusSet a b f).saltusFun 0 := rfl

theorem rightSaltus_def (a b : ℝ) (f : ℝ → ℝ) :
    rightSaltus a b f = (rightSaltusSet a b f).saltusFun 1 := rfl

theorem continuousPart_def (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    continuousPart a b f x = f x - leftSaltus a b f x - rightSaltus a b f x := rfl

section Decomposition

variable {a b : ℝ} {f : ℝ → ℝ}

/-- Pointwise algebraic identity `f x = Gf(x) + S_L f(x) + S_R f(x)`. -/
theorem saltus_decomposition_eq (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    f x = continuousPart a b f x + leftSaltus a b f x + rightSaltus a b f x := by
  simp only [continuousPart]; ring

/-- Jump points of `leftSaltusSet a b f` for `f ∈ BV[a, b]`. -/
theorem pts_leftSaltusSet (hf : BoundedVariationOn f (Set.Icc a b)) :
    (leftSaltusSet a b f).pts = {x ∈ Set.Icc a b | rightLimIcc a b f x - f x ≠ 0} := by
  classical
  by_cases hab : a < b
  · simp [leftSaltusSet, hab, hf]
  · simp only [leftSaltusSet, hab, false_and, ↓reduceDIte, SaltusSet.pts_empty]
    ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]; intro hx
    have heq : a = b := le_antisymm (hx.1.trans hx.2) (not_lt.mp hab)
    rw [le_antisymm hx.2 (heq ▸ hx.1), rightLimIcc_right heq.le, sub_self, not_not]

/-- Weights of `leftSaltusSet a b f`. -/
theorem weight_leftSaltusSet (a b : ℝ) (f : ℝ → ℝ) (p : (leftSaltusSet a b f).pts) :
    (leftSaltusSet a b f).weight p = rightLimIcc a b f p.1 - f p.1 := by
  classical
  by_cases h : a < b ∧ BoundedVariationOn f (Set.Icc a b)
  · have heq : leftSaltusSet a b f =
      { pts := {x ∈ Set.Icc a b | rightLimIcc a b f x - f x ≠ 0}
        pts_subset := fun _ hx ↦ hx.1
        countable_pts := by rw [← pts_leftSaltusSet h.2]; exact (leftSaltusSet a b f).countable_pts
        weight := fun p ↦ rightLimIcc a b f p.1 - f p.1
        weight_ne_zero := fun p ↦ p.2.2
        summable_abs_weight := summable_abs_rightLimIcc_sub h.2 } := by simp [leftSaltusSet, h]
    revert p; rw [heq]; intro _; rfl
  · have heq : leftSaltusSet a b f = SaltusSet.empty a b := by simp [leftSaltusSet, h]
    revert p; rw [heq]; intro p; exact p.2.elim

/-- Jump points of `rightSaltusSet a b f` for `f ∈ BV[a, b]`. -/
theorem pts_rightSaltusSet (hf : BoundedVariationOn f (Set.Icc a b)) :
    (rightSaltusSet a b f).pts = {x ∈ Set.Icc a b | f x - leftLimIcc a b f x ≠ 0} := by
  classical
  by_cases hab : a < b
  · simp [rightSaltusSet, hab, hf]
  · simp only [rightSaltusSet, hab, false_and, ↓reduceDIte, SaltusSet.pts_empty]
    ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]; intro hx
    have heq : a = b := le_antisymm (hx.1.trans hx.2) (not_lt.mp hab)
    rw [le_antisymm (heq.symm ▸ hx.2) hx.1, leftLimIcc_left heq.le, sub_self, not_not]

/-- Weights of `rightSaltusSet a b f`. -/
theorem weight_rightSaltusSet (a b : ℝ) (f : ℝ → ℝ) (p : (rightSaltusSet a b f).pts) :
    (rightSaltusSet a b f).weight p = f p.1 - leftLimIcc a b f p.1 := by
  classical
  by_cases h : a < b ∧ BoundedVariationOn f (Set.Icc a b)
  · have heq : rightSaltusSet a b f =
      { pts := {x ∈ Set.Icc a b | f x - leftLimIcc a b f x ≠ 0}
        pts_subset := fun _ hx ↦ hx.1
        countable_pts := by
          rw [← pts_rightSaltusSet h.2]; exact (rightSaltusSet a b f).countable_pts
        weight := fun p ↦ f p.1 - leftLimIcc a b f p.1
        weight_ne_zero := fun p ↦ p.2.2
        summable_abs_weight := summable_abs_sub_leftLimIcc h.2 } := by simp [rightSaltusSet, h]
    revert p; rw [heq]; intro _; rfl
  · have heq : rightSaltusSet a b f = SaltusSet.empty a b := by simp [rightSaltusSet, h]
    revert p; rw [heq]; intro p; exact p.2.elim

/-- `leftSaltusSet a b f` is reduced with parameter `0` (`b ∉ pts`). -/
theorem isReduced_leftSaltusSet (a b : ℝ) (f : ℝ → ℝ) : (leftSaltusSet a b f).IsReduced 0 := by
  classical
  right; refine ⟨rfl, ?_⟩
  by_cases h : a < b ∧ BoundedVariationOn f (Set.Icc a b)
  · intro p hp
    have hb : b ∈ (leftSaltusSet a b f).pts := Set.mem_of_eq_of_mem hp.symm p.2
    rw [pts_leftSaltusSet h.2] at hb; exact hb.2 (by rw [rightLimIcc_right h.1.le, sub_self])
  · have heq : leftSaltusSet a b f = SaltusSet.empty a b := by simp [leftSaltusSet, h]
    rw [heq]; intro p; exact p.2.elim

/-- `rightSaltusSet a b f` is reduced with parameter `1` (`a ∉ pts`). -/
theorem isReduced_rightSaltusSet (a b : ℝ) (f : ℝ → ℝ) : (rightSaltusSet a b f).IsReduced 1 := by
  classical
  left; refine ⟨rfl, ?_⟩
  by_cases h : a < b ∧ BoundedVariationOn f (Set.Icc a b)
  · intro p hp
    have ha : a ∈ (rightSaltusSet a b f).pts := Set.mem_of_eq_of_mem hp.symm p.2
    rw [pts_rightSaltusSet h.2] at ha; exact ha.2 (by rw [leftLimIcc_left h.1.le, sub_self])
  · have heq : rightSaltusSet a b f = SaltusSet.empty a b := by simp [rightSaltusSet, h]
    rw [heq]; intro p; exact p.2.elim

/-- `leftSaltus a b f` is a left-continuous saltus function on `[a, b]`. -/
theorem isLeftContinuousSaltusFun_leftSaltus (a b : ℝ) (f : ℝ → ℝ) :
    IsLeftContinuousSaltusFun a b (leftSaltus a b f) := ⟨leftSaltusSet a b f, fun _ _ ↦ rfl⟩

/-- `rightSaltus a b f` is a right-continuous saltus function on `[a, b]`. -/
theorem isRightContinuousSaltusFun_rightSaltus (a b : ℝ) (f : ℝ → ℝ) :
    IsRightContinuousSaltusFun a b (rightSaltus a b f) := ⟨rightSaltusSet a b f, fun _ _ ↦ rfl⟩

/-- `leftSaltus a b f` is a reduced saltus function on `[a, b]`. -/
theorem isReducedSaltusFun_leftSaltus (a b : ℝ) (f : ℝ → ℝ) :
    IsReducedSaltusFun a b (leftSaltus a b f) :=
  ⟨leftSaltusSet a b f, 0, isReduced_leftSaltusSet a b f, fun _ _ ↦ rfl⟩

/-- `rightSaltus a b f` is a reduced saltus function on `[a, b]`. -/
theorem isReducedSaltusFun_rightSaltus (a b : ℝ) (f : ℝ → ℝ) :
    IsReducedSaltusFun a b (rightSaltus a b f) :=
  ⟨rightSaltusSet a b f, 1, isReduced_rightSaltusSet a b f, fun _ _ ↦ rfl⟩

/-- `leftSaltus a b f` has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_leftSaltus (a b : ℝ) (f : ℝ → ℝ) :
    BoundedVariationOn (leftSaltus a b f) (Set.Icc a b) :=
  (leftSaltusSet a b f).boundedVariationOn_saltusFun 0

/-- `rightSaltus a b f` has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_rightSaltus (a b : ℝ) (f : ℝ → ℝ) :
    BoundedVariationOn (rightSaltus a b f) (Set.Icc a b) :=
  (rightSaltusSet a b f).boundedVariationOn_saltusFun 1

/-- `continuousPart a b f` has bounded variation on `[a, b]` whenever `f` does. -/
theorem boundedVariationOn_continuousPart (hf : BoundedVariationOn f (Set.Icc a b)) :
    BoundedVariationOn (continuousPart a b f) (Set.Icc a b) :=
  (hf.sub (boundedVariationOn_leftSaltus a b f)).sub (boundedVariationOn_rightSaltus a b f)

/-- The canonical reduced left saltus component `leftSaltus a b f` vanishes at `a`. -/
@[simp, grind =]
theorem leftSaltus_left (a b : ℝ) (f : ℝ → ℝ) : leftSaltus a b f a = 0 :=
  (isReduced_leftSaltusSet a b f).saltusFun_left

/-- The canonical reduced right saltus component `rightSaltus a b f` vanishes at `a`. -/
@[simp, grind =]
theorem rightSaltus_left (a b : ℝ) (f : ℝ → ℝ) : rightSaltus a b f a = 0 :=
  (isReduced_rightSaltusSet a b f).saltusFun_left

@[simp, grind =]
theorem continuousPart_left (a b : ℝ) (f : ℝ → ℝ) : continuousPart a b f a = f a := by
  simp [continuousPart]

/-- Left continuity of `leftSaltus a b f` at every `x ∈ [a, b]`. -/
theorem leftLimIcc_leftSaltus {x : ℝ} (hx : x ∈ Set.Icc a b) (f : ℝ → ℝ) :
    leftLimIcc a b (leftSaltus a b f) x = leftSaltus a b f x :=
  (leftSaltusSet a b f).leftLimIcc_saltusFun_zero hx

/-- Right-hand jump of `leftSaltus a b f` at `x ∈ [a, b]` equals `f(x+) - f(x)` when
`f ∈ BV[a, b]`. -/
theorem rightLimIcc_sub_leftSaltus (hf : BoundedVariationOn f (Set.Icc a b)) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    rightLimIcc a b (leftSaltus a b f) x - leftSaltus a b f x = rightLimIcc a b f x - f x := by
  have hnb : ∀ p : (leftSaltusSet a b f).pts, p.1 ≠ b := by
    rcases isReduced_leftSaltusSet a b f with ⟨h10, _⟩ | ⟨_, hnb⟩
    · norm_num at h10
    · exact hnb
  by_cases hxp : x ∈ (leftSaltusSet a b f).pts
  · rw [leftSaltus, (leftSaltusSet a b f).rightLimIcc_saltusFun_zero_sub_of_mem hnb hx hxp,
      weight_leftSaltusSet a b f ⟨x, hxp⟩]
  · rw [leftSaltus, (leftSaltusSet a b f).rightLimIcc_saltusFun_zero_sub_of_notMem hnb hx hxp]
    rw [pts_leftSaltusSet hf] at hxp; by_contra hne; exact hxp ⟨hx, Ne.symm hne⟩

/-- Right continuity of `rightSaltus a b f` at every `x ∈ [a, b]`. -/
theorem rightLimIcc_rightSaltus {x : ℝ} (hx : x ∈ Set.Icc a b) (f : ℝ → ℝ) :
    rightLimIcc a b (rightSaltus a b f) x = rightSaltus a b f x :=
  (rightSaltusSet a b f).rightLimIcc_saltusFun_one hx

/-- Left-hand jump of `rightSaltus a b f` at `x ∈ [a, b]` equals `f(x) - f(x-)` when
`f ∈ BV[a, b]`. -/
theorem rightSaltus_sub_leftLimIcc (hf : BoundedVariationOn f (Set.Icc a b)) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    rightSaltus a b f x - leftLimIcc a b (rightSaltus a b f) x = f x - leftLimIcc a b f x := by
  have hna : ∀ p : (rightSaltusSet a b f).pts, p.1 ≠ a := by
    rcases isReduced_rightSaltusSet a b f with ⟨_, hna⟩ | ⟨h01, _⟩
    · exact hna
    · norm_num at h01
  by_cases hxp : x ∈ (rightSaltusSet a b f).pts
  · rw [rightSaltus, (rightSaltusSet a b f).saltusFun_one_sub_leftLimIcc_of_mem hna hx hxp,
      weight_rightSaltusSet a b f ⟨x, hxp⟩]
  · rw [rightSaltus, (rightSaltusSet a b f).saltusFun_one_sub_leftLimIcc_of_notMem hna hx hxp]
    rw [pts_rightSaltusSet hf] at hxp; by_contra hne; exact hxp ⟨hx, Ne.symm hne⟩

/-- Singleton Ross `α`-length of `leftSaltus a b f` at `x ∈ [a, b]` equals `f(x+) - f(x)`. -/
theorem alphaLengthSingleton_leftSaltus (hf : BoundedVariationOn f (Set.Icc a b)) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    alphaLengthSingleton a b (leftSaltus a b f) x = rightLimIcc a b f x - f x := by
  rw [alphaLengthSingleton_def, leftLimIcc_leftSaltus hx f, rightLimIcc_sub_leftSaltus hf hx]

/-- Singleton Ross `α`-length of `rightSaltus a b f` at `x ∈ [a, b]` equals `f(x) - f(x-)`. -/
theorem alphaLengthSingleton_rightSaltus (hf : BoundedVariationOn f (Set.Icc a b)) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    alphaLengthSingleton a b (rightSaltus a b f) x = f x - leftLimIcc a b f x := by
  rw [alphaLengthSingleton_def, rightLimIcc_rightSaltus hx f, rightSaltus_sub_leftLimIcc hf hx]

/-- Continuity of `continuousPart a b f` on `[a, b]` whenever `f ∈ BV[a, b]`. -/
theorem continuousOn_continuousPart (hf : BoundedVariationOn f (Set.Icc a b)) :
    ContinuousOn (continuousPart a b f) (Set.Icc a b) := by
  intro x hx
  have hab : a ≤ b := hx.1.trans hx.2
  have hbvL := boundedVariationOn_leftSaltus a b f
  have hbvR := boundedVariationOn_rightSaltus a b f
  rw [continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc (boundedVariationOn_continuousPart hf)
    hx]
  have heq : continuousPart a b f = f - leftSaltus a b f - rightSaltus a b f := rfl
  refine ⟨?_, ?_⟩
  · rw [heq, leftLimIcc_sub hab (hf.sub hbvL) hbvR x, leftLimIcc_sub hab hf hbvL x]
    have hlL := leftLimIcc_leftSaltus hx f; have hlR := rightSaltus_sub_leftLimIcc hf hx
    simp only [Pi.sub_apply]; linarith
  · rw [heq, rightLimIcc_sub hab (hf.sub hbvL) hbvR x, rightLimIcc_sub hab hf hbvL x]
    have hrL := rightLimIcc_sub_leftSaltus hf hx; have hrR := rightLimIcc_rightSaltus hx f
    simp only [Pi.sub_apply]; linarith

/-- Reduced saltus decomposition of `f ∈ BV[a, b]` into a continuous function of bounded variation
and reduced left- and right-continuous saltus functions of bounded variation. -/
theorem exists_reduced_saltus_decomposition (hf : BoundedVariationOn f (Set.Icc a b)) :
    ∃ (g : ℝ → ℝ) (sL sR : SaltusSet a b),
      BoundedVariationOn g (Set.Icc a b) ∧
      BoundedVariationOn (sL.saltusFun 0) (Set.Icc a b) ∧
      BoundedVariationOn (sR.saltusFun 1) (Set.Icc a b) ∧
      ContinuousOn g (Set.Icc a b) ∧
      sL.IsReduced 0 ∧
      sR.IsReduced 1 ∧
      ∀ x, f x = g x + sL.saltusFun 0 x + sR.saltusFun 1 x :=
  ⟨continuousPart a b f, leftSaltusSet a b f, rightSaltusSet a b f,
    boundedVariationOn_continuousPart hf, boundedVariationOn_leftSaltus a b f,
    boundedVariationOn_rightSaltus a b f, continuousOn_continuousPart hf,
    isReduced_leftSaltusSet a b f, isReduced_rightSaltusSet a b f, saltus_decomposition_eq a b f⟩

/-! ### Monotone specialization of the reduced saltus decomposition -/

/-- For `f` monotone on `[a, b]`, every jump weight in `leftSaltusSet a b f` is strictly positive.
-/
theorem weight_pos_leftSaltusSet (hm : MonotoneOn f (Set.Icc a b))
    (p : (leftSaltusSet a b f).pts) : 0 < (leftSaltusSet a b f).weight p := by
  have hne := (leftSaltusSet a b f).weight_ne_zero p
  rw [weight_leftSaltusSet a b f p] at hne ⊢
  exact lt_of_le_of_ne
    (sub_nonneg.mpr (self_le_rightLimIcc hm ((leftSaltusSet a b f).pts_subset p.2))) hne.symm

/-- For `f` monotone on `[a, b]`, every jump weight in `rightSaltusSet a b f` is strictly positive.
-/
theorem weight_pos_rightSaltusSet (hm : MonotoneOn f (Set.Icc a b))
    (p : (rightSaltusSet a b f).pts) : 0 < (rightSaltusSet a b f).weight p := by
  have hne := (rightSaltusSet a b f).weight_ne_zero p
  rw [weight_rightSaltusSet a b f p] at hne ⊢
  exact lt_of_le_of_ne
    (sub_nonneg.mpr (leftLimIcc_le_self hm ((rightSaltusSet a b f).pts_subset p.2))) hne.symm

/-- Monotonicity of `leftSaltus a b f` on `[a, b]` when `f` is monotone on `[a, b]`. -/
theorem monotoneOn_leftSaltus (hm : MonotoneOn f (Set.Icc a b)) :
    MonotoneOn (leftSaltus a b f) (Set.Icc a b) :=
  ((leftSaltusSet a b f).monotone_saltusFun le_rfl zero_le_one
    fun p ↦ (weight_pos_leftSaltusSet hm p).le).monotoneOn (Set.Icc a b)

/-- Monotonicity of `rightSaltus a b f` on `[a, b]` when `f` is monotone on `[a, b]`. -/
theorem monotoneOn_rightSaltus (hm : MonotoneOn f (Set.Icc a b)) :
    MonotoneOn (rightSaltus a b f) (Set.Icc a b) :=
  ((rightSaltusSet a b f).monotone_saltusFun zero_le_one le_rfl
    fun p ↦ (weight_pos_rightSaltusSet hm p).le).monotoneOn (Set.Icc a b)

private lemma sum_ite_saltus_le {S : SaltusSet a b} (FS : Finset S.pts) (s : Set ℝ)
    [DecidablePred (· ∈ s)] (w : ℝ → ℝ) (e : ℝ) (F : Finset ℝ)
    (hw_eq : ∀ p : S.pts, S.weight p = w p.1)
    (hsub : ∀ z ∈ FS.image Subtype.val, z ∈ s → z = e ∨ z ∈ F)
    (hnn : ∀ z ∈ insert e F, 0 ≤ w z) :
    (∑ p ∈ FS, if p.1 ∈ s then S.weight p else 0) ≤ w e + ∑ z ∈ F, w z := by
  classical
  let FS' := FS.image Subtype.val
  have himg : (∑ p ∈ FS, if p.1 ∈ s then S.weight p else 0) =
      ∑ z ∈ FS', if z ∈ s then w z else 0 := by
    rw [Finset.sum_image (f := fun z ↦ if z ∈ s then w z else 0)
      fun _ _ _ _ heq ↦ Subtype.ext heq]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hw_eq p]
  have hfilt : FS'.filter (· ∈ s) ⊆ insert e F := fun z hz ↦ by
    obtain ⟨hzFS, hzs⟩ := Finset.mem_filter.mp hz
    rcases hsub z hzFS hzs with heq | hzF
    · rw [heq]; exact Finset.mem_insert_self e F
    · exact Finset.mem_insert_of_mem hzF
  rw [himg, ← Finset.sum_filter]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hfilt fun z hz _ ↦ hnn z hz).trans
    (sum_insert_le_of_nonneg e F w (hnn e (Finset.mem_insert_self e F)))

/-- Monotonicity of `continuousPart a b f` on `[a, b]` when `f` is monotone on `[a, b]`. -/
theorem monotoneOn_continuousPart (hm : MonotoneOn f (Set.Icc a b)) :
    MonotoneOn (continuousPart a b f) (Set.Icc a b) := by
  classical
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  let L := leftSaltusSet a b f; let R := rightSaltusSet a b f
  let gL : L.pts → ℝ := fun p ↦ if p.1 ∈ Set.Ico x y then L.weight p else 0
  let gR : R.pts → ℝ := fun q ↦ if q.1 ∈ Set.Ioc x y then R.weight q else 0
  have hgL_nn : 0 ≤ gL := fun p ↦ by
    dsimp only [gL]; split_ifs; exacts [(weight_pos_leftSaltusSet hm p).le, le_rfl]
  have hgR_nn : 0 ≤ gR := fun q ↦ by
    dsimp only [gR]; split_ifs; exacts [(weight_pos_rightSaltusSet hm q).le, le_rfl]
  have hL_diff : leftSaltus a b f y - leftSaltus a b f x = ∑' p : L.pts, gL p := by
    have hs1 : Summable fun p : L.pts ↦ if p.1 < y then L.weight p else 0 :=
      Summable.of_norm_bounded L.summable_abs_weight fun _ ↦ by split_ifs <;> simp
    have hs0 : Summable fun p : L.pts ↦ if p.1 < x then L.weight p else 0 :=
      Summable.of_norm_bounded L.summable_abs_weight fun _ ↦ by split_ifs <;> simp
    rw [leftSaltus, L.saltusFun_zero_apply y, L.saltusFun_zero_apply x, ← hs1.tsum_sub hs0]
    refine tsum_congr fun p ↦ ?_; dsimp only [gL]
    by_cases hpx : p.1 < x
    · simp [hpx, hpx.trans hlt, not_le.mpr hpx]
    · by_cases hpy : p.1 < y <;> simp [hpx, hpy, not_lt.mp hpx]
  have hR_diff : rightSaltus a b f y - rightSaltus a b f x = ∑' q : R.pts, gR q := by
    have hs1 : Summable fun q : R.pts ↦ if q.1 ≤ y then R.weight q else 0 :=
      Summable.of_norm_bounded R.summable_abs_weight fun _ ↦ by split_ifs <;> simp
    have hs0 : Summable fun q : R.pts ↦ if q.1 ≤ x then R.weight q else 0 :=
      Summable.of_norm_bounded R.summable_abs_weight fun _ ↦ by split_ifs <;> simp
    rw [rightSaltus, R.saltusFun_one_apply y, R.saltusFun_one_apply x, ← hs1.tsum_sub hs0]
    refine tsum_congr fun q ↦ ?_; dsimp only [gR]
    by_cases hqx : q.1 ≤ x
    · simp [hqx, hqx.trans hlt.le, not_lt.mpr hqx]
    · by_cases hqy : q.1 ≤ y <;> simp [hqx, hqy, not_le.mp hqx]
  have hfin (FL : Finset L.pts) (FR : Finset R.pts) :
      (∑ p ∈ FL, gL p) + (∑ q ∈ FR, gR q) ≤ f y - f x := by
    let F := (FL.image Subtype.val ∪ FR.image Subtype.val).filter (· ∈ Set.Ioo x y)
    have hF_ioo : ∀ z ∈ F, z ∈ Set.Ioo x y := fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hF_icc : ∀ z ∈ F, z ∈ Set.Icc a b := fun z hz ↦
      ⟨hx.1.trans (hF_ioo z hz).1.le, (hF_ioo z hz).2.le.trans hy.2⟩
    have hFL_sum := sum_ite_saltus_le FL (Set.Ico x y) (fun z ↦ rightLimIcc a b f z - f z) x F
      (weight_leftSaltusSet a b f)
      (fun z hz ⟨hxz, hzy⟩ ↦ hxz.eq_or_lt.imp Eq.symm fun hgt ↦
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hz, hgt, hzy⟩)
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hzF
        · exact sub_nonneg.mpr (self_le_rightLimIcc hm hx)
        · exact sub_nonneg.mpr (self_le_rightLimIcc hm (hF_icc z hzF)))
    have hFR_sum := sum_ite_saltus_le FR (Set.Ioc x y) (fun z ↦ f z - leftLimIcc a b f z) y F
      (weight_rightSaltusSet a b f)
      (fun z hz ⟨hxz, hzy⟩ ↦ hzy.eq_or_lt.symm.imp
        (fun hlt' ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hz, hxz, hlt'⟩) id |>.symm)
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hzF
        · exact sub_nonneg.mpr (leftLimIcc_le_self hm hy)
        · exact sub_nonneg.mpr (leftLimIcc_le_self hm (hF_icc z hzF)))
    have hcomb : (∑ z ∈ F, (rightLimIcc a b f z - f z)) +
        (∑ z ∈ F, (f z - leftLimIcc a b f z)) = ∑ z ∈ F, alphaLengthSingleton a b f z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [alphaLengthSingleton_def]; ring
    have htele := sum_Ioo_alphaLengthSingleton_le_of_monotoneOn hm F.card F rfl hx hy hlt hF_ioo
    linarith
  have h1 (FR : Finset R.pts) : ∑ q ∈ FR, gR q ≤ (f y - f x) - ∑' p : L.pts, gL p := by
    have h2 : ∑' p : L.pts, gL p ≤ (f y - f x) - ∑ q ∈ FR, gR q :=
      Real.tsum_le_of_sum_le hgL_nn (c := (f y - f x) - ∑ q ∈ FR, gR q)
        fun FL ↦ by linarith [hfin FL FR]
    linarith
  have h3 := Real.tsum_le_of_sum_le hgR_nn (c := (f y - f x) - ∑' p : L.pts, gL p) h1
  simp only [continuousPart]; linarith

end Decomposition


end Papers.arxiv_2405_18341
